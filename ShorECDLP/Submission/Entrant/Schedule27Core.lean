import ShorECDLP.Submission.Entrant.MainBase
import ShorECDLP.Submission.Entrant.SkyMath
import ShorECDLP.Submission.Entrant.SkyMathR8
import ShorECDLP.Submission.Entrant.SkyMathR9
import ShorECDLP.Submission.Entrant.YBlinding
import ShorECDLP.Submission.Entrant.PMFusedWalk
import ShorECDLP.Submission.Entrant.SQCSTRKOpt

set_option Elab.async false

section MergePart_LowQPeripherals
namespace ShorECDLP.Entrant.LowQPeripherals
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlindingEndToEnd
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] exactRSub

/-! ## Section 1. Physical `Q = 1,342` Wire Map (`List.range 1342`, `q = 0`, `y = 1`) -/

def qWire : Wire := 0
def yWire : Wire := 1
def pointX : List Wire := List.range' 263 256
def pointY : List Wire := List.range' 580 256
def rootWire : Wire := 836
def guardWire : Wire := 837
def pathBank15 : List Wire := List.range' 838 15
def spare0 : Wire := 853
def spare1 : Wire := 854
def bitsW (k : Nat) : List Wire := List.range' 855 k
def signW (k : Nat) : Wire := 855 + k
def bankW (k : Nat) : List Wire := List.range' 855 (k + 1)

/-- 790 clean data/garbage wires inside `List.range 1322`, disjoint from `{0,1}`, `pointX`, `pointY`,
    `rootWire`, `guardWire`, `pathBank15`, and `bankW 17` (`855..872`). -/
def cleanData793 : List Wire :=
  List.range' 2 261 ++ List.range' 519 61 ++ (837 :: List.range' 838 17) ++ List.range' 873 448

/-- Full clean ancilla wires inside `List.range 1321`, disjoint from `{0,1}`, `pointX`, `pointY`,
    and `bankW 17` (`855..872`). Matches `PMFusedWalk` (`788 + 1 = 789`) and `SQCSTRKOpt` (`789 ≤ 789`) tightly! -/
def cleanPool810 : List Wire :=
  List.range' 2 261 ++ List.range' 519 61 ++ List.range' 836 19 ++ List.range' 873 448

def support1342 : List Wire := List.range 1321

def support1342k (k : Nat) : List Wire :=
  if k = 16 then (List.range 1321).filter (· ≠ 872) else List.range 1321

theorem mem_support1342k_iff (k w : Nat) :
    w ∈ support1342k k ↔ w < 1321 ∧ (k = 16 → w ≠ 872) := by
  unfold support1342k
  by_cases hk : k = 16
  · simp [hk]
  · simp [hk]

theorem support1342k_sub_1342 (k : Nat) : support1342k k ⊆ support1342 := by
  intro w hw; rw [mem_support1342k_iff] at hw; exact List.mem_range.mpr hw.1

theorem qWire_mem_support1342k (k : Nat) : qWire ∈ support1342k k :=
  (mem_support1342k_iff k qWire).mpr ⟨by decide, fun _ => by decide⟩

theorem yWire_mem_support1342k (k : Nat) : yWire ∈ support1342k k :=
  (mem_support1342k_iff k yWire).mpr ⟨by decide, fun _ => by decide⟩

theorem pointX_len : pointX.length = 256 := List.length_range'
theorem pointY_len : pointY.length = 256 := List.length_range'
theorem pathBank15_len : pathBank15.length = 15 := List.length_range'
theorem bitsW_len (k : Nat) : (bitsW k).length = k := List.length_range'
theorem bankW_len (k : Nat) : (bankW k).length = k + 1 := List.length_range'

theorem cleanData793_len : cleanData793.length = 788 := by
  simp [cleanData793]

theorem cleanPool810_len : cleanPool810.length = 789 := by
  simp [cleanPool810]

theorem mem_cleanData793_iff (w : Nat) :
    w ∈ cleanData793 ↔ (2 ≤ w ∧ w < 263) ∨ (519 ≤ w ∧ w < 580) ∨ w = 837 ∨ (838 ≤ w ∧ w < 855) ∨ (873 ≤ w ∧ w < 1321) := by
  simp only [cleanData793, List.mem_append, List.mem_range'_1, List.mem_cons]
  constructor
  · intro h
    rcases h with (((h | h) | (h | h)) | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inr (Or.inl (by omega)))
    · exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inr ⟨by omega, by omega⟩

theorem mem_cleanPool810_iff (w : Nat) :
    w ∈ cleanPool810 ↔ (2 ≤ w ∧ w < 263) ∨ (519 ≤ w ∧ w < 580) ∨ (836 ≤ w ∧ w < 855) ∨ (873 ≤ w ∧ w < 1321) := by
  simp only [cleanPool810, List.mem_append, List.mem_range'_1]
  constructor
  · intro h
    rcases h with ((h | h) | h) | h
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · intro h
    rcases h with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
    · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr ⟨by omega, by omega⟩

theorem cleanData793_sub_cleanPool810 : cleanData793 ⊆ cleanPool810 := by
  intro w hw
  rw [mem_cleanData793_iff] at hw
  rw [mem_cleanPool810_iff]
  rcases hw with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr h))

theorem cleanPool810_sub_1342k (k : Nat) : cleanPool810 ⊆ support1342k k := by
  intro w hw
  rw [mem_cleanPool810_iff] at hw
  rw [mem_support1342k_iff]
  rcases hw with h | h | h | h <;> exact ⟨by omega, fun _ => by omega⟩

theorem cleanPool810_sub_1342 : cleanPool810 ⊆ support1342 :=
  (cleanPool810_sub_1342k 17).trans (support1342k_sub_1342 17)

theorem cleanData793_sub_1342k (k : Nat) : cleanData793 ⊆ support1342k k :=
  cleanData793_sub_cleanPool810.trans (cleanPool810_sub_1342k k)

theorem cleanData793_sub_1342 : cleanData793 ⊆ support1342 :=
  cleanData793_sub_cleanPool810.trans cleanPool810_sub_1342

theorem pointX_sub_1342k (k : Nat) : pointX ⊆ support1342k k := by
  intro w hw; rw [pointX, List.mem_range'_1] at hw; rw [mem_support1342k_iff]; exact ⟨by omega, fun _ => by omega⟩

theorem pointX_sub_1342 : pointX ⊆ support1342 :=
  (pointX_sub_1342k 17).trans (support1342k_sub_1342 17)

theorem pointY_sub_1342k (k : Nat) : pointY ⊆ support1342k k := by
  intro w hw; rw [pointY, List.mem_range'_1] at hw; rw [mem_support1342k_iff]; exact ⟨by omega, fun _ => by omega⟩

theorem pointY_sub_1342 : pointY ⊆ support1342 :=
  (pointY_sub_1342k 17).trans (support1342k_sub_1342 17)

theorem bankW17_sub_1342 : bankW 17 ⊆ support1342 := by
  intro w hw; rw [bankW, List.mem_range'_1] at hw; rw [support1342, List.mem_range]; omega

private theorem nodup_append_disj {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩

theorem cleanPool810_nodup : cleanPool810.Nodup := by
  unfold cleanPool810
  refine nodup_append_disj (nodup_append_disj (nodup_append_disj List.nodup_range' List.nodup_range' ?_) List.nodup_range' ?_) List.nodup_range' ?_
  · intro w h1 h2; simp only [List.mem_range'_1] at h1 h2; omega
  · intro w h1 h2; simp only [List.mem_append, List.mem_range'_1] at h1 h2; omega
  · intro w h1 h2; simp only [List.mem_append, List.mem_range'_1] at h1 h2; omega

theorem cleanData793_nodup : cleanData793.Nodup := by
  unfold cleanData793
  refine nodup_append_disj (nodup_append_disj (nodup_append_disj List.nodup_range' List.nodup_range' ?_) (by decide) ?_) List.nodup_range' ?_
  · intro (w : Nat) h1 h2; simp only [List.mem_range'_1] at h1 h2; omega
  · intro (w : Nat) h1 h2; simp only [List.mem_append, List.mem_range'_1, List.mem_cons] at h1 h2; rcases h1 with h1 | h1 <;> rcases h2 with rfl | h2 <;> omega
  · intro (w : Nat) h1 h2; simp only [List.mem_append, List.mem_range'_1, List.mem_cons] at h1 h2; rcases h1 with (h1 | h1) | (rfl | h1) <;> omega

theorem xyPool_nodup : (pointX ++ pointY ++ cleanPool810).Nodup := by
  refine nodup_append_disj (nodup_append_disj List.nodup_range' List.nodup_range' ?_) cleanPool810_nodup ?_
  · intro w h1 h2; simp only [pointX, pointY, List.mem_range'_1] at h1 h2; omega
  · intro w h1 h2; rw [mem_cleanPool810_iff] at h2
    simp only [pointX, pointY, List.mem_append, List.mem_range'_1] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega

theorem qy_not_mem_xyPool : qWire ∉ pointX ++ pointY ++ cleanPool810 ∧ yWire ∉ pointX ++ pointY ++ cleanPool810 := by
  constructor <;> (
    intro hm
    simp only [List.mem_append, pointX, pointY, List.mem_range'_1, mem_cleanPool810_iff, qWire, yWire] at hm
    rcases hm with (h | h) | (h | h | h | h) <;> omega)

/-- Cleanliness invariant outside `pointX`, `pointY`, and `bankW 17` (`855..872`). -/
def CleanOutside1355 (bs : BasisState) : Prop :=
  ∀ w : Nat, ¬(263 ≤ w ∧ w < 519) → ¬(580 ≤ w ∧ w < 836) → ¬(855 ≤ w ∧ w < 873) → bs w = false

theorem cleanOutside_cleanPool810 {bs : BasisState} (hcl : CleanOutside1355 bs) :
    ∀ w ∈ cleanPool810, bs w = false := fun w hw => by
  rw [mem_cleanPool810_iff] at hw
  exact hcl w (by rcases hw with h | h | h | h <;> omega) (by rcases hw with h | h | h | h <;> omega) (by rcases hw with h | h | h | h <;> omega)

theorem cleanOutside_cleanData793 {bs : BasisState} (hcl : CleanOutside1355 bs) :
    ∀ w ∈ cleanData793, bs w = false := fun w hw =>
  cleanOutside_cleanPool810 hcl w (cleanData793_sub_cleanPool810 hw)

theorem cleanOutside_qy {bs : BasisState} (hcl : CleanOutside1355 bs) :
    bs qWire = false ∧ bs yWire = false :=
  ⟨hcl 0 (by decide) (by decide) (by decide), hcl 1 (by decide) (by decide) (by decide)⟩

/-- Helper: extracting disjoint slices from a `Nodup` list via `List.take` / `List.drop`. -/
theorem slice_mem {α : Type*} (l : List α) (a b : Nat) {x : α} (hx : x ∈ (l.drop a).take b) : x ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem slice_nodup {α : Type*} {l : List α} (hnd : l.Nodup) (a b : Nat) : ((l.drop a).take b).Nodup :=
  (hnd.sublist (List.drop_sublist a l)).sublist (List.take_sublist b _)

theorem slice_disjoint {α : Type*} {l : List α} (hnd : l.Nodup) {a b c d : Nat} (hbc : a + b ≤ c) :
    ((l.drop a).take b).Disjoint ((l.drop c).take d) := by
  rw [List.disjoint_left]
  intro x h1 h2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem h2
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hi hj
  simp only [List.getElem_take, List.getElem_drop] at he
  have heq : a + i = c + j := (List.Nodup.getElem_inj_iff hnd).mp he.symm
  omega

theorem slice_elem_not_mem {α : Type*} {l : List α} (hnd : l.Nodup) {a b k : Nat} (hk : k < l.length)
    (hout : k < a ∨ a + b ≤ k) : l[k] ∉ (l.drop a).take b := by
  intro hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
  simp only [List.getElem_take, List.getElem_drop] at he
  have heq : a + i = k := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

theorem getElem_ne_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i] ≠ l[j] :=
  fun e => hne ((List.Nodup.getElem_inj_iff hnd).mp e)

/-! ## Section 2. Low-Q Arithmetic Subcircuits (`lowQXRSub`, `lowQCondNegY`) -/

/-- Dedicated 256-bit loaded-constant register (`cleanData793.take 256`). -/
def cWord : List Wire := cleanData793.take 256

theorem cWord_len : cWord.length = 256 := by simp [cWord, cleanData793_len]

/-- Layout for `lowQXRSub`: computes `pointX ← (cWord - pointX) mod p` (`766` Tof, `767` Meas). -/
def xRSubLayout : MeasuredCanonicalModLayout where
  src := cWord
  out := pointX
  high := cleanData793[512]'(by rw [cleanData793_len]; decide)
  carry := (cleanData793.drop 256).take 256
  cin := cleanData793[513]'(by rw [cleanData793_len]; decide)
  flag := cleanData793[514]'(by rw [cleanData793_len]; decide)

/-- Tuned windowed reverse-subtraction parameters (`fk = 31, fw = 61` -> `347` Tof/call vs `766` exact!). -/
def rsubFK : Nat := 28
def rsubFW : Nat := 59
def negFW : Nat := 59

def lowQXRSub : ECDSAAdd.Program :=
  windowedModRSub rsubFK rsubFW xRSubLayout.src xRSubLayout.out xRSubLayout.carry
    xRSubLayout.high xRSubLayout.cin xRSubLayout.flag

attribute [local irreducible] YBlindingEndToEnd.windowedModRSub

theorem xRSubLayout_widths : xRSubLayout.Widths 256 :=
  ⟨cWord_len, pointX_len, by simp [xRSubLayout, cleanData793_len]⟩

private theorem rsub_clean_nodup :
    (cWord ++ ((cleanData793.drop 256).take 256) ++
      [cleanData793[512]'(by rw [cleanData793_len]; decide),
       cleanData793[513]'(by rw [cleanData793_len]; decide),
       cleanData793[514]'(by rw [cleanData793_len]; decide)]).Nodup := by
  have hnd := cleanData793_nodup
  have h1 : cWord.Nodup := by simpa [cWord] using slice_nodup hnd 0 256
  have h2 : ((cleanData793.drop 256).take 256).Nodup := slice_nodup hnd 256 256
  have hd12 : cWord.Disjoint ((cleanData793.drop 256).take 256) := by
    simpa [cWord] using slice_disjoint hnd (a := 0) (b := 256) (c := 256) (d := 256) (by decide)
  have h12 : (cWord ++ (cleanData793.drop 256).take 256).Nodup :=
    List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => List.disjoint_left.mp hd12 ha (hab ▸ hb)⟩
  have h512_513 : cleanData793[512]'(by rw [cleanData793_len]; decide) ≠
      cleanData793[513]'(by rw [cleanData793_len]; decide) :=
    getElem_ne_of_nodup hnd _ _ (by decide)
  have h512_514 : cleanData793[512]'(by rw [cleanData793_len]; decide) ≠
      cleanData793[514]'(by rw [cleanData793_len]; decide) :=
    getElem_ne_of_nodup hnd _ _ (by decide)
  have h513_514 : cleanData793[513]'(by rw [cleanData793_len]; decide) ≠
      cleanData793[514]'(by rw [cleanData793_len]; decide) :=
    getElem_ne_of_nodup hnd _ _ (by decide)
  have h3 : ([cleanData793[512]'(by rw [cleanData793_len]; decide),
      cleanData793[513]'(by rw [cleanData793_len]; decide),
      cleanData793[514]'(by rw [cleanData793_len]; decide)]).Nodup := by
    simp [h512_513, h512_514, h513_514]
  refine nodup_append_disj h12 h3 (fun x hx hm => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases List.mem_append.mp hx with hx | hx
  · rcases hm with rfl | rfl | rfl
    · exact slice_elem_not_mem hnd (a := 0) (b := 256) (k := 512) _ (by decide) (by simpa [cWord] using hx)
    · exact slice_elem_not_mem hnd (a := 0) (b := 256) (k := 513) _ (by decide) (by simpa [cWord] using hx)
    · exact slice_elem_not_mem hnd (a := 0) (b := 256) (k := 514) _ (by decide) (by simpa [cWord] using hx)
  · rcases hm with rfl | rfl | rfl
    · exact slice_elem_not_mem hnd (a := 256) (b := 256) (k := 512) _ (by decide) hx
    · exact slice_elem_not_mem hnd (a := 256) (b := 256) (k := 513) _ (by decide) hx
    · exact slice_elem_not_mem hnd (a := 256) (b := 256) (k := 514) _ (by decide) hx

theorem xRSubLayout_nodup : xRSubLayout.wires.Nodup := by
  have hcl := rsub_clean_nodup
  have hcnt := List.nodup_iff_count.mp hcl
  have hpx : pointX.Nodup := List.nodup_range'
  have hcntX := List.nodup_iff_count.mp hpx
  have hdisj : ∀ w ∈ pointX, w ∉ cWord ++ (cleanData793.drop 256).take 256 ++
      [cleanData793[512]'(by rw [cleanData793_len]; decide),
       cleanData793[513]'(by rw [cleanData793_len]; decide),
       cleanData793[514]'(by rw [cleanData793_len]; decide)] := fun w hw hm => by
    have hcd : w ∈ cleanData793 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h | h) | (rfl | rfl | rfl)
      · exact List.mem_of_mem_take h
      · exact slice_mem cleanData793 256 256 h
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
    rw [mem_cleanData793_iff] at hcd; rw [pointX, List.mem_range'_1] at hw
    rcases hcd with h | h | h | h | h <;> omega
  apply List.nodup_iff_count.mpr; intro w
  have h1 := hcnt w; have h2 := hcntX w
  by_cases hwx : w ∈ pointX
  · have hz := List.count_eq_zero.mpr (hdisj w hwx)
    simp only [MeasuredCanonicalModLayout.wires, xRSubLayout, List.count_append, List.count_cons, List.count_nil] at hz ⊢; omega
  · have hzx : pointX.count w = 0 := List.count_eq_zero.mpr hwx
    simp only [MeasuredCanonicalModLayout.wires, xRSubLayout, List.count_append, List.count_cons, List.count_nil, hzx] at h1 ⊢; omega

private theorem xRSubLayout_win_nodup :
    (xRSubLayout.high :: xRSubLayout.cin :: xRSubLayout.flag ::
      (xRSubLayout.src ++ xRSubLayout.out ++ xRSubLayout.carry)).Nodup := by
  have hcnt := List.nodup_iff_count.mp xRSubLayout_nodup
  apply List.nodup_iff_count.mpr; intro w; have := hcnt w
  simp only [MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega

theorem lowQXRSub_counts : ECDSAAdd.toffoliCount lowQXRSub = 342 ∧ ECDSAAdd.measurementCount lowQXRSub = 342 := by
  have h := windowedModRSub_counts (fk := rsubFK) (fw := rsubFW)
    xRSubLayout.src xRSubLayout.out xRSubLayout.carry xRSubLayout.high xRSubLayout.cin xRSubLayout.flag
    (by decide) (by decide) (by decide) xRSubLayout_widths.src xRSubLayout_widths.out xRSubLayout_widths.carry
  exact ⟨h.1.trans (by unfold rsubFK rsubFW; decide), h.2.trans (by unfold rsubFK rsubFW; decide)⟩

theorem lowQXRSub_slots : ECDSAAdd.Challenge.gateSlots lowQXRSub ≤ 17500 := by
  have h := windowedModRSub_slots (fk := rsubFK) (fw := rsubFW)
    xRSubLayout.src xRSubLayout.out xRSubLayout.carry xRSubLayout.high xRSubLayout.cin xRSubLayout.flag
    (by decide) (by decide) xRSubLayout_widths.src xRSubLayout_widths.out xRSubLayout_widths.carry
  exact h.trans (by unfold rsubFK rsubFW; decide)

theorem lowQXRSub_physical : GatePhysical lowQXRSub :=
  windowedModRSub_physical (fk := rsubFK) (fw := rsubFW)
    xRSubLayout.src xRSubLayout.out xRSubLayout.carry xRSubLayout.high xRSubLayout.cin xRSubLayout.flag
    xRSubLayout_win_nodup (by decide) xRSubLayout_widths.carry

theorem lowQXRSub_wires : ECDSAAdd.wires lowQXRSub ⊆ (pointX ++ cleanPool810).toFinset :=
  (windowedModRSub_wires (fk := rsubFK) (fw := rsubFW)
    xRSubLayout.src xRSubLayout.out xRSubLayout.carry xRSubLayout.high xRSubLayout.cin xRSubLayout.flag
    (by decide) (by decide) (by decide) xRSubLayout_widths.src xRSubLayout_widths.out xRSubLayout_widths.carry).trans (by
    intro w h
    simp only [xRSubLayout, List.mem_toFinset, List.mem_append, List.mem_cons] at h ⊢
    rcases h with rfl | rfl | rfl | ((h | h) | h)
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.getElem_mem _))
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.getElem_mem _))
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.getElem_mem _))
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.mem_of_mem_take h))
    · exact Or.inl h
    · exact Or.inr (cleanData793_sub_cleanPool810 (slice_mem cleanData793 256 256 h)))

private theorem p_add_sqC : ECDSAAdd.p + SquareReduction.c = 2 ^ 256 := by
  norm_num [ECDSAAdd.p, SquareReduction.c]

theorem lowQXRSub_correct (A X : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (ha : ECDSAAdd.regValue cWord s.basis = A.val)
    (hx : ECDSAAdd.regValue pointX s.basis = X.val)
    (hcl : ∀ w ∈ cleanData793, w ∉ cWord → s.basis w = false)
    (hgood : GoodWindowedRSub rsubFK rsubFW A.val X.val) :
    (ECDSAAdd.run lowQXRSub ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointX (ECDSAAdd.run lowQXRSub ms s).basis = (A - X).val ∧
    ∀ q, q ∉ pointX → (ECDSAAdd.run lowQXRSub ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hres := windowedModRSub_correct (fk := rsubFK) (fw := rsubFW)
    xRSubLayout.src xRSubLayout.out xRSubLayout.carry xRSubLayout.high xRSubLayout.cin xRSubLayout.flag
    (by decide) (by decide) (by decide) xRSubLayout_widths.src xRSubLayout_widths.out xRSubLayout_widths.carry
    xRSubLayout_win_nodup s ms (ha.symm ▸ A.val_lt) (hx.symm ▸ X.val_lt)
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 512) _ (by decide)))
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 513) _ (by decide)))
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 514) _ (by decide)))
    (fun q hq => hcl q (slice_mem cleanData793 256 256 hq) (fun hc =>
      List.disjoint_left.mp (slice_disjoint cleanData793_nodup (a := 0) (b := 256) (c := 256) (d := 256) (by decide))
        (by simpa [cWord] using hc) hq))
    (by change GoodWindowedRSub rsubFK rsubFW (ECDSAAdd.regValue cWord s.basis) (ECDSAAdd.regValue pointX s.basis); rw [ha, hx]; exact hgood)
  refine ⟨hres.1, ?_, hres.2.2⟩
  have hout : ECDSAAdd.regValue pointX (ECDSAAdd.run lowQXRSub ms s).basis = (A.val + ECDSAAdd.p - X.val) % ECDSAAdd.p := by
    have h1 := hres.2.1; change _ = (ECDSAAdd.regValue cWord s.basis + ECDSAAdd.p - ECDSAAdd.regValue pointX s.basis) % ECDSAAdd.p at h1
    rwa [ha, hx] at h1
  rw [hout]
  have hcast : ((A.val + ECDSAAdd.p - X.val : Nat) : ECDSAAdd.Fp) = A - X := by
    rw [Nat.cast_sub (by have := X.val_lt; omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [← hcast, ZMod.val_natCast]

/-! ### `lowQXRSub_correct_local` (allows `rem1, rem0` non-zero) & `lowQYRSub` (mirror on `pointY`) -/

theorem lowQXRSub_correct_local (A X : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (ha : ECDSAAdd.regValue cWord s.basis = A.val)
    (hx : ECDSAAdd.regValue pointX s.basis = X.val)
    (hcarry : ∀ q ∈ (cleanData793.drop 256).take 256, s.basis q = false)
    (h512 : s.basis (cleanData793[512]'(by rw [cleanData793_len]; decide)) = false)
    (h513 : s.basis (cleanData793[513]'(by rw [cleanData793_len]; decide)) = false)
    (h514 : s.basis (cleanData793[514]'(by rw [cleanData793_len]; decide)) = false)
    (hgood : GoodWindowedRSub rsubFK rsubFW A.val X.val) :
    (ECDSAAdd.run lowQXRSub ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointX (ECDSAAdd.run lowQXRSub ms s).basis = (A - X).val ∧
    ∀ q, q ∉ pointX → (ECDSAAdd.run lowQXRSub ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hwin_nd : (xRSubLayout.high :: xRSubLayout.cin :: xRSubLayout.flag ::
      (xRSubLayout.src ++ xRSubLayout.out ++ xRSubLayout.carry)).Nodup := by
    have hcnt := List.nodup_iff_count.mp xRSubLayout_nodup
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hres := windowedModRSub_correct (fk := rsubFK) (fw := rsubFW)
    xRSubLayout.src xRSubLayout.out xRSubLayout.carry xRSubLayout.high xRSubLayout.cin xRSubLayout.flag
    (by decide) (by decide) (by decide) xRSubLayout_widths.src xRSubLayout_widths.out xRSubLayout_widths.carry
    hwin_nd s ms (ha.symm ▸ A.val_lt) (hx.symm ▸ X.val_lt)
    h512 h513 h514 hcarry
    (by change GoodWindowedRSub rsubFK rsubFW (ECDSAAdd.regValue cWord s.basis) (ECDSAAdd.regValue pointX s.basis); rw [ha, hx]; exact hgood)
  refine ⟨hres.1, ?_, hres.2.2⟩
  have hout : ECDSAAdd.regValue pointX (ECDSAAdd.run lowQXRSub ms s).basis = (A.val + ECDSAAdd.p - X.val) % ECDSAAdd.p := by
    have h1 := hres.2.1; change _ = (ECDSAAdd.regValue cWord s.basis + ECDSAAdd.p - ECDSAAdd.regValue pointX s.basis) % ECDSAAdd.p at h1
    rwa [ha, hx] at h1
  rw [hout]
  have hcast : ((A.val + ECDSAAdd.p - X.val : Nat) : ECDSAAdd.Fp) = A - X := by
    rw [Nat.cast_sub (by have := X.val_lt; omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [← hcast, ZMod.val_natCast]

def yRSubLayout : MeasuredCanonicalModLayout where
  src := cWord
  out := pointY
  high := cleanData793[512]'(by rw [cleanData793_len]; decide)
  carry := (cleanData793.drop 256).take 256
  cin := cleanData793[513]'(by rw [cleanData793_len]; decide)
  flag := cleanData793[514]'(by rw [cleanData793_len]; decide)

def lowQYRSub : ECDSAAdd.Program :=
  windowedModRSub rsubFK rsubFW yRSubLayout.src yRSubLayout.out yRSubLayout.carry
    yRSubLayout.high yRSubLayout.cin yRSubLayout.flag

theorem yRSubLayout_widths : yRSubLayout.Widths 256 :=
  ⟨cWord_len, pointY_len, by simp [yRSubLayout, cleanData793_len]⟩

theorem yRSubLayout_win_nodup :
    (yRSubLayout.high :: yRSubLayout.cin :: yRSubLayout.flag ::
      (yRSubLayout.src ++ yRSubLayout.out ++ yRSubLayout.carry)).Nodup := by
  have hnd := cleanData793_nodup
  have h1 : (cWord ++ (cleanData793.drop 256).take 256 ++
      [cleanData793[512]'(by rw [cleanData793_len]; decide),
       cleanData793[513]'(by rw [cleanData793_len]; decide),
       cleanData793[514]'(by rw [cleanData793_len]; decide)]).Nodup := by
    have heq : cWord ++ (cleanData793.drop 256).take 256 ++
        [cleanData793[512]'(by rw [cleanData793_len]; decide),
         cleanData793[513]'(by rw [cleanData793_len]; decide),
         cleanData793[514]'(by rw [cleanData793_len]; decide)] = cleanData793.take 515 := by
      have ha : cWord ++ (cleanData793.drop 256).take 256 = cleanData793.take 512 := by
        unfold cWord; rw [← List.take_add]
      have hb : cleanData793.take 512 ++ [cleanData793[512]'(by rw [cleanData793_len]; decide)] = cleanData793.take 513 := by
        rw [← List.take_concat_get' cleanData793 512 (by rw [cleanData793_len]; decide)]
      have hc : cleanData793.take 513 ++ [cleanData793[513]'(by rw [cleanData793_len]; decide)] = cleanData793.take 514 := by
        rw [← List.take_concat_get' cleanData793 513 (by rw [cleanData793_len]; decide)]
      have hd : cleanData793.take 514 ++ [cleanData793[514]'(by rw [cleanData793_len]; decide)] = cleanData793.take 515 := by
        rw [← List.take_concat_get' cleanData793 514 (by rw [cleanData793_len]; decide)]
      rw [ha]
      have h3 : [cleanData793[512]'(by rw [cleanData793_len]; decide),
                 cleanData793[513]'(by rw [cleanData793_len]; decide),
                 cleanData793[514]'(by rw [cleanData793_len]; decide)] =
                [cleanData793[512]'(by rw [cleanData793_len]; decide)] ++
                [cleanData793[513]'(by rw [cleanData793_len]; decide)] ++
                [cleanData793[514]'(by rw [cleanData793_len]; decide)] := rfl
      rw [h3, ← List.append_assoc, ← List.append_assoc, hb, hc, hd]
    rw [heq]; exact hnd.sublist (List.take_sublist 515 _)
  have hcnt := List.nodup_iff_count.mp h1
  have hpy : pointY.Nodup := List.nodup_range'
  have hcntY := List.nodup_iff_count.mp hpy
  have hdisj : ∀ w ∈ pointY, w ∉ cWord ++ (cleanData793.drop 256).take 256 ++
      [cleanData793[512]'(by rw [cleanData793_len]; decide),
       cleanData793[513]'(by rw [cleanData793_len]; decide),
       cleanData793[514]'(by rw [cleanData793_len]; decide)] := fun w hw hm => by
    have hcd : w ∈ cleanData793 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h | h) | (rfl | rfl | rfl)
      · exact List.mem_of_mem_take h
      · exact slice_mem cleanData793 256 256 h
      · exact List.getElem_mem _
      · exact List.getElem_mem _
      · exact List.getElem_mem _
    rw [mem_cleanData793_iff] at hcd; rw [pointY, List.mem_range'_1] at hw
    rcases hcd with h | h | h | h | h <;> omega
  apply List.nodup_iff_count.mpr; intro w
  have hc1 := hcnt w; have hc2 := hcntY w
  by_cases hwy : w ∈ pointY
  · have hz := List.count_eq_zero.mpr (hdisj w hwy)
    simp only [yRSubLayout, List.count_cons, List.count_append, List.count_nil] at hz ⊢; omega
  · have hzy : pointY.count w = 0 := List.count_eq_zero.mpr hwy
    simp only [yRSubLayout, List.count_cons, List.count_append, List.count_nil, hzy] at hc1 ⊢; omega

theorem lowQYRSub_counts : ECDSAAdd.toffoliCount lowQYRSub = 342 ∧ ECDSAAdd.measurementCount lowQYRSub = 342 := by
  have h := windowedModRSub_counts (fk := rsubFK) (fw := rsubFW)
    yRSubLayout.src yRSubLayout.out yRSubLayout.carry yRSubLayout.high yRSubLayout.cin yRSubLayout.flag
    (by decide) (by decide) (by decide) yRSubLayout_widths.src yRSubLayout_widths.out yRSubLayout_widths.carry
  exact ⟨h.1.trans (by unfold rsubFK rsubFW; decide), h.2.trans (by unfold rsubFK rsubFW; decide)⟩

theorem lowQYRSub_slots : ECDSAAdd.Challenge.gateSlots lowQYRSub ≤ 17500 := by
  have h := windowedModRSub_slots (fk := rsubFK) (fw := rsubFW)
    yRSubLayout.src yRSubLayout.out yRSubLayout.carry yRSubLayout.high yRSubLayout.cin yRSubLayout.flag
    (by decide) (by decide) yRSubLayout_widths.src yRSubLayout_widths.out yRSubLayout_widths.carry
  exact h.trans (by unfold rsubFK rsubFW; decide)

theorem lowQYRSub_physical : GatePhysical lowQYRSub :=
  windowedModRSub_physical (fk := rsubFK) (fw := rsubFW)
    yRSubLayout.src yRSubLayout.out yRSubLayout.carry yRSubLayout.high yRSubLayout.cin yRSubLayout.flag
    yRSubLayout_win_nodup (by decide) yRSubLayout_widths.carry

theorem lowQYRSub_wires : ECDSAAdd.wires lowQYRSub ⊆ (pointY ++ cleanPool810).toFinset :=
  (windowedModRSub_wires (fk := rsubFK) (fw := rsubFW)
    yRSubLayout.src yRSubLayout.out yRSubLayout.carry yRSubLayout.high yRSubLayout.cin yRSubLayout.flag
    (by decide) (by decide) (by decide) yRSubLayout_widths.src yRSubLayout_widths.out yRSubLayout_widths.carry).trans (by
    intro w h
    simp only [yRSubLayout, List.mem_toFinset, List.mem_append, List.mem_cons] at h ⊢
    rcases h with rfl | rfl | rfl | ((h | h) | h)
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.getElem_mem _))
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.getElem_mem _))
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.getElem_mem _))
    · exact Or.inr (cleanData793_sub_cleanPool810 (List.mem_of_mem_take h))
    · exact Or.inl h
    · exact Or.inr (cleanData793_sub_cleanPool810 (slice_mem cleanData793 256 256 h)))

theorem lowQYRSub_correct (A Y : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (ha : ECDSAAdd.regValue cWord s.basis = A.val)
    (hy : ECDSAAdd.regValue pointY s.basis = Y.val)
    (hcl : ∀ w ∈ cleanData793, w ∉ cWord → s.basis w = false)
    (hgood : GoodWindowedRSub rsubFK rsubFW A.val Y.val) :
    (ECDSAAdd.run lowQYRSub ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointY (ECDSAAdd.run lowQYRSub ms s).basis = (A - Y).val ∧
    ∀ q, q ∉ pointY → (ECDSAAdd.run lowQYRSub ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hres := windowedModRSub_correct (fk := rsubFK) (fw := rsubFW)
    yRSubLayout.src yRSubLayout.out yRSubLayout.carry yRSubLayout.high yRSubLayout.cin yRSubLayout.flag
    (by decide) (by decide) (by decide) yRSubLayout_widths.src yRSubLayout_widths.out yRSubLayout_widths.carry
    yRSubLayout_win_nodup s ms (ha.symm ▸ A.val_lt) (hy.symm ▸ Y.val_lt)
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 512) _ (by decide)))
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 513) _ (by decide)))
    (hcl _ (List.getElem_mem _) (by simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 514) _ (by decide)))
    (fun q hq => hcl q (slice_mem cleanData793 256 256 hq) (fun hc =>
      List.disjoint_left.mp (slice_disjoint cleanData793_nodup (a := 0) (b := 256) (c := 256) (d := 256) (by decide))
        (by simpa [cWord] using hc) hq))
    (by change GoodWindowedRSub rsubFK rsubFW (ECDSAAdd.regValue cWord s.basis) (ECDSAAdd.regValue pointY s.basis); rw [ha, hy]; exact hgood)
  refine ⟨hres.1, ?_, hres.2.2⟩
  have hout : ECDSAAdd.regValue pointY (ECDSAAdd.run lowQYRSub ms s).basis = (A.val + ECDSAAdd.p - Y.val) % ECDSAAdd.p := by
    have h1 := hres.2.1; change _ = (ECDSAAdd.regValue cWord s.basis + ECDSAAdd.p - ECDSAAdd.regValue pointY s.basis) % ECDSAAdd.p at h1
    rwa [ha, hy] at h1
  rw [hout]
  have hcast : ((A.val + ECDSAAdd.p - Y.val : Nat) : ECDSAAdd.Fp) = A - Y := by
    rw [Nat.cast_sub (by have := Y.val_lt; omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  rw [← hcast, ZMod.val_natCast]

attribute [local irreducible] lowQXRSub lowQYRSub

/-! ### `lowQCondNegY`: windowed conditional modular negation of `pointY` on `ctrl` (`rsubFW - 5` Tof/Meas) -/

attribute [local irreducible] ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub

def lowQCondNegY (ctrl : Wire) : ECDSAAdd.Program :=
  ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub negFW ctrl pointY (List.range' 2 255) 258

theorem negYWin_nodup {ctrl : Nat} (hctrl : 855 ≤ ctrl ∧ ctrl < 873) :
    (ctrl :: 258 :: (pointY ++ List.range' 2 255)).Nodup := by
  simp only [pointY]
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, List.mem_range'_1, not_or]
  refine ⟨⟨show ctrl ≠ 258 by omega, by omega, by omega⟩,
          ⟨by omega, by omega⟩,
          List.nodup_range', List.nodup_range', fun a ha b hb hab => by subst hab; omega⟩

theorem lowQCondNegY_counts (ctrl : Wire) :
    ECDSAAdd.toffoliCount (lowQCondNegY ctrl) = negFW - 5 ∧
    ECDSAAdd.measurementCount (lowQCondNegY ctrl) = negFW - 5 :=
  ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub_counts negFW (by decide) (by decide)
    ctrl pointY (List.range' 2 255) 258 pointY_len (by simp)

theorem lowQCondNegY_slots (ctrl : Wire) :
    ECDSAAdd.Challenge.gateSlots (lowQCondNegY ctrl) ≤ 25000 :=
  (ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub_slots negFW (by decide)
    ctrl pointY (List.range' 2 255) 258 pointY_len).trans (by decide)

theorem lowQCondNegY_physical {ctrl : Wire} (hctrl : 855 ≤ ctrl ∧ ctrl < 873) :
    GatePhysical (lowQCondNegY ctrl) :=
  ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub_physical negFW
    ctrl pointY (List.range' 2 255) 258 (negYWin_nodup hctrl)

theorem lowQCondNegY_wires {ctrl : Wire} (hctrl : 855 ≤ ctrl ∧ ctrl < 873) :
    ECDSAAdd.wires (lowQCondNegY ctrl) ⊆ (ctrl :: (pointY ++ cleanPool810)).toFinset := by
  intro w hw
  rw [lowQCondNegY] at hw
  have h := ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub_wires negFW
    ctrl pointY (List.range' 2 255) 258 hw
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_range'_1] at h ⊢
  rcases h with rfl | rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ((mem_cleanPool810_iff 258).mpr (Or.inl ⟨by decide, by decide⟩)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((mem_cleanPool810_iff w).mpr (Or.inl ⟨by omega, by omega⟩)))

theorem lowQCondNegY_correct {ctrl : Wire} (hctrl : 855 ≤ ctrl ∧ ctrl < 873)
    (Y : ECDSAAdd.Fp) (hYnz : Y ≠ 0) (s : ECDSAAdd.State) (ms : List Bool)
    (hwin : s.basis ctrl = true → Y.val % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW)
    (hy : ECDSAAdd.regValue pointY s.basis = Y.val)
    (hcl : ∀ w ∈ cleanPool810, s.basis w = false) :
    (ECDSAAdd.run (lowQCondNegY ctrl) ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointY (ECDSAAdd.run (lowQCondNegY ctrl) ms s).basis = (if s.basis ctrl then -Y else Y).val ∧
    ∀ q, q ∉ pointY → (ECDSAAdd.run (lowQCondNegY ctrl) ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨by decide⟩
  have hYpos : 0 < Y.val := Nat.pos_of_ne_zero (fun h0 => hYnz (by rw [← ZMod.natCast_zmod_val Y, h0, Nat.cast_zero]))
  rw [lowQCondNegY]
  have hres := ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub_correct negFW (by decide) (by decide)
    ctrl pointY (List.range' 2 255) 258 pointY_len (by simp) (negYWin_nodup hctrl)
    s ms Y.val hYpos Y.val_lt hwin hy
    (hcl 258 ((mem_cleanPool810_iff 258).mpr (Or.inl ⟨by decide, by decide⟩)))
    (fun w hw => by
      simp only [List.mem_range'_1] at hw
      exact hcl w ((mem_cleanPool810_iff w).mpr (Or.inl ⟨by omega, by omega⟩)))
  refine ⟨hres.1, ?_, hres.2.1⟩
  have hout : ECDSAAdd.regValue pointY (ECDSAAdd.run (ShorECDLP.Entrant.PMFusedStep1.pmWinNegSub negFW ctrl pointY (List.range' 2 255) 258) ms s).basis =
      (if s.basis ctrl = true then ECDSAAdd.p - Y.val else Y.val) := hres.2.2
  rw [hout]
  cases s.basis ctrl
  · rfl
  · simp only [↓reduceIte]
    have hneg : (-Y).val = ECDSAAdd.p - Y.val := by
      have hcast : ((ECDSAAdd.p - Y.val : Nat) : ECDSAAdd.Fp) = -Y := by
        rw [Nat.cast_sub (le_of_lt Y.val_lt), ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
      rw [← hcast, ZMod.val_natCast_of_lt (by have := Y.val_lt; omega)]
    exact hneg.symm

/-! ## Section 3. Root-Explicit SelectSwap (`SS2R`, `SS3R`) & 256-bit `load256` (`3 * 2^(k-3) + 1,006` Tof) -/

open ShorECDLP.Entrant.WideBank8.Fast16 ShorECDLP.Entrant.WideBank8.Fast16.FastSite
open WEX

private theorem portTargets_app {n : Nat} (a b : List (LookupPort n)) :
    portTargets (a ++ b) = portTargets a ++ portTargets b := List.map_append

def clearData {n : Nat} (ps : List (LookupPort n)) : List (MeasuredClear.ClearPort n) :=
  ps.map fun p => ⟨p.ref, p.value, p.target⟩

@[simp] theorem clearData_targets {n : Nat} (ps : List (LookupPort n)) :
    (clearData ps).map MeasuredClear.ClearPort.target = portTargets ps := by
  simp [clearData, portTargets, List.map_map, Function.comp_def]

@[simp] theorem portMask_cons {n : Nat} (read : ConstantBit n → Bool) (p : LookupPort n) (ps : List (LookupPort n)) (a : Nat) :
    portMask read (p :: ps) a = if read (p.ref a) = p.value then p.target :: portMask read ps a else portMask read ps a := by
  by_cases h : read (p.ref a) = p.value <;> simp [portMask, portTargets, tableBitsMask, h]

theorem port_selected {n : Nat} (read : ConstantBit n → Bool) (ps : List (LookupPort n)) (a : Nat)
    (hn : (portTargets ps).Nodup) (p : LookupPort n) (hp : p ∈ ps) :
    decide (p.target ∈ portMask read ps a) = decide (read (p.ref a) = p.value) := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    have hnd : q.target ∉ portTargets qs ∧ (portTargets qs).Nodup := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hp with he | hp
    · subst p
      have hout : q.target ∉ portMask read qs a := fun h => hnd.1 (tableBitsMask_subset _ _ h)
      by_cases h : read (q.ref a) = q.value <;> simp [h, hout]
    · have hne : p.target ≠ q.target := by
        intro he; apply hnd.1; exact he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
      have hi := ih hnd.2 hp
      by_cases h : read (q.ref a) = q.value <;> simpa [h, hne] using hi

/-! ### Concrete 256-bit `SS2R(196) + SS3R(60)` Instances on `List.range 1355` -/

def rows1355 (k : Nat) (a : Nat) : Fin (2 ^ k) := ⟨a % 2 ^ k, Nat.mod_lt a (Nat.two_pow_pos k)⟩

def fieldPorts (k : Nat) (field : PointField) (off : Nat) (targets : List Wire)
    (hoff : off + targets.length ≤ 256) : List (LookupPort (2 ^ k)) :=
  List.ofFn (fun i : Fin targets.length => ⟨fun a => ⟨rows1355 k a, field, ⟨off + i.val, by omega⟩⟩, true, targets[i]⟩)

theorem fieldPorts_targets (k : Nat) (field : PointField) (off : Nat) (targets : List Wire)
    (hoff : off + targets.length ≤ 256) :
    portTargets (fieldPorts k field off targets hoff) = targets := by
  unfold portTargets fieldPorts
  apply List.ext_getElem
  · simp
  · intro i hi _; simp

theorem fieldPorts_length (k : Nat) (field : PointField) (off : Nat) (targets : List Wire)
    (hoff : off + targets.length ≤ 256) :
    (fieldPorts k field off targets hoff).length = targets.length := by
  have := congrArg List.length (fieldPorts_targets k field off targets hoff)
  simpa [portTargets] using this

/-! ## Section 4. `FixupSpec1355` on `List.range 1355` (`k = 16` via `fixupProgram8`, `k = 17` via `fixupProgram9`) -/

def portPhase1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) : ℂ :=
  match data, outcomes with
  | q :: qs, o :: os =>
      (if o && decide (read (q.ref a) = q.value) then -1 else 1) * portPhase1355 qs os read a
  | _, _ => 1

theorem portPhase1355_append {n : Nat} (d1 d2 : List (MeasuredClear.ClearPort n)) (o1 o2 : List Bool)
    (hl : o1.length = d1.length) (read : ConstantBit n → Bool) (a : Nat) :
    portPhase1355 (d1 ++ d2) (o1 ++ o2) read a = portPhase1355 d1 o1 read a * portPhase1355 d2 o2 read a := by
  induction d1 generalizing o1 with
  | nil => cases o1 with | nil => simp [portPhase1355] | cons _ _ => simp at hl
  | cons q qs ih =>
    cases o1 with
    | nil => simp at hl
    | cons o os => simp only [List.cons_append, portPhase1355, mul_assoc, ih os (by simpa using hl)]

theorem portPhase1355_eq_registerXPhase {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) (u : BasisState)
    (hu : ∀ q ∈ data, u q.target = decide (read (q.ref a) = q.value)) :
    portPhase1355 data outcomes read a = registerXPhase (data.map MeasuredClear.ClearPort.target) outcomes u := by
  induction data generalizing outcomes with
  | nil => simp [portPhase1355, registerXPhase]
  | cons q qs ih =>
    cases outcomes with
    | nil => simp [portPhase1355, registerXPhase]
    | cons o os =>
      simp only [List.map_cons, portPhase1355, registerXPhase, hu q List.mem_cons_self]
      rw [ih os (fun q' hq' => hu q' (List.mem_cons_of_mem _ hq'))]

theorem portPhase1355_mul_self {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) :
    portPhase1355 data outcomes read a * portPhase1355 data outcomes read a = 1 := by
  induction data generalizing outcomes with
  | nil => simp [portPhase1355]
  | cons q qs ih =>
    cases outcomes with
    | nil => simp [portPhase1355]
    | cons o os =>
      simp only [portPhase1355]
      have h1 : (if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1) *
          (if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1) = 1 := by split_ifs <;> norm_num
      calc _ = ((if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1) *
                 (if o && decide (read (q.ref a) = q.value) then (-1 : ℂ) else 1)) *
                (portPhase1355 qs os read a * portPhase1355 qs os read a) := by ring
        _ = 1 * 1 := by rw [h1, ih os]
        _ = 1 := one_mul 1

private theorem fixupFactor8_eq_portPhase1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (hl : outcomes.length = data.length)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (MeasuredClear.hotBank8 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (t : BasisState) (a : Nat) (hhot : MeasuredClear.HotClean8 hot t)
    (haddr : 256 * tree.routeLabel t + MeasuredClear.hotAddress8 low t = a)
    (hroot : t root = true) :
    MeasuredClear.fixupFactor8 data outcomes read low hot tree root t =
      portPhase1355 data outcomes read a := by
  induction data generalizing outcomes with
  | nil =>
    cases outcomes with
    | nil =>
      have h0 := MeasuredClear.fixupFactor8_loaded (List.nil : List (MeasuredClear.ClearPort n)) List.nil
        read low hot tree root paths hi hdlow hbank t (fun _ => false) hhot (by simp)
      simpa [portPhase1355, registerXPhase] using h0
    | cons _ _ => simp at hl
  | cons q qs ih =>
    cases outcomes with
    | nil => simp at hl
    | cons o os =>
      have hsp := MeasuredClear.fixupFactor8_append (q :: List.nil) qs (o :: List.nil) os rfl read low hot tree root t
      have h1 := MeasuredClear.fixupFactor8_loaded (q :: List.nil) (o :: List.nil)
        read low hot tree root paths hi hdlow hbank t (fun _ => decide (read (q.ref a) = q.value)) hhot (by
          intro p hp; simp only [List.mem_singleton] at hp; subst hp; rw [haddr, hroot, Bool.true_and])
      have h2 := ih os (by simpa using hl)
      simpa only [List.cons_append, List.nil_append, portPhase1355, registerXPhase, List.map_cons, List.map_nil, mul_one] using
        hsp.trans (congrArg₂ (· * ·) h1 h2)

private theorem fixupFactor9_eq_portPhase1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (hl : outcomes.length = data.length)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (MeasuredClear.hotBank9 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (t : BasisState) (a : Nat) (hhot : MeasuredClear.HotClean9 hot t)
    (haddr : 512 * tree.routeLabel t + MeasuredClear.hotAddress9 low t = a)
    (hroot : t root = true) :
    MeasuredClear.fixupFactor9 data outcomes read low hot tree root t =
      portPhase1355 data outcomes read a := by
  let prepared := Classical.run (MeasuredClear.hotPrepare9 low hot) t
  have hframe (w : Wire) (hw : w ∈ root :: tree.indexWires.dedup ++ paths) : prepared w = t w :=
    MeasuredClear.hotPrepare_frame9 low hot t w (fun i he =>
      List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) hw)
  have hrt : prepared root = true := (hframe root (by simp)).trans hroot
  have hroute : tree.routeLabel prepared = tree.routeLabel t :=
    tree.routeLabel_congr prepared t (fun w hw => hframe w (by simp [hw]))
  let selected : Fin 512 := ⟨MeasuredClear.hotAddress9 low t, MeasuredClear.hotAddress_bound9 low t⟩
  have hmark : ∀ i, prepared (hot i) = decide (i = selected) := fun i => by
    simpa only [Fin.ext_iff] using MeasuredClear.hotPrepare_marker9 low hot hi hdlow t hhot i
  change MeasuredClear.phaseLookupFactor (MeasuredClear.logicalPorts9 data outcomes hot) read
      MeasuredClear.boolHistory tree root prepared = portPhase1355 data outcomes read a
  unfold MeasuredClear.phaseLookupFactor
  induction data generalizing outcomes with
  | nil =>
    cases outcomes with
    | nil =>
      simp only [MeasuredClear.logicalPorts9, MeasuredClear.phasePorts9, List.zip_nil_right,
        List.flatMap_nil, MeasuredClear.recordTargets, List.filter_nil, List.filterMap_nil,
        MeasuredClear.xorPhase, List.map_nil, List.prod_nil, portPhase1355]
    | cons _ _ => simp at hl
  | cons q qs ih =>
    cases outcomes with
    | nil => simp at hl
    | cons o os =>
      rw [MeasuredClear.logicalPorts_cons9, MeasuredClear.recordTargets_append, MeasuredClear.xorPhase_append,
        MeasuredClear.phasePorts_block9 q o hot read (tree.routeLabel prepared) root prepared selected hmark,
        hrt, Bool.true_and, ih os (by simpa using hl), hroute, haddr]; rfl

/-- Generic fixup backend directly on `List.range 1342` with `q = 0, y = 1`. -/
structure FixupSpec1355 (k : Nat) (data : List (MeasuredClear.ClearPort (2 ^ k))) where
  prog : (cur : Nat) → List (Fin cur) → CatProg (2 ^ k) cur
  tof : Nat
  fin : Nat
  slots : Nat
  finish_eq : ∀ cur rs, (prog cur rs).finish = cur + fin
  removed21 : ∀ cur rs, removed 21 (prog cur rs).prog = 0
  tCount : ∀ read cur rs hh, ((prog cur rs).prog.instantiate read hh).tCount ≤ 4 * tof
  slots_le : ∀ cur rs, (prog cur rs).prog.gateSlots ≤ slots
  wires_sub : ∀ cur rs, ChallengeMigration.straightWires (prog cur rs).prog ⊆ support1342k k
  wellFormed : ∀ cur rs, (prog cur rs).prog.WellFormed
  sim : ∀ (read : ConstantBit (2 ^ k) → Bool) (os : List Bool), os.length = data.length →
    ∀ (cur : Nat) (rs : List (Fin cur)) (hh : Fin cur → Bool), rs.map hh = os →
    ∃ cs : List ℂ, List.Forall₂
      (fun b c => ∀ (a : Nat) (t : BasisState),
        tableAddressValue (bitsW k) t = a → CleanOutside1355 t →
        b.kraus (Prep yWire (ket t)) = (c * portPhase1355 data os read a) • Prep yWire (ket t))
      ((prog cur rs).prog.instantiate read hh).run cs ∧ (cs.map Complex.normSq).sum = 1

private theorem surround_X_run {n cur fin : Nat} (raw : Straight n cur fin)
    (read : ConstantBit n → Bool) (hh : Fin cur → Bool) :
    ((((CatProg.lit (n := n) (start := cur) [.X rootWire]).append
        ⟨(compileLower qWire yWire raw cur id).finish, (compileLower qWire yWire raw cur id).program⟩).append
      (CatProg.lit [.X rootWire])).prog.instantiate read hh).run =
      ((compileLower qWire yWire raw cur id).program.instantiate read hh).run.map (fun br =>
        ⟨br.history, ((Quantum.run [.X rootWire]).comp br.kraus).comp (Quantum.run [.X rootWire])⟩) := by
  have h1 : (((CatProg.lit (n := n) (start := cur) [.X rootWire]).append
        ⟨(compileLower qWire yWire raw cur id).finish, (compileLower qWire yWire raw cur id).program⟩).append
      (CatProg.lit [.X rootWire])).prog =
      ((CatProg.lit [.X rootWire]).prog.append (compileLower qWire yWire raw cur id).program).append
        (CatProg.lit [.X rootWire]).prog := rfl
  rw [h1, indep_append_run _ _ (CatProg.lit_indep _) read hh, AdaptiveCircuit.run_seq, CatProg.lit_run]
  have hleft : (((CatProg.lit (n := n) (start := cur) [.X rootWire]).prog.append
      (compileLower qWire yWire raw cur id).program).instantiate read hh).run =
      ((compileLower qWire yWire raw cur id).program.instantiate read hh).run.map (fun br =>
        ⟨br.history, br.kraus.comp (Quantum.run [.X rootWire])⟩) := by
    simp only [CatProg.lit, AndGadget.literals, List.foldr_cons, List.foldr_nil,
      Straight.append, Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.run,
      Quantum.run_singleton, List.map_map]
    rfl
  rw [hleft]
  simp only [Instrument.seq, List.flatMap_map, List.map_singleton, List.map_map, Function.comp_def]
  induction ((compileLower qWire yWire raw cur id).program.instantiate read hh).run with
  | nil => rfl
  | cons br rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.singleton_append]
    refine congrArg₂ List.cons ?_ ih
    simp only [InstrumentBranch.seq, List.append_nil]
    exact congrArg (InstrumentBranch.mk br.history) (LinearMap.comp_assoc _ _ _).symm

-- `k = 16`: 8-bit low / 8-bit high (`502` Tof, `hot8W = 873..1128`)
def low8_1355 (i : Fin 8) : Wire := 855 + i.val
def high8_16 : List Wire := List.range' 863 8
def fixPaths8_1355 : List Wire := List.range' 838 8
def fixScratch_1355 : Wire := spare1
def hot8_1355 (i : Fin 256) : Wire := 873 + i.val
def tree8_16 : UnaryActionTree := tableAddressTree high8_16 0 1

def rawFixup16 (data : List (MeasuredClear.ClearPort (2 ^ 16))) (cur : Nat) (rs : List (Fin cur)) :=
  MeasuredClear.fixupProgram8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355

def compiledFixup16 (data : List (MeasuredClear.ClearPort (2 ^ 16))) (cur : Nat) (rs : List (Fin cur)) : CatProg (2 ^ 16) cur :=
  let r := compileLower qWire yWire (rawFixup16 data cur rs) cur id
  ((CatProg.lit [.X rootWire]).append ⟨r.finish, r.program⟩).append (CatProg.lit [.X rootWire])

private theorem tree8_16_layout : tree8_16.Layout rootWire fixPaths8_1355 :=
  tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
private theorem tree8_16_nodes : tree8_16.internalNodes = 255 := by
  have h := tableAddressTree_nodes high8_16 0 1
  have hl : high8_16.length = 8 := by decide
  rw [hl] at h; unfold tree8_16; omega
private theorem tree8_16_leaves : tree8_16.leaves = 256 := by
  simpa [tree8_16, high8_16] using MeasuredClear.addressTree_leaves high8_16 0 1
private theorem tree8_16_index : tree8_16.indexWires.dedup = high8_16 :=
  tableAddressTree_index high8_16 0 1 (by decide)
private theorem hot8_1355_inj : Function.Injective hot8_1355 := fun a b h => by
  apply Fin.ext; simp only [hot8_1355] at h; dsimp only [Wire] at h; omega
private theorem low8_ne_hot8 (i : Fin 8) (j : Fin 256) : low8_1355 i ≠ hot8_1355 j := by
  have hi := i.isLt; have hj := j.isLt; simp only [low8_1355, hot8_1355]; dsimp only [Wire]; omega
private theorem hot8_disj : (MeasuredClear.hotBank8 hot8_1355).Disjoint (rootWire :: tree8_16.indexWires.dedup ++ fixPaths8_1355) := by
  rw [List.disjoint_left]; intro w hw hm; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; have hj := j.isLt
  rw [tree8_16_index] at hm
  simp only [rootWire, fixPaths8_1355, high8_16, hot8_1355, List.mem_cons, List.mem_append, List.mem_range'_1, or_assoc] at hm
  dsimp only [Wire] at hm
  rcases hm with h | h | h <;> (omega)
private theorem scratch_not_tree8 : fixScratch_1355 ∉ rootWire :: tree8_16.indexWires.dedup ++ fixPaths8_1355 := by
  rw [tree8_16_index]; decide
private theorem scratch_not_hot8 : fixScratch_1355 ∉ MeasuredClear.hotBank8 hot8_1355 := by
  intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm; simp only [hot8_1355, fixScratch_1355, spare1] at hj; dsimp only [Wire] at hj; omega
private theorem low8_high_eq_bits16 :
    [MeasuredClear.lowN8 low8_1355 0, MeasuredClear.lowN8 low8_1355 1,
     MeasuredClear.lowN8 low8_1355 2, MeasuredClear.lowN8 low8_1355 3,
     MeasuredClear.lowN8 low8_1355 4, MeasuredClear.lowN8 low8_1355 5,
     MeasuredClear.lowN8 low8_1355 6, MeasuredClear.lowN8 low8_1355 7] ++ high8_16 = bitsW 16 := by
  unfold bitsW high8_16; decide

attribute [local irreducible] rawFixup16 compiledFixup16 tree8_16

def fixupSpec16 (data : List (MeasuredClear.ClearPort (2 ^ 16))) (hlen : data.length ≤ 8192) :
    FixupSpec1355 16 data := by
  have hadd (cur : Nat) (rs : List (Fin cur)) : AndGadget.added (rawFixup16 data cur rs) = 502 := by
    rw [rawFixup16]
    have hres := MeasuredClear.fixupProgram_residue8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.fixupProgram_tCount8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355
      tree8_16_layout (fun _ => false) (fun _ => false)
    rw [tree8_16_nodes] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hwires (cur : Nat) (rs : List (Fin cur)) :
      ChallengeMigration.straightWires (rawFixup16 data cur rs) ⊆ (List.range' 2 1319).filter (· ≠ 872) := by
    let S := (List.range' 2 1319).filter (· ≠ 872)
    have hmS (w : Nat) (hlo : 2 ≤ w) (hhi : w < 1321) (hne : w ≠ 872) : w ∈ S :=
      List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hlo, by omega⟩, by simpa⟩
    rw [rawFixup16, WEX.support_agrees]
    refine MeasuredClear.fixupProgram_within8 _ _ _ _ _ _ _ _ S
      (hmS rootWire (by decide) (by decide) (by decide)) (hmS fixScratch_1355 (by decide) (by decide) (by decide))
      (fun i => hmS _ (by simp [low8_1355]; omega) (by have := i.isLt; simp [low8_1355]; omega) (by have := i.isLt; simp [low8_1355]; omega))
      (fun i => hmS _ (by simp [hot8_1355]; omega) (by have := i.isLt; simp [hot8_1355]; omega) (by have := i.isLt; simp [hot8_1355]; omega))
      (fun w hw => by
        rw [tree8_16] at hw
        have h1 : w ∈ high8_16 := (tableAddressTree_mem_index high8_16 0 1 w).mp hw
        simp only [high8_16, List.mem_range'_1] at h1; exact hmS w (by omega) (by omega) (by omega))
      (fun w hw => by simp only [fixPaths8_1355, List.mem_range'_1] at hw; exact hmS w (by omega) (by omega) (by omega))
  have hav (cur : Nat) (rs : List (Fin cur)) :
      qWire ∉ ChallengeMigration.straightWires (rawFixup16 data cur rs) ∧
      yWire ∉ ChallengeMigration.straightWires (rawFixup16 data cur rs) :=
    ⟨fun hm => by have := List.mem_range'_1.mp (List.mem_filter.mp (hwires cur rs hm)).1; simp [qWire] at this,
     fun hm => by have := List.mem_range'_1.mp (List.mem_filter.mp (hwires cur rs hm)).1; simp [yWire] at this⟩
  have hwf_raw (cur : Nat) (rs : List (Fin cur)) : (rawFixup16 data cur rs).WellFormed := by
    rw [rawFixup16]
    exact MeasuredClear.fixupProgram_wellFormed8 _ _ _ _ _ _ _ _
      tree8_16_layout hot8_1355_inj low8_ne_hot8 scratch_not_tree8 scratch_not_hot8
  exact {
    prog := compiledFixup16 data
    tof := 502
    fin := 1012
    slots := 10000000000
    finish_eq := fun cur rs => by
      rw [compiledFixup16]
      change (compileLower qWire yWire (rawFixup16 data cur rs) cur id).finish = cur + 1012
      have hfin := compileLower_finish qWire yWire (rawFixup16 data cur rs) cur id
      have ha := hadd cur rs
      have hrec : MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree8_16 rootWire fixPaths8_1355) + 255 = 510 := by
        rw [(MeasuredClear.recordUnary_counts tree8_16 rootWire fixPaths8_1355 tree8_16_layout 0).1, tree8_16_nodes]
      omega
    removed21 := fun cur rs => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [LocalFour.removed_append, LocalFour.removed_append, CatProg.lit_removed, CatProg.lit_removed,
        compileLower_removed18 qWire yWire (rawFixup16 data cur rs) cur id,
        removed18_zero_of_residue (rawFixup16 data cur rs) (by rw [rawFixup16]; exact MeasuredClear.fixupProgram_residue8 _ _ _ _ _ _ _ _)]
      rfl
    tCount := fun read cur rs hh => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [indep_append_tCount _ _ (CatProg.lit_indep _) read hh, CatProg.lit_tCount]
      have hlt : ShorECDLP.tCount [.X rootWire] = 0 := rfl
      rw [hlt, Nat.add_zero]
      have h1 : (((CatProg.lit (n := 2 ^ 16) (start := cur) [.X rootWire]).prog.append
          (compileLower qWire yWire (rawFixup16 data cur rs) cur id).program).instantiate read hh).tCount ≤
          ((CatProg.lit (n := 2 ^ 16) (start := cur) [.X rootWire]).prog.instantiate read hh).tCount + 4 * 502 :=
        YBlindingQrom.straight_append_tCount_le _ _ read hh _ _ le_rfl (fun h' => by
          have hc := compileLower_tCount qWire yWire (rawFixup16 data cur rs) cur id read h'
          have hw := ConditionalCatalyst.weight4_zero (rawFixup16 data cur rs)
            (by rw [rawFixup16]; exact MeasuredClear.fixupProgram_residue8 _ _ _ _ _ _ _ _)
          rw [hadd cur rs] at hw; exact hc.trans (le_of_eq hw))
      rw [CatProg.lit_tCount, hlt, Nat.zero_add] at h1; exact h1
    slots_le := fun cur rs => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [Straight.gateSlots_append, Straight.gateSlots_append, CatProg.lit_slots, CatProg.lit_slots]
      have hcl := compileLower_slots qWire yWire (rawFixup16 data cur rs) cur id
      have hfs := MeasuredClear.fixupProgram_slots8 data rs low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355 tree8_16_layout
      rw [tree8_16_leaves, tree8_16_nodes] at hfs
      rw [hadd cur rs] at hcl
      have hmin : min data.length rs.length ≤ 8192 := (Nat.min_le_left _ _).trans hlen
      simp only [rawFixup16, List.length_cons, List.length_nil] at hcl ⊢; omega
    wires_sub := fun cur rs => by
      have hx : circuitWires [.X rootWire] ⊆ support1342k 16 := by
        intro w hw; simp [circuitWires, gateWires, rootWire] at hw; subst hw
        exact (mem_support1342k_iff 16 836).mpr ⟨by decide, fun _ => by decide⟩
      rw [compiledFixup16]; dsimp only [CatProg.append]
      rw [straightWires_append, straightWires_append, CatProg.lit_wires, CatProg.lit_wires]
      refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨hx, ?_⟩, hx⟩
      exact compileLower_straightWires qWire yWire (rawFixup16 data cur rs) (support1342k 16)
        (fun w hw => by
          have hf := List.mem_filter.mp (hwires cur rs hw)
          have hr := List.mem_range'_1.mp hf.1
          have hne : w ≠ 872 := by simpa using hf.2
          exact (mem_support1342k_iff 16 w).mpr ⟨by omega, fun _ => hne⟩)
        (qWire_mem_support1342k 16) (yWire_mem_support1342k 16) cur id
    wellFormed := fun cur rs => by
      rw [compiledFixup16]; dsimp only [CatProg.append]
      exact straight_append_wellFormed _ _
        (straight_append_wellFormed _ _ (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
          (compileLower_wellFormed qWire yWire (rawFixup16 data cur rs) cur id
            (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
            (by decide) (hwf_raw cur rs)))
        (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
    sim := fun read os ho cur rs hh hrs => by
      obtain ⟨cs0, al0, m0⟩ := MeasuredClear.fixupSource_coherent8 data os read low8_1355 hot8_1355 tree8_16
        rootWire fixScratch_1355 fixPaths8_1355 tree8_16_layout hot8_1355_inj low8_ne_hot8 hot8_disj scratch_not_tree8 scratch_not_hot8
      have hrun : ((rawFixup16 data cur rs).instantiate read hh).run =
          (MeasuredClear.fixupSource8 data os read low8_1355 hot8_1355 tree8_16 rootWire fixScratch_1355 fixPaths8_1355).run := by
        rw [rawFixup16, ← hrs]; exact MeasuredClear.fixupProgram_run8 _ _ _ _ _ _ _ _ _ _
      rw [← hrun] at al0
      obtain ⟨cs', al', m'⟩ := compileLower_lift_raw qWire yWire (rawFixup16 data cur rs) cur id read hh hh (fun _ => rfl)
        (hwf_raw cur rs) (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
        (by decide) _ cs0 al0
      refine ⟨cs', ?_, m'.trans m0⟩
      rw [compiledFixup16, surround_X_run (rawFixup16 data cur rs) read hh, List.forall₂_map_left_iff]
      refine al'.imp (fun b' c' ⟨b, c, α, hb, hc', hlift⟩ a t ha hcl => ?_)
      have hrt0 : t rootWire = false := hcl rootWire (by decide) (by decide) (by decide)
      let t1 : BasisState := t[rootWire ↦ true]
      have ht1_q : t1 qWire = false := by simp [t1, upd, rootWire, qWire, hcl 0 (by decide) (by decide) (by decide)]
      have ht1_y : t1 yWire = false := by simp [t1, upd, rootWire, yWire, hcl 1 (by decide) (by decide) (by decide)]
      have ht1_hot : MeasuredClear.HotClean8 hot8_1355 t1 := fun i => by
        have hi := i.isLt
        simp [t1, upd, hot8_1355, rootWire, show 873 + i.val ≠ 836 by omega,
          hcl (873 + i.val) (by omega) (by omega) (by omega)]
      have ht1_paths : Clean fixPaths8_1355 t1 := fun (w : Nat) hw => by
        simp only [fixPaths8_1355, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega, hcl w (by omega) (by omega) (by omega)]
      have ht1_addr : 256 * tree8_16.routeLabel t1 + MeasuredClear.hotAddress8 low8_1355 t1 = a := by
        rw [tree8_16, MeasuredClear.splitAddress_value8 low8_1355 high8_16 t1, low8_high_eq_bits16, ← ha]
        apply WEX.tableAddressValue_congr; intro (w : Nat) hw
        simp only [bitsW, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega]
      have hfac := fixupFactor8_eq_portPhase1355 data os ho read low8_1355 hot8_1355 tree8_16 rootWire fixPaths8_1355
        hot8_1355_inj low8_ne_hot8 hot8_disj t1 a ht1_hot ht1_addr (by simp [t1, upd])
      have hx1 : Quantum.run [.X rootWire] (Prep yWire (ket t)) = Prep yWire (ket t1) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket, hrt0]; rfl
      have hx2 : Quantum.run [.X rootWire] (Prep yWire (ket t1)) = Prep yWire (ket t) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket]
        have ht1r : t1 rootWire = true := by simp [t1, upd]
        rw [ht1r]; apply congrArg (Prep yWire); apply congrArg ket; funext w
        by_cases hw : w = rootWire
        · subst hw; simp [t1, upd, hrt0]
        · simp [t1, upd, hw]
      dsimp only; simp only [LinearMap.comp_apply]
      rw [hx1, hlift (ket t1) (supportedOn_ket _ t1 ⟨ht1_q, ht1_y⟩), hb t1 ⟨ht1_hot, ht1_paths⟩,
        MeasuredClear.basisIdeal_ket, id_eq, hfac, map_smul, map_smul, map_smul, map_smul, map_smul, hx2, smul_smul, smul_smul, hc']
  }

-- `k = 17`: 9-bit low / 8-bit high (`757` Tof, `hot9_1355`: `873..1322` (450) + `519..579` (61) + `{2}` (1) = 512 wires!)
def low9_1355 (i : Fin 9) : Wire := 855 + i.val
def high9_17 : List Wire := List.range' 864 8
def fixPaths9_1355 : List Wire := List.range' 838 8
def hot9_1355 (i : Fin 512) : Wire :=
  if i.val < 448 then 873 + i.val else if i.val < 509 then 519 + (i.val - 448) else 2 + (i.val - 509)
def tree9_17 : UnaryActionTree := tableAddressTree high9_17 0 1

def rawFixup17 (data : List (MeasuredClear.ClearPort (2 ^ 17))) (cur : Nat) (rs : List (Fin cur)) :=
  MeasuredClear.fixupProgram9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355

def compiledFixup17 (data : List (MeasuredClear.ClearPort (2 ^ 17))) (cur : Nat) (rs : List (Fin cur)) : CatProg (2 ^ 17) cur :=
  let r := compileLower qWire yWire (rawFixup17 data cur rs) cur id
  ((CatProg.lit [.X rootWire]).append ⟨r.finish, r.program⟩).append (CatProg.lit [.X rootWire])

private theorem tree9_17_layout : tree9_17.Layout rootWire fixPaths9_1355 :=
  tableAddressTree_layout _ _ _ 0 1 (by decide) (by decide)
private theorem tree9_17_nodes : tree9_17.internalNodes = 255 := by
  have h := tableAddressTree_nodes high9_17 0 1
  have hl : high9_17.length = 8 := by decide
  rw [hl] at h; unfold tree9_17; omega
private theorem tree9_17_leaves : tree9_17.leaves = 256 := by
  simpa [tree9_17, high9_17] using MeasuredClear.addressTree_leaves high9_17 0 1
private theorem tree9_17_index : tree9_17.indexWires.dedup = high9_17 :=
  tableAddressTree_index high9_17 0 1 (by decide)
private theorem hot9_1355_inj : Function.Injective hot9_1355 := fun a b h => by
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext; simp only [hot9_1355] at h; dsimp only [Wire] at h; split_ifs at h <;> (omega)
private theorem low9_ne_hot9 (i : Fin 9) (j : Fin 512) : low9_1355 i ≠ hot9_1355 j := by
  have hi := i.isLt; have hj := j.isLt; simp only [low9_1355, hot9_1355]; dsimp only [Wire]; split_ifs <;> (omega)
private theorem hot9_disj : (MeasuredClear.hotBank9 hot9_1355).Disjoint (rootWire :: tree9_17.indexWires.dedup ++ fixPaths9_1355) := by
  rw [List.disjoint_left]; intro w hw hm; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; have hj := j.isLt
  rw [tree9_17_index] at hm
  simp only [rootWire, fixPaths9_1355, high9_17, hot9_1355, List.mem_cons, List.mem_append, List.mem_range'_1, or_assoc] at hm
  dsimp only [Wire] at hm
  split_ifs at hm <;> (rcases hm with h | h | h <;> (omega))
private theorem scratch_not_tree9 : fixScratch_1355 ∉ rootWire :: tree9_17.indexWires.dedup ++ fixPaths9_1355 := by
  rw [tree9_17_index]; decide
private theorem scratch_not_hot9 : fixScratch_1355 ∉ MeasuredClear.hotBank9 hot9_1355 := by
  intro hm; obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm; have := j.isLt
  simp only [hot9_1355, fixScratch_1355, spare1] at hj; dsimp only [Wire] at hj; split_ifs at hj <;> (omega)
private theorem low9_high_eq_bits17 :
    [MeasuredClear.lowN9 low9_1355 0, MeasuredClear.lowN9 low9_1355 1,
     MeasuredClear.lowN9 low9_1355 2, MeasuredClear.lowN9 low9_1355 3,
     MeasuredClear.lowN9 low9_1355 4, MeasuredClear.lowN9 low9_1355 5,
     MeasuredClear.lowN9 low9_1355 6, MeasuredClear.lowN9 low9_1355 7,
     MeasuredClear.lowN9 low9_1355 8] ++ high9_17 = bitsW 17 := by
  unfold bitsW high9_17; decide

attribute [local irreducible] rawFixup17 compiledFixup17 tree9_17

def fixupSpec17 (data : List (MeasuredClear.ClearPort (2 ^ 17))) (hlen : data.length ≤ 8192) :
    FixupSpec1355 17 data := by
  have hadd (cur : Nat) (rs : List (Fin cur)) : AndGadget.added (rawFixup17 data cur rs) = 757 := by
    rw [rawFixup17]
    have hres := MeasuredClear.fixupProgram_residue9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355
    have he := WEXCredit.exact_t _ hres (fun _ => false) (fun _ => false)
    have ht := MeasuredClear.fixupProgram_tCount9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355
      tree9_17_layout (fun _ => false) (fun _ => false)
    rw [tree9_17_nodes] at ht
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)
  have hwires (cur : Nat) (rs : List (Fin cur)) :
      ChallengeMigration.straightWires (rawFixup17 data cur rs) ⊆ List.range' 2 1319 := by
    let S := List.range' 2 1319
    have hmS (w : Nat) (hlo : 2 ≤ w) (hhi : w < 1321) : w ∈ S := List.mem_range'_1.mpr ⟨hlo, by omega⟩
    rw [rawFixup17, WEX.support_agrees]
    refine MeasuredClear.fixupProgram_within9 _ _ _ _ _ _ _ _ S
      (hmS rootWire (by decide) (by decide)) (hmS fixScratch_1355 (by decide) (by decide))
      (fun i => hmS _ (by simp [low9_1355]; omega) (by have := i.isLt; simp [low9_1355]; omega))
      (fun i => hmS _ (by simp [hot9_1355]; split_ifs <;> omega) (by have := i.isLt; simp [hot9_1355]; split_ifs <;> omega))
      (fun w hw => by
        rw [tree9_17] at hw
        have h1 : w ∈ high9_17 := (tableAddressTree_mem_index high9_17 0 1 w).mp hw
        simp only [high9_17, List.mem_range'_1] at h1; exact hmS w (by omega) (by omega))
      (fun w hw => by simp only [fixPaths9_1355, List.mem_range'_1] at hw; exact hmS w (by omega) (by omega))
  have hav (cur : Nat) (rs : List (Fin cur)) :
      qWire ∉ ChallengeMigration.straightWires (rawFixup17 data cur rs) ∧
      yWire ∉ ChallengeMigration.straightWires (rawFixup17 data cur rs) :=
    ⟨fun hm => by have := List.mem_range'_1.mp (hwires cur rs hm); simp [qWire] at this,
     fun hm => by have := List.mem_range'_1.mp (hwires cur rs hm); simp [yWire] at this⟩
  have hwf_raw (cur : Nat) (rs : List (Fin cur)) : (rawFixup17 data cur rs).WellFormed := by
    rw [rawFixup17]
    exact MeasuredClear.fixupProgram_wellFormed9 _ _ _ _ _ _ _ _
      tree9_17_layout hot9_1355_inj low9_ne_hot9 scratch_not_tree9 scratch_not_hot9
  exact {
    prog := compiledFixup17 data
    tof := 757
    fin := 1523
    slots := 20000000000
    finish_eq := fun cur rs => by
      rw [compiledFixup17]
      change (compileLower qWire yWire (rawFixup17 data cur rs) cur id).finish = cur + 1523
      have hfin := compileLower_finish qWire yWire (rawFixup17 data cur rs) cur id
      have ha := hadd cur rs
      have hrec : MeasuredClear.recordMeasurements (MeasuredClear.recordUnaryOps tree9_17 rootWire fixPaths9_1355) + 511 = 766 := by
        rw [(MeasuredClear.recordUnary_counts tree9_17 rootWire fixPaths9_1355 tree9_17_layout 0).1, tree9_17_nodes]
      omega
    removed21 := fun cur rs => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [LocalFour.removed_append, LocalFour.removed_append, CatProg.lit_removed, CatProg.lit_removed,
        compileLower_removed18 qWire yWire (rawFixup17 data cur rs) cur id,
        removed18_zero_of_residue (rawFixup17 data cur rs) (by rw [rawFixup17]; exact MeasuredClear.fixupProgram_residue9 _ _ _ _ _ _ _ _)]
      rfl
    tCount := fun read cur rs hh => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [indep_append_tCount _ _ (CatProg.lit_indep _) read hh, CatProg.lit_tCount]
      have hlt : ShorECDLP.tCount [.X rootWire] = 0 := rfl
      rw [hlt, Nat.add_zero]
      have h1 : (((CatProg.lit (n := 2 ^ 17) (start := cur) [.X rootWire]).prog.append
          (compileLower qWire yWire (rawFixup17 data cur rs) cur id).program).instantiate read hh).tCount ≤
          ((CatProg.lit (n := 2 ^ 17) (start := cur) [.X rootWire]).prog.instantiate read hh).tCount + 4 * 757 :=
        YBlindingQrom.straight_append_tCount_le _ _ read hh _ _ le_rfl (fun h' => by
          have hc := compileLower_tCount qWire yWire (rawFixup17 data cur rs) cur id read h'
          have hw := ConditionalCatalyst.weight4_zero (rawFixup17 data cur rs)
            (by rw [rawFixup17]; exact MeasuredClear.fixupProgram_residue9 _ _ _ _ _ _ _ _)
          rw [hadd cur rs] at hw; exact hc.trans (le_of_eq hw))
      rw [CatProg.lit_tCount, hlt, Nat.zero_add] at h1; exact h1
    slots_le := fun cur rs => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [Straight.gateSlots_append, Straight.gateSlots_append, CatProg.lit_slots, CatProg.lit_slots]
      have hcl := compileLower_slots qWire yWire (rawFixup17 data cur rs) cur id
      have hfs := MeasuredClear.fixupProgram_slots9 data rs low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355 tree9_17_layout
      rw [tree9_17_leaves, tree9_17_nodes] at hfs
      rw [hadd cur rs] at hcl
      have hmin : min data.length rs.length ≤ 8192 := (Nat.min_le_left _ _).trans hlen
      simp only [rawFixup17, List.length_cons, List.length_nil] at hcl ⊢; omega
    wires_sub := fun cur rs => by
      have hx : circuitWires [.X rootWire] ⊆ support1342 := by
        intro w hw; simp [circuitWires, gateWires, rootWire] at hw; subst hw; exact List.mem_range.mpr (by decide)
      rw [compiledFixup17]; dsimp only [CatProg.append]
      rw [straightWires_append, straightWires_append, CatProg.lit_wires, CatProg.lit_wires]
      refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨hx, ?_⟩, hx⟩
      exact compileLower_straightWires qWire yWire (rawFixup17 data cur rs) support1342
        (fun w hw => List.mem_range.mpr (by have := List.mem_range'_1.mp (hwires cur rs hw); omega))
        (List.mem_range.mpr (by decide)) (List.mem_range.mpr (by decide)) cur id
    wellFormed := fun cur rs => by
      rw [compiledFixup17]; dsimp only [CatProg.append]
      exact straight_append_wellFormed _ _
        (straight_append_wellFormed _ _ (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
          (compileLower_wellFormed qWire yWire (rawFixup17 data cur rs) cur id
            (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
            (by decide) (hwf_raw cur rs)))
        (CatProg.lit_wellFormed [.X rootWire] (by simp [CircuitWellFormed, Gate.WellFormed]))
    sim := fun read os ho cur rs hh hrs => by
      obtain ⟨cs0, al0, m0⟩ := MeasuredClear.fixupSource_coherent9 data os read low9_1355 hot9_1355 tree9_17
        rootWire fixScratch_1355 fixPaths9_1355 tree9_17_layout hot9_1355_inj low9_ne_hot9 hot9_disj scratch_not_tree9 scratch_not_hot9
      have hrun : ((rawFixup17 data cur rs).instantiate read hh).run =
          (MeasuredClear.fixupSource9 data os read low9_1355 hot9_1355 tree9_17 rootWire fixScratch_1355 fixPaths9_1355).run := by
        rw [rawFixup17, ← hrs]; exact MeasuredClear.fixupProgram_run9 _ _ _ _ _ _ _ _ _ _
      rw [← hrun] at al0
      obtain ⟨cs', al', m'⟩ := compileLower_lift_raw qWire yWire (rawFixup17 data cur rs) cur id read hh hh (fun _ => rfl)
        (hwf_raw cur rs) (fresh_of_not_mem_straightWires _ _ (hav cur rs).1) (fresh_of_not_mem_straightWires _ _ (hav cur rs).2)
        (by decide) _ cs0 al0
      refine ⟨cs', ?_, m'.trans m0⟩
      rw [compiledFixup17, surround_X_run (rawFixup17 data cur rs) read hh, List.forall₂_map_left_iff]
      refine al'.imp (fun b' c' ⟨b, c, α, hb, hc', hlift⟩ a t ha hcl => ?_)
      have hrt0 : t rootWire = false := hcl rootWire (by decide) (by decide) (by decide)
      let t1 : BasisState := t[rootWire ↦ true]
      have ht1_q : t1 qWire = false := by simp [t1, upd, rootWire, qWire, hcl 0 (by decide) (by decide) (by decide)]
      have ht1_y : t1 yWire = false := by simp [t1, upd, rootWire, yWire, hcl 1 (by decide) (by decide) (by decide)]
      have ht1_hot : MeasuredClear.HotClean9 hot9_1355 t1 := fun i => by
        have hi := i.isLt
        simp only [hot9_1355, t1, upd, rootWire]
        by_cases hlt : i.val < 448
        · rw [if_pos hlt, if_neg (show 873 + i.val ≠ 836 by omega)]
          exact hcl (873 + i.val) (by omega) (by omega) (by omega)
        · rw [if_neg hlt]
          by_cases hlt2 : i.val < 509
          · rw [if_pos hlt2, if_neg (show 519 + (i.val - 448) ≠ 836 by omega)]
            exact hcl (519 + (i.val - 448)) (by omega) (by omega) (by omega)
          · rw [if_neg hlt2, if_neg (show 2 + (i.val - 509) ≠ 836 by omega)]
            exact hcl (2 + (i.val - 509)) (by omega) (by omega) (by omega)
      have ht1_paths : Clean fixPaths9_1355 t1 := fun (w : Nat) hw => by
        simp only [fixPaths9_1355, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega, hcl w (by omega) (by omega) (by omega)]
      have ht1_addr : 512 * tree9_17.routeLabel t1 + MeasuredClear.hotAddress9 low9_1355 t1 = a := by
        rw [tree9_17, MeasuredClear.splitAddress_value9 low9_1355 high9_17 t1, low9_high_eq_bits17, ← ha]
        apply WEX.tableAddressValue_congr; intro (w : Nat) hw
        simp only [bitsW, List.mem_range'_1] at hw
        simp [t1, upd, rootWire, show w ≠ 836 by omega]
      have hfac := fixupFactor9_eq_portPhase1355 data os ho read low9_1355 hot9_1355 tree9_17 rootWire fixPaths9_1355
        hot9_1355_inj low9_ne_hot9 hot9_disj t1 a ht1_hot ht1_addr (by simp [t1, upd])
      have hx1 : Quantum.run [.X rootWire] (Prep yWire (ket t)) = Prep yWire (ket t1) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket, hrt0]; rfl
      have hx2 : Quantum.run [.X rootWire] (Prep yWire (ket t1)) = Prep yWire (ket t) := by
        rw [prep_circuit yWire ([.X rootWire] : Circuit) (by decide), Quantum.run_singleton, applyGate_X_ket]
        have ht1r : t1 rootWire = true := by simp [t1, upd]
        rw [ht1r]; apply congrArg (Prep yWire); apply congrArg ket; funext w
        by_cases hw : w = rootWire
        · subst hw; simp [t1, upd, hrt0]
        · simp [t1, upd, hw]
      dsimp only; simp only [LinearMap.comp_apply]
      rw [hx1, hlift (ket t1) (supportedOn_ket _ t1 ⟨ht1_q, ht1_y⟩), hb t1 ⟨ht1_hot, ht1_paths⟩,
        MeasuredClear.basisIdeal_ket, id_eq, hfac, map_smul, map_smul, map_smul, map_smul, map_smul, hx2, smul_smul, smul_smul, hc']
  }

end
end ShorECDLP.Entrant.LowQPeripherals
end MergePart_LowQPeripherals

section MergePart_BodyWindow
namespace ShorECDLP.Entrant.BodyWindow
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
open ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.AnfQromAndBooth7
open ShorECDLP.Entrant.PMFusedWalk
open ShorECDLP.Entrant.PMFusedStep1 (oddLiftNat oddLiftNat_odd)
open ShorECDLP.Entrant.SQCSTRKOpt
open ShorECDLP.Entrant.LowQPeripherals
open ShorECDLP.Entrant.WideBank8.Fast16 ShorECDLP.Entrant.WideBank8.Fast16.FastSite
open WEX
open scoped Classical
noncomputable section
attribute [local instance 10] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] clVecVal lowQCondNegY lowQXRSub lowQYRSub YBlindingEndToEnd.windowedModRSub
  YBlindingQrom.xMeasureReg yBlindDivPreV4 yBlindMulPostV3 yBlindExactRSub fourierOutcomes
  pmDiv460 pmMul460 pmDiv460_17 pmMul460_17 sqcStrkCoreSubOpt yBlindDivPreV4Len yBlindMulPostV3Len exactRSubMeas

local instance : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
local instance : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
local instance : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩

private abbrev pointX : List Wire := LowQPeripherals.pointX
private abbrev pointY : List Wire := LowQPeripherals.pointY

private theorem regValue_eq_iff_basis_eq (ws : List Wire) (hnd : ws.Nodup)
    (s1 s2 : BasisState) (h : ECDSAAdd.regValue ws s1 = ECDSAAdd.regValue ws s2) :
    ∀ w ∈ ws, s1 w = s2 w := by
  induction ws with
  | nil => intro w hw; simp at hw
  | cons a as ih =>
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    rw [ecdsa_regValue_cons, ecdsa_regValue_cons] at h
    have hbit : s1 a = s2 a := by
      cases ha1 : s1 a <;> cases ha2 : s2 a <;> rw [ha1, ha2] at h <;> simp [Bool.toNat] at h <;> try rfl
      · omega
      · omega
    have hrest : ECDSAAdd.regValue as s1 = ECDSAAdd.regValue as s2 := by
      cases h1 : s1 a <;> rw [h1, ← hbit, h1] at h <;> simp [Bool.toNat] at h <;> omega
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
    · exact hbit
    · exact ih hnd' hrest w hw'

private theorem zeroBasisState_valid : Secp256k1ZeroAllowedInputValid zeroBasisState := by
  have hbw0 : ∀ (l : List Wire), boolWordToNat (wireValues l zeroBasisState) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ tl ih =>
      simp only [wireValues, List.map_cons, zeroBasisState, boolWordToNat]
      change 0 + 2 * boolWordToNat (wireValues tl zeroBasisState) = 0
      rw [ih]
  exact ⟨fun _ _ => rfl, rfl, by rw [hbw0]; exact p_pos, by rw [hbw0]; exact p_pos⟩

/-! ## Section 1. Global Wire Injection `pmToPhys` & Renamed `pmDivPhys` / `pmMulPhys` (`32, 32, 66`) -/

def pmYReg : List Wire := List.range' 2000 256
def pmIsEven : Wire := 2300

theorem pmYReg_len : pmYReg.length = 256 := List.length_range'
theorem pmYReg_nodup : pmYReg.Nodup := List.nodup_range'

private theorem mem_pool1065_iff (w : Nat) :
    w ∈ pool1065 ↔ (16 ≤ w ∧ w < 290) ∨ (786 ≤ w ∧ w < 1300) ∨ (1556 ≤ w ∧ w < 1813) := by
  simp only [pool1065, List.mem_map, mem_pool1065K_iff, inPool1065K, MappedCompressed.base,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases hk with (hk | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · intro hw
    refine ⟨w - 16, ?_, by omega⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr ⟨by omega, by omega⟩

private theorem mem_pmXReg_iff (w : Nat) :
    w ∈ pmXReg ↔ 786 ≤ w ∧ w < 1042 := by
  simp only [pmXReg, wireBlock, List.mem_map, List.mem_range'_1, MappedCompressed.base]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨w - 16, ⟨by omega, by omega⟩, by omega⟩

theorem pmYReg_disj_pool1065 : ∀ w ∈ pmYReg, w ∉ pool1065 := fun w hw hp => by
  rw [pmYReg, List.mem_range'_1] at hw
  rw [mem_pool1065_iff] at hp
  rcases hp with h | h | h <;> omega

theorem pmIsEven_not_pool1065 : pmIsEven ∉ pool1065 := fun hp => by
  rw [pmIsEven, mem_pool1065_iff] at hp
  rcases hp with h | h | h <;> omega

theorem pmIsEven_not_pmYReg : pmIsEven ∉ pmYReg := fun hy => by
  rw [pmIsEven, pmYReg, List.mem_range'_1] at hy; omega

private theorem mem_pool1044_iff (w : Nat) :
    w ∈ pool1044 ↔ (16 ≤ w ∧ w < 289) ∨ (786 ≤ w ∧ w < 1300) ∨ (1556 ≤ w ∧ w < 1813) := by
  simp only [pool1044, List.mem_map, mem_pool1044K_iff, inPool1044K, MappedCompressed.base,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases hk with (hk | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · intro hw
    refine ⟨w - 16, ?_, by omega⟩
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl (by omega))
    · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr ⟨by omega, by omega⟩

/-- Globally injective piecewise-linear wire map placing `pmXReg ↦ pointX`, `pmYReg ↦ pointY`,
    `(pool1044 \ pmXReg) ∪ {pmIsEven} ↦ cleanPool810` (`789` wires inside `List.range 1321`),
    and `base 273 = 289 ↦ 872` (idle bank wire `872` in `k = 16` windows!). -/
def pmToPhys (w : Nat) : Nat :=
  if 786 ≤ w ∧ w < 1042 then w - 523
  else if 2000 ≤ w ∧ w < 2256 then w - 1420
  else if 16 ≤ w ∧ w < 277 then w - 14
  else if 277 ≤ w ∧ w < 289 then w + 242
  else if w = 289 then 872
  else if 1042 ≤ w ∧ w < 1090 then w - 510
  else if 1090 ≤ w ∧ w < 1109 then w - 254
  else if 1109 ≤ w ∧ w < 1300 then w - 236
  else if 1556 ≤ w ∧ w < 1813 then w - 492
  else if w = 2300 then 531
  else w + 3000

def physToPm (u : Nat) : Nat :=
  if 263 ≤ u ∧ u < 519 then u + 523
  else if 580 ≤ u ∧ u < 836 then u + 1420
  else if 2 ≤ u ∧ u < 263 then u + 14
  else if 519 ≤ u ∧ u < 531 then u - 242
  else if u = 531 then 2300
  else if 532 ≤ u ∧ u < 580 then u + 510
  else if 836 ≤ u ∧ u < 855 then u + 254
  else if u = 872 then 289
  else if 873 ≤ u ∧ u < 1064 then u + 236
  else if 1064 ≤ u ∧ u < 1321 then u + 492
  else u - 3000

theorem physToPm_pmToPhys (w : Nat) : physToPm (pmToPhys w) = w := by
  by_cases hlt : w < 2305
  · exact (by decide +kernel : ∀ u < 2305, physToPm (pmToPhys u) = u) w hlt
  · have hp : pmToPhys w = w + 3000 := by
      unfold pmToPhys
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hp]; unfold physToPm
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    omega

theorem pmToPhys_injective : Function.Injective pmToPhys := fun a b h => by
  have := congrArg physToPm h
  rwa [physToPm_pmToPhys, physToPm_pmToPhys] at this

theorem pmToPhys_pmXReg : pmXReg.map pmToPhys = pointX := by
  apply List.ext_getElem
  · simp [pmXReg_len, pointX_len]
  · intro i h1 h2
    have hi : i < 256 := by simpa [pointX_len] using h2
    simp only [List.getElem_map, pmXReg, wireBlock, MappedCompressed.base,
      pointX, LowQPeripherals.pointX, List.getElem_range']
    unfold pmToPhys
    rw [if_pos (by omega)]; omega

theorem pmToPhys_pmYReg : pmYReg.map pmToPhys = pointY := by
  apply List.ext_getElem
  · simp [pmYReg_len, pointY_len]
  · intro i h1 h2
    have hi : i < 256 := by simpa [pointY_len] using h2
    simp only [List.getElem_map, pmYReg, pointY, LowQPeripherals.pointY, List.getElem_range']
    unfold pmToPhys
    rw [if_neg (by omega), if_pos (by omega)]; omega

theorem pmToPhys_clean_17 (w : Nat) (hm : w ∈ pmIsEven :: pool1044) (hnx : w ∉ pmXReg) :
    pmToPhys w ∈ cleanPool810 := by
  rw [mem_cleanPool810_iff]
  simp only [List.mem_cons, pmIsEven, mem_pool1044_iff] at hm
  rw [mem_pmXReg_iff] at hnx
  unfold pmToPhys
  rcases hm with rfl | h | h | h
  · exact Or.inr (Or.inl (by decide))
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem pmToPhys_clean_16 (w : Nat) (hm : w ∈ pmIsEven :: pool1065) (hnx : w ∉ pmXReg) :
    pmToPhys w = 872 ∨ pmToPhys w ∈ cleanPool810 := by
  by_cases h289 : w = 289
  · subst h289; exact Or.inl (by decide)
  · right
    apply pmToPhys_clean_17 w _ hnx
    simp only [List.mem_cons, pmIsEven, mem_pool1065_iff, mem_pool1044_iff] at hm ⊢
    rcases hm with rfl | h | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem pmToPhys_mem_xyPool_17 (w : Nat) (hw : w ∈ pmIsEven :: (pool1044 ++ pmYReg)) :
    pmToPhys w ∈ pointX ++ pointY ++ cleanPool810 := by
  simp only [List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | hp | hy
  · exact List.mem_append_right _ (pmToPhys_clean_17 pmIsEven List.mem_cons_self (by rw [pmIsEven, mem_pmXReg_iff]; omega))
  · by_cases hx : w ∈ pmXReg
    · exact List.mem_append_left _ (List.mem_append_left _ (pmToPhys_pmXReg ▸ List.mem_map_of_mem hx))
    · exact List.mem_append_right _ (pmToPhys_clean_17 w (List.mem_cons_of_mem _ hp) hx)
  · exact List.mem_append_left _ (List.mem_append_right _ (pmToPhys_pmYReg ▸ List.mem_map_of_mem hy))

theorem pmToPhys_mem_xyPool_16 (w : Nat) (hw : w ∈ pmIsEven :: (pool1065 ++ pmYReg)) :
    pmToPhys w ∈ 872 :: (pointX ++ pointY ++ cleanPool810) := by
  simp only [List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | hp | hy
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (pmToPhys_clean_17 pmIsEven List.mem_cons_self (by rw [pmIsEven, mem_pmXReg_iff]; omega)))
  · by_cases hx : w ∈ pmXReg
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (pmToPhys_pmXReg ▸ List.mem_map_of_mem hx)))
    · rcases pmToPhys_clean_16 w (List.mem_cons_of_mem _ hp) hx with h872 | hcl
      · rw [h872]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hcl)
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (pmToPhys_pmYReg ▸ List.mem_map_of_mem hy)))

/-- Helper: `renameProgram` preserves `gateSlots` exactly. -/
private theorem renameProgram_gateSlots (f : Wire → Wire) (p : ECDSAAdd.Program) :
    ECDSAAdd.Challenge.gateSlots (ECDSAAdd.renameProgram f p) = ECDSAAdd.Challenge.gateSlots p := by
  induction p with
  | nil => rfl
  | cons i ps ih =>
    have hi : ECDSAAdd.Challenge.instructionSlots (ECDSAAdd.renameInstr f i) =
        ECDSAAdd.Challenge.instructionSlots i := by
      cases i <;> simp [ECDSAAdd.renameInstr, ECDSAAdd.Challenge.instructionSlots]
    simp only [ECDSAAdd.renameProgram, List.map_cons, ECDSAAdd.Challenge.gateSlots, List.sum_cons, hi]
    exact congrArg (ECDSAAdd.Challenge.instructionSlots i + ·) ih

/-- Helper: injective `renameProgram` preserves `GatePhysical`. -/
private theorem renameProgram_physical (f : Wire → Wire) (hf : Function.Injective f)
    (p : ECDSAAdd.Program) (hp : GatePhysical p) :
    GatePhysical (ECDSAAdd.renameProgram f p) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hjv := hp j hj
  cases j with
  | X a => trivial
  | CX a b => exact fun h => hjv (hf h)
  | CCX a b c =>
    rcases hjv with ⟨h1, h2⟩
    exact ⟨fun h => h1 (hf h), fun h => h2 (hf h)⟩
  | measureX t c0 c1 => trivial

/-- Helper: `regValue` under `pullState`. -/
private theorem regValue_pullState (f : Wire → Wire) (R : List Wire) (bs : BasisState) :
    ECDSAAdd.regValue R (ECDSAAdd.pullState f ⟨false, bs⟩).basis = ECDSAAdd.regValue (R.map f) bs := by
  induction R with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, ecdsa_regValue_cons, ecdsa_regValue_cons, ih]
    rfl

def pmCK : Nat := 27
def pmDivFK : Nat := 27
def pmMulFK : Nat := 27
def pmFW : Nat := 60

def pmDivPhys (k : Nat) : ECDSAAdd.Program :=
  if k = 16 then ECDSAAdd.renameProgram pmToPhys (pmDiv460 pmCK pmDivFK pmFW LowQPeripherals.negFW pmYReg pmIsEven)
  else ECDSAAdd.renameProgram pmToPhys (pmDiv460_17 pmCK pmDivFK pmFW LowQPeripherals.negFW pmYReg pmIsEven)

def pmMulPhys (k : Nat) : ECDSAAdd.Program :=
  if k = 16 then ECDSAAdd.renameProgram pmToPhys (pmMul460 pmCK pmMulFK pmFW LowQPeripherals.negFW pmYReg pmIsEven)
  else ECDSAAdd.renameProgram pmToPhys (pmMul460_17 pmCK pmMulFK pmFW LowQPeripherals.negFW pmYReg pmIsEven)

theorem pmDivMulPhys_counts (k : Nat) :
    ECDSAAdd.toffoliCount (pmDivPhys k) = (if k = 16 then 537090 else 538168) ∧
    ECDSAAdd.measurementCount (pmDivPhys k) = (if k = 16 then 298507 else 298985) ∧
    ECDSAAdd.toffoliCount (pmMulPhys k) = (if k = 16 then 537233 else 538311) ∧
    ECDSAAdd.measurementCount (pmMulPhys k) = (if k = 16 then 298650 else 299128) := by
  have h16D := pmDivMul460_counts pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065
  have h16M := pmDivMul460_counts pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065
  have h17D := pmDivMul460_17_counts pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065
  have h17M := pmDivMul460_17_counts pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065
  unfold pmDivPhys pmMulPhys
  by_cases hk16 : k = 16
  · simp only [hk16, ↓reduceIte, (ECDSAAdd.renameProgram_counts _ _).1, (ECDSAAdd.renameProgram_counts _ _).2,
      h16D.1, h16D.2.1, h16M.2.2.1, h16M.2.2.2]
    exact ⟨by decide, by decide, by decide, by decide⟩
  · simp only [hk16, ↓reduceIte, (ECDSAAdd.renameProgram_counts _ _).1, (ECDSAAdd.renameProgram_counts _ _).2,
      h17D.1, h17D.2.1, h17M.2.2.1, h17M.2.2.2, h16D.1, h16D.2.1, h16M.2.2.1, h16M.2.2.2]
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem pmDivMulPhys_slots (k : Nat) :
    ECDSAAdd.Challenge.gateSlots (pmDivPhys k) ≤ 15100000 ∧
    ECDSAAdd.Challenge.gateSlots (pmMulPhys k) ≤ 15100000 := by
  have h16D := pmDivMul460_slots pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  have h16M := pmDivMul460_slots pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  have h17D := pmDivMul460_17_slots pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  have h17M := pmDivMul460_17_slots pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  unfold pmDivPhys pmMulPhys
  by_cases hk16 : k = 16 <;> simp only [hk16, ↓reduceIte, renameProgram_gateSlots] <;> exact ⟨by omega, by omega⟩

theorem pmDivMulPhys_physical (k : Nat) : GatePhysical (pmDivPhys k) ∧ GatePhysical (pmMulPhys k) := by
  have h16D := pmDivMul460_physical pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
  have h16M := pmDivMul460_physical pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
  have h17D := pmDivMul460_17_physical pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
  have h17M := pmDivMul460_17_physical pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
  unfold pmDivPhys pmMulPhys
  by_cases hk16 : k = 16 <;> simp only [hk16, ↓reduceIte]
  · exact ⟨renameProgram_physical pmToPhys pmToPhys_injective _ h16D.1,
           renameProgram_physical pmToPhys pmToPhys_injective _ h16M.2⟩
  · exact ⟨renameProgram_physical pmToPhys pmToPhys_injective _ h17D.1,
           renameProgram_physical pmToPhys pmToPhys_injective _ h17M.2⟩

theorem pmDivMulPhys_wires (k : Nat) :
    ECDSAAdd.wires (pmDivPhys k) ⊆ (872 :: (pointX ++ pointY ++ cleanPool810)).toFinset ∧
    ECDSAAdd.wires (pmMulPhys k) ⊆ (872 :: (pointX ++ pointY ++ cleanPool810)).toFinset := by
  have h16D := pmDivMul460_wires pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  have h16M := pmDivMul460_wires pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len
  have h17D := pmDivMul460_17_wires pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_disj_pool1065
  have h17M := pmDivMul460_17_wires pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide)
    pmYReg pmIsEven pmYReg_len pmYReg_disj_pool1065
  unfold pmDivPhys pmMulPhys
  by_cases hk16 : k = 16 <;> simp only [hk16, ↓reduceIte]
  · have hsub (p : ECDSAAdd.Program) (hp : ECDSAAdd.wires p ⊆ (pmIsEven :: (pool1065 ++ pmYReg)).toFinset) :
        ECDSAAdd.wires (ECDSAAdd.renameProgram pmToPhys p) ⊆ (872 :: (pointX ++ pointY ++ cleanPool810)).toFinset := by
      intro u hu; rw [ECDSAAdd.renameProgram_support] at hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact List.mem_toFinset.mpr (pmToPhys_mem_xyPool_16 w (List.mem_toFinset.mp (hp hw)))
    exact ⟨hsub _ h16D.1, hsub _ h16M.2⟩
  · have hsub (p : ECDSAAdd.Program) (hp : ECDSAAdd.wires p ⊆ (pmIsEven :: (pool1044 ++ pmYReg)).toFinset) :
        ECDSAAdd.wires (ECDSAAdd.renameProgram pmToPhys p) ⊆ (872 :: (pointX ++ pointY ++ cleanPool810)).toFinset := by
      intro u hu; rw [ECDSAAdd.renameProgram_support] at hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (pmToPhys_mem_xyPool_17 w (List.mem_toFinset.mp (hp hw))))
    exact ⟨hsub _ h17D.1, hsub _ h17M.2⟩

private theorem pmDivPhys_eq (k : Nat) :
    pmDivPhys k = if k = 16 then ECDSAAdd.renameProgram pmToPhys (pmDiv460 pmCK pmDivFK pmFW LowQPeripherals.negFW pmYReg pmIsEven)
      else ECDSAAdd.renameProgram pmToPhys (pmDiv460_17 pmCK pmDivFK pmFW LowQPeripherals.negFW pmYReg pmIsEven) := rfl
private theorem pmMulPhys_eq (k : Nat) :
    pmMulPhys k = if k = 16 then ECDSAAdd.renameProgram pmToPhys (pmMul460 pmCK pmMulFK pmFW LowQPeripherals.negFW pmYReg pmIsEven)
      else ECDSAAdd.renameProgram pmToPhys (pmMul460_17 pmCK pmMulFK pmFW LowQPeripherals.negFW pmYReg pmIsEven) := rfl

attribute [local irreducible] pmDivPhys pmMulPhys

private theorem pmPhys_correct_aux (P : ECDSAAdd.Program) (fY : Nat) (hfY : fY < ECDSAAdd.p)
    (s : ECDSAAdd.State) (m : List Bool)
    (hcor : (ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s)).phase = (ECDSAAdd.pullState pmToPhys s).phase ∧
            (∀ w, w ∉ pmYReg → (ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s)).basis w = (ECDSAAdd.pullState pmToPhys s).basis w) ∧
            ECDSAAdd.regValue pmYReg (ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s)).basis = fY) :
    (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).phase = s.phase ∧
    (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).basis = setRegVal pointY fY s.basis := by
  have hres_eq : ECDSAAdd.pullState pmToPhys (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s) =
      ECDSAAdd.run P m (ECDSAAdd.pullState pmToPhys s) :=
    ECDSAAdd.run_rename pmToPhys pmToPhys_injective P m s
  have hph : (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).phase = s.phase := by
    have h1 : ∀ st, (ECDSAAdd.pullState pmToPhys st).phase = st.phase := fun _ => rfl
    rw [← h1, hres_eq]; exact hcor.1
  have hregY : ECDSAAdd.regValue pointY (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).basis = fY := by
    rw [← pmToPhys_pmYReg, ← regValue_pullState]
    have hb := congrArg ECDSAAdd.State.basis hres_eq
    change ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s)).basis = _
    rw [hb]; exact hcor.2.2
  have hout : ∀ q, q ∉ pointY → (ECDSAAdd.run (ECDSAAdd.renameProgram pmToPhys P) m s).basis q = s.basis q := by
    intro q hqy
    by_cases hmem : q ∈ ECDSAAdd.wires (ECDSAAdd.renameProgram pmToPhys P)
    · rw [ECDSAAdd.renameProgram_support] at hmem
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hmem
      have hwy : w ∉ pmYReg := fun hm => hqy (pmToPhys_pmYReg ▸ List.mem_map_of_mem hm)
      have hb := congrFun (congrArg ECDSAAdd.State.basis hres_eq) w
      exact hb.trans (hcor.2.1 w hwy)
    · exact ECDSAAdd.run_preserves_outside (ECDSAAdd.renameProgram pmToPhys P) m s q hmem
  refine ⟨hph, ?_⟩
  have hval_lt : fY < 2 ^ pointY.length := by rw [pointY_len]; exact hfY.trans p_lt_two256
  have hset_eq := setRegVal_regValue pointY (List.nodup_range') fY s.basis
  rw [Nat.mod_eq_of_lt hval_lt] at hset_eq
  funext q
  by_cases hqy : q ∈ pointY
  · exact regValue_eq_iff_basis_eq pointY (List.nodup_range') _ _ (hregY.trans hset_eq.symm) q hqy
  · rw [hout q hqy, setRegVal_outside pointY _ s.basis q hqy]

theorem pmDivPhys_correct (k : Nat) (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hXwin : X % 2 = 0 → X % 2 ^ LowQPeripherals.negFW + YBlinding.cNat ≤ 2 ^ LowQPeripherals.negFW)
    (hYwin : X % 2 = 0 → Y % 2 ^ LowQPeripherals.negFW + YBlinding.cNat ≤ 2 ^ LowQPeripherals.negFW)
    (hgood_env : Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X))
    (hgood_pm : GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat X) ((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)))
    (s : ECDSAAdd.State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pointX s.basis = X)
    (hry : ECDSAAdd.regValue pointY s.basis = Y)
    (hcl : ∀ w ∈ cleanPool810, s.basis w = false)
    (h872 : k = 16 → s.basis 872 = false) :
    (ECDSAAdd.run (pmDivPhys k) m s).phase = s.phase ∧
    (ECDSAAdd.run (pmDivPhys k) m s).basis =
      setRegVal pointY (((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)).val) s.basis := by
  rw [pmDivPhys_eq]
  have hpx : ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys s).basis = X := by
    change ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = X
    rw [regValue_pullState, pmToPhys_pmXReg, hrx]
  have hpy : ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys s).basis = Y := by
    change ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = Y
    rw [regValue_pullState, pmToPhys_pmYReg, hry]
  have hie : (ECDSAAdd.pullState pmToPhys s).basis pmIsEven = false :=
    hcl (pmToPhys pmIsEven) (pmToPhys_clean_17 pmIsEven List.mem_cons_self (by rw [pmIsEven, mem_pmXReg_iff]; omega))
  by_cases hk16 : k = 16
  · rw [if_pos hk16]
    have hpcl : ∀ w ∈ pool1065, w ∉ pmXReg → (ECDSAAdd.pullState pmToPhys s).basis w = false := fun w hw hnx => by
      show s.basis (pmToPhys w) = false
      rcases pmToPhys_clean_16 w (List.mem_cons_of_mem _ hw) hnx with h8 | hc
      · rw [h8]; exact h872 hk16
      · exact hcl _ hc
    have hcor := pmDiv460_correct pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
      X Y hX0 hX hY0 hY hXwin hYwin hgood_env hgood_pm (ECDSAAdd.pullState pmToPhys s) m hpx hpy hie hpcl
    exact pmPhys_correct_aux _ _ (ZMod.val_lt _) s m hcor
  · rw [if_neg hk16]
    have hpcl : ∀ w ∈ pool1044, w ∉ pmXReg → (ECDSAAdd.pullState pmToPhys s).basis w = false := fun w hw hnx =>
      hcl (pmToPhys w) (pmToPhys_clean_17 w (List.mem_cons_of_mem _ hw) hnx)
    have hcor := pmDiv460_17_correct pmCK pmDivFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
      X Y hX0 hX hY0 hY hXwin hYwin hgood_env hgood_pm (ECDSAAdd.pullState pmToPhys s) m hpx hpy hie hpcl
    exact pmPhys_correct_aux _ _ (ZMod.val_lt _) s m hcor

theorem pmMulPhys_correct (k : Nat) (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hXwin : X % 2 = 0 → X % 2 ^ LowQPeripherals.negFW + YBlinding.cNat ≤ 2 ^ LowQPeripherals.negFW)
    (hYwin : X % 2 = 0 → Y % 2 ^ LowQPeripherals.negFW + YBlinding.cNat ≤ 2 ^ LowQPeripherals.negFW)
    (hgood_env : Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X))
    (hgood_pm : GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat X) (if X % 2 = 0 then -(Y : ECDSAAdd.Fp) else (Y : ECDSAAdd.Fp)))
    (s : ECDSAAdd.State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pointX s.basis = X)
    (hry : ECDSAAdd.regValue pointY s.basis = Y)
    (hcl : ∀ w ∈ cleanPool810, s.basis w = false)
    (h872 : k = 16 → s.basis 872 = false) :
    (ECDSAAdd.run (pmMulPhys k) m s).phase = s.phase ∧
    (ECDSAAdd.run (pmMulPhys k) m s).basis =
      setRegVal pointY (((Y : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp)).val) s.basis := by
  rw [pmMulPhys_eq]
  have hpx : ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys s).basis = X := by
    change ECDSAAdd.regValue pmXReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = X
    rw [regValue_pullState, pmToPhys_pmXReg, hrx]
  have hpy : ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys s).basis = Y := by
    change ECDSAAdd.regValue pmYReg (ECDSAAdd.pullState pmToPhys ⟨false, s.basis⟩).basis = Y
    rw [regValue_pullState, pmToPhys_pmYReg, hry]
  have hie : (ECDSAAdd.pullState pmToPhys s).basis pmIsEven = false :=
    hcl (pmToPhys pmIsEven) (pmToPhys_clean_17 pmIsEven List.mem_cons_self (by rw [pmIsEven, mem_pmXReg_iff]; omega))
  by_cases hk16 : k = 16
  · rw [if_pos hk16]
    have hpcl : ∀ w ∈ pool1065, w ∉ pmXReg → (ECDSAAdd.pullState pmToPhys s).basis w = false := fun w hw hnx => by
      show s.basis (pmToPhys w) = false
      rcases pmToPhys_clean_16 w (List.mem_cons_of_mem _ hw) hnx with h8 | hc
      · rw [h8]; exact h872 hk16
      · exact hcl _ hc
    have hcor := pmMul460_correct pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
      X Y hX0 hX hY0 hY hXwin hYwin hgood_env hgood_pm (ECDSAAdd.pullState pmToPhys s) m hpx hpy hie hpcl
    exact pmPhys_correct_aux _ _ (ZMod.val_lt _) s m hcor
  · rw [if_neg hk16]
    have hpcl : ∀ w ∈ pool1044, w ∉ pmXReg → (ECDSAAdd.pullState pmToPhys s).basis w = false := fun w hw hnx =>
      hcl (pmToPhys w) (pmToPhys_clean_17 w (List.mem_cons_of_mem _ hw) hnx)
    have hcor := pmMul460_17_correct pmCK pmMulFK pmFW LowQPeripherals.negFW (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      pmYReg pmIsEven pmYReg_len pmYReg_nodup pmYReg_disj_pool1065 pmIsEven_not_pool1065 pmIsEven_not_pmYReg
      X Y hX0 hX hY0 hY hXwin hYwin hgood_env hgood_pm (ECDSAAdd.pullState pmToPhys s) m hpx hpy hie hpcl
    exact pmPhys_correct_aux _ _ (ZMod.val_lt _) s m hcor

/-! ## Section 2. `xMeasureReg`, `compileProgFixed`, `loadRSubClear256` in `CatHistSim` -/

/-- `Bool`-valued parity matching `portPhase1355`. -/
def portParity1355 {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) : Bool :=
  match data, outcomes with
  | q :: qs, o :: os =>
      (o && decide (read (q.ref a) = q.value)) ^^ portParity1355 qs os read a
  | _, _ => false

theorem portPhase1355_eq_parity {n : Nat} (data : List (MeasuredClear.ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) :
    portPhase1355 data outcomes read a = if portParity1355 data outcomes read a then (-1 : ℂ) else 1 := by
  induction data generalizing outcomes with
  | nil => simp [portPhase1355, portParity1355]
  | cons q qs ih =>
    cases outcomes with
    | nil => simp [portPhase1355, portParity1355]
    | cons o os =>
      simp only [portPhase1355, portParity1355, ih os]
      have hmul : ∀ a b : Bool,
          (if a = true then (-1 : ℂ) else 1) * (if b = true then (-1 : ℂ) else 1) =
          if (a ^^ b) = true then (-1 : ℂ) else 1 := by
        intro a b; cases a <;> cases b <;> norm_num
      exact hmul (o && decide (read (q.ref a) = q.value)) (portParity1355 qs os read a)

theorem portParity1355_append {n : Nat} (d1 d2 : List (MeasuredClear.ClearPort n)) (o1 o2 : List Bool)
    (hl : o1.length = d1.length) (read : ConstantBit n → Bool) (a : Nat) :
    portParity1355 (d1 ++ d2) (o1 ++ o2) read a =
      (portParity1355 d1 o1 read a ^^ portParity1355 d2 o2 read a) := by
  induction d1 generalizing o1 with
  | nil => cases o1 with | nil => simp [portParity1355] | cons _ _ => simp at hl
  | cons q qs ih =>
    cases o1 with
    | nil => simp at hl
    | cons o os =>
      rw [List.cons_append, List.cons_append, portParity1355, portParity1355, ih os (by simpa using hl), Bool.xor_assoc]

def xMeasureParity (ws : List Wire) (os : List Bool) (t : BasisState) : Bool :=
  match ws, os with
  | w :: ws, o :: os => (o && t w) ^^ xMeasureParity ws os t
  | _, _ => false

theorem xMeasureParity_eq_portParity {n : Nat} (data : List (MeasuredClear.ClearPort n)) (os : List Bool)
    (read : ConstantBit n → Bool) (a : Nat) (t : BasisState)
    (ht : ∀ q ∈ data, t q.target = decide (read (q.ref a) = q.value)) :
    xMeasureParity (data.map MeasuredClear.ClearPort.target) os t = portParity1355 data os read a := by
  induction data generalizing os with
  | nil => simp [xMeasureParity, portParity1355]
  | cons q qs ih =>
    cases os with
    | nil => simp [xMeasureParity, portParity1355]
    | cons o os =>
      simp only [List.map_cons, xMeasureParity, portParity1355, ht q List.mem_cons_self,
        ih os (fun q' hq' => ht q' (List.mem_cons_of_mem _ hq'))]

private theorem zeroWires_eq_clearRegister (ws : List Wire) (t : BasisState) :
    zeroWires ws t = clearRegister ws t := by
  funext u
  by_cases hu : u ∈ ws
  · rw [zeroWires_mem ws t u hu, clearRegister_clean ws t u hu]
  · rw [zeroWires_outside ws t u hu, MeasuredClear.clearRegister_frame ws t u hu]

private theorem xMeasDot_eq_xMeasureParity (ws : List Wire) (hnd : ws.Nodup)
    (s e : Nat) (hle : s + ws.length ≤ e) (h' : Fin e → Bool) (t : BasisState) :
    xMeasDot ws s e hle h' t =
      xMeasureParity ws (List.ofFn (fun i : Fin ws.length => h' ⟨s + i.val, by omega⟩)) t := by
  induction ws generalizing s t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_nws, hnd_ws⟩ := List.nodup_cons.mp hnd
    simp only [xMeasDot, List.ofFn_succ, xMeasureParity, Bool.and_comm (t w)]
    have hpar_congr : ∀ (l : List Wire) (os : List Bool) (t1 t2 : BasisState),
        (∀ u ∈ l, t1 u = t2 u) → xMeasureParity l os t1 = xMeasureParity l os t2 := by
      intro l; induction l with
      | nil => intros; simp [xMeasureParity]
      | cons a as iha =>
        intro os t1 t2 heq; cases os with
        | nil => simp [xMeasureParity]
        | cons o os =>
          simp only [xMeasureParity, heq a List.mem_cons_self,
            iha os t1 t2 (fun u hu => heq u (List.mem_cons_of_mem _ hu))]
    have hidx : List.ofFn (fun i : Fin ws.length => h' ⟨s + 1 + i.val, by simp only [List.length_cons] at hle; omega⟩) =
        List.ofFn (fun i : Fin ws.length => h' ⟨s + (i.val + 1), by simp only [List.length_cons] at hle; omega⟩) := by
      apply List.ext_getElem <;> simp
      intro i _ _; exact congrArg h' (Fin.ext (by dsimp only; omega))
    have h0 : h' ⟨s, by simp only [List.length_cons] at hle; omega⟩ =
        h' ⟨s + (0 : Fin (ws.length + 1)).val, by simp only [List.length_cons] at hle; omega⟩ :=
      congrArg h' (Fin.ext (by simp))
    rw [ih hnd_ws (s + 1) (by simp only [List.length_cons] at hle; omega) (t[w ↦ false]), hidx, h0]
    congr 1
    exact hpar_congr ws _ (t[w ↦ false]) t (fun u hu => by simp [upd, show u ≠ w from fun e => hw_nws (e ▸ hu)])

theorem xMeasureReg_sim {n : Nat} (y : Wire) (ws : List Wire) (hy : y ∉ ws) (hnd : ws.Nodup)
    (s : Nat) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (YBlindingQrom.xMeasureReg (n := n) ws s) h
      (fun _ => True) (fun _ _ => True)
      (fun _ t => clearRegister ws t)
      (fun h' t => xMeasureParity ws (List.ofFn (fun i : Fin ws.length => h' ⟨s + i.val, by omega⟩)) t) := by
  exact (YBlindingQrom.xMeasureReg_sim y ws hy read s h).weaken
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun h' t _ _ _ => ⟨zeroWires_eq_clearRegister ws t, xMeasDot_eq_xMeasureParity ws hnd s (s + ws.length) le_rfl h' t⟩)

/-- Fixed-endpoint wrapper for `CatProg.compileProg qWire yWire P`. -/
def compileProgLen (P : ECDSAAdd.Program) : Nat :=
  ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P)

theorem compileProgLen_le (P : ECDSAAdd.Program) :
    compileProgLen P ≤ ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount P := by
  unfold compileProgLen
  have := ECDSAAdd.Baselines.normalize_toffoli P
  omega

def compileProgFixed {n : Nat} (P : ECDSAAdd.Program) (s : Nat) : Straight n s (s + compileProgLen P) :=
  castStraight (by unfold compileProgLen; rw [CatProg.compileProg_finish]; omega)
    (CatProg.compileProg (n := n) (start := s) qWire yWire P).prog

theorem compileProgFixed_wf {n : Nat} (P : ECDSAAdd.Program)
    (hq : qWire ∉ ECDSAAdd.wires P) (hy : yWire ∉ ECDSAAdd.wires P) (hp : GatePhysical P) (s : Nat) :
    (compileProgFixed (n := n) P s).WellFormed := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ h; exact h
  exact hcast _ _ (CatProg.compileProg_wellFormed qWire yWire P hq hy (by decide) hp)

theorem compileProgFixed_tCount {n : Nat} (P : ECDSAAdd.Program) (s : Nat)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((compileProgFixed (n := n) P s).instantiate read h).tCount ≤ 4 * ECDSAAdd.toffoliCount P := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  rw [hcast]
  have h1 := CatProg.compileProg_tCount (n := n) (start := s) qWire yWire P read h
  have h2 := ECDSAAdd.Baselines.normalize_toffoli P
  omega

theorem compileProgFixed_removed {n : Nat} (P : ECDSAAdd.Program) (s : Nat) :
    removed 21 (compileProgFixed (n := n) P s) = 0 := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  rw [hcast]; exact CatProg.compileProg_removed18 qWire yWire P

theorem compileProgFixed_slots {n : Nat} (P : ECDSAAdd.Program) (s : Nat) :
    (compileProgFixed (n := n) P s).gateSlots ≤ 4 * (3 * ECDSAAdd.Challenge.gateSlots P + 18 * ECDSAAdd.toffoliCount P) := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  rw [hcast]; exact CatProg.compileProg_slots qWire yWire P

theorem compileProgFixed_wires {n : Nat} (P : ECDSAAdd.Program) (S : List Wire)
    (hP : ECDSAAdd.wires P ⊆ S.toFinset) (hq : qWire ∈ S) (hy : yWire ∈ S) (s : Nat) :
    ChallengeMigration.straightWires (compileProgFixed (n := n) P s) ⊆ S := by
  unfold compileProgFixed
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  rw [hcast]; exact CatProg.compileProg_wires qWire yWire P S hP hq hy

theorem compileProgFixed_sim {n : Nat} (P : ECDSAAdd.Program)
    (hq : qWire ∉ ECDSAAdd.wires P) (hy : yWire ∉ ECDSAAdd.wires P) (hp : GatePhysical P)
    (s : Nat) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (V : BasisState → Prop) (f : BasisState → BasisState)
    (hspec : ∀ (t : BasisState) (m : List Bool), V t →
      (ECDSAAdd.run P m ⟨false, t⟩).phase = false ∧
      (ECDSAAdd.run P m ⟨false, t⟩).basis = f t) :
    CatHistSim yWire read (compileProgFixed (n := n) P s) h
      (fun _ => True) (fun _ t => t qWire = false ∧ t yWire = false ∧ V t)
      (fun _ t => f t) (fun _ _ => false) := by
  unfold compileProgFixed
  exact (CatHistSim.castEnd _ (CatHistSim.ofCompileProg qWire yWire P hq hy (by decide) hp read h V f (fun _ => false) hspec)).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] compileProgLen compileProgFixed

/-! ## Section 1. Parametric Root-Explicit `r`-Bit SelectSwap (`SSKR r n`) -/

/-- Closed-form row held in bank `j < 2^r` after `d` swap layers (controlled by bits `0..d-1` of `a`). -/
def ssRowAfter (r : Nat) : Nat → Nat → Nat → Nat
  | 0, a, j => 2 ^ r * (a / 2 ^ r) + j
  | d + 1, a, j =>
    if j % 2 ^ d = 0 ∧ (a / 2 ^ d) % 2 = 1 then
      if (j / 2 ^ d) % 2 = 0 then ssRowAfter r d a (j + 2 ^ d)
      else ssRowAfter r d a (j - 2 ^ d)
    else ssRowAfter r d a j

/-- Universal induction: after `d ≤ r` swap layers, every active bank `m * 2^d` holds
    `2^r * (a / 2^r) + m * 2^d + a % 2^d`. At `d = r, m = 0`, bank `0` holds exact row `a`! -/
theorem ssRowAfter_mul_pow2 (r : Nat) :
    ∀ (d : Nat) (hd : d ≤ r) (a m : Nat),
      ssRowAfter r d a (m * 2 ^ d) = 2 ^ r * (a / 2 ^ r) + m * 2 ^ d + a % 2 ^ d := by
  intro d; induction d with
  | zero =>
    intro _ a m
    simp [ssRowAfter, Nat.mod_one]
  | succ d ih =>
    intro hd a m
    have hpow_pos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hmul_eq : m * 2 ^ (d + 1) = (2 * m) * 2 ^ d := by rw [pow_succ]; ring
    have hmod0 : (m * 2 ^ (d + 1)) % 2 ^ d = 0 := by rw [hmul_eq, Nat.mul_mod_left]
    have hdiv_even : (m * 2 ^ (d + 1) / 2 ^ d) % 2 = 0 := by
      rw [hmul_eq, Nat.mul_div_cancel _ hpow_pos]; omega
    have hmod_step : a % 2 ^ (d + 1) = a % 2 ^ d + 2 ^ d * ((a / 2 ^ d) % 2) := by
      have h1 := Nat.div_add_mod a (2 ^ d)
      have h2 := Nat.div_add_mod (a / 2 ^ d) 2
      have hlt : a % 2 ^ d + 2 ^ d * ((a / 2 ^ d) % 2) < 2 ^ (d + 1) := by
        have hrem := Nat.mod_lt a hpow_pos
        rw [pow_succ]
        rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ d) with h0 | h1
        · rw [h0]; omega
        · rw [h1]; omega
      have hdiv : a = (a % 2 ^ d + 2 ^ d * ((a / 2 ^ d) % 2)) + 2 ^ (d + 1) * ((a / 2 ^ d) / 2) := by
        rw [pow_succ]
        calc a = 2 ^ d * (a / 2 ^ d) + a % 2 ^ d := h1.symm
          _ = 2 ^ d * (2 * ((a / 2 ^ d) / 2) + (a / 2 ^ d) % 2) + a % 2 ^ d := by rw [h2]
          _ = (a % 2 ^ d + 2 ^ d * ((a / 2 ^ d) % 2)) + (2 ^ d * 2) * ((a / 2 ^ d) / 2) := by ring
      conv_lhs => rw [hdiv]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    simp only [ssRowAfter, hmod0, hdiv_even, true_and, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ d) with h0 | h1
    · simp only [h0, Nat.zero_ne_one, ↓reduceIte]
      rw [hmul_eq, ih (by omega) a (2 * m), hmod_step, h0]; ring
    · simp only [h1, ↓reduceIte]
      have hplus : m * 2 ^ (d + 1) + 2 ^ d = (2 * m + 1) * 2 ^ d := by rw [pow_succ]; ring
      rw [hplus, ih (by omega) a (2 * m + 1), hmod_step, h1]; ring

theorem ssRowAfter_zero (r a : Nat) : ssRowAfter r r a 0 = a := by
  have h := ssRowAfter_mul_pow2 r r le_rfl a 0
  simp only [Nat.zero_mul, Nat.add_zero] at h
  have hdm := Nat.div_add_mod a (2 ^ r)
  omega

/-- Extract bit `d < r` and quotient `a / 2^r` from `tableAddressValue (List.range' 855 r ++ selBits) bs`. -/
theorem tableAddressValue_append (xs ys : List Wire) (bs : BasisState) :
    tableAddressValue (xs ++ ys) bs =
      tableAddressValue xs bs + 2 ^ xs.length * tableAddressValue ys bs := by
  induction xs with
  | nil => simp [tableAddressValue, wireValues, boolWordToNat]
  | cons x xs ih =>
    simp only [List.cons_append, tableAddressValue, wireValues, List.map_cons, boolWordToNat,
      List.length_cons, pow_succ'] at ih ⊢
    rw [ih]; ring

theorem tableAddressValue_lt (xs : List Wire) (bs : BasisState) :
    tableAddressValue xs bs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [tableAddressValue, wireValues, boolWordToNat]
  | cons x xs ih =>
    simp only [tableAddressValue, wireValues, List.map_cons, boolWordToNat, List.length_cons, pow_succ']
    cases bs x <;> simp <;> omega

theorem tableAddressValue_range'_bit (start : Nat) :
    ∀ (r d : Nat), d < r → ∀ (bs : BasisState),
      (tableAddressValue (List.range' start r) bs / 2 ^ d) % 2 = (bs (start + d)).toNat := by
  intro r; induction r generalizing start with
  | zero => intro d hd; omega
  | succ r ih =>
    intro d hd bs
    simp only [List.range'_succ, tableAddressValue, wireValues, List.map_cons, boolWordToNat]
    cases d with
    | zero =>
      simp only [Nat.add_zero, pow_zero, Nat.div_one]
      cases bs start <;> simp
    | succ d =>
      have hdiv : ((bs start).toNat + 2 * tableAddressValue (List.range' (start + 1) r) bs) / 2 ^ (d + 1) =
          tableAddressValue (List.range' (start + 1) r) bs / 2 ^ d := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h2 : ((bs start).toNat + 2 * tableAddressValue (List.range' (start + 1) r) bs) / 2 =
            tableAddressValue (List.range' (start + 1) r) bs := by
          cases bs start
          · simp
          · simp; omega
        rw [h2]
      rw [hdiv, ih (start + 1) d (by omega) bs, show start + 1 + d = start + (d + 1) by omega]

/-! ## Part 1. Optimal 2-Toffoli/bit In-Place Reversible `divMod3` (`30`/`32` Tof) -/

def msbAddrVal : List Wire → BasisState → Nat
  | [], _ => 0
  | b :: rest, t => (t b).toNat * 2 ^ rest.length + msbAddrVal rest t

theorem msbAddrVal_congr (ws : List Wire) (t1 t2 : BasisState)
    (h : ∀ w ∈ ws, t1 w = t2 w) : msbAddrVal ws t1 = msbAddrVal ws t2 := by
  induction ws with
  | nil => rfl
  | cons b rest ih =>
    simp only [msbAddrVal, h b List.mem_cons_self, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem msbAddrVal_lt (ws : List Wire) (t : BasisState) : msbAddrVal ws t < 2 ^ ws.length := by
  induction ws with
  | nil => simp [msbAddrVal]
  | cons b rest ih =>
    simp only [msbAddrVal, List.length_cons, pow_succ']
    cases t b <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add] <;> omega

theorem msbAddrVal_append (xs ys : List Wire) (t : BasisState) :
    msbAddrVal (xs ++ ys) t = msbAddrVal xs t * 2 ^ ys.length + msbAddrVal ys t := by
  induction xs with
  | nil => simp [msbAddrVal]
  | cons b rest ih =>
    simp only [List.cons_append, msbAddrVal, List.length_append, ih, pow_add]
    ring

theorem msbAddrVal_reverse_eq_tableAddressValue (ws : List Wire) (t : BasisState) :
    msbAddrVal ws.reverse t = tableAddressValue ws t := by
  induction ws with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.reverse_cons, msbAddrVal_append, List.length_singleton, pow_one,
      msbAddrVal, List.length_nil, pow_zero, mul_one, add_zero, ih, tableAddressValue]
    ring

def divMod3StepP (r1 r0 b : Wire) : ECDSAAdd.Program :=
  [.CX b r0, .CX r0 b, .CCX r0 b r1, .CX r1 r0, .CX r1 b, .CCX r0 b r1]

def divMod3LoopP (r1 r0 : Wire) : List Wire → ECDSAAdd.Program
  | [] => []
  | b :: rest => divMod3StepP r1 r0 b ++ divMod3LoopP r1 r0 rest

def divMod3FwdP (k : Nat) (r1 r0 : Wire) : ECDSAAdd.Program :=
  ([.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))] : ECDSAAdd.Program) ++
    divMod3LoopP r1 r0 (((bitsW k).take (k - 1)).reverse)

def divMod3InvP (k : Nat) (r1 r0 : Wire) : ECDSAAdd.Program :=
  (divMod3FwdP k r1 r0).reverse

theorem divMod3StepP_counts (r1 r0 b : Wire) :
    ECDSAAdd.toffoliCount (divMod3StepP r1 r0 b) = 2 ∧
    ECDSAAdd.measurementCount (divMod3StepP r1 r0 b) = 0 := by
  simp [divMod3StepP, ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]

theorem divMod3LoopP_counts (r1 r0 : Wire) (ws : List Wire) :
    ECDSAAdd.toffoliCount (divMod3LoopP r1 r0 ws) = 2 * ws.length ∧
    ECDSAAdd.measurementCount (divMod3LoopP r1 r0 ws) = 0 := by
  induction ws with
  | nil => simp [divMod3LoopP, ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
  | cons b rest ih =>
    have hst := divMod3StepP_counts r1 r0 b
    rw [divMod3LoopP, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append, hst.1, hst.2, ih.1, ih.2, List.length_cons]
    exact ⟨by omega, by omega⟩

theorem divMod3FwdP_counts (k : Nat) (hk : 1 ≤ k) (r1 r0 : Wire) :
    ECDSAAdd.toffoliCount (divMod3FwdP k r1 r0) = 2 * (k - 1) ∧
    ECDSAAdd.measurementCount (divMod3FwdP k r1 r0) = 0 := by
  unfold divMod3FwdP
  simp only [ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    (divMod3LoopP_counts r1 r0 _).1, (divMod3LoopP_counts r1 r0 _).2,
    List.length_reverse, List.length_take, bitsW_len]
  have h0 : ECDSAAdd.toffoliCount [.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))] = 0 ∧
      ECDSAAdd.measurementCount [.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))] = 0 := by
    simp [ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
  omega

theorem program_reverse_counts (P : ECDSAAdd.Program) :
    ECDSAAdd.toffoliCount P.reverse = ECDSAAdd.toffoliCount P ∧
    ECDSAAdd.measurementCount P.reverse = ECDSAAdd.measurementCount P := by
  induction P with
  | nil => simp [ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount]
  | cons g gs ih =>
    simp only [List.reverse_cons, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append, ih.1, ih.2]
    cases g <;> simp [ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount] <;> omega

theorem divMod3InvP_counts (k : Nat) (hk : 1 ≤ k) (r1 r0 : Wire) :
    ECDSAAdd.toffoliCount (divMod3InvP k r1 r0) = 2 * (k - 1) ∧
    ECDSAAdd.measurementCount (divMod3InvP k r1 r0) = 0 := by
  rw [divMod3InvP, (program_reverse_counts _).1, (program_reverse_counts _).2]
  exact divMod3FwdP_counts k hk r1 r0

theorem divMod3StepP_physical (r1 r0 b : Wire) (h10 : r1 ≠ r0) (h1b : r1 ≠ b) (h0b : r0 ≠ b) :
    GatePhysical (divMod3StepP r1 r0 b) := by
  intro i hi
  simp only [divMod3StepP, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate, h10, h10.symm, h1b, h1b.symm, h0b, h0b.symm]

theorem divMod3LoopP_physical (r1 r0 : Wire) (ws : List Wire) (h10 : r1 ≠ r0)
    (hr1 : r1 ∉ ws) (hr0 : r0 ∉ ws) : GatePhysical (divMod3LoopP r1 r0 ws) := by
  induction ws with
  | nil => intro i hi; simp [divMod3LoopP] at hi
  | cons b rest ih =>
    rw [divMod3LoopP, gatePhysical_append]
    exact ⟨divMod3StepP_physical r1 r0 b h10 (fun e => hr1 (e ▸ List.mem_cons_self)) (fun e => hr0 (e ▸ List.mem_cons_self)),
      ih (fun hm => hr1 (List.mem_cons_of_mem _ hm)) (fun hm => hr0 (List.mem_cons_of_mem _ hm))⟩

theorem divMod3FwdP_physical (k : Nat) (hk : 1 ≤ k) (r1 r0 : Wire) (h10 : r1 ≠ r0)
    (hr1 : r1 ∉ bitsW k) (hr0 : r0 ∉ bitsW k) :
    GatePhysical (divMod3FwdP k r1 r0) ∧ GatePhysical (divMod3InvP k r1 r0) := by
  have hbMSB_mem : 855 + (k - 1) ∈ bitsW k := by
    rw [bitsW, List.mem_range'_1]; omega
  have hdef : divMod3FwdP k r1 r0 =
      [.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))] ++ divMod3LoopP r1 r0 (((bitsW k).take (k - 1)).reverse) := rfl
  have h0b : r0 ≠ 855 + (k - 1) := fun e => hr0 (e ▸ hbMSB_mem)
  have hf : GatePhysical (divMod3FwdP k r1 r0) := by
    rw [hdef, gatePhysical_append]
    refine ⟨fun i hi => ?_, divMod3LoopP_physical r1 r0 _ h10
      (fun hm => hr1 (List.mem_of_mem_take (List.mem_reverse.mp hm)))
      (fun hm => hr0 (List.mem_of_mem_take (List.mem_reverse.mp hm)))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
      simp [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate, h0b, h0b.symm]
  exact ⟨hf, fun i hi => hf i (List.mem_reverse.mp hi)⟩

theorem divMod3StepP_wires (r1 r0 b : Wire) :
    ECDSAAdd.wires (divMod3StepP r1 r0 b) ⊆ ({r1, r0, b} : Finset Wire) := by
  intro w hw
  simp only [divMod3StepP, ECDSAAdd.wires, ECDSAAdd.Instr.wires, List.foldl_cons, List.foldl_nil,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  tauto

theorem divMod3LoopP_wires (r1 r0 : Wire) (ws : List Wire) :
    ECDSAAdd.wires (divMod3LoopP r1 r0 ws) ⊆ (r1 :: r0 :: ws).toFinset := by
  induction ws with
  | nil => intro w hw; simp [divMod3LoopP, ECDSAAdd.wires] at hw
  | cons b rest ih =>
    intro w hw
    rw [divMod3LoopP, ECDSAAdd.wires_append, Finset.mem_union] at hw
    rcases hw with h | h
    · have := divMod3StepP_wires r1 r0 b h
      simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons] at this ⊢; tauto
    · have := ih h
      simp only [List.mem_toFinset, List.mem_cons] at this ⊢; tauto

theorem divMod3FwdP_wires (k : Nat) (hk : 1 ≤ k) (r1 r0 : Wire) :
    ECDSAAdd.wires (divMod3FwdP k r1 r0) ⊆ (r1 :: r0 :: bitsW k).toFinset ∧
    ECDSAAdd.wires (divMod3InvP k r1 r0) ⊆ (r1 :: r0 :: bitsW k).toFinset := by
  have hbMSB_mem : 855 + (k - 1) ∈ bitsW k := by rw [bitsW, List.mem_range'_1]; omega
  have hdef : divMod3FwdP k r1 r0 =
      [.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))] ++ divMod3LoopP r1 r0 (((bitsW k).take (k - 1)).reverse) := rfl
  have hf : ECDSAAdd.wires (divMod3FwdP k r1 r0) ⊆ (r1 :: r0 :: bitsW k).toFinset := by
    intro w hw
    rw [hdef, ECDSAAdd.wires_append, Finset.mem_union] at hw
    rcases hw with h | h
    · have h2 : ECDSAAdd.wires [.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))] = {855 + (k - 1), r0} := by
        ext x; simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires]; tauto
      rw [h2, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [List.mem_toFinset, List.mem_cons]
      rcases h with rfl | rfl
      · exact Or.inr (Or.inr hbMSB_mem)
      · exact Or.inr (Or.inl rfl)
    · have := divMod3LoopP_wires r1 r0 _ h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_reverse] at this ⊢
      rcases this with rfl | rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.mem_of_mem_take hm))
  have hr : ECDSAAdd.wires (divMod3InvP k r1 r0) ⊆ ECDSAAdd.wires (divMod3FwdP k r1 r0) := by
    have hrev : ∀ P : ECDSAAdd.Program, ECDSAAdd.wires P.reverse ⊆ ECDSAAdd.wires P := by
      intro P; induction P with
      | nil => intro w hw; exact hw
      | cons g gs ih =>
        intro w hw
        rw [List.reverse_cons, ECDSAAdd.wires_append, Finset.mem_union] at hw
        change w ∈ ECDSAAdd.wires ([g] ++ gs)
        rw [ECDSAAdd.wires_append, Finset.mem_union]
        exact hw.elim (fun h => Or.inr (ih h)) Or.inl
    exact hrev _
  exact ⟨hf, hr.trans hf⟩

theorem divMod3FwdP_slots (k : Nat) (hk : 1 ≤ k) (r1 r0 : Wire) :
    ECDSAAdd.Challenge.gateSlots (divMod3FwdP k r1 r0) ≤ 6 * k + 2 ∧
    ECDSAAdd.Challenge.gateSlots (divMod3InvP k r1 r0) ≤ 6 * k + 2 := by
  have hgs_le : ∀ P : ECDSAAdd.Program, (∀ g ∈ P, match g with | .CX _ _ => True | .CCX _ _ _ => True | _ => False) →
      ECDSAAdd.Challenge.gateSlots P ≤ P.length := by
    intro P hP; induction P with
    | nil => simp [ECDSAAdd.Challenge.gateSlots]
    | cons g gs ih =>
      have hg := hP g List.mem_cons_self
      have htl := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      cases g <;> simp at hg <;>
        simp [ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots] at htl ⊢ <;> omega
  have hall_loop : ∀ ws, ∀ g ∈ divMod3LoopP r1 r0 ws, match g with | .CX _ _ => True | .CCX _ _ _ => True | _ => False := by
    intro ws; induction ws with
    | nil => intro g hg; simp [divMod3LoopP] at hg
    | cons b rest ih =>
      intro g hg; simp only [divMod3LoopP, List.mem_append] at hg
      rcases hg with h | h
      · simp only [divMod3StepP, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      · exact ih g h
  have hall : ∀ g ∈ divMod3FwdP k r1 r0, match g with | .CX _ _ => True | .CCX _ _ _ => True | _ => False := by
    intro g hg; unfold divMod3FwdP at hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | h
    · trivial
    · trivial
    · exact hall_loop _ g h
  have hlen_loop : ∀ ws, (divMod3LoopP r1 r0 ws).length = 6 * ws.length := by
    intro ws; induction ws with
    | nil => rfl
    | cons b rest ih => simp [divMod3LoopP, divMod3StepP, ih]; omega
  have hlen : (divMod3FwdP k r1 r0).length = 2 + 6 * (k - 1) := by
    unfold divMod3FwdP; simp [hlen_loop, bitsW_len]; omega
  refine ⟨(hgs_le _ hall).trans (by omega),
    (hgs_le _ (fun g hg => hall g (List.mem_reverse.mp hg))).trans (by
      change (divMod3FwdP k r1 r0).reverse.length ≤ 6 * k + 2; rw [List.length_reverse]; omega)⟩

theorem divMod3StepP_correct (r1 r0 b : Wire) (h10 : r1 ≠ r0) (h1b : r1 ≠ b) (h0b : r0 ≠ b)
    (s : ECDSAAdd.State) (ms : List Bool)
    (hr : 2 * (s.basis r1).toNat + (s.basis r0).toNat < 3) :
    let t := ECDSAAdd.run (divMod3StepP r1 r0 b) ms s
    let x := 2 * (2 * (s.basis r1).toNat + (s.basis r0).toNat) + (s.basis b).toNat
    t.phase = s.phase ∧
    (t.basis b).toNat = x / 3 ∧
    2 * (t.basis r1).toNat + (t.basis r0).toNat = x % 3 ∧
    ∀ w, w ≠ r1 → w ≠ r0 → w ≠ b → t.basis w = s.basis w := by
  dsimp only [divMod3StepP]
  simp only [ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_apply,
    h10, h10.symm, h1b, h1b.symm, h0b, h0b.symm, ↓reduceIte]
  refine ⟨trivial, ?_, ?_, fun w hw1 hw0 hwb => by simp [hw1, hw0, hwb]⟩
  · cases hr1 : s.basis r1 <;> cases hr0 : s.basis r0 <;> cases hb : s.basis b <;> simp_all
  · cases hr1 : s.basis r1 <;> cases hr0 : s.basis r0 <;> cases hb : s.basis b <;> simp_all

theorem divMod3LoopP_correct (r1 r0 : Wire) (h10 : r1 ≠ r0) :
    ∀ (ws : List Wire), ws.Nodup → r1 ∉ ws → r0 ∉ ws →
    ∀ (s : ECDSAAdd.State) (ms : List Bool),
      2 * (s.basis r1).toNat + (s.basis r0).toNat < 3 →
      let t := ECDSAAdd.run (divMod3LoopP r1 r0 ws) ms s
      let N := (2 * (s.basis r1).toNat + (s.basis r0).toNat) * 2 ^ ws.length + msbAddrVal ws s.basis
      t.phase = s.phase ∧
      msbAddrVal ws t.basis = N / 3 ∧
      2 * (t.basis r1).toNat + (t.basis r0).toNat = N % 3 ∧
      ∀ w, w ∉ r1 :: r0 :: ws → t.basis w = s.basis w := by
  intro ws; induction ws with
  | nil =>
    intro _ _ _ s ms hr
    simp only [divMod3LoopP, ECDSAAdd.run, List.length_nil, pow_zero, mul_one, msbAddrVal, add_zero]
    exact ⟨trivial, (Nat.div_eq_of_lt hr).symm, (Nat.mod_eq_of_lt hr).symm, fun _ _ => trivial⟩
  | cons b rest ih =>
    intro hnd hr1 hr0 s ms hr
    obtain ⟨hb_nr, hnd_r⟩ := List.nodup_cons.mp hnd
    have h1b : r1 ≠ b := fun e => hr1 (e ▸ List.mem_cons_self)
    have h0b : r0 ≠ b := fun e => hr0 (e ▸ List.mem_cons_self)
    have hr1_r : r1 ∉ rest := fun hm => hr1 (List.mem_cons_of_mem _ hm)
    have hr0_r : r0 ∉ rest := fun hm => hr0 (List.mem_cons_of_mem _ hm)
    rw [divMod3LoopP, ECDSAAdd.run_append]
    set s1 := ECDSAAdd.run (divMod3StepP r1 r0 b) (ms.take (ECDSAAdd.measurementCount (divMod3StepP r1 r0 b))) s
    have hst := divMod3StepP_correct r1 r0 b h10 h1b h0b s (ms.take (ECDSAAdd.measurementCount (divMod3StepP r1 r0 b))) hr
    have hr1_lt : 2 * (s1.basis r1).toNat + (s1.basis r0).toNat < 3 := by rw [hst.2.2.1]; exact Nat.mod_lt _ (by decide)
    have hih := ih hnd_r hr1_r hr0_r s1 (ms.drop (ECDSAAdd.measurementCount (divMod3StepP r1 r0 b))) hr1_lt
    set t := ECDSAAdd.run (divMod3LoopP r1 r0 rest) (ms.drop (ECDSAAdd.measurementCount (divMod3StepP r1 r0 b))) s1
    have hrest_eq : msbAddrVal rest s1.basis = msbAddrVal rest s.basis :=
      msbAddrVal_congr rest _ _ (fun w hw => hst.2.2.2 w (fun e => hr1_r (e ▸ hw)) (fun e => hr0_r (e ▸ hw)) (fun e => hb_nr (e ▸ hw)))
    have htb : t.basis b = s1.basis b :=
      hih.2.2.2 b (fun hm => by simp only [List.mem_cons] at hm; rcases hm with h | h | h; exact h1b h.symm; exact h0b h.symm; exact hb_nr h)
    set x := 2 * (2 * (s.basis r1).toNat + (s.basis r0).toNat) + (s.basis b).toNat
    set M := msbAddrVal rest s.basis
    set N' := (x % 3) * 2 ^ rest.length + M
    have hN_eq : (2 * (s.basis r1).toNat + (s.basis r0).toNat) * 2 ^ (b :: rest).length + msbAddrVal (b :: rest) s.basis =
        3 * ((x / 3) * 2 ^ rest.length) + N' := by
      have hdm : 3 * (x / 3) + x % 3 = x := Nat.div_add_mod x 3
      calc (2 * (s.basis r1).toNat + (s.basis r0).toNat) * 2 ^ (b :: rest).length + msbAddrVal (b :: rest) s.basis
          = (2 * (s.basis r1).toNat + (s.basis r0).toNat) * (2 * 2 ^ rest.length) +
              ((s.basis b).toNat * 2 ^ rest.length + M) := by
              simp only [List.length_cons, pow_succ', msbAddrVal, M]
        _ = x * 2 ^ rest.length + M := by dsimp only [x]; ring
        _ = (3 * (x / 3) + x % 3) * 2 ^ rest.length + M := by rw [hdm]
        _ = 3 * ((x / 3) * 2 ^ rest.length) + N' := by dsimp only [N']; ring
    have hN'_eq : (2 * (s1.basis r1).toNat + (s1.basis r0).toNat) * 2 ^ rest.length + msbAddrVal rest s1.basis = N' := by
      rw [hst.2.2.1, hrest_eq]
    refine ⟨hih.1.trans hst.1, ?_, ?_, fun w hw => ?_⟩
    · rw [hN_eq, Nat.mul_add_div (by decide : 0 < 3), ← hN'_eq, ← hih.2.1]
      simp only [msbAddrVal, htb]
      rw [hst.2.1]
    · rw [hih.2.2.1, hN'_eq, hN_eq, Nat.mul_add_mod]
    · have hw1 : w ≠ r1 := fun e => hw (e ▸ List.mem_cons_self)
      have hw0 : w ≠ r0 := fun e => hw (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have hwb : w ≠ b := fun e => hw (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hwr : w ∉ r1 :: r0 :: rest := fun hm => by
        simp only [List.mem_cons] at hm hw
        rcases hm with rfl | rfl | hm'
        · exact hw1 rfl
        · exact hw0 rfl
        · exact hw (Or.inr (Or.inr (Or.inr hm')))
      exact (hih.2.2.2 w hwr).trans (hst.2.2.2 w hw1 hw0 hwb)

theorem divMod3FwdP_correct (k : Nat) (hk : 1 ≤ k) (r1 r0 : Wire) (h10 : r1 ≠ r0)
    (hr1 : r1 ∉ bitsW k) (hr0 : r0 ∉ bitsW k)
    (s : ECDSAAdd.State) (ms : List Bool) (hcr1 : s.basis r1 = false) (hcr0 : s.basis r0 = false) :
    let t := ECDSAAdd.run (divMod3FwdP k r1 r0) ms s
    let a := tableAddressValue (bitsW k) s.basis
    t.phase = s.phase ∧
    msbAddrVal (((bitsW k).take (k - 1)).reverse) t.basis = a / 3 ∧
    t.basis (855 + (k - 1)) = false ∧
    2 * (t.basis r1).toNat + (t.basis r0).toNat = a % 3 ∧
    ∀ w, w ∉ r1 :: r0 :: bitsW k → t.basis w = s.basis w := by
  have hbMSB_mem : 855 + (k - 1) ∈ bitsW k := by rw [bitsW, List.mem_range'_1]; omega
  have hbits_eq : bitsW k = (bitsW k).take (k - 1) ++ [855 + (k - 1)] := by
    apply List.ext_getElem
    · simp [bitsW_len]; omega
    · intro i h1 h2
      rw [bitsW_len] at h1
      by_cases hilt : i < k - 1
      · rw [List.getElem_append_left (by simp [bitsW_len]; omega), List.getElem_take]
      · have hi : i = k - 1 := by omega
        subst hi
        rw [List.getElem_append_right (by simp [bitsW_len])]
        simp [bitsW]
  have ha_decomp : tableAddressValue (bitsW k) s.basis =
      (s.basis (855 + (k - 1))).toNat * 2 ^ (k - 1) + msbAddrVal (((bitsW k).take (k - 1)).reverse) s.basis := by
    conv_lhs => rw [← msbAddrVal_reverse_eq_tableAddressValue, hbits_eq]
    rw [List.reverse_append, List.reverse_singleton,
      List.singleton_append, msbAddrVal, List.length_reverse, List.length_take, bitsW_len,
      Nat.min_eq_left (by omega : k - 1 ≤ k)]
  have hrest_nd : (((bitsW k).take (k - 1)).reverse).Nodup :=
    List.nodup_reverse.mpr ((List.nodup_range' : (bitsW k).Nodup).sublist (List.take_sublist _ _))
  have hbMSB_nrest : 855 + (k - 1) ∉ ((bitsW k).take (k - 1)).reverse := by
    intro hm
    have hm' := List.mem_reverse.mp hm
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hm'
    simp only [List.length_take, bitsW_len] at hi
    rw [List.getElem_take] at heq
    simp only [bitsW, List.getElem_range'] at heq; omega
  have hr1_nrest : r1 ∉ ((bitsW k).take (k - 1)).reverse := fun hm => hr1 (List.mem_of_mem_take (List.mem_reverse.mp hm))
  have hr0_nrest : r0 ∉ ((bitsW k).take (k - 1)).reverse := fun hm => hr0 (List.mem_of_mem_take (List.mem_reverse.mp hm))
  have h0b : r0 ≠ 855 + (k - 1) := fun e => hr0 (e ▸ hbMSB_mem)
  have h1b : r1 ≠ 855 + (k - 1) := fun e => hr1 (e ▸ hbMSB_mem)
  unfold divMod3FwdP
  rw [ECDSAAdd.run_append]
  set s1 := ECDSAAdd.run [.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))] _ s
  have hs1_ph : s1.phase = s.phase := rfl
  have hs1_r1 : s1.basis r1 = false := by
    simp only [s1, ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_apply, h1b, h10, ↓reduceIte, hcr1]
  have hs1_r0 : s1.basis r0 = s.basis (855 + (k - 1)) := by
    simp only [s1, ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_apply, h0b, ↓reduceIte, hcr0, Bool.false_xor]
  have hs1_b : s1.basis (855 + (k - 1)) = false := by
    simp only [s1, ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_apply, h0b.symm, ↓reduceIte, hcr0, Bool.false_xor, Bool.xor_self]
  have hs1_out : ∀ w, w ≠ r0 → w ≠ 855 + (k - 1) → s1.basis w = s.basis w := fun w hw0 hwb => by
    simp only [s1, ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_apply, hwb, hw0, ↓reduceIte]
  have hr_lt : 2 * (s1.basis r1).toNat + (s1.basis r0).toNat < 3 := by
    rw [hs1_r1, Bool.toNat_false]; cases s1.basis r0 <;> decide
  have hlp := divMod3LoopP_correct r1 r0 h10 _ hrest_nd hr1_nrest hr0_nrest s1
    (ms.drop (ECDSAAdd.measurementCount [.CX (855 + (k - 1)) r0, .CX r0 (855 + (k - 1))])) hr_lt
  have hrest_eq : msbAddrVal (((bitsW k).take (k - 1)).reverse) s1.basis = msbAddrVal (((bitsW k).take (k - 1)).reverse) s.basis :=
    msbAddrVal_congr _ _ _ (fun w hw => hs1_out w (fun e => hr0_nrest (e ▸ hw)) (fun e => hbMSB_nrest (e ▸ hw)))
  have hlen_r : (((bitsW k).take (k - 1)).reverse).length = k - 1 := by
    simp [bitsW_len]
  have hN_eq : (2 * (s1.basis r1).toNat + (s1.basis r0).toNat) * 2 ^ (((bitsW k).take (k - 1)).reverse).length +
      msbAddrVal (((bitsW k).take (k - 1)).reverse) s1.basis = tableAddressValue (bitsW k) s.basis := by
    rw [hs1_r1, hs1_r0, hlen_r, hrest_eq, ha_decomp]; simp
  refine ⟨hlp.1.trans hs1_ph, by rw [hlp.2.1, hN_eq], ?_, by rw [hlp.2.2.1, hN_eq], fun w hw => ?_⟩
  · rw [hlp.2.2.2 (855 + (k - 1)) (by simp [h1b.symm, h0b.symm, hbMSB_nrest]), hs1_b]
  · have hw1 : w ≠ r1 := fun e => hw (e ▸ List.mem_cons_self)
    have hw0 : w ≠ r0 := fun e => hw (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hwb : w ∉ bitsW k := fun hm => hw (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hwn : w ∉ r1 :: r0 :: ((bitsW k).take (k - 1)).reverse := fun hm => by
      simp only [List.mem_cons, List.mem_reverse] at hm
      rcases hm with rfl | rfl | hm'
      · exact hw1 rfl
      · exact hw0 rfl
      · exact hwb (List.mem_of_mem_take hm')
    exact (hlp.2.2.2 w hwn).trans (hs1_out w hw0 (fun e => hwb (e ▸ hbMSB_mem)))

theorem run_reverse_cx_ccx (P : ECDSAAdd.Program)
    (hcx : ∀ g ∈ P, match g with | .CX a b => a ≠ b | .CCX a b c => a ≠ c ∧ b ≠ c | _ => False) :
    ∀ (s : ECDSAAdd.State) (m1 m2 : List Bool),
      ECDSAAdd.run P.reverse m2 (ECDSAAdd.run P m1 s) = s := by
  induction P with
  | nil => intro s _ _; rfl
  | cons g gs ih =>
    intro s m1 m2
    have hg := hcx g List.mem_cons_self
    have htl := ih (fun x hx => hcx x (List.mem_cons_of_mem _ hx))
    have h1 : ECDSAAdd.run (g :: gs) m1 s = ECDSAAdd.run gs m1 (ECDSAAdd.run [g] List.nil s) := by
      cases g <;> simp at hg <;> rfl
    rw [h1, List.reverse_cons, ECDSAAdd.run_append, htl]
    cases g with
    | CX a b =>
      simp only at hg
      simp only [ECDSAAdd.run, ECDSAAdd.writeBit]
      cases s with | mk ph bs =>
        simp only [ECDSAAdd.State.mk.injEq, true_and]
        funext w
        by_cases hwb : w = b
        · subst hwb; simp [Function.update_apply, hg]
        · simp [Function.update_apply, hwb]
    | CCX a b c =>
      simp only at hg
      simp only [ECDSAAdd.run, ECDSAAdd.writeBit]
      cases s with | mk ph bs =>
        simp only [ECDSAAdd.State.mk.injEq, true_and]
        funext w
        by_cases hwc : w = c
        · subst hwc; simp [Function.update_apply, hg.1, hg.2]
        · simp [Function.update_apply, hwc]
    | X _ => simp at hg
    | measureX _ _ _ => simp at hg

theorem divMod3InvP_correct (k : Nat) (hk : 1 ≤ k) (r1 r0 : Wire) (h10 : r1 ≠ r0)
    (hr1 : r1 ∉ bitsW k) (hr0 : r0 ∉ bitsW k) (s : ECDSAAdd.State) (m1 m2 : List Bool) :
    ECDSAAdd.run (divMod3InvP k r1 r0) m2 (ECDSAAdd.run (divMod3FwdP k r1 r0) m1 s) = s := by
  apply run_reverse_cx_ccx
  have hphys := (divMod3FwdP_physical k hk r1 r0 h10 hr1 hr0).1
  have hall_loop : ∀ ws, ∀ g ∈ divMod3LoopP r1 r0 ws, match g with | .CX _ _ => True | .CCX _ _ _ => True | _ => False := by
    intro ws; induction ws with
    | nil => intro g hg; simp [divMod3LoopP] at hg
    | cons b rest ih =>
      intro g hg; simp only [divMod3LoopP, List.mem_append] at hg
      rcases hg with h | h
      · simp only [divMod3StepP, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      · exact ih g h
  intro g hg
  have hp := hphys g hg
  unfold divMod3FwdP at hg; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl) | h
  · exact hp
  · exact hp
  · have hcc := hall_loop _ g h
    cases g <;> simp at hcc <;> (simp only [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate] at hp; tauto)

/-! ## Part 2. Truncated MSB-First Unary Tree `truncTreeMSB` -/

def truncTreeMSB : List Wire → Nat → Nat → UnaryActionTree
  | [], base, _ => .leaf base
  | b :: rest, base, limit =>
    let mid := base + 2 ^ rest.length
    if limit ≤ mid then truncTreeMSB rest base limit
    else .node b (truncTreeMSB rest base mid) (truncTreeMSB rest mid limit)

theorem truncTreeMSB_internalNodes (bits : List Wire) :
    ∀ (base limit : Nat), base < limit → limit ≤ base + 2 ^ bits.length →
      (truncTreeMSB bits base limit).internalNodes = limit - base - 1 := by
  induction bits with
  | nil => intro base limit h1 h2; simp only [List.length_nil, pow_zero] at h2; simp [truncTreeMSB, UnaryActionTree.internalNodes]; omega
  | cons b rest ih =>
    intro base limit h1 h2
    simp only [truncTreeMSB]
    split_ifs with hle
    · exact ih base limit h1 hle
    · simp only [UnaryActionTree.internalNodes]
      have hpos := Nat.two_pow_pos rest.length
      have hL := ih base (base + 2 ^ rest.length) (by omega) le_rfl
      have hR := ih (base + 2 ^ rest.length) limit (by omega) (by simp only [List.length_cons, pow_succ'] at h2; omega)
      omega

theorem truncTreeMSB_leaves (bits : List Wire) :
    ∀ (base limit : Nat), base < limit → limit ≤ base + 2 ^ bits.length →
      (truncTreeMSB bits base limit).leaves = limit - base := by
  intro base limit h1 h2
  have h := unaryAction_internalNodes_add_one (truncTreeMSB bits base limit)
  rw [truncTreeMSB_internalNodes bits base limit h1 h2] at h; omega

theorem truncTreeMSB_index_sub (bits : List Wire) :
    ∀ (base limit : Nat), (truncTreeMSB bits base limit).indexWires ⊆ bits := by
  induction bits with
  | nil => intro _ _ w hw; simp [truncTreeMSB, UnaryActionTree.indexWires] at hw
  | cons b rest ih =>
    intro base limit w hw
    simp only [truncTreeMSB] at hw
    split_ifs at hw
    · exact List.mem_cons_of_mem _ (ih base limit hw)
    · simp only [UnaryActionTree.indexWires, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | h | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
      · exact List.mem_cons_of_mem _ (ih _ _ h)

theorem truncTreeMSB_layout (bits : List Wire) :
    ∀ (ancillas : List Wire) (q : Wire) (base limit : Nat),
      bits.length ≤ ancillas.length → (q :: bits ++ ancillas).Nodup →
      (truncTreeMSB bits base limit).Layout q ancillas := by
  induction bits with
  | nil =>
    intro ancillas q base limit _ hn
    exact UnaryActionTree.Layout.leaf base q ancillas (by simpa [UnaryActionTree.indexWires] using hn)
  | cons b rest ih =>
    intro ancillas q base limit hlen hn
    cases ancillas with
    | nil => simp at hlen
    | cons path restA =>
      have hsub_nd : (q :: (truncTreeMSB (b :: rest) base limit).indexWires.dedup ++ path :: restA).Nodup := by
        have hidx_sub : (truncTreeMSB (b :: rest) base limit).indexWires.dedup ⊆ b :: rest :=
          fun w hw => truncTreeMSB_index_sub (b :: rest) base limit (List.mem_dedup.mp hw)
        have hcnt := List.nodup_iff_count.mp hn
        have hded_nd : (truncTreeMSB (b :: rest) base limit).indexWires.dedup.Nodup := List.nodup_dedup _
        have hcnt_d := List.nodup_iff_count.mp hded_nd
        apply List.nodup_iff_count.mpr; intro w
        have h1 := hcnt w; have h2 := hcnt_d w
        have hle : (truncTreeMSB (b :: rest) base limit).indexWires.dedup.count w ≤ (b :: rest).count w := by
          by_cases hm : w ∈ (truncTreeMSB (b :: rest) base limit).indexWires.dedup
          · have := List.count_pos_iff.mpr (hidx_sub hm); omega
          · rw [List.count_eq_zero.mpr hm]; exact Nat.zero_le _
        simp only [List.count_cons, List.count_append] at h1 hle ⊢; omega
      simp only [truncTreeMSB]
      split_ifs with hle
      · have hn_rest : (q :: rest ++ path :: restA).Nodup := by
          have hcnt := List.nodup_iff_count.mp hn
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          simp only [List.count_cons, List.count_append] at this ⊢; omega
        exact ih (path :: restA) q base limit (by simp at hlen ⊢; omega) hn_rest
      · have hdrop : (rest ++ path :: restA).Nodup :=
          (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
        have hchild : (path :: rest ++ restA).Nodup := List.perm_middle.nodup_iff.mp hdrop
        have hlocal : (q :: (UnaryActionTree.node b (truncTreeMSB rest base (base + 2 ^ rest.length))
            (truncTreeMSB rest (base + 2 ^ rest.length) limit)).indexWires.dedup ++ path :: restA).Nodup := by
          simpa only [truncTreeMSB, if_neg hle] using hsub_nd
        exact UnaryActionTree.Layout.node b q path _ _ restA hlocal
          (ih restA path base (base + 2 ^ rest.length) (by simpa using hlen) hchild)
          (ih restA path (base + 2 ^ rest.length) limit (by simpa using hlen) hchild)

theorem truncTreeMSB_route (bits : List Wire) :
    ∀ (base limit : Nat) (s : BasisState),
      msbAddrVal bits s < limit - base →
      (truncTreeMSB bits base limit).routeLabel s = base + msbAddrVal bits s := by
  induction bits with
  | nil => intro base limit s _; simp [truncTreeMSB, UnaryActionTree.routeLabel, msbAddrVal]
  | cons b rest ih =>
    intro base limit s hlt
    simp only [truncTreeMSB]
    split_ifs with hle
    · change limit ≤ base + 2 ^ rest.length at hle
      have hb0 : s b = false := by
        cases hb : s b
        · rfl
        · exfalso
          simp only [msbAddrVal, hb, Bool.toNat_true, one_mul] at hlt
          have hpow : 0 < 2 ^ rest.length := Nat.two_pow_pos _
          omega
      simp only [msbAddrVal, hb0, Bool.toNat_false, zero_mul, zero_add] at hlt ⊢
      exact ih base limit s hlt
    · change ¬(limit ≤ base + 2 ^ rest.length) at hle
      simp only [UnaryActionTree.routeLabel]
      cases hb : s b
      · simp only [Bool.false_eq_true, ↓reduceIte, msbAddrVal, hb, Bool.toNat_false, zero_mul, zero_add]
        have hlt' : msbAddrVal rest s < base + 2 ^ rest.length - base := by
          have := msbAddrVal_lt rest s; omega
        exact ih base (base + 2 ^ rest.length) s hlt'
      · simp only [↓reduceIte, msbAddrVal, hb, Bool.toNat_true, one_mul] at hlt ⊢
        have hpow : 0 < 2 ^ rest.length := Nat.two_pow_pos _
        have hlt' : msbAddrVal rest s < limit - (base + 2 ^ rest.length) := by omega
        rw [ih (base + 2 ^ rest.length) limit s hlt']
        omega

attribute [local irreducible] truncTreeMSB

/-! ## Part 3. `SSKR3` Swap Network (`512` Tof) & Wire Geometry Inside `cleanData793` -/

def buf0 : List Wire := cleanData793.take 256
def buf1 : List Wire := (cleanData793.drop 256).take 256
def buf2 : List Wire := (cleanData793.drop 512).take 256
def rem1 : Wire := cleanData793[768]'(by rw [cleanData793_len]; decide)
def rem0 : Wire := cleanData793[769]'(by rw [cleanData793_len]; decide)
def paths16_3 : List Wire := (cleanData793.drop 770).take 16
def root3 : Wire := cleanData793[786]'(by rw [cleanData793_len]; decide)

theorem buf0_eq_cWord : buf0 = cWord := rfl
theorem buf0_len : buf0.length = 256 := by simp [buf0, cleanData793_len]
theorem buf1_len : buf1.length = 256 := by simp [buf1, cleanData793_len]
theorem buf2_len : buf2.length = 256 := by simp [buf2, cleanData793_len]
theorem paths16_3_len : paths16_3.length = 16 := by simp [paths16_3, cleanData793_len]

theorem all787_eq : buf0 ++ buf1 ++ buf2 ++ [rem1, rem0] ++ paths16_3 ++ [root3] = cleanData793.take 787 := by
  have h1 : buf0 ++ buf1 = cleanData793.take 512 := by
    unfold buf0 buf1; rw [← List.take_add]
  have h2 : buf0 ++ buf1 ++ buf2 = cleanData793.take 768 := by
    rw [h1]; unfold buf2; rw [← List.take_add]
  have h3 : cleanData793.take 768 ++ [rem1] = cleanData793.take 769 := by
    rw [← List.take_concat_get' cleanData793 768 (by rw [cleanData793_len]; decide)]; rfl
  have h4 : cleanData793.take 769 ++ [rem0] = cleanData793.take 770 := by
    rw [← List.take_concat_get' cleanData793 769 (by rw [cleanData793_len]; decide)]; rfl
  have h5 : cleanData793.take 770 ++ paths16_3 = cleanData793.take 786 := by
    unfold paths16_3; rw [← List.take_add]
  have h6 : cleanData793.take 786 ++ [root3] = cleanData793.take 787 := by
    rw [← List.take_concat_get' cleanData793 786 (by rw [cleanData793_len]; decide)]; rfl
  rw [h2]
  have hcons : [rem1, rem0] = [rem1] ++ [rem0] := rfl
  rw [hcons, ← List.append_assoc, h3, h4, h5, h6]

theorem all787_nodup : (buf0 ++ buf1 ++ buf2 ++ [rem1, rem0] ++ paths16_3 ++ [root3]).Nodup := by
  rw [all787_eq]; exact cleanData793_nodup.sublist (List.take_sublist 787 _)

theorem all787_sub_cleanData793 : buf0 ++ buf1 ++ buf2 ++ [rem1, rem0] ++ paths16_3 ++ [root3] ⊆ cleanData793 := by
  rw [all787_eq]; exact fun _ h => List.mem_of_mem_take h

theorem buf012_sub_cleanData793 : buf0 ++ buf1 ++ buf2 ⊆ cleanData793 := fun _ hw =>
  all787_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)))

theorem buf012_nodup : (buf0 ++ buf1 ++ buf2).Nodup := by
  have h := List.nodup_iff_count.mp all787_nodup
  apply List.nodup_iff_count.mpr; intro w; have := h w
  simp only [List.count_append] at this ⊢; omega

theorem rem1_ne_rem0 : rem1 ≠ rem0 :=
  getElem_ne_of_nodup cleanData793_nodup _ _ (by decide)

theorem rem_not_bitsW (k : Nat) (hk : k = 16 ∨ k = 17) : rem1 ∉ bitsW k ∧ rem0 ∉ bitsW k := by
  have hsub (w : Wire) (hw : w ∈ cleanData793) : w ∉ bitsW k := fun hb => by
    have hcd := (mem_cleanData793_iff w).mp hw
    rw [bitsW, List.mem_range'_1] at hb
    rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
  exact ⟨hsub rem1 (List.getElem_mem _), hsub rem0 (List.getElem_mem _)⟩

theorem root3_mem_cleanData793 : root3 ∈ cleanData793 := List.getElem_mem _
theorem rem1_mem_cleanData793 : rem1 ∈ cleanData793 := List.getElem_mem _
theorem rem0_mem_cleanData793 : rem0 ∈ cleanData793 := List.getElem_mem _

theorem buf1_eq_slice : buf1 = (cleanData793.drop 256).take 256 := rfl
theorem elem512_mem_buf2 : cleanData793[512]'(by rw [cleanData793_len]; decide) ∈ buf2 := by
  unfold buf2; rw [List.mem_iff_getElem]; exact ⟨0, by simp [cleanData793_len], by simp⟩
theorem elem513_mem_buf2 : cleanData793[513]'(by rw [cleanData793_len]; decide) ∈ buf2 := by
  unfold buf2; rw [List.mem_iff_getElem]; exact ⟨1, by simp [cleanData793_len], by simp⟩
theorem elem514_mem_buf2 : cleanData793[514]'(by rw [cleanData793_len]; decide) ∈ buf2 := by
  unfold buf2; rw [List.mem_iff_getElem]; exact ⟨2, by simp [cleanData793_len], by simp⟩

attribute [local irreducible] buf0 buf1 buf2 rem1 rem0 paths16_3 root3

def swap3P : ECDSAAdd.Program :=
  swapLayer rem0 buf0 buf1 ++ swapLayer rem1 buf0 buf2

theorem swap3P_counts : ECDSAAdd.toffoliCount swap3P = 512 ∧ ECDSAAdd.measurementCount swap3P = 0 := by
  unfold swap3P
  rw [ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    swapLayer_toff rem0 buf0 buf1, swapLayer_toff rem1 buf0 buf2,
    swapLayer_meas, swapLayer_meas, buf0_len, buf1_len, buf2_len]
  exact ⟨rfl, rfl⟩

theorem swap3P_slots : ECDSAAdd.Challenge.gateSlots swap3P = 1536 := by
  unfold swap3P
  rw [ECDSAAdd.Challenge.gateSlots_append, swapLayer_slots, swapLayer_slots, buf0_len, buf1_len, buf2_len]
  decide

theorem swap3P_wires : ECDSAAdd.wires swap3P ⊆ cleanData793.toFinset := by
  unfold swap3P
  rw [ECDSAAdd.wires_append]
  have hsub := all787_sub_cleanData793
  refine Finset.union_subset ((swapLayer_wires rem0 buf0 buf1).trans ?_) ((swapLayer_wires rem1 buf0 buf2).trans ?_)
  · intro w hw
    have hm := List.mem_toFinset.mp hw
    apply List.mem_toFinset.mpr; apply hsub
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm ⊢; tauto
  · intro w hw
    have hm := List.mem_toFinset.mp hw
    apply List.mem_toFinset.mpr; apply hsub
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm ⊢; tauto

theorem swap3P_physical : GatePhysical swap3P := by
  have hcnt := List.nodup_iff_count.mp all787_nodup
  have hvalid_to_phys : ∀ i : ECDSAAdd.Instr, ECDSAAdd.Challenge.instructionValid i → ECDSAAdd.RecordedQuantum.PhysicalInstr (.gate i) := by
    intro i hi; cases i with
    | X _ => trivial
    | CX _ _ => simp only [ECDSAAdd.Challenge.instructionValid, ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate] at hi ⊢; tauto
    | CCX _ _ _ => simp only [ECDSAAdd.Challenge.instructionValid, ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate] at hi ⊢; tauto
    | measureX _ _ _ => trivial
  have hnd01 : (buf0 ++ buf1).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this ⊢; omega
  have hnd02 : (buf0 ++ buf2).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this ⊢; omega
  have hr0_n : rem0 ∉ buf0 ++ buf1 := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem0
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
  have hr1_n : rem1 ∉ buf0 ++ buf2 := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem1
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
  unfold swap3P; rw [gatePhysical_append]
  exact ⟨fun i hi => hvalid_to_phys i (swapLayer_valid rem0 buf0 buf1 hr0_n hnd01 i hi),
         fun i hi => hvalid_to_phys i (swapLayer_valid rem1 buf0 buf2 hr1_n hnd02 i hi)⟩

theorem swap3P_correct (s : ECDSAAdd.State) (ms : List Bool)
    (hr : 2 * (s.basis rem1).toNat + (s.basis rem0).toNat < 3) :
    let t := ECDSAAdd.run swap3P ms s
    t.phase = s.phase ∧
    (∀ w, w ∉ buf0 → w ∉ buf1 → w ∉ buf2 → t.basis w = s.basis w) ∧
    (∀ i (h0 : i < buf0.length) (h1 : i < buf1.length) (h2 : i < buf2.length),
      let r := 2 * (s.basis rem1).toNat + (s.basis rem0).toNat
      t.basis buf0[i] = (if r = 0 then s.basis buf0[i] else if r = 1 then s.basis buf1[i] else s.basis buf2[i]) ∧
      t.basis buf1[i] = (if r = 1 then s.basis buf0[i] else s.basis buf1[i]) ∧
      t.basis buf2[i] = (if r = 2 then s.basis buf0[i] else s.basis buf2[i])) := by
  have hcnt := List.nodup_iff_count.mp all787_nodup
  have hnd01 : (buf0 ++ buf1).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this ⊢; omega
  have hnd02 : (buf0 ++ buf2).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this ⊢; omega
  have hr0_n : rem0 ∉ buf0 ++ buf1 := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem0
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
  have hr1_n : rem1 ∉ buf0 ++ buf2 := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem1
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
  have hr1_n01 : rem1 ∉ buf0 ∧ rem1 ∉ buf1 := by
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem1
      simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h2; omega
    · have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem1
      simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h2; omega
  have hb1_n02 (i : Nat) (h1 : i < buf1.length) : buf1[i] ∉ buf0 ∧ buf1[i] ∉ buf2 := by
    have hm := List.getElem_mem h1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a := List.count_pos_iff.mpr hm; have b := List.count_pos_iff.mpr h
      have c := hcnt buf1[i]; simp only [List.count_append] at c; omega
    · have a := List.count_pos_iff.mpr hm; have b := List.count_pos_iff.mpr h
      have c := hcnt buf1[i]; simp only [List.count_append] at c; omega
  have hb2_n01 (i : Nat) (h2 : i < buf2.length) : buf2[i] ∉ buf0 ∧ buf2[i] ∉ buf1 := by
    have hm := List.getElem_mem h2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have a := List.count_pos_iff.mpr hm; have b := List.count_pos_iff.mpr h
      have c := hcnt buf2[i]; simp only [List.count_append] at c; omega
    · have a := List.count_pos_iff.mpr hm; have b := List.count_pos_iff.mpr h
      have c := hcnt buf2[i]; simp only [List.count_append] at c; omega
  unfold swap3P
  rw [ECDSAAdd.run_append]
  set s1 := ECDSAAdd.run (swapLayer rem0 buf0 buf1) _ s
  obtain ⟨hp1, hf1, hs1⟩ := swapLayer_run rem0 buf0 buf1 hr0_n hnd01 (buf0_len.trans buf1_len.symm) s _
  obtain ⟨hp2, hf2, hs2⟩ := swapLayer_run rem1 buf0 buf2 hr1_n hnd02 (buf0_len.trans buf2_len.symm) s1 (ms.drop _)
  have hs1_r1 : s1.basis rem1 = s.basis rem1 := hf1 rem1 hr1_n01.1 hr1_n01.2
  refine ⟨hp2.trans hp1, fun w hw0 hw1 hw2 => (hf2 w hw0 hw2).trans (hf1 w hw0 hw1), fun i h0 h1 h2 => ?_⟩
  have hA := hs1 i h0 h1
  have hB := hs2 i h0 h2
  have hb1_stay := hf2 buf1[i] (hb1_n02 i h1).1 (hb1_n02 i h1).2
  have hb2_stay := hf1 buf2[i] (hb2_n01 i h2).1 (hb2_n01 i h2).2
  rw [hB.1, hB.2, hb1_stay, hA.1, hA.2, hb2_stay, hs1_r1]
  cases hr1 : s.basis rem1 <;> cases hr0 : s.basis rem0 <;> simp_all

attribute [local irreducible] swap3P

/-! ## Part 4. Complete `sskr3Step` (`λ = 3` Truncated Select + `swap3P` + X-Measure-Garbage) -/

def ss3Limit (k : Nat) : Nat := (2 ^ k + 2) / 3
def ss3Nodes (k : Nat) : Nat := ss3Limit k - 1
def selBits3MSB (k : Nat) : List Wire := ((bitsW k).take (k - 1)).reverse
def tree3 (k : Nat) : UnaryActionTree := truncTreeMSB (selBits3MSB k) 0 (ss3Limit k)

def ss3Row (a j : Nat) : Nat :=
  if a % 3 = j then 3 * (a / 3) else 3 * (a / 3) + j

def ss3FieldPorts (k : Nat) (rowFn : Nat → Nat) (field : PointField) (targets : List Wire)
    (hlen : targets.length = 256) : List (LookupPort (2 ^ k)) :=
  List.ofFn (fun i : Fin targets.length =>
    ⟨fun q => ⟨rows1355 k (rowFn q), field, ⟨i.val, by omega⟩⟩, true, targets[i]⟩)

theorem ss3FieldPorts_targets (k : Nat) (rowFn : Nat → Nat) (field : PointField) (targets : List Wire)
    (hlen : targets.length = 256) :
    (ss3FieldPorts k rowFn field targets hlen).map LookupPort.target = targets := by
  apply List.ext_getElem
  · simp [ss3FieldPorts]
  · intro i h1 h2; simp [ss3FieldPorts]

def sel3Ports (k : Nat) (field : PointField) : List (LookupPort (2 ^ k)) :=
  ss3FieldPorts k (fun q => 3 * q) field buf0 buf0_len ++
  ss3FieldPorts k (fun q => 3 * q + 1) field buf1 buf1_len ++
  ss3FieldPorts k (fun q => 3 * q + 2) field buf2 buf2_len

def garb3Ports (k : Nat) (field : PointField) : List (LookupPort (2 ^ k)) :=
  ss3FieldPorts k (fun a => ss3Row a 1) field buf1 buf1_len ++
  ss3FieldPorts k (fun a => ss3Row a 2) field buf2 buf2_len

def out3Ports (k : Nat) (field : PointField) : List (LookupPort (2 ^ k)) :=
  ss3FieldPorts k id field buf0 buf0_len

theorem tree3_nodes {k : Nat} (hk : k = 16 ∨ k = 17) : (tree3 k).internalNodes = ss3Nodes k := by
  dsimp only [tree3, ss3Nodes]
  have h := truncTreeMSB_internalNodes (selBits3MSB k) 0 (ss3Limit k)
    (by rcases hk with rfl | rfl <;> decide)
    (by simp only [selBits3MSB, List.length_reverse, List.length_take, bitsW_len]; rcases hk with rfl | rfl <;> decide)
  exact h.trans (by omega)

theorem tree3_layout {k : Nat} (hk : k = 16 ∨ k = 17) : (tree3 k).Layout root3 paths16_3 := by
  dsimp only [tree3]
  apply truncTreeMSB_layout
  · simp only [selBits3MSB, List.length_reverse, List.length_take, bitsW_len, paths16_3_len]
    rcases hk with rfl | rfl <;> omega
  · have hnd_p : (root3 :: paths16_3).Nodup := by
      have hcnt := List.nodup_iff_count.mp all787_nodup
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hnd_b : (selBits3MSB k).Nodup :=
      List.nodup_reverse.mpr ((List.nodup_range' : (bitsW k).Nodup).sublist (List.take_sublist _ _))
    have hdisj : ∀ w ∈ selBits3MSB k, w ∉ root3 :: paths16_3 := fun w hw hm => by
      have hwb : w ∈ bitsW k := List.mem_of_mem_take (List.mem_reverse.mp hw)
      have hwc : w ∈ cleanData793 := all787_sub_cleanData793 (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm ⊢; tauto)
      have hcd := (mem_cleanData793_iff w).mp hwc
      rw [bitsW, List.mem_range'_1] at hwb
      rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
    have hcnt_p := List.nodup_iff_count.mp hnd_p
    have hcnt_b := List.nodup_iff_count.mp hnd_b
    apply List.nodup_iff_count.mpr; intro w
    have hp := hcnt_p w; have hb := hcnt_b w
    by_cases hwb : w ∈ selBits3MSB k
    · have hnp := List.count_eq_zero.mpr (hdisj w hwb)
      simp only [List.count_cons, List.count_append] at hnp hp ⊢; omega
    · have hzb := List.count_eq_zero.mpr hwb
      simp only [List.count_cons, List.count_append] at hp ⊢; omega

def sel3Ops (k : Nat) (field : PointField) : List (LookupOp (2 ^ k)) :=
  unaryLookupOps (portLeaf (sel3Ports k field)) (tree3 k) root3 paths16_3

def sel3Raw (k : Nat) (field : PointField) :
    Straight (2 ^ k) 0 (0 + lookupMeasurements (sel3Ops k field)) :=
  lookupProgram (2 ^ k) (sel3Ops k field) 0

theorem sel3Raw_meas {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    lookupMeasurements (sel3Ops k field) = ss3Nodes k := by
  rw [sel3Ops, unaryLookupOps_measurements _ _ _ _ (tree3_layout hk), tree3_nodes hk]

theorem sel3Raw_residue (k : Nat) (field : PointField) :
    AndGadget.residue (sel3Raw k field) = 0 := by
  rw [sel3Raw, WEXCredit.residue_lookup, sel3Ops]
  exact WEXCredit.residue_unary _ (WEXCredit.residue_port_leaf _) _ _ _

theorem sel3Raw_added {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    AndGadget.added (sel3Raw k field) = ss3Nodes k := by
  have hres := sel3Raw_residue k field
  have he := WEXCredit.exact_t _ hres (fun _ => false) Fin.elim0
  have ht : ((sel3Raw k field).instantiate (fun _ => false) Fin.elim0).tCount = 7 * ss3Nodes k := by
    rw [sel3Raw, lookupProgram_tCount, sel3Ops, unaryLookupOps_circuit]
    simp only [portLeaf_source]
    exact (tableLookup_tCount (portMask (fun _ => false) (sel3Ports k field)) (tree3 k) root3 paths16_3 (tree3_layout hk)).trans
      (by rw [tree3_nodes hk])
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (he.symm.trans ht)

theorem sel3Raw_wf {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    (sel3Raw k field).WellFormed := by
  apply lookupProgram_wellFormed
  apply unaryLookupOps_physical _ _ _ _ (tree3_layout hk)
  intro l c hc g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  change c ≠ p.target
  intro he; subst he
  have hpt : p.target ∈ buf0 ++ buf1 ++ buf2 := by
    have htar : portTargets (sel3Ports k field) = buf0 ++ buf1 ++ buf2 := by
      simp only [sel3Ports, portTargets, List.map_append]
      rw [show (ss3FieldPorts k (fun q => 3 * q) field buf0 buf0_len).map LookupPort.target = buf0 from ss3FieldPorts_targets _ _ _ _ _,
          show (ss3FieldPorts k (fun q => 3 * q + 1) field buf1 buf1_len).map LookupPort.target = buf1 from ss3FieldPorts_targets _ _ _ _ _,
          show (ss3FieldPorts k (fun q => 3 * q + 2) field buf2 buf2_len).map LookupPort.target = buf2 from ss3FieldPorts_targets _ _ _ _ _]
    rw [← htar]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hcnt := List.nodup_iff_count.mp all787_nodup
  have h1 := List.count_pos_iff.mpr hpt
  have h2 := hcnt p.target
  simp only [List.mem_cons] at hc
  rcases hc with h | hm
  · rw [h] at h1 h2
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
  · have h3 := List.count_pos_iff.mpr hm
    simp only [List.count_append, List.count_cons] at h1 h2 h3; omega

theorem sel3Raw_wires {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    ChallengeMigration.straightWires (sel3Raw k field) ⊆ (List.range' 2 1319).filter (· ≠ 872) := by
  let S := (List.range' 2 1319).filter (· ≠ 872)
  have hsub_1340 : ∀ w, w ∈ bitsW k ∨ w ∈ cleanData793 → w ∈ S := fun w hw => by
    apply List.mem_filter.mpr
    rcases hw with h | h
    · rw [bitsW, List.mem_range'_1] at h; rcases hk with rfl | rfl <;> exact ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, by simp; omega⟩
    · have hcd := (mem_cleanData793_iff w).mp h; rcases hcd with h | h | h | h | h <;> exact ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, by simp; omega⟩
  have htar : portTargets (sel3Ports k field) = buf0 ++ buf1 ++ buf2 := by
    simp only [sel3Ports, portTargets, List.map_append]
    rw [show (ss3FieldPorts k (fun q => 3 * q) field buf0 buf0_len).map LookupPort.target = buf0 from ss3FieldPorts_targets _ _ _ _ _,
        show (ss3FieldPorts k (fun q => 3 * q + 1) field buf1 buf1_len).map LookupPort.target = buf1 from ss3FieldPorts_targets _ _ _ _ _,
        show (ss3FieldPorts k (fun q => 3 * q + 2) field buf2 buf2_len).map LookupPort.target = buf2 from ss3FieldPorts_targets _ _ _ _ _]
  have hgate_w : ∀ (gs : List (TemplateGate (2 ^ k))) (s : Nat),
      (∀ g ∈ gs, ∀ w ∈ templateGateWires g, w ∈ S) →
      ChallengeMigration.straightWires (gateProgram (n := 2 ^ k) (cursor := s) gs) ⊆ S := by
    intro gs; induction gs with
    | nil => intro _ _ w hw; simp [gateProgram, ChallengeMigration.straightWires] at hw
    | cons g gs ih =>
      intro s hg w hw
      simp only [gateProgram, ChallengeMigration.straightWires, List.mem_append] at hw
      rcases hw with h | h
      · exact hg g List.mem_cons_self w h
      · exact ih s (fun x hx => hg x (List.mem_cons_of_mem _ hx)) h
  have hlp_w : ∀ (ops : List (LookupOp (2 ^ k))) (s : Nat),
      (∀ op ∈ ops, match op with
        | .gates gs => ∀ g ∈ gs, ∀ w ∈ templateGateWires g, w ∈ S
        | .erase a b t => a ∈ S ∧ b ∈ S ∧ t ∈ S) →
      ChallengeMigration.straightWires (lookupProgram (2 ^ k) ops s) ⊆ S := by
    intro ops; induction ops with
    | nil => intro _ _ w hw; simp [lookupProgram, ChallengeMigration.straightWires] at hw
    | cons op ops ih =>
      intro s hop w hw
      have ho := hop op List.mem_cons_self
      have hrest := fun o hm => hop o (List.mem_cons_of_mem _ hm)
      cases op with
      | gates gs =>
        simp only [lookupProgram, straightWires_append, List.mem_append] at hw
        exact hw.elim (fun h => hgate_w gs s ho h) (fun h => ih s hrest h)
      | erase a b t =>
        simp only [lookupProgram, straightWires_castFinish, straightWires_append, List.mem_append] at hw
        rcases hw with h | h
        · simp only [andEraseProgram, recordGates, controlledZ, ChallengeMigration.straightWires,
            gateWires, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
        · exact ih (s + 1) hrest h
  have hu_w : ∀ (tr : UnaryActionTree) (q : Wire) (anc : List Wire),
      q ∈ S → (∀ w ∈ tr.indexWires, w ∈ S) → (∀ w ∈ anc, w ∈ S) →
      ∀ op ∈ unaryLookupOps (portLeaf (sel3Ports k field)) tr q anc, match op with
        | .gates gs => ∀ g ∈ gs, ∀ w ∈ templateGateWires g, w ∈ S
        | .erase a b t => a ∈ S ∧ b ∈ S ∧ t ∈ S := by
    intro tr; induction tr with
    | leaf l =>
      intro q anc hq _ _ op hop
      simp only [unaryLookupOps, List.mem_singleton] at hop; subst hop
      intro g hg w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      simp only [templateGateWires, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hq
      · apply hsub_1340; right; apply all787_sub_cleanData793
        have hpm : p.target ∈ buf0 ++ buf1 ++ buf2 := htar ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
        simp only [List.mem_append] at hpm ⊢; tauto
    | node bit z o ihz iho =>
      intro q anc hq hi ha op hop
      cases anc with
      | nil => simp [unaryLookupOps] at hop
      | cons path rest =>
        have hbit : bit ∈ S := hi bit (by simp [UnaryActionTree.indexWires])
        have hpath : path ∈ S := ha path List.mem_cons_self
        have hrest : ∀ w ∈ rest, w ∈ S := fun w hw => ha w (List.mem_cons_of_mem _ hw)
        have hz := ihz path rest hpath (fun w hw => hi w (by simp [UnaryActionTree.indexWires, hw])) hrest
        have ho := iho path rest hpath (fun w hw => hi w (by simp [UnaryActionTree.indexWires, hw])) hrest
        simp only [unaryLookupOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with (((rfl | h) | rfl) | h) | rfl | rfl | rfl | rfl
        · intro g hg w hw; obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
          simp only [computeZeroAnd, List.mem_cons, List.not_mem_nil, or_false] at hg0
          rcases hg0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [templateGateWires, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw;
             rcases hw with rfl | rfl | rfl <;> assumption)
        · exact hz op h
        · intro g hg w hw; simp only [ordinaryOp, List.map_cons, List.map_nil, List.mem_singleton] at hg; subst hg
          simp only [templateGateWires, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> assumption
        · exact ho op h
        · intro g hg w hw; simp only [ordinaryOp, List.map_cons, List.map_nil, List.mem_singleton] at hg; subst hg
          simp only [templateGateWires, gateWires, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> assumption
        · intro g hg w hw; simp only [ordinaryOp, List.map_cons, List.map_nil, List.mem_singleton] at hg; subst hg
          simp only [templateGateWires, gateWires, List.mem_singleton] at hw; subst hw; exact hbit
        · exact ⟨hq, hbit, hpath⟩
        · intro g hg w hw; simp only [ordinaryOp, List.map_cons, List.map_nil, List.mem_singleton] at hg; subst hg
          simp only [templateGateWires, gateWires, List.mem_singleton] at hw; subst hw; exact hbit
  apply hlp_w
  apply hu_w
  · exact hsub_1340 root3 (Or.inr root3_mem_cleanData793)
  · intro w hw
    exact hsub_1340 w (Or.inl (List.mem_of_mem_take (List.mem_reverse.mp (truncTreeMSB_index_sub _ _ _ hw))))
  · intro w hw
    exact hsub_1340 w (Or.inr (all787_sub_cleanData793 (by simp [hw])))

theorem sel3Raw_slots {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) :
    (sel3Raw k field).gateSlots ≤ 768 * (ss3Nodes k + 1) + 10 * ss3Nodes k := by
  rw [sel3Raw, ChallengeMigration.lookupProgram_slots, sel3Ops]
  have hlen : ∀ l q, (portLeaf (sel3Ports k field) l q).length ≤ 768 := fun l q => by
    simp only [portLeaf, sel3Ports, List.length_map, List.length_append, ss3FieldPorts, List.length_ofFn,
      buf0_len, buf1_len, buf2_len]
    omega
  exact (unaryLookupOps_slots_le _ 768 hlen _ _ _).trans (by rw [tree3_nodes hk])

theorem sel3Compiled_finish {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    (compileLower qWire yWire (sel3Raw k field) s Fin.elim0).finish = s + 2 * ss3Nodes k := by
  have hfin := compileLower_finish qWire yWire (sel3Raw k field) s Fin.elim0
  have hmeas := sel3Raw_meas hk field
  have hadd := sel3Raw_added hk field
  omega

def sel3Compiled {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    Straight (2 ^ k) s (s + 2 * ss3Nodes k) :=
  castStraight (sel3Compiled_finish hk field s) (compileLower qWire yWire (sel3Raw k field) s Fin.elim0).program

theorem sel3Compiled_props {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    (sel3Compiled hk field s).WellFormed ∧
    removed 21 (sel3Compiled hk field s) = 0 ∧
    (∀ read h, ((sel3Compiled hk field s).instantiate read h).tCount ≤ 4 * ss3Nodes k) ∧
    (sel3Compiled hk field s).gateSlots ≤ 4 * (768 * (ss3Nodes k + 1) + 28 * ss3Nodes k) ∧
    ChallengeMigration.straightWires (sel3Compiled hk field s) ⊆ support1342k k := by
  have hsup := sel3Raw_wires hk field
  have hnq : qWire ∉ ChallengeMigration.straightWires (sel3Raw k field) := fun hm => by
    have := List.mem_range'_1.mp (List.mem_filter.mp (hsup hm)).1; simp [qWire] at this
  have hny : yWire ∉ ChallengeMigration.straightWires (sel3Raw k field) := fun hm => by
    have := List.mem_range'_1.mp (List.mem_filter.mp (hsup hm)).1; simp [yWire] at this
  have hadd := sel3Raw_added hk field
  have hres := sel3Raw_residue k field
  have hcast_wf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ h; exact h
  have hcast_rem : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  have hcast_t : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1) read h,
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  have hcast_w : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sel3Compiled; exact hcast_wf _ _ (compileLower_wellFormed qWire yWire _ s Fin.elim0
      (fresh_of_not_mem_straightWires _ _ hnq) (fresh_of_not_mem_straightWires _ _ hny) (by decide) (sel3Raw_wf hk field))
  · unfold sel3Compiled; rw [hcast_rem, compileLower_removed18]; exact removed18_zero_of_residue _ hres
  · intro read h; unfold sel3Compiled; rw [hcast_t]
    have hc := compileLower_tCount qWire yWire (sel3Raw k field) s Fin.elim0 read h
    have hw := ConditionalCatalyst.weight4_zero (sel3Raw k field) hres
    rw [hadd] at hw; exact hc.trans (le_of_eq hw)
  · unfold sel3Compiled; rw [hcast_sl]
    have hcl := compileLower_slots qWire yWire (sel3Raw k field) s Fin.elim0
    have hsl := sel3Raw_slots hk field
    rw [hadd] at hcl; omega
  · unfold sel3Compiled; rw [hcast_w]
    exact compileLower_straightWires qWire yWire _ (support1342k k)
      (fun w hw => by
        have hf := List.mem_filter.mp (hsup hw)
        have hr := List.mem_range'_1.mp hf.1
        have hne : w ≠ 872 := by simpa using hf.2
        exact (mem_support1342k_iff k w).mpr ⟨by omega, fun _ => hne⟩)
      (qWire_mem_support1342k k) (yWire_mem_support1342k k) s Fin.elim0

theorem sel3Ports_targets (k : Nat) (field : PointField) :
    portTargets (sel3Ports k field) = buf0 ++ buf1 ++ buf2 := by
  simp only [sel3Ports, portTargets, List.map_append]
  rw [show (ss3FieldPorts k (fun q => 3 * q) field buf0 buf0_len).map LookupPort.target = buf0 from ss3FieldPorts_targets _ _ _ _ _,
      show (ss3FieldPorts k (fun q => 3 * q + 1) field buf1 buf1_len).map LookupPort.target = buf1 from ss3FieldPorts_targets _ _ _ _ _,
      show (ss3FieldPorts k (fun q => 3 * q + 2) field buf2 buf2_len).map LookupPort.target = buf2 from ss3FieldPorts_targets _ _ _ _ _]

theorem sel3Compiled_sim {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (s : Nat) (read : ConstantBit (2 ^ k) → Bool) (h : Fin s → Bool) :
    CatHistSim yWire read (sel3Compiled hk field s) h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t root3 = true ∧ Clean paths16_3 t ∧
        msbAddrVal (selBits3MSB k) t < ss3Limit k)
      (fun _ t => tableXorState (portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t)) true t)
      (fun _ _ => false) := by
  have hsup := sel3Raw_wires hk field
  have hnq : qWire ∉ ChallengeMigration.straightWires (sel3Raw k field) := fun hm => by
    have := List.mem_range'_1.mp (List.mem_filter.mp (hsup hm)).1; simp [qWire] at this
  have hny : yWire ∉ ChallengeMigration.straightWires (sel3Raw k field) := fun hm => by
    have := List.mem_range'_1.mp (List.mem_filter.mp (hsup hm)).1; simp [yWire] at this
  have hmask_nd : ∀ l, (portMask read (sel3Ports k field) l).Nodup := fun l => by
    unfold portMask
    exact tableBitsMask_nodup _ _ (by rw [sel3Ports_targets]; exact buf012_nodup)
  have hmask_disj : ∀ l w, w ∈ root3 :: (tree3 k).indexWires.dedup ++ paths16_3 →
      w ∉ portMask read (sel3Ports k field) l := fun l w hw hm => by
    have htar : w ∈ buf0 ++ buf1 ++ buf2 := by
      rw [← sel3Ports_targets k field]; exact tableBitsMask_subset _ _ hm
    have hcnt := List.nodup_iff_count.mp all787_nodup
    have h1 := List.count_pos_iff.mpr htar
    have h2 := hcnt w
    simp only [List.mem_cons, List.mem_append] at hw
    rcases hw with (rfl | hidx) | hp
    · simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
    · have hwb : w ∈ bitsW k := List.mem_of_mem_take (List.mem_reverse.mp (truncTreeMSB_index_sub _ _ _ (List.mem_dedup.mp hidx)))
      have hwc : w ∈ cleanData793 := buf012_sub_cleanData793 htar
      have hcd := (mem_cleanData793_iff w).mp hwc
      rw [bitsW, List.mem_range'_1] at hwb
      rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
    · have h3 := List.count_pos_iff.mpr hp
      simp only [List.count_append, List.count_cons] at h1 h2 h3; omega
  have hcoh := tableLookup_coherent (portMask read (sel3Ports k field)) (tree3 k) root3 paths16_3
    (tree3_layout hk) hmask_nd hmask_disj
  obtain ⟨cs0, al0, m0⟩ := hcoh
  have hrun_eq : ((sel3Raw k field).instantiate read Fin.elim0).run =
      (tableLookup (portMask read (sel3Ports k field)) (tree3 k) root3 paths16_3).run := by
    rw [sel3Raw, lookupProgram_run, sel3Ops, unaryLookupOps_circuit]
    simp only [portLeaf_source]; rfl
  rw [← hrun_eq] at al0
  obtain ⟨cs', al', m'⟩ := compileLower_lift_raw qWire yWire (sel3Raw k field) s Fin.elim0
    read Fin.elim0 h (fun i => Fin.elim0 i) (sel3Raw_wf hk field)
    (fresh_of_not_mem_straightWires _ _ hnq) (fresh_of_not_mem_straightWires _ _ hny) (by decide) _ cs0 al0
  have hraw : CatHistSim yWire read (compileLower qWire yWire (sel3Raw k field) s Fin.elim0).program h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t root3 = true ∧ Clean paths16_3 t ∧
        msbAddrVal (selBits3MSB k) t < ss3Limit k)
      (fun _ t => tableXorState (portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t)) true t)
      (fun _ _ => false) := by
    refine ⟨cs', ?_, m'.trans m0⟩
    have hmem := List.forall₂_iff_get.mp al'
    refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
    obtain ⟨b, c, α, hb, hc', hlift⟩ := hmem.2 idx h1 h2
    have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
    refine ⟨hlen, fun _ => trivial, fun t ⟨htq, hty, hrt, hpath, hqlt⟩ => ?_⟩
    have hkr := hlift (ket t) (fun u hu => by
      classical
      rw [ket, Finsupp.single_apply] at hu
      by_cases heq : t = u
      · subst heq; exact ⟨htq, hty⟩
      · rw [if_neg heq] at hu; exact False.elim (hu rfl))
    have hact := hb t hpath
    rw [run_ket_agrees_classical _ _ (unaryActionUnitary_HPFree .inc _ (tree3 k) root3 paths16_3
        (fun _ _ => tableXorGates_HPFree _ _)),
      tableLookup_run _ _ _ _ (tree3_layout hk) hmask_nd hmask_disj t hpath,
      hrt] at hact
    have hroute : (tree3 k).routeLabel t = msbAddrVal (selBits3MSB k) t := by
      have := truncTreeMSB_route (selBits3MSB k) 0 (ss3Limit k) t (by omega)
      simpa [tree3] using this
    rw [hroute] at hact
    rw [hkr, hact, map_smul, smul_smul, ← hc']
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
  unfold sel3Compiled
  exact (CatHistSim.castEnd _ hraw).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] sel3Compiled

/-! ## Part 5. Complete `sskr3Step` (`[.X root3] ; sel3Compiled ; [.X root3] ; swap3P ; xMeasureReg (buf1 ++ buf2)`) -/

def sskr3StepLen (k : Nat) : Nat :=
  2 * ss3Nodes k + compileProgLen swap3P + 512

theorem buf12_len : (buf1 ++ buf2).length = 512 := by
  rw [List.length_append, buf1_len, buf2_len]

theorem buf12_nodup : (buf1 ++ buf2).Nodup := by
  have h := List.nodup_iff_count.mp all787_nodup
  apply List.nodup_iff_count.mpr; intro w; have := h w
  simp only [List.count_append] at this ⊢; omega

theorem buf12_sub_cleanData793 : buf1 ++ buf2 ⊆ cleanData793 := fun w hw =>
  all787_sub_cleanData793 (by simp only [List.mem_append] at hw ⊢; tauto)

private theorem compileProgLen_X (w : Wire) : compileProgLen [.X w] = 0 := by
  unfold compileProgLen; rfl

def sskr3Step {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    Straight (2 ^ k) s (s + sskr3StepLen k) :=
  let s1 := s + 2 * ss3Nodes k
  let s2 := s1 + compileProgLen swap3P
  let pX1 : Straight (2 ^ k) s s :=
    castStraight (show s + compileProgLen [.X root3] = s by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s)
  let pSel : Straight (2 ^ k) s s1 := sel3Compiled hk field s
  let pX2 : Straight (2 ^ k) s1 s1 :=
    castStraight (show s1 + compileProgLen [.X root3] = s1 by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s1)
  let pSw : Straight (2 ^ k) s1 s2 := compileProgFixed swap3P s1
  let pClr : Straight (2 ^ k) s2 (s2 + 512) :=
    castStraight (show s2 + (buf1 ++ buf2).length = s2 + 512 by rw [buf12_len]) (xMeasureReg (buf1 ++ buf2) s2)
  castStraight (by unfold sskr3StepLen; dsimp only [s1, s2]; omega)
    ((((pX1.append pSel).append pX2).append pSw).append pClr)

theorem sskr3Step_props {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField) (s : Nat) :
    (sskr3Step hk field s).WellFormed ∧
    removed 21 (sskr3Step hk field s) = 0 ∧
    (∀ read h, ((sskr3Step hk field s).instantiate read h).tCount ≤ 4 * (ss3Nodes k + 512)) ∧
    (sskr3Step hk field s).gateSlots ≤ 160000000 ∧
    ChallengeMigration.straightWires (sskr3Step hk field s) ⊆ support1342k k := by
  have hsel := sel3Compiled_props hk field s
  have hcast_wf : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    rintro _ _ _ rfl _; exact Iff.rfl
  have hcast_rem : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_t : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1) read hh,
      ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by
    rintro _ _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  have hx_w : ECDSAAdd.wires [.X root3] ⊆ (support1342k k).toFinset := fun w hw => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, List.foldl_cons, List.foldl_nil,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hw
    subst hw; exact List.mem_toFinset.mpr (cleanData793_sub_1342k k root3_mem_cleanData793)
  have hxr_nq : qWire ∉ ECDSAAdd.wires [.X root3] := fun hm => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, List.foldl_cons, List.foldl_nil,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hm
    have hcd := (mem_cleanData793_iff root3).mp root3_mem_cleanData793
    rw [← hm] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hxr_ny : yWire ∉ ECDSAAdd.wires [.X root3] := fun hm => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, List.foldl_cons, List.foldl_nil,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hm
    have hcd := (mem_cleanData793_iff root3).mp root3_mem_cleanData793
    rw [← hm] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hxr_ph : GatePhysical [.X root3] := by
    intro i hi; simp only [List.mem_singleton] at hi; subst hi
    simp [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate]
  have hsw_nq : qWire ∉ ECDSAAdd.wires swap3P := fun hm => by
    have hcd := (mem_cleanData793_iff qWire).mp (List.mem_toFinset.mp (swap3P_wires hm))
    simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hsw_ny : yWire ∉ ECDSAAdd.wires swap3P := fun hm => by
    have hcd := (mem_cleanData793_iff yWire).mp (List.mem_toFinset.mp (swap3P_wires hm))
    simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hsw_w1342 : ECDSAAdd.wires swap3P ⊆ (support1342k k).toFinset := fun w hw =>
    List.mem_toFinset.mpr (cleanData793_sub_1342k k (List.mem_toFinset.mp (swap3P_wires hw)))
  unfold sskr3Step
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_wf]
    refine YBlindingQrom.straight_append_wf ?_ (by rw [hcast_wf]; exact YBlindingQrom.xMeasureReg_wf (buf1 ++ buf2) _)
    refine YBlindingQrom.straight_append_wf ?_ (compileProgFixed_wf swap3P hsw_nq hsw_ny swap3P_physical (s + 2 * ss3Nodes k))
    refine YBlindingQrom.straight_append_wf ?_ (by rw [hcast_wf]; exact compileProgFixed_wf [.X root3] hxr_nq hxr_ny hxr_ph (s + 2 * ss3Nodes k))
    exact YBlindingQrom.straight_append_wf (by rw [hcast_wf]; exact compileProgFixed_wf [.X root3] hxr_nq hxr_ny hxr_ph s) hsel.1
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      hcast_rem, compileProgFixed_removed, hsel.2.1, hcast_rem, compileProgFixed_removed,
      compileProgFixed_removed, hcast_rem, YBlindingQrom.xMeasureReg_removed]
  · intro read h; rw [hcast_t]
    have hcast_t_le : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1) hh B,
        (p.instantiate read hh).tCount ≤ B → ((castStraight heq p).instantiate read hh).tCount ≤ B := by
      rintro _ _ _ rfl _ _ _ hle; exact hle
    have hxt : ∀ s0 (h' : Fin s0 → Bool), ((compileProgFixed (n := 2 ^ k) [.X root3] s0).instantiate read h').tCount ≤ 0 := fun s0 h' =>
      (compileProgFixed_tCount [.X root3] s0 read h').trans (by simp [ECDSAAdd.toffoliCount])
    have t1 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 (4 * ss3Nodes k)
      (hcast_t_le (show s + compileProgLen [.X root3] = s by rw [compileProgLen_X, Nat.add_zero]) _ h 0 (hxt _ h)) (fun h' => hsel.2.2.1 read h')
    have t2 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t1
      (fun h' => hcast_t_le (show s + 2 * ss3Nodes k + compileProgLen [.X root3] = s + 2 * ss3Nodes k by rw [compileProgLen_X, Nat.add_zero]) _ h' 0 (hxt _ h'))
    have t3 := YBlindingQrom.straight_append_tCount_le _ _ read h _ (4 * 512) t2
      (fun h' => (compileProgFixed_tCount swap3P _ read h').trans (le_of_eq (by rw [swap3P_counts.1])))
    have t4 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t3
      (fun h' => hcast_t_le (show s + 2 * ss3Nodes k + compileProgLen swap3P + (buf1 ++ buf2).length =
        s + 2 * ss3Nodes k + compileProgLen swap3P + 512 by rw [buf12_len]) _ h' 0
        (le_of_eq (YBlindingQrom.xMeasureReg_tCount _ _ read h')))
    exact t4.trans (by omega)
  · rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
      straight_append_gateSlots, hcast_sl, hcast_sl, hcast_sl, YBlindingQrom.xMeasureReg_slots]
    have hsl_x := compileProgFixed_slots (n := 2 ^ k) [.X root3] s
    have hsl_x2 := compileProgFixed_slots (n := 2 ^ k) [.X root3] (s + 2 * ss3Nodes k)
    have hsl_sw := compileProgFixed_slots (n := 2 ^ k) swap3P (s + 2 * ss3Nodes k)
    have hsw_sl := swap3P_slots
    have hsw_c := swap3P_counts
    have hsel_sl : (sel3Compiled hk field s).gateSlots ≤ 150000000 :=
      hsel.2.2.2.1.trans (by rcases hk with rfl | rfl <;> (unfold ss3Nodes ss3Limit; norm_num))
    have hxr_sl : ECDSAAdd.Challenge.gateSlots [.X root3] = 1 := rfl
    have hxr_c : ECDSAAdd.toffoliCount [.X root3] = 0 ∧ ECDSAAdd.measurementCount [.X root3] = 0 := ⟨rfl, rfl⟩
    omega
  · rw [hcast_w, straightWires_append, straightWires_append, straightWires_append, straightWires_append]
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨
      by rw [hcast_w]; exact compileProgFixed_wires _ (support1342k k) hx_w (qWire_mem_support1342k k) (yWire_mem_support1342k k) _,
      hsel.2.2.2.2⟩,
      by rw [hcast_w]; exact compileProgFixed_wires _ (support1342k k) hx_w (qWire_mem_support1342k k) (yWire_mem_support1342k k) _⟩,
      compileProgFixed_wires _ (support1342k k) hsw_w1342 (qWire_mem_support1342k k) (yWire_mem_support1342k k) _⟩,
      by rw [hcast_w]; exact (YBlindingQrom.xMeasureReg_wires _ _).trans (fun w hw => cleanData793_sub_1342k k (buf12_sub_cleanData793 hw))⟩

theorem sskr3Step_sim {k : Nat} (hk : k = 16 ∨ k = 17) (field : PointField)
    (s : Nat) (read : ConstantBit (2 ^ k) → Bool) (h : Fin s → Bool) :
    CatHistSim yWire read (sskr3Step hk field s) h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t root3 = false ∧ Clean paths16_3 t ∧
        Clean buf0 t ∧ Clean buf1 t ∧ Clean buf2 t ∧
        2 * (t rem1).toNat + (t rem0).toNat < 3 ∧
        3 * msbAddrVal (selBits3MSB k) t + (2 * (t rem1).toNat + (t rem0).toNat) < 2 ^ k)
      (fun _ t =>
        let a := 3 * msbAddrVal (selBits3MSB k) t + (2 * (t rem1).toNat + (t rem0).toNat)
        tableXorState (portMask read (out3Ports k field) a) true t)
      (fun h' t =>
        let a := 3 * msbAddrVal (selBits3MSB k) t + (2 * (t rem1).toNat + (t rem0).toNat)
        portParity1355 (clearData (garb3Ports k field))
          (List.ofFn (fun i : Fin 512 =>
            h' ⟨s + 2 * ss3Nodes k + compileProgLen swap3P + i.val, by unfold sskr3StepLen; omega⟩))
          read a) := by
  have hx_w : ECDSAAdd.wires [.X root3] ⊆ support1342.toFinset := fun w hw => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, List.foldl_cons, List.foldl_nil,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hw
    subst hw; exact List.mem_toFinset.mpr (cleanData793_sub_1342 root3_mem_cleanData793)
  have hxr_nq : qWire ∉ ECDSAAdd.wires [.X root3] := fun hm => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, List.foldl_cons, List.foldl_nil,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hm
    have hcd := (mem_cleanData793_iff root3).mp root3_mem_cleanData793
    rw [← hm] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hxr_ny : yWire ∉ ECDSAAdd.wires [.X root3] := fun hm => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, List.foldl_cons, List.foldl_nil,
      Finset.union_empty, Finset.empty_union, Finset.mem_singleton] at hm
    have hcd := (mem_cleanData793_iff root3).mp root3_mem_cleanData793
    rw [← hm] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hxr_ph : GatePhysical [.X root3] := by
    intro i hi; simp only [List.mem_singleton] at hi; subst hi
    simp [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate]
  have hsw_nq : qWire ∉ ECDSAAdd.wires swap3P := fun hm => by
    have hcd := (mem_cleanData793_iff qWire).mp (List.mem_toFinset.mp (swap3P_wires hm))
    simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hsw_ny : yWire ∉ ECDSAAdd.wires swap3P := fun hm => by
    have hcd := (mem_cleanData793_iff yWire).mp (List.mem_toFinset.mp (swap3P_wires hm))
    simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hy_nb12 : yWire ∉ buf1 ++ buf2 := fun hm => by
    have hcd := (mem_cleanData793_iff yWire).mp (buf12_sub_cleanData793 hm)
    simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hcnt := List.nodup_iff_count.mp all787_nodup
  have hnot_b012 : ∀ w, w ∈ root3 :: rem1 :: rem0 :: paths16_3 → w ∉ buf0 ++ buf1 ++ buf2 := fun w hw hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt w
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hp
    · simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
    · simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
    · simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
    · have h3 := List.count_pos_iff.mpr hp
      simp only [List.count_append, List.count_cons] at h1 h2 h3; omega
  have hqy_nb012 : qWire ∉ buf0 ++ buf1 ++ buf2 ∧ yWire ∉ buf0 ++ buf1 ++ buf2 := by
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have hcd := (mem_cleanData793_iff qWire).mp (buf012_sub_cleanData793 hm)
      simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
    · have hcd := (mem_cleanData793_iff yWire).mp (buf012_sub_cleanData793 hm)
      simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hroot_n_sel : root3 ∉ selBits3MSB k := fun hm => by
    have hwb : root3 ∈ bitsW k := List.mem_of_mem_take (List.mem_reverse.mp hm)
    have hcd := (mem_cleanData793_iff root3).mp root3_mem_cleanData793
    rw [bitsW, List.mem_range'_1] at hwb
    rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
  have hroot_n_qy : root3 ≠ qWire ∧ root3 ≠ yWire := by
    have hcd := (mem_cleanData793_iff root3).mp root3_mem_cleanData793
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
    · rw [e] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hroot_n_p : root3 ∉ paths16_3 := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt root3
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
  have hroot_n_rem : root3 ≠ rem1 ∧ root3 ≠ rem0 := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have h2 := hcnt root3; rw [e] at h2
      simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h2; omega
    · have h2 := hcnt root3; rw [e] at h2
      simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h2; omega
  have hsel_nb012 : ∀ w ∈ selBits3MSB k, w ∉ buf0 ++ buf1 ++ buf2 := fun w hw hm => by
    have hwb : w ∈ bitsW k := List.mem_of_mem_take (List.mem_reverse.mp hw)
    have hcd := (mem_cleanData793_iff w).mp (buf012_sub_cleanData793 hm)
    rw [bitsW, List.mem_range'_1] at hwb
    rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
  let s1 := s + 2 * ss3Nodes k
  let s2 := s1 + compileProgLen swap3P
  let fX : BasisState → BasisState := fun t => Function.update t root3 (!t root3)
  have hX_sim : ∀ s0 (h0 : Fin s0 → Bool),
      CatHistSim yWire read (castStraight (show s0 + compileProgLen [.X root3] = s0 by rw [compileProgLen_X, Nat.add_zero])
        (compileProgFixed (n := 2 ^ k) [.X root3] s0)) h0
        (fun _ => True) (fun _ t => t qWire = false ∧ t yWire = false)
        (fun _ t => fX t) (fun _ _ => false) := fun s0 h0 =>
    CatHistSim.castEnd _ (compileProgFixed_sim [.X root3] hxr_nq hxr_ny hxr_ph s0 read h0
      (fun _ => True) fX (fun t _ _ => ⟨rfl, rfl⟩)) |>.weaken
      (fun _ _ _ => trivial) (fun _ _ _ ⟨hq, hy⟩ => ⟨hq, hy, trivial⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  -- Step 1+2: [.X root3] ; sel3Compiled
  let f12 : BasisState → BasisState := fun t =>
    tableXorState (portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t)) true (fX t)
  have h12 : CatHistSim yWire read
      ((castStraight (show s + compileProgLen [.X root3] = s by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s)).append
        (sel3Compiled hk field s)) h
      (fun _ => True)
      (fun _ t => t qWire = false ∧ t yWire = false ∧ t root3 = false ∧ Clean paths16_3 t ∧
        msbAddrVal (selBits3MSB k) t < ss3Limit k)
      (fun _ t => f12 t) (fun _ _ => false) :=
    CatHistSim.seq (hX_sim s h) (fun h1 _ _ => sel3Compiled_sim hk field s read h1)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ ⟨hq, hy, _, _, _⟩ => ⟨hq, hy⟩)
      (fun _ _ t _ _ _ ⟨hq, hy, hrt, hpath, hqlt⟩ => by
        have hmsb : msbAddrVal (selBits3MSB k) (fX t) = msbAddrVal (selBits3MSB k) t :=
          msbAddrVal_congr _ _ _ (fun w hw => Function.update_of_ne (fun e => hroot_n_sel (by rwa [← e])) _ _)
        refine ⟨by simp [fX, Function.update_apply, hroot_n_qy.1.symm, hq],
          by simp [fX, Function.update_apply, hroot_n_qy.2.symm, hy],
          by simp [fX, Function.update_apply, hrt],
          fun w hw => by simp [fX, Function.update_apply, show w ≠ root3 from fun e => hroot_n_p (by rwa [← e]), hpath w hw],
          by rw [hmsb]; exact hqlt⟩)
      (fun _ _ t _ _ _ _ _ => by
        have hmsb : msbAddrVal (selBits3MSB k) (fX t) = msbAddrVal (selBits3MSB k) t :=
          msbAddrVal_congr _ _ _ (fun w hw => Function.update_of_ne (fun e => hroot_n_sel (by rwa [← e])) _ _)
        exact ⟨by simp only [f12, hmsb], by simp⟩)
  -- Step 1+2+3: ... ; [.X root3]
  let f123 : BasisState → BasisState := fun t =>
    tableXorState (portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t)) true t
  have h123 : CatHistSim yWire read
      (((castStraight (show s + compileProgLen [.X root3] = s by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s)).append
        (sel3Compiled hk field s)).append
        (castStraight (show s1 + compileProgLen [.X root3] = s1 by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s1))) h
      (fun _ => True)
      (fun _ t => t qWire = false ∧ t yWire = false ∧ t root3 = false ∧ Clean paths16_3 t ∧
        msbAddrVal (selBits3MSB k) t < ss3Limit k)
      (fun _ t => f123 t) (fun _ _ => false) :=
    CatHistSim.seq h12 (fun h1 _ _ => hX_sim s1 h1)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ ⟨hq, hy, _, _, _⟩ => by
        have hqm : qWire ∉ portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t) := fun hm =>
          hqy_nb012.1 (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        have hym : yWire ∉ portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t) := fun hm =>
          hqy_nb012.2 (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        exact ⟨by simp [f12, tableXorState, hqm, fX, Function.update_apply, hroot_n_qy.1.symm, hq],
               by simp [f12, tableXorState, hym, fX, Function.update_apply, hroot_n_qy.2.symm, hy]⟩)
      (fun _ _ t _ _ _ _ ⟨_, _, hrt, _, _⟩ => by
        refine ⟨?_, by simp⟩
        funext w
        by_cases hwr : w = root3
        · subst hwr
          have hrm : root3 ∉ portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t) := fun hm =>
            hnot_b012 root3 List.mem_cons_self (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
          simp [fX, f12, f123, Function.update_apply, tableXorState, hrm, hrt]
        · simp [fX, f12, f123, Function.update_apply, hwr, tableXorState])
  -- Step 1+2+3+4: ... ; swap3P
  let f1234 : BasisState → BasisState := fun t => (ECDSAAdd.run swap3P List.nil ⟨false, f123 t⟩).basis
  have hsw_sim : ∀ (h1 : Fin s1 → Bool),
      CatHistSim yWire read (compileProgFixed (n := 2 ^ k) swap3P s1) h1
        (fun _ => True)
        (fun _ t => t qWire = false ∧ t yWire = false ∧ 2 * (t rem1).toNat + (t rem0).toNat < 3)
        (fun _ t => (ECDSAAdd.run swap3P List.nil ⟨false, t⟩).basis) (fun _ _ => false) := fun h1 =>
    compileProgFixed_sim swap3P hsw_nq hsw_ny swap3P_physical s1 read h1
      (fun t => 2 * (t rem1).toNat + (t rem0).toNat < 3)
      (fun t => (ECDSAAdd.run swap3P List.nil ⟨false, t⟩).basis)
      (fun t m hr => by
        have hc := swap3P_correct ⟨false, t⟩ m hr
        have hmeas0 : ∀ (P : ECDSAAdd.Program), ECDSAAdd.measurementCount P = 0 →
            ∀ (m1 m2 : List Bool) (st : ECDSAAdd.State), ECDSAAdd.run P m1 st = ECDSAAdd.run P m2 st := by
          intro P; induction P with
          | nil => intros; rfl
          | cons g gs ih =>
            intro hm m1 m2 st
            cases g with
            | measureX _ _ _ => simp [ECDSAAdd.measurementCount] at hm
            | X _ => exact ih (by simpa [ECDSAAdd.measurementCount] using hm) m1 m2 _
            | CX _ _ => exact ih (by simpa [ECDSAAdd.measurementCount] using hm) m1 m2 _
            | CCX _ _ _ => exact ih (by simpa [ECDSAAdd.measurementCount] using hm) m1 m2 _
        have h0 := hmeas0 swap3P swap3P_counts.2 m List.nil ⟨false, t⟩
        exact ⟨hc.1, congrArg ECDSAAdd.State.basis h0⟩)
  have h1234 : CatHistSim yWire read
      ((((castStraight (show s + compileProgLen [.X root3] = s by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s)).append
        (sel3Compiled hk field s)).append
        (castStraight (show s1 + compileProgLen [.X root3] = s1 by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s1))).append
        (compileProgFixed swap3P s1)) h
      (fun _ => True)
      (fun _ t => t qWire = false ∧ t yWire = false ∧ t root3 = false ∧ Clean paths16_3 t ∧
        Clean buf0 t ∧ Clean buf1 t ∧ Clean buf2 t ∧
        2 * (t rem1).toNat + (t rem0).toNat < 3 ∧
        3 * msbAddrVal (selBits3MSB k) t + (2 * (t rem1).toNat + (t rem0).toNat) < 2 ^ k)
      (fun _ t => f1234 t) (fun _ _ => false) :=
    CatHistSim.seq h123 (fun h1 _ _ => hsw_sim h1)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ ⟨hq, hy, hrt, hpath, _, _, _, hr, ha⟩ =>
        ⟨hq, hy, hrt, hpath, by unfold ss3Limit; omega⟩)
      (fun _ _ t _ _ _ ⟨hq, hy, _, _, _, _, _, hr, _⟩ => by
        have hqm : qWire ∉ portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t) := fun hm =>
          hqy_nb012.1 (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        have hym : yWire ∉ portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t) := fun hm =>
          hqy_nb012.2 (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        have hr1m : rem1 ∉ portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t) := fun hm =>
          hnot_b012 rem1 (List.mem_cons_of_mem _ List.mem_cons_self) (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        have hr0m : rem0 ∉ portMask read (sel3Ports k field) (msbAddrVal (selBits3MSB k) t) := fun hm =>
          hnot_b012 rem0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        exact ⟨by simp [f123, tableXorState, hqm, hq], by simp [f123, tableXorState, hym, hy],
               by simp [f123, tableXorState, hr1m, hr0m, hr]⟩)
      (fun _ _ t _ _ _ _ _ => ⟨rfl, by simp⟩)
  -- Step 5: ... ; xMeasureReg (buf1 ++ buf2)
  have hfinal : CatHistSim yWire read
      (((((castStraight (show s + compileProgLen [.X root3] = s by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s)).append
        (sel3Compiled hk field s)).append
        (castStraight (show s1 + compileProgLen [.X root3] = s1 by rw [compileProgLen_X, Nat.add_zero]) (compileProgFixed [.X root3] s1))).append
        (compileProgFixed swap3P s1)).append
        (castStraight (show s2 + (buf1 ++ buf2).length = s2 + 512 by rw [buf12_len]) (xMeasureReg (buf1 ++ buf2) s2))) h
      (fun _ => True)
      (fun _ t =>
        t qWire = false ∧ t yWire = false ∧ t root3 = false ∧ Clean paths16_3 t ∧
        Clean buf0 t ∧ Clean buf1 t ∧ Clean buf2 t ∧
        2 * (t rem1).toNat + (t rem0).toNat < 3 ∧
        3 * msbAddrVal (selBits3MSB k) t + (2 * (t rem1).toNat + (t rem0).toNat) < 2 ^ k)
      (fun _ t =>
        let a := 3 * msbAddrVal (selBits3MSB k) t + (2 * (t rem1).toNat + (t rem0).toNat)
        tableXorState (portMask read (out3Ports k field) a) true t)
      (fun h2 t =>
        let a := 3 * msbAddrVal (selBits3MSB k) t + (2 * (t rem1).toNat + (t rem0).toNat)
        portParity1355 (clearData (garb3Ports k field))
          (List.ofFn (fun i : Fin 512 => h2 ⟨s2 + i.val, by omega⟩))
          read a) :=
    CatHistSim.seq h1234
      (fun h1 _ _ => CatHistSim.castEnd _ (xMeasureReg_sim yWire (buf1 ++ buf2) hy_nb12 buf12_nodup s2 read h1))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ h2 t _ _ _ _ ⟨_, _, _, _, hb0, hb1, hb2, hr, _⟩ => by
        set q := msbAddrVal (selBits3MSB k) t
        set r := 2 * (t rem1).toNat + (t rem0).toNat
        set a := 3 * q + r
        have hq_eq : a / 3 = q := by omega
        have hr_eq : a % 3 = r := by omega
        have hr1m : rem1 ∉ portMask read (sel3Ports k field) q := fun hm =>
          hnot_b012 rem1 (List.mem_cons_of_mem _ List.mem_cons_self) (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        have hr0m : rem0 ∉ portMask read (sel3Ports k field) q := fun hm =>
          hnot_b012 rem0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm)
        have hf123_r1 : f123 t rem1 = t rem1 := tableXorState_outside _ _ _ _ hr1m
        have hf123_r0 : f123 t rem0 = t rem0 := tableXorState_outside _ _ _ _ hr0m
        have hr_f : 2 * (f123 t rem1).toNat + (f123 t rem0).toNat < 3 := by rw [hf123_r1, hf123_r0]; exact hr
        have hsw := swap3P_correct ⟨false, f123 t⟩ List.nil hr_f
        have hsel_nd : (portTargets (sel3Ports k field)).Nodup := by rw [sel3Ports_targets]; exact buf012_nodup
        have hout_nd : (portTargets (out3Ports k field)).Nodup := by
          unfold out3Ports portTargets; rw [ss3FieldPorts_targets]
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_append] at this ⊢; omega
        have hval0 : ∀ i (hi : i < buf0.length), f123 t buf0[i] = read ⟨rows1355 k (3 * q), field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩ := fun i hi => by
          have hp : (⟨fun qq => ⟨rows1355 k (3 * qq), field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩, true, buf0[i]⟩ : LookupPort (2 ^ k)) ∈ sel3Ports k field := by
            unfold sel3Ports
            refine List.mem_append_left _ (List.mem_append_left _ ?_)
            unfold ss3FieldPorts; exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
          have hps := port_selected read (sel3Ports k field) q hsel_nd _ hp
          simp only [f123, tableXorState, hb0 buf0[i] (List.getElem_mem hi), Bool.false_xor, Bool.true_and]
          change decide (buf0[i] ∈ portMask read (sel3Ports k field) q) = _
          rw [hps]; cases read ⟨rows1355 k (3 * q), field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩ <;> rfl
        have hval1 : ∀ i (hi : i < buf1.length), f123 t buf1[i] = read ⟨rows1355 k (3 * q + 1), field, ⟨i, by rw [buf1_len] at hi; exact hi⟩⟩ := fun i hi => by
          have hp : (⟨fun qq => ⟨rows1355 k (3 * qq + 1), field, ⟨i, by rw [buf1_len] at hi; exact hi⟩⟩, true, buf1[i]⟩ : LookupPort (2 ^ k)) ∈ sel3Ports k field := by
            unfold sel3Ports
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            unfold ss3FieldPorts; exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
          have hps := port_selected read (sel3Ports k field) q hsel_nd _ hp
          simp only [f123, tableXorState, hb1 buf1[i] (List.getElem_mem hi), Bool.false_xor, Bool.true_and]
          change decide (buf1[i] ∈ portMask read (sel3Ports k field) q) = _
          rw [hps]; cases read ⟨rows1355 k (3 * q + 1), field, ⟨i, by rw [buf1_len] at hi; exact hi⟩⟩ <;> rfl
        have hval2 : ∀ i (hi : i < buf2.length), f123 t buf2[i] = read ⟨rows1355 k (3 * q + 2), field, ⟨i, by rw [buf2_len] at hi; exact hi⟩⟩ := fun i hi => by
          have hp : (⟨fun qq => ⟨rows1355 k (3 * qq + 2), field, ⟨i, by rw [buf2_len] at hi; exact hi⟩⟩, true, buf2[i]⟩ : LookupPort (2 ^ k)) ∈ sel3Ports k field := by
            unfold sel3Ports
            refine List.mem_append_right _ ?_
            unfold ss3FieldPorts; exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
          have hps := port_selected read (sel3Ports k field) q hsel_nd _ hp
          simp only [f123, tableXorState, hb2 buf2[i] (List.getElem_mem hi), Bool.false_xor, Bool.true_and]
          change decide (buf2[i] ∈ portMask read (sel3Ports k field) q) = _
          rw [hps]; cases read ⟨rows1355 k (3 * q + 2), field, ⟨i, by rw [buf2_len] at hi; exact hi⟩⟩ <;> rfl
        refine ⟨?_, ?_⟩
        · funext w
          by_cases hw12 : w ∈ buf1 ++ buf2
          · rw [clearRegister_clean (buf1 ++ buf2) _ w hw12]
            have hwn0 : w ∉ buf0 := fun h0 => by
              have h1 := List.count_pos_iff.mpr h0; have h2 := List.count_pos_iff.mpr hw12; have h3 := hcnt w
              simp only [List.count_append] at h2 h3; omega
            have hwnm : w ∉ portMask read (out3Ports k field) a := fun hm =>
              hwn0 (by have := tableBitsMask_subset _ _ hm; unfold out3Ports portTargets at this; rwa [ss3FieldPorts_targets] at this)
            have htw : t w = false := (List.mem_append.mp hw12).elim (hb1 w) (hb2 w)
            rw [tableXorState_outside _ _ _ _ hwnm, htw]
          · rw [MeasuredClear.clearRegister_frame (buf1 ++ buf2) _ w hw12]
            by_cases hw0 : w ∈ buf0
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw0
              have hi1 : i < buf1.length := by rw [buf0_len] at hi; rw [buf1_len]; exact hi
              have hi2 : i < buf2.length := by rw [buf0_len] at hi; rw [buf2_len]; exact hi
              have hswi := (hsw.2.2 i hi hi1 hi2).1
              dsimp only at hswi
              rw [hf123_r1, hf123_r0, hval0 i hi, hval1 i hi1, hval2 i hi2] at hswi
              have hval_a : f1234 t buf0[i] = read ⟨rows1355 k a, field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩ := by
                change (ECDSAAdd.run swap3P List.nil ⟨false, f123 t⟩).basis buf0[i] = _
                rw [hswi]
                change (if r = 0 then read ⟨rows1355 k (3 * q), field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩
                  else if r = 1 then read ⟨rows1355 k (3 * q + 1), field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩
                  else read ⟨rows1355 k (3 * q + 2), field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩) = _
                have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                rcases this with hr0 | hr1 | hr2
                · simp [hr0, a]
                · simp [hr1, a]
                · simp [hr2, a]
              rw [hval_a]
              have hp : (⟨fun aa => ⟨rows1355 k aa, field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩, true, buf0[i]⟩ : LookupPort (2 ^ k)) ∈ out3Ports k field := by
                unfold out3Ports ss3FieldPorts; exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
              have hps := port_selected read (out3Ports k field) a hout_nd _ hp
              simp only [tableXorState, hb0 buf0[i] (List.getElem_mem hi), Bool.false_xor, Bool.true_and]
              rw [hps]; cases read ⟨rows1355 k a, field, ⟨i, by rw [buf0_len] at hi; exact hi⟩⟩ <;> rfl
            · have hw1 : w ∉ buf1 := fun h => hw12 (List.mem_append_left _ h)
              have hw2 : w ∉ buf2 := fun h => hw12 (List.mem_append_right _ h)
              have hsw_out : f1234 t w = f123 t w := hsw.2.1 w hw0 hw1 hw2
              have hwn_sel : w ∉ portMask read (sel3Ports k field) q := fun hm => by
                have := sel3Ports_targets k field ▸ tableBitsMask_subset _ _ hm
                simp only [List.mem_append] at this
                rcases this with (h | h) | h
                · exact hw0 h
                · exact hw1 h
                · exact hw2 h
              have hwn_out : w ∉ portMask read (out3Ports k field) a := fun hm =>
                hw0 (by have := tableBitsMask_subset _ _ hm; unfold out3Ports portTargets at this; rwa [ss3FieldPorts_targets] at this)
              rw [hsw_out]
              have h1 : f123 t w = t w := tableXorState_outside _ _ _ _ hwn_sel
              rw [h1, tableXorState_outside _ _ _ _ hwn_out]
        · simp only [Bool.false_xor]
          have htg_eq : (clearData (garb3Ports k field)).map MeasuredClear.ClearPort.target = buf1 ++ buf2 := by
            rw [clearData_targets]; unfold garb3Ports portTargets
            rw [List.map_append, ss3FieldPorts_targets, ss3FieldPorts_targets]
          have hpar := xMeasureParity_eq_portParity (clearData (garb3Ports k field))
            (List.ofFn (fun i : Fin (buf1 ++ buf2).length => h2 ⟨s2 + i.val, by have hlt : i.val < 512 := buf12_len ▸ i.isLt; omega⟩)) read a (f1234 t)
            (fun p hp => by
              obtain ⟨lp, hlp, rfl⟩ := List.mem_map.mp hp
              unfold garb3Ports at hlp
              rcases List.mem_append.mp hlp with hlp1 | hlp2
              · obtain ⟨⟨i, hi1⟩, rfl⟩ := List.mem_ofFn.mp hlp1
                have hi0 : i < buf0.length := by rw [buf1_len] at hi1; rw [buf0_len]; exact hi1
                have hi2 : i < buf2.length := by rw [buf1_len] at hi1; rw [buf2_len]; exact hi1
                have hswi := (hsw.2.2 i hi0 hi1 hi2).2.1
                dsimp only at hswi
                rw [hf123_r1, hf123_r0, hval0 i hi0, hval1 i hi1] at hswi
                change (ECDSAAdd.run swap3P List.nil ⟨false, f123 t⟩).basis buf1[i] =
                  decide (read ⟨rows1355 k (ss3Row a 1), field, ⟨i, by rw [buf1_len] at hi1; exact hi1⟩⟩ = true)
                rw [hswi, Bool.decide_eq_true]
                simp only [ss3Row, hq_eq, hr_eq]
                have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                rcases this with hr0 | hr1 | hr2
                · simp [hr0, r]
                · simp [hr1, r]
                · simp [hr2, r]
              · obtain ⟨⟨i, hi2⟩, rfl⟩ := List.mem_ofFn.mp hlp2
                have hi0 : i < buf0.length := by rw [buf2_len] at hi2; rw [buf0_len]; exact hi2
                have hi1 : i < buf1.length := by rw [buf2_len] at hi2; rw [buf1_len]; exact hi2
                have hswi := (hsw.2.2 i hi0 hi1 hi2).2.2
                dsimp only at hswi
                rw [hf123_r1, hf123_r0, hval0 i hi0, hval2 i hi2] at hswi
                change (ECDSAAdd.run swap3P List.nil ⟨false, f123 t⟩).basis buf2[i] =
                  decide (read ⟨rows1355 k (ss3Row a 2), field, ⟨i, by rw [buf2_len] at hi2; exact hi2⟩⟩ = true)
                rw [hswi, Bool.decide_eq_true]
                simp only [ss3Row, hq_eq, hr_eq]
                have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
                rcases this with hr0 | hr1 | hr2
                · simp [hr0, r]
                · simp [hr1, r]
                · simp [hr2, r])
          rw [htg_eq] at hpar
          have hof : List.ofFn (fun i : Fin (buf1 ++ buf2).length => h2 ⟨s2 + i.val, by have hlt : i.val < 512 := buf12_len ▸ i.isLt; omega⟩) =
              List.ofFn (fun i : Fin 512 => h2 ⟨s2 + i.val, by omega⟩) := by
            apply List.ext_getElem
            · simp only [List.length_ofFn, buf12_len]
            · intro i h1 _; simp only [List.getElem_ofFn]
          rw [← hof]
          exact hpar)
  unfold sskr3Step
  exact (CatHistSim.castEnd _ hfinal).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] sskr3Step

/-! ## Part 6. `divMod3InvP_restore`, `lowQYRSub`, `loadTripleX3`, `loadPairXY3` -/

theorem run_meas_zero_irrel (P : ECDSAAdd.Program) (hm : ECDSAAdd.measurementCount P = 0)
    (m1 m2 : List Bool) (st : ECDSAAdd.State) :
    ECDSAAdd.run P m1 st = ECDSAAdd.run P m2 st := by
  induction P generalizing st with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | measureX _ _ _ => simp [ECDSAAdd.measurementCount] at hm
    | X _ => exact ih (by simpa [ECDSAAdd.measurementCount] using hm) _
    | CX _ _ => exact ih (by simpa [ECDSAAdd.measurementCount] using hm) _
    | CCX _ _ _ => exact ih (by simpa [ECDSAAdd.measurementCount] using hm) _

theorem run_cx_ccx_local (P : ECDSAAdd.Program) (S : Finset Wire)
    (hcx : ∀ g ∈ P, match g with | .CX _ _ => True | .CCX _ _ _ => True | _ => False)
    (hw : ECDSAAdd.wires P ⊆ S) :
    ∀ (s1 s2 : ECDSAAdd.State) (m1 m2 : List Bool),
      (ECDSAAdd.run P m1 s1).phase = s1.phase ∧
      (∀ w, w ∉ S → (ECDSAAdd.run P m1 s1).basis w = s1.basis w) ∧
      ((∀ w ∈ S, s1.basis w = s2.basis w) →
        ∀ w ∈ S, (ECDSAAdd.run P m1 s1).basis w = (ECDSAAdd.run P m2 s2).basis w) := by
  induction P with
  | nil => intro s1 s2 _ _; exact ⟨rfl, fun _ _ => rfl, fun h w hws => h w hws⟩
  | cons g gs ih =>
    intro s1 s2 m1 m2
    have hg := hcx g List.mem_cons_self
    have htl_cx := fun x hx => hcx x (List.mem_cons_of_mem _ hx)
    have hcons_w : ECDSAAdd.wires (g :: gs) = ECDSAAdd.Instr.wires g ∪ ECDSAAdd.wires gs := by
      change ECDSAAdd.wires ([g] ++ gs) = _; rw [ECDSAAdd.wires_append]; simp [ECDSAAdd.wires]
    rw [hcons_w] at hw
    have hgw : ECDSAAdd.Instr.wires g ⊆ S := Finset.subset_union_left.trans hw
    have htl_w : ECDSAAdd.wires gs ⊆ S := Finset.subset_union_right.trans hw
    cases g with
    | X _ => simp at hg
    | measureX _ _ _ => simp at hg
    | CX a b =>
      have ha : a ∈ S := hgw (by simp [ECDSAAdd.Instr.wires])
      have hb : b ∈ S := hgw (by simp [ECDSAAdd.Instr.wires])
      have hrec := ih htl_cx htl_w ⟨s1.phase, ECDSAAdd.writeBit s1.basis b (s1.basis b ^^ s1.basis a)⟩
        ⟨s2.phase, ECDSAAdd.writeBit s2.basis b (s2.basis b ^^ s2.basis a)⟩ m1 m2
      refine ⟨hrec.1, fun w hwn => ?_, fun hag w hws => ?_⟩
      · rw [ECDSAAdd.run, hrec.2.1 w hwn]
        have hwb : w ≠ b := fun e => hwn (e ▸ hb)
        simp [ECDSAAdd.writeBit, Function.update_apply, hwb]
      · rw [ECDSAAdd.run, ECDSAAdd.run]
        refine hrec.2.2 (fun u hu => ?_) w hws
        by_cases hub : u = b
        · subst hub; simp [ECDSAAdd.writeBit, Function.update_apply, hag a ha, hag u hu]
        · simp [ECDSAAdd.writeBit, Function.update_apply, hub, hag u hu]
    | CCX a b c =>
      have ha : a ∈ S := hgw (by simp [ECDSAAdd.Instr.wires])
      have hb : b ∈ S := hgw (by simp [ECDSAAdd.Instr.wires])
      have hc : c ∈ S := hgw (by simp [ECDSAAdd.Instr.wires])
      have hrec := ih htl_cx htl_w ⟨s1.phase, ECDSAAdd.writeBit s1.basis c (s1.basis c ^^ (s1.basis a && s1.basis b))⟩
        ⟨s2.phase, ECDSAAdd.writeBit s2.basis c (s2.basis c ^^ (s2.basis a && s2.basis b))⟩ m1 m2
      refine ⟨hrec.1, fun w hwn => ?_, fun hag w hws => ?_⟩
      · rw [ECDSAAdd.run, hrec.2.1 w hwn]
        have hwc : w ≠ c := fun e => hwn (e ▸ hc)
        simp [ECDSAAdd.writeBit, Function.update_apply, hwc]
      · rw [ECDSAAdd.run, ECDSAAdd.run]
        refine hrec.2.2 (fun u hu => ?_) w hws
        by_cases huc : u = c
        · subst huc; simp [ECDSAAdd.writeBit, Function.update_apply, hag a ha, hag b hb, hag u hu]
        · simp [ECDSAAdd.writeBit, Function.update_apply, huc, hag u hu]

theorem divMod3InvP_restore {k : Nat} (hk : k = 16 ∨ k = 17)
    (t u : BasisState) (m : List Bool)
    (hag : ∀ w ∈ rem1 :: rem0 :: bitsW k,
      u w = (ECDSAAdd.run (divMod3FwdP k rem1 rem0) List.nil ⟨false, t⟩).basis w) :
    (ECDSAAdd.run (divMod3InvP k rem1 rem0) m ⟨false, u⟩).phase = false ∧
    (∀ w ∈ rem1 :: rem0 :: bitsW k,
      (ECDSAAdd.run (divMod3InvP k rem1 rem0) m ⟨false, u⟩).basis w = t w) ∧
    (∀ w, w ∉ rem1 :: rem0 :: bitsW k →
      (ECDSAAdd.run (divMod3InvP k rem1 rem0) m ⟨false, u⟩).basis w = u w) := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hrm := rem_not_bitsW k hk
  have hall_loop : ∀ ws, ∀ g ∈ divMod3LoopP rem1 rem0 ws, match g with | .CX _ _ => True | .CCX _ _ _ => True | _ => False := by
    intro ws; induction ws with
    | nil => intro g hg; simp [divMod3LoopP] at hg
    | cons b rest ih =>
      intro g hg; simp only [divMod3LoopP, List.mem_append] at hg
      rcases hg with h | h
      · simp only [divMod3StepP, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      · exact ih g h
  have hall_inv : ∀ g ∈ divMod3InvP k rem1 rem0, match g with | .CX _ _ => True | .CCX _ _ _ => True | _ => False := by
    intro g hg
    have hf := List.mem_reverse.mp hg
    unfold divMod3FwdP at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (rfl | rfl) | h
    · trivial
    · trivial
    · exact hall_loop _ g h
  have hloc := run_cx_ccx_local (divMod3InvP k rem1 rem0) (rem1 :: rem0 :: bitsW k).toFinset hall_inv
    (divMod3FwdP_wires k hk1 rem1 rem0).2 ⟨false, u⟩
    (ECDSAAdd.run (divMod3FwdP k rem1 rem0) List.nil ⟨false, t⟩) m List.nil
  have hinv := divMod3InvP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil List.nil
  refine ⟨hloc.1, fun w hw => ?_, fun w hw => hloc.2.1 w (by simpa using hw)⟩
  have h1 := hloc.2.2 (fun x hx => hag x (List.mem_toFinset.mp hx)) w (List.mem_toFinset.mpr hw)
  rw [h1, hinv]

/-! ### `loadTripleXOpt256` (`768` clear ports; `22,769` Tof at `k=16`, `44,618` Tof at `k=17`) -/

def clearPortsTripleXOpt (k : Nat) : List (MeasuredClear.ClearPort (2 ^ k)) :=
  clearData (garb3Ports k .tripleX) ++ clearData (out3Ports k .tripleX)

theorem clearPortsTripleXOpt_len {k : Nat} (_hk : k = 16 ∨ k = 17) : (clearPortsTripleXOpt k).length = 768 := by
  simp only [clearPortsTripleXOpt, clearData, List.length_append, List.length_map,
    garb3Ports, out3Ports, ss3FieldPorts, List.length_ofFn, buf0_len, buf1_len, buf2_len]

def loadTripleXOptLen (k : Nat) : Nat :=
  compileProgLen (divMod3FwdP k rem1 rem0) +
  sskr3StepLen k +
  compileProgLen (divMod3InvP k rem1 rem0) +
  compileProgLen lowQXRSub + 256

def loadTripleXOptRefs (k s e : Nat) (he : s + loadTripleXOptLen k ≤ e) : List (Fin e) :=
  let s1 := s + compileProgLen (divMod3FwdP k rem1 rem0)
  let offG := s1 + 2 * ss3Nodes k + compileProgLen swap3P
  let s2 := s1 + sskr3StepLen k
  let s3 := s2 + compileProgLen (divMod3InvP k rem1 rem0)
  let s4 := s3 + compileProgLen lowQXRSub
  List.ofFn (fun i : Fin 512 => (⟨offG + i.val, by unfold loadTripleXOptLen sskr3StepLen at he; dsimp only [offG, s1]; omega⟩ : Fin e)) ++
  List.ofFn (fun i : Fin 256 => (⟨s4 + i.val, by unfold loadTripleXOptLen at he; dsimp only [s4, s3, s2, s1]; omega⟩ : Fin e))

theorem loadTripleXOptRefs_len (k s e : Nat) (he : s + loadTripleXOptLen k ≤ e) :
    (loadTripleXOptRefs k s e he).length = 768 := by
  simp only [loadTripleXOptRefs, List.length_append, List.length_ofFn]

def loadTripleXOpt256 {k : Nat} (hk : k = 16 ∨ k = 17) (s : Nat) :
    Straight (2 ^ k) s (s + loadTripleXOptLen k) :=
  let s1 := s + compileProgLen (divMod3FwdP k rem1 rem0)
  let s2 := s1 + sskr3StepLen k
  let s3 := s2 + compileProgLen (divMod3InvP k rem1 rem0)
  let s4 := s3 + compileProgLen lowQXRSub
  let p1 : Straight (2 ^ k) s s1 := compileProgFixed (divMod3FwdP k rem1 rem0) s
  let p2 : Straight (2 ^ k) s1 s2 := sskr3Step hk .tripleX s1
  let p3 : Straight (2 ^ k) s2 s3 := compileProgFixed (divMod3InvP k rem1 rem0) s2
  let p4 : Straight (2 ^ k) s3 s4 := compileProgFixed lowQXRSub s3
  let p5 : Straight (2 ^ k) s4 (s4 + 256) :=
    castStraight (show s4 + cWord.length = s4 + 256 by rw [cWord_len]) (xMeasureReg cWord s4)
  castStraight (by unfold loadTripleXOptLen; dsimp only [s1, s2, s3, s4]; omega)
    ((((p1.append p2).append p3).append p4).append p5)

theorem loadTripleXOpt256_props {k : Nat} (hk : k = 16 ∨ k = 17) (s : Nat) :
    (loadTripleXOpt256 hk s).WellFormed ∧
    removed 21 (loadTripleXOpt256 hk s) = 0 ∧
    (∀ read h, ((loadTripleXOpt256 hk s).instantiate read h).tCount ≤
      4 * (2 * (k - 1) + (ss3Nodes k + 512) + 2 * (k - 1) + 342)) ∧
    (loadTripleXOpt256 hk s).gateSlots ≤ 200000000 ∧
    ChallengeMigration.straightWires (loadTripleXOpt256 hk s) ⊆ support1342k k := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hrm := rem_not_bitsW k hk
  have hph := divMod3FwdP_physical k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2
  have hcnt_f := divMod3FwdP_counts k hk1 rem1 rem0
  have hcnt_i := divMod3InvP_counts k hk1 rem1 rem0
  have hsl_dm := divMod3FwdP_slots k hk1 rem1 rem0
  have hw_dm := divMod3FwdP_wires k hk1 rem1 rem0
  have hdm_sub : (rem1 :: rem0 :: bitsW k).toFinset ⊆ (support1342k k).toFinset := fun w hw => by
    simp only [List.mem_toFinset, List.mem_cons] at hw ⊢
    rcases hw with rfl | rfl | hb
    · exact cleanData793_sub_1342k k rem1_mem_cleanData793
    · exact cleanData793_sub_1342k k rem0_mem_cleanData793
    · rw [bitsW, List.mem_range'_1] at hb; rw [mem_support1342k_iff]; rcases hk with rfl | rfl <;> exact ⟨by omega, fun _ => by omega⟩
  have hdm_nqy : qWire ∉ (rem1 :: rem0 :: bitsW k).toFinset ∧ yWire ∉ (rem1 :: rem0 :: bitsW k).toFinset := by
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · simp only [List.mem_toFinset, List.mem_cons] at hm
      rcases hm with h | h | hb
      · have hcd := (mem_cleanData793_iff rem1).mp rem1_mem_cleanData793; rw [← h] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · have hcd := (mem_cleanData793_iff rem0).mp rem0_mem_cleanData793; rw [← h] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · rw [bitsW, List.mem_range'_1] at hb; simp only [qWire] at hb; omega
    · simp only [List.mem_toFinset, List.mem_cons] at hm
      rcases hm with h | h | hb
      · have hcd := (mem_cleanData793_iff rem1).mp rem1_mem_cleanData793; rw [← h] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · have hcd := (mem_cleanData793_iff rem0).mp rem0_mem_cleanData793; rw [← h] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · rw [bitsW, List.mem_range'_1] at hb; simp only [yWire] at hb; omega
  have hstep := sskr3Step_props hk .tripleX (s + compileProgLen (divMod3FwdP k rem1 rem0))
  have hx_nq : qWire ∉ ECDSAAdd.wires lowQXRSub := fun hm => by
    have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_left _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hx_ny : yWire ∉ ECDSAAdd.wires lowQXRSub := fun hm => by
    have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_left _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  have hx_w1342 : ECDSAAdd.wires lowQXRSub ⊆ (support1342k k).toFinset := fun w hw =>
    List.mem_toFinset.mpr ((List.append_subset.mpr ⟨pointX_sub_1342k k, cleanPool810_sub_1342k k⟩) (List.mem_toFinset.mp (lowQXRSub_wires hw)))
  have hcast_wf : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    rintro _ _ _ rfl _; exact Iff.rfl
  have hcast_rem : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_t : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1) read hh,
      ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by
    rintro _ _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  unfold loadTripleXOpt256
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_wf]
    refine YBlindingQrom.straight_append_wf ?_ (by rw [hcast_wf]; exact YBlindingQrom.xMeasureReg_wf cWord _)
    refine YBlindingQrom.straight_append_wf ?_ (compileProgFixed_wf lowQXRSub hx_nq hx_ny lowQXRSub_physical _)
    refine YBlindingQrom.straight_append_wf ?_ (compileProgFixed_wf _ (fun hm => hdm_nqy.1 (hw_dm.2 hm)) (fun hm => hdm_nqy.2 (hw_dm.2 hm)) hph.2 _)
    exact YBlindingQrom.straight_append_wf (compileProgFixed_wf _ (fun hm => hdm_nqy.1 (hw_dm.1 hm)) (fun hm => hdm_nqy.2 (hw_dm.1 hm)) hph.1 s) hstep.1
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      compileProgFixed_removed, hstep.2.1, compileProgFixed_removed, compileProgFixed_removed,
      hcast_rem, YBlindingQrom.xMeasureReg_removed]
  · intro read h; rw [hcast_t]
    have hcast_t_le : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1) hh B,
        (p.instantiate read hh).tCount ≤ B → ((castStraight heq p).instantiate read hh).tCount ≤ B := by
      rintro _ _ _ rfl _ _ _ hle; exact hle
    have t1 := YBlindingQrom.straight_append_tCount_le _ _ read h (4 * (2 * (k - 1))) (4 * (ss3Nodes k + 512))
      ((compileProgFixed_tCount _ s read h).trans (le_of_eq (by rw [hcnt_f.1])))
      (fun h' => hstep.2.2.1 read h')
    have t2 := YBlindingQrom.straight_append_tCount_le _ _ read h _ (4 * (2 * (k - 1))) t1
      (fun h' => (compileProgFixed_tCount _ _ read h').trans (le_of_eq (by rw [hcnt_i.1])))
    have t3 := YBlindingQrom.straight_append_tCount_le _ _ read h _ (4 * 342) t2
      (fun h' => (compileProgFixed_tCount lowQXRSub _ read h').trans (le_of_eq (by rw [lowQXRSub_counts.1])))
    have t4 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t3
      (fun h' => hcast_t_le (show _ + cWord.length = _ + 256 by rw [cWord_len]) _ h' 0
        (le_of_eq (YBlindingQrom.xMeasureReg_tCount cWord _ read h')))
    exact t4.trans (by omega)
  · rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
      straight_append_gateSlots, hcast_sl, YBlindingQrom.xMeasureReg_slots]
    have hsl1 := compileProgFixed_slots (n := 2 ^ k) (divMod3FwdP k rem1 rem0) s
    have hsl3 := compileProgFixed_slots (n := 2 ^ k) (divMod3InvP k rem1 rem0)
      (s + compileProgLen (divMod3FwdP k rem1 rem0) + sskr3StepLen k)
    have hsl4 := compileProgFixed_slots (n := 2 ^ k) lowQXRSub
      (s + compileProgLen (divMod3FwdP k rem1 rem0) + sskr3StepLen k + compileProgLen (divMod3InvP k rem1 rem0))
    have h4_sl := lowQXRSub_slots
    have h4_c := lowQXRSub_counts
    have hst_sl := hstep.2.2.2.1
    rcases hk with rfl | rfl <;> omega
  · rw [hcast_w, straightWires_append, straightWires_append, straightWires_append, straightWires_append]
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨
      compileProgFixed_wires _ (support1342k k) (hw_dm.1.trans hdm_sub) (qWire_mem_support1342k k) (yWire_mem_support1342k k) _,
      hstep.2.2.2.2⟩,
      compileProgFixed_wires _ (support1342k k) (hw_dm.2.trans hdm_sub) (qWire_mem_support1342k k) (yWire_mem_support1342k k) _⟩,
      compileProgFixed_wires _ (support1342k k) hx_w1342 (qWire_mem_support1342k k) (yWire_mem_support1342k k) _⟩,
      by rw [hcast_w]; exact (YBlindingQrom.xMeasureReg_wires cWord _).trans (fun w hw => cleanData793_sub_1342k k (List.mem_of_mem_take hw))⟩

/-! ### `loadPairXYClear256` (`1,536` clear ports; `45,478` Tof at `k=16`, `89,172` Tof at `k=17`) -/

def clearPortsPairXY (k : Nat) : List (MeasuredClear.ClearPort (2 ^ k)) :=
  clearData (garb3Ports k .x) ++ clearData (out3Ports k .x) ++
  clearData (garb3Ports k .y) ++ clearData (out3Ports k .y)

theorem clearPortsPairXY_len {k : Nat} (_hk : k = 16 ∨ k = 17) : (clearPortsPairXY k).length = 1536 := by
  simp only [clearPortsPairXY, clearData, List.length_append, List.length_map,
    garb3Ports, out3Ports, ss3FieldPorts, List.length_ofFn, buf0_len, buf1_len, buf2_len]

def loadPairXYLen (k : Nat) : Nat :=
  compileProgLen (divMod3FwdP k rem1 rem0) +
  sskr3StepLen k +
  compileProgLen lowQXRSub + 256 +
  sskr3StepLen k +
  compileProgLen (divMod3InvP k rem1 rem0) +
  compileProgLen lowQYRSub + 256

def loadPairXYRefs (k s e : Nat) (he : s + loadPairXYLen k ≤ e) : List (Fin e) :=
  let s1 := s + compileProgLen (divMod3FwdP k rem1 rem0)
  let offGX := s1 + 2 * ss3Nodes k + compileProgLen swap3P
  let s2 := s1 + sskr3StepLen k
  let s3 := s2 + compileProgLen lowQXRSub
  let s4 := s3 + 256
  let offGY := s4 + 2 * ss3Nodes k + compileProgLen swap3P
  let s5 := s4 + sskr3StepLen k
  let s6 := s5 + compileProgLen (divMod3InvP k rem1 rem0)
  let s7 := s6 + compileProgLen lowQYRSub
  List.ofFn (fun i : Fin 512 => (⟨offGX + i.val, by unfold loadPairXYLen sskr3StepLen at he; dsimp only [offGX, s1]; omega⟩ : Fin e)) ++
  List.ofFn (fun i : Fin 256 => (⟨s3 + i.val, by unfold loadPairXYLen at he; dsimp only [s3, s2, s1]; omega⟩ : Fin e)) ++
  List.ofFn (fun i : Fin 512 => (⟨offGY + i.val, by unfold loadPairXYLen sskr3StepLen at he; dsimp only [offGY, s4, s3, s2, s1]; unfold sskr3StepLen; omega⟩ : Fin e)) ++
  List.ofFn (fun i : Fin 256 => (⟨s7 + i.val, by unfold loadPairXYLen at he; dsimp only [s7, s6, s5, s4, s3, s2, s1]; omega⟩ : Fin e))

theorem loadPairXYRefs_len (k s e : Nat) (he : s + loadPairXYLen k ≤ e) :
    (loadPairXYRefs k s e he).length = 1536 := by
  simp only [loadPairXYRefs, List.length_append, List.length_ofFn]

def loadPairXYClear256 {k : Nat} (hk : k = 16 ∨ k = 17) (s : Nat) :
    Straight (2 ^ k) s (s + loadPairXYLen k) :=
  let s1 := s + compileProgLen (divMod3FwdP k rem1 rem0)
  let s2 := s1 + sskr3StepLen k
  let s3 := s2 + compileProgLen lowQXRSub
  let s4 := s3 + 256
  let s5 := s4 + sskr3StepLen k
  let s6 := s5 + compileProgLen (divMod3InvP k rem1 rem0)
  let s7 := s6 + compileProgLen lowQYRSub
  let p1 : Straight (2 ^ k) s s1 := compileProgFixed (divMod3FwdP k rem1 rem0) s
  let p2 : Straight (2 ^ k) s1 s2 := sskr3Step hk .x s1
  let p3 : Straight (2 ^ k) s2 s3 := compileProgFixed lowQXRSub s2
  let p4 : Straight (2 ^ k) s3 s4 :=
    castStraight (show s3 + cWord.length = s3 + 256 by rw [cWord_len]) (xMeasureReg cWord s3)
  let p5 : Straight (2 ^ k) s4 s5 := sskr3Step hk .y s4
  let p6 : Straight (2 ^ k) s5 s6 := compileProgFixed (divMod3InvP k rem1 rem0) s5
  let p7 : Straight (2 ^ k) s6 s7 := compileProgFixed lowQYRSub s6
  let p8 : Straight (2 ^ k) s7 (s7 + 256) :=
    castStraight (show s7 + cWord.length = s7 + 256 by rw [cWord_len]) (xMeasureReg cWord s7)
  castStraight (by unfold loadPairXYLen; dsimp only [s1, s2, s3, s4, s5, s6, s7]; omega)
    (((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8)

theorem loadPairXYClear256_props {k : Nat} (hk : k = 16 ∨ k = 17) (s : Nat) :
    (loadPairXYClear256 hk s).WellFormed ∧
    removed 21 (loadPairXYClear256 hk s) = 0 ∧
    (∀ read h, ((loadPairXYClear256 hk s).instantiate read h).tCount ≤
      4 * (2 * (k - 1) + (ss3Nodes k + 512) + 342 + (ss3Nodes k + 512) + 2 * (k - 1) + 342)) ∧
    (loadPairXYClear256 hk s).gateSlots ≤ 400000000 ∧
    ChallengeMigration.straightWires (loadPairXYClear256 hk s) ⊆ support1342k k := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hrm := rem_not_bitsW k hk
  have hph := divMod3FwdP_physical k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2
  have hcnt_f := divMod3FwdP_counts k hk1 rem1 rem0
  have hcnt_i := divMod3InvP_counts k hk1 rem1 rem0
  have hsl_dm := divMod3FwdP_slots k hk1 rem1 rem0
  have hw_dm := divMod3FwdP_wires k hk1 rem1 rem0
  have hdm_sub : (rem1 :: rem0 :: bitsW k).toFinset ⊆ (support1342k k).toFinset := fun w hw => by
    simp only [List.mem_toFinset, List.mem_cons] at hw ⊢
    rcases hw with rfl | rfl | hb
    · exact cleanData793_sub_1342k k rem1_mem_cleanData793
    · exact cleanData793_sub_1342k k rem0_mem_cleanData793
    · rw [bitsW, List.mem_range'_1] at hb; rw [mem_support1342k_iff]; rcases hk with rfl | rfl <;> exact ⟨by omega, fun _ => by omega⟩
  have hdm_nqy : qWire ∉ (rem1 :: rem0 :: bitsW k).toFinset ∧ yWire ∉ (rem1 :: rem0 :: bitsW k).toFinset := by
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · simp only [List.mem_toFinset, List.mem_cons] at hm
      rcases hm with h | h | hb
      · have hcd := (mem_cleanData793_iff rem1).mp rem1_mem_cleanData793; rw [← h] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · have hcd := (mem_cleanData793_iff rem0).mp rem0_mem_cleanData793; rw [← h] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · rw [bitsW, List.mem_range'_1] at hb; simp only [qWire] at hb; omega
    · simp only [List.mem_toFinset, List.mem_cons] at hm
      rcases hm with h | h | hb
      · have hcd := (mem_cleanData793_iff rem1).mp rem1_mem_cleanData793; rw [← h] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · have hcd := (mem_cleanData793_iff rem0).mp rem0_mem_cleanData793; rw [← h] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
      · rw [bitsW, List.mem_range'_1] at hb; simp only [yWire] at hb; omega
  let s1 := s + compileProgLen (divMod3FwdP k rem1 rem0)
  let s2 := s1 + sskr3StepLen k
  let s3 := s2 + compileProgLen lowQXRSub
  let s4 := s3 + 256
  have hstepX := sskr3Step_props hk .x s1
  have hstepY := sskr3Step_props hk .y s4
  have hx_nq : qWire ∉ ECDSAAdd.wires lowQXRSub := fun hm => by
    have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_left _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hx_ny : yWire ∉ ECDSAAdd.wires lowQXRSub := fun hm => by
    have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_left _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  have hy_nq : qWire ∉ ECDSAAdd.wires lowQYRSub := fun hm => by
    have := lowQYRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hy_ny : yWire ∉ ECDSAAdd.wires lowQYRSub := fun hm => by
    have := lowQYRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  have hx_w1342 : ECDSAAdd.wires lowQXRSub ⊆ (support1342k k).toFinset := fun w hw =>
    List.mem_toFinset.mpr ((List.append_subset.mpr ⟨pointX_sub_1342k k, cleanPool810_sub_1342k k⟩) (List.mem_toFinset.mp (lowQXRSub_wires hw)))
  have hy_w1342 : ECDSAAdd.wires lowQYRSub ⊆ (support1342k k).toFinset := fun w hw =>
    List.mem_toFinset.mpr ((List.append_subset.mpr ⟨pointY_sub_1342k k, cleanPool810_sub_1342k k⟩) (List.mem_toFinset.mp (lowQYRSub_wires hw)))
  have hcast_wf : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    rintro _ _ _ rfl _; exact Iff.rfl
  have hcast_rem : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_t : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1) read hh,
      ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by
    rintro _ _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  unfold loadPairXYClear256
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_wf]
    refine YBlindingQrom.straight_append_wf ?_ (by rw [hcast_wf]; exact YBlindingQrom.xMeasureReg_wf cWord _)
    refine YBlindingQrom.straight_append_wf ?_ (compileProgFixed_wf lowQYRSub hy_nq hy_ny lowQYRSub_physical _)
    refine YBlindingQrom.straight_append_wf ?_ (compileProgFixed_wf _ (fun hm => hdm_nqy.1 (hw_dm.2 hm)) (fun hm => hdm_nqy.2 (hw_dm.2 hm)) hph.2 _)
    refine YBlindingQrom.straight_append_wf ?_ hstepY.1
    refine YBlindingQrom.straight_append_wf ?_ (by rw [hcast_wf]; exact YBlindingQrom.xMeasureReg_wf cWord _)
    refine YBlindingQrom.straight_append_wf ?_ (compileProgFixed_wf lowQXRSub hx_nq hx_ny lowQXRSub_physical _)
    exact YBlindingQrom.straight_append_wf (compileProgFixed_wf _ (fun hm => hdm_nqy.1 (hw_dm.1 hm)) (fun hm => hdm_nqy.2 (hw_dm.1 hm)) hph.1 s) hstepX.1
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed,
      compileProgFixed_removed, hstepX.2.1, compileProgFixed_removed, hcast_rem, YBlindingQrom.xMeasureReg_removed,
      hstepY.2.1, compileProgFixed_removed, compileProgFixed_removed, hcast_rem, YBlindingQrom.xMeasureReg_removed]
  · intro read h; rw [hcast_t]
    have hcast_t_le : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1) hh B,
        (p.instantiate read hh).tCount ≤ B → ((castStraight heq p).instantiate read hh).tCount ≤ B := by
      rintro _ _ _ rfl _ _ _ hle; exact hle
    have t1 := YBlindingQrom.straight_append_tCount_le _ _ read h (4 * (2 * (k - 1))) (4 * (ss3Nodes k + 512))
      ((compileProgFixed_tCount _ s read h).trans (le_of_eq (by rw [hcnt_f.1])))
      (fun h' => hstepX.2.2.1 read h')
    have t2 := YBlindingQrom.straight_append_tCount_le _ _ read h _ (4 * 342) t1
      (fun h' => (compileProgFixed_tCount lowQXRSub _ read h').trans (le_of_eq (by rw [lowQXRSub_counts.1])))
    have t3 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t2
      (fun h' => hcast_t_le (show _ + cWord.length = _ + 256 by rw [cWord_len]) _ h' 0
        (le_of_eq (YBlindingQrom.xMeasureReg_tCount cWord _ read h')))
    have t4 := YBlindingQrom.straight_append_tCount_le _ _ read h _ (4 * (ss3Nodes k + 512)) t3
      (fun h' => hstepY.2.2.1 read h')
    have t5 := YBlindingQrom.straight_append_tCount_le _ _ read h _ (4 * (2 * (k - 1))) t4
      (fun h' => (compileProgFixed_tCount _ _ read h').trans (le_of_eq (by rw [hcnt_i.1])))
    have t6 := YBlindingQrom.straight_append_tCount_le _ _ read h _ (4 * 342) t5
      (fun h' => (compileProgFixed_tCount lowQYRSub _ read h').trans (le_of_eq (by rw [lowQYRSub_counts.1])))
    have t7 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t6
      (fun h' => hcast_t_le (show _ + cWord.length = _ + 256 by rw [cWord_len]) _ h' 0
        (le_of_eq (YBlindingQrom.xMeasureReg_tCount cWord _ read h')))
    exact t7.trans (by omega)
  · rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
      straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
      straight_append_gateSlots, hcast_sl, hcast_sl, YBlindingQrom.xMeasureReg_slots, YBlindingQrom.xMeasureReg_slots]
    have hsl1 := compileProgFixed_slots (n := 2 ^ k) (divMod3FwdP k rem1 rem0) s
    have hsl3 := compileProgFixed_slots (n := 2 ^ k) lowQXRSub s2
    have hsl6 := compileProgFixed_slots (n := 2 ^ k) (divMod3InvP k rem1 rem0) (s4 + sskr3StepLen k)
    have hsl7 := compileProgFixed_slots (n := 2 ^ k) lowQYRSub (s4 + sskr3StepLen k + compileProgLen (divMod3InvP k rem1 rem0))
    have h3_sl := lowQXRSub_slots; have h3_c := lowQXRSub_counts
    have h7_sl := lowQYRSub_slots; have h7_c := lowQYRSub_counts
    have hx_sl := hstepX.2.2.2.1; have hy_sl := hstepY.2.2.2.1
    dsimp only [s1, s2, s3, s4] at hsl3 hsl6 hsl7 hx_sl hy_sl
    rcases hk with rfl | rfl <;> omega
  · rw [hcast_w, straightWires_append, straightWires_append, straightWires_append, straightWires_append,
      straightWires_append, straightWires_append, straightWires_append]
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨
      List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨
        compileProgFixed_wires _ (support1342k k) (hw_dm.1.trans hdm_sub) (qWire_mem_support1342k k) (yWire_mem_support1342k k) _,
        hstepX.2.2.2.2⟩,
        compileProgFixed_wires _ (support1342k k) hx_w1342 (qWire_mem_support1342k k) (yWire_mem_support1342k k) _⟩,
        by rw [hcast_w]; exact (YBlindingQrom.xMeasureReg_wires cWord _).trans (fun w hw => cleanData793_sub_1342k k (List.mem_of_mem_take hw))⟩,
        hstepY.2.2.2.2⟩,
        compileProgFixed_wires _ (support1342k k) (hw_dm.2.trans hdm_sub) (qWire_mem_support1342k k) (yWire_mem_support1342k k) _⟩,
        compileProgFixed_wires _ (support1342k k) hy_w1342 (qWire_mem_support1342k k) (yWire_mem_support1342k k) _⟩,
        by rw [hcast_w]; exact (YBlindingQrom.xMeasureReg_wires cWord _).trans (fun w hw => cleanData793_sub_1342k k (List.mem_of_mem_take hw))⟩

/-! ### Exact `CatHistSim` for `loadTripleXOpt256` and `loadPairXYClear256` -/

private theorem reg_loaded_val3 {k : Nat} (reg : List Wire) (hreg : reg.length = 256)
    (field : PointField) (read : ConstantBit (2 ^ k) → Bool) (a : Nat) (t : BasisState)
    (hbit : ∀ j (hj : j < 256), t (reg[j]'(by rw [hreg]; exact hj)) = read ⟨rows1355 k a, field, ⟨j, hj⟩⟩) :
    ECDSAAdd.regValue reg t =
      boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, field, i⟩)) := by
  have haux : ∀ (m : Nat) (hm : m ≤ 256),
      ECDSAAdd.regValue (reg.drop (256 - m)) t =
      boolWordToNat (List.ofFn (fun i : Fin m => read ⟨rows1355 k a, field, ⟨256 - m + i.val, by omega⟩⟩)) := by
    intro m; induction m with
    | zero => intro _; simp [List.drop_of_length_le (show reg.length ≤ 256 by rw [hreg]), ECDSAAdd.regValue, boolWordToNat]
    | succ m ih =>
      intro hm
      have hcons : reg.drop (256 - (m + 1)) = reg[256 - (m + 1)]'(by rw [hreg]; omega) :: reg.drop (256 - m) := by
        have h1 := List.drop_eq_getElem_cons (l := reg) (i := 256 - (m + 1)) (by rw [hreg]; omega)
        rw [show 256 - (m + 1) + 1 = 256 - m by omega] at h1; exact h1
      rw [hcons, ecdsa_regValue_cons, ih (by omega), hbit (256 - (m + 1)) (by omega), List.ofFn_succ, boolWordToNat]
      have heq_fn : (fun i : Fin m => read ⟨rows1355 k a, field, ⟨256 - (m + 1) + i.succ.val, by omega⟩⟩) =
          (fun i : Fin m => read ⟨rows1355 k a, field, ⟨256 - m + i.val, by omega⟩⟩) := by
        funext i; exact congrArg (fun x => read ⟨rows1355 k a, field, x⟩) (Fin.ext (by dsimp only [Fin.val_succ]; omega))
      have h0 : (⟨256 - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ : Fin 256) = ⟨256 - (m + 1), by omega⟩ := Fin.ext (by simp)
      rw [heq_fn, h0]
      cases read ⟨rows1355 k a, field, ⟨256 - (m + 1), by omega⟩⟩ <;> simp [Bool.toNat]
  exact haux 256 (le_refl 256)

private theorem buf0_nodup : buf0.Nodup := by
  have h := List.nodup_iff_count.mp all787_nodup
  apply List.nodup_iff_count.mpr; intro w; have := h w
  simp only [List.count_append] at this ⊢; omega

private theorem out3Ports_targets (k : Nat) (field : PointField) :
    portTargets (out3Ports k field) = buf0 := by
  unfold out3Ports portTargets; exact ss3FieldPorts_targets _ _ _ _ _

private theorem out3Ports_port_eq {k : Nat} (field : PointField) (read : ConstantBit (2 ^ k) → Bool)
    (a : Nat) (t : BasisState) (hb0 : Clean buf0 t) :
    ∀ q ∈ clearData (out3Ports k field),
      tableXorState (portMask read (out3Ports k field) a) true t q.target =
        decide (read (q.ref a) = q.value) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hnd : (portTargets (out3Ports k field)).Nodup := by rw [out3Ports_targets]; exact buf0_nodup
  have hmem : p.target ∈ buf0 := out3Ports_targets k field ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
  have hps := port_selected read (out3Ports k field) a hnd p hp
  simp only [tableXorState, hb0 p.target hmem, Bool.false_xor, Bool.true_and, hps]

private theorem out3Ports_regValue {k : Nat} (field : PointField) (read : ConstantBit (2 ^ k) → Bool)
    (a : Nat) (t : BasisState) (hb0 : Clean buf0 t) :
    ECDSAAdd.regValue cWord (tableXorState (portMask read (out3Ports k field) a) true t) =
      boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, field, i⟩)) := by
  apply reg_loaded_val3 cWord cWord_len field read a
  intro j hj
  have hp : (⟨fun aa => ⟨rows1355 k aa, field, ⟨j, hj⟩⟩, true, buf0[j]'(by rw [buf0_len]; exact hj)⟩ : LookupPort (2 ^ k)) ∈ out3Ports k field := by
    unfold out3Ports ss3FieldPorts; exact List.mem_ofFn.mpr ⟨⟨j, by rw [buf0_len]; exact hj⟩, rfl⟩
  have hact := out3Ports_port_eq field read a t hb0 _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
  have hidx : cWord[j]'(by rw [cWord_len]; exact hj) = buf0[j]'(by rw [buf0_len]; exact hj) := by
    simp only [buf0_eq_cWord]
  simpa only [hidx, Bool.decide_eq_true] using hact

private theorem lowQXRSub_sim_local {k : Nat} (s0 : Nat) (read : ConstantBit (2 ^ k) → Bool) (h0 : Fin s0 → Bool) :
    CatHistSim yWire read (compileProgFixed (n := 2 ^ k) lowQXRSub s0) h0
      (fun _ => True)
      (fun _ t => t qWire = false ∧ t yWire = false ∧ ECDSAAdd.regValue cWord t < ECDSAAdd.p ∧
        ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        Clean buf1 t ∧
        t (cleanData793[512]'(by rw [cleanData793_len]; decide)) = false ∧
        t (cleanData793[513]'(by rw [cleanData793_len]; decide)) = false ∧
        t (cleanData793[514]'(by rw [cleanData793_len]; decide)) = false ∧
        GoodWindowedRSub rsubFK rsubFW (ECDSAAdd.regValue cWord t) (ECDSAAdd.regValue pointX t))
      (fun _ t => setRegVal pointX ((ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t)
      (fun _ _ => false) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hsub_nat (a b : Nat) (hb : b < ECDSAAdd.p) :
      (((a : ECDSAAdd.Fp) - (b : ECDSAAdd.Fp)).val) = (a + ECDSAAdd.p - b) % ECDSAAdd.p := by
    have hcast : ((a + ECDSAAdd.p - b : Nat) : ECDSAAdd.Fp) = (a : ECDSAAdd.Fp) - (b : ECDSAAdd.Fp) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [← hcast, ZMod.val_natCast]
  have hnq : qWire ∉ ECDSAAdd.wires lowQXRSub := fun hm => by
    have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_left _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hny : yWire ∉ ECDSAAdd.wires lowQXRSub := fun hm => by
    have := lowQXRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_left _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  refine compileProgFixed_sim lowQXRSub hnq hny lowQXRSub_physical s0 read h0 _ _
    (fun t m ⟨hc_lt, hx_lt, hb1, h512, h513, h514, hgood⟩ => ?_)
  have hres := lowQXRSub_correct_local (ECDSAAdd.regValue cWord t : ECDSAAdd.Fp) (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp)
    ⟨false, t⟩ m (by rw [ZMod.val_natCast_of_lt hc_lt]) (by rw [ZMod.val_natCast_of_lt hx_lt]) (by rw [← buf1_eq_slice]; exact hb1) h512 h513 h514
    (by rw [ZMod.val_natCast_of_lt hc_lt, ZMod.val_natCast_of_lt hx_lt]; exact hgood)
  refine ⟨hres.1, ?_⟩
  have hval_lt : (ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p < 2 ^ pointX.length := by
    rw [pointX_len]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256
  exact setRegVal_of_basis pointX List.nodup_range' _ hval_lt t _ (hres.2.1.trans (hsub_nat _ _ hx_lt)) hres.2.2

private theorem lowQYRSub_sim {k : Nat} (s0 : Nat) (read : ConstantBit (2 ^ k) → Bool) (h0 : Fin s0 → Bool) :
    CatHistSim yWire read (compileProgFixed (n := 2 ^ k) lowQYRSub s0) h0
      (fun _ => True)
      (fun _ t => t qWire = false ∧ t yWire = false ∧ ECDSAAdd.regValue cWord t < ECDSAAdd.p ∧
        ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧ (∀ w ∈ cleanData793, w ∉ cWord → t w = false) ∧
        GoodWindowedRSub rsubFK rsubFW (ECDSAAdd.regValue cWord t) (ECDSAAdd.regValue pointY t))
      (fun _ t => setRegVal pointY ((ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p) t)
      (fun _ _ => false) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hsub_nat (a b : Nat) (hb : b < ECDSAAdd.p) :
      (((a : ECDSAAdd.Fp) - (b : ECDSAAdd.Fp)).val) = (a + ECDSAAdd.p - b) % ECDSAAdd.p := by
    have hcast : ((a + ECDSAAdd.p - b : Nat) : ECDSAAdd.Fp) = (a : ECDSAAdd.Fp) - (b : ECDSAAdd.Fp) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [← hcast, ZMod.val_natCast]
  have hnq : qWire ∉ ECDSAAdd.wires lowQYRSub := fun hm => by
    have := lowQYRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hny : yWire ∉ ECDSAAdd.wires lowQYRSub := fun hm => by
    have := lowQYRSub_wires hm; simp only [List.mem_toFinset, List.mem_append] at this
    rcases this with h | h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  refine compileProgFixed_sim lowQYRSub hnq hny lowQYRSub_physical s0 read h0 _ _
    (fun t m ⟨hc_lt, hy_lt, hcl, hgood⟩ => ?_)
  have hres := lowQYRSub_correct (ECDSAAdd.regValue cWord t : ECDSAAdd.Fp) (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
    ⟨false, t⟩ m (by rw [ZMod.val_natCast_of_lt hc_lt]) (by rw [ZMod.val_natCast_of_lt hy_lt]) hcl
    (by rw [ZMod.val_natCast_of_lt hc_lt, ZMod.val_natCast_of_lt hy_lt]; exact hgood)
  refine ⟨hres.1, ?_⟩
  have hval_lt : (ECDSAAdd.regValue cWord t + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p < 2 ^ pointY.length := by
    rw [pointY_len]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256
  exact setRegVal_of_basis pointY List.nodup_range' _ hval_lt t _ (hres.2.1.trans (hsub_nat _ _ hy_lt)) hres.2.2

private theorem tableAddressValue_lt_two_pow (ws : List Wire) (t : BasisState) :
    tableAddressValue ws t < 2 ^ ws.length := by
  rw [← msbAddrVal_reverse_eq_tableAddressValue, ← List.length_reverse]
  exact msbAddrVal_lt ws.reverse t

private theorem add_lt_of_add_le3 {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2

private theorem ofFn_hpr3 {a b m off : Nat} (hle : a ≤ b) (hb : off + m ≤ a)
    (h1 : Fin a → Bool) (h2 : Fin b → Bool) (hpr : ∀ j : Fin a, h2 (Fin.castLE hle j) = h1 j) :
    List.ofFn (fun i : Fin m => h1 ⟨off + i.val, add_lt_of_add_le3 i.isLt hb⟩) =
    List.ofFn (fun i : Fin m => h2 ⟨off + i.val, add_lt_of_add_le3 i.isLt (hb.trans hle)⟩) := by
  apply List.ext_getElem
  · simp
  · intro i hi _; rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
    exact (hpr ⟨off + i, add_lt_of_add_le3 hi hb⟩).symm

private theorem rem_not_buf012 : rem1 ∉ buf0 ++ buf1 ++ buf2 ∧ rem0 ∉ buf0 ++ buf1 ++ buf2 := by
  have hcnt := List.nodup_iff_count.mp all787_nodup
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem1
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
  · have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rem0
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega

private theorem rem_not_cWord : rem1 ∉ cWord ∧ rem0 ∉ cWord :=
  ⟨fun hm => rem_not_buf012.1 (List.mem_append_left _ (List.mem_append_left _ (buf0_eq_cWord ▸ hm))),
   fun hm => rem_not_buf012.2 (List.mem_append_left _ (List.mem_append_left _ (buf0_eq_cWord ▸ hm)))⟩

private theorem px_py_not_dm (k : Nat) (hk : k = 16 ∨ k = 17) :
    (∀ w ∈ pointX, w ∉ rem1 :: rem0 :: bitsW k) ∧
    (∀ w ∈ pointY, w ∉ rem1 :: rem0 :: bitsW k) ∧
    (∀ w ∈ pointX, w ∉ cWord) ∧ (∀ w ∈ pointY, w ∉ cWord) := by
  have hcd_not_xy : ∀ w ∈ cleanData793, w ∉ pointX ∧ w ∉ pointY := fun w hw => by
    have hcd := (mem_cleanData793_iff w).mp hw
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · simp only [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hx; rcases hcd with h | h | h | h | h <;> omega
    · simp only [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hy; rcases hcd with h | h | h | h | h <;> omega
  refine ⟨fun w hw hm => ?_, fun w hw hm => ?_, fun w hw hc => (hcd_not_xy w (List.mem_of_mem_take hc)).1 hw,
    fun w hw hc => (hcd_not_xy w (List.mem_of_mem_take hc)).2 hw⟩
  · simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hb
    · exact (hcd_not_xy rem1 rem1_mem_cleanData793).1 hw
    · exact (hcd_not_xy rem0 rem0_mem_cleanData793).1 hw
    · simp only [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hw; rw [bitsW, List.mem_range'_1] at hb; rcases hk with rfl | rfl <;> omega
  · simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hb
    · exact (hcd_not_xy rem1 rem1_mem_cleanData793).2 hw
    · exact (hcd_not_xy rem0 rem0_mem_cleanData793).2 hw
    · simp only [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw; rw [bitsW, List.mem_range'_1] at hb; rcases hk with rfl | rfl <;> omega

private theorem dm_not_buf012_paths_root (k : Nat) (hk : k = 16 ∨ k = 17) :
    (∀ w ∈ buf0 ++ buf1 ++ buf2, w ∉ rem1 :: rem0 :: bitsW k) ∧
    (∀ w ∈ paths16_3, w ∉ rem1 :: rem0 :: bitsW k) ∧
    (root3 ∉ rem1 :: rem0 :: bitsW k) ∧
    (qWire ∉ rem1 :: rem0 :: bitsW k) ∧ (yWire ∉ rem1 :: rem0 :: bitsW k) := by
  have hcnt := List.nodup_iff_count.mp all787_nodup
  have hcd_nb : ∀ w ∈ cleanData793, w ∉ bitsW k := fun w hw hb => by
    have hcd := (mem_cleanData793_iff w).mp hw
    rw [bitsW, List.mem_range'_1] at hb; rcases hk with rfl | rfl <;> rcases hcd with h | h | h | h | h <;> omega
  refine ⟨fun w hw hm => ?_, fun w hw hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hb
    · exact rem_not_buf012.1 hw
    · exact rem_not_buf012.2 hw
    · exact hcd_nb w (buf012_sub_cleanData793 hw) hb
  · simp only [List.mem_cons] at hm
    have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt w
    rcases hm with rfl | rfl | hb
    · simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
    · simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h1 h2; omega
    · exact hcd_nb w (all787_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw))) hb
  · simp only [List.mem_cons] at hm
    have h2 := hcnt root3
    rcases hm with h | h | hb
    · rw [h] at h2; simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h2; omega
    · rw [h] at h2; simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true] at h2; omega
    · exact hcd_nb root3 root3_mem_cleanData793 hb
  · simp only [List.mem_cons] at hm
    rcases hm with h | h | hb
    · have hcd := (mem_cleanData793_iff rem1).mp rem1_mem_cleanData793; rw [← h] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
    · have hcd := (mem_cleanData793_iff rem0).mp rem0_mem_cleanData793; rw [← h] at hcd; simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
    · rw [bitsW, List.mem_range'_1] at hb; simp only [qWire] at hb; omega
  · simp only [List.mem_cons] at hm
    rcases hm with h | h | hb
    · have hcd := (mem_cleanData793_iff rem1).mp rem1_mem_cleanData793; rw [← h] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
    · have hcd := (mem_cleanData793_iff rem0).mp rem0_mem_cleanData793; rw [← h] at hcd; simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
    · rw [bitsW, List.mem_range'_1] at hb; simp only [yWire] at hb; omega

set_option maxHeartbeats 3200000 in
theorem loadTripleXOpt256_sim {k : Nat} (hk : k = 16 ∨ k = 17) (s : Nat)
    (read : ConstantBit (2 ^ k) → Bool) (h : Fin s → Bool) :
    CatHistSim yWire read (loadTripleXOpt256 hk s) h
      (fun _ => True)
      (fun _ t =>
        CleanOutside1355 t ∧
        ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)))
          (ECDSAAdd.regValue pointX t))
      (fun _ t =>
        let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩))
        setRegVal pointX ((A + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t)
      (fun h' t =>
        portParity1355 (clearPortsTripleXOpt k)
          ((loadTripleXOptRefs k s (s + loadTripleXOptLen k) (le_refl _)).map h')
          read (tableAddressValue (bitsW k) t)) := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hrm := rem_not_bitsW k hk
  have hph := divMod3FwdP_physical k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2
  have hcnt_f := divMod3FwdP_counts k hk1 rem1 rem0
  have hcnt_i := divMod3InvP_counts k hk1 rem1 rem0
  have hw_dm := divMod3FwdP_wires k hk1 rem1 rem0
  have hdisj_dm := dm_not_buf012_paths_root k hk
  have hxy_disj := px_py_not_dm k hk
  have hdm_nqy : (qWire ∉ ECDSAAdd.wires (divMod3FwdP k rem1 rem0) ∧ yWire ∉ ECDSAAdd.wires (divMod3FwdP k rem1 rem0)) ∧
      (qWire ∉ ECDSAAdd.wires (divMod3InvP k rem1 rem0) ∧ yWire ∉ ECDSAAdd.wires (divMod3InvP k rem1 rem0)) :=
    ⟨⟨fun hm => hdisj_dm.2.2.2.1 (List.mem_toFinset.mp (hw_dm.1 hm)),
      fun hm => hdisj_dm.2.2.2.2 (List.mem_toFinset.mp (hw_dm.1 hm))⟩,
     ⟨fun hm => hdisj_dm.2.2.2.1 (List.mem_toFinset.mp (hw_dm.2 hm)),
      fun hm => hdisj_dm.2.2.2.2 (List.mem_toFinset.mp (hw_dm.2 hm))⟩⟩
  have hcw_ny : yWire ∉ cWord := fun hm => by
    have hcd := (mem_cleanData793_iff yWire).mp (List.mem_of_mem_take hm)
    simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hcw_nq : qWire ∉ cWord := fun hm => by
    have hcd := (mem_cleanData793_iff qWire).mp (List.mem_of_mem_take hm)
    simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hcw_nd : cWord.Nodup := by rw [← buf0_eq_cWord]; exact buf0_nodup
  let s1 := s + compileProgLen (divMod3FwdP k rem1 rem0)
  let offG := s1 + 2 * ss3Nodes k + compileProgLen swap3P
  let s2 := s1 + sskr3StepLen k
  let s3 := s2 + compileProgLen (divMod3InvP k rem1 rem0)
  let s4 := s3 + compileProgLen lowQXRSub
  have hbG_2 : offG + 512 ≤ s2 := by dsimp only [s2, offG]; unfold sskr3StepLen; omega
  have hs23 : s2 ≤ s3 := Nat.le_add_right _ _
  have hs34 : s3 ≤ s4 := Nat.le_add_right _ _
  have hs45 : s4 ≤ s4 + 256 := Nat.le_add_right _ _
  have hbG_3 : offG + 512 ≤ s3 := hbG_2.trans hs23
  have hbG_4 : offG + 512 ≤ s4 := hbG_3.trans hs34
  let st1 (t : BasisState) : BasisState := (ECDSAAdd.run (divMod3FwdP k rem1 rem0) List.nil ⟨false, t⟩).basis
  let st2 (t : BasisState) : BasisState := tableXorState (portMask read (out3Ports k .tripleX) (tableAddressValue (bitsW k) t)) true (st1 t)
  let st3 (t : BasisState) : BasisState := tableXorState (portMask read (out3Ports k .tripleX) (tableAddressValue (bitsW k) t)) true t
  let st4 (t : BasisState) : BasisState :=
    let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩))
    setRegVal pointX ((A + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) (st3 t)
  -- Stage 1: divMod3FwdP
  have hS1 : CatHistSim yWire read (compileProgFixed (n := 2 ^ k) (divMod3FwdP k rem1 rem0) s) h
      (fun _ => True) (fun _ t => CleanOutside1355 t) (fun _ t => st1 t) (fun _ _ => false) :=
    (compileProgFixed_sim (divMod3FwdP k rem1 rem0) hdm_nqy.1.1 hdm_nqy.1.2 hph.1 s read h
      (fun t => t rem1 = false ∧ t rem0 = false) st1 (fun t m ⟨hr1, hr0⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ m hr1 hr0
        exact ⟨hc.1, congrArg ECDSAAdd.State.basis (run_meas_zero_irrel _ hcnt_f.2 m List.nil ⟨false, t⟩)⟩)).weaken
      (fun _ _ _ => trivial)
      (fun _ _ t hcl => ⟨(cleanOutside_qy hcl).1, (cleanOutside_qy hcl).2,
        cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793,
        cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793⟩)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  -- Stage 2: sskr3Step .tripleX
  have hS2 : CatHistSim yWire read ((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .tripleX s1)) h
      (fun _ => True) (fun _ t => CleanOutside1355 t) (fun _ t => st2 t)
      (fun h2 t => portParity1355 (clearData (garb3Ports k .tripleX))
        (List.ofFn (fun i : Fin 512 => h2 ⟨offG + i.val, add_lt_of_add_le3 i.isLt hbG_2⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS1 (fun h1 _ _ => sskr3Step_sim hk .tripleX s1 read h1)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hcl => hcl)
      (fun _ _ t _ _ _ hcl => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have ha_lt : tableAddressValue (bitsW k) t < 2 ^ k := by
          have := tableAddressValue_lt_two_pow (bitsW k) t; rwa [bitsW_len] at this
        have hdm_eq : 3 * msbAddrVal (selBits3MSB k) (st1 t) + (2 * (st1 t rem1).toNat + (st1 t rem0).toNat) = tableAddressValue (bitsW k) t := by
          change 3 * msbAddrVal (((bitsW k).take (k - 1)).reverse) (st1 t) + _ = _
          rw [hc.2.1, hc.2.2.2.1]; exact Nat.div_add_mod _ 3
        refine ⟨(hc.2.2.2.2 qWire hdisj_dm.2.2.2.1).trans (cleanOutside_qy hcl).1,
          (hc.2.2.2.2 yWire hdisj_dm.2.2.2.2).trans (cleanOutside_qy hcl).2,
          (hc.2.2.2.2 root3 hdisj_dm.2.2.1).trans (cleanOutside_cleanData793 hcl root3 root3_mem_cleanData793),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.2.1 w hw)).trans (cleanOutside_cleanData793 hcl w (all787_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw)))),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ hw)))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw)))),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw)))),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_right _ hw))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_right _ hw))),
          by rw [hc.2.2.2.1]; exact Nat.mod_lt _ (by decide),
          by rw [hdm_eq]; exact ha_lt⟩)
      (fun _ h2 t _ _ _ _ hcl => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hdm_eq : 3 * msbAddrVal (selBits3MSB k) (st1 t) + (2 * (st1 t rem1).toNat + (st1 t rem0).toNat) = tableAddressValue (bitsW k) t := by
          change 3 * msbAddrVal (((bitsW k).take (k - 1)).reverse) (st1 t) + _ = _
          rw [hc.2.1, hc.2.2.2.1]; exact Nat.div_add_mod _ 3
        refine ⟨by dsimp only [st2]; rw [hdm_eq], ?_⟩
        simp only [Bool.false_xor, hdm_eq]; rfl)
  -- Stage 3: divMod3InvP (restores rem1, rem0, bitsW k; preserves buf0!)
  have hS3 : CatHistSim yWire read
      (((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .tripleX s1)).append
        (compileProgFixed (divMod3InvP k rem1 rem0) s2)) h
      (fun _ => True) (fun _ t => CleanOutside1355 t) (fun _ t => st3 t)
      (fun h3 t => portParity1355 (clearData (garb3Ports k .tripleX))
        (List.ofFn (fun i : Fin 512 => h3 ⟨offG + i.val, add_lt_of_add_le3 i.isLt hbG_3⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS2
      (fun h2 _ _ => compileProgFixed_sim (divMod3InvP k rem1 rem0) hdm_nqy.2.1 hdm_nqy.2.2 hph.2 s2 read h2
        (fun _ => True) (fun u => (ECDSAAdd.run (divMod3InvP k rem1 rem0) List.nil ⟨false, u⟩).basis)
        (fun u m _ => by
          have hloc := run_cx_ccx_local (divMod3InvP k rem1 rem0) (rem1 :: rem0 :: bitsW k).toFinset
            (fun g hg => by
              have hf := List.mem_reverse.mp hg
              have hall_loop : ∀ ws, ∀ x ∈ divMod3LoopP rem1 rem0 ws, match x with | .CX _ _ => True | .CCX _ _ _ => True | _ => False := by
                intro ws; induction ws with
                | nil => intro x hx; simp [divMod3LoopP] at hx
                | cons b rest ih =>
                  intro x hx; simp only [divMod3LoopP, List.mem_append] at hx
                  rcases hx with h | h
                  · simp only [divMod3StepP, List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
                  · exact ih x h
              unfold divMod3FwdP at hf; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with (rfl | rfl) | h
              · trivial
              · trivial
              · exact hall_loop _ g h)
            hw_dm.2 ⟨false, u⟩ ⟨false, u⟩ m List.nil
          exact ⟨hloc.1, congrArg ECDSAAdd.State.basis (run_meas_zero_irrel _ hcnt_i.2 m List.nil ⟨false, u⟩)⟩))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hcl => hcl)
      (fun _ _ t _ _ _ hcl => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hqm : qWire ∉ portMask read (out3Ports k .tripleX) (tableAddressValue (bitsW k) t) := fun hm =>
          hcw_nq (buf0_eq_cWord ▸ (out3Ports_targets k .tripleX ▸ tableBitsMask_subset _ _ hm))
        have hym : yWire ∉ portMask read (out3Ports k .tripleX) (tableAddressValue (bitsW k) t) := fun hm =>
          hcw_ny (buf0_eq_cWord ▸ (out3Ports_targets k .tripleX ▸ tableBitsMask_subset _ _ hm))
        exact ⟨by dsimp only [st2, st1]; rw [tableXorState_outside _ _ _ _ hqm, hc.2.2.2.2 qWire hdisj_dm.2.2.2.1]; exact (cleanOutside_qy hcl).1,
               by dsimp only [st2, st1]; rw [tableXorState_outside _ _ _ _ hym, hc.2.2.2.2 yWire hdisj_dm.2.2.2.2]; exact (cleanOutside_qy hcl).2,
               trivial⟩)
      (fun h2 h3 t _ hpr23 _ _ hcl => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hdm_out_b0 : ∀ w ∈ rem1 :: rem0 :: bitsW k, w ∉ portMask read (out3Ports k .tripleX) (tableAddressValue (bitsW k) t) := fun w hw hm =>
          hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ (out3Ports_targets k .tripleX ▸ tableBitsMask_subset _ _ hm))) hw
        have hres := divMod3InvP_restore hk t (st2 t) List.nil (fun w hw => by
          dsimp only [st2]; exact tableXorState_outside _ _ _ _ (hdm_out_b0 w hw))
        refine ⟨?_, by simp only [Bool.xor_false]; rw [ofFn_hpr3 hs23 hbG_2 h2 h3 hpr23]⟩
        funext w
        by_cases hwdm : w ∈ rem1 :: rem0 :: bitsW k
        · dsimp only; rw [hres.2.1 w hwdm]
          exact (tableXorState_outside _ _ _ _ (hdm_out_b0 w hwdm)).symm
        · dsimp only; rw [hres.2.2 w hwdm]
          dsimp only [st2, st3, st1, tableXorState]
          rw [hc.2.2.2.2 w hwdm])
  -- Stage 4: lowQXRSub
  have hst3_out : ∀ (t : BasisState) (w : Wire), w ∉ cWord → st3 t w = t w := fun t w hnc =>
    tableXorState_outside _ _ _ _ (fun hm => hnc (buf0_eq_cWord ▸ (out3Ports_targets k .tripleX ▸ tableBitsMask_subset _ _ hm)))
  have hst3_val (t : BasisState) (hcl : CleanOutside1355 t) :
      ECDSAAdd.regValue cWord (st3 t) =
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) :=
    out3Ports_regValue .tripleX read (tableAddressValue (bitsW k) t) t
      (fun w hw => cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))
  have hS4 : CatHistSim yWire read
      ((((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .tripleX s1)).append
        (compileProgFixed (divMod3InvP k rem1 rem0) s2)).append
        (compileProgFixed lowQXRSub s3)) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)))
          (ECDSAAdd.regValue pointX t))
      (fun _ t => st4 t)
      (fun h4 t => portParity1355 (clearData (garb3Ports k .tripleX))
        (List.ofFn (fun i : Fin 512 => h4 ⟨offG + i.val, add_lt_of_add_le3 i.isLt hbG_4⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS3 (fun h3 _ _ => lowQXRSub_sim_local s3 read h3)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv.1)
      (fun _ _ t _ _ _ ⟨hcl, hx_lt, hA_lt, hgd⟩ => by
        have hpx_eq : ECDSAAdd.regValue pointX (st3 t) = ECDSAAdd.regValue pointX t :=
          ECDSAAdd.Arithmetic.regValue_congr pointX _ t (fun w hw => hst3_out t w (hxy_disj.2.2.1 w hw))
        have h512_ncw : cleanData793[512]'(by rw [cleanData793_len]; decide) ∉ cWord := by
          simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 512) _ (by decide)
        have h513_ncw : cleanData793[513]'(by rw [cleanData793_len]; decide) ∉ cWord := by
          simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 513) _ (by decide)
        have h514_ncw : cleanData793[514]'(by rw [cleanData793_len]; decide) ∉ cWord := by
          simpa [cWord] using slice_elem_not_mem cleanData793_nodup (a := 0) (b := 256) (k := 514) _ (by decide)
        refine ⟨(hst3_out t qWire hcw_nq).trans (cleanOutside_qy hcl).1,
          (hst3_out t yWire hcw_ny).trans (cleanOutside_qy hcl).2,
          by rw [hst3_val t hcl]; exact hA_lt, by rw [hpx_eq]; exact hx_lt,
          fun w hw => (hst3_out t w (fun hc => by
            have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr (buf0_eq_cWord ▸ hc)
            have h3 := List.nodup_iff_count.mp all787_nodup w; simp only [List.count_append] at h3; omega)).trans
            (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw)))),
          (hst3_out t _ h512_ncw).trans (cleanOutside_cleanData793 hcl _ (List.getElem_mem _)),
          (hst3_out t _ h513_ncw).trans (cleanOutside_cleanData793 hcl _ (List.getElem_mem _)),
          (hst3_out t _ h514_ncw).trans (cleanOutside_cleanData793 hcl _ (List.getElem_mem _)),
          by rw [hst3_val t hcl, hpx_eq]; exact hgd⟩)
      (fun h3 h4 t _ hpr34 _ _ ⟨hcl, _, _, _⟩ => by
        have hpx_eq : ECDSAAdd.regValue pointX (st3 t) = ECDSAAdd.regValue pointX t :=
          ECDSAAdd.Arithmetic.regValue_congr pointX _ t (fun w hw => hst3_out t w (hxy_disj.2.2.1 w hw))
        refine ⟨by dsimp only [st4]; rw [hst3_val t hcl, hpx_eq], ?_⟩
        simp only [Bool.xor_false]; rw [ofFn_hpr3 hs34 hbG_3 h3 h4 hpr34])
  -- Stage 5: xMeasureReg cWord
  unfold loadTripleXOpt256
  refine (CatHistSim.castEnd _ (CatHistSim.seq hS4
    (fun h4 _ _ => CatHistSim.castEnd _ (xMeasureReg_sim yWire cWord hcw_ny hcw_nd s4 read h4))
    (Hout := fun _ => True)
    (Vout := fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
      boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) < ECDSAAdd.p ∧
      GoodWindowedRSub rsubFK rsubFW
        (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)))
        (ECDSAAdd.regValue pointX t))
    (Fout := fun _ t =>
      let A := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩))
      setRegVal pointX ((A + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t)
    (Pout := fun h5 t =>
      portParity1355 (clearPortsTripleXOpt k)
        (List.ofFn (fun i : Fin 512 => h5 ⟨offG + i.val, add_lt_of_add_le3 i.isLt (hbG_4.trans hs45)⟩) ++
         List.ofFn (fun i : Fin 256 => h5 ⟨s4 + i.val, add_lt_of_add_le3 i.isLt le_rfl⟩))
        read (tableAddressValue (bitsW k) t))
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h4 h5 t _ hpr45 _ _ ⟨hcl, _, _, _⟩ => by
      refine ⟨?_, ?_⟩
      · funext w; dsimp only
        by_cases hwc : w ∈ cWord
        · rw [clearRegister_clean cWord _ w hwc, setRegVal_outside pointX _ t w (fun hx => hxy_disj.2.2.1 w hx hwc)]
          exact (cleanOutside_cleanData793 hcl w (List.mem_of_mem_take hwc)).symm
        · rw [MeasuredClear.clearRegister_frame cWord _ w hwc]
          by_cases hwpx : w ∈ pointX
          · exact setRegVal_mem_indep pointX _ _ t w hwpx
          · dsimp only [st4]; rw [setRegVal_outside pointX _ _ w hwpx, setRegVal_outside pointX _ t w hwpx, hst3_out t w hwc]
      · have hstay : ∀ q ∈ clearData (out3Ports k .tripleX), st4 t q.target = decide (read (q.ref (tableAddressValue (bitsW k) t)) = q.value) := by
          intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          have hmem : p.target ∈ cWord := buf0_eq_cWord ▸ (out3Ports_targets k .tripleX ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hnpx : p.target ∉ pointX := fun hx => hxy_disj.2.2.1 p.target hx hmem
          dsimp only [st4]; rw [setRegVal_outside pointX _ _ p.target hnpx]
          exact out3Ports_port_eq .tripleX read (tableAddressValue (bitsW k) t) t
            (fun w hw => cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))
            _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hpar := xMeasureParity_eq_portParity (clearData (out3Ports k .tripleX))
          (List.ofFn (fun i : Fin 256 => h5 ⟨s4 + i.val, add_lt_of_add_le3 i.isLt le_rfl⟩))
          read (tableAddressValue (bitsW k) t) (st4 t) hstay
        have htg : (clearData (out3Ports k .tripleX)).map MeasuredClear.ClearPort.target = cWord := by
          rw [clearData_targets, out3Ports_targets, buf0_eq_cWord]
        rw [htg] at hpar
        have hof : List.ofFn (fun i : Fin cWord.length =>
            (fun j => h5 (Fin.cast (show s4 + cWord.length = s4 + 256 by rw [cWord_len]) j)) ⟨s4 + i.val, by omega⟩) =
            List.ofFn (fun i : Fin 256 => h5 ⟨s4 + i.val, add_lt_of_add_le3 i.isLt le_rfl⟩) := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, cWord_len]
          · intro i _ _; simp only [List.getElem_ofFn]; rfl
        have hlenG : (clearData (garb3Ports k .tripleX)).length = 512 := by
          simp only [clearData, List.length_map, garb3Ports, List.length_append, ss3FieldPorts, List.length_ofFn, buf1_len, buf2_len]
        rw [ofFn_hpr3 hs45 hbG_4 h4 h5 hpr45, hof, hpar, clearPortsTripleXOpt]
        refine (portParity1355_append (clearData (garb3Ports k .tripleX)) (clearData (out3Ports k .tripleX)) _ _ ?_ read (tableAddressValue (bitsW k) t)).symm
        simp only [List.length_ofFn, hlenG]))).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

set_option maxHeartbeats 4000000 in
theorem loadPairXYClear256_sim {k : Nat} (hk : k = 16 ∨ k = 17) (s : Nat)
    (read : ConstantBit (2 ^ k) → Bool) (h : Fin s → Bool) :
    CatHistSim yWire read (loadPairXYClear256 hk s) h
      (fun _ => True)
      (fun _ t =>
        CleanOutside1355 t ∧
        ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)))
          (ECDSAAdd.regValue pointX t) ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)))
          (ECDSAAdd.regValue pointY t))
      (fun _ t =>
        let a := tableAddressValue (bitsW k) t
        let AX := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, .x, i⟩))
        let AY := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, .y, i⟩))
        setRegVal pointY ((AY + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p)
          (setRegVal pointX ((AX + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t))
      (fun h' t =>
        portParity1355 (clearPortsPairXY k)
          ((loadPairXYRefs k s (s + loadPairXYLen k) (le_refl _)).map h')
          read (tableAddressValue (bitsW k) t)) := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
  have hrm := rem_not_bitsW k hk
  have hph := divMod3FwdP_physical k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2
  have hcnt_f := divMod3FwdP_counts k hk1 rem1 rem0
  have hcnt_i := divMod3InvP_counts k hk1 rem1 rem0
  have hw_dm := divMod3FwdP_wires k hk1 rem1 rem0
  have hdisj_dm := dm_not_buf012_paths_root k hk
  have hxy_disj := px_py_not_dm k hk
  have hdm_nqy : (qWire ∉ ECDSAAdd.wires (divMod3FwdP k rem1 rem0) ∧ yWire ∉ ECDSAAdd.wires (divMod3FwdP k rem1 rem0)) ∧
      (qWire ∉ ECDSAAdd.wires (divMod3InvP k rem1 rem0) ∧ yWire ∉ ECDSAAdd.wires (divMod3InvP k rem1 rem0)) :=
    ⟨⟨fun hm => hdisj_dm.2.2.2.1 (List.mem_toFinset.mp (hw_dm.1 hm)),
      fun hm => hdisj_dm.2.2.2.2 (List.mem_toFinset.mp (hw_dm.1 hm))⟩,
     ⟨fun hm => hdisj_dm.2.2.2.1 (List.mem_toFinset.mp (hw_dm.2 hm)),
      fun hm => hdisj_dm.2.2.2.2 (List.mem_toFinset.mp (hw_dm.2 hm))⟩⟩
  have hcw_ny : yWire ∉ cWord := fun hm => by
    have hcd := (mem_cleanData793_iff yWire).mp (List.mem_of_mem_take hm)
    simp only [yWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hcw_nq : qWire ∉ cWord := fun hm => by
    have hcd := (mem_cleanData793_iff qWire).mp (List.mem_of_mem_take hm)
    simp only [qWire] at hcd; rcases hcd with h | h | h | h | h <;> omega
  have hcw_nd : cWord.Nodup := by rw [← buf0_eq_cWord]; exact buf0_nodup
  have hpx_disj_cd : ∀ w ∈ cleanData793, w ∉ pointX := fun w hw hx => by
    have hcd := (mem_cleanData793_iff w).mp hw
    simp only [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hx; rcases hcd with h | h | h | h | h <;> omega
  have hpx_disj_py : ∀ w ∈ pointY, w ∉ pointX := fun w hy hx => by
    simp only [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hy; simp only [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hx; omega
  have hpx_nqy : qWire ∉ pointX ∧ yWire ∉ pointX := by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hx; simp only [qWire] at hx; omega
    · simp only [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hx; simp only [yWire] at hx; omega
  let s1 := s + compileProgLen (divMod3FwdP k rem1 rem0)
  let offGX := s1 + 2 * ss3Nodes k + compileProgLen swap3P
  let s2 := s1 + sskr3StepLen k
  let s3 := s2 + compileProgLen lowQXRSub
  let s4 := s3 + 256
  let offGY := s4 + 2 * ss3Nodes k + compileProgLen swap3P
  let s5 := s4 + sskr3StepLen k
  let s6 := s5 + compileProgLen (divMod3InvP k rem1 rem0)
  let s7 := s6 + compileProgLen lowQYRSub
  have hbGX_2 : offGX + 512 ≤ s2 := by dsimp only [s2, offGX]; unfold sskr3StepLen; omega
  have hs23 : s2 ≤ s3 := Nat.le_add_right _ _
  have hs34 : s3 ≤ s4 := Nat.le_add_right _ _
  have hs45 : s4 ≤ s5 := Nat.le_add_right _ _
  have hbGY_5 : offGY + 512 ≤ s5 := by dsimp only [s5, offGY]; unfold sskr3StepLen; omega
  have hs56 : s5 ≤ s6 := Nat.le_add_right _ _
  have hs67 : s6 ≤ s7 := Nat.le_add_right _ _
  have hs78 : s7 ≤ s7 + 256 := Nat.le_add_right _ _
  have hbGX_3 : offGX + 512 ≤ s3 := hbGX_2.trans hs23
  have hbGX_4 : offGX + 512 ≤ s4 := hbGX_3.trans hs34
  have hbGX_5 : offGX + 512 ≤ s5 := hbGX_4.trans hs45
  have hbGX_6 : offGX + 512 ≤ s6 := hbGX_5.trans hs56
  have hbGX_7 : offGX + 512 ≤ s7 := hbGX_6.trans hs67
  have hbX_4 : s3 + 256 ≤ s4 := le_rfl
  have hbX_5 : s3 + 256 ≤ s5 := hbX_4.trans hs45
  have hbX_6 : s3 + 256 ≤ s6 := hbX_5.trans hs56
  have hbX_7 : s3 + 256 ≤ s7 := hbX_6.trans hs67
  have hbGY_6 : offGY + 512 ≤ s6 := hbGY_5.trans hs56
  have hbGY_7 : offGY + 512 ≤ s7 := hbGY_6.trans hs67
  let st1 (t : BasisState) : BasisState := (ECDSAAdd.run (divMod3FwdP k rem1 rem0) List.nil ⟨false, t⟩).basis
  let st2 (t : BasisState) : BasisState := tableXorState (portMask read (out3Ports k .x) (tableAddressValue (bitsW k) t)) true (st1 t)
  let st3 (t : BasisState) : BasisState :=
    let AX := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩))
    setRegVal pointX ((AX + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) (st2 t)
  let st4 (t : BasisState) : BasisState :=
    let AX := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩))
    setRegVal pointX ((AX + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) (st1 t)
  let st5 (t : BasisState) : BasisState := tableXorState (portMask read (out3Ports k .y) (tableAddressValue (bitsW k) t)) true (st4 t)
  let stX (t : BasisState) : BasisState :=
    let AX := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩))
    setRegVal pointX ((AX + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t
  let st6 (t : BasisState) : BasisState := tableXorState (portMask read (out3Ports k .y) (tableAddressValue (bitsW k) t)) true (stX t)
  let st7 (t : BasisState) : BasisState :=
    let AY := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩))
    setRegVal pointY ((AY + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p) (st6 t)
  -- Stage 1: divMod3FwdP
  have hS1 : CatHistSim yWire read (compileProgFixed (n := 2 ^ k) (divMod3FwdP k rem1 rem0) s) h
      (fun _ => True) (fun _ t => CleanOutside1355 t) (fun _ t => st1 t) (fun _ _ => false) :=
    (compileProgFixed_sim (divMod3FwdP k rem1 rem0) hdm_nqy.1.1 hdm_nqy.1.2 hph.1 s read h
      (fun t => t rem1 = false ∧ t rem0 = false) st1 (fun t m ⟨hr1, hr0⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ m hr1 hr0
        exact ⟨hc.1, congrArg ECDSAAdd.State.basis (run_meas_zero_irrel _ hcnt_f.2 m List.nil ⟨false, t⟩)⟩)).weaken
      (fun _ _ _ => trivial)
      (fun _ _ t hcl => ⟨(cleanOutside_qy hcl).1, (cleanOutside_qy hcl).2,
        cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793,
        cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793⟩)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  -- Stage 2: sskr3Step .x
  have hS2 : CatHistSim yWire read ((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .x s1)) h
      (fun _ => True) (fun _ t => CleanOutside1355 t) (fun _ t => st2 t)
      (fun h2 t => portParity1355 (clearData (garb3Ports k .x))
        (List.ofFn (fun i : Fin 512 => h2 ⟨offGX + i.val, add_lt_of_add_le3 i.isLt hbGX_2⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS1 (fun h1 _ _ => sskr3Step_sim hk .x s1 read h1)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hcl => hcl)
      (fun _ _ t _ _ _ hcl => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have ha_lt : tableAddressValue (bitsW k) t < 2 ^ k := by
          have := tableAddressValue_lt_two_pow (bitsW k) t; rwa [bitsW_len] at this
        have hdm_eq : 3 * msbAddrVal (selBits3MSB k) (st1 t) + (2 * (st1 t rem1).toNat + (st1 t rem0).toNat) = tableAddressValue (bitsW k) t := by
          change 3 * msbAddrVal (((bitsW k).take (k - 1)).reverse) (st1 t) + _ = _
          rw [hc.2.1, hc.2.2.2.1]; exact Nat.div_add_mod _ 3
        refine ⟨(hc.2.2.2.2 qWire hdisj_dm.2.2.2.1).trans (cleanOutside_qy hcl).1,
          (hc.2.2.2.2 yWire hdisj_dm.2.2.2.2).trans (cleanOutside_qy hcl).2,
          (hc.2.2.2.2 root3 hdisj_dm.2.2.1).trans (cleanOutside_cleanData793 hcl root3 root3_mem_cleanData793),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.2.1 w hw)).trans (cleanOutside_cleanData793 hcl w (all787_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw)))),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ hw)))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw)))),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw)))),
          fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_right _ hw))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_right _ hw))),
          by rw [hc.2.2.2.1]; exact Nat.mod_lt _ (by decide),
          by rw [hdm_eq]; exact ha_lt⟩)
      (fun _ h2 t _ _ _ _ hcl => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hdm_eq : 3 * msbAddrVal (selBits3MSB k) (st1 t) + (2 * (st1 t rem1).toNat + (st1 t rem0).toNat) = tableAddressValue (bitsW k) t := by
          change 3 * msbAddrVal (((bitsW k).take (k - 1)).reverse) (st1 t) + _ = _
          rw [hc.2.1, hc.2.2.2.1]; exact Nat.div_add_mod _ 3
        refine ⟨by dsimp only [st2]; rw [hdm_eq], ?_⟩
        simp only [Bool.false_xor, hdm_eq]; rfl)
  -- Stage 3: lowQXRSub (while rem1, rem0 remain active at indices 768, 769!)
  have hst2_out_c : ∀ (t : BasisState) (w : Wire), w ∉ cWord → st2 t w = st1 t w := fun t w hnc =>
    tableXorState_outside _ _ _ _ (fun hm => hnc (buf0_eq_cWord ▸ (out3Ports_targets k .x ▸ tableBitsMask_subset _ _ hm)))
  have hst2_val (t : BasisState) (hcl : CleanOutside1355 t) :
      ECDSAAdd.regValue cWord (st2 t) =
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) := by
    have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
      (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
      (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
    exact out3Ports_regValue .x read (tableAddressValue (bitsW k) t) (st1 t)
      (fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ hw)))).trans
        (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw)))))
  have hS3 : CatHistSim yWire read
      (((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .x s1)).append
        (compileProgFixed lowQXRSub s2)) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)))
          (ECDSAAdd.regValue pointX t))
      (fun _ t => st3 t)
      (fun h3 t => portParity1355 (clearData (garb3Ports k .x))
        (List.ofFn (fun i : Fin 512 => h3 ⟨offGX + i.val, add_lt_of_add_le3 i.isLt hbGX_3⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS2 (fun h2 _ _ => lowQXRSub_sim_local s2 read h2)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv.1)
      (fun _ _ t _ _ _ ⟨hcl, hx_lt, hAX_lt, hgdX⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hpx_eq : ECDSAAdd.regValue pointX (st2 t) = ECDSAAdd.regValue pointX t :=
          ECDSAAdd.Arithmetic.regValue_congr pointX _ t (fun w hw =>
            (hst2_out_c t w (hxy_disj.2.2.1 w hw)).trans (hc.2.2.2.2 w (hxy_disj.1 w hw)))
        have h512_m := elem512_mem_buf2
        have h513_m := elem513_mem_buf2
        have h514_m := elem514_mem_buf2
        have hncw_of_b12 : ∀ w ∈ buf1 ++ buf2, w ∉ cWord := fun w hw hc' => by
          have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr (buf0_eq_cWord ▸ hc')
          have h3 := List.nodup_iff_count.mp all787_nodup w; simp only [List.count_append] at h1 h3; omega
        refine ⟨(hst2_out_c t qWire hcw_nq).trans ((hc.2.2.2.2 qWire hdisj_dm.2.2.2.1).trans (cleanOutside_qy hcl).1),
          (hst2_out_c t yWire hcw_ny).trans ((hc.2.2.2.2 yWire hdisj_dm.2.2.2.2).trans (cleanOutside_qy hcl).2),
          by rw [hst2_val t hcl]; exact hAX_lt, by rw [hpx_eq]; exact hx_lt,
          fun w hw => (hst2_out_c t w (hncw_of_b12 w (List.mem_append_left _ hw))).trans
            ((hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans
              (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw))))),
          (hst2_out_c t _ (hncw_of_b12 _ (List.mem_append_right _ h512_m))).trans
            ((hc.2.2.2.2 _ (hdisj_dm.1 _ (List.mem_append_right _ h512_m))).trans (cleanOutside_cleanData793 hcl _ (List.getElem_mem _))),
          (hst2_out_c t _ (hncw_of_b12 _ (List.mem_append_right _ h513_m))).trans
            ((hc.2.2.2.2 _ (hdisj_dm.1 _ (List.mem_append_right _ h513_m))).trans (cleanOutside_cleanData793 hcl _ (List.getElem_mem _))),
          (hst2_out_c t _ (hncw_of_b12 _ (List.mem_append_right _ h514_m))).trans
            ((hc.2.2.2.2 _ (hdisj_dm.1 _ (List.mem_append_right _ h514_m))).trans (cleanOutside_cleanData793 hcl _ (List.getElem_mem _))),
          by rw [hst2_val t hcl, hpx_eq]; exact hgdX⟩)
      (fun h2 h3 t _ hpr23 _ _ ⟨hcl, _, _, _⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hpx_eq : ECDSAAdd.regValue pointX (st2 t) = ECDSAAdd.regValue pointX t :=
          ECDSAAdd.Arithmetic.regValue_congr pointX _ t (fun w hw =>
            (hst2_out_c t w (hxy_disj.2.2.1 w hw)).trans (hc.2.2.2.2 w (hxy_disj.1 w hw)))
        refine ⟨by dsimp only [st3]; rw [hst2_val t hcl, hpx_eq], ?_⟩
        simp only [Bool.xor_false]; rw [ofFn_hpr3 hs23 hbGX_2 h2 h3 hpr23])
  -- Stage 4: xMeasureReg cWord (clears X word, keeps rem1/rem0/bitsW k intact!)
  have hS4 : CatHistSim yWire read
      ((((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .x s1)).append
        (compileProgFixed lowQXRSub s2)).append
        (castStraight (show s3 + cWord.length = s4 by dsimp only [s4]; rw [cWord_len]) (xMeasureReg cWord s3))) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)))
          (ECDSAAdd.regValue pointX t))
      (fun _ t => st4 t)
      (fun h4 t => portParity1355 (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x))
        (List.ofFn (fun i : Fin 512 => h4 ⟨offGX + i.val, add_lt_of_add_le3 i.isLt hbGX_4⟩) ++
         List.ofFn (fun i : Fin 256 => h4 ⟨s3 + i.val, add_lt_of_add_le3 i.isLt hbX_4⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS3
      (fun h3 _ _ => CatHistSim.castEnd _ (xMeasureReg_sim yWire cWord hcw_ny hcw_nd s3 read h3))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
      (fun h3 h4 t _ hpr34 _ _ ⟨hcl, _, _, _⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        refine ⟨?_, ?_⟩
        · funext w; dsimp only [st4]
          by_cases hwc : w ∈ cWord
          · rw [clearRegister_clean cWord _ w hwc, setRegVal_outside pointX _ _ w (fun hx => hxy_disj.2.2.1 w hx hwc)]
            exact ((hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ (buf0_eq_cWord ▸ hwc))))).trans
              (cleanOutside_cleanData793 hcl w (List.mem_of_mem_take hwc))).symm
          · rw [MeasuredClear.clearRegister_frame cWord _ w hwc]
            by_cases hwpx : w ∈ pointX
            · exact setRegVal_mem_indep pointX _ _ _ w hwpx
            · dsimp only [st3]; rw [setRegVal_outside pointX _ _ w hwpx, setRegVal_outside pointX _ _ w hwpx, hst2_out_c t w hwc]
        · have hstay : ∀ q ∈ clearData (out3Ports k .x), st3 t q.target = decide (read (q.ref (tableAddressValue (bitsW k) t)) = q.value) := by
            intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            have hmem : p.target ∈ cWord := buf0_eq_cWord ▸ (out3Ports_targets k .x ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
            dsimp only [st3]; rw [setRegVal_outside pointX _ _ p.target (fun hx => hxy_disj.2.2.1 p.target hx hmem)]
            exact out3Ports_port_eq .x read (tableAddressValue (bitsW k) t) (st1 t)
              (fun w hw => (hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ hw)))).trans
                (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw)))))
              _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hpar := xMeasureParity_eq_portParity (clearData (out3Ports k .x))
            (List.ofFn (fun i : Fin 256 => h4 ⟨s3 + i.val, add_lt_of_add_le3 i.isLt hbX_4⟩))
            read (tableAddressValue (bitsW k) t) (st3 t) hstay
          have htg : (clearData (out3Ports k .x)).map MeasuredClear.ClearPort.target = cWord := by
            rw [clearData_targets, out3Ports_targets, buf0_eq_cWord]
          rw [htg] at hpar
          have hof : List.ofFn (fun i : Fin cWord.length =>
              (fun j => h4 (Fin.cast (show s3 + cWord.length = s4 by dsimp only [s4]; rw [cWord_len]) j)) ⟨s3 + i.val, by omega⟩) =
              List.ofFn (fun i : Fin 256 => h4 ⟨s3 + i.val, add_lt_of_add_le3 i.isLt hbX_4⟩) := by
            apply List.ext_getElem
            · simp only [List.length_ofFn, cWord_len]
            · intro i _ _; simp only [List.getElem_ofFn]; rfl
          have hlenG : (clearData (garb3Ports k .x)).length = 512 := by
            simp only [clearData, List.length_map, garb3Ports, List.length_append, ss3FieldPorts, List.length_ofFn, buf1_len, buf2_len]
          rw [ofFn_hpr3 hs34 hbGX_3 h3 h4 hpr34, hof, hpar]
          refine (portParity1355_append (clearData (garb3Ports k .x)) (clearData (out3Ports k .x)) _ _ ?_ read (tableAddressValue (bitsW k) t)).symm
          simp only [List.length_ofFn, hlenG])
  -- Stage 5: sskr3Step .y (reuses ALREADY-COMPUTED divMod3!)
  have hS5 : CatHistSim yWire read
      (((((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .x s1)).append
        (compileProgFixed lowQXRSub s2)).append
        (castStraight (show s3 + cWord.length = s4 by dsimp only [s4]; rw [cWord_len]) (xMeasureReg cWord s3))).append
        (sskr3Step hk .y s4)) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)))
          (ECDSAAdd.regValue pointX t))
      (fun _ t => st5 t)
      (fun h5 t => portParity1355 (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x) ++ clearData (garb3Ports k .y))
        (List.ofFn (fun i : Fin 512 => h5 ⟨offGX + i.val, add_lt_of_add_le3 i.isLt hbGX_5⟩) ++
         List.ofFn (fun i : Fin 256 => h5 ⟨s3 + i.val, add_lt_of_add_le3 i.isLt hbX_5⟩) ++
         List.ofFn (fun i : Fin 512 => h5 ⟨offGY + i.val, add_lt_of_add_le3 i.isLt hbGY_5⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS4 (fun h4 _ _ => sskr3Step_sim hk .y s4 read h4)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ ⟨hcl, _, _, _⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hst4_out_px : ∀ w, w ∉ pointX → st4 t w = st1 t w := fun w h => setRegVal_outside pointX _ _ w h
        have hmsb4 : msbAddrVal (selBits3MSB k) (st4 t) = msbAddrVal (selBits3MSB k) (st1 t) :=
          msbAddrVal_congr _ _ _ (fun w hw => hst4_out_px w (fun hx => hxy_disj.1 w hx
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take (List.mem_reverse.mp hw))))))
        have hr1_4 : st4 t rem1 = st1 t rem1 := hst4_out_px rem1 (hpx_disj_cd rem1 rem1_mem_cleanData793)
        have hr0_4 : st4 t rem0 = st1 t rem0 := hst4_out_px rem0 (hpx_disj_cd rem0 rem0_mem_cleanData793)
        have ha_lt : tableAddressValue (bitsW k) t < 2 ^ k := by
          have := tableAddressValue_lt_two_pow (bitsW k) t; rwa [bitsW_len] at this
        have hdm_eq : 3 * msbAddrVal (selBits3MSB k) (st4 t) + (2 * (st4 t rem1).toNat + (st4 t rem0).toNat) = tableAddressValue (bitsW k) t := by
          rw [hmsb4, hr1_4, hr0_4]; change 3 * msbAddrVal (((bitsW k).take (k - 1)).reverse) (st1 t) + _ = _
          rw [hc.2.1, hc.2.2.2.1]; exact Nat.div_add_mod _ 3
        refine ⟨(hst4_out_px qWire hpx_nqy.1).trans ((hc.2.2.2.2 qWire hdisj_dm.2.2.2.1).trans (cleanOutside_qy hcl).1),
          (hst4_out_px yWire hpx_nqy.2).trans ((hc.2.2.2.2 yWire hdisj_dm.2.2.2.2).trans (cleanOutside_qy hcl).2),
          (hst4_out_px root3 (hpx_disj_cd root3 root3_mem_cleanData793)).trans ((hc.2.2.2.2 root3 hdisj_dm.2.2.1).trans (cleanOutside_cleanData793 hcl root3 root3_mem_cleanData793)),
          fun w hw => (hst4_out_px w (hpx_disj_cd w (all787_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw))))).trans
            ((hc.2.2.2.2 w (hdisj_dm.2.1 w hw)).trans (cleanOutside_cleanData793 hcl w (all787_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw))))),
          fun w hw => (hst4_out_px w (hpx_disj_cd w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))).trans
            ((hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ hw)))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))),
          fun w hw => (hst4_out_px w (hpx_disj_cd w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw))))).trans
            ((hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_right _ hw)))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_right _ hw))))),
          fun w hw => (hst4_out_px w (hpx_disj_cd w (buf012_sub_cleanData793 (List.mem_append_right _ hw)))).trans
            ((hc.2.2.2.2 w (hdisj_dm.1 w (List.mem_append_right _ hw))).trans (cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_right _ hw)))),
          by rw [hr1_4, hr0_4, hc.2.2.2.1]; exact Nat.mod_lt _ (by decide),
          by rw [hdm_eq]; exact ha_lt⟩)
      (fun h4 h5 t _ hpr45 _ _ ⟨hcl, _, _, _⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hst4_out_px : ∀ w, w ∉ pointX → st4 t w = st1 t w := fun w h => setRegVal_outside pointX _ _ w h
        have hmsb4 : msbAddrVal (selBits3MSB k) (st4 t) = msbAddrVal (selBits3MSB k) (st1 t) :=
          msbAddrVal_congr _ _ _ (fun w hw => hst4_out_px w (fun hx => hxy_disj.1 w hx
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take (List.mem_reverse.mp hw))))))
        have hr1_4 : st4 t rem1 = st1 t rem1 := hst4_out_px rem1 (hpx_disj_cd rem1 rem1_mem_cleanData793)
        have hr0_4 : st4 t rem0 = st1 t rem0 := hst4_out_px rem0 (hpx_disj_cd rem0 rem0_mem_cleanData793)
        have hdm_eq : 3 * msbAddrVal (selBits3MSB k) (st4 t) + (2 * (st4 t rem1).toNat + (st4 t rem0).toNat) = tableAddressValue (bitsW k) t := by
          rw [hmsb4, hr1_4, hr0_4]; change 3 * msbAddrVal (((bitsW k).take (k - 1)).reverse) (st1 t) + _ = _
          rw [hc.2.1, hc.2.2.2.1]; exact Nat.div_add_mod _ 3
        refine ⟨by dsimp only [st5]; rw [hdm_eq], ?_⟩
        rw [hdm_eq]
        have hlen12 : (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x)).length = 512 + 256 := by
          simp only [clearData, List.length_append, List.length_map, garb3Ports, out3Ports, ss3FieldPorts, List.length_ofFn, buf0_len, buf1_len, buf2_len]
        rw [ofFn_hpr3 hs45 hbGX_4 h4 h5 hpr45, ofFn_hpr3 hs45 hbX_4 h4 h5 hpr45]
        refine (portParity1355_append (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x)) (clearData (garb3Ports k .y)) _ _ ?_ read (tableAddressValue (bitsW k) t)).symm
        simp only [List.length_append, List.length_ofFn, hlen12])
  -- Stage 6: divMod3InvP (restores rem1, rem0, bitsW k; preserves pointX and buf0!)
  have hS6 : CatHistSim yWire read
      ((((((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .x s1)).append
        (compileProgFixed lowQXRSub s2)).append
        (castStraight (show s3 + cWord.length = s4 by dsimp only [s4]; rw [cWord_len]) (xMeasureReg cWord s3))).append
        (sskr3Step hk .y s4)).append
        (compileProgFixed (divMod3InvP k rem1 rem0) s5)) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)))
          (ECDSAAdd.regValue pointX t))
      (fun _ t => st6 t)
      (fun h6 t => portParity1355 (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x) ++ clearData (garb3Ports k .y))
        (List.ofFn (fun i : Fin 512 => h6 ⟨offGX + i.val, add_lt_of_add_le3 i.isLt hbGX_6⟩) ++
         List.ofFn (fun i : Fin 256 => h6 ⟨s3 + i.val, add_lt_of_add_le3 i.isLt hbX_6⟩) ++
         List.ofFn (fun i : Fin 512 => h6 ⟨offGY + i.val, add_lt_of_add_le3 i.isLt hbGY_6⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS5
      (fun h5 _ _ => compileProgFixed_sim (divMod3InvP k rem1 rem0) hdm_nqy.2.1 hdm_nqy.2.2 hph.2 s5 read h5
        (fun _ => True) (fun u => (ECDSAAdd.run (divMod3InvP k rem1 rem0) List.nil ⟨false, u⟩).basis)
        (fun u m _ => by
          have hloc := run_cx_ccx_local (divMod3InvP k rem1 rem0) (rem1 :: rem0 :: bitsW k).toFinset
            (fun g hg => by
              have hf := List.mem_reverse.mp hg
              have hall_loop : ∀ ws, ∀ x ∈ divMod3LoopP rem1 rem0 ws, match x with | .CX _ _ => True | .CCX _ _ _ => True | _ => False := by
                intro ws; induction ws with
                | nil => intro x hx; simp [divMod3LoopP] at hx
                | cons b rest ih =>
                  intro x hx; simp only [divMod3LoopP, List.mem_append] at hx
                  rcases hx with h | h
                  · simp only [divMod3StepP, List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
                  · exact ih x h
              unfold divMod3FwdP at hf; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with (rfl | rfl) | h
              · trivial
              · trivial
              · exact hall_loop _ g h)
            hw_dm.2 ⟨false, u⟩ ⟨false, u⟩ m List.nil
          exact ⟨hloc.1, congrArg ECDSAAdd.State.basis (run_meas_zero_irrel _ hcnt_i.2 m List.nil ⟨false, u⟩)⟩))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ ⟨hcl, _, _, _⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hqm : qWire ∉ portMask read (out3Ports k .y) (tableAddressValue (bitsW k) t) := fun hm =>
          hcw_nq (buf0_eq_cWord ▸ (out3Ports_targets k .y ▸ tableBitsMask_subset _ _ hm))
        have hym : yWire ∉ portMask read (out3Ports k .y) (tableAddressValue (bitsW k) t) := fun hm =>
          hcw_ny (buf0_eq_cWord ▸ (out3Ports_targets k .y ▸ tableBitsMask_subset _ _ hm))
        exact ⟨by dsimp only [st5, st4, st1]; rw [tableXorState_outside _ _ _ _ hqm, setRegVal_outside pointX _ _ qWire hpx_nqy.1, hc.2.2.2.2 qWire hdisj_dm.2.2.2.1]; exact (cleanOutside_qy hcl).1,
               by dsimp only [st5, st4, st1]; rw [tableXorState_outside _ _ _ _ hym, setRegVal_outside pointX _ _ yWire hpx_nqy.2, hc.2.2.2.2 yWire hdisj_dm.2.2.2.2]; exact (cleanOutside_qy hcl).2,
               trivial⟩)
      (fun h5 h6 t _ hpr56 _ _ ⟨hcl, _, _, _⟩ => by
        have hc := divMod3FwdP_correct k hk1 rem1 rem0 rem1_ne_rem0 hrm.1 hrm.2 ⟨false, t⟩ List.nil
          (cleanOutside_cleanData793 hcl rem1 rem1_mem_cleanData793)
          (cleanOutside_cleanData793 hcl rem0 rem0_mem_cleanData793)
        have hdm_out_b0 : ∀ w ∈ rem1 :: rem0 :: bitsW k, w ∉ portMask read (out3Ports k .y) (tableAddressValue (bitsW k) t) := fun w hw hm =>
          hdisj_dm.1 w (List.mem_append_left _ (List.mem_append_left _ (out3Ports_targets k .y ▸ tableBitsMask_subset _ _ hm))) hw
        have hres := divMod3InvP_restore hk t (st5 t) List.nil (fun w hw => by
          dsimp only [st5, st4]
          rw [tableXorState_outside _ _ _ _ (hdm_out_b0 w hw), setRegVal_outside pointX _ _ w (fun hx => hxy_disj.1 w hx hw)])
        refine ⟨?_, by simp only [Bool.xor_false]; rw [ofFn_hpr3 hs56 hbGX_5 h5 h6 hpr56, ofFn_hpr3 hs56 hbX_5 h5 h6 hpr56, ofFn_hpr3 hs56 hbGY_5 h5 h6 hpr56]⟩
        funext w
        by_cases hwdm : w ∈ rem1 :: rem0 :: bitsW k
        · dsimp only; rw [hres.2.1 w hwdm]
          dsimp only [st6, stX]
          rw [tableXorState_outside _ _ _ _ (hdm_out_b0 w hwdm), setRegVal_outside pointX _ _ w (fun hx => hxy_disj.1 w hx hwdm)]
        · dsimp only; rw [hres.2.2 w hwdm]
          dsimp only [st5, st6, tableXorState]
          by_cases hwpx : w ∈ pointX
          · dsimp only [st4, stX]; rw [setRegVal_mem_indep pointX _ _ t w hwpx]
          · dsimp only [st4, stX, st1]; rw [setRegVal_outside pointX _ _ w hwpx, setRegVal_outside pointX _ _ w hwpx, hc.2.2.2.2 w hwdm])
  -- Stage 7: lowQYRSub
  have hst6_out_c : ∀ (t : BasisState) (w : Wire), w ∉ cWord → st6 t w = stX t w := fun t w hnc =>
    tableXorState_outside _ _ _ _ (fun hm => hnc (buf0_eq_cWord ▸ (out3Ports_targets k .y ▸ tableBitsMask_subset _ _ hm)))
  have hst6_val (t : BasisState) (hcl : CleanOutside1355 t) :
      ECDSAAdd.regValue cWord (st6 t) =
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) :=
    out3Ports_regValue .y read (tableAddressValue (bitsW k) t) (stX t)
      (fun w hw => by
        dsimp only [stX]
        rw [setRegVal_outside pointX _ t w (hpx_disj_cd w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))]
        exact cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))
  have hS7 : CatHistSim yWire read
      (((((((compileProgFixed (divMod3FwdP k rem1 rem0) s).append (sskr3Step hk .x s1)).append
        (compileProgFixed lowQXRSub s2)).append
        (castStraight (show s3 + cWord.length = s4 by dsimp only [s4]; rw [cWord_len]) (xMeasureReg cWord s3))).append
        (sskr3Step hk .y s4)).append
        (compileProgFixed (divMod3InvP k rem1 rem0) s5)).append
        (compileProgFixed lowQYRSub s6)) h
      (fun _ => True)
      (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) < ECDSAAdd.p ∧
        boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) < ECDSAAdd.p ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)))
          (ECDSAAdd.regValue pointX t) ∧
        GoodWindowedRSub rsubFK rsubFW
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)))
          (ECDSAAdd.regValue pointY t))
      (fun _ t => st7 t)
      (fun h7 t => portParity1355 (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x) ++ clearData (garb3Ports k .y))
        (List.ofFn (fun i : Fin 512 => h7 ⟨offGX + i.val, add_lt_of_add_le3 i.isLt hbGX_7⟩) ++
         List.ofFn (fun i : Fin 256 => h7 ⟨s3 + i.val, add_lt_of_add_le3 i.isLt hbX_7⟩) ++
         List.ofFn (fun i : Fin 512 => h7 ⟨offGY + i.val, add_lt_of_add_le3 i.isLt hbGY_7⟩))
        read (tableAddressValue (bitsW k) t)) :=
    CatHistSim.seq hS6 (fun h6 _ _ => lowQYRSub_sim s6 read h6)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ ⟨hcl, hx_lt, _, hAX_lt, _, hgdX, _⟩ => ⟨hcl, hx_lt, hAX_lt, hgdX⟩)
      (fun _ _ t _ _ _ ⟨hcl, _, hy_lt, _, hAY_lt, _, hgdY⟩ => by
        have hpy_eq : ECDSAAdd.regValue pointY (st6 t) = ECDSAAdd.regValue pointY t :=
          ECDSAAdd.Arithmetic.regValue_congr pointY _ t (fun w hw =>
            (hst6_out_c t w (hxy_disj.2.2.2 w hw)).trans (setRegVal_outside pointX _ t w (hpx_disj_py w hw)))
        refine ⟨(hst6_out_c t qWire hcw_nq).trans ((setRegVal_outside pointX _ t qWire hpx_nqy.1).trans (cleanOutside_qy hcl).1),
          (hst6_out_c t yWire hcw_ny).trans ((setRegVal_outside pointX _ t yWire hpx_nqy.2).trans (cleanOutside_qy hcl).2),
          by rw [hst6_val t hcl]; exact hAY_lt, by rw [hpy_eq]; exact hy_lt,
          fun w hcd hncw => (hst6_out_c t w hncw).trans ((setRegVal_outside pointX _ t w (hpx_disj_cd w hcd)).trans (cleanOutside_cleanData793 hcl w hcd)),
          by rw [hst6_val t hcl, hpy_eq]; exact hgdY⟩)
      (fun h6 h7 t _ hpr67 _ _ ⟨hcl, _, _, _, _, _, _⟩ => by
        have hpy_eq : ECDSAAdd.regValue pointY (st6 t) = ECDSAAdd.regValue pointY t :=
          ECDSAAdd.Arithmetic.regValue_congr pointY _ t (fun w hw =>
            (hst6_out_c t w (hxy_disj.2.2.2 w hw)).trans (setRegVal_outside pointX _ t w (hpx_disj_py w hw)))
        refine ⟨by dsimp only [st7]; rw [hst6_val t hcl, hpy_eq], ?_⟩
        simp only [Bool.xor_false]
        rw [ofFn_hpr3 hs67 hbGX_6 h6 h7 hpr67, ofFn_hpr3 hs67 hbX_6 h6 h7 hpr67, ofFn_hpr3 hs67 hbGY_6 h6 h7 hpr67])
  -- Stage 8: xMeasureReg cWord (clears Y word and finishes!)
  unfold loadPairXYClear256
  refine (CatHistSim.castEnd _ (CatHistSim.seq hS7
    (fun h7 _ _ => CatHistSim.castEnd _ (xMeasureReg_sim yWire cWord hcw_ny hcw_nd s7 read h7))
    (Hout := fun _ => True)
    (Vout := fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
      boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) < ECDSAAdd.p ∧
      boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) < ECDSAAdd.p ∧
      GoodWindowedRSub rsubFK rsubFW
        (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)))
        (ECDSAAdd.regValue pointX t) ∧
      GoodWindowedRSub rsubFK rsubFW
        (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)))
        (ECDSAAdd.regValue pointY t))
    (Fout := fun _ t =>
      let a := tableAddressValue (bitsW k) t
      let AX := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, .x, i⟩))
      let AY := boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k a, .y, i⟩))
      setRegVal pointY ((AY + ECDSAAdd.p - ECDSAAdd.regValue pointY t) % ECDSAAdd.p)
        (setRegVal pointX ((AX + ECDSAAdd.p - ECDSAAdd.regValue pointX t) % ECDSAAdd.p) t))
    (Pout := fun h8 t =>
      portParity1355 (clearPortsPairXY k)
        (List.ofFn (fun i : Fin 512 => h8 ⟨offGX + i.val, add_lt_of_add_le3 i.isLt (hbGX_7.trans hs78)⟩) ++
         List.ofFn (fun i : Fin 256 => h8 ⟨s3 + i.val, add_lt_of_add_le3 i.isLt (hbX_7.trans hs78)⟩) ++
         List.ofFn (fun i : Fin 512 => h8 ⟨offGY + i.val, add_lt_of_add_le3 i.isLt (hbGY_7.trans hs78)⟩) ++
         List.ofFn (fun i : Fin 256 => h8 ⟨s7 + i.val, add_lt_of_add_le3 i.isLt le_rfl⟩))
        read (tableAddressValue (bitsW k) t))
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h7 h8 t _ hpr78 _ _ ⟨hcl, _, _, _, _, _, _⟩ => by
      refine ⟨?_, ?_⟩
      · funext w; dsimp only
        by_cases hwc : w ∈ cWord
        · rw [clearRegister_clean cWord _ w hwc, setRegVal_outside pointY _ _ w (fun hy => hxy_disj.2.2.2 w hy hwc),
            setRegVal_outside pointX _ t w (fun hx => hxy_disj.2.2.1 w hx hwc)]
          exact (cleanOutside_cleanData793 hcl w (List.mem_of_mem_take hwc)).symm
        · rw [MeasuredClear.clearRegister_frame cWord _ w hwc]
          by_cases hwpy : w ∈ pointY
          · exact setRegVal_mem_indep pointY _ _ _ w hwpy
          · dsimp only [st7]; rw [setRegVal_outside pointY _ _ w hwpy, setRegVal_outside pointY _ _ w hwpy, hst6_out_c t w hwc]
      · have hstay : ∀ q ∈ clearData (out3Ports k .y), st7 t q.target = decide (read (q.ref (tableAddressValue (bitsW k) t)) = q.value) := by
          intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          have hmem : p.target ∈ cWord := buf0_eq_cWord ▸ (out3Ports_targets k .y ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
          dsimp only [st7]; rw [setRegVal_outside pointY _ _ p.target (fun hy => hxy_disj.2.2.2 p.target hy hmem)]
          exact out3Ports_port_eq .y read (tableAddressValue (bitsW k) t) (stX t)
            (fun w hw => by
              dsimp only [stX]
              rw [setRegVal_outside pointX _ t w (hpx_disj_cd w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))]
              exact cleanOutside_cleanData793 hcl w (buf012_sub_cleanData793 (List.mem_append_left _ (List.mem_append_left _ hw))))
            _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hpar := xMeasureParity_eq_portParity (clearData (out3Ports k .y))
          (List.ofFn (fun i : Fin 256 => h8 ⟨s7 + i.val, add_lt_of_add_le3 i.isLt le_rfl⟩))
          read (tableAddressValue (bitsW k) t) (st7 t) hstay
        have htg : (clearData (out3Ports k .y)).map MeasuredClear.ClearPort.target = cWord := by
          rw [clearData_targets, out3Ports_targets, buf0_eq_cWord]
        rw [htg] at hpar
        have hof : List.ofFn (fun i : Fin cWord.length =>
            (fun j => h8 (Fin.cast (show s7 + cWord.length = s7 + 256 by rw [cWord_len]) j)) ⟨s7 + i.val, by omega⟩) =
            List.ofFn (fun i : Fin 256 => h8 ⟨s7 + i.val, add_lt_of_add_le3 i.isLt le_rfl⟩) := by
          apply List.ext_getElem
          · simp only [List.length_ofFn, cWord_len]
          · intro i _ _; simp only [List.getElem_ofFn]; rfl
        have hlen123 : (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x) ++ clearData (garb3Ports k .y)).length = 512 + 256 + 512 := by
          simp only [clearData, List.length_append, List.length_map, garb3Ports, out3Ports, ss3FieldPorts, List.length_ofFn, buf0_len, buf1_len, buf2_len]
        rw [ofFn_hpr3 hs78 hbGX_7 h7 h8 hpr78, ofFn_hpr3 hs78 hbX_7 h7 h8 hpr78, ofFn_hpr3 hs78 hbGY_7 h7 h8 hpr78,
          hof, hpar, clearPortsPairXY]
        refine (portParity1355_append (clearData (garb3Ports k .x) ++ clearData (out3Ports k .x) ++ clearData (garb3Ports k .y))
          (clearData (out3Ports k .y)) _ _ ?_ read (tableAddressValue (bitsW k) t)).symm
        simp only [List.length_append, List.length_ofFn, hlen123]))).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)


attribute [local irreducible] loadPairXYClear256 loadTripleXOpt256 loadPairXYLen loadTripleXOptLen

/-! ## Section 4. Combined `allClearPortsV3`, `fixupBackendV3` (`3,840 ≤ 8,192`) -/

def allClearPortsV3 (k : Nat) : List (MeasuredClear.ClearPort (2 ^ k)) :=
  clearPortsPairXY k ++ clearPortsTripleXOpt k ++ clearPortsPairXY k

theorem allClearPortsV3_len {k : Nat} (hk : k = 16 ∨ k = 17) :
    (allClearPortsV3 k).length = 3840 := by
  simp only [allClearPortsV3, List.length_append, clearPortsPairXY_len hk, clearPortsTripleXOpt_len hk]

theorem allClearPortsV3_len_le {k : Nat} (hk : k = 16 ∨ k = 17) :
    (allClearPortsV3 k).length ≤ 8192 := by
  rw [allClearPortsV3_len hk]; decide

attribute [local irreducible] allClearPortsV3

def fixupBackendV3 (k : Nat) (hk : k = 16 ∨ k = 17) : FixupSpec1355 k (allClearPortsV3 k) :=
  match k, hk with
  | 16, _ => fixupSpec16 (allClearPortsV3 16) (allClearPortsV3_len_le (Or.inl rfl))
  | 17, _ => fixupSpec17 (allClearPortsV3 17) (allClearPortsV3_len_le (Or.inr rfl))

/-! ## Section 3. Complete 15-Stage Body Circuit `bodyDet1355` + `bodyCore1355` (`k ∈ {16, 17}`, `Q = 1,342`, `512` Coins) -/

def ybTmp : List Wire := cleanPool810.take 256
def ybCarry : List Wire := (cleanPool810.drop 256).take 256
def ybCl0 : Wire := cleanPool810[512]'(by rw [cleanPool810_len]; decide)
def ybCl1 : Wire := cleanPool810[513]'(by rw [cleanPool810_len]; decide)
def ybCout : Wire := cleanPool810[514]'(by rw [cleanPool810_len]; decide)
def ybCin : Wire := cleanPool810[515]'(by rw [cleanPool810_len]; decide)
def ybZpad : Wire := cleanPool810[516]'(by rw [cleanPool810_len]; decide)

theorem ybTmp_len : ybTmp.length = 256 := by simp [ybTmp, cleanPool810_len]
theorem ybCarry_len : ybCarry.length = 256 := by simp [ybCarry, cleanPool810_len]
theorem ybCl0_ne_ybCl1 : ybCl0 ≠ ybCl1 := getElem_ne_of_nodup cleanPool810_nodup _ _ (by decide)

theorem yb_nodup :
    (qWire :: yWire :: ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (pointX ++ ybTmp ++ pointY ++ ybCarry)).Nodup := by
  have hnd := cleanPool810_nodup
  have hcl517 : (ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry)).Nodup := by
    have hcat : ybTmp ++ ybCarry = cleanPool810.take 512 := by
      unfold ybTmp ybCarry; rw [← List.take_add]
    rw [hcat]
    have h512 : (cleanPool810.take 512).Nodup := hnd.sublist (List.take_sublist 512 _)
    have h5 : ([ybCl0, ybCl1, ybCout, ybCin, ybZpad]).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true,
        ybCl0, ybCl1, ybCout, ybCin, ybZpad]
      refine ⟨⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide),
               getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              ⟨getElem_ne_of_nodup hnd _ _ (by decide), getElem_ne_of_nodup hnd _ _ (by decide)⟩,
              getElem_ne_of_nodup hnd _ _ (by decide)⟩
    have hdisj : ∀ w ∈ [ybCl0, ybCl1, ybCout, ybCin, ybZpad], w ∉ cleanPool810.take 512 := fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, ybCl0, ybCl1, ybCout, ybCin, ybZpad] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        exact by simpa using slice_elem_not_mem hnd (a := 0) (b := 512) _ (by decide)
    have hcomb := List.nodup_append.mpr ⟨h5, h512, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
    exact hcomb
  have hcnt_cl := List.nodup_iff_count.mp hcl517
  have hcnt_xy := List.nodup_iff_count.mp xyPool_nodup
  have hqy := qy_not_mem_xyPool
  have hsub_cl : ∀ w ∈ ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry), w ∈ cleanPool810 := fun w hw => by
    simp only [List.mem_cons, List.mem_append, ybCl0, ybCl1, ybCout, ybCin, ybZpad] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | h | h
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.getElem_mem _
    · exact List.mem_of_mem_take h
    · exact slice_mem cleanPool810 256 256 h
  apply List.nodup_iff_count.mpr; intro w
  by_cases hq : w = qWire
  · subst hq
    have h1 := List.count_eq_zero.mpr hqy.1
    have h2 : qWire ∉ ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry) := fun hm => hqy.1 (List.mem_append_right _ (hsub_cl qWire hm))
    have h3 := List.count_eq_zero.mpr h2
    simp only [List.count_cons, List.count_append, pointX, pointY, beq_self_eq_true, ↓reduceIte,
      show (yWire == qWire) = false by decide, show (qWire == yWire) = false by decide, Bool.false_eq_true] at h1 h3 ⊢; omega
  · by_cases hy : w = yWire
    · subst hy
      have h1 := List.count_eq_zero.mpr hqy.2
      have h2 : yWire ∉ ybCl0 :: ybCl1 :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ ybCarry) := fun hm => hqy.2 (List.mem_append_right _ (hsub_cl yWire hm))
      have h3 := List.count_eq_zero.mpr h2
      simp only [List.count_cons, List.count_append, pointX, pointY, beq_self_eq_true, ↓reduceIte,
        show (qWire == yWire) = false by decide, show (yWire == qWire) = false by decide, Bool.false_eq_true] at h1 h3 ⊢; omega
    · by_cases hxy : w ∈ pointX ++ pointY
      · have hnot_cl : w ∉ cleanPool810 := fun hc => by
          have := hcnt_xy w; have a := List.count_pos_iff.mpr hxy; have b := List.count_pos_iff.mpr hc
          simp only [List.count_append, pointX, pointY] at this a; omega
        have h3 := List.count_eq_zero.mpr (fun hm => hnot_cl (hsub_cl w hm))
        have h4 := hcnt_xy w
        simp only [List.count_cons, List.count_append, pointX, pointY, beq_iff_eq, if_neg (Ne.symm hq), if_neg (Ne.symm hy)] at h3 h4 ⊢; omega
      · have hz := List.count_eq_zero.mpr hxy
        have h4 := hcnt_cl w
        simp only [List.count_cons, List.count_append, pointX, pointY, beq_iff_eq, if_neg (Ne.symm hq), if_neg (Ne.symm hy)] at hz h4 ⊢; omega

/-- Tuned Y-blinding parameters `(fky = 27, fwy = 59)` and `SQCSTRK` guard `g = 27`. -/
def ybFK : Nat := 27
def ybFW : Nat := 59
def sqcG : Nat := 26

theorem yxPool_nodup : (pointY ++ pointX ++ cleanPool810).Nodup := by
  have hcnt := List.nodup_iff_count.mp xyPool_nodup
  apply List.nodup_iff_count.mpr; intro w; have := hcnt w
  simp only [List.count_append, pointX, pointY] at this ⊢; omega

/-- `SQC_STRK` optimized squaring core: computes `pointX ← (pointX - pointY^2) mod p` (`33,656` Tof, `33,656` Meas). -/
def sqcStrkPhys : ECDSAAdd.Program :=
  sqcStrkCoreSubOpt sqcG pointY pointX cleanPool810

theorem sqcStrkPhys_counts :
    ECDSAAdd.toffoliCount sqcStrkPhys = 32937 ∧ ECDSAAdd.measurementCount sqcStrkPhys = 32937 := by
  have h := sqcStrkCoreSubOpt_counts sqcG (by decide) (by decide) pointY pointX cleanPool810
    pointY_len pointX_len (by rw [cleanPool810_len]) yxPool_nodup
  simpa [sqcStrkPhys, sqcG] using h

theorem sqcStrkPhys_props :
    ECDSAAdd.wires sqcStrkPhys ⊆ (pointX ++ pointY ++ cleanPool810).toFinset ∧
    GatePhysical sqcStrkPhys ∧
    ECDSAAdd.Challenge.gateSlots sqcStrkPhys ≤ 2600000 := by
  have h := sqcStrkCoreSubOpt_props sqcG (by decide) (by decide) pointY pointX cleanPool810
    pointY_len pointX_len (by rw [cleanPool810_len]) yxPool_nodup
  refine ⟨fun w hw => ?_, h.2.1, h.2.2⟩
  have hm := h.1 hw
  simp only [List.mem_toFinset, List.mem_append] at hm ⊢
  tauto

theorem sqcStrkPhys_correct (X Y : ECDSAAdd.Fp) (s : ECDSAAdd.State) (ms : List Bool)
    (hx : ECDSAAdd.regValue pointX s.basis = X.val)
    (hy : ECDSAAdd.regValue pointY s.basis = Y.val)
    (hcl : ∀ w ∈ cleanPool810, s.basis w = false)
    (hgood : GoodSqcStrkOpt sqcG Y.val X) :
    (ECDSAAdd.run sqcStrkPhys ms s).phase = s.phase ∧
    ECDSAAdd.regValue pointX (ECDSAAdd.run sqcStrkPhys ms s).basis = (X - Y * Y).val ∧
    ∀ q, q ∉ pointX → (ECDSAAdd.run sqcStrkPhys ms s).basis q = s.basis q := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hres := sqcStrkCoreSubOpt_correct sqcG (by decide) (by decide) pointY pointX cleanPool810
    pointY_len pointX_len (by rw [cleanPool810_len]) yxPool_nodup s ms hcl
    (hx ▸ ZMod.val_lt X) (by rw [hy, hx, ZMod.natCast_zmod_val]; exact hgood)
  refine ⟨hres.1, ?_, hres.2.1⟩
  have h2 := hres.2.2
  rw [hx, hy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h2
  exact h2

attribute [local irreducible] sqcStrkPhys

/-- Deterministic endpoint increment of the 15-stage body after the 512-bit coin sample. -/
def bodyDetRawLen (k : Nat) (hk : k = 16 ∨ k = 17) : Nat :=
  compileProgLen (lowQCondNegY (signW k)) +
  loadPairXYLen k +
  yBlindDivPreV4Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad +
  compileProgLen (pmDivPhys k) +
  winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad +
  winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad +
  compileProgLen sqcStrkPhys +
  winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad +
  loadTripleXOptLen k +
  winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad +
  compileProgLen (pmMulPhys k) +
  yBlindMulPostV3Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad +
  loadPairXYLen k +
  (fixupBackendV3 k hk).fin +
  compileProgLen (lowQCondNegY (signW k))

def bodyDetLen (k : Nat) (hk : k = 16 ∨ k = 17) : Nat :=
  bodyDetRawLen k hk + (if k = 16 then 1 else 0)

def bodyCoreLen (k : Nat) (hk : k = 16 ∨ k = 17) : Nat :=
  513 + bodyDetLen k hk

/-- The 15-stage body circuit parameterized by the 2 already-sampled 256-bit coin vectors `(k1, k2)`. -/
def bodyDet1355 (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) : Straight (2 ^ k) s0 (s0 + bodyDetRawLen k hk) :=
  let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
  let p1 : Straight (2 ^ k) s0 s1 := compileProgFixed (lowQCondNegY (signW k)) s0
  let s2 := s1 + loadPairXYLen k
  let p2 : Straight (2 ^ k) s1 s2 := loadPairXYClear256 hk s1
  let s3 := s2 + yBlindDivPreV4Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p3 : Straight (2 ^ k) s2 s3 :=
    yBlindDivPreV4 qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (castVec (by omega) k1)
  let s4 := s3 + compileProgLen (pmDivPhys k)
  let p4 : Straight (2 ^ k) s3 s4 := compileProgFixed (pmDivPhys k) s3
  let s5 := s4 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p5 : Straight (2 ^ k) s4 s5 :=
    yBlindWinRSub qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k1)
  let s6 := s5 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
  let p6 : Straight (2 ^ k) s5 s6 :=
    yBlindWinRSub qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k1)
  let s7 := s6 + compileProgLen sqcStrkPhys
  let p7 : Straight (2 ^ k) s6 s7 := compileProgFixed sqcStrkPhys s6
  let s8 := s7 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
  let p8 : Straight (2 ^ k) s7 s8 :=
    yBlindWinRSub qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k1)
  let s9 := s8 + loadTripleXOptLen k
  let p9 : Straight (2 ^ k) s8 s9 := loadTripleXOpt256 hk s8
  let s10 := s9 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p10 : Straight (2 ^ k) s9 s10 :=
    yBlindWinRSub qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad ybTmp_len (castVec (by omega) k2)
  let s11 := s10 + compileProgLen (pmMulPhys k)
  let p11 : Straight (2 ^ k) s10 s11 := compileProgFixed (pmMulPhys k) s10
  let s12 := s11 + yBlindMulPostV3Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let p12 : Straight (2 ^ k) s11 s12 :=
    yBlindMulPostV3 qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (castVec (by omega) k2)
  let s13 := s12 + loadPairXYLen k
  let p13 : Straight (2 ^ k) s12 s13 := loadPairXYClear256 hk s12
  let refs : List (Fin s13) :=
    loadPairXYRefs k s1 s13 (by omega) ++
    loadTripleXOptRefs k s8 s13 (by omega) ++
    loadPairXYRefs k s12 s13 (by omega)
  let s14 := s13 + (fixupBackendV3 k hk).fin
  let p14 : Straight (2 ^ k) s13 s14 :=
    castStraight ((fixupBackendV3 k hk).finish_eq s13 refs) ((fixupBackendV3 k hk).prog s13 refs).prog
  let s15 := s14 + compileProgLen (lowQCondNegY (signW k))
  let p15 : Straight (2 ^ k) s14 s15 :=
    ((Straight.gate (.literal (.X (signW k))) .done).append (compileProgFixed (lowQCondNegY (signW k)) s14)).append
      (.gate (.literal (.X (signW k))) .done)
  castStraight (by unfold bodyDetRawLen; omega)
    ((((((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append
      p8).append p9).append p10).append p11).append p12).append p13).append p14).append p15)

/-- Full coin-randomized raw body circuit on `List.range 1321` (`sampleUniformBits 513` followed by `bodyDet1355`). -/
def bodyCore1355 (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    Straight (2 ^ k) start (start + (513 + bodyDetRawLen k hk)) :=
  let s0 := start + 513
  let pCoins : Straight (2 ^ k) start s0 := sampleUniformBits ybCl0 513 start
  let k1 : ClVec 256 s0 := slotVec 256 (start + 1) 0 1 s0 (fun i => by omega)
  let k2 : ClVec 256 s0 := slotVec 256 (start + 257) 0 1 s0 (fun i => by omega)
  castStraight (by omega)
    (pCoins.append (bodyDet1355 k hk s0 k1 k2))

theorem bodyDet1355_tCount_bound (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) (read : ConstantBit (2 ^ k) → Bool) (h : Fin s0 → Bool) :
    ((bodyDet1355 k hk s0 k1 k2).instantiate read h).tCount ≤
      if k = 16 then 5012952 else 5459544 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s0 e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  have hsign_w : (pointX ++ pointY ++ cleanPool810) ⊆ support1342 :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨pointX_sub_1342, pointY_sub_1342⟩, cleanPool810_sub_1342⟩
  have hqS : qWire ∈ support1342 := List.mem_range.mpr (by decide)
  have hyS : yWire ∈ support1342 := List.mem_range.mpr (by decide)
  have hcl0S : ybCl0 ∈ support1342 := cleanPool810_sub_1342 (List.getElem_mem _)
  have hcl1S : ybCl1 ∈ support1342 := cleanPool810_sub_1342 (List.getElem_mem _)
  have hyb_sub : (ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointY ++ ybCarry)) ⊆ support1342 := by
    intro w hw; simp only [List.mem_cons, List.mem_append, ybCout, ybCin, ybZpad] at hw
    rcases hw with rfl | rfl | rfl | (h | h) | h
    · exact cleanPool810_sub_1342 (List.getElem_mem _)
    · exact cleanPool810_sub_1342 (List.getElem_mem _)
    · exact cleanPool810_sub_1342 (List.getElem_mem _)
    · exact cleanPool810_sub_1342 (List.mem_of_mem_take h)
    · exact pointY_sub_1342 h
    · exact cleanPool810_sub_1342 (slice_mem cleanPool810 256 256 h)
  unfold bodyDet1355; rw [hcast]
  let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
  let s2 := s1 + loadPairXYLen k
  let s3 := s2 + yBlindDivPreV4Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s4 := s3 + compileProgLen (pmDivPhys k)
  let s5 := s4 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s6 := s5 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
  let s7 := s6 + compileProgLen sqcStrkPhys
  let s8 := s7 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
  let s9 := s8 + loadTripleXOptLen k
  let s10 := s9 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s11 := s10 + compileProgLen (pmMulPhys k)
  let s12 := s11 + yBlindMulPostV3Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s13 := s12 + loadPairXYLen k
  let refs : List (Fin s13) :=
    loadPairXYRefs k s1 s13 (by omega) ++
    loadTripleXOptRefs k s8 s13 (by omega) ++
    loadPairXYRefs k s12 s13 (by omega)
  have h1 : ((compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s0).instantiate read h).tCount ≤ 4 * (negFW - 5) :=
    (compileProgFixed_tCount _ _ read h).trans (by rw [(lowQCondNegY_counts (signW k)).1])
  have h2 := straight_append_tCount_le _ _ read h _ _ h1 (fun h' => (loadPairXYClear256_props hk s1).2.2.1 read h')
  have h3 := straight_append_tCount_le _ _ read h _ _ h2 (fun h' =>
    (yBlindDivPreV4_props (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry support1342 ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
      hqS hyS hcl0S hcl1S pointX_sub_1342 hyb_sub (castVec (by omega) k1)).2.2.1 read h')
  have h4 := straight_append_tCount_le _ _ read h _ (4 * (if k = 16 then 537090 else 538168)) h3 (fun h' =>
    (compileProgFixed_tCount (pmDivPhys k) s3 read h').trans (by rw [(pmDivMulPhys_counts k).1]))
  have h5 := straight_append_tCount_le _ _ read h _ (4 * (256 + (rsubFW - 1) + rsubFK)) h4 (fun h' =>
    yBlindWinRSub_tCount (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (by omega) k1) read h')
  have h6 := straight_append_tCount_le _ _ read h _ (4 * (256 + (rsubFW - 1) + rsubFK)) h5 (fun h' =>
    yBlindWinRSub_tCount (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len (castVec (by omega) k1) read h')
  have h7 := straight_append_tCount_le _ _ read h _ (4 * 32937) h6 (fun h' =>
    (compileProgFixed_tCount sqcStrkPhys s6 read h').trans (by rw [sqcStrkPhys_counts.1]))
  have h8 := straight_append_tCount_le _ _ read h _ (4 * (256 + (rsubFW - 1) + rsubFK)) h7 (fun h' =>
    yBlindWinRSub_tCount (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len (castVec (by omega) k1) read h')
  have h9 := straight_append_tCount_le _ _ read h _ _ h8 (fun h' => (loadTripleXOpt256_props hk s8).2.2.1 read h')
  have h10 := straight_append_tCount_le _ _ read h _ (4 * (256 + (rsubFW - 1) + rsubFK)) h9 (fun h' =>
    yBlindWinRSub_tCount (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (by omega) k2) read h')
  have h11 := straight_append_tCount_le _ _ read h _ (4 * (if k = 16 then 537233 else 538311)) h10 (fun h' =>
    (compileProgFixed_tCount (pmMulPhys k) s10 read h').trans (by rw [(pmDivMulPhys_counts k).2.2.1]))
  have h12 := straight_append_tCount_le _ _ read h _ _ h11 (fun h' =>
    (yBlindMulPostV3_props (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry support1342 ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
      hqS hyS hcl0S hcl1S pointX_sub_1342 hyb_sub (castVec (by omega) k2)).2.2.1 read h')
  have h13 := straight_append_tCount_le _ _ read h _ _ h12 (fun h' => (loadPairXYClear256_props hk s12).2.2.1 read h')
  have h14 := straight_append_tCount_le _
    (castStraight ((fixupBackendV3 k hk).finish_eq s13 refs) ((fixupBackendV3 k hk).prog s13 refs).prog)
    read h _ (4 * (fixupBackendV3 k hk).tof) h13 (fun h' => by
      have hct : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1) (hh : Fin s' → Bool),
          ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by rintro _ _ _ rfl _ _; rfl
      rw [hct]; exact (fixupBackendV3 k hk).tCount read s13 refs h')
  have h15 := straight_append_tCount_le _ _ read h _ (4 * (negFW - 5)) h14 (fun h' => by
    have hx0 : ∀ (s' : Nat) (hh : Fin s' → Bool),
        ((Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).instantiate read hh).tCount ≤ 0 := fun _ _ => le_rfl
    have ha := straight_append_tCount_le _ _ read h' 0 (4 * (negFW - 5)) (hx0 _ h') (fun h'' =>
      (compileProgFixed_tCount (lowQCondNegY (signW k)) _ read h'').trans (by rw [(lowQCondNegY_counts (signW k)).1]))
    have hb := straight_append_tCount_le _ _ read h' _ 0 ha (fun h'' => hx0 _ h'')
    simpa only [zero_add, add_zero] using hb)
  refine h15.trans ?_
  have htof : (fixupBackendV3 k hk).tof = if k = 16 then 502 else 757 := by
    rcases hk with rfl | rfl <;> rfl
  rw [htof]
  rcases hk with rfl | rfl <;> (simp only [ybFK, ybFW, rsubFK, rsubFW, negFW, ss3Nodes, ss3Limit, Nat.reduceEqDiff, ↓reduceIte]; omega)

set_option maxHeartbeats 2400000 in
theorem bodyDet1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) :
    (bodyDet1355 k hk s0 k1 k2).WellFormed ∧
    removed 21 (bodyDet1355 k hk s0 k1 k2) = 0 ∧
    (bodyDet1355 k hk s0 k1 k2).gateSlots ≤ 30000000000 ∧
    ChallengeMigration.straightWires (bodyDet1355 k hk s0 k1 k2) ⊆ support1342 := by
  have hsign : 855 ≤ signW k ∧ signW k < 873 := by rcases hk with rfl | rfl <;> decide
  have hsign_mem : signW k ∈ support1342k k := by
    rw [mem_support1342k_iff]
    rcases hk with rfl | rfl
    · exact ⟨by decide, fun _ => by decide⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
  have hxy_sub : (pointX ++ pointY ++ cleanPool810) ⊆ support1342k k :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨pointX_sub_1342k k, pointY_sub_1342k k⟩, cleanPool810_sub_1342k k⟩
  have hqS : qWire ∈ support1342k k := qWire_mem_support1342k k
  have hyS : yWire ∈ support1342k k := yWire_mem_support1342k k
  have hcl0S : ybCl0 ∈ support1342k k := cleanPool810_sub_1342k k (List.getElem_mem _)
  have hcl1S : ybCl1 ∈ support1342k k := cleanPool810_sub_1342k k (List.getElem_mem _)
  have hyb_sub : (ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointY ++ ybCarry)) ⊆ support1342k k := by
    intro w hw; simp only [List.mem_cons, List.mem_append, ybCout, ybCin, ybZpad] at hw
    rcases hw with rfl | rfl | rfl | (h | h) | h
    · exact cleanPool810_sub_1342k k (List.getElem_mem _)
    · exact cleanPool810_sub_1342k k (List.getElem_mem _)
    · exact cleanPool810_sub_1342k k (List.getElem_mem _)
    · exact cleanPool810_sub_1342k k (List.mem_of_mem_take h)
    · exact pointY_sub_1342k k h
    · exact cleanPool810_sub_1342k k (slice_mem cleanPool810 256 256 h)
  have hyb_subX : (ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointX ++ ybCarry)) ⊆ support1342k k := by
    intro w hw; simp only [List.mem_cons, List.mem_append, ybCout, ybCin, ybZpad] at hw
    rcases hw with rfl | rfl | rfl | (h | h) | h
    · exact cleanPool810_sub_1342k k (List.getElem_mem _)
    · exact cleanPool810_sub_1342k k (List.getElem_mem _)
    · exact cleanPool810_sub_1342k k (List.getElem_mem _)
    · exact cleanPool810_sub_1342k k (List.mem_of_mem_take h)
    · exact pointX_sub_1342k k h
    · exact cleanPool810_sub_1342k k (slice_mem cleanPool810 256 256 h)
  have hnd_win : (qWire :: yWire :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointY ++ ybCarry)).Nodup := by
    have hcnt := List.nodup_iff_count.mp yb_nodup
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_winX : (qWire :: yWire :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointX ++ ybCarry)).Nodup := by
    have hcnt := List.nodup_iff_count.mp yb_nodup
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hny_w := lowQCondNegY_wires hsign
  have hny_nq : qWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [qWire, signW] at h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hny_ny : yWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [yWire, signW] at h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  have hny_w1342 : ECDSAAdd.wires (lowQCondNegY (signW k)) ⊆ (support1342k k).toFinset := fun w hw => by
    have h1 := hny_w hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h | h
    · exact hsign_mem
    · exact pointY_sub_1342k k h
    · exact cleanPool810_sub_1342k k h
  have hdiv_nq : qWire ∉ ECDSAAdd.wires (pmDivPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).1 hm)) with h | h
    · simp [qWire] at h
    · exact qy_not_mem_xyPool.1 h
  have hdiv_ny : yWire ∉ ECDSAAdd.wires (pmDivPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).1 hm)) with h | h
    · simp [yWire] at h
    · exact qy_not_mem_xyPool.2 h
  have hmul_nq : qWire ∉ ECDSAAdd.wires (pmMulPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).2 hm)) with h | h
    · simp [qWire] at h
    · exact qy_not_mem_xyPool.1 h
  have hmul_ny : yWire ∉ ECDSAAdd.wires (pmMulPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).2 hm)) with h | h
    · simp [yWire] at h
    · exact qy_not_mem_xyPool.2 h
  have hsq_nq : qWire ∉ ECDSAAdd.wires sqcStrkPhys := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (sqcStrkPhys_props.1 hm))
  have hsq_ny : yWire ∉ ECDSAAdd.wires sqcStrkPhys := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (sqcStrkPhys_props.1 hm))
  have hcast_wf : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ _ rfl _ h; exact h
  have hcast_rem : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_sl : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s' e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) s' e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  unfold bodyDet1355
  let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
  let s2 := s1 + loadPairXYLen k
  let s3 := s2 + yBlindDivPreV4Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s4 := s3 + compileProgLen (pmDivPhys k)
  let s5 := s4 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s6 := s5 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
  let s7 := s6 + compileProgLen sqcStrkPhys
  let s8 := s7 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
  let s9 := s8 + loadTripleXOptLen k
  let s10 := s9 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s11 := s10 + compileProgLen (pmMulPhys k)
  let s12 := s11 + yBlindMulPostV3Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
  let s13 := s12 + loadPairXYLen k
  let refs : List (Fin s13) :=
    loadPairXYRefs k s1 s13 (by omega) ++
    loadTripleXOptRefs k s8 s13 (by omega) ++
    loadPairXYRefs k s12 s13 (by omega)
  let s14 := s13 + (fixupBackendV3 k hk).fin
  have hdp3 := yBlindDivPreV4_props (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry (support1342k k) ybCout ybCin ybZpad
    (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
    hqS hyS hcl0S hcl1S (pointX_sub_1342k k) hyb_sub (castVec (show s0 ≤ s2 by omega) k1)
  have hmp12 := yBlindMulPostV3_props (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry (support1342k k) ybCout ybCin ybZpad
    (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
    hqS hyS hcl0S hcl1S (pointX_sub_1342k k) hyb_sub (castVec (show s0 ≤ s11 by omega) k2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have wf1 := compileProgFixed_wf (n := 2 ^ k) _ hny_nq hny_ny (lowQCondNegY_physical hsign) s0
    have wf2 := straight_append_wf wf1 (loadPairXYClear256_props hk s1).1
    have wf3 := straight_append_wf wf2 hdp3.1
    have wf4 := straight_append_wf wf3 (compileProgFixed_wf (n := 2 ^ k) (pmDivPhys k) hdiv_nq hdiv_ny (pmDivMulPhys_physical k).1 s3)
    have wf5 := straight_append_wf wf4
      (yBlindWinRSub_wf (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (by omega) k1) hnd_win)
    have wf6 := straight_append_wf wf5
      (yBlindWinRSub_wf (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len (castVec (by omega) k1) hnd_winX)
    have wf7 := straight_append_wf wf6 (compileProgFixed_wf (n := 2 ^ k) sqcStrkPhys hsq_nq hsq_ny sqcStrkPhys_props.2.1 s6)
    have wf8 := straight_append_wf wf7
      (yBlindWinRSub_wf (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len (castVec (by omega) k1) hnd_winX)
    have wf9 := straight_append_wf wf8 (loadTripleXOpt256_props hk s8).1
    have wf10 := straight_append_wf wf9
      (yBlindWinRSub_wf (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (by omega) k2) hnd_win)
    have wf11 := straight_append_wf wf10 (compileProgFixed_wf (n := 2 ^ k) (pmMulPhys k) hmul_nq hmul_ny (pmDivMulPhys_physical k).2 s10)
    have wf12 := straight_append_wf wf11 hmp12.1
    have wf13 := straight_append_wf wf12 (loadPairXYClear256_props hk s12).1
    have wf14 := straight_append_wf wf13 (hcast_wf ((fixupBackendV3 k hk).finish_eq s13 refs) _ ((fixupBackendV3 k hk).wellFormed s13 refs))
    have hxw (s' : Nat) : (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).WellFormed := ⟨trivial, trivial⟩
    have wf15 := straight_append_wf wf14
      (straight_append_wf (straight_append_wf (hxw s14)
        (compileProgFixed_wf (n := 2 ^ k) _ hny_nq hny_ny (lowQCondNegY_physical hsign) s14)) (hxw _))
    exact hcast_wf (by unfold bodyDetRawLen; omega) _ wf15
  · rw [hcast_rem]
    simp only [YBlindingQrom.straight_append_removed, hcast_rem,
      compileProgFixed_removed, (loadPairXYClear256_props hk _).2.1, (loadTripleXOpt256_props hk _).2.1,
      hdp3.2.1,
      yBlindWinRSub_removed, hmp12.2.1, (fixupBackendV3 k hk).removed21]
    rfl
  · rw [hcast_sl]
    simp only [straight_append_gateSlots, hcast_sl]
    have h1 := compileProgFixed_slots (n := 2 ^ k) (lowQCondNegY (signW k)) s0
    have h1s := lowQCondNegY_slots (signW k); have h1c := (lowQCondNegY_counts (signW k)).1
    have h2 := (loadPairXYClear256_props hk s1).2.2.2.1
    have h3 := hdp3.2.2.2.1
    have h4 := compileProgFixed_slots (n := 2 ^ k) (pmDivPhys k) s3
    have h4s := (pmDivMulPhys_slots k).1; have h4c := (pmDivMulPhys_counts k).1
    have h5 := yBlindWinRSub_slots (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (show s0 ≤ s4 by omega) k1)
    have h6 := yBlindWinRSub_slots (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len (castVec (show s0 ≤ s5 by omega) k1)
    have h7 := compileProgFixed_slots (n := 2 ^ k) sqcStrkPhys s6
    have h7s := sqcStrkPhys_props.2.2; have h7c := sqcStrkPhys_counts.1
    have h8 := yBlindWinRSub_slots (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len (castVec (show s0 ≤ s7 by omega) k1)
    have h9 := (loadTripleXOpt256_props hk s8).2.2.2.1
    have h10 := yBlindWinRSub_slots (n := 2 ^ k) qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
      (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len (castVec (show s0 ≤ s9 by omega) k2)
    have h11 := compileProgFixed_slots (n := 2 ^ k) (pmMulPhys k) s10
    have h11s := (pmDivMulPhys_slots k).2; have h11c := (pmDivMulPhys_counts k).2.2.1
    have h12 := hmp12.2.2.2.1
    have h13 := (loadPairXYClear256_props hk s12).2.2.2.1
    have h14 := (fixupBackendV3 k hk).slots_le s13 refs
    have h15 := compileProgFixed_slots (n := 2 ^ k) (lowQCondNegY (signW k)) s14
    have hx_sl : ∀ (s' : Nat), (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done).gateSlots = 1 := fun _ => rfl
    have hfix_le : (fixupBackendV3 k hk).slots ≤ 20000000000 := by
      rcases hk with rfl | rfl <;> (dsimp only [fixupBackendV3, fixupSpec16, fixupSpec17]; omega)
    have hm4 : mobiusLen 4 = 32 := by decide
    have hm5 : mobiusLen 5 = 80 := by decide
    have hm6 : mobiusLen 6 = 192 := by decide
    have h3' : (yBlindDivPreV4 (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (castVec (show s0 ≤ s2 by omega) k1)).gateSlots ≤ 80000000 :=
      h3.trans (by rw [hm4, hm6]; dsimp only [ybFK, ybFW]; omega)
    have h12' : (yBlindMulPostV3 (n := 2 ^ k) qWire yWire ybCl0 ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
      (castVec (show s0 ≤ s11 by omega) k2)).gateSlots ≤ 80000000 :=
      h12.trans (by rw [hm5, hm6]; dsimp only [ybFK, ybFW]; omega)
    have h5' := h5.trans (by unfold rsubFK rsubFW; decide : _ ≤ 100000)
    have h6' := h6.trans (by unfold rsubFK rsubFW; decide : _ ≤ 100000)
    have h8' := h8.trans (by unfold rsubFK rsubFW; decide : _ ≤ 100000)
    have h10' := h10.trans (by unfold rsubFK rsubFW; decide : _ ≤ 100000)
    dsimp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, refs] at h2 h3' h4 h5' h6' h7 h8' h9 h10' h11 h12' h13 h14 h15
    rw [hx_sl, hx_sl]
    unfold negFW at h1c
    rcases hk with rfl | rfl <;> (simp only [Nat.reduceEqDiff, ↓reduceIte] at h4c h11c; omega)
  · rw [hcast_w]
    simp only [straightWires_append, hcast_w]
    have h1342_sub : support1342k k ⊆ support1342 := support1342k_sub_1342 k
    have h872_xy_sub : (872 :: (pointX ++ pointY ++ cleanPool810)) ⊆ support1342 := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | h
      · exact List.mem_range.mpr (by decide)
      · exact h1342_sub (hxy_sub h)
    have hqS0 : qWire ∈ support1342 := h1342_sub hqS
    have hyS0 : yWire ∈ support1342 := h1342_sub hyS
    have hxs : ∀ (s' : Nat), ChallengeMigration.straightWires (Straight.gate (n := 2 ^ k) (start := s') (.literal (.X (signW k))) .done) ⊆ support1342 :=
      fun _ w hw => by simp [ChallengeMigration.straightWires, templateGateWires, gateWires] at hw; subst hw; exact h1342_sub hsign_mem
    have hsub_all (p1 p2 : List Wire) (h1 : p1 ⊆ support1342) (h2 : p2 ⊆ support1342) : p1 ++ p2 ⊆ support1342 :=
      List.append_subset.mpr ⟨h1, h2⟩
    refine hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _
      (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _ (hsub_all _ _
        ((compileProgFixed_wires _ (support1342k k) hny_w1342 hqS hyS _).trans h1342_sub)
        ((loadPairXYClear256_props hk _).2.2.2.2.trans h1342_sub))
        (hdp3.2.2.2.2.trans h1342_sub))
        (compileProgFixed_wires (pmDivPhys k) support1342 (fun w hw => List.mem_toFinset.mpr (h872_xy_sub (List.mem_toFinset.mp ((pmDivMulPhys_wires k).1 hw)))) hqS0 hyS0 _))
        ((yBlindWinRSub_wires qWire yWire rsubFK rsubFW ybTmp pointY ybCarry (support1342k k) ybCout ybCin ybZpad (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len _ hqS hyS hyb_sub).trans h1342_sub))
        ((yBlindWinRSub_wires qWire yWire rsubFK rsubFW ybTmp pointX ybCarry (support1342k k) ybCout ybCin ybZpad (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len _ hqS hyS hyb_subX).trans h1342_sub))
        ((compileProgFixed_wires sqcStrkPhys (support1342k k) (fun w hw => List.mem_toFinset.mpr (hxy_sub (List.mem_toFinset.mp (sqcStrkPhys_props.1 hw)))) hqS hyS _).trans h1342_sub))
        ((yBlindWinRSub_wires qWire yWire rsubFK rsubFW ybTmp pointX ybCarry (support1342k k) ybCout ybCin ybZpad (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len _ hqS hyS hyb_subX).trans h1342_sub))
        ((loadTripleXOpt256_props hk _).2.2.2.2.trans h1342_sub))
        ((yBlindWinRSub_wires qWire yWire rsubFK rsubFW ybTmp pointY ybCarry (support1342k k) ybCout ybCin ybZpad (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len _ hqS hyS hyb_sub).trans h1342_sub))
        (compileProgFixed_wires (pmMulPhys k) support1342 (fun w hw => List.mem_toFinset.mpr (h872_xy_sub (List.mem_toFinset.mp ((pmDivMulPhys_wires k).2 hw)))) hqS0 hyS0 _))
        (hmp12.2.2.2.2.trans h1342_sub))
        ((loadPairXYClear256_props hk s12).2.2.2.2.trans h1342_sub))
        (((fixupBackendV3 k hk).wires_sub s13 refs).trans h1342_sub))
      (hsub_all _ _ (hsub_all _ _ (hxs _) ((compileProgFixed_wires _ (support1342k k) hny_w1342 hqS hyS s14).trans h1342_sub)) (hxs _))

section BodyCoreStatic
attribute [local irreducible] bodyDet1355 bodyDetRawLen bodyDetLen sampleUniformBits

theorem bodyCore1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    (bodyCore1355 k hk start).WellFormed ∧
    removed 21 (bodyCore1355 k hk start) = 0 ∧
    (∀ read h, ((bodyCore1355 k hk start).instantiate read h).tCount ≤ if k = 16 then 5012952 else 5459544) ∧
    (bodyCore1355 k hk start).gateSlots ≤ 30000010000 ∧
    ChallengeMigration.straightWires (bodyCore1355 k hk start) ⊆ support1342 := by
  have hd := bodyDet1355_static k hk (start + 513)
    (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
    (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega))
  have hcast_wf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ h; exact h
  have hcast_rem : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  have hcast_t : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1) read h,
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  have hcast_w : ∀ {e1 e2} (heq : e1 = e2) (p : Straight (2 ^ k) start e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  unfold bodyCore1355
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hcast_wf (by omega) _ (straight_append_wf (sampleUniformBits_wellFormed ybCl0 513 start) hd.1)
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, sampleUniformBits_removed, hd.2.1]
  · intro read h; rw [hcast_t]
    have h1 := straight_append_tCount_le (sampleUniformBits (n := 2 ^ k) ybCl0 513 start)
      (bodyDet1355 k hk (start + 513)
        (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
        (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega)))
      read h 0 _ (le_of_eq (sampleUniformBits_tCount ybCl0 513 start read h))
      (fun h' => bodyDet1355_tCount_bound k hk (start + 513)
        (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
        (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega)) read h')
    exact h1.trans (by omega)
  · rw [hcast_sl, straight_append_gateSlots]
    have hs := sampleUniformBits_slots (n := 2 ^ k) ybCl0 513 start
    have hds := hd.2.2.1; omega
  · rw [hcast_w, straightWires_append]
    refine List.append_subset.mpr ⟨fun w hw => ?_, hd.2.2.2⟩
    have := sampleUniformBits_wires (n := 2 ^ k) ybCl0 513 start hw
    simp only [List.mem_singleton] at this; subst this
    exact cleanPool810_sub_1342 (List.getElem_mem _)

end BodyCoreStatic

/-! ## Section 4. Algebraic Point-Addition Correctness (`GoodDet1355`, `GoodCoins1355`, `p_coin ≤ 1100 / 10^9`) -/

/-- Fast binary modular exponentiation `b ^ e % m` for kernel evaluation on 256-bit primes. -/
private def modPowFast (b : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | e + 1, m =>
    let half := modPowFast b ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 0 then sq else (sq * (b % m)) % m
  termination_by e => e
  decreasing_by omega

private theorem modPowFast_eq (b m : Nat) : ∀ e : Nat, modPowFast b e m = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [modPowFast]
    | succ k =>
      unfold modPowFast
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [ih ((k + 1) / 2) hlt]
      have hdiv := Nat.div_add_mod (k + 1) 2
      split_ifs with hpar
      · have he : k + 1 = 2 * ((k + 1) / 2) := by omega
        conv_rhs => rw [he, two_mul, pow_add]
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      · have hmod1 : (k + 1) % 2 = 1 := by omega
        have he : k + 1 = 2 * ((k + 1) / 2) + 1 := by omega
        conv_rhs => rw [he, pow_succ, two_mul, pow_add]
        simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- No point on secp256k1 has `y = 0` (`x^3 + 7 = 0` has no root mod `p` since `(-7)^((p-1)/3) ≠ 1`). -/
theorem secp256k1_y_ne_zero {x y : ShorECDLP.Fp} (hns : curve.toAffine.Nonsingular x y) : y ≠ 0 := by
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  intro hy0
  have heq : y ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y).mp hns.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  rw [hy0, zero_pow (by decide : 2 ≠ 0)] at heq
  have hx3 : x ^ 3 = -7 := by linear_combination -heq
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 3 ≠ 0)] at hx3
    have hv := congrArg ZMod.val hx3; revert hv; decide
  have hflt : x ^ (ShorECDLP.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hdiv : ShorECDLP.p - 1 = 3 * ((ShorECDLP.p - 1) / 3) := by decide
  rw [hdiv, pow_mul, hx3] at hflt
  have hne : ((-7 : ShorECDLP.Fp) ^ ((ShorECDLP.p - 1) / 3)) ≠ 1 := by
    intro he
    have hval := congrArg ZMod.val he
    have hneg : (-7 : ShorECDLP.Fp) = ((ShorECDLP.p - 7 : Nat) : ShorECDLP.Fp) := by
      rw [Nat.cast_sub (by decide), ZMod.natCast_self]; ring
    rw [hneg, ← Nat.cast_pow, ZMod.val_natCast, ← modPowFast_eq] at hval
    have h1 : (1 : ShorECDLP.Fp).val = 1 := ZMod.val_one ShorECDLP.p
    rw [h1] at hval
    have hfast : modPowFast (ShorECDLP.p - 7) ((ShorECDLP.p - 1) / 3) ShorECDLP.p ≠ 1 := by decide +kernel
    exact hfast hval
  exact hne hflt

/-- Point-side and coin-side goodness predicates for the 9 `windowedModRSub rsubFK rsubFW` calls. -/
def GoodRSubTop (z : ECDSAAdd.Fp) : Prop :=
  z.val + 2 ^ (256 - rsubFK) ≤ ECDSAAdd.p

def GoodYBTop (z : ECDSAAdd.Fp) : Prop :=
  z.val + 2 ^ (256 - ybFK) ≤ ECDSAAdd.p

def GoodRSubFold (z : ECDSAAdd.Fp) : Prop :=
  z.val % 2 ^ rsubFW + cNat < 2 ^ rsubFW

def GoodYBFold (z : ECDSAAdd.Fp) : Prop :=
  z.val % 2 ^ ybFW + cNat < 2 ^ ybFW

def GoodRSubPoint (xP yP xC yC : ShorECDLP.Fp) : Prop :=
  let X1 : ECDSAAdd.Fp := ((xC - xP).val : ECDSAAdd.Fp)
  let Y1 : ECDSAAdd.Fp := ((yC - yP).val : ECDSAAdd.Fp)
  let lam : ECDSAAdd.Fp := Y1 / X1
  let X2 : ECDSAAdd.Fp := ((xC - Secp256k1.genericX xP yP xC yC).val : ECDSAAdd.Fp)
  let xR : ECDSAAdd.Fp := ((Secp256k1.genericX xP yP xC yC).val : ECDSAAdd.Fp)
  let negYR : ECDSAAdd.Fp := ((-Secp256k1.genericY xP yP xC yC).val : ECDSAAdd.Fp)
  ((GoodRSubTop (xP.val : ECDSAAdd.Fp) ∧
    GoodRSubTop (yP.val : ECDSAAdd.Fp) ∧
    GoodRSubTop X1 ∧
    GoodRSubTop (X1 + lam * lam) ∧
    GoodRSubTop lam ∧
    GoodRSubTop X2 ∧
    GoodRSubTop (lam * X2)) ∧
   (GoodRSubFold X1 ∧
    GoodRSubFold Y1 ∧
    GoodRSubFold lam ∧
    GoodRSubFold (X1 + lam * lam) ∧
    GoodRSubFold X2 ∧
    GoodRSubFold xR ∧
    GoodRSubFold negYR ∧
    GoodRSubFold (-(yP.val : ECDSAAdd.Fp)))) ∧
  (GoodYBTop Y1 ∧ GoodYBFold (lam * X2))

/-- Deterministic goodness for a single `k`-bit signed window (`k ∈ {16, 17}`) on `Q` and `coeffs`:
    requires `CleanOutside1355`, non-infinity, `GoodPoint P' C`, `GoodStack env460` on both denominators,
    and `GoodRSubPoint` for all point-dependent `windowedModRSub` guards! -/
def GoodPointEnv460 (P C : Point) : Prop :=
  P ≠ 0 ∧ C ≠ 0 ∧ P ≠ C ∧ P ≠ -C ∧ P ≠ -(C + C) ∧
  ∀ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
    P = .some hP → C = .some hC →
    Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (xC - xP).val) ∧
    Env460Walk.GoodStack Env460Walk.env460
      (oddLiftNat (xC - Secp256k1.genericX xP yP xC yC).val) ∧
    GoodRSubPoint xP yP xC yC

def GoodDet1355 (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s : BasisState) : Prop :=
  CleanOutside1355 s ∧
  ∃ P : Point, s = phaseWordState (bankW k) (wireValues (bankW k) s) (pointWrite P zeroBasisState) ∧
    let a := tableAddressValue (bitsW k) s
    let C := constantPoint Q (coeffs (rows1355 k a))
    let P' := if s (signW k) then -P else P
    GoodPointEnv460 P' C

/-- Coin goodness for fixed `(k1, k2) ∈ Fin (2^256)^2` on a `GoodDet1355` basis state `s`. -/
def GoodCoins1355 (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (k1 k2 : Nat) (s : BasisState) : Prop :=
  k1 < ECDSAAdd.p ∧ k2 < ECDSAAdd.p ∧
  ∀ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
    let a := tableAddressValue (bitsW k) s
    let P' := if s (signW k) then -(WeierstrassCurve.Affine.Point.some hP) else WeierstrassCurve.Affine.Point.some hP
    s = phaseWordState (bankW k) (wireValues (bankW k) s) (pointWrite (.some hP) zeroBasisState) →
    constantPoint Q (coeffs (rows1355 k a)) = .some hC →
    let yP' : ShorECDLP.Fp := if s (signW k) then -yP else yP
    let X1 : ECDSAAdd.Fp := ((xC - xP).val : ECDSAAdd.Fp)
    let Y1 : ECDSAAdd.Fp := ((yC - yP').val : ECDSAAdd.Fp)
    let lam : ECDSAAdd.Fp := Y1 / X1
    let X2 : ECDSAAdd.Fp := ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp)
    ((k1 : ECDSAAdd.Fp) * X1 - Y1) ≠ 0 ∧
    ((k2 : ECDSAAdd.Fp) - lam) ≠ 0 ∧
    GoodYBlindDivPreV4 ybFK ybFW pointX k1 Y1.val (setRegVal pointX X1.val s) ∧
    GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat X1.val) ((k1 : ECDSAAdd.Fp) - lam) ∧
    GoodSqcStrkOpt sqcG lam.val ((k1 : ECDSAAdd.Fp) - X1) ∧
    GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat X2.val)
      (if X2.val % 2 = 0 then -((k2 : ECDSAAdd.Fp) - lam) else ((k2 : ECDSAAdd.Fp) - lam)) ∧
    GoodYBlindMulPostV3 ybFK ybFW pointX k2 (((k2 : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val s) ∧
    (GoodRSubTop ((k1 : ECDSAAdd.Fp) - lam) ∧
     GoodRSubFold ((k1 : ECDSAAdd.Fp) - X1) ∧
     GoodRSubTop ((k1 : ECDSAAdd.Fp) - (X1 + lam * lam)) ∧
     GoodRSubFold ((k1 : ECDSAAdd.Fp) * X1 - Y1)) ∧
    GoodRSubFold ((k2 : ECDSAAdd.Fp) - lam)

/-- Helper: `readConstant coeffs Q` at `(rows1355 k a, field, i)` equals the `i`-th bit of `fieldValue (constantPoint Q (coeffs (rows1355 k a))) field`. -/
private theorem read_field_word {k : Nat} (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (a : Nat) (field : PointField) (xC yC : ShorECDLP.Fp)
    (hC : curve.toAffine.Nonsingular xC yC)
    (heq : constantPoint Q (coeffs (rows1355 k a)) = .some hC) :
    boolWordToNat (List.ofFn (fun i : Fin 256 => readConstant coeffs Q ⟨rows1355 k a, field, i⟩)) =
      match field with
      | .x => xC.val
      | .y => yC.val
      | .tripleX => (3 * xC).val
      | _ => fieldValue (.some hC) field := by
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hbw : ∀ v : Nat, v < 2 ^ 256 →
      boolWordToNat (List.ofFn (fun i : Fin 256 => v.testBit i.val)) = v := by
    intro v hv
    have haux : ∀ m : Nat, m ≤ 256 →
        boolWordToNat (List.ofFn (fun i : Fin m => v.testBit (256 - m + i.val))) = v / 2 ^ (256 - m) := by
      intro m; induction m with
      | zero => intro _; simp only [Nat.sub_zero, List.ofFn_zero, boolWordToNat, Nat.div_eq_of_lt hv]
      | succ m ih =>
        intro hm
        rw [List.ofFn_succ, boolWordToNat]
        have heq_fn : (fun i : Fin m => v.testBit (256 - (m + 1) + i.succ.val)) =
            (fun i : Fin m => v.testBit (256 - m + i.val)) := by
          funext i; congr 1; simp; omega
        rw [heq_fn, ih (by omega)]
        simp only [Fin.val_zero, add_zero]
        have hbit : (v.testBit (256 - (m + 1))).toNat = (v / 2 ^ (256 - (m + 1))) % 2 := by
          have hlt2 := Nat.mod_lt (v / 2 ^ (256 - (m + 1))) (by decide : 0 < 2)
          rw [Nat.testBit_eq_decide_div_mod_eq]
          by_cases h1 : (v / 2 ^ (256 - (m + 1))) % 2 = 1
          · rw [h1]; rfl
          · have h0 : (v / 2 ^ (256 - (m + 1))) % 2 = 0 := by omega
            rw [h0]; rfl
        have hdiv : v / 2 ^ (256 - m) = (v / 2 ^ (256 - (m + 1))) / 2 := by
          rw [show 256 - m = (256 - (m + 1)) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hbit, hdiv]; omega
    simpa only [Nat.sub_self, pow_zero, Nat.div_one, zero_add] using haux 256 (le_refl 256)
  have hfv : fieldValue (constantPoint Q (coeffs (rows1355 k a))) field < 2 ^ 256 := by
    rw [heq]; cases field <;> simp [fieldValue, pointCoordinates] <;>
      first | exact (ZMod.val_lt _).trans p_lt_two256 | (split_ifs <;> norm_num)
  have hread : List.ofFn (fun i : Fin 256 => readConstant coeffs Q ⟨rows1355 k a, field, i⟩) =
      List.ofFn (fun i : Fin 256 => (fieldValue (constantPoint Q (coeffs (rows1355 k a))) field).testBit i.val) := by
    rfl
  rw [hread, hbw _ hfv, heq]
  cases field <;> simp [fieldValue, pointCoordinates]

set_option maxHeartbeats 4000000 in
/-- Exact coin-conditioned simulation of `bodyDet1355`: on every basis state `s` satisfying
    `GoodDet1355` and `GoodCoins1355`, `bodyDet1355` executes exact signed elliptic curve addition
    `P ↦ P ± C` on `Prep yWire (ket s)` with ZERO phase error and ZERO side effects! -/
theorem bodyDet1355_catCoherent (k : Nat) (hk : k = 16 ∨ k = 17)
    (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) (h : Fin s0 → Bool) :
    let read := readConstant coeffs Q
    let ideal (t : BasisState) : BasisState :=
      match pointStateCoordinates t with
      | _ =>
        let a := tableAddressValue (bitsW k) t
        let C := constantPoint Q (coeffs (rows1355 k a))
        t -- placeholder overridden below on `GoodDet1355`
    CatHistSim yWire read (bodyDet1355 k hk s0 k1 k2) h
      (fun _ => True)
      (fun _ t => GoodDet1355 k coeffs Q t ∧
        GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k2 h) t)
      (fun _ t =>
        let a := tableAddressValue (bitsW k) t
        let C := constantPoint Q (coeffs (rows1355 k a))
        let P := match pointStateCoordinates t with
          | (true, _, _) => (0 : Point)
          | (false, x, y) =>
            if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
        let R := if t (signW k) then P - C else P + C
        phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState))
      (fun _ _ => false) := by
  intro read _
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hsign : 855 ≤ signW k ∧ signW k < 873 := by rcases hk with rfl | rfl <;> decide
  have hnd_win : (qWire :: yWire :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointY ++ ybCarry)).Nodup := by
    have hcnt := List.nodup_iff_count.mp yb_nodup
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_winX : (qWire :: yWire :: ybCout :: ybCin :: ybZpad :: (ybTmp ++ pointX ++ ybCarry)).Nodup := by
    have hcnt := List.nodup_iff_count.mp yb_nodup
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hny_w := lowQCondNegY_wires hsign
  have hny_nq : qWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [qWire, signW] at h
    · exact qy_not_mem_xyPool.1 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.1 (List.mem_append_right _ h)
  have hny_ny : yWire ∉ ECDSAAdd.wires (lowQCondNegY (signW k)) := fun hm => by
    have h1 := hny_w hm; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    rcases h1 with h | h | h
    · rcases hk with rfl | rfl <;> simp [yWire, signW] at h
    · exact qy_not_mem_xyPool.2 (List.mem_append_left _ (List.mem_append_right _ h))
    · exact qy_not_mem_xyPool.2 (List.mem_append_right _ h)
  have hdiv_nq : qWire ∉ ECDSAAdd.wires (pmDivPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).1 hm)) with h | h
    · simp [qWire] at h
    · exact qy_not_mem_xyPool.1 h
  have hdiv_ny : yWire ∉ ECDSAAdd.wires (pmDivPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).1 hm)) with h | h
    · simp [yWire] at h
    · exact qy_not_mem_xyPool.2 h
  have hmul_nq : qWire ∉ ECDSAAdd.wires (pmMulPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).2 hm)) with h | h
    · simp [qWire] at h
    · exact qy_not_mem_xyPool.1 h
  have hmul_ny : yWire ∉ ECDSAAdd.wires (pmMulPhys k) := fun hm => by
    rcases List.mem_cons.mp (List.mem_toFinset.mp ((pmDivMulPhys_wires k).2 hm)) with h | h
    · simp [yWire] at h
    · exact qy_not_mem_xyPool.2 h
  have hsq_nq : qWire ∉ ECDSAAdd.wires sqcStrkPhys := fun hm => qy_not_mem_xyPool.1 (List.mem_toFinset.mp (sqcStrkPhys_props.1 hm))
  have hsq_ny : yWire ∉ ECDSAAdd.wires sqcStrkPhys := fun hm => qy_not_mem_xyPool.2 (List.mem_toFinset.mp (sqcStrkPhys_props.1 hm))
  -- Check if any coin `k1, k2 ≥ p`: if so, `V` is vacuously `False`, so ANY valid `CatHistSim` holds!
  by_cases hcoins_lt : clVecVal k1 h < ECDSAAdd.p ∧ clVecVal k2 h < ECDSAAdd.p
  · obtain ⟨hk1_lt, hk2_lt⟩ := hcoins_lt
    -- Helper: `setRegVal pointX` and `setRegVal pointY` preserve `CleanOutside1355`, `bitsW k`, `signW k`, and commute!
    have hpx_nd : pointX.Nodup := List.nodup_range'
    have hpy_nd : pointY.Nodup := List.nodup_range'
    have hpx_out (v : Nat) (t : BasisState) (hcl : CleanOutside1355 t) : CleanOutside1355 (setRegVal pointX v t) :=
      fun w h1 h2 h3 => by rw [setRegVal_outside pointX v t w (by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; exact h1)]; exact hcl w h1 h2 h3
    have hpy_out (v : Nat) (t : BasisState) (hcl : CleanOutside1355 t) : CleanOutside1355 (setRegVal pointY v t) :=
      fun w h1 h2 h3 => by rw [setRegVal_outside pointY v t w (by rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; exact h2)]; exact hcl w h1 h2 h3
    have hpx_bits (v : Nat) (t : BasisState) : tableAddressValue (bitsW k) (setRegVal pointX v t) = tableAddressValue (bitsW k) t :=
      WEX.tableAddressValue_congr (bitsW k) _ _ (fun w hw => setRegVal_outside pointX v t w (by
        rw [bitsW, List.mem_range'_1] at hw; rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; rcases hk with rfl | rfl <;> omega))
    have hpy_bits (v : Nat) (t : BasisState) : tableAddressValue (bitsW k) (setRegVal pointY v t) = tableAddressValue (bitsW k) t :=
      WEX.tableAddressValue_congr (bitsW k) _ _ (fun w hw => setRegVal_outside pointY v t w (by
        rw [bitsW, List.mem_range'_1] at hw; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; rcases hk with rfl | rfl <;> omega))
    have hpx_sign (v : Nat) (t : BasisState) : setRegVal pointX v t (signW k) = t (signW k) :=
      setRegVal_outside pointX v t (signW k) (by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; rcases hk with rfl | rfl <;> simp [signW])
    have hpy_sign (v : Nat) (t : BasisState) : setRegVal pointY v t (signW k) = t (signW k) :=
      setRegVal_outside pointY v t (signW k) (by rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; rcases hk with rfl | rfl <;> simp [signW])
    have hpx_py_comm (vx vy : Nat) (t : BasisState) :
        setRegVal pointY vy (setRegVal pointX vx t) = setRegVal pointX vx (setRegVal pointY vy t) := by
      funext w
      by_cases hx : w ∈ pointX
      · have hy : w ∉ pointY := by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega
        rw [setRegVal_outside pointY vy _ w hy]
        exact setRegVal_mem_indep pointX vx t (setRegVal pointY vy t) w hx
      · by_cases hy : w ∈ pointY
        · rw [setRegVal_outside pointX vx _ w hx]
          exact (setRegVal_mem_indep pointY vy t (setRegVal pointX vx t) w hy).symm
        · rw [setRegVal_outside pointY vy _ w hy, setRegVal_outside pointX vx _ w hx,
              setRegVal_outside pointX vx _ w hx, setRegVal_outside pointY vy _ w hy]
    have hreg_x_setY (vy : Nat) (t : BasisState) : ECDSAAdd.regValue pointX (setRegVal pointY vy t) = ECDSAAdd.regValue pointX t :=
      ECDSAAdd.Arithmetic.regValue_congr pointX _ _ (fun w hw => setRegVal_outside pointY vy t w (by
        rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hw; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega))
    have hreg_y_setX (vx : Nat) (t : BasisState) : ECDSAAdd.regValue pointY (setRegVal pointX vx t) = ECDSAAdd.regValue pointY t :=
      ECDSAAdd.Arithmetic.regValue_congr pointY _ _ (fun w hw => setRegVal_outside pointX vx t w (by
        rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw; rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; omega))
    have hreg_x_setX (vx : Nat) (hvx : vx < ECDSAAdd.p) (t : BasisState) :
        ECDSAAdd.regValue pointX (setRegVal pointX vx t) = vx := by
      rw [setRegVal_regValue pointX hpx_nd, pointX_len, Nat.mod_eq_of_lt (hvx.trans p_lt_two256)]
    have hreg_y_setY (vy : Nat) (hvy : vy < ECDSAAdd.p) (t : BasisState) :
        ECDSAAdd.regValue pointY (setRegVal pointY vy t) = vy := by
      rw [setRegVal_regValue pointY hpy_nd, pointY_len, Nat.mod_eq_of_lt (hvy.trans p_lt_two256)]
    -- Helper: `condNegY` as `CatHistSim` updating `pointY` to `(if t (signW k) then -Y else Y).val`
    have hnegY_sim (s' : Nat) (h' : Fin s' → Bool) :
        CatHistSim yWire read (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s') h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t ∧ 0 < ECDSAAdd.regValue pointY t ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
            (t (signW k) = true → ECDSAAdd.regValue pointY t % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW))
          (fun _ t =>
            let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
            setRegVal pointY (if t (signW k) then (-Y).val else Y.val) t)
          (fun _ _ => false) := by
      refine (compileProgFixed_sim (lowQCondNegY (signW k)) hny_nq hny_ny (lowQCondNegY_physical hsign) s' read h'
        (fun t => CleanOutside1355 t ∧ 0 < ECDSAAdd.regValue pointY t ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
          (t (signW k) = true → ECDSAAdd.regValue pointY t % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW))
        (fun t => let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp); setRegVal pointY (if t (signW k) then (-Y).val else Y.val) t)
        (fun t m ⟨hcl, hy0, hylt, hyw⟩ => ?_)).weaken (fun _ _ _ => trivial)
        (fun _ t _ hv => ⟨(cleanOutside_qy hv.1).1, (cleanOutside_qy hv.1).2, hv⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
      have hYv : Y.val = ECDSAAdd.regValue pointY t := ZMod.val_natCast_of_lt hylt
      have hYnz : Y ≠ 0 := fun h0 => by have := congrArg ZMod.val h0; rw [hYv, ZMod.val_zero] at this; omega
      have hres := lowQCondNegY_correct hsign Y hYnz ⟨false, t⟩ m (fun hs => hYv.symm ▸ hyw hs) hYv.symm (cleanOutside_cleanPool810 hcl)
      refine ⟨hres.1, ?_⟩
      have hval_lt : (if t (signW k) then (-Y).val else Y.val) < 2 ^ pointY.length := by
        rw [pointY_len]; split_ifs <;> exact (ZMod.val_lt _).trans p_lt_two256
      have hset := setRegVal_regValue pointY hpy_nd (if t (signW k) then (-Y).val else Y.val) t
      rw [Nat.mod_eq_of_lt hval_lt] at hset
      have hres_y : ECDSAAdd.regValue pointY (ECDSAAdd.run (lowQCondNegY (signW k)) m ⟨false, t⟩).basis =
          if t (signW k) then (-Y).val else Y.val := by
        rw [hres.2.1]; cases hs : t (signW k) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte]
      funext q
      by_cases hq : q ∈ pointY
      · exact regValue_eq_iff_basis_eq pointY hpy_nd _ _ (hres_y.trans hset.symm) q hq
      · dsimp only; rw [hres.2.2 q hq, setRegVal_outside pointY _ t q hq]
    -- Helper: `sqcStrkPhys` as `CatHistSim` updating `pointX` to `(X - Y^2).val`
    have hsq_sim (s' : Nat) (h' : Fin s' → Bool) :
        CatHistSim yWire read (compileProgFixed (n := 2 ^ k) sqcStrkPhys s') h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
            GoodSqcStrkOpt sqcG (ECDSAAdd.regValue pointY t) (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp))
          (fun _ t =>
            setRegVal pointX (((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) - (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val) t)
          (fun _ _ => false) := by
      refine (compileProgFixed_sim sqcStrkPhys hsq_nq hsq_ny sqcStrkPhys_props.2.1 s' read h'
        (fun t => CleanOutside1355 t ∧ ECDSAAdd.regValue pointX t < ECDSAAdd.p ∧ ECDSAAdd.regValue pointY t < ECDSAAdd.p ∧
          GoodSqcStrkOpt sqcG (ECDSAAdd.regValue pointY t) (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp))
        (fun t => setRegVal pointX (((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) - (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val) t)
        (fun t m ⟨hcl, hxlt, hylt, hgsqc⟩ => ?_)).weaken (fun _ _ _ => trivial)
        (fun _ t _ hv => ⟨(cleanOutside_qy hv.1).1, (cleanOutside_qy hv.1).2, hv⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      have hres := sqcStrkPhys_correct (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
        ⟨false, t⟩ m (by rw [ZMod.val_natCast_of_lt hxlt]) (by rw [ZMod.val_natCast_of_lt hylt]) (cleanOutside_cleanPool810 hcl)
        (by rw [ZMod.val_natCast_of_lt hylt]; exact hgsqc)
      refine ⟨hres.1, ?_⟩
      have hval_lt : ((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) - (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val < 2 ^ pointX.length := by
        rw [pointX_len]; exact (ZMod.val_lt _).trans p_lt_two256
      have hset := setRegVal_regValue pointX hpx_nd
        ((ECDSAAdd.regValue pointX t : ECDSAAdd.Fp) - (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val t
      rw [Nat.mod_eq_of_lt hval_lt] at hset
      funext q
      by_cases hq : q ∈ pointX
      · exact regValue_eq_iff_basis_eq pointX hpx_nd _ _ (hres.2.1.trans hset.symm) q hq
      · dsimp only; rw [hres.2.2 q hq, setRegVal_outside pointX _ t q hq]
    -- Helper: `fixupBackendV3` as `CatHistSim` multiplying by `portParity1355`!
    have hfix_sim (s' : Nat) (rs : List (Fin s')) (hrs : rs.length = 3840) (h' : Fin s' → Bool) :
        CatHistSim yWire read (castStraight ((fixupBackendV3 k hk).finish_eq s' rs) ((fixupBackendV3 k hk).prog s' rs).prog) h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t)
          (fun _ t => t)
          (fun _ t => portParity1355 (allClearPortsV3 k) (rs.map h') read (tableAddressValue (bitsW k) t)) := by
      obtain ⟨cs, al, hsum⟩ := (fixupBackendV3 k hk).sim read (rs.map h')
        (by rw [List.length_map, allClearPortsV3_len hk, hrs]) s' rs h' rfl
      have hraw : CatHistSim yWire read ((fixupBackendV3 k hk).prog s' rs).prog h'
          (fun _ => True)
          (fun _ t => CleanOutside1355 t)
          (fun _ t => t)
          (fun _ t => portParity1355 (allClearPortsV3 k) (rs.map h') read (tableAddressValue (bitsW k) t)) := by
        refine ⟨cs, ?_, hsum⟩
        have hmem := List.forall₂_iff_get.mp al
        refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
        have hlen := straight_branch_history_len _ read h' _ (List.getElem_mem h1)
        refine ⟨hlen, fun _ => trivial, fun t hcl => ?_⟩
        have hact := hmem.2 idx h1 h2 (tableAddressValue (bitsW k) t) t rfl hcl
        rw [hact, portPhase1355_eq_parity, smul_smul]
      exact (CatHistSim.castEnd _ hraw).weaken
        (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
    -- Helper: extract point coordinates from `GoodDet1355` + `GoodCoins1355`!
    have hExtract (t : BasisState)
        (hdet : GoodDet1355 k coeffs Q t)
        (hco : GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k2 h) t) :
        ∃ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
          let a := tableAddressValue (bitsW k) t
          let yP' : ShorECDLP.Fp := if t (signW k) then -yP else yP
          let X1 : ECDSAAdd.Fp := ((xC - xP).val : ECDSAAdd.Fp)
          let Y1 : ECDSAAdd.Fp := ((yC - yP').val : ECDSAAdd.Fp)
          let lam : ECDSAAdd.Fp := Y1 / X1
          let X2 : ECDSAAdd.Fp := ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp)
          let xR : ShorECDLP.Fp := Secp256k1.genericX xP yP' xC yC
          let yR : ShorECDLP.Fp := Secp256k1.genericY xP yP' xC yC
          t = phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite (.some hP) zeroBasisState) ∧
          constantPoint Q (coeffs (rows1355 k a)) = .some hC ∧
          ECDSAAdd.regValue pointX t = xP.val ∧ ECDSAAdd.regValue pointY t = yP.val ∧
          yP ≠ 0 ∧ 0 < X1.val ∧ 0 < X2.val ∧ yR ≠ 0 ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X1.val) ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat X2.val) ∧
          ((clVecVal k1 h : ECDSAAdd.Fp) * X1 - Y1) ≠ 0 ∧
          ((clVecVal k2 h : ECDSAAdd.Fp) - lam) ≠ 0 ∧
          GoodYBlindDivPreV4 ybFK ybFW pointX (clVecVal k1 h) Y1.val (setRegVal pointX X1.val t) ∧
          GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat X1.val) ((clVecVal k1 h : ECDSAAdd.Fp) - lam) ∧
          GoodSqcStrkOpt sqcG lam.val ((clVecVal k1 h : ECDSAAdd.Fp) - X1) ∧
          GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat X2.val)
            (if X2.val % 2 = 0 then -((clVecVal k2 h : ECDSAAdd.Fp) - lam) else ((clVecVal k2 h : ECDSAAdd.Fp) - lam)) ∧
          GoodYBlindMulPostV3 ybFK ybFW pointX (clVecVal k2 h)
            (((clVecVal k2 h : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val t) ∧
          setRegVal pointY (if t (signW k) then (-yR).val else yR.val) (setRegVal pointX xR.val t) =
            phaseWordState (bankW k) (wireValues (bankW k) t)
              (pointWrite (if t (signW k) then (.some hP) - (.some hC) else (.some hP) + (.some hC)) zeroBasisState) := by
      obtain ⟨hcl, P, ht_eq, hgp⟩ := hdet
      cases P with
      | zero =>
        exfalso; have := hgp.1
        cases hs : t (signW k) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_zero] at this <;> exact this rfl
      | @some xP yP hP =>
        cases hC_eq : constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) t))) with
        | zero => exfalso; exact hgp.2.1 hC_eq
        | @some xC yC hC =>
          refine ⟨xP, yP, xC, yC, hP, hC, ?_⟩
          dsimp only
          have hP'_ns : curve.toAffine.Nonsingular xP (if t (signW k) then -yP else yP) := by
            cases t (signW k)
            · exact hP
            · simpa [WeierstrassCurve.Affine.negY, curve] using (curve.toAffine.nonsingular_neg _ _).mpr hP
          have hP'_eq : (if t (signW k) then -(WeierstrassCurve.Affine.Point.some hP : Point) else WeierstrassCurve.Affine.Point.some hP) = WeierstrassCurve.Affine.Point.some hP'_ns := by
            by_cases hsgn : t (signW k) = true
            · rw [if_pos hsgn, WeierstrassCurve.Affine.Point.neg_some]
              simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
                Nat.cast_zero, zero_mul, sub_zero, true_and]
              rw [if_pos hsgn]
            · rw [if_neg hsgn]
              simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
              rw [if_neg hsgn]
          have henv := hgp.2.2.2.2.2 xP (if t (signW k) then -yP else yP) xC yC hP'_ns hC hP'_eq hC_eq
          have hco_inst := hco.2.2 xP yP xC yC hP hC ht_eq hC_eq
          have hyP_nz : yP ≠ 0 := secp256k1_y_ne_zero hP
          -- Extract `xP ≠ xC` and `xR ≠ xC` from `GoodPointEnv460`!
          have hxP_ne_xC : xP ≠ xC := by
            intro hxe
            have heq1 : (if t (signW k) then -yP else yP) ^ 2 = xP ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hP'_ns.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            rw [hxe] at heq1
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
            · apply hgp.2.2.1; rw [hP'_eq, hC_eq]; simp [WeierstrassCurve.Affine.Point.some.injEq, hxe, hy1]
            · apply hgp.2.2.2.1; rw [hP'_eq, hC_eq, WeierstrassCurve.Affine.Point.neg_some]
              simp [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, hxe, hy2]
          have hns_sum := curve.toAffine.nonsingular_add hP'_ns hC (fun hxy => hxP_ne_xC hxy.1)
          have hsum_eq : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hns_sum :=
            WeierstrassCurve.Affine.Point.add_of_X_ne hxP_ne_xC
          have haddX_eq : curve.toAffine.addX xP xC (curve.toAffine.slope xP xC (if t (signW k) then -yP else yP) yC) =
              Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC := by
            rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
            unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
            simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
            have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
            have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
            field_simp [hne1, hne2]; ring
          have haddY_eq : curve.toAffine.addY xP xC (if t (signW k) then -yP else yP)
              (curve.toAffine.slope xP xC (if t (signW k) then -yP else yP) yC) =
              Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC := by
            rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
            unfold Secp256k1.genericY Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
            simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
              curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
            have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
            have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
            field_simp [hne1, hne2]; ring
          have hnsR : curve.toAffine.Nonsingular (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC)
              (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC) := by
            rw [← haddX_eq, ← haddY_eq]; exact hns_sum
          have hyR_nz : Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC ≠ 0 :=
            secp256k1_y_ne_zero hnsR
          have hxR_ne_xC : Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC ≠ xC := by
            intro hxe
            have heq1 : (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC) ^ 2 =
                (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC) ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hnsR.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
              have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
              simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
            rw [hxe] at heq1
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
            · apply hgp.1
              have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hC := by
                rw [hsum_eq]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy1⟩
              rw [hP'_eq]; exact add_right_cancel (hs.trans (zero_add _).symm)
            · apply hgp.2.2.2.2.1
              have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = -(WeierstrassCurve.Affine.Point.some hC) := by
                rw [hsum_eq, WeierstrassCurve.Affine.Point.neg_some]
                simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
                  Nat.cast_zero, zero_mul, sub_zero]
                exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy2⟩
              rw [hP'_eq, hC_eq]; have := eq_sub_of_add_eq hs; simpa [sub_eq_add_neg, neg_add] using this
          have hX1_pos : 0 < (((xC - xP).val : ECDSAAdd.Fp)).val := by
            rw [ZMod.val_natCast_of_lt (ZMod.val_lt _)]
            exact Nat.pos_of_ne_zero (fun h0 => hxP_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
          have hX2_pos : 0 < (((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp)).val := by
            rw [ZMod.val_natCast_of_lt (ZMod.val_lt _)]
            exact Nat.pos_of_ne_zero (fun h0 => hxR_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
          -- Point register readouts & final write equivalence!
          have hbw_eq_reg : ∀ (R : List Wire) (st : BasisState), boolWordToNat (wireValues R st) = ECDSAAdd.regValue R st := by
            intro R st; induction R with
            | nil => simp [wireValues, boolWordToNat, ECDSAAdd.regValue]
            | cons w ws ih =>
              rw [wireValues, List.map_cons, boolWordToNat, ecdsa_regValue_cons, ← wireValues, ih]
              cases st w <;> simp [Bool.toNat]
          have hbank_disj_pt : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
            rw [bankW, List.mem_range'_1] at hw
            simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hm
            rcases hk with rfl | rfl <;> rcases hm with h | h | rfl <;> omega
          have hread_pt : ∀ w ∈ pointLogicalWires, t w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := fun w hw => by
            rw [ht_eq]; exact phaseWordState_frame (bankW k) _ _ w (fun hb => hbank_disj_pt w hb hw)
          have hread_x : ECDSAAdd.regValue pointX t = xP.val := by
            have hpx_def : pointX = List.range' 263 256 := rfl
            rw [← hbw_eq_reg, hpx_def, show wireValues (List.range' 263 256) t =
                wireValues (List.range' 263 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) from
              List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionX, hw]))]
            have hp := pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hP) zeroBasisState
            have h1 := congrArg (fun c => c.2.1) hp
            simp only [pointStateCoordinates, fig14PointEncoding] at h1
            have hlt : boolWordToNat (wireValues (List.range' 263 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState)) < ShorECDLP.p := by
              have := pointWrite_valid (WeierstrassCurve.Affine.Point.some hP) zeroBasisState zeroBasisState_valid; exact this.2.2.1
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast_of_lt hlt] at hv; exact hv
          have hread_y : ECDSAAdd.regValue pointY t = yP.val := by
            have hpy_def : pointY = List.range' 580 256 := rfl
            rw [← hbw_eq_reg, hpy_def, show wireValues (List.range' 580 256) t =
                wireValues (List.range' 580 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) from
              List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionYInf, hw]))]
            have hp := pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hP) zeroBasisState
            have h1 := congrArg (fun c => c.2.2) hp
            simp only [pointStateCoordinates, fig14PointEncoding] at h1
            have hlt : boolWordToNat (wireValues (List.range' 580 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState)) < ShorECDLP.p := by
              have := pointWrite_valid (WeierstrassCurve.Affine.Point.some hP) zeroBasisState zeroBasisState_valid; exact this.2.2.2
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast_of_lt hlt] at hv; exact hv
          have hfinal_eq :
              setRegVal pointY (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val)
                (setRegVal pointX (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val t) =
              phaseWordState (bankW k) (wireValues (bankW k) t)
                (pointWrite (if t (signW k) then WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC else WeierstrassCurve.Affine.Point.some hP + WeierstrassCurve.Affine.Point.some hC) zeroBasisState) := by
            set R := if t (signW k) then WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC else WeierstrassCurve.Affine.Point.some hP + WeierstrassCurve.Affine.Point.some hC
            have hR_ns : curve.toAffine.Nonsingular (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC)
                (if t (signW k) then -Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC
                 else Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC) := by
              by_cases hsgn : t (signW k) = true
              · simp only [hsgn, ↓reduceIte]
                have hneg := (curve.toAffine.nonsingular_neg _ _).mpr hnsR
                simpa only [WeierstrassCurve.Affine.negY, curve, curveA, curveB, Nat.cast_zero, zero_mul, sub_zero, hsgn, ↓reduceIte] using hneg
              · simp only [hsgn, ↓reduceIte]
                simpa only [hsgn, ↓reduceIte] using hnsR
            have hR_eq : R = WeierstrassCurve.Affine.Point.some hR_ns := by
              have hny (x y : ShorECDLP.Fp) : curve.toAffine.negY x y = -y := by
                simp [WeierstrassCurve.Affine.negY, curve, curveA, curveB]
              dsimp only [R]
              by_cases hsgn : t (signW k) = true
              · have h1 : -(WeierstrassCurve.Affine.Point.some hP : Point) = WeierstrassCurve.Affine.Point.some hP'_ns := by
                  rw [← hP'_eq, if_pos hsgn]
                have hneg_sum : -(WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC) = WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC := by
                  rw [← h1]; abel
                rw [if_pos hsgn, ← hneg_sum, hsum_eq, WeierstrassCurve.Affine.Point.neg_some]
                simp only [WeierstrassCurve.Affine.Point.some.injEq, hny]
                exact ⟨haddX_eq, by rw [haddY_eq, if_pos hsgn, if_pos hsgn]⟩
              · have h1 : (WeierstrassCurve.Affine.Point.some hP : Point) = WeierstrassCurve.Affine.Point.some hP'_ns := by
                  rw [← hP'_eq, if_neg hsgn]
                rw [if_neg hsgn, h1, hsum_eq]
                simp only [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨haddX_eq, by rw [haddY_eq, if_neg hsgn, if_neg hsgn]⟩
            set lhs := setRegVal pointY (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val)
                (setRegVal pointX (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val t)
            funext w
            by_cases hwb : w ∈ bankW k
            · have hnot_xy : w ∉ pointX ∧ w ∉ pointY := by
                rw [bankW, List.mem_range'_1] at hwb; rw [pointX, pointY, LowQPeripherals.pointX, LowQPeripherals.pointY, List.mem_range'_1, List.mem_range'_1]
                rcases hk with rfl | rfl <;> omega
              have hlhs_w : lhs w = t w := by
                dsimp only [lhs]
                rw [setRegVal_outside pointY _ _ w hnot_xy.2, setRegVal_outside pointX _ _ w hnot_xy.1]
              have hrhs_w : phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState) w = t w := by
                have hnd_b : (bankW k).Nodup := List.nodup_range'
                have hlen_b : (wireValues (bankW k) t).length = (bankW k).length := List.length_map _
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwb
                have hpw := phaseWordState_word (bankW k) hnd_b (wireValues (bankW k) t) hlen_b (pointWrite R zeroBasisState)
                have hget := congrArg (fun l => l[i]?) hpw
                simp only [wireValues, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hget
                exact hget
              rw [hlhs_w, hrhs_w]
            · rw [phaseWordState_frame (bankW k) _ _ w hwb]
              by_cases hwpt : w ∈ pointLogicalWires
              · -- Inside `pointLogicalWires = pointX ++ pointY ++ [838]`
                have hlhs_valid : Secp256k1ZeroAllowedInputValid (pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState) :=
                  pointWrite_valid (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState zeroBasisState_valid
                rw [hR_eq]
                -- Compare on `pointX`, `pointY`, and `838`!
                by_cases hwx : w ∈ pointX
                · have hny : w ∉ pointY := by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hwx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega
                  have hl_x : ECDSAAdd.regValue pointX lhs = (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val := by
                    dsimp only [lhs]; rw [hreg_x_setY, hreg_x_setX _ (ZMod.val_lt _)]
                  have hr_x : ECDSAAdd.regValue pointX (pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState) =
                      (Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val := by
                    have hpx_def : pointX = List.range' 263 256 := rfl
                    rw [← hbw_eq_reg, hpx_def]
                    have hp := congrArg (fun c => c.2.1) (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState)
                    simp only [pointStateCoordinates, fig14PointEncoding] at hp
                    have hv := congrArg ZMod.val hp
                    rw [ZMod.val_natCast_of_lt hlhs_valid.2.2.1] at hv; exact hv
                  exact regValue_eq_iff_basis_eq pointX hpx_nd _ _ (hl_x.trans hr_x.symm) w hwx
                · by_cases hwy : w ∈ pointY
                  · have hl_y : ECDSAAdd.regValue pointY lhs =
                        (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                         else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val) := by
                      dsimp only [lhs]; rw [hreg_y_setY _ (by split_ifs <;> exact ZMod.val_lt _)]
                    have hr_y : ECDSAAdd.regValue pointY (pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState) =
                        (if t (signW k) then (-Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val
                         else (Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC).val) := by
                      have hpy_def : pointY = List.range' 580 256 := rfl
                      rw [← hbw_eq_reg, hpy_def]
                      have hp := congrArg (fun c => c.2.2) (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState)
                      simp only [pointStateCoordinates, fig14PointEncoding] at hp
                      have hv := congrArg ZMod.val hp
                      rw [ZMod.val_natCast_of_lt hlhs_valid.2.2.2] at hv
                      rw [hv]; split_ifs <;> rfl
                    exact regValue_eq_iff_basis_eq pointY hpy_nd _ _ (hl_y.trans hr_y.symm) w hwy
                  · have hw838 : w = 838 := by
                      simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwpt
                      rcases hwpt with h | h | h
                      · exact absurd h hwx
                      · exact absurd h hwy
                      · exact h
                    subst hw838
                    have hl838 : lhs 838 = false := by
                      dsimp only [lhs]; rw [setRegVal_outside pointY _ _ 838 hwy, setRegVal_outside pointX _ _ 838 hwx]
                      exact hcl 838 (by decide) (by decide) (by decide)
                    have hr838 : pointWrite (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState 838 = false := by
                      have hp := congrArg (fun c => c.1) (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hR_ns) zeroBasisState)
                      simp only [pointStateCoordinates, fig14PointEncoding] at hp; exact hp
                    rw [hl838, hr838]
              · have hnx : w ∉ pointX := fun hm => hwpt (by simp only [pointLogicalWires, pointCorrectionX, List.mem_append]; exact Or.inl hm)
                have hny : w ∉ pointY := fun hm => hwpt (by simp only [pointLogicalWires, pointCorrectionYInf, List.mem_append]; exact Or.inr (Or.inl hm))
                dsimp only [lhs]; rw [setRegVal_outside pointY _ _ w hny, setRegVal_outside pointX _ _ w hnx]
                rw [ht_eq, phaseWordState_frame (bankW k) _ _ w hwb, pointWrite_frame _ _ _ hwpt, pointWrite_frame _ _ _ hwpt]
          have hX1_val_eq : (((xC - xP).val : ECDSAAdd.Fp)).val = (xC - xP).val :=
            ZMod.val_natCast_of_lt (ZMod.val_lt _)
          have hX2_val_eq : (((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp)).val =
              (xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val :=
            ZMod.val_natCast_of_lt (ZMod.val_lt _)
          exact ⟨ht_eq, hC_eq, hread_x, hread_y, hyP_nz, hX1_pos, hX2_pos, hyR_nz,
            hX1_val_eq.symm ▸ henv.1, hX2_val_eq.symm ▸ henv.2.1,
            hco_inst.1, hco_inst.2.1, hco_inst.2.2.1, hco_inst.2.2.2.1, hco_inst.2.2.2.2.1,
            hco_inst.2.2.2.2.2.1, hco_inst.2.2.2.2.2.2.1, hfinal_eq⟩
    -- Now compose all 15 stages cleanly by tracking the exact `(pointX, pointY)` pair!
    let V0 (t : BasisState) : Prop :=
      GoodDet1355 k coeffs Q t ∧
      GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k2 h) t
    let s1 := s0 + compileProgLen (lowQCondNegY (signW k))
    let s2 := s1 + loadPairXYLen k
    let s3 := s2 + yBlindDivPreV4Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s4 := s3 + compileProgLen (pmDivPhys k)
    let s5 := s4 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s6 := s5 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
    let s7 := s6 + compileProgLen sqcStrkPhys
    let s8 := s7 + winRSubMeas rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
    let s9 := s8 + loadTripleXOptLen k
    let s10 := s9 + winRSubMeas rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s11 := s10 + compileProgLen (pmMulPhys k)
    let s12 := s11 + yBlindMulPostV3Len ybFK ybFW pointX ybTmp pointY ybCarry ybCout ybCin ybZpad
    let s13 := s12 + loadPairXYLen k
    let s14 := s13 + (fixupBackendV3 k hk).fin
    let s15 := s14 + compileProgLen (lowQCondNegY (signW k))
    -- Helper: extract algebraic register values from `t`!
    let xC_of (t : BasisState) : ECDSAAdd.Fp :=
      (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) : ECDSAAdd.Fp)
    let yC_of (t : BasisState) : ECDSAAdd.Fp :=
      (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) : ECDSAAdd.Fp)
    let txC_of (t : BasisState) : ECDSAAdd.Fp :=
      (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) : ECDSAAdd.Fp)
    let xP_of (t : BasisState) : ECDSAAdd.Fp := (ECDSAAdd.regValue pointX t : ECDSAAdd.Fp)
    let yP_of (t : BasisState) : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)
    let yP'_of (t : BasisState) : ECDSAAdd.Fp := if t (signW k) then -(yP_of t) else yP_of t
    let X1_of (t : BasisState) : ECDSAAdd.Fp := xC_of t - xP_of t
    let Y1_of (t : BasisState) : ECDSAAdd.Fp := yC_of t - yP'_of t
    let lam_of (t : BasisState) : ECDSAAdd.Fp := Y1_of t / X1_of t
    let X2_of (t : BasisState) : ECDSAAdd.Fp := txC_of t - (X1_of t + lam_of t * lam_of t)
    let xR_of (t : BasisState) : ECDSAAdd.Fp := xC_of t - X2_of t
    let negYR_of (t : BasisState) : ECDSAAdd.Fp := yC_of t - lam_of t * X2_of t
    let yFinal_of (t : BasisState) : ECDSAAdd.Fp := if t (signW k) then negYR_of t else -(negYR_of t)
    -- Algebraic bridge: on `V0 t`, all `*_of t` equal the Secp256k1 formulas!
    have hAlg (t : BasisState) (hv : V0 t) :
        ∃ (xP yP xC yC : ShorECDLP.Fp) (hP : curve.toAffine.Nonsingular xP yP) (hC : curve.toAffine.Nonsingular xC yC),
          let yP' : ShorECDLP.Fp := if t (signW k) then -yP else yP
          xP_of t = (xP.val : ECDSAAdd.Fp) ∧ yP_of t = (yP.val : ECDSAAdd.Fp) ∧
          xC_of t = (xC.val : ECDSAAdd.Fp) ∧ yC_of t = (yC.val : ECDSAAdd.Fp) ∧
          txC_of t = ((3 * xC).val : ECDSAAdd.Fp) ∧
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .x, i⟩)) = xC.val) ∧
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .y, i⟩)) = yC.val) ∧
          (boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) t), .tripleX, i⟩)) = (3 * xC).val) ∧
          yP'_of t = (yP'.val : ECDSAAdd.Fp) ∧
          X1_of t = ((xC - xP).val : ECDSAAdd.Fp) ∧
          Y1_of t = ((yC - yP').val : ECDSAAdd.Fp) ∧
          X2_of t = ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp) ∧
          xR_of t = ((Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp) ∧
          negYR_of t = ((-Secp256k1.genericY xP yP' xC yC).val : ECDSAAdd.Fp) ∧
          yFinal_of t = ((if t (signW k) then (-Secp256k1.genericY xP yP' xC yC).val else (Secp256k1.genericY xP yP' xC yC).val) : ECDSAAdd.Fp) ∧
          0 < (X1_of t).val ∧ 0 < (X2_of t).val ∧ 0 < (yP_of t).val ∧ 0 < (negYR_of t).val ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (X1_of t).val) ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (X2_of t).val) ∧
          ((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t) ≠ 0 ∧
          ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t) ≠ 0 ∧
          GoodYBlindDivPreV4 ybFK ybFW pointX (clVecVal k1 h) (Y1_of t).val (setRegVal pointX (X1_of t).val t) ∧
          GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat (X1_of t).val) ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t) ∧
          GoodSqcStrkOpt sqcG (lam_of t).val ((clVecVal k1 h : ECDSAAdd.Fp) - X1_of t) ∧
          GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat (X2_of t).val)
            (if (X2_of t).val % 2 = 0 then -((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t) else ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t)) ∧
          GoodYBlindMulPostV3 ybFK ybFW pointX (clVecVal k2 h)
            (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t) ∧
          setRegVal pointY (yFinal_of t).val (setRegVal pointX (xR_of t).val t) =
            phaseWordState (bankW k) (wireValues (bankW k) t)
              (pointWrite (if t (signW k) then WeierstrassCurve.Affine.Point.some hP - WeierstrassCurve.Affine.Point.some hC else WeierstrassCurve.Affine.Point.some hP + WeierstrassCurve.Affine.Point.some hC) zeroBasisState) ∧
          t = phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) ∧
          constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) t))) = WeierstrassCurve.Affine.Point.some hC := by
      obtain ⟨xP, yP, xC, yC, hP, hC, ht_eq, hC_eq, hrx, hry, hyP_nz, hX1_pos, hX2_pos, hyR_nz,
        he1, he2, hc1, hc2, hgb1, hgp1, hgsqc, hgp2, hgb2, hfin⟩ := hExtract t hv.1 hv.2
      refine ⟨xP, yP, xC, yC, hP, hC, ?_⟩
      have hrxC := read_field_word coeffs Q (tableAddressValue (bitsW k) t) .x xC yC hC hC_eq
      have hryC := read_field_word coeffs Q (tableAddressValue (bitsW k) t) .y xC yC hC hC_eq
      have hrtxC := read_field_word coeffs Q (tableAddressValue (bitsW k) t) .tripleX xC yC hC hC_eq
      -- Since `ECDSAAdd.p = ShorECDLP.p` definitionally (`rfl`), `ECDSAAdd.Fp` and `ShorECDLP.Fp` are identical!
      have hFp_eq : ∀ z : ShorECDLP.Fp, ((z.val : Nat) : ECDSAAdd.Fp) = z := fun z => ZMod.natCast_zmod_val z
      have hxP' : xP_of t = xP := by simp only [xP_of, hrx, hFp_eq]
      have hyP' : yP_of t = yP := by simp only [yP_of, hry, hFp_eq]
      have hxC' : xC_of t = xC := by simp only [xC_of, read, hrxC, hFp_eq]
      have hyC' : yC_of t = yC := by simp only [yC_of, read, hryC, hFp_eq]
      have htxC' : txC_of t = ((3 : ShorECDLP.Fp) * xC : ShorECDLP.Fp) := by
        simp only [txC_of, read, hrtxC]; exact hFp_eq (3 * xC)
      have hyP'' : yP'_of t = (if t (signW k) then -yP else yP) := by simp only [yP'_of, hyP']
      have hX1' : X1_of t = xC - xP := by simp only [X1_of, hxC', hxP']
      have hY1' : Y1_of t = yC - (if t (signW k) then -yP else yP) := by simp only [Y1_of, hyC', hyP'']
      have hX1_ne : xC - xP ≠ 0 := fun h0 => by
        have := hX1_pos; rw [h0, ZMod.val_zero, Nat.cast_zero, ZMod.val_zero] at this; omega
      have hlam' : lam_of t = Secp256k1.genericSlope xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [lam_of, hY1', hX1', Secp256k1.genericSlope, Secp256k1.genericNumerator, Secp256k1.genericDenominator, div_eq_mul_inv]
        have hne : xP - xC ≠ 0 := fun h0 => hX1_ne (by linear_combination -h0)
        field_simp [hX1_ne, hne]; ring
      have hX2' : X2_of t = xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [X2_of, htxC', hX1', hlam', Secp256k1.genericX]; ring
      have hxR' : xR_of t = Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [xR_of, hxC', hX2']; ring
      have hnegYR' : negYR_of t = -Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [negYR_of, hyC', hlam', hX2', Secp256k1.genericY]
        have hmul : Secp256k1.genericSlope xP (if t (signW k) then -yP else yP) xC yC * (xC - xP) =
            yC - (if t (signW k) then -yP else yP) := by
          rw [← hlam']; dsimp only [lam_of]; rw [hY1', hX1', div_mul_cancel₀ _ hX1_ne]
        linear_combination -hmul
      have hyFin' : yFinal_of t = if t (signW k) then -Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC
          else Secp256k1.genericY xP (if t (signW k) then -yP else yP) xC yC := by
        simp only [yFinal_of, hnegYR']; split_ifs <;> ring
      have hyP_pos : 0 < (yP_of t).val := by
        rw [hyP']; exact Nat.pos_of_ne_zero (fun h0 => hyP_nz ((ZMod.val_eq_zero _).mp h0))
      have hnyR_pos : 0 < (negYR_of t).val := by
        rw [hnegYR']; exact Nat.pos_of_ne_zero (fun h0 => hyR_nz (neg_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
      have hX1_val : (X1_of t).val = ((xC - xP).val : ECDSAAdd.Fp).val := by rw [hX1', hFp_eq]
      have hX2_val : (X2_of t).val = ((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp).val := by rw [hX2', hFp_eq]
      have hX1_eq : X1_of t = ((xC - xP).val : ECDSAAdd.Fp) := by rw [hX1', hFp_eq]
      have hY1_eq : Y1_of t = ((yC - (if t (signW k) then -yP else yP)).val : ECDSAAdd.Fp) := by rw [hY1', hFp_eq]
      have hX2_eq : X2_of t = ((xC - Secp256k1.genericX xP (if t (signW k) then -yP else yP) xC yC).val : ECDSAAdd.Fp) := by rw [hX2', hFp_eq]
      have hlam_eq : lam_of t = ((yC - (if t (signW k) then -yP else yP)).val : ECDSAAdd.Fp) / ((xC - xP).val : ECDSAAdd.Fp) := by
        simp only [lam_of, hY1_eq, hX1_eq]
      refine ⟨hxP'.trans (hFp_eq xP).symm, hyP'.trans (hFp_eq yP).symm,
        hxC'.trans (hFp_eq xC).symm, hyC'.trans (hFp_eq yC).symm, htxC'.trans (hFp_eq _).symm,
        hrxC, hryC, hrtxC, hyP''.trans (hFp_eq _).symm, hX1_eq, hY1_eq, hX2_eq,
        hxR'.trans (hFp_eq _).symm, hnegYR'.trans (hFp_eq _).symm,
        by rw [hyFin']; split_ifs <;> exact (hFp_eq _).symm,
        by rw [hX1_val]; exact hX1_pos, by rw [hX2_val]; exact hX2_pos, hyP_pos, hnyR_pos,
        by rw [hX1_val]; exact he1, by rw [hX2_val]; exact he2,
        by rw [hX1_eq, hY1_eq]; exact hc1, by rw [hlam_eq]; exact hc2,
        by rw [hX1_eq, hY1_eq]; exact hgb1, by rw [hX1_eq, hlam_eq]; exact hgp1,
        by rw [hX1_eq, hlam_eq]; exact hgsqc,
        by rw [hX2_eq, hlam_eq]; exact hgp2, by rw [hX2_eq, hlam_eq]; exact hgb2,
        by rw [hxR', hyFin']; simpa [apply_ite ZMod.val] using hfin, ht_eq, hC_eq⟩
    -- Helper: `(A + p - B) % p = (A - B).val` for `A, B : ECDSAAdd.Fp`
    have hsub_mod (A B : ECDSAAdd.Fp) : (A.val + ECDSAAdd.p - B.val) % ECDSAAdd.p = (A - B).val := by
      have hcast : ((A.val + ECDSAAdd.p - B.val : Nat) : ECDSAAdd.Fp) = A - B := by
        rw [Nat.cast_sub (by have := B.val_lt; omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [← hcast, ZMod.val_natCast]
    have hwin_of (A B : ECDSAAdd.Fp) (hf : GoodRSubFold (A - B)) (ht : GoodRSubTop B) :
        GoodWindowedRSub rsubFK rsubFW A.val B.val :=
      ⟨by rw [hsub_mod]; exact hf, ht⟩
    have hAlgRSub (t : BasisState) (hv : V0 t) :
        (GoodRSubTop (xP_of t) ∧
         GoodRSubTop (yP'_of t) ∧
         GoodRSubTop (X1_of t) ∧
         GoodRSubTop (X1_of t + lam_of t * lam_of t) ∧
         GoodRSubTop (lam_of t) ∧
         GoodRSubTop (X2_of t) ∧
         GoodRSubTop (lam_of t * X2_of t)) ∧
        (GoodRSubFold (X1_of t) ∧
         GoodRSubFold (Y1_of t) ∧
         GoodRSubFold (lam_of t) ∧
         GoodRSubFold (X1_of t + lam_of t * lam_of t) ∧
         GoodRSubFold (X2_of t) ∧
         GoodRSubFold (xR_of t) ∧
         GoodRSubFold (negYR_of t) ∧
         GoodRSubFold (-(yP'_of t))) ∧
        (GoodRSubTop ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t) ∧
         GoodRSubFold ((clVecVal k1 h : ECDSAAdd.Fp) - X1_of t) ∧
         GoodRSubTop ((clVecVal k1 h : ECDSAAdd.Fp) - (X1_of t + lam_of t * lam_of t)) ∧
         GoodRSubFold ((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t)) ∧
        GoodRSubFold ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t) := by
      obtain ⟨xP, yP, xC, yC, hP, hC, hxP_eq, _, _, _, _, _, _, _, hyP'_eq, hX1_eq, hY1_eq, hX2_eq,
        hxR_eq, hnegYR_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht_eq, hC_eq⟩ := hAlg t hv
      obtain ⟨_, P, hP_eq, hgp⟩ := hv.1
      have hP_is : P = .some hP := by
        have heq := hP_eq.symm.trans ht_eq
        have hbd : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
          rw [bankW, List.mem_range'_1] at hw
          simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hm
          rcases hm with h | h | rfl <;> omega
        have hfr (w : Wire) (hw : w ∈ pointLogicalWires) :
            pointWrite P zeroBasisState w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := by
          have h1 := congrFun heq w
          rwa [phaseWordState_frame (bankW k) _ _ w (fun hb => hbd w hb hw),
               phaseWordState_frame (bankW k) _ _ w (fun hb => hbd w hb hw)] at h1
        have hpt : pointStateCoordinates (pointWrite P zeroBasisState) =
            pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) := by
          simp only [pointStateCoordinates,
            show wireValues (List.range' 263 256) _ = wireValues (List.range' 263 256) _ from
              List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionX, hw])),
            show wireValues (List.range' 580 256) _ = wireValues (List.range' 580 256) _ from
              List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionYInf, hw])),
            hfr 838 (by simp [pointLogicalWires, pointCorrectionYInf])]
        rw [pointWrite_coordinates, pointWrite_coordinates] at hpt
        cases P with
        | zero => simp [fig14PointEncoding] at hpt
        | @some x0 y0 hns0 =>
          simp only [fig14PointEncoding, Prod.mk.injEq] at hpt
          simp only [WeierstrassCurve.Affine.Point.some.injEq, hpt.2.1, hpt.2.2, and_self]
      let yP' : ShorECDLP.Fp := if t (signW k) then -yP else yP
      have hP'_ns : curve.toAffine.Nonsingular xP yP' := by
        dsimp only [yP']; cases t (signW k); exact hP
        simpa [WeierstrassCurve.Affine.negY, curve] using (curve.toAffine.nonsingular_neg _ _).mpr hP
      have hP'_eq : (if t (signW k) then -P else P) = .some hP'_ns := by
        rw [hP_is]; cases hs : t (signW k)
        · simp [yP', hs]
        · simp [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.negY, curve, yP', hs]
      have hpt_rsub := (hgp.2.2.2.2.2 xP yP' xC yC hP'_ns hC hP'_eq hC_eq).2.2
      have hco_rsub := (hv.2.2.2 xP yP xC yC hP hC ht_eq hC_eq).2.2.2.2.2.2.2
      have hlam_eq : lam_of t = ((yC - yP').val : ECDSAAdd.Fp) / ((xC - xP).val : ECDSAAdd.Fp) := by
        simp only [lam_of, hY1_eq, hX1_eq, yP']
      rw [hxP_eq, hyP'_eq, hX1_eq, hY1_eq, hlam_eq, hX2_eq, hxR_eq, hnegYR_eq]
      exact ⟨hpt_rsub.1.1, hpt_rsub.1.2, hco_rsub.1, hco_rsub.2⟩
    have hmul_sub_mod (kVal : Nat) (A B : ECDSAAdd.Fp) :
        (A.val * kVal + ECDSAAdd.p - B.val) % ECDSAAdd.p = ((kVal : ECDSAAdd.Fp) * A - B).val := by
      have hcast : ((A.val * kVal + ECDSAAdd.p - B.val : Nat) : ECDSAAdd.Fp) = (kVal : ECDSAAdd.Fp) * A - B := by
        rw [Nat.cast_sub (by have := B.val_lt; omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [← hcast, ZMod.val_natCast]
    -- Helper: `CleanOutside1355` implies all `yb` wires are clean!
    have hyb_clean (t : BasisState) (hcl : CleanOutside1355 t) :
        t qWire = false ∧ t yWire = false ∧ t ybCl0 = false ∧ t ybCl1 = false ∧
        t ybCout = false ∧ t ybCin = false ∧ t ybZpad = false ∧
        (∀ w ∈ ybTmp, t w = false) ∧ (∀ w ∈ ybCarry, t w = false) :=
      ⟨(cleanOutside_qy hcl).1, (cleanOutside_qy hcl).2,
       cleanOutside_cleanPool810 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool810 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool810 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool810 hcl _ (List.getElem_mem _),
       cleanOutside_cleanPool810 hcl _ (List.getElem_mem _),
       fun w hw => cleanOutside_cleanPool810 hcl w (List.mem_of_mem_take hw),
       fun w hw => cleanOutside_cleanPool810 hcl w (slice_mem cleanPool810 256 256 hw)⟩
    -- Helper: `GoodSignedChunks` depends only on `pointX` wires (invariant under `setRegVal pointY`)!
    have hcongr_gsc : ∀ (subMode : Bool) (l : List SignedChunk), (∀ c ∈ l, ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ pointY) →
        ∀ (bVal yVal newY : Nat) (st : BasisState),
          GoodSignedChunks subMode ybFK ybFW l bVal yVal (setRegVal pointY newY st) ↔
          GoodSignedChunks subMode ybFK ybFW l bVal yVal st := by
      intro subMode l; induction l with
      | nil => intros; simp only [GoodSignedChunks]
      | cons c ctl ih =>
        intro hd bVal yVal newY st
        have hneg := setRegVal_outside pointY newY st c.neg (hd c List.mem_cons_self c.neg List.mem_cons_self)
        have hmsb := msbVal_congr _ _ _ (fun u hu => setRegVal_outside pointY newY st u (hd c List.mem_cons_self u (List.mem_cons_of_mem _ hu)))
        have heff : signedChunkEffNeg subMode c (setRegVal pointY newY st) = signedChunkEffNeg subMode c st := by simp [signedChunkEffNeg, hneg]
        have htmp_eq : signedChunkTmpVal c bVal (setRegVal pointY newY st) = signedChunkTmpVal c bVal st := by simp [signedChunkTmpVal, signedChunkAddrVal, hneg, hmsb]
        have hnext_eq : signedChunkNextY subMode c bVal yVal (setRegVal pointY newY st) = signedChunkNextY subMode c bVal yVal st := by simp [signedChunkNextY, heff, htmp_eq]
        simp only [GoodSignedChunks, heff, htmp_eq, hnext_eq]
        exact and_congr_right (fun _ => ih (fun c' hc' => hd c' (List.mem_cons_of_mem _ hc')) _ _ _ _)
    have hcongr_afterY : ∀ (subMode : Bool) (l : List SignedChunk), (∀ c ∈ l, ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ pointY) →
        ∀ (bVal yVal newY : Nat) (st : BasisState),
          signedChunksAfterY subMode l bVal yVal (setRegVal pointY newY st) =
          signedChunksAfterY subMode l bVal yVal st := by
      intro subMode l; induction l with
      | nil => intros; rfl
      | cons c ctl ih =>
        intro hd bVal yVal newY st
        have hneg := setRegVal_outside pointY newY st c.neg (hd c List.mem_cons_self c.neg List.mem_cons_self)
        have hmsb := msbVal_congr _ _ _ (fun u hu => setRegVal_outside pointY newY st u (hd c List.mem_cons_self u (List.mem_cons_of_mem _ hu)))
        have heff : signedChunkEffNeg subMode c (setRegVal pointY newY st) = signedChunkEffNeg subMode c st := by simp [signedChunkEffNeg, hneg]
        have htmp_eq : signedChunkTmpVal c bVal (setRegVal pointY newY st) = signedChunkTmpVal c bVal st := by simp [signedChunkTmpVal, signedChunkAddrVal, hneg, hmsb]
        have hnext_eq : signedChunkNextY subMode c bVal yVal (setRegVal pointY newY st) = signedChunkNextY subMode c bVal yVal st := by simp [signedChunkNextY, heff, htmp_eq]
        simp only [signedChunksAfterY, hnext_eq]
        exact ih (fun c' hc' => hd c' (List.mem_cons_of_mem _ hc')) _ _ _ _
    -- Build the 15-stage `CatHistSim` chain!
    let stXY (vx vy : Nat) (t : BasisState) : BasisState := setRegVal pointY vy (setRegVal pointX vx t)
    have hstXY_cl (vx vy : Nat) (t : BasisState) (hcl : CleanOutside1355 t) : CleanOutside1355 (stXY vx vy t) :=
      hpy_out vy _ (hpx_out vx t hcl)
    have hstXY_bits (vx vy : Nat) (t : BasisState) : tableAddressValue (bitsW k) (stXY vx vy t) = tableAddressValue (bitsW k) t := by
      dsimp only [stXY]; rw [hpy_bits, hpx_bits]
    have hstXY_sign (vx vy : Nat) (t : BasisState) : stXY vx vy t (signW k) = t (signW k) := by
      dsimp only [stXY]; rw [hpy_sign, hpx_sign]
    have hstXY_setX (vx vy vx' : Nat) (t : BasisState) : setRegVal pointX vx' (stXY vx vy t) = stXY vx' vy t := by
      dsimp only [stXY]; rw [← hpx_py_comm, setRegVal_setRegVal pointX hpx_nd]
    have hstXY_setY (vx vy vy' : Nat) (t : BasisState) : setRegVal pointY vy' (stXY vx vy t) = stXY vx vy' t := by
      dsimp only [stXY]; rw [setRegVal_setRegVal pointY hpy_nd]
    have hstXY_regX (vx vy : Nat) (hvx : vx < ECDSAAdd.p) (t : BasisState) : ECDSAAdd.regValue pointX (stXY vx vy t) = vx := by
      dsimp only [stXY]; rw [hreg_x_setY, hreg_x_setX vx hvx]
    have hstXY_regY (vx vy : Nat) (hvy : vy < ECDSAAdd.p) (t : BasisState) : ECDSAAdd.regValue pointY (stXY vx vy t) = vy := by
      dsimp only [stXY]; rw [hreg_y_setY vy hvy]
    have hsetX_eq_stXY (vx : Nat) (t : BasisState) (hy : ECDSAAdd.regValue pointY t < ECDSAAdd.p) :
        setRegVal pointX vx t = stXY vx (ECDSAAdd.regValue pointY t) t := by
      dsimp only [stXY]; funext w
      by_cases hwy : w ∈ pointY
      · have hwx : w ∉ pointX := by rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hwy; rw [pointX, LowQPeripherals.pointX, List.mem_range'_1]; omega
        rw [setRegVal_outside pointX vx t w hwx]
        have h1 := setRegVal_regValue pointY hpy_nd (ECDSAAdd.regValue pointY t) (setRegVal pointX vx t)
        rw [pointY_len, Nat.mod_eq_of_lt (hy.trans p_lt_two256)] at h1
        exact (regValue_eq_iff_basis_eq pointY hpy_nd _ _ h1 w hwy).symm
      · rw [setRegVal_outside pointY _ _ w hwy]
    have hsetY_eq_stXY (vy : Nat) (t : BasisState) (hx : ECDSAAdd.regValue pointX t < ECDSAAdd.p) :
        setRegVal pointY vy t = stXY (ECDSAAdd.regValue pointX t) vy t := by
      dsimp only [stXY]; funext w
      by_cases hwx : w ∈ pointX
      · have hwy : w ∉ pointY := by rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hwx; rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; omega
        rw [setRegVal_outside pointY vy t w hwy, setRegVal_outside pointY vy _ w hwy]
        have h1 := setRegVal_regValue pointX hpx_nd (ECDSAAdd.regValue pointX t) t
        rw [pointX_len, Nat.mod_eq_of_lt (hx.trans p_lt_two256)] at h1
        exact (regValue_eq_iff_basis_eq pointX hpx_nd _ _ h1 w hwx).symm
      · by_cases hwy : w ∈ pointY
        · exact (setRegVal_mem_indep pointY vy _ t w hwy).symm
        · rw [setRegVal_outside pointY vy t w hwy, setRegVal_outside pointY vy _ w hwy, setRegVal_outside pointX _ t w hwx]
    -- Phase helpers for the 3 measured-clear blocks (`PairXY`, `TripleXOpt`, `PairXY`)!
    let ph1 (s' : Nat) (hs' : s2 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPortsPairXY k) ((loadPairXYRefs k s1 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    let ph2 (s' : Nat) (hs' : s9 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPortsTripleXOpt k) ((loadTripleXOptRefs k s8 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    let ph3 (s' : Nat) (hs' : s13 ≤ s') (h' : Fin s' → Bool) (t : BasisState) : Bool :=
      portParity1355 (clearPortsPairXY k) ((loadPairXYRefs k s12 s' (by omega)).map h') read (tableAddressValue (bitsW k) t)
    have hr_pair_congr {s e1 e2 : Nat}
        (he1 : s + loadPairXYLen k ≤ e1) (he2 : e1 ≤ e2)
        (h1 : Fin e1 → Bool) (h2 : Fin e2 → Bool)
        (hpr : ∀ j : Fin e1, h2 (Fin.castLE he2 j) = h1 j) :
        (loadPairXYRefs k s e1 he1).map h1 =
        (loadPairXYRefs k s e2 (he1.trans he2)).map h2 := by
      simp only [loadPairXYRefs, List.map_append, List.map_ofFn, Function.comp_def]
      refine congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append ?_ ?_) ?_) ?_ <;>
        (apply congrArg List.ofFn; funext i; exact (hpr ⟨_, by unfold loadPairXYLen sskr3StepLen at he1; (try unfold sskr3StepLen); omega⟩).symm)
    have hr_tx_congr {s e1 e2 : Nat}
        (he1 : s + loadTripleXOptLen k ≤ e1) (he2 : e1 ≤ e2)
        (h1 : Fin e1 → Bool) (h2 : Fin e2 → Bool)
        (hpr : ∀ j : Fin e1, h2 (Fin.castLE he2 j) = h1 j) :
        (loadTripleXOptRefs k s e1 he1).map h1 =
        (loadTripleXOptRefs k s e2 (he1.trans he2)).map h2 := by
      simp only [loadTripleXOptRefs, List.map_append, List.map_ofFn, Function.comp_def]
      refine congrArg₂ List.append ?_ ?_ <;>
        (apply congrArg List.ofFn; funext i; exact (hpr ⟨_, by unfold loadTripleXOptLen sskr3StepLen at he1; (try unfold sskr3StepLen); omega⟩).symm)
    -- Stage 1: pre-sign `(xP, yP')`
    have hS1 : CatHistSim yWire read (compileProgFixed (n := 2 ^ k) (lowQCondNegY (signW k)) s0) h
        (fun _ => True) (fun _ t => V0 t) (fun _ t => stXY (xP_of t).val (yP'_of t).val t) (fun _ _ => false) :=
      (hnegY_sim s0 h).weaken (fun _ _ _ => trivial)
        (fun _ t _ hv => by
          obtain ⟨xP, yP, _, _, _, _, _, _, _, hry, hyP_nz, _⟩ := hExtract t hv.1 hv.2
          have hylt : ECDSAAdd.regValue pointY t < ECDSAAdd.p := hry ▸ ZMod.val_lt _
          refine ⟨hv.1.1, hry ▸ Nat.pos_of_ne_zero (fun h0 => hyP_nz ((ZMod.val_eq_zero _).mp h0)), hylt, fun hs => ?_⟩
          have hr := (hAlgRSub t hv).2.1.2.2.2.2.2.2.2
          have hy_eq : -(yP'_of t) = (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp) := by
            dsimp only [yP'_of, yP_of]; rw [hs, if_pos rfl, neg_neg]
          unfold GoodRSubFold at hr
          rw [hy_eq, ZMod.val_natCast_of_lt hylt] at hr
          exact le_of_lt hr)
        (fun _ t _ _ hv => by
          obtain ⟨xP, yP, _, _, _, _, _, _, hrx, hry, _⟩ := hExtract t hv.1 hv.2
          refine ⟨?_, rfl⟩
          have hx_lt : ECDSAAdd.regValue pointX t < ECDSAAdd.p := by rw [hrx]; exact ZMod.val_lt _
          rw [hsetY_eq_stXY _ t hx_lt]
          have hx_eq : ECDSAAdd.regValue pointX t = (xP_of t).val := by
            dsimp only [xP_of]; rw [ZMod.val_natCast_of_lt hx_lt]
          have hy_eq : (if t (signW k) then (-(ECDSAAdd.regValue pointY t : ECDSAAdd.Fp)).val else (ECDSAAdd.regValue pointY t : ECDSAAdd.Fp).val) = (yP'_of t).val := by
            dsimp only [yP'_of, yP_of]; split_ifs <;> rfl
          rw [hx_eq, hy_eq])
    -- Stage 2: `loadPairXYClear256` -> `(X1, Y1)`, phase = `ph1`
    have hS2 := CatHistSim.seq hS1
      (fun h1 _ _ => loadPairXYClear256_sim hk s1 read h1)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (Y1_of t).val t)
      (Pout := ph1 s2 (le_refl _))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hr := hAlgRSub t hv
        have hAX : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (xP_of t).val (yP'_of t).val t)), .x, i⟩)) = (xC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.1, ha.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        have hAY : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (xP_of t).val (yP'_of t).val t)), .y, i⟩)) = (yC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.1, ha.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.1]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.2.1]; exact ZMod.val_lt _,
          by rw [hAX, hstXY_regX _ _ (ZMod.val_lt _)]; exact hwin_of (xC_of t) (xP_of t) hr.2.1.1 hr.1.1,
          by rw [hAY, hstXY_regY _ _ (ZMod.val_lt _)]; exact hwin_of (yC_of t) (yP'_of t) hr.2.1.2.1 hr.1.2.1⟩)
      (fun _ _ t _ _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hAX : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (xP_of t).val (yP'_of t).val t)), .x, i⟩)) = (xC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.1, ha.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        have hAY : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (xP_of t).val (yP'_of t).val t)), .y, i⟩)) = (yC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.1, ha.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, by dsimp only [ph1]; rw [hstXY_bits]; exact Bool.false_xor _⟩
        dsimp only
        rw [hAX, hAY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), hstXY_setX, hstXY_setY, hsub_mod, hsub_mod])
    -- Stage 3: `yBlindDivPreV4 k1` -> `(X1, k1 * X1 - Y1)`
    have hS3 := CatHistSim.seq hS2
      (fun h2 hpr02 _ => yBlindDivPreV4_sim qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry
        ybCout ybCin ybZpad (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
        (castVec (by omega) k1) read h2 (by rw [clVecVal_castVec _ k1 h h2 hpr02]; exact hk1_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val) t)
      (Pout := ph1 s3 (by omega))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h2 _ t hpr02 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, hgb1, _, _, _, _, _, _, _⟩ := hAlg t hv
        have hcl' := hyb_clean _ (hstXY_cl (X1_of t).val (Y1_of t).val t hv.1.1)
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.1, hcl'.2.2.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k1 h h2 hpr02, hstXY_regY _ _ (ZMod.val_lt _)]
        unfold GoodYBlindDivPreV4; dsimp only [stXY]
        have hm4 : msbVal ((headChunk4 pointX).1 :: (headChunk4 pointX).2)
            (setRegVal pointY (Y1_of t).val (setRegVal pointX (X1_of t).val t)) =
            msbVal ((headChunk4 pointX).1 :: (headChunk4 pointX).2) (setRegVal pointX (X1_of t).val t) := by
          rw [(headChunk4_props pointX pointX_len).2.2, (headChunk4_props pointX pointX_len).2.2, hreg_x_setY]
        rw [hm4]
        refine ⟨hgb1.1, (hcongr_gsc false (splitSigned7_36 (pointX.drop 4)) (fun c hc u hu huy => ?_) _ _ _ _).mpr hgb1.2⟩
        have h1 := ((splitSignedW_chunk_props 7 36 (pointX.drop 4) c hc).2 u).trans ((List.drop_sublist 4 pointX).count_le u)
        have h2 := List.count_pos_iff.mpr hu
        have hux := List.count_pos_iff.mp (show 0 < pointX.count u by omega)
        rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hux
        rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at huy; omega)
      (fun h2 h3 t hpr02 hpr23 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _),
              clVecVal_castVec _ k1 h h2 hpr02, hmul_sub_mod]
        · dsimp only [ph1]; simp only [Bool.xor_false]
          rw [hr_pair_congr (le_refl _) (by omega) h2 h3 hpr23])
    have hstXY_872 (vx vy : Nat) (t : BasisState) (hv : V0 t) (hk16 : k = 16) : stXY vx vy t 872 = false := by
      obtain ⟨_, P, ht_eq, _⟩ := hv.1
      dsimp only [stXY]
      rw [setRegVal_outside pointY _ _ 872 (by simp [pointY, LowQPeripherals.pointY, List.mem_range'_1]),
          setRegVal_outside pointX _ _ 872 (by simp [pointX, LowQPeripherals.pointX, List.mem_range'_1]),
          ht_eq, hk16,
          phaseWordState_frame (bankW 16) _ _ 872 (by simp [bankW, List.mem_range'_1]),
          pointWrite_frame P zeroBasisState 872 (by simp [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_range'_1])]
      rfl
    -- Stage 4: `pmDivPhys k` -> `(X1, k1 - lam)`
    have hS4 := CatHistSim.seq hS3
      (fun h3 _ _ => compileProgFixed_sim (pmDivPhys k) hdiv_nq hdiv_ny (pmDivMulPhys_physical k).1 s3 read h3
        (fun st => CleanOutside1355 st ∧ (k = 16 → st 872 = false) ∧ 0 < ECDSAAdd.regValue pointX st ∧ ECDSAAdd.regValue pointX st < ECDSAAdd.p ∧
          0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p ∧
          ECDSAAdd.regValue pointX st % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW ∧
          ECDSAAdd.regValue pointY st % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (ECDSAAdd.regValue pointX st)) ∧
          GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat (ECDSAAdd.regValue pointX st))
            ((ECDSAAdd.regValue pointY st : ECDSAAdd.Fp) / (ECDSAAdd.regValue pointX st : ECDSAAdd.Fp)))
        (fun st => setRegVal pointY (((ECDSAAdd.regValue pointY st : ECDSAAdd.Fp) / (ECDSAAdd.regValue pointX st : ECDSAAdd.Fp)).val) st)
        (fun st m ⟨hcl, h872, hx0, hxlt, hy0, hylt, hxw, hyw, he, hp⟩ =>
          pmDivPhys_correct k _ _ hx0 hxlt hy0 hylt (fun _ => hxw) (fun _ => hyw) he hp ⟨false, st⟩ m rfl rfl (cleanOutside_cleanPool810 hcl) h872))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t).val) t)
      (Pout := ph1 s4 (by omega))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hX1_pos, _, _, _, he1, _, hc1, _, _, hgp1, _, _, _, _, _, _⟩ := hAlg t hv
        have hcl' := hstXY_cl (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val) t hv.1.1
        have hqy := cleanOutside_qy hcl'
        have hX1_ne : X1_of t ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hX1_pos; omega
        have hY_pos : 0 < ((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val :=
          Nat.pos_of_ne_zero (fun h0 => hc1 ((ZMod.val_eq_zero _).mp h0))
        have hdiv_eq : (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val : ECDSAAdd.Fp) / ((X1_of t).val : ECDSAAdd.Fp) =
            (clVecVal k1 h : ECDSAAdd.Fp) - lam_of t := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [lam_of]; field_simp [hX1_ne]
        have hr := hAlgRSub t hv
        refine ⟨hqy.1, hqy.2, hcl', hstXY_872 _ _ t hv,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact hX1_pos,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact hY_pos,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact le_of_lt hr.2.1.1,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact le_of_lt hr.2.2.1.2.2.2,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact he1,
          by rw [hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), hdiv_eq]; exact hgp1⟩)
      (fun h3 h4 t _ hpr34 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          hX1_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hAlg t hv
        have hX1_ne : X1_of t ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hX1_pos; omega
        have hdiv_eq : (((clVecVal k1 h : ECDSAAdd.Fp) * X1_of t - Y1_of t).val : ECDSAAdd.Fp) / ((X1_of t).val : ECDSAAdd.Fp) =
            (clVecVal k1 h : ECDSAAdd.Fp) - lam_of t := by
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; dsimp only [lam_of]; field_simp [hX1_ne]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), hdiv_eq]
        · dsimp only [ph1]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h3 h4 hpr34])
    -- Stage 5: `yBlindWinRSub pointY k1` -> `(X1, lam)`
    have hS5 := CatHistSim.seq hS4
      (fun h4 hpr04 _ => yBlindWinRSub_sim qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len
        (castVec (by omega) k1) hnd_win read h4 (by rw [clVecVal_castVec _ k1 h h4 hpr04]; exact hk1_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t).val (lam_of t).val t)
      (Pout := ph1 s5 (by omega))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h4 _ t hpr04 _ _ hv => by
        have hcl' := hyb_clean _ (hstXY_cl (X1_of t).val (((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t).val) t hv.1.1)
        have hr := hAlgRSub t hv
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k1 h h4 hpr04, hstXY_regY _ _ (ZMod.val_lt _)]
        have hw0 := hwin_of (clVecVal k1 h : ECDSAAdd.Fp) ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t)
          (by rw [sub_sub_cancel]; exact hr.2.1.2.2.1) hr.2.2.1.1
        rwa [ZMod.val_natCast_of_lt hk1_lt] at hw0)
      (fun h4 h5 t hpr04 hpr45 _ _ hv => by
        have hsub : (clVecVal k1 h + ECDSAAdd.p - ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t).val) % ECDSAAdd.p = (lam_of t).val := by
          have h1 := hsub_mod (clVecVal k1 h : ECDSAAdd.Fp) ((clVecVal k1 h : ECDSAAdd.Fp) - lam_of t)
          rw [ZMod.val_natCast_of_lt hk1_lt] at h1; rw [h1]; exact congrArg ZMod.val (by ring)
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, clVecVal_castVec _ k1 h h4 hpr04, hstXY_regY _ _ (ZMod.val_lt _), hsub]
        · dsimp only [ph1]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h4 h5 hpr45])
    -- Stage 6: `yBlindWinRSub pointX k1` -> `(k1 - X1, lam)` (classical `k1` mask for `SQCSTRK`!)
    have hS6 := CatHistSim.seq hS5
      (fun h5 hpr05 _ => yBlindWinRSub_sim qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len
        (castVec (by omega) k1) hnd_winX read h5 (by rw [clVecVal_castVec _ k1 h h5 hpr05]; exact hk1_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (((clVecVal k1 h : ECDSAAdd.Fp) - X1_of t).val) (lam_of t).val t)
      (Pout := ph1 s6 (by omega))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h5 _ t hpr05 _ _ hv => by
        have hcl' := hyb_clean _ (hstXY_cl (X1_of t).val (lam_of t).val t hv.1.1)
        have hr := hAlgRSub t hv
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k1 h h5 hpr05, hstXY_regX _ _ (ZMod.val_lt _)]
        have hw0 := hwin_of (clVecVal k1 h : ECDSAAdd.Fp) (X1_of t) hr.2.2.1.2.1 hr.1.2.2.1
        rwa [ZMod.val_natCast_of_lt hk1_lt] at hw0)
      (fun h5 h6 t hpr05 hpr56 _ _ hv => by
        have hsub : (clVecVal k1 h + ECDSAAdd.p - (X1_of t).val) % ECDSAAdd.p = ((clVecVal k1 h : ECDSAAdd.Fp) - X1_of t).val := by
          have h1 := hsub_mod (clVecVal k1 h : ECDSAAdd.Fp) (X1_of t)
          rwa [ZMod.val_natCast_of_lt hk1_lt] at h1
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setX, clVecVal_castVec _ k1 h h5 hpr05, hstXY_regX _ _ (ZMod.val_lt _), hsub]
        · dsimp only [ph1]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h5 h6 hpr56])
    -- Stage 7: `sqcStrkPhys` -> `((k1 - X1) - lam^2, lam)` = `(k1 - (X1 + lam^2), lam)`!
    have hS7 := CatHistSim.seq hS6 (fun h6 _ _ => hsq_sim s6 h6)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (((clVecVal k1 h : ECDSAAdd.Fp) - (X1_of t + lam_of t * lam_of t)).val) (lam_of t).val t)
      (Pout := ph1 s7 (by omega))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, hgsqc, _, _, _, _, _⟩ := hAlg t hv
        exact ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _), hstXY_regX _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val]; exact hgsqc⟩)
      (fun h6 h7 t _ hpr67 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setX, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact congrArg (fun z : ECDSAAdd.Fp => stXY z.val (lam_of t).val t) (by ring)
        · dsimp only [ph1]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h6 h7 hpr67])
    -- Stage 8: `yBlindWinRSub pointX k1` -> `(X1 + lam^2, lam)`!
    have hS8 := CatHistSim.seq hS7
      (fun h7 hpr07 _ => yBlindWinRSub_sim qWire yWire rsubFK rsubFW ybTmp pointX ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len
        (castVec (by omega) k1) hnd_winX read h7 (by rw [clVecVal_castVec _ k1 h h7 hpr07]; exact hk1_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X1_of t + lam_of t * lam_of t).val (lam_of t).val t)
      (Pout := ph1 s8 (by omega))
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h7 _ t hpr07 _ _ hv => by
        have hcl' := hyb_clean _ (hstXY_cl (((clVecVal k1 h : ECDSAAdd.Fp) - (X1_of t + lam_of t * lam_of t)).val) (lam_of t).val t hv.1.1)
        have hr := hAlgRSub t hv
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k1 h h7 hpr07, hstXY_regX _ _ (ZMod.val_lt _)]
        have hw0 := hwin_of (clVecVal k1 h : ECDSAAdd.Fp) ((clVecVal k1 h : ECDSAAdd.Fp) - (X1_of t + lam_of t * lam_of t))
          (by rw [sub_sub_cancel]; exact hr.2.1.2.2.2.1) hr.2.2.1.2.2.1
        rwa [ZMod.val_natCast_of_lt hk1_lt] at hw0)
      (fun h7 h8 t hpr07 hpr78 _ _ hv => by
        have hsub : (clVecVal k1 h + ECDSAAdd.p - ((clVecVal k1 h : ECDSAAdd.Fp) - (X1_of t + lam_of t * lam_of t)).val) % ECDSAAdd.p =
            (X1_of t + lam_of t * lam_of t).val := by
          have h1 := hsub_mod (clVecVal k1 h : ECDSAAdd.Fp) ((clVecVal k1 h : ECDSAAdd.Fp) - (X1_of t + lam_of t * lam_of t))
          rw [ZMod.val_natCast_of_lt hk1_lt] at h1; rw [h1]; exact congrArg ZMod.val (by ring)
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setX, clVecVal_castVec _ k1 h h7 hpr07, hstXY_regX _ _ (ZMod.val_lt _), hsub]
        · dsimp only [ph1]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h7 h8 hpr78])
    -- Stage 9: `loadTripleXOpt256` -> `(X2, lam)`, phase = `ph1 ^^ ph2`
    have hS9 := CatHistSim.seq hS8 (fun h8 _ _ => loadTripleXOpt256_sim hk s8 read h8)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (lam_of t).val t)
      (Pout := fun h9 t => ph1 s9 (by omega) h9 t ^^ ph2 s9 (le_refl _) h9 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hr := hAlgRSub t hv
        have hA : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X1_of t + lam_of t * lam_of t).val (lam_of t).val t)), .tripleX, i⟩)) = (txC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.2.2.1]; exact ZMod.val_lt _,
          by rw [hA, hstXY_regX _ _ (ZMod.val_lt _)]; exact hwin_of (txC_of t) (X1_of t + lam_of t * lam_of t) hr.2.1.2.2.2.2.1 hr.1.2.2.2.1⟩)
      (fun h8 h9 t _ hpr89 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hA : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X1_of t + lam_of t * lam_of t).val (lam_of t).val t)), .tripleX, i⟩)) = (txC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setX, hA, hstXY_regX _ _ (ZMod.val_lt _), hsub_mod]
        · dsimp only [ph1, ph2]; rw [hstXY_bits]
          rw [hr_pair_congr (by omega) (by omega) h8 h9 hpr89])
    -- Stage 10: `yBlindWinRSub pointY k2` -> `(X2, k2 - lam)`
    have hS10 := CatHistSim.seq hS9
      (fun h9 hpr09 _ => yBlindWinRSub_sim qWire yWire rsubFK rsubFW ybTmp pointY ybCarry ybCout ybCin ybZpad
        (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len
        (castVec (by omega) k2) hnd_win read h9 (by rw [clVecVal_castVec _ k2 h h9 hpr09]; exact hk2_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val) t)
      (Pout := fun h10 t => ph1 s10 (by omega) h10 t ^^ ph2 s10 (by omega) h10 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h9 _ t hpr09 _ _ hv => by
        have hcl' := hyb_clean _ (hstXY_cl (X2_of t).val (lam_of t).val t hv.1.1)
        have hr := hAlgRSub t hv
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k2 h h9 hpr09, hstXY_regY _ _ (ZMod.val_lt _)]
        have hw0 := hwin_of (clVecVal k2 h : ECDSAAdd.Fp) (lam_of t) hr.2.2.2 hr.1.2.2.2.2.1
        rwa [ZMod.val_natCast_of_lt hk2_lt] at hw0)
      (fun h9 h10 t hpr09 hpr910 _ _ hv => by
        have hsub : (clVecVal k2 h + ECDSAAdd.p - (lam_of t).val) % ECDSAAdd.p = ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val := by
          have h1 := hsub_mod (clVecVal k2 h : ECDSAAdd.Fp) (lam_of t)
          rwa [ZMod.val_natCast_of_lt hk2_lt] at h1
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, clVecVal_castVec _ k2 h h9 hpr09, hstXY_regY _ _ (ZMod.val_lt _), hsub]
        · dsimp only [ph1, ph2]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h9 h10 hpr910, hr_tx_congr (le_refl _) (by omega) h9 h10 hpr910])
    -- Stage 11: `pmMulPhys k` -> `(X2, (k2 - lam) * X2)`
    have hS11 := CatHistSim.seq hS10
      (fun h10 _ _ => compileProgFixed_sim (pmMulPhys k) hmul_nq hmul_ny (pmDivMulPhys_physical k).2 s10 read h10
        (fun st => CleanOutside1355 st ∧ (k = 16 → st 872 = false) ∧ 0 < ECDSAAdd.regValue pointX st ∧ ECDSAAdd.regValue pointX st < ECDSAAdd.p ∧
          0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p ∧
          ECDSAAdd.regValue pointX st % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW ∧
          ECDSAAdd.regValue pointY st % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (ECDSAAdd.regValue pointX st)) ∧
          GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat (ECDSAAdd.regValue pointX st))
            (if ECDSAAdd.regValue pointX st % 2 = 0 then -(ECDSAAdd.regValue pointY st : ECDSAAdd.Fp)
             else (ECDSAAdd.regValue pointY st : ECDSAAdd.Fp)))
        (fun st => setRegVal pointY (((ECDSAAdd.regValue pointY st : ECDSAAdd.Fp) * (ECDSAAdd.regValue pointX st : ECDSAAdd.Fp)).val) st)
        (fun st m ⟨hcl, h872, hx0, hxlt, hy0, hylt, hxw, hyw, he, hp⟩ =>
          pmMulPhys_correct k _ _ hx0 hxlt hy0 hylt (fun _ => hxw) (fun _ => hyw) he hp ⟨false, st⟩ m rfl rfl (cleanOutside_cleanPool810 hcl) h872))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) t)
      (Pout := fun h11 t => ph1 s11 (by omega) h11 t ^^ ph2 s11 (by omega) h11 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, hX2_pos, _, _, _, he2, _, hc2, _, _, _, hgp2, _, _, _, _⟩ := hAlg t hv
        have hcl' := hstXY_cl (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val) t hv.1.1
        have hqy := cleanOutside_qy hcl'
        have hY_pos : 0 < ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t).val :=
          Nat.pos_of_ne_zero (fun h0 => hc2 ((ZMod.val_eq_zero _).mp h0))
        have hr := hAlgRSub t hv
        refine ⟨hqy.1, hqy.2, hcl', hstXY_872 _ _ t hv,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact hX2_pos,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact hY_pos,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact le_of_lt hr.2.1.2.2.2.2.1,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact le_of_lt hr.2.2.2,
          by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact he2,
          by rw [hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val]; exact hgp2⟩)
      (fun h10 h11 t _ hpr1011 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rw [show ((clVecVal k2 h : ECDSAAdd.Fp) - lam_of t) * X2_of t =
              (clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t by ring]
        · dsimp only [ph1, ph2]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h10 h11 hpr1011, hr_tx_congr (by omega) (by omega) h10 h11 hpr1011])
    -- Stage 12: `yBlindMulPostV3 k2` -> `(X2, lam * X2)`
    have hS12 := CatHistSim.seq hS11
      (fun h11 hpr011 _ => yBlindMulPostV3_sim qWire yWire ybCl0 ybCl1 ybCl0_ne_ybCl1 ybFK ybFW pointX ybTmp pointY ybCarry
        ybCout ybCin ybZpad (by decide) (by decide) (by decide) pointX_len ybTmp_len pointY_len ybCarry_len yb_nodup
        (castVec (by omega) k2) read h11 (by rw [clVecVal_castVec _ k2 h h11 hpr011]; exact hk2_lt))
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (X2_of t).val (lam_of t * X2_of t).val t)
      (Pout := fun h12 t => ph1 s12 (by omega) h12 t ^^ ph2 s12 (by omega) h12 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h11 _ t hpr011 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, hgb2, _, _, _⟩ := hAlg t hv
        have hcl' := hyb_clean _ (hstXY_cl (X2_of t).val (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) t hv.1.1)
        refine ⟨hcl'.1, hcl'.2.1, hcl'.2.2.1, hcl'.2.2.2.1, hcl'.2.2.2.2.1, hcl'.2.2.2.2.2.1,
          hcl'.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.1, hcl'.2.2.2.2.2.2.2.2,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _, ?_⟩
        rw [clVecVal_castVec _ k2 h h11 hpr011, hstXY_regY _ _ (ZMod.val_lt _)]
        unfold GoodYBlindMulPostV3; dsimp only [stXY]
        have hh6 := (headChunk6_props pointX pointX_len).2.2
        have ht5 := (tailChunk5_props pointX pointX_len).2.2
        have hmsb_eq : msbVal ((headChunk6 pointX).1 :: (headChunk6 pointX).2)
              (setRegVal pointY (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t)) =
            msbVal ((headChunk6 pointX).1 :: (headChunk6 pointX).2) (setRegVal pointX (X2_of t).val t) := by
          rw [hh6, hh6, hreg_x_setY]
        have htail_eq : msbVal ((tailChunk5 pointX).1 :: (tailChunk5 pointX).2)
              (setRegVal pointY (((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t).val) (setRegVal pointX (X2_of t).val t)) =
            msbVal ((tailChunk5 pointX).1 :: (tailChunk5 pointX).2) (setRegVal pointX (X2_of t).val t) := by
          rw [ht5, ht5, hreg_x_setY]
        have hdisj_mid : ∀ c ∈ splitSigned7_35 ((pointX.drop 6).take 245), ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ pointY := by
          intro c hc u hu huy
          have h1 := ((splitSignedW_chunk_props 7 35 ((pointX.drop 6).take 245) c hc).2 u).trans
            (((List.take_sublist 245 (pointX.drop 6)).trans (List.drop_sublist 6 pointX)).count_le u)
          have h2 := List.count_pos_iff.mpr hu
          have hux := List.count_pos_iff.mp (show 0 < pointX.count u by omega)
          rw [pointX, LowQPeripherals.pointX, List.mem_range'_1] at hux
          rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at huy; omega
        rw [hmsb_eq, htail_eq, hcongr_afterY true (splitSigned7_35 ((pointX.drop 6).take 245)) hdisj_mid]
        exact ⟨hgb2.1, (hcongr_gsc true (splitSigned7_35 ((pointX.drop 6).take 245)) hdisj_mid _ _ _ _).mpr hgb2.2.1, hgb2.2.2⟩)
      (fun h11 h12 t hpr011 hpr1112 _ _ hv => by
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hstXY_setY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _),
              clVecVal_castVec _ k2 h h11 hpr011, hmul_sub_mod]
          rw [show (clVecVal k2 h : ECDSAAdd.Fp) * X2_of t -
              ((clVecVal k2 h : ECDSAAdd.Fp) * X2_of t - lam_of t * X2_of t) = lam_of t * X2_of t by ring]
        · dsimp only [ph1, ph2]; simp only [Bool.xor_false]
          rw [hr_pair_congr (by omega) (by omega) h11 h12 hpr1112, hr_tx_congr (by omega) (by omega) h11 h12 hpr1112])
    -- Stage 13: `loadPairXYClear256` -> `(xR, -yR)`, phase = `(ph1 ^^ ph2) ^^ ph3`
    have hS13 := CatHistSim.seq hS12 (fun h12 _ _ => loadPairXYClear256_sim hk s12 read h12)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (xR_of t).val (negYR_of t).val t)
      (Pout := fun h13 t => (ph1 s13 (by omega) h13 t ^^ ph2 s13 (by omega) h13 t) ^^ ph3 s13 (le_refl _) h13 t)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hr := hAlgRSub t hv
        have hAX : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X2_of t).val (lam_of t * X2_of t).val t)), .x, i⟩)) = (xC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.1, ha.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        have hAY : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X2_of t).val (lam_of t * X2_of t).val t)), .y, i⟩)) = (yC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.1, ha.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regX _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.1]; exact ZMod.val_lt _,
          by rw [hstXY_bits, ha.2.2.2.2.2.2.1]; exact ZMod.val_lt _,
          by rw [hAX, hstXY_regX _ _ (ZMod.val_lt _)]; exact hwin_of (xC_of t) (X2_of t) hr.2.1.2.2.2.2.2.1 hr.1.2.2.2.2.2.1,
          by rw [hAY, hstXY_regY _ _ (ZMod.val_lt _)]; exact hwin_of (yC_of t) (lam_of t * X2_of t) hr.2.1.2.2.2.2.2.2.1 hr.1.2.2.2.2.2.2⟩)
      (fun h12 h13 t _ hpr1213 _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, ha⟩ := hAlg t hv
        have hAX : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X2_of t).val (lam_of t * X2_of t).val t)), .x, i⟩)) = (xC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.1, ha.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        have hAY : boolWordToNat (List.ofFn (fun i : Fin 256 => read ⟨rows1355 k (tableAddressValue (bitsW k) (stXY (X2_of t).val (lam_of t * X2_of t).val t)), .y, i⟩)) = (yC_of t).val := by
          rw [hstXY_bits, ha.2.2.2.2.2.2.1, ha.2.2.2.1, ZMod.val_natCast_of_lt (ZMod.val_lt _)]
        refine ⟨?_, ?_⟩
        · dsimp only
          rw [hAX, hAY, hstXY_regX _ _ (ZMod.val_lt _), hstXY_regY _ _ (ZMod.val_lt _), hstXY_setX, hstXY_setY, hsub_mod, hsub_mod]
        · dsimp only [ph1, ph2, ph3]; rw [hstXY_bits]
          rw [hr_pair_congr (by omega) (by omega) h12 h13 hpr1213, hr_tx_congr (by omega) (by omega) h12 h13 hpr1213])
    -- Stage 14: `fixupBackendV3` cancels ALL 3 `portParity1355` phases (`6,440` ports) to `false`!
    let refs : List (Fin s13) :=
      loadPairXYRefs k s1 s13 (by omega) ++
      loadTripleXOptRefs k s8 s13 (by omega) ++
      loadPairXYRefs k s12 s13 (by omega)
    have hrefs_len : refs.length = 3840 := by simp [refs, loadPairXYRefs_len, loadTripleXOptRefs_len]
    have hS14 := CatHistSim.seq hS13 (fun h13 _ _ => hfix_sim s13 refs hrefs_len h13)
      (Hout := fun _ => True) (Vout := fun _ t => V0 t)
      (Fout := fun _ t => stXY (xR_of t).val (negYR_of t).val t)
      (Pout := fun _ _ => false)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => hstXY_cl _ _ t hv.1.1)
      (fun h13 _ t _ _ _ _ hv => by
        refine ⟨rfl, ?_⟩
        dsimp only [ph1, ph2, ph3]
        rw [hstXY_bits]
        have hcat : portParity1355 (allClearPortsV3 k) (refs.map h13) read (tableAddressValue (bitsW k) t) =
            ((portParity1355 (clearPortsPairXY k) ((loadPairXYRefs k s1 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t) ^^
              portParity1355 (clearPortsTripleXOpt k) ((loadTripleXOptRefs k s8 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t)) ^^
              portParity1355 (clearPortsPairXY k) ((loadPairXYRefs k s12 s13 (by omega)).map h13) read (tableAddressValue (bitsW k) t)) := by
          unfold allClearPortsV3 refs
          simp only [List.map_append]
          rw [portParity1355_append _ _ _ _ (by simp only [List.length_append, List.length_map, clearPortsPairXY_len hk, clearPortsTripleXOpt_len hk, loadPairXYRefs_len, loadTripleXOptRefs_len]),
              portParity1355_append _ _ _ _ (by simp only [List.length_append, List.length_map, clearPortsPairXY_len hk, clearPortsTripleXOpt_len hk, loadPairXYRefs_len, loadTripleXOptRefs_len])]
        rw [hcat, Bool.xor_self])
    -- Stage 15: post-sign `[.X (signW k)] ; lowQCondNegY (signW k) ; [.X (signW k)]` -> `(xR, yFinal)`!
    have hS15_step (h14 : Fin s14 → Bool) :
        CatHistSim yWire read
          (((Straight.gate (n := 2 ^ k) (start := s14) (.literal (.X (signW k))) .done).append
            (compileProgFixed (lowQCondNegY (signW k)) s14)).append
            (.gate (.literal (.X (signW k))) .done)) h14
          (fun _ => True)
          (fun _ st => CleanOutside1355 st ∧ 0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p ∧
            (st (signW k) = false → ECDSAAdd.regValue pointY st % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW))
          (fun _ st =>
            let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY st : ECDSAAdd.Fp)
            setRegVal pointY (if st (signW k) then Y.val else (-Y).val) st)
          (fun _ _ => false) := by
      have hsy_ne : yWire ∉ gateWires (.X (signW k)) := by
        simp only [gateWires, List.mem_singleton, yWire, signW]
        intro he; change (1 : Nat) = 855 + k at he; rcases hk with rfl | rfl <;> omega
      have hX1 := CatHistSim.ofLitGate yWire (.X (signW k)) hsy_ne read h14
        (fun st => upd st (signW k) (!st (signW k))) (fun _ => false) (fun _ => True)
        (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul])
      have h12 := CatHistSim.seq hX1 (fun h14' _ _ => hnegY_sim s14 h14')
        (Hout := fun _ => True)
        (Vout := fun _ st => CleanOutside1355 st ∧ 0 < ECDSAAdd.regValue pointY st ∧ ECDSAAdd.regValue pointY st < ECDSAAdd.p ∧
          (st (signW k) = false → ECDSAAdd.regValue pointY st % 2 ^ negFW + YBlinding.cNat ≤ 2 ^ negFW))
        (Fout := fun _ st =>
          let st1 := upd st (signW k) (!st (signW k))
          let Y : ECDSAAdd.Fp := (ECDSAAdd.regValue pointY st1 : ECDSAAdd.Fp)
          setRegVal pointY (if st1 (signW k) then (-Y).val else Y.val) st1)
        (Pout := fun _ _ => false)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
        (fun _ _ st _ _ _ ⟨hcl, hy0, hylt, hyw⟩ => by
          have hcl' : CleanOutside1355 (upd st (signW k) (!st (signW k))) := fun w h1 h2 h3 => by
            rw [upd, if_neg (fun e => h3 (by subst e; exact hsign))]; exact hcl w h1 h2 h3
          have hry' : ECDSAAdd.regValue pointY (upd st (signW k) (!st (signW k))) = ECDSAAdd.regValue pointY st :=
            ECDSAAdd.Arithmetic.regValue_congr pointY _ _ (fun w hw => by
              rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw
              rw [upd, if_neg (fun he => by subst he; dsimp only [signW] at hw; rcases hk with rfl | rfl <;> omega)])
          refine ⟨hcl', hry'.symm ▸ hy0, hry'.symm ▸ hylt, fun hs => ?_⟩
          have hsf : st (signW k) = false := by simp [upd] at hs; exact hs
          rw [hry']; exact hyw hsf)
        (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
      refine CatHistSim.seq h12 (fun h15 _ _ => CatHistSim.ofLitGate yWire (.X (signW k)) hsy_ne read h15
          (fun st => upd st (signW k) (!st (signW k))) (fun _ => false) (fun _ => True)
          (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
        (Pout := fun _ _ => false)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
        (fun _ _ st _ _ _ _ _ => ?_)
      have hry' : ECDSAAdd.regValue pointY (upd st (signW k) (!st (signW k))) = ECDSAAdd.regValue pointY st :=
        ECDSAAdd.Arithmetic.regValue_congr pointY _ _ (fun w hw => by
          rw [pointY, LowQPeripherals.pointY, List.mem_range'_1] at hw
          rw [upd, if_neg (fun he => by subst he; dsimp only [signW] at hw; rcases hk with rfl | rfl <;> omega)])
      have hsn_ny : signW k ∉ pointY := by
        rw [pointY, LowQPeripherals.pointY, List.mem_range'_1]; simp only [signW]; rcases hk with rfl | rfl <;> omega
      refine ⟨?_, rfl⟩
      dsimp only
      rw [hry']
      have hst1_s : upd st (signW k) (!st (signW k)) (signW k) = !st (signW k) := by simp [upd]
      rw [hst1_s]
      funext w
      by_cases hws : w = signW k
      · subst hws
        rw [upd, if_pos rfl, setRegVal_outside pointY _ _ (signW k) hsn_ny, hst1_s, Bool.not_not,
          setRegVal_outside pointY _ st (signW k) hsn_ny]
      · rw [upd, if_neg hws]
        by_cases hwy : w ∈ pointY
        · cases st (signW k) <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
            exact setRegVal_mem_indep pointY _ _ st w hwy
        · rw [setRegVal_outside pointY _ _ w hwy, setRegVal_outside pointY _ st w hwy, upd, if_neg hws]
    unfold bodyDet1355
    refine CatHistSim.castEnd _ (CatHistSim.seq hS14 (fun h14 _ _ => hS15_step h14)
      (Hout := fun _ => True)
      (Vout := fun _ t => V0 t)
      (Fout := fun _ t =>
        let a := tableAddressValue (bitsW k) t
        let C := constantPoint Q (coeffs (rows1355 k a))
        let P := match pointStateCoordinates t with
          | (true, _, _) => (0 : Point)
          | (false, x, y) =>
            if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
        let R := if t (signW k) then P - C else P + C
        phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState))
      (Pout := fun _ _ => false)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun _ _ t _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, hnegYR_pos, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hAlg t hv
        exact ⟨hstXY_cl _ _ t hv.1.1, by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact hnegYR_pos,
          by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact ZMod.val_lt _,
          fun _ => by rw [hstXY_regY _ _ (ZMod.val_lt _)]; exact le_of_lt (hAlgRSub t hv).2.1.2.2.2.2.2.2.1⟩)
      (fun _ _ t _ _ _ _ hv => by
        obtain ⟨xP, yP, xC, yC, hP, hC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, hfin, ht_eq, hC_eq⟩ := hAlg t hv
        refine ⟨?_, rfl⟩
        dsimp only
        rw [hstXY_setY, hstXY_sign, hstXY_regY _ _ (ZMod.val_lt _), ZMod.natCast_zmod_val]
        have hyfin_eq : (if t (signW k) then (negYR_of t).val else (-(negYR_of t)).val) = (yFinal_of t).val := by
          dsimp only [yFinal_of]; split_ifs <;> rfl
        rw [hyfin_eq]
        have hpsc : pointStateCoordinates t = fig14PointEncoding (WeierstrassCurve.Affine.Point.some hP) := by
          have hbank_disj_pt : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
            rw [bankW, List.mem_range'_1] at hw
            simp [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_range'_1] at hm
            rcases hm with h1 | h1 | h1
            · rcases hk with rfl | rfl <;> omega
            · rcases hk with rfl | rfl <;> omega
            · subst h1; rcases hk with rfl | rfl <;> omega
          have hread_pt : ∀ w ∈ pointLogicalWires, t w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := fun w hw => by
            rw [ht_eq]
            exact phaseWordState_frame (bankW k) _ _ w (fun hb => hbank_disj_pt w hb hw)
          have hx : wireValues (List.range' 263 256) t = wireValues (List.range' 263 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) :=
            List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionX, hw]))
          have hy : wireValues (List.range' 580 256) t = wireValues (List.range' 580 256) (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) :=
            List.map_congr_left (fun w hw => hread_pt w (by simp [pointLogicalWires, pointCorrectionYInf, hw]))
          have h8 : t 838 = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState 838 :=
            hread_pt 838 (by simp [pointLogicalWires, pointCorrectionYInf])
          have hpt_eq : pointStateCoordinates t = pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) := by
            simp only [pointStateCoordinates, hx, hy, h8]
          exact hpt_eq.trans (pointWrite_coordinates (WeierstrassCurve.Affine.Point.some hP) zeroBasisState)
        rw [hpsc, hC_eq]
        simp only [fig14PointEncoding, hP, ↓reduceDIte]
        exact hfin))
  · -- Vacuous case (`k1, k2` not both `< p`): `V` is always `False`!
    obtain ⟨cs, hlen, hsum⟩ := zero_unit_weights ((bodyDet1355 k hk s0 k1 k2).instantiate read h).run
      (straight_run_nonempty _ read h)
    refine ⟨cs, ?_, hsum⟩
    refine List.forall₂_iff_get.mpr ⟨hlen.symm, fun idx h1 h2 => ?_⟩
    refine ⟨straight_branch_history_len _ read h _ (List.getElem_mem h1), fun _ => trivial, fun t ⟨_, hco⟩ => ?_⟩
    exact absurd ⟨hco.1, hco.2.1⟩ hcoins_lt

/-- Per-window base coin failure fraction (`A1_base + A2_base`, independent of denominator late-tick tail). -/
noncomputable def coinBaseFrac : ℝ := 29705467 / 1000000000000

/-- Per-tick late `pmDiv` failure weight (in ppb = `10^-9`) for `t ∈ [414..438]`. -/
def lateDivWeightPPB (t : Nat) : Nat :=
  match t with
  | 414 => 34
  | 415 => 56
  | 416 => 112
  | 417 => 135
  | 418 => 224
  | 419 => 388
  | 420 => 537
  | 421 => 895
  | 422 => 1073
  | 423 => 1073
  | 424 => 1431
  | 425 => 2146
  | 426 => 2146
  | 427 => 3577
  | 428 => 6438
  | 429 => 6438
  | 430 => 12160
  | 431 => 12160
  | 432 => 23604
  | 433 => 46492
  | 434 => 46492
  | 435 => 92269
  | 436 => 183821
  | 437 => 183821
  | 438 => 366927
  | _ => 0

/-- Per-tick late `pmMul` failure weight (in ppb = `10^-9`) for `t ∈ [414..438]`. -/
def lateMulWeightPPB (t : Nat) : Nat :=
  match t with
  | 414 => 30
  | 415 => 60
  | 416 => 120
  | 417 => 120
  | 418 => 239
  | 419 => 358
  | 420 => 477
  | 421 => 954
  | 422 => 954
  | 423 => 1908
  | 424 => 3815
  | 425 => 3815
  | 426 => 7630
  | 427 => 15259
  | 428 => 15259
  | 429 => 30518
  | 430 => 30518
  | 431 => 61036
  | 432 => 122071
  | 433 => 122071
  | 434 => 244141
  | 435 => 488282
  | 436 => 488282
  | 437 => 976563
  | 438 => 1953126
  | _ => 0

private theorem lateDivWeightPPB_sound :
    ∀ t ∈ List.range' 414 25,
      pmDivTickBadBound (pmDivTickCK pmCK t) (pmDivTickFK pmDivFK t) (pmDivTickFW pmFW t) * 1000000000 ≤
        2 ^ 256 * lateDivWeightPPB t := by
  decide +kernel

private theorem lateMulWeightPPB_sound :
    ∀ t ∈ List.range' 414 25,
      pmMulTickBadBound (pmMulTickCK pmCK t) (pmMulTickFK pmMulFK t) (pmMulTickFW pmFW t) * 1000000000 ≤
        2 ^ 256 * lateMulWeightPPB t := by
  decide +kernel

/-- Late-tick (`t ∈ [414..438]`) graduated `pmDiv` failure weight for denominator `x`. -/
noncomputable def lateDenomWeightDiv (x : Nat) : ℝ :=
  ((List.range' 414 25).map (fun t =>
    if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init (oddLiftNat x) ECDSAAdd.p)).u = 0 then (0 : ℝ)
    else (lateDivWeightPPB t : ℝ) / 1000000000)).sum

/-- Late-tick (`t ∈ [414..438]`) graduated `pmMul` failure weight for denominator `x`. -/
noncomputable def lateDenomWeightMul (x : Nat) : ℝ :=
  ((List.range' 414 25).map (fun t =>
    if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init (oddLiftNat x) ECDSAAdd.p)).u = 0 then (0 : ℝ)
    else (lateMulWeightPPB t : ℝ) / 1000000000)).sum

theorem lateDenomWeightDiv_nonneg (x : Nat) : 0 ≤ lateDenomWeightDiv x := by
  unfold lateDenomWeightDiv
  apply List.sum_nonneg
  intro r hr
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
  split_ifs <;> positivity

theorem lateDenomWeightMul_nonneg (x : Nat) : 0 ≤ lateDenomWeightMul x := by
  unfold lateDenomWeightMul
  apply List.sum_nonneg
  intro r hr
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
  split_ifs <;> positivity

/-- State-dependent coin-failure fraction bound for `bodyDet1355` (base + asymmetric late-tick PM gates). -/
noncomputable def coinBadFrac1355 (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s : BasisState) : ℝ :=
  coinBaseFrac +
  match pointStateCoordinates s, constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) s))) with
  | (false, xP, yP), .some (x := xC) (y := yC) _ =>
      let yP' : ShorECDLP.Fp := if s (signW k) then -yP else yP
      if xP = xC then 0
      else
        lateDenomWeightDiv (xC - xP).val +
        (if Secp256k1.genericX xP yP' xC yC = xC then 0
         else lateDenomWeightMul (xC - Secp256k1.genericX xP yP' xC yC).val)
  | _, _ => 0

theorem coinBadFrac1355_nonneg (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s : BasisState) :
    0 ≤ coinBadFrac1355 k coeffs Q s := by
  unfold coinBadFrac1355 coinBaseFrac
  refine add_nonneg (by norm_num) ?_
  cases pointStateCoordinates s with
  | mk inf xy =>
    cases inf
    · cases constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) s))) with
      | zero => exact le_rfl
      | some hC =>
        dsimp only; split_ifs
        all_goals first
          | exact le_rfl
          | exact add_nonneg (lateDenomWeightDiv_nonneg _) le_rfl
          | exact add_nonneg (lateDenomWeightDiv_nonneg _) (lateDenomWeightMul_nonneg _)
    · exact le_rfl

private theorem pmDivWalkLateBound_le_lateDenomWeightDiv (x : Nat) :
    (pmDivWalkLateBound (oddLiftNat x) : ℝ) ≤ (2 : ℝ) ^ 256 * lateDenomWeightDiv x := by
  unfold pmDivWalkLateBound lateDenomWeightDiv
  have haux : ∀ (ts : List Nat),
      (∀ t ∈ ts, pmDivTickBadBound (pmDivTickCK pmCK t) (pmDivTickFK pmDivFK t) (pmDivTickFW pmFW t) * 1000000000 ≤
        2 ^ 256 * lateDivWeightPPB t) →
      (((ts.map (fun t =>
        if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init (oddLiftNat x) ECDSAAdd.p)).u = 0 then 0
        else pmDivTickBadBound (pmDivTickCK pmCK t) (pmDivTickFK pmDivFK t) (pmDivTickFW pmFW t))).sum : Nat) : ℝ) ≤
      (2 : ℝ) ^ 256 * (ts.map (fun t =>
        if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init (oddLiftNat x) ECDSAAdd.p)).u = 0 then (0 : ℝ)
        else (lateDivWeightPPB t : ℝ) / 1000000000)).sum := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
      refine add_le_add ?_ (ih (fun u hu => hts u (List.mem_cons_of_mem _ hu)))
      split_ifs
      · simp
      · have hle := hts t List.mem_cons_self
        have hr : (pmDivTickBadBound (pmDivTickCK pmCK t) (pmDivTickFK pmDivFK t) (pmDivTickFW pmFW t) : ℝ) * 1000000000 ≤
            (2 : ℝ) ^ 256 * (lateDivWeightPPB t : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hle
        rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)]
        exact hr
  exact haux _ lateDivWeightPPB_sound

private theorem pmMulWalkLateBound_le_lateDenomWeightMul (x : Nat) :
    (pmMulWalkLateBound (oddLiftNat x) : ℝ) ≤ (2 : ℝ) ^ 256 * lateDenomWeightMul x := by
  unfold pmMulWalkLateBound lateDenomWeightMul
  have haux : ∀ (ts : List Nat),
      (∀ t ∈ ts, pmMulTickBadBound (pmMulTickCK pmCK t) (pmMulTickFK pmMulFK t) (pmMulTickFW pmFW t) * 1000000000 ≤
        2 ^ 256 * lateMulWeightPPB t) →
      (((ts.map (fun t =>
        if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init (oddLiftNat x) ECDSAAdd.p)).u = 0 then 0
        else pmMulTickBadBound (pmMulTickCK pmCK t) (pmMulTickFK pmMulFK t) (pmMulTickFW pmFW t))).sum : Nat) : ℝ) ≤
      (2 : ℝ) ^ 256 * (ts.map (fun t =>
        if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init (oddLiftNat x) ECDSAAdd.p)).u = 0 then (0 : ℝ)
        else (lateMulWeightPPB t : ℝ) / 1000000000)).sum := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
      refine add_le_add ?_ (ih (fun u hu => hts u (List.mem_cons_of_mem _ hu)))
      split_ifs
      · simp
      · have hle := hts t List.mem_cons_self
        have hr : (pmMulTickBadBound (pmMulTickCK pmCK t) (pmMulTickFK pmMulFK t) (pmMulTickFW pmFW t) : ℝ) * 1000000000 ≤
            (2 : ℝ) ^ 256 * (lateMulWeightPPB t : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hle
        rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)]
        exact hr
  exact haux _ lateMulWeightPPB_sound

/-- Exact state-dependent coin-failure fraction bound over uniform `512`-bit coin strings `c ∈ fourierOutcomes 512`. -/
theorem goodCoins1355_avg_le (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (s : BasisState) (hdet : GoodDet1355 k coeffs Q s) :
    ((fourierOutcomes 512).map (fun c =>
      let k1 := boolWordToNat (c.take 256)
      let k2 := boolWordToNat (c.drop 256)
      if GoodCoins1355 k coeffs Q k1 k2 s then (0 : ℝ) else 1)).sum ≤
      (2 ^ 512 : ℝ) * coinBadFrac1355 k coeffs Q s := by
  classical
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  obtain ⟨hcl, P, ht_eq, hgp⟩ := hdet
  cases P with
  | zero => exfalso; have := hgp.1; cases hs : s (signW k) <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, neg_zero] at this <;> exact this rfl
  | @some xP yP hP =>
    cases hC_eq : constantPoint Q (coeffs (rows1355 k (tableAddressValue (bitsW k) s))) with
    | zero => exfalso; exact hgp.2.1 hC_eq
    | @some xC yC hC =>
      let yP' : ShorECDLP.Fp := if s (signW k) then -yP else yP
      let X1 : ECDSAAdd.Fp := ((xC - xP).val : ECDSAAdd.Fp)
      let Y1 : ECDSAAdd.Fp := ((yC - yP').val : ECDSAAdd.Fp)
      let lam : ECDSAAdd.Fp := Y1 / X1
      let X2 : ECDSAAdd.Fp := ((xC - Secp256k1.genericX xP yP' xC yC).val : ECDSAAdd.Fp)
      have hP'_ns : curve.toAffine.Nonsingular xP yP' := by
        dsimp only [yP']; cases s (signW k); exact hP
        simpa [WeierstrassCurve.Affine.negY, curve] using (curve.toAffine.nonsingular_neg _ _).mpr hP
      have hP'_eq : (if s (signW k) then -(WeierstrassCurve.Affine.Point.some hP) else WeierstrassCurve.Affine.Point.some hP) = WeierstrassCurve.Affine.Point.some hP'_ns := by
        cases hs : s (signW k)
        · simp [yP', hs]
        · simp [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.negY, curve, yP', hs]
      have hxP_ne_xC : xP ≠ xC := by
        intro hxe
        have heq1 : yP' ^ 2 = xP ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hP'_ns.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        rw [hxe] at heq1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
        · apply hgp.2.2.1; rw [hP'_eq, hC_eq]; simp [WeierstrassCurve.Affine.Point.some.injEq, hxe, hy1]
        · apply hgp.2.2.2.1; rw [hP'_eq, hC_eq, WeierstrassCurve.Affine.Point.neg_some]
          simp [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, hxe, hy2]
      have hns_sum := curve.toAffine.nonsingular_add hP'_ns hC (fun hxy => hxP_ne_xC hxy.1)
      have hsum_eq : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hns_sum :=
        WeierstrassCurve.Affine.Point.add_of_X_ne hxP_ne_xC
      have haddX_eq : curve.toAffine.addX xP xC (curve.toAffine.slope xP xC yP' yC) =
          Secp256k1.genericX xP yP' xC yC := by
        rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
        unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
        simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
        have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
        have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
        field_simp [hne1, hne2]; ring
      have haddY_eq : curve.toAffine.addY xP xC yP' (curve.toAffine.slope xP xC yP' yC) =
          Secp256k1.genericY xP yP' xC yC := by
        rw [curve.toAffine.slope_of_X_ne hxP_ne_xC]
        unfold Secp256k1.genericY Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
          curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
        have hne1 : xP - xC ≠ 0 := sub_ne_zero.mpr hxP_ne_xC
        have hne2 : xC - xP ≠ 0 := sub_ne_zero.mpr hxP_ne_xC.symm
        field_simp [hne1, hne2]; ring
      have hnsR : curve.toAffine.Nonsingular (Secp256k1.genericX xP yP' xC yC) (Secp256k1.genericY xP yP' xC yC) := by
        rw [← haddX_eq, ← haddY_eq]; exact hns_sum
      have hxR_ne_xC : Secp256k1.genericX xP yP' xC yC ≠ xC := by
        intro hxe
        have heq1 : (Secp256k1.genericY xP yP' xC yC) ^ 2 = (Secp256k1.genericX xP yP' xC yC) ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hnsR.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        have heq2 : yC ^ 2 = xC ^ 3 + 7 := by
          have h1 := (curve.toAffine.equation_iff _ _).mp hC.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1; exact h1
        rw [hxe] at heq1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
        · apply hgp.1
          have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = WeierstrassCurve.Affine.Point.some hC := by
            rw [hsum_eq]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy1⟩
          rw [hP'_eq]; exact add_right_cancel (hs.trans (zero_add _).symm)
        · apply hgp.2.2.2.2.1
          have hs : WeierstrassCurve.Affine.Point.some hP'_ns + WeierstrassCurve.Affine.Point.some hC = -(WeierstrassCurve.Affine.Point.some hC) := by
            rw [hsum_eq, WeierstrassCurve.Affine.Point.neg_some]
            simp only [WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
              Nat.cast_zero, zero_mul, sub_zero]
            exact ⟨haddX_eq.trans hxe, haddY_eq.trans hy2⟩
          rw [hP'_eq, hC_eq]; have := eq_sub_of_add_eq hs; simpa [sub_eq_add_neg, neg_add] using this
      have hX1_nz : X1 ≠ 0 := by
        intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (ZMod.val_lt _), ZMod.val_zero] at hv
        exact hxP_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv))
      have hX2_nz : X2 ≠ 0 := by
        intro h0; have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (ZMod.val_lt _), ZMod.val_zero] at hv
        exact hxR_ne_xC.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv))
      have hX1_pos : 0 < X1.val := Nat.pos_of_ne_zero (fun h0 => hX1_nz ((ZMod.val_eq_zero _).mp h0))
      have hX2_pos : 0 < X2.val := Nat.pos_of_ne_zero (fun h0 => hX2_nz ((ZMod.val_eq_zero _).mp h0))
      -- Decompose `GoodCoins1355` into `Good1 k1 ∧ Good2 k2` over `Fin (2^256)`!
      let Good1 (k1 : Fin (2 ^ 256)) : Prop :=
        k1.val < ECDSAAdd.p ∧
        ((k1.val : ECDSAAdd.Fp) * X1 - Y1) ≠ 0 ∧
        GoodYBlindDivPreV4 ybFK ybFW pointX k1.val Y1.val (setRegVal pointX X1.val s) ∧
        GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat X1.val) ((k1.val : ECDSAAdd.Fp) - lam) ∧
        GoodSqcStrkOpt sqcG lam.val ((k1.val : ECDSAAdd.Fp) - X1) ∧
        (GoodRSubTop ((k1.val : ECDSAAdd.Fp) - lam) ∧
         GoodRSubFold ((k1.val : ECDSAAdd.Fp) - X1) ∧
         GoodRSubTop ((k1.val : ECDSAAdd.Fp) - (X1 + lam * lam)) ∧
         GoodRSubFold ((k1.val : ECDSAAdd.Fp) * X1 - Y1))
      let Good2 (k2 : Fin (2 ^ 256)) : Prop :=
        k2.val < ECDSAAdd.p ∧
        ((k2.val : ECDSAAdd.Fp) - lam) ≠ 0 ∧
        GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat X2.val)
          (if X2.val % 2 = 0 then -((k2.val : ECDSAAdd.Fp) - lam) else ((k2.val : ECDSAAdd.Fp) - lam)) ∧
        GoodYBlindMulPostV3 ybFK ybFW pointX k2.val
          (((k2.val : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val s) ∧
        GoodRSubFold ((k2.val : ECDSAAdd.Fp) - lam)
      have hGood_of (k1 k2 : Fin (2 ^ 256)) (h1 : Good1 k1) (h2 : Good2 k2) :
          GoodCoins1355 k coeffs Q k1.val k2.val s := by
        refine ⟨h1.1, h2.1, fun xP2 yP2 xC2 yC2 hP2 hC2 hs2 hC2_eq => ?_⟩
        have hP_eq : (WeierstrassCurve.Affine.Point.some hP2 : Point) = WeierstrassCurve.Affine.Point.some hP := by
          have heq := hs2.symm.trans ht_eq
          have hpt : pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP2) zeroBasisState) =
              pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) := by
            have hbd : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
              rw [bankW, List.mem_range'_1] at hw
              simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hm
              rcases hm with h | h | rfl <;> omega
            have hfr (w : Wire) (hw : w ∈ pointLogicalWires) :
                pointWrite (WeierstrassCurve.Affine.Point.some hP2) zeroBasisState w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := by
              have h1 := congrFun heq w
              rwa [phaseWordState_frame (bankW k) _ _ w (fun hb => hbd w hb hw),
                   phaseWordState_frame (bankW k) _ _ w (fun hb => hbd w hb hw)] at h1
            simp only [pointStateCoordinates,
              show wireValues (List.range' 263 256) _ = wireValues (List.range' 263 256) _ from
                List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionX, hw])),
              show wireValues (List.range' 580 256) _ = wireValues (List.range' 580 256) _ from
                List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionYInf, hw])),
              hfr 838 (by simp [pointLogicalWires, pointCorrectionYInf])]
          rw [pointWrite_coordinates, pointWrite_coordinates] at hpt
          simp only [fig14PointEncoding, Prod.mk.injEq] at hpt
          simp only [WeierstrassCurve.Affine.Point.some.injEq, hpt.2.1, hpt.2.2, and_self]
        have hC_eq' : (WeierstrassCurve.Affine.Point.some hC2 : Point) = WeierstrassCurve.Affine.Point.some hC := hC2_eq.symm.trans hC_eq
        cases hP_eq; cases hC_eq'
        exact ⟨h1.2.1, h2.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2.2.2.1, h2.2.2.2.1, h1.2.2.2.2.2, h2.2.2.2.2⟩
      have hregX1 : ECDSAAdd.regValue pointX (setRegVal pointX X1.val s) = X1.val := by
        rw [setRegVal_regValue pointX List.nodup_range', pointX_len, Nat.mod_eq_of_lt (X1.val_lt.trans p_lt_two256)]
      have hregX2 : ECDSAAdd.regValue pointX (setRegVal pointX X2.val s) = X2.val := by
        rw [setRegVal_regValue pointX List.nodup_range', pointX_len, Nat.mod_eq_of_lt (X2.val_lt.trans p_lt_two256)]
      have hodd1 := oddLiftNat_odd hX1_pos X1.val_lt
      have hodd2 := oddLiftNat_odd hX2_pos X2.val_lt
      have hrsub_top_card : ∀ (c0 : ECDSAAdd.Fp),
          (Finset.univ.filter (fun kv : Fin (2 ^ 256) =>
            kv.val < ECDSAAdd.p ∧ ¬ GoodRSubTop ((kv.val : ECDSAAdd.Fp) - c0))).card ≤ 2 ^ (256 - rsubFK) := by
        intro c0
        have hp_ge : 2 ^ (256 - rsubFK) ≤ ECDSAAdd.p := by unfold rsubFK; decide
        let T := Finset.univ.filter (fun kv : Fin (2 ^ 256) =>
          kv.val < ECDSAAdd.p ∧ ¬ GoodRSubTop ((kv.val : ECDSAAdd.Fp) - c0))
        have hmaps : Set.MapsTo (fun kv : Fin (2 ^ 256) => ((kv.val : ECDSAAdd.Fp) - c0).val)
            (T : Set (Fin (2 ^ 256)))
            (Finset.Ico (ECDSAAdd.p - 2 ^ (256 - rsubFK)) ECDSAAdd.p : Set Nat) := by
          intro kv hkv
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and, GoodRSubTop, Finset.mem_Ico] at hkv ⊢
          have hlt := ZMod.val_lt ((kv.val : ECDSAAdd.Fp) - c0)
          omega
        have hinj : Set.InjOn (fun kv : Fin (2 ^ 256) => ((kv.val : ECDSAAdd.Fp) - c0).val) (T : Set (Fin (2 ^ 256))) := by
          intro a ha b hb heq
          dsimp only at heq
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hfp : ((a.val : ECDSAAdd.Fp) - c0) = ((b.val : ECDSAAdd.Fp) - c0) := by
            rw [← ZMod.natCast_zmod_val ((a.val : ECDSAAdd.Fp) - c0),
                ← ZMod.natCast_zmod_val ((b.val : ECDSAAdd.Fp) - c0), heq]
          have h1 := congrArg ZMod.val (sub_left_inj.mp hfp)
          rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h1; exact Fin.ext h1
        exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (by rw [Nat.card_Ico, Nat.sub_sub_self hp_ge])
      have hrsub_fold_card : ∀ (c0 : ECDSAAdd.Fp),
          (Finset.univ.filter (fun kv : Fin (2 ^ 256) =>
            kv.val < ECDSAAdd.p ∧ ¬ GoodRSubFold ((kv.val : ECDSAAdd.Fp) - c0))).card ≤ cNat * 2 ^ (256 - rsubFW) := by
        intro c0
        let T := Finset.univ.filter (fun kv : Fin (2 ^ 256) =>
          kv.val < ECDSAAdd.p ∧ ¬ GoodRSubFold ((kv.val : ECDSAAdd.Fp) - c0))
        let R : Finset (Nat × Nat) := Finset.range (2 ^ (256 - rsubFW)) ×ˢ Finset.range cNat
        let g' : Fin (2 ^ 256) → Nat × Nat := fun kv =>
          let z := ((kv.val : ECDSAAdd.Fp) - c0).val
          (z / 2 ^ rsubFW, 2 ^ rsubFW - 1 - z % 2 ^ rsubFW)
        have hmaps : Set.MapsTo g' (T : Set (Fin (2 ^ 256))) (R : Set (Nat × Nat)) := by
          intro kv hkv
          simp only [Finset.mem_coe, T, R, Finset.mem_filter, Finset.mem_univ, true_and, GoodRSubFold,
            Finset.mem_product, Finset.mem_range, g'] at hkv ⊢
          have hz : ((kv.val : ECDSAAdd.Fp) - c0).val < 2 ^ 256 := (ZMod.val_lt _).trans p_lt_two256
          have hpow : 2 ^ rsubFW * 2 ^ (256 - rsubFW) = 2 ^ 256 := by rw [← pow_add]; congr 1
          have hmod := Nat.mod_lt ((kv.val : ECDSAAdd.Fp) - c0).val (Nat.two_pow_pos rsubFW)
          have hge : 2 ^ rsubFW ≤ ((kv.val : ECDSAAdd.Fp) - c0).val % 2 ^ rsubFW + cNat := Nat.le_of_not_lt hkv.2
          exact ⟨Nat.div_lt_of_lt_mul (hpow.symm ▸ hz), by omega⟩
        have hinj : Set.InjOn g' (T : Set (Fin (2 ^ 256))) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and, GoodRSubFold, g'] at ha hb heq
          have hpair := Prod.mk.inj heq
          have hq := hpair.1
          have ha_lt := Nat.mod_lt ((a.val : ECDSAAdd.Fp) - c0).val (Nat.two_pow_pos rsubFW)
          have hb_lt := Nat.mod_lt ((b.val : ECDSAAdd.Fp) - c0).val (Nat.two_pow_pos rsubFW)
          have hr : ((a.val : ECDSAAdd.Fp) - c0).val % 2 ^ rsubFW = ((b.val : ECDSAAdd.Fp) - c0).val % 2 ^ rsubFW := by
            have := hpair.2; omega
          have hz_eq : ((a.val : ECDSAAdd.Fp) - c0).val = ((b.val : ECDSAAdd.Fp) - c0).val := by
            rw [← Nat.div_add_mod ((a.val : ECDSAAdd.Fp) - c0).val (2 ^ rsubFW),
                ← Nat.div_add_mod ((b.val : ECDSAAdd.Fp) - c0).val (2 ^ rsubFW), hq, hr]
          have hfp : ((a.val : ECDSAAdd.Fp) - c0) = ((b.val : ECDSAAdd.Fp) - c0) := by
            rw [← ZMod.natCast_zmod_val ((a.val : ECDSAAdd.Fp) - c0),
                ← ZMod.natCast_zmod_val ((b.val : ECDSAAdd.Fp) - c0), hz_eq]
          have h1 := congrArg ZMod.val (sub_left_inj.mp hfp)
          rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h1; exact Fin.ext h1
        have hle := Finset.card_le_card_of_injOn g' hmaps hinj
        dsimp only [R] at hle
        rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm] at hle
        exact hle
      let A1_base : Nat := (cNat + cNat * 2 ^ (256 - ybFW) + 36 * (2 * cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
          1 +
          (3 * cNat * 2 ^ 196 + pmTermBadBoundDiv + 412 * pmDivTickBadBound pmCK pmDivFK (pmFW - 1)) +
          142 * 2 ^ (256 - sqcG) +
          (2 ^ (256 - rsubFK) + cNat * 2 ^ (256 - rsubFW) + 2 ^ (256 - rsubFK) + cNat * 2 ^ (256 - rsubFW))
      let A2_base : Nat := (cNat + 2 ^ (256 - ybFK) + 36 * (2 * cNat + cNat * 2 ^ (256 - ybFW) + 2 ^ (256 - ybFK))) +
          1 +
          (3 * cNat * 2 ^ 196 + 412 * pmMulTickBadBound pmCK pmMulFK pmFW) +
          cNat * 2 ^ (256 - rsubFW)
      let A1 : Nat := A1_base + pmDivWalkLateBound (oddLiftNat X1.val)
      let A2 : Nat := A2_base + pmMulWalkLateBound (oddLiftNat X2.val)
      have hgp_yb := (hgp.2.2.2.2.2 xP yP' xC yC hP'_ns hC hP'_eq hC_eq).2.2.2
      have hBad1_le : (Finset.univ.filter (fun k1 : Fin (2 ^ 256) => ¬ Good1 k1)).card ≤ A1 := by
        let S_yb := Finset.univ.filter (fun k1 : Fin (2 ^ 256) =>
          ¬ (k1.val < ECDSAAdd.p ∧ GoodYBlindDivPreV4 ybFK ybFW pointX k1.val Y1.val (setRegVal pointX X1.val s)))
        let S_nz := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ((k1.val : ECDSAAdd.Fp) * X1 - Y1) = 0)
        let S_pm := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ¬ GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat X1.val) ((k1.val : ECDSAAdd.Fp) - lam))
        let S_sq := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ¬ GoodSqcStrkOpt sqcG lam.val ((k1.val : ECDSAAdd.Fp) - X1))
        let S_r1 := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ¬ GoodRSubTop ((k1.val : ECDSAAdd.Fp) - lam))
        let S_r2 := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ¬ GoodRSubFold ((k1.val : ECDSAAdd.Fp) - X1))
        let S_r3 := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ¬ GoodRSubTop ((k1.val : ECDSAAdd.Fp) - (X1 + lam * lam)))
        let S_r4 := Finset.univ.filter (fun k1 : Fin (2 ^ 256) => k1.val < ECDSAAdd.p ∧ ¬ GoodRSubFold ((k1.val : ECDSAAdd.Fp) * X1 - Y1))
        have hsub : Finset.univ.filter (fun k1 : Fin (2 ^ 256) => ¬ Good1 k1) ⊆
            ((((S_yb ∪ S_nz) ∪ S_pm) ∪ S_sq) ∪ (((S_r1 ∪ S_r2) ∪ S_r3) ∪ S_r4)) := by
          intro k1 hk1; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            S_yb, S_nz, S_pm, S_sq, S_r1, S_r2, S_r3, S_r4, Good1] at hk1 ⊢
          by_cases h1 : k1.val < ECDSAAdd.p ∧ GoodYBlindDivPreV4 ybFK ybFW pointX k1.val Y1.val (setRegVal pointX X1.val s)
          · by_cases h2 : ((k1.val : ECDSAAdd.Fp) * X1 - Y1) = 0
            · left; left; left; right; exact ⟨h1.1, h2⟩
            · by_cases h3 : GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat X1.val) ((k1.val : ECDSAAdd.Fp) - lam)
              · by_cases h4 : GoodSqcStrkOpt sqcG lam.val ((k1.val : ECDSAAdd.Fp) - X1)
                · by_cases hr1 : GoodRSubTop ((k1.val : ECDSAAdd.Fp) - lam)
                  · by_cases hr2 : GoodRSubFold ((k1.val : ECDSAAdd.Fp) - X1)
                    · by_cases hr3 : GoodRSubTop ((k1.val : ECDSAAdd.Fp) - (X1 + lam * lam))
                      · right; right; exact ⟨h1.1, fun hr4 => hk1 ⟨h1.1, h2, h1.2, h3, h4, hr1, hr2, hr3, hr4⟩⟩
                      · right; left; right; exact ⟨h1.1, hr3⟩
                    · right; left; left; right; exact ⟨h1.1, hr2⟩
                  · right; left; left; left; exact ⟨h1.1, hr1⟩
                · left; right; exact ⟨h1.1, h4⟩
              · left; left; right; exact ⟨h1.1, h3⟩
          · left; left; left; left; exact h1
        have hA := yBlindDivPreV4_bad_card (fk := ybFK) (fw := ybFW) (by decide) (by decide) pointX pointX_len Y1.val Y1.val_lt hgp_yb.1 (setRegVal pointX X1.val s)
          (by rw [hregX1, ZMod.natCast_zmod_val]; exact hX1_nz)
        have hB : S_nz.card ≤ 1 := by
          refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
          simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 : (a.val : ECDSAAdd.Fp) * X1 = (b.val : ECDSAAdd.Fp) * X1 := (sub_eq_zero.mp ha.2).trans (sub_eq_zero.mp hb.2).symm
          have h2 := mul_right_cancel₀ hX1_nz h1
          have hv := congrArg ZMod.val h2
          rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv; exact Fin.ext hv
        have hC : S_pm.card ≤ (3 * cNat * 2 ^ 196 + pmTermBadBoundDiv + 412 * pmDivTickBadBound pmCK pmDivFK (pmFW - 1)) + pmDivWalkLateBound (oddLiftNat X1.val) := by
          let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k1 => (k1.val : ECDSAAdd.Fp) - lam
          have hinj : Set.InjOn f (S_pm : Set (Fin (2 ^ 256))) := fun a ha b hb heq => by
            simp only [Finset.mem_coe, S_pm, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have h1 := congrArg ZMod.val (sub_left_inj.mp heq)
            rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h1; exact Fin.ext h1
          have hmaps : Set.MapsTo f (S_pm : Set (Fin (2 ^ 256))) (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMDivWalk pmCK pmDivFK pmFW (oddLiftNat X1.val) κ) : Set ECDSAAdd.Fp) :=
            fun a ha => by simp only [Finset.mem_coe, S_pm, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          have hpm := (Finset.card_le_card_of_injOn f hmaps hinj).trans
            (goodPMDivWalk_bad_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (oddLiftNat X1.val) hodd1.1 hodd1.2.2)
          exact hpm.trans_eq rfl
        have hD : S_sq.card ≤ 142 * 2 ^ (256 - sqcG) := by
          let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k1 => (k1.val : ECDSAAdd.Fp) - X1
          have hinj : Set.InjOn f (S_sq : Set (Fin (2 ^ 256))) := fun a ha b hb heq => by
            simp only [Finset.mem_coe, S_sq, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have h1 := congrArg ZMod.val (sub_left_inj.mp heq)
            rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h1; exact Fin.ext h1
          have hmaps : Set.MapsTo f (S_sq : Set (Fin (2 ^ 256))) (Finset.univ.filter (fun v : ECDSAAdd.Fp => ¬ GoodSqcStrkOpt sqcG lam.val v) : Set ECDSAAdd.Fp) :=
            fun a ha => by simp only [Finset.mem_coe, S_sq, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (goodSqcStrkOpt_bad_card sqcG lam.val (by decide) (by decide))
        have hS_r4 : S_r4.card ≤ cNat * 2 ^ (256 - rsubFW) := by
          let R : Finset (Nat × Nat) := Finset.range (2 ^ (256 - rsubFW)) ×ˢ Finset.range cNat
          let g' : Fin (2 ^ 256) → Nat × Nat := fun kv =>
            let z := ((kv.val : ECDSAAdd.Fp) * X1 - Y1).val
            (z / 2 ^ rsubFW, 2 ^ rsubFW - 1 - z % 2 ^ rsubFW)
          have hmaps : Set.MapsTo g' (S_r4 : Set (Fin (2 ^ 256))) (R : Set (Nat × Nat)) := by
            intro kv hkv
            simp only [Finset.mem_coe, S_r4, R, Finset.mem_filter, Finset.mem_univ, true_and, GoodRSubFold,
              Finset.mem_product, Finset.mem_range, g'] at hkv ⊢
            have hz : ((kv.val : ECDSAAdd.Fp) * X1 - Y1).val < 2 ^ 256 := (ZMod.val_lt _).trans p_lt_two256
            have hpow : 2 ^ rsubFW * 2 ^ (256 - rsubFW) = 2 ^ 256 := by rw [← pow_add]; congr 1
            have hmod := Nat.mod_lt ((kv.val : ECDSAAdd.Fp) * X1 - Y1).val (Nat.two_pow_pos rsubFW)
            have hge : 2 ^ rsubFW ≤ ((kv.val : ECDSAAdd.Fp) * X1 - Y1).val % 2 ^ rsubFW + cNat := Nat.le_of_not_lt hkv.2
            exact ⟨Nat.div_lt_of_lt_mul (hpow.symm ▸ hz), by omega⟩
          have hinj : Set.InjOn g' (S_r4 : Set (Fin (2 ^ 256))) := by
            intro a ha b hb heq
            simp only [Finset.mem_coe, S_r4, Finset.mem_filter, Finset.mem_univ, true_and, GoodRSubFold, g'] at ha hb heq
            have hpair := Prod.mk.inj heq
            have hq := hpair.1
            have ha_lt := Nat.mod_lt ((a.val : ECDSAAdd.Fp) * X1 - Y1).val (Nat.two_pow_pos rsubFW)
            have hb_lt := Nat.mod_lt ((b.val : ECDSAAdd.Fp) * X1 - Y1).val (Nat.two_pow_pos rsubFW)
            have hr : ((a.val : ECDSAAdd.Fp) * X1 - Y1).val % 2 ^ rsubFW = ((b.val : ECDSAAdd.Fp) * X1 - Y1).val % 2 ^ rsubFW := by
              have := hpair.2; omega
            have hz_eq : ((a.val : ECDSAAdd.Fp) * X1 - Y1).val = ((b.val : ECDSAAdd.Fp) * X1 - Y1).val := by
              rw [← Nat.div_add_mod ((a.val : ECDSAAdd.Fp) * X1 - Y1).val (2 ^ rsubFW),
                  ← Nat.div_add_mod ((b.val : ECDSAAdd.Fp) * X1 - Y1).val (2 ^ rsubFW), hq, hr]
            have hfp : ((a.val : ECDSAAdd.Fp) * X1 - Y1) = ((b.val : ECDSAAdd.Fp) * X1 - Y1) := by
              rw [← ZMod.natCast_zmod_val ((a.val : ECDSAAdd.Fp) * X1 - Y1),
                  ← ZMod.natCast_zmod_val ((b.val : ECDSAAdd.Fp) * X1 - Y1), hz_eq]
            have h1 := congrArg ZMod.val (mul_right_cancel₀ hX1_nz (sub_left_inj.mp hfp))
            rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h1; exact Fin.ext h1
          have hle := Finset.card_le_card_of_injOn g' hmaps hinj
          dsimp only [R] at hle
          rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm] at hle
          exact hle
        have hR : (((S_r1 ∪ S_r2) ∪ S_r3) ∪ S_r4).card ≤
            2 ^ (256 - rsubFK) + cNat * 2 ^ (256 - rsubFW) + 2 ^ (256 - rsubFK) + cNat * 2 ^ (256 - rsubFW) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add
            ((Finset.card_union_le _ _).trans (Nat.add_le_add
              ((Finset.card_union_le _ _).trans (Nat.add_le_add (hrsub_top_card lam) (hrsub_fold_card X1)))
              (hrsub_top_card (X1 + lam * lam))))
            hS_r4)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ((Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add
            ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB)) hC)) hD)) hR).trans_eq (by dsimp only [A1, A1_base]; omega)))
      have hBad2_le : (Finset.univ.filter (fun k2 : Fin (2 ^ 256) => ¬ Good2 k2)).card ≤ A2 := by
        let S_yb := Finset.univ.filter (fun k2 : Fin (2 ^ 256) =>
          ¬ (k2.val < ECDSAAdd.p ∧
             GoodYBlindMulPostV3 ybFK ybFW pointX k2.val
               ((ECDSAAdd.regValue pointX (setRegVal pointX X2.val s) * k2.val + ECDSAAdd.p - (lam * X2).val) % ECDSAAdd.p)
               (setRegVal pointX X2.val s)))
        let S_nz := Finset.univ.filter (fun k2 : Fin (2 ^ 256) => k2.val < ECDSAAdd.p ∧ ((k2.val : ECDSAAdd.Fp) - lam) = 0)
        let S_pm := Finset.univ.filter (fun k2 : Fin (2 ^ 256) => k2.val < ECDSAAdd.p ∧
          ¬ GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat X2.val)
              (if X2.val % 2 = 0 then -((k2.val : ECDSAAdd.Fp) - lam) else ((k2.val : ECDSAAdd.Fp) - lam)))
        let S_rf := Finset.univ.filter (fun k2 : Fin (2 ^ 256) => k2.val < ECDSAAdd.p ∧ ¬ GoodRSubFold ((k2.val : ECDSAAdd.Fp) - lam))
        have hyin_eq (k2 : Nat) :
            (ECDSAAdd.regValue pointX (setRegVal pointX X2.val s) * k2 + ECDSAAdd.p - (lam * X2).val) % ECDSAAdd.p =
            ((k2 : ECDSAAdd.Fp) * X2 - lam * X2).val := by
          rw [hregX2]
          have hcast : ((X2.val * k2 + ECDSAAdd.p - (lam * X2).val : Nat) : ECDSAAdd.Fp) = (k2 : ECDSAAdd.Fp) * X2 - lam * X2 := by
            rw [Nat.cast_sub (by have := (lam * X2).val_lt; omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          exact (ZMod.val_natCast ECDSAAdd.p (X2.val * k2 + ECDSAAdd.p - (lam * X2).val)).symm.trans (congrArg ZMod.val hcast)
        have hsub : Finset.univ.filter (fun k2 : Fin (2 ^ 256) => ¬ Good2 k2) ⊆ ((S_yb ∪ S_nz) ∪ S_pm) ∪ S_rf := by
          intro k2 hk2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_yb, S_nz, S_pm, S_rf, Good2] at hk2 ⊢
          by_cases h1 : k2.val < ECDSAAdd.p ∧
              GoodYBlindMulPostV3 ybFK ybFW pointX k2.val (((k2.val : ECDSAAdd.Fp) * X2 - lam * X2).val) (setRegVal pointX X2.val s)
          · by_cases h2 : ((k2.val : ECDSAAdd.Fp) - lam) = 0
            · left; left; right; exact ⟨h1.1, h2⟩
            · by_cases h3 : GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat X2.val)
                (if X2.val % 2 = 0 then -((k2.val : ECDSAAdd.Fp) - lam) else ((k2.val : ECDSAAdd.Fp) - lam))
              · right; exact ⟨h1.1, fun h4 => hk2 ⟨h1.1, h2, h3, h1.2, h4⟩⟩
              · left; right; exact ⟨h1.1, h3⟩
          · left; left; left; rwa [hyin_eq]
        have hA := yBlindMulPostV3_bad_card (fk := ybFK) (fw := ybFW) (by decide) (by decide) pointX pointX_len (lam * X2).val (lam * X2).val_lt hgp_yb.2 (setRegVal pointX X2.val s)
          (by rw [hregX2]; exact ZMod.val_lt _) (by rw [hregX2, ZMod.natCast_zmod_val]; exact hX2_nz)
        have hB : S_nz.card ≤ 1 := by
          refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
          simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 := (sub_eq_zero.mp ha.2).trans (sub_eq_zero.mp hb.2).symm
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv; exact Fin.ext hv
        have hC : S_pm.card ≤ (3 * cNat * 2 ^ 196 + 412 * pmMulTickBadBound pmCK pmMulFK pmFW) + pmMulWalkLateBound (oddLiftNat X2.val) := by
          let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k2 =>
            if X2.val % 2 = 0 then -((k2.val : ECDSAAdd.Fp) - lam) else ((k2.val : ECDSAAdd.Fp) - lam)
          have hinj : Set.InjOn f (S_pm : Set (Fin (2 ^ 256))) := fun a ha b hb heq => by
            simp only [Finset.mem_coe, S_pm, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            dsimp only [f] at heq
            have h1 : (a.val : ECDSAAdd.Fp) = (b.val : ECDSAAdd.Fp) := by
              split_ifs at heq
              · exact sub_left_inj.mp (neg_inj.mp heq)
              · exact sub_left_inj.mp heq
            have hv := congrArg ZMod.val h1
            rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hv; exact Fin.ext hv
          have hmaps : Set.MapsTo f (S_pm : Set (Fin (2 ^ 256))) (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMMulWalk pmCK pmMulFK pmFW (oddLiftNat X2.val) κ) : Set ECDSAAdd.Fp) :=
            fun a ha => by simp only [Finset.mem_coe, S_pm, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.2
          have hpm := (Finset.card_le_card_of_injOn f hmaps hinj).trans
            (goodPMMulWalk_bad_card (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (oddLiftNat X2.val) hodd2.1 hodd2.2.2)
          exact hpm.trans_eq rfl
        have hRf : S_rf.card ≤ cNat * 2 ^ (256 - rsubFW) := hrsub_fold_card lam
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ((Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB)) hC)) hRf).trans_eq (by dsimp only [A2, A2_base]; omega)))
      -- Biject `fourierOutcomes 512` with `Fin (2^256) × Fin (2^256)`!
      have hbw_lt (l : List Bool) (hl : l.length = 256) : boolWordToNat l < 2 ^ 256 := by
        have haux : ∀ (xs : List Bool), boolWordToNat xs < 2 ^ xs.length := by
          intro xs; induction xs with
          | nil => simp [boolWordToNat]
          | cons b bs ih =>
            simp only [boolWordToNat, List.length_cons, pow_succ']
            cases b <;> simp [Bool.toNat] <;> omega
        exact hl ▸ haux l
      let phi (c : List Bool) : Fin (2 ^ 256) × Fin (2 ^ 256) :=
        if hc : c.length = 512 then
          (⟨boolWordToNat (c.take 256), hbw_lt _ (by simp [hc])⟩,
           ⟨boolWordToNat (c.drop 256), hbw_lt _ (by simp [hc])⟩)
        else (⟨0, by positivity⟩, ⟨0, by positivity⟩)
      have hbw_inj : ∀ (a b : List Bool), a.length = b.length → boolWordToNat a = boolWordToNat b → a = b := by
        intro a; induction a with
        | nil => intro b hl _; exact (List.eq_nil_of_length_eq_zero hl.symm).symm
        | cons x xs ih =>
          intro b hl heq; cases b with
          | nil => simp at hl
          | cons y ys =>
            simp only [boolWordToNat] at heq
            have hxy : x = y := by cases x <;> cases y <;> simp [Bool.toNat] at heq ⊢ <;> omega
            subst hxy
            have hrest : boolWordToNat xs = boolWordToNat ys := by cases x <;> simp [Bool.toNat] at heq <;> omega
            exact congrArg (x :: ·) (ih ys (by simpa using hl) hrest)
      have hphi_inj : ∀ a ∈ fourierOutcomes 512, ∀ b ∈ fourierOutcomes 512, phi a = phi b → a = b := by
        intro a ha b hb heq
        have hla := (fourierOutcomes_mem 512 a).mp ha
        have hlb := (fourierOutcomes_mem 512 b).mp hb
        simp only [phi, hla, hlb, ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
        have h1 := hbw_inj _ _ (by simp [hla, hlb]) heq.1
        have h2 := hbw_inj _ _ (by simp [hla, hlb]) heq.2
        rw [← List.take_append_drop 256 a, ← List.take_append_drop 256 b, h1, h2]
      have hnd512 : (fourierOutcomes 512).Nodup := by
        have haux : ∀ m : Nat, (fourierOutcomes m).Nodup := by
          intro m; induction m with
          | zero => unfold fourierOutcomes; simp
          | succ m ih =>
            unfold fourierOutcomes
            refine List.nodup_append.mpr ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
              ih.map (fun _ _ h => List.cons.inj h |>.2), fun a ha b hb => ?_⟩
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
            simp
        exact haux 512
      let BadAll := Finset.univ.filter (fun p : Fin (2 ^ 256) × Fin (2 ^ 256) => ¬ Good1 p.1 ∨ ¬ Good2 p.2)
      have hsum_nat : ((fourierOutcomes 512).map (fun c =>
          if GoodCoins1355 k coeffs Q (boolWordToNat (c.take 256)) (boolWordToNat (c.drop 256)) s
          then (0 : ℝ) else 1)).sum ≤ (BadAll.card : ℝ) := by
        let S := (fourierOutcomes 512).toFinset.filter (fun c =>
          ¬ GoodCoins1355 k coeffs Q (boolWordToNat (c.take 256)) (boolWordToNat (c.drop 256)) s)
        have hle_S : ((fourierOutcomes 512).map (fun c =>
            if GoodCoins1355 k coeffs Q (boolWordToNat (c.take 256)) (boolWordToNat (c.drop 256)) s
            then (0 : ℝ) else 1)).sum = (S.card : ℝ) := by
          have h1 : ∀ (l : List (List Bool)) (P : List Bool → Prop) [DecidablePred P], l.Nodup →
              (l.map (fun c => if P c then (0 : ℝ) else 1)).sum = ((l.toFinset.filter (fun c => ¬ P c)).card : ℝ) := by
            intro l P _ hnd; induction l with
            | nil => simp
            | cons x xs ih =>
              obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.sum_cons, ih hxs, List.toFinset_cons]
              by_cases hpx : P x
              · simp [hpx, Finset.filter_insert, hx]
              · have hnx : x ∉ xs.toFinset.filter (fun c => ¬ P c) := fun hm => hx (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
                simp [hpx, Finset.filter_insert, hnx]; ring
          exact h1 _ _ hnd512
        rw [hle_S]
        have hcard_le : S.card ≤ BadAll.card := Finset.card_le_card_of_injOn phi
          (fun c hc => by
            simp only [Finset.mem_coe, S, Finset.mem_filter, List.mem_toFinset] at hc
            have hlc := (fourierOutcomes_mem 512 c).mp hc.1
            simp only [Finset.mem_coe, BadAll, Finset.mem_filter, Finset.mem_univ, true_and, phi, hlc, ↓reduceDIte]
            by_contra hboth; push_neg at hboth; exact hc.2 (hGood_of _ _ hboth.1 hboth.2))
          (fun a ha b hb heq => hphi_inj a (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
            b (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) heq)
        exact_mod_cast hcard_le
      have hBadAll_le : BadAll.card ≤
          (Finset.univ.filter (fun k1 : Fin (2 ^ 256) => ¬ Good1 k1)).card * 2 ^ 256 +
          2 ^ 256 * (Finset.univ.filter (fun k2 : Fin (2 ^ 256) => ¬ Good2 k2)).card := by
        have hsub : BadAll ⊆ (Finset.univ.filter (fun k1 => ¬ Good1 k1) ×ˢ Finset.univ) ∪
            (Finset.univ ×ˢ Finset.univ.filter (fun k2 => ¬ Good2 k2)) := by
          intro p hp; simp only [BadAll, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_union, Finset.mem_product] at hp ⊢
          exact hp
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]; exact le_rfl))
      have hNum : (A1_base + A2_base) * 1000000000000 ≤ 29705467 * 2 ^ 256 := by
        dsimp only [A1_base, A2_base]; norm_num [cNat, ybFK, ybFW, pmCK, pmDivFK, pmMulFK, pmFW, pmTermBadBoundDiv, pmDivTickBadBound, pmMulTickBadBound, sqcG, rsubFK, rsubFW]
      have hcoord_s : pointStateCoordinates s = (false, xP, yP) := by
        have hbd : ∀ w ∈ bankW k, w ∉ pointLogicalWires := fun w hw hm => by
          rw [bankW, List.mem_range'_1] at hw
          simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hm
          rcases hm with h | h | rfl <;> omega
        have hfr (w : Wire) (hw : w ∈ pointLogicalWires) :
            s w = pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState w := by
          rw [ht_eq, phaseWordState_frame (bankW k) _ _ w (fun hb => hbd w hb hw)]
        have hpt : pointStateCoordinates s = pointStateCoordinates (pointWrite (WeierstrassCurve.Affine.Point.some hP) zeroBasisState) := by
          simp only [pointStateCoordinates,
            show wireValues (List.range' 263 256) s = wireValues (List.range' 263 256) _ from
              List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionX, hw])),
            show wireValues (List.range' 580 256) s = wireValues (List.range' 580 256) _ from
              List.map_congr_left (fun w hw => hfr w (by simp [pointLogicalWires, pointCorrectionYInf, hw])),
            hfr 838 (by simp [pointLogicalWires, pointCorrectionYInf])]
        rw [hpt, pointWrite_coordinates]; rfl
      have hfrac_eq : coinBadFrac1355 k coeffs Q s =
          coinBaseFrac + lateDenomWeightDiv (xC - xP).val + lateDenomWeightMul (xC - Secp256k1.genericX xP yP' xC yC).val := by
        unfold coinBadFrac1355
        rw [hcoord_s, hC_eq]; dsimp only [yP']
        rw [if_neg hxP_ne_xC, if_neg hxR_ne_xC]; ring
      have hX1_val : X1.val = (xC - xP).val := ZMod.val_natCast_of_lt (ZMod.val_lt _)
      have hX2_val : X2.val = (xC - Secp256k1.genericX xP yP' xC yC).val := ZMod.val_natCast_of_lt (ZMod.val_lt _)
      have hBadAll_sum : BadAll.card ≤ (A1 + A2) * 2 ^ 256 := by
        have hmul1 := Nat.mul_le_mul_right (2 ^ 256) hBad1_le
        have hmul2 := Nat.mul_le_mul_left (2 ^ 256) hBad2_le
        calc BadAll.card ≤ _ := hBadAll_le
          _ ≤ A1 * 2 ^ 256 + 2 ^ 256 * A2 := Nat.add_le_add hmul1 hmul2
          _ = (A1 + A2) * 2 ^ 256 := by ring
      have hbase_real : ((A1_base + A2_base : Nat) : ℝ) ≤ (2 : ℝ) ^ 256 * coinBaseFrac := by
        have hr : ((A1_base + A2_base : Nat) : ℝ) * 1000000000000 ≤ 29705467 * (2 : ℝ) ^ 256 := by
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hNum
        unfold coinBaseFrac; rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000)]
        linarith
      have hL1 := pmDivWalkLateBound_le_lateDenomWeightDiv (xC - xP).val
      have hL2 := pmMulWalkLateBound_le_lateDenomWeightMul (xC - Secp256k1.genericX xP yP' xC yC).val
      have hA_real : ((A1 + A2 : Nat) : ℝ) ≤ (2 : ℝ) ^ 256 * coinBadFrac1355 k coeffs Q s := by
        rw [hfrac_eq, mul_add, mul_add]
        have hsplit : (A1 + A2 : Nat) = (A1_base + A2_base) + pmDivWalkLateBound (oddLiftNat (xC - xP).val) +
            pmMulWalkLateBound (oddLiftNat (xC - Secp256k1.genericX xP yP' xC yC).val) := by
          dsimp only [A1, A2]; rw [hX1_val, hX2_val]; omega
        rw [hsplit]; push_cast at hbase_real ⊢; linarith
      refine hsum_nat.trans ?_
      have hpow : (2 : ℝ) ^ 512 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 256 := by rw [← pow_add]
      have h1 : (BadAll.card : ℝ) ≤ ((A1 + A2 : Nat) : ℝ) * (2 : ℝ) ^ 256 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hBadAll_sum
      calc (BadAll.card : ℝ)
          ≤ ((A1 + A2 : Nat) : ℝ) * (2 : ℝ) ^ 256 := h1
        _ ≤ ((2 : ℝ) ^ 256 * coinBadFrac1355 k coeffs Q s) * (2 : ℝ) ^ 256 :=
            mul_le_mul_of_nonneg_right hA_real (by positivity)
        _ = (2 : ℝ) ^ 512 * coinBadFrac1355 k coeffs Q s := by rw [hpow]; ring

end
end ShorECDLP.Entrant.BodyWindow
end MergePart_BodyWindow

section MergePart_R0Blinding
namespace ShorECDLP.Entrant.R0Blinding
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
noncomputable section

attribute [local instance] Classical.propDecidable
local instance : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

attribute [local irreducible] clAddModP clNegModP clMuxVecP clConstVecP clNopP clAddModPOut clNegModPOut

/-! ## Section 1. Classical Zero-T Modular Arithmetic (`clSubModP`, `clMulModP`, `clPowConstModP`, `clInvModP`) -/

theorem ecdsaP_eq_shorP : ECDSAAdd.p = ShorECDLP.p := rfl

private theorem clVecVal_snoc {m s : Nat} (v : ClVec (m + 1) s) (h : Fin s → Bool) :
    clVecVal v h = (if h (v ⟨m, by omega⟩) then 2 ^ m else 0) +
      clVecVal (fun i : Fin m => v ⟨i.val, by omega⟩) h := by
  induction m with
  | zero =>
    simp only [clVecVal, pow_zero, Nat.mul_zero, add_zero]
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]; cases h (v 0) <;> rfl
  | succ k ih =>
    change (h (v 0)).toNat + 2 * clVecVal (fun i : Fin (k + 1) => v i.succ) h =
      (if h (v ⟨k + 1, by omega⟩) then 2 ^ (k + 1) else 0) +
        ((h (v 0)).toNat + 2 * clVecVal (fun i : Fin k => v ⟨i.val + 1, by omega⟩) h)
    rw [ih (fun i : Fin (k + 1) => v i.succ)]
    have heq1 : v (⟨k, by omega⟩ : Fin (k + 1)).succ = v ⟨k + 1, by omega⟩ := rfl
    have heq2 : (fun i : Fin k => v (⟨i.val, by omega⟩ : Fin (k + 1)).succ) =
        (fun i : Fin k => v ⟨i.val + 1, by omega⟩) := rfl
    rw [heq1, heq2, pow_succ']
    cases h (v ⟨k + 1, by omega⟩)
    · simp
    · simp; ring

private theorem clVecVal_lt_two_pow {m s : Nat} (v : ClVec m s) (h : Fin s → Bool) :
    clVecVal v h < 2 ^ m := by
  induction m with
  | zero => simp [clVecVal]
  | succ k ih =>
    rw [clVecVal_snoc]
    have h1 := ih (fun i => v ⟨i.val, by omega⟩)
    cases h (v ⟨k, by omega⟩) <;> simp [pow_succ'] <;> omega

private theorem clVecVal_bit_decomp {m s : Nat} (v : ClVec m s) (h : Fin s → Bool)
    (k : Nat) (hk : k < m) :
    clVecVal v h % 2 ^ (k + 1) =
      (if h (v ⟨k, hk⟩) then 2 ^ k else 0) + clVecVal v h % 2 ^ k := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [clVecVal_snoc]
    have hlo : clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h < 2 ^ n := clVecVal_lt_two_pow _ h
    by_cases hkn : k = n
    · subst hkn
      cases h (v ⟨k, hk⟩)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.mod_eq_of_lt (hlo.trans (Nat.pow_lt_pow_right (by omega) (by omega))), Nat.mod_eq_of_lt hlo]
      · simp only [↓reduceIte]
        have hlt2 : 2 ^ k + clVecVal (fun j : Fin k => v ⟨j.val, by omega⟩) h < 2 ^ (k + 1) := by
          rw [pow_succ']; omega
        rw [Nat.mod_eq_of_lt hlt2, Nat.add_mod_left, Nat.mod_eq_of_lt hlo]
    · have hklt : k < n := by omega
      have hdiv1 : 2 ^ (k + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      have hdiv2 : 2 ^ k ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      have hmod1 : ((if h (v ⟨n, by omega⟩) then 2 ^ n else 0) +
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h) % 2 ^ (k + 1) =
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h % 2 ^ (k + 1) := by
        cases h (v ⟨n, by omega⟩)
        · simp
        · simp only [↓reduceIte]; obtain ⟨q, hq⟩ := hdiv1; rw [hq, Nat.mul_add_mod]
      have hmod2 : ((if h (v ⟨n, by omega⟩) then 2 ^ n else 0) +
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h) % 2 ^ k =
          clVecVal (fun j : Fin n => v ⟨j.val, by omega⟩) h % 2 ^ k := by
        cases h (v ⟨n, by omega⟩)
        · simp
        · simp only [↓reduceIte]; obtain ⟨q, hq⟩ := hdiv2; rw [hq, Nat.mul_add_mod]
      rw [hmod1, hmod2]
      exact ih (fun j => v ⟨j.val, by omega⟩) hklt

attribute [local irreducible] clVecVal

/-- Classical modular subtraction `a - b mod p` (`6,919` measurements, `0` T-gates). -/
def clSubModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b : ClVec 256 s) : Straight n s (s + 6919) :=
  let s1 := s + 3330
  let p1 : Straight n s s1 := clNegModP cl0 cl1 s b
  let p2 : Straight n s1 (s1 + 3589) := clAddModP cl0 cl1 s1 (castVec (by omega) a) (clNegModPOut s)
  castStraight (by omega) (p1.append p2)

def clSubModPOut (s : Nat) : ClVec 256 (s + 6919) :=
  fun i => Fin.cast (by omega) (clAddModPOut (s + 3330) i)

theorem clSubModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b : ClVec 256 s) :
    ClSpec cl0 cl1 (clSubModP (n := n) cl0 cl1 s a b) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal b h < ECDSAAdd.p →
      clVecVal (clSubModPOut s) h' = ((clVecVal a h : ShorECDLP.Fp) - (clVecVal b h : ShorECDLP.Fp)).val ∧
      clVecVal (clSubModPOut s) h' < ECDSAAdd.p) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  unfold clSubModP
  refine (ClSpec.castEnd (by omega)
    ((clNegModP_spec (n := n) cl0 cl1 hne s b).seq
      (clAddModP_spec (n := n) cl0 cl1 hne (s + 3330) (castVec (by omega) a) (clNegModPOut s)))).weaken ?_
  intro h h' _ ⟨h1, hpr1, hpr2, hneg, hadd⟩ ha hb
  have hneg' := hneg hb
  have hneg_lt : clVecVal (clNegModPOut s) h1 < ECDSAAdd.p := by
    rw [hneg']; split_ifs with hz; exact p_pos; omega
  have ha1 : clVecVal (castVec (by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hpr1
  have hadd' := hadd (ha1 ▸ ha) hneg_lt
  have hout : clVecVal (clSubModPOut s) h' = clVecVal (clAddModPOut (s + 3330)) (fun i => h' (Fin.cast (by omega) i)) := by
    apply clVecVal_congr_end; intro i; rfl
  rw [hout, hadd', ha1, hneg']
  have hlt : (clVecVal a h + if clVecVal b h = 0 then 0 else ECDSAAdd.p - clVecVal b h) % ECDSAAdd.p < ECDSAAdd.p :=
    Nat.mod_lt _ p_pos
  refine ⟨?_, hlt⟩
  have hcast : (((clVecVal a h + if clVecVal b h = 0 then 0 else ECDSAAdd.p - clVecVal b h) : Nat) : ShorECDLP.Fp) =
      (clVecVal a h : ShorECDLP.Fp) - (clVecVal b h : ShorECDLP.Fp) := by
    rw [Nat.cast_add]
    split_ifs with hz
    · simp [hz]
    · rw [Nat.cast_sub (le_of_lt hb), show ((ECDSAAdd.p : Nat) : ShorECDLP.Fp) = 0 from ZMod.natCast_self ShorECDLP.p]
      ring
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hv

attribute [local irreducible] clSubModP clSubModPOut

/-- Single MSB-to-LSB double-and-add step for `clMulModP` (`7,946` measurements). -/
def clMulStep {n : Nat} (cl0 cl1 : Wire) (s : Nat) (bit : Fin s) (a acc : ClVec 256 s) :
    Straight n s (s + 7946) :=
  let s1 := s + 3589
  let p1 : Straight n s s1 := clAddModP cl0 cl1 s acc acc
  let acc2 := clAddModPOut s
  let s2 := s1 + 3589
  let p2 : Straight n s1 s2 := clAddModP cl0 cl1 s1 acc2 (castVec (by omega) a)
  let accPlus := clAddModPOut s1
  let p3 : Straight n s2 (s2 + 768) :=
    clMuxVecP cl0 cl1 256 s2 (Fin.castLE (by omega) bit) accPlus (castVec (by omega) acc2)
  castStraight (by omega) ((p1.append p2).append p3)

def clMulStepOut (s : Nat) : ClVec 256 (s + 7946) :=
  fun i => Fin.cast (by omega) (slotVec 256 (s + 7178) 2 3 (s + 7178 + 3 * 256) (fun j => by omega) i)

theorem clMulStep_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (bit : Fin s) (a acc : ClVec 256 s) :
    ClSpec cl0 cl1 (clMulStep (n := n) cl0 cl1 s bit a acc) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
      clVecVal (clMulStepOut s) h' = (2 * clVecVal acc h + if h bit then clVecVal a h else 0) % ECDSAAdd.p ∧
      clVecVal (clMulStepOut s) h' < ECDSAAdd.p) := by
  unfold clMulStep
  refine (ClSpec.castEnd (by omega)
    (((clAddModP_spec (n := n) cl0 cl1 hne s acc acc).seq
      (clAddModP_spec (n := n) cl0 cl1 hne (s + 3589) (clAddModPOut s) (castVec (by omega) a))).seq
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 (s + 3589 + 3589) (Fin.castLE (by omega) bit)
        (clAddModPOut (s + 3589)) (castVec (by omega) (clAddModPOut s))))).weaken ?_
  intro h h' _ ⟨h2, hpr12, hpr3, ⟨h1, hpr1, hpr2, hadd1, hadd2⟩, hmux⟩ ha hacc
  have hv1 : clVecVal (clAddModPOut s) h1 = (clVecVal acc h + clVecVal acc h) % ECDSAAdd.p :=
    hadd1 hacc hacc
  have hv1_lt : clVecVal (clAddModPOut s) h1 < ECDSAAdd.p := by rw [hv1]; exact Nat.mod_lt _ p_pos
  have ha1 : clVecVal (castVec (by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hpr1
  have hv2 : clVecVal (clAddModPOut (s + 3589)) h2 =
      (clVecVal (clAddModPOut s) h1 + clVecVal a h) % ECDSAAdd.p := by
    rw [← ha1]; exact hadd2 hv1_lt (ha1 ▸ ha)
  have hbit2 : h2 (Fin.castLE (by omega) bit) = h bit := by
    have h12 : h2 (Fin.castLE (by omega : s + 3589 ≤ s + 3589 + 3589) (Fin.castLE (by omega : s ≤ s + 3589) bit)) =
        h1 (Fin.castLE (by omega : s ≤ s + 3589) bit) := hpr2 _
    have h01 : h1 (Fin.castLE (by omega : s ≤ s + 3589) bit) = h bit := hpr1 bit
    simpa only [Fin.castLE_castLE] using h12.trans h01
  have hv1_2 : clVecVal (castVec (by omega) (clAddModPOut s)) h2 = clVecVal (clAddModPOut s) h1 :=
    clVecVal_castVec _ _ h1 h2 hpr2
  have hout : clVecVal (clMulStepOut s) h' =
      clVecVal (slotVec 256 (s + 3589 + 3589) 2 3 (s + 3589 + 3589 + 3 * 256) (fun j => by omega))
        (fun i => h' (Fin.cast (by omega) i)) := by
    apply clVecVal_congr_end; intro i; rfl
  rw [hout, hmux, hbit2, hv2, hv1_2, hv1]
  cases h bit
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, two_mul]
    exact ⟨trivial, Nat.mod_lt _ p_pos⟩
  · simp only [↓reduceIte, Nat.mod_add_mod, two_mul]
    exact ⟨trivial, Nat.mod_lt _ p_pos⟩

attribute [local irreducible] clMulStep clMulStepOut

/-- Recursive `k`-bit MSB-to-LSB multiplication loop (`7,946 * k` measurements). -/
def clMulLoop {n s0 : Nat} (cl0 cl1 : Wire) (a b : ClVec 256 s0) :
    (k : Nat) → (hk : k ≤ 256) → (s : Nat) → (hs0 : s0 ≤ s) → ClVec 256 s → Straight n s (s + 7946 * k)
  | 0, _, s, _, _ => castStraight (by omega) (clNopP s)
  | k + 1, hk, s, hs0, acc =>
    let bitIdx : Fin 256 := ⟨k, by omega⟩
    let s1 := s + 7946
    let p1 : Straight n s s1 := clMulStep cl0 cl1 s (Fin.castLE hs0 (b bitIdx)) (castVec hs0 a) acc
    let p2 : Straight n s1 (s1 + 7946 * k) :=
      clMulLoop cl0 cl1 a b k (by omega) s1 (by omega) (clMulStepOut s)
    castStraight (by omega) (p1.append p2)

def clMulLoopOut (k s : Nat) (acc : ClVec 256 s) : ClVec 256 (s + 7946 * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (acc i)
  | k + 1 => fun i => Fin.cast (by omega) (clMulStepOut (s + 7946 * k) i)

private theorem clMulLoop_spec {n s0 : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (a b : ClVec 256 s0) :
    ∀ (k : Nat) (hk : k ≤ 256) (s : Nat) (hs0 : s0 ≤ s) (acc : ClVec 256 s),
      ClSpec cl0 cl1 (clMulLoop (n := n) cl0 cl1 a b k hk s hs0 acc) (fun h h' =>
        clVecVal (castVec hs0 a) h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
        clVecVal (clMulLoopOut k s acc) h' =
          (2 ^ k * clVecVal acc h + clVecVal (castVec hs0 a) h * (clVecVal (castVec hs0 b) h % 2 ^ k)) % ECDSAAdd.p ∧
        clVecVal (clMulLoopOut k s acc) h' < ECDSAAdd.p) := by
  intro k
  induction k with
  | zero =>
    intro hk s hs0 acc
    unfold clMulLoop
    refine (ClSpec.castEnd (show s = s + 7946 * 0 by omega) (clNopP_spec (n := n) cl0 cl1 s)).weaken ?_
    intro h h' hpr _ _ hacc
    have hout : clVecVal (clMulLoopOut 0 s acc) h' = clVecVal acc h := by
      apply clVecVal_congr_end; intro i; exact hpr (acc i)
    rw [hout]
    simp [Nat.mod_one, Nat.mod_eq_of_lt hacc, hacc]
  | succ k ih =>
    intro hk s hs0 acc
    unfold clMulLoop
    refine (ClSpec.castEnd (by omega)
      ((clMulStep_spec (n := n) cl0 cl1 hne s (Fin.castLE hs0 (b ⟨k, by omega⟩)) (castVec hs0 a) acc).seq
        (ih (by omega) (s + 7946) (by omega) (clMulStepOut s)))).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hstep, hrec⟩ ha hacc
    have hst := hstep ha hacc
    have ha1 : clVecVal (castVec (by omega : s0 ≤ s + 7946) a) h1 = clVecVal (castVec hs0 a) h := by
      apply clVecVal_congr_end; intro i
      have := hpr1 (Fin.castLE hs0 (a i))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hb1 : clVecVal (castVec (by omega : s0 ≤ s + 7946) b) h1 = clVecVal (castVec hs0 b) h := by
      apply clVecVal_congr_end; intro i
      have := hpr1 (Fin.castLE hs0 (b i))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hr := hrec (ha1 ▸ ha) hst.2
    have hout : clVecVal (clMulLoopOut (k + 1) s acc) h' =
        clVecVal (clMulLoopOut k (s + 7946) (clMulStepOut s)) (fun i => h' (Fin.cast (by omega) i)) := by
      apply clVecVal_congr_end; intro i
      apply congrArg h'; apply Fin.ext
      have hstep_val : ∀ {a b : Nat} (heq : a = b), (clMulStepOut a i).val = (clMulStepOut b i).val := by
        intro a b heq; subst heq; rfl
      cases k with
      | zero =>
        simp only [clMulLoopOut, Fin.val_cast]
        exact hstep_val (by omega)
      | succ j =>
        simp only [clMulLoopOut, Fin.val_cast]
        exact hstep_val (by omega)
    rw [hout, hr.1, ha1, hb1, hst.1]
    refine ⟨?_, Nat.mod_lt _ p_pos⟩
    have hdec := clVecVal_bit_decomp (castVec hs0 b) h k (by omega)
    rw [hdec]
    have hbit : h (castVec hs0 b ⟨k, by omega⟩) = h (Fin.castLE hs0 (b ⟨k, by omega⟩)) := rfl
    rw [hbit]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1
    cases h (Fin.castLE hs0 (b ⟨k, by omega⟩)) <;> simp only [Bool.false_eq_true, ↓reduceIte, pow_succ'] <;> ring

/-- Full 256-bit modular multiplication `a * b mod p` (`2,034,432` measurements, `0` T-gates). -/
def clMulModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b : ClVec 256 s) : Straight n s (s + 2034432) :=
  let s1 := s + 256
  let p0 : Straight n s s1 := clConstVecP cl0 256 s 0
  let acc0 : ClVec 256 s1 := slotVec 256 s 0 1 s1 (fun i => by omega)
  let pLoop : Straight n s1 (s1 + 7946 * 256) := clMulLoop cl0 cl1 a b 256 (le_refl 256) s1 (by omega) acc0
  castStraight (by omega) (p0.append pLoop)

def clMulModPOut (s : Nat) : ClVec 256 (s + 2034432) :=
  fun i => ⟨s + 2033664 + 2 + 3 * i.val, by omega⟩

theorem clMulModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b : ClVec 256 s) :
    ClSpec cl0 cl1 (clMulModP (n := n) cl0 cl1 s a b) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal b h < ECDSAAdd.p →
      clVecVal (clMulModPOut s) h' = ((clVecVal a h : ShorECDLP.Fp) * (clVecVal b h : ShorECDLP.Fp)).val ∧
      clVecVal (clMulModPOut s) h' < ECDSAAdd.p) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  unfold clMulModP
  refine (ClSpec.castEnd (by omega)
    ((clConstVecP_spec (n := n) cl0 cl1 256 s 0).seq
      (clMulLoop_spec (n := n) cl0 cl1 hne a b 256 (le_refl 256) (s + 256) (by omega)
        (slotVec 256 s 0 1 (s + 256) (fun j => by omega))))).weaken ?_
  intro h h' _ ⟨h1, hpr1, hpr2, h0, hlp⟩ ha hb
  have ha1 : clVecVal (castVec (by omega : s ≤ s + 256) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hpr1
  have hb1 : clVecVal (castVec (by omega : s ≤ s + 256) b) h1 = clVecVal b h := clVecVal_castVec _ b h h1 hpr1
  have h0' : clVecVal (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) h1 = 0 := by
    simpa [Nat.zero_mod] using h0
  have hr := hlp (ha1 ▸ ha) (by rw [h0']; exact p_pos)
  have hout : clVecVal (clMulModPOut s) h' =
      clVecVal (clMulLoopOut 256 (s + 256) (slotVec 256 s 0 1 (s + 256) (fun j => by omega)))
        (fun i => h' (Fin.cast (by omega) i)) := by
    apply clVecVal_congr_end; intro i
    apply congrArg h'; apply Fin.ext
    simp only [clMulModPOut, clMulLoopOut, clMulStepOut, slotVec, Fin.val_cast]
    omega
  rw [hout, hr.1, ha1, hb1, h0']
  have hb_lt256 : clVecVal b h < 2 ^ 256 := clVecVal_lt_two_pow b h
  rw [mul_zero, zero_add, Nat.mod_eq_of_lt hb_lt256]
  refine ⟨?_, Nat.mod_lt _ p_pos⟩
  have hcast : ((clVecVal a h * clVecVal b h : Nat) : ShorECDLP.Fp) =
      (clVecVal a h : ShorECDLP.Fp) * (clVecVal b h : ShorECDLP.Fp) := Nat.cast_mul _ _
  have hv := congrArg ZMod.val hcast
  simpa only [ZMod.val_natCast] using hv

theorem clMulModPOut_val (s : Nat) (i : Fin 256) :
    (clMulModPOut s i).val = s + 2033664 + 2 + 3 * i.val := rfl

attribute [local irreducible] clMulModP clMulModPOut

/-- Constant-exponent square-and-multiply length (always `≤ 512 * 2034432`). -/
def clPowStepLen (e : Nat) (k : Nat) : Nat :=
  if e.testBit k then 4068864 else 2034432

def clPowLen (e : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => clPowStepLen e k + clPowLen e k

theorem clPowLen_le (e : Nat) : ∀ k, clPowLen e k ≤ 4068864 * k
  | 0 => by simp [clPowLen]
  | k + 1 => by
    have ih := clPowLen_le e k
    simp only [clPowLen, clPowStepLen]
    split_ifs <;> omega

private theorem add_2034432_eq (s : Nat) :
    s + 2034432 + 2034432 = s + (if true = true then 4068864 else 2034432) :=
  (Nat.add_assoc s 2034432 2034432).trans
    (congrArg (s + ·) (by decide : 2034432 + 2034432 = if true = true then 4068864 else 2034432))

/-- One square-and-optional-multiply step for constant exponent bit `b`. -/
def clPowStep {n : Nat} (cl0 cl1 : Wire) (s : Nat) (bit : Bool) (z acc : ClVec 256 s) :
    Straight n s (s + if bit then 4068864 else 2034432) :=
  match bit with
  | true =>
    let s1 := s + 2034432
    let p1 : Straight n s s1 := clMulModP cl0 cl1 s acc acc
    let p2 : Straight n s1 (s1 + 2034432) := clMulModP cl0 cl1 s1 (clMulModPOut s) (castVec (by omega) z)
    castStraight (add_2034432_eq s) (p1.append p2)
  | false =>
    clMulModP cl0 cl1 s acc acc

def clPowStepOut (s : Nat) (bit : Bool) : ClVec 256 (s + if bit then 4068864 else 2034432) :=
  match bit with
  | true => fun i => Fin.cast (add_2034432_eq s) (clMulModPOut (s + 2034432) i)
  | false => clMulModPOut s

theorem clPowStep_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (bit : Bool) (z acc : ClVec 256 s) :
    ClSpec cl0 cl1 (clPowStep (n := n) cl0 cl1 s bit z acc) (fun h h' =>
      clVecVal z h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
      clVecVal (clPowStepOut s bit) h' =
        (((clVecVal acc h : ShorECDLP.Fp) ^ 2 * if bit then (clVecVal z h : ShorECDLP.Fp) else 1).val) ∧
      clVecVal (clPowStepOut s bit) h' < ECDSAAdd.p) := by
  cases bit with
  | true =>
    dsimp only [clPowStep]
    refine (ClSpec.castEnd (add_2034432_eq s)
      ((clMulModP_spec (n := n) cl0 cl1 hne s acc acc).seq
        (clMulModP_spec (n := n) cl0 cl1 hne (s + 2034432) (clMulModPOut s) (castVec (by omega) z)))).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hm1, hm2⟩ hz hacc
    have hsq := hm1 hacc hacc
    have hz1 : clVecVal (castVec (by omega) z) h1 = clVecVal z h := clVecVal_castVec _ z h h1 hpr1
    have hmul := hm2 hsq.2 (hz1 ▸ hz)
    have hout : clVecVal (clPowStepOut s true) h' =
        clVecVal (clMulModPOut (s + 2034432))
          (fun i => h' (Fin.cast (add_2034432_eq s) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    refine ⟨?_, by rw [hout]; exact hmul.2⟩
    rw [hout, hmul.1, hz1, hsq.1]
    simp only [↓reduceIte, ZMod.natCast_zmod_val, sq]
  | false =>
    dsimp only [clPowStep]
    refine (clMulModP_spec (n := n) cl0 cl1 hne s acc acc).weaken ?_
    intro h h' _ hm1 _ hacc
    have hsq := hm1 hacc hacc
    have hout : clVecVal (clPowStepOut s false) h' = clVecVal (clMulModPOut s) h' := rfl
    refine ⟨?_, by rw [hout]; exact hsq.2⟩
    rw [hout, hsq.1]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, sq]

attribute [local irreducible] clPowStep clPowStepOut

/-- Recursive `k`-bit constant-exponent powering loop (`e` fixed classically). -/
def clPowLoop {n s0 : Nat} (cl0 cl1 : Wire) (e : Nat) (z : ClVec 256 s0) :
    (k : Nat) → (s : Nat) → (hs0 : s0 ≤ s) → ClVec 256 s → Straight n s (s + clPowLen e k)
  | 0, s, _, _ => castStraight (by simp [clPowLen]) (clNopP s)
  | k + 1, s, hs0, acc =>
    let s1 := s + clPowStepLen e k
    let p1 : Straight n s s1 := clPowStep cl0 cl1 s (e.testBit k) (castVec hs0 z) acc
    let p2 : Straight n s1 (s1 + clPowLen e k) :=
      clPowLoop cl0 cl1 e z k s1 (by omega) (clPowStepOut s (e.testBit k))
    castStraight (by simp [clPowLen]; omega) (p1.append p2)

private theorem clPowLen_ge_bit0 (e : Nat) : ∀ k, clPowStepLen e 0 ≤ clPowLen e (k + 1)
  | 0 => by simp [clPowLen]
  | k + 1 => (clPowLen_ge_bit0 e k).trans (Nat.le_add_left _ _)

def clPowLoopOut (e k s : Nat) (acc : ClVec 256 s) : ClVec 256 (s + clPowLen e k) :=
  match k with
  | 0 => fun i => Fin.cast (by simp [clPowLen]) (acc i)
  | k + 1 => fun i =>
      Fin.cast (by have := clPowLen_ge_bit0 e k; simp only [clPowStepLen] at this ⊢; omega)
        (clPowStepOut (s + (clPowLen e (k + 1) - clPowStepLen e 0)) (e.testBit 0) i)

private theorem clPowLoop_spec {n s0 : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (e : Nat) (z : ClVec 256 s0) :
    ∀ (k s : Nat) (hs0 : s0 ≤ s) (acc : ClVec 256 s),
      ClSpec cl0 cl1 (clPowLoop (n := n) cl0 cl1 e z k s hs0 acc) (fun h h' =>
        clVecVal (castVec hs0 z) h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
        clVecVal (clPowLoopOut e k s acc) h' =
          ((clVecVal acc h : ShorECDLP.Fp) ^ (2 ^ k) *
            (clVecVal (castVec hs0 z) h : ShorECDLP.Fp) ^ (e % 2 ^ k)).val ∧
        clVecVal (clPowLoopOut e k s acc) h' < ECDSAAdd.p) := by
  intro k; induction k with
  | zero =>
    intro s hs0 acc
    unfold clPowLoop
    refine (ClSpec.castEnd (show s = s + clPowLen e 0 by simp [clPowLen]) (clNopP_spec (n := n) cl0 cl1 s)).weaken ?_
    intro h h' hpr _ _ hacc
    have hout : clVecVal (clPowLoopOut e 0 s acc) h' = clVecVal acc h := by
      apply clVecVal_congr_end; intro i; exact hpr (acc i)
    have hacc' : clVecVal acc h < ShorECDLP.p := ecdsaP_eq_shorP ▸ hacc
    rw [hout]; simp only [pow_zero, pow_one, Nat.mod_one, mul_one, ZMod.val_natCast_of_lt hacc']
    exact ⟨trivial, hacc⟩
  | succ k ih =>
    intro s hs0 acc
    unfold clPowLoop
    refine (ClSpec.castEnd (by simp [clPowLen]; omega)
      ((clPowStep_spec (n := n) cl0 cl1 hne s (e.testBit k) (castVec hs0 z) acc).seq
        (ih (s + clPowStepLen e k) (by omega) (clPowStepOut s (e.testBit k))))).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hstep, hrec⟩ hz hacc
    have hst := hstep hz hacc
    have hz1 : clVecVal (castVec (by omega : s0 ≤ s + clPowStepLen e k) z) h1 = clVecVal (castVec hs0 z) h := by
      apply clVecVal_congr_end; intro i
      have := hpr1 (Fin.castLE hs0 (z i))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hr := hrec (hz1 ▸ hz) hst.2
    have hout : clVecVal (clPowLoopOut e (k + 1) s acc) h' =
        clVecVal (clPowLoopOut e k (s + clPowStepLen e k) (clPowStepOut s (e.testBit k)))
          (fun i => h' (Fin.cast (by simp [clPowLen]; omega) i)) := by
      apply clVecVal_congr_end; intro i
      apply congrArg h'; apply Fin.ext
      have hstep_val : ∀ {a b : Nat} (heq : a = b) (bit : Bool),
          (clPowStepOut a bit i).val = (clPowStepOut b bit i).val := by
        intro a b heq _; subst heq; rfl
      cases k with
      | zero =>
        simp only [clPowLoopOut, Fin.val_cast]
        exact hstep_val (by simp [clPowLen]) (e.testBit 0)
      | succ j =>
        simp only [clPowLoopOut, Fin.val_cast]
        have hge := clPowLen_ge_bit0 e j
        exact hstep_val (by rw [clPowLen]; omega) (e.testBit 0)
    refine ⟨?_, by rw [hout]; exact hr.2⟩
    rw [hout, hr.1, hz1, hst.1, ZMod.natCast_zmod_val]
    apply congrArg ZMod.val
    have hdecomp : e % 2 ^ (k + 1) = (if e.testBit k then 2 ^ k else 0) + e % 2 ^ k := by
      have hdiv : e % 2 ^ (k + 1) = 2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k := by
        have hlt : 2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k < 2 ^ (k + 1) := by
          have h1 : (e / 2 ^ k) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
          have h2 : e % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          rw [pow_succ]
          calc 2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k
              ≤ 2 ^ k * 1 + e % 2 ^ k := Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _
            _ < 2 ^ k * 1 + 2 ^ k := Nat.add_lt_add_left h2 _
            _ = 2 ^ k * 2 := by ring
        have heq : e = 2 ^ (k + 1) * ((e / 2 ^ k) / 2) + (2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k) := by
          rw [pow_succ]
          calc e = 2 ^ k * (e / 2 ^ k) + e % 2 ^ k := (Nat.div_add_mod e (2 ^ k)).symm
            _ = 2 ^ k * (2 * ((e / 2 ^ k) / 2) + (e / 2 ^ k) % 2) + e % 2 ^ k := by
                rw [Nat.div_add_mod (e / 2 ^ k) 2]
            _ = 2 ^ k * 2 * ((e / 2 ^ k) / 2) + (2 ^ k * ((e / 2 ^ k) % 2) + e % 2 ^ k) := by ring
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
      have hlt2 : (e / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hb : (e / 2 ^ k) % 2 = 1
      · simp [hb]
      · have h0 : (e / 2 ^ k) % 2 = 0 := by omega
        simp [h0]
    rw [hdecomp, pow_add, mul_pow, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']]
    cases e.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_pow, pow_zero, zero_add, one_mul, pow_one, ← pow_succ]
    · simp only [↓reduceIte]; ring

/-- Classical modular inversion `z⁻¹ = z^(p - 2) mod p` (`≤ 1.042B` measurements, `0` T-gates). -/
def clInvLen : Nat := 256 + clPowLen (ECDSAAdd.p - 2) 256

theorem clInvLen_le : clInvLen ≤ 1041629440 := by
  unfold clInvLen
  have := clPowLen_le (ECDSAAdd.p - 2) 256
  omega

def clInvModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (z : ClVec 256 s) : Straight n s (s + clInvLen) :=
  let s1 := s + 256
  let p0 : Straight n s s1 := clConstVecP cl0 256 s 1
  let acc0 : ClVec 256 s1 := slotVec 256 s 0 1 s1 (fun i => by omega)
  let pLoop : Straight n s1 (s1 + clPowLen (ECDSAAdd.p - 2) 256) :=
    clPowLoop cl0 cl1 (ECDSAAdd.p - 2) z 256 s1 (by omega) acc0
  castStraight (by unfold clInvLen; omega) (p0.append pLoop)

def clInvModPOut (s : Nat) : ClVec 256 (s + clInvLen) :=
  fun i => Fin.cast (by unfold clInvLen; omega)
    (clPowLoopOut (ECDSAAdd.p - 2) 256 (s + 256) (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) i)

theorem clInvModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (z : ClVec 256 s) :
    ClSpec cl0 cl1 (clInvModP (n := n) cl0 cl1 s z) (fun h h' =>
      clVecVal z h < ECDSAAdd.p → (clVecVal z h : ShorECDLP.Fp) ≠ 0 →
      clVecVal (clInvModPOut s) h' = ((clVecVal z h : ShorECDLP.Fp)⁻¹).val ∧
      clVecVal (clInvModPOut s) h' < ECDSAAdd.p) := by
  unfold clInvModP
  refine (ClSpec.castEnd (show s + 256 + clPowLen (ECDSAAdd.p - 2) 256 = s + clInvLen by unfold clInvLen; omega)
    ((clConstVecP_spec (n := n) cl0 cl1 256 s 1).seq
      (clPowLoop_spec (n := n) cl0 cl1 hne (ECDSAAdd.p - 2) z 256 (s + 256) (by omega)
        (slotVec 256 s 0 1 (s + 256) (fun j => by omega))))).weaken ?_
  intro h h' _ ⟨h1, hpr1, hpr2, h1c, hlp⟩ hz hznz
  have hz1 : clVecVal (castVec (by omega : s ≤ s + 256) z) h1 = clVecVal z h := clVecVal_castVec _ z h h1 hpr1
  have h1' : clVecVal (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) h1 = 1 := by
    rw [h1c]; exact Nat.mod_eq_of_lt (by decide)
  have h1_lt : clVecVal (slotVec 256 s 0 1 (s + 256) (fun j => by omega)) h1 < ECDSAAdd.p := by
    rw [h1']; exact by norm_num [ECDSAAdd.p]
  have hr := hlp (hz1 ▸ hz) h1_lt
  have hout : clVecVal (clInvModPOut s) h' =
      clVecVal (clPowLoopOut (ECDSAAdd.p - 2) 256 (s + 256) (slotVec 256 s 0 1 (s + 256) (fun j => by omega)))
        (fun i => h' (Fin.cast (by unfold clInvLen; omega) i)) := by
    apply clVecVal_congr_end; intro i; rfl
  refine ⟨?_, by rw [hout]; exact hr.2⟩
  rw [hout, hr.1, hz1, h1']
  apply congrArg ZMod.val
  have hmod : (ECDSAAdd.p - 2) % 2 ^ 256 = ShorECDLP.p - 2 :=
    Nat.mod_eq_of_lt (by have := p_lt_two256; omega)
  rw [Nat.cast_one, one_pow, one_mul, hmod]
  have hflt : (clVecVal z h : ShorECDLP.Fp) ^ (ShorECDLP.p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hznz
  have hpow : (clVecVal z h : ShorECDLP.Fp) * (clVecVal z h : ShorECDLP.Fp) ^ (ShorECDLP.p - 2) = 1 := by
    rw [← pow_succ', show ShorECDLP.p - 2 + 1 = ShorECDLP.p - 1 by norm_num [ShorECDLP.p], hflt]
  exact mul_left_cancel₀ hznz (hpow.trans (mul_inv_cancel₀ hznz).symm)

attribute [local irreducible] clInvLen clInvModP clInvModPOut

/-! ## Section 2. Branch-Free Jacobian Mixed Addition (`clJacMixAdd`) & Soundness -/

/-- Pure Jacobian mixed addition algebra `(X1, Y1, Z1) + (x2, y2, 1)` over `Fp` (for `Z1 ≠ 0`, `x2 * Z1^2 ≠ X1`). -/
theorem jacMixAdd_affine_sound (X1 Y1 Z1 x2 y2
    Z1Z1 U2 Z1Z1Z1 S2 H R HH HHH V X3 Y3 Z3 : ShorECDLP.Fp)
    (hZ1 : Z1 ≠ 0) (hx_ne : X1 / Z1 ^ 2 ≠ x2)
    (h1 : Z1Z1 = Z1 * Z1) (h2 : U2 = x2 * Z1Z1) (h3 : Z1Z1Z1 = Z1 * Z1Z1)
    (h4 : S2 = y2 * Z1Z1Z1) (h5 : H = U2 - X1) (h6 : R = S2 - Y1)
    (h7 : HH = H * H) (h8 : HHH = H * HH) (h9 : V = X1 * HH)
    (h10 : X3 = R * R - HHH - (V + V)) (h11 : Y3 = R * (V - X3) - Y1 * HHH)
    (h12 : Z3 = Z1 * H) :
    Z3 ≠ 0 ∧
    X3 / Z3 ^ 2 = Secp256k1.genericX (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) x2 y2 ∧
    Y3 / Z3 ^ 3 = Secp256k1.genericY (X1 / Z1 ^ 2) (Y1 / Z1 ^ 3) x2 y2 := by
  subst h12; subst h11; subst h10; subst h9; subst h8; subst h7; subst h6; subst h5; subst h4; subst h3; subst h2; subst h1
  have hZ1_2 : Z1 ^ 2 ≠ 0 := pow_ne_zero 2 hZ1
  have hZ1_3 : Z1 ^ 3 ≠ 0 := pow_ne_zero 3 hZ1
  set x1 : ShorECDLP.Fp := X1 / Z1 ^ 2
  set y1 : ShorECDLP.Fp := Y1 / Z1 ^ 3
  have hX1 : X1 = x1 * Z1 ^ 2 := (div_mul_cancel₀ X1 hZ1_2).symm
  have hY1 : Y1 = y1 * Z1 ^ 3 := (div_mul_cancel₀ Y1 hZ1_3).symm
  have hden : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
  have hden' : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hH_eq : x2 * (Z1 * Z1) - X1 = (x2 - x1) * Z1 ^ 2 := by rw [hX1]; ring
  have hH : x2 * (Z1 * Z1) - X1 ≠ 0 := by rw [hH_eq]; exact mul_ne_zero hden' hZ1_2
  have hZ3 : Z1 * (x2 * (Z1 * Z1) - X1) ≠ 0 := mul_ne_zero hZ1 hH
  refine ⟨hZ3, ?_, ?_⟩
  · unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
    rw [hX1, hY1]
    have hZ3' : Z1 * (x2 * (Z1 * Z1) - x1 * Z1 ^ 2) ≠ 0 := by rw [← hX1]; exact hZ3
    field_simp [hZ1, hden, hden', hZ3']
    ring
  · unfold Secp256k1.genericY Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
    rw [hX1, hY1]
    have hZ3' : Z1 * (x2 * (Z1 * Z1) - x1 * Z1 ^ 2) ≠ 0 := by rw [← hX1]; exact hZ3
    field_simp [hZ1, hden, hden', hZ3']
    ring

/-- Fixed measurement increment for one conditional Jacobian mixed addition (`22,426,671` measurements). -/
def jacStepLen : Nat := 22426671

/-- Classical conditional Jacobian mixed addition: if `sel` is `true`, updates `(X1, Y1, Z1)` by
    adding constant affine `(x2, y2)`; if `sel` is `false`, preserves `(X1, Y1, Z1)`. -/
def clJacMixAdd {n : Nat} (cl0 cl1 : Wire) (s : Nat) (sel : Fin s)
    (X1 Y1 Z1 : ClVec 256 s) (x2 y2 : Nat) : Straight n s (s + jacStepLen) :=
  -- 0. Load constants x2, y2 (+512)
  let s0a := s + 256
  let p0a : Straight n s s0a := clConstVecP cl0 256 s x2
  let vX2 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let p0b : Straight n s0a s0b := clConstVecP cl0 256 s0a y2
  let vY2 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  -- 1. Z1Z1 = Z1 * Z1
  let s1 := s0b + 2034432
  let p1 : Straight n s0b s1 := clMulModP cl0 cl1 s0b (castVec (by omega) Z1) (castVec (by omega) Z1)
  let vZ1Z1 := clMulModPOut s0b
  -- 2. U2 = x2 * Z1Z1
  let s2 := s1 + 2034432
  let p2 : Straight n s1 s2 := clMulModP cl0 cl1 s1 (castVec (by omega) vX2) vZ1Z1
  let vU2 := clMulModPOut s1
  -- 3. Z1Z1Z1 = Z1 * Z1Z1
  let s3 := s2 + 2034432
  let p3 : Straight n s2 s3 := clMulModP cl0 cl1 s2 (castVec (by omega) Z1) (castVec (by omega) vZ1Z1)
  let vZ1Z1Z1 := clMulModPOut s2
  -- 4. S2 = y2 * Z1Z1Z1
  let s4 := s3 + 2034432
  let p4 : Straight n s3 s4 := clMulModP cl0 cl1 s3 (castVec (by omega) vY2) vZ1Z1Z1
  let vS2 := clMulModPOut s3
  -- 5. H = U2 - X1
  let s5 := s4 + 6919
  let p5 : Straight n s4 s5 := clSubModP cl0 cl1 s4 (castVec (by omega) vU2) (castVec (by omega) X1)
  let vH := clSubModPOut s4
  -- 6. R = S2 - Y1
  let s6 := s5 + 6919
  let p6 : Straight n s5 s6 := clSubModP cl0 cl1 s5 (castVec (by omega) vS2) (castVec (by omega) Y1)
  let vR := clSubModPOut s5
  -- 7. HH = H * H
  let s7 := s6 + 2034432
  let p7 : Straight n s6 s7 := clMulModP cl0 cl1 s6 (castVec (by omega) vH) (castVec (by omega) vH)
  let vHH := clMulModPOut s6
  -- 8. HHH = H * HH
  let s8 := s7 + 2034432
  let p8 : Straight n s7 s8 := clMulModP cl0 cl1 s7 (castVec (by omega) vH) vHH
  let vHHH := clMulModPOut s7
  -- 9. V = X1 * HH
  let s9 := s8 + 2034432
  let p9 : Straight n s8 s9 := clMulModP cl0 cl1 s8 (castVec (by omega) X1) (castVec (by omega) vHH)
  let vV := clMulModPOut s8
  -- 10. RR = R * R
  let s10 := s9 + 2034432
  let p10 : Straight n s9 s10 := clMulModP cl0 cl1 s9 (castVec (by omega) vR) (castVec (by omega) vR)
  let vRR := clMulModPOut s9
  -- 11. twoV = V + V
  let s11 := s10 + 3589
  let p11 : Straight n s10 s11 := clAddModP cl0 cl1 s10 (castVec (by omega) vV) (castVec (by omega) vV)
  let v2V := clAddModPOut s10
  -- 12. X3a = RR - HHH
  let s12 := s11 + 6919
  let p12 : Straight n s11 s12 := clSubModP cl0 cl1 s11 (castVec (by omega) vRR) (castVec (by omega) vHHH)
  let vX3a := clSubModPOut s11
  -- 13. X3 = X3a - twoV
  let s13 := s12 + 6919
  let p13 : Straight n s12 s13 := clSubModP cl0 cl1 s12 vX3a (castVec (by omega) v2V)
  let vX3 := clSubModPOut s12
  -- 14. VmX3 = V - X3
  let s14 := s13 + 6919
  let p14 : Straight n s13 s14 := clSubModP cl0 cl1 s13 (castVec (by omega) vV) vX3
  let vVmX3 := clSubModPOut s13
  -- 15. RVmX3 = R * VmX3
  let s15 := s14 + 2034432
  let p15 : Straight n s14 s15 := clMulModP cl0 cl1 s14 (castVec (by omega) vR) vVmX3
  let vRVmX3 := clMulModPOut s14
  -- 16. Y1HHH = Y1 * HHH
  let s16 := s15 + 2034432
  let p16 : Straight n s15 s16 := clMulModP cl0 cl1 s15 (castVec (by omega) Y1) (castVec (by omega) vHHH)
  let vY1HHH := clMulModPOut s15
  -- 17. Y3 = RVmX3 - Y1HHH
  let s17 := s16 + 6919
  let p17 : Straight n s16 s17 := clSubModP cl0 cl1 s16 (castVec (by omega) vRVmX3) vY1HHH
  let vY3 := clSubModPOut s16
  -- 18. Z3 = Z1 * H
  let s18 := s17 + 2034432
  let p18 : Straight n s17 s18 := clMulModP cl0 cl1 s17 (castVec (by omega) Z1) (castVec (by omega) vH)
  let vZ3 := clMulModPOut s17
  -- 19-21. Conditional mux on `sel` (+2304)
  let s19 := s18 + 3 * 256
  let p19 : Straight n s18 s19 := clMuxVecP cl0 cl1 256 s18 (Fin.castLE (by omega) sel) (castVec (by omega) vX3) (castVec (by omega) X1)
  let s20 := s19 + 3 * 256
  let p20 : Straight n s19 s20 := clMuxVecP cl0 cl1 256 s19 (Fin.castLE (by omega) sel) (castVec (by omega) vY3) (castVec (by omega) Y1)
  let s21 := s20 + 3 * 256
  let p21 : Straight n s20 s21 := clMuxVecP cl0 cl1 256 s20 (Fin.castLE (by omega) sel) (castVec (by omega) vZ3) (castVec (by omega) Z1)
  let pA := (((((p0a.append p0b).append p1).append p2).append p3).append p4).append p5
  let pB := (((((p6.append p7).append p8).append p9).append p10).append p11).append p12
  let pC := (((((((p13.append p14).append p15).append p16).append p17).append p18).append p19).append p20).append p21
  castStraight (by unfold jacStepLen; omega) ((pA.append pB).append pC)

def clJacOutX (s : Nat) : ClVec 256 (s + jacStepLen) :=
  fun i => Fin.cast (by unfold jacStepLen; omega)
    (Fin.castLE (by omega : s + 22424367 + 3 * 256 ≤ s + 22426671)
      (slotVec 256 (s + 22424367) 2 3 (s + 22424367 + 3 * 256) (fun j => by omega) i))

def clJacOutY (s : Nat) : ClVec 256 (s + jacStepLen) :=
  fun i => Fin.cast (by unfold jacStepLen; omega)
    (Fin.castLE (by omega : s + 22425135 + 3 * 256 ≤ s + 22426671)
      (slotVec 256 (s + 22425135) 2 3 (s + 22425135 + 3 * 256) (fun j => by omega) i))

def clJacOutZ (s : Nat) : ClVec 256 (s + jacStepLen) :=
  fun i => Fin.cast (by unfold jacStepLen; omega)
    (slotVec 256 (s + 22425903) 2 3 (s + 22425903 + 3 * 256) (fun j => by omega) i)

/-- Jacobian representation predicate: `(X, Y, Z)` are `< p`, `Z ≠ 0`, and `(X/Z^2, Y/Z^3) = affine(P)`. -/
def JacRep (X Y Z : Nat) (P : Point) : Prop :=
  X < ECDSAAdd.p ∧ Y < ECDSAAdd.p ∧ Z < ECDSAAdd.p ∧
  (Z : ShorECDLP.Fp) ≠ 0 ∧
  Secp256k1.coordinates P = some ((X : ShorECDLP.Fp) / (Z : ShorECDLP.Fp) ^ 2,
                                  (Y : ShorECDLP.Fp) / (Z : ShorECDLP.Fp) ^ 3)

/-- Flat non-branching `ClSpec` sequencer avoiding exponential `hp.hle` / `Exists` blowup. -/
private theorem ClSpec.seqWith {n s m e : Nat} {cl0 cl1 : Wire}
    {p : Straight n s m} {q : Straight n m e}
    {P : (Fin s → Bool) → (Fin m → Bool) → Prop}
    {Q : (Fin m → Bool) → (Fin e → Bool) → Prop}
    {R : (Fin s → Bool) → (Fin e → Bool) → Prop}
    (hsm : s ≤ m) (hme : m ≤ e)
    (hp : ClSpec cl0 cl1 p P) (hq : ClSpec cl0 cl1 q Q)
    (himp : ∀ h h1 h2,
      (∀ i : Fin s, h1 (Fin.castLE hsm i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE hme j) = h1 j) →
      P h h1 → Q h1 h2 → R h h2) :
    ClSpec cl0 cl1 (p.append q) R := by
  obtain ⟨ev1, hsd1, hpr1, hP1⟩ := hp.exists_eval
  obtain ⟨ev2, hsd2, hpr2, hQ2⟩ := hq.exists_eval
  let a : ClOp n cl0 cl1 s m := ⟨hsm, p, ev1, hpr1, hsd1⟩
  let b : ClOp n cl0 cl1 m e := ⟨hme, q, ev2, hpr2, hsd2⟩
  let ab := a.seq b
  have hslots : (p.append q).gateSlots ≤ 6 * (e - s) := by
    rw [straight_append_gateSlots]; have := hp.slots; have := hq.slots; omega
  exact ⟨ab.hle, hslots, ab.eval, ab.sound, ab.pres,
    fun h => himp h (ev1 h) (ev2 (ev1 h)) (hpr1 h) (hpr2 (ev1 h)) (hP1 h) (hQ2 (ev1 h))⟩

private theorem ClSpec.castEndWith {n s e e' : Nat} {cl0 cl1 : Wire}
    {p : Straight n s e} {P : (Fin s → Bool) → (Fin e → Bool) → Prop}
    {Q : (Fin s → Bool) → (Fin e' → Bool) → Prop}
    (heq : e = e') (hp : ClSpec cl0 cl1 p P)
    (himp : ∀ h (h' : Fin e' → Bool),
      P h (fun i => h' (Fin.cast heq i)) → Q h h') :
    ClSpec cl0 cl1 (castStraight heq p) Q := by
  subst heq
  exact hp.weaken (fun h h' _ hP => himp h h' hP)

set_option maxHeartbeats 2500000 in
theorem clJacMixAdd_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (sel : Fin s) (X1 Y1 Z1 : ClVec 256 s) (P Q : Point)
    (x2 y2 : Nat) (hx2 : x2 < ECDSAAdd.p) (hy2 : y2 < ECDSAAdd.p)
    (hQ : Secp256k1.coordinates Q = some ((x2 : ShorECDLP.Fp), (y2 : ShorECDLP.Fp)))
    (hPQ_ne : P ≠ Q) (hPQ_neg : P ≠ -Q) :
    ClSpec cl0 cl1 (clJacMixAdd (n := n) cl0 cl1 s sel X1 Y1 Z1 x2 y2) (fun h h' =>
      JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
      JacRep (clVecVal (clJacOutX s) h') (clVecVal (clJacOutY s) h') (clVecVal (clJacOutZ s) h')
        (if h sel then P + Q else P)) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  unfold clJacMixAdd
  let s0a := s + 256
  let vX2 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let vY2 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  let s1 := s0b + 2034432; let vZ1Z1 := clMulModPOut s0b
  let s2 := s1 + 2034432; let vU2 := clMulModPOut s1
  let s3 := s2 + 2034432; let vZ1Z1Z1 := clMulModPOut s2
  let s4 := s3 + 2034432; let vS2 := clMulModPOut s3
  let s5 := s4 + 6919; let vH := clSubModPOut s4
  let s6 := s5 + 6919; let vR := clSubModPOut s5
  let s7 := s6 + 2034432; let vHH := clMulModPOut s6
  let s8 := s7 + 2034432; let vHHH := clMulModPOut s7
  let s9 := s8 + 2034432; let vV := clMulModPOut s8
  let s10 := s9 + 2034432; let vRR := clMulModPOut s9
  let s11 := s10 + 3589; let v2V := clAddModPOut s10
  let s12 := s11 + 6919; let vX3a := clSubModPOut s11
  let s13 := s12 + 6919; let vX3 := clSubModPOut s12
  let s14 := s13 + 6919; let vVmX3 := clSubModPOut s13
  let s15 := s14 + 2034432; let vRVmX3 := clMulModPOut s14
  let s16 := s15 + 2034432; let vY1HHH := clMulModPOut s15
  let s17 := s16 + 6919; let vY3 := clSubModPOut s16
  let s18 := s17 + 2034432; let vZ3 := clMulModPOut s17
  let s19 := s18 + 3 * 256
  let s20 := s19 + 3 * 256
  let s21 := s20 + 3 * 256
  -- Helper for transporting `castVec` across a single step prefix
  have htr : ∀ {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (v : ClVec 256 a)
      (hb : Fin b → Bool) (hc : Fin c → Bool),
      (∀ j : Fin b, hc (Fin.castLE hbc j) = hb j) →
      clVecVal (castVec (hab.trans hbc) v) hc = clVecVal (castVec hab v) hb := by
    intro a b c hab hbc v hb hc hpr
    apply clVecVal_congr_end; intro i
    simpa only [castVec, Fin.castLE_castLE] using hpr (Fin.castLE hab (v i))
  -- Block A (`s -> s5`): computes `vS2` and `vH`
  have hA0b : ClSpec cl0 cl1
      ((clConstVecP (n := n) cl0 256 s x2).append (clConstVecP cl0 256 s0a y2))
      (fun _ h0b => clVecVal (castVec (by omega) vX2) h0b = x2 ∧ clVecVal vY2 h0b = y2) :=
    ClSpec.seqWith (by omega) (by omega)
      (clConstVecP_spec (n := n) cl0 cl1 256 s x2)
      (clConstVecP_spec (n := n) cl0 cl1 256 s0a y2)
      (fun _ h0a h0b _ hpr e0a e0b =>
        ⟨by rw [clVecVal_castVec _ _ h0a h0b hpr, e0a]; exact Nat.mod_eq_of_lt (hx2.trans p_lt_two256),
         by rw [e0b]; exact Nat.mod_eq_of_lt (hy2.trans p_lt_two256)⟩)
  have hA1 : ClSpec cl0 cl1 _
      (fun h h1 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vX2) h1 = x2 ∧
        clVecVal (castVec (by omega) vY2) h1 = y2 ∧
        clVecVal vZ1Z1 h1 < ECDSAAdd.p ∧
        (clVecVal vZ1Z1 h1 : ShorECDLP.Fp) = (clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hA0b
      (clMulModP_spec (n := n) cl0 cl1 hne s0b (castVec (by omega) Z1) (castVec (by omega) Z1))
      (fun h h0b h1 hp1 hp2 e0 e1 hr => by
        have hZ : clVecVal (castVec (by omega) Z1) h0b = clVecVal Z1 h := clVecVal_castVec _ _ h h0b hp1
        have hm := e1 (hZ ▸ hr.2.2.1) (hZ ▸ hr.2.2.1)
        exact ⟨(htr (by omega) (by omega) vX2 h0b h1 hp2).trans e0.1,
               (clVecVal_castVec _ _ h0b h1 hp2).trans e0.2,
               hm.2, by rw [hm.1, hZ, ZMod.natCast_zmod_val]⟩)
  have hA2 : ClSpec cl0 cl1 _
      (fun h h2 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vY2) h2 = y2 ∧
        clVecVal (castVec (by omega) vZ1Z1) h2 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZ1Z1) h2 : ShorECDLP.Fp) = (clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp) ∧
        clVecVal vU2 h2 < ECDSAAdd.p ∧
        (clVecVal vU2 h2 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hA1
      (clMulModP_spec (n := n) cl0 cl1 hne s1 (castVec (by omega) vX2) vZ1Z1)
      (fun h h1 h2 _ hp2 e1 e2 hr => by
        obtain ⟨hx, hy, hzz_lt, hzz_fp⟩ := e1 hr
        have hm := e2 (hx ▸ hx2) hzz_lt
        have hzz2 := clVecVal_castVec (by omega : s1 ≤ s2) vZ1Z1 h1 h2 hp2
        exact ⟨(htr (by omega) (by omega) vY2 h1 h2 hp2).trans hy,
               hzz2 ▸ hzz_lt, by rw [hzz2, hzz_fp],
               hm.2, by rw [hm.1, hx, ZMod.natCast_zmod_val, hzz_fp]⟩)
  have hA3 : ClSpec cl0 cl1 _
      (fun h h3 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vY2) h3 = y2 ∧
        clVecVal (castVec (by omega) vU2) h3 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vU2) h3 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) ∧
        clVecVal vZ1Z1Z1 h3 < ECDSAAdd.p ∧
        (clVecVal vZ1Z1Z1 h3 : ShorECDLP.Fp) = (clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hA2
      (clMulModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) Z1) (castVec (by omega) vZ1Z1))
      (fun h h2 h3 hp1 hp2 e2 e3 hr => by
        obtain ⟨hy, hzz_lt, hzz_fp, hu_lt, hu_fp⟩ := e2 hr
        have hZ : clVecVal (castVec (by omega) Z1) h2 = clVecVal Z1 h := clVecVal_castVec _ _ h h2 hp1
        have hm := e3 (hZ ▸ hr.2.2.1) hzz_lt
        have hu3 := clVecVal_castVec (by omega : s2 ≤ s3) vU2 h2 h3 hp2
        exact ⟨(htr (by omega) (by omega) vY2 h2 h3 hp2).trans hy,
               hu3 ▸ hu_lt, by rw [hu3, hu_fp],
               hm.2, by rw [hm.1, hZ, ZMod.natCast_zmod_val, hzz_fp]⟩)
  have hA4 : ClSpec cl0 cl1 _
      (fun h h4 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vU2) h4 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vU2) h4 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) ∧
        clVecVal vS2 h4 < ECDSAAdd.p ∧
        (clVecVal vS2 h4 : ShorECDLP.Fp) = (y2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)))) :=
    ClSpec.seqWith (by omega) (by omega) hA3
      (clMulModP_spec (n := n) cl0 cl1 hne s3 (castVec (by omega) vY2) vZ1Z1Z1)
      (fun h h3 h4 _ hp2 e3 e4 hr => by
        obtain ⟨hy, hu_lt, hu_fp, hzzz_lt, hzzz_fp⟩ := e3 hr
        have hm := e4 (hy ▸ hy2) hzzz_lt
        have hu4 := htr (by omega) (by omega) vU2 h3 h4 hp2
        exact ⟨hu4 ▸ hu_lt, by rw [hu4, hu_fp],
               hm.2, by rw [hm.1, hy, ZMod.natCast_zmod_val, hzzz_fp]⟩)
  have hA : ClSpec cl0 cl1 _
      (fun h h5 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) = (y2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) ∧
        clVecVal vH h5 < ECDSAAdd.p ∧
        (clVecVal vH h5 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) - (clVecVal X1 h : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hA4
      (clSubModP_spec (n := n) cl0 cl1 hne s4 (castVec (by omega) vU2) (castVec (by omega) X1))
      (fun h h4 h5 hp1 hp2 e4 e5 hr => by
        obtain ⟨hu_lt, hu_fp, hs2_lt, hs2_fp⟩ := e4 hr
        have hX : clVecVal (castVec (by omega) X1) h4 = clVecVal X1 h := clVecVal_castVec _ _ h h4 hp1
        have hm := e5 hu_lt (hX ▸ hr.1)
        have hs25 := clVecVal_castVec (by omega : s4 ≤ s5) vS2 h4 h5 hp2
        exact ⟨hs25 ▸ hs2_lt, by rw [hs25, hs2_fp],
               hm.2, by rw [hm.1, hX, ZMod.natCast_zmod_val, hu_fp]⟩)
  -- Block B (`s5 -> s12`): computes `vR, vHHH, vV, v2V, vX3a`
  have hB7 : ClSpec cl0 cl1 _
      (fun h5 h7 =>
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h7 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h7 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal vHH h7 < ECDSAAdd.p ∧
        (clVecVal vHH h7 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega)
      (clSubModP_spec (n := n) cl0 cl1 hne s5 (castVec (by omega) vS2) (castVec (by omega) Y1))
      (clMulModP_spec (n := n) cl0 cl1 hne s6 (castVec (by omega) vH) (castVec (by omega) vH))
      (fun h5 h6 h7 hp1 hp2 e6 e7 hs2 hy hh => by
        have hm6 := e6 hs2 hy
        have hH6 : clVecVal (castVec (by omega) vH) h6 = clVecVal vH h5 := clVecVal_castVec _ _ h5 h6 hp1
        have hm7 := e7 (hH6 ▸ hh) (hH6 ▸ hh)
        have hR7 := clVecVal_castVec (by omega : s6 ≤ s7) vR h6 h7 hp2
        exact ⟨hR7 ▸ hm6.2, by rw [hR7, hm6.1, ZMod.natCast_zmod_val],
               hm7.2, by rw [hm7.1, hH6, ZMod.natCast_zmod_val]⟩)
  have hB8 : ClSpec cl0 cl1 _
      (fun h5 h8 =>
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h8 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h8 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHH) h8 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHH) h8 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp) ∧
        clVecVal vHHH h8 < ECDSAAdd.p ∧
        (clVecVal vHHH h8 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hB7
      (clMulModP_spec (n := n) cl0 cl1 hne s7 (castVec (by omega) vH) vHH)
      (fun h5 h7 h8 hp1 hp2 e7 e8 hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhh_lt, hhh_fp⟩ := e7 hs2 hy hh
        have hH7 : clVecVal (castVec (by omega) vH) h7 = clVecVal vH h5 := clVecVal_castVec _ _ h5 h7 hp1
        have hm := e8 (hH7 ▸ hh) hhh_lt
        have hR8 := htr (by omega) (by omega) vR h7 h8 hp2
        have hHH8 := clVecVal_castVec (by omega : s7 ≤ s8) vHH h7 h8 hp2
        exact ⟨hR8 ▸ hr_lt, by rw [hR8, hr_fp], hHH8 ▸ hhh_lt, by rw [hHH8, hhh_fp],
               hm.2, by rw [hm.1, hH7, ZMod.natCast_zmod_val, hhh_fp]⟩)
  have hB9 : ClSpec cl0 cl1 _
      (fun h5 h9 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h9 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h9 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h9 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h9 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal vV h9 < ECDSAAdd.p ∧
        (clVecVal vV h9 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hB8
      (clMulModP_spec (n := n) cl0 cl1 hne s8 (castVec (by omega) X1) (castVec (by omega) vHH))
      (fun h5 h8 h9 hp1 hp2 e8 e9 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhh_lt, hhh_fp, hhhh_lt, hhhh_fp⟩ := e8 hs2 hy hh
        have hX8 := htr (by omega) (by omega) X1 h5 h8 hp1
        have hm := e9 (hX8 ▸ hx) hhh_lt
        have hR9 := htr (by omega) (by omega) vR h8 h9 hp2
        have hHHH9 := clVecVal_castVec (by omega : s8 ≤ s9) vHHH h8 h9 hp2
        exact ⟨hR9 ▸ hr_lt, by rw [hR9, hr_fp], hHHH9 ▸ hhhh_lt, by rw [hHHH9, hhhh_fp],
               hm.2, by rw [hm.1, hX8, ZMod.natCast_zmod_val, hhh_fp]⟩)
  have hB10 : ClSpec cl0 cl1 _
      (fun h5 h10 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h10 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h10 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h10 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h10 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h10 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h10 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal vRR h10 < ECDSAAdd.p ∧
        (clVecVal vRR h10 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h10 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h10 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hB9
      (clMulModP_spec (n := n) cl0 cl1 hne s9 (castVec (by omega) vR) (castVec (by omega) vR))
      (fun h5 h9 h10 _ hp2 e9 e10 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp⟩ := e9 hx hs2 hy hh
        have hm := e10 hr_lt hr_lt
        have hR10 := htr (by omega) (by omega) vR h9 h10 hp2
        have hHHH10 := htr (by omega) (by omega) vHHH h9 h10 hp2
        have hV10 := clVecVal_castVec (by omega : s9 ≤ s10) vV h9 h10 hp2
        exact ⟨hR10 ▸ hr_lt, by rw [hR10, hr_fp], hHHH10 ▸ hhhh_lt, by rw [hHHH10, hhhh_fp],
               hV10 ▸ hv_lt, by rw [hV10, hv_fp], hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hR10]⟩)
  have hB11 : ClSpec cl0 cl1 _
      (fun h5 h11 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h11 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vRR) h11 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vRR) h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h11 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h11 : ShorECDLP.Fp) ∧
        clVecVal v2V h11 < ECDSAAdd.p ∧
        (clVecVal v2V h11 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h11 : ShorECDLP.Fp) + (clVecVal (castVec (by omega) vV) h11 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hB10
      (clAddModP_spec (n := n) cl0 cl1 hne s10 (castVec (by omega) vV) (castVec (by omega) vV))
      (fun h5 h10 h11 _ hp2 e10 e11 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, hrr_lt, hrr_fp⟩ := e10 hx hs2 hy hh
        have hm := e11 hv_lt hv_lt
        have hR11 := htr (by omega) (by omega) vR h10 h11 hp2
        have hHHH11 := htr (by omega) (by omega) vHHH h10 h11 hp2
        have hV11 := htr (by omega) (by omega) vV h10 h11 hp2
        have hRR11 := clVecVal_castVec (by omega : s10 ≤ s11) vRR h10 h11 hp2
        exact ⟨hR11 ▸ hr_lt, by rw [hR11, hr_fp], hHHH11 ▸ hhhh_lt, by rw [hHHH11, hhhh_fp],
               hV11 ▸ hv_lt, by rw [hV11, hv_fp], hRR11 ▸ hrr_lt, by rw [hRR11, hR11, hrr_fp],
               by rw [hm]; exact Nat.mod_lt _ p_pos,
               by rw [hm, ZMod.natCast_mod, Nat.cast_add, hV11]⟩)
  have hB : ClSpec cl0 cl1 _
      (fun h5 h12 =>
        clVecVal (castVec (by omega) X1) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vS2) h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h5 < ECDSAAdd.p →
        clVecVal vH h5 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vS2) h5 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) Y1) h5 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) = (clVecVal vH h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) X1) h5 : ShorECDLP.Fp) * ((clVecVal vH h5 : ShorECDLP.Fp) * (clVecVal vH h5 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) + (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) ∧
        clVecVal vX3a h12 < ECDSAAdd.p ∧
        (clVecVal vX3a h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hB11
      (clSubModP_spec (n := n) cl0 cl1 hne s11 (castVec (by omega) vRR) (castVec (by omega) vHHH))
      (fun h5 h11 h12 _ hp2 e11 e12 hx hs2 hy hh => by
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, hrr_lt, hrr_fp, h2v_lt, h2v_fp⟩ := e11 hx hs2 hy hh
        have hm := e12 hrr_lt hhhh_lt
        have hR12 := htr (by omega) (by omega) vR h11 h12 hp2
        have hHHH12 := htr (by omega) (by omega) vHHH h11 h12 hp2
        have hV12 := htr (by omega) (by omega) vV h11 h12 hp2
        have h2V12 := clVecVal_castVec (by omega : s11 ≤ s12) v2V h11 h12 hp2
        exact ⟨hR12 ▸ hr_lt, by rw [hR12, hr_fp], hHHH12 ▸ hhhh_lt, by rw [hHHH12, hhhh_fp],
               hV12 ▸ hv_lt, by rw [hV12, hv_fp], h2V12 ▸ h2v_lt, by rw [h2V12, hV12, h2v_fp],
               hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hrr_fp, hR12, hHHH12]⟩)
  -- Block C (`s12 -> s21`): computes `vX3, vY3, vZ3` and muxes into `(s18, s19, s20)`
  have hC14 : ClSpec cl0 cl1 _
      (fun h12 h14 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h14 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h14 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal vVmX3 h14 < ECDSAAdd.p ∧
        (clVecVal vVmX3 h14 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h14 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega)
      (clSubModP_spec (n := n) cl0 cl1 hne s12 vX3a (castVec (by omega) v2V))
      (clSubModP_spec (n := n) cl0 cl1 hne s13 (castVec (by omega) vV) vX3)
      (fun h12 h13 h14 hp1 hp2 e13 e14 hx3a h2v hv => by
        have hm13 := e13 hx3a h2v
        have hV13 := htr (by omega) (by omega) vV h12 h13 hp1
        have hm14 := e14 (hV13 ▸ hv) hm13.2
        have hX3_14 := clVecVal_castVec (by omega : s13 ≤ s14) vX3 h13 h14 hp2
        exact ⟨hX3_14 ▸ hm13.2, by rw [hX3_14, hm13.1, ZMod.natCast_zmod_val],
               hm14.2, by rw [hm14.1, hV13, ZMod.natCast_zmod_val, hX3_14]⟩)
  have hC15 : ClSpec cl0 cl1 _
      (fun h12 h15 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h15 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h15 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal vRVmX3 h15 < ECDSAAdd.p ∧
        (clVecVal vRVmX3 h15 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h15 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hC14
      (clMulModP_spec (n := n) cl0 cl1 hne s14 (castVec (by omega) vR) vVmX3)
      (fun h12 h14 h15 hp1 hp2 e14 e15 hx3a h2v hv hr => by
        obtain ⟨hx3_lt, hx3_fp, hvm_lt, hvm_fp⟩ := e14 hx3a h2v hv
        have hR14 := htr (by omega) (by omega) vR h12 h14 hp1
        have hm := e15 (hR14 ▸ hr) hvm_lt
        have hX3_15 := htr (by omega) (by omega) vX3 h14 h15 hp2
        exact ⟨hX3_15 ▸ hx3_lt, by rw [hX3_15, hx3_fp],
               hm.2, by rw [hm.1, hR14, ZMod.natCast_zmod_val, hvm_fp, hX3_15]⟩)
  have hC16 : ClSpec cl0 cl1 _
      (fun h12 h16 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h16 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h16 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vRVmX3) h16 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vRVmX3) h16 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h16 : ShorECDLP.Fp)) ∧
        clVecVal vY1HHH h16 < ECDSAAdd.p ∧
        (clVecVal vY1HHH h16 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hC15
      (clMulModP_spec (n := n) cl0 cl1 hne s15 (castVec (by omega) Y1) (castVec (by omega) vHHH))
      (fun h12 h15 h16 hp1 hp2 e15 e16 hx3a h2v hv hr hy hhhh => by
        obtain ⟨hx3_lt, hx3_fp, hrv_lt, hrv_fp⟩ := e15 hx3a h2v hv hr
        have hY15 := htr (by omega) (by omega) Y1 h12 h15 hp1
        have hHHH15 := htr (by omega) (by omega) vHHH h12 h15 hp1
        have hm := e16 (hY15 ▸ hy) (hHHH15 ▸ hhhh)
        have hX3_16 := htr (by omega) (by omega) vX3 h15 h16 hp2
        have hRV16 := clVecVal_castVec (by omega : s15 ≤ s16) vRVmX3 h15 h16 hp2
        exact ⟨hX3_16 ▸ hx3_lt, by rw [hX3_16, hx3_fp], hRV16 ▸ hrv_lt, by rw [hRV16, hX3_16, hrv_fp],
               hm.2, by rw [hm.1, hY15, hHHH15, ZMod.natCast_zmod_val]⟩)
  have hC17 : ClSpec cl0 cl1 _
      (fun h12 h17 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h17 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h17 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal vY3 h17 < ECDSAAdd.p ∧
        (clVecVal vY3 h17 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h17 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hC16
      (clSubModP_spec (n := n) cl0 cl1 hne s16 (castVec (by omega) vRVmX3) vY1HHH)
      (fun h12 h16 h17 _ hp2 e16 e17 hx3a h2v hv hr hy hhhh => by
        obtain ⟨hx3_lt, hx3_fp, hrv_lt, hrv_fp, hyh_lt, hyh_fp⟩ := e16 hx3a h2v hv hr hy hhhh
        have hm := e17 hrv_lt hyh_lt
        have hX3_17 := htr (by omega) (by omega) vX3 h16 h17 hp2
        exact ⟨hX3_17 ▸ hx3_lt, by rw [hX3_17, hx3_fp],
               hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hrv_fp, hyh_fp, hX3_17]⟩)
  have hC18 : ClSpec cl0 cl1 _
      (fun h12 h18 =>
        clVecVal vX3a h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
        clVecVal (castVec (by omega) vX3) h18 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vX3) h18 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vY3) h18 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vY3) h18 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h18 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
        clVecVal vZ3 h18 < ECDSAAdd.p ∧
        (clVecVal vZ3 h18 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hC17
      (clMulModP_spec (n := n) cl0 cl1 hne s17 (castVec (by omega) Z1) (castVec (by omega) vH))
      (fun h12 h17 h18 hp1 hp2 e17 e18 hx3a h2v hv hr hy hhhh hz hh => by
        obtain ⟨hx3_lt, hx3_fp, hy3_lt, hy3_fp⟩ := e17 hx3a h2v hv hr hy hhhh
        have hZ17 := htr (by omega) (by omega) Z1 h12 h17 hp1
        have hH17 := htr (by omega) (by omega) vH h12 h17 hp1
        have hm := e18 (hZ17 ▸ hz) (hH17 ▸ hh)
        have hX3_18 := htr (by omega) (by omega) vX3 h17 h18 hp2
        have hY3_18 := clVecVal_castVec (by omega : s17 ≤ s18) vY3 h17 h18 hp2
        exact ⟨hX3_18 ▸ hx3_lt, by rw [hX3_18, hx3_fp], hY3_18 ▸ hy3_lt, by rw [hY3_18, hX3_18, hy3_fp],
               hm.2, by rw [hm.1, hZ17, hH17, ZMod.natCast_zmod_val]⟩)
  let mX : ClVec 256 s19 := slotVec 256 s18 2 3 s19 (fun j => by omega)
  let mY : ClVec 256 s20 := slotVec 256 s19 2 3 s20 (fun j => by omega)
  let mZ : ClVec 256 s21 := slotVec 256 s20 2 3 s21 (fun j => by omega)
  have hC19 : ClSpec cl0 cl1 _
      (fun h12 h19 =>
        (clVecVal vX3a h12 < ECDSAAdd.p → clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vX3) h19 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vX3) h19 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vY3) h19 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vY3) h19 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h19 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vZ3) h19 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vZ3) h19 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal mX h19 = if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vX3) h19 else clVecVal (castVec (by omega) X1) h12) :=
    ClSpec.seqWith (by omega) (by omega) hC18
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s18 (Fin.castLE (by omega) sel) (castVec (by omega) vX3) (castVec (by omega) X1))
      (fun h12 h18 h19 hp1 hp2 e18 e19 => by
        have hX3_19 := htr (by omega) (by omega) vX3 h18 h19 hp2
        have hY3_19 := htr (by omega) (by omega) vY3 h18 h19 hp2
        have hZ3_19 := clVecVal_castVec (by omega : s18 ≤ s19) vZ3 h18 h19 hp2
        have hX18 := htr (by omega) (by omega) X1 h12 h18 hp1
        have hsel18 : h18 (Fin.castLE (by omega) sel) = h12 (Fin.castLE (by omega) sel) := by
          simpa only [Fin.castLE_castLE] using hp1 (Fin.castLE (by omega) sel)
        refine ⟨fun hx3a h2v hv hr hy hhhh hz hh => ?_, ?_⟩
        · obtain ⟨a, b, c, d, e, f⟩ := e18 hx3a h2v hv hr hy hhhh hz hh
          exact ⟨hX3_19 ▸ a, by rw [hX3_19, b], hY3_19 ▸ c, by rw [hY3_19, hX3_19, d], hZ3_19 ▸ e, by rw [hZ3_19, f]⟩
        · rw [e19, hsel18, hX3_19, hX18])
  have hC20 : ClSpec cl0 cl1 _
      (fun h12 h20 =>
        (clVecVal vX3a h12 < ECDSAAdd.p → clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vX3) h20 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vX3) h20 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vY3) h20 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vY3) h20 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h20 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vZ3) h20 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vZ3) h20 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) mX) h20 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vX3) h20 else clVecVal (castVec (by omega) X1) h12) ∧
        clVecVal mY h20 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vY3) h20 else clVecVal (castVec (by omega) Y1) h12)) :=
    ClSpec.seqWith (by omega) (by omega) hC19
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s19 (Fin.castLE (by omega) sel) (castVec (by omega) vY3) (castVec (by omega) Y1))
      (fun h12 h19 h20 hp1 hp2 e19 e20 => by
        have hX3_20 := htr (by omega) (by omega) vX3 h19 h20 hp2
        have hY3_20 := htr (by omega) (by omega) vY3 h19 h20 hp2
        have hZ3_20 := htr (by omega) (by omega) vZ3 h19 h20 hp2
        have hmX20 := clVecVal_castVec (by omega : s19 ≤ s20) mX h19 h20 hp2
        have hY19 := htr (by omega) (by omega) Y1 h12 h19 hp1
        have hsel19 : h19 (Fin.castLE (by omega) sel) = h12 (Fin.castLE (by omega) sel) := by
          simpa only [Fin.castLE_castLE] using hp1 (Fin.castLE (by omega) sel)
        refine ⟨fun hx3a h2v hv hr hy hhhh hz hh => ?_, by rw [hmX20, e19.2, hX3_20], by rw [e20, hsel19, hY3_20, hY19]⟩
        obtain ⟨a, b, c, d, e, f⟩ := e19.1 hx3a h2v hv hr hy hhhh hz hh
        exact ⟨hX3_20 ▸ a, by rw [hX3_20, b], hY3_20 ▸ c, by rw [hY3_20, hX3_20, d], hZ3_20 ▸ e, by rw [hZ3_20, f]⟩)
  have hC : ClSpec cl0 cl1 _
      (fun h12 h21 =>
        (clVecVal vX3a h12 < ECDSAAdd.p → clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Y1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) Z1) h12 < ECDSAAdd.p → clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p →
         clVecVal (castVec (by omega) vX3) h21 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vX3) h21 : ShorECDLP.Fp) = (clVecVal vX3a h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vY3) h21 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vY3) h21 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vX3) h21 : ShorECDLP.Fp)) - (clVecVal (castVec (by omega) Y1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) ∧
         clVecVal (castVec (by omega) vZ3) h21 < ECDSAAdd.p ∧
         (clVecVal (castVec (by omega) vZ3) h21 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) Z1) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) mX) h21 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vX3) h21 else clVecVal (castVec (by omega) X1) h12) ∧
        clVecVal (castVec (by omega) mY) h21 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vY3) h21 else clVecVal (castVec (by omega) Y1) h12) ∧
        clVecVal mZ h21 = (if h12 (Fin.castLE (by omega) sel) then clVecVal (castVec (by omega) vZ3) h21 else clVecVal (castVec (by omega) Z1) h12)) :=
    ClSpec.seqWith (by omega) (by omega) hC20
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s20 (Fin.castLE (by omega) sel) (castVec (by omega) vZ3) (castVec (by omega) Z1))
      (fun h12 h20 h21 hp1 hp2 e20 e21 => by
        have hX3_21 := htr (by omega) (by omega) vX3 h20 h21 hp2
        have hY3_21 := htr (by omega) (by omega) vY3 h20 h21 hp2
        have hZ3_21 := htr (by omega) (by omega) vZ3 h20 h21 hp2
        have hmX21 := htr (by omega) (by omega) mX h20 h21 hp2
        have hmY21 := clVecVal_castVec (by omega : s20 ≤ s21) mY h20 h21 hp2
        have hZ20 := htr (by omega) (by omega) Z1 h12 h20 hp1
        have hsel20 : h20 (Fin.castLE (by omega) sel) = h12 (Fin.castLE (by omega) sel) := by
          simpa only [Fin.castLE_castLE] using hp1 (Fin.castLE (by omega) sel)
        refine ⟨fun hx3a h2v hv hr hy hhhh hz hh => ?_,
          by rw [hmX21, e20.2.1, hX3_21], by rw [hmY21, e20.2.2, hY3_21], by rw [e21, hsel20, hZ3_21, hZ20]⟩
        obtain ⟨a, b, c, d, e, f⟩ := e20.1 hx3a h2v hv hr hy hhhh hz hh
        exact ⟨hX3_21 ▸ a, by rw [hX3_21, b], hY3_21 ▸ c, by rw [hY3_21, hX3_21, d], hZ3_21 ▸ e, by rw [hZ3_21, f]⟩)
  -- Combine `hA`, `hB`, `hC` cleanly via just 2 `seqWith` calls!
  have hAB : ClSpec cl0 cl1 _
      (fun h h12 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        clVecVal (castVec (by omega) vH) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) = (x2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp)) - (clVecVal X1 h : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vR) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) = (y2 : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * ((clVecVal Z1 h : ShorECDLP.Fp) * (clVecVal Z1 h : ShorECDLP.Fp))) - (clVecVal Y1 h : ShorECDLP.Fp) ∧
        clVecVal (castVec (by omega) vHHH) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) vV) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) = (clVecVal X1 h : ShorECDLP.Fp) * ((clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)) ∧
        clVecVal (castVec (by omega) v2V) h12 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) v2V) h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) + (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp) ∧
        clVecVal vX3a h12 < ECDSAAdd.p ∧
        (clVecVal vX3a h12 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp) - (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega) hA hB
      (fun h h5 h12 hp1 hp2 eA eB hr => by
        obtain ⟨hs2_lt, hs2_fp, hh_lt, hh_fp⟩ := eA hr
        have hX5 := clVecVal_castVec (by omega : s ≤ s5) X1 h h5 hp1
        have hY5 := clVecVal_castVec (by omega : s ≤ s5) Y1 h h5 hp1
        obtain ⟨hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, h2v_lt, h2v_fp, hx3a_lt, hx3a_fp⟩ :=
          eB (hX5 ▸ hr.1) hs2_lt (hY5 ▸ hr.2.1) hh_lt
        have hH12 := clVecVal_castVec (by omega : s5 ≤ s12) vH h5 h12 hp2
        exact ⟨hH12 ▸ hh_lt, by rw [hH12, hh_fp],
               hr_lt, by rw [hr_fp, hs2_fp, hY5],
               hhhh_lt, by rw [hhhh_fp, hH12],
               hv_lt, by rw [hv_fp, hX5, hH12],
               h2v_lt, h2v_fp, hx3a_lt, hx3a_fp⟩)
  have hs18_eq : s18 = s + 22424367 := by
    change (((((((((((((((((((s + 256) + 256) + 2034432) + 2034432) + 2034432) + 2034432) + 6919) + 6919) + 2034432) + 2034432) + 2034432) + 2034432) + 3589) + 6919) + 6919) + 6919) + 2034432) + 2034432) + 6919) + 2034432 = s + 22424367
    omega
  have hs21_eq : s21 = s + jacStepLen := by
    change ((s18 + 3 * 256) + 3 * 256) + 3 * 256 = s + jacStepLen
    rw [hs18_eq]; unfold jacStepLen; omega
  have hABC : ClSpec cl0 cl1 _
      (fun h h21 => JacRep (clVecVal X1 h) (clVecVal Y1 h) (clVecVal Z1 h) P →
        JacRep (clVecVal (castVec (by omega) mX) h21) (clVecVal (castVec (by omega) mY) h21)
          (clVecVal mZ h21) (if h sel then P + Q else P)) :=
    ClSpec.seqWith (by omega) (by omega) hAB hC
    (fun h h12 h21 hp1 _ eAB eC hr => by
      obtain ⟨hX1_lt, hY1_lt, hZ1_lt, hZ1_nz, hP_coord⟩ := hr
      obtain ⟨hh_lt, hh_fp, hr_lt, hr_fp, hhhh_lt, hhhh_fp, hv_lt, hv_fp, h2v_lt, h2v_fp, hx3a_lt, hx3a_fp⟩ := eAB ⟨hX1_lt, hY1_lt, hZ1_lt, hZ1_nz, hP_coord⟩
      have hX12 := clVecVal_castVec (by omega : s ≤ s12) X1 h h12 hp1
      have hY12 := clVecVal_castVec (by omega : s ≤ s12) Y1 h h12 hp1
      have hZ12 := clVecVal_castVec (by omega : s ≤ s12) Z1 h h12 hp1
      have hsel12 : h12 (Fin.castLE (by omega) sel) = h sel := hp1 sel
      obtain ⟨hx3_lt, hx3_fp, hy3_lt, hy3_fp, hz3_lt, hz3_fp⟩ :=
        eC.1 hx3a_lt h2v_lt hv_lt hr_lt (hY12 ▸ hY1_lt) hhhh_lt (hZ12 ▸ hZ1_lt) hh_lt
      have hmX : clVecVal (castVec (by omega) mX) h21 = if h sel then clVecVal (castVec (by omega) vX3) h21 else clVecVal X1 h := by
        rw [eC.2.1, hsel12, hX12]
      have hmY : clVecVal (castVec (by omega) mY) h21 = if h sel then clVecVal (castVec (by omega) vY3) h21 else clVecVal Y1 h := by
        rw [eC.2.2.1, hsel12, hY12]
      have hmZ : clVecVal mZ h21 = if h sel then clVecVal (castVec (by omega) vZ3) h21 else clVecVal Z1 h := by
        rw [eC.2.2.2, hsel12, hZ12]
      rw [hmX, hmY, hmZ]
      cases h sel
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hX1_lt, hY1_lt, hZ1_lt, hZ1_nz, hP_coord⟩
      · simp only [↓reduceIte]
        cases P with
        | zero => simp [Secp256k1.coordinates] at hP_coord
        | @some xP yP hP =>
          cases Q with
          | zero => simp [Secp256k1.coordinates] at hQ
          | @some xQ yQ hQns =>
            simp only [Secp256k1.coordinates_some, Option.some.injEq, Prod.mk.injEq] at hP_coord hQ
            obtain ⟨hxP, hyP⟩ := hP_coord
            obtain ⟨hxQ, hyQ⟩ := hQ
            let fX1 : ShorECDLP.Fp := (clVecVal X1 h : ShorECDLP.Fp)
            let fY1 : ShorECDLP.Fp := (clVecVal Y1 h : ShorECDLP.Fp)
            let fZ1 : ShorECDLP.Fp := (clVecVal Z1 h : ShorECDLP.Fp)
            let fx2 : ShorECDLP.Fp := (x2 : ShorECDLP.Fp)
            let fy2 : ShorECDLP.Fp := (y2 : ShorECDLP.Fp)
            have hx_ne : fX1 / fZ1 ^ 2 ≠ fx2 := by
              intro heq
              have hx_eq : xP = xQ := hxP.trans (heq.trans hxQ.symm)
              have hsq : yP ^ 2 = yQ ^ 2 := by
                have h1 := (Secp256k1.curve.toAffine.equation_iff xP yP).mp hP.left
                have h2 := (Secp256k1.curve.toAffine.equation_iff xQ yQ).mp hQns.left
                simp only [Secp256k1.curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h1 h2
                rw [hx_eq] at h1; exact h1.trans h2.symm
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy_eq | hy_neg
              · apply hPQ_ne; apply Secp256k1.coordinates_injective
                simp [Secp256k1.coordinates_some, hx_eq, hy_eq]
              · apply hPQ_neg; apply Secp256k1.coordinates_injective
                simp [Secp256k1.coordinates_some, hx_eq, hy_neg, WeierstrassCurve.Affine.Point.neg_some,
                  Secp256k1.negY_eq_neg, Secp256k1.curve, curveA, curveB]
            have hsound := jacMixAdd_affine_sound fX1 fY1 fZ1 fx2 fy2
              (fZ1 * fZ1) (fx2 * (fZ1 * fZ1)) (fZ1 * (fZ1 * fZ1)) (fy2 * (fZ1 * (fZ1 * fZ1)))
              (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vR) h12 : ShorECDLP.Fp)
              ((clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp) * (clVecVal (castVec (by omega) vH) h12 : ShorECDLP.Fp))
              (clVecVal (castVec (by omega) vHHH) h12 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vV) h12 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vX3) h21 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vY3) h21 : ShorECDLP.Fp)
              (clVecVal (castVec (by omega) vZ3) h21 : ShorECDLP.Fp)
              hZ1_nz hx_ne rfl rfl rfl rfl hh_fp hr_fp rfl hhhh_fp hv_fp
              (by rw [hx3_fp, hx3a_fp, h2v_fp])
              (by rw [hy3_fp, hY12])
              (by rw [hz3_fp, hZ12])
            have hadd_coord : Secp256k1.coordinates ((.some hP : Point) + (.some hQns : Point)) =
                some (Secp256k1.genericX (fX1 / fZ1 ^ 2) (fY1 / fZ1 ^ 3) fx2 fy2,
                      Secp256k1.genericY (fX1 / fZ1 ^ 2) (fY1 / fZ1 ^ 3) fx2 fy2) := by
              have hne' : xP ≠ xQ := fun h => hx_ne (hxP.symm.trans (h.trans hxQ))
              rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne', Secp256k1.coordinates_some]
              congr 1; apply Prod.ext
              · rw [← Secp256k1.genericX_eq_mathlib hne', hxP, hyP, hxQ, hyQ]
              · rw [← Secp256k1.genericY_eq_mathlib hne', hxP, hyP, hxQ, hyQ]
            refine ⟨hx3_lt, hy3_lt, hz3_lt, hsound.1, ?_⟩
            rw [hadd_coord]
            exact congrArg some (Prod.ext hsound.2.1.symm hsound.2.2.symm))
  refine ClSpec.castEndWith hs21_eq hABC ?_
  intro h h' hrep_end hr
  have houtX : clVecVal (clJacOutX s) h' = clVecVal (castVec (by omega) mX) (fun i => h' (Fin.cast hs21_eq i)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [clJacOutX, mX, castVec, slotVec, Fin.val_cast, Fin.val_castLE]; rw [hs18_eq]))
  have houtY : clVecVal (clJacOutY s) h' = clVecVal (castVec (by omega) mY) (fun i => h' (Fin.cast hs21_eq i)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [clJacOutY, mY, castVec, slotVec, Fin.val_cast, Fin.val_castLE, s19]; rw [hs18_eq]))
  have houtZ : clVecVal (clJacOutZ s) h' = clVecVal mZ (fun i => h' (Fin.cast hs21_eq i)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [clJacOutZ, mZ, slotVec, Fin.val_cast, s20, s19]; rw [hs18_eq]))
  rw [houtX, houtY, houtZ]
  exact hrep_end hr

attribute [local irreducible] jacStepLen clJacMixAdd clJacOutX clJacOutY clJacOutZ

/-! ## Section 3. 256-Bit Near-Uniform `R_0` Classical Synthesis & Loader -/

def r0Scalar (r0 k : Nat) : Nat := 2 ^ 254 + 1 + r0 % 2 ^ k
def r0PointAt (r0 k : Nat) : Point := (r0Scalar r0 k) • G

def r0Scalar255 (r0 : Nat) : Nat :=
  if (r0 / 2 ^ 254) % 2 = 1 then 1 + r0 % 2 ^ 254 else 2 ^ 254 + 1 + r0 % 2 ^ 254

def r0Point255 (r0 : Nat) : Point := (r0Scalar255 r0) • G

def r0Point (r0 : Nat) : Point :=
  if (r0 / 2 ^ 255) % 2 = 1 then -(r0Point255 r0) else r0Point255 r0

def pow2GenX (i : Nat) : Nat := ((Secp256k1.coordinates ((2 ^ i) • G)).getD (0, 0)).1.val
def pow2GenY (i : Nat) : Nat := ((Secp256k1.coordinates ((2 ^ i) • G)).getD (0, 0)).2.val

def negPow254X : Nat := ((Secp256k1.coordinates (-((2 ^ 254) • G))).getD (0, 0)).1.val
def negPow254Y : Nat := ((Secp256k1.coordinates (-((2 ^ 254) • G))).getD (0, 0)).2.val

def baseR0X : Nat := ((Secp256k1.coordinates ((2 ^ 254 + 1) • G)).getD (0, 0)).1.val
def baseR0Y : Nat := ((Secp256k1.coordinates ((2 ^ 254 + 1) • G)).getD (0, 0)).2.val

theorem nsmul_G_ne_zero {m : Nat} (hm0 : 0 < m) (hm : m < order) : m • G ≠ 0 := by
  intro h
  have hdvd : order ∣ m := by
    rw [← Secp256k1.generator_order]
    exact addOrderOf_dvd_of_nsmul_eq_zero h
  have := Nat.le_of_dvd hm0 hdvd
  omega

theorem r0Scalar255_bounds (r0 : Nat) : 1 ≤ r0Scalar255 r0 ∧ r0Scalar255 r0 ≤ 2 ^ 255 := by
  have hlt := Nat.mod_lt r0 (show 0 < 2 ^ 254 by positivity)
  unfold r0Scalar255; split_ifs <;> omega

theorem r0Scalar255_mod (r0 : Nat) : r0Scalar255 (r0 % 2 ^ 255) = r0Scalar255 r0 := by
  have hmod1 : (r0 % 2 ^ 255) % 2 ^ 254 = r0 % 2 ^ 254 :=
    Nat.mod_mod_of_dvd r0 (Nat.pow_dvd_pow 2 (by decide))
  have hdiv : ((r0 % 2 ^ 255) / 2 ^ 254) % 2 = (r0 / 2 ^ 254) % 2 := by
    have hq : r0 = (r0 / 2 ^ 255) * (2 * 2 ^ 254) + r0 % 2 ^ 255 := by
      have := Nat.div_add_mod r0 (2 ^ 255)
      rw [show (2 ^ 255 : Nat) = 2 * 2 ^ 254 by norm_num] at this; omega
    have h2 : r0 / 2 ^ 254 = (r0 / 2 ^ 255) * 2 + (r0 % 2 ^ 255) / 2 ^ 254 := by
      conv_lhs => rw [hq, show (r0 / 2 ^ 255) * (2 * 2 ^ 254) = 2 ^ 254 * ((r0 / 2 ^ 255) * 2) by ring]
      rw [Nat.mul_add_div (by positivity : 0 < 2 ^ 254)]
    rw [h2, Nat.mul_add_mod_self_right]
  unfold r0Scalar255; rw [hmod1, hdiv]

theorem r0Scalar255_inj : ∀ a b : Fin (2 ^ 255), r0Scalar255 a.val = r0Scalar255 b.val → a = b := by
  intro a b h
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have ha_mod := Nat.mod_lt a.val (show 0 < 2 ^ 254 by positivity)
  have hb_mod := Nat.mod_lt b.val (show 0 < 2 ^ 254 by positivity)
  have ha_div := Nat.div_add_mod a.val (2 ^ 254)
  have hb_div := Nat.div_add_mod b.val (2 ^ 254)
  have ha_d : a.val / 2 ^ 254 = 0 ∨ a.val / 2 ^ 254 = 1 := by omega
  have hb_d : b.val / 2 ^ 254 = 0 ∨ b.val / 2 ^ 254 = 1 := by omega
  unfold r0Scalar255 at h
  rcases ha_d with ha | ha <;> rcases hb_d with hb | hb <;>
    simp only [ha, hb, Nat.zero_mod, Nat.one_mod, zero_ne_one, ↓reduceIte] at h <;>
    exact Fin.ext (by omega)

theorem r0Point255_injective : ∀ a b : Fin (2 ^ 255), r0Point255 a.val = r0Point255 b.val → a = b := by
  intro a b h
  have h1 : r0Scalar255 a.val < order := by have := (r0Scalar255_bounds a.val).2; unfold order; omega
  have h2 : r0Scalar255 b.val < order := by have := (r0Scalar255_bounds b.val).2; unfold order; omega
  have hmod : r0Scalar255 a.val ≡ r0Scalar255 b.val [MOD order] := by
    rw [← Secp256k1.generator_order, ← nsmul_eq_nsmul_iff_modEq]; exact h
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact r0Scalar255_inj a b hmod

theorem r0Point_low_eq (a : Fin (2 ^ 255)) : r0Point a.val = r0Point255 a.val := by
  unfold r0Point
  have h0 : a.val / 2 ^ 255 = 0 := Nat.div_eq_of_lt a.isLt
  simp only [h0, Nat.zero_mod, zero_ne_one, ↓reduceIte]

theorem r0Point_high_eq (a : Fin (2 ^ 255)) : r0Point (2 ^ 255 + a.val) = -(r0Point255 a.val) := by
  unfold r0Point
  have h1 : (2 ^ 255 + a.val) / 2 ^ 255 = 1 := by
    rw [Nat.add_div_left _ (by positivity : 0 < 2 ^ 255), Nat.div_eq_of_lt a.isLt]
  have hm : (2 ^ 255 + a.val) % 2 ^ 255 = a.val := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  simp only [h1, Nat.one_mod, ↓reduceIte, r0Point255]
  rw [← r0Scalar255_mod (2 ^ 255 + a.val), hm]

theorem r0Point_low_inj : ∀ a b : Fin (2 ^ 255), r0Point a.val = r0Point b.val → a = b := by
  intro a b h
  rw [r0Point_low_eq, r0Point_low_eq] at h
  exact r0Point255_injective a b h

theorem r0Point_high_inj : ∀ a b : Fin (2 ^ 255),
    r0Point (2 ^ 255 + a.val) = r0Point (2 ^ 255 + b.val) → a = b := by
  intro a b h
  rw [r0Point_high_eq, r0Point_high_eq] at h
  exact r0Point255_injective a b (neg_injective h)

def r0OverlapSet : Finset Point :=
  (Finset.Icc (order - 2 ^ 255) (2 ^ 255)).image (· • G)

theorem r0OverlapSet_card : r0OverlapSet.card ≤ 2 ^ 129 := by
  have h1 : r0OverlapSet.card ≤ (Finset.Icc (order - 2 ^ 255) (2 ^ 255)).card := Finset.card_image_le
  rw [Nat.card_Icc] at h1
  unfold order at h1; omega

theorem r0Point_both_mem_overlap (a b : Fin (2 ^ 255))
    (h : r0Point a.val = r0Point (2 ^ 255 + b.val)) :
    r0Point a.val ∈ r0OverlapSet := by
  rw [r0Point_low_eq, r0Point_high_eq] at h
  have hsum : (r0Scalar255 a.val + r0Scalar255 b.val) • G = 0 := by
    rw [add_nsmul]; change r0Point255 a.val + r0Point255 b.val = 0
    rw [h, neg_add_cancel]
  have hdvd : order ∣ (r0Scalar255 a.val + r0Scalar255 b.val) := by
    rw [← Secp256k1.generator_order]
    exact addOrderOf_dvd_of_nsmul_eq_zero hsum
  obtain ⟨q, hq⟩ := hdvd
  have ha := r0Scalar255_bounds a.val
  have hb := r0Scalar255_bounds b.val
  have hq1 : q = 1 := by unfold order at hq; omega
  have heq : r0Scalar255 a.val + r0Scalar255 b.val = order := by rw [hq, hq1, mul_one]
  rw [r0Point_low_eq]
  exact Finset.mem_image.mpr ⟨r0Scalar255 a.val, Finset.mem_Icc.mpr ⟨by omega, ha.2⟩, rfl⟩

theorem r0Point_ne_zero (r0 : Nat) : r0Point r0 ≠ 0 := by
  have hne : r0Point255 r0 ≠ 0 := nsmul_G_ne_zero (r0Scalar255_bounds r0).1
    (by have := (r0Scalar255_bounds r0).2; unfold order; omega)
  unfold r0Point; split_ifs
  · exact neg_ne_zero.mpr hne
  · exact hne

private theorem negPow254_coords :
    negPow254X < ECDSAAdd.p ∧ negPow254Y < ECDSAAdd.p ∧
    Secp256k1.coordinates (-((2 ^ 254) • G)) = some ((negPow254X : ShorECDLP.Fp), (negPow254Y : ShorECDLP.Fp)) := by
  have hne : -((2 ^ 254) • G) ≠ 0 := neg_ne_zero.mpr (nsmul_G_ne_zero (by positivity) (by unfold order; omega))
  cases hc : Secp256k1.coordinates (-((2 ^ 254) • G)) with
  | none => exact absurd ((Secp256k1.coordinates_eq_none_iff _).mp hc) hne
  | some xy =>
    have hx : negPow254X = xy.1.val := by simp only [negPow254X, hc, Option.getD_some]
    have hy : negPow254Y = xy.2.val := by simp only [negPow254Y, hc, Option.getD_some]
    rw [hx, hy]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simp [ZMod.natCast_zmod_val]⟩

private theorem r0Step_ne_pm (r0 k : Nat) (hk : k < 255) :
    r0PointAt r0 k ≠ (2 ^ k) • G ∧ r0PointAt r0 k ≠ -((2 ^ k) • G) := by
  have hlt := Nat.mod_lt r0 (show 0 < 2 ^ k by positivity)
  have hpow : 2 ^ k ≤ 2 ^ 254 := Nat.pow_le_pow_right (by omega) (by omega)
  constructor
  · intro heq
    have h1 : r0Scalar r0 k < order := by unfold r0Scalar order; omega
    have h2 : 2 ^ k < order := by unfold order; omega
    have hmod : r0Scalar r0 k ≡ 2 ^ k [MOD order] := by
      rw [← Secp256k1.generator_order, ← nsmul_eq_nsmul_iff_modEq]; exact heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    unfold r0Scalar at hmod; omega
  · intro heq
    have hsum : (r0Scalar r0 k + 2 ^ k) • G = 0 := by
      rw [add_nsmul, show (r0Scalar r0 k) • G = r0PointAt r0 k from rfl, heq, neg_add_cancel]
    have hlt_ord : r0Scalar r0 k + 2 ^ k < order := by unfold r0Scalar order; omega
    exact nsmul_G_ne_zero (by unfold r0Scalar; positivity) hlt_ord hsum

private theorem pow2Gen_coords (i : Nat) (hi : i < 255) :
    pow2GenX i < ECDSAAdd.p ∧ pow2GenY i < ECDSAAdd.p ∧
    Secp256k1.coordinates ((2 ^ i) • G) = some ((pow2GenX i : ShorECDLP.Fp), (pow2GenY i : ShorECDLP.Fp)) := by
  have hne : (2 ^ i) • G ≠ 0 := nsmul_G_ne_zero (by positivity) (by
    have : 2 ^ i ≤ 2 ^ 254 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold order; omega)
  cases hc : Secp256k1.coordinates ((2 ^ i) • G) with
  | none => exact absurd ((Secp256k1.coordinates_eq_none_iff _).mp hc) hne
  | some xy =>
    have hx : pow2GenX i = xy.1.val := by simp [pow2GenX, hc]
    have hy : pow2GenY i = xy.2.val := by simp [pow2GenY, hc]
    rw [hx, hy]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simp [ZMod.natCast_zmod_val]⟩

def r0LoopOutX (k s : Nat) (X : ClVec 256 s) : ClVec 256 (s + jacStepLen * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (X i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clJacOutX (s + jacStepLen * k) i)

def r0LoopOutY (k s : Nat) (Y : ClVec 256 s) : ClVec 256 (s + jacStepLen * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (Y i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clJacOutY (s + jacStepLen * k) i)

def r0LoopOutZ (k s : Nat) (Z : ClVec 256 s) : ClVec 256 (s + jacStepLen * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (Z i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clJacOutZ (s + jacStepLen * k) i)

/-- 255-step Jacobian loop accumulating `∑_{i=0}^{k-1} r0[i] * (2^i • G)` onto `(2^254 + 1) • G`. -/
def r0Loop {n s0 : Nat} (cl0 cl1 : Wire) (r0Vec : ClVec 255 s0) :
    (k : Nat) → (hk : k ≤ 255) → (s : Nat) → (hs0 : s0 ≤ s) →
    (X Y Z : ClVec 256 s) → Straight n s (s + jacStepLen * k)
  | 0, _, s, _, _, _, _ => castStraight (by omega) (clNopP s)
  | k + 1, hk, s, hs0, X, Y, Z =>
    let pLoop : Straight n s (s + jacStepLen * k) := r0Loop cl0 cl1 r0Vec k (by omega) s hs0 X Y Z
    let s1 := s + jacStepLen * k
    let X1 := r0LoopOutX k s X
    let Y1 := r0LoopOutY k s Y
    let Z1 := r0LoopOutZ k s Z
    let pStep : Straight n s1 (s1 + jacStepLen) :=
      clJacMixAdd cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) X1 Y1 Z1 (pow2GenX k) (pow2GenY k)
    castStraight (by rw [Nat.mul_succ]; omega) (pLoop.append pStep)

private theorem r0Loop_spec {n s0 : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (r0Vec : ClVec 255 s0) :
    ∀ (k : Nat) (hk : k ≤ 255) (s : Nat) (hs0 : s0 ≤ s) (X Y Z : ClVec 256 s),
      ClSpec cl0 cl1 (r0Loop (n := n) cl0 cl1 r0Vec k hk s hs0 X Y Z) (fun h h' =>
        JacRep (clVecVal X h) (clVecVal Y h) (clVecVal Z h) ((2 ^ 254 + 1) • G) →
        JacRep (clVecVal (r0LoopOutX k s X) h')
               (clVecVal (r0LoopOutY k s Y) h')
               (clVecVal (r0LoopOutZ k s Z) h')
               (r0PointAt (clVecVal (castVec hs0 r0Vec) h) k)) := by
  intro k; induction k with
  | zero =>
    intro hk s hs0 X Y Z
    unfold r0Loop
    refine (ClSpec.castEnd (show s = s + jacStepLen * 0 by simp) (clNopP_spec (n := n) cl0 cl1 s)).weaken ?_
    intro h h' hpr _ hrep
    have hX : clVecVal (r0LoopOutX 0 s X) h' = clVecVal X h := by
      apply clVecVal_congr_end; intro i; exact hpr (X i)
    have hY : clVecVal (r0LoopOutY 0 s Y) h' = clVecVal Y h := by
      apply clVecVal_congr_end; intro i; exact hpr (Y i)
    have hZ : clVecVal (r0LoopOutZ 0 s Z) h' = clVecVal Z h := by
      apply clVecVal_congr_end; intro i; exact hpr (Z i)
    rw [hX, hY, hZ]
    simpa [r0PointAt, r0Scalar, Nat.mod_one] using hrep
  | succ k ih =>
    intro hk s hs0 X Y Z
    unfold r0Loop
    let s1 := s + jacStepLen * k
    have hq := pow2Gen_coords k (by omega)
    -- Use `ClSpec.exists_eval` via `seq` inside a pointwise quantification over `r0`!
    obtain ⟨evL, hsdL, hprL, hPL⟩ := (ih (by omega) s hs0 X Y Z).exists_eval
    -- Since `clJacMixAdd` does NOT depend on `P`, apply `clJacMixAdd_spec` per `h`? Better: prove `ClSpec` directly!
    have hStepRaw : ∃ evS : (Fin s1 → Bool) → (Fin (s1 + jacStepLen) → Bool),
        ClSound cl0 cl1 (clJacMixAdd (n := n) cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
          (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z) (pow2GenX k) (pow2GenY k)) evS ∧
        (∀ h1 i, evS h1 (Fin.castLE (by omega) i) = h1 i) ∧
        ∀ (r0 : Nat) (h1 : Fin s1 → Bool),
          JacRep (clVecVal (r0LoopOutX k s X) h1)
                 (clVecVal (r0LoopOutY k s Y) h1)
                 (clVecVal (r0LoopOutZ k s Z) h1) (r0PointAt r0 k) →
          JacRep (clVecVal (clJacOutX s1) (evS h1))
                 (clVecVal (clJacOutY s1) (evS h1))
                 (clVecVal (clJacOutZ s1) (evS h1))
                 (if h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) then r0PointAt r0 k + (2 ^ k) • G else r0PointAt r0 k) := by
      -- Pick `evS` from `clJacMixAdd_spec` instantiated at `P = r0PointAt 0 k` (since `ClSound` is unique on `evS`!)
      have h0ne := r0Step_ne_pm 0 k (by omega)
      obtain ⟨evS, hsdS, hprS, _⟩ := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1
        (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
        (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z)
        (r0PointAt 0 k) ((2 ^ k) • G) (pow2GenX k) (pow2GenY k) hq.1 hq.2.1 hq.2.2 h0ne.1 h0ne.2).exists_eval
      refine ⟨evS, hsdS, hprS, fun r0 h1 hrep1 => ?_⟩
      have hne_r := r0Step_ne_pm r0 k (by omega)
      obtain ⟨evS', hsdS', _, hPS'⟩ := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1
        (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
        (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z)
        (r0PointAt r0 k) ((2 ^ k) • G) (pow2GenX k) (pow2GenY k) hq.1 hq.2.1 hq.2.2 hne_r.1 hne_r.2).exists_eval
      -- `ClSound` determines `evS h1` uniquely (since `hsdS` and `hsdS'` both satisfy the same `run_ok`!)
      have hev_eq : evS h1 = evS' h1 := by
        obtain ⟨cs1, hal1, hsum1⟩ := hsdS.run_ok (fun _ => false) h1
        obtain ⟨cs2, hal2, hsum2⟩ := hsdS'.run_ok (fun _ => false) h1
        have hnz : ∃ i : Fin cs1.length, cs1[i] ≠ 0 := by
          by_contra hall
          push_neg at hall
          have hz : (cs1.map Complex.normSq).sum = 0 := by
            have haux : ∀ (l : List ℂ), (∀ x ∈ l, x = 0) → (l.map Complex.normSq).sum = 0 := by
              intro l; induction l with
              | nil => intro _; simp
              | cons a tl iht =>
                intro ha; simp [ha a List.mem_cons_self, iht (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
            exact haux cs1 (fun x hx => by obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx; exact hall ⟨idx, hidx⟩)
          linarith
        obtain ⟨⟨i, hi⟩, hci⟩ := hnz
        have h1' := List.forall₂_iff_get.mp hal1
        have h2' := List.forall₂_iff_get.mp hal2
        have hb1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).1 hci
        have hkr1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).2 (ket zeroBasisState) (fun u hu => by
          simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
          · subst heq; exact ⟨rfl, rfl⟩
          · exact absurd rfl hu)
        have hkr2 := (h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).2 (ket zeroBasisState) (fun u hu => by
          simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
          · subst heq; exact ⟨rfl, rfl⟩
          · exact absurd rfl hu)
        have hc2_nz : cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) ≠ 0 := by
          intro hcz
          have heq_k : cs1[i] • ket zeroBasisState = cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) • ket zeroBasisState :=
            hkr1.symm.trans hkr2
          rw [hcz, zero_smul] at heq_k
          have := congrArg (fun φ : State => φ zeroBasisState) heq_k
          simp [ket] at this; exact hci this
        have hb2 := (h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).1 hc2_nz
        exact hb1.symm.trans hb2
      rw [hev_eq]; exact hPS' h1 hrep1
    obtain ⟨evS, hsdS, hprS, hPS⟩ := hStepRaw
    have hStepSpec : ClSpec cl0 cl1
        (clJacMixAdd (n := n) cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
          (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z) (pow2GenX k) (pow2GenY k))
        (fun h1 h2 => ∀ r0,
          JacRep (clVecVal (r0LoopOutX k s X) h1)
                 (clVecVal (r0LoopOutY k s Y) h1)
                 (clVecVal (r0LoopOutZ k s Z) h1) (r0PointAt r0 k) →
          JacRep (clVecVal (clJacOutX s1) h2) (clVecVal (clJacOutY s1) h2) (clVecVal (clJacOutZ s1) h2)
            (if h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) then r0PointAt r0 k + (2 ^ k) • G else r0PointAt r0 k)) := by
      have h0ne := r0Step_ne_pm 0 k (by omega)
      have hsl := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1
        (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩))
        (r0LoopOutX k s X) (r0LoopOutY k s Y) (r0LoopOutZ k s Z)
        (r0PointAt 0 k) ((2 ^ k) • G) (pow2GenX k) (pow2GenY k) hq.1 hq.2.1 hq.2.2 h0ne.1 h0ne.2).slots
      exact ⟨by omega, hsl, evS, hsdS, hprS, fun h1 r0 hr => hPS r0 h1 hr⟩
    refine (ClSpec.castEnd (by rw [Nat.mul_succ]; omega) ((ih (by omega) s hs0 X Y Z).seq hStepSpec)).weaken ?_
    intro h h' _ ⟨h1, hpr1, hpr2, hL, hS⟩ hrep
    have hL' := hL hrep
    have hS' := hS (clVecVal (castVec hs0 r0Vec) h) hL'
    have hbit : h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) = h (castVec hs0 r0Vec ⟨k, by omega⟩) := by
      have := hpr1 (Fin.castLE hs0 (r0Vec ⟨k, by omega⟩))
      simpa only [castVec, Fin.castLE_castLE] using this
    have hpt : (if h1 (Fin.castLE (by omega) (r0Vec ⟨k, by omega⟩)) then
        r0PointAt (clVecVal (castVec hs0 r0Vec) h) k + (2 ^ k) • G
        else r0PointAt (clVecVal (castVec hs0 r0Vec) h) k) =
        r0PointAt (clVecVal (castVec hs0 r0Vec) h) (k + 1) := by
      rw [hbit]
      have hdec := clVecVal_bit_decomp (castVec hs0 r0Vec) h k (by omega)
      unfold r0PointAt r0Scalar
      rw [hdec]
      cases h (castVec hs0 r0Vec ⟨k, by omega⟩)
      · simp
      · simp only [↓reduceIte, ← add_nsmul]
        exact congrArg (· • G) (by omega)
    rw [hpt] at hS'
    have hX : clVecVal (r0LoopOutX (k + 1) s X) h' =
        clVecVal (clJacOutX s1) (fun i => h' (Fin.cast (by dsimp only [s1]; rw [Nat.mul_succ]; omega) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    have hY : clVecVal (r0LoopOutY (k + 1) s Y) h' =
        clVecVal (clJacOutY s1) (fun i => h' (Fin.cast (by dsimp only [s1]; rw [Nat.mul_succ]; omega) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    have hZ : clVecVal (r0LoopOutZ (k + 1) s Z) h' =
        clVecVal (clJacOutZ s1) (fun i => h' (Fin.cast (by dsimp only [s1]; rw [Nat.mul_succ]; omega) i)) := by
      apply clVecVal_congr_end; intro i; rfl
    rw [hX, hY, hZ]; exact hS'

attribute [local irreducible] r0Loop r0LoopOutX r0LoopOutY r0LoopOutZ

/-- Affine `R_0` synthesis length before conditional Y-negation. -/
def r0AffLen : Nat := 768 + jacStepLen * 255 + clInvLen + 4 * 2034432

/-- Total classical measurement count of `r0Compute` (`≤ 6.77B` measurements, `0` T-gates). -/
def r0ComputeLen : Nat := r0AffLen + 3330 + 768

theorem r0ComputeLen_le : r0ComputeLen ≤ 6768605000 := by
  unfold r0ComputeLen r0AffLen jacStepLen
  have := clInvLen_le
  omega

/-- Part 1 of `r0Compute`: affine `(x, y)` of `r0Point255 (clVecVal r0Vec h)`. -/
def r0ComputeAff {n : Nat} (cl0 cl1 : Wire) (s : Nat) (r0Vec : ClVec 256 s) :
    Straight n s (s + r0AffLen) :=
  let r0Lo : ClVec 255 s := fun i => r0Vec ⟨i.val, by omega⟩
  let s0a := s + 256
  let p0a : Straight n s s0a := clConstVecP cl0 256 s baseR0X
  let vX0 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let p0b : Straight n s0a s0b := clConstVecP cl0 256 s0a baseR0Y
  let vY0 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  let s0c := s0b + 256
  let p0c : Straight n s0b s0c := clConstVecP cl0 256 s0b 1
  let vZ0 : ClVec 256 s0c := slotVec 256 s0b 0 1 s0c (fun i => by omega)
  let s1a := s0c + jacStepLen * 254
  let pLoop : Straight n s0c s1a :=
    r0Loop cl0 cl1 r0Lo 254 (by decide) s0c (by omega)
      (castVec (by omega) vX0) (castVec (by omega) vY0) vZ0
  let vXa := r0LoopOutX 254 s0c (castVec (by omega) vX0)
  let vYa := r0LoopOutY 254 s0c (castVec (by omega) vY0)
  let vZa := r0LoopOutZ 254 s0c vZ0
  let s1 := s1a + jacStepLen
  let pStep254 : Straight n s1a s1 :=
    clJacMixAdd cl0 cl1 s1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) vXa vYa vZa negPow254X negPow254Y
  let vX := clJacOutX s1a
  let vY := clJacOutY s1a
  let vZ := clJacOutZ s1a
  let s2 := s1 + clInvLen
  let pInv : Straight n s1 s2 := clInvModP cl0 cl1 s1 vZ
  let vZinv := clInvModPOut s1
  let s3 := s2 + 2034432
  let p3 : Straight n s2 s3 := clMulModP cl0 cl1 s2 vZinv vZinv
  let vZinv2 := clMulModPOut s2
  let s4 := s3 + 2034432
  let p4 : Straight n s3 s4 := clMulModP cl0 cl1 s3 vZinv2 (castVec (by omega) vZinv)
  let vZinv3 := clMulModPOut s3
  let s5 := s4 + 2034432
  let p5 : Straight n s4 s5 := clMulModP cl0 cl1 s4 (castVec (by omega) vX) (castVec (by omega) vZinv2)
  let s6 := s5 + 2034432
  let p6 : Straight n s5 s6 := clMulModP cl0 cl1 s5 (castVec (by omega) vY) (castVec (by omega) vZinv3)
  castStraight (by unfold r0AffLen; omega)
    (((((((((p0a.append p0b).append p0c).append pLoop).append pStep254).append pInv).append p3).append p4).append p5).append p6)

def r0AffOutX (s : Nat) : ClVec 256 (s + r0AffLen) :=
  fun i => ⟨s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2033664 + 2 + 3 * i.val,
    by unfold r0AffLen; omega⟩

def r0AffOutY (s : Nat) : ClVec 256 (s + r0AffLen) :=
  fun i => ⟨s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2034432 + 2033664 + 2 + 3 * i.val,
    by unfold r0AffLen; omega⟩

/-- Part 2 of `r0Compute`: conditional negation of `y` controlled by `sel`. -/
def r0CondNegY {n : Nat} (cl0 cl1 : Wire) (s : Nat) (sel : Fin s) (yVec : ClVec 256 s) :
    Straight n s (s + 4098) :=
  let s1 := s + 3330
  let p1 : Straight n s s1 := clNegModP cl0 cl1 s yVec
  let p2 : Straight n s1 (s1 + 768) :=
    clMuxVecP cl0 cl1 256 s1 (Fin.castLE (by omega) sel) (clNegModPOut s) (castVec (by omega) yVec)
  castStraight (by omega) (p1.append p2)

def r0CondNegYOut (s : Nat) : ClVec 256 (s + 4098) :=
  fun i => ⟨s + 3330 + 2 + 3 * i.val, by omega⟩

/-- Classical computation of affine `(x(r0Point r0), y(r0Point r0))` from 256 uniform coin bits `r0Vec`. -/
def r0Compute {n : Nat} (cl0 cl1 : Wire) (s : Nat) (r0Vec : ClVec 256 s) :
    Straight n s (s + r0ComputeLen) :=
  let s1 := s + r0AffLen
  let p1 : Straight n s s1 := r0ComputeAff cl0 cl1 s r0Vec
  let p2 : Straight n s1 (s1 + 4098) :=
    r0CondNegY cl0 cl1 s1 (Fin.castLE (by omega) (r0Vec ⟨255, by decide⟩)) (r0AffOutY s)
  castStraight (by unfold r0ComputeLen; omega) (p1.append p2)

def r0OutX (s : Nat) : ClVec 256 (s + r0ComputeLen) :=
  fun i => ⟨s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2033664 + 2 + 3 * i.val,
    by unfold r0ComputeLen r0AffLen; omega⟩

def r0OutY (s : Nat) : ClVec 256 (s + r0ComputeLen) :=
  fun i => ⟨s + r0AffLen + 3330 + 2 + 3 * i.val, by unfold r0ComputeLen; omega⟩

private theorem clVecVal_bit_extract {m s : Nat} (v : ClVec m s) (h : Fin s → Bool)
    (k : Nat) (hk : k < m) :
    (clVecVal v h / 2 ^ k) % 2 = if h (v ⟨k, hk⟩) then 1 else 0 := by
  have hd := clVecVal_bit_decomp v h k hk
  have hmod_lt : clVecVal v h % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hq : clVecVal v h = 2 ^ k * ((clVecVal v h / 2 ^ (k + 1)) * 2) + clVecVal v h % 2 ^ (k + 1) := by
    have h1 := (Nat.div_add_mod (clVecVal v h) (2 ^ (k + 1))).symm
    have h2 : 2 ^ (k + 1) * (clVecVal v h / 2 ^ (k + 1)) = 2 ^ k * ((clVecVal v h / 2 ^ (k + 1)) * 2) := by
      rw [pow_succ']; ring
    omega
  have hdiv : clVecVal v h / 2 ^ k = (clVecVal v h / 2 ^ (k + 1)) * 2 + (clVecVal v h % 2 ^ (k + 1)) / 2 ^ k := by
    conv_lhs => rw [hq]
    rw [Nat.mul_add_div (by positivity : 0 < 2 ^ k)]
  rw [hdiv, Nat.mul_add_mod_self_right, hd]
  cases h (v ⟨k, hk⟩)
  · simp [Nat.div_eq_of_lt hmod_lt]
  · simp only [↓reduceIte, Nat.add_div_left _ (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hmod_lt,
      add_zero, Nat.one_mod]

private theorem clVecVal_prefix_mod {m k s : Nat} (hk : k ≤ m) (v : ClVec m s) (h : Fin s → Bool) :
    clVecVal (fun i : Fin k => v ⟨i.val, by omega⟩) h = clVecVal v h % 2 ^ k := by
  induction k with
  | zero => simp [clVecVal, Nat.mod_one]
  | succ j ih =>
    rw [clVecVal_snoc, ih (by omega), clVecVal_bit_decomp v h j (by omega)]

private theorem coordinates_neg {P : Point} {x y : ShorECDLP.Fp}
    (hc : Secp256k1.coordinates P = some (x, y)) :
    Secp256k1.coordinates (-P) = some (x, -y) := by
  cases P with
  | zero => simp [Secp256k1.coordinates] at hc
  | @some px py hns =>
    simp only [Secp256k1.coordinates_some, Option.some.injEq, Prod.mk.injEq] at hc
    rw [WeierstrassCurve.Affine.Point.neg_some, Secp256k1.coordinates_some]
    simp only [Option.some.injEq, Prod.mk.injEq, WeierstrassCurve.Affine.negY, curve, curveA, curveB,
      Nat.cast_zero, zero_mul, sub_zero, hc.1, hc.2, and_self]

private theorem r0ComputeAff_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (r0Vec : ClVec 256 s) :
    ClSpec cl0 cl1 (r0ComputeAff (n := n) cl0 cl1 s r0Vec) (fun h h' =>
      clVecVal (r0AffOutX s) h' < ECDSAAdd.p ∧ clVecVal (r0AffOutY s) h' < ECDSAAdd.p ∧
      Secp256k1.coordinates (r0Point255 (clVecVal r0Vec h)) =
        some ((clVecVal (r0AffOutX s) h' : ShorECDLP.Fp), (clVecVal (r0AffOutY s) h' : ShorECDLP.Fp))) := by
  unfold r0ComputeAff
  let r0Lo : ClVec 255 s := fun i => r0Vec ⟨i.val, by omega⟩
  let s0a := s + 256
  let vX0 : ClVec 256 s0a := slotVec 256 s 0 1 s0a (fun i => by omega)
  let s0b := s0a + 256
  let vY0 : ClVec 256 s0b := slotVec 256 s0a 0 1 s0b (fun i => by omega)
  let s0c := s0b + 256
  let vZ0 : ClVec 256 s0c := slotVec 256 s0b 0 1 s0c (fun i => by omega)
  let s1a := s0c + jacStepLen * 254
  let vXa := r0LoopOutX 254 s0c (castVec (by omega) vX0)
  let vYa := r0LoopOutY 254 s0c (castVec (by omega) vY0)
  let vZa := r0LoopOutZ 254 s0c vZ0
  let s1 := s1a + jacStepLen
  let vX := clJacOutX s1a
  let vY := clJacOutY s1a
  let vZ := clJacOutZ s1a
  let s2 := s1 + clInvLen
  let vZinv := clInvModPOut s1
  let s3 := s2 + 2034432
  let vZinv2 := clMulModPOut s2
  let s4 := s3 + 2034432
  let vZinv3 := clMulModPOut s3
  let s5 := s4 + 2034432
  let s6 := s5 + 2034432
  have htr : ∀ {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (v : ClVec 256 a)
      (hb : Fin b → Bool) (hc : Fin c → Bool),
      (∀ j : Fin b, hc (Fin.castLE hbc j) = hb j) →
      clVecVal (castVec (hab.trans hbc) v) hc = clVecVal (castVec hab v) hb := by
    intro a b c hab hbc v hb hc hpr
    apply clVecVal_congr_end; intro i
    simpa only [castVec, Fin.castLE_castLE] using hpr (Fin.castLE hab (v i))
  have hbase_ne : (2 ^ 254 + 1) • G ≠ 0 :=
    nsmul_G_ne_zero (by positivity) (by unfold order; omega)
  have hbase_coords : baseR0X < ECDSAAdd.p ∧ baseR0Y < ECDSAAdd.p ∧
      Secp256k1.coordinates ((2 ^ 254 + 1) • G) = some ((baseR0X : ShorECDLP.Fp), (baseR0Y : ShorECDLP.Fp)) := by
    cases hc : Secp256k1.coordinates ((2 ^ 254 + 1) • G) with
    | none => exact absurd ((Secp256k1.coordinates_eq_none_iff _).mp hc) hbase_ne
    | some xy =>
      have hx : baseR0X = xy.1.val := by simp only [baseR0X, hc, Option.getD_some]
      have hy : baseR0Y = xy.2.val := by simp only [baseR0Y, hc, Option.getD_some]
      rw [hx, hy]; exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simp [ZMod.natCast_zmod_val]⟩
  have hsp1 : ClSpec cl0 cl1 _
      (fun _ h0b => clVecVal (castVec (by omega) vX0) h0b = baseR0X ∧ clVecVal vY0 h0b = baseR0Y) :=
    ClSpec.seqWith (by omega) (by omega)
      (clConstVecP_spec (n := n) cl0 cl1 256 s baseR0X)
      (clConstVecP_spec (n := n) cl0 cl1 256 s0a baseR0Y)
      (fun _ h0a h0b _ hp2 e0a e0b =>
        ⟨by rw [clVecVal_castVec _ _ h0a h0b hp2, e0a]; exact Nat.mod_eq_of_lt (hbase_coords.1.trans p_lt_two256),
         by rw [e0b]; exact Nat.mod_eq_of_lt (hbase_coords.2.1.trans p_lt_two256)⟩)
  have hsp2 : ClSpec cl0 cl1 _
      (fun _ h0c => JacRep (clVecVal (castVec (by omega) vX0) h0c)
        (clVecVal (castVec (by omega) vY0) h0c) (clVecVal vZ0 h0c) ((2 ^ 254 + 1) • G)) :=
    ClSpec.seqWith (by omega) (by omega) hsp1
      (clConstVecP_spec (n := n) cl0 cl1 256 s0b 1)
      (fun _ h0b h0c _ hp2 e1 e0c => by
        have hX0 : clVecVal (castVec (by omega) vX0) h0c = baseR0X := (htr (by omega) (by omega) vX0 h0b h0c hp2).trans e1.1
        have hY0 : clVecVal (castVec (by omega) vY0) h0c = baseR0Y := (clVecVal_castVec _ _ h0b h0c hp2).trans e1.2
        have hZ0 : clVecVal vZ0 h0c = 1 := by rw [e0c]; exact Nat.mod_eq_of_lt (by decide)
        rw [hX0, hY0, hZ0]
        refine ⟨hbase_coords.1, hbase_coords.2.1, by norm_num [ECDSAAdd.p], one_ne_zero, ?_⟩
        simpa only [Nat.cast_one, one_pow, div_one] using hbase_coords.2.2)
  have hsp3a : ClSpec cl0 cl1 _
      (fun h h1a => JacRep (clVecVal vXa h1a) (clVecVal vYa h1a) (clVecVal vZa h1a)
        (r0PointAt (clVecVal r0Vec h) 254)) :=
    ClSpec.seqWith (by omega) (by omega) hsp2
      (r0Loop_spec (n := n) cl0 cl1 hne r0Lo 254 (by decide) s0c (by omega)
        (castVec (by omega) vX0) (castVec (by omega) vY0) vZ0)
      (fun h h0c h1a hp1 _ e0 eLoop => by
        have hr0 : clVecVal (castVec (by omega : s ≤ s0c) r0Lo) h0c = clVecVal r0Lo h := clVecVal_castVec _ _ h h0c hp1
        have hrep := eLoop e0
        rw [hr0] at hrep
        have hmod : clVecVal r0Lo h % 2 ^ 254 = clVecVal r0Vec h % 2 ^ 254 := by
          have hp := clVecVal_prefix_mod (by decide : 255 ≤ 256) r0Vec h
          change clVecVal r0Lo h = clVecVal r0Vec h % 2 ^ 255 at hp
          rw [hp]
          exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))
        simpa only [r0PointAt, r0Scalar, hmod] using hrep)
  have hStep254Spec : ClSpec cl0 cl1
      (clJacMixAdd (n := n) cl0 cl1 s1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩))
        vXa vYa vZa negPow254X negPow254Y)
      (fun h1a h1 => ∀ r0,
        JacRep (clVecVal vXa h1a) (clVecVal vYa h1a) (clVecVal vZa h1a) (r0PointAt r0 254) →
        JacRep (clVecVal vX h1) (clVecVal vY h1) (clVecVal vZ h1)
          (if h1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) then
            r0PointAt r0 254 + (-((2 ^ 254) • G)) else r0PointAt r0 254)) := by
    have hq := negPow254_coords
    have h0ne := r0Step_ne_pm 0 254 (by decide)
    have h0spec := clJacMixAdd_spec (n := n) cl0 cl1 hne s1a
      (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) vXa vYa vZa
      (r0PointAt 0 254) (-((2 ^ 254) • G)) negPow254X negPow254Y hq.1 hq.2.1 hq.2.2
      h0ne.2 (by simpa only [neg_neg] using h0ne.1)
    obtain ⟨evS, hsdS, hprS, _⟩ := h0spec.exists_eval
    refine ⟨by omega, h0spec.slots, evS, hsdS, hprS, fun h1a r0 hrep => ?_⟩
    have hne_r := r0Step_ne_pm r0 254 (by decide)
    obtain ⟨evS', hsdS', _, hPS'⟩ := (clJacMixAdd_spec (n := n) cl0 cl1 hne s1a
      (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) vXa vYa vZa
      (r0PointAt r0 254) (-((2 ^ 254) • G)) negPow254X negPow254Y hq.1 hq.2.1 hq.2.2
      hne_r.2 (by simpa only [neg_neg] using hne_r.1)).exists_eval
    have hev_eq : evS h1a = evS' h1a := by
      obtain ⟨cs1, hal1, hsum1⟩ := hsdS.run_ok (fun _ => false) h1a
      obtain ⟨cs2, hal2, _⟩ := hsdS'.run_ok (fun _ => false) h1a
      have hnz : ∃ i : Fin cs1.length, cs1[i] ≠ 0 := by
        by_contra hall; push_neg at hall
        have hz : (cs1.map Complex.normSq).sum = 0 := by
          have haux : ∀ (l : List ℂ), (∀ x ∈ l, x = 0) → (l.map Complex.normSq).sum = 0 := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a tl iht => intro ha; simp [ha a List.mem_cons_self, iht (fun x hx => ha x (List.mem_cons_of_mem _ hx))]
          exact haux cs1 (fun x hx => by obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx; exact hall ⟨idx, hidx⟩)
        linarith
      obtain ⟨⟨i, hi⟩, hci⟩ := hnz
      have h1' := List.forall₂_iff_get.mp hal1
      have h2' := List.forall₂_iff_get.mp hal2
      have hb1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).1 hci
      have hkr1 := (h1'.2 i (h1'.1.symm ▸ hi) hi).2 (ket zeroBasisState) (fun u hu => by
        simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
        · subst heq; exact ⟨rfl, rfl⟩
        · exact absurd rfl hu)
      have hkr2 := (h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).2 (ket zeroBasisState) (fun u hu => by
        simp only [ket, Finsupp.single_apply] at hu; split_ifs at hu with heq
        · subst heq; exact ⟨rfl, rfl⟩
        · exact absurd rfl hu)
      have hc2_nz : cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) ≠ 0 := by
        intro hcz
        have heq_k : cs1[i] • ket zeroBasisState = cs2[i]'(h2'.1.symm.trans h1'.1 ▸ hi) • ket zeroBasisState :=
          hkr1.symm.trans hkr2
        rw [hcz, zero_smul] at heq_k
        have := congrArg (fun φ : State => φ zeroBasisState) heq_k
        simp [ket] at this; exact hci this
      exact hb1.symm.trans ((h2'.2 i (h1'.1.symm ▸ hi) (h2'.1.symm.trans h1'.1 ▸ hi)).1 hc2_nz)
    rw [hev_eq]; exact hPS' h1a hrep
  have hsp3 : ClSpec cl0 cl1 _
      (fun h h1 => JacRep (clVecVal vX h1) (clVecVal vY h1) (clVecVal vZ h1)
        (r0Point255 (clVecVal r0Vec h))) :=
    ClSpec.seqWith (by omega) (by omega) hsp3a hStep254Spec (fun h h1a h1 hp1 _ e3a eS => by
      have hS := eS (clVecVal r0Vec h) e3a
      have hb254 : h1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) = h (r0Vec ⟨254, by decide⟩) :=
        hp1 (r0Vec ⟨254, by decide⟩)
      have hbit := clVecVal_bit_extract r0Vec h 254 (by decide)
      have hpt : (if h1a (Fin.castLE (by omega) (r0Vec ⟨254, by decide⟩)) then
          r0PointAt (clVecVal r0Vec h) 254 + (-((2 ^ 254) • G)) else r0PointAt (clVecVal r0Vec h) 254) =
          r0Point255 (clVecVal r0Vec h) := by
        rw [hb254]
        unfold r0Point255 r0Scalar255 r0PointAt r0Scalar
        rw [hbit]
        cases h (r0Vec ⟨254, by decide⟩)
        · simp
        · simp only [↓reduceIte]
          rw [show 2 ^ 254 + 1 + clVecVal r0Vec h % 2 ^ 254 =
            (1 + clVecVal r0Vec h % 2 ^ 254) + 2 ^ 254 by omega, add_nsmul, add_neg_cancel_right]
      rwa [hpt] at hS)
  have hsp4 : ClSpec cl0 cl1 _
      (fun h h2 =>
        JacRep (clVecVal (castVec (by omega) vX) h2) (clVecVal (castVec (by omega) vY) h2)
          (clVecVal (castVec (by omega) vZ) h2) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal vZinv h2 < ECDSAAdd.p ∧
        (clVecVal vZinv h2 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vZ) h2 : ShorECDLP.Fp)⁻¹) :=
    ClSpec.seqWith (by omega) (by omega) hsp3
      (clInvModP_spec (n := n) cl0 cl1 hne s1 vZ)
      (fun h h1 h2 _ hp2 eLoop eInv => by
        have hX2 := clVecVal_castVec (by omega : s1 ≤ s2) vX h1 h2 hp2
        have hY2 := clVecVal_castVec (by omega : s1 ≤ s2) vY h1 h2 hp2
        have hZ2 := clVecVal_castVec (by omega : s1 ≤ s2) vZ h1 h2 hp2
        have hi := eInv eLoop.2.2.1 eLoop.2.2.2.1
        refine ⟨by rw [hX2, hY2, hZ2]; exact eLoop, hi.2, by rw [hi.1, ZMod.natCast_zmod_val, hZ2]⟩)
  have hsp5 : ClSpec cl0 cl1 _
      (fun h h3 =>
        JacRep (clVecVal (castVec (by omega) vX) h3) (clVecVal (castVec (by omega) vY) h3)
          (clVecVal (castVec (by omega) vZ) h3) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal (castVec (by omega) vZinv) h3 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZinv) h3 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vZ) h3 : ShorECDLP.Fp)⁻¹ ∧
        clVecVal vZinv2 h3 < ECDSAAdd.p ∧
        (clVecVal vZinv2 h3 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h3 : ShorECDLP.Fp) ^ 2)⁻¹) :=
    ClSpec.seqWith (by omega) (by omega) hsp4
      (clMulModP_spec (n := n) cl0 cl1 hne s2 vZinv vZinv)
      (fun h h2 h3 _ hp2 e4 e3 => by
        obtain ⟨hrep, hzi_lt, hzi_fp⟩ := e4
        have hm := e3 hzi_lt hzi_lt
        have hX3 := htr (by omega) (by omega) vX h2 h3 hp2
        have hY3 := htr (by omega) (by omega) vY h2 h3 hp2
        have hZ3 := htr (by omega) (by omega) vZ h2 h3 hp2
        have hZi3 := clVecVal_castVec (by omega : s2 ≤ s3) vZinv h2 h3 hp2
        refine ⟨by rw [hX3, hY3, hZ3]; exact hrep, hZi3 ▸ hzi_lt, by rw [hZi3, hZ3, hzi_fp],
          hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hzi_fp, hZ3, sq, mul_inv]⟩)
  have hsp6 : ClSpec cl0 cl1 _
      (fun h h4 =>
        JacRep (clVecVal (castVec (by omega) vX) h4) (clVecVal (castVec (by omega) vY) h4)
          (clVecVal (castVec (by omega) vZ) h4) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal (castVec (by omega) vZinv2) h4 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZinv2) h4 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h4 : ShorECDLP.Fp) ^ 2)⁻¹ ∧
        clVecVal vZinv3 h4 < ECDSAAdd.p ∧
        (clVecVal vZinv3 h4 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h4 : ShorECDLP.Fp) ^ 3)⁻¹) :=
    ClSpec.seqWith (by omega) (by omega) hsp5
      (clMulModP_spec (n := n) cl0 cl1 hne s3 vZinv2 (castVec (by omega) vZinv))
      (fun h h3 h4 _ hp2 e5 e4 => by
        obtain ⟨hrep, hzi_lt, hzi_fp, hz2_lt, hz2_fp⟩ := e5
        have hm := e4 hz2_lt hzi_lt
        have hX4 := htr (by omega) (by omega) vX h3 h4 hp2
        have hY4 := htr (by omega) (by omega) vY h3 h4 hp2
        have hZ4 := htr (by omega) (by omega) vZ h3 h4 hp2
        have hZ2_4 := clVecVal_castVec (by omega : s3 ≤ s4) vZinv2 h3 h4 hp2
        refine ⟨by rw [hX4, hY4, hZ4]; exact hrep, hZ2_4 ▸ hz2_lt, by rw [hZ2_4, hZ4, hz2_fp],
          hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hz2_fp, hzi_fp, hZ4, ← mul_inv, ← pow_succ]⟩)
  have hsp7 : ClSpec cl0 cl1 _
      (fun h h5 =>
        JacRep (clVecVal (castVec (by omega) vX) h5) (clVecVal (castVec (by omega) vY) h5)
          (clVecVal (castVec (by omega) vZ) h5) (r0Point255 (clVecVal r0Vec h)) ∧
        clVecVal (castVec (by omega) vZinv3) h5 < ECDSAAdd.p ∧
        (clVecVal (castVec (by omega) vZinv3) h5 : ShorECDLP.Fp) = ((clVecVal (castVec (by omega) vZ) h5 : ShorECDLP.Fp) ^ 3)⁻¹ ∧
        clVecVal (clMulModPOut s4) h5 < ECDSAAdd.p ∧
        (clVecVal (clMulModPOut s4) h5 : ShorECDLP.Fp) = (clVecVal (castVec (by omega) vX) h5 : ShorECDLP.Fp) / (clVecVal (castVec (by omega) vZ) h5 : ShorECDLP.Fp) ^ 2) :=
    ClSpec.seqWith (by omega) (by omega) hsp6
      (clMulModP_spec (n := n) cl0 cl1 hne s4 (castVec (by omega) vX) (castVec (by omega) vZinv2))
      (fun h h4 h5 _ hp2 e6 e5 => by
        obtain ⟨hrep, hz2_lt, hz2_fp, hz3_lt, hz3_fp⟩ := e6
        have hm := e5 hrep.1 hz2_lt
        have hX5 := htr (by omega) (by omega) vX h4 h5 hp2
        have hY5 := htr (by omega) (by omega) vY h4 h5 hp2
        have hZ5 := htr (by omega) (by omega) vZ h4 h5 hp2
        have hZ3_5 := clVecVal_castVec (by omega : s4 ≤ s5) vZinv3 h4 h5 hp2
        refine ⟨by rw [hX5, hY5, hZ5]; exact hrep, hZ3_5 ▸ hz3_lt, by rw [hZ3_5, hZ5, hz3_fp],
          hm.2, by rw [hm.1, ZMod.natCast_zmod_val, hz2_fp, hX5, hZ5, div_eq_mul_inv]⟩)
  have hsp : ClSpec cl0 cl1 _
      (fun h h6 =>
        clVecVal (castVec (by omega : s5 ≤ s6) (clMulModPOut s4)) h6 < ECDSAAdd.p ∧
        clVecVal (clMulModPOut s5) h6 < ECDSAAdd.p ∧
        Secp256k1.coordinates (r0Point255 (clVecVal r0Vec h)) =
          some ((clVecVal (castVec (by omega : s5 ≤ s6) (clMulModPOut s4)) h6 : ShorECDLP.Fp),
                (clVecVal (clMulModPOut s5) h6 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega) hsp7
      (clMulModP_spec (n := n) cl0 cl1 hne s5 (castVec (by omega) vY) (castVec (by omega) vZinv3))
      (fun h h5 h6 _ hp2 e7 e6 => by
        obtain ⟨hrep, hz3_lt, hz3_fp, hox_lt, hox_fp⟩ := e7
        have hm := e6 hrep.2.1 hz3_lt
        have hox6 := clVecVal_castVec (by omega : s5 ≤ s6) (clMulModPOut s4) h5 h6 hp2
        refine ⟨hox6 ▸ hox_lt, hm.2, ?_⟩
        rw [hrep.2.2.2.2, hox6, hox_fp, hm.1, ZMod.natCast_zmod_val, hz3_fp]
        simp only [div_eq_mul_inv])
  have hs0c_eq : s0c = s + 768 := by change ((s + 256) + 256) + 256 = s + 768; omega
  have hs1_eq : s1 = s + 768 + jacStepLen * 255 := by change (s0c + jacStepLen * 254) + jacStepLen = _; rw [hs0c_eq]; omega
  have hs4_eq : s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 = s4 := by
    change _ = s1 + clInvLen + 2034432 + 2034432; rw [hs1_eq]
  have hs5_eq : s + 768 + jacStepLen * 255 + clInvLen + 2034432 + 2034432 + 2034432 = s5 := by
    change _ = s4 + 2034432; rw [hs4_eq]
  have hs6_eq : s6 = s + r0AffLen := by change s5 + 2034432 = _; rw [← hs5_eq]; unfold r0AffLen; omega
  refine ClSpec.castEndWith hs6_eq hsp (fun h h' hres => ?_)
  have houtX : clVecVal (r0AffOutX s) h' =
      clVecVal (castVec (by omega : s5 ≤ s6) (clMulModPOut s4)) (fun j => h' (Fin.cast hs6_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0AffOutX, castVec, Fin.val_cast, Fin.val_castLE, clMulModPOut_val]; rw [hs4_eq]))
  have houtY : clVecVal (r0AffOutY s) h' =
      clVecVal (clMulModPOut s5) (fun j => h' (Fin.cast hs6_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0AffOutY, Fin.val_cast, clMulModPOut_val]; rw [hs5_eq]))
  rw [houtX, houtY]; exact hres

private theorem r0CondNegY_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat)
    (sel : Fin s) (yVec : ClVec 256 s) :
    ClSpec cl0 cl1 (r0CondNegY (n := n) cl0 cl1 s sel yVec) (fun h h' =>
      clVecVal yVec h < ECDSAAdd.p →
      clVecVal (r0CondNegYOut s) h' < ECDSAAdd.p ∧
      (clVecVal (r0CondNegYOut s) h' : ShorECDLP.Fp) =
        if h sel then -(clVecVal yVec h : ShorECDLP.Fp) else (clVecVal yVec h : ShorECDLP.Fp)) := by
  unfold r0CondNegY
  let s1 := s + 3330
  have hsp : ClSpec cl0 cl1 _ (fun h h2 =>
      clVecVal yVec h < ECDSAAdd.p →
      clVecVal (slotVec 256 s1 2 3 (s1 + 768) (fun i => by omega)) h2 < ECDSAAdd.p ∧
      (clVecVal (slotVec 256 s1 2 3 (s1 + 768) (fun i => by omega)) h2 : ShorECDLP.Fp) =
        if h sel then -(clVecVal yVec h : ShorECDLP.Fp) else (clVecVal yVec h : ShorECDLP.Fp)) :=
    ClSpec.seqWith (by omega) (by omega)
      (clNegModP_spec (n := n) cl0 cl1 hne s yVec)
      (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s1 (Fin.castLE (by omega) sel) (clNegModPOut s) (castVec (by omega) yVec))
      (fun h h1 h2 hp1 _ eNeg eMux hy_lt => by
        have hneg := eNeg hy_lt
        have hsel : h1 (Fin.castLE (by omega) sel) = h sel := hp1 sel
        have hy1 : clVecVal (castVec (by omega) yVec) h1 = clVecVal yVec h := clVecVal_castVec _ _ h h1 hp1
        have hneg_lt : clVecVal (clNegModPOut s) h1 < ECDSAAdd.p := by rw [hneg]; split_ifs; exact p_pos; omega
        have hneg_fp : (clVecVal (clNegModPOut s) h1 : ShorECDLP.Fp) = -(clVecVal yVec h : ShorECDLP.Fp) := by
          rw [hneg]; split_ifs with hz
          · simp [hz]
          · rw [Nat.cast_sub (le_of_lt hy_lt), show ((ECDSAAdd.p : Nat) : ShorECDLP.Fp) = 0 from ZMod.natCast_self ShorECDLP.p]; ring
        rw [eMux, hsel, hy1]
        cases h sel
        · simp [hy_lt]
        · simp [hneg_lt, hneg_fp])
  refine ClSpec.castEndWith (show s1 + 768 = s + 4098 from rfl) hsp (fun h h' hres hy_lt => ?_)
  have hout : clVecVal (r0CondNegYOut s) h' =
      clVecVal (slotVec 256 s1 2 3 (s1 + 768) (fun i => by omega)) (fun j => h' (Fin.cast (show s1 + 768 = s + 4098 from rfl) j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0CondNegYOut, slotVec, Fin.val_cast, s1]; omega))
  rw [hout]; exact hres hy_lt

attribute [local irreducible] r0AffLen r0ComputeAff r0AffOutX r0AffOutY r0CondNegY r0CondNegYOut

theorem r0Compute_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (r0Vec : ClVec 256 s) :
    ClSpec cl0 cl1 (r0Compute (n := n) cl0 cl1 s r0Vec) (fun h h' =>
      clVecVal (r0OutX s) h' < ECDSAAdd.p ∧ clVecVal (r0OutY s) h' < ECDSAAdd.p ∧
      Secp256k1.coordinates (r0Point (clVecVal r0Vec h)) =
        some ((clVecVal (r0OutX s) h' : ShorECDLP.Fp), (clVecVal (r0OutY s) h' : ShorECDLP.Fp))) := by
  unfold r0Compute
  let s1 := s + r0AffLen
  have hsp : ClSpec cl0 cl1 _ (fun h h2 =>
      clVecVal (castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s)) h2 < ECDSAAdd.p ∧
      clVecVal (r0CondNegYOut s1) h2 < ECDSAAdd.p ∧
      Secp256k1.coordinates (r0Point (clVecVal r0Vec h)) =
        some ((clVecVal (castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s)) h2 : ShorECDLP.Fp),
              (clVecVal (r0CondNegYOut s1) h2 : ShorECDLP.Fp))) :=
    ClSpec.seqWith (by omega) (by omega)
      (r0ComputeAff_spec (n := n) cl0 cl1 hne s r0Vec)
      (r0CondNegY_spec (n := n) cl0 cl1 hne s1 (Fin.castLE (by omega) (r0Vec ⟨255, by decide⟩)) (r0AffOutY s))
      (fun h h1 h2 hp1 hp2 eAff eNeg => by
        obtain ⟨hx_lt, hy_lt, hcoord⟩ := eAff
        obtain ⟨hy2_lt, hy2_fp⟩ := eNeg hy_lt
        have hx2 := clVecVal_castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s) h1 h2 hp2
        have hb255 : h1 (Fin.castLE (by omega) (r0Vec ⟨255, by decide⟩)) = h (r0Vec ⟨255, by decide⟩) :=
          hp1 (r0Vec ⟨255, by decide⟩)
        have hbit := clVecVal_bit_extract r0Vec h 255 (by decide)
        rw [hx2, hy2_fp, hb255]
        unfold r0Point; rw [hbit]
        cases h (r0Vec ⟨255, by decide⟩)
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one]; exact ⟨hx_lt, hy2_lt, hcoord⟩
        · simp only [↓reduceIte]; exact ⟨hx_lt, hy2_lt, coordinates_neg hcoord⟩)
  have hs_eq : s1 + 4098 = s + r0ComputeLen := by dsimp only [s1]; unfold r0ComputeLen; omega
  refine ClSpec.castEndWith hs_eq hsp (fun h h' hres => ?_)
  have houtX : clVecVal (r0OutX s) h' =
      clVecVal (castVec (by omega : s1 ≤ s1 + 4098) (r0AffOutX s)) (fun j => h' (Fin.cast hs_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0OutX, r0AffOutX, castVec, Fin.val_cast, Fin.val_castLE]))
  have houtY : clVecVal (r0OutY s) h' =
      clVecVal (r0CondNegYOut s1) (fun j => h' (Fin.cast hs_eq j)) := by
    apply clVecVal_congr_end; intro i
    exact congrArg h' (Fin.ext (by simp only [r0OutY, r0CondNegYOut, Fin.val_cast, s1]))
  rw [houtX, houtY]; exact hres

attribute [local irreducible] r0ComputeLen r0Compute r0OutX r0OutY

/-! ## Section 4. Full `r0Prepare` (`sampleUniformBits 256 ; r0Compute ; clLoadWord X/Y`) -/

def r0TotalLen : Nat := 256 + r0ComputeLen

theorem r0TotalLen_le : r0TotalLen ≤ 6768606000 := by
  unfold r0TotalLen; have := r0ComputeLen_le; omega

/-- Full 256-bit near-uniform `R_0` preparation program on `(pointX, pointY)` (`0` T-gates, `0` edge cases!). -/
def r0Prepare {n : Nat} (cl0 cl1 : Wire) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    Straight n start (start + r0TotalLen) :=
  let s1 := start + 256
  let pSample : Straight n start s1 := sampleUniformBits cl0 256 start
  let r0Vec : ClVec 256 s1 := slotVec 256 start 0 1 s1 (fun i => by omega)
  let s2 := s1 + r0ComputeLen
  let pComp : Straight n s1 s2 := r0Compute cl0 cl1 s1 r0Vec
  let xVec : ClVec pointX.length s2 := fun i => r0OutX s1 ⟨i.val, hx ▸ i.isLt⟩
  let yVec : ClVec pointY.length s2 := fun i => r0OutY s1 ⟨i.val, hy ▸ i.isLt⟩
  let pLoad : Straight n s2 s2 := (clLoadWord pointX xVec).append (clLoadWord pointY yVec)
  castStraight (by unfold r0TotalLen; omega) ((pSample.append pComp).append pLoad)

theorem r0Prepare_wf {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start).WellFormed := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1), p.WellFormed → (castStraight heq p).WellFormed := by
    intro e1 e2 heq p hp; subst heq; exact hp
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) _).exists_eval
  exact hcast _ _ (straight_append_wf
    (straight_append_wf (sampleUniformBits_wellFormed cl0 256 start) hsd.wf)
    (straight_append_wf (clLoadWord_wf pointX _) (clLoadWord_wf pointY _)))

theorem r0Prepare_tCount {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start).instantiate read h).tCount = 0 := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) r0Vec).exists_eval
  have h1 := sampleUniformBits_tCount (n := n) cl0 256 start read h
  have h2 : ∀ h1, ((r0Compute (n := n) cl0 cl1 (start + 256) r0Vec).instantiate read h1).tCount ≤ 0 := fun h1 => by
    rw [hsd.t0]
  have h3 : ∀ h2, (((clLoadWord (n := n) pointX (fun i => r0OutX (start + 256) ⟨i.val, hx ▸ i.isLt⟩)).append
      (clLoadWord pointY (fun i => r0OutY (start + 256) ⟨i.val, hy ▸ i.isLt⟩))).instantiate read h2).tCount ≤ 0 := fun h2 =>
    straight_append_tCount_le _ _ read h2 0 0 (le_of_eq (clLoadWord_tCount _ _ _ _)) (fun _ => le_of_eq (clLoadWord_tCount _ _ _ _))
  have h12 := straight_append_tCount_le _ _ read h 0 0 (le_of_eq h1) h2
  have h123 := straight_append_tCount_le _ _ read h 0 0 h12 h3
  exact Nat.eq_zero_of_le_zero h123

theorem r0Prepare_removed {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    removed 21 (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start) = 0 := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) r0Vec).exists_eval
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, sampleUniformBits_removed, hsd.rem0,
    clLoadWord_removed, clLoadWord_removed]

theorem r0Prepare_slots {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat) :
    (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start).gateSlots ≤ 41000000000 := by
  unfold r0Prepare
  dsimp only
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
  have h1 := sampleUniformBits_slots (n := n) cl0 256 start
  have h2 := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256)
    (slotVec 256 start 0 1 (start + 256) (fun i => by omega))).slots
  have h3 : (clLoadWord (n := n) pointX (fun i => r0OutX (start + 256) ⟨i.val, hx ▸ i.isLt⟩)).gateSlots = 256 :=
    (clLoadWord_slots (n := n) pointX _).trans hx
  have h4 : (clLoadWord (n := n) pointY (fun i => r0OutY (start + 256) ⟨i.val, hy ▸ i.isLt⟩)).gateSlots = 256 :=
    (clLoadWord_slots (n := n) pointY _).trans hy
  have hlen := r0ComputeLen_le
  rw [h1, h3, h4]
  omega

theorem r0Prepare_wires {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (pointX pointY S : List Wire)
    (hx : pointX.length = 256) (hy : pointY.length = 256) (start : Nat)
    (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (hxS : pointX ⊆ S) (hyS : pointY ⊆ S) :
    ChallengeMigration.straightWires (r0Prepare (n := n) cl0 cl1 pointX pointY hx hy start) ⊆ S := by
  unfold r0Prepare
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n start e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
  obtain ⟨_, hsd, _, _⟩ := (r0Compute_spec (n := n) cl0 cl1 hne (start + 256) r0Vec).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · have hm := sampleUniformBits_wires (n := n) cl0 256 start hu
      simp only [List.mem_singleton] at hm; exact hm ▸ hcl0
    · have hm := hsd.wires hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> assumption
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hxS (clLoadWord_wires pointX _ hu)
    · exact hyS (clLoadWord_wires pointY _ hu)

/-- Bridge connecting `xorWordBasis` on `(List.range' 263 256, List.range' 580 256)` to `pointWrite P zeroBasisState`. -/
theorem xorXY_eq_pointWrite {s : Nat} (xVec yVec : ClVec 256 s) (h : Fin s → Bool) (P : Point)
    (hx : clVecVal xVec h < ECDSAAdd.p) (hy : clVecVal yVec h < ECDSAAdd.p)
    (hcoord : Secp256k1.coordinates P = some ((clVecVal xVec h : ShorECDLP.Fp), (clVecVal yVec h : ShorECDLP.Fp))) :
    xorWordBasis true (List.range' 580 256) yVec h
      (xorWordBasis true (List.range' 263 256) xVec h zeroBasisState) = pointWrite P zeroBasisState := by
  set t := xorWordBasis true (List.range' 580 256) yVec h
    (xorWordBasis true (List.range' 263 256) xVec h zeroBasisState)
  have hXnd : (List.range' 263 256 : List Wire).Nodup := List.nodup_range'
  have hYnd : (List.range' 580 256 : List Wire).Nodup := List.nodup_range'
  have hdisj : ∀ w ∈ (List.range' 263 256 : List Wire), w ∉ (List.range' 580 256 : List Wire) := fun w h1 h2 => by
    simp only [List.mem_range'_1] at h1 h2; omega
  have ht_outside : ∀ w, w ∉ pointLogicalWires → t w = zeroBasisState w := by
    intro w hw
    have hnX : w ∉ (List.range' 263 256 : List Wire) := fun hm => hw (by
      simp only [pointLogicalWires, pointCorrectionX, List.mem_append]; exact Or.inl hm)
    have hnY : w ∉ (List.range' 580 256 : List Wire) := fun hm => hw (by
      simp only [pointLogicalWires, pointCorrectionYInf, List.mem_append]; exact Or.inr (Or.inl hm))
    dsimp only [t]
    rw [xorWordBasis_outside true (List.range' 580 256) yVec h _ w hnY,
        xorWordBasis_outside true (List.range' 263 256) xVec h _ w hnX]
  have ht_838 : t 838 = false := by
    have hnX : (838 : Wire) ∉ (List.range' 263 256 : List Wire) := by simp [List.mem_range'_1]
    have hnY : (838 : Wire) ∉ (List.range' 580 256 : List Wire) := by simp [List.mem_range'_1]
    dsimp only [t]
    rw [xorWordBasis_outside true (List.range' 580 256) yVec h _ 838 hnY,
        xorWordBasis_outside true (List.range' 263 256) xVec h _ 838 hnX]; rfl
  have hreg_x : ECDSAAdd.regValue (List.range' 263 256) t = clVecVal xVec h := by
    have heq : ECDSAAdd.regValue (List.range' 263 256) t =
        ECDSAAdd.regValue (List.range' 263 256) (xorWordBasis true (List.range' 263 256) xVec h zeroBasisState) :=
      ECDSAAdd.Arithmetic.regValue_congr _ _ _ (fun w hw => xorWordBasis_outside true (List.range' 580 256) yVec h _ w (hdisj w hw))
    rw [heq]
    exact xorWordBasis_clean_regValue (List.range' 263 256) hXnd s xVec h zeroBasisState (fun _ _ => rfl)
  have hreg_y : ECDSAAdd.regValue (List.range' 580 256) t = clVecVal yVec h := by
    apply xorWordBasis_clean_regValue (List.range' 580 256) hYnd s yVec h _
    intro w hw; rw [xorWordBasis_outside true (List.range' 263 256) xVec h _ w (fun hx' => hdisj w hx' hw)]; rfl
  -- Show `boolWordToNat (wireValues R st) = ECDSAAdd.regValue R st` for any `R`
  have hbw_eq_reg : ∀ (R : List Wire) (st : BasisState), boolWordToNat (wireValues R st) = ECDSAAdd.regValue R st := by
    intro R st; induction R with
    | nil => simp [wireValues, boolWordToNat, ECDSAAdd.regValue]
    | cons w ws ih =>
      simp only [wireValues] at ih ⊢
      simp only [List.map_cons, boolWordToNat_cons, ecdsa_regValue_cons, ih]
      cases st w <;> simp [Bool.toNat]
  have hvalid : Secp256k1ZeroAllowedInputValid t := by
    refine ⟨fun (w : Nat) hw => ?_, ?_, ?_, ?_⟩
    · exact ht_outside w (fun hm => by
        simp only [List.mem_append, List.mem_range'_1] at hw
        simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
          List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hw with hw | hw <;> rcases hm with hm | hm | rfl <;> omega)
    · exact ht_outside 837 (fun hm => by
        simp only [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_append,
          List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm
        · omega
        · omega
        · exact absurd hm (by decide))
    · rw [hbw_eq_reg, hreg_x]; exact ecdsaP_eq_shorP ▸ hx
    · rw [hbw_eq_reg, hreg_y]; exact ecdsaP_eq_shorP ▸ hy
  -- Now compare `pointStateCoordinates t` with `fig14PointEncoding P`!
  have hpsc : pointStateCoordinates t = fig14PointEncoding P := by
    cases P with
    | zero => simp [Secp256k1.coordinates] at hcoord
    | @some x y hP =>
      simp only [Secp256k1.coordinates_some, Option.some.injEq, Prod.mk.injEq] at hcoord
      have hx' : ((boolWordToNat (wireValues (List.range' 263 256) t) : Nat) : ShorECDLP.Fp) = x := by
        rw [hbw_eq_reg, hreg_x, hcoord.1]
      have hy' : ((boolWordToNat (wireValues (List.range' 580 256) t) : Nat) : ShorECDLP.Fp) = y := by
        rw [hbw_eq_reg, hreg_y, hcoord.2]
      simp only [pointStateCoordinates, fig14PointEncoding, ht_838, hx', hy']
  have hword : wireValues pointLogicalWires t = pointCoordinateWord (fig14PointEncoding P) :=
    (pointStateCoordinates_word t hvalid).trans (congrArg pointCoordinateWord hpsc)
  funext w
  by_cases hm : w ∈ pointLogicalWires
  · simp only [pointWrite, if_pos hm]
    have hp := wordPattern_read pointLogicalWires (pointCoordinateWord (fig14PointEncoding P))
      pointLogicalWires_nodup (by simp)
    have he : wireValues pointLogicalWires t =
        wireValues pointLogicalWires (wordPattern pointLogicalWires (pointCoordinateWord (fig14PointEncoding P))) :=
      hword.trans hp.symm
    exact List.map_inj_left.mp he w hm
  · simp only [pointWrite, if_neg hm]; exact ht_outside w hm

/-- Exact post-`r0Prepare` simulation: after sampling `256` uniform coins `r0`, the quantum body
    maps `Prep y (ket zeroBasisState)` cleanly onto `Prep y (ket (pointWrite (r0Point (clVecVal r0Vec h1)) zeroBasisState))`! -/
theorem r0Prepare_body_sim {n : Nat} (y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (hcl0y : cl0 ≠ y) (hcl1y : cl1 ≠ y)
    (hyX : y ∉ (List.range' 263 256 : List Wire)) (hyY : y ∉ (List.range' 580 256 : List Wire))
    (start : Nat) (read : ConstantBit n → Bool) (h1 : Fin (start + 256) → Bool) :
    let r0Vec : ClVec 256 (start + 256) := slotVec 256 start 0 1 (start + 256) (fun i => by omega)
    let s1 := start + 256
    let s2 := s1 + r0ComputeLen
    let body : Straight n s1 s2 :=
      (r0Compute cl0 cl1 s1 r0Vec).append
        ((clLoadWord (List.range' 263 256) (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩)).append
         (clLoadWord (List.range' 580 256) (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩)))
    ∃ cs : List ℂ,
      List.Forall₂ (fun b c =>
        b.history.length = r0ComputeLen ∧
        b.kraus (Prep y (ket zeroBasisState)) =
          c • Prep y (ket (pointWrite (r0Point (clVecVal r0Vec h1)) zeroBasisState)))
        ((body.instantiate read h1).run) cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  intro r0Vec s1 s2 body
  have hcomp := CatHistSim.ofClSpec (y := y) hcl0y hcl1y
    (r0Compute_spec (n := n) cl0 cl1 hne s1 r0Vec) read h1
  have hloadX := fun (h2 : Fin s2 → Bool) =>
    clLoadWord_sim (n := n) y (List.range' 263 256) hyX
      (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) read h2
  have hloadY := fun (h2 : Fin s2 → Bool) =>
    clLoadWord_sim (n := n) y (List.range' 580 256) hyY
      (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) read h2
  have hload := fun (h2 : Fin s2 → Bool) =>
    CatHistSim.seq (hloadX h2) (fun h3 _ heq => heq ▸ hloadY h2)
      (Vout := fun _ _ => True)
      (Fout := fun h4 t =>
        xorWordBasis true (List.range' 580 256) (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h4
          (xorWordBasis true (List.range' 263 256) (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h4 t))
      (Pout := fun _ _ => false)
      (fun _ h3 _ _ h23 h33 => h33.trans h23)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun h3 h4 t _ _ h23 h34 _ => by subst h23; subst h34; exact ⟨rfl, rfl⟩)
  have hfull := CatHistSim.seq hcomp (fun h2 _ _ => hload h2)
    (Vout := fun _ t => t cl0 = false ∧ t cl1 = false)
    (Fout := fun h3 t =>
      xorWordBasis true (List.range' 580 256) (fun i => r0OutY s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h3
        (xorWordBasis true (List.range' 263 256) (fun i => r0OutX s1 ⟨i.val, by simpa only [List.length_range'] using i.isLt⟩) h3 t))
    (Pout := fun _ _ => false)
    (fun h2 h3 _ _ hP h23 => h23 ▸ hP)
    (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h2 h3 t _ _ _ h23 _ => by subst h23; exact ⟨rfl, rfl⟩)
  obtain ⟨cs, hal, hsum⟩ := hfull
  refine ⟨cs, ?_, hsum⟩
  have hm := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hm.1, fun idx hi1 hi2 => ?_⟩
  obtain ⟨hlen, hP_imp, hact⟩ := hm.2 idx hi1 hi2
  refine ⟨by dsimp only [body, s2, s1] at hlen ⊢; omega, ?_⟩
  by_cases hc : cs.get ⟨idx, hi2⟩ = 0
  · have hzero := hact zeroBasisState ⟨rfl, rfl⟩
    dsimp only [body] at hzero ⊢
    simp only [hc, zero_smul] at hzero ⊢; exact hzero
  · obtain ⟨hx_lt, hy_lt, hcoord⟩ := hP_imp hc
    have hact0 := hact zeroBasisState ⟨rfl, rfl⟩
    dsimp only [body] at hact0 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul] at hact0
    rw [hact0]
    congr 3
    exact xorXY_eq_pointWrite (r0OutX s1) (r0OutY s1) _ (r0Point (clVecVal r0Vec h1)) hx_lt hy_lt hcoord

end
end ShorECDLP.Entrant.R0Blinding
end MergePart_R0Blinding

section MergePart_Schedule27Core
/-! ## Section 1. Odd-Input `env460` Bad-Stack Cardinality (`BadStackOdd460`, `BadDenom460`, `badList460`) -/

namespace ShorECDLP.Entrant.BadStackOdd460
open ECDSAAdd ECDSAAdd.SkywalkNat ShorECDLP.Entrant.SkywalkTail485
open ShorECDLP.Entrant.Env460Walk ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.BodyWindow ShorECDLP.Secp256k1 ShorECDLP.Challenge
open scoped Classical
noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Nat.iterate pathsOf

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-- Odd inputs in `(0, p)` violating `Env460Walk.GoodStack Env460Walk.env460`. -/
def badStackOdd460 : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => x % 2 = 1 ∧ ¬ Env460Walk.GoodStack Env460Walk.env460 x)

/-- All nonzero denominators in `(0, p)` whose `oddLiftNat` violates `Env460Walk.GoodStack env460`. -/
def BadDenom460 : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => ¬ Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat x))

private theorem badStackOdd_hcov (S : Nat) (pw : Nat → Nat)
    (hS_eq : Env460Walk.env460.S = S) (hpw_eq : Env460Walk.env460.postW = pw)
    (hdrops_ok : ∀ i, 1 ≤ i → i < S → pw i < (if i = 0 then 258 else pw (i - 1)) → pw i < S - i + 1 →
      1 ≤ i ∧ 2 ≤ pw i ∧ pw i ≤ 257) :
    badStackOdd460 ⊆ BadS_k0 S 0 ∪
      ((Finset.range S).filter (fun i =>
        1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1)).biUnion
        (fun i => BadDrop_k0 i (257 - pw i) (dropGap S pw i (257 - pw i)) 0) := by
  intro x hx
  obtain ⟨hxI, hxOdd, hng⟩ := Finset.mem_filter.mp hx
  by_cases hterm : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u = 0
  · apply Finset.mem_union_right
    have hne : ¬ ∀ i, 1 ≤ i → i < Env460Walk.env460.S →
        Env460Walk.env460.postW i < Env460Walk.env460.preW i →
        Env460Walk.env460.postW i < Env460Walk.env460.S - i + 1 →
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (Env460Walk.env460.postW i - 1) :=
      fun hall => hng ⟨hS_eq.symm ▸ hterm, hall⟩
    push_neg at hne
    have hpre_eq : ∀ j, Env460Walk.env460.preW j = if j = 0 then 258 else pw (j - 1) := fun j => by
      simp [Env460Walk.EnvSchedule.preW, Env460Walk.EnvSchedule.stageW, hpw_eq]
    let viol : Nat → Prop := fun i => 1 ≤ i ∧ i < S ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧
      pw i < S - i + 1 ∧
      2 ^ (pw i - 1) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v
    have hex : ∃ i, viol i := by
      obtain ⟨i, hi1, hi2, hdrop, hramp, hge⟩ := hne
      rw [hS_eq] at hi2 hramp; rw [hpw_eq, hpre_eq] at hdrop; rw [hpw_eq] at hramp hge
      exact ⟨i, hi1, hi2, hdrop, hramp, hge⟩
    obtain ⟨hi1, hi2, hdrop, hramp, hge⟩ := Nat.find_spec hex
    have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
    set i := Nat.find hex
    have hok := hdrops_ok i hi1 hi2 hdrop hramp
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hi1, hdrop, hramp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxI, ?_⟩, by simp, by rwa [pow_zero, Nat.div_one], ?_⟩⟩
    · rwa [show 256 - (257 - pw i) = pw i - 1 by omega]
    · rcases dropGap_spec S pw i (257 - pw i) with h0 | hspec
      · rw [h0]; rfl
      · set g := dropGap S pw i (257 - pw i)
        obtain ⟨hg1, hg2, _, _, hpwg, hchk⟩ := hspec
        have hnv := hmin (i - g) (by omega)
        have hlt : (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).u +
            (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (pw i) := by
          by_contra hcon; push_neg at hcon
          exact hnv ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2, by rw [hpwg]; simpa using hcon⟩
        rcases allE_or_halves x (i - g) g with hE | hH
        · exact hE
        · exfalso
          rw [show i - g + g = i by omega] at hH
          have h2p : 2 * 2 ^ (pw i - 1) = 2 ^ (pw i) := by rw [← pow_succ']; congr 1; omega
          omega
  · apply Finset.mem_union_left
    have hbad : x ∈ BadS S := Finset.mem_filter.mpr ⟨hxI, hterm⟩
    exact Finset.mem_filter.mpr ⟨hbad, by simp, by rwa [pow_zero, Nat.div_one]⟩

section CertQ1321
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem sliceQ1321_0_217 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 0 217 = ⟨3871293118, -51⟩ := by
  decide +kernel

private theorem sliceQ1321_217_257 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 217 40 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_257_258 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 257 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_258_259 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 258 1 = ⟨2822114413, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_259_260 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 259 1 = ⟨2838007549, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_260_261 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 260 1 = ⟨2845954118, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_261_262 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 261 1 = ⟨2849927402, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_262_263 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 262 1 = ⟨2851914044, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_263_264 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 263 1 = ⟨2852907365, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_264_265 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 264 1 = ⟨2853404025, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_265_266 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 265 1 = ⟨2853721669, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_266_267 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 266 1 = ⟨2853845834, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_267_268 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 267 1 = ⟨2853907916, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_268_269 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 268 1 = ⟨2853938958, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_269_270 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 269 1 = ⟨2854023790, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_270_271 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 270 1 = ⟨2854231270, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_271_272 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 271 1 = ⟨2854432317, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_272_273 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 272 1 = ⟨2854385411, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_273_274 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 273 1 = ⟨2854565429, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_274_275 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 274 1 = ⟨2854574489, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_275_276 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 275 1 = ⟨2854585857, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_276_277 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 276 1 = ⟨2854713987, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_277_278 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 277 1 = ⟨2854896280, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_278_279 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 278 1 = ⟨2855090304, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_279_280 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 279 1 = ⟨2855555698, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_280_281 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 280 1 = ⟨2856317111, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_281_282 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 281 1 = ⟨2857463784, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_282_283 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 282 1 = ⟨2858978016, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_283_284 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 283 1 = ⟨2861824264, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_284_285 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 284 1 = ⟨2866227117, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_285_286 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 285 1 = ⟨2873557181, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_286_287 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 286 1 = ⟨2884765895, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_287_288 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 287 1 = ⟨2903707774, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_288_290 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 288 2 = ⟨2956252547, -57⟩ := by
  decide +kernel

private theorem sliceQ1321_290_291 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 290 1 = ⟨3053155632, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_291_292 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 291 1 = ⟨3173315537, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_292_293 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 292 1 = ⟨3359039445, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_293_294 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 293 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_294_295 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 294 1 = ⟨2353320942, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_295_297 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 295 2 = ⟨2775152458, -57⟩ := by
  decide +kernel

private theorem sliceQ1321_297_298 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 297 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_298_300 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 298 2 = ⟨2261836246, -57⟩ := by
  decide +kernel

private theorem sliceQ1321_300_301 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 300 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_301_303 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 301 2 = ⟨4221218541, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_303_304 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 303 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_304_306 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 304 2 = ⟨4256235338, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_306_307 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 306 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_307_309 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 307 2 = ⟨3796808680, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_309_311 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 309 2 = ⟨3575287732, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_311_312 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 311 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_312_314 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 312 2 = ⟨4149819367, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_314_316 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 314 2 = ⟨3897108594, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_316_317 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 316 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_317_319 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 317 2 = ⟨3859247952, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_319_321 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 319 2 = ⟨3665864709, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_321_322 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 321 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_322_324 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 322 2 = ⟨3645564064, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_324_325 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 324 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_325_327 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 325 2 = ⟨3448292584, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_327_329 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 327 2 = ⟨3468838261, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_329_330 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 329 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_330_332 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 330 2 = ⟨3306457876, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_332_334 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 332 2 = ⟨3304383686, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_334_335 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 334 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_335_337 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 335 2 = ⟨4025068789, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_337_339 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 337 2 = ⟨3852356634, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_339_340 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 339 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_340_342 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 340 2 = ⟨3836531530, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_342_344 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 342 2 = ⟨3654029634, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_344_345 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 344 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_345_347 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 345 2 = ⟨3641216820, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_347_348 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 347 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_348_350 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 348 2 = ⟨3475541702, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_350_352 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 350 2 = ⟨3461558399, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_352_353 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 352 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_353_355 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 353 2 = ⟨3268501877, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_355_357 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 355 2 = ⟨3286647228, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_357_358 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 357 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_358_360 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 358 2 = ⟨3978287414, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_360_362 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 360 2 = ⟨3748328676, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_362_363 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 362 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_363_365 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 363 2 = ⟨3761723320, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_365_366 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 365 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_366_368 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 366 2 = ⟨3547664643, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_368_370 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 368 2 = ⟨3536209747, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_370_371 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 370 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_371_373 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 371 2 = ⟨3363597439, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_373_375 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 373 2 = ⟨3333175976, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_375_376 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 375 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_376_378 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 376 2 = ⟨4032611782, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_378_380 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 378 2 = ⟨3839220662, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_380_381 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 380 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_381_383 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 381 2 = ⟨3819495849, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_383_384 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 383 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_384_386 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 384 2 = ⟨3678929655, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_386_388 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 386 2 = ⟨3783131130, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_388_389 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 388 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_389_391 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 389 2 = ⟨3931850394, -59⟩ := by
  decide +kernel

private theorem sliceQ1321_391_393 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 391 2 = ⟨2300985427, -57⟩ := by
  decide +kernel

private theorem sliceQ1321_393_395 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 393 2 = ⟨2763715805, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_395_396 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 395 1 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceQ1321_396_398 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 396 2 = ⟨2804811711, -58⟩ := by
  decide +kernel

private theorem sliceQ1321_398_439 :
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 398 41 = ⟨0, 0⟩ := by
  decide +kernel

private def slices103_Q1321 : List (Nat × Nat × DyadicHi) := [
  (0, 217, ⟨3871293118, -51⟩),
  (217, 257, ⟨0, 0⟩),
  (257, 258, ⟨0, 0⟩),
  (258, 259, ⟨2822114413, -58⟩),
  (259, 260, ⟨2838007549, -58⟩),
  (260, 261, ⟨2845954118, -58⟩),
  (261, 262, ⟨2849927402, -58⟩),
  (262, 263, ⟨2851914044, -58⟩),
  (263, 264, ⟨2852907365, -58⟩),
  (264, 265, ⟨2853404025, -58⟩),
  (265, 266, ⟨2853721669, -58⟩),
  (266, 267, ⟨2853845834, -58⟩),
  (267, 268, ⟨2853907916, -58⟩),
  (268, 269, ⟨2853938958, -58⟩),
  (269, 270, ⟨2854023790, -58⟩),
  (270, 271, ⟨2854231270, -58⟩),
  (271, 272, ⟨2854432317, -58⟩),
  (272, 273, ⟨2854385411, -58⟩),
  (273, 274, ⟨2854565429, -58⟩),
  (274, 275, ⟨2854574489, -58⟩),
  (275, 276, ⟨2854585857, -58⟩),
  (276, 277, ⟨2854713987, -58⟩),
  (277, 278, ⟨2854896280, -58⟩),
  (278, 279, ⟨2855090304, -58⟩),
  (279, 280, ⟨2855555698, -58⟩),
  (280, 281, ⟨2856317111, -58⟩),
  (281, 282, ⟨2857463784, -58⟩),
  (282, 283, ⟨2858978016, -58⟩),
  (283, 284, ⟨2861824264, -58⟩),
  (284, 285, ⟨2866227117, -58⟩),
  (285, 286, ⟨2873557181, -58⟩),
  (286, 287, ⟨2884765895, -58⟩),
  (287, 288, ⟨2903707774, -58⟩),
  (288, 290, ⟨2956252547, -57⟩),
  (290, 291, ⟨3053155632, -58⟩),
  (291, 292, ⟨3173315537, -58⟩),
  (292, 293, ⟨3359039445, -58⟩),
  (293, 294, ⟨0, 0⟩),
  (294, 295, ⟨2353320942, -58⟩),
  (295, 297, ⟨2775152458, -57⟩),
  (297, 298, ⟨0, 0⟩),
  (298, 300, ⟨2261836246, -57⟩),
  (300, 301, ⟨0, 0⟩),
  (301, 303, ⟨4221218541, -58⟩),
  (303, 304, ⟨0, 0⟩),
  (304, 306, ⟨4256235338, -58⟩),
  (306, 307, ⟨0, 0⟩),
  (307, 309, ⟨3796808680, -59⟩),
  (309, 311, ⟨3575287732, -58⟩),
  (311, 312, ⟨0, 0⟩),
  (312, 314, ⟨4149819367, -58⟩),
  (314, 316, ⟨3897108594, -59⟩),
  (316, 317, ⟨0, 0⟩),
  (317, 319, ⟨3859247952, -58⟩),
  (319, 321, ⟨3665864709, -59⟩),
  (321, 322, ⟨0, 0⟩),
  (322, 324, ⟨3645564064, -58⟩),
  (324, 325, ⟨0, 0⟩),
  (325, 327, ⟨3448292584, -59⟩),
  (327, 329, ⟨3468838261, -58⟩),
  (329, 330, ⟨0, 0⟩),
  (330, 332, ⟨3306457876, -59⟩),
  (332, 334, ⟨3304383686, -58⟩),
  (334, 335, ⟨0, 0⟩),
  (335, 337, ⟨4025068789, -58⟩),
  (337, 339, ⟨3852356634, -59⟩),
  (339, 340, ⟨0, 0⟩),
  (340, 342, ⟨3836531530, -58⟩),
  (342, 344, ⟨3654029634, -59⟩),
  (344, 345, ⟨0, 0⟩),
  (345, 347, ⟨3641216820, -58⟩),
  (347, 348, ⟨0, 0⟩),
  (348, 350, ⟨3475541702, -59⟩),
  (350, 352, ⟨3461558399, -58⟩),
  (352, 353, ⟨0, 0⟩),
  (353, 355, ⟨3268501877, -59⟩),
  (355, 357, ⟨3286647228, -58⟩),
  (357, 358, ⟨0, 0⟩),
  (358, 360, ⟨3978287414, -58⟩),
  (360, 362, ⟨3748328676, -59⟩),
  (362, 363, ⟨0, 0⟩),
  (363, 365, ⟨3761723320, -58⟩),
  (365, 366, ⟨0, 0⟩),
  (366, 368, ⟨3547664643, -59⟩),
  (368, 370, ⟨3536209747, -58⟩),
  (370, 371, ⟨0, 0⟩),
  (371, 373, ⟨3363597439, -59⟩),
  (373, 375, ⟨3333175976, -58⟩),
  (375, 376, ⟨0, 0⟩),
  (376, 378, ⟨4032611782, -58⟩),
  (378, 380, ⟨3839220662, -59⟩),
  (380, 381, ⟨0, 0⟩),
  (381, 383, ⟨3819495849, -58⟩),
  (383, 384, ⟨0, 0⟩),
  (384, 386, ⟨3678929655, -59⟩),
  (386, 388, ⟨3783131130, -58⟩),
  (388, 389, ⟨0, 0⟩),
  (389, 391, ⟨3931850394, -59⟩),
  (391, 393, ⟨2300985427, -57⟩),
  (393, 395, ⟨2763715805, -58⟩),
  (395, 396, ⟨0, 0⟩),
  (396, 398, ⟨2804811711, -58⟩),
  (398, 439, ⟨0, 0⟩)
]

private theorem slicesQ1321_cons {P : Nat × Nat × DyadicHi → Prop}
    {x : Nat × Nat × DyadicHi} {xs : List (Nat × Nat × DyadicHi)}
    (hx : P x) (hxs : ∀ s ∈ xs, P s) : ∀ s ∈ x :: xs, P s := by
  intro s hs; rcases List.mem_cons.mp hs with rfl | h; exact hx; exact hxs s h

private theorem slices103_Q1321_all : ∀ s ∈ slices103_Q1321,
    evalDropSliceR10 439 215 Env460Walk.env460PostW d_invT0_R10 s.1 (s.2.1 - s.1) = s.2.2 :=
  slicesQ1321_cons sliceQ1321_0_217 <|
  slicesQ1321_cons sliceQ1321_217_257 <|
  slicesQ1321_cons sliceQ1321_257_258 <|
  slicesQ1321_cons sliceQ1321_258_259 <|
  slicesQ1321_cons sliceQ1321_259_260 <|
  slicesQ1321_cons sliceQ1321_260_261 <|
  slicesQ1321_cons sliceQ1321_261_262 <|
  slicesQ1321_cons sliceQ1321_262_263 <|
  slicesQ1321_cons sliceQ1321_263_264 <|
  slicesQ1321_cons sliceQ1321_264_265 <|
  slicesQ1321_cons sliceQ1321_265_266 <|
  slicesQ1321_cons sliceQ1321_266_267 <|
  slicesQ1321_cons sliceQ1321_267_268 <|
  slicesQ1321_cons sliceQ1321_268_269 <|
  slicesQ1321_cons sliceQ1321_269_270 <|
  slicesQ1321_cons sliceQ1321_270_271 <|
  slicesQ1321_cons sliceQ1321_271_272 <|
  slicesQ1321_cons sliceQ1321_272_273 <|
  slicesQ1321_cons sliceQ1321_273_274 <|
  slicesQ1321_cons sliceQ1321_274_275 <|
  slicesQ1321_cons sliceQ1321_275_276 <|
  slicesQ1321_cons sliceQ1321_276_277 <|
  slicesQ1321_cons sliceQ1321_277_278 <|
  slicesQ1321_cons sliceQ1321_278_279 <|
  slicesQ1321_cons sliceQ1321_279_280 <|
  slicesQ1321_cons sliceQ1321_280_281 <|
  slicesQ1321_cons sliceQ1321_281_282 <|
  slicesQ1321_cons sliceQ1321_282_283 <|
  slicesQ1321_cons sliceQ1321_283_284 <|
  slicesQ1321_cons sliceQ1321_284_285 <|
  slicesQ1321_cons sliceQ1321_285_286 <|
  slicesQ1321_cons sliceQ1321_286_287 <|
  slicesQ1321_cons sliceQ1321_287_288 <|
  slicesQ1321_cons sliceQ1321_288_290 <|
  slicesQ1321_cons sliceQ1321_290_291 <|
  slicesQ1321_cons sliceQ1321_291_292 <|
  slicesQ1321_cons sliceQ1321_292_293 <|
  slicesQ1321_cons sliceQ1321_293_294 <|
  slicesQ1321_cons sliceQ1321_294_295 <|
  slicesQ1321_cons sliceQ1321_295_297 <|
  slicesQ1321_cons sliceQ1321_297_298 <|
  slicesQ1321_cons sliceQ1321_298_300 <|
  slicesQ1321_cons sliceQ1321_300_301 <|
  slicesQ1321_cons sliceQ1321_301_303 <|
  slicesQ1321_cons sliceQ1321_303_304 <|
  slicesQ1321_cons sliceQ1321_304_306 <|
  slicesQ1321_cons sliceQ1321_306_307 <|
  slicesQ1321_cons sliceQ1321_307_309 <|
  slicesQ1321_cons sliceQ1321_309_311 <|
  slicesQ1321_cons sliceQ1321_311_312 <|
  slicesQ1321_cons sliceQ1321_312_314 <|
  slicesQ1321_cons sliceQ1321_314_316 <|
  slicesQ1321_cons sliceQ1321_316_317 <|
  slicesQ1321_cons sliceQ1321_317_319 <|
  slicesQ1321_cons sliceQ1321_319_321 <|
  slicesQ1321_cons sliceQ1321_321_322 <|
  slicesQ1321_cons sliceQ1321_322_324 <|
  slicesQ1321_cons sliceQ1321_324_325 <|
  slicesQ1321_cons sliceQ1321_325_327 <|
  slicesQ1321_cons sliceQ1321_327_329 <|
  slicesQ1321_cons sliceQ1321_329_330 <|
  slicesQ1321_cons sliceQ1321_330_332 <|
  slicesQ1321_cons sliceQ1321_332_334 <|
  slicesQ1321_cons sliceQ1321_334_335 <|
  slicesQ1321_cons sliceQ1321_335_337 <|
  slicesQ1321_cons sliceQ1321_337_339 <|
  slicesQ1321_cons sliceQ1321_339_340 <|
  slicesQ1321_cons sliceQ1321_340_342 <|
  slicesQ1321_cons sliceQ1321_342_344 <|
  slicesQ1321_cons sliceQ1321_344_345 <|
  slicesQ1321_cons sliceQ1321_345_347 <|
  slicesQ1321_cons sliceQ1321_347_348 <|
  slicesQ1321_cons sliceQ1321_348_350 <|
  slicesQ1321_cons sliceQ1321_350_352 <|
  slicesQ1321_cons sliceQ1321_352_353 <|
  slicesQ1321_cons sliceQ1321_353_355 <|
  slicesQ1321_cons sliceQ1321_355_357 <|
  slicesQ1321_cons sliceQ1321_357_358 <|
  slicesQ1321_cons sliceQ1321_358_360 <|
  slicesQ1321_cons sliceQ1321_360_362 <|
  slicesQ1321_cons sliceQ1321_362_363 <|
  slicesQ1321_cons sliceQ1321_363_365 <|
  slicesQ1321_cons sliceQ1321_365_366 <|
  slicesQ1321_cons sliceQ1321_366_368 <|
  slicesQ1321_cons sliceQ1321_368_370 <|
  slicesQ1321_cons sliceQ1321_370_371 <|
  slicesQ1321_cons sliceQ1321_371_373 <|
  slicesQ1321_cons sliceQ1321_373_375 <|
  slicesQ1321_cons sliceQ1321_375_376 <|
  slicesQ1321_cons sliceQ1321_376_378 <|
  slicesQ1321_cons sliceQ1321_378_380 <|
  slicesQ1321_cons sliceQ1321_380_381 <|
  slicesQ1321_cons sliceQ1321_381_383 <|
  slicesQ1321_cons sliceQ1321_383_384 <|
  slicesQ1321_cons sliceQ1321_384_386 <|
  slicesQ1321_cons sliceQ1321_386_388 <|
  slicesQ1321_cons sliceQ1321_388_389 <|
  slicesQ1321_cons sliceQ1321_389_391 <|
  slicesQ1321_cons sliceQ1321_391_393 <|
  slicesQ1321_cons sliceQ1321_393_395 <|
  slicesQ1321_cons sliceQ1321_395_396 <|
  slicesQ1321_cons sliceQ1321_396_398 <|
  slicesQ1321_cons sliceQ1321_398_439 <|
  fun _ h => nomatch h

end CertQ1321
theorem badStackOdd460_card :
    ((badStackOdd460).card : ℝ) ≤ (6770905767 : ℝ) / 10 ^ 15 * (2 : ℝ) ^ 256 := by
  have hdrops_ok : ∀ i, 1 ≤ i → i < 439 →
      Env460Walk.env460PostW i < (if i = 0 then 258 else Env460Walk.env460PostW (i - 1)) →
      Env460Walk.env460PostW i < 439 - i + 1 →
      1 ≤ i ∧ 2 ≤ Env460Walk.env460PostW i ∧ Env460Walk.env460PostW i ≤ 257 := fun i hi1 hi2 hdrop hramp =>
    (by decide +kernel : ∀ i < 439, 1 ≤ i →
      Env460Walk.env460PostW i < (if i = 0 then 258 else Env460Walk.env460PostW (i - 1)) →
      Env460Walk.env460PostW i < 439 - i + 1 →
      1 ≤ i ∧ 2 ≤ Env460Walk.env460PostW i ∧ Env460Walk.env460PostW i ≤ 257) i hi2 hi1 hdrop hramp
  have h := card_le_of_evalGlobalSlicesR10 439 215 49 1715 1000 Env460Walk.env460PostW badStackOdd460
    (by decide) (by decide) (by decide) (by decide)
    hdrops_ok (badStackOdd_hcov 439 Env460Walk.env460PostW rfl rfl hdrops_ok)
    slices103_Q1321 (by decide +kernel) slices103_Q1321_all
    6770905767 (10 ^ 15) (by decide) (by decide +kernel)
  simpa only [Nat.cast_ofNat, Nat.cast_pow] using h

/-- Odd inputs in `(0, p)` whose Skywalk has not terminated by tick `T`. -/
def badStackOddT (T : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => x % 2 = 1 ∧ (SkywalkNat.step^[T] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0)

/-- All nonzero denominators in `(0, p)` whose `oddLiftNat` has not terminated by tick `T`. -/
def BadDenomT (T : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => (SkywalkNat.step^[T] (SkywalkNat.init (oddLiftNat x) ECDSAAdd.p)).u ≠ 0)

theorem badDenomT_card (T : Nat) : (BadDenomT T).card ≤ 2 * (badStackOddT T).card := by
  have hp_odd : ECDSAAdd.p % 2 = 1 := by decide
  have hsub : BadDenomT T ⊆ badStackOddT T ∪ (badStackOddT T).image (fun z => ECDSAAdd.p - z) := by
    intro x hx
    obtain ⟨hxI, hng⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
    by_cases hpar : x % 2 = 1
    · apply Finset.mem_union_left
      have hod : oddLiftNat x = x := by unfold oddLiftNat; rw [if_neg (by omega)]
      rw [hod] at hng
      exact Finset.mem_filter.mpr ⟨hxI, hpar, hng⟩
    · apply Finset.mem_union_right
      have hod : oddLiftNat x = ECDSAAdd.p - x := by unfold oddLiftNat; rw [if_pos (by omega)]
      rw [hod] at hng
      refine Finset.mem_image.mpr ⟨ECDSAAdd.p - x, ?_, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, hng⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := badStackOddT T) (f := fun z => ECDSAAdd.p - z)
  omega

private theorem badStackOddT_of_dyadic (T m e tNum tDen num den : Nat)
    (hT : T ≤ 512) (hm : 1 + m ≤ T) (htN : 0 < tNum) (htD : 0 < tDen) (hden : 0 < den)
    (hle : (evalK0ZeroQ1_440_R9 T m e tNum tDen).leRat num den = true) :
    ((badStackOddT T).card : ℝ) ≤ (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ 256 := by
  have hsub : badStackOddT T ⊆ S1_tilde_R10 m ∪ (BadS_k0 T 0 \ S1_tilde_R10 m) := by
    intro x hx
    obtain ⟨hxI, hxOdd, hne⟩ := Finset.mem_filter.mp hx
    have hB : x ∈ BadS_k0 T 0 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxI, hne⟩, by simp, by rwa [pow_zero, Nat.div_one]⟩
    by_cases h1 : x ∈ S1_tilde_R10 m
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB, h1⟩)
  have hcard : ((badStackOddT T).card : ℝ) ≤ ((S1_tilde_R10 m).card : ℝ) + ((BadS_k0 T 0 \ S1_tilde_R10 m).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hk0 := evalK0ZeroQ1_440_R9_sound T m e tNum tDen hT hm htN htD
  have hrat := mul_le_mul_of_nonneg_right (DyadicHi.leRat_sound _ num den hden hle) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  exact hcard.trans (hk0.trans hrat)

/-- Per-tick `SkyMathR9` tail parameters `(m, e, tNum, num12)` for `t ∈ [414..438]`. -/
def lateSkyParams (t : Nat) : Nat × Nat × Nat × Nat :=
  match t with
  | 414 => (199, 49, 1480, 237314316154)
  | 415 => (200, 49, 1549, 150096505357)
  | 416 => (201, 49, 1621, 97689406685)
  | 417 => (201, 49, 1517, 63402382716)
  | 418 => (202, 49, 1588, 40277555367)
  | 419 => (203, 49, 1662, 26317932462)
  | 420 => (203, 49, 1556, 16950311103)
  | 421 => (204, 49, 1629, 10814893366)
  | 422 => (205, 49, 1705, 7093911864)
  | 423 => (205, 49, 1596, 4534590597)
  | 424 => (206, 49, 1671, 2905653765)
  | 425 => (207, 49, 1749, 1913136680)
  | 426 => (207, 49, 1637, 1213902718)
  | 427 => (208, 49, 1714, 781128947)
  | 428 => (209, 49, 1794, 516209269)
  | 429 => (209, 49, 1679, 325170977)
  | 430 => (210, 49, 1758, 210113241)
  | 431 => (210, 49, 1646, 138288286)
  | 432 => (211, 49, 1722, 87160189)
  | 433 => (212, 49, 1803, 56549724)
  | 434 => (212, 49, 1688, 36926391)
  | 435 => (213, 49, 1767, 23377563)
  | 436 => (214, 49, 1849, 15228204)
  | 437 => (214, 49, 1731, 9866913)
  | 438 => (215, 49, 1812, 6274071)
  | _ => (0, 0, 0, 0)

def lateSkyNum12 (t : Nat) : Nat := (lateSkyParams t).2.2.2

private theorem lateSkyParams_valid :
    ∀ t ∈ List.range' 414 25,
      let p := lateSkyParams t
      t ≤ 512 ∧ 1 + p.1 ≤ t ∧ 0 < p.2.2.1 ∧
      (evalK0ZeroQ1_440_R9 t p.1 p.2.1 p.2.2.1 1000).leRat p.2.2.2 (10 ^ 12) = true := by
  decide +kernel

theorem badStackOddT_late_card (t : Nat) (ht : t ∈ List.range' 414 25) :
    ((badStackOddT t).card : ℝ) ≤ (lateSkyNum12 t : ℝ) / 10 ^ 12 * (2 : ℝ) ^ 256 := by
  have hv := lateSkyParams_valid t ht
  have h := badStackOddT_of_dyadic t (lateSkyParams t).1 (lateSkyParams t).2.1 (lateSkyParams t).2.2.1
    1000 (lateSkyParams t).2.2.2 (10 ^ 12) hv.1 hv.2.1 hv.2.2.1 (by decide) (by decide) hv.2.2.2
  simpa only [lateSkyNum12, Nat.cast_ofNat, Nat.cast_pow] using h

theorem badDenom460_card : BadDenom460.card ≤ 2 * badStackOdd460.card := by
  have hp_odd : ECDSAAdd.p % 2 = 1 := by decide
  have hsub : BadDenom460 ⊆ badStackOdd460 ∪ badStackOdd460.image (fun z => ECDSAAdd.p - z) := by
    intro x hx
    obtain ⟨hxI, hng⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
    by_cases hpar : x % 2 = 1
    · apply Finset.mem_union_left
      have hod : oddLiftNat x = x := by unfold oddLiftNat; rw [if_neg (by omega)]
      rw [hod] at hng
      exact Finset.mem_filter.mpr ⟨hxI, hpar, hng⟩
    · apply Finset.mem_union_right
      have hod : oddLiftNat x = ECDSAAdd.p - x := by unfold oddLiftNat; rw [if_pos (by omega)]
      rw [hod] at hng
      refine Finset.mem_image.mpr ⟨ECDSAAdd.p - x, ?_, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, hng⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := badStackOdd460) (f := fun z => ECDSAAdd.p - z)
  omega

private def pointsListWithX (x : ShorECDLP.Fp) : List Point :=
  if h : ∃ y : ShorECDLP.Fp, curve.toAffine.Nonsingular x y then
    let hns := Classical.choose_spec h
    (WeierstrassCurve.Affine.Point.some hns : Point) :: -(WeierstrassCurve.Affine.Point.some hns : Point) :: List.nil
  else List.nil

private theorem pointsListWithX_length_le (x : ShorECDLP.Fp) : (pointsListWithX x).length ≤ 2 := by
  unfold pointsListWithX; split_ifs <;> simp

private theorem mem_pointsListWithX {x y : ShorECDLP.Fp} (hns : curve.toAffine.Nonsingular x y) :
    (WeierstrassCurve.Affine.Point.some hns : Point) ∈ pointsListWithX x := by
  have hex : ∃ y' : ShorECDLP.Fp, curve.toAffine.Nonsingular x y' := ⟨y, hns⟩
  unfold pointsListWithX; rw [dif_pos hex]
  set y' := Classical.choose hex
  have hns' : curve.toAffine.Nonsingular x y' := Classical.choose_spec hex
  have heq1 : y ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y).mp hns.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  have heq2 : y' ^ 2 = x ^ 3 + 7 := by
    have h := (curve.toAffine.equation_iff x y').mp hns'.1
    simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with rfl | rfl
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [List.mem_singleton, WeierstrassCurve.Affine.Point.neg_some]
    congr 1; simp [WeierstrassCurve.Affine.negY, curve, y']

/-- All residue values `y < p` violating `GoodRSubTop` (`y + 2^(256 - rsubFK) ≤ p`). -/
def BadRSubTop : Finset Nat :=
  (Finset.range ECDSAAdd.p).filter (fun y => ¬ (y + 2 ^ (256 - LowQPeripherals.rsubFK) ≤ ECDSAAdd.p))

/-- All residue values `y < p` violating `GoodYBTop` (`y + 2^(256 - ybFK) ≤ p`). -/
def BadYBTop : Finset Nat :=
  (Finset.range ECDSAAdd.p).filter (fun y => ¬ (y + 2 ^ (256 - BodyWindow.ybFK) ≤ ECDSAAdd.p))

/-- All residue values `z < p` violating `GoodRSubFold` (`z % 2^rsubFW + cNat < 2^rsubFW`). -/
def BadRSubFold : Finset Nat :=
  (Finset.range ECDSAAdd.p).filter (fun z => ¬ (z % 2 ^ LowQPeripherals.rsubFW + YBlinding.cNat < 2 ^ LowQPeripherals.rsubFW))

/-- All residue values `z < p` violating `GoodYBFold` (`z % 2^ybFW + cNat < 2^ybFW`). -/
def BadYBFold : Finset Nat :=
  (Finset.range ECDSAAdd.p).filter (fun z => ¬ (z % 2 ^ BodyWindow.ybFW + YBlinding.cNat < 2 ^ BodyWindow.ybFW))

theorem badRSubTop_card : BadRSubTop.card ≤ 2 ^ (256 - LowQPeripherals.rsubFK) := by
  have hp_ge : 2 ^ (256 - LowQPeripherals.rsubFK) ≤ ECDSAAdd.p := by
    unfold LowQPeripherals.rsubFK; decide
  have hsub : BadRSubTop ⊆ Finset.Ico (ECDSAAdd.p - 2 ^ (256 - LowQPeripherals.rsubFK)) ECDSAAdd.p := by
    intro y hy
    simp only [BadRSubTop, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hy ⊢
    omega
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico, Nat.sub_sub_self hp_ge])

theorem badYBTop_card : BadYBTop.card ≤ 2 ^ (256 - BodyWindow.ybFK) := by
  have hp_ge : 2 ^ (256 - BodyWindow.ybFK) ≤ ECDSAAdd.p := by
    unfold BodyWindow.ybFK; decide
  have hsub : BadYBTop ⊆ Finset.Ico (ECDSAAdd.p - 2 ^ (256 - BodyWindow.ybFK)) ECDSAAdd.p := by
    intro y hy
    simp only [BadYBTop, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hy ⊢
    omega
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico, Nat.sub_sub_self hp_ge])

theorem badRSubFold_card : BadRSubFold.card ≤ YBlinding.cNat * 2 ^ (256 - LowQPeripherals.rsubFW) := by
  have hp_lt : ECDSAAdd.p < 2 ^ 256 := by decide
  let R : Finset (Nat × Nat) := Finset.range (2 ^ (256 - LowQPeripherals.rsubFW)) ×ˢ Finset.range YBlinding.cNat
  let g : Nat → Nat × Nat := fun z =>
    (z / 2 ^ LowQPeripherals.rsubFW, 2 ^ LowQPeripherals.rsubFW - 1 - z % 2 ^ LowQPeripherals.rsubFW)
  have hmaps : Set.MapsTo g (BadRSubFold : Set Nat) (R : Set (Nat × Nat)) := by
    intro z hz
    simp only [Finset.mem_coe, BadRSubFold, R, Finset.mem_filter, Finset.mem_range,
      Finset.mem_product, g] at hz ⊢
    have hpow : 2 ^ LowQPeripherals.rsubFW * 2 ^ (256 - LowQPeripherals.rsubFW) = 2 ^ 256 := by
      rw [← pow_add]; congr 1
    have hmod := Nat.mod_lt z (Nat.two_pow_pos LowQPeripherals.rsubFW)
    have hge : 2 ^ LowQPeripherals.rsubFW ≤ z % 2 ^ LowQPeripherals.rsubFW + YBlinding.cNat := Nat.le_of_not_lt hz.2
    exact ⟨Nat.div_lt_of_lt_mul (hpow.symm ▸ hz.1.trans hp_lt), by omega⟩
  have hinj : Set.InjOn g (BadRSubFold : Set Nat) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, BadRSubFold, Finset.mem_filter, Finset.mem_range, g] at ha hb heq
    have hpair := Prod.mk.inj heq
    have hq := hpair.1
    have ha_r := Nat.mod_lt a (Nat.two_pow_pos LowQPeripherals.rsubFW)
    have hb_r := Nat.mod_lt b (Nat.two_pow_pos LowQPeripherals.rsubFW)
    have hr : a % 2 ^ LowQPeripherals.rsubFW = b % 2 ^ LowQPeripherals.rsubFW := by
      have := hpair.2; omega
    rw [← Nat.div_add_mod a (2 ^ LowQPeripherals.rsubFW),
        ← Nat.div_add_mod b (2 ^ LowQPeripherals.rsubFW), hq, hr]
  have hle := Finset.card_le_card_of_injOn g hmaps hinj
  dsimp only [R] at hle
  rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm] at hle
  exact hle

theorem badYBFold_card : BadYBFold.card ≤ YBlinding.cNat * 2 ^ (256 - BodyWindow.ybFW) := by
  have hp_lt : ECDSAAdd.p < 2 ^ 256 := by decide
  let R : Finset (Nat × Nat) := Finset.range (2 ^ (256 - BodyWindow.ybFW)) ×ˢ Finset.range YBlinding.cNat
  let g : Nat → Nat × Nat := fun z =>
    (z / 2 ^ BodyWindow.ybFW, 2 ^ BodyWindow.ybFW - 1 - z % 2 ^ BodyWindow.ybFW)
  have hmaps : Set.MapsTo g (BadYBFold : Set Nat) (R : Set (Nat × Nat)) := by
    intro z hz
    simp only [Finset.mem_coe, BadYBFold, R, Finset.mem_filter, Finset.mem_range,
      Finset.mem_product, g] at hz ⊢
    have hpow : 2 ^ BodyWindow.ybFW * 2 ^ (256 - BodyWindow.ybFW) = 2 ^ 256 := by
      rw [← pow_add]; congr 1
    have hmod := Nat.mod_lt z (Nat.two_pow_pos BodyWindow.ybFW)
    have hge : 2 ^ BodyWindow.ybFW ≤ z % 2 ^ BodyWindow.ybFW + YBlinding.cNat := Nat.le_of_not_lt hz.2
    exact ⟨Nat.div_lt_of_lt_mul (hpow.symm ▸ hz.1.trans hp_lt), by omega⟩
  have hinj : Set.InjOn g (BadYBFold : Set Nat) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, BadYBFold, Finset.mem_filter, Finset.mem_range, g] at ha hb heq
    have hpair := Prod.mk.inj heq
    have hq := hpair.1
    have ha_r := Nat.mod_lt a (Nat.two_pow_pos BodyWindow.ybFW)
    have hb_r := Nat.mod_lt b (Nat.two_pow_pos BodyWindow.ybFW)
    have hr : a % 2 ^ BodyWindow.ybFW = b % 2 ^ BodyWindow.ybFW := by
      have := hpair.2; omega
    rw [← Nat.div_add_mod a (2 ^ BodyWindow.ybFW),
        ← Nat.div_add_mod b (2 ^ BodyWindow.ybFW), hq, hr]
  have hle := Finset.card_le_card_of_injOn g hmaps hinj
  dsimp only [R] at hle
  rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm] at hle
  exact hle

private def pointsListWithY (y : ShorECDLP.Fp) : List Point :=
  let S (P : Point) : Prop := ∃ (x : ShorECDLP.Fp) (hns : curve.toAffine.Nonsingular x y), P = .some hns
  if h1 : ∃ P1, S P1 then
    let P1 := Classical.choose h1
    if h2 : ∃ P2, S P2 ∧ P2 ≠ P1 then
      let P2 := Classical.choose h2
      if h3 : ∃ P3, S P3 ∧ P3 ≠ P1 ∧ P3 ≠ P2 then
        let P3 := Classical.choose h3
        P1 :: P2 :: P3 :: List.nil
      else P1 :: P2 :: List.nil
    else P1 :: List.nil
  else List.nil

private theorem pointsListWithY_length_le (y : ShorECDLP.Fp) : (pointsListWithY y).length ≤ 3 := by
  unfold pointsListWithY; dsimp only; split_ifs <;> simp

private theorem mem_pointsListWithY {x y : ShorECDLP.Fp} (hns : curve.toAffine.Nonsingular x y) :
    (WeierstrassCurve.Affine.Point.some hns : Point) ∈ pointsListWithY y := by
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  let S (P : Point) : Prop := ∃ (x' : ShorECDLP.Fp) (hns' : curve.toAffine.Nonsingular x' y), P = .some hns'
  have hS : S (.some hns) := ⟨x, hns, rfl⟩
  have h1 : ∃ P1, S P1 := ⟨.some hns, hS⟩
  unfold pointsListWithY; dsimp only; rw [dif_pos h1]
  set P1 := Classical.choose h1
  by_cases he1 : (WeierstrassCurve.Affine.Point.some hns : Point) = P1
  · split_ifs <;> simp [he1]
  · have h2 : ∃ P2, S P2 ∧ P2 ≠ P1 := ⟨.some hns, hS, he1⟩
    rw [dif_pos h2]
    set P2 := Classical.choose h2
    by_cases he2 : (WeierstrassCurve.Affine.Point.some hns : Point) = P2
    · split_ifs <;> simp [he2]
    · have h3 : ∃ P3, S P3 ∧ P3 ≠ P1 ∧ P3 ≠ P2 := ⟨.some hns, hS, he1, he2⟩
      rw [dif_pos h3]
      set P3 := Classical.choose h3
      by_cases he3 : (WeierstrassCurve.Affine.Point.some hns : Point) = P3
      · simp [he3]
      · exfalso
        obtain ⟨x1, hns1, hP1⟩ := Classical.choose_spec h1
        obtain ⟨⟨x2, hns2, hP2⟩, h21⟩ := Classical.choose_spec h2
        obtain ⟨⟨x3, hns3, hP3⟩, h31, h32⟩ := Classical.choose_spec h3
        change P1 = .some hns1 at hP1
        change P2 = .some hns2 at hP2
        change P3 = .some hns3 at hP3
        have hcube : ∀ {a : ShorECDLP.Fp}, curve.toAffine.Nonsingular a y → a ^ 3 = y ^ 2 - 7 := fun {a} ha => by
          have h := (curve.toAffine.equation_iff a y).mp ha.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h
          linear_combination -h
        have hne_x : ∀ {a b : ShorECDLP.Fp} {ha : curve.toAffine.Nonsingular a y} {hb : curve.toAffine.Nonsingular b y},
            (WeierstrassCurve.Affine.Point.some ha : Point) ≠ .some hb → a ≠ b := fun hne hab => by
          subst hab; exact hne rfl
        have h12 : x2 ≠ x1 := hne_x (by rw [← hP2, ← hP1]; exact h21)
        have h13 : x3 ≠ x1 := hne_x (by rw [← hP3, ← hP1]; exact h31)
        have h23 : x3 ≠ x2 := hne_x (by rw [← hP3, ← hP2]; exact h32)
        have h14 : x ≠ x1 := hne_x (by rw [← hP1]; exact he1)
        have h24 : x ≠ x2 := hne_x (by rw [← hP2]; exact he2)
        have h34 : x ≠ x3 := hne_x (by rw [← hP3]; exact he3)
        have hq : ∀ {a : ShorECDLP.Fp}, a ^ 3 = x1 ^ 3 → a ≠ x1 → a ^ 2 + a * x1 + x1 ^ 2 = 0 := fun {a} hc ha => by
          have hf : (a - x1) * (a ^ 2 + a * x1 + x1 ^ 2) = 0 := by linear_combination hc
          exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr ha)
        have hq2 := hq ((hcube hns2).trans (hcube hns1).symm) h12
        have hq3 := hq ((hcube hns3).trans (hcube hns1).symm) h13
        have hq4 := hq ((hcube hns).trans (hcube hns1).symm) h14
        have hs3 : x3 + x2 + x1 = 0 := by
          have hf : (x3 - x2) * (x3 + x2 + x1) = 0 := by linear_combination hq3 - hq2
          exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h23)
        have hs4 : x + x2 + x1 = 0 := by
          have hf : (x - x2) * (x + x2 + x1) = 0 := by linear_combination hq4 - hq2
          exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h24)
        exact h34 (by linear_combination hs4 - hs3)

private def pointsListWithSlope (cx cy b : ShorECDLP.Fp) : List Point :=
  let S (P : Point) : Prop :=
    ∃ (x y : ShorECDLP.Fp) (hns : curve.toAffine.Nonsingular x y), P = .some hns ∧ x ≠ cx ∧ y - cy = b * (x - cx)
  if h1 : ∃ P1, S P1 then
    let P1 := Classical.choose h1
    if h2 : ∃ P2, S P2 ∧ P2 ≠ P1 then
      let P2 := Classical.choose h2
      P1 :: P2 :: List.nil
    else P1 :: List.nil
  else List.nil

private theorem pointsListWithSlope_length_le (cx cy b : ShorECDLP.Fp) : (pointsListWithSlope cx cy b).length ≤ 2 := by
  unfold pointsListWithSlope; dsimp only; split_ifs <;> simp

private theorem mem_pointsListWithSlope {x y cx cy b : ShorECDLP.Fp}
    (hns : curve.toAffine.Nonsingular x y) (hnsC : curve.toAffine.Nonsingular cx cy)
    (hne : x ≠ cx) (hsl : y - cy = b * (x - cx)) :
    (WeierstrassCurve.Affine.Point.some hns : Point) ∈ pointsListWithSlope cx cy b := by
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  let S (P : Point) : Prop :=
    ∃ (x' y' : ShorECDLP.Fp) (hns' : curve.toAffine.Nonsingular x' y'), P = .some hns' ∧ x' ≠ cx ∧ y' - cy = b * (x' - cx)
  have hS : S (.some hns) := ⟨x, y, hns, rfl, hne, hsl⟩
  have h1 : ∃ P1, S P1 := ⟨.some hns, hS⟩
  unfold pointsListWithSlope; dsimp only; rw [dif_pos h1]
  set P1 := Classical.choose h1
  by_cases he1 : (WeierstrassCurve.Affine.Point.some hns : Point) = P1
  · split_ifs <;> simp [he1]
  · have h2 : ∃ P2, S P2 ∧ P2 ≠ P1 := ⟨.some hns, hS, he1⟩
    rw [dif_pos h2]
    set P2 := Classical.choose h2
    by_cases he2 : (WeierstrassCurve.Affine.Point.some hns : Point) = P2
    · simp [he2]
    · exfalso
      obtain ⟨x1, y1, hns1, hP1, hne1, hsl1⟩ := Classical.choose_spec h1
      obtain ⟨⟨x2, y2, hns2, hP2, hne2, hsl2⟩, h21⟩ := Classical.choose_spec h2
      change P1 = .some hns1 at hP1
      change P2 = .some hns2 at hP2
      have hCeq : cy ^ 2 = cx ^ 3 + 7 := by
        have h := (curve.toAffine.equation_iff cx cy).mp hnsC.1
        simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
      have hquad : ∀ {a d : ShorECDLP.Fp}, curve.toAffine.Nonsingular a d → a ≠ cx → d - cy = b * (a - cx) →
          a ^ 2 + (cx - b ^ 2) * a + (cx ^ 2 + b ^ 2 * cx - 2 * b * cy) = 0 := fun {a d} ha hna hs => by
        have hE : d ^ 2 = a ^ 3 + 7 := by
          have h := (curve.toAffine.equation_iff a d).mp ha.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
        have hd : d = cy + b * (a - cx) := by linear_combination hs
        have hf : (a - cx) * (a ^ 2 + (cx - b ^ 2) * a + (cx ^ 2 + b ^ 2 * cx - 2 * b * cy)) = 0 := by
          linear_combination -hE + hCeq + (d + cy + b * (a - cx)) * (hd)
        exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hna)
      have hne_x : ∀ {a1 d1 a2 d2 : ShorECDLP.Fp}
          {ha1 : curve.toAffine.Nonsingular a1 d1} {ha2 : curve.toAffine.Nonsingular a2 d2},
          d1 - cy = b * (a1 - cx) → d2 - cy = b * (a2 - cx) →
          (WeierstrassCurve.Affine.Point.some ha1 : Point) ≠ .some ha2 → a1 ≠ a2 :=
        fun {a1 d1 a2 d2 _ _} hs1 hs2 hne hab => by
          subst hab
          have hd : d1 = d2 := by linear_combination hs1 - hs2
          subst hd; exact hne rfl
      have h12 : x2 ≠ x1 := hne_x hsl2 hsl1 (by rw [← hP2, ← hP1]; exact h21)
      have h13 : x ≠ x1 := hne_x hsl hsl1 (by rw [← hP1]; exact he1)
      have h23 : x ≠ x2 := hne_x hsl hsl2 (by rw [← hP2]; exact he2)
      have hq1 := hquad hns1 hne1 hsl1
      have hq2 := hquad hns2 hne2 hsl2
      have hq3 := hquad hns hne hsl
      have hs2 : x2 + x1 + (cx - b ^ 2) = 0 := by
        have hf : (x2 - x1) * (x2 + x1 + (cx - b ^ 2)) = 0 := by linear_combination hq2 - hq1
        exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h12)
      have hs3 : x + x1 + (cx - b ^ 2) = 0 := by
        have hf : (x - x1) * (x + x1 + (cx - b ^ 2)) = 0 := by linear_combination hq3 - hq1
        exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h13)
      exact h23 (by linear_combination hs3 - hs2)

/-- Explicit list of all points `P` where `GoodPointEnv460 P C` can fail for a given `C ≠ 0`. -/
def badList460 (C : Point) : List Point :=
  match C with
  | .zero => 0 :: List.nil
  | .some (x := cx) (y := cy) _ =>
    (0 :: C :: -C :: -(C + C) :: List.nil) ++
    BadDenom460.toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp))) ++
    BadDenom460.toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C)) ++
    (BadRSubTop.toList.flatMap (fun (b : Nat) =>
      let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
      pointsListWithX bf ++
      pointsListWithY bf ++
      pointsListWithX (cx - bf) ++
      (pointsListWithX (bf - 2 * cx)).map (fun R => R - C) ++
      pointsListWithSlope cx cy bf ++
      (pointsListWithX (cx - bf)).map (fun R => R - C) ++
      (pointsListWithY (bf - cy)).map (fun R => R - C)) ++
     BadYBTop.toList.flatMap (fun (b : Nat) =>
      pointsListWithY (cy - (b : ShorECDLP.Fp)))) ++
    (BadRSubFold.toList.flatMap (fun (b : Nat) =>
      let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
      pointsListWithX (cx - bf) ++
      pointsListWithY (cy - bf) ++
      pointsListWithSlope cx cy bf ++
      (pointsListWithX (bf - 2 * cx)).map (fun R => R - C) ++
      (pointsListWithX (cx - bf)).map (fun R => R - C) ++
      (pointsListWithX bf).map (fun R => R - C) ++
      (pointsListWithY (-bf)).map (fun R => R - C) ++
      pointsListWithY (-bf)) ++
     BadYBFold.toList.flatMap (fun (b : Nat) =>
      (pointsListWithY ((b : ShorECDLP.Fp) - cy)).map (fun R => R - C)))

private theorem flatMap_length_le_mul {α β : Type*} (k : Nat) (xs : List α) (f : α → List β)
    (hf : ∀ a, (f a).length ≤ k) : (xs.flatMap f).length ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; have := hf a; omega

theorem badList460_length_le (C : Point) :
    (badList460 C).length ≤
      4 + 8 * badStackOdd460.card +
      16 * 2 ^ (256 - LowQPeripherals.rsubFK) +
      3 * 2 ^ (256 - BodyWindow.ybFK) +
      19 * YBlinding.cNat * 2 ^ (256 - LowQPeripherals.rsubFW) +
      3 * YBlinding.cNat * 2 ^ (256 - BodyWindow.ybFW) := by
  cases C with
  | zero => simp [badList460]; omega
  | @some cx cy hnsC =>
    let C' : Point := .some hnsC
    change ((0 :: C' :: -C' :: -(C' + C') :: List.nil) ++
      BadDenom460.toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp))) ++
      BadDenom460.toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C')) ++
      (BadRSubTop.toList.flatMap (fun (b : Nat) =>
        let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
        pointsListWithX bf ++ pointsListWithY bf ++ pointsListWithX (cx - bf) ++
        (pointsListWithX (bf - 2 * cx)).map (fun R => R - C') ++ pointsListWithSlope cx cy bf ++
        (pointsListWithX (cx - bf)).map (fun R => R - C') ++ (pointsListWithY (bf - cy)).map (fun R => R - C')) ++
       BadYBTop.toList.flatMap (fun (b : Nat) => pointsListWithY (cy - (b : ShorECDLP.Fp)))) ++
      (BadRSubFold.toList.flatMap (fun (b : Nat) =>
        let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
        pointsListWithX (cx - bf) ++ pointsListWithY (cy - bf) ++ pointsListWithSlope cx cy bf ++
        (pointsListWithX (bf - 2 * cx)).map (fun R => R - C') ++ (pointsListWithX (cx - bf)).map (fun R => R - C') ++
        (pointsListWithX bf).map (fun R => R - C') ++ (pointsListWithY (-bf)).map (fun R => R - C') ++
        pointsListWithY (-bf)) ++
       BadYBFold.toList.flatMap (fun (b : Nat) =>
        (pointsListWithY ((b : ShorECDLP.Fp) - cy)).map (fun R => R - C')))).length ≤ _
    simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 := flatMap_length_le_mul 2 BadDenom460.toList (fun b => pointsListWithX (cx - (b : ShorECDLP.Fp)))
      (fun b => pointsListWithX_length_le _)
    have h2 := flatMap_length_le_mul 2 BadDenom460.toList
      (fun b => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C'))
      (fun b => by rw [List.length_map]; exact pointsListWithX_length_le _)
    have h3 := flatMap_length_le_mul 16 BadRSubTop.toList (fun b =>
      let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
      pointsListWithX bf ++ pointsListWithY bf ++ pointsListWithX (cx - bf) ++
      (pointsListWithX (bf - 2 * cx)).map (fun R => R - C') ++ pointsListWithSlope cx cy bf ++
      (pointsListWithX (cx - bf)).map (fun R => R - C') ++ (pointsListWithY (bf - cy)).map (fun R => R - C'))
      (fun b => by
        simp only [List.length_append, List.length_map]
        have := pointsListWithX_length_le (b : ShorECDLP.Fp)
        have := pointsListWithY_length_le (b : ShorECDLP.Fp)
        have := pointsListWithX_length_le (cx - (b : ShorECDLP.Fp))
        have := pointsListWithX_length_le ((b : ShorECDLP.Fp) - 2 * cx)
        have := pointsListWithSlope_length_le cx cy (b : ShorECDLP.Fp)
        have := pointsListWithY_length_le ((b : ShorECDLP.Fp) - cy)
        omega)
    have h3b := flatMap_length_le_mul 3 BadYBTop.toList (fun b => pointsListWithY (cy - (b : ShorECDLP.Fp)))
      (fun b => pointsListWithY_length_le _)
    have h4 := flatMap_length_le_mul 19 BadRSubFold.toList (fun b =>
      let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
      pointsListWithX (cx - bf) ++ pointsListWithY (cy - bf) ++ pointsListWithSlope cx cy bf ++
      (pointsListWithX (bf - 2 * cx)).map (fun R => R - C') ++ (pointsListWithX (cx - bf)).map (fun R => R - C') ++
      (pointsListWithX bf).map (fun R => R - C') ++ (pointsListWithY (-bf)).map (fun R => R - C') ++
      pointsListWithY (-bf))
      (fun b => by
        simp only [List.length_append, List.length_map]
        have := pointsListWithX_length_le (cx - (b : ShorECDLP.Fp))
        have := pointsListWithY_length_le (cy - (b : ShorECDLP.Fp))
        have := pointsListWithSlope_length_le cx cy (b : ShorECDLP.Fp)
        have := pointsListWithX_length_le ((b : ShorECDLP.Fp) - 2 * cx)
        have := pointsListWithX_length_le (b : ShorECDLP.Fp)
        have := pointsListWithY_length_le (-(b : ShorECDLP.Fp))
        omega)
    have h4b := flatMap_length_le_mul 3 BadYBFold.toList (fun b =>
      (pointsListWithY ((b : ShorECDLP.Fp) - cy)).map (fun R => R - C'))
      (fun b => by rw [List.length_map]; exact pointsListWithY_length_le _)
    have hlenD : BadDenom460.toList.length = BadDenom460.card := Finset.length_toList _
    have hlenT : BadRSubTop.toList.length = BadRSubTop.card := Finset.length_toList _
    have hlenYT : BadYBTop.toList.length = BadYBTop.card := Finset.length_toList _
    have hlenF : BadRSubFold.toList.length = BadRSubFold.card := Finset.length_toList _
    have hlenYF : BadYBFold.toList.length = BadYBFold.card := Finset.length_toList _
    have hbd := badDenom460_card
    have hbt := badRSubTop_card
    have hbyt := badYBTop_card
    have hbf := badRSubFold_card
    have hbyf := badYBFold_card
    have h3' : 16 * BadRSubTop.card ≤ 16 * 2 ^ (256 - LowQPeripherals.rsubFK) := Nat.mul_le_mul_left 16 hbt
    have h3b' : 3 * BadYBTop.card ≤ 3 * 2 ^ (256 - BodyWindow.ybFK) := Nat.mul_le_mul_left 3 hbyt
    have h4' : 19 * BadRSubFold.card ≤ 19 * YBlinding.cNat * 2 ^ (256 - LowQPeripherals.rsubFW) := by
      have := Nat.mul_le_mul_left 19 hbf; rwa [← Nat.mul_assoc] at this
    have h4b' : 3 * BadYBFold.card ≤ 3 * YBlinding.cNat * 2 ^ (256 - BodyWindow.ybFW) := by
      have := Nat.mul_le_mul_left 3 hbyf; rwa [← Nat.mul_assoc] at this
    dsimp only at h3 h3b h4 h4b
    rw [hlenD] at h1 h2; rw [hlenT] at h3; rw [hlenYT] at h3b; rw [hlenF] at h4; rw [hlenYF] at h4b
    omega

theorem not_goodPointEnv460_mem_badList460 {P C : Point} (hC_ne : C ≠ 0)
    (hnb : ¬ GoodPointEnv460 P C) : P ∈ badList460 C := by
  haveI : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hp_eq : ShorECDLP.p = ECDSAAdd.p := rfl
  cases C with
  | zero => exact absurd rfl hC_ne
  | @some cx cy hnsC =>
    let C' : Point := .some hnsC
    change P ∈ badList460 C'
    by_cases h0 : P = 0; · subst h0; simp [badList460, C']
    by_cases h1 : P = C'; · subst h1; simp [badList460, C']
    by_cases h2 : P = -C'; · subst h2; simp [badList460, C']
    by_cases h3 : P = -(C' + C'); · subst h3; simp [badList460, C']
    cases hP : P with
    | zero => exact absurd hP h0
    | @some x y hnsP =>
      let P' : Point := .some hnsP
      have hx_ne : x ≠ cx := by
        intro hxe
        have heq1 : y ^ 2 = x ^ 3 + 7 := by
          have h := (curve.toAffine.equation_iff x y).mp hnsP.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
        have heq2 : cy ^ 2 = cx ^ 3 + 7 := by
          have h := (curve.toAffine.equation_iff cx cy).mp hnsC.1
          simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
        rw [hxe] at heq1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with hy1 | hy2
        · exact h1 (by rw [hP]; simp [C', WeierstrassCurve.Affine.Point.some.injEq, hxe, hy1])
        · exact h2 (by rw [hP, WeierstrassCurve.Affine.Point.neg_some]; simp [C', WeierstrassCurve.Affine.Point.some.injEq, WeierstrassCurve.Affine.negY, curve, hxe, hy2])
      have hnsS := curve.toAffine.nonsingular_add hnsP hnsC (fun hxy => hx_ne hxy.1)
      have hadd : P' + C' = .some hnsS := WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne
      have haddX : curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy) =
          Secp256k1.genericX x y cx cy := by
        rw [curve.toAffine.slope_of_X_ne hx_ne]
        unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
        simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
        have hne1 : x - cx ≠ 0 := sub_ne_zero.mpr hx_ne
        have hne2 : cx - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
        field_simp [hne1, hne2]; ring
      have haddY : curve.toAffine.addY x cx y (curve.toAffine.slope x cx y cy) =
          Secp256k1.genericY x y cx cy := by
        rw [curve.toAffine.slope_of_X_ne hx_ne]
        unfold Secp256k1.genericY Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
          curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
        have hne1 : x - cx ≠ 0 := sub_ne_zero.mpr hx_ne
        have hne2 : cx - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
        field_simp [hne1, hne2]; ring
      have hgx_ne : Secp256k1.genericX x y cx cy ≠ cx := by
        intro hgx
        have hgy_sq : (curve.toAffine.addY x cx y (curve.toAffine.slope x cx y cy)) ^ 2 = cy ^ 2 := by
          have h1' : (curve.toAffine.addY x cx y (curve.toAffine.slope x cx y cy)) ^ 2 =
              (curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy)) ^ 3 + 7 := by
            have h := (curve.toAffine.equation_iff _ _).mp hnsS.1
            simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
          have h2' : cy ^ 2 = cx ^ 3 + 7 := by
            have h := (curve.toAffine.equation_iff cx cy).mp hnsC.1
            simp only [curve, curveA, curveB, Nat.cast_zero, Nat.cast_ofNat, zero_mul, add_zero] at h; exact h
          rw [haddX, hgx] at h1'; exact h1'.trans h2'.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hgy_sq with hy1 | hy2
        · have hSC : P' + C' = 0 + C' := by
            rw [zero_add, hadd]; simp only [C', WeierstrassCurve.Affine.Point.some.injEq, haddX, hgx, hy1, and_self]
          exact h0 (by rw [hP]; exact add_right_cancel hSC)
        · have hSnegC : P' + C' = -C' := by
            rw [hadd, WeierstrassCurve.Affine.Point.neg_some]
            simp only [C', WeierstrassCurve.Affine.Point.some.injEq]
            refine ⟨haddX.trans hgx, ?_⟩
            have hny : curve.toAffine.negY cx cy = -cy := by
              simp [WeierstrassCurve.Affine.negY, curve, curveA]
            rw [hny]; exact hy2
          have hP_eq : P' = -(C' + C') := by
            have := congrArg (· - C') hSnegC; simpa [sub_eq_add_neg, add_assoc] using this
          exact h3 (by rw [hP]; exact hP_eq)
      have hnot_all : ¬ (Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - x).val) ∧
          Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - Secp256k1.genericX x y cx cy).val) ∧
          GoodRSubPoint x y cx cy) := by
        rintro ⟨hg1, hg2, hg3⟩
        apply hnb
        refine ⟨h0, hC_ne, h1, h2, h3, fun x' y' cx' cy' hP' hC' hPe hCe => ?_⟩
        rw [hP] at hPe; cases hPe; cases hCe; exact ⟨hg1, hg2, hg3⟩
      by_cases hf1 : Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - x).val)
      · by_cases hf2 : Env460Walk.GoodStack Env460Walk.env460 (oddLiftNat (cx - Secp256k1.genericX x y cx cy).val)
        · have hnr : ¬ GoodRSubPoint x y cx cy := fun hr => hnot_all ⟨hf1, hf2, hr⟩
          -- Algebraic identities for the 14 `GoodRSubPoint` coordinates!
          have hFp_eq : ∀ z : ShorECDLP.Fp, ((z.val : Nat) : ECDSAAdd.Fp) = z := fun z => ZMod.natCast_zmod_val z
          let X1 : ECDSAAdd.Fp := ((cx - x).val : ECDSAAdd.Fp)
          let Y1 : ECDSAAdd.Fp := ((cy - y).val : ECDSAAdd.Fp)
          let lam : ECDSAAdd.Fp := Y1 / X1
          let X2 : ECDSAAdd.Fp := ((cx - Secp256k1.genericX x y cx cy).val : ECDSAAdd.Fp)
          let xR : ECDSAAdd.Fp := ((Secp256k1.genericX x y cx cy).val : ECDSAAdd.Fp)
          let negYR : ECDSAAdd.Fp := ((-Secp256k1.genericY x y cx cy).val : ECDSAAdd.Fp)
          have hX1_id : ((X1.val : Nat) : ShorECDLP.Fp) = cx - x := by
            dsimp only [X1]; rw [ZMod.val_natCast_of_lt (hp_eq ▸ ZMod.val_lt _), ZMod.natCast_zmod_val]
          have hY1_id : ((Y1.val : Nat) : ShorECDLP.Fp) = cy - y := by
            dsimp only [Y1]; rw [ZMod.val_natCast_of_lt (hp_eq ▸ ZMod.val_lt _), ZMod.natCast_zmod_val]
          have hX1_ne : cx - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
          have hlam_id : ((lam.val : Nat) : ShorECDLP.Fp) = (cy - y) / (cx - x) := by
            have h1 : (X1 : ShorECDLP.Fp) = cx - x := ZMod.natCast_zmod_val (cx - x)
            have h2 : (Y1 : ShorECDLP.Fp) = cy - y := ZMod.natCast_zmod_val (cy - y)
            have h3 : (lam : ShorECDLP.Fp) = (Y1 : ShorECDLP.Fp) / (X1 : ShorECDLP.Fp) := rfl
            rw [ZMod.natCast_zmod_val, h3, h1, h2]
          have hlam_sl : y - cy = ((lam.val : Nat) : ShorECDLP.Fp) * (x - cx) := by
            rw [hlam_id]; field_simp [hX1_ne]; ring
          have hlam_g : ((lam.val : Nat) : ShorECDLP.Fp) = Secp256k1.genericSlope x y cx cy := by
            rw [hlam_id]; unfold Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
            have hne1 : x - cx ≠ 0 := sub_ne_zero.mpr hx_ne
            field_simp [hX1_ne, hne1]; ring
          have hsum_id : (((X1 + lam * lam).val : Nat) : ShorECDLP.Fp) = 2 * cx + Secp256k1.genericX x y cx cy := by
            have h1 : ((X1 + lam * lam : ECDSAAdd.Fp) : ShorECDLP.Fp) =
                ((X1.val : Nat) : ShorECDLP.Fp) + ((lam.val : Nat) : ShorECDLP.Fp) * ((lam.val : Nat) : ShorECDLP.Fp) := by
              change (X1 : ShorECDLP.Fp) + (lam : ShorECDLP.Fp) * (lam : ShorECDLP.Fp) = _
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [ZMod.natCast_zmod_val, h1, hX1_id, hlam_g]; unfold Secp256k1.genericX; ring
          have hX2_id : ((X2.val : Nat) : ShorECDLP.Fp) = cx - Secp256k1.genericX x y cx cy := by
            dsimp only [X2]; rw [ZMod.val_natCast_of_lt (hp_eq ▸ ZMod.val_lt _), ZMod.natCast_zmod_val]
          have hxR_id : ((xR.val : Nat) : ShorECDLP.Fp) = Secp256k1.genericX x y cx cy := by
            dsimp only [xR]; rw [ZMod.val_natCast_of_lt (hp_eq ▸ ZMod.val_lt _), ZMod.natCast_zmod_val]
          have hnegYR_id : ((negYR.val : Nat) : ShorECDLP.Fp) = -Secp256k1.genericY x y cx cy := by
            dsimp only [negYR]; rw [ZMod.val_natCast_of_lt (hp_eq ▸ ZMod.val_lt _), ZMod.natCast_zmod_val]
          have hlx2_id : (((lam * X2).val : Nat) : ShorECDLP.Fp) = cy + Secp256k1.genericY x y cx cy := by
            have h1 : ((lam * X2 : ECDSAAdd.Fp) : ShorECDLP.Fp) =
                ((lam.val : Nat) : ShorECDLP.Fp) * ((X2.val : Nat) : ShorECDLP.Fp) := by
              change (lam : ShorECDLP.Fp) * (X2 : ShorECDLP.Fp) = _
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [ZMod.natCast_zmod_val, h1, hlam_g, hX2_id]; unfold Secp256k1.genericY
            have hmul : Secp256k1.genericSlope x y cx cy * (cx - x) = cy - y := by
              rw [← hlam_g, hlam_id, div_mul_cancel₀ _ hX1_ne]
            linear_combination hmul
          have hR_x (v : ShorECDLP.Fp) (hv : v = Secp256k1.genericX x y cx cy) :
              P' ∈ (pointsListWithX v).map (fun R => R - C') :=
            List.mem_map.mpr ⟨P' + C', by rw [hv, ← haddX, hadd]; exact mem_pointsListWithX hnsS, add_sub_cancel_right P' C'⟩
          have hR_y (v : ShorECDLP.Fp) (hv : v = Secp256k1.genericY x y cx cy) :
              P' ∈ (pointsListWithY v).map (fun R => R - C') :=
            List.mem_map.mpr ⟨P' + C', by rw [hv, ← haddY, hadd]; exact mem_pointsListWithY hnsS, add_sub_cancel_right P' C'⟩
          have hTop_mem (z : ECDSAAdd.Fp) (hz : ¬ GoodRSubTop z) : z.val ∈ BadRSubTop.toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), hz⟩)
          have hYBTop_mem (z : ECDSAAdd.Fp) (hz : ¬ GoodYBTop z) : z.val ∈ BadYBTop.toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), hz⟩)
          have hFold_mem (z : ECDSAAdd.Fp) (hz : ¬ GoodRSubFold z) : z.val ∈ BadRSubFold.toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), hz⟩)
          have hYBFold_mem (z : ECDSAAdd.Fp) (hz : ¬ GoodYBFold z) : z.val ∈ BadYBFold.toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), hz⟩)
          have hin_top (h : P' ∈ BadRSubTop.toList.flatMap (fun (b : Nat) =>
              let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
              pointsListWithX bf ++ pointsListWithY bf ++ pointsListWithX (cx - bf) ++
              (pointsListWithX (bf - 2 * cx)).map (fun R => R - C') ++ pointsListWithSlope cx cy bf ++
              (pointsListWithX (cx - bf)).map (fun R => R - C') ++ (pointsListWithY (bf - cy)).map (fun R => R - C'))) :
              P' ∈ badList460 C' :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h))
          have hin_ybtop (h : P' ∈ BadYBTop.toList.flatMap (fun (b : Nat) => pointsListWithY (cy - (b : ShorECDLP.Fp)))) :
              P' ∈ badList460 C' :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h))
          have hin_fold (h : P' ∈ BadRSubFold.toList.flatMap (fun (b : Nat) =>
              let bf : ShorECDLP.Fp := (b : ShorECDLP.Fp)
              pointsListWithX (cx - bf) ++ pointsListWithY (cy - bf) ++ pointsListWithSlope cx cy bf ++
              (pointsListWithX (bf - 2 * cx)).map (fun R => R - C') ++ (pointsListWithX (cx - bf)).map (fun R => R - C') ++
              (pointsListWithX bf).map (fun R => R - C') ++ (pointsListWithY (-bf)).map (fun R => R - C') ++
              pointsListWithY (-bf))) :
              P' ∈ badList460 C' :=
            List.mem_append_right _ (List.mem_append_left _ h)
          have hin_ybfold (h : P' ∈ BadYBFold.toList.flatMap (fun (b : Nat) =>
              (pointsListWithY ((b : ShorECDLP.Fp) - cy)).map (fun R => R - C'))) :
              P' ∈ badList460 C' :=
            List.mem_append_right _ (List.mem_append_right _ h)
          -- Split on which of the 17 conjuncts of `GoodRSubPoint` failed!
          by_cases ht1 : GoodRSubTop (x.val : ECDSAAdd.Fp)
          · by_cases ht2 : GoodRSubTop (y.val : ECDSAAdd.Fp)
            · by_cases ht3 : GoodRSubTop X1
              · by_cases ht4 : GoodRSubTop (X1 + lam * lam)
                · by_cases ht5 : GoodRSubTop lam
                  · by_cases ht6 : GoodRSubTop X2
                    · by_cases ht7 : GoodRSubTop (lam * X2)
                      · by_cases ht8 : GoodYBTop Y1
                        · by_cases hf_1 : GoodRSubFold X1
                          · by_cases hf_2 : GoodRSubFold Y1
                            · by_cases hf_3 : GoodRSubFold lam
                              · by_cases hf_4 : GoodRSubFold (X1 + lam * lam)
                                · by_cases hf_5 : GoodRSubFold X2
                                  · by_cases hf_6 : GoodRSubFold xR
                                    · by_cases hf_7 : GoodRSubFold negYR
                                      · by_cases hf_7b : GoodRSubFold (-(y.val : ECDSAAdd.Fp))
                                        · have hf_8 : ¬ GoodYBFold (lam * X2) := fun h8 =>
                                            hnr ⟨⟨⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩, ⟨hf_1, hf_2, hf_3, hf_4, hf_5, hf_6, hf_7, hf_7b⟩⟩, ⟨ht8, h8⟩⟩
                                          refine hin_ybfold (List.mem_flatMap.mpr ⟨(lam * X2).val, hYBFold_mem _ hf_8, ?_⟩)
                                          exact hR_y _ (by rw [hlx2_id]; ring)
                                        · refine hin_fold (List.mem_flatMap.mpr ⟨(-(y.val : ECDSAAdd.Fp)).val, hFold_mem _ hf_7b, ?_⟩)
                                          simp only [List.mem_append]; right
                                          have hny_id : -(((-(y.val : ECDSAAdd.Fp)).val : Nat) : ShorECDLP.Fp) = y := by
                                            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_neg]
                                          rw [hny_id]; exact mem_pointsListWithY hnsP
                                      · refine hin_fold (List.mem_flatMap.mpr ⟨negYR.val, hFold_mem _ hf_7, ?_⟩)
                                        simp only [List.mem_append]; left; right
                                        exact hR_y _ (by rw [hnegYR_id, neg_neg])
                                    · refine hin_fold (List.mem_flatMap.mpr ⟨xR.val, hFold_mem _ hf_6, ?_⟩)
                                      simp only [List.mem_append]; left; left; right
                                      exact hR_x _ hxR_id
                                  · refine hin_fold (List.mem_flatMap.mpr ⟨X2.val, hFold_mem _ hf_5, ?_⟩)
                                    simp only [List.mem_append]; left; left; left; right
                                    exact hR_x _ (by rw [hX2_id]; ring)
                                · refine hin_fold (List.mem_flatMap.mpr ⟨(X1 + lam * lam).val, hFold_mem _ hf_4, ?_⟩)
                                  simp only [List.mem_append]; left; left; left; left; right
                                  exact hR_x _ (by rw [hsum_id]; ring)
                              · refine hin_fold (List.mem_flatMap.mpr ⟨lam.val, hFold_mem _ hf_3, ?_⟩)
                                simp only [List.mem_append]; left; left; left; left; left; right
                                exact mem_pointsListWithSlope hnsP hnsC hx_ne hlam_sl
                            · refine hin_fold (List.mem_flatMap.mpr ⟨Y1.val, hFold_mem _ hf_2, ?_⟩)
                              simp only [List.mem_append]; left; left; left; left; left; left; right
                              rw [hY1_id, show cy - (cy - y) = y by ring]; exact mem_pointsListWithY hnsP
                          · refine hin_fold (List.mem_flatMap.mpr ⟨X1.val, hFold_mem _ hf_1, ?_⟩)
                            simp only [List.mem_append]; left; left; left; left; left; left; left
                            rw [hX1_id, show cx - (cx - x) = x by ring]; exact mem_pointsListWithX hnsP
                        · refine hin_ybtop (List.mem_flatMap.mpr ⟨Y1.val, hYBTop_mem _ ht8, ?_⟩)
                          rw [hY1_id, show cy - (cy - y) = y by ring]; exact mem_pointsListWithY hnsP
                      · refine hin_top (List.mem_flatMap.mpr ⟨(lam * X2).val, hTop_mem _ ht7, ?_⟩)
                        simp only [List.mem_append]; right
                        exact hR_y _ (by rw [hlx2_id]; ring)
                    · refine hin_top (List.mem_flatMap.mpr ⟨X2.val, hTop_mem _ ht6, ?_⟩)
                      simp only [List.mem_append]; left; right
                      exact hR_x _ (by rw [hX2_id]; ring)
                  · refine hin_top (List.mem_flatMap.mpr ⟨lam.val, hTop_mem _ ht5, ?_⟩)
                    simp only [List.mem_append]; left; left; right
                    exact mem_pointsListWithSlope hnsP hnsC hx_ne hlam_sl
                · refine hin_top (List.mem_flatMap.mpr ⟨(X1 + lam * lam).val, hTop_mem _ ht4, ?_⟩)
                  simp only [List.mem_append]; left; left; left; right
                  exact hR_x _ (by rw [hsum_id]; ring)
              · refine hin_top (List.mem_flatMap.mpr ⟨X1.val, hTop_mem _ ht3, ?_⟩)
                simp only [List.mem_append]; left; left; left; left; right
                rw [hX1_id, show cx - (cx - x) = x by ring]; exact mem_pointsListWithX hnsP
            · refine hin_top (List.mem_flatMap.mpr ⟨(y.val : ECDSAAdd.Fp).val, hTop_mem _ ht2, ?_⟩)
              simp only [List.mem_append]; left; left; left; left; left; right
              rw [ZMod.val_natCast_of_lt (hp_eq ▸ ZMod.val_lt _), ZMod.natCast_zmod_val]; exact mem_pointsListWithY hnsP
          · refine hin_top (List.mem_flatMap.mpr ⟨(x.val : ECDSAAdd.Fp).val, hTop_mem _ ht1, ?_⟩)
            simp only [List.mem_append]; left; left; left; left; left; left
            rw [ZMod.val_natCast_of_lt (hp_eq ▸ ZMod.val_lt _), ZMod.natCast_zmod_val]; exact mem_pointsListWithX hnsP
        · set b : Nat := (cx - Secp256k1.genericX x y cx cy).val
          have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun hb0 => sub_ne_zero.mpr hgx_ne.symm ((ZMod.val_eq_zero _).mp hb0))
          have hb_lt : b < ECDSAAdd.p := hp_eq ▸ ZMod.val_lt _
          have hb_mem : b ∈ BadDenom460.toList :=
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb_pos, hb_lt⟩, hf2⟩)
          have hcx_sub : cx - (b : ShorECDLP.Fp) = Secp256k1.genericX x y cx cy := by
            dsimp only [b]; rw [ZMod.natCast_zmod_val]; ring
          have hP'_mem : P' + C' ∈ pointsListWithX (cx - (b : ShorECDLP.Fp)) := by
            rw [hcx_sub, ← haddX, hadd]; exact mem_pointsListWithX hnsS
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb_mem,
            List.mem_map.mpr ⟨P' + C', hP'_mem, add_sub_cancel_right P' C'⟩⟩)))
      · set b : Nat := (cx - x).val
        have hb_pos : 0 < b := Nat.pos_of_ne_zero (fun hb0 => sub_ne_zero.mpr hx_ne.symm ((ZMod.val_eq_zero _).mp hb0))
        have hb_lt : b < ECDSAAdd.p := hp_eq ▸ ZMod.val_lt _
        have hb_mem : b ∈ BadDenom460.toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb_pos, hb_lt⟩, hf1⟩)
        have hcx_sub : cx - (b : ShorECDLP.Fp) = x := by dsimp only [b]; rw [ZMod.natCast_zmod_val]; ring
        have hP'_mem : P' ∈ pointsListWithX (cx - (b : ShorECDLP.Fp)) := by
          rw [hcx_sub]; exact mem_pointsListWithX hnsP
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨b, hb_mem, hP'_mem⟩))))

/-- Points `P` whose first denominator `xC - xP` has not terminated by tick `T`. -/
def lateBadList1 (T : Nat) (C : Point) : List Point :=
  match C with
  | .zero => List.nil
  | .some (x := cx) _ =>
    (BadDenomT T).toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp)))

/-- Points `P` whose second denominator `xC - x(P+C)` has not terminated by tick `T`. -/
def lateBadList2 (T : Nat) (C : Point) : List Point :=
  match C with
  | .zero => List.nil
  | .some (x := cx) _ =>
    (BadDenomT T).toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C))

theorem lateBadList1_length_le (T : Nat) (C : Point) :
    (lateBadList1 T C).length ≤ 4 * (badStackOddT T).card := by
  cases C with
  | zero => simp [lateBadList1]
  | @some cx cy hnsC =>
    change ((BadDenomT T).toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp)))).length ≤ _
    have h1 := flatMap_length_le_mul 2 (BadDenomT T).toList (fun b => pointsListWithX (cx - (b : ShorECDLP.Fp)))
      (fun b => pointsListWithX_length_le _)
    have hlen : (BadDenomT T).toList.length = (BadDenomT T).card := Finset.length_toList _
    have hbd := badDenomT_card T
    omega

theorem lateBadList2_length_le (T : Nat) (C : Point) :
    (lateBadList2 T C).length ≤ 4 * (badStackOddT T).card := by
  cases C with
  | zero => simp [lateBadList2]
  | @some cx cy hnsC =>
    let C' : Point := .some hnsC
    change ((BadDenomT T).toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C'))).length ≤ _
    have h1 := flatMap_length_le_mul 2 (BadDenomT T).toList
      (fun b => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C'))
      (fun b => by rw [List.length_map]; exact pointsListWithX_length_le _)
    have hlen : (BadDenomT T).toList.length = (BadDenomT T).card := Finset.length_toList _
    have hbd := badDenomT_card T
    omega

theorem mem_lateBadList1 {T : Nat} {x y cx cy : ShorECDLP.Fp}
    (hnsP : curve.toAffine.Nonsingular x y) (hnsC : curve.toAffine.Nonsingular cx cy)
    (hne : x ≠ cx)
    (hu : (SkywalkNat.step^[T] (SkywalkNat.init (oddLiftNat (cx - x).val) ECDSAAdd.p)).u ≠ 0) :
    (WeierstrassCurve.Affine.Point.some hnsP : Point) ∈ lateBadList1 T (.some hnsC) := by
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hmem : (cx - x).val ∈ BadDenomT T := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h0 => hne.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))),
      ZMod.val_lt _⟩, hu⟩
  change _ ∈ (BadDenomT T).toList.flatMap (fun (b : Nat) => pointsListWithX (cx - (b : ShorECDLP.Fp)))
  refine List.mem_flatMap.mpr ⟨(cx - x).val, Finset.mem_toList.mpr hmem, ?_⟩
  rw [ZMod.natCast_zmod_val, sub_sub_cancel]
  exact mem_pointsListWithX hnsP

local instance : Fact (Nat.Prime ShorECDLP.p) := ⟨ShorECDLP.Secp256k1.p_prime⟩

theorem mem_lateBadList2 {T : Nat} {x y cx cy : ShorECDLP.Fp}
    (hnsP : curve.toAffine.Nonsingular x y) (hnsC : curve.toAffine.Nonsingular cx cy)
    (hne : x ≠ cx) (hneR : Secp256k1.genericX x y cx cy ≠ cx)
    (hu : (SkywalkNat.step^[T] (SkywalkNat.init (oddLiftNat (cx - Secp256k1.genericX x y cx cy).val) ECDSAAdd.p)).u ≠ 0) :
    (WeierstrassCurve.Affine.Point.some hnsP : Point) ∈ lateBadList2 T (.some hnsC) := by
  haveI : NeZero ShorECDLP.p := ⟨ShorECDLP.Secp256k1.p_prime.ne_zero⟩
  have hnsS := curve.toAffine.nonsingular_add hnsP hnsC (fun hxy => hne hxy.1)
  have hadd : (WeierstrassCurve.Affine.Point.some hnsP : Point) + .some hnsC = .some hnsS :=
    WeierstrassCurve.Affine.Point.add_of_X_ne hne
  have haddX : curve.toAffine.addX x cx (curve.toAffine.slope x cx y cy) = Secp256k1.genericX x y cx cy := by
    rw [curve.toAffine.slope_of_X_ne hne]
    unfold Secp256k1.genericX Secp256k1.genericSlope Secp256k1.genericNumerator Secp256k1.genericDenominator
    simp only [WeierstrassCurve.Affine.addX, curve, curveA, curveB, Nat.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
    have hne1 : x - cx ≠ 0 := sub_ne_zero.mpr hne
    have hne2 : cx - x ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hne1, hne2]; ring
  set rx := Secp256k1.genericX x y cx cy
  have hmem : (cx - rx).val ∈ BadDenomT T := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h0 => hneR.symm (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))),
      ZMod.val_lt _⟩, hu⟩
  let C' : Point := .some hnsC
  change _ ∈ (BadDenomT T).toList.flatMap (fun (b : Nat) => (pointsListWithX (cx - (b : ShorECDLP.Fp))).map (fun P' => P' - C'))
  refine List.mem_flatMap.mpr ⟨(cx - rx).val, Finset.mem_toList.mpr hmem, ?_⟩
  refine List.mem_map.mpr ⟨.some hnsS, ?_, by rw [← hadd, add_sub_cancel_right]⟩
  rw [ZMod.natCast_zmod_val, sub_sub_cancel, ← haddX]
  exact mem_pointsListWithX hnsS

end
end ShorECDLP.Entrant.BadStackOdd460

/-! ## Section 2. Coin-Randomized Minkowski `ℓ^2` `CoinApproxCat` Propagation -/

namespace ShorECDLP.Entrant.CoinApproxCat
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open Single Single.Distribution LocalFour Trim18 CatAxis ApproxCat YBlinding YBlindingQrom
open scoped BigOperators Classical
noncomputable section

attribute [local instance 10] Classical.propDecidable
local instance coinApproxBody : Single.WindowBody := PathShare.bodyCF
local instance coinApproxRes : Single.ProducerResources coinApproxBody :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; simp [resetWires])
    (by change (1 : Wire) ∈ resetWires; simp [resetWires])

private theorem bornMass_flatMap {α : Type} (xs : List α) (g : α → Instrument) (ψ : State) :
    Instrument.bornMass (xs.flatMap g) ψ = (xs.map (fun x => (g x).bornMass ψ)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Instrument.bornMass, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact congrArg _ ih

private theorem bornMass_map_seq (a : InstrumentBranch) (xs : Instrument) (ψ : State) :
    Instrument.bornMass (xs.map a.seq) ψ = xs.bornMass (a.kraus ψ) := by
  simp [Instrument.bornMass, InstrumentBranch.seq, List.map_map, Function.comp_def]

private theorem prepareOuterBank_run {n s e : Nat} (ws : List Wire) (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((prepareOuterBank ws p).instantiate read h).run =
      (p.instantiate read h).run.map (fun a => ({ history := List.nil, kraus := Quantum.run (ws.map Gate.H) } : InstrumentBranch).seq a) := by
  induction ws with
  | nil =>
    have h1 : ∀ b : InstrumentBranch,
        ({ history := List.nil, kraus := Quantum.run ([] : Circuit) } : InstrumentBranch).seq b = b := by
      intro ⟨bh, bk⟩; simp [InstrumentBranch.seq, Quantum.run]
    simp [prepareOuterBank, h1]
  | cons u us ih =>
    have hstep : ((prepareOuterBank (u :: us) p).instantiate read h).run =
        AdaptiveCircuit.run (AdaptiveCircuit.seq (.unitary [Gate.H u] .done) ((prepareOuterBank us p).instantiate read h)) := rfl
    rw [hstep, AdaptiveCircuit.run_seq, AdaptiveCircuit.run_unitary_done, ih]
    simp only [Instrument.seq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_map, Function.comp_def, List.map_cons]
    apply List.map_congr_left; intro ⟨ah, ak⟩ _
    simp only [InstrumentBranch.seq, List.nil_append, Quantum.run, LinearMap.id_comp, LinearMap.comp_assoc]

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

attribute [local irreducible] fourierOutcomes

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

theorem sqrt2_inv_pow_normSq (m : Nat) :
    Complex.normSq (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ m) = ((1 : ℝ) / (2 : ℝ) ^ m) := by
  rw [map_pow, Complex.normSq_ofReal]
  have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [h1, one_div, inv_pow, one_div]

private theorem fourierOutcomes_length_eq (m : Nat) : (fourierOutcomes m).length = 2 ^ m :=
  fourierOutcomes_length m

/-- A coin-randomized approximate catalyst window: runs `pre`, then `sampleUniformBits coinWire (coinLen + 1)`
    (`1` unconditional coin-wire reset bit `b0` + `coinLen` uniform coin bits `c`),
    then deterministic `detCore` whose coherence holds on `goodDet s ∧ goodCoin c s`. -/
structure CoinApproxWindow {n : Nat} (y : Wire) (read : ConstantBit n → Bool) where
  model : WindowModel read
  catPhys : Single.Window n
  pre : Circuit
  wpre : Nat → ℂ
  coinWire : Wire
  coinLen : Nat
  detLen : Nat
  count_eq : (coinLen + 1) + detLen = catPhys.count
  detCore : (start : Nat) → Straight n (start + (coinLen + 1)) (start + (coinLen + 1) + detLen)
  prog_eq : ∀ start, catPhys.program start =
    (ConditionalCatalyst.compile y (literalProgram pre)).append
      (castFinish (by omega : start + (coinLen + 1) + detLen = start + catPhys.count)
        ((sampleUniformBits coinWire (coinLen + 1) start).append (detCore start)))
  pre_noY : y ∉ circuitWires pre
  pre_wf : CircuitWellFormed pre
  pre_expand : ∀ s : BasisState, Clean model.physical.wires.reverse s →
    Quantum.run pre (Quantum.run (model.physical.wires.reverse.map Gate.H) (ket s)) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ model.physical.wires.length) •
        ((fourierOutcomes model.physical.wires.length).map (fun b =>
          wpre (boolWordToNat b) • ket (phaseWordState model.physical.wires.reverse b s))).sum
  coinWire_ne_y : coinWire ≠ y
  core_update : BasisState → BasisState
  core_ideal : State →ₗ[ℂ] State
  core_ideal_eq : core_ideal = Finsupp.lmapDomain ℂ ℂ core_update
  ideal_eq : model.ideal = core_ideal.comp (Quantum.run pre)
  wires_eq : catPhys.wires = model.physical.wires
  noY : y ∉ model.physical.wires
  goodDet : BasisState → Prop
  goodCoin : List Bool → BasisState → Prop
  coinBadFrac : BasisState → ℝ
  coinBadFrac_nn : ∀ s, 0 ≤ coinBadFrac s
  detCoherent : ∀ (start : Nat) (history : Fin start → Bool) (b0 : Bool) (c : List Bool), c ∈ fourierOutcomes coinLen →
    CatCoherent y
      ((detCore start).instantiate read (Single.historyAfter (start + (coinLen + 1)) history (b0 :: c)))
      core_ideal (fun s => goodDet s ∧ goodCoin c s)
  coinAvg : ∀ s, goodDet s →
    ((fourierOutcomes coinLen).map (fun c => if goodCoin c s then (0 : ℝ) else 1)).sum ≤
      (2 ^ coinLen : ℝ) * coinBadFrac s
  core_idealY : ∀ ψ, SupportedOn (fun s => s y = false) ψ →
    SupportedOn (fun s => s y = false) (core_ideal ψ)
  detCore_wf : ∀ start, (detCore start).WellFormed

def coinTaggedAxis {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (CoinApproxWindow y read) → (start : Nat) → (Fin start → Bool) → List (Fin start) →
      List (List Bool × InstrumentBranch)
  | [], _, history, prior => [(prior.map history, ⟨[], LinearMap.id⟩)]
  | w :: ws, start, history, prior =>
      (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
        (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (coinTaggedAxis ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)).map
            (fun b => (b.1, (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq b.2))))

def coinSelectedAxisDep {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (terminal : List Bool → List Bool → Instrument) : Instrument :=
  (coinTaggedAxis ws start history prior).flatMap (fun a => (terminal a.2.history a.1).map a.2.seq)

def coinPhysicalAxes {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool) : Instrument :=
  (((axisCat y (left.map CoinApproxWindow.catPhys) start List.nil).append
    (axisCat y (right.map CoinApproxWindow.catPhys) (start + Single.axisCount (left.map CoinApproxWindow.catPhys)) List.nil)).instantiate
    read history).run

def coinTaggedTwoAxes {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool) :
    List ((List Bool × List Bool) × InstrumentBranch) :=
  (coinTaggedAxis left start history List.nil).flatMap (fun l =>
    (coinTaggedAxis right (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
      (Single.historyAfter _ history l.2.history) List.nil).map
      (fun r => ((l.1, r.1), l.2.seq r.2)))

def coinSelectedTwoAxes {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (terminal : List Bool → List Bool → Instrument) : Instrument :=
  (coinTaggedTwoAxes left right start history).flatMap (fun a => (terminal a.1.1 a.1.2).map a.2.seq)

theorem axisCat_run_coinTagged {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) :
    ((axisCat y (ws.map CoinApproxWindow.catPhys) start prior).instantiate read history).run =
      (coinTaggedAxis ws start history prior).map Prod.snd := by
  induction ws generalizing start with
  | nil => simp [axisCat, coinTaggedAxis, Straight.instantiate, AdaptiveCircuit.run]
  | cons w ws ih =>
    simp only [List.map_cons, axisCat, castFinish_instantiate]
    rw [Single.append_run_history]
    simp only [coinTaggedAxis, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro a _
    rw [Single.append_run_history]
    simp only [castFinish_instantiate]
    rw [compile_fourierProgram_run, bankPrior_map]
    simp only [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    apply List.flatMap_congr; intro bits _
    rw [ih]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left; intro x _
    rcases a with ⟨ah, ak⟩; rcases x with ⟨xt, xh, xk⟩
    simp [InstrumentBranch.seq, List.append_assoc, LinearMap.comp_assoc]

theorem coinTaggedAxis_transcript {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ coinTaggedAxis ws start history prior) :
    ∃ bits, Transcript (ws.map (fun w => (w.catPhys.count, w.catPhys.wires.length)))
        tagged.2.history bits ∧ tagged.1 = bits.reverse ++ prior.map history := by
  induction ws generalizing start tagged with
  | nil =>
    simp only [coinTaggedAxis, List.mem_singleton] at ht; subst tagged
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

theorem coinTaggedAxis_readWord {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ coinTaggedAxis ws start history List.nil) (after : List Bool) :
    ShorECDLP.Challenge.readWord (List.ofFn history ++ tagged.2.history ++ after)
      (Single.axisPositions (ws.map CoinApproxWindow.catPhys) start) =
        some (fourierWordLSB tagged.1.reverse) := by
  obtain ⟨bits, htrans, htag⟩ := coinTaggedAxis_transcript ws start history List.nil tagged ht
  rw [htag]
  simpa only [List.map_nil, List.append_nil, List.reverse_reverse, List.length_ofFn,
    Single.axisPositions, List.map_map, Function.comp_def] using htrans.readWord (List.ofFn history) after

theorem coinTaggedAxis_history_length {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (tagged : List Bool × InstrumentBranch)
    (ht : tagged ∈ coinTaggedAxis ws start history prior) :
    tagged.2.history.length = Single.axisCount (ws.map CoinApproxWindow.catPhys) := by
  have hb : tagged.2 ∈ ((axisCat y (ws.map CoinApproxWindow.catPhys) start prior).instantiate read history).run := by
    rw [axisCat_run_coinTagged]; exact List.mem_map.mpr ⟨tagged, ht, rfl⟩
  have h := straight_history_length _ read history tagged.2 hb; omega

theorem coinTwoAxes_run_tagged {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool) :
    coinPhysicalAxes left right start history =
      (coinTaggedTwoAxes left right start history).map Prod.snd := by
  unfold coinPhysicalAxes
  rw [Single.append_run_history, axisCat_run_coinTagged]
  simp only [coinTaggedTwoAxes, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr; intro a _
  rw [axisCat_run_coinTagged]; simp only [List.map_map, Function.comp_def]

/-- Generalized two-axis filter equivalence starting at ANY prefix cursor `start` and `history`! -/
theorem coinSelectedTwoAxes_fixed_filter {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (J : Instrument) (accept : Nat → Nat → Bool) :
    coinSelectedTwoAxes left right start history (fun lhs rhs =>
      if accept (fourierWordLSB lhs.reverse) (fourierWordLSB rhs.reverse) then J else List.nil) =
      ((coinPhysicalAxes left right start history).seq J).filter (fun b =>
        pairAccept (Single.axisPositions (left.map CoinApproxWindow.catPhys) start)
          (Single.axisPositions (right.map CoinApproxWindow.catPhys)
            (start + Single.axisCount (left.map CoinApproxWindow.catPhys)))
          accept (List.ofFn history ++ b.history)) := by
  have hconst : coinSelectedTwoAxes left right start history (fun _ _ => J) =
      (coinPhysicalAxes left right start history).seq J := by
    rw [coinTwoAxes_run_tagged]
    simp only [coinSelectedTwoAxes, Instrument.seq, List.flatMap_map]
  rw [← hconst, coinSelectedTwoAxes, coinSelectedTwoAxes, List.filter_flatMap]
  apply List.flatMap_congr; intro a ha
  obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  have hp (b : InstrumentBranch) :
      pairAccept (Single.axisPositions (left.map CoinApproxWindow.catPhys) start)
        (Single.axisPositions (right.map CoinApproxWindow.catPhys)
          (start + Single.axisCount (left.map CoinApproxWindow.catPhys)))
        accept (List.ofFn history ++ ((l.2.seq r.2).seq b).history) =
          accept (fourierWordLSB l.1.reverse) (fourierWordLSB r.1.reverse) := by
    have hleft := coinTaggedAxis_readWord left start history l hl (r.2.history ++ b.history)
    have hright := coinTaggedAxis_readWord right _ _ r hr b.history
    have hlen := coinTaggedAxis_history_length left start history List.nil l hl
    rw [Single.historyAfter_list history l.2.history (by omega)] at hright
    simp only [InstrumentBranch.seq, List.append_assoc] at hleft hright ⊢
    simp only [pairAccept, hleft, hright, Option.bind_some, Option.map_some, Option.getD_some]
  rw [List.filter_map]; simp only [Function.comp_def, hp]; split <;> simp_all

theorem coinSelectedTwoAxes_expand {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (left right : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (terminal : List Bool → List Bool → Instrument) :
    coinSelectedTwoAxes left right start history terminal =
      coinSelectedAxisDep left start history List.nil (fun lHist lhs =>
        coinSelectedAxisDep right (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
          (Single.historyAfter _ history lHist) List.nil (fun _ rhs => terminal lhs rhs)) := by
  simp only [coinSelectedTwoAxes, coinTaggedTwoAxes, coinSelectedAxisDep, List.flatMap_assoc,
    List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr; intro l _
  apply List.flatMap_congr; intro r _
  apply List.map_congr_left; intro b _
  rcases l with ⟨lt, lh, lk⟩; rcases r with ⟨rt, rh, rk⟩; rcases b with ⟨bh, bk⟩
  simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]

theorem coinSelectedAxisDep_subUnital {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (start : Nat) (history : Fin start → Bool)
    (prior : List (Fin start)) (terminal : List Bool → List Bool → Instrument)
    (hterm : ∀ h tag, SubUnital (terminal h tag)) :
    SubUnital (coinSelectedAxisDep ws start history prior terminal) := by
  induction ws generalizing start history prior terminal with
  | nil =>
    intro φ
    simpa [coinSelectedAxisDep, coinTaggedAxis, Instrument.bornMass] using hterm [] (prior.map history) φ
  | cons w ws ih =>
    intro φ
    have hstep : ∀ a ∈ ((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run,
        ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum ≤
          normSq (a.kraus φ) := by
      intro a _
      have h1 : ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
          let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
          (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
            (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)).bornMass
              (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum ≤
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            normSq (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum :=
        list_sum_map_le _ _ _ (fun bits _ =>
          ih _ _ _ (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)
            (fun _ _ => hterm _ _) _)
      exact h1.trans_eq (normSq_list_sum_compileFourierBranch y .inverse w.catPhys.wires
        (w.wires_eq ▸ w.noY) (prior.map history) _)
    have hmass : (coinSelectedAxisDep (w :: ws) start history prior terminal).bornMass φ =
        ((((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).map (fun a =>
          ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
            let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
            let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
            (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
              (fun hRest tag => terminal (a.history ++ bits ++ hRest) tag)).bornMass
                (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (a.kraus φ)))).sum)).sum := by
      conv_lhs => unfold coinSelectedAxisDep coinTaggedAxis
      simp only [List.flatMap_assoc, List.flatMap_map]
      rw [bornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro a _
      rw [bornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro bits _
      rw [bornMass_flatMap]; conv_rhs => unfold coinSelectedAxisDep
      rw [bornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro b _
      rw [bornMass_map_seq, bornMass_map_seq]
      simp only [InstrumentBranch.seq, LinearMap.comp_apply]
    rw [hmass]
    have hle := list_sum_map_le _ _ _ hstep
    have hpre_wf : (ConditionalCatalyst.compile y (literalProgram (n := n) (s := start) w.pre)).WellFormed :=
      ConditionalCatalyst.compile_wellFormed y _
        (LocalFour.fresh_of_not_mem_straightWires y _ (fun hm => w.pre_noY (Schedule26Bridge.literalProgram_straightWires w.pre hm)))
        (literalProgram_wellFormed w.pre w.pre_wf)
    have hprog_wf : (w.catPhys.program start).WellFormed := by
      rw [w.prog_eq start]
      refine straight_append_wellFormed _ _ hpre_wf ?_
      rw [castFinish_wellFormed]
      exact straight_append_wellFormed _ _ (sampleUniformBits_wellFormed w.coinWire (w.coinLen + 1) start) (w.detCore_wf start)
    have hprep_wf : (prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).WellFormed := by
      clear hstep hmass hle hpre_wf
      induction w.catPhys.wires.reverse with
      | nil => exact hprog_wf
      | cons _ _ ihw => exact ⟨trivial, ihw⟩
    exact hle.trans_eq (AdaptiveCircuit.run_preservesBornMass _
      ((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate_wellFormed read history hprep_wf) φ)

/-! ### Global `ALL_GOOD` Deferred-Measurement Union Bound (`2 * sqrt(∑_j bad_j)` across all 27 windows!) -/

/-- Augmented state: physical `BasisState` paired with deferred future bank inputs `List (List Bool)`. -/
abbrev AugState := (BasisState × List (List Bool)) →₀ ℂ

def augKet (s : BasisState) (bs : List (List Bool)) : AugState :=
  Finsupp.single (s, bs) 1

def augNormSq (Φ : AugState) : ℝ :=
  ∑ x ∈ Φ.support, Complex.normSq (Φ x)

def augRestrict (P : BasisState × List (List Bool) → Prop) (Φ : AugState) : AugState :=
  Finsupp.filter P Φ

def augBornMass (I : List (AugState →ₗ[ℂ] State)) (Φ : AugState) : ℝ :=
  (I.map (fun K => normSq (K Φ))).sum

private theorem augNormSq_nonneg (Φ : AugState) : 0 ≤ augNormSq Φ :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

private theorem augBornMass_nonneg (I : List (AugState →ₗ[ℂ] State)) (Φ : AugState) :
    0 ≤ augBornMass I Φ :=
  List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact ApproximatePhase34.mass_nonneg _)

private theorem augNormSq_neg (Φ : AugState) : augNormSq (-Φ) = augNormSq Φ := by
  unfold augNormSq; rw [Finsupp.support_neg]
  apply Finset.sum_congr rfl; intro x _; simp

private theorem augNormSq_smul (c : ℂ) (Φ : AugState) : augNormSq (c • Φ) = Complex.normSq c * augNormSq Φ := by
  classical
  unfold augNormSq
  by_cases hc : c = 0
  · subst hc; simp
  · have hsup : (c • Φ).support = Φ.support := by
      ext x; simp [Finsupp.mem_support_iff, hc]
    rw [hsup, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    simp [map_mul]

private theorem augNormSq_on (Φ : AugState) (T : Finset (BasisState × List (List Bool)))
    (hT : Φ.support ⊆ T) : augNormSq Φ = ∑ x ∈ T, Complex.normSq (Φ x) := by
  unfold augNormSq
  apply Finset.sum_subset hT
  intro x _ hx; rw [Finsupp.notMem_support_iff.mp hx, map_zero]

private theorem augRestrict_add_compl (P : BasisState × List (List Bool) → Prop) (Φ : AugState) :
    augRestrict P Φ + augRestrict (fun x => ¬ P x) Φ = Φ := by
  ext x; unfold augRestrict
  by_cases h : P x <;> simp [Finsupp.filter_apply, h]

private theorem augRestrict_smul (P : BasisState × List (List Bool) → Prop) (c : ℂ) (Φ : AugState) :
    augRestrict P (c • Φ) = c • augRestrict P Φ := by
  ext x; unfold augRestrict
  by_cases h : P x <;> simp [Finsupp.filter_apply, h]

private theorem augRestrict_mem (P : BasisState × List (List Bool) → Prop) (Φ : AugState)
    (x : BasisState × List (List Bool)) (hx : x ∈ (augRestrict P Φ).support) :
    P x ∧ x ∈ Φ.support := by
  have hne := Finsupp.mem_support_iff.mp hx
  unfold augRestrict at hne
  by_cases h : P x
  · rw [Finsupp.filter_apply_pos P Φ h] at hne
    exact ⟨h, Finsupp.mem_support_iff.mpr hne⟩
  · rw [Finsupp.filter_apply_neg P Φ h] at hne; exact absurd rfl hne

private theorem augNormSq_restrict_eq (P : BasisState × List (List Bool) → Prop) (Φ : AugState) :
    augNormSq (augRestrict P Φ) = ∑ x ∈ Φ.support, if P x then Complex.normSq (Φ x) else 0 := by
  have hsub : (augRestrict P Φ).support ⊆ Φ.support := fun x hx => (augRestrict_mem P Φ x hx).2
  rw [augNormSq_on _ Φ.support hsub]
  apply Finset.sum_congr rfl; intro x _
  unfold augRestrict; by_cases h : P x <;> simp [Finsupp.filter_apply, h]

private theorem augBornMass_flatMap {α : Type} (xs : List α)
    (g : α → List (AugState →ₗ[ℂ] State)) (Φ : AugState) :
    augBornMass (xs.flatMap g) Φ = (xs.map (fun x => augBornMass (g x) Φ)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [augBornMass, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    exact congrArg _ ih

private theorem augBornMass_map_comp (I : List (AugState →ₗ[ℂ] State))
    (M : AugState →ₗ[ℂ] AugState) (Φ : AugState) :
    augBornMass (I.map (fun K => K.comp M)) Φ = augBornMass I (M Φ) := by
  simp [augBornMass, List.map_map, Function.comp_def]

private theorem augBornMass_smul (I : List (AugState →ₗ[ℂ] State)) (c : ℂ) (Φ : AugState) :
    augBornMass I (c • Φ) = Complex.normSq c * augBornMass I Φ := by
  induction I with
  | nil => simp [augBornMass]
  | cons K Ks ih =>
    change normSq (K (c • Φ)) + augBornMass Ks (c • Φ) =
      Complex.normSq c * (normSq (K Φ) + augBornMass Ks Φ)
    rw [map_smul, normSq_smul, ih]; ring

private theorem augInstrument_sqrt_add (I : List (AugState →ₗ[ℂ] State)) (Φ Ψ : AugState) :
    Real.sqrt (augBornMass I (Φ + Ψ)) ≤ Real.sqrt (augBornMass I Φ) + Real.sqrt (augBornMass I Ψ) := by
  have hper : ∀ K ∈ I, normSq (K (Φ + Ψ)) ≤ (Real.sqrt (normSq (K Φ)) + Real.sqrt (normSq (K Ψ))) ^ 2 := by
    intro K _
    rw [map_add]
    have h1 := instrument_sqrt_add [⟨[], LinearMap.id⟩] (K Φ) (K Ψ)
    simp only [Instrument.bornMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      LinearMap.id_coe, id_eq, add_zero] at h1
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (ApproximatePhase34.mass_nonneg _)] at hsq
  have hle : augBornMass I (Φ + Ψ) ≤
      (I.map (fun K => (Real.sqrt (normSq (K Φ)) + Real.sqrt (normSq (K Ψ))) ^ 2)).sum :=
    list_sum_map_le I _ _ hper
  have hm := list_sqrt_sum_sq_add I
    (fun K => Real.sqrt (normSq (K Φ))) (fun K => Real.sqrt (normSq (K Ψ)))
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
  have hsqL : (I.map (fun K => (Real.sqrt (normSq (K Φ))) ^ 2)).sum = augBornMass I Φ := by
    unfold augBornMass; apply congrArg List.sum; apply List.map_congr_left; intro K _
    exact Real.sq_sqrt (ApproximatePhase34.mass_nonneg _)
  have hsqR : (I.map (fun K => (Real.sqrt (normSq (K Ψ))) ^ 2)).sum = augBornMass I Ψ := by
    unfold augBornMass; apply congrArg List.sum; apply List.map_congr_left; intro K _
    exact Real.sq_sqrt (ApproximatePhase34.mass_nonneg _)
  rw [hsqL, hsqR] at hm
  exact (Real.sqrt_le_sqrt hle).trans hm

/-- Slice an `AugState` at a fixed future-bank list `bs`, returning a `State`. -/
def sliceOf (bs : List (List Bool)) : AugState →ₗ[ℂ] State where
  toFun Φ := (Finsupp.filter (fun x : BasisState × List (List Bool) => x.2 = bs) Φ).mapDomain Prod.fst
  map_add' Φ Ψ := by
    ext s; simp only [Finsupp.filter_add, Finsupp.mapDomain_add, Finsupp.add_apply]
  map_smul' c Φ := by
    ext s; simp only [Finsupp.filter_smul, Finsupp.mapDomain_smul, Finsupp.smul_apply, RingHom.id_apply]

private theorem sliceOf_apply (bs : List (List Bool)) (Φ : AugState) (s : BasisState) :
    sliceOf bs Φ s = Φ (s, bs) := by
  classical
  change ((Finsupp.filter (fun x : BasisState × List (List Bool) => x.2 = bs) Φ).mapDomain Prod.fst) s = Φ (s, bs)
  have hsub : (↑(Finsupp.filter (fun x : BasisState × List (List Bool) => x.2 = bs) Φ).support : Set _) ⊆
      {x : BasisState × List (List Bool) | x.2 = bs} := by
    intro x hx
    change x.2 = bs
    have hne := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hx)
    by_contra h; rw [Finsupp.filter_apply_neg (fun y : BasisState × List (List Bool) => y.2 = bs) Φ h] at hne; exact hne rfl
  have hinj : Set.InjOn Prod.fst {x : BasisState × List (List Bool) | x.2 = bs} :=
    fun x hx y hy hxy => Prod.ext hxy (hx.trans hy.symm)
  have hmem : (s, bs) ∈ {x : BasisState × List (List Bool) | x.2 = bs} := rfl
  exact (Finsupp.mapDomain_apply' {x : BasisState × List (List Bool) | x.2 = bs}
      (Finsupp.filter (fun x : BasisState × List (List Bool) => x.2 = bs) Φ) hsub hinj hmem).trans
    (by simp [Finsupp.filter_apply])

private theorem sliceOf_augKet (bs bs' : List (List Bool)) (s : BasisState) :
    sliceOf bs (augKet s bs') = if bs' = bs then ket s else 0 := by
  ext u; rw [sliceOf_apply]; unfold augKet ket
  by_cases hb : bs' = bs
  · subst hb; by_cases hu : u = s <;> simp [hu, Ne.symm, Finsupp.single_apply]
  · have hne : (s, bs') ≠ (u, bs) := fun h => hb (congrArg Prod.snd h)
    simp [hb, Finsupp.single_eq_of_ne hne]

private theorem augNormSq_eq_sum_sliceOf (Φ : AugState) (B : Finset (List (List Bool)))
    (hB : ∀ x ∈ Φ.support, x.2 ∈ B) :
    augNormSq Φ = ∑ bs ∈ B, normSq (sliceOf bs Φ) := by
  classical
  have hslice_norm (bs : List (List Bool)) :
      normSq (sliceOf bs Φ) = ∑ x ∈ Φ.support.filter (fun x => x.2 = bs), Complex.normSq (Φ x) := by
    have hsub : (sliceOf bs Φ).support ⊆ (Φ.support.filter (fun x => x.2 = bs)).image Prod.fst := by
      intro s hs
      have hne : Φ (s, bs) ≠ 0 := by rwa [← sliceOf_apply bs Φ s, ← Finsupp.mem_support_iff]
      exact Finset.mem_image.mpr ⟨(s, bs), Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩, rfl⟩
    rw [ApproximatePhase34.mass_on _ _ hsub]
    rw [Finset.sum_image (by
      intro x hx y hy hxy
      exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))]
    apply Finset.sum_congr rfl; intro x hx
    rw [sliceOf_apply, ← (Finset.mem_filter.mp hx).2]
  simp_rw [hslice_norm]
  unfold augNormSq
  rw [← Finset.sum_fiberwise_of_maps_to hB]

def extractNil : AugState →ₗ[ℂ] State := sliceOf List.nil

def ofState : State →ₗ[ℂ] AugState :=
  Finsupp.lmapDomain ℂ ℂ (fun s : BasisState => (s, (List.nil : List (List Bool))))

private theorem ofState_ket (s : BasisState) : ofState (ket s) = augKet s List.nil := by
  simp [ofState, ket, augKet, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem extractNil_ofState (φ : State) : extractNil (ofState φ) = φ := by
  ext s; rw [extractNil, sliceOf_apply]
  change (Finsupp.mapDomain (fun u : BasisState => (u, ([] : List (List Bool)))) φ) (s, []) = φ s
  exact Finsupp.mapDomain_apply (fun a b h => congrArg Prod.fst h) φ s

private theorem extractNil_normSq (Φ : AugState) (h : ∀ x ∈ Φ.support, x.2 = []) :
    normSq (extractNil Φ) = augNormSq Φ := by
  rw [augNormSq_eq_sum_sliceOf Φ {[]} (fun x hx => Finset.mem_singleton.mpr (h x hx)), Finset.sum_singleton]
  rfl

/-- Lift any linear map `T : State →ₗ[ℂ] State` to `AugState`. -/
def liftState (T : State →ₗ[ℂ] State) : AugState →ₗ[ℂ] AugState :=
  Finsupp.linearCombination ℂ (fun x : BasisState × List (List Bool) =>
    (T (ket x.1)).mapDomain (fun u => (u, x.2)))

private theorem liftState_augKet (T : State →ₗ[ℂ] State) (s : BasisState) (bs : List (List Bool)) :
    liftState T (augKet s bs) = (T (ket s)).mapDomain (fun u => (u, bs)) := by
  unfold liftState augKet; simp [Finsupp.linearCombination_single]

private theorem liftState_ofState (T : State →ₗ[ℂ] State) (ψ : State) :
    liftState T (ofState ψ) = ofState (T ψ) := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single s c =>
    have hs : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [hs, map_smul, map_smul, map_smul, map_smul, ofState_ket, liftState_augKet]; rfl

private theorem sliceOf_liftState (T : State →ₗ[ℂ] State) (bs : List (List Bool)) (Φ : AugState) :
    sliceOf bs (liftState T Φ) = T (sliceOf bs Φ) := by
  induction Φ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single x c =>
    have hx : Finsupp.single x c = c • augKet x.1 x.2 := by ext u; simp [augKet]
    rw [hx, map_smul, map_smul, map_smul, map_smul, liftState_augKet, sliceOf_augKet]
    congr 1; ext u; rw [sliceOf_apply]
    by_cases hb : x.2 = bs
    · subst hb; simp only [↓reduceIte]
      exact Finsupp.mapDomain_apply (fun a b h => congrArg Prod.fst h) (T (ket x.1)) u
    · simp only [hb, ↓reduceIte, map_zero, Finsupp.zero_apply]
      rw [Finsupp.mapDomain_notin_range]
      intro ⟨v, hv⟩; exact hb (congrArg Prod.snd hv)

private theorem liftState_comp (T₂ T₁ : State →ₗ[ℂ] State) :
    liftState (T₂.comp T₁) = (liftState T₂).comp (liftState T₁) := by
  apply LinearMap.ext; intro Φ; ext ⟨u, bs⟩
  rw [← sliceOf_apply bs _ u, ← sliceOf_apply bs _ u]
  simp [sliceOf_liftState]

private theorem liftState_subUnital (Ts : List (State →ₗ[ℂ] State))
    (hsub : ∀ φ : State, (Ts.map (fun T => normSq (T φ))).sum ≤ normSq φ) (Φ : AugState) :
    (Ts.map (fun T => augNormSq (liftState T Φ))).sum ≤ augNormSq Φ := by
  classical
  let B := Φ.support.image Prod.snd
  have hB : ∀ x ∈ Φ.support, x.2 ∈ B := fun x hx => Finset.mem_image_of_mem Prod.snd hx
  have hTB : ∀ T : State →ₗ[ℂ] State, ∀ x ∈ (liftState T Φ).support, x.2 ∈ B := by
    intro T x hx
    have hne : sliceOf x.2 (liftState T Φ) x.1 ≠ 0 := by
      rw [sliceOf_apply]; exact Finsupp.mem_support_iff.mp hx
    rw [sliceOf_liftState] at hne
    have hsnz : sliceOf x.2 Φ ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hsnz
    have hux : Φ (u, x.2) ≠ 0 := by rwa [← sliceOf_apply x.2 Φ u, ← Finsupp.mem_support_iff]
    exact hB (u, x.2) (Finsupp.mem_support_iff.mpr hux)
  have hswap : ∀ (ls : List (State →ₗ[ℂ] State)),
      (ls.map (fun T => ∑ bs ∈ B, normSq (T (sliceOf bs Φ)))).sum =
      ∑ bs ∈ B, (ls.map (fun T => normSq (T (sliceOf bs Φ)))).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons _ _ ih => simp [ih, Finset.sum_add_distrib]
  have heq : (Ts.map (fun T => augNormSq (liftState T Φ))).sum =
      ∑ bs ∈ B, (Ts.map (fun T => normSq (T (sliceOf bs Φ)))).sum := by
    rw [← hswap]; apply congrArg List.sum; apply List.map_congr_left; intro T _
    rw [augNormSq_eq_sum_sliceOf _ B (hTB T)]
    apply Finset.sum_congr rfl; intro bs _; rw [sliceOf_liftState]
  rw [heq, augNormSq_eq_sum_sliceOf Φ B hB]
  exact Finset.sum_le_sum (fun bs _ => hsub (sliceOf bs Φ))

private theorem liftState_normSq_of_iso (T : State →ₗ[ℂ] State)
    (hiso : ∀ φ : State, normSq (T φ) = normSq φ) (Φ : AugState) :
    augNormSq (liftState T Φ) = augNormSq Φ := by
  classical
  let B := Φ.support.image Prod.snd
  have hB : ∀ x ∈ Φ.support, x.2 ∈ B := fun x hx => Finset.mem_image_of_mem Prod.snd hx
  have hTB : ∀ x ∈ (liftState T Φ).support, x.2 ∈ B := by
    intro x hx
    have hne : sliceOf x.2 (liftState T Φ) x.1 ≠ 0 := by rw [sliceOf_apply]; exact Finsupp.mem_support_iff.mp hx
    rw [sliceOf_liftState] at hne
    have hsnz : sliceOf x.2 Φ ≠ 0 := fun h0 => hne (by simp [h0])
    obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hsnz
    exact hB (u, x.2) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply x.2 Φ u, ← Finsupp.mem_support_iff]))
  rw [augNormSq_eq_sum_sliceOf _ B hTB, augNormSq_eq_sum_sliceOf Φ B hB]
  apply Finset.sum_congr rfl; intro bs _; rw [sliceOf_liftState, hiso]

private theorem liftState_preserves (P Q : BasisState → Prop) (T : State →ₗ[ℂ] State)
    (hT : ∀ φ, SupportedOn P φ → SupportedOn Q (T φ))
    (Φ : AugState) (hΦ : ∀ x ∈ Φ.support, P x.1) :
    ∀ x ∈ (liftState T Φ).support, Q x.1 := by
  intro x hx
  have hne : sliceOf x.2 (liftState T Φ) x.1 ≠ 0 := by
    rw [sliceOf_apply]; exact Finsupp.mem_support_iff.mp hx
  rw [sliceOf_liftState] at hne
  exact hT (sliceOf x.2 Φ) (fun u hu => hΦ (u, x.2) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply]))) x.1 hne

private theorem liftState_preserves_tail (R : List (List Bool) → Prop) (T : State →ₗ[ℂ] State)
    (Φ : AugState) (hΦ : ∀ x ∈ Φ.support, R x.2) :
    ∀ x ∈ (liftState T Φ).support, R x.2 := by
  intro x hx
  have hne : sliceOf x.2 (liftState T Φ) x.1 ≠ 0 := by
    rw [sliceOf_apply]; exact Finsupp.mem_support_iff.mp hx
  rw [sliceOf_liftState] at hne
  have hsnz : sliceOf x.2 Φ ≠ 0 := fun h0 => hne (by simp [h0])
  obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hsnz
  have hux : Φ (u, x.2) ≠ 0 := by rwa [← sliceOf_apply x.2 Φ u, ← Finsupp.mem_support_iff]
  exact hΦ (u, x.2) (Finsupp.mem_support_iff.mpr hux)

/-- Pop the head bank-input `b` from the deferred list and load it onto physical wires `ws`. -/
def loadBankFun (ws : List Wire) (x : BasisState × List (List Bool)) : BasisState × List (List Bool) :=
  match x.2 with
  | b :: rest => (phaseWordState ws b x.1, rest)
  | [] => (x.1, [])

def loadBank (ws : List Wire) : AugState →ₗ[ℂ] AugState :=
  Finsupp.lmapDomain ℂ ℂ (loadBankFun ws)

private theorem loadBank_augKet (ws : List Wire) (s : BasisState) (b : List Bool) (rest : List (List Bool)) :
    loadBank ws (augKet s (b :: rest)) = augKet (phaseWordState ws b s) rest := by
  simp [loadBank, loadBankFun, augKet, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem loadBank_injOn (ws : List Wire) (hnd : ws.Nodup) :
    Set.InjOn (loadBankFun ws) {x | Clean ws x.1 ∧ ∃ b rest, x.2 = b :: rest ∧ b.length = ws.length} := by
  rintro ⟨s₁, bs₁⟩ ⟨hc₁, b₁, r₁, rfl, hl₁⟩ ⟨s₂, bs₂⟩ ⟨hc₂, b₂, r₂, rfl, hl₂⟩ heq
  simp only [loadBankFun, Prod.mk.injEq] at heq
  obtain ⟨hs, hr⟩ := heq; subst hr
  have hb : b₁ = b₂ := by
    have h1 := phaseWordState_word ws hnd b₁ hl₁ s₁
    have h2 := phaseWordState_word ws hnd b₂ hl₂ s₂
    rw [← h1, ← h2, hs]
  subst hb
  have hseq : s₁ = s₂ := by
    funext q
    by_cases hq : q ∈ ws
    · dsimp only at hc₁ hc₂; rw [hc₁ q hq, hc₂ q hq]
    · rw [← phaseWordState_frame ws b₁ s₁ q hq, ← phaseWordState_frame ws b₁ s₂ q hq, hs]
  subst hseq; rfl

private theorem loadBank_normSq (ws : List Wire) (hnd : ws.Nodup) (Φ : AugState)
    (hΦ : ∀ x ∈ Φ.support, Clean ws x.1 ∧ ∃ b rest, x.2 = b :: rest ∧ b.length = ws.length) :
    augNormSq (loadBank ws Φ) = augNormSq Φ := by
  classical
  have hinj := (loadBank_injOn ws hnd).mono (fun x hx => hΦ x (Finset.mem_coe.mp hx))
  have hsub : (loadBank ws Φ).support ⊆ Φ.support.image (loadBankFun ws) :=
    Finsupp.mapDomain_support
  rw [augNormSq_on _ _ hsub, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  unfold augNormSq
  apply Finset.sum_congr rfl; intro x hx
  change Complex.normSq (Finsupp.mapDomain (loadBankFun ws) Φ (loadBankFun ws x)) = _
  rw [Finsupp.mapDomain_apply' (↑Φ.support) Φ Set.Subset.rfl hinj (Finset.mem_coe.mpr hx)]

private theorem loadBank_support (ws : List Wire) (Φ : AugState)
    (y : BasisState × List (List Bool)) (hy : y ∈ (loadBank ws Φ).support) :
    ∃ x ∈ Φ.support, loadBankFun ws x = y := by
  have hsub : (loadBank ws Φ).support ⊆ Φ.support.image (loadBankFun ws) := Finsupp.mapDomain_support
  exact Finset.mem_image.mp (hsub hy)

private theorem phaseWordState_upd_comm (ws : List Wire) (b : List Bool) (s : BasisState)
    (y : Wire) (hy : y ∉ ws) (bit : Bool) :
    phaseWordState ws b (s[y ↦ bit]) = (phaseWordState ws b s)[y ↦ bit] := by
  induction ws generalizing b s with
  | nil => cases b <;> rfl
  | cons w ws ih =>
    cases b with
    | nil => rfl
    | cons v bs =>
      have hyw : y ≠ w := fun e => hy (e ▸ List.mem_cons_self)
      have hyws : y ∉ ws := fun hm => hy (List.mem_cons_of_mem _ hm)
      simp only [phaseWordState]
      rw [← ih bs (s[w ↦ v]) hyws]
      congr 1; funext q
      by_cases hqw : q = w
      · subst hqw; simp [upd, hyw.symm]
      · by_cases hqy : q = y
        · subst hqy; simp [upd, hyw]
        · simp [upd, hqw, hqy]

private theorem prep_phaseWordState_comm (y : Wire) (ws : List Wire) (hy : y ∉ ws) (b : List Bool) (s : BasisState) :
    Prep y (ket (phaseWordState ws b s)) = Finsupp.mapDomain (phaseWordState ws b) (Prep y (ket s)) := by
  have hms (v : BasisState) : Finsupp.mapDomain (phaseWordState ws b) (ket v) = ket (phaseWordState ws b v) := by
    simp [ket, Finsupp.mapDomain_single]
  have h1 : ∀ (φ : State), applyGate (.H y) (Finsupp.mapDomain (phaseWordState ws b) φ) =
      Finsupp.mapDomain (phaseWordState ws b) (applyGate (.H y) φ) := by
    intro φ; induction φ using Finsupp.induction_linear with
    | zero => simp
    | add a c iha ihc => simp [Finsupp.mapDomain_add, iha, ihc]
    | single u α =>
      have hu : Finsupp.single u α = α • ket u := by ext v; simp [ket]
      rw [hu, Finsupp.mapDomain_smul, map_smul, map_smul, Finsupp.mapDomain_smul]; congr 1
      rw [hms, applyGate_H_ket, applyGate_H_ket, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
        hms, hms, phaseWordState_frame ws b u y hy, phaseWordState_upd_comm ws b u y hy, phaseWordState_upd_comm ws b u y hy]
  have h2 : ∀ (φ : State), applyGate (.P .forward 2 y) (Finsupp.mapDomain (phaseWordState ws b) φ) =
      Finsupp.mapDomain (phaseWordState ws b) (applyGate (.P .forward 2 y) φ) := by
    intro φ; induction φ using Finsupp.induction_linear with
    | zero => simp
    | add a c iha ihc => simp [Finsupp.mapDomain_add, iha, ihc]
    | single u α =>
      have hu : Finsupp.single u α = α • ket u := by ext v; simp [ket]
      rw [hu, Finsupp.mapDomain_smul, map_smul, map_smul, Finsupp.mapDomain_smul]; congr 1
      rw [hms, applyGate_P_ket, applyGate_P_ket, Finsupp.mapDomain_smul, hms, phaseWordState_frame ws b u y hy]
  unfold LocalFour.Prep Catalyst.prepare
  simp only [Quantum.run_cons, Quantum.run_nil]
  rw [← hms s, h1, h2]

private theorem loadBank_liftPrep_comm (y : Wire) (ws : List Wire) (hy : y ∉ ws) (Φ : AugState) :
    loadBank ws (liftState (Prep y) Φ) = liftState (Prep y) (loadBank ws Φ) := by
  induction Φ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single x c =>
    have hx : Finsupp.single x c = c • augKet x.1 x.2 := by ext u; simp [augKet]
    rw [hx, map_smul, map_smul, map_smul, map_smul]; congr 1
    cases hbs : x.2 with
    | nil =>
      rw [liftState_augKet]
      change Finsupp.mapDomain (loadBankFun ws) ((Prep y (ket x.1)).mapDomain (fun u => (u, List.nil))) =
        liftState (Prep y) (Finsupp.mapDomain (loadBankFun ws) (augKet x.1 List.nil))
      rw [← Finsupp.mapDomain_comp, augKet, Finsupp.mapDomain_single]
      change Finsupp.mapDomain (fun u => (u, List.nil)) (Prep y (ket x.1)) = liftState (Prep y) (augKet x.1 List.nil)
      rw [liftState_augKet]
    | cons b rest =>
      rw [liftState_augKet, loadBank_augKet, liftState_augKet, prep_phaseWordState_comm y ws hy b x.1]
      change Finsupp.mapDomain (loadBankFun ws) ((Prep y (ket x.1)).mapDomain (fun u => (u, b :: rest))) =
        Finsupp.mapDomain (fun u => (u, rest)) (Finsupp.mapDomain (phaseWordState ws b) (Prep y (ket x.1)))
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl

/-- Embed one window's bank distribution `wpre` at the head of the deferred-bank list. -/
def embedWin (ws : List Wire) (wpre : Nat → ℂ) : AugState →ₗ[ℂ] AugState :=
  Finsupp.linearCombination ℂ (fun x : BasisState × List (List Bool) =>
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ws.length) •
      ((fourierOutcomes ws.length).map (fun b =>
        wpre (boolWordToNat b) • augKet x.1 (b :: x.2))).sum)

def embedAxis {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (CoinApproxWindow y read) → AugState →ₗ[ℂ] AugState
  | [] => LinearMap.id
  | w :: ws => (embedWin w.model.physical.wires.reverse w.wpre).comp (embedAxis ws)

private theorem embedWin_augKet (ws : List Wire) (wpre : Nat → ℂ) (s : BasisState) (bs : List (List Bool)) :
    embedWin ws wpre (augKet s bs) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ws.length) •
        ((fourierOutcomes ws.length).map (fun b => wpre (boolWordToNat b) • augKet s (b :: bs))).sum := by
  unfold embedWin augKet; simp [Finsupp.linearCombination_single]

private theorem embedAxis_append {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (l r : List (CoinApproxWindow y read)) :
    embedAxis (l ++ r) = (embedAxis l).comp (embedAxis r) := by
  induction l with
  | nil => simp [embedAxis]
  | cons w ws ih => simp [embedAxis, ih, LinearMap.comp_assoc]

private theorem embedWin_liftState_comm (ws : List Wire) (wpre : Nat → ℂ) (T : State →ₗ[ℂ] State) :
    (embedWin ws wpre).comp (liftState T) = (liftState T).comp (embedWin ws wpre) := by
  apply LinearMap.ext; intro Φ
  induction Φ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | single x c =>
    have hx : Finsupp.single x c = c • augKet x.1 x.2 := by ext u; simp [augKet]
    rw [hx, map_smul, map_smul]; congr 1
    simp only [LinearMap.comp_apply, liftState_augKet, embedWin_augKet, map_smul]
    have hmap_lin (φ : State) (bs : List (List Bool)) :
        embedWin ws wpre (φ.mapDomain (fun u => (u, bs))) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ ws.length) •
            ((fourierOutcomes ws.length).map (fun b =>
              wpre (boolWordToNat b) • (φ.mapDomain (fun u => (u, b :: bs))))).sum := by
      induction φ using Finsupp.induction_linear with
      | zero =>
        simp only [Finsupp.mapDomain_zero, map_zero, smul_zero]
        have hz : ((fourierOutcomes ws.length).map (fun _ => (0 : AugState))).sum = 0 := by
          clear hx; induction fourierOutcomes ws.length with | nil => rfl | cons _ _ ih => simp [ih]
        rw [hz, smul_zero]
      | add a b iha ihb =>
        simp only [Finsupp.mapDomain_add, map_add, iha, ihb, ← smul_add]
        congr 1
        have hadd : ∀ (l : List (List Bool)) (f g : List Bool → AugState),
            (l.map (fun b => f b + g b)).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with | nil => simp | cons _ _ ih => simp [ih]; abel
        rw [← hadd]; apply congrArg List.sum; apply List.map_congr_left; intro _ _; rw [smul_add]
      | single u α =>
        have hu : Finsupp.single u α = α • ket u := by ext v; simp [ket]
        rw [hu, Finsupp.mapDomain_smul]
        have hkm : ∀ l, (ket u).mapDomain (fun v => (v, l)) = augKet u l := fun l => by
          simp [ket, augKet, Finsupp.mapDomain_single]
        rw [hkm, map_smul, embedWin_augKet, smul_comm]
        congr 1
        have hsm : ∀ (l : List (List Bool)) (f : List Bool → AugState),
            α • (l.map f).sum = (l.map (fun b => α • f b)).sum := by
          intro l f; induction l with | nil => simp | cons _ _ ih => simp [smul_add, ih]
        rw [hsm]; apply congrArg List.sum; apply List.map_congr_left; intro b _
        rw [Finsupp.mapDomain_smul, hkm, smul_comm]
    rw [hmap_lin (T (ket x.1)) x.2]
    congr 1
    have hmap_sum : ∀ (l : List (List Bool)) (f : List Bool → AugState),
        liftState T (l.map f).sum = (l.map (fun b => liftState T (f b))).sum := by
      intro l f; induction l with | nil => simp | cons _ _ ih => simp [map_add, ih]
    rw [hmap_sum]; apply congrArg List.sum; apply List.map_congr_left; intro b _
    rw [map_smul, liftState_augKet]

private theorem embedAxis_liftState_comm {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (T : State →ₗ[ℂ] State) :
    (embedAxis ws).comp (liftState T) = (liftState T).comp (embedAxis ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [embedAxis, LinearMap.comp_assoc, ih]
    rw [← LinearMap.comp_assoc, embedWin_liftState_comm, LinearMap.comp_assoc]

private theorem embedAxis_support {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (P : BasisState → Prop) (restLens : List Nat) (Φ : AugState)
    (hΦ : ∀ x ∈ Φ.support, P x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 restLens) :
    ∀ x ∈ (embedAxis ws Φ).support,
      P x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun w => w.model.physical.wires.length) ++ restLens) := by
  induction ws with
  | nil => exact hΦ
  | cons w ws ih =>
    have h1 := ih
    have hwin : ∀ Ψ : AugState,
        (∀ x ∈ Ψ.support, P x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun v => v.model.physical.wires.length) ++ restLens)) →
        ∀ x ∈ (embedWin w.model.physical.wires.reverse w.wpre Ψ).support,
          P x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 (w.model.physical.wires.length :: (ws.map (fun v => v.model.physical.wires.length) ++ restLens)) := by
      intro Ψ hΨ; induction Ψ using Finsupp.induction with
      | zero => simp
      | single_add z c g hzg hc ihg =>
        have hz_m : z ∈ (Finsupp.single z c + g).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.notMem_support_iff.mp hzg, add_zero]; exact hc
        have hg_p : ∀ v ∈ g.support, P v.1 ∧ List.Forall₂ (fun b k => b.length = k) v.2 (ws.map (fun v => v.model.physical.wires.length) ++ restLens) := fun v hv => by
          have hne : v ≠ z := fun e => hzg (e ▸ hv)
          apply hΨ v; rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
          exact Finsupp.mem_support_iff.mp hv
        have hsingle : Finsupp.single z c = c • augKet z.1 z.2 := by ext u'; simp [augKet]
        intro x hx; rw [map_add] at hx
        rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
        · rw [hsingle, map_smul, embedWin_augKet] at hx1
          have hx1' := Finsupp.support_smul (Finsupp.support_smul hx1)
          have hlist : ∀ (l : List (List Bool)), (∀ b ∈ l, b.length = w.model.physical.wires.length) →
              x ∈ ((l.map (fun b => w.wpre (boolWordToNat b) • augKet z.1 (b :: z.2))).sum).support →
              ∃ b, b.length = w.model.physical.wires.length ∧ x = (z.1, b :: z.2) := by
            intro l; induction l with
            | nil => intro _ hm; simp at hm
            | cons b bs ihl =>
              intro hl hxm; simp only [List.map_cons, List.sum_cons] at hxm
              rcases Finset.mem_union.mp (Finsupp.support_add hxm) with hm1 | hm2
              · have hm1' := Finsupp.support_smul hm1
                exact ⟨b, hl b List.mem_cons_self, Finset.mem_singleton.mp (Finsupp.support_single_subset hm1')⟩
              · exact ihl (fun u hu => hl u (List.mem_cons_of_mem _ hu)) hm2
          obtain ⟨b, hbl, rfl⟩ := hlist _ (fun b hb => by
            have := (fourierOutcomes_mem _ b).mp hb; simpa using this) hx1'
          exact ⟨(hΨ z hz_m).1, .cons hbl (hΨ z hz_m).2⟩
        · exact ihg hg_p x hx2
    exact hwin _ h1

private theorem loadBank_embedWin {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (w : CoinApproxWindow y read) (Φ : AugState)
    (hΦ : ∀ x ∈ Φ.support, Clean w.model.physical.wires.reverse x.1) :
    loadBank w.model.physical.wires.reverse (embedWin w.model.physical.wires.reverse w.wpre Φ) =
      liftState ((Quantum.run w.pre).comp (Quantum.run (w.model.physical.wires.reverse.map Gate.H))) Φ := by
  induction Φ using Finsupp.induction with
  | zero => simp
  | single_add x c g hxg hc ih =>
    have hx_mem : x ∈ (Finsupp.single x c + g).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hxg, add_zero]; exact hc
    have hg_cl : ∀ z ∈ g.support, Clean w.model.physical.wires.reverse z.1 := by
      intro z hz
      have hne : z ≠ x := fun e => hxg (e ▸ hz)
      apply hΦ z
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
      exact Finsupp.mem_support_iff.mp hz
    have hsingle : Finsupp.single x c = c • augKet x.1 x.2 := by ext u; simp [augKet]
    rw [map_add, map_add, map_add, ih hg_cl, hsingle, map_smul, map_smul, map_smul]
    congr 2
    rw [embedWin_augKet, map_smul, liftState_augKet]
    simp only [LinearMap.comp_apply, w.pre_expand x.1 (hΦ x hx_mem), List.length_reverse,
      Finsupp.mapDomain_smul]
    congr 1
    have hsum_load : ∀ (l : List (List Bool)) (f : List Bool → AugState),
        loadBank w.model.physical.wires.reverse (l.map f).sum =
          (l.map (fun b => loadBank w.model.physical.wires.reverse (f b))).sum := by
      intro l f; induction l with | nil => simp | cons _ _ ihl => simp [map_add, ihl]
    have hsum_md : ∀ (l : List (List Bool)) (f : List Bool → State),
        Finsupp.mapDomain (fun u => (u, x.2)) (l.map f).sum =
          (l.map (fun b => Finsupp.mapDomain (fun u => (u, x.2)) (f b))).sum := by
      intro l f; induction l with | nil => simp | cons _ _ ihl => simp [Finsupp.mapDomain_add, ihl]
    rw [hsum_load, hsum_md]; apply congrArg List.sum; apply List.map_congr_left; intro b _
    rw [map_smul, Finsupp.mapDomain_smul, loadBank_augKet]
    simp [ket, augKet, Finsupp.mapDomain_single]

/-- Unitary catalyst bridge `U_{compile pre} ∘ U_{pre}†`. -/
def preBridge {n : Nat} {read : ConstantBit n → Bool} (y : Wire) (w : CoinApproxWindow y read) : State →ₗ[ℂ] State :=
  (Quantum.run (compileCircuit y w.pre)).comp (Quantum.run (Circuit.adjoint w.pre))

private theorem compileCircuit_wf (y : Wire) (cs : Circuit) (hy : y ∉ circuitWires cs) (hwf : CircuitWellFormed cs) :
    CircuitWellFormed (compileCircuit y cs) := by
  induction cs with
  | nil => simp [compileCircuit, CircuitWellFormed]
  | cons g gs ih =>
    have h1 : y ∉ gateWires g ∧ y ∉ circuitWires gs := by
      simpa [circuitWires, List.mem_append, not_or] using hy
    have h2 : g.WellFormed ∧ CircuitWellFormed gs := (circuitWellFormed_cons g gs).mp hwf
    rw [compileCircuit]
    intro g' hg'
    rcases List.mem_append.mp hg' with h' | h'
    · exact ConditionalCatalyst.replacement_wellFormed y g h1.1 h2.1 g' h'
    · exact ih h1.2 h2.2 g' h'

private theorem compileCircuit_wires (y : Wire) (cs : Circuit) :
    circuitWires (compileCircuit y cs) ⊆ y :: circuitWires cs := by
  induction cs with
  | nil => intro u hu; simp [compileCircuit, circuitWires] at hu
  | cons g gs ih =>
    intro u hu
    rw [compileCircuit, circuitWires, List.flatMap_append, List.mem_append] at hu
    rcases hu with h1 | h2
    · have hr := ConditionalCatalyst.replacement_wires y g h1
      rcases List.mem_cons.mp hr with rfl | hgm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (by simp [circuitWires, hgm])
    · rcases List.mem_cons.mp (ih h2) with rfl | hgm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (by
          simp only [circuitWires, List.flatMap_cons, List.mem_append]; right; exact hgm)

private theorem circuitWires_adjoint_eq (cs : Circuit) (w : Wire) :
    w ∈ circuitWires (Circuit.adjoint cs) ↔ w ∈ circuitWires cs := by
  have hgate : ∀ g : Gate, gateWires g.adjoint = gateWires g := fun g => by cases g <;> rfl
  induction cs with
  | nil => simp [Circuit.adjoint, circuitWires]
  | cons g gs ih =>
    rw [circuit_adjoint_cons]
    simp only [circuitWires, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, hgate]
    change w ∈ circuitWires (Circuit.adjoint gs) ∨ w ∈ gateWires g ↔ w ∈ gateWires g ∨ w ∈ circuitWires gs
    exact (or_congr_left ih).trans or_comm

private theorem preBridge_normSq {n : Nat} {read : ConstantBit n → Bool}
    (y : Wire) (w : CoinApproxWindow y read) (φ : State) :
    normSq (preBridge y w φ) = normSq φ := by
  unfold preBridge; simp only [LinearMap.comp_apply]
  rw [Quantum.normSq_run _ (compileCircuit_wf y w.pre w.pre_noY w.pre_wf),
    Quantum.normSq_run _ ((circuitWellFormed_adjoint w.pre).2 w.pre_wf)]

private theorem preBridge_cancel {n : Nat} {read : ConstantBit n → Bool}
    (y : Wire) (w : CoinApproxWindow y read) (φ : State) :
    preBridge y w (Quantum.run w.pre φ) = Quantum.run (compileCircuit y w.pre) φ := by
  unfold preBridge; simp only [LinearMap.comp_apply, run_adjoint_run w.pre w.pre_wf]

private theorem preBridge_prep {n : Nat} {read : ConstantBit n → Bool}
    (y : Wire) (w : CoinApproxWindow y read) (φ : State) (hφ : SupportedOn (fun s => s y = false) φ) :
    preBridge y w (Prep y φ) = Prep y φ := by
  have hnoY_adj : y ∉ circuitWires (Circuit.adjoint w.pre) := fun hm =>
    w.pre_noY ((circuitWires_adjoint_eq w.pre y).mp hm)
  unfold preBridge; simp only [LinearMap.comp_apply]
  rw [prep_circuit y (Circuit.adjoint w.pre) hnoY_adj φ,
    compileCircuit_prep y w.pre w.pre_noY _ (LocalFour.circuit_frame y _ hnoY_adj φ hφ),
    run_run_adjoint w.pre w.pre_wf]

private theorem preBridge_frame {n : Nat} {read : ConstantBit n → Bool}
    (y : Wire) (w : CoinApproxWindow y read) (q : Wire)
    (hqy : q ≠ y) (hqp : q ∉ circuitWires w.pre) (φ : State) (hφ : SupportedOn (fun s => s q = false) φ) :
    SupportedOn (fun s => s q = false) (preBridge y w φ) := by
  have hnq1 : q ∉ circuitWires (Circuit.adjoint w.pre) := fun hm =>
    hqp ((circuitWires_adjoint_eq w.pre q).mp hm)
  have hnq2 : q ∉ circuitWires (compileCircuit y w.pre) := fun hm => by
    rcases List.mem_cons.mp (compileCircuit_wires y w.pre hm) with rfl | h
    · exact hqy rfl
    · exact hqp h
  exact LocalFour.circuit_frame q _ hnq2 _ (LocalFour.circuit_frame q _ hnq1 φ hφ)

/-- Frame lemma for any `Straight` program: a wire not in `straightWires p` stays `false` on EVERY branch! -/
theorem straight_run_frame {n s e : Nat} (p : Straight n s e) (q : Wire)
    (hq : q ∉ ChallengeMigration.straightWires p) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (b : InstrumentBranch) (hb : b ∈ (p.instantiate read h).run) (φ : State)
    (hφ : SupportedOn (fun t => t q = false) φ) :
    SupportedOn (fun t => t q = false) (b.kraus φ) := by
  induction p generalizing b φ with
  | done =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_singleton] at hb; subst hb; exact hφ
  | gate g p ih =>
    have hq1 : q ∉ templateGateWires g := fun hm => hq (by simp [ChallengeMigration.straightWires, hm])
    have hq2 : q ∉ ChallengeMigration.straightWires p := fun hm => hq (by simp [ChallengeMigration.straightWires, hm])
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_map] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    have hcw : q ∉ circuitWires (g.instantiate read) := by
      cases g with
      | literal g => simpa [TemplateGate.instantiate, circuitWires, templateGateWires] using hq1
      | whenBit r v g =>
        by_cases hr : read r = v
        · simp only [TemplateGate.instantiate, hr, ↓reduceIte, circuitWires, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          simpa [templateGateWires] using hq1
        · simp [TemplateGate.instantiate, hr, circuitWires]
    exact ih hq2 h b' hb' _ (LocalFour.circuit_frame q _ hcw φ hφ)
  | recordGate i v g p ih =>
    have hq1 : q ∉ gateWires g := fun hm => hq (by simp [ChallengeMigration.straightWires, hm])
    have hq2 : q ∉ ChallengeMigration.straightWires p := fun hm => hq (by simp [ChallengeMigration.straightWires, hm])
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_map] at hb
    obtain ⟨b', hb', rfl⟩ := hb
    have hcw : q ∉ circuitWires (if h i = v then [g] else []) := by
      split_ifs
      · simpa [circuitWires] using hq1
      · simp [circuitWires]
    exact ih hq2 h b' hb' _ (LocalFour.circuit_frame q _ hcw φ hφ)
  | measure w p ih =>
    have hqw : q ≠ w := fun he => hq (by simp [ChallengeMigration.straightWires, he])
    have hq2 : q ∉ ChallengeMigration.straightWires p := fun hm => hq (by simp [ChallengeMigration.straightWires, hm])
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩
    · exact ih hq2 (Fin.lastCases false h) b' hb' _ (ConditionalCatalyst.reset_frame q w hqw false φ hφ)
    · exact ih hq2 (Fin.lastCases true h) b' hb' _ (ConditionalCatalyst.reset_frame q w hqw true φ hφ)

/-- `compileFourierBranch` unconditionally resets all wires of `ws` to `false` and preserves all other wires! -/
private theorem compileFourierBranch_bankClean (y : Wire) (dir : PhaseDir)
    (bankAll : List Wire) (hy : y ∉ bankAll) (ws : List Wire) (hnd : ws.Nodup)
    (prior bits : List Bool) (φ : State)
    (hφ : SupportedOn (fun s => ∀ q ∈ bankAll, q ∉ ws → s q = false) φ) :
    SupportedOn (Clean bankAll) (compileFourierBranch y dir ws prior bits φ) := by
  induction ws generalizing prior bits φ with
  | nil =>
    cases bits with
    | nil => intro s hs q hq; exact hφ s hs q hq (by simp)
    | cons _ _ => intro s hs; simp [compileFourierBranch] at hs
  | cons w ws ih =>
    obtain ⟨hw_nws, hnd_ws⟩ := List.nodup_cons.mp hnd
    cases bits with
    | nil => intro s hs; simp [compileFourierBranch] at hs
    | cons b bs =>
      simp only [compileFourierBranch, LinearMap.comp_apply]
      apply ih hnd_ws (b :: prior) bs
      intro s hs q hq hqnws
      by_cases hqw : q = w
      · subst hqw; exact xResetKraus_clean q b _ s hs
      · have hqn : q ∉ w :: ws := fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hqw rfl
          · exact hqnws hm
        have hrot_nw : q ∉ circuitWires (compileCircuit y (fourierHistoryRotations dir w prior 2)) := fun hm => by
          rcases List.mem_cons.mp (compileCircuit_wires y _ hm) with rfl | h2
          · exact hy hq
          · exact hqw (List.mem_singleton.mp (fourierHistoryRotations_wires dir w prior 2 h2))
        have h1 : SupportedOn (fun t => t q = false)
            (Quantum.run (compileCircuit y (fourierHistoryRotations dir w prior 2)) φ) :=
          LocalFour.circuit_frame q _ hrot_nw φ (fun t ht => hφ t ht q hq hqn)
        exact ConditionalCatalyst.reset_frame q w hqw b _ h1 s hs

/-- Unconditional branch list of `sampleUniformBits w (m + 1)`. -/
theorem sampleUniformBits_succ_run {n : Nat} (w : Wire) (m start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    List.Forall₂
      (fun b p =>
        b.history = p.1 :: p.2 ∧
        ∀ φ : State, b.kraus φ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) • xResetKraus w p.1 φ)
      ((sampleUniformBits (n := n) w (m + 1) start).instantiate read h).run
      (([false, true] : List Bool).flatMap (fun b0 => (fourierOutcomes m).map (fun c => (b0, c)))) := by
  have hcast_run : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n (start + 1) e1) (h' : Fin (start + 1) → Bool),
      ((castFinish heq p).instantiate read h').run = (p.instantiate read h').run := by
    rintro _ _ rfl _ _; rfl
  have hstep (b0 : Bool) :
      List.Forall₂
        (fun (b : InstrumentBranch) (p : Bool × List Bool) =>
          b.history = p.1 :: p.2 ∧
          ∀ φ : State, b.kraus φ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) • xResetKraus w p.1 φ)
        (((sampleUniformBits (n := n) w m (start + 1)).instantiate read (Fin.lastCases b0 h)).run.map
          (fun b => ({ history := b0 :: b.history, kraus := b.kraus.comp (xResetKraus w b0) } : InstrumentBranch)))
        ((fourierOutcomes m).map (fun c => (b0, c))) := by
    have hr := sampleUniformBits_run (n := n) w m (start + 1) read (Fin.lastCases b0 h)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hr.imp (fun b c ⟨hh, hk⟩ => ⟨by simp [hh], fun φ => by
      simp only [LinearMap.comp_apply]
      exact hk (xResetKraus w b0 φ) (xResetKraus_clean w b0 φ)⟩)
  have hrun_unfold : ((sampleUniformBits (n := n) w (m + 1) start).instantiate read h).run =
      (((castFinish (show start + 1 + m = start + (m + 1) by omega) (sampleUniformBits (n := n) w m (start + 1))).instantiate read (Fin.lastCases false h)).run.map
          (fun b : InstrumentBranch => ({ history := false :: b.history, kraus := b.kraus.comp (xResetKraus w false) } : InstrumentBranch))) ++
       (((castFinish (show start + 1 + m = start + (m + 1) by omega) (sampleUniformBits (n := n) w m (start + 1))).instantiate read (Fin.lastCases true h)).run.map
          (fun b : InstrumentBranch => ({ history := true :: b.history, kraus := b.kraus.comp (xResetKraus w true) } : InstrumentBranch))) := rfl
  rw [hrun_unfold, hcast_run, hcast_run]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have happ : ∀ {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
    intro _ _ _ _ _ _ _ h1 h2
    induction h1 with
    | nil => exact h2
    | cons a _ ih => exact .cons a ih
  exact happ (hstep false) (hstep true)

/-- Deferred physical axis execution for fixed coin choices `cs`. -/
def defAxis {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    (ws : List (CoinApproxWindow y read)) → (cs : List (List Bool)) →
    (start : Nat) → (history : Fin start → Bool) → (prior : List (Fin start)) →
    (terminal : List Bool → List Bool → List (AugState →ₗ[ℂ] State)) →
    List (AugState →ₗ[ℂ] State)
  | [], _, _, history, prior, terminal => terminal [] (prior.map history)
  | w :: ws, c :: cs, start, history, prior, terminal =>
      ([false, true] : List Bool).flatMap fun b0 =>
        let h_c := Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c)
        (((w.detCore start).instantiate read h_c).run).flatMap fun dBr =>
          let h₁ := Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)
          (fourierOutcomes w.catPhys.wires.length).flatMap fun bits =>
            let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
            let stepMap : AugState →ₗ[ℂ] AugState :=
              (liftState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits)).comp
                ((liftState dBr.kraus).comp
                  ((liftState (xResetKraus w.coinWire b0)).comp
                    ((liftState (preBridge y w)).comp (loadBank w.catPhys.wires.reverse))))
            (defAxis ws cs _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
              (fun hRest tag => terminal ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag)).map
                (fun K => K.comp stepMap)
  | _ :: _, [], _, _, _, _ => []

/-- Deferred ideal axis execution (independent of coins). -/
def defIdealAxis {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    (ws : List (CoinApproxWindow y read)) → (prior : List Bool) →
    (terminal : List Bool → List (AugState →ₗ[ℂ] State)) →
    List (AugState →ₗ[ℂ] State)
  | [], prior, terminal => terminal prior
  | w :: ws, prior, terminal =>
      (fourierOutcomes w.model.physical.wires.length).flatMap fun bits =>
        let stepMap : AugState →ₗ[ℂ] AugState :=
          (liftState (fourierBranch .inverse w.model.physical.wires prior bits)).comp
            ((liftState w.core_ideal).comp (loadBank w.model.physical.wires.reverse))
        (defIdealAxis ws (bits.reverse ++ prior) terminal).map (fun K => K.comp stepMap)

/-- Recursive uniform average over `ws.length` independent coin lists. -/
def avgCoins {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    (ws : List (CoinApproxWindow y read)) → (List (List Bool) → ℝ) → ℝ
  | [], f => f []
  | w :: ws, f =>
      ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
        ((fourierOutcomes w.coinLen).map (fun c => avgCoins ws (fun cs => f (c :: cs)))).sum

private theorem avgCoins_const {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (a : ℝ) : avgCoins ws (fun _ => a) = a := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [avgCoins, ih]
    have hrep : (fourierOutcomes w.coinLen).map (fun _ => a) = List.replicate (fourierOutcomes w.coinLen).length a := by
      simp [List.map_const']
    rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq, Nat.cast_pow, Nat.cast_ofNat]
    have hp : (2 : ℝ) ^ w.coinLen ≠ 0 := by positivity
    field_simp [hp]

private theorem avgCoins_nonneg {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (f : List (List Bool) → ℝ)
    (hf : ∀ cs, List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) cs ws → 0 ≤ f cs) :
    0 ≤ avgCoins ws f := by
  induction ws generalizing f with
  | nil => exact hf [] .nil
  | cons w ws ih =>
    unfold avgCoins
    apply mul_nonneg (by positivity)
    apply List.sum_nonneg; intro r hr; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact ih _ (fun cs hcs => hf (c :: cs) (.cons hc hcs))

private theorem avgCoins_mono {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (f g : List (List Bool) → ℝ)
    (hfg : ∀ cs, List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) cs ws → f cs ≤ g cs) :
    avgCoins ws f ≤ avgCoins ws g := by
  induction ws generalizing f g with
  | nil => exact hfg [] .nil
  | cons w ws ih =>
    unfold avgCoins
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply list_sum_map_le; intro c hc
    exact ih _ _ (fun cs hcs => hfg (c :: cs) (.cons hc hcs))

private theorem avgCoins_add {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (f g : List (List Bool) → ℝ) :
    avgCoins ws (fun cs => f cs + g cs) = avgCoins ws f + avgCoins ws g := by
  induction ws generalizing f g with
  | nil => rfl
  | cons w ws ih =>
    simp only [avgCoins, ih]
    have hadd : ∀ (l : List (List Bool)) (p q : List Bool → ℝ),
        (l.map (fun c => p c + q c)).sum = (l.map p).sum + (l.map q).sum := by
      intro l p q; induction l with | nil => simp | cons _ _ ihl => simp [ihl]; ring
    rw [hadd, mul_add]

private theorem avgCoins_mul_left {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (r : ℝ) (f : List (List Bool) → ℝ) :
    avgCoins ws (fun cs => r * f cs) = r * avgCoins ws f := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    simp only [avgCoins, ih, list_sum_map_mul_left]; ring

private theorem avgCoins_sum {α : Type} {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (l : List α) (g : α → List (List Bool) → ℝ) :
    avgCoins ws (fun cs => (l.map (fun a => g a cs)).sum) =
      (l.map (fun a => avgCoins ws (fun cs => g a cs))).sum := by
  induction l with
  | nil => simpa using avgCoins_const ws 0
  | cons a as ihl => simp only [List.map_cons, List.sum_cons, avgCoins_add, ihl]

private theorem avgCoins_append {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (l r : List (CoinApproxWindow y read)) (f : List (List Bool) → List (List Bool) → ℝ) :
    avgCoins (l ++ r) (fun cs => f (cs.take l.length) (cs.drop l.length)) =
      avgCoins l (fun csL => avgCoins r (fun csR => f csL csR)) := by
  induction l generalizing f with
  | nil => simp [avgCoins]
  | cons w ws ih =>
    simp only [List.cons_append, avgCoins, List.length_cons]
    congr 1; apply congrArg List.sum; apply List.map_congr_left; intro c _
    have h := ih (fun csL csR => f (c :: csL) csR)
    simpa only [List.take_succ_cons, List.drop_succ_cons] using h

private theorem avgCoins_sqrt_add {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (A : ℝ) (hA : 0 ≤ A) (B : List (List Bool) → ℝ)
    (hB : ∀ cs, List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) cs ws → 0 ≤ B cs) :
    Real.sqrt (avgCoins ws (fun cs => (A + 2 * Real.sqrt (B cs)) ^ 2)) ≤
      A + 2 * Real.sqrt (avgCoins ws B) := by
  induction ws generalizing B with
  | nil =>
    simp only [avgCoins]
    exact le_of_eq (Real.sqrt_sq (add_nonneg hA (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
  | cons w ws ih =>
    have hper : ∀ c ∈ fourierOutcomes w.coinLen,
        avgCoins ws (fun cs => (A + 2 * Real.sqrt (B (c :: cs))) ^ 2) ≤
          (A + 2 * Real.sqrt (avgCoins ws (fun cs => B (c :: cs)))) ^ 2 := by
      intro c hc
      have h1 := ih (fun cs => B (c :: cs)) (fun cs hcs => hB (c :: cs) (.cons hc hcs))
      have hnn := avgCoins_nonneg ws (fun cs => (A + 2 * Real.sqrt (B (c :: cs))) ^ 2) (fun _ _ => sq_nonneg _)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt hnn] at hsq
    have hsum : avgCoins (w :: ws) (fun cs => (A + 2 * Real.sqrt (B cs)) ^ 2) ≤
        ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
          ((fourierOutcomes w.coinLen).map (fun c =>
            (A + 2 * Real.sqrt (avgCoins ws (fun cs => B (c :: cs)))) ^ 2)).sum :=
      mul_le_mul_of_nonneg_left (list_sum_map_le _ _ _ hper) (by positivity)
    have hmink := list_sqrt_sum_sq_add (fourierOutcomes w.coinLen)
      (fun _ => A) (fun c => 2 * Real.sqrt (avgCoins ws (fun cs => B (c :: cs))))
      (fun _ _ => hA) (fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have hA_eq : Real.sqrt (((fourierOutcomes w.coinLen).map (fun _ => A ^ 2)).sum) =
        Real.sqrt ((2 : ℝ) ^ w.coinLen) * A := by
      have hrep : (fourierOutcomes w.coinLen).map (fun _ => A ^ 2) =
          List.replicate (fourierOutcomes w.coinLen).length (A ^ 2) := by simp [List.map_const']
      rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq, Nat.cast_pow, Nat.cast_ofNat,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hA]
    have hB_eq : Real.sqrt (((fourierOutcomes w.coinLen).map (fun c =>
        (2 * Real.sqrt (avgCoins ws (fun cs => B (c :: cs)))) ^ 2)).sum) =
        2 * Real.sqrt (((fourierOutcomes w.coinLen).map (fun c => avgCoins ws (fun cs => B (c :: cs)))).sum) := by
      have h4 : ((fourierOutcomes w.coinLen).map (fun c =>
          (2 * Real.sqrt (avgCoins ws (fun cs => B (c :: cs)))) ^ 2)).sum =
          4 * ((fourierOutcomes w.coinLen).map (fun c => avgCoins ws (fun cs => B (c :: cs)))).sum := by
        rw [← list_sum_map_mul_left]
        apply congrArg List.sum; apply List.map_congr_left; intro c hc
        rw [mul_pow, Real.sq_sqrt (avgCoins_nonneg ws _ (fun cs hcs => hB (c :: cs) (.cons hc hcs)))]; norm_num
      rw [h4, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hA_eq, hB_eq] at hmink
    have hrt1 : Real.sqrt (avgCoins (w :: ws) (fun cs => (A + 2 * Real.sqrt (B cs)) ^ 2)) ≤
        Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
          Real.sqrt (((fourierOutcomes w.coinLen).map (fun c =>
            (A + 2 * Real.sqrt (avgCoins ws (fun cs => B (c :: cs)))) ^ 2)).sum) := by
      have h1 := Real.sqrt_le_sqrt hsum
      rwa [Real.sqrt_mul (by positivity)] at h1
    have hrt := hrt1.trans (mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _))
    have hcancel : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) * Real.sqrt ((2 : ℝ) ^ w.coinLen) = 1 := by
      rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel (by positivity), Real.sqrt_one]
    have hprod : Real.sqrt ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
        (2 * Real.sqrt (((fourierOutcomes w.coinLen).map (fun c => avgCoins ws (fun cs => B (c :: cs)))).sum)) =
        2 * Real.sqrt (avgCoins (w :: ws) B) := by
      conv_rhs => unfold avgCoins
      rw [Real.sqrt_mul (by positivity)]; ring
    refine hrt.trans_eq ?_
    rw [mul_add, ← mul_assoc, hcancel, one_mul, hprod]

/-- Support validity for `AugState`: `Clean bankAll` + matching future bank-input lengths. -/
def ValidAug (bankAll : List Wire) (lens : List Nat) (Φ : AugState) : Prop :=
  ∀ x ∈ Φ.support, Clean bankAll x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 lens

private theorem defAxis_subUnital {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (bankAll : List Wire) (hy_nb : y ∉ bankAll)
    (ws : List (CoinApproxWindow y read)) (cs : List (List Bool)) (hlen : cs.length = ws.length)
    (hsub_bank : ∀ w ∈ ws, w.model.physical.wires.reverse ⊆ bankAll)
    (hdet_bank : ∀ w ∈ ws, ∀ start h_c dBr,
      dBr ∈ ((w.detCore start).instantiate read h_c).run →
      ∀ q ∈ bankAll, q ∉ w.model.physical.wires →
      ∀ ψ, SupportedOn (fun s => s q = false) ψ → SupportedOn (fun s => s q = false) (dBr.kraus ψ))
    (hpre_bank : ∀ w ∈ ws, ∀ q ∈ bankAll, q ∉ w.model.physical.wires → q ∉ circuitWires w.pre)
    (hcoin_nb : ∀ w ∈ ws, w.coinWire ∉ bankAll)
    (start : Nat) (history : Fin start → Bool) (prior : List (Fin start))
    (restLens : List Nat) (terminal : List Bool → List Bool → List (AugState →ₗ[ℂ] State))
    (hterm : ∀ h tag Φ, ValidAug bankAll restLens Φ → augBornMass (terminal h tag) Φ ≤ augNormSq Φ)
    (Φ : AugState) (hΦ : ValidAug bankAll (ws.map (fun w => w.model.physical.wires.length) ++ restLens) Φ) :
    augBornMass (defAxis ws cs start history prior terminal) Φ ≤ augNormSq Φ := by
  induction ws generalizing cs start history prior terminal Φ with
  | nil =>
    simpa [defAxis] using hterm [] (prior.map history) Φ hΦ
  | cons w ws ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hlen' : cs.length = ws.length := by simpa using hlen
      have hnd_w : w.model.physical.wires.reverse.Nodup := List.nodup_reverse.mpr w.model.nodup
      have hsub_w : w.model.physical.wires.reverse ⊆ bankAll := hsub_bank w List.mem_cons_self
      let Φ₁ := loadBank w.catPhys.wires.reverse Φ
      let Φ₂ := liftState (preBridge y w) Φ₁
      have hΦ_load : ∀ x ∈ Φ.support, Clean w.catPhys.wires.reverse x.1 ∧
          ∃ b rest, x.2 = b :: rest ∧ b.length = w.catPhys.wires.reverse.length := by
        intro x hx
        obtain ⟨hcl, hfl⟩ := hΦ x hx
        cases hbs : x.2 with
        | nil => rw [hbs] at hfl; cases hfl
        | cons b rest =>
          rw [hbs] at hfl; cases hfl with
          | cons hl _ =>
            refine ⟨fun q hq => hcl q (hsub_w (w.wires_eq ▸ hq)), b, rest, rfl, ?_⟩
            rw [List.length_reverse, w.wires_eq]; exact hl
      have hΦ₁_norm : augNormSq Φ₁ = augNormSq Φ :=
        loadBank_normSq w.catPhys.wires.reverse (w.wires_eq ▸ hnd_w) Φ hΦ_load
      have hΦ₁_tail : ∀ x ∈ Φ₁.support, List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun v => v.model.physical.wires.length) ++ restLens) := by
        intro x hx
        obtain ⟨z, hz, hfz⟩ := loadBank_support _ Φ x hx
        obtain ⟨_, hfl⟩ := hΦ z hz
        cases hzb : z.2 with
        | nil => rw [hzb] at hfl; cases hfl
        | cons b rest =>
          rw [hzb] at hfl; cases hfl with
          | cons _ htl =>
            simp only [loadBankFun, hzb] at hfz; rw [← hfz]; exact htl
      have hΦ₁_cl : ∀ x ∈ Φ₁.support, ∀ q ∈ bankAll, q ∉ w.catPhys.wires → x.1 q = false := by
        intro x hx q hq hqn
        obtain ⟨z, hz, hfz⟩ := loadBank_support _ Φ x hx
        obtain ⟨hcl, hfl⟩ := hΦ z hz
        cases hzb : z.2 with
        | nil => rw [hzb] at hfl; cases hfl
        | cons b rest =>
          simp only [loadBankFun, hzb] at hfz; rw [← hfz]; dsimp only
          have hqn' : q ∉ w.catPhys.wires.reverse := fun hm => hqn (List.mem_reverse.mp hm)
          rw [phaseWordState_frame _ b z.1 q hqn']
          exact hcl q hq
      have hΦ₂_norm : augNormSq Φ₂ = augNormSq Φ₁ :=
        liftState_normSq_of_iso (preBridge y w) (preBridge_normSq y w) Φ₁
      let Rtail : List (List Bool) → Prop :=
        fun bs => List.Forall₂ (fun b k => b.length = k) bs (ws.map (fun v => v.model.physical.wires.length) ++ restLens)
      have hΦ₂_tail : ∀ x ∈ Φ₂.support, Rtail x.2 :=
        liftState_preserves_tail Rtail (preBridge y w) Φ₁ hΦ₁_tail
      have hΦ₂_cl : ∀ x ∈ Φ₂.support, ∀ q ∈ bankAll, q ∉ w.catPhys.wires → x.1 q = false := by
        intro x hx q hq hqn
        have hqy : q ≠ y := fun e => hy_nb (e ▸ hq)
        have hqp : q ∉ circuitWires w.pre := hpre_bank w List.mem_cons_self q hq (w.wires_eq ▸ hqn)
        exact liftState_preserves (fun s => s q = false) (fun s => s q = false) (preBridge y w)
          (preBridge_frame y w q hqy hqp) Φ₁ (fun z hz => hΦ₁_cl z hz q hq hqn) x hx
      have hdef_cons : defAxis (w :: ws) (c :: cs) start history prior terminal =
          ([false, true] : List Bool).flatMap (fun b0 =>
            let h_c := Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c)
            (((w.detCore start).instantiate read h_c).run).flatMap fun dBr =>
              let h₁ := Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)
              (fourierOutcomes w.catPhys.wires.length).flatMap fun bits =>
                let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
                let stepMap : AugState →ₗ[ℂ] AugState :=
                  (liftState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits)).comp
                    ((liftState dBr.kraus).comp
                      ((liftState (xResetKraus w.coinWire b0)).comp
                        ((liftState (preBridge y w)).comp (loadBank w.catPhys.wires.reverse))))
                (defAxis ws cs _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                  (fun hRest tag => terminal ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag)).map
                    (fun K => K.comp stepMap)) := rfl
      rw [hdef_cons, augBornMass_flatMap]
      have hsub_b0 := liftState_subUnital [xResetKraus w.coinWire false, xResetKraus w.coinWire true]
        (fun φ => by simp [normSq_xResetKraus_false_add_true]) Φ₂
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsub_b0
      have hb0_tot : (([false, true] : List Bool).map (fun b0 => augNormSq (liftState (xResetKraus w.coinWire b0) Φ₂))).sum ≤ augNormSq Φ := by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
      refine le_trans ?_ hb0_tot
      apply list_sum_map_le; intro b0 _
      let Φ₃ := liftState (xResetKraus w.coinWire b0) Φ₂
      have hΦ₃_tail : ∀ x ∈ Φ₃.support, Rtail x.2 :=
        liftState_preserves_tail Rtail (xResetKraus w.coinWire b0) Φ₂ hΦ₂_tail
      have hΦ₃_cl : ∀ x ∈ Φ₃.support, ∀ q ∈ bankAll, q ∉ w.catPhys.wires → x.1 q = false := by
        intro x hx q hq hqn
        have hqc : q ≠ w.coinWire := fun e => hcoin_nb w List.mem_cons_self (e ▸ hq)
        exact liftState_preserves (fun s => s q = false) (fun s => s q = false) (xResetKraus w.coinWire b0)
          (ConditionalCatalyst.reset_frame q w.coinWire hqc b0) Φ₂ (fun z hz => hΦ₂_cl z hz q hq hqn) x hx
      rw [augBornMass_flatMap]
      have hsub_d := liftState_subUnital
        (((w.detCore start).instantiate read (Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c))).run.map InstrumentBranch.kraus)
        (fun φ => by
          rw [List.map_map]
          exact le_of_eq (AdaptiveCircuit.run_preservesBornMass _
            ((w.detCore start).instantiate_wellFormed read _ (w.detCore_wf start)) φ))
        Φ₃
      rw [List.map_map] at hsub_d; dsimp only [Function.comp_def] at hsub_d
      refine le_trans ?_ hsub_d
      apply list_sum_map_le; intro dBr hdBr
      let Φ₄ := liftState dBr.kraus Φ₃
      have hΦ₄_tail : ∀ x ∈ Φ₄.support, Rtail x.2 :=
        liftState_preserves_tail Rtail dBr.kraus Φ₃ hΦ₃_tail
      have hΦ₄_cl : ∀ x ∈ Φ₄.support, ∀ q ∈ bankAll, q ∉ w.catPhys.wires → x.1 q = false := by
        intro x hx q hq hqn
        exact liftState_preserves (fun s => s q = false) (fun s => s q = false) dBr.kraus
          (hdet_bank w List.mem_cons_self start _ dBr hdBr q hq (w.wires_eq ▸ hqn)) Φ₃ (fun z hz => hΦ₃_cl z hz q hq hqn) x hx
      rw [augBornMass_flatMap]
      have hsub_f := liftState_subUnital
        ((fourierOutcomes w.catPhys.wires.length).map (fun bits => compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits))
        (fun φ => by rw [List.map_map]; exact le_of_eq (normSq_list_sum_compileFourierBranch y .inverse w.catPhys.wires (w.wires_eq ▸ w.noY) (prior.map history) φ))
        Φ₄
      rw [List.map_map] at hsub_f; dsimp only [Function.comp_def] at hsub_f
      refine le_trans ?_ hsub_f
      apply list_sum_map_le; intro bits _
      rw [augBornMass_map_comp]
      simp only [LinearMap.comp_apply]
      let Φ₅ := liftState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits) Φ₄
      have hΦ₅_val : ValidAug bankAll (ws.map (fun v => v.model.physical.wires.length) ++ restLens) Φ₅ := by
        intro x hx
        refine ⟨?_, liftState_preserves_tail Rtail _ Φ₄ hΦ₄_tail x hx⟩
        exact liftState_preserves (fun s => ∀ q ∈ bankAll, q ∉ w.catPhys.wires → s q = false)
          (Clean bankAll) (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits)
          (compileFourierBranch_bankClean y .inverse bankAll hy_nb w.catPhys.wires (w.wires_eq ▸ w.model.nodup) _ _)
          Φ₄ hΦ₄_cl x hx
      exact ih cs hlen' (fun v hv => hsub_bank v (List.mem_cons_of_mem _ hv))
        (fun v hv => hdet_bank v (List.mem_cons_of_mem _ hv))
        (fun v hv => hpre_bank v (List.mem_cons_of_mem _ hv))
        (fun v hv => hcoin_nb v (List.mem_cons_of_mem _ hv))
        _ _ _ _ (fun _ _ => hterm _ _) Φ₅ hΦ₅_val

private theorem avgCoins_defAxis_embed_tail {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (bankAll : List Wire) (hy_nb : y ∉ bankAll)
    (ws wsR : List (CoinApproxWindow y read))
    (hsub_bank : ∀ w ∈ ws, w.model.physical.wires.reverse ⊆ bankAll)
    (hdet_bank : ∀ w ∈ ws, ∀ start h_c dBr,
      dBr ∈ ((w.detCore start).instantiate read h_c).run →
      ∀ q ∈ bankAll, q ∉ w.model.physical.wires →
      ∀ ψ, SupportedOn (fun s => s q = false) ψ → SupportedOn (fun s => s q = false) (dBr.kraus ψ))
    (hpre_bank : ∀ w ∈ ws, ∀ q ∈ bankAll, q ∉ w.model.physical.wires → q ∉ circuitWires w.pre)
    (hcoin_nb : ∀ w ∈ ws, w.coinWire ∉ bankAll)
    (start : Nat) (history : Fin start → Bool) (prior : List (Fin start))
    (physTerm : List Bool → List Bool → Instrument)
    (defTerm : List (List Bool) → List Bool → List Bool → List (AugState →ₗ[ℂ] State))
    (hterm_mass : ∀ h tag (φ : State), SupportedOn (Clean bankAll) φ →
      avgCoins wsR (fun csR => augBornMass (defTerm csR h tag) (embedAxis wsR (ofState φ))) = (physTerm h tag).bornMass φ)
    (φ : State) (hφ : SupportedOn (Clean bankAll) φ) :
    avgCoins ws (fun cs => avgCoins wsR (fun csR =>
      augBornMass (defAxis ws cs start history prior (defTerm csR)) (embedAxis ws (embedAxis wsR (ofState φ))))) =
      (coinSelectedAxisDep ws start history prior physTerm).bornMass φ := by
  induction ws generalizing start history prior physTerm defTerm φ with
  | nil =>
    simpa [avgCoins, defAxis, embedAxis, coinSelectedAxisDep, coinTaggedAxis, Instrument.bornMass] using
      hterm_mass [] (prior.map history) φ hφ
  | cons w ws ih =>
    have hsub_w : w.model.physical.wires.reverse ⊆ bankAll := hsub_bank w List.mem_cons_self
    have hcl_of : ∀ x ∈ (ofState φ).support, Clean bankAll x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 List.nil := by
      intro x hx
      have : x ∈ φ.support.image (fun s => (s, (List.nil : List (List Bool)))) := Finsupp.mapDomain_support hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp this
      exact ⟨hφ s (Finsupp.mem_support_iff.mp hs), .nil⟩
    have hcl_emb : ∀ x ∈ (embedAxis ws (embedAxis wsR (ofState φ))).support, Clean bankAll x.1 := fun x hx =>
      (embedAxis_support ws (Clean bankAll) (wsR.map (fun v => v.model.physical.wires.length) ++ List.nil)
        (embedAxis wsR (ofState φ))
        (embedAxis_support wsR (Clean bankAll) List.nil (ofState φ) hcl_of) x hx).1
    have hload : loadBank w.catPhys.wires.reverse (embedAxis (w :: ws) (embedAxis wsR (ofState φ))) =
        liftState ((Quantum.run w.pre).comp (Quantum.run (w.catPhys.wires.reverse.map Gate.H))) (embedAxis ws (embedAxis wsR (ofState φ))) := by
      rw [w.wires_eq]; exact loadBank_embedWin w _ (fun x hx q hq => hcl_emb x hx q (hsub_w hq))
    have hpush (T : State →ₗ[ℂ] State) (ψ' : State) :
        liftState T (embedAxis ws (embedAxis wsR (ofState ψ'))) = embedAxis ws (embedAxis wsR (ofState (T ψ'))) := by
      have hc : ∀ (l : List (CoinApproxWindow y read)) (Φ : AugState),
          liftState T (embedAxis l Φ) = embedAxis l (liftState T Φ) := fun l Φ => by
        rw [← LinearMap.comp_apply, ← embedAxis_liftState_comm, LinearMap.comp_apply]
      rw [hc ws, hc wsR, liftState_ofState]
    have hpre_load : liftState (preBridge y w) (loadBank w.catPhys.wires.reverse (embedAxis (w :: ws) (embedAxis wsR (ofState φ)))) =
        embedAxis ws (embedAxis wsR (ofState (Quantum.run (compileCircuit y w.pre) (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ)))) := by
      rw [hload, ← LinearMap.comp_apply, ← liftState_comp]
      have hcomp : (preBridge y w).comp ((Quantum.run w.pre).comp (Quantum.run (w.catPhys.wires.reverse.map Gate.H))) =
          (Quantum.run (compileCircuit y w.pre)).comp (Quantum.run (w.catPhys.wires.reverse.map Gate.H)) := by
        apply LinearMap.ext; intro ψ; simp only [LinearMap.comp_apply, preBridge_cancel]
      rw [hcomp, hpush]; rfl
    let ψ_pre := Quantum.run (compileCircuit y w.pre) (Quantum.run (w.catPhys.wires.reverse.map Gate.H) φ)
    have hcl_pre : SupportedOn (fun s => ∀ q ∈ bankAll, q ∉ w.catPhys.wires → s q = false) ψ_pre := by
      intro s hs q hq hqn
      have hqy : q ≠ y := fun e => hy_nb (e ▸ hq)
      have hqp : q ∉ circuitWires (compileCircuit y w.pre) := fun hm => by
        rcases List.mem_cons.mp (compileCircuit_wires y w.pre hm) with rfl | h2
        · exact hqy rfl
        · exact hpre_bank w List.mem_cons_self q hq (w.wires_eq ▸ hqn) h2
      have hH_nw : q ∉ circuitWires (w.catPhys.wires.reverse.map Gate.H) := fun hm => by
        simp only [circuitWires, List.mem_flatMap, List.mem_map] at hm
        obtain ⟨g, ⟨v, hv, rfl⟩, hwg⟩ := hm
        simp only [gateWires, List.mem_singleton] at hwg
        exact hqn (List.mem_reverse.mp (hwg ▸ hv))
      exact LocalFour.circuit_frame q _ hqp _ (LocalFour.circuit_frame q _ hH_nw φ (fun t ht => hφ t ht q hq)) s hs
    have hstep_eq (c : List Bool) (_ : c ∈ fourierOutcomes w.coinLen) :
        avgCoins ws (fun cs => avgCoins wsR (fun csR =>
          augBornMass (defAxis (w :: ws) (c :: cs) start history prior (defTerm csR)) (embedAxis (w :: ws) (embedAxis wsR (ofState φ))))) =
        (([false, true] : List Bool).map (fun b0 =>
          let h_c := Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c)
          ((((w.detCore start).instantiate read h_c).run).map (fun dBr =>
            ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
              let h₁ := Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)
              let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
              (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                (fun hRest tag => physTerm ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag)).bornMass
                  (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                    (dBr.kraus (xResetKraus w.coinWire b0 ψ_pre))))).sum)).sum)).sum := by
      have hinner (cs csR : List (List Bool)) :
          augBornMass (defAxis (w :: ws) (c :: cs) start history prior (defTerm csR)) (embedAxis (w :: ws) (embedAxis wsR (ofState φ))) =
          (([false, true] : List Bool).map (fun b0 =>
            let h_c := Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c)
            ((((w.detCore start).instantiate read h_c).run).map (fun dBr =>
              ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
                let h₁ := Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)
                let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
                augBornMass (defAxis ws cs _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                  (fun hRest tag => defTerm csR ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag))
                  (embedAxis ws (embedAxis wsR (ofState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
                    (dBr.kraus (xResetKraus w.coinWire b0 ψ_pre)))))))).sum)).sum)).sum := by
        conv_lhs => unfold defAxis
        rw [augBornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro b0 _
        rw [augBornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro dBr _
        rw [augBornMass_flatMap]; apply congrArg List.sum; apply List.map_congr_left; intro bits _
        rw [augBornMass_map_comp]
        simp only [LinearMap.comp_apply, hpre_load, hpush]
        rfl
      simp_rw [hinner, avgCoins_sum]
      apply congrArg List.sum; apply List.map_congr_left; intro b0 _
      apply congrArg List.sum; apply List.map_congr_left; intro dBr hdBr
      apply congrArg List.sum; apply List.map_congr_left; intro bits _
      have hcl_post : SupportedOn (Clean bankAll)
          (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits
            (dBr.kraus (xResetKraus w.coinWire b0 ψ_pre))) := by
        apply compileFourierBranch_bankClean y .inverse bankAll hy_nb w.catPhys.wires (w.wires_eq ▸ w.model.nodup)
        intro s hs q hq hqn
        have hqc : q ≠ w.coinWire := fun e => hcoin_nb w List.mem_cons_self (e ▸ hq)
        exact hdet_bank w List.mem_cons_self start _ dBr hdBr q hq (w.wires_eq ▸ hqn) _
          (ConditionalCatalyst.reset_frame q w.coinWire hqc b0 _ (fun t ht => hcl_pre t ht q hq hqn)) s hs
      exact ih (fun v hv => hsub_bank v (List.mem_cons_of_mem _ hv))
        (fun v hv => hdet_bank v (List.mem_cons_of_mem _ hv))
        (fun v hv => hpre_bank v (List.mem_cons_of_mem _ hv))
        (fun v hv => hcoin_nb v (List.mem_cons_of_mem _ hv))
        _ _ _ _ _ (fun _ _ => hterm_mass _ _) _ hcl_post
    have hprog_run : ((w.catPhys.program start).instantiate read history).run =
        (((sampleUniformBits w.coinWire (w.coinLen + 1) start).append (w.detCore start)).instantiate read history).run.map
          (fun a => ({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq a) := by
      rw [w.prog_eq start, Single.append_run_history, CatAxis.compile_literalProgram_eq]
      have hlit_eq : ∀ (gs : Circuit), AndGadget.literals gs (.done : Straight n start start) = literalProgram gs := by
        intro gs; induction gs with
        | nil => rfl
        | cons g gs ihg =>
          change Straight.gate (.literal g) (AndGadget.literals gs (.done : Straight n start start)) =
            Straight.gate (.literal g) (literalProgram gs)
          rw [ihg]
      have hlit : ((AndGadget.literals (compileCircuit y w.pre) (.done : Straight n start start)).instantiate read history).run =
          [{ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) }] := by
        rw [hlit_eq, ChallengeMigration.literalProgram_run]
        change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run (compileCircuit y w.pre)) }] : Instrument) = _
        simp
      rw [hlit]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hhist0 : Single.historyAfter start history List.nil = history := by
        funext i; simp [Single.historyAfter, List.ofFn_getElem]
      rw [hhist0, castFinish_instantiate]
    let tailF (aHist : List Bool) (dKr : State →ₗ[ℂ] State) : ℝ :=
      ((fourierOutcomes w.catPhys.wires.length).map (fun bits =>
        let h₁ := Single.historyAfter (start + w.catPhys.count) history aHist
        let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
        (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
          (fun hRest tag => physTerm (aHist ++ bits ++ hRest) tag)).bornMass
            (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits (dKr ψ_pre)))).sum
    have hrhs : (coinSelectedAxisDep (w :: ws) start history prior physTerm).bornMass φ =
        ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
          ((([false, true] : List Bool).flatMap (fun b0 => (fourierOutcomes w.coinLen).map (fun c => (b0, c)))).map (fun p =>
            let h_c := Single.historyAfter (start + (w.coinLen + 1)) history (p.1 :: p.2)
            ((((w.detCore start).instantiate read h_c).run).map (fun dBr =>
              tailF ((p.1 :: p.2) ++ dBr.history) (dBr.kraus.comp (xResetKraus w.coinWire p.1)))).sum)).sum := by
      have hcons : coinSelectedAxisDep (w :: ws) start history prior physTerm =
          (((prepareOuterBank w.catPhys.wires.reverse (w.catPhys.program start)).instantiate read history).run).flatMap
            (fun a => (fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
              let h₁ := Single.historyAfter (start + w.catPhys.count) history a.history
              let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
              (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                (fun hRest tag => physTerm (a.history ++ bits ++ hRest) tag)).map
                  (a.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) := by
        simp only [coinSelectedAxisDep, coinTaggedAxis, List.flatMap_assoc, List.flatMap_map,
          List.map_flatMap, List.map_map, Function.comp_def]
        apply List.flatMap_congr; intro a _
        apply List.flatMap_congr; intro bits _
        apply List.flatMap_congr; intro b _
        apply List.map_congr_left; intro d _
        rcases a with ⟨ah, ak⟩; rcases b with ⟨tag, bh, bk⟩; rcases d with ⟨dh, dk⟩
        simp [InstrumentBranch.seq, LinearMap.comp_assoc, List.append_assoc]
      rw [hcons, prepareOuterBank_run, hprog_run, Single.append_run_history, bornMass_flatMap, List.map_map, List.map_map]
      have hsamp := sampleUniformBits_succ_run (n := n) w.coinWire w.coinLen start read history
      rw [← list_sum_map_mul_left]
      have hfor2 : ∀ (bs : List InstrumentBranch) (ps : List (Bool × List Bool)),
          List.Forall₂ (fun sBr p =>
            sBr.history = p.1 :: p.2 ∧
            ∀ ψ' : State, sBr.kraus ψ' = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ w.coinLen) • xResetKraus w.coinWire p.1 ψ') bs ps →
          ((bs.flatMap (fun sBr =>
            ((w.detCore start).instantiate read (Single.historyAfter (start + (w.coinLen + 1)) history sBr.history)).run.map sBr.seq)).map
            (fun a =>
              let a' := ({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
                (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq a)
              Instrument.bornMass ((fourierOutcomes w.catPhys.wires.length).flatMap (fun bits =>
                let h₁ := Single.historyAfter (start + w.catPhys.count) history a'.history
                let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
                (coinSelectedAxisDep ws _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                  (fun hRest tag => physTerm (a'.history ++ bits ++ hRest) tag)).map
                    (a'.seq ⟨bits, compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits⟩).seq)) φ)).sum =
          (ps.map (fun p => ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
            ((((w.detCore start).instantiate read (Single.historyAfter (start + (w.coinLen + 1)) history (p.1 :: p.2))).run).map
              (fun dBr => tailF ((p.1 :: p.2) ++ dBr.history) (dBr.kraus.comp (xResetKraus w.coinWire p.1)))).sum)).sum := by
        intro bs ps hal; induction hal with
        | nil => simp
        | cons hhd htl ihl =>
          rename_i sBr p bs' ps'
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ihl]
          congr 1; rw [hhd.1, List.map_map, ← list_sum_map_mul_left]
          apply congrArg List.sum; apply List.map_congr_left; intro dBr _
          dsimp only [Function.comp_def, tailF]
          rw [bornMass_flatMap, ← list_sum_map_mul_left]
          apply congrArg List.sum; apply List.map_congr_left; intro bits _
          rw [bornMass_map_seq]
          have hhist_eq : (({ history := List.nil, kraus := Quantum.run (w.catPhys.wires.reverse.map Gate.H) } : InstrumentBranch).seq
              (({ history := List.nil, kraus := Quantum.run (compileCircuit y w.pre) } : InstrumentBranch).seq
                (sBr.seq dBr))).history = (p.1 :: p.2) ++ dBr.history := by
            simp [InstrumentBranch.seq, hhd.1]
          simp only [hhist_eq, InstrumentBranch.seq, LinearMap.comp_apply, List.nil_append, hhd.1]
          change _ = ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) * _
          rw [hhd.2 ψ_pre, map_smul, map_smul, bornMass_smul_real, sqrt2_inv_pow_normSq]
      exact hfor2 _ _ hsamp
    rw [hrhs]
    have havg_cons : avgCoins (w :: ws) (fun cs => avgCoins wsR (fun csR =>
          augBornMass (defAxis (w :: ws) cs start history prior (defTerm csR)) (embedAxis (w :: ws) (embedAxis wsR (ofState φ))))) =
        ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) *
          ((fourierOutcomes w.coinLen).map (fun c => avgCoins ws (fun cs => avgCoins wsR (fun csR =>
            augBornMass (defAxis (w :: ws) (c :: cs) start history prior (defTerm csR)) (embedAxis (w :: ws) (embedAxis wsR (ofState φ))))))).sum := rfl
    rw [havg_cons]
    congr 1
    rw [List.map_congr_left hstep_eq]
    have hcomm : ∀ (f : Bool → List Bool → ℝ),
        ((fourierOutcomes w.coinLen).map (fun c => ([false, true].map (fun b0 => f b0 c)).sum)).sum =
        ((([false, true] : List Bool).flatMap (fun b0 => (fourierOutcomes w.coinLen).map (fun c => (b0, c)))).map
          (fun p => f p.1 p.2)).sum := by
      intro f
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      induction fourierOutcomes w.coinLen with
      | nil => simp
      | cons c cs ihc => simp only [List.map_cons, List.sum_cons, ihc]; ring
    have hc := hcomm (fun b0 c =>
      ((((w.detCore start).instantiate read (Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c))).run).map
        (fun dBr => tailF ((b0 :: c) ++ dBr.history) (dBr.kraus.comp (xResetKraus w.coinWire b0)))).sum)
    conv_lhs at hc => dsimp only [tailF, LinearMap.comp_apply]
    exact hc

private theorem defIdealAxis_embed_tail {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (bankAll : List Wire) (ws wsR : List (CoinApproxWindow y read))
    (hsub_bank : ∀ w ∈ ws, w.model.physical.wires.reverse ⊆ bankAll)
    (prior : List Bool)
    (idealTerm : List Bool → Instrument)
    (defTerm : List Bool → List (AugState →ₗ[ℂ] State))
    (hterm_mass : ∀ tag (φ : State), SupportedOn (Clean bankAll) φ →
      augBornMass (defTerm tag) (embedAxis wsR (ofState φ)) = (idealTerm tag).bornMass φ)
    (hstep_cl : ∀ w ∈ ws, ∀ pr bits φ, SupportedOn (Clean bankAll) φ →
      SupportedOn (Clean bankAll) (w.model.step pr bits φ))
    (φ : State) (hφ : SupportedOn (Clean bankAll) φ) :
    augBornMass (defIdealAxis ws prior defTerm) (embedAxis ws (embedAxis wsR (ofState φ))) =
      (idealAxis (ws.map CoinApproxWindow.model) prior idealTerm).bornMass φ := by
  induction ws generalizing prior idealTerm defTerm φ with
  | nil =>
    simpa [defIdealAxis, embedAxis, idealAxis, Instrument.bornMass] using hterm_mass prior φ hφ
  | cons w ws ih =>
    have hsub_w : w.model.physical.wires.reverse ⊆ bankAll := hsub_bank w List.mem_cons_self
    have hcl_of : ∀ x ∈ (ofState φ).support, Clean bankAll x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 List.nil := by
      intro x hx
      have : x ∈ φ.support.image (fun s => (s, (List.nil : List (List Bool)))) := Finsupp.mapDomain_support hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp this
      exact ⟨hφ s (Finsupp.mem_support_iff.mp hs), .nil⟩
    have hcl_emb : ∀ x ∈ (embedAxis ws (embedAxis wsR (ofState φ))).support, Clean bankAll x.1 := fun x hx =>
      (embedAxis_support ws (Clean bankAll) (wsR.map (fun v => v.model.physical.wires.length) ++ List.nil)
        (embedAxis wsR (ofState φ))
        (embedAxis_support wsR (Clean bankAll) List.nil (ofState φ) hcl_of) x hx).1
    have hpush (T : State →ₗ[ℂ] State) (ψ' : State) :
        liftState T (embedAxis ws (embedAxis wsR (ofState ψ'))) = embedAxis ws (embedAxis wsR (ofState (T ψ'))) := by
      have hc : ∀ (l : List (CoinApproxWindow y read)) (Φ : AugState),
          liftState T (embedAxis l Φ) = embedAxis l (liftState T Φ) := fun l Φ => by
        rw [← LinearMap.comp_apply, ← embedAxis_liftState_comm, LinearMap.comp_apply]
      rw [hc ws, hc wsR, liftState_ofState]
    have hload : loadBank w.model.physical.wires.reverse (embedAxis (w :: ws) (embedAxis wsR (ofState φ))) =
        embedAxis ws (embedAxis wsR (ofState (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ)))) := by
      rw [embedAxis, LinearMap.comp_apply, loadBank_embedWin w _ (fun x hx q hq => hcl_emb x hx q (hsub_w hq)), hpush]; rfl
    have hdef_c : defIdealAxis (w :: ws) prior defTerm =
        (fourierOutcomes w.model.physical.wires.length).flatMap (fun bits =>
          let stepMap : AugState →ₗ[ℂ] AugState :=
            (liftState (fourierBranch .inverse w.model.physical.wires prior bits)).comp
              ((liftState w.core_ideal).comp (loadBank w.model.physical.wires.reverse))
          (defIdealAxis ws (bits.reverse ++ prior) defTerm).map (fun K => K.comp stepMap)) := rfl
    have hideal_c : idealAxis ((w :: ws).map CoinApproxWindow.model) prior idealTerm =
        (fourierOutcomes w.model.physical.wires.length).flatMap (fun bits =>
          (idealAxis (ws.map CoinApproxWindow.model) (bits.reverse ++ prior) idealTerm).map
            (fun b => ({ history := bits, kraus := w.model.step prior bits } : InstrumentBranch).seq b)) := rfl
    rw [hdef_c, hideal_c, augBornMass_flatMap, bornMass_flatMap]
    apply congrArg List.sum; apply List.map_congr_left; intro bits _
    rw [augBornMass_map_comp, bornMass_map_seq]
    simp only [LinearMap.comp_apply, hload, hpush]
    have hstep_eq : fourierBranch .inverse w.model.physical.wires prior bits
        (w.core_ideal (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ))) =
        w.model.step prior bits φ := by
      change _ = fourierBranch .inverse w.model.physical.wires prior bits
        (w.model.ideal (Quantum.run (w.model.physical.wires.reverse.map Gate.H) φ))
      rw [w.ideal_eq]; rfl
    rw [hstep_eq]
    exact ih (fun v hv => hsub_bank v (List.mem_cons_of_mem _ hv)) (bits.reverse ++ prior) idealTerm defTerm
      hterm_mass (fun v hv => hstep_cl v (List.mem_cons_of_mem _ hv)) _
      (hstep_cl w List.mem_cons_self prior bits φ hφ)

/-- Classical trajectory predicate with continuation predicate `restGood`. -/
def GoodTraj {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (restGood : BasisState → List (List Bool) → Prop) :
    (ws : List (CoinApproxWindow y read)) → (cs : List (List Bool)) → BasisState → List (List Bool) → Prop
  | [], _, s, bs => restGood s bs
  | w :: ws, c :: cs, s, b :: rest =>
      let t := phaseWordState w.model.physical.wires.reverse b s
      w.goodDet t ∧ w.goodCoin c t ∧ GoodTraj restGood ws cs (fourierClear w.model.physical.wires (w.core_update t)) rest
  | _ :: _, _, _, _ => False

private theorem GoodTraj_append {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (l r : List (CoinApproxWindow y read)) (csL csR : List (List Bool))
    (hL : csL.length = l.length) (s : BasisState) (bs : List (List Bool)) :
    GoodTraj (GoodTraj (fun _ _ => True) r csR) l csL s bs ↔
      GoodTraj (fun _ _ => True) (l ++ r) (csL ++ csR) s bs := by
  induction l generalizing csL s bs with
  | nil =>
    cases csL with
    | nil => simp [GoodTraj]
    | cons _ _ => simp at hL
  | cons w ws ih =>
    cases csL with
    | nil => simp at hL
    | cons c cs =>
      cases bs with
      | nil => simp [GoodTraj]
      | cons b rest =>
        simp only [List.cons_append, GoodTraj]
        rw [ih cs (by simpa using hL)]

/-- Basis-level invariant for ideal execution. -/
structure IdealBasisInv {n : Nat} (y : Wire) (read : ConstantBit n → Bool) (bankAll : List Wire)
    (ws : List (CoinApproxWindow y read)) (P : BasisState → Prop) : Prop where
  clean_bank : ∀ s, P s → Clean bankAll s
  clean_y : ∀ s, P s → s y = false
  clean_coin : ∀ w ∈ ws, ∀ s, P s → s w.coinWire = false
  sub_bank : ∀ w ∈ ws, w.model.physical.wires.reverse ⊆ bankAll
  coin_not_bank : ∀ w ∈ ws, w.coinWire ∉ bankAll
  inj_update : ∀ w ∈ ws, Set.InjOn w.core_update {t | ∃ s b, P s ∧ b.length = w.model.physical.wires.length ∧
    t = phaseWordState w.model.physical.wires.reverse b s}
  clear_pres : ∀ w ∈ ws, ∀ s b, P s → b.length = w.model.physical.wires.length →
    P (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s)))

private theorem defIdealAxis_subUnital {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (bankAll : List Wire) (P : BasisState → Prop)
    (ws : List (CoinApproxWindow y read)) (hinv : IdealBasisInv y read bankAll ws P)
    (prior : List Bool) (restLens : List Nat)
    (terminal : List Bool → List (AugState →ₗ[ℂ] State))
    (hterm : ∀ tag Φ, (∀ x ∈ Φ.support, P x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 restLens) →
      augBornMass (terminal tag) Φ ≤ augNormSq Φ)
    (Φ : AugState) (hΦ : ∀ x ∈ Φ.support, P x.1 ∧ List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun w => w.model.physical.wires.length) ++ restLens)) :
    augBornMass (defIdealAxis ws prior terminal) Φ ≤ augNormSq Φ := by
  induction ws generalizing prior terminal Φ with
  | nil => simpa [defIdealAxis] using hterm prior Φ hΦ
  | cons w ws ih =>
    have hnd_w : w.model.physical.wires.reverse.Nodup := List.nodup_reverse.mpr w.model.nodup
    have hsub_w : w.model.physical.wires.reverse ⊆ bankAll := hinv.sub_bank w List.mem_cons_self
    let Φ₁ := loadBank w.model.physical.wires.reverse Φ
    let Φ₂ := liftState w.core_ideal Φ₁
    have hΦ_load : ∀ x ∈ Φ.support, Clean w.model.physical.wires.reverse x.1 ∧
        ∃ b rest, x.2 = b :: rest ∧ b.length = w.model.physical.wires.reverse.length := by
      intro x hx
      obtain ⟨hPx, hfl⟩ := hΦ x hx
      cases hbs : x.2 with
      | nil => rw [hbs] at hfl; cases hfl
      | cons b rest =>
        rw [hbs] at hfl; cases hfl with
        | cons hl _ =>
          exact ⟨fun q hq => hinv.clean_bank x.1 hPx q (hsub_w hq), b, rest, rfl, by simpa using hl⟩
    have hΦ₁_norm : augNormSq Φ₁ = augNormSq Φ := loadBank_normSq _ hnd_w Φ hΦ_load
    have hΦ₁_mem : ∀ x ∈ Φ₁.support,
        (∃ s b, P s ∧ b.length = w.model.physical.wires.length ∧ x.1 = phaseWordState w.model.physical.wires.reverse b s) ∧
        List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun v => v.model.physical.wires.length) ++ restLens) := by
      intro x hx
      obtain ⟨z, hz, hfz⟩ := loadBank_support _ Φ x hx
      obtain ⟨hPz, hfl⟩ := hΦ z hz
      cases hzb : z.2 with
      | nil => rw [hzb] at hfl; cases hfl
      | cons b rest =>
        rw [hzb] at hfl; cases hfl with
        | cons hl htl =>
          simp only [loadBankFun, hzb] at hfz; rw [← hfz]
          exact ⟨⟨z.1, b, hPz, hl, rfl⟩, htl⟩
    have hΦ₂_norm : augNormSq Φ₂ ≤ augNormSq Φ₁ := by
      classical
      let B := Φ₁.support.image Prod.snd
      have hB : ∀ x ∈ Φ₁.support, x.2 ∈ B := fun x hx => Finset.mem_image_of_mem Prod.snd hx
      have hTB : ∀ x ∈ Φ₂.support, x.2 ∈ B := by
        intro x hx
        have hne : sliceOf x.2 Φ₂ x.1 ≠ 0 := by rw [sliceOf_apply]; exact Finsupp.mem_support_iff.mp hx
        rw [sliceOf_liftState] at hne
        have hsnz : sliceOf x.2 Φ₁ ≠ 0 := fun h0 => hne (by simp [h0])
        obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hsnz
        exact hB (u, x.2) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply x.2 Φ₁ u, ← Finsupp.mem_support_iff]))
      rw [augNormSq_eq_sum_sliceOf Φ₂ B hTB, augNormSq_eq_sum_sliceOf Φ₁ B hB]
      apply Finset.sum_le_sum; intro bs _
      rw [sliceOf_liftState, w.core_ideal_eq]
      apply le_of_eq
      have hinj : Set.InjOn w.core_update (sliceOf bs Φ₁).support :=
        (hinv.inj_update w List.mem_cons_self).mono (fun u hu => by
          have hmem : (u, bs) ∈ Φ₁.support := Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply bs Φ₁ u, ← Finsupp.mem_support_iff])
          exact (hΦ₁_mem (u, bs) hmem).1)
      exact normSq_lmapDomain_injOn _ hinj
    let Rtail : List (List Bool) → Prop :=
      fun bs => List.Forall₂ (fun b k => b.length = k) bs (ws.map (fun v => v.model.physical.wires.length) ++ restLens)
    have hdef_c : defIdealAxis (w :: ws) prior terminal =
        (fourierOutcomes w.model.physical.wires.length).flatMap (fun bits =>
          let stepMap : AugState →ₗ[ℂ] AugState :=
            (liftState (fourierBranch .inverse w.model.physical.wires prior bits)).comp
              ((liftState w.core_ideal).comp (loadBank w.model.physical.wires.reverse))
          (defIdealAxis ws (bits.reverse ++ prior) terminal).map (fun K => K.comp stepMap)) := rfl
    rw [hdef_c, augBornMass_flatMap]
    have hsub_f := liftState_subUnital
      ((fourierOutcomes w.model.physical.wires.length).map (fun bits => fourierBranch .inverse w.model.physical.wires prior bits))
      (fun φ => by rw [List.map_map]; exact le_of_eq (normSq_list_sum_fourierBranch .inverse w.model.physical.wires prior φ))
      Φ₂
    rw [List.map_map] at hsub_f; dsimp only [Function.comp_def] at hsub_f
    refine (list_sum_map_le _ _ (fun bits => augNormSq (liftState (fourierBranch .inverse w.model.physical.wires prior bits) Φ₂)) ?_).trans (by linarith)
    intro bits _
    rw [augBornMass_map_comp]; simp only [LinearMap.comp_apply]
    let Φ₃ := liftState (fourierBranch .inverse w.model.physical.wires prior bits) Φ₂
    have hΦ₃_mem : ∀ x ∈ Φ₃.support, P x.1 ∧ Rtail x.2 := by
      intro x hx
      refine ⟨?_, liftState_preserves_tail Rtail _ Φ₂ (liftState_preserves_tail Rtail _ Φ₁ (fun z hz => (hΦ₁_mem z hz).2)) x hx⟩
      have hfb : SupportedOn P (((fourierBranch .inverse w.model.physical.wires prior bits).comp w.core_ideal) (sliceOf x.2 Φ₁)) := by
        refine Support.linear _ P ((fourierBranch .inverse w.model.physical.wires prior bits).comp w.core_ideal) (fun u hu => ?_) (sliceOf x.2 Φ₁) (fun u hu =>
          (hΦ₁_mem (u, x.2) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply]))).1)
        obtain ⟨s, b, hPs, hbl, rfl⟩ := hu
        simp only [LinearMap.comp_apply]
        rw [w.core_ideal_eq, Mixed.lmap_ket', fourierBranch_ket]
        exact Support.smul _ (supportedOn_ket _ _ (hinv.clear_pres w List.mem_cons_self s b hPs hbl))
      have hne : sliceOf x.2 Φ₃ x.1 ≠ 0 := by rw [sliceOf_apply]; exact Finsupp.mem_support_iff.mp hx
      rw [sliceOf_liftState, sliceOf_liftState] at hne
      exact hfb x.1 hne
    have hinv' : IdealBasisInv y read bankAll ws P :=
      ⟨hinv.clean_bank, hinv.clean_y, fun v hv => hinv.clean_coin v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.sub_bank v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.coin_not_bank v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.inj_update v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.clear_pres v (List.mem_cons_of_mem _ hv)⟩
    exact ih hinv' (bits.reverse ++ prior) terminal hterm Φ₃ hΦ₃_mem

private theorem defAxis_good_eq {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (bankAll : List Wire) (P : BasisState → Prop)
    (ws : List (CoinApproxWindow y read)) (cs : List (List Bool))
    (hcs : List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) cs ws)
    (hinv : IdealBasisInv y read bankAll ws P)
    (start : Nat) (history : Fin start → Bool) (prior : List (Fin start))
    (restLens : List Nat) (restGood : BasisState → List (List Bool) → Prop)
    (physTerm : List Bool → List Bool → List (AugState →ₗ[ℂ] State))
    (idealTerm : List Bool → List (AugState →ₗ[ℂ] State))
    (hterm_eq : ∀ h tag Φ,
      (∀ x ∈ Φ.support, P x.1 ∧ restGood x.1 x.2 ∧ List.Forall₂ (fun b k => b.length = k) x.2 restLens) →
      augBornMass (physTerm h tag) (liftState (Prep y) Φ) = augBornMass (idealTerm tag) Φ)
    (Φ : AugState)
    (hΦ : ∀ x ∈ Φ.support, P x.1 ∧ GoodTraj restGood ws cs x.1 x.2 ∧
      List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun w => w.model.physical.wires.length) ++ restLens)) :
    augBornMass (defAxis ws cs start history prior physTerm) (liftState (Prep y) Φ) =
      augBornMass (defIdealAxis ws (prior.map history) idealTerm) Φ := by
  induction ws generalizing cs start history prior physTerm Φ with
  | nil =>
    cases cs with
    | nil => simpa [defAxis, defIdealAxis] using hterm_eq [] (prior.map history) Φ hΦ
    | cons _ _ => cases hcs
  | cons w ws ih =>
    cases cs with
    | nil => cases hcs
    | cons c cs =>
      cases hcs with
      | cons hc hcs' =>
        have hsub_w : w.model.physical.wires.reverse ⊆ bankAll := hinv.sub_bank w List.mem_cons_self
        have hy_nw : y ∉ w.model.physical.wires.reverse := fun hm => w.noY (List.mem_reverse.mp hm)
        let Φ₁ := loadBank w.model.physical.wires.reverse Φ
        have hΦ₁_mem : ∀ x ∈ Φ₁.support,
            (∃ s b, P s ∧ b.length = w.model.physical.wires.length ∧ x.1 = phaseWordState w.model.physical.wires.reverse b s ∧
              w.goodDet x.1 ∧ w.goodCoin c x.1 ∧ GoodTraj restGood ws cs (fourierClear w.model.physical.wires (w.core_update x.1)) x.2) ∧
            List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun v => v.model.physical.wires.length) ++ restLens) := by
          intro x hx
          obtain ⟨z, hz, hfz⟩ := loadBank_support _ Φ x hx
          obtain ⟨hPz, hgz, hfl⟩ := hΦ z hz
          cases hzb : z.2 with
          | nil => rw [hzb] at hfl; cases hfl
          | cons b rest =>
            rw [hzb] at hfl hgz
            cases hfl with
            | cons hl htl =>
              simp only [loadBankFun, hzb] at hfz; rw [← hfz]
              exact ⟨⟨z.1, b, hPz, hl, rfl, hgz.1, hgz.2.1, hgz.2.2⟩, htl⟩
        have hΦ₁_y : ∀ x ∈ Φ₁.support, x.1 y = false := fun x hx => by
          obtain ⟨⟨s, b, hPs, _, hEq, _⟩, _⟩ := hΦ₁_mem x hx
          rw [hEq, phaseWordState_frame _ b s y hy_nw]; exact hinv.clean_y s hPs
        have hΦ₁_coin : ∀ x ∈ Φ₁.support, x.1 w.coinWire = false := fun x hx => by
          obtain ⟨⟨s, b, hPs, _, hEq, _⟩, _⟩ := hΦ₁_mem x hx
          have hnc : w.coinWire ∉ w.model.physical.wires.reverse := fun hm =>
            hinv.coin_not_bank w List.mem_cons_self (hsub_w hm)
          rw [hEq, phaseWordState_frame _ b s w.coinWire hnc]; exact hinv.clean_coin w List.mem_cons_self s hPs
        have hload_eq : loadBank w.catPhys.wires.reverse (liftState (Prep y) Φ) = liftState (Prep y) Φ₁ := by
          rw [w.wires_eq]; exact loadBank_liftPrep_comm y _ hy_nw Φ
        have hpre_eq : liftState (preBridge y w) (liftState (Prep y) Φ₁) = liftState (Prep y) Φ₁ := by
          ext ⟨u, bs⟩; rw [← sliceOf_apply bs _ u, ← sliceOf_apply bs _ u, sliceOf_liftState, sliceOf_liftState]
          have hsy : SupportedOn (fun t => t y = false) (sliceOf bs Φ₁) := fun t ht =>
            hΦ₁_y (t, bs) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply]))
          rw [preBridge_prep y w _ hsy]
        have hxreset_eq (b0 : Bool) :
            liftState (xResetKraus w.coinWire b0) (liftState (Prep y) Φ₁) =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • liftState (Prep y) Φ₁ := by
          ext ⟨u, bs⟩; rw [← sliceOf_apply bs _ u, Finsupp.smul_apply, ← sliceOf_apply bs _ u,
            sliceOf_liftState, sliceOf_liftState]
          have hsc : SupportedOn (fun t => t w.coinWire = false) (Prep y (sliceOf bs Φ₁)) := by
            refine Support.linear (fun t => t w.coinWire = false) (fun t => t w.coinWire = false)
              (Quantum.run (Catalyst.prepare y)) (fun t ht => ?_) (sliceOf bs Φ₁)
              (fun t ht => hΦ₁_coin (t, bs) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply])))
            exact Schedule26Bridge.circuit_preserves_pred (Catalyst.prepare y) (fun s => s w.coinWire = false)
              (fun _ v _ hv hu => by
                have hvy : v = y := by
                  simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
                    List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl <;> rfl
                subst hvy; simp [upd, w.coinWire_ne_y, hu]) t ht
          rw [xResetKraus_on_clean w.coinWire b0 _ hsc]; rfl
        have hstep_b0 (b0 : Bool) :
            augBornMass
              ((((w.detCore start).instantiate read (Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c))).run).flatMap fun dBr =>
                let h₁ := Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)
                (fourierOutcomes w.catPhys.wires.length).flatMap fun bits =>
                  let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
                  let stepMap : AugState →ₗ[ℂ] AugState :=
                    (liftState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits)).comp
                      ((liftState dBr.kraus).comp
                        ((liftState (xResetKraus w.coinWire b0)).comp
                          ((liftState (preBridge y w)).comp (loadBank w.catPhys.wires.reverse))))
                  (defAxis ws cs _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                    (fun hRest tag => physTerm ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag)).map
                      (fun K => K.comp stepMap))
              (liftState (Prep y) Φ) =
            ((1 : ℝ) / 2) * augBornMass (defIdealAxis (w :: ws) (prior.map history) idealTerm) Φ := by
          obtain ⟨zs, hal, hzsum⟩ := w.detCoherent start history b0 c hc
          rw [augBornMass_flatMap]
          have hfor : ∀ (ds : List InstrumentBranch) (zs' : List ℂ),
              List.Forall₂ (fun dBr z =>
                dBr.history.length = w.detLen ∧
                ∀ t, (w.goodDet t ∧ w.goodCoin c t) → dBr.kraus (Prep y (ket t)) = z • Prep y (w.core_ideal (ket t))) ds zs' →
              (ds.map (fun dBr =>
                let h₁ := Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)
                augBornMass ((fourierOutcomes w.catPhys.wires.length).flatMap fun bits =>
                  let h₂ := Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length) h₁ bits
                  let stepMap : AugState →ₗ[ℂ] AugState :=
                    (liftState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits)).comp
                      ((liftState dBr.kraus).comp
                        ((liftState (xResetKraus w.coinWire b0)).comp
                          ((liftState (preBridge y w)).comp (loadBank w.catPhys.wires.reverse))))
                  (defAxis ws cs _ h₂ (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                    (fun hRest tag => physTerm ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag)).map
                      (fun K => K.comp stepMap)) (liftState (Prep y) Φ))).sum =
              (zs'.map Complex.normSq).sum * (((1 : ℝ) / 2) * augBornMass (defIdealAxis (w :: ws) (prior.map history) idealTerm) Φ) := by
            intro ds zs' hal'
            induction hal' with
            | nil => simp
            | cons hhd htl ihd =>
              rename_i dBr z ds' zs''
              simp only [List.map_cons, List.sum_cons, ihd, add_mul]; congr 1
              rw [augBornMass_flatMap]
              have hdBr_eq : liftState dBr.kraus (liftState (Prep y) Φ₁) = z • liftState (Prep y) (liftState w.core_ideal Φ₁) := by
                ext ⟨u, bs⟩; rw [← sliceOf_apply bs _ u, Finsupp.smul_apply, ← sliceOf_apply bs _ u,
                  sliceOf_liftState, sliceOf_liftState, sliceOf_liftState, sliceOf_liftState]
                have hsup : SupportedOn (fun t => w.goodDet t ∧ w.goodCoin c t) (sliceOf bs Φ₁) := fun t ht => by
                  obtain ⟨⟨_, _, _, _, _, hgd, hgc, _⟩, _⟩ := hΦ₁_mem (t, bs) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply]))
                  exact ⟨hgd, hgc⟩
                have hact := catBranch_on_supported hhd.2 (sliceOf bs Φ₁) hsup
                rw [hact]; rfl
              have hclen : c.length = w.coinLen := (fourierOutcomes_mem _ _).mp hc
              have hblen : ((b0 :: c) ++ dBr.history).length = w.catPhys.count := by
                simp only [List.length_append, List.length_cons, hclen, hhd.1]; have := w.count_eq; omega
              have hbits_eq (bits : List Bool) (hbits : bits ∈ fourierOutcomes w.catPhys.wires.length) :
                  augBornMass
                    ((defAxis ws cs _
                      (Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length)
                        (Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)) bits)
                      (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                      (fun hRest tag => physTerm ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag)).map
                        (fun K => K.comp
                          ((liftState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits)).comp
                            ((liftState dBr.kraus).comp
                              ((liftState (xResetKraus w.coinWire b0)).comp
                                ((liftState (preBridge y w)).comp (loadBank w.catPhys.wires.reverse)))))))
                    (liftState (Prep y) Φ) =
                  Complex.normSq z * ((1 : ℝ) / 2) *
                    augBornMass
                      ((defIdealAxis ws (bits.reverse ++ prior.map history) idealTerm).map
                        (fun K => K.comp
                          ((liftState (fourierBranch .inverse w.model.physical.wires (prior.map history) bits)).comp
                            ((liftState w.core_ideal).comp (loadBank w.model.physical.wires.reverse))))) Φ := by
                rw [augBornMass_map_comp, augBornMass_map_comp]
                simp only [LinearMap.comp_apply, hload_eq, hpre_eq, hxreset_eq, map_smul, hdBr_eq]
                have hcf : liftState (compileFourierBranch y .inverse w.catPhys.wires (prior.map history) bits)
                    (liftState (Prep y) (liftState w.core_ideal Φ₁)) =
                    liftState (Prep y) (liftState (fourierBranch .inverse w.model.physical.wires (prior.map history) bits) (liftState w.core_ideal Φ₁)) := by
                  ext ⟨u, bs⟩; rw [← sliceOf_apply bs _ u, ← sliceOf_apply bs _ u,
                    sliceOf_liftState, sliceOf_liftState, sliceOf_liftState, sliceOf_liftState, sliceOf_liftState, sliceOf_liftState]
                  have hiy : SupportedOn (fun t => t y = false) (w.core_ideal (sliceOf bs Φ₁)) :=
                    w.core_idealY _ (fun t ht => hΦ₁_y (t, bs) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply])))
                  rw [w.wires_eq, (compileFourierBranch_prep y .inverse w.model.physical.wires w.noY (prior.map history) bits _ hiy).1]
                rw [hcf, smul_comm, augBornMass_smul, augBornMass_smul,
                  show Complex.normSq (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 : ℝ) / 2 by
                    simpa using sqrt2_inv_pow_normSq 1]
                have hnp : (nextPrior w.catPhys.count w.catPhys.wires.length prior).map
                    (Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length)
                      (Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)) bits) =
                    bits.reverse ++ prior.map history :=
                  nextPrior_map _ _ _ _ _ _ hblen ((fourierOutcomes_mem _ _).mp hbits)
                let Φ_next := liftState (fourierBranch .inverse w.model.physical.wires (prior.map history) bits) (liftState w.core_ideal Φ₁)
                have hΦ_next : ∀ x ∈ Φ_next.support, P x.1 ∧ GoodTraj restGood ws cs x.1 x.2 ∧
                    List.Forall₂ (fun b k => b.length = k) x.2 (ws.map (fun v => v.model.physical.wires.length) ++ restLens) := by
                  intro x hx
                  let Rtail : List (List Bool) → Prop :=
                    fun bs => List.Forall₂ (fun b k => b.length = k) bs (ws.map (fun v => v.model.physical.wires.length) ++ restLens)
                  have htail := liftState_preserves_tail Rtail _ (liftState w.core_ideal Φ₁)
                    (liftState_preserves_tail Rtail _ Φ₁ (fun z hz => (hΦ₁_mem z hz).2)) x hx
                  have hfb : SupportedOn (fun u => P u ∧ GoodTraj restGood ws cs u x.2)
                      (((fourierBranch .inverse w.model.physical.wires (prior.map history) bits).comp w.core_ideal) (sliceOf x.2 Φ₁)) := by
                    refine Support.linear _ _ ((fourierBranch .inverse w.model.physical.wires (prior.map history) bits).comp w.core_ideal) (fun u hu => ?_) (sliceOf x.2 Φ₁) (fun u hu =>
                      (hΦ₁_mem (u, x.2) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply]))).1)
                    obtain ⟨s, b, hPs, hbl, rfl, _, _, hgt⟩ := hu
                    simp only [LinearMap.comp_apply]
                    rw [w.core_ideal_eq, Mixed.lmap_ket', fourierBranch_ket]
                    exact Support.smul _ (supportedOn_ket _ _ ⟨hinv.clear_pres w List.mem_cons_self s b hPs hbl, hgt⟩)
                  have hne : sliceOf x.2 Φ_next x.1 ≠ 0 := by rw [sliceOf_apply]; exact Finsupp.mem_support_iff.mp hx
                  rw [sliceOf_liftState, sliceOf_liftState] at hne
                  exact ⟨(hfb x.1 hne).1, (hfb x.1 hne).2, htail⟩
                have hinv' : IdealBasisInv y read bankAll ws P :=
                  ⟨hinv.clean_bank, hinv.clean_y, fun v hv => hinv.clean_coin v (List.mem_cons_of_mem _ hv),
                   fun v hv => hinv.sub_bank v (List.mem_cons_of_mem _ hv),
                   fun v hv => hinv.coin_not_bank v (List.mem_cons_of_mem _ hv),
                   fun v hv => hinv.inj_update v (List.mem_cons_of_mem _ hv),
                   fun v hv => hinv.clear_pres v (List.mem_cons_of_mem _ hv)⟩
                have hih := ih cs hcs' hinv' (start + w.catPhys.count + w.catPhys.wires.length)
                  (Single.historyAfter (start + w.catPhys.count + w.catPhys.wires.length)
                    (Single.historyAfter (start + w.catPhys.count) history ((b0 :: c) ++ dBr.history)) bits)
                  (nextPrior w.catPhys.count w.catPhys.wires.length prior)
                  (fun hRest tag => physTerm ((b0 :: c) ++ dBr.history ++ bits ++ hRest) tag)
                  (fun _ _ => hterm_eq _ _) Φ_next hΦ_next
                rw [hnp] at hih
                rw [hih]; ring
              rw [List.map_congr_left hbits_eq, list_sum_map_mul_left, w.wires_eq]
              conv_rhs => unfold defIdealAxis
              rw [augBornMass_flatMap]; ring
          have hal_len : List.Forall₂ (fun dBr z =>
              dBr.history.length = w.detLen ∧
              ∀ t, (w.goodDet t ∧ w.goodCoin c t) → dBr.kraus (Prep y (ket t)) = z • Prep y (w.core_ideal (ket t)))
              (((w.detCore start).instantiate read (Single.historyAfter (start + (w.coinLen + 1)) history (b0 :: c))).run) zs := by
            have hmem := List.forall₂_iff_get.mp hal
            refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ⟨?_, hmem.2 idx h1 h2⟩⟩
            have hl := straight_history_length (w.detCore start) read _ _ (List.get_mem _ ⟨idx, h1⟩)
            omega
          have hf := hfor _ zs hal_len
          rw [hzsum, one_mul] at hf
          exact hf
        conv_lhs => unfold defAxis
        rw [augBornMass_flatMap]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hstep_b0 false, hstep_b0 true]
        ring

/-- State-weighted Born mass `∑ s ∈ χ.support, f s * ‖χ s‖²`. -/
def weightedMass (f : BasisState → ℝ) (χ : State) : ℝ :=
  ∑ s ∈ χ.support, f s * Complex.normSq (χ s)

theorem weightedMass_nonneg (f : BasisState → ℝ) (hf : ∀ s, 0 ≤ f s) (χ : State) :
    0 ≤ weightedMass f χ :=
  Finset.sum_nonneg (fun s _ => mul_nonneg (hf s) (Complex.normSq_nonneg _))

theorem weightedMass_smul (f : BasisState → ℝ) (α : ℂ) (χ : State) :
    weightedMass f (α • χ) = Complex.normSq α * weightedMass f χ := by
  unfold weightedMass
  by_cases hα : α = 0
  · subst hα; simp
  · have hsup : (α • χ).support = χ.support := by
      ext s; simp [Finsupp.mem_support_iff, hα]
    rw [hsup, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [Finsupp.smul_apply, smul_eq_mul, map_mul]; ring

/-- Linear sum of per-window bad mass along a `CoinApproxWindow` list (NO `sqrt` inside the sum!). -/
def trajBadSum {n : Nat} {y : Wire} {read : ConstantBit n → Bool} :
    List (CoinApproxWindow y read) → State → ℝ
  | [], _ => 0
  | w :: ws, ψ =>
      let χ := Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) ψ)
      (normSq (restrictState (fun s => ¬ w.goodDet s) χ) + weightedMass w.coinBadFrac χ) +
      ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
        ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
          Complex.normSq (w.wpre (boolWordToNat b)) *
            trajBadSum ws (Finsupp.lmapDomain ℂ ℂ (fun s =>
              fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) ψ))).sum

theorem trajBadSum_nonneg {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (ψ : State) : 0 ≤ trajBadSum ws ψ := by
  induction ws generalizing ψ with
  | nil => exact le_rfl
  | cons w ws ih =>
    unfold trajBadSum
    refine add_nonneg (add_nonneg (ApproximatePhase34.mass_nonneg _) (weightedMass_nonneg w.coinBadFrac w.coinBadFrac_nn _)) ?_
    apply mul_nonneg (by positivity)
    apply List.sum_nonneg; intro r hr; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (Complex.normSq_nonneg _) (ih _)

theorem trajBadSum_smul {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (ws : List (CoinApproxWindow y read)) (α : ℂ) (ψ : State) :
    trajBadSum ws (α • ψ) = Complex.normSq α * trajBadSum ws ψ := by
  induction ws generalizing ψ with
  | nil => simp [trajBadSum]
  | cons w ws ih =>
    simp only [trajBadSum, map_smul, restrictState_map_smul, normSq_smul, weightedMass_smul, ih]
    rw [mul_add, mul_add]; congr 1
    · rw [← mul_assoc, mul_comm (Complex.normSq α), mul_assoc]; congr 1
      rw [← list_sum_map_mul_left]; apply congrArg List.sum; apply List.map_congr_left; intro b _; ring

private theorem coinAvg_badMass_le (coinLen : Nat) (goodDet : BasisState → Prop)
    (goodCoin : List Bool → BasisState → Prop) (coinBadFrac : BasisState → ℝ) (hnn : ∀ s, 0 ≤ coinBadFrac s)
    (havg : ∀ s, goodDet s →
      ((fourierOutcomes coinLen).map (fun c => if goodCoin c s then (0 : ℝ) else 1)).sum ≤
        (2 ^ coinLen : ℝ) * coinBadFrac s)
    (χ : State) :
    ((1 : ℝ) / (2 : ℝ) ^ coinLen) *
      ((fourierOutcomes coinLen).map (fun c =>
        normSq (restrictState (fun s => ¬ (goodDet s ∧ goodCoin c s)) χ))).sum ≤
      normSq (restrictState (fun s => ¬ goodDet s) χ) + weightedMass coinBadFrac χ := by
  classical
  have hnorm_sum (P : BasisState → Prop) [DecidablePred P] :
      normSq (restrictState P χ) = ∑ s ∈ χ.support, if P s then Complex.normSq (χ s) else 0 := by
    have hsub : (restrictState P χ).support ⊆ χ.support := by
      intro s hs; have hne := Finsupp.mem_support_iff.mp hs
      rw [restrictState_apply] at hne; split_ifs at hne
      · exact Finsupp.mem_support_iff.mpr hne
      · exact absurd rfl hne
    rw [ApproximatePhase34.mass_on (restrictState P χ) χ.support hsub]
    apply Finset.sum_congr rfl; intro s _
    rw [restrictState_apply]; split_ifs <;> simp
  have hswap : ∀ (cs : List (List Bool)) (f : List Bool → BasisState → ℝ),
      (cs.map (fun c => ∑ s ∈ χ.support, f c s)).sum =
      ∑ s ∈ χ.support, (cs.map (fun c => f c s)).sum := by
    intro cs f; induction cs with
    | nil => simp
    | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have h1 : ((fourierOutcomes coinLen).map (fun c =>
      normSq (restrictState (fun s => ¬ (goodDet s ∧ goodCoin c s)) χ))).sum =
      ∑ s ∈ χ.support, ((fourierOutcomes coinLen).map (fun c =>
        if ¬ (goodDet s ∧ goodCoin c s) then Complex.normSq (χ s) else 0)).sum := by
    rw [← hswap]
    apply congrArg List.sum; apply List.map_congr_left; intro c _
    exact hnorm_sum (fun s => ¬ (goodDet s ∧ goodCoin c s))
  rw [h1, hnorm_sum (fun s => ¬ goodDet s), weightedMass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro s _
  have hper_s : ((fourierOutcomes coinLen).map (fun c =>
      if ¬ (goodDet s ∧ goodCoin c s) then Complex.normSq (χ s) else 0)).sum ≤
      (2 : ℝ) ^ coinLen * ((if ¬ goodDet s then Complex.normSq (χ s) else 0) + coinBadFrac s * Complex.normSq (χ s)) := by
    by_cases hd : goodDet s
    · simp only [hd, true_and, not_true_eq_false, ↓reduceIte, zero_add]
      have hfac : ((fourierOutcomes coinLen).map (fun c =>
          if ¬ goodCoin c s then Complex.normSq (χ s) else 0)).sum =
          ((fourierOutcomes coinLen).map (fun c => if goodCoin c s then (0 : ℝ) else 1)).sum * Complex.normSq (χ s) := by
        clear havg
        induction fourierOutcomes coinLen with
        | nil => simp
        | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          by_cases hc : goodCoin c s <;> simp [hc, add_mul]
      rw [hfac, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (havg s hd) (Complex.normSq_nonneg _)
    · simp only [hd, false_and, not_false_eq_true, ↓reduceIte]
      have hconst : ((fourierOutcomes coinLen).map (fun _ => Complex.normSq (χ s))).sum =
          (2 : ℝ) ^ coinLen * Complex.normSq (χ s) := by
        have hrep : (fourierOutcomes coinLen).map (fun _ => Complex.normSq (χ s)) =
            List.replicate (fourierOutcomes coinLen).length (Complex.normSq (χ s)) := by simp [List.map_const']
        rw [hrep, List.sum_replicate, nsmul_eq_mul, fourierOutcomes_length_eq]; push_cast; rfl
      rw [hconst]
      have hterm_nn : 0 ≤ coinBadFrac s * Complex.normSq (χ s) := mul_nonneg (hnn s) (Complex.normSq_nonneg (χ s))
      nlinarith [Complex.normSq_nonneg (χ s), show (0 : ℝ) ≤ (2 : ℝ) ^ coinLen by positivity]
  have h2 := mul_le_mul_of_nonneg_left hper_s (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ coinLen)
  refine h2.trans_eq ?_
  have hp : (2 : ℝ) ^ coinLen ≠ 0 := by positivity
  field_simp [hp]

private theorem avgCoins_badTraj_ket_le {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (bankAll : List Wire) (P : BasisState → Prop)
    (ws : List (CoinApproxWindow y read)) (hinv : IdealBasisInv y read bankAll ws P)
    (s : BasisState) (hPs : P s) :
    avgCoins ws (fun cs =>
      augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2) (embedAxis ws (ofState (ket s))))) ≤
      trajBadSum ws (ket s) := by
  induction ws generalizing s with
  | nil =>
    simp [avgCoins, GoodTraj, augNormSq_restrict_eq, trajBadSum]
  | cons w ws ih =>
    have hnd_w : w.model.physical.wires.reverse.Nodup := List.nodup_reverse.mpr w.model.nodup
    have hsub_w : w.model.physical.wires.reverse ⊆ bankAll := hinv.sub_bank w List.mem_cons_self
    have hcl_s : Clean w.model.physical.wires.reverse s := fun q hq => hinv.clean_bank s hPs q (hsub_w hq)
    have hinv' : IdealBasisInv y read bankAll ws P :=
      ⟨hinv.clean_bank, hinv.clean_y, fun v hv => hinv.clean_coin v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.sub_bank v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.coin_not_bank v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.inj_update v (List.mem_cons_of_mem _ hv),
       fun v hv => hinv.clear_pres v (List.mem_cons_of_mem _ hv)⟩
    have htail_norm : ∀ (u : BasisState), P u → augNormSq (embedAxis ws (ofState (ket u))) ≤ 1 := by
      intro u hPu
      clear hinv ih s hPs hcl_s hnd_w hsub_w
      induction ws generalizing u with
      | nil =>
        simp only [embedAxis, LinearMap.id_coe, id_eq, ofState_ket, augNormSq, augKet]
        rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]; norm_num
      | cons v vs ihv =>
        have hsub_v : v.model.physical.wires.reverse ⊆ bankAll := hinv'.sub_bank v List.mem_cons_self
        have hnd_v : v.model.physical.wires.reverse.Nodup := List.nodup_reverse.mpr v.model.nodup
        have hinv'' : IdealBasisInv y read bankAll vs P :=
          ⟨hinv'.clean_bank, hinv'.clean_y, fun z hz => hinv'.clean_coin z (List.mem_cons_of_mem _ hz),
           fun z hz => hinv'.sub_bank z (List.mem_cons_of_mem _ hz),
           fun z hz => hinv'.coin_not_bank z (List.mem_cons_of_mem _ hz),
           fun z hz => hinv'.inj_update z (List.mem_cons_of_mem _ hz),
           fun z hz => hinv'.clear_pres z (List.mem_cons_of_mem _ hz)⟩
        have hsup := embedAxis_support (v :: vs) P List.nil (ofState (ket u)) (by
          intro x hx; rw [ofState_ket] at hx
          have : x = (u, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
          subst this; exact ⟨hPu, .nil⟩)
        have hload_n : augNormSq (loadBank v.model.physical.wires.reverse (embedAxis (v :: vs) (ofState (ket u)))) =
            augNormSq (embedAxis (v :: vs) (ofState (ket u))) :=
          loadBank_normSq _ hnd_v _ (fun x hx => by
            obtain ⟨hPx, hfl⟩ := hsup x hx
            cases hbs : x.2 with
            | nil => rw [hbs] at hfl; cases hfl
            | cons b rest =>
              rw [hbs] at hfl; cases hfl with
              | cons hl _ => exact ⟨fun q hq => hinv'.clean_bank x.1 hPx q (hsub_v hq), b, rest, rfl, by simpa using hl⟩)
        have hsup_vs : ∀ x ∈ (embedAxis vs (ofState (ket u))).support, Clean v.model.physical.wires.reverse x.1 := fun x hx q hq => by
          have := (embedAxis_support vs P List.nil (ofState (ket u)) (by
            intro z hz; rw [ofState_ket] at hz
            have : z = (u, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
            subst this; exact ⟨hPu, .nil⟩) x hx).1
          exact hinv'.clean_bank x.1 this q (hsub_v hq)
        rw [← hload_n, embedAxis, LinearMap.comp_apply, loadBank_embedWin v _ hsup_vs]
        have hH_wf : CircuitWellFormed (v.model.physical.wires.reverse.map Gate.H) := by
          intro g hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; trivial
        rw [liftState_normSq_of_iso _ (fun φ => by
          simp only [LinearMap.comp_apply, Quantum.normSq_run v.pre v.pre_wf, Quantum.normSq_run _ hH_wf])]
        exact ihv hinv'' u hPu
    have hcoeff_indep : ∀ (us : List (CoinApproxWindow y read)) (u₁ u₂ : BasisState) (rest : List (List Bool)),
        embedAxis us (ofState (ket u₁)) (u₁, rest) = embedAxis us (ofState (ket u₂)) (u₂, rest) := by
      intro us; induction us with
      | nil => intro u₁ u₂ rest; simp [embedAxis, ofState_ket, augKet, Finsupp.single_apply]
      | cons u us ihu =>
        intro u₁ u₂ rest
        cases rest with
        | nil =>
          have h0 (v : BasisState) : embedAxis (u :: us) (ofState (ket v)) (v, List.nil) = 0 := by
            by_contra hne
            have hmem : (v, (List.nil : List (List Bool))) ∈ (embedAxis (u :: us) (ofState (ket v))).support :=
              Finsupp.mem_support_iff.mpr hne
            have hfl := (embedAxis_support (u :: us) (fun _ => True) List.nil (ofState (ket v)) (by
              intro x hx; rw [ofState_ket] at hx
              have : x = (v, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
              subst this; exact ⟨trivial, .nil⟩) _ hmem).2
            cases hfl
          rw [h0 u₁, h0 u₂]
        | cons b rest =>
          have hval (v : BasisState) : embedAxis (u :: us) (ofState (ket v)) (v, b :: rest) =
              (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ u.model.physical.wires.length) *
                (if b ∈ fourierOutcomes u.model.physical.wires.length then u.wpre (boolWordToNat b) else 0)) *
                embedAxis us (ofState (ket v)) (v, rest) := by
            have hsup_v : ∀ x ∈ (embedAxis us (ofState (ket v))).support, x.1 = v := fun x hx =>
              (embedAxis_support us (fun z => z = v) List.nil (ofState (ket v)) (by
                intro z hz; rw [ofState_ket] at hz
                have : z = (v, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
                subst this; exact ⟨rfl, .nil⟩) x hx).1
            have heval (Ψ : AugState) (hΨ : ∀ x ∈ Ψ.support, x.1 = v) :
                embedWin u.model.physical.wires.reverse u.wpre Ψ (v, b :: rest) =
                  (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ u.model.physical.wires.length) *
                    (if b ∈ fourierOutcomes u.model.physical.wires.length then u.wpre (boolWordToNat b) else 0)) *
                    Ψ (v, rest) := by
              induction Ψ using Finsupp.induction with
              | zero => simp
              | single_add z c g hzg hc ihg =>
                have hzv : z.1 = v := hΨ z (by
                  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.notMem_support_iff.mp hzg, add_zero]; exact hc)
                have hg : ∀ x ∈ g.support, x.1 = v := fun x hx => by
                  have hne : x ≠ z := fun e => hzg (e ▸ hx)
                  apply hΨ x; rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
                  exact Finsupp.mem_support_iff.mp hx
                have hsingle : Finsupp.single z c = c • augKet z.1 z.2 := by ext u'; simp [augKet]
                rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ihg hg, mul_add]; congr 1
                rw [hsingle, map_smul, embedWin_augKet, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
                  Finsupp.smul_apply, smul_eq_mul, List.length_reverse]
                have hsum_eval : ∀ (l : List (List Bool)), l.Nodup →
                    ((l.map (fun b' => u.wpre (boolWordToNat b') • augKet z.1 (b' :: z.2))).sum) (v, b :: rest) =
                      if b ∈ l ∧ z.2 = rest then u.wpre (boolWordToNat b) else 0 := by
                  intro l; induction l with
                  | nil => intro _; simp
                  | cons b' bs' ihb =>
                    intro hndl
                    obtain ⟨hb'_n, hnd_bs⟩ := List.nodup_cons.mp hndl
                    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ihb hnd_bs]
                    by_cases hbb : b' = b
                    · subst hbb
                      have hnb : ¬ (b' ∈ bs' ∧ z.2 = rest) := fun h => hb'_n h.1
                      rw [if_neg hnb, add_zero]
                      by_cases hr : z.2 = rest
                      · subst hr; rw [if_pos ⟨List.mem_cons_self, rfl⟩, hzv]; simp [augKet]
                      · rw [if_neg (fun h => hr h.2)]
                        have hne : (v, b' :: rest) ≠ (z.1, b' :: z.2) := fun h => hr (List.cons.inj (Prod.mk.inj h).2).2.symm
                        simp [augKet, Finsupp.single_eq_of_ne hne]
                    · have hne : (v, b :: rest) ≠ (z.1, b' :: z.2) := fun h => hbb (List.cons.inj (Prod.mk.inj h).2).1.symm
                      simp only [augKet, Finsupp.single_eq_of_ne hne, mul_zero, zero_add, List.mem_cons, Ne.symm hbb, false_or]
                rw [hsum_eval _ (fourierOutcomes_nodup _)]
                by_cases hr : z.2 = rest
                · subst hr; rw [hzv]; simp only [augKet, Finsupp.single_eq_same, mul_one, and_true]; ring
                · have hne : (v, rest) ≠ (z.1, z.2) := fun h => hr (Prod.mk.inj h).2.symm
                  simp [hr, augKet, Finsupp.single_eq_of_ne hne]
            exact heval _ hsup_v
          rw [hval u₁, hval u₂, ihu u₁ u₂ rest]
    have hsplit_c (c : List Bool) (cs : List (List Bool)) :
        augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (w :: ws) (c :: cs) x.1 x.2) (embedAxis (w :: ws) (ofState (ket s)))) ≤
        normSq (restrictState (fun t => ¬ (w.goodDet t ∧ w.goodCoin c t)) (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (ket s)))) +
        ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
          ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            Complex.normSq (w.wpre (boolWordToNat b)) *
              augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
                (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))))))))).sum := by
      classical
      let R := (embedAxis ws (ofState (ket s))).support.image Prod.snd
      let F := (fourierOutcomes w.model.physical.wires.length).toFinset
      let T := (F ×ˢ R).image (fun p : List Bool × List (List Bool) => (s, p.1 :: p.2))
      have hsup_sub : (embedAxis (w :: ws) (ofState (ket s))).support ⊆ T := by
        intro x hx
        have hx1 : x.1 = s := (embedAxis_support (w :: ws) (fun u => u = s) List.nil (ofState (ket s)) (by
          intro z hz; rw [ofState_ket] at hz
          have : z = (s, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
          subst this; exact ⟨rfl, .nil⟩) x hx).1
        have hfl := (embedAxis_support (w :: ws) (fun _ => True) List.nil (ofState (ket s)) (by
          intro z hz; rw [ofState_ket] at hz
          have : z = (s, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
          subst this; exact ⟨trivial, .nil⟩) x hx).2
        cases hbs : x.2 with
        | nil => rw [hbs] at hfl; cases hfl
        | cons b rest =>
          rw [hbs] at hfl; cases hfl with
          | cons hbl _ =>
            have hbF : b ∈ F := List.mem_toFinset.mpr ((fourierOutcomes_mem _ b).mpr hbl)
            have hrest_mem : rest ∈ R := by
              apply Finset.mem_image.mpr; refine ⟨(s, rest), ?_, rfl⟩
              by_contra hnot
              have h0 : embedAxis ws (ofState (ket s)) (s, rest) = 0 := Finsupp.notMem_support_iff.mp hnot
              have hne : embedAxis (w :: ws) (ofState (ket s)) (s, b :: rest) ≠ 0 := by
                have hx_eq : x = (s, b :: rest) := Prod.ext hx1 hbs
                rw [← hx_eq]; exact Finsupp.mem_support_iff.mp hx
              have hsup_s : ∀ z ∈ (embedAxis ws (ofState (ket s))).support, z.1 = s := fun z hz =>
                (embedAxis_support ws (fun u => u = s) List.nil (ofState (ket s)) (by
                  intro a ha; rw [ofState_ket] at ha
                  have : a = (s, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
                  subst this; exact ⟨rfl, .nil⟩) z hz).1
              have hzero : ∀ (Ψ : AugState), (∀ z ∈ Ψ.support, z.1 = s) → Ψ (s, rest) = 0 →
                  embedWin w.model.physical.wires.reverse w.wpre Ψ (s, b :: rest) = 0 := by
                intro Ψ; induction Ψ using Finsupp.induction with
                | zero => intros; simp
                | single_add z α g hzg hα ihg =>
                  intro hΨ hΨ0
                  have hzs : z.1 = s := hΨ z (by
                    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                      Finsupp.notMem_support_iff.mp hzg, add_zero]; exact hα)
                  have hne_z : (s, rest) ≠ z := by
                    intro he; subst he
                    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hzg, add_zero] at hΨ0
                    exact hα hΨ0
                  have hne_r : z.2 ≠ rest := fun hr => hne_z (Prod.ext hzs.symm hr.symm)
                  have hg0 : g (s, rest) = 0 := by
                    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne_z, zero_add] at hΨ0
                  have hg_s : ∀ u ∈ g.support, u.1 = s := fun u hu => by
                    have hne' : u ≠ z := fun e => hzg (e ▸ hu)
                    apply hΨ u; rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne', zero_add]
                    exact Finsupp.mem_support_iff.mp hu
                  rw [map_add, Finsupp.add_apply, ihg hg_s hg0, add_zero]
                  have hsingle : Finsupp.single z α = α • augKet z.1 z.2 := by ext u'; simp [augKet]
                  rw [hsingle, map_smul, embedWin_augKet, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
                  have hsum0 : ∀ (l : List (List Bool)),
                      ((l.map (fun b' => w.wpre (boolWordToNat b') • augKet z.1 (b' :: z.2))).sum) (s, b :: rest) = 0 := by
                    intro l; induction l with
                    | nil => simp
                    | cons b' bs' ihl =>
                      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ihl, add_zero]
                      have hne2 : (s, b :: rest) ≠ (z.1, b' :: z.2) := fun h => hne_r (List.cons.inj (Prod.mk.inj h).2).2.symm
                      simp [augKet, Finsupp.single_eq_of_ne hne2]
                  rw [hsum0, mul_zero, mul_zero]
              exact hne (hzero _ hsup_s h0)
            exact Finset.mem_image.mpr ⟨(b, rest), Finset.mem_product.mpr ⟨hbF, hrest_mem⟩, Prod.ext hx1.symm hbs.symm⟩
      have hval_br (b : List Bool) (hb : b ∈ fourierOutcomes w.model.physical.wires.length) (rest : List (List Bool)) :
          Complex.normSq (embedAxis (w :: ws) (ofState (ket s)) (s, b :: rest)) =
            ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
              Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) := by
        have hsup_s : ∀ z ∈ (embedAxis ws (ofState (ket s))).support, z.1 = s := fun z hz =>
          (embedAxis_support ws (fun u => u = s) List.nil (ofState (ket s)) (by
            intro a ha; rw [ofState_ket] at ha
            have : a = (s, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
            subst this; exact ⟨rfl, .nil⟩) z hz).1
        have heval : embedWin w.model.physical.wires.reverse w.wpre (embedAxis ws (ofState (ket s))) (s, b :: rest) =
            (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ w.model.physical.wires.length) * w.wpre (boolWordToNat b)) *
              embedAxis ws (ofState (ket s)) (s, rest) := by
          generalize embedAxis ws (ofState (ket s)) = Ψ at hsup_s ⊢
          induction Ψ using Finsupp.induction with
          | zero => simp
          | single_add z α g hzg hα ihg =>
            have hzs : z.1 = s := hsup_s z (by
              rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.notMem_support_iff.mp hzg, add_zero]; exact hα)
            have hg_s : ∀ u ∈ g.support, u.1 = s := fun u hu => by
              have hne : u ≠ z := fun e => hzg (e ▸ hu)
              apply hsup_s u; rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hne, zero_add]
              exact Finsupp.mem_support_iff.mp hu
            have hsingle : Finsupp.single z α = α • augKet z.1 z.2 := by ext u'; simp [augKet]
            rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ihg hg_s, mul_add]; congr 1
            rw [hsingle, map_smul, embedWin_augKet, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
              Finsupp.smul_apply, smul_eq_mul, List.length_reverse]
            have hsum_eval : ∀ (l : List (List Bool)), l.Nodup →
                ((l.map (fun b' => w.wpre (boolWordToNat b') • augKet z.1 (b' :: z.2))).sum) (s, b :: rest) =
                  if b ∈ l ∧ z.2 = rest then w.wpre (boolWordToNat b) else 0 := by
              intro l; induction l with
              | nil => intro _; simp
              | cons b' bs' ihb =>
                intro hndl
                obtain ⟨hb'_n, hnd_bs⟩ := List.nodup_cons.mp hndl
                simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ihb hnd_bs]
                by_cases hbb : b' = b
                · subst hbb
                  have hnb : ¬ (b' ∈ bs' ∧ z.2 = rest) := fun h => hb'_n h.1
                  rw [if_neg hnb, add_zero]
                  by_cases hr : z.2 = rest
                  · subst hr; rw [if_pos ⟨List.mem_cons_self, rfl⟩, hzs]; simp [augKet]
                  · rw [if_neg (fun h => hr h.2)]
                    have hne : (s, b' :: rest) ≠ (z.1, b' :: z.2) := fun h => hr (List.cons.inj (Prod.mk.inj h).2).2.symm
                    simp [augKet, Finsupp.single_eq_of_ne hne]
                · have hne : (s, b :: rest) ≠ (z.1, b' :: z.2) := fun h => hbb (List.cons.inj (Prod.mk.inj h).2).1.symm
                  simp only [augKet, Finsupp.single_eq_of_ne hne, mul_zero, zero_add, List.mem_cons, Ne.symm hbb, false_or]
            rw [hsum_eval _ (fourierOutcomes_nodup _)]
            by_cases hr : z.2 = rest
            · subst hr; rw [hzs, if_pos ⟨hb, rfl⟩]; simp only [augKet, Finsupp.single_eq_same, mul_one]; ring
            · have hne : (s, rest) ≠ (z.1, z.2) := fun h => hr (Prod.mk.inj h).2.symm
              simp [hr, augKet, Finsupp.single_eq_of_ne hne]
        change Complex.normSq (embedWin w.model.physical.wires.reverse w.wpre (embedAxis ws (ofState (ket s))) (s, b :: rest)) = _
        rw [heval, map_mul, map_mul, sqrt2_inv_pow_normSq]
      have hres_sub : (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (w :: ws) (c :: cs) x.1 x.2)
          (embedAxis (w :: ws) (ofState (ket s)))).support ⊆ T := fun x hx => hsup_sub (augRestrict_mem _ _ x hx).2
      rw [augNormSq_on _ T hres_sub]
      rw [Finset.sum_image (by
        intro p1 _ p2 _ hp
        have hcons := List.cons.inj (Prod.mk.inj hp).2
        exact Prod.ext hcons.1 hcons.2)]
      rw [Finset.sum_product]
      have hterm_le (b : List Bool) (hb : b ∈ F) :
          ∑ rest ∈ R, Complex.normSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (w :: ws) (c :: cs) x.1 x.2)
              (embedAxis (w :: ws) (ofState (ket s))) (s, b :: rest)) ≤
          ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
            (if ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                  w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)) then 1 else 0) +
          ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
            augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
              (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))))))) := by
        have hb' : b ∈ fourierOutcomes w.model.physical.wires.length := List.mem_toFinset.mp hb
        let s' := fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))
        have hstep_sum : ∑ rest ∈ R, Complex.normSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (w :: ws) (c :: cs) x.1 x.2)
              (embedAxis (w :: ws) (ofState (ket s))) (s, b :: rest)) ≤
            ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
              ((if ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                    w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)) then
                ∑ rest ∈ R, Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) else 0) +
               ∑ rest ∈ R, if ¬ GoodTraj (fun _ _ => True) ws cs s' rest then
                Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) else 0) := by
          rw [mul_add, Finset.mul_sum]
          have hmul_ite : ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
              (if ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                    w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)) then
                ∑ rest ∈ R, Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) else 0) =
              ∑ rest ∈ R, if ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                    w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)) then
                ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
                  Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) else 0 := by
            split_ifs
            · simp
            · rw [Finset.mul_sum]
          rw [hmul_ite, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro rest _
          unfold augRestrict; rw [Finsupp.filter_apply]
          simp only [GoodTraj]
          by_cases h1 : w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
              w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)
          · by_cases h2 : GoodTraj (fun _ _ => True) ws cs s' rest
            · have hgood : w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                  w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s) ∧
                  GoodTraj (fun _ _ => True) ws cs s' rest := ⟨h1.1, h1.2, h2⟩
              dsimp only [s'] at hgood h2 ⊢
              simp [hgood, h1, h2]
            · have hbad : ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                  w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s) ∧
                  GoodTraj (fun _ _ => True) ws cs s' rest) := fun h => h2 h.2.2
              dsimp only [s'] at hbad h2 ⊢
              rw [if_pos hbad, if_neg (not_not.mpr h1), zero_add, if_pos h2, hval_br b hb' rest]
          · have hbad : ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s) ∧
                GoodTraj (fun _ _ => True) ws cs s' rest) := fun h => h1 ⟨h.1, h.2.1⟩
            dsimp only [s'] at hbad ⊢
            simp only [hbad, ↓reduceIte, h1, not_false_eq_true, hval_br b hb' rest]
            have hnn : 0 ≤ ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
                (if ¬ GoodTraj (fun _ _ => True) ws cs (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) rest then
                  Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) else 0) := by
              by_cases h2 : GoodTraj (fun _ _ => True) ws cs (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))) rest
              · simp [h2]
              · simp only [h2, not_false_eq_true, ↓reduceIte]
                exact mul_nonneg (mul_nonneg (by positivity) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
            linarith
        have hR_norm : ∑ rest ∈ R, Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) = augNormSq (embedAxis ws (ofState (ket s))) := by
          have hsub_R : (embedAxis ws (ofState (ket s))).support ⊆ R.image (fun rest => (s, rest)) := by
            intro x hx
            have hx1 : x.1 = s := (embedAxis_support ws (fun u => u = s) List.nil (ofState (ket s)) (by
              intro z hz; rw [ofState_ket] at hz
              have : z = (s, List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
              subst this; exact ⟨rfl, .nil⟩) x hx).1
            exact Finset.mem_image.mpr ⟨x.2, Finset.mem_image_of_mem Prod.snd hx, Prod.ext hx1.symm rfl⟩
          rw [augNormSq_on _ _ hsub_R, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
        have hR_tail : ∑ rest ∈ R, (if ¬ GoodTraj (fun _ _ => True) ws cs s' rest then
              Complex.normSq (embedAxis ws (ofState (ket s)) (s, rest)) else 0) =
            augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2) (embedAxis ws (ofState (ket s')))) := by
          rw [augNormSq_restrict_eq]
          have hsub_R' : (embedAxis ws (ofState (ket s'))).support ⊆ R.image (fun rest => (s', rest)) := by
            intro x hx
            have hx1 : x.1 = s' := (embedAxis_support ws (fun u => u = s') List.nil (ofState (ket s')) (by
              intro z hz; rw [ofState_ket] at hz
              have : z = (s', List.nil) := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
              subst this; exact ⟨rfl, .nil⟩) x hx).1
            have hne_s : embedAxis ws (ofState (ket s)) (s, x.2) ≠ 0 := by
              rw [hcoeff_indep ws s s' x.2]
              have hxe : (s', x.2) = x := Prod.ext hx1.symm rfl
              rw [hxe]; exact Finsupp.mem_support_iff.mp hx
            exact Finset.mem_image.mpr ⟨x.2, Finset.mem_image.mpr ⟨(s, x.2), Finsupp.mem_support_iff.mpr hne_s, rfl⟩, Prod.ext hx1.symm rfl⟩
          symm
          rw [Finset.sum_subset hsub_R' (fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx, map_zero, ite_self]),
            Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
          apply Finset.sum_congr rfl; intro rest _
          rw [hcoeff_indep ws s s' rest]
          by_cases h : GoodTraj (fun _ _ => True) ws cs s' rest <;> simp [h]
        rw [hR_norm, hR_tail] at hstep_sum
        have h1_le : (if ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
              w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)) then
              augNormSq (embedAxis ws (ofState (ket s))) else 0) ≤
            if ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
              w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)) then 1 else 0 := by
          by_cases hc' : w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
              w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)
          · simp [hc']
          · simp only [hc', not_false_eq_true, ↓reduceIte]; exact htail_norm s hPs
        have hfac_nn : 0 ≤ ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) :=
          mul_nonneg (by positivity) (Complex.normSq_nonneg _)
        nlinarith
      have hsum_all := (Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_add_distrib)
      have hfin_to_list (f : List Bool → ℝ) :
          ∑ b ∈ F, f b = ((fourierOutcomes w.model.physical.wires.length).map f).sum := by
        rw [List.sum_toFinset _ (fourierOutcomes_nodup _)]
      simp_rw [hfin_to_list] at hsum_all
      have hterm1_eq : ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) * Complex.normSq (w.wpre (boolWordToNat b)) *
              (if ¬ (w.goodDet (phaseWordState w.model.physical.wires.reverse b s) ∧
                    w.goodCoin c (phaseWordState w.model.physical.wires.reverse b s)) then 1 else 0))).sum =
          normSq (restrictState (fun t => ¬ (w.goodDet t ∧ w.goodCoin c t))
            (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (ket s)))) := by
        rw [w.pre_expand s hcl_s, restrictState_map_smul, normSq_smul, sqrt2_inv_pow_normSq]
        simp_rw [mul_assoc]
        rw [list_sum_map_mul_left]
        congr 1
        let Qp : BasisState → Prop := fun t => ¬ (w.goodDet t ∧ w.goodCoin c t)
        have hres_sum : restrictState Qp ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
              w.wpre (boolWordToNat b) • ket (phaseWordState w.model.physical.wires.reverse b s))).sum =
            ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
              (if Qp (phaseWordState w.model.physical.wires.reverse b s) then w.wpre (boolWordToNat b) else 0) •
                ket (phaseWordState w.model.physical.wires.reverse b s))).sum := by
          have hlin : ∀ (l : List (List Bool)),
              restrictState Qp (l.map (fun b => w.wpre (boolWordToNat b) • ket (phaseWordState w.model.physical.wires.reverse b s))).sum =
              (l.map (fun b => (if Qp (phaseWordState w.model.physical.wires.reverse b s) then w.wpre (boolWordToNat b) else 0) •
                ket (phaseWordState w.model.physical.wires.reverse b s))).sum := by
            intro l; induction l with
            | nil => ext u; simp [restrictState_apply]
            | cons b bs ihl =>
              simp only [List.map_cons, List.sum_cons, restrictState_map_add, ihl, restrictState_map_smul]; congr 1
              ext u; rw [Finsupp.smul_apply, restrictState_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
              by_cases hu : u = phaseWordState w.model.physical.wires.reverse b s
              · by_cases hq : Qp u
                · subst hu; simp [hq, ket]
                · subst hu; simp [hq, ket]
              · simp [ket, Finsupp.single_eq_of_ne hu]
          exact hlin _
        rw [hres_sum]
        have horth : ∀ (l : List (List Bool)) (α : List Bool → ℂ), l.Nodup →
            (∀ b ∈ l, b.length = w.model.physical.wires.length) →
            normSq ((l.map (fun b => α b • ket (phaseWordState w.model.physical.wires.reverse b s))).sum) =
              (l.map (fun b => Complex.normSq (α b))).sum := by
          intro l α hndl hl
          induction l with
          | nil => simp
          | cons b bs ihl =>
            obtain ⟨hb_n, hnd_bs⟩ := List.nodup_cons.mp hndl
            have hbl := hl b List.mem_cons_self
            have hbsl := fun u hu => hl u (List.mem_cons_of_mem _ hu)
            simp only [List.map_cons, List.sum_cons]
            have hdisj : Disjoint (α b • ket (phaseWordState w.model.physical.wires.reverse b s)).support
                ((bs.map (fun b' => α b' • ket (phaseWordState w.model.physical.wires.reverse b' s))).sum).support := by
              rw [Finset.disjoint_left]; intro u hu1 hu2
              have hu_eq : u = phaseWordState w.model.physical.wires.reverse b s :=
                Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hu1))
              have hmem_bs : ∀ (m : List (List Bool)), (∀ b' ∈ m, b' ≠ b ∧ b'.length = w.model.physical.wires.length) →
                  u ∉ ((m.map (fun b' => α b' • ket (phaseWordState w.model.physical.wires.reverse b' s))).sum).support := by
                intro m hm; induction m with
                | nil => simp
                | cons b' ms ihm =>
                  intro hum; simp only [List.map_cons, List.sum_cons] at hum
                  rcases Finset.mem_union.mp (Finsupp.support_add hum) with h1 | h2
                  · have hu2' : u = phaseWordState w.model.physical.wires.reverse b' s :=
                      Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul h1))
                    have hpw := hu_eq.symm.trans hu2'
                    have hbw1 := phaseWordState_word w.model.physical.wires.reverse hnd_w b (by simpa using hbl) s
                    have hbw2 := phaseWordState_word w.model.physical.wires.reverse hnd_w b' (by simpa using (hm b' List.mem_cons_self).2) s
                    have hbb' : b = b' := by rw [← hbw1, ← hbw2, hpw]
                    exact (hm b' List.mem_cons_self).1 hbb'.symm
                  · exact ihm (fun x hx => hm x (List.mem_cons_of_mem _ hx)) h2
              exact hmem_bs bs (fun b' hb' => ⟨fun e => hb_n (e ▸ hb'), hbsl b' hb'⟩) hu2
            have hadd_norm : ∀ (φ₁ φ₂ : State), Disjoint φ₁.support φ₂.support → normSq (φ₁ + φ₂) = normSq φ₁ + normSq φ₂ := by
              intro φ₁ φ₂ hd
              rw [ApproximatePhase34.mass_on (φ₁ + φ₂) (φ₁.support ∪ φ₂.support) Finsupp.support_add,
                Finset.sum_union hd, ApproximatePhase34.mass_on φ₁ φ₁.support (Finset.Subset.refl _),
                ApproximatePhase34.mass_on φ₂ φ₂.support (Finset.Subset.refl _)]
              congr 1
              · apply Finset.sum_congr rfl; intro x hx
                have hx2 : x ∉ φ₂.support := Finset.disjoint_left.mp hd hx
                rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hx2, add_zero]
              · apply Finset.sum_congr rfl; intro x hx
                have hx1 : x ∉ φ₁.support := Finset.disjoint_right.mp hd hx
                rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hx1, zero_add]
            rw [hadd_norm _ _ hdisj, normSq_smul, normSq_ket, mul_one, ihl hnd_bs hbsl]
        rw [horth _ _ (fourierOutcomes_nodup _) (fun b hb => (fourierOutcomes_mem _ b).mp hb)]
        apply congrArg List.sum; apply List.map_congr_left; intro b _
        by_cases hq : Qp (phaseWordState w.model.physical.wires.reverse b s)
        · dsimp only [Qp] at hq ⊢; simp [hq]
        · dsimp only [Qp] at hq ⊢; simp [hq]
      rw [hterm1_eq] at hsum_all
      simp_rw [mul_assoc] at hsum_all
      rw [list_sum_map_mul_left] at hsum_all
      rw [hfin_to_list]
      exact hsum_all
    have havg_le : avgCoins (w :: ws) (fun cs_all =>
          augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (w :: ws) cs_all x.1 x.2) (embedAxis (w :: ws) (ofState (ket s))))) ≤
        avgCoins (w :: ws) (fun cs_all =>
          match cs_all with
          | c :: cs =>
            normSq (restrictState (fun t => ¬ (w.goodDet t ∧ w.goodCoin c t)) (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (ket s)))) +
            ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
              ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
                Complex.normSq (w.wpre (boolWordToNat b)) *
                  augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
                    (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))))))))).sum
          | [] => 0) :=
      avgCoins_mono (w :: ws) _ _ (fun cs_all hcs_all => by
        cases hcs_all with | cons _ _ => exact hsplit_c _ _)
    refine havg_le.trans ?_
    conv_lhs => unfold avgCoins
    have hinner (c : List Bool) :
        avgCoins ws (fun cs =>
          normSq (restrictState (fun t => ¬ (w.goodDet t ∧ w.goodCoin c t)) (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (ket s)))) +
          ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
            ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
              Complex.normSq (w.wpre (boolWordToNat b)) *
                augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
                  (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s))))))))).sum) =
        normSq (restrictState (fun t => ¬ (w.goodDet t ∧ w.goodCoin c t)) (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (ket s)))) +
        ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
          ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            Complex.normSq (w.wpre (boolWordToNat b)) *
              avgCoins ws (fun cs => augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
                (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s)))))))))).sum := by
      rw [avgCoins_add, avgCoins_const, avgCoins_mul_left, avgCoins_sum]
      congr 2; apply congrArg List.sum; apply List.map_congr_left; intro b _; rw [avgCoins_mul_left]
    simp_rw [hinner]
    have hadd_c : ∀ (l : List (List Bool)) (f : List Bool → ℝ) (K : ℝ),
        (l.map (fun c => f c + K)).sum = (l.map f).sum + (l.length : ℝ) * K := by
      intro l f K; induction l with
      | nil => simp
      | cons c cs ihc => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ihc]; ring
    rw [hadd_c, mul_add, fourierOutcomes_length_eq, Nat.cast_pow, Nat.cast_ofNat]
    have hcancel : ((1 : ℝ) / (2 : ℝ) ^ w.coinLen) * ((2 : ℝ) ^ w.coinLen *
        (((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
          ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            Complex.normSq (w.wpre (boolWordToNat b)) *
              avgCoins ws (fun cs => augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
                (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s)))))))))).sum)) =
        ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
          ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            Complex.normSq (w.wpre (boolWordToNat b)) *
              avgCoins ws (fun cs => augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
                (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s)))))))))).sum := by
      have hp : (2 : ℝ) ^ w.coinLen ≠ 0 := by positivity
      field_simp [hp]
    rw [hcancel]
    have h1 := coinAvg_badMass_le w.coinLen w.goodDet w.goodCoin w.coinBadFrac w.coinBadFrac_nn w.coinAvg
      (Quantum.run w.pre (Quantum.run (w.model.physical.wires.reverse.map Gate.H) (ket s)))
    have h2 : ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
          ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            Complex.normSq (w.wpre (boolWordToNat b)) *
              avgCoins ws (fun cs => augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) ws cs x.1 x.2)
                (embedAxis ws (ofState (ket (fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b s)))))))))).sum ≤
        ((1 : ℝ) / (2 : ℝ) ^ w.model.physical.wires.length) *
          ((fourierOutcomes w.model.physical.wires.length).map (fun b =>
            Complex.normSq (w.wpre (boolWordToNat b)) *
              trajBadSum ws (Finsupp.lmapDomain ℂ ℂ (fun u =>
                fourierClear w.model.physical.wires (w.core_update (phaseWordState w.model.physical.wires.reverse b u))) (ket s)))).sum := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply list_sum_map_le; intro b hb
      rw [Mixed.lmap_ket']
      exact mul_le_mul_of_nonneg_left
        (ih hinv' _ (hinv.clear_pres w List.mem_cons_self s b hPs ((fourierOutcomes_mem _ b).mp hb)))
        (Complex.normSq_nonneg _)
    conv_rhs => unfold trajBadSum
    linarith

/-- **Global `ALL_GOOD` Deferred-Measurement Union Bound**:
    for any initial scaled ket `ψ = α • ket s` (`P s`), the two-axis physical Born mass satisfies
    `Real.sqrt (P_phys) ≤ Real.sqrt (P_ideal) + 2 * Real.sqrt (trajBadSum (left ++ right) ψ)` —
    a full `27×` error-budget tightening over summing `2 * Real.sqrt (bad_j)` per window! -/
theorem coinSelectedTwoAxes_globalUnion_sqrt_upper {n : Nat} {y : Wire} {read : ConstantBit n → Bool}
    (bankAll : List Wire) (hy_nb : y ∉ bankAll) (P : BasisState → Prop)
    (left right : List (CoinApproxWindow y read))
    (hinv : IdealBasisInv y read bankAll (left ++ right) P)
    (hdet_bank : ∀ w ∈ left ++ right, ∀ start h_c dBr,
      dBr ∈ ((w.detCore start).instantiate read h_c).run →
      ∀ q ∈ bankAll, q ∉ w.model.physical.wires →
      ∀ ψ, SupportedOn (fun s => s q = false) ψ → SupportedOn (fun s => s q = false) (dBr.kraus ψ))
    (hpre_bank : ∀ w ∈ left ++ right, ∀ q ∈ bankAll, q ∉ w.model.physical.wires → q ∉ circuitWires w.pre)
    (hstep_cl : ∀ w ∈ left ++ right, ∀ pr bits φ, SupportedOn (Clean bankAll) φ →
      SupportedOn (Clean bankAll) (w.model.step pr bits φ))
    (start : Nat) (history : Fin start → Bool)
    (terminal : List Bool → List Bool → Instrument)
    (hterm_sub : ∀ lhs rhs, SubUnital (terminal lhs rhs))
    (hterm_prep : ∀ lhs rhs φ, SupportedOn (fun u => u y = false) φ →
      (terminal lhs rhs).bornMass (Prep y φ) = (terminal lhs rhs).bornMass φ)
    (α : ℂ) (s : BasisState) (hPs : P s) :
    Real.sqrt ((coinSelectedTwoAxes left right start history terminal).bornMass (Prep y (α • ket s))) ≤
      Real.sqrt ((idealTwoAxes (left.map CoinApproxWindow.model) (right.map CoinApproxWindow.model) terminal).bornMass (α • ket s)) +
        2 * Real.sqrt (trajBadSum (left ++ right) (α • ket s)) := by
  have hsub_all := hinv.sub_bank
  have hcoin_all := hinv.coin_not_bank
  have hsubL : ∀ w ∈ left, w.model.physical.wires.reverse ⊆ bankAll := fun w hw => hsub_all w (List.mem_append_left _ hw)
  have hsubR : ∀ w ∈ right, w.model.physical.wires.reverse ⊆ bankAll := fun w hw => hsub_all w (List.mem_append_right _ hw)
  have hdetL : ∀ w ∈ left, ∀ st h_c dBr, dBr ∈ ((w.detCore st).instantiate read h_c).run →
      ∀ q ∈ bankAll, q ∉ w.model.physical.wires →
      ∀ ψ, SupportedOn (fun s => s q = false) ψ → SupportedOn (fun s => s q = false) (dBr.kraus ψ) :=
    fun w hw => hdet_bank w (List.mem_append_left _ hw)
  have hdetR : ∀ w ∈ right, ∀ st h_c dBr, dBr ∈ ((w.detCore st).instantiate read h_c).run →
      ∀ q ∈ bankAll, q ∉ w.model.physical.wires →
      ∀ ψ, SupportedOn (fun s => s q = false) ψ → SupportedOn (fun s => s q = false) (dBr.kraus ψ) :=
    fun w hw => hdet_bank w (List.mem_append_right _ hw)
  have hpreL : ∀ w ∈ left, ∀ q ∈ bankAll, q ∉ w.model.physical.wires → q ∉ circuitWires w.pre :=
    fun w hw => hpre_bank w (List.mem_append_left _ hw)
  have hpreR : ∀ w ∈ right, ∀ q ∈ bankAll, q ∉ w.model.physical.wires → q ∉ circuitWires w.pre :=
    fun w hw => hpre_bank w (List.mem_append_right _ hw)
  have hcoinL : ∀ w ∈ left, w.coinWire ∉ bankAll := fun w hw => hcoin_all w (List.mem_append_left _ hw)
  have hcoinR : ∀ w ∈ right, w.coinWire ∉ bankAll := fun w hw => hcoin_all w (List.mem_append_right _ hw)
  have hinvL : IdealBasisInv y read bankAll left P :=
    ⟨hinv.clean_bank, hinv.clean_y, fun w hw => hinv.clean_coin w (List.mem_append_left _ hw),
     hsubL, hcoinL, fun w hw => hinv.inj_update w (List.mem_append_left _ hw),
     fun w hw => hinv.clear_pres w (List.mem_append_left _ hw)⟩
  have hinvR : IdealBasisInv y read bankAll right P :=
    ⟨hinv.clean_bank, hinv.clean_y, fun w hw => hinv.clean_coin w (List.mem_append_right _ hw),
     hsubR, hcoinR, fun w hw => hinv.inj_update w (List.mem_append_right _ hw),
     fun w hw => hinv.clear_pres w (List.mem_append_right _ hw)⟩
  let defTerm2 (lhs rhs : List Bool) : List (AugState →ₗ[ℂ] State) :=
    (terminal lhs rhs).map (fun b => b.kraus.comp extractNil)
  let defPhys2 (csL csR : List (List Bool)) : List (AugState →ₗ[ℂ] State) :=
    defAxis left csL start history List.nil (fun lHist lhs =>
      defAxis right csR (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
        (Single.historyAfter _ history lHist) List.nil (fun _ rhs => defTerm2 lhs rhs))
  let defIdeal2 : List (AugState →ₗ[ℂ] State) :=
    defIdealAxis left List.nil (fun lhs =>
      defIdealAxis right List.nil (fun rhs => defTerm2 lhs rhs))
  let ψ : State := α • ket s
  let Φ0 : AugState := embedAxis (left ++ right) (ofState ψ)
  have hPrep_cl : SupportedOn (Clean bankAll) (Prep y ψ) := by
    refine Support.linear (Clean bankAll) (Clean bankAll) (Quantum.run (Catalyst.prepare y)) (fun u hu => ?_) ψ
      (Support.smul _ (supportedOn_ket _ _ (hinv.clean_bank s hPs)))
    exact Schedule26Bridge.circuit_preserves_pred (Catalyst.prepare y) (Clean bankAll)
      (fun t v b hv ht q hq => by
        have hvy : v = y := by
          simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
            List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> rfl
        subst v; have hne : q ≠ y := fun e => hy_nb (e ▸ hq); simp [upd, hne, ht q hq]) u hu
  have hΦ0_prep : embedAxis (left ++ right) (ofState (Prep y ψ)) = liftState (Prep y) Φ0 := by
    dsimp only [Φ0]
    rw [← liftState_ofState, ← LinearMap.comp_apply, embedAxis_liftState_comm]; rfl
  have hdefTerm_mass (lhs rhs : List Bool) (Φ : AugState) :
      augBornMass (defTerm2 lhs rhs) Φ = (terminal lhs rhs).bornMass (extractNil Φ) := by
    dsimp only [defTerm2]; unfold augBornMass Instrument.bornMass
    rw [List.map_map]; rfl
  -- Step 1: `avgCoins (left ++ right) (defPhys2 on liftPrep Φ0) = (coinSelectedTwoAxes ...).bornMass (Prep y ψ)`!
  have hphys_eq : avgCoins (left ++ right) (fun cs =>
        augBornMass (defPhys2 (cs.take left.length) (cs.drop left.length)) (liftState (Prep y) Φ0)) =
      (coinSelectedTwoAxes left right start history terminal).bornMass (Prep y ψ) := by
    rw [avgCoins_append left right (fun csL csR => augBornMass (defPhys2 csL csR) (liftState (Prep y) Φ0)),
      ← hΦ0_prep, embedAxis_append, LinearMap.comp_apply, coinSelectedTwoAxes_expand]
    exact avgCoins_defAxis_embed_tail bankAll hy_nb left right hsubL hdetL hpreL hcoinL
      start history List.nil
      (fun lHist lhs => coinSelectedAxisDep right (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
        (Single.historyAfter _ history lHist) List.nil (fun _ rhs => terminal lhs rhs))
      (fun csR lHist lhs => defAxis right csR (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
        (Single.historyAfter _ history lHist) List.nil (fun _ rhs => defTerm2 lhs rhs))
      (fun lHist lhs φ' hφ' => by
        simpa [avgCoins, embedAxis] using avgCoins_defAxis_embed_tail bankAll hy_nb right List.nil hsubR hdetR hpreR hcoinR
          (start + Single.axisCount (left.map CoinApproxWindow.catPhys)) (Single.historyAfter _ history lHist) List.nil
          (fun _ rhs => terminal lhs rhs) (fun _ _ rhs => defTerm2 lhs rhs)
          (fun _ rhs φ'' _ => by simp [avgCoins, embedAxis, hdefTerm_mass, extractNil_ofState])
          φ' hφ')
      (Prep y ψ) hPrep_cl
  -- Step 2: `defIdeal2 on Φ0 = (idealTwoAxes ...).bornMass ψ`!
  have hideal_eq : augBornMass defIdeal2 Φ0 =
      (idealTwoAxes (left.map CoinApproxWindow.model) (right.map CoinApproxWindow.model) terminal).bornMass ψ := by
    dsimp only [Φ0, defIdeal2]
    rw [embedAxis_append, LinearMap.comp_apply]
    have hψ_cl : SupportedOn (Clean bankAll) ψ := Support.smul _ (supportedOn_ket _ _ (hinv.clean_bank s hPs))
    exact defIdealAxis_embed_tail bankAll left right hsubL List.nil
      (fun lhs => idealAxis (right.map CoinApproxWindow.model) List.nil (fun rhs => terminal lhs rhs))
      (fun lhs => defIdealAxis right List.nil (fun rhs => defTerm2 lhs rhs))
      (fun lhs φ' hφ' => by
        simpa [embedAxis] using defIdealAxis_embed_tail bankAll right List.nil hsubR List.nil
          (fun rhs => terminal lhs rhs) (fun rhs => defTerm2 lhs rhs)
          (fun rhs φ'' _ => by simp [embedAxis, hdefTerm_mass, extractNil_ofState])
          (fun w hw => hstep_cl w (List.mem_append_right _ hw)) φ' hφ')
      (fun w hw => hstep_cl w (List.mem_append_left _ hw)) ψ hψ_cl
  -- Step 3: For EVERY valid coin vector `cs`, apply `augInstrument_sqrt_add` ONCE at the top level!
  have hΦ0_sup : ∀ x ∈ Φ0.support, P x.1 ∧
      List.Forall₂ (fun b k => b.length = k) x.2 ((left ++ right).map (fun w => w.model.physical.wires.length)) := by
    have h1 := embedAxis_support (left ++ right) P List.nil (ofState ψ) (by
      intro x hx
      have hsub : (ofState ψ).support ⊆ {(s, (List.nil : List (List Bool)))} := by
        dsimp only [ψ]; rw [map_smul, ofState_ket]
        exact (Finsupp.support_smul).trans Finsupp.support_single_subset
      have : x = (s, List.nil) := Finset.mem_singleton.mp (hsub hx)
      subst this; exact ⟨hPs, .nil⟩)
    simpa only [List.append_nil] using h1
  have hper_cs (cs : List (List Bool))
      (hcs : List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) cs (left ++ right)) :
      let csL := cs.take left.length
      let csR := cs.drop left.length
      let Φ_bad := augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (left ++ right) cs x.1 x.2) Φ0
      augBornMass (defPhys2 csL csR) (liftState (Prep y) Φ0) ≤
        (Real.sqrt ((idealTwoAxes (left.map CoinApproxWindow.model) (right.map CoinApproxWindow.model) terminal).bornMass ψ) +
          2 * Real.sqrt (augNormSq Φ_bad)) ^ 2 := by
    intro csL csR Φ_bad
    have hcs_len : cs.length = left.length + right.length := by simpa using hcs.length_eq
    have hcsL_len : csL.length = left.length := by simp [csL, hcs_len]
    have hcsR_len : csR.length = right.length := by simp [csR, hcs_len]
    have hcs_app : csL ++ csR = cs := List.take_append_drop left.length cs
    have hcs_LR : List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) csL left ∧
        List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) csR right := by
      have hsplit2 : ∀ (l₁ : List (List Bool)) (l₂ : List (CoinApproxWindow y read)) (r₁ : List (List Bool)) (r₂ : List (CoinApproxWindow y read)),
          l₁.length = l₂.length →
          List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) (l₁ ++ r₁) (l₂ ++ r₂) →
          List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) l₁ l₂ ∧
          List.Forall₂ (fun c w => c ∈ fourierOutcomes w.coinLen) r₁ r₂ := by
        intro l₁; induction l₁ with
        | nil =>
          intro l₂ r₁ r₂ hl h; cases l₂ with
          | nil => exact ⟨.nil, h⟩
          | cons _ _ => simp at hl
        | cons a as ih =>
          intro l₂ r₁ r₂ hl h; cases l₂ with
          | nil => simp at hl
          | cons b bs =>
            cases h with
            | cons h1 h2 =>
              obtain ⟨hL, hR⟩ := ih bs r₁ r₂ (by simpa using hl) h2
              exact ⟨.cons h1 hL, hR⟩
      exact hsplit2 csL left csR right hcsL_len (by rwa [hcs_app])
    let Φ_good := augRestrict (fun x => GoodTraj (fun _ _ => True) (left ++ right) cs x.1 x.2) Φ0
    have hsplit : Φ0 = Φ_good + Φ_bad := (augRestrict_add_compl _ Φ0).symm
    have hΦ_good_sup : ∀ x ∈ Φ_good.support, P x.1 ∧ GoodTraj (fun _ _ => True) (left ++ right) cs x.1 x.2 ∧
        List.Forall₂ (fun b k => b.length = k) x.2 (left.map (fun w => w.model.physical.wires.length) ++ right.map (fun w => w.model.physical.wires.length)) := by
      intro x hx
      obtain ⟨hgt, h0⟩ := augRestrict_mem _ Φ0 x hx
      obtain ⟨hPx, hfl⟩ := hΦ0_sup x h0
      rw [List.map_append] at hfl
      exact ⟨hPx, hgt, hfl⟩
    have hΦ_bad_sup : ∀ x ∈ Φ_bad.support, P x.1 ∧
        List.Forall₂ (fun b k => b.length = k) x.2 (left.map (fun w => w.model.physical.wires.length) ++ right.map (fun w => w.model.physical.wires.length)) := by
      intro x hx
      obtain ⟨_, h0⟩ := augRestrict_mem _ Φ0 x hx
      obtain ⟨hPx, hfl⟩ := hΦ0_sup x h0
      rw [List.map_append] at hfl
      exact ⟨hPx, hfl⟩
    -- (a) Physical sub-unitality on `liftState (Prep y) Φ_bad`!
    have hbad_phys_val : ValidAug bankAll (left.map (fun w => w.model.physical.wires.length) ++ right.map (fun w => w.model.physical.wires.length)) (liftState (Prep y) Φ_bad) := by
      intro x hx
      let Rall : List (List Bool) → Prop :=
        fun bs => List.Forall₂ (fun b k => b.length = k) bs (left.map (fun w => w.model.physical.wires.length) ++ right.map (fun w => w.model.physical.wires.length))
      refine ⟨?_, liftState_preserves_tail Rall (Prep y) Φ_bad (fun z hz => (hΦ_bad_sup z hz).2) x hx⟩
      refine liftState_preserves (Clean bankAll) (Clean bankAll) (Prep y) (fun φ' hφ' => ?_)
        Φ_bad (fun z hz => hinv.clean_bank z.1 (hΦ_bad_sup z hz).1) x hx
      refine Support.linear (Clean bankAll) (Clean bankAll) (Quantum.run (Catalyst.prepare y)) (fun u hu => ?_) φ' hφ'
      exact Schedule26Bridge.circuit_preserves_pred (Catalyst.prepare y) (Clean bankAll)
        (fun t v b hv ht q hq => by
          have hvy : v = y := by
            simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
              List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> rfl
          subst v; have hne : q ≠ y := fun e => hy_nb (e ▸ hq); simp [upd, hne, ht q hq]) u hu
    have hphys_sub : augBornMass (defPhys2 csL csR) (liftState (Prep y) Φ_bad) ≤ augNormSq Φ_bad := by
      have h1 := defAxis_subUnital bankAll hy_nb left csL hcsL_len hsubL hdetL hpreL hcoinL
        start history List.nil (right.map (fun w => w.model.physical.wires.length))
        (fun lHist lhs => defAxis right csR (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
          (Single.historyAfter _ history lHist) List.nil (fun _ rhs => defTerm2 lhs rhs))
        (fun lHist lhs Ψ hΨ => defAxis_subUnital bankAll hy_nb right csR hcsR_len hsubR hdetR hpreR hcoinR
          _ _ List.nil List.nil (fun _ rhs => defTerm2 lhs rhs)
          (fun _ rhs Ψ' hΨ' => by
            rw [hdefTerm_mass]
            exact (hterm_sub lhs rhs (extractNil Ψ')).trans_eq (extractNil_normSq Ψ' (fun x hx =>
              List.forall₂_nil_right_iff.mp (hΨ' x hx).2)))
          Ψ (by simpa only [List.append_nil] using hΨ))
        (liftState (Prep y) Φ_bad) hbad_phys_val
      have hiso : augNormSq (liftState (Prep y) Φ_bad) = augNormSq Φ_bad :=
        liftState_normSq_of_iso (Prep y) (fun φ' => LocalFour.normSq_prep y φ') Φ_bad
      linarith
    -- (b) Exact agreement on `Φ_good`: `defPhys2 (liftPrep Φ_good) = defIdeal2 Φ_good`!
    have hgood_eq : augBornMass (defPhys2 csL csR) (liftState (Prep y) Φ_good) = augBornMass defIdeal2 Φ_good := by
      apply defAxis_good_eq bankAll P left csL hcs_LR.1 hinvL start history List.nil
        (right.map (fun w => w.model.physical.wires.length)) (GoodTraj (fun _ _ => True) right csR)
        (fun lHist lhs => defAxis right csR (start + Single.axisCount (left.map CoinApproxWindow.catPhys))
          (Single.historyAfter _ history lHist) List.nil (fun _ rhs => defTerm2 lhs rhs))
        (fun lhs => defIdealAxis right List.nil (fun rhs => defTerm2 lhs rhs))
        (fun lHist lhs Ψ hΨ =>
          defAxis_good_eq bankAll P right csR hcs_LR.2 hinvR _ _ List.nil List.nil (fun _ _ => True)
            (fun _ rhs => defTerm2 lhs rhs) (fun rhs => defTerm2 lhs rhs)
            (fun _ rhs Ψ' hΨ' => by
              rw [hdefTerm_mass, hdefTerm_mass, extractNil, sliceOf_liftState]
              exact hterm_prep lhs rhs (extractNil Ψ') (fun u hu =>
                hinv.clean_y u (hΨ' (u, List.nil) (Finsupp.mem_support_iff.mpr (by rwa [← sliceOf_apply]))).1))
            Ψ (by simpa only [List.append_nil] using hΨ))
        Φ_good
        (fun x hx => by
          obtain ⟨hPx, hgt, hfl⟩ := hΦ_good_sup x hx
          refine ⟨hPx, ?_, hfl⟩
          rw [GoodTraj_append left right csL csR hcsL_len, hcs_app]; exact hgt)
    -- (c) Ideal sub-unitality on `-Φ_bad`!
    have hideal_sub : augBornMass defIdeal2 (-Φ_bad) ≤ augNormSq Φ_bad := by
      have hneg_sup : ∀ x ∈ (-Φ_bad).support, P x.1 ∧
          List.Forall₂ (fun b k => b.length = k) x.2 (left.map (fun w => w.model.physical.wires.length) ++ right.map (fun w => w.model.physical.wires.length)) := by
        intro x hx; rw [Finsupp.support_neg] at hx; exact hΦ_bad_sup x hx
      have h1 := defIdealAxis_subUnital bankAll P left hinvL List.nil
        (right.map (fun w => w.model.physical.wires.length))
        (fun lhs => defIdealAxis right List.nil (fun rhs => defTerm2 lhs rhs))
        (fun lhs Ψ hΨ => defIdealAxis_subUnital bankAll P right hinvR List.nil List.nil
          (fun rhs => defTerm2 lhs rhs)
          (fun rhs Ψ' hΨ' => by
            rw [hdefTerm_mass]
            exact (hterm_sub lhs rhs (extractNil Ψ')).trans_eq (extractNil_normSq Ψ' (fun x hx =>
              List.forall₂_nil_right_iff.mp (hΨ' x hx).2)))
          Ψ (by simpa only [List.append_nil] using hΨ))
        (-Φ_bad) hneg_sup
      rwa [augNormSq_neg] at h1
    -- (d) Combine via TWO calls to `augInstrument_sqrt_add`!
    have htri1 : Real.sqrt (augBornMass (defPhys2 csL csR) (liftState (Prep y) Φ0)) ≤
        Real.sqrt (augBornMass defIdeal2 Φ_good) + Real.sqrt (augNormSq Φ_bad) := by
      rw [hsplit, map_add]
      have h1 := augInstrument_sqrt_add (defPhys2 csL csR) (liftState (Prep y) Φ_good) (liftState (Prep y) Φ_bad)
      rw [hgood_eq] at h1
      have h2 := Real.sqrt_le_sqrt hphys_sub
      linarith
    have htri2 : Real.sqrt (augBornMass defIdeal2 Φ_good) ≤
        Real.sqrt (augBornMass defIdeal2 Φ0) + Real.sqrt (augNormSq Φ_bad) := by
      have hsub_eq : Φ_good = Φ0 + (-Φ_bad) := by rw [hsplit]; abel
      rw [hsub_eq]
      have h1 := augInstrument_sqrt_add defIdeal2 Φ0 (-Φ_bad)
      have h2 := Real.sqrt_le_sqrt hideal_sub
      linarith
    rw [hideal_eq] at htri2
    have hrt : Real.sqrt (augBornMass (defPhys2 csL csR) (liftState (Prep y) Φ0)) ≤
        Real.sqrt ((idealTwoAxes (left.map CoinApproxWindow.model) (right.map CoinApproxWindow.model) terminal).bornMass ψ) +
          2 * Real.sqrt (augNormSq Φ_bad) := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rwa [Real.sq_sqrt (augBornMass_nonneg _ _)] at hsq
  -- Step 4: Average over all coins via `avgCoins_sqrt_add` + `avgCoins_badTraj_ket_le`!
  rw [← hphys_eq]
  have havg_le := avgCoins_mono (left ++ right) _ _ hper_cs
  have hsqrt_avg := (Real.sqrt_le_sqrt havg_le).trans
    (avgCoins_sqrt_add (left ++ right)
      (Real.sqrt ((idealTwoAxes (left.map CoinApproxWindow.model) (right.map CoinApproxWindow.model) terminal).bornMass ψ))
      (Real.sqrt_nonneg _)
      (fun cs => augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (left ++ right) cs x.1 x.2) Φ0))
      (fun _ _ => augNormSq_nonneg _))
  have hbad_avg : avgCoins (left ++ right) (fun cs =>
        augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (left ++ right) cs x.1 x.2) Φ0)) ≤
      trajBadSum (left ++ right) ψ := by
    have hscale (cs : List (List Bool)) :
        augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (left ++ right) cs x.1 x.2) Φ0) =
        Complex.normSq α *
          augNormSq (augRestrict (fun x => ¬ GoodTraj (fun _ _ => True) (left ++ right) cs x.1 x.2)
            (embedAxis (left ++ right) (ofState (ket s)))) := by
      dsimp only [Φ0, ψ]
      rw [map_smul, map_smul, augRestrict_smul, augNormSq_smul]
    dsimp only [ψ]
    simp_rw [hscale, avgCoins_mul_left, trajBadSum_smul]
    exact mul_le_mul_of_nonneg_left (avgCoins_badTraj_ket_le bankAll P (left ++ right) hinv s hPs) (Complex.normSq_nonneg _)
  have hbad_rt := Real.sqrt_le_sqrt hbad_avg
  linarith
end
end ShorECDLP.Entrant.CoinApproxCat

/-! ## Section 3. Clifford Sign-Encoded Body Window (`SignWrappedBody`) & `bodyCoreLen_le` -/

namespace ShorECDLP.Entrant.SignWrappedBody
open Quantum Challenge Secp256k1 AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd ShorECDLP.Entrant.YBlindingEndToEnd
open ShorECDLP.Entrant.AnfQromAndBooth7
open ShorECDLP.Entrant.LowQPeripherals ShorECDLP.Entrant.BodyWindow
open ShorECDLP.Entrant.Width16Schedule ShorECDLP.Entrant.Width16Actual
open ShorECDLP.Entrant.CoinApproxCat
open WEX
open scoped Classical
noncomputable section

attribute [local instance 10] Classical.propDecidable
local instance signBodyInst : Single.WindowBody := PathShare.bodyCF
local instance signResInst : Single.ProducerResources signBodyInst :=
  Single.ProducerResources.ofBody PathShare.bodyCF
    (by change resetWires.Nodup; exact resetWires_nodup)
    (by change (0 : Wire) ∈ resetWires; simp [resetWires])
    (by change (1 : Wire) ∈ resetWires; simp [resetWires])

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-- Pure-Clifford pre-encoding converting two's-complement signed bank `v ∈ [0, 2^(k+1))`
    into `(signBit = (v < 2^k), addr = if v < 2^k then 2^k - 1 - v else v - 2^k)` (`0` T-gates!). -/
def signEncode (k : Nat) : Circuit :=
  .X (signW k) :: (bitsW k).map (fun w => .CX (signW k) w)

/-- Pure-Clifford post-decoding restoring the bank to its original value `v` (`0` T-gates!). -/
def signDecode (k : Nat) : Circuit :=
  (bitsW k).map (fun w => .CX (signW k) w) ++ [.X (signW k)]

def signFlipState (k : Nat) (s : BasisState) : BasisState :=
  fun w =>
    if w = signW k then !s w
    else if w ∈ bitsW k then s w ^^ (!s (signW k))
    else s w

def signUnflipState (k : Nat) (t : BasisState) : BasisState :=
  fun w =>
    if w = signW k then !t w
    else if w ∈ bitsW k then t w ^^ t (signW k)
    else t w

theorem signUnflip_signFlip (k : Nat) (s : BasisState) :
    signUnflipState k (signFlipState k s) = s := by
  funext w
  simp only [signUnflipState, signFlipState]
  by_cases hws : w = signW k
  · subst hws; simp
  · rw [if_neg hws, if_neg hws]
    by_cases hwb : w ∈ bitsW k
    · rw [if_pos hwb, if_pos hwb]
      simp only [↓reduceIte]
      cases s w <;> cases s (signW k) <;> rfl
    · rw [if_neg hwb, if_neg hwb]

private theorem cxFanout_ket (ctrl : Wire) (ts : List Wire) (hnd : ts.Nodup) (hnc : ctrl ∉ ts) (s : BasisState) :
    Quantum.run (ts.map (fun w => .CX ctrl w)) (ket s) =
      ket (fun w => if w ∈ ts then s w ^^ s ctrl else s w) := by
  induction ts generalizing s with
  | nil => simp [Quantum.run]
  | cons a as ih =>
    obtain ⟨ha_nas, hnd_as⟩ := List.nodup_cons.mp hnd
    have hca : ctrl ≠ a := fun e => hnc (e ▸ List.mem_cons_self)
    have hnc_as : ctrl ∉ as := fun hm => hnc (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, Quantum.run_cons, applyGate_CX_ket]
    rw [ih hnd_as hnc_as]
    congr 1; funext w
    by_cases hwa : w = a
    · subst hwa; simp [ha_nas, upd]
    · by_cases hwas : w ∈ as
      · simp [hwa, hwas, upd, hca]
      · simp [hwa, hwas, upd]

theorem signW_not_mem_bitsW (k : Nat) : signW k ∉ bitsW k := by
  rw [bitsW, List.mem_range'_1]; simp only [signW]; omega

theorem signEncode_ket (k : Nat) (s : BasisState) :
    Quantum.run (signEncode k) (ket s) = ket (signFlipState k s) := by
  unfold signEncode
  rw [Quantum.run_cons, applyGate_X_ket, cxFanout_ket (signW k) (bitsW k) List.nodup_range' (signW_not_mem_bitsW k)]
  congr 1; funext w
  simp only [signFlipState]
  by_cases hws : w = signW k
  · subst hws; simp [signW_not_mem_bitsW k, upd]
  · rw [if_neg hws]
    by_cases hwb : w ∈ bitsW k
    · simp [hwb, upd, hws]
    · simp [hwb, upd, hws]

theorem signDecode_ket (k : Nat) (t : BasisState) :
    Quantum.run (signDecode k) (ket t) = ket (signUnflipState k t) := by
  unfold signDecode
  rw [Quantum.run_append, cxFanout_ket (signW k) (bitsW k) List.nodup_range' (signW_not_mem_bitsW k)]
  simp only [Quantum.run_cons, Quantum.run_nil, applyGate_X_ket]
  congr 1; funext w
  simp only [signUnflipState]
  by_cases hws : w = signW k
  · subst hws; simp [signW_not_mem_bitsW k, upd]
  · rw [if_neg hws]
    by_cases hwb : w ∈ bitsW k
    · simp [hwb, upd, hws]
    · simp [hwb, upd, hws]

theorem signEncode_wf (k : Nat) : CircuitWellFormed (signEncode k) := by
  intro g hg
  simp only [signEncode, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨w, hw, rfl⟩
  · trivial
  · exact fun he => signW_not_mem_bitsW k (he ▸ hw)

theorem signDecode_wf (k : Nat) : CircuitWellFormed (signDecode k) := by
  intro g hg
  simp only [signDecode, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨w, hw, rfl⟩ | rfl
  · exact fun he => signW_not_mem_bitsW k (he ▸ hw)
  · trivial

theorem signEncode_wires (k : Nat) : circuitWires (signEncode k) ⊆ bankW k := by
  intro w hw
  simp only [signEncode, circuitWires, List.flatMap_cons, List.mem_append, gateWires,
    List.mem_singleton, List.mem_flatMap, List.mem_map] at hw
  rw [bankW, List.mem_range'_1]
  rcases hw with rfl | ⟨g, ⟨u, hu, rfl⟩, hwg⟩
  · simp only [signW]; omega
  · simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
    rw [bitsW, List.mem_range'_1] at hu
    rcases hwg with rfl | rfl
    · simp only [signW]; omega
    · omega

theorem signDecode_wires (k : Nat) : circuitWires (signDecode k) ⊆ bankW k := by
  intro w hw
  simp only [signDecode, circuitWires, List.flatMap_append, List.mem_append, List.mem_flatMap,
    List.mem_map, List.flatMap_cons, List.flatMap_nil, List.append_nil, gateWires, List.mem_singleton] at hw
  rw [bankW, List.mem_range'_1]
  rcases hw with ⟨g, ⟨u, hu, rfl⟩, hwg⟩ | rfl
  · simp only [gateWires, List.mem_cons, List.not_mem_nil, or_false] at hwg
    rw [bitsW, List.mem_range'_1] at hu
    rcases hwg with rfl | rfl
    · simp only [signW]; omega
    · omega
  · simp only [signW]; omega

theorem signEncode_tCount (k : Nat) : ShorECDLP.tCount (signEncode k) = 0 := by
  unfold signEncode ShorECDLP.tCount
  simp only [List.map_cons, List.sum_cons, tCost, zero_add]
  have h0 : ∀ l : List Wire, ((l.map (fun w => Gate.CX (signW k) w)).map tCost).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, tCost, zero_add, ih]
  exact h0 _

theorem signDecode_tCount (k : Nat) : ShorECDLP.tCount (signDecode k) = 0 := by
  unfold signDecode ShorECDLP.tCount
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tCost, add_zero]
  have h0 : ∀ l : List Wire, ((l.map (fun w => Gate.CX (signW k) w)).map tCost).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, tCost, zero_add, ih]
  exact h0 _

theorem signEncode_largePhase_false (k : Nat) : ∀ g ∈ signEncode k, largePhase 21 g = false := by
  intro g hg; simp only [signEncode, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | ⟨_, _, rfl⟩ <;> rfl

theorem signDecode_largePhase_false (k : Nat) : ∀ g ∈ signDecode k, largePhase 21 g = false := by
  intro g hg; simp only [signDecode, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨_, _, rfl⟩ | rfl <;> rfl

theorem bankW_eq_bitsW_append_signW (k : Nat) : bankW k = bitsW k ++ [signW k] := by
  unfold bankW bitsW signW
  simpa using (List.range'_append_1 (s := 855) (m := k) (n := 1)).symm

theorem bankW_sub_support1342k {k : Nat} (hk : k = 16 ∨ k = 17) : bankW k ⊆ support1342k k := by
  intro w hw; rw [bankW, List.mem_range'_1] at hw; rw [mem_support1342k_iff]
  rcases hk with rfl | rfl <;> exact ⟨by omega, fun _ => by omega⟩

theorem bankW_sub_support1342 {k : Nat} (hk : k = 16 ∨ k = 17) : bankW k ⊆ support1342 :=
  (bankW_sub_support1342k hk).trans (support1342k_sub_1342 k)

theorem yWire_not_mem_bankW (k : Nat) : yWire ∉ bankW k := by
  rw [bankW, List.mem_range'_1]; simp only [yWire]; omega

/-- Sign-wrapped raw deterministic body: `signEncode k ; bodyDet1355 ; signDecode k`. -/
def signedRawDet1355 (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) : Straight (2 ^ k) s0 (s0 + bodyDetRawLen k hk) :=
  ((literalProgram (signEncode k)).append (bodyDet1355 k hk s0 k1 k2)).append
    (literalProgram (signDecode k))

/-- Unconditional 1-measurement X-reset on wire `872` at the end of `k = 16` windows (`0` T-gates!). -/
def signedReset872 (k s : Nat) : Straight (2 ^ k) s (s + (if k = 16 then 1 else 0)) :=
  if hk16 : k = 16 then
    castFinish (by simp [hk16]) (sampleUniformBits 872 1 s)
  else
    castFinish (by simp [hk16]) .done

/-- Sign-wrapped deterministic body with unconditional `872` cleanup at `k = 16`. -/
def signedBodyDet1355 (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) : Straight (2 ^ k) s0 (s0 + bodyDetLen k hk) :=
  castFinish (by unfold bodyDetLen; omega)
    ((signedRawDet1355 k hk s0 k1 k2).append (signedReset872 k (s0 + bodyDetRawLen k hk)))

/-- Sign-wrapped full coin-randomized body on `List.range 1321` (`1` reset + `512` coins = `513` bits). -/
def signedBodyCore1355 (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    Straight (2 ^ k) start (start + bodyCoreLen k hk) :=
  let s0 := start + 513
  let k1 : ClVec 256 s0 := slotVec 256 (start + 1) 0 1 s0 (fun i => by omega)
  let k2 : ClVec 256 s0 := slotVec 256 (start + 257) 0 1 s0 (fun i => by omega)
  castFinish (by unfold bodyCoreLen; omega)
    ((sampleUniformBits ybCl0 513 start).append (signedBodyDet1355 k hk s0 k1 k2))

theorem literalProgram_tCount {n s : Nat} (c : Circuit) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((literalProgram (n := n) (s := s) c).instantiate read h).tCount = ShorECDLP.tCount c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change tCost g + ((literalProgram (n := n) (s := s) gs).instantiate read h).tCount =
      tCost g + ShorECDLP.tCount gs
    rw [ih]

theorem literalProgram_removed {n s : Nat} (c : Circuit) (hc : ∀ g ∈ c, largePhase 21 g = false) :
    removed 21 (literalProgram (n := n) (s := s) c) = 0 := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
    change (largePhase 21 g).toNat + removed 21 (literalProgram (n := n) (s := s) gs) = 0
    rw [hc g List.mem_cons_self, Bool.toNat_false, zero_add]
    exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))

private theorem bodyCore_sum15_le {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 r0 : Nat}
    (h1 : a1 ≤ 510) (h2 : a2 ≤ 300000) (h3 : a3 ≤ 13000000) (h4 : a4 ≤ 920000)
    (h5 : a5 ≤ 1600) (h6 : a6 ≤ 1600) (h7 : a7 ≤ 90000) (h8 : a8 ≤ 1600)
    (h9 : a9 ≤ 200000) (h10 : a10 ≤ 1600) (h11 : a11 ≤ 920000) (h12 : a12 ≤ 13000000)
    (h13 : a13 ≤ 300000) (h14 : a14 ≤ 1523) (h15 : a15 ≤ 510) (hr0 : r0 ≤ 1) :
    513 + ((a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15) + r0) ≤ 40000000 := by
  omega

private theorem bodyCore_compile_le_of_eq {p : ECDSAAdd.Program} {t m b : Nat}
    (ht : ECDSAAdd.toffoliCount p = t) (hm : ECDSAAdd.measurementCount p = m) (hb : m + t ≤ b) :
    compileProgLen p ≤ b := by
  have h1 := compileProgLen_le p
  rw [ht, hm] at h1
  exact Nat.le_trans h1 hb

private theorem bodyCore_exactRSubMeas_le (tmp yReg carry : List ECDSAAdd.Wire) (cout cin zpad : ECDSAAdd.Wire)
    (ht : tmp.length = 256) (hy : yReg.length = 256) (hc : carry.length = 256) :
    exactRSubMeas tmp yReg carry cout cin zpad ≤ 1600 := by
  unfold exactRSubMeas; dsimp only
  have hw : (rsubLayout tmp yReg carry cout cin zpad).Widths 256 := ⟨ht, hy, by simp [rsubLayout, hc]⟩
  have h1 := exactRSub_counts (rsubLayout tmp yReg carry cout cin zpad) 256 cNat hw (by decide)
  have h2 := ECDSAAdd.Baselines.normalize_toffoli (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
  exact Nat.le_trans (Nat.add_le_add_left h2 _) (by rw [h1.1, h1.2]; decide)

private theorem bodyCore_yBlindPrePostV3_le (xReg tmp yReg carry : List ECDSAAdd.Wire) (cout cin zpad : ECDSAAdd.Wire)
    (hx : xReg.length = 256) (ht : tmp.length = 256) (hy : yReg.length = 256) (hc : carry.length = 256) :
    yBlindDivPreV4Len ybFK ybFW xReg tmp yReg carry cout cin zpad ≤ 13000000 ∧
    yBlindMulPostV3Len ybFK ybFW xReg tmp yReg carry cout cin zpad ≤ 13000000 := by
  have hwinR : winRSubMeas ybFK ybFW tmp yReg carry cout cin zpad ≤ 800 := by
    have h := winRSubMeas_le (fk := ybFK) (fw := ybFW) tmp yReg carry cout cin zpad
      (by decide) (by decide) (by decide) ht hy hc
    exact h.trans (by unfold ybFK ybFW; decide)
  have hwin : winAddMeas ybFK ybFW tmp yReg carry cout cin zpad ≤ 800 := by
    have h := winAddMeas_le (fk := ybFK) (fw := ybFW) tmp yReg carry cout cin zpad
      (by decide) (by decide) (by decide) ht hy hc
    exact h.trans (by unfold ybFK ybFW; decide)
  have hanf : ∀ r ≤ 5, clQromClearAnfLen (r + 1) 256 ≤ 34000 := by
    intro r hr
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hch_step : ∀ r, r ≤ 5 → signedChunkStepLen ybFK ybFW tmp yReg carry cout cin zpad r ≤ 300000 := by
    intro r hr; unfold signedChunkStepLen
    have hpow1 : 2 ^ (r + 1) ≤ 64 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show r + 1 ≤ 6 by omega)).trans (by decide)
    have hpow2 : 2 ^ r ≤ 32 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans (by decide)
    have ha := hanf r hr
    rw [ht]; omega
  have haux : ∀ (l : List SignedChunk), (∀ ch ∈ l, ch.rest.length ≤ 5) →
      signedChunksTotalLen ybFK ybFW tmp yReg carry cout cin zpad l ≤ 300000 * l.length := by
    intro l; induction l with
    | nil => intro _; simp [signedChunksTotalLen]
    | cons ch tl ih =>
      intro hall; simp only [signedChunksTotalLen, List.length_cons]
      have h1 := hch_step ch.rest.length (hall ch List.mem_cons_self)
      have h2 := ih (fun c hc => hall c (List.mem_cons_of_mem _ hc))
      omega
  have hmem_div : ∀ ch ∈ splitSigned7_36 (xReg.drop 4), ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 36 (xReg.drop 4) ch hch).1; omega
  have hmem_mul : ∀ ch ∈ splitSigned7_35 ((xReg.drop 6).take 245), ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 35 ((xReg.drop 6).take 245) ch hch).1; omega
  have hdiv_ch : signedChunksTotalLen ybFK ybFW tmp yReg carry cout cin zpad (splitSigned7_36 (xReg.drop 4)) ≤ 10800000 :=
    (haux _ hmem_div).trans (Nat.le_trans (Nat.mul_le_mul_left 300000 (splitSignedW_length_le 7 36 _)) (by decide))
  have hmul_ch : signedChunksTotalLen ybFK ybFW tmp yReg carry cout cin zpad (splitSigned7_35 ((xReg.drop 6).take 245)) ≤ 10500000 :=
    (haux _ hmem_mul).trans (Nat.le_trans (Nat.mul_le_mul_left 300000 (splitSignedW_length_le 7 35 _)) (by decide))
  have hmul33d : mulBitsLen (natToBitsMSB 33 c1Div4Const) ≤ 7178 * 33 := by
    have := mulBitsLen_le (natToBitsMSB 33 c1Div4Const); rw [natToBitsMSB_length] at this; exact this
  have hmul32 : mulBitsLen (natToBitsMSB 32 c1DivConst) ≤ 7178 * 32 := by
    have := mulBitsLen_le (natToBitsMSB 32 c1DivConst); rw [natToBitsMSB_length] at this; exact this
  have hmul33 : mulBitsLen (natToBitsMSB 33 c1TailConst) ≤ 7178 * 33 := by
    have := mulBitsLen_le (natToBitsMSB 33 c1TailConst); rw [natToBitsMSB_length] at this; exact this
  have hh4 : (headChunk4 xReg).2.length = 3 := (headChunk4_props xReg hx).1
  have hh6 : (headChunk6 xReg).2.length = 5 := (headChunk6_props xReg hx).1
  have ht5 : (tailChunk5 xReg).2.length = 4 := (tailChunk5_props xReg hx).1
  have hf0d : yBlindFusedDiv4Chunk0Len ybFK ybFW tmp yReg carry cout cin zpad (headChunk4 xReg).2.length ≤ 400000 := by
    rw [hh4]; unfold yBlindFusedDiv4Chunk0Len yBlindFusedDiv4PreLen; rw [ht]
    have ha := hanf 3 (by decide); omega
  have hf0 : yBlindFusedChunk0Len ybFK ybFW tmp yReg carry cout cin zpad (headChunk6 xReg).2.length ≤ 600000 := by
    rw [hh6]; unfold yBlindFusedChunk0Len yBlindFusedChunk0PreLen; rw [ht]
    have ha := hanf 5 (le_refl 5); omega
  have ht5l : yBlindExactTailChunk5Len ybFK ybFW tmp yReg carry cout cin zpad (tailChunk5 xReg).2.length ≤ 200000 := by
    rw [ht5]; unfold yBlindExactTailChunk5Len yBlindExactTailChunk5PreLen; rw [ht]
    have ha := hanf 4 (by decide); omega
  constructor
  · unfold yBlindDivPreV4Len; omega
  · unfold yBlindMulPostV3Len; omega

/-- Tight upper bound `bodyCoreLen k hk ≤ 40,000,000` (`40M` measurement records per window). -/
theorem bodyCoreLen_le (k : Nat) (hk : k = 16 ∨ k = 17) : bodyCoreLen k hk ≤ 40000000 := by
  have hneg : compileProgLen (lowQCondNegY (signW k)) ≤ 510 := by
    have h2 := lowQCondNegY_counts (signW k); exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hxr : compileProgLen lowQXRSub ≤ 1533 := by
    have h2 := lowQXRSub_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hyr : compileProgLen lowQYRSub ≤ 1533 := by
    have h2 := lowQYRSub_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hdmf : compileProgLen (divMod3FwdP k rem1 rem0) ≤ 100 := by
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
    have h2 := divMod3FwdP_counts k hk1 rem1 rem0
    exact bodyCore_compile_le_of_eq h2.1 h2.2 (by rcases hk with rfl | rfl <;> omega)
  have hdmi : compileProgLen (divMod3InvP k rem1 rem0) ≤ 100 := by
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl <;> omega
    have h2 := divMod3InvP_counts k hk1 rem1 rem0
    exact bodyCore_compile_le_of_eq h2.1 h2.2 (by rcases hk with rfl | rfl <;> omega)
  have hsw : compileProgLen swap3P ≤ 1024 := by
    have h2 := swap3P_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hsq : compileProgLen sqcStrkPhys ≤ 90000 := by
    have h2 := sqcStrkPhys_counts; exact bodyCore_compile_le_of_eq h2.1 h2.2 (by decide)
  have hdiv : compileProgLen (pmDivPhys k) ≤ 920000 := by
    have h2 := pmDivMulPhys_counts k; exact bodyCore_compile_le_of_eq h2.1 h2.2.1 (by rcases hk with rfl | rfl <;> decide)
  have hmul : compileProgLen (pmMulPhys k) ≤ 920000 := by
    have h2 := pmDivMulPhys_counts k; exact bodyCore_compile_le_of_eq h2.2.2.1 h2.2.2.2 (by rcases hk with rfl | rfl <;> decide)
  have hpair : loadPairXYLen k ≤ 300000 := by
    unfold loadPairXYLen sskr3StepLen
    generalize compileProgLen lowQXRSub = cx at hxr ⊢
    generalize compileProgLen lowQYRSub = cy at hyr ⊢
    generalize compileProgLen (divMod3FwdP k rem1 rem0) = cf at hdmf ⊢
    generalize compileProgLen (divMod3InvP k rem1 rem0) = ci at hdmi ⊢
    generalize compileProgLen swap3P = csw at hsw ⊢
    rcases hk with rfl | rfl <;> (simp only [ss3Nodes, ss3Limit]; omega)
  have htx : loadTripleXOptLen k ≤ 200000 := by
    unfold loadTripleXOptLen sskr3StepLen
    generalize compileProgLen lowQXRSub = cx at hxr ⊢
    generalize compileProgLen (divMod3FwdP k rem1 rem0) = cf at hdmf ⊢
    generalize compileProgLen (divMod3InvP k rem1 rem0) = ci at hdmi ⊢
    generalize compileProgLen swap3P = csw at hsw ⊢
    rcases hk with rfl | rfl <;> (simp only [ss3Nodes, ss3Limit]; omega)
  have hexRY : winRSubMeas LowQPeripherals.rsubFK LowQPeripherals.rsubFW ybTmp LowQPeripherals.pointY ybCarry ybCout ybCin ybZpad ≤ 1600 :=
    (winRSubMeas_le ybTmp LowQPeripherals.pointY ybCarry ybCout ybCin ybZpad (by decide) (by decide) (by decide) ybTmp_len pointY_len ybCarry_len).trans (by decide)
  have hexRX : winRSubMeas LowQPeripherals.rsubFK LowQPeripherals.rsubFW ybTmp LowQPeripherals.pointX ybCarry ybCout ybCin ybZpad ≤ 1600 :=
    (winRSubMeas_le ybTmp LowQPeripherals.pointX ybCarry ybCout ybCin ybZpad (by decide) (by decide) (by decide) ybTmp_len pointX_len ybCarry_len).trans (by decide)
  have hpp := bodyCore_yBlindPrePostV3_le LowQPeripherals.pointX ybTmp LowQPeripherals.pointY ybCarry ybCout ybCin ybZpad
    pointX_len ybTmp_len pointY_len ybCarry_len
  have hfix : (fixupBackendV3 k hk).fin ≤ 1523 := by
    rcases hk with rfl | rfl <;> simp [fixupBackendV3, fixupSpec16, fixupSpec17]
  have hr0 : (if k = 16 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  unfold bodyCoreLen bodyDetLen bodyDetRawLen
  exact bodyCore_sum15_le hneg hpair hpp.1 hdiv hexRY hexRX hsq hexRX htx hexRY hmul hpp.2 hpair hfix hneg hr0

section SignBodyStatic
attribute [local irreducible] bodyDet1355 bodyDetRawLen bodyDetLen bodyCoreLen sampleUniformBits

private theorem signedReset872_static (k s : Nat) :
    (signedReset872 k s).WellFormed ∧
    removed 21 (signedReset872 k s) = 0 ∧
    (∀ read h, ((signedReset872 k s).instantiate read h).tCount = 0) ∧
    (signedReset872 k s).gateSlots ≤ 2 ∧
    ChallengeMigration.straightWires (signedReset872 k s) ⊆ support1342 := by
  unfold signedReset872
  by_cases hk16 : k = 16
  · subst hk16
    simp only [↓reduceDIte, castFinish_wellFormed, LocalFour.removed_castFinish,
      castFinish_instantiate, castFinish_gateSlots, straightWires_castFinish]
    refine ⟨sampleUniformBits_wellFormed 872 1 s, by rw [sampleUniformBits_removed],
      fun read h => sampleUniformBits_tCount 872 1 s read h,
      by have := sampleUniformBits_slots (n := 2 ^ 16) 872 1 s; omega,
      fun w hw => ?_⟩
    have := sampleUniformBits_wires (n := 2 ^ 16) 872 1 s hw
    simp only [List.mem_singleton] at this; subst this
    exact List.mem_range.mpr (by decide)
  · simp only [hk16, ↓reduceDIte, castFinish_wellFormed, LocalFour.removed_castFinish,
      castFinish_instantiate, castFinish_gateSlots, straightWires_castFinish]
    exact ⟨trivial, rfl, fun _ _ => rfl, Nat.zero_le 2, fun _ h => nomatch h⟩

theorem signedRawDet1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) :
    (signedRawDet1355 k hk s0 k1 k2).WellFormed ∧
    removed 21 (signedRawDet1355 k hk s0 k1 k2) = 0 ∧
    (∀ read h, ((signedRawDet1355 k hk s0 k1 k2).instantiate read h).tCount ≤
      if k = 16 then 5012952 else 5459544) ∧
    (signedRawDet1355 k hk s0 k1 k2).gateSlots ≤ 30000010098 ∧
    ChallengeMigration.straightWires (signedRawDet1355 k hk s0 k1 k2) ⊆ support1342 := by
  have hd := bodyDet1355_static k hk s0 k1 k2
  have hwfE := literalProgram_wellFormed (n := 2 ^ k) (s := s0) (signEncode k) (signEncode_wf k)
  have hwfD := literalProgram_wellFormed (n := 2 ^ k) (s := s0 + bodyDetRawLen k hk) (signDecode k) (signDecode_wf k)
  refine ⟨straight_append_wf (straight_append_wf hwfE hd.1) hwfD, ?_, ?_, ?_, ?_⟩
  · unfold signedRawDet1355
    rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      literalProgram_removed _ (signEncode_largePhase_false k),
      literalProgram_removed _ (signDecode_largePhase_false k), hd.2.1]
  · intro read h
    unfold signedRawDet1355
    have h1 := straight_append_tCount_le (literalProgram (n := 2 ^ k) (s := s0) (signEncode k))
      (bodyDet1355 k hk s0 k1 k2) read h 0 _
      (by rw [literalProgram_tCount, signEncode_tCount])
      (fun h' => bodyDet1355_tCount_bound k hk s0 k1 k2 read h')
    have h2 := straight_append_tCount_le _ (literalProgram (n := 2 ^ k) (s := s0 + bodyDetRawLen k hk) (signDecode k))
      read h _ 0 h1 (fun h' => by rw [literalProgram_tCount, signDecode_tCount])
    exact h2.trans (by omega)
  · unfold signedRawDet1355
    rw [straight_append_gateSlots, straight_append_gateSlots,
      ChallengeMigration.literalProgram_slots, ChallengeMigration.literalProgram_slots]
    have hlenE : (signEncode k).length = k + 1 := by simp [signEncode, bitsW_len]
    have hlenD : (signDecode k).length = k + 1 := by simp [signDecode, bitsW_len]
    have hds := hd.2.2.1
    rcases hk with rfl | rfl <;> omega
  · unfold signedRawDet1355
    rw [straightWires_append, straightWires_append]
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨?_, hd.2.2.2⟩, ?_⟩
    · exact (Schedule26Bridge.literalProgram_straightWires _).trans ((signEncode_wires k).trans (bankW_sub_support1342 hk))
    · exact (Schedule26Bridge.literalProgram_straightWires _).trans ((signDecode_wires k).trans (bankW_sub_support1342 hk))

theorem signedBodyDet1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) :
    (signedBodyDet1355 k hk s0 k1 k2).WellFormed ∧
    removed 21 (signedBodyDet1355 k hk s0 k1 k2) = 0 ∧
    (∀ read h, ((signedBodyDet1355 k hk s0 k1 k2).instantiate read h).tCount ≤
      if k = 16 then 5012952 else 5459544) ∧
    (signedBodyDet1355 k hk s0 k1 k2).gateSlots ≤ 30000010100 ∧
    ChallengeMigration.straightWires (signedBodyDet1355 k hk s0 k1 k2) ⊆ support1342 := by
  have hd := signedRawDet1355_static k hk s0 k1 k2
  have hr := signedReset872_static k (s0 + bodyDetRawLen k hk)
  unfold signedBodyDet1355
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [castFinish_wellFormed]; exact straight_append_wf hd.1 hr.1
  · rw [LocalFour.removed_castFinish, YBlindingQrom.straight_append_removed, hd.2.1, hr.2.1]
  · intro read h
    rw [castFinish_instantiate]
    have h1 := straight_append_tCount_le _ _ read h _ 0 (hd.2.2.1 read h) (fun h' => le_of_eq (hr.2.2.1 read h'))
    exact h1.trans (by omega)
  · rw [castFinish_gateSlots, straight_append_gateSlots]
    have h1 := hd.2.2.2.1; have h2 := hr.2.2.2.1; omega
  · rw [straightWires_castFinish, straightWires_append]
    exact List.append_subset.mpr ⟨hd.2.2.2.2, hr.2.2.2.2⟩

theorem signedBodyCore1355_static (k : Nat) (hk : k = 16 ∨ k = 17) (start : Nat) :
    (signedBodyCore1355 k hk start).WellFormed ∧
    removed 21 (signedBodyCore1355 k hk start) = 0 ∧
    (∀ read h, ((signedBodyCore1355 k hk start).instantiate read h).tCount ≤
      if k = 16 then 5012952 else 5459544) ∧
    (signedBodyCore1355 k hk start).gateSlots ≤ 30000020000 ∧
    ChallengeMigration.straightWires (signedBodyCore1355 k hk start) ⊆ support1342 := by
  have hd := signedBodyDet1355_static k hk (start + 513)
    (slotVec 256 (start + 1) 0 1 (start + 513) (fun i => by omega))
    (slotVec 256 (start + 257) 0 1 (start + 513) (fun i => by omega))
  unfold signedBodyCore1355
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [castFinish_wellFormed]
    exact straight_append_wf (sampleUniformBits_wellFormed ybCl0 513 start) hd.1
  · rw [LocalFour.removed_castFinish, YBlindingQrom.straight_append_removed, sampleUniformBits_removed, hd.2.1]
  · intro read h
    rw [castFinish_instantiate]
    have h1 := straight_append_tCount_le (sampleUniformBits (n := 2 ^ k) ybCl0 513 start) _ read h 0 _
      (le_of_eq (sampleUniformBits_tCount ybCl0 513 start read h)) (fun h' => hd.2.2.1 read h')
    exact h1.trans (by omega)
  · rw [castFinish_gateSlots, straight_append_gateSlots]
    have hs := sampleUniformBits_slots (n := 2 ^ k) ybCl0 513 start
    have hds := hd.2.2.2.1; omega
  · rw [straightWires_castFinish, straightWires_append]
    refine List.append_subset.mpr ⟨fun w hw => ?_, hd.2.2.2.2⟩
    have := sampleUniformBits_wires (n := 2 ^ k) ybCl0 513 start hw
    simp only [List.mem_singleton] at this; subst this
    exact cleanPool810_sub_1342 (List.getElem_mem _)

end SignBodyStatic

attribute [local irreducible] bodyDet1355 bodyDetRawLen bodyDetLen bodyCoreLen sampleUniformBits

/-- Unconditional branch-level bank cleanliness of `signedBodyDet1355`:
    when `k = 17` vacuous; when `k = 16`, `q = 872` and `signedReset872 16` unconditionally resets `872 ↦ false`! -/
theorem signedBodyDet1355_clean_bank (k : Nat) (hk : k = 16 ∨ k = 17) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) (read : ConstantBit (2 ^ k) → Bool) (h_c : Fin s0 → Bool)
    (dBr : InstrumentBranch) (hdBr : dBr ∈ ((signedBodyDet1355 k hk s0 k1 k2).instantiate read h_c).run)
    (q : Wire) (hq17 : q ∈ bankW 17) (hqn : q ∉ (bankW k).reverse)
    (ψ : State) (_hψ : SupportedOn (fun s => s q = false) ψ) :
    SupportedOn (fun s => s q = false) (dBr.kraus ψ) := by
  rcases hk with rfl | rfl
  · have hq872 : q = 872 := by
      simp only [bankW, List.mem_reverse, List.mem_range'_1] at hq17 hqn
      dsimp only [Wire] at hq17 hqn ⊢
      omega
    subst hq872
    unfold signedBodyDet1355 at hdBr
    rw [castFinish_instantiate, Single.append_run_history] at hdBr
    obtain ⟨a, _, hdBr'⟩ := List.mem_flatMap.mp hdBr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hdBr'
    simp only [signedReset872, ↓reduceDIte, castFinish_instantiate] at hb
    have hrun := sampleUniformBits_succ_run (n := 2 ^ 16) 872 0 (s0 + bodyDetRawLen 16 (.inl rfl)) read
      (Single.historyAfter (s0 + bodyDetRawLen 16 (.inl rfl)) h_c a.history)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb
    have hmem := List.forall₂_iff_get.mp hrun
    have hact := (hmem.2 idx hidx (hmem.1 ▸ hidx)).2 (a.kraus ψ)
    dsimp only [List.get_eq_getElem] at hact
    simp only [InstrumentBranch.seq, LinearMap.comp_apply, hact, pow_zero, one_smul]
    exact xResetKraus_clean 872 _ (a.kraus ψ)
  · exact False.elim (hqn (List.mem_reverse.mpr hq17))

/-- Exact signed elliptic-curve increment performed by `signedBodyDet1355` on any `s` whose
    `signFlipState k s` satisfies `GoodDet1355` and `GoodCoins1355`! -/
def signedIdealUpdate (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (t : BasisState) : BasisState :=
  let s' := signFlipState k t
  let a := tableAddressValue (bitsW k) s'
  let C := constantPoint Q (coeffs (rows1355 k a))
  let P := match pointStateCoordinates t with
    | (true, _, _) => (0 : Point)
    | (false, x, y) =>
      if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
  let R := if s' (signW k) then P - C else P + C
  phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState)

theorem signFlipState_pointStateCoordinates (k : Nat) (hk : k = 16 ∨ k = 17) (t : BasisState) :
    pointStateCoordinates (signFlipState k t) = pointStateCoordinates t := by
  have hframe : ∀ w ∈ pointLogicalWires, signFlipState k t w = t w := fun w hw => by
    simp [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_range'_1] at hw
    simp only [signFlipState]
    have hns : w ≠ signW k := fun he => by
      subst he; dsimp only [signW] at hw
      rcases hw with h | h | h
      · rcases hk with rfl | rfl <;> omega
      · rcases hk with rfl | rfl <;> omega
      · rcases hk with rfl | rfl <;> exact absurd h (by decide)
    have hnb : w ∉ bitsW k := fun hb => by
      rw [bitsW, List.mem_range'_1] at hb
      rcases hw with h | h | h
      · rcases hk with rfl | rfl <;> omega
      · rcases hk with rfl | rfl <;> omega
      · subst h; rcases hk with rfl | rfl <;> omega
    rw [if_neg hns, if_neg hnb]
  have hx : wireValues (List.range' 263 256) (signFlipState k t) = wireValues (List.range' 263 256) t :=
    List.map_congr_left (fun w hw => hframe w (by simp [pointLogicalWires, pointCorrectionX, hw]))
  have hy : wireValues (List.range' 580 256) (signFlipState k t) = wireValues (List.range' 580 256) t :=
    List.map_congr_left (fun w hw => hframe w (by simp [pointLogicalWires, pointCorrectionYInf, hw]))
  have h8 : signFlipState k t 838 = t 838 := hframe 838 (by simp [pointLogicalWires, pointCorrectionYInf])
  simp only [pointStateCoordinates, hx, hy, h8]

theorem signUnflip_phaseWord_pointWrite (k : Nat) (hk : k = 16 ∨ k = 17) (t : BasisState) (R : Point) :
    signUnflipState k (phaseWordState (bankW k) (wireValues (bankW k) (signFlipState k t)) (pointWrite R zeroBasisState)) =
      phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState) := by
  have hnd : (bankW k).Nodup := List.nodup_range'
  have hpw_s' : ∀ w ∈ bankW k,
      phaseWordState (bankW k) (wireValues (bankW k) (signFlipState k t)) (pointWrite R zeroBasisState) w =
        signFlipState k t w := fun w hw => by
    have hwr := phaseWordState_word (bankW k) hnd (wireValues (bankW k) (signFlipState k t))
      (List.length_map _) (pointWrite R zeroBasisState)
    exact List.map_inj_left.mp hwr w hw
  have hpw_t : ∀ w ∈ bankW k,
      phaseWordState (bankW k) (wireValues (bankW k) t) (pointWrite R zeroBasisState) w = t w := fun w hw => by
    have hwr := phaseWordState_word (bankW k) hnd (wireValues (bankW k) t)
      (List.length_map _) (pointWrite R zeroBasisState)
    exact List.map_inj_left.mp hwr w hw
  have hsign_mem : signW k ∈ bankW k := by
    rw [bankW, List.mem_range'_1]; simp only [signW]; omega
  have hbits_sub : ∀ w ∈ bitsW k, w ∈ bankW k := fun w hw => by
    rw [bitsW, List.mem_range'_1] at hw; rw [bankW, List.mem_range'_1]; omega
  funext w
  by_cases hwb : w ∈ bankW k
  · rw [hpw_t w hwb]
    simp only [signUnflipState]
    by_cases hws : w = signW k
    · subst hws; rw [if_pos rfl, hpw_s' _ hsign_mem]; simp [signFlipState]
    · rw [if_neg hws]
      have hwb' : w ∈ bitsW k := by
        rw [bankW, List.mem_range'_1] at hwb; rw [bitsW, List.mem_range'_1]
        refine ⟨hwb.1, ?_⟩
        by_contra hge
        apply hws
        exact Nat.le_antisymm (by dsimp only [signW]; omega) (by dsimp only [signW]; omega)
      rw [if_pos hwb', hpw_s' w hwb, hpw_s' _ hsign_mem]
      simp only [signFlipState, if_neg hws, if_pos hwb', if_pos rfl]
      cases t w <;> cases t (signW k) <;> rfl
  · have hns : w ≠ signW k := fun he => hwb (he ▸ hsign_mem)
    have hnb : w ∉ bitsW k := fun hb => hwb (hbits_sub w hb)
    simp only [signUnflipState, if_neg hns, if_neg hnb]
    rw [phaseWordState_frame (bankW k) _ _ w hwb, phaseWordState_frame (bankW k) _ _ w hwb]

private theorem wrap_encode_decode_catCoherent {k s0 fin : Nat} (hk : k = 16 ∨ k = 17)
    (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (h : Fin s0 → Bool)
    (p : Straight (2 ^ k) s0 fin) (P : BasisState → Prop) (F : BasisState → BasisState)
    (hF : ∀ t, P (signFlipState k t) →
      signUnflipState k (F (signFlipState k t)) = signedIdealUpdate k coeffs Q t)
    (hp : ∃ cs : List ℂ,
      List.Forall₂ (fun b c => ∀ t, P t → b.kraus (Prep yWire (ket t)) = c • Prep yWire (ket (F t)))
        (p.instantiate (readConstant coeffs Q) h).run cs ∧
      (cs.map Complex.normSq).sum = 1) :
    CatCoherent yWire
      ((((literalProgram (signEncode k)).append p).append (literalProgram (signDecode k))).instantiate (readConstant coeffs Q) h)
      (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate k coeffs Q))
      (fun t => P (signFlipState k t)) := by
  have hy_nE : yWire ∉ circuitWires (signEncode k) := fun hm => yWire_not_mem_bankW k (signEncode_wires k hm)
  have hy_nD : yWire ∉ circuitWires (signDecode k) := fun hm => yWire_not_mem_bankW k (signDecode_wires k hm)
  obtain ⟨cs, hal, hsum⟩ := hp
  unfold LocalFour.CatCoherent
  rw [Single.append_run_history, Single.append_run_history]
  have hE_run : ((literalProgram (n := 2 ^ k) (s := s0) (signEncode k)).instantiate (readConstant coeffs Q) h).run =
      [{ history := List.nil, kraus := Quantum.run (signEncode k) }] := by
    rw [ChallengeMigration.literalProgram_run]
    change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run (signEncode k)) }] : Instrument) = _
    simp
  have hD_run (h' : Fin fin → Bool) :
      ((literalProgram (n := 2 ^ k) (s := fin) (signDecode k)).instantiate (readConstant coeffs Q) h').run =
      [{ history := List.nil, kraus := Quantum.run (signDecode k) }] := by
    rw [ChallengeMigration.literalProgram_run]
    change ([{ history := List.nil, kraus := LinearMap.id.comp (Quantum.run (signDecode k)) }] : Instrument) = _
    simp
  rw [hE_run]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hhist0 : Single.historyAfter s0 h List.nil = h := by
    funext i; simp [Single.historyAfter, List.ofFn_getElem]
  rw [hhist0]
  simp only [List.flatMap_map, hD_run, List.map_cons, List.map_nil]
  have hflat : ∀ (l : List InstrumentBranch),
      l.flatMap (fun a => [({ history := List.nil, kraus := Quantum.run (signEncode k) } : InstrumentBranch).seq a |>.seq
        { history := List.nil, kraus := Quantum.run (signDecode k) }]) =
      l.map (fun a => (({ history := List.nil, kraus := Quantum.run (signEncode k) } : InstrumentBranch).seq a).seq
        { history := List.nil, kraus := Quantum.run (signDecode k) }) := by
    intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
  rw [hflat]
  refine ⟨cs, List.forall₂_map_left_iff.mpr ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  have hact := hmem.2 idx h1 h2
  intro t hv
  simp only [InstrumentBranch.seq, LinearMap.comp_apply]
  rw [prep_circuit yWire (signEncode k) hy_nE (ket t), signEncode_ket k t,
    hact (signFlipState k t) hv, map_smul, prep_circuit yWire (signDecode k) hy_nD (ket _),
    signDecode_ket k _, Mixed.lmap_ket', hF t hv]

private theorem signedRawDet1355_catCoherent (k : Nat) (hk : k = 16 ∨ k = 17)
    (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) (h : Fin s0 → Bool) :
    CatCoherent yWire
      ((signedRawDet1355 k hk s0 k1 k2).instantiate (readConstant coeffs Q) h)
      (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate k coeffs Q))
      (fun t => GoodDet1355 k coeffs Q (signFlipState k t) ∧
        GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k2 h)
          (signFlipState k t)) := by
  unfold signedRawDet1355
  obtain ⟨cs, hal, hsum⟩ := bodyDet1355_catCoherent k hk coeffs Q s0 k1 k2 h
  refine wrap_encode_decode_catCoherent hk coeffs Q h (bodyDet1355 k hk s0 k1 k2)
    (fun s => GoodDet1355 k coeffs Q s ∧
      GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k2 h) s)
    (fun s =>
      let a := tableAddressValue (bitsW k) s
      let C := constantPoint Q (coeffs (rows1355 k a))
      let P := match pointStateCoordinates s with
        | (true, _, _) => (0 : Point)
        | (false, x, y) => if hns : curve.toAffine.Nonsingular x y then WeierstrassCurve.Affine.Point.some hns else 0
      let R := if s (signW k) then P - C else P + C
      phaseWordState (bankW k) (wireValues (bankW k) s) (pointWrite R zeroBasisState))
    (fun t _ => by
      dsimp only [signedIdealUpdate]
      rw [signFlipState_pointStateCoordinates k hk t]
      exact signUnflip_phaseWord_pointWrite k hk t _)
    ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  intro t hv
  have hact := (hmem.2 idx h1 h2).2.2 t hv
  simpa only [Bool.false_eq_true, ↓reduceIte, one_smul] using hact

theorem signedBodyDet1355_catCoherent (k : Nat) (hk : k = 16 ∨ k = 17)
    (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point) (s0 : Nat)
    (k1 k2 : ClVec 256 s0) (h : Fin s0 → Bool) :
    CatCoherent yWire
      ((signedBodyDet1355 k hk s0 k1 k2).instantiate (readConstant coeffs Q) h)
      (Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate k coeffs Q))
      (fun t => GoodDet1355 k coeffs Q (signFlipState k t) ∧
        GoodCoins1355 k coeffs Q (clVecVal k1 h) (clVecVal k2 h)
          (signFlipState k t)) := by
  obtain ⟨cs, hal, hsum⟩ := signedRawDet1355_catCoherent k hk coeffs Q s0 k1 k2 h
  unfold signedBodyDet1355 LocalFour.CatCoherent
  rw [castFinish_instantiate, Single.append_run_history]
  by_cases hk16 : k = 16
  · subst hk16
    have hprep872 (u : BasisState) (hu : u 872 = false) :
        SupportedOn (fun s => s 872 = false) (Prep yWire (ket u)) := by
      unfold LocalFour.Prep
      exact Schedule26Bridge.circuit_preserves_pred (Catalyst.prepare yWire) (fun s => s 872 = false)
        (fun _ v _ hv hs => by
          have hvy : v = yWire := by
            simp only [Catalyst.prepare, circuitWires, gateWires, List.flatMap_cons, List.flatMap_nil,
              List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> rfl
          subst hvy; simp [upd, yWire, hs]) u hu
    have hu872 (t : BasisState) : signedIdealUpdate 16 coeffs Q t 872 = false := by
      unfold signedIdealUpdate
      rw [phaseWordState_frame (bankW 16) _ _ 872 (by simp [bankW, List.mem_range'_1]),
          pointWrite_frame _ zeroBasisState 872 (by simp [pointLogicalWires, pointCorrectionX, pointCorrectionYInf, List.mem_range'_1])]
      rfl
    let z2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hz2_sq : Complex.normSq z2 = (1 : ℝ) / 2 := by
      simpa [z2] using sqrt2_inv_pow_normSq 1
    have hstep : ∀ (bs : List InstrumentBranch) (ws : List ℂ),
        List.Forall₂ (fun a c => ∀ t,
          GoodDet1355 16 coeffs Q (signFlipState 16 t) ∧
            GoodCoins1355 16 coeffs Q (clVecVal k1 h) (clVecVal k2 h) (signFlipState 16 t) →
          a.kraus (Prep yWire (ket t)) =
            c • Prep yWire ((Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate 16 coeffs Q)) (ket t))) bs ws →
        ∃ ws' : List ℂ,
          List.Forall₂ (fun d c' => ∀ t,
            GoodDet1355 16 coeffs Q (signFlipState 16 t) ∧
              GoodCoins1355 16 coeffs Q (clVecVal k1 h) (clVecVal k2 h) (signFlipState 16 t) →
            d.kraus (Prep yWire (ket t)) =
              c' • Prep yWire ((Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate 16 coeffs Q)) (ket t)))
            (bs.flatMap (fun a =>
              ((signedReset872 16 (s0 + bodyDetRawLen 16 (.inl rfl))).instantiate (readConstant coeffs Q)
                (Single.historyAfter (s0 + bodyDetRawLen 16 (.inl rfl)) h a.history)).run.map a.seq)) ws' ∧
          (ws'.map Complex.normSq).sum = (ws.map Complex.normSq).sum := by
      intro bs ws hbw
      induction hbw with
      | nil => exact ⟨[], .nil, rfl⟩
      | cons hhd htl ih =>
        rename_i a c bs' ws'
        obtain ⟨ws_tl, hal_tl, hsum_tl⟩ := ih
        simp only [List.flatMap_cons, signedReset872, ↓reduceDIte, castFinish_instantiate]
        have hr := sampleUniformBits_run (n := 2 ^ 16) 872 1 (s0 + bodyDetRawLen 16 (.inl rfl)) (readConstant coeffs Q)
          (Single.historyAfter (s0 + bodyDetRawLen 16 (.inl rfl)) h a.history)
        have hlen1 : (fourierOutcomes 1).length = 2 := fourierOutcomes_length 1
        have hmap_pair : List.Forall₂
            (fun d c' => ∀ t,
              GoodDet1355 16 coeffs Q (signFlipState 16 t) ∧
                GoodCoins1355 16 coeffs Q (clVecVal k1 h) (clVecVal k2 h) (signFlipState 16 t) →
              d.kraus (Prep yWire (ket t)) =
                c' • Prep yWire ((Finsupp.lmapDomain ℂ ℂ (signedIdealUpdate 16 coeffs Q)) (ket t)))
            (((sampleUniformBits (n := 2 ^ 16) 872 1 (s0 + bodyDetRawLen 16 (.inl rfl))).instantiate (readConstant coeffs Q)
              (Single.historyAfter (s0 + bodyDetRawLen 16 (.inl rfl)) h a.history)).run.map a.seq)
            ((fourierOutcomes 1).map (fun _ => z2 * c)) := by
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          exact hr.imp (fun b _ ⟨_, hbk⟩ t hv => by
            simp only [InstrumentBranch.seq, LinearMap.comp_apply]
            rw [hhd t hv, map_smul, Mixed.lmap_ket', hbk _ (hprep872 _ (hu872 t)), pow_one, smul_smul, mul_comm c z2])
        refine ⟨(fourierOutcomes 1).map (fun _ => z2 * c) ++ ws_tl, ?_, ?_⟩
        · have happ : ∀ {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β},
              List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
            intro _ _ _ _ _ _ _ h1 h2; induction h1 with | nil => exact h2 | cons x _ ih2 => exact .cons x ih2
          exact happ hmap_pair hal_tl
        · have hconst_sum : ∀ (xs : List (List Bool)),
              (List.map (Complex.normSq ∘ fun _ : List Bool => z2 * c) xs).sum =
                (xs.length : ℝ) * Complex.normSq (z2 * c) := by
            intro xs; induction xs with | nil => simp | cons _ xs ih2 => simp [ih2, add_mul]; ring
          rw [List.map_append, List.sum_append, hsum_tl, List.map_map,
              hconst_sum (fourierOutcomes 1), hlen1, Nat.cast_ofNat, Complex.normSq_mul, hz2_sq]
          simp only [List.map_cons, List.sum_cons]; ring
    obtain ⟨ws', hal', hsum'⟩ := hstep _ _ hal
    exact ⟨ws', hal', hsum'.trans hsum⟩
  · have hdone (h' : Fin (s0 + bodyDetRawLen k hk) → Bool) :
        ((signedReset872 k (s0 + bodyDetRawLen k hk)).instantiate (readConstant coeffs Q) h').run =
          [{ history := List.nil, kraus := LinearMap.id }] := by
      simp [signedReset872, hk16, castFinish_instantiate, Straight.instantiate, AdaptiveCircuit.run]
    simp only [hdone, List.map_cons, List.map_nil]
    have hflat : ∀ (l : List InstrumentBranch),
        l.flatMap (fun a => [a.seq { history := List.nil, kraus := LinearMap.id }]) =
          l.map (fun a => a.seq { history := List.nil, kraus := LinearMap.id }) := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
    rw [hflat]
    refine ⟨cs, List.forall₂_map_left_iff.mpr ?_, hsum⟩
    exact hal.imp (fun a c hac t hv => by
      simp only [InstrumentBranch.seq, LinearMap.id_comp]
      exact hac t hv)

theorem signedGoodCoins_avg_le (k : Nat) (coeffs : Fin (2 ^ k) → PointCoeff) (Q : Point)
    (s : BasisState) (hdet : GoodDet1355 k coeffs Q (signFlipState k s)) :
    ((fourierOutcomes 512).map (fun c =>
      let k1 := boolWordToNat (c.take 256)
      let k2 := boolWordToNat (c.drop 256)
      if GoodCoins1355 k coeffs Q k1 k2 (signFlipState k s) then (0 : ℝ) else 1)).sum ≤
      (2 ^ 512 : ℝ) * coinBadFrac1355 k coeffs Q (signFlipState k s) :=
  goodCoins1355_avg_le k coeffs Q (signFlipState k s) hdet

end
end ShorECDLP.Entrant.SignWrappedBody
end MergePart_Schedule27Core
