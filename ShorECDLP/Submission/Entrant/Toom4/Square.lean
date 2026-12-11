/-
Verified arbitrary-`Y` modular squaring (`X <- (X - Y * Y) mod p`) on `support1612`
using `buildToom4Core` on 1,077 clean pool wires (`propBanks = 4`, `sqG = 15651 = true`)
plus parity negation (`doNeg = !y_0`, 0 T) and pure-symbolic `specializeTrue` (`G = true`)
specialization (`-258 T` on `qprogTqCtrl`, `-2 T` on `carryOutFlagConstK`).

Resource summary:
- Toffolis:     45,675
- Measurements: 45,620
- Records:      91,295
- Gate slots:   620,312 (budget: 8,000,000)
- Wire support: strictly inside `support1612 \ {15652, 15653}`
- Zero `decide +kernel` on gate lists: 100% pure symbolic proofs!

Derived from public Apache-2.0 `ecdsafail-lean` (`MainT4.lean` Toom-4 square core)
for `cryptography.consulting`.
-/
import ShorECDLP.Submission.Entrant.Toom4.SemCore
import ShorECDLP.Submission.Entrant.Toom4.Static

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace ShorECDLP.Entrant.Toom4Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum
open ECDSAAdd.Entrant.W4_Toom4_Square
open ECDSAAdd.Entrant.W4_Toom4_Sem
open ECDSAAdd.Entrant.W4_Toom4_Arith7
open ECDSAAdd.Entrant.W4_Toom4_Sem56
open ECDSAAdd.Entrant.W4_Toom4_Sem7a
open ECDSAAdd.Entrant.W4_Toom4_Sem7b

/-! ## 1. Pure-Symbolic `specializeTrue` & `optHeadTrue` (`G = true`, Zero `decide +kernel`) -/

def specializeTrueInstr (G : Wire) : Instr → Instr
  | .CCX a b t => if a == G then .CX b t else if b == G then .CX a t else .CCX a b t
  | i => i

def specializeTrue (G : Wire) (p : Program) : Program :=
  p.map (specializeTrueInstr G)

def targetIs (G : Wire) : Instr → Bool
  | .X t => t == G
  | .CX _ t => t == G
  | .CCX _ _ t => t == G
  | .measureX t _ _ => t == G

def readOnlyWire (G : Wire) (p : Program) : Prop :=
  ∀ i ∈ p, targetIs G i = false

def ccxWithInstr (G : Wire) : Instr → Nat
  | .CCX a b _ => if a == G || b == G then 1 else 0
  | _ => 0

def ccxWith (G : Wire) (p : Program) : Nat :=
  (p.map (ccxWithInstr G)).sum

theorem specializeTrue_append (G : Wire) (p q : Program) :
    specializeTrue G (p ++ q) = specializeTrue G p ++ specializeTrue G q :=
  List.map_append

theorem readOnlyWire_append (G : Wire) (p q : Program) :
    readOnlyWire G (p ++ q) ↔ readOnlyWire G p ∧ readOnlyWire G q := by
  simp only [readOnlyWire, List.mem_append, or_imp, forall_and]

theorem ccxWith_append (G : Wire) (p q : Program) :
    ccxWith G (p ++ q) = ccxWith G p + ccxWith G q := by
  simp only [ccxWith, List.map_append, List.sum_append]

private theorem instrWires_mem_target {G : Wire} {i : Instr} (ht : targetIs G i = true) :
    G ∈ Instr.wires i := by
  cases i with
  | X t => simp only [targetIs, beq_iff_eq] at ht; subst ht; simp [Instr.wires]
  | CX c t => simp only [targetIs, beq_iff_eq] at ht; subst ht; simp [Instr.wires]
  | CCX a b t => simp only [targetIs, beq_iff_eq] at ht; subst ht; simp [Instr.wires]
  | measureX t c0 c1 => simp only [targetIs, beq_iff_eq] at ht; subst ht; simp [Instr.wires]

private theorem instrWires_mem_ccx {G : Wire} {i : Instr} (h : ccxWithInstr G i ≠ 0) :
    G ∈ Instr.wires i := by
  cases i with
  | X _ | CX _ _ | measureX _ _ _ => simp [ccxWithInstr] at h
  | CCX a b t =>
    simp only [ccxWithInstr] at h
    split_ifs at h with hab
    · simp only [Bool.or_eq_true, beq_iff_eq] at hab
      rcases hab with rfl | rfl <;> simp [Instr.wires]
    · exact absurd rfl h

theorem readOnlyWire_of_not_mem_wires {G : Wire} {p : Program} (hG : G ∉ wires p) :
    readOnlyWire G p := by
  intro i hi
  cases ht : targetIs G i
  · rfl
  · exfalso; apply hG
    have hw := instrWires_mem_target ht
    induction p with
    | nil => cases hi
    | cons j ps ih =>
      simp only [wires, Finset.mem_union]
      rcases List.mem_cons.mp hi with rfl | hps
      · exact Or.inl hw
      · exact Or.inr (ih (fun hm => hG (by simp only [wires, Finset.mem_union]; exact Or.inr hm)) hps)

theorem ccxWith_of_not_mem_wires {G : Wire} {p : Program} (hG : G ∉ wires p) :
    ccxWith G p = 0 := by
  induction p with
  | nil => rfl
  | cons i ps ih =>
    simp only [wires, Finset.mem_union, not_or] at hG
    have h0 : ccxWithInstr G i = 0 := by
      by_contra hne
      exact hG.1 (instrWires_mem_ccx hne)
    simp only [ccxWith, List.map_cons, List.sum_cons, h0, Nat.zero_add]
    exact ih hG.2

theorem specializeTrue_toffoli (G : Wire) (p : Program) :
    toffoliCount (specializeTrue G p) + ccxWith G p = toffoliCount p := by
  induction p with
  | nil => rfl
  | cons i ps ih =>
    cases i with
    | X _ | CX _ _ | measureX _ _ _ =>
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, toffoliCount, ccxWith,
        ccxWithInstr, List.sum_cons] at ih ⊢
      omega
    | CCX a b t =>
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, ccxWith, ccxWithInstr,
        List.sum_cons] at ih ⊢
      by_cases ha : a == G
      · simp only [ha, ↓reduceIte, Bool.true_or, toffoliCount]; omega
      · by_cases hb : b == G
        · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Bool.false_or, toffoliCount]; omega
        · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Bool.or_self, toffoliCount]; omega

theorem specializeTrue_measurements (G : Wire) (p : Program) :
    measurementCount (specializeTrue G p) = measurementCount p := by
  induction p with
  | nil => rfl
  | cons i ps ih =>
    cases i with
    | X _ | CX _ _ | measureX _ _ _ =>
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, measurementCount] at ih ⊢
      omega
    | CCX a b t =>
      simp only [specializeTrue, List.map_cons, specializeTrueInstr] at ih ⊢
      split_ifs <;> simp only [measurementCount] <;> omega

theorem specializeTrue_gateSlots (G : Wire) (p : Program) :
    T4Challenge.gateSlots (specializeTrue G p) = T4Challenge.gateSlots p := by
  induction p with
  | nil => rfl
  | cons i ps ih =>
    cases i with
    | X _ | CX _ _ | measureX _ _ _ =>
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, T4Challenge.gateSlots,
        List.sum_cons, T4Challenge.instructionSlots] at ih ⊢
      omega
    | CCX a b t =>
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, T4Challenge.gateSlots,
        List.sum_cons] at ih ⊢
      split_ifs <;> simp only [T4Challenge.instructionSlots] <;> omega

theorem specializeTrue_wires (G : Wire) (p : Program) :
    wires (specializeTrue G p) ⊆ wires p := by
  induction p with
  | nil => exact Finset.Subset.refl _
  | cons i ps ih =>
    simp only [specializeTrue, List.map_cons, wires]
    refine Finset.union_subset_union ?_ ih
    cases i with
    | X _ | CX _ _ | measureX _ _ _ => exact Finset.Subset.refl _
    | CCX a b t =>
      simp only [specializeTrueInstr]
      split_ifs <;> intro w hw <;> simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      · rcases hw with rfl | rfl <;> simp
      · rcases hw with rfl | rfl <;> simp
      · exact hw

theorem specializeTrue_physical (G : Wire) (p : Program) (hp : GatePhysical p) :
    GatePhysical (specializeTrue G p) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hjp := hp j hj
  cases j with
  | X _ | CX _ _ | measureX _ _ _ => exact hjp
  | CCX a b t =>
    simp only [specializeTrueInstr]
    split_ifs
    · exact hjp.2
    · exact hjp.1
    · exact hjp

private theorem correct_basis (cs : List Correction) (s : State) :
    (correct cs s).basis = s.basis := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z _ => exact ih _
    | CZ _ _ => exact ih _

theorem specializeTrue_run (G : Wire) (p : Program) (hro : readOnlyWire G p)
    (s : State) (m : List Bool) (hG : s.basis G = true) :
    run (specializeTrue G p) m s = run p m s := by
  induction p generalizing s m with
  | nil => rfl
  | cons i ps ih =>
    have hi : targetIs G i = false := hro i List.mem_cons_self
    have hps : readOnlyWire G ps := fun j hj => hro j (List.mem_cons_of_mem i hj)
    cases i with
    | X t =>
      have hne : G ≠ t := fun e => by subst e; simp [targetIs] at hi
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, run]
      exact ih hps _ m (by simp [writeBit, Function.update_of_ne hne, hG])
    | CX c t =>
      have hne : G ≠ t := fun e => by subst e; simp [targetIs] at hi
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, run]
      exact ih hps _ m (by simp [writeBit, Function.update_of_ne hne, hG])
    | measureX t c0 c1 =>
      have hne : G ≠ t := fun e => by subst e; simp [targetIs] at hi
      simp only [specializeTrue, List.map_cons, specializeTrueInstr, run]
      refine ih hps _ m.tail ?_
      simp only [measureAndCorrect]
      split_ifs <;> rw [correct_basis] <;> simp [writeBit, Function.update_of_ne hne, hG]
    | CCX a b t =>
      have hne : G ≠ t := fun e => by subst e; simp [targetIs] at hi
      simp only [specializeTrue, List.map_cons, specializeTrueInstr]
      by_cases ha : a == G
      · have ha' : a = G := beq_iff_eq.mp ha
        subst ha'
        simp only [beq_self_eq_true, ↓reduceIte, run, hG, Bool.true_and]
        exact ih hps _ m (by simp [writeBit, Function.update_of_ne hne, hG])
      · by_cases hb : b == G
        · have hb' : b = G := beq_iff_eq.mp hb
          subst hb'
          simp only [ha, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, run, hG, Bool.and_true]
          exact ih hps _ m (by simp [writeBit, Function.update_of_ne hne, hG])
        · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, run]
          exact ih hps _ m (by simp [writeBit, Function.update_of_ne hne, hG])

/-! Symbolic `readOnlyWire` & `ccxWith` for `qprogTqCtrl` (`258` saved Toffolis!). -/

private theorem gidneyAddCtrlTop_ro_ccx (G : Wire) (A B cs : List Wire) (cin high : Wire)
    (hG : G ∉ cin :: high :: (A ++ B ++ cs))
    (hAB : A.length = B.length) (hA1 : 1 ≤ A.length) (hcs : A.length ≤ cs.length) :
    readOnlyWire G (gidneyAddCtrlTop G A B cs cin high) ∧
    ccxWith G (gidneyAddCtrlTop G A B cs cin high) = A.length + 1 := by
  induction A generalizing B cs cin with
  | nil => simp at hA1
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hGcin : G ≠ cin := fun e => hG (by simp [e])
        have hGhi : G ≠ high := fun e => hG (by simp [e])
        have hGa : G ≠ a := fun e => hG (by simp [e])
        have hGb : G ≠ b := fun e => hG (by simp [e])
        have hGco : G ≠ co := fun e => hG (by simp [e])
        cases as with
        | nil =>
          cases bs with
          | nil =>
            unfold gidneyAddCtrlTop
            refine ⟨?_, ?_⟩
            · intro i hi
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [targetIs, hGcin.symm, hGhi.symm, hGa.symm, hGb.symm, hGco.symm]
            · simp [ccxWith, ccxWithInstr, hGa.symm, hGb.symm]
          | cons _ _ => simp at hAB
        | cons a' as' =>
          cases bs with
          | nil => simp at hAB
          | cons b' bs' =>
            have hGrec : G ∉ co :: high :: ((a' :: as') ++ (b' :: bs') ++ cs') := fun hm => by
              apply hG
              simp only [List.mem_cons, List.mem_append] at hm ⊢
              rcases hm with rfl | rfl | ((h | h) | h)
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            have hrec := ih (b' :: bs') cs' co hGrec
              (by simp only [List.length_cons] at hAB ⊢; omega)
              (by simp) (by simp only [List.length_cons] at hcs ⊢; omega)
            unfold gidneyAddCtrlTop
            rw [readOnlyWire_append, readOnlyWire_append, ccxWith_append, ccxWith_append]
            refine ⟨⟨⟨?_, hrec.1⟩, ?_⟩, ?_⟩
            · intro i hi
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [targetIs, hGcin.symm, hGa.symm, hGb.symm, hGco.symm]
            · intro i hi
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl <;>
                simp [targetIs, hGcin.symm, hGb.symm, hGco.symm]
            · have h1 : ccxWith G [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] = 0 := by
                simp [ccxWith, ccxWithInstr, hGa.symm, hGb.symm]
              have h2 : ccxWith G [.CX a cin, .CCX G cin b, .CX a cin,
                  .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]] = 1 := by
                simp [ccxWith, ccxWithInstr]
              rw [h1, h2, hrec.2]; simp only [List.length_cons]; omega

private theorem cuccaroAddCtrlHybrid_ro_ccx (G : Wire) (A B cs : List Wire) (cin high : Wire)
    (hG : G ∉ cin :: high :: (A ++ B ++ cs))
    (hAB : A.length = B.length) (hA1 : 1 ≤ A.length) (hcs : 1 ≤ cs.length) :
    readOnlyWire G (cuccaroAddCtrlHybrid G A B cs cin high) ∧
    ccxWith G (cuccaroAddCtrlHybrid G A B cs cin high) = A.length + 1 := by
  induction A generalizing B cs cin with
  | nil => simp at hA1
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      unfold cuccaroAddCtrlHybrid
      split_ifs with hle
      · exact gidneyAddCtrlTop_ro_ccx G (a :: as) (b :: bs) cs cin high hG hAB hA1 hle
      · have hGcin : G ≠ cin := fun e => hG (by simp [e])
        have hGa : G ≠ a := fun e => hG (by simp [e])
        have hGb : G ≠ b := fun e => hG (by simp [e])
        have has1 : 1 ≤ as.length := by simp at hle; omega
        have hGrec : G ∉ a :: high :: (as ++ bs ++ cs) := fun hm => by
          apply hG
          simp only [List.mem_cons, List.mem_append] at hm ⊢
          rcases hm with rfl | rfl | ((h | h) | h)
          · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl rfl))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inr h))
        have hrec := ih bs cs a hGrec (by simp at hAB; omega) has1 hcs
        rw [readOnlyWire_append, readOnlyWire_append, ccxWith_append, ccxWith_append]
        refine ⟨⟨⟨?_, hrec.1⟩, ?_⟩, ?_⟩
        · intro i hi
          simp only [ECDSAAdd.Entrant.W4_Toom4_Square.cuccaroMaj, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> simp [targetIs, hGcin.symm, hGa.symm, hGb.symm]
        · intro i hi
          simp only [cuccaroGUma, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> simp [targetIs, hGcin.symm, hGa.symm, hGb.symm]
        · have h1 : ccxWith G (ECDSAAdd.Entrant.W4_Toom4_Square.cuccaroMaj cin b a) = 0 := by
            simp [ECDSAAdd.Entrant.W4_Toom4_Square.cuccaroMaj, ccxWith, ccxWithInstr, hGcin.symm, hGb.symm]
          have h2 : ccxWith G (cuccaroGUma G cin b a) = 1 := by
            simp [cuccaroGUma, ccxWith, ccxWithInstr, hGcin.symm, hGb.symm]
          rw [h1, h2, hrec.2]; simp only [List.length_cons]; omega

private theorem cuccaroAddCtrlHybrid0_ro_ccx (G : Wire) (A B cs : List Wire) (c0 high : Wire)
    (hG : G ∉ c0 :: high :: (A ++ B ++ cs))
    (hAB : A.length = B.length) (hA2 : 2 ≤ A.length) (hcs : 1 ≤ cs.length) :
    readOnlyWire G (cuccaroAddCtrlHybrid0 G A B cs c0 high) ∧
    ccxWith G (cuccaroAddCtrlHybrid0 G A B cs c0 high) = A.length + 1 := by
  cases A with
  | nil => simp at hA2
  | cons a0 as =>
    cases B with
    | nil => simp at hAB
    | cons b0 bs =>
      have hGc0 : G ≠ c0 := fun e => hG (by simp [e])
      have hGa0 : G ≠ a0 := fun e => hG (by simp [e])
      have hGb0 : G ≠ b0 := fun e => hG (by simp [e])
      have hGrec : G ∉ c0 :: high :: (as ++ bs ++ cs) := fun hm => by
        apply hG
        simp only [List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | rfl | ((h | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr h))
      have hrec := cuccaroAddCtrlHybrid_ro_ccx G as bs cs c0 high hGrec
        (by simp at hAB; omega) (by simp at hA2; omega) hcs
      unfold cuccaroAddCtrlHybrid0
      rw [readOnlyWire_append, readOnlyWire_append, ccxWith_append, ccxWith_append]
      refine ⟨⟨⟨?_, hrec.1⟩, ?_⟩, ?_⟩
      · intro i hi; simp at hi; subst hi; simp [targetIs, hGc0.symm]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp [targetIs, hGc0.symm, hGb0.symm]
      · have h1 : ccxWith G [.CCX a0 b0 c0] = 0 := by
          simp [ccxWith, ccxWithInstr, hGa0.symm, hGb0.symm]
        have h2 : ccxWith G [.measureX c0 [] [.CZ a0 b0], .CCX G a0 b0] = 1 := by
          simp [ccxWith, ccxWithInstr]
        rw [h1, h2, hrec.2]; simp only [List.length_cons]; omega

private theorem gidneyLtCtrlTop_ro_ccx (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hG : G ∉ cin :: target :: (B ++ A ++ cs))
    (hBA : B.length = A.length) (hB1 : 1 ≤ B.length) (hcs : B.length ≤ cs.length) :
    readOnlyWire G (gidneyLtCtrlTop G B A cs cin target) ∧
    ccxWith G (gidneyLtCtrlTop G B A cs cin target) = 1 := by
  induction B generalizing A cs cin with
  | nil => simp at hB1
  | cons b bs ih =>
    cases A with
    | nil => simp at hBA
    | cons a as =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hGcin : G ≠ cin := fun e => hG (by simp [e])
        have hGt : G ≠ target := fun e => hG (by simp [e])
        have hGb : G ≠ b := fun e => hG (by simp [e])
        have hGa : G ≠ a := fun e => hG (by simp [e])
        have hGco : G ≠ co := fun e => hG (by simp [e])
        cases bs with
        | nil =>
          cases as with
          | nil =>
            unfold gidneyLtCtrlTop
            refine ⟨?_, ?_⟩
            · intro i hi
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [targetIs, hGcin.symm, hGt.symm, hGb.symm, hGa.symm, hGco.symm]
            · simp [ccxWith, ccxWithInstr, hGa.symm, hGb.symm]
          | cons _ _ => simp at hBA
        | cons b' bs' =>
          cases as with
          | nil => simp at hBA
          | cons a' as' =>
            have hGrec : G ∉ co :: target :: ((b' :: bs') ++ (a' :: as') ++ cs') := fun hm => by
              apply hG
              simp only [List.mem_cons, List.mem_append] at hm ⊢
              rcases hm with rfl | rfl | ((h | h) | h)
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            have hrec := ih (a' :: as') cs' co hGrec
              (by simp only [List.length_cons] at hBA ⊢; omega)
              (by simp) (by simp only [List.length_cons] at hcs ⊢; omega)
            unfold gidneyLtCtrlTop
            rw [readOnlyWire_append, readOnlyWire_append, ccxWith_append, ccxWith_append]
            refine ⟨⟨⟨?_, hrec.1⟩, ?_⟩, ?_⟩
            · intro i hi
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [targetIs, hGcin.symm, hGa.symm, hGb.symm, hGco.symm]
            · intro i hi; simp at hi; subst hi; simp [targetIs, hGco.symm]
            · have h1 : ccxWith G [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] = 0 := by
                simp [ccxWith, ccxWithInstr, hGa.symm, hGb.symm]
              have h2 : ccxWith G [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] = 0 := rfl
              rw [h1, h2, hrec.2]

private theorem cuccaroLtCtrlHybridAux_ro_ccx (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hG : G ∉ cin :: target :: (B ++ A ++ cs))
    (hBA : B.length = A.length) (hB1 : 1 ≤ B.length) (hcs : 1 ≤ cs.length) :
    readOnlyWire G (cuccaroLtCtrlHybridAux G B A cs cin target) ∧
    ccxWith G (cuccaroLtCtrlHybridAux G B A cs cin target) = 1 := by
  induction B generalizing A cs cin with
  | nil => simp at hB1
  | cons b bs ih =>
    cases A with
    | nil => simp at hBA
    | cons a as =>
      unfold cuccaroLtCtrlHybridAux
      split_ifs with hle
      · exact gidneyLtCtrlTop_ro_ccx G (b :: bs) (a :: as) cs cin target hG hBA hB1 hle
      · have hGcin : G ≠ cin := fun e => hG (by simp [e])
        have hGb : G ≠ b := fun e => hG (by simp [e])
        have hGa : G ≠ a := fun e => hG (by simp [e])
        have hbs1 : 1 ≤ bs.length := by simp at hle; omega
        have hGrec : G ∉ a :: target :: (bs ++ as ++ cs) := fun hm => by
          apply hG
          simp only [List.mem_cons, List.mem_append] at hm ⊢
          rcases hm with rfl | rfl | ((h | h) | h)
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inr h))
        have hrec := ih as cs a hGrec (by simp at hBA; omega) hbs1 hcs
        rw [readOnlyWire_append, readOnlyWire_append, ccxWith_append, ccxWith_append]
        refine ⟨⟨⟨?_, hrec.1⟩, ?_⟩, ?_⟩
        · intro i hi
          simp only [ECDSAAdd.Entrant.W4_Toom4_Square.cuccaroMaj, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> simp [targetIs, hGcin.symm, hGa.symm, hGb.symm]
        · intro i hi
          simp only [cuccaroMajInv, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl <;> simp [targetIs, hGcin.symm, hGa.symm, hGb.symm]
        · have h1 : ccxWith G (ECDSAAdd.Entrant.W4_Toom4_Square.cuccaroMaj cin b a) = 0 := by
            simp [ECDSAAdd.Entrant.W4_Toom4_Square.cuccaroMaj, ccxWith, ccxWithInstr, hGcin.symm, hGb.symm]
          have h2 : ccxWith G (cuccaroMajInv cin b a) = 0 := by
            simp [cuccaroMajInv, ccxWith, ccxWithInstr, hGcin.symm, hGb.symm]
          rw [h1, h2, hrec.2]

private theorem cuccaroLtCtrlHybrid0_ro_ccx (G : Wire) (B A cs : List Wire) (c0 target : Wire)
    (hG : G ∉ c0 :: target :: (B ++ A ++ cs))
    (hBA : B.length = A.length) (hB2 : 2 ≤ B.length) (hcs : 1 ≤ cs.length) :
    readOnlyWire G (cuccaroLtCtrlHybrid0 G B A cs c0 target) ∧
    ccxWith G (cuccaroLtCtrlHybrid0 G B A cs c0 target) = 1 := by
  cases B with
  | nil => simp at hB2
  | cons b0 bs =>
    cases A with
    | nil => simp at hBA
    | cons a0 as =>
      have hGc0 : G ≠ c0 := fun e => hG (by simp [e])
      have hGb0 : G ≠ b0 := fun e => hG (by simp [e])
      have hGa0 : G ≠ a0 := fun e => hG (by simp [e])
      have hGrec : G ∉ c0 :: target :: (bs ++ as ++ cs) := fun hm => by
        apply hG
        simp only [List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | rfl | ((h | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
        · exact Or.inr (Or.inr (Or.inr h))
      have hrec := cuccaroLtCtrlHybridAux_ro_ccx G bs as cs c0 target hGrec
        (by simp at hBA; omega) (by simp at hB2; omega) hcs
      have hGnotB : G ∉ wires (notReg (b0 :: bs)) := fun hm => by
        have hsub := (notReg_stat (U := b0 :: bs) (b0 :: bs) (fun _ h => h)).sub G hm
        exact hG (by simp only [List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (Or.inl (Or.inl (List.mem_cons.mp hsub)))))
      unfold cuccaroLtCtrlHybrid0
      rw [readOnlyWire_append, readOnlyWire_append, readOnlyWire_append, readOnlyWire_append,
        ccxWith_append, ccxWith_append, ccxWith_append, ccxWith_append]
      refine ⟨⟨⟨⟨⟨readOnlyWire_of_not_mem_wires hGnotB, ?_⟩, hrec.1⟩, ?_⟩,
        readOnlyWire_of_not_mem_wires hGnotB⟩, ?_⟩
      · intro i hi; simp at hi; subst hi; simp [targetIs, hGc0.symm]
      · intro i hi; simp at hi; subst hi; simp [targetIs, hGc0.symm]
      · have h0 := ccxWith_of_not_mem_wires hGnotB
        have h1 : ccxWith G [.CCX a0 b0 c0] = 0 := by
          simp [ccxWith, ccxWithInstr, hGa0.symm, hGb0.symm]
        have h2 : ccxWith G [.measureX c0 [] [.CZ a0 b0]] = 0 := rfl
        rw [h0, h1, h2, hrec.2]

theorem qprogTqCtrl_ro_ccx (G : Wire) (Wlo out pool : List Wire)
    (hW : Wlo.length = 256) (hO : out.length = 256) (hp : 23 ≤ pool.length)
    (hnd : (G :: (Wlo ++ out ++ pool)).Nodup)
    (hokSub : (subFlagC256Cnt (pool.length - 1)).1 = true) :
    readOnlyWire G (qprogTqCtrl G Wlo out pool).1 ∧
    ccxWith G (qprogTqCtrl G Wlo out pool).1 = 258 := by
  rcases pool with _ | ⟨high, _ | ⟨c0, p1⟩⟩
  · simp at hp
  · simp at hp
  · have hGnot : G ∉ Wlo ++ out ++ high :: c0 :: p1 := (List.nodup_cons.mp hnd).1
    have hndRest : (Wlo ++ out ++ high :: c0 :: p1).Nodup := (List.nodup_cons.mp hnd).2
    have hGnotOut : G ∉ wires (notReg out) := fun hm =>
      hGnot (by have := (notReg_stat (U := out) out (fun _ h => h)).sub G hm; simp [this])
    have hGhigh : G ≠ high := fun e => hGnot (by simp [e])
    have hp1 : 21 ≤ p1.length := by simp at hp; omega
    have hAdd := cuccaroAddCtrlHybrid0_ro_ccx G Wlo out p1 c0 high
      (fun hm => by
        apply hGnot
        simp only [List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | rfl | ((h | h) | h)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr (Or.inr h)))
      (by rw [hW, hO]) (by rw [hW]; decide) (by omega)
    let Usub : List Wire := [high] ++ out ++ (c0 :: p1)
    have hCtxSub : CtxOK Usub ([high] ++ out ++ (c0 :: p1)) :=
      ⟨nodup_of_count_le hndRest (fun w => by
        simp only [List.count_append, List.count_cons, List.count_nil]; omega), fun _ h => h⟩
    have hokSub' : (subFlagC256Cnt (c0 :: p1).length).1 = true := by
      simpa using hokSub
    have hSubSt := subFlagC256_stat high out (c0 :: p1) hCtxSub hO hokSub'
    have hGnotSub : G ∉ wires (subFlagC256 high out (c0 :: p1)).1 := fun hm => by
      have hmem := hSubSt.1.sub G hm
      apply hGnot
      simp only [Usub, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with (h | h) | (h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hSubEq : subFlagC256 high out (c0 :: p1) with ⟨pC, p3⟩
    rw [hSubEq] at hSubSt hGnotSub
    dsimp only at hSubSt hGnotSub
    rcases hp3 : p3 with _ | ⟨c0b, p4⟩
    · have := hSubSt.2.1; rw [hp3] at this; simp at this
    · have hGnotP3 : G ∉ c0b :: p4 := fun hm => by
        have hpos := List.count_pos_iff.mpr hm
        have hcnt := hSubSt.2.2 G
        rw [hp3] at hcnt
        have hpos2 : 0 < (c0 :: p1).count G := by omega
        have hmem := List.count_pos_iff.mp hpos2
        exact hGnot (by simp [hmem])
      have hp4len : 1 ≤ p4.length := by
        have := hSubSt.2.1; rw [hp3] at this; simp at this; omega
      have hLt := cuccaroLtCtrlHybrid0_ro_ccx G out Wlo p4 c0b high
        (fun hm => by
          simp only [List.mem_cons, List.mem_append] at hm
          rcases hm with rfl | rfl | ((h | h) | h)
          · exact hGnotP3 List.mem_cons_self
          · exact hGhigh rfl
          · exact hGnot (by simp [h])
          · exact hGnot (by simp [h])
          · exact hGnotP3 (List.mem_cons_of_mem _ h))
        (by rw [hO, hW]) (by rw [hO]; decide) hp4len
      unfold qprogTqCtrl
      simp only [alloc2, alloc1, release1, hSubEq, hp3]
      rw [readOnlyWire_append, readOnlyWire_append, readOnlyWire_append, readOnlyWire_append,
        readOnlyWire_append, ccxWith_append, ccxWith_append, ccxWith_append, ccxWith_append,
        ccxWith_append]
      have hXro : readOnlyWire G [.X high] := fun i hi => by
        simp at hi; subst hi; simp [targetIs, hGhigh.symm]
      have hXccx : ccxWith G [.X high] = 0 := rfl
      refine ⟨⟨⟨⟨⟨⟨readOnlyWire_of_not_mem_wires hGnotOut, hAdd.1⟩, hXro⟩,
        readOnlyWire_of_not_mem_wires hGnotSub⟩, hXro⟩, hLt.1⟩, ?_⟩
      rw [ccxWith_of_not_mem_wires hGnotOut, hAdd.2, hXccx,
        ccxWith_of_not_mem_wires hGnotSub, hLt.2, hW]

/-! ## 2. Head-Gate Specialization (`optHeadTrue`, `-1 T` on `carryOutFlagConstK`) -/

def optHeadTrue (G : Wire) : Program → Program
  | .CCX a b t :: rest => if a == G then .CX b t :: rest else .CCX a b t :: rest
  | p => p

theorem optHeadTrue_spec (G a b t : Wire) (rest : Program) (hG : a = G) :
    toffoliCount (optHeadTrue G (.CCX a b t :: rest)) + 1 = toffoliCount (.CCX a b t :: rest) ∧
    measurementCount (optHeadTrue G (.CCX a b t :: rest)) = measurementCount (.CCX a b t :: rest) ∧
    T4Challenge.gateSlots (optHeadTrue G (.CCX a b t :: rest)) = T4Challenge.gateSlots (.CCX a b t :: rest) ∧
    wires (optHeadTrue G (.CCX a b t :: rest)) ⊆ wires (.CCX a b t :: rest) ∧
    (GatePhysical (.CCX a b t :: rest) → GatePhysical (optHeadTrue G (.CCX a b t :: rest))) ∧
    (∀ s m, s.basis G = true →
      run (optHeadTrue G (.CCX a b t :: rest)) m s = run (.CCX a b t :: rest) m s) := by
  subst hG
  refine ⟨by simp [optHeadTrue, toffoliCount]; omega,
    by simp [optHeadTrue, measurementCount],
    by simp [optHeadTrue, T4Challenge.gateSlots, T4Challenge.instructionSlots], ?_, ?_, ?_⟩
  · intro w hw
    simp only [optHeadTrue, beq_self_eq_true, ↓reduceIte, wires, Instr.wires,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with (rfl | rfl) | h
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr h
  · intro hp i hi
    simp only [optHeadTrue, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hi
    rcases hi with rfl | hr
    · exact (hp _ List.mem_cons_self).2
    · exact hp _ (List.mem_cons_of_mem _ hr)
  · intro s m hGs
    simp only [optHeadTrue, beq_self_eq_true, ↓reduceIte, run, hGs, Bool.true_and]

private theorem carryOutFlagConstK_head_odd (flag : Wire) (constVal : Nat) (b0 b1 : Wire)
    (bs : List Wire) (co0 : Wire) (cs : List Wire) (cout : Wire) (hodd : constVal % 2 = 1) :
    ∃ rest, carryOutFlagConstK flag constVal (b0 :: b1 :: bs) (co0 :: cs) cout =
      .CCX flag b0 co0 :: rest := by
  unfold carryOutFlagConstK carryOutFlagConstKAux
  simp [hodd]

/-! ## 3. Wire Layout inside `support1612 \ {15652, 15653}` -/

def sqOut      : List Wire := List.range' 263 256
def sqY        : List Wire := List.range' 580 256
def sqY0       : Wire      := 580
def sqM        : List Wire := List.range' 581 255
def sqYLo      : List Wire := List.range' 580 4
def sqYHi      : List Wire := List.range' 584 252
def sqG        : Wire      := 15651
def sqF1       : Wire      := 15654
def sqDoNeg    : Wire      := 15655

def sqPool1077 : List Wire :=
  List.range' 14115 515 ++
  List.range' 14832 48 ++
  List.range' 14883 261 ++
  List.range' 15399 252 ++
  [15654]

def sqCs251 : List Wire := List.range' 14115 251
def sqCs255 : List Wire := List.range' 14115 255

def sqU : List Wire := sqOut ++ sqY ++ [sqG] ++ sqPool1077 ++ [sqDoNeg]

abbrev negC : Nat := 2 ^ 28 + 61

theorem sqOut_length : sqOut.length = 256 := by simp [sqOut]
theorem sqY_length : sqY.length = 256 := by simp [sqY]
theorem sqM_length : sqM.length = 255 := by simp [sqM]
theorem sqYLo_length : sqYLo.length = 4 := by simp [sqYLo]
theorem sqYHi_length : sqYHi.length = 252 := by simp [sqYHi]
theorem sqCs251_length : sqCs251.length = 251 := by simp [sqCs251]
theorem sqCs255_length : sqCs255.length = 255 := by simp [sqCs255]
theorem sqPool1077_length : sqPool1077.length = 1077 := by simp [sqPool1077]

theorem sqY_eq_cons : sqY = sqY0 :: sqM := rfl

theorem sqY_eq_lo_hi : sqY = sqYLo ++ sqYHi := by
  unfold sqY sqYLo sqYHi
  rw [show (256 : Nat) = 4 + 252 from rfl, List.range'_append]

theorem mem_sqPool1077 {w : Wire} :
    w ∈ sqPool1077 ↔
      (14115 ≤ w ∧ w < 14630) ∨ (14832 ≤ w ∧ w < 14880) ∨
      (14883 ≤ w ∧ w < 15144) ∨ (15399 ≤ w ∧ w < 15651) ∨ w = 15654 := by
  simp only [sqPool1077, List.mem_append, List.mem_range'_1, List.mem_singleton, or_assoc]

theorem mem_sqU_bounds {w : Wire} (hw : w ∈ sqU) :
    (263 ≤ w ∧ w < 519) ∨ (580 ≤ w ∧ w < 836) ∨
    (14115 ≤ w ∧ w < 14630) ∨ (14832 ≤ w ∧ w < 14880) ∨
    (14883 ≤ w ∧ w < 15144) ∨ (15399 ≤ w ∧ w < 15652) ∨
    w = 15654 ∨ w = 15655 := by
  simp only [sqU, sqOut, sqY, sqG, sqDoNeg, List.mem_append, List.mem_range'_1,
    List.mem_singleton, mem_sqPool1077] at hw
  dsimp only [Wire] at *
  rcases hw with ((((h | h) | rfl) | h) | rfl)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, by decide⟩)))))
  · rcases h with h | h | h | h | rfl
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private theorem pairwise_lt_range' (s n : Nat) : List.Pairwise (· < ·) (List.range' s n) := by
  induction n generalizing s with
  | zero => simp
  | succ k ih =>
    simp only [List.range'_succ, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih (s + 1)⟩
    rw [List.mem_range'_1] at hx; omega

private theorem pairwise_lt_append_hi {l1 l2 : List Nat} (hi lo : Nat)
    (h1 : List.Pairwise (· < ·) l1) (h2 : List.Pairwise (· < ·) l2)
    (hb1 : ∀ x ∈ l1, x < hi) (hb2 : ∀ x ∈ l2, lo ≤ x) (hle : hi ≤ lo) :
    List.Pairwise (· < ·) (l1 ++ l2) :=
  List.pairwise_append.mpr ⟨h1, h2, fun a ha b hb => by have := hb1 a ha; have := hb2 b hb; omega⟩

theorem sqPool1077_pairwise_lt : List.Pairwise (· < ·) (sqPool1077 : List Nat) := by
  unfold sqPool1077
  have h1 := pairwise_lt_range' 14115 515
  have h2 := pairwise_lt_range' 14832 48
  have h3 := pairwise_lt_range' 14883 261
  have h4 := pairwise_lt_range' 15399 252
  have h5 : List.Pairwise (· < ·) ([15654] : List Nat) := by simp
  have h12 := pairwise_lt_append_hi 14630 14832 h1 h2
    (fun x hx => (List.mem_range'_1.mp hx).2)
    (fun x hx => (List.mem_range'_1.mp hx).1) (by decide)
  have h123 := pairwise_lt_append_hi 14880 14883 h12 h3
    (fun x hx => by simp only [List.mem_append, List.mem_range'_1] at hx; omega)
    (fun x hx => (List.mem_range'_1.mp hx).1) (by decide)
  have h1234 := pairwise_lt_append_hi 15144 15399 h123 h4
    (fun x hx => by simp only [List.mem_append, List.mem_range'_1] at hx; omega)
    (fun x hx => (List.mem_range'_1.mp hx).1) (by decide)
  exact pairwise_lt_append_hi 15651 15654 h1234 h5
    (fun x hx => by simp only [List.mem_append, List.mem_range'_1] at hx; omega)
    (fun x hx => by simp at hx; omega) (by decide)

theorem sqPool1077_nodup : sqPool1077.Nodup :=
  sqPool1077_pairwise_lt.imp (fun h => Nat.ne_of_lt h)

theorem sqU_nodup : sqU.Nodup := by
  unfold sqU
  have h1 : (sqOut ++ sqY).Nodup := List.nodup_append.mpr
    ⟨List.nodup_range', List.nodup_range', fun a ha b hb h => by
      subst h; simp only [sqOut, sqY, List.mem_range'_1] at ha hb
      omega⟩
  have h2 : (sqOut ++ sqY ++ [sqG]).Nodup := List.nodup_append.mpr
    ⟨h1, by simp, fun a ha b hb h => by
      subst h
      simp only [sqOut, sqY, sqG, List.mem_append, List.mem_range'_1, List.mem_singleton] at ha hb
      dsimp only [Wire] at *; omega⟩
  have h3 : (sqOut ++ sqY ++ [sqG] ++ sqPool1077).Nodup := List.nodup_append.mpr
    ⟨h2, sqPool1077_nodup, fun a ha b hb h => by
      subst h
      simp only [sqOut, sqY, sqG, List.mem_append, List.mem_range'_1, List.mem_singleton] at ha
      rw [mem_sqPool1077] at hb
      dsimp only [Wire] at *; omega⟩
  exact List.nodup_append.mpr ⟨h3, by simp, fun a ha b hb h => by
    subst h
    simp only [sqOut, sqY, sqG, sqDoNeg, List.mem_append, List.mem_range'_1, List.mem_singleton,
      mem_sqPool1077] at ha hb
    dsimp only [Wire] at *; omega⟩

theorem sqU_ctxOK : CtxOK sqU sqU := ⟨sqU_nodup, fun _ h => h⟩

private theorem sqCs251_count_le (w : Wire) : sqCs251.count w ≤ sqPool1077.count w := by
  have hnd : sqCs251.Nodup := List.nodup_range'
  by_cases hm : w ∈ sqCs251
  · have h1 : sqCs251.count w = 1 := List.count_eq_one_of_mem hnd hm
    have h2 : w ∈ sqPool1077 := by
      rw [mem_sqPool1077]; simp only [sqCs251, List.mem_range'_1] at hm
      dsimp only [Wire] at *; omega
    have h3 : 1 ≤ sqPool1077.count w := List.count_pos_iff.mpr h2
    omega
  · rw [List.count_eq_zero.mpr hm]; omega

private theorem sqCs255_f1_count_le (w : Wire) :
    (sqCs255 ++ [sqF1]).count w ≤ sqPool1077.count w := by
  have hnd : (sqCs255 ++ [sqF1]).Nodup := List.nodup_append.mpr
    ⟨List.nodup_range', by simp, fun a ha b hb h => by
      subst h; simp only [sqCs255, sqF1, List.mem_range'_1, List.mem_singleton] at ha hb
      dsimp only [Wire] at *; omega⟩
  by_cases hm : w ∈ sqCs255 ++ [sqF1]
  · have h1 : (sqCs255 ++ [sqF1]).count w = 1 := List.count_eq_one_of_mem hnd hm
    have h2 : w ∈ sqPool1077 := by
      rw [mem_sqPool1077]
      simp only [sqCs255, sqF1, List.mem_append, List.mem_range'_1, List.mem_singleton] at hm
      dsimp only [Wire] at *; omega
    have h3 : 1 ≤ sqPool1077.count w := List.count_pos_iff.mpr h2
    omega
  · rw [List.count_eq_zero.mpr hm]; omega

private theorem sqM_count_le (w : Wire) : sqM.count w ≤ sqY.count w := by
  rw [sqY_eq_cons, List.count_cons]; omega

private theorem sqYHi_count_le (w : Wire) : sqYHi.count w ≤ sqY.count w := by
  rw [sqY_eq_lo_hi, List.count_append]; omega

private theorem sqCore_ctxOK : CtxOK sqU (sqOut ++ sqM ++ [sqG] ++ sqPool1077) :=
  sqU_ctxOK.of_count_le (fun w => by
    have hm := sqM_count_le w
    simp only [sqU, List.count_append]; omega)

private theorem sqCore_nodup : (sqOut ++ sqM ++ [sqG] ++ sqPool1077).Nodup :=
  sqCore_ctxOK.nodup

/-! ## 4. Parametric `buildToom4CoreOpt` (`specializeTrue G` on `qprogTq`, `-258 T`) & Concrete Instantiation -/

def buildToom4CoreOpt (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat := 5) (keepBlocks : Bool := true) : Program :=
  let pts := buildToom4CoreParts out M G pool propBanks keepBlocks
  pts.leavesMakeFull ++ pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++
    specializeTrue G pts.qprogTq ++
    pts.foldRev ++ pts.cascadeRev ++ pts.interpRev ++ pts.leavesClearFull

private theorem subFlagC256Cnt_of_qprogTqCtrlCnt {av : Nat}
    (h : (qprogTqCtrlCnt av).1 = true) :
    (subFlagC256Cnt (av - 1)).1 = true := by
  unfold qprogTqCtrlCnt at h
  by_cases hlt : av < 2
  · rw [if_pos hlt] at h; exact absurd h (by decide)
  · rw [if_neg hlt] at h
    rcases he : subFlagC256Cnt (av - 1) with ⟨okC, cC, av'⟩
    rw [he] at h; exact h

section CoreOptParam
attribute [local irreducible] toom4LeavesMake toom4InterpFwd toom4CascadeFwd
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRev toom4LeavesClear
  toom4FoldFwdCnt toom4FoldRevCnt ECDSAAdd.run

/-- Parametric proof (ZERO kernel unfolding on concrete lists!) that `buildToom4CoreOpt`
    shaves exactly `258` Toffolis off `buildToom4Core`, preserves measurements/slots/physicality/wires,
    and agrees identically with `buildToom4Core` whenever `s0.basis G = true` and `AllZero pool s0.basis`. -/
theorem buildToom4CoreOpt_spec_all (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat) (keepBlocks : Bool)
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255)
    (hpb : propBanks ≤ 4) (hpoolLen : 1003 ≤ pool.length)
    (hok : (buildToom4CoreCnt pool.length propBanks keepBlocks).1 = true) :
    (toffoliCount (buildToom4CoreOpt out M G pool propBanks keepBlocks) + 258 =
      toffoliCount (buildToom4Core out M G pool propBanks keepBlocks).1) ∧
    (measurementCount (buildToom4CoreOpt out M G pool propBanks keepBlocks) =
      measurementCount (buildToom4Core out M G pool propBanks keepBlocks).1) ∧
    (T4Challenge.gateSlots (buildToom4CoreOpt out M G pool propBanks keepBlocks) =
      T4Challenge.gateSlots (buildToom4Core out M G pool propBanks keepBlocks).1) ∧
    (wires (buildToom4CoreOpt out M G pool propBanks keepBlocks) ⊆
      wires (buildToom4Core out M G pool propBanks keepBlocks).1) ∧
    (GatePhysical (buildToom4Core out M G pool propBanks keepBlocks).1 →
      GatePhysical (buildToom4CoreOpt out M G pool propBanks keepBlocks)) ∧
    (∀ s0 m, AllZero pool s0.basis → s0.basis G = true →
      run (buildToom4CoreOpt out M G pool propBanks keepBlocks) m s0 =
      run (buildToom4Core out M G pool propBanks keepBlocks).1 m s0) := by
  have hctx : CtxOK (out ++ M ++ [G] ++ pool) (out ++ M ++ [G] ++ pool) := ⟨hnd, fun _ h => h⟩
  unfold buildToom4CoreCnt at hok
  obtain ⟨_r, hsLM⟩ : ∃ z, toom4LeavesMakeCnt pool.length = z := ⟨_, rfl⟩
  rw [hsLM] at hok; rcases _r with ⟨okLM, cLM, av1⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsIF⟩ : ∃ z, toom4InterpFwdCnt av1 = z := ⟨_, rfl⟩
  rw [hsIF] at hok; rcases _r with ⟨okIF, cIF, shIF, av2⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsCF⟩ : ∃ z, toom4CascadeFwdCnt av2 = z := ⟨_, rfl⟩
  rw [hsCF] at hok; rcases _r with ⟨okCF, cCF, shCF, av3⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsFF⟩ : ∃ z, toom4FoldFwdCnt propBanks keepBlocks av3 = z := ⟨_, rfl⟩
  rw [hsFF] at hok; rcases _r with ⟨okFF, cFF, shFF, av4⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsQp⟩ : ∃ z, qprogTqCtrlCnt av4 = z := ⟨_, rfl⟩
  rw [hsQp] at hok; rcases _r with ⟨okQp, cQp, av5⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsFR⟩ : ∃ z, toom4FoldRevCnt shFF av4 = z := ⟨_, rfl⟩
  rw [hsFR] at hok; rcases _r with ⟨okFR, cFR, av6⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsCR⟩ : ∃ z, toom4CascadeRevCnt shCF av6 = z := ⟨_, rfl⟩
  rw [hsCR] at hok; rcases _r with ⟨okCR, cCR, av7⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsIR⟩ : ∃ z, toom4InterpRevCnt shIF av7 = z := ⟨_, rfl⟩
  rw [hsIR] at hok; rcases _r with ⟨okIR, cIR, av8⟩; dsimp (config := { etaStruct := .none }) only at hok
  obtain ⟨_r, hsLC⟩ : ∃ z, toom4LeavesClearCnt av8 = z := ⟨_, rfl⟩
  rw [hsLC] at hok; rcases _r with ⟨okLC, cLC, av9⟩; dsimp (config := { etaStruct := .none }) only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨okLM, okIF⟩, okCF⟩, okFF⟩, okQp⟩, _⟩, _⟩, _⟩, _⟩ := hok
  unfold buildToom4CoreOpt buildToom4Core buildToom4CoreParts
  dsimp (config := { etaStruct := .none }) only
  set y3_0 := (M.drop 191).headD 0
  have hy3_le : ∀ w, [y3_0].count w ≤ M.count w := fun w =>
    count_drop_headD_le (l := M) (k := 191) (by omega) w
  have hOut := outer_stages_spec out M G pool hnd hout hM (by omega)
  dsimp (config := { etaStruct := .none }) only at hOut
  have hLM_st := toom4LeavesMake_stat M pool
    (hctx.of_count_le fun w => by simp only [List.count_append]; omega) hM (by rw [hsLM]; exact okLM)
  rcases hLM : toom4LeavesMake M pool with ⟨leavesMakeFull, leafProgs, leafRegs, p37⟩
  rw [hLM] at hOut; rw [hLM, hsLM] at hLM_st
  dsimp (config := { etaStruct := .none }) only at hOut hLM_st ⊢
  have hIF_st := toom4InterpFwd_stat y3_0 leafRegs p37
    (hctx.of_count_le fun w => by
      have hz1 := hy3_le w; have hz2 := hLM_st.2.2.2 w; simp only [List.count_append]; omega)
    hLM_st.2.1 (by rw [hLM_st.2.2.1, hsIF]; exact okIF)
  rcases hIF : toom4InterpFwd y3_0 leafRegs p37 with ⟨pInterpF, iRegs, iKept, p38⟩
  rw [hIF] at hOut; rw [hIF, hLM_st.2.2.1, hsIF] at hIF_st
  dsimp (config := { etaStruct := .none }) only at hOut hIF_st ⊢
  have hCF_st := toom4CascadeFwd_stat y3_0 iRegs p38
    (hctx.of_count_le fun w => by
      have hz1 := hy3_le w; have hz2 := hLM_st.2.2.2 w; have hz3 := hIF_st.2.2.2.2 w
      simp only [List.count_append]; omega)
    hIF_st.2.1 (by rw [hIF_st.2.2.2.1, hsCF]; exact okCF)
  rcases hCF : toom4CascadeFwd y3_0 iRegs p38 with ⟨pCascF, cSt, p39⟩
  rw [hCF] at hOut; rw [hCF, hIF_st.2.2.2.1, hsCF] at hCF_st
  dsimp (config := { etaStruct := .none }) only at hOut hCF_st ⊢
  have hFF_st := toom4FoldFwd_stat iRegs cSt propBanks keepBlocks p39
    (hctx.of_count_le fun w => by
      have hz1 := hLM_st.2.2.2 w; have hz2 := hIF_st.2.2.2.2 w; have hz3 := hCF_st.2.2.2.2 w
      simp only [List.count_append]; omega)
    hIF_st.2.1 hCF_st.2.2.2.1 (by rw [hCF_st.2.2.1, hsFF]; exact okFF)
  rcases hFF : toom4FoldFwd iRegs cSt propBanks keepBlocks p39 with ⟨pFoldF, fSt, p40⟩
  rw [hFF, hCF_st.2.2.1, hsFF] at hFF_st
  dsimp (config := { etaStruct := .none }) only at hFF_st ⊢
  rcases hQp : qprogTqCtrl G fSt.W_lo out p40 with ⟨pQp, p41⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hFR : toom4FoldRev fSt p41 with ⟨pFoldR, p42⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hCR : toom4CascadeRev y3_0 iRegs cSt p42 with ⟨pCascR, p43⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hIR : toom4InterpRev y3_0 iRegs iKept p43 with ⟨pInterpR, leafRegsBack, p44⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hLC : toom4LeavesClear M leafRegsBack p44 with ⟨leavesClearFull, clearProgs, p45⟩
  dsimp (config := { etaStruct := .none }) only
  -- Prove `readOnlyWire G pQp ∧ ccxWith G pQp = 258`
  obtain ⟨hWhi_len, hH_len, hp39_len, hMid_nd, _, hOutRun⟩ := hOut
  have hnd_fold :
      ((slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
        slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) ++
       (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
        slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128) ++ p39).Nodup :=
    nodup_of_count_le hMid_nd (fun w => by simp only [List.count_append]; omega)
  have hFF_sem0 := toom4FoldFwd_spec iRegs cSt propBanks keepBlocks p39 hWhi_len hH_len hpb
    (by omega) hnd_fold ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  rw [hFF] at hFF_sem0
  dsimp (config := { etaStruct := .none }) only at hFF_sem0
  have hnd_qp : (G :: (fSt.W_lo ++ out ++ p40)).Nodup := by
    have h1 : (fSt.W_lo ++ p40).Nodup := hFF_sem0.2.2.2.2.1
    have hsub : ∀ q ∈ fSt.W_lo ++ p40,
        q ∈ (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
             slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) ++ p39 :=
      fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · exact hFF_sem0.2.2.1 q hq
        · exact List.mem_append_right _ (hFF_sem0.2.2.2.1 q hq)
    exact nodup_of_count_le hMid_nd (fun w => by
      have hc := count_le_of_nodup_subset h1 hsub w
      simp only [List.count_append, ECDSAAdd.Entrant.W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ⊢; omega)
  have hokSub : (subFlagC256Cnt (p40.length - 1)).1 = true := by
    rw [hFF_st.2.2.1]
    exact subFlagC256Cnt_of_qprogTqCtrlCnt (by rw [hsQp]; exact okQp)
  have hQpRC := qprogTqCtrl_ro_ccx G fSt.W_lo out p40 hFF_sem0.1 hout hFF_sem0.2.1 hnd_qp hokSub
  rw [hQp] at hQpRC
  dsimp only at hQpRC
  -- Static metrics & physicality
  have hT := specializeTrue_toffoli G pQp
  have hM_eq := specializeTrue_measurements G pQp
  have hS := specializeTrue_gateSlots G pQp
  have hW := specializeTrue_wires G pQp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append, hM_eq]
  · simp only [T4Challenge.gateSlots_append, hS]
  · simp only [wires_append]
    intro w hw
    simp only [Finset.mem_union] at hw ⊢
    rcases hw with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hW h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · intro hp
    simp only [gatePhysical_append] at hp ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hp.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.2⟩, hp.1.1.1.1.1.1.2⟩,
      hp.1.1.1.1.1.2⟩, specializeTrue_physical G pQp hp.1.1.1.1.2⟩,
      hp.1.1.1.2⟩, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩
  · -- Semantic agreement when `AllZero pool s0.basis` and `s0.basis G = true`
    intro s0 m hp0 hG0
    set pre := (leavesMakeFull ++ pInterpF ++ pCascF) ++ pFoldF
    set suf := pFoldR ++ pCascR ++ pInterpR ++ leavesClearFull
    have hsplitOpt :
        leavesMakeFull ++ pInterpF ++ pCascF ++ pFoldF ++ specializeTrue G pQp ++
          pFoldR ++ pCascR ++ pInterpR ++ leavesClearFull =
        pre ++ specializeTrue G pQp ++ suf := by
      simp only [pre, suf, List.append_assoc]
    have hsplitRaw :
        leavesMakeFull ++ pInterpF ++ pCascF ++ pFoldF ++ pQp ++
          pFoldR ++ pCascR ++ pInterpR ++ leavesClearFull =
        pre ++ pQp ++ suf := by
      simp only [pre, suf, List.append_assoc]
    rw [hsplitOpt, hsplitRaw]
    have hMpre : measurementCount (pre ++ specializeTrue G pQp) = measurementCount (pre ++ pQp) := by
      rw [measurementCount_append pre (specializeTrue G pQp), measurementCount_append pre pQp, hM_eq]
    rw [run_append (pre ++ specializeTrue G pQp) suf, run_append pre (specializeTrue G pQp),
      run_append (pre ++ pQp) suf, run_append pre pQp, hMpre]
    congr 1
    set mPre := (m.take (measurementCount (pre ++ pQp))).take (measurementCount pre)
    have hG4 : (run pre mPre s0).basis G = true := by
      rw [show pre = (leavesMakeFull ++ pInterpF ++ pCascF) ++ pFoldF from rfl,
        run_append (leavesMakeFull ++ pInterpF ++ pCascF) pFoldF]
      set mOutF := mPre.take (measurementCount (leavesMakeFull ++ pInterpF ++ pCascF))
      set mFF := mPre.drop (measurementCount (leavesMakeFull ++ pInterpF ++ pCascF))
      have hS3 := hOutRun s0 mOutF hp0
      obtain ⟨s3, hs3⟩ : ∃ z, run (leavesMakeFull ++ pInterpF ++ pCascF) mOutF s0 = z := ⟨_, rfl⟩
      rw [hs3] at hS3 ⊢
      have hG_not_pool : G ∉ pool :=
        not_mem_of_nodup_count_two hnd
          (fun w => by simp only [List.count_append, ECDSAAdd.Entrant.W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
          (by simp : G ∈ [G])
      have hG_s3 : s3.basis G = true := (hS3.2.2.2.1 G hG_not_pool).trans hG0
      have hFF_sem := toom4FoldFwd_spec iRegs cSt propBanks keepBlocks p39 hWhi_len hH_len hpb
        (by omega) hnd_fold s3 mFF hS3.2.2.1
      rw [hFF] at hFF_sem
      dsimp (config := { etaStruct := .none }) only at hFF_sem
      have hG_not_fold :
          G ∉ (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
            slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) ++
           (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
            slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128) ++ p39 := by
        intro hm
        have hle1 := List.nodup_iff_count_le_one.mp hMid_nd G
        have hpos := List.count_pos_iff.mpr hm
        simp only [List.count_append, List.count_singleton_self] at hle1 hpos
        omega
      exact (hFF_sem.2.2.2.2.2.2.2.2.1 G hG_not_fold).trans hG_s3
    exact specializeTrue_run G pQp hQpRC.1 _ _ hG4

end CoreOptParam

def sqCoreOpt : Program :=
  buildToom4CoreOpt sqOut sqM sqG sqPool1077 4 true

private theorem buildToom4CoreCnt_1077 :
    buildToom4CoreCnt 1077 4 true = (true, ⟨44666, 44353, 612593⟩, 1077) := by
  decide

private theorem sqCoreRaw_stat :
    ProgStat sqU (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1 ⟨44666, 44353, 612593⟩ := by
  have h := buildToom4Core_stat sqOut sqM sqG sqPool1077 4 true
    sqCore_ctxOK sqOut_length sqM_length
    (by rw [sqPool1077_length, buildToom4CoreCnt_1077])
  rw [sqPool1077_length, buildToom4CoreCnt_1077] at h
  exact h.1

private theorem sqCoreOpt_spec_all :
    (toffoliCount sqCoreOpt + 258 = toffoliCount (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1) ∧
    (measurementCount sqCoreOpt = measurementCount (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1) ∧
    (T4Challenge.gateSlots sqCoreOpt = T4Challenge.gateSlots (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1) ∧
    (wires sqCoreOpt ⊆ wires (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1) ∧
    (GatePhysical (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1 → GatePhysical sqCoreOpt) ∧
    (∀ s0 m, AllZero sqPool1077 s0.basis → s0.basis sqG = true →
      run sqCoreOpt m s0 = run (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1 m s0) := by
  rw [sqCoreOpt]
  exact buildToom4CoreOpt_spec_all sqOut sqM sqG sqPool1077 4 true
    sqCore_nodup sqOut_length sqM_length (by decide)
    (by rw [sqPool1077_length]; decide)
    (by rw [sqPool1077_length, buildToom4CoreCnt_1077])

/-! ## 5. Complete Arbitrary-`Y` Wrapper (`toom4SqProg`, `45,675` Toffolis, `45,620` Measurements) -/

def stage1NegY : Program :=
  [.X sqDoNeg, .CX sqY0 sqDoNeg] ++
  fanOut sqDoNeg sqY ++
  subFlagConstK sqDoNeg negC sqYHi sqCs251 none

def co1Raw : Program := carryOutFlagConstK sqG secpC sqOut sqCs255 sqF1
def co2Raw : Program := carryOutFlagConstK sqG ECDSAAdd.p sqOut sqCs255 sqF1

def co1Opt : Program := optHeadTrue sqG co1Raw
def co2Opt : Program := optHeadTrue sqG co2Raw

def stage3FixOut : Program :=
  notReg sqOut ++
  co1Opt ++
  addFlagConstK sqF1 secpC sqOut sqCs255 none ++
  [.X sqF1] ++
  co2Opt

def stage4RestoreY : Program :=
  addFlagConstK sqDoNeg negC sqYHi sqCs251 none ++
  fanOut sqDoNeg sqY ++
  [.CX sqY0 sqDoNeg, .X sqDoNeg]

/-- Final drop-in replacement for `sqProg` in `CornerWire.lean` (`45,675` T, `45,620` M). -/
def toom4SqProg : Program :=
  stage1NegY ++ sqCoreOpt ++ stage3FixOut ++ stage4RestoreY

/-! ## 6. Static Certificates (`toffoliCount`, `measurementCount`, `gateSlots`, `wires`, `GatePhysical`) -/

private theorem gatePhysical_of_instrValid {P : Program}
    (h : ∀ i ∈ P, T4Challenge.instructionValid i) : GatePhysical P := by
  intro i hi
  have hv := h i hi
  cases i with
  | X _ | measureX _ _ _ => trivial
  | CX c t => exact hv
  | CCX a b t => exact ⟨hv.2.1, hv.2.2⟩

private theorem subY_cnt : subFlagConstKCnt negC 252 false = ⟨251, 251, 1539⟩ := by decide
private theorem addY_cnt : addFlagConstKCnt negC 252 false = ⟨251, 251, 1035⟩ := by decide
private theorem co1_cnt : carryOutFlagConstKCnt secpC 256 = ⟨256, 255, 808⟩ := by decide
private theorem addC_cnt : addFlagConstKCnt secpC 256 false = ⟨255, 255, 1057⟩ := by decide
private theorem co2_cnt : carryOutFlagConstKCnt ECDSAAdd.p 256 = ⟨256, 255, 2507⟩ := by decide

private theorem stage1_stat : ProgStat sqU stage1NegY ⟨251, 251, 1797⟩ := by
  unfold stage1NegY
  have hD : sqDoNeg ∈ sqU := by simp only [sqU, List.mem_append, List.mem_singleton]; exact Or.inr trivial
  have hY0 : sqY0 ∈ sqU := by
    simp only [sqU, List.mem_append]; left; left; left; right
    simp only [sqY, sqY0, List.mem_range'_1]; decide
  have hne : sqY0 ≠ sqDoNeg := by decide
  have hpre : ProgStat sqU [.X sqDoNeg, .CX sqY0 sqDoNeg] ⟨0, 0, 2⟩ :=
    ((ProgStat.X hD).append (ProgStat.CX hY0 hD hne)).of_eq rfl
  have hfan : ProgStat sqU (fanOut sqDoNeg sqY) ⟨0, 0, 256⟩ := by
    have hctx : CtxOK sqU (sqDoNeg :: sqY) := sqU_ctxOK.of_count_le (fun w => by
      simp only [sqU, List.count_append, List.count_cons, List.count_nil]; omega)
    exact (fanOut_stat sqDoNeg sqY hctx).of_eq (by rw [sqY_length])
  have hsub : ProgStat sqU (subFlagConstK sqDoNeg negC sqYHi sqCs251 none) ⟨251, 251, 1539⟩ := by
    have hctx : CtxOK sqU ([sqDoNeg] ++ sqYHi ++ sqCs251 ++ ECDSAAdd.Entrant.W4_Toom4_Square.optL none) :=
      sqU_ctxOK.of_count_le (fun w => by
        have hy := sqYHi_count_le w; have hc := sqCs251_count_le w
        simp only [sqU, ECDSAAdd.Entrant.W4_Toom4_Square.optL, List.count_append, List.count_nil]; omega)
    have h := subFlagConstK_stat sqDoNeg negC sqYHi sqCs251 none hctx
      (by rw [sqYHi_length, sqCs251_length])
    exact h.of_eq (by rw [sqYHi_length]; exact subY_cnt)
  exact ((hpre.append hfan).append hsub).of_eq rfl

private theorem stage4_stat : ProgStat sqU stage4RestoreY ⟨251, 251, 1293⟩ := by
  unfold stage4RestoreY
  have hD : sqDoNeg ∈ sqU := by simp only [sqU, List.mem_append, List.mem_singleton]; exact Or.inr trivial
  have hY0 : sqY0 ∈ sqU := by
    simp only [sqU, List.mem_append]; left; left; left; right
    simp only [sqY, sqY0, List.mem_range'_1]; decide
  have hne : sqY0 ≠ sqDoNeg := by decide
  have hadd : ProgStat sqU (addFlagConstK sqDoNeg negC sqYHi sqCs251 none) ⟨251, 251, 1035⟩ := by
    have hctx : CtxOK sqU ([sqDoNeg] ++ sqYHi ++ sqCs251 ++ ECDSAAdd.Entrant.W4_Toom4_Square.optL none) :=
      sqU_ctxOK.of_count_le (fun w => by
        have hy := sqYHi_count_le w; have hc := sqCs251_count_le w
        simp only [sqU, ECDSAAdd.Entrant.W4_Toom4_Square.optL, List.count_append, List.count_nil]; omega)
    have h := addFlagConstK_stat sqDoNeg negC sqYHi sqCs251 none hctx
      (by rw [sqYHi_length, sqCs251_length])
    exact h.of_eq (by rw [sqYHi_length]; exact addY_cnt)
  have hfan : ProgStat sqU (fanOut sqDoNeg sqY) ⟨0, 0, 256⟩ := by
    have hctx : CtxOK sqU (sqDoNeg :: sqY) := sqU_ctxOK.of_count_le (fun w => by
      simp only [sqU, List.count_append, List.count_cons, List.count_nil]; omega)
    exact (fanOut_stat sqDoNeg sqY hctx).of_eq (by rw [sqY_length])
  have hpost : ProgStat sqU [.CX sqY0 sqDoNeg, .X sqDoNeg] ⟨0, 0, 2⟩ :=
    ((ProgStat.CX hY0 hD hne).append (ProgStat.X hD)).of_eq rfl
  exact ((hadd.append hfan).append hpost).of_eq rfl

private theorem co1Raw_stat : ProgStat sqU co1Raw ⟨256, 255, 808⟩ := by
  have hctx : CtxOK sqU ([sqG, sqF1] ++ sqOut ++ sqCs255) := sqU_ctxOK.of_count_le (fun w => by
    have hc := sqCs255_f1_count_le w
    simp only [sqU, List.count_append, List.count_cons, List.count_nil] at hc ⊢; omega)
  have h := carryOutFlagConstK_stat sqG secpC sqOut sqCs255 sqF1 hctx
    (by rw [sqOut_length, sqCs255_length])
  rw [co1Raw]
  exact h.of_eq (by rw [sqOut_length]; exact co1_cnt)

private theorem co2Raw_stat : ProgStat sqU co2Raw ⟨256, 255, 2507⟩ := by
  have hctx : CtxOK sqU ([sqG, sqF1] ++ sqOut ++ sqCs255) := sqU_ctxOK.of_count_le (fun w => by
    have hc := sqCs255_f1_count_le w
    simp only [sqU, List.count_append, List.count_cons, List.count_nil] at hc ⊢; omega)
  have h := carryOutFlagConstK_stat sqG ECDSAAdd.p sqOut sqCs255 sqF1 hctx
    (by rw [sqOut_length, sqCs255_length])
  rw [co2Raw]
  exact h.of_eq (by rw [sqOut_length]; exact co2_cnt)

private theorem co1Raw_head : ∃ rest, co1Raw = .CCX sqG 263 14115 :: rest := by
  rw [co1Raw, show sqOut = 263 :: 264 :: List.range' 265 254 from rfl,
    show sqCs255 = 14115 :: List.range' 14116 254 from rfl]
  exact carryOutFlagConstK_head_odd sqG secpC 263 264 (List.range' 265 254) 14115
    (List.range' 14116 254) sqF1 (by decide)

private theorem co2Raw_head : ∃ rest, co2Raw = .CCX sqG 263 14115 :: rest := by
  rw [co2Raw, show sqOut = 263 :: 264 :: List.range' 265 254 from rfl,
    show sqCs255 = 14115 :: List.range' 14116 254 from rfl]
  exact carryOutFlagConstK_head_odd sqG ECDSAAdd.p 263 264 (List.range' 265 254) 14115
    (List.range' 14116 254) sqF1 (by decide)

private theorem co1Opt_props :
    toffoliCount co1Opt = 255 ∧ measurementCount co1Opt = 255 ∧
    T4Challenge.gateSlots co1Opt = 808 ∧ wires co1Opt ⊆ wires co1Raw ∧
    GatePhysical co1Opt ∧ (∀ s m, s.basis sqG = true → run co1Opt m s = run co1Raw m s) := by
  obtain ⟨rest, hrest⟩ := co1Raw_head
  have hs := optHeadTrue_spec sqG sqG 263 14115 rest rfl
  have hst := co1Raw_stat
  rw [co1Opt, hrest]
  refine ⟨?_, ?_, ?_, hs.2.2.2.1, hs.2.2.2.2.1 (by rw [← hrest]; exact gatePhysical_of_instrValid hst.phys), hs.2.2.2.2.2⟩
  · have h1 := hs.1; have h2 : toffoliCount co1Raw = 256 := hst.tc; rw [hrest] at h2; omega
  · have h1 := hs.2.1; have h2 : measurementCount co1Raw = 255 := hst.mc; rw [hrest] at h2; omega
  · have h1 := hs.2.2.1; have h2 : T4Challenge.gateSlots co1Raw = 808 := hst.sl; rw [hrest] at h2; omega

private theorem co2Opt_props :
    toffoliCount co2Opt = 255 ∧ measurementCount co2Opt = 255 ∧
    T4Challenge.gateSlots co2Opt = 2507 ∧ wires co2Opt ⊆ wires co2Raw ∧
    GatePhysical co2Opt ∧ (∀ s m, s.basis sqG = true → run co2Opt m s = run co2Raw m s) := by
  obtain ⟨rest, hrest⟩ := co2Raw_head
  have hs := optHeadTrue_spec sqG sqG 263 14115 rest rfl
  have hst := co2Raw_stat
  rw [co2Opt, hrest]
  refine ⟨?_, ?_, ?_, hs.2.2.2.1, hs.2.2.2.2.1 (by rw [← hrest]; exact gatePhysical_of_instrValid hst.phys), hs.2.2.2.2.2⟩
  · have h1 := hs.1; have h2 : toffoliCount co2Raw = 256 := hst.tc; rw [hrest] at h2; omega
  · have h1 := hs.2.1; have h2 : measurementCount co2Raw = 255 := hst.mc; rw [hrest] at h2; omega
  · have h1 := hs.2.2.1; have h2 : T4Challenge.gateSlots co2Raw = 2507 := hst.sl; rw [hrest] at h2; omega

private theorem addC_stat : ProgStat sqU (addFlagConstK sqF1 secpC sqOut sqCs255 none) ⟨255, 255, 1057⟩ := by
  have hctx : CtxOK sqU ([sqF1] ++ sqOut ++ sqCs255 ++ ECDSAAdd.Entrant.W4_Toom4_Square.optL none) :=
    sqU_ctxOK.of_count_le (fun w => by
      have hc := sqCs255_f1_count_le w
      simp only [sqU, ECDSAAdd.Entrant.W4_Toom4_Square.optL, List.count_append, List.count_nil] at hc ⊢; omega)
  have h := addFlagConstK_stat sqF1 secpC sqOut sqCs255 none hctx
    (by rw [sqOut_length, sqCs255_length])
  exact h.of_eq (by rw [sqOut_length]; exact addC_cnt)

private theorem notOut_stat : ProgStat sqU (notReg sqOut) ⟨0, 0, 256⟩ := by
  have h := notReg_stat (U := sqU) sqOut (fun w hw => by
    simp only [sqU, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hw))))
  rw [sqOut_length] at h
  exact h

private theorem xF1_stat : ProgStat sqU [.X sqF1] ⟨0, 0, 1⟩ :=
  ProgStat.X (by
    simp only [sqU, List.mem_append]; left; right
    rw [mem_sqPool1077]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem sqCoreOpt_props :
    toffoliCount sqCoreOpt = 44408 ∧ measurementCount sqCoreOpt = 44353 ∧
    T4Challenge.gateSlots sqCoreOpt = 612593 ∧
    wires sqCoreOpt ⊆ wires (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1 ∧
    GatePhysical sqCoreOpt := by
  have hRaw := sqCoreRaw_stat
  have hOpt := sqCoreOpt_spec_all
  refine ⟨?_, ?_, ?_, hOpt.2.2.2.1, hOpt.2.2.2.2.1 (gatePhysical_of_instrValid hRaw.phys)⟩
  · have h1 := hOpt.1; have h2 : toffoliCount (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1 = 44666 := hRaw.tc; omega
  · exact hOpt.2.1.trans hRaw.mc
  · exact hOpt.2.2.1.trans hRaw.sl

section Metrics
attribute [local irreducible] stage1NegY sqCoreOpt co1Raw co1Opt co2Raw co2Opt
  stage3FixOut stage4RestoreY toom4SqProg buildToom4Core buildToom4CoreOpt notReg addFlagConstK

theorem toom4SqProg_counts :
    toffoliCount toom4SqProg = 45675 ∧ measurementCount toom4SqProg = 45620 := by
  have h1t : toffoliCount stage1NegY = 251 := stage1_stat.tc
  have h1m : measurementCount stage1NegY = 251 := stage1_stat.mc
  have hC := sqCoreOpt_props
  have hNt : toffoliCount (notReg sqOut) = 0 := notOut_stat.tc
  have hNm : measurementCount (notReg sqOut) = 0 := notOut_stat.mc
  have hO1 := co1Opt_props
  have hAt : toffoliCount (addFlagConstK sqF1 secpC sqOut sqCs255 none) = 255 := addC_stat.tc
  have hAm : measurementCount (addFlagConstK sqF1 secpC sqOut sqCs255 none) = 255 := addC_stat.mc
  have hXt : toffoliCount [.X sqF1] = 0 := xF1_stat.tc
  have hXm : measurementCount [.X sqF1] = 0 := xF1_stat.mc
  have hO2 := co2Opt_props
  have h4t : toffoliCount stage4RestoreY = 251 := stage4_stat.tc
  have h4m : measurementCount stage4RestoreY = 251 := stage4_stat.mc
  rw [toom4SqProg, stage3FixOut]
  constructor
  · simp only [toffoliCount_append, h1t, hC.1, hNt, hO1.1, hAt, hXt, hO2.1, h4t]
  · simp only [measurementCount_append, h1m, hC.2.1, hNm, hO1.2.1, hAm, hXm, hO2.2.1, h4m]

theorem toom4SqProg_gateSlots_le : T4Challenge.gateSlots toom4SqProg ≤ 620312 := by
  have h1 : T4Challenge.gateSlots stage1NegY = 1797 := stage1_stat.sl
  have hC : T4Challenge.gateSlots sqCoreOpt = 612593 := sqCoreOpt_props.2.2.1
  have hN : T4Challenge.gateSlots (notReg sqOut) = 256 := notOut_stat.sl
  have hO1 : T4Challenge.gateSlots co1Opt = 808 := co1Opt_props.2.2.1
  have hA : T4Challenge.gateSlots (addFlagConstK sqF1 secpC sqOut sqCs255 none) = 1057 := addC_stat.sl
  have hX : T4Challenge.gateSlots [.X sqF1] = 1 := xF1_stat.sl
  have hO2 : T4Challenge.gateSlots co2Opt = 2507 := co2Opt_props.2.2.1
  have h4 : T4Challenge.gateSlots stage4RestoreY = 1293 := stage4_stat.sl
  rw [toom4SqProg, stage3FixOut]
  simp only [T4Challenge.gateSlots_append, h1, hC, hN, hO1, hA, hX, hO2, h4]
  decide

theorem toom4SqProg_physical : GatePhysical toom4SqProg := by
  rw [toom4SqProg, stage3FixOut]
  simp only [gatePhysical_append]
  exact ⟨⟨⟨gatePhysical_of_instrValid stage1_stat.phys, sqCoreOpt_props.2.2.2.2⟩,
    ⟨⟨⟨⟨gatePhysical_of_instrValid notOut_stat.phys, co1Opt_props.2.2.2.2.1⟩,
      gatePhysical_of_instrValid addC_stat.phys⟩,
      gatePhysical_of_instrValid xF1_stat.phys⟩,
      co2Opt_props.2.2.2.2.1⟩⟩,
    gatePhysical_of_instrValid stage4_stat.phys⟩

theorem toom4SqProg_wires_sub : ∀ w ∈ wires toom4SqProg, w ∈ sqU := by
  intro w hw
  rw [toom4SqProg, stage3FixOut] at hw
  simp only [wires_append, Finset.mem_union] at hw
  rcases hw with (((h | h) | ((((h | h) | h) | h) | h)) | h)
  · exact stage1_stat.sub w h
  · exact sqCoreRaw_stat.sub w (sqCoreOpt_props.2.2.2.1 h)
  · exact notOut_stat.sub w h
  · exact co1Raw_stat.sub w (co1Opt_props.2.2.2.1 h)
  · exact addC_stat.sub w h
  · exact xF1_stat.sub w h
  · exact co2Raw_stat.sub w (co2Opt_props.2.2.2.1 h)
  · exact stage4_stat.sub w h

end Metrics

/-! ## 7. End-to-End Semantic Theorem: `X <- (X - Y * Y) mod p` -/

private theorem odd_or_neg_sq_mod (Y : ECDSAAdd.Fp) :
    ((if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val) *
     (if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val)) % ECDSAAdd.p =
      (Y.val * Y.val) % ECDSAAdd.p := by
  split_ifs with hev
  · have hlt : Y.val < ECDSAAdd.p := Y.isLt
    have hcast : (((ECDSAAdd.p - Y.val : Nat) : ZMod ECDSAAdd.p)) = -((Y.val : Nat) : ZMod ECDSAAdd.p) := by
      rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub]
    have hsq : (((ECDSAAdd.p - Y.val) * (ECDSAAdd.p - Y.val) : Nat) : ZMod ECDSAAdd.p) =
        (((Y.val * Y.val : Nat) : ZMod ECDSAAdd.p)) := by
      push_cast; rw [hcast]; ring
    have hv := congrArg ZMod.val hsq
    simpa only [ZMod.val_natCast] using hv
  · rfl

private theorem sub_sq_secpC_mod (X Y : ECDSAAdd.Fp) :
    (X.val + ECDSAAdd.p - ((Y.val * Y.val + secpC) % ECDSAAdd.p)) % ECDSAAdd.p =
      ((X - Y * Y).val + ECDSAAdd.p - secpC) % ECDSAAdd.p := by
  have hp : 0 < ECDSAAdd.p := by decide
  have h1 : (Y.val * Y.val + secpC) % ECDSAAdd.p < ECDSAAdd.p := Nat.mod_lt _ hp
  have h2 : secpC < ECDSAAdd.p := by decide
  have hEqZ : (((X.val + ECDSAAdd.p - ((Y.val * Y.val + secpC) % ECDSAAdd.p) : Nat) : ZMod ECDSAAdd.p)) =
      ((((X - Y * Y).val + ECDSAAdd.p - secpC : Nat) : ZMod ECDSAAdd.p)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self, add_zero, add_zero]
    have hmod : (((Y.val * Y.val + secpC) % ECDSAAdd.p : Nat) : ZMod ECDSAAdd.p) =
        ((Y.val : ZMod ECDSAAdd.p) * (Y.val : ZMod ECDSAAdd.p) + (secpC : ZMod ECDSAAdd.p)) := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    rw [hmod]
    have hX : ((X.val : Nat) : ZMod ECDSAAdd.p) = X := ZMod.natCast_zmod_val X
    have hY : ((Y.val : Nat) : ZMod ECDSAAdd.p) = Y := ZMod.natCast_zmod_val Y
    have hZ : (((X - Y * Y).val : Nat) : ZMod ECDSAAdd.p) = X - Y * Y := ZMod.natCast_zmod_val (X - Y * Y)
    rw [hX, hY, hZ]; ring
  have hv := congrArg ZMod.val hEqZ
  simpa only [ZMod.val_natCast] using hv

private theorem fixOut_arith (Z : Nat) (hZ : Z < ECDSAAdd.p) :
    let W := ECDSAAdd.p - 1 - ((Z + ECDSAAdd.p - secpC) % ECDSAAdd.p)
    let V := 2 ^ 256 - 1 - W
    let f1 := decide (2 ^ 256 ≤ V + secpC)
    (V + (if f1 then secpC else 0)) % 2 ^ 256 = Z ∧
    (!f1 ^^ decide (2 ^ 256 ≤ Z + ECDSAAdd.p)) = false := by
  have hpC : ECDSAAdd.p + secpC = 2 ^ 256 := secpC_add_p
  have hC : secpC < ECDSAAdd.p := by decide
  by_cases hge : secpC ≤ Z
  · have hmod : (Z + ECDSAAdd.p - secpC) % ECDSAAdd.p = Z - secpC := by
      rw [show Z + ECDSAAdd.p - secpC = (Z - secpC) + ECDSAAdd.p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only; rw [hmod]
    have hV : 2 ^ 256 - 1 - (ECDSAAdd.p - 1 - (Z - secpC)) = Z := by omega
    rw [hV]
    have hf : decide (2 ^ 256 ≤ Z + secpC) = false := decide_eq_false (by omega)
    have hf2 : decide (2 ^ 256 ≤ Z + ECDSAAdd.p) = true := decide_eq_true (by omega)
    rw [hf, hf2]
    refine ⟨?_, rfl⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  · have hmod : (Z + ECDSAAdd.p - secpC) % ECDSAAdd.p = Z + ECDSAAdd.p - secpC :=
      Nat.mod_eq_of_lt (by omega)
    dsimp only; rw [hmod]
    have hV : 2 ^ 256 - 1 - (ECDSAAdd.p - 1 - (Z + ECDSAAdd.p - secpC)) = ECDSAAdd.p + Z := by omega
    rw [hV]
    have hf : decide (2 ^ 256 ≤ ECDSAAdd.p + Z + secpC) = true := decide_eq_true (by omega)
    have hf2 : decide (2 ^ 256 ≤ Z + ECDSAAdd.p) = false := decide_eq_false (by omega)
    rw [hf, hf2]
    refine ⟨?_, rfl⟩
    simp only [↓reduceIte]
    rw [show ECDSAAdd.p + Z + secpC = Z + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show Z < 2 ^ 256 by omega)]

section SemProofs
attribute [local irreducible] subFlagConstK addFlagConstK carryOutFlagConstK fanOut notReg
  co1Raw co1Opt co2Raw co2Opt sqCoreOpt buildToom4Core buildToom4CoreOpt

private theorem stage1_spec (Y : ECDSAAdd.Fp) (s0 : State) (m : List Bool)
    (hy : regValue sqY s0.basis = Y.val)
    (hD0 : s0.basis sqDoNeg = false)
    (hp0 : AllZero sqPool1077 s0.basis) :
    let s1 := run stage1NegY m s0
    s1.phase = s0.phase ∧
    s1.basis sqDoNeg = decide (Y.val % 2 = 0) ∧
    (∀ w, w ∉ sqY → w ≠ sqDoNeg → s1.basis w = s0.basis w) ∧
    regValue sqY s1.basis = (if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val) ∧
    (2 * regValue sqM s1.basis + 1) = (if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val) ∧
    AllZero sqPool1077 s1.basis := by
  dsimp only [stage1NegY]
  obtain ⟨m1, m2, m3, hrun3⟩ := ECDSAAdd.Entrant.W4_Toom4_Sem.run_append3
    [.X sqDoNeg, .CX sqY0 sqDoNeg] (fanOut sqDoNeg sqY)
    (subFlagConstK sqDoNeg negC sqYHi sqCs251 none) m s0
  rw [hrun3]
  obtain ⟨sA, hsA⟩ : ∃ z, run [.X sqDoNeg, .CX sqY0 sqDoNeg] m1 s0 = z := ⟨_, rfl⟩
  rw [hsA]
  have hY0_mod : (s0.basis sqY0).toNat = Y.val % 2 := by
    have h := regValue_cons_eq sqY0 sqM s0.basis
    rw [← sqY_eq_cons, hy] at h; cases hb : s0.basis sqY0 <;> simp [hb] at h ⊢ <;> omega
  have hA_ph : sA.phase = s0.phase := by rw [← hsA]; rfl
  have hA_D : sA.basis sqDoNeg = decide (Y.val % 2 = 0) := by
    have hne : sqY0 ≠ sqDoNeg := by decide
    rw [← hsA]
    simp only [run, writeBit, Function.update_self, Function.update_of_ne hne, hD0]
    cases hb : s0.basis sqY0 <;> simp [hb] at hY0_mod ⊢ <;> omega
  have hA_off : ∀ w, w ≠ sqDoNeg → sA.basis w = s0.basis w := fun w hw => by
    rw [← hsA]; simp only [run, writeBit, Function.update_of_ne hw]
  have hA_Y : regValue sqY sA.basis = Y.val := by
    rw [← hy]; apply Arithmetic.regValue_congr; intro w hw
    exact hA_off w (by simp only [sqY, sqDoNeg, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega)
  have hndFan : (sqDoNeg :: sqY).Nodup := nodup_of_count_le sqU_nodup (fun w => by
    simp only [sqU, List.count_append, List.count_cons, List.count_nil]; omega)
  have hFan := ECDSAAdd.Entrant.W4_Toom4_Sem.fanOut_spec sqDoNeg sqY hndFan sA m2
  obtain ⟨sB, hsB⟩ : ∃ z, run (fanOut sqDoNeg sqY) m2 sA = z := ⟨_, rfl⟩
  rw [hsB] at hFan ⊢
  have hB_ph : sB.phase = s0.phase := hFan.1.trans hA_ph
  have hD_not_Y : sqDoNeg ∉ sqY := by simp [sqDoNeg, sqY, List.mem_range'_1]
  have hB_D : sB.basis sqDoNeg = decide (Y.val % 2 = 0) := (hFan.2.2 sqDoNeg hD_not_Y).trans hA_D
  have hB_off : ∀ w, w ∉ sqY → w ≠ sqDoNeg → sB.basis w = s0.basis w := fun w hw1 hw2 =>
    (hFan.2.2 w hw1).trans (hA_off w hw2)
  have hB_Y : regValue sqY sB.basis =
      if Y.val % 2 = 0 then 2 ^ 256 - 1 - Y.val else Y.val := by
    have hv := hFan.2.1
    rw [hA_D, sqY_length, hA_Y] at hv
    by_cases hev : Y.val % 2 = 0
    · rw [decide_eq_true hev] at hv; rw [if_pos hev]; simpa only [↓reduceIte] using hv
    · rw [decide_eq_false hev] at hv; rw [if_neg hev]; simpa only [Bool.false_eq_true, ↓reduceIte] using hv
  have hndSub : (sqDoNeg :: (sqYHi ++ sqCs251 ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none)).Nodup :=
    nodup_of_count_le sqU_nodup (fun w => by
      have h1 := sqYHi_count_le w; have h2 := sqCs251_count_le w
      simp only [sqU, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil]; omega)
  have hzCs : AllZero sqCs251 sB.basis := fun w hw => by
    have hnotY : w ∉ sqY := by simp only [sqCs251, sqY, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    have hneD : w ≠ sqDoNeg := by simp only [sqCs251, sqDoNeg, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    have hmemP : w ∈ sqPool1077 := by
      rw [mem_sqPool1077]; simp only [sqCs251, List.mem_range'_1] at hw; dsimp only [Wire] at *; omega
    exact (hB_off w hnotY hneD).trans (hp0 w hmemP)
  have hSub := subFlagConstK_spec sqDoNeg negC sqYHi sqCs251 none
    (by simp [sqYHi_length]) (by simp [sqYHi_length, sqCs251_length]) hndSub sB m3 hzCs
  obtain ⟨s1, hs1⟩ : ∃ z, run (subFlagConstK sqDoNeg negC sqYHi sqCs251 none) m3 sB = z := ⟨_, rfl⟩
  rw [hs1] at hSub ⊢
  have hD_not_Hi : sqDoNeg ∉ sqYHi ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
    simp [sqDoNeg, sqYHi, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.mem_range'_1]
  have h1_off : ∀ w, w ∉ sqY → w ≠ sqDoNeg → s1.basis w = s0.basis w := fun w hw1 hw2 => by
    have hnotHi : w ∉ sqYHi ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := fun hm => by
      simp only [ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.append_nil] at hm
      exact hw1 (by rw [sqY_eq_lo_hi]; exact List.mem_append_right _ hm)
    exact (hSub.2.1 w hnotHi).trans (hB_off w hw1 hw2)
  have h1_Y : regValue sqY s1.basis = (if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val) := by
    have hlo_eq : regValue sqYLo s1.basis = regValue sqYLo sB.basis := by
      apply Arithmetic.regValue_congr; intro w hw
      have hnotHi : w ∉ sqYHi ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
        simp only [sqYLo, sqYHi, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.append_nil, List.mem_range'_1] at hw ⊢
        dsimp only [Wire] at *; omega
      exact hSub.2.1 w hnotHi
    have hsplit1 : regValue sqY s1.basis = regValue sqYLo s1.basis + 16 * regValue sqYHi s1.basis := by
      rw [sqY_eq_lo_hi, regValue_append_eq, sqYLo_length]; norm_num
    have hsplitB : regValue sqY sB.basis = regValue sqYLo sB.basis + 16 * regValue sqYHi sB.basis := by
      rw [sqY_eq_lo_hi, regValue_append_eq, sqYLo_length]; norm_num
    have hlo_lt : regValue sqYLo sB.basis < 16 := by
      have h := regValue_lt sqYLo sB.basis; rw [sqYLo_length] at h; exact h
    have hhi_lt : regValue sqYHi sB.basis < 2 ^ 252 := by
      have h := regValue_lt sqYHi sB.basis; rw [sqYHi_length] at h; exact h
    have hSubVal := hSub.2.2.1
    rw [sqYHi_length, hB_D] at hSubVal
    by_cases hev : Y.val % 2 = 0
    · simp only [hev, decide_true, ↓reduceIte] at hB_Y hSubVal ⊢
      have hneg_lt : negC < 2 ^ 252 := by decide
      rw [Nat.mod_eq_of_lt hneg_lt] at hSubVal
      have hYlt : Y.val < ECDSAAdd.p := Y.isLt
      have hp_def : ECDSAAdd.p = 2 ^ 256 - 1 - 16 * negC := by decide
      have hge_neg : negC ≤ regValue sqYHi sB.basis := by omega
      have hhi1 : regValue sqYHi s1.basis = regValue sqYHi sB.basis - negC := by
        rw [hSubVal, show 2 ^ 252 + regValue sqYHi sB.basis - negC =
          (regValue sqYHi sB.basis - negC) + 2 ^ 252 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte] at hB_Y hSubVal ⊢
      have hhi1 : regValue sqYHi s1.basis = regValue sqYHi sB.basis := by
        rw [hSubVal, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hhi_lt]
      omega
  have h1_odd : 2 * regValue sqM s1.basis + 1 =
      (if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val) := by
    have hc := regValue_cons_eq sqY0 sqM s1.basis
    rw [← sqY_eq_cons, h1_Y] at hc
    have hp_odd : ECDSAAdd.p % 2 = 1 := by decide
    have hYlt : Y.val < ECDSAAdd.p := Y.isLt
    by_cases hev : Y.val % 2 = 0
    · rw [if_pos hev] at hc ⊢
      have hb : s1.basis sqY0 = true := by
        cases h0 : s1.basis sqY0 with
        | false => simp only [h0, Bool.toNat_false] at hc; omega
        | true => rfl
      rw [hb] at hc; simp only [Bool.toNat_true] at hc; omega
    · rw [if_neg hev] at hc ⊢
      have hb : s1.basis sqY0 = true := by
        cases h0 : s1.basis sqY0 with
        | false => simp only [h0, Bool.toNat_false] at hc; omega
        | true => rfl
      rw [hb] at hc; simp only [Bool.toNat_true] at hc; omega
  have h1_pool : AllZero sqPool1077 s1.basis := fun w hw => by
    have hnotY : w ∉ sqY := by rw [mem_sqPool1077] at hw; simp only [sqY, List.mem_range'_1]; dsimp only [Wire] at *; omega
    have hneD : w ≠ sqDoNeg := by rw [mem_sqPool1077] at hw; simp only [sqDoNeg]; dsimp only [Wire] at *; omega
    exact (h1_off w hnotY hneD).trans (hp0 w hw)
  exact ⟨hSub.1.trans hB_ph, (hSub.2.1 sqDoNeg hD_not_Hi).trans hB_D, h1_off, h1_Y, h1_odd, h1_pool⟩

private theorem regValue_equal_bits (reg : List Wire) (a b : BasisState)
    (h : regValue reg a = regValue reg b) : ∀ w ∈ reg, a w = b w := by
  induction reg with
  | nil => intro _ hw; cases hw
  | cons w ws ih =>
    simp only [regValue_cons_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with hxw | hmem
    · rw [hxw]; cases ha : a w <;> cases hb : b w <;> simp [ha, hb] at h ⊢ <;> omega
    · exact ih (by cases ha : a w <;> cases hb : b w <;> simp [ha, hb] at h <;> omega) x hmem

private theorem stage4_spec (Y : ECDSAAdd.Fp) (sOrig s3 : State) (m : List Bool)
    (hy0 : regValue sqY sOrig.basis = Y.val)
    (hD3 : s3.basis sqDoNeg = decide (Y.val % 2 = 0))
    (hY3 : regValue sqY s3.basis = (if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val))
    (hp3 : AllZero sqPool1077 s3.basis) :
    let s4 := run stage4RestoreY m s3
    s4.phase = s3.phase ∧
    s4.basis sqDoNeg = false ∧
    (∀ w, w ∉ sqY → w ≠ sqDoNeg → s4.basis w = s3.basis w) ∧
    (∀ w ∈ sqY, s4.basis w = sOrig.basis w) ∧
    regValue sqY s4.basis = Y.val := by
  dsimp only [stage4RestoreY]
  obtain ⟨m1, m2, m3, hrun3⟩ := ECDSAAdd.Entrant.W4_Toom4_Sem.run_append3
    (addFlagConstK sqDoNeg negC sqYHi sqCs251 none)
    (fanOut sqDoNeg sqY)
    [.CX sqY0 sqDoNeg, .X sqDoNeg] m s3
  rw [hrun3]
  have hndAdd : (sqDoNeg :: (sqYHi ++ sqCs251 ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none)).Nodup :=
    nodup_of_count_le sqU_nodup (fun w => by
      have h1 := sqYHi_count_le w; have h2 := sqCs251_count_le w
      simp only [sqU, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil]; omega)
  have hzCs : AllZero sqCs251 s3.basis := fun w hw => hp3 w (by
    rw [mem_sqPool1077]; simp only [sqCs251, List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  have hAdd := addFlagConstK_spec sqDoNeg negC sqYHi sqCs251 none
    (by simp [sqYHi_length]) (by simp [sqYHi_length, sqCs251_length]) hndAdd s3 m1 hzCs
  obtain ⟨sA, hsA⟩ : ∃ z, run (addFlagConstK sqDoNeg negC sqYHi sqCs251 none) m1 s3 = z := ⟨_, rfl⟩
  rw [hsA] at hAdd ⊢
  have hD_not_Hi : sqDoNeg ∉ sqYHi ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
    simp [sqDoNeg, sqYHi, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.mem_range'_1]
  have hA_D : sA.basis sqDoNeg = decide (Y.val % 2 = 0) := (hAdd.2.1 sqDoNeg hD_not_Hi).trans hD3
  have hA_Y : regValue sqY sA.basis =
      if Y.val % 2 = 0 then 2 ^ 256 - 1 - Y.val else Y.val := by
    have hlo_eq : regValue sqYLo sA.basis = regValue sqYLo s3.basis := by
      apply Arithmetic.regValue_congr; intro w hw
      have hnotHi : w ∉ sqYHi ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
        simp only [sqYLo, sqYHi, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.append_nil, List.mem_range'_1] at hw ⊢
        dsimp only [Wire] at *; omega
      exact hAdd.2.1 w hnotHi
    have hsplitA : regValue sqY sA.basis = regValue sqYLo sA.basis + 16 * regValue sqYHi sA.basis := by
      rw [sqY_eq_lo_hi, regValue_append_eq, sqYLo_length]; norm_num
    have hsplit3 : regValue sqY s3.basis = regValue sqYLo s3.basis + 16 * regValue sqYHi s3.basis := by
      rw [sqY_eq_lo_hi, regValue_append_eq, sqYLo_length]; norm_num
    have hlo_lt : regValue sqYLo s3.basis < 16 := by
      have h := regValue_lt sqYLo s3.basis; rw [sqYLo_length] at h; exact h
    have hhi_lt : regValue sqYHi s3.basis < 2 ^ 252 := by
      have h := regValue_lt sqYHi s3.basis; rw [sqYHi_length] at h; exact h
    have hAddVal := hAdd.2.2.1
    rw [sqYHi_length, hD3] at hAddVal
    by_cases hev : Y.val % 2 = 0
    · simp only [hev, decide_true, ↓reduceIte] at hY3 hAddVal ⊢
      have hneg_lt : negC < 2 ^ 252 := by decide
      rw [Nat.mod_eq_of_lt hneg_lt] at hAddVal
      have hYlt : Y.val < ECDSAAdd.p := Y.isLt
      have hp_def : ECDSAAdd.p = 2 ^ 256 - 1 - 16 * negC := by decide
      have hpow : 16 * 2 ^ 252 = 2 ^ 256 := by decide
      have hhiA : regValue sqYHi sA.basis = regValue sqYHi s3.basis + negC := by
        rw [hAddVal, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte] at hY3 hAddVal ⊢
      have hhiA : regValue sqYHi sA.basis = regValue sqYHi s3.basis := by
        rw [hAddVal, Nat.add_zero, Nat.mod_eq_of_lt hhi_lt]
      omega
  have hndFan : (sqDoNeg :: sqY).Nodup := nodup_of_count_le sqU_nodup (fun w => by
    simp only [sqU, List.count_append, List.count_cons, List.count_nil]; omega)
  have hFan := ECDSAAdd.Entrant.W4_Toom4_Sem.fanOut_spec sqDoNeg sqY hndFan sA m2
  obtain ⟨sB, hsB⟩ : ∃ z, run (fanOut sqDoNeg sqY) m2 sA = z := ⟨_, rfl⟩
  rw [hsB] at hFan ⊢
  have hD_not_Y : sqDoNeg ∉ sqY := by simp [sqDoNeg, sqY, List.mem_range'_1]
  have hB_D : sB.basis sqDoNeg = decide (Y.val % 2 = 0) := (hFan.2.2 sqDoNeg hD_not_Y).trans hA_D
  have hB_Y : regValue sqY sB.basis = Y.val := by
    have hv := hFan.2.1
    rw [hA_D, sqY_length] at hv
    by_cases hev : Y.val % 2 = 0
    · rw [if_pos hev] at hA_Y
      simp only [decide_eq_true hev, ↓reduceIte, hA_Y] at hv
      have hYlt : Y.val < 2 ^ 256 := lt_trans Y.isLt (by decide)
      omega
    · rw [if_neg hev] at hA_Y
      simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte, hA_Y] at hv
      exact hv
  obtain ⟨s4, hs4⟩ : ∃ z, run [.CX sqY0 sqDoNeg, .X sqDoNeg] m3 sB = z := ⟨_, rfl⟩
  rw [hs4]
  have hne : sqY0 ≠ sqDoNeg := by decide
  have hB_Y0 : (sB.basis sqY0).toNat = Y.val % 2 := by
    have hc := regValue_cons_eq sqY0 sqM sB.basis
    rw [← sqY_eq_cons, hB_Y] at hc
    cases hb : sB.basis sqY0 <;> simp only [hb, Bool.toNat_false, Bool.toNat_true] at hc ⊢ <;> omega
  have h4_ph : s4.phase = sB.phase := by rw [← hs4]; rfl
  have h4_D : s4.basis sqDoNeg = false := by
    rw [← hs4]
    simp only [run, writeBit, Function.update_self, Function.update_of_ne hne, hB_D]
    cases hb : sB.basis sqY0 <;> simp only [hb, Bool.toNat_false, Bool.toNat_true] at hB_Y0 ⊢
    · rw [decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false (by omega)]; rfl
  have h4_offD : ∀ w, w ≠ sqDoNeg → s4.basis w = sB.basis w := fun w hw => by
    rw [← hs4]; simp only [run, writeBit, Function.update_of_ne hw]
  have h4_Y : regValue sqY s4.basis = Y.val := by
    rw [← hB_Y]; apply Arithmetic.regValue_congr; intro w hw
    exact h4_offD w (fun e => hD_not_Y (e ▸ hw))
  have h4_Ybits : ∀ w ∈ sqY, s4.basis w = sOrig.basis w :=
    regValue_equal_bits sqY s4.basis sOrig.basis (h4_Y.trans hy0.symm)
  have h4_off : ∀ w, w ∉ sqY → w ≠ sqDoNeg → s4.basis w = s3.basis w := fun w hw1 hw2 => by
    have hnotHi : w ∉ sqYHi ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := fun hm => by
      simp only [ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.append_nil] at hm
      exact hw1 (by rw [sqY_eq_lo_hi]; exact List.mem_append_right _ hm)
    exact (h4_offD w hw2).trans ((hFan.2.2 w hw1).trans (hAdd.2.1 w hnotHi))
  exact ⟨h4_ph.trans (hFan.1.trans hAdd.1), h4_D, h4_off, h4_Ybits, h4_Y⟩

private theorem stage3_spec (Z : Nat) (hZ : Z < ECDSAAdd.p) (s2 : State) (m : List Bool)
    (hOut : regValue sqOut s2.basis = ECDSAAdd.p - 1 - ((Z + ECDSAAdd.p - secpC) % ECDSAAdd.p))
    (hG : s2.basis sqG = true)
    (hp2 : AllZero sqPool1077 s2.basis) :
    let s3 := run stage3FixOut m s2
    s3.phase = s2.phase ∧
    regValue sqOut s3.basis = Z ∧
    (∀ w, w ∉ sqOut → s3.basis w = s2.basis w) ∧
    AllZero sqPool1077 s3.basis := by
  dsimp only [stage3FixOut]
  obtain ⟨m1, m2, m345, hrunA⟩ := ECDSAAdd.Entrant.W4_Toom4_Sem.run_append3
    (notReg sqOut) co1Opt (addFlagConstK sqF1 secpC sqOut sqCs255 none ++ [.X sqF1] ++ co2Opt) m s2
  rw [show notReg sqOut ++ co1Opt ++ addFlagConstK sqF1 secpC sqOut sqCs255 none ++ [.X sqF1] ++ co2Opt =
    notReg sqOut ++ co1Opt ++ (addFlagConstK sqF1 secpC sqOut sqCs255 none ++ [.X sqF1] ++ co2Opt) by
    simp only [List.append_assoc], hrunA]
  obtain ⟨m3, m4, m5, hrunB⟩ := ECDSAAdd.Entrant.W4_Toom4_Sem.run_append3
    (addFlagConstK sqF1 secpC sqOut sqCs255 none) [.X sqF1] co2Opt m345 _
  rw [hrunB]
  have hndOut : sqOut.Nodup := List.nodup_range'
  have hNot := ECDSAAdd.Entrant.W4_Toom4_Sem.notReg_spec sqOut hndOut s2 m1
  obtain ⟨sA, hsA⟩ : ∃ z, run (notReg sqOut) m1 s2 = z := ⟨_, rfl⟩
  rw [hsA] at hNot ⊢
  have hA_G : sA.basis sqG = true :=
    (hNot.2.2 sqG (by simp [sqG, sqOut, List.mem_range'_1])).trans hG
  have hA_pool : AllZero sqPool1077 sA.basis := fun w hw =>
    (hNot.2.2 w (by rw [mem_sqPool1077] at hw; simp only [sqOut, List.mem_range'_1]; dsimp only [Wire] at *; omega)).trans (hp2 w hw)
  have hA_out : regValue sqOut sA.basis = 2 ^ 256 - 1 - regValue sqOut s2.basis := by
    simpa [sqOut_length] using hNot.2.1
  have hndCo : (sqG :: (sqOut ++ sqCs255 ++ [sqF1])).Nodup :=
    nodup_of_count_le sqU_nodup (fun w => by
      have hc := sqCs255_f1_count_le w
      simp only [sqU, List.count_append, List.count_cons, List.count_nil] at hc ⊢; omega)
  have hzCsA : AllZero sqCs255 sA.basis := fun w hw => hA_pool w (by
    rw [mem_sqPool1077]; simp only [sqCs255, List.mem_range'_1] at hw; dsimp only [Wire] at *; omega)
  have hF1A : sA.basis sqF1 = false := hA_pool sqF1 (by rw [mem_sqPool1077]; right; right; right; right; rfl)
  have hCo1 := carryOutFlagConstK_spec sqG secpC sqOut sqCs255 sqF1
    (by simp [sqOut_length]) (by simp [sqOut_length, sqCs255_length]) hndCo sA m2 hzCsA
  obtain ⟨sB, hsB⟩ : ∃ z, run co1Opt m2 sA = z := ⟨_, rfl⟩
  have hsB_raw : run (carryOutFlagConstK sqG secpC sqOut sqCs255 sqF1) m2 sA = sB := by
    have heq := (co1Opt_props.2.2.2.2.2 sA m2 hA_G).symm.trans hsB
    rwa [co1Raw] at heq
  rw [hsB]
  rw [hsB_raw] at hCo1
  have hB_ph : sB.phase = s2.phase := hCo1.1.trans hNot.1
  have hB_off : ∀ w, w ≠ sqF1 → sB.basis w = sA.basis w := hCo1.2.1
  have hB_F1 : sB.basis sqF1 = decide (2 ^ 256 ≤ regValue sqOut sA.basis + secpC) := by
    rw [hCo1.2.2, hF1A, hA_G, sqOut_length,
      Nat.mod_eq_of_lt (show secpC < 2 ^ 256 by decide)]
    simp only [Bool.false_xor, ↓reduceIte]
  have hB_out : regValue sqOut sB.basis = regValue sqOut sA.basis :=
    Arithmetic.regValue_congr _ _ _ (fun w hw => hB_off w (by simp only [sqOut, sqF1, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega))
  have hndAddC : (sqF1 :: (sqOut ++ sqCs255 ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none)).Nodup :=
    nodup_of_count_le sqU_nodup (fun w => by
      have hc := sqCs255_f1_count_le w
      simp only [sqU, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at hc ⊢; omega)
  have hzCsB : AllZero sqCs255 sB.basis := fun w hw => by
    have hne : w ≠ sqF1 := by simp only [sqCs255, sqF1, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    exact (hB_off w hne).trans (hzCsA w hw)
  have hAddC := addFlagConstK_spec sqF1 secpC sqOut sqCs255 none
    (by simp [sqOut_length]) (by simp [sqOut_length, sqCs255_length]) hndAddC sB m3 hzCsB
  obtain ⟨sC, hsC⟩ : ∃ z, run (addFlagConstK sqF1 secpC sqOut sqCs255 none) m3 sB = z := ⟨_, rfl⟩
  rw [hsC] at hAddC ⊢
  have hAr := fixOut_arith Z hZ
  have hC_out : regValue sqOut sC.basis = Z := by
    have hv := hAddC.2.2.1
    rw [sqOut_length, hB_out, hB_F1, Nat.mod_eq_of_lt (show secpC < 2 ^ 256 by decide)] at hv
    rw [hv, hA_out, hOut]; exact hAr.1
  obtain ⟨sD, hsD⟩ : ∃ z, run [.X sqF1] m4 sC = z := ⟨_, rfl⟩
  rw [hsD]
  have hD_ph : sD.phase = sC.phase := by rw [← hsD]; rfl
  have hD_offF1 : ∀ w, w ≠ sqF1 → sD.basis w = sC.basis w := fun w hw => by
    rw [← hsD]; simp only [run, writeBit, Function.update_of_ne hw]
  have hD_out : regValue sqOut sD.basis = Z := by
    rw [← hC_out]; apply Arithmetic.regValue_congr; intro w hw
    exact hD_offF1 w (by simp only [sqOut, sqF1, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega)
  have hD_G : sD.basis sqG = true := by
    have hne1 : sqG ≠ sqF1 := by decide
    have hnotOut : sqG ∉ sqOut ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
      simp [sqG, sqOut, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.mem_range'_1]
    rw [hD_offF1 sqG hne1]
    exact (hAddC.2.1 sqG hnotOut).trans ((hB_off sqG hne1).trans hA_G)
  have hD_F1 : sD.basis sqF1 = !decide (2 ^ 256 ≤ regValue sqOut sA.basis + secpC) := by
    have hnotOut : sqF1 ∉ sqOut ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
      simp [sqF1, sqOut, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.mem_range'_1]
    rw [← hsD]; simp only [run, writeBit, Function.update_self]
    rw [hAddC.2.1 sqF1 hnotOut, hB_F1]
  have hzCsD : AllZero sqCs255 sD.basis := fun w hw => by
    have hne : w ≠ sqF1 := by simp only [sqCs255, sqF1, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    have hnotOut : w ∉ sqOut ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
      simp only [sqCs255, sqOut, ECDSAAdd.Entrant.W4_Toom4_Sem.optL, List.append_nil, List.mem_range'_1] at hw ⊢
      dsimp only [Wire] at *; omega
    rw [hD_offF1 w hne]
    exact (hAddC.2.1 w hnotOut).trans (hzCsB w hw)
  have hCo2 := carryOutFlagConstK_spec sqG ECDSAAdd.p sqOut sqCs255 sqF1
    (by simp [sqOut_length]) (by simp [sqOut_length, sqCs255_length]) hndCo sD m5 hzCsD
  obtain ⟨s3, hs3⟩ : ∃ z, run co2Opt m5 sD = z := ⟨_, rfl⟩
  have hs3_raw : run (carryOutFlagConstK sqG ECDSAAdd.p sqOut sqCs255 sqF1) m5 sD = s3 := by
    have heq := (co2Opt_props.2.2.2.2.2 sD m5 hD_G).symm.trans hs3
    rwa [co2Raw] at heq
  rw [hs3]
  rw [hs3_raw] at hCo2
  have h3_ph : s3.phase = s2.phase := hCo2.1.trans (hD_ph.trans (hAddC.1.trans hB_ph))
  have h3_offF1 : ∀ w, w ≠ sqF1 → s3.basis w = sD.basis w := hCo2.2.1
  have h3_out : regValue sqOut s3.basis = Z := by
    rw [← hD_out]; apply Arithmetic.regValue_congr; intro w hw
    exact h3_offF1 w (by simp only [sqOut, sqF1, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega)
  have h3_F1 : s3.basis sqF1 = false := by
    rw [hCo2.2.2, hD_F1, hD_G, hD_out, sqOut_length,
      Nat.mod_eq_of_lt (show ECDSAAdd.p < 2 ^ 256 by decide), hA_out, hOut]
    simpa only [↓reduceIte] using hAr.2
  have h3_off : ∀ w, w ∉ sqOut → s3.basis w = s2.basis w := fun w hw => by
    by_cases hwf : w = sqF1
    · subst hwf
      exact h3_F1.trans (hp2 sqF1 (by rw [mem_sqPool1077]; right; right; right; right; rfl)).symm
    · have hnotOut : w ∉ sqOut ++ ECDSAAdd.Entrant.W4_Toom4_Sem.optL none := by
        simpa [ECDSAAdd.Entrant.W4_Toom4_Sem.optL] using hw
      rw [h3_offF1 w hwf, hD_offF1 w hwf, hAddC.2.1 w hnotOut, hB_off w hwf, hNot.2.2 w hw]
  have h3_pool : AllZero sqPool1077 s3.basis := fun w hw => by
    have hnotOut : w ∉ sqOut := by rw [mem_sqPool1077] at hw; simp only [sqOut, List.mem_range'_1]; dsimp only [Wire] at *; omega
    exact (h3_off w hnotOut).trans (hp2 w hw)
  exact ⟨h3_ph, h3_out, h3_off, h3_pool⟩

section MasterRun
attribute [local irreducible] stage1NegY stage3FixOut stage4RestoreY

/-- Master semantic correctness theorem matching `CornerWire.sqProg_run_flipped`! -/
theorem toom4SqProg_run (X Y : ECDSAAdd.Fp) (st : State) (m : List Bool)
    (hx : regValue sqOut st.basis = X.val)
    (hy : regValue sqY st.basis = Y.val)
    (hG : st.basis sqG = true)
    (hD : st.basis sqDoNeg = false)
    (hp : AllZero sqPool1077 st.basis) :
    let out := run toom4SqProg m st
    out.phase = st.phase ∧
    regValue sqOut out.basis = (X - Y * Y).val ∧
    regValue sqY out.basis = Y.val ∧
    ∀ w, ¬(263 ≤ w ∧ w < 519) → out.basis w = st.basis w := by
  dsimp only
  rw [toom4SqProg]
  obtain ⟨m1, m2, m34, hrunA⟩ := ECDSAAdd.Entrant.W4_Toom4_Sem.run_append3 stage1NegY sqCoreOpt (stage3FixOut ++ stage4RestoreY) m st
  rw [show stage1NegY ++ sqCoreOpt ++ stage3FixOut ++ stage4RestoreY =
    stage1NegY ++ sqCoreOpt ++ (stage3FixOut ++ stage4RestoreY) by simp only [List.append_assoc], hrunA]
  rw [run_append]
  set m3 := m34.take (measurementCount stage3FixOut)
  set m4 := m34.drop (measurementCount stage3FixOut)
  have h1 := stage1_spec Y st m1 hy hD hp
  obtain ⟨s1, hs1⟩ : ∃ z, run stage1NegY m1 st = z := ⟨_, rfl⟩
  rw [hs1] at h1 ⊢
  have h1_out : regValue sqOut s1.basis = X.val := by
    rw [← hx]; apply Arithmetic.regValue_congr; intro w hw
    have hnotY : w ∉ sqY := by simp only [sqOut, sqY, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    have hneD : w ≠ sqDoNeg := by simp only [sqOut, sqDoNeg, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    exact h1.2.2.1 w hnotY hneD
  have h1_G : s1.basis sqG = true := by
    have hnotY : sqG ∉ sqY := by simp [sqG, sqY, List.mem_range'_1]
    have hneD : sqG ≠ sqDoNeg := by decide
    exact (h1.2.2.1 sqG hnotY hneD).trans hG
  have hCore := buildToom4Core_spec sqOut sqM sqG sqPool1077 4 true
    sqCore_nodup sqOut_length sqM_length (by decide)
    (by have := sqPool1077_length; omega) s1 m2 h1.2.2.2.2.2 (by rw [h1_out]; exact X.isLt)
  obtain ⟨s2, hs2⟩ : ∃ z, run sqCoreOpt m2 s1 = z := ⟨_, rfl⟩
  have hs2_raw : run (buildToom4Core sqOut sqM sqG sqPool1077 4 true).1 m2 s1 = s2 :=
    (sqCoreOpt_spec_all.2.2.2.2.2 s1 m2 h1.2.2.2.2.2 h1_G).symm.trans hs2
  rw [hs2]
  dsimp only at hCore
  rw [hs2_raw] at hCore
  have h2_ph : s2.phase = st.phase := hCore.1.trans h1.1
  have h2_off : ∀ w, w ∉ sqOut → s2.basis w = s1.basis w := hCore.2.2.2.2
  have h2_out : regValue sqOut s2.basis =
      ECDSAAdd.p - 1 - (((X - Y * Y).val + ECDSAAdd.p - secpC) % ECDSAAdd.p) := by
    rw [hCore.2.2.2.1, h1_out, h1_G]
    simp only [↓reduceIte]
    have hsq : ((2 * regValue sqM s1.basis + 1) * (2 * regValue sqM s1.basis + 1) + secpC) % ECDSAAdd.p =
        (Y.val * Y.val + secpC) % ECDSAAdd.p := by
      rw [h1.2.2.2.2.1, Nat.add_mod, odd_or_neg_sq_mod Y, ← Nat.add_mod]
    rw [hsq, sub_sq_secpC_mod X Y]
  have h2_G : s2.basis sqG = true :=
    (h2_off sqG (by simp [sqG, sqOut, List.mem_range'_1])).trans h1_G
  have h2_pool : AllZero sqPool1077 s2.basis := hCore.2.2.1
  have h3 := stage3_spec (X - Y * Y).val (X - Y * Y).isLt s2 m3 h2_out h2_G h2_pool
  obtain ⟨s3, hs3⟩ : ∃ z, run stage3FixOut m3 s2 = z := ⟨_, rfl⟩
  rw [hs3] at h3 ⊢
  have h3_D : s3.basis sqDoNeg = decide (Y.val % 2 = 0) :=
    (h3.2.2.1 sqDoNeg (by simp [sqDoNeg, sqOut, List.mem_range'_1])).trans
      ((h2_off sqDoNeg (by simp [sqDoNeg, sqOut, List.mem_range'_1])).trans h1.2.1)
  have h3_Y : regValue sqY s3.basis = (if Y.val % 2 = 0 then ECDSAAdd.p - Y.val else Y.val) := by
    rw [← h1.2.2.2.1]; apply Arithmetic.regValue_congr; intro w hw
    have hnotOut : w ∉ sqOut := by simp only [sqY, sqOut, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    exact (h3.2.2.1 w hnotOut).trans (h2_off w hnotOut)
  have h4 := stage4_spec Y st s3 m4 hy h3_D h3_Y h3.2.2.2
  obtain ⟨s4, hs4⟩ : ∃ z, run stage4RestoreY m4 s3 = z := ⟨_, rfl⟩
  rw [hs4] at h4 ⊢
  refine ⟨h4.1.trans (h3.1.trans h2_ph), ?_, h4.2.2.2.2, ?_⟩
  · rw [← h3.2.1]; apply Arithmetic.regValue_congr; intro w hw
    have hnotY : w ∉ sqY := by simp only [sqOut, sqY, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    have hneD : w ≠ sqDoNeg := by simp only [sqOut, sqDoNeg, List.mem_range'_1] at hw ⊢; dsimp only [Wire] at *; omega
    exact h4.2.2.1 w hnotY hneD
  · intro w hw
    have hnotOut : w ∉ sqOut := by simp only [sqOut, List.mem_range'_1]; exact hw
    by_cases hwy : w ∈ sqY
    · exact h4.2.2.2.1 w hwy
    · by_cases hwd : w = sqDoNeg
      · subst hwd; exact h4.2.1.trans hD.symm
      · exact (h4.2.2.1 w hwy hwd).trans
          ((h3.2.2.1 w hnotOut).trans ((h2_off w hnotOut).trans (h1.2.2.1 w hwy hwd)))

end MasterRun
end SemProofs

end ShorECDLP.Entrant.Toom4Square
