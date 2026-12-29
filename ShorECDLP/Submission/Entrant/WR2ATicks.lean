import ShorECDLP.Submission.Entrant.WR2ALayout

set_option Elab.async false

namespace ShorECDLP.Entrant.PMFusedWalk
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines ECDSAAdd.Frontier
open MappedCompressed ECDSAAdd.Secp256k1 DirectSkywalk
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
open ShorECDLP.Entrant.PMFusedDouble
open ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.Env460Walk
noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local irreducible] Nat.iterate pmAddHalve pmDoubleAdd WR2ATwoChunk.pmAddHalve2 WR2ATwoChunk.pmDoubleAdd2

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-!
WR 2A Part 6: `GoodPMDivWalkV2` / `GoodPMMulWalkV2` & Exact Failure Cardinality Bounds
(`goodPMDivWalkV2_bad_card`, `goodPMMulWalkV2_bad_card`), plus Unified `pmDivTickW` / `pmMulTickW`
Counts, Slots, Physicality, Wires, and Correctness!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

/-- WR 2A Division Walk Goodness (`2`-chunk `ck - 1` on `t = 2..235`, `3`-chunk `pmDivTickCK ck t` on `t = 236..438`). -/
def GoodPMDivWalkV2 (ck fk fw : Nat) (x : Nat) (κ : ECDSAAdd.Fp) : Prop :=
  GoodStep1 ((x : ECDSAAdd.Fp) * κ).val ∧
  ∀ t, 2 ≤ t → t < 439 →
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    if t ≤ 235 then
      WR2ATwoChunk.GoodPMAddHalve2 (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t) (!(decide (z.u % 2 = 0)))
        (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val ∨
      (z.u = 0 ∧ WR2ATwoChunk.GoodPMAddHalveTerm2 (ck - 1) (pmDivTickFK fk t) κ.val)
    else
      GoodPMAddHalve (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) (!(decide (z.u % 2 = 0)))
        (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val ∨
      (z.u = 0 ∧ GoodPMAddHalveTerm (pmDivTickCK ck t) (pmDivTickFK fk t) κ.val)

/-- WR 2A Multiplication Walk Goodness (`2`-chunk `ck - 1` on `t = 2..235`, `3`-chunk `pmMulTickCK ck t` on `t = 236..438`). -/
def GoodPMMulWalkV2 (ck fk fw : Nat) (x : Nat) (κ : ECDSAAdd.Fp) : Prop :=
  GoodStep1 ((x : ECDSAAdd.Fp) * κ).val ∧
  ∀ t, 2 ≤ t → t < 439 →
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    let z1 := ECDSAAdd.SkywalkNat.step z
    let α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
    let β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
    z.u ≠ 0 →
      if t ≤ 235 then
        WR2ATwoChunk.GoodPMDoubleAdd2 (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t) (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val
      else
        GoodPMDoubleAdd (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val

/-- Exact single-scalar failure cardinality bound for `GoodPMDivWalkV2`:
    ONLY `+ 2 ^ (255 - (ck - 1))` (`+2^229 = 7.45 ppb`) above `pmDivWalkBadBound ck fk fw x`! -/
theorem goodPMDivWalkV2_bad_card {ck fk fw : Nat} (hck_lo : 23 ≤ ck) (hck : ck ≤ 84)
    (hfk_lo : 22 ≤ fk) (hfk : fk ≤ 255) (hfw : 36 ≤ fw) (hfw_hi : fw ≤ 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p)
    (hhalve2_card : ∀ (sign : Bool) (α β : ECDSAAdd.Fp), α ≠ 0 → (if sign then α - β else α + β) ≠ 0 →
      (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
        ¬ WR2ATwoChunk.GoodPMAddHalve2 (ck - 1) fk (fw - 1) sign (α * κ).val (β * κ).val)).card ≤
        pmDivTickBadBound ck fk (fw - 1)) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMDivWalkV2 ck fk fw x κ)).card ≤
      pmDivWalkBadBound ck fk fw x + 2 ^ (255 - (ck - 1)) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hx_ne : (x : ECDSAAdd.Fp) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_zero] at hv; omega
  let S0 := Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodStep1 ((x : ECDSAAdd.Fp) * κ).val)
  let Sterm3 := Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMAddHalveTerm 22 22 κ.val)
  let Sterm2 := Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ ((κ.val % 2 ^ 128) + 2 ^ (127 - (ck - 1)) < 2 ^ 128))
  let St (t : Nat) := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    z.u ≠ 0 ∧
    if t ≤ 235 then
      ¬ WR2ATwoChunk.GoodPMAddHalve2 (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t) (!(decide (z.u % 2 = 0)))
          (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val
    else
      ¬ GoodPMAddHalve (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) (!(decide (z.u % 2 = 0)))
          (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val)
  let B0 := (Finset.Ico 2 414).biUnion St
  let B_late := (Finset.Ico 414 439).biUnion (fun t =>
    if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 then ∅ else St t)
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMDivWalkV2 ck fk fw x κ) ⊆
      (((S0 ∪ Sterm3) ∪ Sterm2) ∪ B0) ∪ B_late := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodPMDivWalkV2, not_and, not_forall] at hκ
    refine (Classical.em (GoodStep1 ((x : ECDSAAdd.Fp) * κ).val)).elim (fun h0 => ?_) (fun h0 => ?_)
    · obtain ⟨t, ht1, ht2, hbad⟩ := hκ h0
      set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      by_cases h235 : t ≤ 235
      · rw [if_pos h235, not_or] at hbad
        by_cases hzu : z.u = 0
        · have hnot_t2 : ¬ WR2ATwoChunk.GoodPMAddHalveTerm2 (ck - 1) (pmDivTickFK fk t) κ.val := fun hg => hbad.2 ⟨hzu, hg⟩
          unfold WR2ATwoChunk.GoodPMAddHalveTerm2 at hnot_t2
          rw [not_and_or] at hnot_t2
          rcases hnot_t2 with hch | hfk_bad
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩)))
          · have hge22 := pmDivTick_ge22 (by omega : 22 ≤ ck) hfk_lo t
            have hnt3 : ¬ GoodPMAddHalveTerm 22 22 κ.val := fun hg => by
              have hmono := goodPMAddHalveTerm_mono hge22.1 hge22.2 κ.val hg
              exact hfk_bad hmono.2.2
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt3⟩))))
        · have hmem : κ ∈ St t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, by rw [if_pos h235]; exact hbad.1⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht1, by omega⟩, hmem⟩))
      · rw [if_neg h235, not_or] at hbad
        by_cases hzu : z.u = 0
        · have hge22 := pmDivTick_ge22 (by omega : 22 ≤ ck) hfk_lo t
          have hnt3 : ¬ GoodPMAddHalveTerm 22 22 κ.val := fun hg =>
            hbad.2 ⟨hzu, goodPMAddHalveTerm_mono hge22.1 hge22.2 _ hg⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt3⟩))))
        · have hmem : κ ∈ St t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, by rw [if_neg h235]; exact hbad.1⟩
          by_cases hlt1 : t < 414
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht1, hlt1⟩, hmem⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht2⟩,
              by rw [if_neg hzu]; exact hmem⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))))
  have hS0 := goodStep1_bad_card hx_ne
  have hSterm3 : Sterm3.card ≤ pmTermBadBoundDiv :=
    pmAddHalve_term_bad_card (ck := 22) (fk := 22) (by decide) (by decide) (by decide) (by decide)
  have hSterm2 : Sterm2.card ≤ 2 ^ (255 - (ck - 1)) :=
    WR2ATwoChunk.goodPMAddHalveTerm2_chunk_bad_card (by omega)
  have hSt (t : Nat) (ht2 : 2 ≤ t) :
      (St t).card ≤ pmDivTickBadBound (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) := by
    have hnd := skywalk_pm_nondeg x hx_odd hx_lt t ht2
    set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    by_cases h235 : t ≤ 235
    · have hck_eq : pmDivTickCK ck t = ck := by simp [pmDivTickCK, show t ≤ 413 by omega]
      have hfk_eq : pmDivTickFK fk t = fk := by simp [pmDivTickFK, show t ≤ 413 by omega]
      have hfw_eq : pmDivTickFW fw t = fw - 1 := by simp [pmDivTickFW, show t ≤ 413 by omega]
      rw [hck_eq, hfk_eq, hfw_eq]
      calc (St t).card
          ≤ (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
              ¬ WR2ATwoChunk.GoodPMAddHalve2 (ck - 1) fk (fw - 1) (!(decide (z.u % 2 = 0)))
                  (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val)).card := by
            apply Finset.card_le_card; intro κ hκ
            simp only [St, Finset.mem_filter, Finset.mem_univ, true_and, h235, ↓reduceIte, hfk_eq, hfw_eq] at hκ ⊢
            exact hκ.2
        _ ≤ pmDivTickBadBound ck fk (fw - 1) := hhalve2_card _ _ _ hnd.1 hnd.2.1
    · have hrg := pmDivTick_range (by omega : 1 ≤ ck) (by omega) (by omega : 1 ≤ fk) (by omega) hfw hfw_hi t
      calc (St t).card
          ≤ (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
              ¬ GoodPMAddHalve (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) (!(decide (z.u % 2 = 0)))
                  (((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ).val ((z.v : ECDSAAdd.Fp) * κ).val)).card := by
            apply Finset.card_le_card; intro κ hκ
            simp only [St, Finset.mem_filter, Finset.mem_univ, true_and, h235, ↓reduceIte] at hκ ⊢
            exact hκ.2
        _ ≤ pmDivTickBadBound (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) :=
            pmAddHalve_bad_card hrg.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1 hrg.2.2.2.2.2 _ _ _ hnd.1 hnd.2.1
  -- Sum over `B0` (`Finset.Ico 2 414`) and `B_late` (`Finset.Ico 414 439`) identically to `goodPMDivWalk_bad_card`!
  have hB0 : B0.card ≤ 412 * pmDivTickBadBound ck fk (fw - 1) := by
    calc B0.card ≤ ∑ t ∈ Finset.Ico 2 414, (St t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.Ico 2 414, pmDivTickBadBound ck fk (fw - 1) := by
          apply Finset.sum_le_sum; intro t ht
          have h1 := Finset.mem_Ico.mp ht
          have hst := hSt t h1.1
          simpa only [pmDivTickCK, pmDivTickFK, pmDivTickFW, show t ≤ 413 by omega, ↓reduceIte] using hst
      _ = 412 * pmDivTickBadBound ck fk (fw - 1) := by simp
  have hBlate : B_late.card ≤ pmDivWalkLateBound x := by
    unfold pmDivWalkLateBound; rw [← sum_ico_414_439]
    calc B_late.card
        ≤ ∑ t ∈ Finset.Ico 414 439,
            (if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 then ∅ else St t).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.Ico 414 439,
            (if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 then 0
             else pmDivTickBadBound (pmDivTickCK 27 t) (pmDivTickFK 27 t) (pmDivTickFW 60 t)) := by
          apply Finset.sum_le_sum; intro t ht
          have h1 := Finset.mem_Ico.mp ht
          split_ifs with hz
          · simp
          · have hst := hSt t (by omega)
            have hck_l : pmDivTickCK ck t = pmDivTickCK 27 t := by simp [pmDivTickCK, show ¬(t ≤ 413) by omega]
            have hfk_l : pmDivTickFK fk t = pmDivTickFK 27 t := by simp [pmDivTickFK, show ¬(t ≤ 413) by omega]
            have hfw_l : pmDivTickFW fw t = pmDivTickFW 60 t := by simp [pmDivTickFW, show ¬(t ≤ 413) by omega]
            rwa [hck_l, hfk_l, hfw_l] at hst
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu1 := Finset.card_union_le (((S0 ∪ Sterm3) ∪ Sterm2)) B0
  have hu2 := Finset.card_union_le (S0 ∪ Sterm3) Sterm2
  have hu3 := Finset.card_union_le S0 Sterm3
  change S0.card ≤ 3 * cNat * 2 ^ 196 at hS0
  unfold pmDivWalkBadBound; generalize 3 * cNat * 2 ^ 196 = C0 at hS0 ⊢; omega

end WR2ATwoStage

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

/-- Exact single-scalar zero-terminal-error failure cardinality bound for `GoodPMMulWalkV2`:
    IDENTICAL to `pmMulWalkBadBound ck fk fw x`! -/
theorem goodPMMulWalkV2_bad_card {ck fk fw : Nat} (hck_lo : 23 ≤ ck) (hck : ck ≤ 84)
    (hfk_lo : 1 ≤ fk) (hfk : fk ≤ 255) (hfw : 36 ≤ fw) (hfw_hi : fw ≤ 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p)
    (hdouble2_card : ∀ (sign : Bool) (α β : ECDSAAdd.Fp), α ≠ 0 → (if sign then 2 * α - β else 2 * α + β) ≠ 0 →
      (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
        ¬ WR2ATwoChunk.GoodPMDoubleAdd2 (ck - 1) fk fw sign (α * κ).val (β * κ).val)).card ≤
        pmMulTickBadBound ck fk fw) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMMulWalkV2 ck fk fw x κ)).card ≤
      pmMulWalkBadBound ck fk fw x := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hx_ne : (x : ECDSAAdd.Fp) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_zero] at hv; omega
  let S0 := Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodStep1 ((x : ECDSAAdd.Fp) * κ).val)
  let St (t : Nat) := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    let z1 := ECDSAAdd.SkywalkNat.step z
    let α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
    let β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
    z.u ≠ 0 ∧
    if t ≤ 235 then
      ¬ WR2ATwoChunk.GoodPMDoubleAdd2 (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t) (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val
    else
      ¬ GoodPMDoubleAdd (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val)
  let B0 := (Finset.Ico 2 414).biUnion St
  let B_late := (Finset.Ico 414 439).biUnion (fun t =>
    if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 then ∅ else St t)
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMMulWalkV2 ck fk fw x κ) ⊆
      (S0 ∪ B0) ∪ B_late := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodPMMulWalkV2, not_and, not_forall] at hκ
    refine (Classical.em (GoodStep1 ((x : ECDSAAdd.Fp) * κ).val)).elim (fun h0 => ?_) (fun h0 => ?_)
    · obtain ⟨t, ht1, ht2, hzu, hng⟩ := hκ h0
      have hmem : κ ∈ St t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, by split_ifs at hng ⊢ <;> exact hng⟩
      by_cases hlt1 : t < 414
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht1, hlt1⟩, hmem⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨by omega, ht2⟩,
          by rw [if_neg hzu]; exact hmem⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
  have hS0 := goodStep1_bad_card hx_ne
  have hSt (t : Nat) (ht2 : 2 ≤ t) :
      (St t).card ≤ pmMulTickBadBound (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) := by
    have hnd := skywalk_pm_nondeg x hx_odd hx_lt t ht2
    set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    set z1 := ECDSAAdd.SkywalkNat.step z
    set α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
    set β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
    by_cases h235 : t ≤ 235
    · have hck_eq : pmMulTickCK ck t = ck := by simp [pmMulTickCK, show t ≤ 413 by omega]
      have hfk_eq : pmMulTickFK fk t = fk := by simp [pmMulTickFK, show t ≤ 413 by omega]
      have hfw_eq : pmMulTickFW fw t = fw := by simp [pmMulTickFW, show t ≤ 413 by omega]
      rw [hck_eq, hfk_eq, hfw_eq]
      calc (St t).card
          ≤ (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
              ¬ WR2ATwoChunk.GoodPMDoubleAdd2 (ck - 1) fk fw (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val)).card := by
            apply Finset.card_le_card; intro κ hκ
            simp only [St, Finset.mem_filter, Finset.mem_univ, true_and, h235, ↓reduceIte, hfk_eq, hfw_eq] at hκ ⊢
            exact hκ.2
        _ ≤ pmMulTickBadBound ck fk fw := hdouble2_card _ _ _ hnd.2.2.1 hnd.2.2.2
    · have hrg := pmMulTick_range (by omega : 1 ≤ ck) (by omega) hfk_lo hfk hfw hfw_hi t
      calc (St t).card
          ≤ (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
              ¬ GoodPMDoubleAdd (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) (decide (z.u % 2 = 0)) (α1 * κ).val (β1 * κ).val)).card := by
            apply Finset.card_le_card; intro κ hκ
            simp only [St, Finset.mem_filter, Finset.mem_univ, true_and, h235, ↓reduceIte] at hκ ⊢
            exact hκ.2
        _ ≤ pmMulTickBadBound (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) :=
            pmDoubleAdd_bad_card hrg.2.1 hrg.2.2.2.1 hrg.2.2.2.2.1 hrg.2.2.2.2.2 _ _ _ hnd.2.2.1 hnd.2.2.2
  have hB0 : B0.card ≤ 412 * pmMulTickBadBound ck fk fw :=
    (Finset.card_biUnion_le).trans ((Finset.sum_le_card_nsmul _ _ _ (fun t ht => by
      have h1 := Finset.mem_Ico.mp ht
      have hle := hSt t h1.1
      have heq : pmMulTickCK ck t = ck ∧ pmMulTickFK fk t = fk ∧ pmMulTickFW fw t = fw := by
        unfold pmMulTickCK pmMulTickFK pmMulTickFW; exact ⟨if_pos (by omega), if_pos (by omega), if_pos (by omega)⟩
      rw [heq.1, heq.2.1, heq.2.2] at hle; exact hle)).trans (by simp))
  have hB_late : B_late.card ≤ pmMulWalkLateBound x := by
    refine (Finset.card_biUnion_le).trans ?_
    have hsum_le : ∑ t ∈ Finset.Ico 414 439,
        (if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 then (∅ : Finset ECDSAAdd.Fp) else St t).card ≤
        ∑ t ∈ Finset.Ico 414 439,
          (if (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 then 0
           else pmMulTickBadBound (pmMulTickCK 27 t) (pmMulTickFK 27 t) (pmMulTickFW 60 t)) := by
      refine Finset.sum_le_sum (fun t ht => ?_)
      have h1 := Finset.mem_Ico.mp ht
      split_ifs
      · simp
      · have hle := hSt t (by omega)
        have heq : pmMulTickCK ck t = pmMulTickCK 27 t ∧ pmMulTickFK fk t = pmMulTickFK 27 t ∧
            pmMulTickFW fw t = pmMulTickFW 60 t := by
          unfold pmMulTickCK pmMulTickFK pmMulTickFW
          have hnt1 : ¬ t ≤ 413 := by omega
          simp only [hnt1, ↓reduceIte, and_self]
        rwa [heq.1, heq.2.1, heq.2.2] at hle
    exact hsum_le.trans (le_of_eq (sum_ico_414_439 _))
  have hu1 := Finset.card_le_card hsub
  have hu2 := Finset.card_union_le (S0 ∪ B0) B_late
  have hu3 := Finset.card_union_le S0 B0
  change S0.card ≤ 3 * cNat * 2 ^ 196 at hS0
  unfold pmMulWalkBadBound; generalize 3 * cNat * 2 ^ 196 = C0 at hS0 ⊢; omega

end WR2ATwoStage

/-!
WR 2A Part 7: Unified `pmDivTickW` / `pmMulTickW` Counts, Slots, Physicality, Wires, and Correctness,
plus `pmDiv460V2` / `pmMul460V2` Counts & End-to-End Correctness Skeleton!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

/-- Exact gate counts of `pmDivTickW` (`use2 = true` saves `ck + 1` Toffolis & `ck + 1` Measurements vs 3-chunk!). -/
theorem pmDivTickW_counts (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire)
    (hnd_sw : (sW :: (rReg ++ yReg)).Nodup) :
    toffoliCount (pmDivTickW use2 ck fk fw yReg rReg work t gW sW) =
      (if t = 0 then 0 else if t = 1 then 312 else
       let cell := if use2 then 256 + (ck - 1) + 3 + (pmDivTickFW fw t - 2) + pmDivTickFK fk t
                   else 256 + 2 * pmDivTickCK ck t + 3 + (pmDivTickFW fw t - 2) + pmDivTickFK fk t
       if t = 438 then cell else cell + 256) ∧
    measurementCount (pmDivTickW use2 ck fk fw yReg rReg work t gW sW) =
      (if t = 0 then 0 else if t = 1 then 56 else
       if use2 then 254 + (ck - 1) + 3 + (pmDivTickFW fw t - 2) + pmDivTickFK fk t
       else 253 + 2 * pmDivTickCK ck t + 3 + (pmDivTickFW fw t - 2) + pmDivTickFK fk t) := by
  have hx_t : toffoliCount [Instr.X gW] = 0 := rfl
  have hx_m : measurementCount [Instr.X gW] = 0 := rfl
  have hnil_t : toffoliCount [] = 0 := rfl
  have hnil_m : measurementCount [] = 0 := rfl
  unfold pmDivTickW
  by_cases h0 : t = 0
  · simp [h0, hnil_t, hnil_m]
  · by_cases h1 : t = 1
    · simp only [h0, h1, ↓reduceIte]
      have hw84 : (work.take 84).length = 84 := by cases use2 <;> simp [hw]
      exact pmStep1Div_counts gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0) hy hr hw84 hnd_sw
    · simp only [h0, h1, ↓reduceIte]
      have htb := pmDivTick_bounds hck hfk hfw_lo hfw_hi t
      have hs := swapRegisters_resources sW rReg yReg (by rw [hr, hy]) hnd_sw
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have ha := pmAddHalve_counts (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t)
          htb.1 (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw])
        by_cases h438 : t = 438
        · simp only [if_pos h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hx_t, hx_m, hnil_t, hnil_m]
          exact ⟨by omega, by omega⟩
        · simp only [if_neg h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hs.1, hs.2.1, hr, hx_t, hx_m]
          exact ⟨by omega, by omega⟩
      · simp only [↓reduceIte] at hw ⊢
        have ha := WR2ATwoChunk.pmAddHalve2_counts (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t)
          (by omega) (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw])
        by_cases h438 : t = 438
        · simp only [if_pos h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hx_t, hx_m, hnil_t, hnil_m]
          exact ⟨by omega, by omega⟩
        · simp only [if_neg h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hs.1, hs.2.1, hr, hx_t, hx_m]
          exact ⟨by omega, by omega⟩

/-- Exact gate counts of `pmMulTickW` (`use2 = true` saves `ck + 1` Toffolis & `ck` Measurements vs 3-chunk!). -/
theorem pmMulTickW_counts (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire)
    (hnd_sw : (sW :: (rReg ++ yReg)).Nodup) :
    toffoliCount (pmMulTickW use2 ck fk fw yReg rReg work t gW sW) =
      (if t = 0 then 0 else if t = 1 then 312 else
       let cell := if use2 then 256 + (ck - 1) + 3 + (pmMulTickFW fw t - 2) + pmMulTickFK fk t
                   else 256 + 2 * pmMulTickCK ck t + 3 + (pmMulTickFW fw t - 2) + pmMulTickFK fk t
       if t = 438 then cell else cell + 256) ∧
    measurementCount (pmMulTickW use2 ck fk fw yReg rReg work t gW sW) =
      (if t = 0 then 0 else if t = 1 then 56 else
       if use2 then 254 + (ck - 1) + 3 + (pmMulTickFW fw t - 2) + pmMulTickFK fk t
       else 253 + 2 * pmMulTickCK ck t + 3 + (pmMulTickFW fw t - 2) + pmMulTickFK fk t) := by
  have hnil_t : toffoliCount [] = 0 := rfl
  have hnil_m : measurementCount [] = 0 := rfl
  unfold pmMulTickW
  by_cases h0 : t = 0
  · simp [h0, hnil_t, hnil_m]
  · by_cases h1 : t = 1
    · simp only [h0, h1, ↓reduceIte]
      have hw84 : (work.take 84).length = 84 := by cases use2 <;> simp [hw]
      exact pmStep1Mul_counts gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0) hy hr hw84 hnd_sw
    · simp only [h0, h1, ↓reduceIte]
      have htb := pmMulTick_bounds hck hfk hfw_lo hfw_hi t
      have hs := swapRegisters_resources sW rReg yReg (by rw [hr, hy]) hnd_sw
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have ha := pmDoubleAdd_counts (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t)
          htb.1 htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw])
        by_cases h438 : t = 438
        · simp only [if_pos h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hnil_t, hnil_m]
          exact ⟨by omega, by omega⟩
        · simp only [if_neg h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hs.1, hs.2.1, hr]
          exact ⟨by omega, by omega⟩
      · simp only [↓reduceIte] at hw ⊢
        have ha := WR2ATwoChunk.pmDoubleAdd2_counts (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t)
          (by omega) htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw])
        by_cases h438 : t = 438
        · simp only [if_pos h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hnil_t, hnil_m]
          exact ⟨by omega, by omega⟩
        · simp only [if_neg h438, toffoliCount_append, measurementCount_append, ha.1, ha.2, hs.1, hs.2.1, hr]
          exact ⟨by omega, by omega⟩

end WR2ATwoStage

/-!
WR 2A Part 7b: Unified `pmDivTickW` & `pmMulTickW` Slots, Physicality, Wires, and Correctness!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

private theorem getD_eq_getElem_local (work : List Wire) (k : Nat) (hk : k < work.length) :
    work.getD k 0 = work[k]'hk := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem work_split_86 (work : List Wire) (hw : work.length = 86) :
    work = work.take 80 ++ [work.getD 80 0, work.getD 81 0, work.getD 82 0, work.getD 83 0, work.getD 84 0, work.getD 85 0] := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi _
    simp only [List.getElem_append, List.length_take, hw, show min 80 86 = 80 by decide]
    split_ifs with hlt
    · simp [List.getElem_take]
    · have h6 : i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 := by omega
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (getD_eq_getElem_local work 80 (by omega)).symm
      · exact (getD_eq_getElem_local work 81 (by omega)).symm
      · exact (getD_eq_getElem_local work 82 (by omega)).symm
      · exact (getD_eq_getElem_local work 83 (by omega)).symm
      · exact (getD_eq_getElem_local work 84 (by omega)).symm
      · exact (getD_eq_getElem_local work 85 (by omega)).symm

private theorem work_split_129 (work : List Wire) (hw : work.length = 129) :
    work = work.take 123 ++ [work.getD 123 0, work.getD 124 0, work.getD 125 0, work.getD 126 0, work.getD 127 0, work.getD 128 0] := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi _
    simp only [List.getElem_append, List.length_take, hw, show min 123 129 = 123 by decide]
    split_ifs with hlt
    · simp [List.getElem_take]
    · have h6 : i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 := by omega
      rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (getD_eq_getElem_local work 123 (by omega)).symm
      · exact (getD_eq_getElem_local work 124 (by omega)).symm
      · exact (getD_eq_getElem_local work 125 (by omega)).symm
      · exact (getD_eq_getElem_local work 126 (by omega)).symm
      · exact (getD_eq_getElem_local work 127 (by omega)).symm
      · exact (getD_eq_getElem_local work 128 (by omega)).symm

private theorem work_split_step1 (work : List Wire) (hw : 86 ≤ work.length) :
    work.take 86 = work.take 84 ++ [work.getD 84 0, work.getD 85 0] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hw, Nat.min_eq_left (show 84 ≤ work.length by omega)]
  · intro i hi _
    simp only [List.getElem_take, List.getElem_append, List.length_take,
      Nat.min_eq_left (show 84 ≤ work.length by omega)]
    split_ifs with hlt
    · simp [List.getElem_take]
    · have h2 : i = 84 ∨ i = 85 := by simp only [List.length_take, Nat.min_eq_left hw] at hi; omega
      rcases h2 with rfl | rfl
      · exact (getD_eq_getElem_local work 84 (by omega)).symm
      · exact (getD_eq_getElem_local work 85 (by omega)).symm

theorem pmDivTickW_slots (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire) :
    ECDSAAdd.Challenge.gateSlots (pmDivTickW use2 ck fk fw yReg rReg work t gW sW) ≤ 11500 := by
  have hsw : ECDSAAdd.Challenge.gateSlots (swapRegisters sW rReg yReg) ≤ 1600 := by
    have h := swapRegisters_gateSlots sW rReg yReg; rw [hr, hy] at h; omega
  have hopt : ECDSAAdd.Challenge.gateSlots (if t = 438 then [] else swapRegisters sW rReg yReg) ≤ 1600 := by
    split_ifs
    · simp [ECDSAAdd.Challenge.gateSlots]
    · exact hsw
  have hx : ECDSAAdd.Challenge.gateSlots [Instr.X gW] = 1 := rfl
  unfold pmDivTickW
  by_cases h0 : t = 0
  · simp [h0, ECDSAAdd.Challenge.gateSlots]
  · by_cases h1 : t = 1
    · simp only [if_neg h0, if_pos h1]
      have hw84 : (work.take 84).length = 84 := by cases use2 <;> simp [hw]
      have := pmStep1Div_slots gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0) hy hr hw84; omega
    · simp only [if_neg h0, if_neg h1]
      have htb := pmDivTick_bounds hck hfk hfw_lo hfw_hi t
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have ha := pmAddHalve_slots (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t)
          htb.1 (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.Challenge.gateSlots_append, hx]; omega
      · simp only [↓reduceIte] at hw ⊢
        have ha := WR2ATwoChunk.pmAddHalve2_slots (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t)
          (by omega) (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.Challenge.gateSlots_append, hx]; omega

theorem pmMulTickW_slots (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire) :
    ECDSAAdd.Challenge.gateSlots (pmMulTickW use2 ck fk fw yReg rReg work t gW sW) ≤ 11500 := by
  have hsw : ECDSAAdd.Challenge.gateSlots (swapRegisters sW rReg yReg) ≤ 1600 := by
    have h := swapRegisters_gateSlots sW rReg yReg; rw [hr, hy] at h; omega
  have hopt : ECDSAAdd.Challenge.gateSlots (if t = 438 then [] else swapRegisters sW rReg yReg) ≤ 1600 := by
    split_ifs
    · simp [ECDSAAdd.Challenge.gateSlots]
    · exact hsw
  unfold pmMulTickW
  by_cases h0 : t = 0
  · simp [h0, ECDSAAdd.Challenge.gateSlots]
  · by_cases h1 : t = 1
    · simp only [if_neg h0, if_pos h1]
      have hw84 : (work.take 84).length = 84 := by cases use2 <;> simp [hw]
      have := pmStep1Mul_slots gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0) hy hr hw84; omega
    · simp only [if_neg h0, if_neg h1]
      have htb := pmMulTick_bounds hck hfk hfw_lo hfw_hi t
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have ha := pmDoubleAdd_slots (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t)
          htb.1 htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.Challenge.gateSlots_append]; omega
      · simp only [↓reduceIte] at hw ⊢
        have ha := WR2ATwoChunk.pmDoubleAdd2_slots (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t)
          (by omega) htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.Challenge.gateSlots_append]; omega

theorem pmDivTickW_physical (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire)
    (hnd : (gW :: sW :: (yReg ++ rReg ++ work)).Nodup) :
    GatePhysical (pmDivTickW use2 ck fk fw yReg rReg work t gW sW) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sw : (sW :: (rReg ++ yReg)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hsw_p : GatePhysical (if t = 438 then [] else swapRegisters sW rReg yReg) := by
    split_ifs
    · intro i hi; cases hi
    · exact swapRegisters_physical sW rReg yReg hnd_sw
  unfold pmDivTickW
  by_cases h0 : t = 0
  · simp only [if_pos h0]; intro i hi; cases hi
  · by_cases h1 : t = 1
    · simp only [if_neg h0, if_pos h1]
      have hw86 : 86 ≤ work.length := by cases use2 <;> simp at hw <;> omega
      have hnd1 : (gW :: sW :: work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 84)).Nodup := by
        have hsp := work_split_step1 work hw86
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        have hsub := (List.take_sublist 86 work).count_le w
        rw [hsp] at hsub
        simp only [List.count_cons, List.count_append, List.count_nil] at this hsub ⊢; omega
      exact pmStep1Div_physical gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
        hy hr (by simp [Nat.min_eq_left (show 84 ≤ work.length by omega)]) hnd1
    · simp only [if_neg h0, if_neg h1]
      have htb := pmDivTick_bounds hck hfk hfw_lo hfw_hi t
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have hsp := work_split_86 work hw
        have hnd_pm : (gW :: work.getD 80 0 :: work.getD 81 0 :: work.getD 82 0 :: work.getD 83 0 ::
            work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 80)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        simp only [gatePhysical_append]
        refine ⟨⟨⟨fun _ hi => by simp at hi; subst hi; trivial,
          pmAddHalve_physical (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t)
            htb.1 (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 80)
            (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
            hy hr (by simp [hw]) hnd_pm⟩,
          fun _ hi => by simp at hi; subst hi; trivial⟩, hsw_p⟩
      · simp only [↓reduceIte] at hw ⊢
        have hsp := work_split_129 work hw
        have hnd_pm : (gW :: work.getD 123 0 :: work.getD 124 0 :: work.getD 125 0 :: work.getD 126 0 ::
            work.getD 127 0 :: work.getD 128 0 :: (yReg ++ rReg ++ work.take 123)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        simp only [gatePhysical_append]
        refine ⟨⟨⟨fun _ hi => by simp at hi; subst hi; trivial,
          WR2ATwoChunk.pmAddHalve2_physical (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t)
            (by omega) (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 123)
            (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
            hy hr (by simp [hw]) hnd_pm⟩,
          fun _ hi => by simp at hi; subst hi; trivial⟩, hsw_p⟩

theorem pmMulTickW_physical (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire)
    (hnd : (gW :: sW :: (yReg ++ rReg ++ work)).Nodup) :
    GatePhysical (pmMulTickW use2 ck fk fw yReg rReg work t gW sW) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sw : (sW :: (rReg ++ yReg)).Nodup := by
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hsw_p : GatePhysical (if t = 438 then [] else swapRegisters sW rReg yReg) := by
    split_ifs
    · intro i hi; cases hi
    · exact swapRegisters_physical sW rReg yReg hnd_sw
  unfold pmMulTickW
  by_cases h0 : t = 0
  · simp only [if_pos h0]; intro i hi; cases hi
  · by_cases h1 : t = 1
    · simp only [if_neg h0, if_pos h1]
      have hw86 : 86 ≤ work.length := by cases use2 <;> simp at hw <;> omega
      have hnd1 : (gW :: sW :: work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 84)).Nodup := by
        have hsp := work_split_step1 work hw86
        apply List.nodup_iff_count.mpr; intro w; have := hcnt w
        have hsub := (List.take_sublist 86 work).count_le w
        rw [hsp] at hsub
        simp only [List.count_cons, List.count_append, List.count_nil] at this hsub ⊢; omega
      exact pmStep1Mul_physical gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
        hy hr (by simp [Nat.min_eq_left (show 84 ≤ work.length by omega)]) hnd1
    · simp only [if_neg h0, if_neg h1]
      have htb := pmMulTick_bounds hck hfk hfw_lo hfw_hi t
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have hsp := work_split_86 work hw
        have hnd_pm : (gW :: work.getD 80 0 :: work.getD 81 0 :: work.getD 82 0 :: work.getD 83 0 ::
            work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 80)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        rw [gatePhysical_append]
        exact ⟨hsw_p, pmDoubleAdd_physical (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t)
          htb.1 htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw]) hnd_pm⟩
      · simp only [↓reduceIte] at hw ⊢
        have hsp := work_split_129 work hw
        have hnd_pm : (gW :: work.getD 123 0 :: work.getD 124 0 :: work.getD 125 0 :: work.getD 126 0 ::
            work.getD 127 0 :: work.getD 128 0 :: (yReg ++ rReg ++ work.take 123)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        rw [gatePhysical_append]
        exact ⟨hsw_p, WR2ATwoChunk.pmDoubleAdd2_physical (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t)
          (by omega) htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw]) hnd_pm⟩

theorem pmDivTickW_wires (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire) :
    ECDSAAdd.wires (pmDivTickW use2 ck fk fw yReg rReg work t gW sW) ⊆
      (gW :: sW :: (yReg ++ rReg ++ work)).toFinset := by
  have hsw_w : ECDSAAdd.wires (if t = 438 then [] else swapRegisters sW rReg yReg) ⊆
      (gW :: sW :: (yReg ++ rReg ++ work)).toFinset := by
    split_ifs
    · simp [ECDSAAdd.wires]
    · intro u hu
      have := swapRegisters_wires sW rReg yReg (by rw [hr, hy]) hu
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at this ⊢; tauto
  have hmem_getD (k : Nat) (hk : k < work.length) : work.getD k 0 ∈ work := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  unfold pmDivTickW
  by_cases h0 : t = 0
  · simp [h0, ECDSAAdd.wires]
  · by_cases h1 : t = 1
    · simp only [if_neg h0, if_pos h1]
      have hw86 : 86 ≤ work.length := by cases use2 <;> simp at hw <;> omega
      intro u hu
      have h1w := pmStep1Div_wires gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
        hy hr (by simp [Nat.min_eq_left (show 84 ≤ work.length by omega)]) hu
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1w ⊢
      rcases h1w with rfl | rfl | rfl | rfl | ((h | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (hmem_getD 84 (by omega))))
      · exact Or.inr (Or.inr (Or.inr (hmem_getD 85 (by omega))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))
    · simp only [if_neg h0, if_neg h1]
      have htb := pmDivTick_bounds hck hfk hfw_lo hfw_hi t
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have hx_w : ECDSAAdd.wires [Instr.X gW] ⊆ (gW :: sW :: (yReg ++ rReg ++ work)).toFinset := by
          intro u hu; simp [ECDSAAdd.wires, Instr.wires] at hu; subst hu; simp
        have ha := pmAddHalve_wires (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t)
          htb.1 (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.wires_append]
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset hx_w ?_) hx_w) hsw_w
        intro u h
        have h1w := ha h
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1w ⊢
        rcases h1w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ((h | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 80 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 81 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 82 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 83 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 84 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 85 (by omega))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))
      · simp only [↓reduceIte] at hw ⊢
        have hx_w : ECDSAAdd.wires [Instr.X gW] ⊆ (gW :: sW :: (yReg ++ rReg ++ work)).toFinset := by
          intro u hu; simp [ECDSAAdd.wires, Instr.wires] at hu; subst hu; simp
        have ha := WR2ATwoChunk.pmAddHalve2_wires (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t)
          (by omega) (by omega) htb.2.2.1 (by omega) gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.wires_append]
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset hx_w ?_) hx_w) hsw_w
        intro u h
        have h1w := ha h
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1w ⊢
        rcases h1w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ((h | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 123 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 124 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 125 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 126 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 127 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 128 (by omega))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))

theorem pmMulTickW_wires (use2 : Bool) (ck fk fw : Nat) (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (t : Nat) (gW sW : Wire) :
    ECDSAAdd.wires (pmMulTickW use2 ck fk fw yReg rReg work t gW sW) ⊆
      (gW :: sW :: (yReg ++ rReg ++ work)).toFinset := by
  have hsw_w : ECDSAAdd.wires (if t = 438 then [] else swapRegisters sW rReg yReg) ⊆
      (gW :: sW :: (yReg ++ rReg ++ work)).toFinset := by
    split_ifs
    · simp [ECDSAAdd.wires]
    · intro u hu
      have := swapRegisters_wires sW rReg yReg (by rw [hr, hy]) hu
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at this ⊢; tauto
  have hmem_getD (k : Nat) (hk : k < work.length) : work.getD k 0 ∈ work := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  unfold pmMulTickW
  by_cases h0 : t = 0
  · simp [h0, ECDSAAdd.wires]
  · by_cases h1 : t = 1
    · simp only [if_neg h0, if_pos h1]
      have hw86 : 86 ≤ work.length := by cases use2 <;> simp at hw <;> omega
      intro u hu
      have h1w := pmStep1Mul_wires gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
        hy hr (by simp [Nat.min_eq_left (show 84 ≤ work.length by omega)]) hu
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1w ⊢
      rcases h1w with rfl | rfl | rfl | rfl | ((h | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (hmem_getD 84 (by omega))))
      · exact Or.inr (Or.inr (Or.inr (hmem_getD 85 (by omega))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))
    · simp only [if_neg h0, if_neg h1]
      have htb := pmMulTick_bounds hck hfk hfw_lo hfw_hi t
      cases use2
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        have ha := pmDoubleAdd_wires (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t)
          htb.1 htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.wires_append]
        refine Finset.union_subset hsw_w ?_
        intro u h
        have h1w := ha h
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1w ⊢
        rcases h1w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ((h | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 80 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 81 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 82 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 83 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 84 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 85 (by omega))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))
      · simp only [↓reduceIte] at hw ⊢
        have ha := WR2ATwoChunk.pmDoubleAdd2_wires (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t)
          (by omega) htb.2.1 htb.2.2.1 htb.2.2.2 gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw])
        simp only [ECDSAAdd.wires_append]
        refine Finset.union_subset hsw_w ?_
        intro u h
        have h1w := ha h
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1w ⊢
        rcases h1w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ((h | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 123 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 124 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 125 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 126 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 127 (by omega))))
        · exact Or.inr (Or.inr (Or.inr (hmem_getD 128 (by omega))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))

end WR2ATwoStage

/-!
WR 2A Part 7c: Unified `pmDivTickW_correct` & `pmMulTickW_correct`
supporting BOTH 2-chunk (`t ≤ 235`, `work.length = 129`, `ck2 = ck - 1`) and
3-chunk (`t > 235`, `work.length = 86`, `pmDivTickCK ck t` / `pmMulTickCK ck t`)
on arbitrary physical `(rReg, work)`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

theorem pmDivTickW_correct (use2 : Bool) (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalkV2 ck fk fw x κ)
    (t : Nat) (ht1 : 1 ≤ t) (ht_lt : t < 439) (huse2 : use2 = decide (t ≤ 235))
    (gW sW : Wire) (hnd : (gW :: sW :: (yReg ++ rReg ++ work)).Nodup)
    (h449 : t = 438 →
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1)
    (s : State) (m : List Bool)
    (hbits_g : s.basis gW =
      (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1)
    (hbits_s : s.basis sW =
      (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hwork0 : ∀ w ∈ work, s.basis w = false)
    (hpay : let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue rReg s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let res := ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work t gW sW) m s
    let z' := ECDSAAdd.SkywalkNat.step^[t + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hp0 : 0 < ECDSAAdd.p := p_pos
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hcnt := List.nodup_iff_count.mp hnd
  have hcls := SkywalkTrace.iter_code_classified t false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hz_valid := ECDSAAdd.SkywalkNat.iter_valid t (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hstep_pay := skywalkPayload_step_record (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) κ
    (s.basis gW) (s.basis sW) hz_valid.2.1 (hbits_g.trans hcls.1)
    (fun h => hbits_s.trans (hcls.2.1 h)) (fun h1 h2 => hcls.2.2.1 h1 (hbits_s.symm.trans h2))
    (fun h1 h2 => hcls.2.2.2 h1 (hbits_s.symm.trans h2))
  have hz_succ : ECDSAAdd.SkywalkNat.step^[t + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) =
      ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) :=
    Function.iterate_succ_apply' _ t _
  have hmem_getD (k : Nat) (hk : k < work.length) : work.getD k 0 ∈ work := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have ht0 : t ≠ 0 := by omega
  unfold pmDivTickW
  dsimp only
  rw [if_neg ht0]
  by_cases ht1_eq : t = 1
  · rw [if_pos ht1_eq]
    have hs1 := skywalkPayload_step1_start x hx_odd hx_lt κ
    dsimp only at hpay hs1
    rw [ht1_eq, hs1] at hpay
    have hw86 : 86 ≤ work.length := by cases use2 <;> simp at hw <;> omega
    have hnd1 : (gW :: sW :: work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 84)).Nodup := by
      have hsp := work_split_step1 work hw86
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w
      have hsub := (List.take_sublist 86 work).count_le w
      rw [hsp] at hsub
      simp only [List.count_cons, List.count_append, List.count_nil] at this hsub ⊢; omega
    have hres := pmStep1Div_correct gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
      hy hr (by simp [Nat.min_eq_left (show 84 ≤ work.length by omega)]) hnd1
      s m (by rw [hpay.2]; exact ZMod.val_lt _) (by simpa [ZMod.val_zero] using hpay.1)
      (hwork0 _ (hmem_getD 84 (by omega))) (hwork0 _ (hmem_getD 85 (by omega)))
      (fun w hwt => hwork0 w (List.mem_of_mem_take hwt)) (by rw [hpay.2]; exact hgood.1)
    refine ⟨hres.1, hres.2.1, ?_, ?_⟩
    · have hf := skywalkFieldNat_field (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
      have hlt := skywalkFieldNat_lt (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
      rw [hres.2.2.1, hpay.2, hz_succ]
      have heq1 : ((skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).1 : ECDSAAdd.Fp) =
          (skywalkPayloadFor (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).u
            (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).v κ).1 := by
        have hfp := congrArg Prod.fst hf
        simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
        rw [hfp, ← hs1, ← ht1_eq]; exact congrArg Prod.fst hstep_pay
      have hv := congrArg ZMod.val heq1
      rwa [ZMod.val_natCast_of_lt hlt.1] at hv
    · have hf := skywalkFieldNat_field (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
      have hlt := skywalkFieldNat_lt (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
      rw [hres.2.2.2, hpay.2, hz_succ]
      have heq2 : ((skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).2 : ECDSAAdd.Fp) =
          (skywalkPayloadFor (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).u
            (ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p))).v κ).2 := by
        have hfp := congrArg Prod.snd hf
        simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
        rw [hfp, ← hs1, ← ht1_eq]; exact congrArg Prod.snd hstep_pay
      have hv := congrArg ZMod.val heq2
      rwa [ZMod.val_natCast_of_lt hlt.2] at hv
  · rw [if_neg ht1_eq]
    have ht2 : 2 ≤ t := by omega
    dsimp only at hpay
    set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    have hnd_sw : (sW :: (rReg ++ yReg)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hgW_not_ry : gW ∉ rReg ∧ gW ∉ yReg := by
      constructor <;> intro hm <;>
        (have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt gW; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    have hgW_not_w : gW ∉ work := fun hm => by
      have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt gW; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hw_el (w : Wire) (hwm : w ∈ work) : w ≠ gW ∧ s.basis w = false :=
      ⟨fun e => hgW_not_w (e ▸ hwm), hwork0 w hwm⟩
    have hcls1 : (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 =
        decide (z.u % 2 = 0) := hcls.1
    have htb := pmDivTick_bounds hck.2 hfk.2 hfw_lo hfw_hi t
    have hsplit (p q : Program) (r : List Bool) (st : State) :
        ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
      ⟨_, _, ECDSAAdd.run_append p q r st⟩
    -- Unify the cell call across `use2 = true` (2-chunk) and `use2 = false` (3-chunk)!
    let cellProg : Program := if use2 then
        WR2ATwoChunk.pmAddHalve2 (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t) gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
      else
        pmAddHalve (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
    have hprog_eq : (if use2 = true then
          [Instr.X gW] ++
          WR2ATwoChunk.pmAddHalve2 (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t) gW yReg rReg (work.take 123)
            (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0) ++
          [Instr.X gW] ++ (if t = 438 then [] else swapRegisters sW rReg yReg)
        else
          [Instr.X gW] ++
          pmAddHalve (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) gW yReg rReg (work.take 80)
            (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0) ++
          [Instr.X gW] ++ (if t = 438 then [] else swapRegisters sW rReg yReg)) =
        [Instr.X gW] ++ cellProg ++ [Instr.X gW] ++ (if t = 438 then [] else swapRegisters sW rReg yReg) := by
      cases use2 <;> rfl
    rw [hprog_eq]
    obtain ⟨m123, m4, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
    obtain ⟨m12, m3, h'⟩ := hsplit _ _ m123 s; rw [h']; clear h'
    obtain ⟨m1, m2, h'⟩ := hsplit _ _ m12 s; rw [h']; clear h'
    obtain ⟨s1, hs1⟩ : ∃ st, ECDSAAdd.run [Instr.X gW] m1 s = st := ⟨_, rfl⟩; rw [hs1]
    obtain ⟨s2, hs2⟩ : ∃ st, ECDSAAdd.run cellProg m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
    obtain ⟨s3, hs3⟩ : ∃ st, ECDSAAdd.run [Instr.X gW] m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
    obtain ⟨s4, hs4⟩ : ∃ st, ECDSAAdd.run (if t = 438 then [] else swapRegisters sW rReg yReg) m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
    have hx1 := run_X_single gW m1 s; rw [hs1] at hx1
    have hs1_y : ECDSAAdd.regValue yReg s1.basis = (skywalkPayloadFor z.u z.v κ).2.val :=
      (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hx1.2.2 q (fun e => hgW_not_ry.2 (e ▸ hq)))).trans hpay.2
    have hs1_r : ECDSAAdd.regValue rReg s1.basis = (skywalkPayloadFor z.u z.v κ).1.val :=
      (ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hx1.2.2 q (fun e => hgW_not_ry.1 (e ▸ hq)))).trans hpay.1
    have hpm : s2.phase = s1.phase ∧ (∀ q, q ∉ rReg → s2.basis q = s1.basis q) ∧
        ECDSAAdd.regValue rReg s2.basis =
          halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p (!s1.basis gW) (ECDSAAdd.regValue rReg s1.basis) (ECDSAAdd.regValue yReg s1.basis)) := by
      have hg2 := hgood.2 t ht2 ht_lt
      have hrg := pmDivTick_range (ck := ck) (fk := fk) (fw := fw) (by omega) (by omega) hfk.1 (by omega) hfw_lo (by omega) t
      cases huse2_val : use2
      · have hnot235 : ¬ (t ≤ 235) := by rw [huse2_val] at huse2; simpa using huse2.symm
        simp only [hnot235, ↓reduceIte] at hg2
        dsimp only [cellProg] at hs2
        simp only [huse2_val, Bool.false_eq_true, ↓reduceIte] at hw hs2
        have hsp := work_split_86 work hw
        have hnd_pm : (gW :: work.getD 80 0 :: work.getD 81 0 :: work.getD 82 0 :: work.getD 83 0 ::
            work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 80)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        have hgood_t : GoodPMAddHalve (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) (s1.basis gW) (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val ∨
            (s1.basis gW = false ∧ (skywalkPayloadFor z.u z.v κ).1.val = (skywalkPayloadFor z.u z.v κ).2.val ∧
             1 ≤ pmDivTickCK ck t ∧ 1 ≤ pmDivTickFK fk t ∧ GoodPMAddHalveTerm (pmDivTickCK ck t) (pmDivTickFK fk t) (skywalkPayloadFor z.u z.v κ).1.val) := by
          rcases hg2 with hg2 | ⟨hzu, htm⟩
          · left; rw [hx1.2.1, hbits_g, hcls1]
            have h1 : (skywalkPayloadFor z.u z.v κ).1 = ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ := by unfold skywalkPayloadFor; push_cast; ring
            have h2 : (skywalkPayloadFor z.u z.v κ).2 = (z.v : ECDSAAdd.Fp) * κ := rfl
            rw [h1, h2]; exact hg2
          · right
            have hzv : z.v = 1 := (skywalkNat_term_mono_local hx_odd hx_lt hzu (le_refl t)).2
            have hpay_eq : (skywalkPayloadFor z.u z.v κ).1 = κ ∧ (skywalkPayloadFor z.u z.v κ).2 = κ := by unfold skywalkPayloadFor; rw [hzu, hzv]; simp
            exact ⟨by rw [hx1.2.1, hbits_g, hcls1, hzu]; decide, by rw [hpay_eq.1, hpay_eq.2],
              hrg.1, hrg.2.2.1, by rw [hpay_eq.1]; exact htm⟩
        have h := pmAddHalve_correct (pmDivTickCK ck t) (pmDivTickFK fk t) (pmDivTickFW fw t) htb.1 (by omega) htb.2.2.1 (by omega)
          gW yReg rReg (work.take 80) (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw]) hnd_pm s1 m2
          (by rw [hs1_y]; exact ZMod.val_lt _) (by rw [hs1_r]; exact ZMod.val_lt _)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 80 (by omega))).1).trans (hw_el _ (hmem_getD 80 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 81 (by omega))).1).trans (hw_el _ (hmem_getD 81 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 82 (by omega))).1).trans (hw_el _ (hmem_getD 82 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 83 (by omega))).1).trans (hw_el _ (hmem_getD 83 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 84 (by omega))).1).trans (hw_el _ (hmem_getD 84 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 85 (by omega))).1).trans (hw_el _ (hmem_getD 85 (by omega))).2)
          (fun w hwt => (hx1.2.2 w (hw_el w (List.mem_of_mem_take hwt)).1).trans (hw_el w (List.mem_of_mem_take hwt)).2)
          (by rw [hs1_r, hs1_y]; exact hgood_t)
        rwa [hs2] at h
      · have hle235 : t ≤ 235 := by rw [huse2_val] at huse2; simpa using huse2.symm
        simp only [hle235, ↓reduceIte] at hg2
        dsimp only [cellProg] at hs2
        simp only [huse2_val, ↓reduceIte] at hw hs2
        have hsp := work_split_129 work hw
        have hnd_pm : (gW :: work.getD 123 0 :: work.getD 124 0 :: work.getD 125 0 :: work.getD 126 0 ::
            work.getD 127 0 :: work.getD 128 0 :: (yReg ++ rReg ++ work.take 123)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        have hgood_t : WR2ATwoChunk.GoodPMAddHalve2 (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t) (s1.basis gW) (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val ∨
            (s1.basis gW = false ∧ (skywalkPayloadFor z.u z.v κ).1.val = (skywalkPayloadFor z.u z.v κ).2.val ∧
             1 ≤ ck - 1 ∧ 1 ≤ pmDivTickFK fk t ∧ WR2ATwoChunk.GoodPMAddHalveTerm2 (ck - 1) (pmDivTickFK fk t) (skywalkPayloadFor z.u z.v κ).1.val) := by
          rcases hg2 with hg2 | ⟨hzu, htm⟩
          · left; rw [hx1.2.1, hbits_g, hcls1]
            have h1 : (skywalkPayloadFor z.u z.v κ).1 = ((2 * z.u + z.v : Nat) : ECDSAAdd.Fp) * κ := by unfold skywalkPayloadFor; push_cast; ring
            have h2 : (skywalkPayloadFor z.u z.v κ).2 = (z.v : ECDSAAdd.Fp) * κ := rfl
            rw [h1, h2]; exact hg2
          · right
            have hzv : z.v = 1 := (skywalkNat_term_mono_local hx_odd hx_lt hzu (le_refl t)).2
            have hpay_eq : (skywalkPayloadFor z.u z.v κ).1 = κ ∧ (skywalkPayloadFor z.u z.v κ).2 = κ := by unfold skywalkPayloadFor; rw [hzu, hzv]; simp
            exact ⟨by rw [hx1.2.1, hbits_g, hcls1, hzu]; decide, by rw [hpay_eq.1, hpay_eq.2],
              by omega, hrg.2.2.1, by rw [hpay_eq.1]; exact htm⟩
        have h := WR2ATwoChunk.pmAddHalve2_correct (ck - 1) (pmDivTickFK fk t) (pmDivTickFW fw t) (by omega) (by omega) htb.2.2.1 (by omega)
          gW yReg rReg (work.take 123) (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw]) hnd_pm s1 m2
          (by rw [hs1_y]; exact ZMod.val_lt _) (by rw [hs1_r]; exact ZMod.val_lt _)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 123 (by omega))).1).trans (hw_el _ (hmem_getD 123 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 124 (by omega))).1).trans (hw_el _ (hmem_getD 124 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 125 (by omega))).1).trans (hw_el _ (hmem_getD 125 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 126 (by omega))).1).trans (hw_el _ (hmem_getD 126 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 127 (by omega))).1).trans (hw_el _ (hmem_getD 127 (by omega))).2)
          ((hx1.2.2 _ (hw_el _ (hmem_getD 128 (by omega))).1).trans (hw_el _ (hmem_getD 128 (by omega))).2)
          (fun w hwt => (hx1.2.2 w (hw_el w (List.mem_of_mem_take hwt)).1).trans (hw_el w (List.mem_of_mem_take hwt)).2)
          (by rw [hs1_r, hs1_y]; exact hgood_t)
        rwa [hs2] at h
    have hx3 := run_X_single gW m3 s2; rw [hs3] at hx3
    have hs3_out (q : Wire) (hqr : q ∉ rReg) : s3.basis q = s.basis q := by
      by_cases hqg : q = gW
      · subst q; rw [hx3.2.1, hpm.2.1 gW hqr, hx1.2.1, Bool.not_not]
      · exact (hx3.2.2 q hqg).trans ((hpm.2.1 q hqr).trans (hx1.2.2 q hqg))
    have hs3_sW : s3.basis sW = s.basis sW := hs3_out sW (fun hm => by
      have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt sW; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    have hs3_r : ECDSAAdd.regValue rReg s3.basis =
        halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p (s.basis gW) (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val) := by
      rw [ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hx3.2.2 q (fun e => hgW_not_ry.1 (e ▸ hq))),
          hpm.2.2, hs1_r, hs1_y, hx1.2.1, Bool.not_not]
    have hs3_y : ECDSAAdd.regValue yReg s3.basis = (skywalkPayloadFor z.u z.v κ).2.val :=
      (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hs3_out q (fun hm => by
        have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt q
        simp only [List.count_cons, List.count_append] at h3; omega))).trans hpay.2
    have hf := skywalkFieldNat_field (s.basis gW) (s.basis sW)
      (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val (ZMod.val_lt _)
    have hlt := skywalkFieldNat_lt (s.basis gW) (s.basis sW)
      (skywalkPayloadFor z.u z.v κ).1.val (skywalkPayloadFor z.u z.v κ).2.val (ZMod.val_lt _)
    simp only [ZMod.natCast_zmod_val, Prod.mk.eta, hstep_pay] at hf
    by_cases ht449 : t = 438
    · rw [if_pos ht449] at hs4
      have hs4_eq : s4 = s3 := hs4.symm
      have hterm := h449 ht449
      have hz_eq : ECDSAAdd.SkywalkNat.step z = ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) := by
        rw [← hz_succ, show t + 1 = 439 by omega]
      have hpay450 : skywalkPayloadFor (ECDSAAdd.SkywalkNat.step z).u (ECDSAAdd.SkywalkNat.step z).v κ = (κ, κ) := by
        rw [hz_eq, hterm.1, hterm.2]
        simp only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul]
      rw [hpay450] at hf
      have hv1 := congrArg (fun p : ECDSAAdd.Fp × ECDSAAdd.Fp => p.1.val) hf
      have hv2 := congrArg (fun p : ECDSAAdd.Fp × ECDSAAdd.Fp => p.2.val) hf
      dsimp only at hv1 hv2
      rw [ZMod.val_natCast_of_lt hlt.1] at hv1
      rw [ZMod.val_natCast_of_lt hlt.2] at hv2
      rw [hs4_eq]
      refine ⟨hx3.1.trans (hpm.1.trans hx1.1), fun q hqr _ => hs3_out q hqr, ?_, ?_⟩
      · rw [hs3_r, hz_succ, hpay450]
        cases hsB : s.basis sW
        · simpa [skywalkFieldNat, hsB] using hv1
        · simpa [skywalkFieldNat, hsB] using hv2
      · rw [hs3_y, hz_succ, hpay450]
        cases hsB : s.basis sW
        · simpa [skywalkFieldNat, hsB] using hv2
        · simpa [skywalkFieldNat, hsB] using hv1
    · rw [if_neg ht449] at hs4
      have hsw := swapRegisters_correct sW rReg yReg (by rw [hr, hy]) hnd_sw s3 m4
      rw [hs4] at hsw
      refine ⟨hsw.1.trans (hx3.1.trans (hpm.1.trans hx1.1)),
        fun q hqr hqy => (hsw.2.1 q hqr hqy).trans (hs3_out q hqr), ?_, ?_⟩
      · rw [hsw.2.2.1, hs3_sW, hs3_r, hs3_y, hz_succ]
        rw [skywalkFieldNat_fst ECDSAAdd.p (s.basis gW) (s.basis sW)]
        have hv := congrArg (fun p : ECDSAAdd.Fp × ECDSAAdd.Fp => p.1.val) hf
        dsimp only at hv
        rw [ZMod.val_natCast_of_lt hlt.1] at hv
        exact hv
      · rw [hsw.2.2.2, hs3_sW, hs3_r, hs3_y, hz_succ]
        rw [skywalkFieldNat_snd ECDSAAdd.p (s.basis gW) (s.basis sW)]
        have hv := congrArg (fun p : ECDSAAdd.Fp × ECDSAAdd.Fp => p.2.val) hf
        dsimp only at hv
        rw [ZMod.val_natCast_of_lt hlt.2] at hv
        exact hv

theorem pmMulTickW_correct (use2 : Bool) (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalkV2 ck fk fw x κ)
    (t : Nat) (ht1 : 1 ≤ t) (ht_lt : t < 439) (huse2 : use2 = decide (t ≤ 235))
    (gW sW : Wire) (hnd : (gW :: sW :: (yReg ++ rReg ++ work)).Nodup)
    (h449 : t = 438 →
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1)
    (s : State) (m : List Bool)
    (hbits_g : s.basis gW =
      (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1)
    (hbits_s : s.basis sW =
      (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hwork0 : ∀ w ∈ work, s.basis w = false)
    (hpay : let z' := ECDSAAdd.SkywalkNat.step^[t + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue rReg s.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z'.u z'.v κ).2.val) :
    let res := ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work t gW sW) m s
    let z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hp0 : 0 < ECDSAAdd.p := p_pos
  have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
  have hcnt := List.nodup_iff_count.mp hnd
  have hcls := SkywalkTrace.iter_code_classified t false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hz_valid := ECDSAAdd.SkywalkNat.iter_valid t (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
  have hstep_pay := skywalkPayload_step_record (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) κ
    (s.basis gW) (s.basis sW) hz_valid.2.1 (hbits_g.trans hcls.1)
    (fun h => hbits_s.trans (hcls.2.1 h)) (fun h1 h2 => hcls.2.2.1 h1 (hbits_s.symm.trans h2))
    (fun h1 h2 => hcls.2.2.2 h1 (hbits_s.symm.trans h2))
  have hz_succ : ECDSAAdd.SkywalkNat.step^[t + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) =
      ECDSAAdd.SkywalkNat.step (ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)) :=
    Function.iterate_succ_apply' _ t _
  have hmem_getD (k : Nat) (hk : k < work.length) : work.getD k 0 ∈ work := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  have ht0 : t ≠ 0 := by omega
  unfold pmMulTickW
  dsimp only
  rw [if_neg ht0]
  by_cases ht1_eq : t = 1
  · rw [if_pos ht1_eq]
    have hs1 := skywalkPayload_step1_start x hx_odd hx_lt κ
    dsimp only at hpay hs1
    have hfn := skywalkFieldNat_field (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
    have hfn_lt := skywalkFieldNat_lt (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _)
    have hin1 : ECDSAAdd.regValue rReg s.basis =
        (skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).1 := by
      rw [hpay.1, hz_succ]
      have hfp := congrArg Prod.fst hfn
      simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
      rw [← hs1, ← ht1_eq, hstep_pay] at hfp
      have hv := congrArg ZMod.val hfp
      rw [ZMod.val_natCast_of_lt hfn_lt.1] at hv
      exact hv.symm
    have hin2 : ECDSAAdd.regValue yReg s.basis =
        (skywalkFieldNat ECDSAAdd.p (s.basis gW) (s.basis sW) 0 ((x : ECDSAAdd.Fp) * κ).val).2 := by
      rw [hpay.2, hz_succ]
      have hfp := congrArg Prod.snd hfn
      simp only [Nat.cast_zero, ZMod.natCast_zmod_val] at hfp
      rw [← hs1, ← ht1_eq, hstep_pay] at hfp
      have hv := congrArg ZMod.val hfp
      rw [ZMod.val_natCast_of_lt hfn_lt.2] at hv
      exact hv.symm
    have hw86 : 86 ≤ work.length := by cases use2 <;> simp at hw <;> omega
    have hnd1 : (gW :: sW :: work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 84)).Nodup := by
      have hsp := work_split_step1 work hw86
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w
      have hsub := (List.take_sublist 86 work).count_le w
      rw [hsp] at hsub
      simp only [List.count_cons, List.count_append, List.count_nil] at this hsub ⊢; omega
    have hres := pmStep1Mul_correct gW sW yReg rReg (work.take 84) (work.getD 84 0) (work.getD 85 0)
      hy hr (by simp [Nat.min_eq_left (show 84 ≤ work.length by omega)]) hnd1
      s m ((x : ECDSAAdd.Fp) * κ).val (ZMod.val_lt _) hgood.1 hin1 hin2
      (hwork0 _ (hmem_getD 84 (by omega))) (hwork0 _ (hmem_getD 85 (by omega)))
      (fun w hwt => hwork0 w (List.mem_of_mem_take hwt))
    refine ⟨hres.1, hres.2.1, ?_, ?_⟩
    · rw [ht1_eq, hs1, ZMod.val_zero]; exact hres.2.2.1
    · rw [ht1_eq, hs1]; exact hres.2.2.2
  · rw [if_neg ht1_eq]
    have ht2 : 2 ≤ t := by omega
    set z := ECDSAAdd.SkywalkNat.step^[t] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    set z1 := ECDSAAdd.SkywalkNat.step z
    have hnd_sw : (sW :: (rReg ++ yReg)).Nodup := by
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hsplit (p q : Program) (r : List Bool) (st : State) :
        ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
      ⟨_, _, ECDSAAdd.run_append p q r st⟩
    let cellProg : Program := if use2 then
        WR2ATwoChunk.pmDoubleAdd2 (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t) gW yReg rReg (work.take 123)
          (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
      else
        pmDoubleAdd (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) gW yReg rReg (work.take 80)
          (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
    have hprog_eq : (if use2 = true then
          (if t = 438 then [] else swapRegisters sW rReg yReg) ++
          WR2ATwoChunk.pmDoubleAdd2 (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t) gW yReg rReg (work.take 123)
            (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
        else
          (if t = 438 then [] else swapRegisters sW rReg yReg) ++
          pmDoubleAdd (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) gW yReg rReg (work.take 80)
            (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)) =
        (if t = 438 then [] else swapRegisters sW rReg yReg) ++ cellProg := by
      cases use2 <;> rfl
    rw [hprog_eq]
    obtain ⟨m1, m2, h'⟩ := hsplit _ _ m s; rw [h']; clear h'
    obtain ⟨s1, hs1⟩ : ∃ st, ECDSAAdd.run (if t = 438 then [] else swapRegisters sW rReg yReg) m1 s = st := ⟨_, rfl⟩; rw [hs1]
    obtain ⟨s2, hs2⟩ : ∃ st, ECDSAAdd.run cellProg m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
    dsimp only at hpay; rw [hz_succ] at hpay
    have hsw : s1.phase = s.phase ∧
        (∀ q, q ∉ rReg → q ∉ yReg → s1.basis q = s.basis q) ∧
        ECDSAAdd.regValue rReg s1.basis = (if s.basis sW = true then (skywalkPayloadFor z1.u z1.v κ).2 else (skywalkPayloadFor z1.u z1.v κ).1).val ∧
        ECDSAAdd.regValue yReg s1.basis = (if s.basis sW = true then (skywalkPayloadFor z1.u z1.v κ).1 else (skywalkPayloadFor z1.u z1.v κ).2).val := by
      by_cases ht449 : t = 438
      · rw [if_pos ht449] at hs1
        have hs1_eq : s1 = s := hs1.symm
        have hterm := h449 ht449
        have hz1_eq : z1 = ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) := by
          rw [← hz_succ, ht449]
        have hpay450 : skywalkPayloadFor z1.u z1.v κ = (κ, κ) := by
          rw [hz1_eq, hterm.1, hterm.2]
          simp only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul]
        rw [hs1_eq]
        refine ⟨rfl, fun _ _ _ => rfl, ?_, ?_⟩
        · rw [hpay.1, hpay450]; cases s.basis sW <;> rfl
        · rw [hpay.2, hpay450]; cases s.basis sW <;> rfl
      · rw [if_neg ht449] at hs1
        have hsw' := swapRegisters_correct sW rReg yReg (by rw [hr, hy]) hnd_sw s m1
        rw [hs1] at hsw'
        refine ⟨hsw'.1, hsw'.2.1, ?_, ?_⟩
        · rw [hsw'.2.2.1, hpay.1, hpay.2]; cases s.basis sW <;> rfl
        · rw [hsw'.2.2.2, hpay.1, hpay.2]; cases s.basis sW <;> rfl
    let α1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.u : ECDSAAdd.Fp) else ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp)
    let β1 : ECDSAAdd.Fp := if z.u % 2 ≠ 0 ∧ z.u ≤ z.v then (z.v : ECDSAAdd.Fp) else (z1.v : ECDSAAdd.Fp)
    have hunsw :
        (if s.basis sW = true then (skywalkPayloadFor z1.u z1.v κ).2 else (skywalkPayloadFor z1.u z1.v κ).1) = α1 * κ ∧
        (if s.basis sW = true then (skywalkPayloadFor z1.u z1.v κ).1 else (skywalkPayloadFor z1.u z1.v κ).2) = β1 * κ := by
      have hpay1 : (skywalkPayloadFor z1.u z1.v κ).1 = ((2 * z1.u + z1.v : Nat) : ECDSAAdd.Fp) * κ := by
        unfold skywalkPayloadFor; push_cast; ring
      have hpay2 : (skywalkPayloadFor z1.u z1.v κ).2 = (z1.v : ECDSAAdd.Fp) * κ := rfl
      cases hsB : s.basis sW
      · simp only [Bool.false_eq_true, ↓reduceIte, hpay1, hpay2]
        by_cases hcond : z.u % 2 ≠ 0 ∧ z.u ≤ z.v
        · have hge := hcls.2.2.2 hcond.1 (hbits_s.symm.trans hsB)
          have heq : z.u = z.v := by omega
          have hstep : z1 = ⟨0, z.u⟩ := by
            change ECDSAAdd.SkywalkNat.step z = ⟨0, z.u⟩
            unfold ECDSAAdd.SkywalkNat.step
            have hnz : z.u ≠ 0 := by omega
            rw [if_neg hnz, if_neg hcond.1, if_pos (by omega)]; simp [heq]
          dsimp only [α1, β1]; rw [if_pos hcond, if_pos hcond, hstep]; simp [heq]
        · dsimp only [α1, β1]; rw [if_neg hcond, if_neg hcond]; exact ⟨rfl, rfl⟩
      · simp only [↓reduceIte, hpay1, hpay2]
        have hodd : z.u % 2 ≠ 0 := fun he => by
          have := hbits_s.trans (hcls.2.1 he); rw [hsB] at this; cases this
        have hle : z.u ≤ z.v := hcls.2.2.1 hodd (hbits_s.symm.trans hsB)
        have hcond : z.u % 2 ≠ 0 ∧ z.u ≤ z.v := ⟨hodd, hle⟩
        have hstep : z1 = ⟨(z.v - z.u) / 2, z.u⟩ := by
          change ECDSAAdd.SkywalkNat.step z = ⟨(z.v - z.u) / 2, z.u⟩
          unfold ECDSAAdd.SkywalkNat.step
          have hnz : z.u ≠ 0 := by omega
          rw [if_neg hnz, if_neg hodd]
          by_cases hv : z.v ≤ z.u
          · rw [if_pos hv]; have heq : z.v = z.u := by omega
            simp [heq]
          · rw [if_neg hv]
        have h2u : 2 * ((z.v - z.u) / 2) + z.u = z.v := by have := hz_valid.2.1; omega
        dsimp only [α1, β1]; rw [if_pos hcond, if_pos hcond, hstep]; exact ⟨rfl, by rw [h2u]⟩
    have hnot_ry (u : Wire) (hu : u = gW ∨ u ∈ work) : u ∉ rReg ∧ u ∉ yReg := by
      constructor <;> intro hm <;> (
        have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt u
        rcases hu with rfl | hc <;> (try have h3 := List.count_pos_iff.mpr hc) <;>
          simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2 <;> omega)
    have hs1_gW : s1.basis gW = s.basis gW := hsw.2.1 gW (hnot_ry gW (Or.inl rfl)).1 (hnot_ry gW (Or.inl rfl)).2
    have hs1_r : ECDSAAdd.regValue rReg s1.basis = (α1 * κ).val := by rw [hsw.2.2.1, hunsw.1]
    have hs1_y : ECDSAAdd.regValue yReg s1.basis = (β1 * κ).val := by rw [hsw.2.2.2, hunsw.2]
    have hcls1 : (SkywalkTrace.code (SkywalkTrace.next^[t] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 =
        decide (z.u % 2 = 0) := hcls.1
    have htb := pmMulTick_bounds hck.2 hfk.2 hfw_lo hfw_hi t
    have hpm : s2.phase = s1.phase ∧ (∀ q, q ∉ rReg → s2.basis q = s1.basis q) ∧
        ECDSAAdd.regValue rReg s2.basis =
          (2 * ECDSAAdd.regValue rReg s1.basis + if s1.basis gW then ECDSAAdd.p - ECDSAAdd.regValue yReg s1.basis else ECDSAAdd.regValue yReg s1.basis) % ECDSAAdd.p := by
      have hrg := pmMulTick_range (ck := ck) (fk := fk) (fw := fw) (by omega) (by omega) hfk.1 (by omega) (by omega) (by omega) t
      cases huse2_val : use2
      · have hnot235 : ¬ (t ≤ 235) := by rw [huse2_val] at huse2; simpa using huse2.symm
        dsimp only [cellProg] at hs2
        simp only [huse2_val, Bool.false_eq_true, ↓reduceIte] at hw hs2
        have hsp := work_split_86 work hw
        have hnd_pm : (gW :: work.getD 80 0 :: work.getD 81 0 :: work.getD 82 0 :: work.getD 83 0 ::
            work.getD 84 0 :: work.getD 85 0 :: (yReg ++ rReg ++ work.take 80)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        have hgood_t : GoodPMDoubleAdd (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) (s1.basis gW) (α1 * κ).val (β1 * κ).val ∨
            (s1.basis gW = true ∧ (α1 * κ).val = (β1 * κ).val ∧ 1 ≤ pmMulTickCK ck t ∧ 1 ≤ pmMulTickFK fk t) := by
          by_cases hzu : z.u = 0
          · right
            have hzv : z.v = 1 := (skywalkNat_term_mono_local hx_odd hx_lt hzu (le_refl t)).2
            have hz1 : z1 = z := by dsimp only [z1]; unfold ECDSAAdd.SkywalkNat.step; rw [if_pos hzu]
            have hab : α1 = 1 ∧ β1 = 1 := by dsimp only [α1, β1]; rw [hz1, hzu, hzv]; simp
            exact ⟨by rw [hs1_gW, hbits_g, hcls1, hzu]; decide, by rw [hab.1, hab.2], hrg.1, hrg.2.2.1⟩
          · left; rw [hs1_gW, hbits_g, hcls1]
            have hg2 := hgood.2 t ht2 ht_lt hzu; simp only [hnot235, ↓reduceIte] at hg2; exact hg2
        have h := pmDoubleAdd_correct (pmMulTickCK ck t) (pmMulTickFK fk t) (pmMulTickFW fw t) htb.1 htb.2.1 htb.2.2.1 htb.2.2.2
          gW yReg rReg (work.take 80) (work.getD 80 0) (work.getD 81 0) (work.getD 82 0) (work.getD 83 0) (work.getD 84 0) (work.getD 85 0)
          hy hr (by simp [hw]) hnd_pm s1 m2
          (by rw [hs1_y]; exact ZMod.val_lt _) (by rw [hs1_r]; exact ZMod.val_lt _)
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 80 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 80 (by omega)))).2).trans (hwork0 _ (hmem_getD 80 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 81 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 81 (by omega)))).2).trans (hwork0 _ (hmem_getD 81 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 82 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 82 (by omega)))).2).trans (hwork0 _ (hmem_getD 82 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 83 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 83 (by omega)))).2).trans (hwork0 _ (hmem_getD 83 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 84 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 84 (by omega)))).2).trans (hwork0 _ (hmem_getD 84 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 85 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 85 (by omega)))).2).trans (hwork0 _ (hmem_getD 85 (by omega))))
          (fun w hwt => (hsw.2.1 w (hnot_ry w (Or.inr (List.mem_of_mem_take hwt))).1 (hnot_ry w (Or.inr (List.mem_of_mem_take hwt))).2).trans (hwork0 w (List.mem_of_mem_take hwt)))
          (by rw [hs1_r, hs1_y]; exact hgood_t)
        rwa [hs2] at h
      · have hle235 : t ≤ 235 := by rw [huse2_val] at huse2; simpa using huse2.symm
        dsimp only [cellProg] at hs2
        simp only [huse2_val, ↓reduceIte] at hw hs2
        have hsp := work_split_129 work hw
        have hnd_pm : (gW :: work.getD 123 0 :: work.getD 124 0 :: work.getD 125 0 :: work.getD 126 0 ::
            work.getD 127 0 :: work.getD 128 0 :: (yReg ++ rReg ++ work.take 123)).Nodup := by
          apply List.nodup_iff_count.mpr; intro w; have := hcnt w
          rw [hsp] at this; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
        have hgood_t : WR2ATwoChunk.GoodPMDoubleAdd2 (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t) (s1.basis gW) (α1 * κ).val (β1 * κ).val ∨
            (s1.basis gW = true ∧ (α1 * κ).val = (β1 * κ).val ∧ 1 ≤ ck - 1 ∧ 1 ≤ pmMulTickFK fk t) := by
          by_cases hzu : z.u = 0
          · right
            have hzv : z.v = 1 := (skywalkNat_term_mono_local hx_odd hx_lt hzu (le_refl t)).2
            have hz1 : z1 = z := by dsimp only [z1]; unfold ECDSAAdd.SkywalkNat.step; rw [if_pos hzu]
            have hab : α1 = 1 ∧ β1 = 1 := by dsimp only [α1, β1]; rw [hz1, hzu, hzv]; simp
            exact ⟨by rw [hs1_gW, hbits_g, hcls1, hzu]; decide, by rw [hab.1, hab.2], by omega, hrg.2.2.1⟩
          · left; rw [hs1_gW, hbits_g, hcls1]
            have hg2 := hgood.2 t ht2 ht_lt hzu; simp only [hle235, ↓reduceIte] at hg2; exact hg2
        have h := WR2ATwoChunk.pmDoubleAdd2_correct (ck - 1) (pmMulTickFK fk t) (pmMulTickFW fw t) (by omega) htb.2.1 htb.2.2.1 htb.2.2.2
          gW yReg rReg (work.take 123) (work.getD 123 0) (work.getD 124 0) (work.getD 125 0) (work.getD 126 0) (work.getD 127 0) (work.getD 128 0)
          hy hr (by simp [hw]) hnd_pm s1 m2
          (by rw [hs1_y]; exact ZMod.val_lt _) (by rw [hs1_r]; exact ZMod.val_lt _)
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 123 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 123 (by omega)))).2).trans (hwork0 _ (hmem_getD 123 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 124 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 124 (by omega)))).2).trans (hwork0 _ (hmem_getD 124 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 125 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 125 (by omega)))).2).trans (hwork0 _ (hmem_getD 125 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 126 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 126 (by omega)))).2).trans (hwork0 _ (hmem_getD 126 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 127 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 127 (by omega)))).2).trans (hwork0 _ (hmem_getD 127 (by omega))))
          ((hsw.2.1 _ (hnot_ry _ (Or.inr (hmem_getD 128 (by omega)))).1 (hnot_ry _ (Or.inr (hmem_getD 128 (by omega)))).2).trans (hwork0 _ (hmem_getD 128 (by omega))))
          (fun w hwt => (hsw.2.1 w (hnot_ry w (Or.inr (List.mem_of_mem_take hwt))).1 (hnot_ry w (Or.inr (List.mem_of_mem_take hwt))).2).trans (hwork0 w (List.mem_of_mem_take hwt)))
          (by rw [hs1_r, hs1_y]; exact hgood_t)
        rwa [hs2] at h
    have hunc := skywalkPayloadUncell_cell (s.basis gW) (s.basis sW) (skywalkPayloadFor z.u z.v κ)
    rw [hstep_pay] at hunc
    have hlt_r : (2 * (α1 * κ).val + if s.basis gW = true then ECDSAAdd.p - (β1 * κ).val else (β1 * κ).val) % ECDSAAdd.p < ECDSAAdd.p :=
      Nat.mod_lt _ p_pos
    have hy_eq : ECDSAAdd.regValue yReg s2.basis = (β1 * κ).val :=
      (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hpm.2.1 q (fun hm => by
        have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt q
        simp only [List.count_cons, List.count_append] at h3; omega))).trans hs1_y
    have hcast_r : (((2 * (α1 * κ).val + if s.basis gW = true then ECDSAAdd.p - (β1 * κ).val else (β1 * κ).val) % ECDSAAdd.p : Nat) : ECDSAAdd.Fp) =
        (skywalkPayloadFor z.u z.v κ).1 := by
      have h1 : (((2 * (α1 * κ).val + if s.basis gW = true then ECDSAAdd.p - (β1 * κ).val else (β1 * κ).val) % ECDSAAdd.p : Nat) : ECDSAAdd.Fp) =
          2 * (α1 * κ) + (if s.basis gW then -(β1 * κ) else β1 * κ) := by
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
        cases s.basis gW
        · simp [ZMod.natCast_zmod_val]
        · rw [if_pos rfl, if_pos rfl, Nat.cast_sub (le_of_lt (ZMod.val_lt _)), ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
      rw [h1, ← hunsw.1, ← hunsw.2]
      have h2 := congrArg Prod.fst hunc
      unfold skywalkPayloadUncell at h2
      cases hsB : s.basis sW <;> simpa [hsB] using h2
    have hcast_y : β1 * κ = (skywalkPayloadFor z.u z.v κ).2 := by
      rw [← hunsw.2]
      have h2 := congrArg Prod.snd hunc
      unfold skywalkPayloadUncell at h2
      cases hsB : s.basis sW <;> simpa [hsB] using h2
    refine ⟨hpm.1.trans hsw.1, fun q hqr hqy => (hpm.2.1 q hqr).trans (hsw.2.1 q hqr hqy), ?_, ?_⟩
    · rw [hpm.2.2, hs1_gW, hs1_r, hs1_y]
      have hv := congrArg ZMod.val hcast_r
      rwa [ZMod.val_natCast_of_lt hlt_r] at hv
    · rw [hy_eq, hcast_y]

end WR2ATwoStage

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

theorem goodPMDivWalkV2_bad_card_full {ck fk fw : Nat} (hck_lo : 23 ≤ ck) (hck : ck ≤ 84)
    (hfk_lo : 22 ≤ fk) (hfk : fk ≤ 255) (hfw : 36 ≤ fw) (hfw_hi : fw ≤ 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMDivWalkV2 ck fk fw x κ)).card ≤
      pmDivWalkBadBound ck fk fw x + 2 ^ (255 - (ck - 1)) :=
  goodPMDivWalkV2_bad_card hck_lo hck hfk_lo hfk hfw hfw_hi x hx_odd hx_lt
    (fun sign α β hα hγ => WR2ATwoChunk.pmAddHalve2_bad_card (by omega) (by omega) (by omega) (by omega) (by omega) sign α β hα hγ)

theorem goodPMMulWalkV2_bad_card_full {ck fk fw : Nat} (hck_lo : 23 ≤ ck) (hck : ck ≤ 84)
    (hfk_lo : 1 ≤ fk) (hfk : fk ≤ 255) (hfw : 36 ≤ fw) (hfw_hi : fw ≤ 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ GoodPMMulWalkV2 ck fk fw x κ)).card ≤
      pmMulWalkBadBound ck fk fw x :=
  goodPMMulWalkV2_bad_card hck_lo hck hfk_lo hfk hfw hfw_hi x hx_odd hx_lt
    (fun sign α β hα hγ => WR2ATwoChunk.pmDoubleAdd2_bad_card (by omega) (by omega) hfk (by omega) hfw_hi sign α β hα hγ)

end WR2ATwoStage

end
end ShorECDLP.Entrant.PMFusedWalk
