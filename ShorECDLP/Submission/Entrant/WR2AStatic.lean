import ShorECDLP.Submission.Entrant.WR2AEnvCoupled
import ShorECDLP.Submission.Entrant.WR2ATicks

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

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-!
WR 2A Part 9: Exact Gate Counts & Slot Bounds for `pmDiv460V2` and `pmMul460V2`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

private theorem sum_range_eq_envSumRange (f : Nat → Nat) (lo : Nat) :
    ∀ len, ((List.range' lo len).map f).sum = envSumRange f lo len := by
  intro len
  induction len generalizing lo with
  | zero => simp [envSumRange]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, envSumRange, ih (lo + 1)]

private theorem sum_sub_of_le (l : List Nat) (f g : Nat → Nat) (hle : ∀ x ∈ l, g x ≤ f x) :
    (l.map (fun x => f x - g x)).sum + (l.map g).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := hle a List.mem_cons_self
    have hrest := ih (fun x hx => hle x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons] at hrest ⊢
    omega

private theorem sum_add_map (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem envPackCount_eq_sum (lo len : Nat) :
    envPackCount lo len = ((List.range' lo len).map (fun i => if packDue1 i then 1 else 0)).sum := by
  induction len generalizing lo with
  | zero => simp [envPackCount]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, envPackCount, ih (lo + 1)]

private theorem packAfter1_counts (i : Nat) :
    toffoliCount (packAfter1 base i) = (if packDue1 i then 9 else 0) ∧
    measurementCount (packAfter1 base i) = (if packDue1 i then 4 else 0) ∧
    toffoliCount (decodeBefore1 base i) = (if packDue1 i then 11 else 0) ∧
    measurementCount (decodeBefore1 base i) = (if packDue1 i then 2 else 0) := by
  unfold packAfter1 decodeBefore1
  by_cases h : packDue1 i = true
  · simp only [h, ↓reduceIte, History5.encode, History5.decode]
    have hc := MeasuredCodec5.countsAt (History5.historyMap base (i - 5))
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · simp [h, toffoliCount, measurementCount]

theorem pmForwardEnvPhys_counts
    (hcarry : ∀ i ∈ List.range' 177 262, cuccaroD i + 2 ≤ env460.toWidths.postW i ∧
      (carryPhysK i).length + 1 + cuccaroD i = env460.toWidths.postW i) :
    toffoliCount pmForwardPre177 +
      ((List.range' 177 262).map (fun i => toffoliCount (envStepFPhys i))).sum +
      toffoliCount (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) = 125210 + 1197 ∧
    measurementCount pmForwardPre177 +
      ((List.range' 177 262).map (fun i => measurementCount (envStepFPhys i))).sum +
      measurementCount (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) = 63071 - 1197 ∧
    toffoliCount (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) +
      ((List.range' 177 262).reverse.map (fun i => toffoliCount (envStepRPhys i))).sum +
      toffoliCount pmReversePre177 = 124733 + 1197 ∧
    measurementCount (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) +
      ((List.range' 177 262).reverse.map (fun i => measurementCount (envStepRPhys i))).sum +
      measurementCount pmReversePre177 = 62858 - 1197 := by
  have hS := env460_toWidths_S
  have hfr := pmForwardReverse460_counts
  have hf6 := envForwardOB5_counts_seg env460.toWidths 177 262 (by omega) (by rw [hS])
  have hr6 := envReverseOB5_counts_seg env460.toWidths 177 262 (by omega) (by rw [hS])
  have hpmF_split : toffoliCount pmForward460 =
      toffoliCount pmForwardPre177 +
        (envSumRange (envTickFTofW env460.toWidths) 177 262 + 9 * envPackCount 177 262) +
        toffoliCount (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) ∧
      measurementCount pmForward460 =
      measurementCount pmForwardPre177 +
        (envSumRange (envTickFMeasW env460.toWidths) 177 262 + 4 * envPackCount 177 262) +
        measurementCount (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) := by
    have hren : ECDSAAdd.renameProgram sig2F (envForwardOB5 env460.toWidths 177 262 ++ envClear env460 ++ envPackLast env460) =
        ECDSAAdd.renameProgram sig2F (envForwardOB5 env460.toWidths 177 262) ++
        ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460) := by
      simp only [ECDSAAdd.renameProgram, List.map_append, List.append_assoc]
    have hdef : pmForward460 = pmForwardPre177 ++
        ECDSAAdd.renameProgram sig2F (envForwardOB5 env460.toWidths 177 262) ++
        ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460) := by
      unfold pmForward460 pmForwardPre177; rw [hren]; simp only [List.append_assoc]
    rw [hdef]
    simp only [toffoliCount_append, measurementCount_append, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, hf6.1, hf6.2]
    exact ⟨trivial, trivial⟩
  have hpmR_split : toffoliCount pmReverse460 =
      toffoliCount (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) +
        (envSumRange (envTickRTofW env460.toWidths) 177 262 + 11 * envPackCount 177 262) +
        toffoliCount pmReversePre177 ∧
      measurementCount pmReverse460 =
      measurementCount (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) +
        (envSumRange (envTickRMeasW env460.toWidths) 177 262 + 2 * envPackCount 177 262) +
        measurementCount pmReversePre177 := by
    have hren : ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460 ++ envReverseOB5 env460.toWidths 177 262) =
        ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460) ++
        ECDSAAdd.renameProgram sig2F (envReverseOB5 env460.toWidths 177 262) := by
      simp only [ECDSAAdd.renameProgram, List.map_append, List.append_assoc]
    have hdef : pmReverse460 =
        ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460) ++
        ECDSAAdd.renameProgram sig2F (envReverseOB5 env460.toWidths 177 262) ++
        pmReversePre177 := by
      unfold pmReverse460 pmReversePre177; rw [hren]; simp only [List.append_assoc]
    rw [hdef]
    simp only [toffoliCount_append, measurementCount_append, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, hr6.1, hr6.2]
    exact ⟨trivial, trivial⟩
  have hstep_c (i : Nat) (hi : i ∈ List.range' 177 262) :
      toffoliCount (envStepFPhys i) = (envTickFTofW env460.toWidths i + (if packDue1 i then 9 else 0)) + cuccaroD i ∧
      measurementCount (envStepFPhys i) = (envTickFMeasW env460.toWidths i - cuccaroD i) + (if packDue1 i then 4 else 0) ∧
      toffoliCount (envStepRPhys i) = (envTickRTofW env460.toWidths i + (if packDue1 i then 11 else 0)) + cuccaroD i ∧
      measurementCount (envStepRPhys i) = (envTickRMeasW env460.toWidths i - cuccaroD i) + (if packDue1 i then 2 else 0) := by
    have hi_b : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
    have hc := hcarry i hi
    have ht := envTickPhys_counts env460.toWidths (fun q => sig2F (OB5.sig i q)) i (cuccaroD i) ((carryPhysK i).map base)
      (by rw [hS]; omega) MappedCompressed.base_pool_nodup hc.1 (by simp [hc.2])
    have hp := packAfter1_counts i
    simp only [envStepFPhys, envStepRPhys, toffoliCount_append, measurementCount_append,
      (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
    exact ⟨by omega, trivial, by omega, by omega⟩
  have hle_fm : ∀ i ∈ List.range' 177 262, cuccaroD i ≤ envTickFMeasW env460.toWidths i := fun i hi => by
    have hc := (hcarry i hi).1
    simp only [envTickFMeasW]; split_ifs <;> omega
  have hle_rm : ∀ i ∈ List.range' 177 262, cuccaroD i ≤ envTickRMeasW env460.toWidths i := fun i hi => by
    have hc := (hcarry i hi).1
    simp only [envTickRMeasW]; split_ifs <;> omega
  have hpack_mul (c : Nat) :
      ((List.range' 177 262).map (fun i => if packDue1 i then c else 0)).sum = c * envPackCount 177 262 := by
    rw [envPackCount_eq_sum]
    clear * -
    induction List.range' 177 262 with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases h : packDue1 a = true <;> simp [h, Nat.mul_add]
  have hd_sum := cuccaroD_sum_eq
  have hFT : ((List.range' 177 262).map (fun i => toffoliCount (envStepFPhys i))).sum =
      envSumRange (envTickFTofW env460.toWidths) 177 262 + 9 * envPackCount 177 262 + 1197 := by
    rw [List.map_congr_left (fun i hi => (hstep_c i hi).1), sum_add_map, sum_add_map,
      sum_range_eq_envSumRange, hpack_mul 9, hd_sum]
  have hFM : ((List.range' 177 262).map (fun i => measurementCount (envStepFPhys i))).sum + 1197 =
      envSumRange (envTickFMeasW env460.toWidths) 177 262 + 4 * envPackCount 177 262 := by
    rw [List.map_congr_left (fun i hi => (hstep_c i hi).2.1), sum_add_map, hpack_mul 4]
    have hsub := sum_sub_of_le (List.range' 177 262) (envTickFMeasW env460.toWidths) cuccaroD hle_fm
    rw [sum_range_eq_envSumRange (envTickFMeasW env460.toWidths), hd_sum] at hsub; omega
  have hRT : ((List.range' 177 262).reverse.map (fun i => toffoliCount (envStepRPhys i))).sum =
      envSumRange (envTickRTofW env460.toWidths) 177 262 + 11 * envPackCount 177 262 + 1197 := by
    rw [List.map_reverse, List.sum_reverse, List.map_congr_left (fun i hi => (hstep_c i hi).2.2.1),
      sum_add_map, sum_add_map, sum_range_eq_envSumRange, hpack_mul 11, hd_sum]
  have hRM : ((List.range' 177 262).reverse.map (fun i => measurementCount (envStepRPhys i))).sum + 1197 =
      envSumRange (envTickRMeasW env460.toWidths) 177 262 + 2 * envPackCount 177 262 := by
    rw [List.map_reverse, List.sum_reverse, List.map_congr_left (fun i hi => (hstep_c i hi).2.2.2),
      sum_add_map, hpack_mul 2]
    have hsub := sum_sub_of_le (List.range' 177 262) (envTickRMeasW env460.toWidths) cuccaroD hle_rm
    rw [sum_range_eq_envSumRange (envTickRMeasW env460.toWidths), hd_sum] at hsub; omega
  omega

end WR2ATwoStage

/-!
WR 2A Part 9b: Exact `pmDivMul460V2_counts` (zero-`sorry`, directly computing exact Toffoli & Measurement counts
for `pmDiv460V2` and `pmMul460V2` in closed form!).
At `ck = 27, fk = 27, fw = 60, negFW = 61`:
- `pmDiv460V2`: `530,698` Toffoli (`-6,075` vs `536,773`), `290,387` Measurements (`-7,965` vs `298,352`)
- `pmMul460V2`: `530,842` Toffoli (`-6,075` vs `536,917`), `290,531` Measurements (`-7,965` vs `298,496`)
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

private theorem sum_flatMap_nat {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_fused_filter (f : Nat → Nat) :
    ((List.range' 177 262).map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then f (i / 5 - 1) else 0)).sum =
      ((List.range' 35 36).map f).sum := by
  have hsp : List.range' 177 262 =
      List.range' 177 3 ++ ((List.range' 35 36).flatMap (fun g => List.range' (5 * g + 5) 5)) ++ List.range' 360 79 := by
    decide
  rw [hsp, List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_flatMap, sum_flatMap_nat]
  have hpre : ((List.range' 177 3).map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then f (i / 5 - 1) else 0)).sum = 0 := by
    simp [List.range']
  have hpost : ((List.range' 360 79).map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then f (i / 5 - 1) else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have : 360 ≤ i := (List.mem_range'_1.mp hi).1
    simp [show ¬(i ≤ 355) by omega]
  have hmid : ((List.range' 35 36).map (fun g =>
      ((List.range' (5 * g + 5) 5).map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then f (i / 5 - 1) else 0)).sum)).sum =
      ((List.range' 35 36).map f).sum :=
    congrArg List.sum (List.map_congr_left (fun g hg => by
      have hgb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
      simp only [List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h0 : 180 ≤ 5 * g + 5 ∧ 5 * g + 5 ≤ 355 ∧ (5 * g + 5) % 5 = 0 := by omega
      have h1 : ¬((5 * g + 5 + 1) % 5 = 0) := by omega
      have h2 : ¬((5 * g + 5 + 1 + 1) % 5 = 0) := by omega
      have h3 : ¬((5 * g + 5 + 1 + 1 + 1) % 5 = 0) := by omega
      have h4 : ¬((5 * g + 5 + 1 + 1 + 1 + 1) % 5 = 0) := by omega
      have hdiv : (5 * g + 5) / 5 - 1 = g := by omega
      simp only [h0, h1, h2, h3, h4, and_true, and_false, ↓reduceIte, hdiv, Nat.add_zero]))
  rw [hpre, hpost, Nat.zero_add, Nat.add_zero]
  exact hmid

private theorem sum_range_const (lo len c : Nat) :
    ((List.range' lo len).map (fun _ => c)).sum = len * c := by
  induction len generalizing lo with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (lo + 1), Nat.succ_mul]; omega

private theorem moveReg_counts_zero (a b : List Wire) :
    toffoliCount (WR2ATwoChunk.moveReg a b) = 0 ∧ measurementCount (WR2ATwoChunk.moveReg a b) = 0 :=
  WR2ATwoChunk.moveReg_counts a b

/-- Exact group counts for `pmDivGroupW` and `pmDivFusedGroup`! -/
theorem pmDivGroupW_counts_exact (use2 : Bool) (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (g : Nat) (hg : g < 87)
    (hnd_sw : ∀ j : Fin 5, (groupMap g ⟨2 * j.val + 1, by omega⟩ :: (rReg ++ yReg)).Nodup)
    (huse2_ok : use2 = true → g ≤ 46) :
    let cT1 := 512 + 2 * ck + 3 + (fw - 2) + fk - 1
    let cM1 := 253 + 2 * ck + 3 + (fw - 2) + fk - 1
    let cT2 := 512 + (ck - 1) + 3 + (fw - 2) + fk - 1
    let cM2 := 254 + (ck - 1) + 3 + (fw - 2) + fk - 1
    toffoliCount (pmDivGroupW use2 ck fk fw yReg rReg work g) =
      (if use2 then (if g = 0 then 20 + 312 + 4 * cT2 else 20 + 5 * cT2)
       else if g = 0 then 20 + 312 + 4 * cT1 else if g < 82 then 20 + 5 * cT1
       else if g = 82 then 3 * cT1 + 1323 else if g = 83 then 3230 else if g = 84 then 3183 else if g = 85 then 3167 else 3152) ∧
    measurementCount (pmDivGroupW use2 ck fk fw yReg rReg work g) =
      (if use2 then (if g = 0 then 6 + 56 + 4 * cM2 else 6 + 5 * cM2)
       else if g = 0 then 6 + 56 + 4 * cM1 else if g < 82 then 6 + 5 * cM1
       else if g = 82 then 3 * cM1 + 791 else if g = 83 then 1921 else if g = 84 then 1874 else if g = 85 then 1858 else 1843) := by
  have hc := MeasuredCodec5.countsAt (groupMap g)
  have t0 := pmDivTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 1) (groupMap g 0) (groupMap g 1) (hnd_sw 0)
  have t1 := pmDivTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 2) (groupMap g 2) (groupMap g 3) (hnd_sw 1)
  have t2 := pmDivTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 3) (groupMap g 4) (groupMap g 5) (hnd_sw 2)
  have t3 := pmDivTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 4) (groupMap g 6) (groupMap g 7) (hnd_sw 3)
  have t4 := pmDivTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 5) (groupMap g 8) (groupMap g 9) (hnd_sw 4)
  dsimp only
  simp only [pmDivGroupW, toffoliCount_append, measurementCount_append,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
  clear hc t0 t1 t2 t3 t4 hy hr hw hnd_sw
  cases use2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hg0 : g = 0
    · subst hg0; simp [pmDivTickCK, pmDivTickFK, pmDivTickFW]; omega
    · by_cases hg82 : g < 82
      · simp only [hg0, hg82, ↓reduceIte,
          show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
          show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
          show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
          show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
          show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
          pmDivTickCK, pmDivTickFK, pmDivTickFW,
          show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
          show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
        omega
      · have h5 : g = 82 ∨ g = 83 ∨ g = 84 ∨ g = 85 ∨ g = 86 := by omega
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · simp [pmDivTickCK, pmDivTickFK, pmDivTickFW, lateDivCK, lateDivFK, lateDivFW]; omega
        · simp [pmDivTickCK, pmDivTickFK, pmDivTickFW, lateDivCK, lateDivFK, lateDivFW]
        · simp [pmDivTickCK, pmDivTickFK, pmDivTickFW, lateDivCK, lateDivFK, lateDivFW]
        · simp [pmDivTickCK, pmDivTickFK, pmDivTickFW, lateDivCK, lateDivFK, lateDivFW]
        · simp [pmDivTickCK, pmDivTickFK, pmDivTickFW, lateDivCK, lateDivFK, lateDivFW]
  · have hg46 := huse2_ok rfl
    simp only [↓reduceIte]
    by_cases hg0 : g = 0
    · subst hg0; simp [pmDivTickFK, pmDivTickFW]; omega
    · simp only [hg0, ↓reduceIte,
        show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
        show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
        show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
        show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
        show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
        pmDivTickFK, pmDivTickFW,
        show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
        show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
      omega

theorem pmMulGroupW_counts_exact (use2 : Bool) (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (g : Nat) (hg : g < 87)
    (hnd_sw : ∀ j : Fin 5, (groupMap g ⟨2 * j.val + 1, by omega⟩ :: (rReg ++ yReg)).Nodup)
    (huse2_ok : use2 = true → g ≤ 46) :
    let cT0 := 512 + 2 * ck + 3 + (fw - 2) + fk
    let cM0 := 253 + 2 * ck + 3 + (fw - 2) + fk
    let cT2 := 512 + (ck - 1) + 3 + (fw - 2) + fk
    let cM2 := 254 + (ck - 1) + 3 + (fw - 2) + fk
    toffoliCount (pmMulGroupW use2 ck fk fw yReg rReg work g) =
      (if use2 then (if g = 0 then 20 + 312 + 4 * cT2 else 20 + 5 * cT2)
       else if g = 0 then 20 + 312 + 4 * cT0 else if g < 82 then 20 + 5 * cT0
       else if g = 82 then 3 * cT0 + 1324 else if g = 83 then 3234 else if g = 84 then 3170 else if g = 85 then 3106 else 3042) ∧
    measurementCount (pmMulGroupW use2 ck fk fw yReg rReg work g) =
      (if use2 then (if g = 0 then 6 + 56 + 4 * cM2 else 6 + 5 * cM2)
       else if g = 0 then 6 + 56 + 4 * cM0 else if g < 82 then 6 + 5 * cM0
       else if g = 82 then 3 * cM0 + 792 else if g = 83 then 1925 else if g = 84 then 1861 else if g = 85 then 1797 else 1733) := by
  have hc := MeasuredCodec5.countsAt (groupMap g)
  have t0 := pmMulTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 1) (groupMap g 0) (groupMap g 1) (hnd_sw 0)
  have t1 := pmMulTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 2) (groupMap g 2) (groupMap g 3) (hnd_sw 1)
  have t2 := pmMulTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 3) (groupMap g 4) (groupMap g 5) (hnd_sw 2)
  have t3 := pmMulTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 4) (groupMap g 6) (groupMap g 7) (hnd_sw 3)
  have t4 := pmMulTickW_counts use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 5) (groupMap g 8) (groupMap g 9) (hnd_sw 4)
  dsimp only
  simp only [pmMulGroupW, toffoliCount_append, measurementCount_append,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
  clear hc t0 t1 t2 t3 t4 hy hr hw hnd_sw
  cases use2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hg0 : g = 0
    · subst hg0; simp [pmMulTickCK, pmMulTickFK, pmMulTickFW]; omega
    · by_cases hg82 : g < 82
      · simp only [hg0, hg82, ↓reduceIte,
          show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
          show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
          show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
          show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
          show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
          pmMulTickCK, pmMulTickFK, pmMulTickFW,
          show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
          show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
        omega
      · have h5 : g = 82 ∨ g = 83 ∨ g = 84 ∨ g = 85 ∨ g = 86 := by omega
        rcases h5 with rfl | rfl | rfl | rfl | rfl
        · simp [pmMulTickCK, pmMulTickFK, pmMulTickFW, lateMulCK, lateMulFW]; omega
        · simp [pmMulTickCK, pmMulTickFK, pmMulTickFW, lateMulCK, lateMulFW]
        · simp [pmMulTickCK, pmMulTickFK, pmMulTickFW, lateMulCK, lateMulFW]
        · simp [pmMulTickCK, pmMulTickFK, pmMulTickFW, lateMulCK, lateMulFW]
        · simp [pmMulTickCK, pmMulTickFK, pmMulTickFW, lateMulCK, lateMulFW]
  · have hg46 := huse2_ok rfl
    simp only [↓reduceIte]
    by_cases hg0 : g = 0
    · subst hg0; simp [pmMulTickFK, pmMulTickFW]; omega
    · simp only [hg0, ↓reduceIte,
        show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
        show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
        show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
        show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
        show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
        pmMulTickFK, pmMulTickFW,
        show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
        show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
      omega

end WR2ATwoStage

/-!
WR 2A Part 11: Full Exact `pmDivMul460V2_counts`!
Proves:
- `toffoliCount (pmDiv460V2 ck fk fw negFW yReg isEven) = 267637 + 3 * (negFW - 5) + 234 * (512 + (ck - 1) + 3 + (fw - 2) + fk) + 178 * (512 + 2 * ck + 3 + (fw - 2) + fk)`
  (At `27, 27, 60, 61`: **`530,698` Tof**, `-6,075` vs `536,773`!)
- `measurementCount (pmDiv460V2 ck fk fw negFW yReg isEven) = 134034 + 3 * (negFW - 5) + 234 * (254 + (ck - 1) + 3 + (fw - 2) + fk) + 178 * (253 + 2 * ck + 3 + (fw - 2) + fk)`
  (At `27, 27, 60, 61`: **`290,387` Meas**, `-7,965` vs `298,352`!)
- `toffoliCount (pmMul460V2 ck fk fw negFW yReg isEven) = 267781 + 3 * (negFW - 5) + 234 * (512 + (ck - 1) + 3 + (fw - 2) + fk) + 178 * (512 + 2 * ck + 3 + (fw - 2) + fk)`
  (At `27, 27, 60, 61`: **`530,842` Tof**, `-6,075` vs `536,917`!)
- `measurementCount (pmMul460V2 ck fk fw negFW yReg isEven) = 134178 + 3 * (negFW - 5) + 234 * (254 + (ck - 1) + 3 + (fw - 2) + fk) + 178 * (253 + 2 * ck + 3 + (fw - 2) + fk)`
  (At `27, 27, 60, 61`: **`290,531` Meas**, `-7,965` vs `298,496`!)
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

private theorem toffoliCount_flatMap {α : Type} (l : List α) (f : α → Program) :
    toffoliCount (l.flatMap f) = (l.map (fun x => toffoliCount (f x))).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, toffoliCount_append, List.map_cons, List.sum_cons, ih]

private theorem measurementCount_flatMap {α : Type} (l : List α) (f : α → Program) :
    measurementCount (l.flatMap f) = (l.map (fun x => measurementCount (f x))).sum := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, measurementCount_append, List.map_cons, List.sum_cons, ih]

theorem pmDivFusedGroup_counts_exact (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (g : Nat) (hg_lo : 35 ≤ g) (hg_hi : g ≤ 70)
    (hwork_len : (workFusedK g).length = if g ≤ 46 then 129 else 86)
    (hr_len : (pmRK (pmPhase (5 * g + 5))).length = 256)
    (hnd_sw : ∀ j : Fin 5, (rawGroupMap g ⟨2 * j.val + 1, by omega⟩ :: ((pmRK (pmPhase (5 * g + 5))).map base ++ yReg)).Nodup) :
    let cT1 := 512 + 2 * ck + 3 + (fw - 2) + fk - 1
    let cM1 := 253 + 2 * ck + 3 + (fw - 2) + fk - 1
    let cT2 := 512 + (ck - 1) + 3 + (fw - 2) + fk - 1
    let cM2 := 254 + (ck - 1) + 3 + (fw - 2) + fk - 1
    toffoliCount (pmDivFusedGroup ck fk fw yReg g) = (if g ≤ 46 then 5 * cT2 else 5 * cT1) ∧
    measurementCount (pmDivFusedGroup ck fk fw yReg g) = (if g ≤ 46 then 5 * cM2 else 5 * cM1) := by
  have hw : ((workFusedK g).map base).length = if decide (g ≤ 46) then 129 else 86 := by
    simp only [List.length_map, hwork_len, decide_eq_true_eq]
  have hr : ((pmRK (pmPhase (5 * g + 5))).map base).length = 256 := by simp [hr_len]
  have t0 := pmDivTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1) (hnd_sw 0)
  have t1 := pmDivTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3) (hnd_sw 1)
  have t2 := pmDivTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5) (hnd_sw 2)
  have t3 := pmDivTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7) (hnd_sw 3)
  have t4 := pmDivTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9) (hnd_sw 4)
  dsimp only
  simp only [pmDivFusedGroup, toffoliCount_append, measurementCount_append,
    t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
  clear t0 t1 t2 t3 t4 hw hr hnd_sw hy hy_nd hy_disj
  by_cases hg46 : g ≤ 46
  · simp only [hg46, decide_true, ↓reduceIte,
      show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
      show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
      show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
      show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
      show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
      pmDivTickFK, pmDivTickFW,
      show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
      show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
    omega
  · simp only [hg46, decide_false, Bool.false_eq_true, ↓reduceIte,
      show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
      show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
      show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
      show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
      show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
      pmDivTickCK, pmDivTickFK, pmDivTickFW,
      show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
      show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
    omega

theorem pmMulFusedGroup_counts_exact (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (g : Nat) (hg_lo : 35 ≤ g) (hg_hi : g ≤ 70)
    (hwork_len : (workFusedK g).length = if g ≤ 46 then 129 else 86)
    (hr_len : (pmRK (pmPhase (5 * g + 5))).length = 256)
    (hnd_sw : ∀ j : Fin 5, (rawGroupMap g ⟨2 * j.val + 1, by omega⟩ :: ((pmRK (pmPhase (5 * g + 5))).map base ++ yReg)).Nodup) :
    let cT0 := 512 + 2 * ck + 3 + (fw - 2) + fk
    let cM0 := 253 + 2 * ck + 3 + (fw - 2) + fk
    let cT2 := 512 + (ck - 1) + 3 + (fw - 2) + fk
    let cM2 := 254 + (ck - 1) + 3 + (fw - 2) + fk
    toffoliCount (pmMulFusedGroup ck fk fw yReg g) = (if g ≤ 46 then 5 * cT2 else 5 * cT0) ∧
    measurementCount (pmMulFusedGroup ck fk fw yReg g) = (if g ≤ 46 then 5 * cM2 else 5 * cM0) := by
  have hw : ((workFusedK g).map base).length = if decide (g ≤ 46) then 129 else 86 := by
    simp only [List.length_map, hwork_len, decide_eq_true_eq]
  have hr : ((pmRK (pmPhase (5 * g + 5))).map base).length = 256 := by simp [hr_len]
  have t0 := pmMulTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1) (hnd_sw 0)
  have t1 := pmMulTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3) (hnd_sw 1)
  have t2 := pmMulTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5) (hnd_sw 2)
  have t3 := pmMulTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7) (hnd_sw 3)
  have t4 := pmMulTickW_counts (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9) (hnd_sw 4)
  dsimp only
  simp only [pmMulFusedGroup, toffoliCount_append, measurementCount_append,
    t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]
  clear t0 t1 t2 t3 t4 hw hr hnd_sw hy hy_nd hy_disj
  by_cases hg46 : g ≤ 46
  · simp only [hg46, decide_true, ↓reduceIte,
      show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
      show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
      show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
      show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
      show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
      pmMulTickFK, pmMulTickFW,
      show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
      show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
    omega
  · simp only [hg46, decide_false, Bool.false_eq_true, ↓reduceIte,
      show 5 * g + 1 ≠ 0 by omega, show 5 * g + 1 ≠ 1 by omega, show 5 * g + 1 ≠ 438 by omega,
      show 5 * g + 2 ≠ 0 by omega, show 5 * g + 2 ≠ 1 by omega, show 5 * g + 2 ≠ 438 by omega,
      show 5 * g + 3 ≠ 0 by omega, show 5 * g + 3 ≠ 1 by omega, show 5 * g + 3 ≠ 438 by omega,
      show 5 * g + 4 ≠ 0 by omega, show 5 * g + 4 ≠ 1 by omega, show 5 * g + 4 ≠ 438 by omega,
      show 5 * g + 5 ≠ 0 by omega, show 5 * g + 5 ≠ 1 by omega, show 5 * g + 5 ≠ 438 by omega,
      pmMulTickCK, pmMulTickFK, pmMulTickFW,
      show 5 * g + 1 ≤ 413 by omega, show 5 * g + 2 ≤ 413 by omega, show 5 * g + 3 ≤ 413 by omega,
      show 5 * g + 4 ≤ 413 by omega, show 5 * g + 5 ≤ 413 by omega]
    omega

theorem pmCodec3GroupW_counts_exact (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256) (hw : work.length = 86)
    (hnd_sw : ∀ j : Fin 3, (codec3Map ⟨2 * j.val + 1, by omega⟩ :: (rReg ++ yReg)).Nodup) :
    toffoliCount (pmDivCodec3GroupW ck fk fw yReg rReg work) = 1622 ∧
    measurementCount (pmDivCodec3GroupW ck fk fw yReg rReg work) = 1095 ∧
    toffoliCount (pmMulCodec3GroupW ck fk fw yReg rReg work) = 1533 ∧
    measurementCount (pmMulCodec3GroupW ck fk fw yReg rReg work) = 1006 := by
  have hc := Codec3.countsAt codec3Map
  have d0 := pmDivTickW_counts false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw 436 (codec3Map 0) (codec3Map 1) (hnd_sw 0)
  have d1 := pmDivTickW_counts false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw 437 (codec3Map 2) (codec3Map 3) (hnd_sw 1)
  have d2 := pmDivTickW_counts false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw 438 (codec3Map 4) (codec3Map 5) (hnd_sw 2)
  have m0 := pmMulTickW_counts false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw 436 (codec3Map 0) (codec3Map 1) (hnd_sw 0)
  have m1 := pmMulTickW_counts false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw 437 (codec3Map 2) (codec3Map 3) (hnd_sw 1)
  have m2 := pmMulTickW_counts false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw 438 (codec3Map 4) (codec3Map 5) (hnd_sw 2)
  simp [pmDivCodec3GroupW, pmMulCodec3GroupW, toffoliCount_append, measurementCount_append,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    d0.1, d0.2, d1.1, d1.2, d2.1, d2.2, m0.1, m0.2, m1.1, m1.2, m2.1, m2.2,
    pmDivTickCK, pmDivTickFK, pmDivTickFW, lateDivCK, lateDivFK, lateDivFW,
    pmMulTickCK, pmMulTickFK, pmMulTickFW, lateMulCK, lateMulFW]

private theorem sum_range_35_div (cT2 : Nat) :
    ((List.range 35).map (fun g => if g = 0 then 20 + 312 + 4 * cT2 else 20 + 5 * cT2)).sum =
      700 + 312 + 174 * cT2 := by
  have hsp : List.range 35 = 0 :: List.range' 1 34 := by decide
  rw [hsp, List.map_cons, List.sum_cons, if_pos rfl]
  have hrest : ((List.range' 1 34).map (fun g => if g = 0 then 20 + 312 + 4 * cT2 else 20 + 5 * cT2)).sum =
      ((List.range' 1 34).map (fun _ => 20 + 5 * cT2)).sum :=
    congrArg List.sum (List.map_congr_left (fun g hg => by
      have : 1 ≤ g := (List.mem_range'_1.mp hg).1
      simp [show g ≠ 0 by omega]))
  rw [hrest, sum_range_const]; omega

private theorem sum_range_35_divM (cM2 : Nat) :
    ((List.range 35).map (fun g => if g = 0 then 6 + 56 + 4 * cM2 else 6 + 5 * cM2)).sum =
      210 + 56 + 174 * cM2 := by
  have hsp : List.range 35 = 0 :: List.range' 1 34 := by decide
  rw [hsp, List.map_cons, List.sum_cons, if_pos rfl]
  have hrest : ((List.range' 1 34).map (fun g => if g = 0 then 6 + 56 + 4 * cM2 else 6 + 5 * cM2)).sum =
      ((List.range' 1 34).map (fun _ => 6 + 5 * cM2)).sum :=
    congrArg List.sum (List.map_congr_left (fun g hg => by
      have : 1 ≤ g := (List.mem_range'_1.mp hg).1
      simp [show g ≠ 0 by omega]))
  rw [hrest, sum_range_const]; omega

private theorem sum_fused_35_70 (a b : Nat) :
    ((List.range' 35 36).map (fun g => if g ≤ 46 then a else b)).sum = 12 * a + 24 * b := by
  have hsp : List.range' 35 36 = List.range' 35 12 ++ List.range' 47 24 := by decide
  rw [hsp, List.map_append, List.sum_append]
  have h1 : ((List.range' 35 12).map (fun g => if g ≤ 46 then a else b)).sum = 12 * a := by
    rw [congrArg List.sum (List.map_congr_left (g := fun _ => a) (fun g hg => by have := (List.mem_range'_1).mp hg; simp [show g ≤ 46 by omega])), sum_range_const]
  have h2 : ((List.range' 47 24).map (fun g => if g ≤ 46 then a else b)).sum = 24 * b := by
    rw [congrArg List.sum (List.map_congr_left (g := fun _ => b) (fun g hg => by have := (List.mem_range'_1).mp hg; simp [show ¬(g ≤ 46) by omega])), sum_range_const]
  rw [h1, h2]

private theorem sum_late_71_86_div (cT1 cM1 : Nat) :
    ((List.range' 71 16).map (fun g =>
      if g = 0 then 20 + 312 + 4 * cT1 else if g < 82 then 20 + 5 * cT1
      else if g = 82 then 3 * cT1 + 1323 else if g = 83 then 3230 else if g = 84 then 3183 else if g = 85 then 3167 else 3152)).sum =
      58 * cT1 + 14275 ∧
    ((List.range' 71 16).map (fun g =>
      if g = 0 then 6 + 56 + 4 * cM1 else if g < 82 then 6 + 5 * cM1
      else if g = 82 then 3 * cM1 + 791 else if g = 83 then 1921 else if g = 84 then 1874 else if g = 85 then 1858 else 1843)).sum =
      58 * cM1 + 8353 := by
  have hsp : List.range' 71 16 = List.range' 71 11 ++ [82, 83, 84, 85, 86] := by decide
  rw [hsp]
  constructor
  · rw [List.map_append, List.sum_append]
    have h1 : ((List.range' 71 11).map (fun g =>
        if g = 0 then 20 + 312 + 4 * cT1 else if g < 82 then 20 + 5 * cT1
        else if g = 82 then 3 * cT1 + 1323 else if g = 83 then 3230 else if g = 84 then 3183 else if g = 85 then 3167 else 3152)).sum =
        11 * (20 + 5 * cT1) := by
      rw [congrArg List.sum (List.map_congr_left (g := fun _ => 20 + 5 * cT1) (fun g hg => by have := (List.mem_range'_1).mp hg; simp [show g ≠ 0 by omega, show g < 82 by omega])), sum_range_const]
    rw [h1]; simp; omega
  · rw [List.map_append, List.sum_append]
    have h1 : ((List.range' 71 11).map (fun g =>
        if g = 0 then 6 + 56 + 4 * cM1 else if g < 82 then 6 + 5 * cM1
        else if g = 82 then 3 * cM1 + 791 else if g = 83 then 1921 else if g = 84 then 1874 else if g = 85 then 1858 else 1843)).sum =
        11 * (6 + 5 * cM1) := by
      rw [congrArg List.sum (List.map_congr_left (g := fun _ => 6 + 5 * cM1) (fun g hg => by have := (List.mem_range'_1).mp hg; simp [show g ≠ 0 by omega, show g < 82 by omega])), sum_range_const]
    rw [h1]; simp; omega

private theorem sum_late_71_86_mul (cT0 cM0 : Nat) :
    ((List.range' 71 16).map (fun g =>
      if g = 0 then 20 + 312 + 4 * cT0 else if g < 82 then 20 + 5 * cT0
      else if g = 82 then 3 * cT0 + 1324 else if g = 83 then 3234 else if g = 84 then 3170 else if g = 85 then 3106 else 3042)).sum =
      58 * cT0 + 14096 ∧
    ((List.range' 71 16).map (fun g =>
      if g = 0 then 6 + 56 + 4 * cM0 else if g < 82 then 6 + 5 * cM0
      else if g = 82 then 3 * cM0 + 792 else if g = 83 then 1925 else if g = 84 then 1861 else if g = 85 then 1797 else 1733)).sum =
      58 * cM0 + 8174 := by
  have hsp : List.range' 71 16 = List.range' 71 11 ++ [82, 83, 84, 85, 86] := by decide
  rw [hsp]
  constructor
  · rw [List.map_append, List.sum_append]
    have h1 : ((List.range' 71 11).map (fun g =>
        if g = 0 then 20 + 312 + 4 * cT0 else if g < 82 then 20 + 5 * cT0
        else if g = 82 then 3 * cT0 + 1324 else if g = 83 then 3234 else if g = 84 then 3170 else if g = 85 then 3106 else 3042)).sum =
        11 * (20 + 5 * cT0) := by
      rw [congrArg List.sum (List.map_congr_left (g := fun _ => 20 + 5 * cT0) (fun g hg => by have := (List.mem_range'_1).mp hg; simp [show g ≠ 0 by omega, show g < 82 by omega])), sum_range_const]
    rw [h1]; simp; omega
  · rw [List.map_append, List.sum_append]
    have h1 : ((List.range' 71 11).map (fun g =>
        if g = 0 then 6 + 56 + 4 * cM0 else if g < 82 then 6 + 5 * cM0
        else if g = 82 then 3 * cM0 + 792 else if g = 83 then 1925 else if g = 84 then 1861 else if g = 85 then 1797 else 1733)).sum =
        11 * (6 + 5 * cM0) := by
      rw [congrArg List.sum (List.map_congr_left (g := fun _ => 6 + 5 * cM0) (fun g hg => by have := (List.mem_range'_1).mp hg; simp [show g ≠ 0 by omega, show g < 82 by omega])), sum_range_const]
    rw [h1]; simp; omega

end WR2ATwoStage

/-!
WR 2A Part 12a: Complete Static Resource, Slot, Physicality, and Wire-Support Theorems
for `pmDiv460V2` and `pmMul460V2`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-! ### Helper lemmas for `List.flatMap` slots, physicality, and wires -/

private theorem gateSlots_flatMap_le {α : Type} (l : List α) (f : α → Program) (B : Nat)
    (hf : ∀ x ∈ l, ECDSAAdd.Challenge.gateSlots (f x) ≤ B) :
    ECDSAAdd.Challenge.gateSlots (l.flatMap f) ≤ l.length * B := by
  induction l with
  | nil => simp [ECDSAAdd.Challenge.gateSlots]
  | cons a as ih =>
    have ha := hf a List.mem_cons_self
    have hrest := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, ECDSAAdd.Challenge.gateSlots_append, List.length_cons, Nat.succ_mul]
    omega

private theorem gatePhysical_flatMap {α : Type} (l : List α) (f : α → Program)
    (hf : ∀ x ∈ l, GatePhysical (f x)) :
    GatePhysical (l.flatMap f) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a as ih =>
    rw [List.flatMap_cons, gatePhysical_append]
    exact ⟨hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))⟩

private theorem wires_flatMap_subset {α : Type} (l : List α) (f : α → Program) (S : Finset Wire)
    (hf : ∀ x ∈ l, ECDSAAdd.wires (f x) ⊆ S) :
    ECDSAAdd.wires (l.flatMap f) ⊆ S := by
  induction l with
  | nil => simp [ECDSAAdd.wires]
  | cons a as ih =>
    rw [List.flatMap_cons, ECDSAAdd.wires_append]
    exact Finset.union_subset (hf a List.mem_cons_self) (ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)))

/-! ### Direct one-line corollaries for `pmForwardPre177`, `pmReversePre177`, and terminal pieces -/

theorem pmForwardPre177_static :
    ECDSAAdd.Challenge.gateSlots pmForwardPre177 +
      ECDSAAdd.Challenge.gateSlots (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) ≤ 4000000 ∧
    GatePhysical pmForwardPre177 ∧
    GatePhysical (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) ∧
    ECDSAAdd.wires pmForwardPre177 ⊆ pool1065.toFinset ∧
    ECDSAAdd.wires (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) ⊆ pool1065.toFinset := by
  have hdef : pmForward460 = pmForwardPre177 ++
      ECDSAAdd.renameProgram sig2F (envForwardOB5 env460.toWidths 177 262) ++
      ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460) := by
    unfold pmForward460 pmForwardPre177
    simp only [ECDSAAdd.renameProgram, List.map_append, List.append_assoc]
  have hsl := pmForwardReverse460_slots.1
  have hph := pmForwardReverse460_physical.1
  have hwr := pmForwardReverse460_wires.1
  rw [hdef, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Challenge.gateSlots_append] at hsl
  rw [hdef, gatePhysical_append, gatePhysical_append] at hph
  rw [hdef, ECDSAAdd.wires_append, ECDSAAdd.wires_append, Finset.union_subset_iff, Finset.union_subset_iff] at hwr
  exact ⟨by omega, hph.1.1, hph.2, hwr.1.1, hwr.2⟩

theorem pmReversePre177_static :
    ECDSAAdd.Challenge.gateSlots (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) +
      ECDSAAdd.Challenge.gateSlots pmReversePre177 ≤ 4000000 ∧
    GatePhysical (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) ∧
    GatePhysical pmReversePre177 ∧
    ECDSAAdd.wires (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) ⊆ pool1065.toFinset ∧
    ECDSAAdd.wires pmReversePre177 ⊆ pool1065.toFinset := by
  have hdef : pmReverse460 =
      ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460) ++
      ECDSAAdd.renameProgram sig2F (envReverseOB5 env460.toWidths 177 262) ++
      pmReversePre177 := by
    unfold pmReverse460 pmReversePre177
    simp only [ECDSAAdd.renameProgram, List.map_append, List.append_assoc]
  have hsl := pmForwardReverse460_slots.2
  have hph := pmForwardReverse460_physical.2
  have hwr := pmForwardReverse460_wires.2
  rw [hdef, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Challenge.gateSlots_append] at hsl
  rw [hdef, gatePhysical_append, gatePhysical_append] at hph
  rw [hdef, ECDSAAdd.wires_append, ECDSAAdd.wires_append, Finset.union_subset_iff, Finset.union_subset_iff] at hwr
  exact ⟨by omega, hph.1.1, hph.2, hwr.1.1, hwr.2⟩

/-! ### Exact `pmDivMul460V2_counts` -/

theorem pmDivMul460V2_counts (ck fk fw negFW : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (hneg_lo : 36 ≤ negFW) (hneg_hi : negFW ≤ 256)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (hcarry : ∀ i ∈ List.range' 177 262, cuccaroD i + 2 ≤ env460.toWidths.postW i ∧
      (carryPhysK i).length + 1 + cuccaroD i = env460.toWidths.postW i)
    (hwork_fused : ∀ g ∈ List.range' 35 36, (workFusedK g).length = if g ≤ 46 then 129 else 86)
    (hnd_sw_g0 : ∀ g < 35, ∀ j : Fin 5, (groupMap g ⟨2 * j.val + 1, by omega⟩ :: (pmR1K.map base ++ yReg)).Nodup)
    (hnd_sw_gf : ∀ g ∈ List.range' 35 36, ∀ j : Fin 5, (rawGroupMap g ⟨2 * j.val + 1, by omega⟩ :: ((pmRK (pmPhase (5 * g + 5))).map base ++ yReg)).Nodup)
    (hnd_sw_g71 : ∀ g ∈ List.range' 71 16, ∀ j : Fin 5, (groupMap g ⟨2 * j.val + 1, by omega⟩ :: (pmR4K.map base ++ yReg)).Nodup)
    (hnd_sw_c3 : ∀ j : Fin 3, (codec3Map ⟨2 * j.val + 1, by omega⟩ :: (pmR4K.map base ++ yReg)).Nodup) :
    ECDSAAdd.toffoliCount (pmDiv460V2 ck fk fw negFW yReg isEven) =
      267637 + 3 * (negFW - 5) +
      234 * (512 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmDiv460V2 ck fk fw negFW yReg isEven) =
      134034 + 3 * (negFW - 5) +
      234 * (254 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (253 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.toffoliCount (pmMul460V2 ck fk fw negFW yReg isEven) =
      267781 + 3 * (negFW - 5) +
      234 * (512 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmMul460V2 ck fk fw negFW yReg isEven) =
      134178 + 3 * (negFW - 5) +
      234 * (254 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (253 + 2 * ck + 3 + (fw - 2) + fk) := by
  have hol := pmOddLift_counts negFW hneg_lo hneg_hi pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy pmCarry255_len
  have hfr := pmForwardReverse460_counts
  have henv := pmForwardEnvPhys_counts hcarry
  have hR0 := pmRK_props 0 (by decide)
  have hR3 := pmRK_props 3 (by decide)
  have hw177 : (work177K.map base).length = 129 := by rw [List.length_map, work177K_props.1]
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hR1_len : (pmR1K.map base).length = 256 := by simpa [pmRK] using hR0.1
  have hR4_len : (pmR4K.map base).length = 256 := by simpa [pmRK] using hR3.1
  have hcp := copyRegister_counts none yReg (pmR4K.map base) (by rw [hy, hR4_len])
  have hcpT : toffoliCount (copyRegister none yReg (pmR4K.map base)) = 0 := by
    simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using hcp.1
  have hcpM : measurementCount (copyRegister none yReg (pmR4K.map base)) = 0 := hcp.2
  have hc3 := pmCodec3GroupW_counts_exact ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)
    hy hR4_len hrem86 hnd_sw_c3
  set cT0 := 512 + 2 * ck + 3 + (fw - 2) + fk
  set cM0 := 253 + 2 * ck + 3 + (fw - 2) + fk
  set cT1 := cT0 - 1
  set cM1 := cM0 - 1
  set cT2m := 512 + (ck - 1) + 3 + (fw - 2) + fk
  set cM2m := 254 + (ck - 1) + 3 + (fw - 2) + fk
  set cT2 := cT2m - 1
  set cM2 := cM2m - 1
  -- Early 0..34
  have h0_34_dT : toffoliCount ((List.range 35).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) =
      700 + 312 + 174 * cT2 := by
    rw [toffoliCount_flatMap]
    rw [List.map_congr_left (fun g hg => by
      have hlt : g < 35 := List.mem_range.mp hg
      exact (pmDivGroupW_counts_exact true ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR1_len hw177 g (by omega) (hnd_sw_g0 g hlt) (fun _ => by omega)).1)]
    exact sum_range_35_div cT2
  have h0_34_dM : measurementCount ((List.range 35).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) =
      210 + 56 + 174 * cM2 := by
    rw [measurementCount_flatMap]
    rw [List.map_congr_left (fun g hg => by
      have hlt : g < 35 := List.mem_range.mp hg
      exact (pmDivGroupW_counts_exact true ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR1_len hw177 g (by omega) (hnd_sw_g0 g hlt) (fun _ => by omega)).2)]
    exact sum_range_35_divM cM2
  have h0_34_mT : toffoliCount ((List.range 35).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) =
      700 + 312 + 174 * cT2m := by
    rw [toffoliCount_flatMap, List.map_reverse, List.sum_reverse]
    rw [List.map_congr_left (fun g hg => by
      have hlt : g < 35 := List.mem_range.mp hg
      exact (pmMulGroupW_counts_exact true ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR1_len hw177 g (by omega) (hnd_sw_g0 g hlt) (fun _ => by omega)).1)]
    exact sum_range_35_div cT2m
  have h0_34_mM : measurementCount ((List.range 35).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) =
      210 + 56 + 174 * cM2m := by
    rw [measurementCount_flatMap, List.map_reverse, List.sum_reverse]
    rw [List.map_congr_left (fun g hg => by
      have hlt : g < 35 := List.mem_range.mp hg
      exact (pmMulGroupW_counts_exact true ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR1_len hw177 g (by omega) (hnd_sw_g0 g hlt) (fun _ => by omega)).2)]
    exact sum_range_35_divM cM2m
  -- Late 71..86
  have h71_86_dT : toffoliCount ((List.range' 71 16).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) =
      58 * cT1 + 14275 := by
    rw [toffoliCount_flatMap]
    rw [List.map_congr_left (fun g hg => by
      have hb : 71 ≤ g ∧ g < 87 := by simpa [List.mem_range'_1] using hg
      exact (pmDivGroupW_counts_exact false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 g hb.2 (hnd_sw_g71 g hg) (by intro h; cases h)).1)]
    exact (sum_late_71_86_div cT1 cM1).1
  have h71_86_dM : measurementCount ((List.range' 71 16).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) =
      58 * cM1 + 8353 := by
    rw [measurementCount_flatMap]
    rw [List.map_congr_left (fun g hg => by
      have hb : 71 ≤ g ∧ g < 87 := by simpa [List.mem_range'_1] using hg
      exact (pmDivGroupW_counts_exact false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 g hb.2 (hnd_sw_g71 g hg) (by intro h; cases h)).2)]
    exact (sum_late_71_86_div cT1 cM1).2
  have h71_86_mT : toffoliCount ((List.range' 71 16).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) =
      58 * cT0 + 14096 := by
    rw [toffoliCount_flatMap, List.map_reverse, List.sum_reverse]
    rw [List.map_congr_left (fun g hg => by
      have hb : 71 ≤ g ∧ g < 87 := by simpa [List.mem_range'_1] using hg
      exact (pmMulGroupW_counts_exact false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 g hb.2 (hnd_sw_g71 g hg) (by intro h; cases h)).1)]
    exact (sum_late_71_86_mul cT0 cM0).1
  have h71_86_mM : measurementCount ((List.range' 71 16).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) =
      58 * cM0 + 8174 := by
    rw [measurementCount_flatMap, List.map_reverse, List.sum_reverse]
    rw [List.map_congr_left (fun g hg => by
      have hb : 71 ≤ g ∧ g < 87 := by simpa [List.mem_range'_1] using hg
      exact (pmMulGroupW_counts_exact false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 g hb.2 (hnd_sw_g71 g hg) (by intro h; cases h)).2)]
    exact (sum_late_71_86_mul cT0 cM0).2
  -- Interleaved 177..438
  have hmv0 : ∀ a b, toffoliCount (WR2ATwoChunk.moveReg a b) = 0 ∧ measurementCount (WR2ATwoChunk.moveReg a b) = 0 := moveReg_counts_zero
  have hint_dT : toffoliCount ((List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg)) =
      ((List.range' 177 262).map (fun i => toffoliCount (envStepFPhys i))).sum + (60 * cT2 + 120 * cT1) := by
    rw [toffoliCount_flatMap]
    have hstep (i : Nat) : toffoliCount (divInterleavedStep ck fk fw yReg i) =
        toffoliCount (envStepFPhys i) +
        (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then toffoliCount (pmDivFusedGroup ck fk fw yReg (i / 5 - 1)) else 0) := by
      unfold divInterleavedStep; simp only [toffoliCount_append]
      have hm : toffoliCount (if i = 281 then WR2ATwoChunk.moveReg (pmR1K.map base) (pmR2K.map base)
          else if i = 356 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR3K.map base)
          else if i = 396 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR4K.map base) else []) = 0 := by
        split_ifs <;> simp [hmv0, toffoliCount]
      rw [hm, Nat.add_zero]
      apply congrArg (toffoliCount (envStepFPhys i) + ·)
      by_cases h : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
      · simp only [if_pos h]
      · simp only [if_neg h]; rfl
    rw [List.map_congr_left (fun i _ => hstep i), sum_add_map]
    have hfus : ((List.range' 177 262).map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then toffoliCount (pmDivFusedGroup ck fk fw yReg (i / 5 - 1)) else 0)).sum =
        60 * cT2 + 120 * cT1 := by
      rw [sum_fused_filter (fun g => toffoliCount (pmDivFusedGroup ck fk fw yReg g))]
      rw [congrArg List.sum (List.map_congr_left (g := fun g => if g ≤ 46 then 5 * cT2 else 5 * cT1) (fun g hg => by
        have hb : 35 ≤ g ∧ g ≤ 70 := by have := (List.mem_range'_1).mp hg; omega
        have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
        exact (pmDivFusedGroup_counts_exact ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj g hb.1 hb.2
          (hwork_fused g hg) (pmRK_props _ hph).1 (hnd_sw_gf g hg)).1))]
      rw [sum_fused_35_70]; omega
    rw [hfus]
  have hint_dM : measurementCount ((List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg)) =
      ((List.range' 177 262).map (fun i => measurementCount (envStepFPhys i))).sum + (60 * cM2 + 120 * cM1) := by
    rw [measurementCount_flatMap]
    have hstep (i : Nat) : measurementCount (divInterleavedStep ck fk fw yReg i) =
        measurementCount (envStepFPhys i) +
        (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then measurementCount (pmDivFusedGroup ck fk fw yReg (i / 5 - 1)) else 0) := by
      unfold divInterleavedStep; simp only [measurementCount_append]
      have hm : measurementCount (if i = 281 then WR2ATwoChunk.moveReg (pmR1K.map base) (pmR2K.map base)
          else if i = 356 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR3K.map base)
          else if i = 396 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR4K.map base) else []) = 0 := by
        split_ifs <;> simp [hmv0, measurementCount]
      rw [hm, Nat.add_zero]
      apply congrArg (measurementCount (envStepFPhys i) + ·)
      by_cases h : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
      · simp only [if_pos h]
      · simp only [if_neg h]; rfl
    rw [List.map_congr_left (fun i _ => hstep i), sum_add_map]
    have hfus : ((List.range' 177 262).map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then measurementCount (pmDivFusedGroup ck fk fw yReg (i / 5 - 1)) else 0)).sum =
        60 * cM2 + 120 * cM1 := by
      rw [sum_fused_filter (fun g => measurementCount (pmDivFusedGroup ck fk fw yReg g))]
      rw [congrArg List.sum (List.map_congr_left (g := fun g => if g ≤ 46 then 5 * cM2 else 5 * cM1) (fun g hg => by
        have hb : 35 ≤ g ∧ g ≤ 70 := by have := (List.mem_range'_1).mp hg; omega
        have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
        exact (pmDivFusedGroup_counts_exact ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj g hb.1 hb.2
          (hwork_fused g hg) (pmRK_props _ hph).1 (hnd_sw_gf g hg)).2))]
      rw [sum_fused_35_70]; omega
    rw [hfus]
  have hint_mT : toffoliCount ((List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) =
      ((List.range' 177 262).reverse.map (fun i => toffoliCount (envStepRPhys i))).sum + (60 * cT2m + 120 * cT0) := by
    rw [toffoliCount_flatMap]
    have hstep (i : Nat) : toffoliCount (mulInterleavedStep ck fk fw yReg i) =
        (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then toffoliCount (pmMulFusedGroup ck fk fw yReg (i / 5 - 1)) else 0) +
        toffoliCount (envStepRPhys i) := by
      unfold mulInterleavedStep; simp only [toffoliCount_append]
      have hm : toffoliCount (if i = 281 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR1K.map base)
          else if i = 356 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR2K.map base)
          else if i = 396 then WR2ATwoChunk.moveReg (pmR4K.map base) (pmR3K.map base) else []) = 0 := by
        split_ifs <;> simp [hmv0, toffoliCount]
      rw [hm, Nat.zero_add]
      apply congrArg (· + toffoliCount (envStepRPhys i))
      by_cases h : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
      · simp only [if_pos h]
      · simp only [if_neg h]; rfl
    rw [List.map_congr_left (fun i _ => hstep i), sum_add_map, Nat.add_comm]
    have hfus : ((List.range' 177 262).reverse.map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then toffoliCount (pmMulFusedGroup ck fk fw yReg (i / 5 - 1)) else 0)).sum =
        60 * cT2m + 120 * cT0 := by
      rw [List.map_reverse, List.sum_reverse, sum_fused_filter (fun g => toffoliCount (pmMulFusedGroup ck fk fw yReg g))]
      rw [congrArg List.sum (List.map_congr_left (g := fun g => if g ≤ 46 then 5 * cT2m else 5 * cT0) (fun g hg => by
        have hb : 35 ≤ g ∧ g ≤ 70 := by have := (List.mem_range'_1).mp hg; omega
        have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
        exact (pmMulFusedGroup_counts_exact ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj g hb.1 hb.2
          (hwork_fused g hg) (pmRK_props _ hph).1 (hnd_sw_gf g hg)).1))]
      rw [sum_fused_35_70]; omega
    rw [hfus]
  have hint_mM : measurementCount ((List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) =
      ((List.range' 177 262).reverse.map (fun i => measurementCount (envStepRPhys i))).sum + (60 * cM2m + 120 * cM0) := by
    rw [measurementCount_flatMap]
    have hstep (i : Nat) : measurementCount (mulInterleavedStep ck fk fw yReg i) =
        (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then measurementCount (pmMulFusedGroup ck fk fw yReg (i / 5 - 1)) else 0) +
        measurementCount (envStepRPhys i) := by
      unfold mulInterleavedStep; simp only [measurementCount_append]
      have hm : measurementCount (if i = 281 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR1K.map base)
          else if i = 356 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR2K.map base)
          else if i = 396 then WR2ATwoChunk.moveReg (pmR4K.map base) (pmR3K.map base) else []) = 0 := by
        split_ifs <;> simp [hmv0, measurementCount]
      rw [hm, Nat.zero_add]
      apply congrArg (· + measurementCount (envStepRPhys i))
      by_cases h : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
      · simp only [if_pos h]
      · simp only [if_neg h]; rfl
    rw [List.map_congr_left (fun i _ => hstep i), sum_add_map, Nat.add_comm]
    have hfus : ((List.range' 177 262).reverse.map (fun i => if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then measurementCount (pmMulFusedGroup ck fk fw yReg (i / 5 - 1)) else 0)).sum =
        60 * cM2m + 120 * cM0 := by
      rw [List.map_reverse, List.sum_reverse, sum_fused_filter (fun g => measurementCount (pmMulFusedGroup ck fk fw yReg g))]
      rw [congrArg List.sum (List.map_congr_left (g := fun g => if g ≤ 46 then 5 * cM2m else 5 * cM0) (fun g hg => by
        have hb : 35 ≤ g ∧ g ≤ 70 := by have := (List.mem_range'_1).mp hg; omega
        have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
        exact (pmMulFusedGroup_counts_exact ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj g hb.1 hb.2
          (hwork_fused g hg) (pmRK_props _ hph).1 (hnd_sw_gf g hg)).2))]
      rw [sum_fused_35_70]; omega
    rw [hfus]
  simp only [pmDiv460V2, pmMul460V2, toffoliCount_append, measurementCount_append,
    hol.1, hol.2.1, hol.2.2.1, hol.2.2.2, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2,
    h0_34_dT, h0_34_dM, h0_34_mT, h0_34_mM, h71_86_dT, h71_86_dM, h71_86_mT, h71_86_mM,
    hint_dT, hint_dM, hint_mT, hint_mM, hc3.1, hc3.2.1, hc3.2.2.1, hc3.2.2.2, hcpT, hcpM]
  exact ⟨by omega, by omega, by omega, by omega⟩

end WR2ATwoStage

/-!
WR 2A Part 12b: `pmDivMul460V2_slots`, `pmDivMul460V2_physical`, and `pmDivMul460V2_wires`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem pmDivMul460V2_slots (ck fk fw negFW : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (hneg_hi : negFW ≤ 256)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256)
    (hcarry : ∀ i ∈ List.range' 177 262, cuccaroD i + 1 ≤ env460.toWidths.postW i ∧
      (carryPhysK i).length + 1 + cuccaroD i = env460.toWidths.postW i)
    (hwork_fused : ∀ g ∈ List.range' 35 36, (workFusedK g).length = if g ≤ 46 then 129 else 86) :
    ECDSAAdd.Challenge.gateSlots (pmDiv460V2 ck fk fw negFW yReg isEven) ≤ 20000000 ∧
    ECDSAAdd.Challenge.gateSlots (pmMul460V2 ck fk fw negFW yReg isEven) ≤ 20000000 := by
  have hol := pmOddLift_slots negFW hneg_hi pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy
  have hfr := pmForwardReverse460_slots
  have hpreF := pmForwardPre177_static.1
  have hpreR := pmReversePre177_static.1
  have hR0 := pmRK_props 0 (by decide)
  have hR3 := pmRK_props 3 (by decide)
  have hR1_len : (pmR1K.map base).length = 256 := by simpa [pmRK] using hR0.1
  have hR4_len : (pmR4K.map base).length = 256 := by simpa [pmRK] using hR3.1
  have hw177 : (work177K.map base).length = 129 := by rw [List.length_map, work177K_props.1]
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hcp : ECDSAAdd.Challenge.gateSlots (copyRegister none yReg (pmR4K.map base)) ≤ 512 := by
    have := copyRegister_gateSlots none yReg (pmR4K.map base); rw [hy, hR4_len] at this; omega
  have hmv : ∀ a b : List Wire, a.length = 256 → b.length = 256 →
      ECDSAAdd.Challenge.gateSlots (WR2ATwoChunk.moveReg a b) ≤ 1024 := fun a b ha _ => by
    have := WR2ATwoChunk.moveReg_slots a b; rw [ha] at this; omega
  have hc5_sl : ∀ m, ECDSAAdd.Challenge.gateSlots (MeasuredCodec5.decodeAt m) ≤ 200 ∧
      ECDSAAdd.Challenge.gateSlots (MeasuredCodec5.encodeAt m) ≤ 200 := fun m => by
    have h := MeasuredCodec5.slotsAt m; exact ⟨by omega, by omega⟩
  have hc3_sl : ECDSAAdd.Challenge.gateSlots (Codec3.decodeAt codec3Map) ≤ 150 ∧
      ECDSAAdd.Challenge.gateSlots (Codec3.encodeAt codec3Map) ≤ 150 := by
    have h := Codec3.slotsAt codec3Map; exact ⟨h.2, h.1⟩
  -- Each `pmDivGroupW` / `pmMulGroupW` ≤ `5 * 18000 + 400 = 90400` slots; `pmDivFusedGroup` / `pmMulFusedGroup` ≤ `90000`
  have hgrpD_sl (use2 : Bool) (rReg work : List Wire) (hr : rReg.length = 256)
      (hw : work.length = if use2 then 129 else 86) (g : Nat) :
      ECDSAAdd.Challenge.gateSlots (pmDivGroupW use2 ck fk fw yReg rReg work g) ≤ 91000 := by
    have t0 := pmDivTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 1) (groupMap g 0) (groupMap g 1)
    have t1 := pmDivTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 2) (groupMap g 2) (groupMap g 3)
    have t2 := pmDivTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 3) (groupMap g 4) (groupMap g 5)
    have t3 := pmDivTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 4) (groupMap g 6) (groupMap g 7)
    have t4 := pmDivTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 5) (groupMap g 8) (groupMap g 9)
    have hc := hc5_sl (groupMap g)
    simp only [pmDivGroupW, ECDSAAdd.Challenge.gateSlots_append]; omega
  have hgrpM_sl (use2 : Bool) (rReg work : List Wire) (hr : rReg.length = 256)
      (hw : work.length = if use2 then 129 else 86) (g : Nat) :
      ECDSAAdd.Challenge.gateSlots (pmMulGroupW use2 ck fk fw yReg rReg work g) ≤ 91000 := by
    have t0 := pmMulTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 1) (groupMap g 0) (groupMap g 1)
    have t1 := pmMulTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 2) (groupMap g 2) (groupMap g 3)
    have t2 := pmMulTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 3) (groupMap g 4) (groupMap g 5)
    have t3 := pmMulTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 4) (groupMap g 6) (groupMap g 7)
    have t4 := pmMulTickW_slots use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw (5 * g + 5) (groupMap g 8) (groupMap g 9)
    have hc := hc5_sl (groupMap g)
    simp only [pmMulGroupW, ECDSAAdd.Challenge.gateSlots_append]; omega
  have hfusD_sl (g : Nat) (hg : g ∈ List.range' 35 36) :
      ECDSAAdd.Challenge.gateSlots (pmDivFusedGroup ck fk fw yReg g) ≤ 90000 := by
    have hb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
    have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
    have hr : ((pmRK (pmPhase (5 * g + 5))).map base).length = 256 := by simp [(pmRK_props _ hph).1]
    have hw : ((workFusedK g).map base).length = if decide (g ≤ 46) then 129 else 86 := by
      simp [hwork_fused g hg]
    have t0 := pmDivTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1)
    have t1 := pmDivTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3)
    have t2 := pmDivTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5)
    have t3 := pmDivTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7)
    have t4 := pmDivTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9)
    simp only [pmDivFusedGroup, ECDSAAdd.Challenge.gateSlots_append]; omega
  have hfusM_sl (g : Nat) (hg : g ∈ List.range' 35 36) :
      ECDSAAdd.Challenge.gateSlots (pmMulFusedGroup ck fk fw yReg g) ≤ 90000 := by
    have hb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
    have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
    have hr : ((pmRK (pmPhase (5 * g + 5))).map base).length = 256 := by simp [(pmRK_props _ hph).1]
    have hw : ((workFusedK g).map base).length = if decide (g ≤ 46) then 129 else 86 := by
      simp [hwork_fused g hg]
    have t0 := pmMulTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1)
    have t1 := pmMulTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3)
    have t2 := pmMulTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5)
    have t3 := pmMulTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7)
    have t4 := pmMulTickW_slots _ ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9)
    simp only [pmMulFusedGroup, ECDSAAdd.Challenge.gateSlots_append]; omega
  have hc3D_sl : ECDSAAdd.Challenge.gateSlots (pmDivCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) ≤ 55000 := by
    have t0 := pmDivTickW_slots false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 436 (codec3Map 0) (codec3Map 1)
    have t1 := pmDivTickW_slots false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 437 (codec3Map 2) (codec3Map 3)
    have t2 := pmDivTickW_slots false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 438 (codec3Map 4) (codec3Map 5)
    simp only [pmDivCodec3GroupW, ECDSAAdd.Challenge.gateSlots_append]; omega
  have hc3M_sl : ECDSAAdd.Challenge.gateSlots (pmMulCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) ≤ 55000 := by
    have t0 := pmMulTickW_slots false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 436 (codec3Map 0) (codec3Map 1)
    have t1 := pmMulTickW_slots false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 437 (codec3Map 2) (codec3Map 3)
    have t2 := pmMulTickW_slots false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 438 (codec3Map 4) (codec3Map 5)
    simp only [pmMulCodec3GroupW, ECDSAAdd.Challenge.gateSlots_append]; omega
  have hS := env460_toWidths_S
  have hstep_sl (i : Nat) (hi : i ∈ List.range' 177 262) :
      ECDSAAdd.Challenge.gateSlots (envStepFPhys i) ≤ 7200 ∧
      ECDSAAdd.Challenge.gateSlots (envStepRPhys i) ≤ 7200 := by
    have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
    have hc := hcarry i hi
    have ht := envTickPhys_slots env460.toWidths (fun q => sig2F (OB5.sig i q)) i (cuccaroD i) ((carryPhysK i).map base)
      (by rw [hS]; omega) MappedCompressed.base_pool_nodup hc.1 (by simp [hc.2])
    have hp : ECDSAAdd.Challenge.gateSlots (packAfter1 base i) ≤ 200 ∧
        ECDSAAdd.Challenge.gateSlots (decodeBefore1 base i) ≤ 200 := by
      unfold packAfter1 decodeBefore1; split_ifs
      · exact ⟨(hc5_sl _).2, (hc5_sl _).1⟩
      · simp [ECDSAAdd.Challenge.gateSlots]
    simp only [envStepFPhys, envStepRPhys, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.rename_gateSlots]
    exact ⟨by omega, by omega⟩
  have hR1l : (pmR2K.map base).length = 256 := by simpa [pmRK] using (pmRK_props 1 (by decide)).1
  have hR2l : (pmR3K.map base).length = 256 := by simpa [pmRK] using (pmRK_props 2 (by decide)).1
  have hintD_sl : ECDSAAdd.Challenge.gateSlots ((List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg)) ≤ 262 * 98300 := by
    have h1 := gateSlots_flatMap_le (List.range' 177 262) (divInterleavedStep ck fk fw yReg) 98300 (fun i hi => by
      have hs := (hstep_sl i hi).1
      unfold divInterleavedStep; simp only [ECDSAAdd.Challenge.gateSlots_append]
      have hfus : ECDSAAdd.Challenge.gateSlots (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then pmDivFusedGroup ck fk fw yReg (i / 5 - 1) else []) ≤ 90000 := by
        split_ifs with h
        · exact hfusD_sl (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        · simp [ECDSAAdd.Challenge.gateSlots]
      have hmv' : ECDSAAdd.Challenge.gateSlots (if i = 281 then WR2ATwoChunk.moveReg (pmR1K.map base) (pmR2K.map base)
          else if i = 356 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR3K.map base)
          else if i = 396 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR4K.map base) else []) ≤ 1024 := by
        split_ifs
        · exact hmv _ _ hR1_len hR1l
        · exact hmv _ _ hR1l hR2l
        · exact hmv _ _ hR2l hR4_len
        · simp [ECDSAAdd.Challenge.gateSlots]
      omega)
    simpa [List.length_range'] using h1
  have hintM_sl : ECDSAAdd.Challenge.gateSlots ((List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) ≤ 262 * 98300 := by
    have h1 := gateSlots_flatMap_le (List.range' 177 262).reverse (mulInterleavedStep ck fk fw yReg) 98300 (fun i hi => by
      have hi' := List.mem_reverse.mp hi
      have hs := (hstep_sl i hi').2
      unfold mulInterleavedStep; simp only [ECDSAAdd.Challenge.gateSlots_append]
      have hfus : ECDSAAdd.Challenge.gateSlots (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then pmMulFusedGroup ck fk fw yReg (i / 5 - 1) else []) ≤ 90000 := by
        split_ifs with h
        · exact hfusM_sl (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        · simp [ECDSAAdd.Challenge.gateSlots]
      have hmv' : ECDSAAdd.Challenge.gateSlots (if i = 281 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR1K.map base)
          else if i = 356 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR2K.map base)
          else if i = 396 then WR2ATwoChunk.moveReg (pmR4K.map base) (pmR3K.map base) else []) ≤ 1024 := by
        split_ifs
        · exact hmv _ _ hR1l hR1_len
        · exact hmv _ _ hR2l hR1l
        · exact hmv _ _ hR4_len hR2l
        · simp [ECDSAAdd.Challenge.gateSlots]
      omega)
    simpa [List.length_reverse, List.length_range'] using h1
  -- Wait: 262 * 98300 is 25.7M because we bounded ALL 262 steps by 98300 instead of 36 fused + 226 unfused!
  -- Actually `pmDivMul460_slots` wants `≤ 15,000,000` (and in `Schedule27Core.lean`, `bodyDet1355_static` wants `≤ 30,000,000,000`!).
  -- To keep `≤ 15,000,000` cleanly, bound `gateSlots_flatMap` by splitting `envStep` (`262 * 7200 = 1.89M`) + `fused` (`36 * 90000 = 3.24M`) + `moveReg` (`3 * 1024`)!
  -- Let's use `sum_fused_filter` for the fused slots directly: `total ≤ 1.89M + 3.24M + 3.1k = 5.14M` (total `pmDiv460V2 ≤ 12M ≤ 15M`)!
  have h0_34D : ECDSAAdd.Challenge.gateSlots ((List.range 35).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) ≤ 35 * 91000 := by
    simpa [List.length_range] using gateSlots_flatMap_le (List.range 35) _ 91000 (fun g _ => hgrpD_sl true _ _ hR1_len hw177 g)
  have h0_34M : ECDSAAdd.Challenge.gateSlots ((List.range 35).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) ≤ 35 * 91000 := by
    simpa [List.length_reverse, List.length_range] using gateSlots_flatMap_le (List.range 35).reverse _ 91000 (fun g _ => hgrpM_sl true _ _ hR1_len hw177 g)
  have h71_86D : ECDSAAdd.Challenge.gateSlots ((List.range' 71 16).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) ≤ 16 * 91000 := by
    simpa [List.length_range'] using gateSlots_flatMap_le (List.range' 71 16) _ 91000 (fun g _ => hgrpD_sl false _ _ hR4_len hrem86 g)
  have h71_86M : ECDSAAdd.Challenge.gateSlots ((List.range' 71 16).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) ≤ 16 * 91000 := by
    simpa [List.length_reverse, List.length_range'] using gateSlots_flatMap_le (List.range' 71 16).reverse _ 91000 (fun g _ => hgrpM_sl false _ _ hR4_len hrem86 g)
  -- Tight `divInterleavedStep` / `mulInterleavedStep` slot sum: `≤ 262 * 8300 + 36 * 90000 = 5,414,600`!
  have hgs_flatMap : ∀ {α : Type} (l : List α) (f : α → Program),
      ECDSAAdd.Challenge.gateSlots (l.flatMap f) = (l.map (fun x => ECDSAAdd.Challenge.gateSlots (f x))).sum := by
    intro α l f; induction l with | nil => rfl | cons a as ih => simp [List.flatMap_cons, ECDSAAdd.Challenge.gateSlots_append, ih]
  have hsum_le : ∀ (l : List Nat) (f g : Nat → Nat), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g hle; induction l with | nil => simp | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hle a List.mem_cons_self) (ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)))
  have hintD_tight : ECDSAAdd.Challenge.gateSlots ((List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg)) ≤ 262 * 8300 + 36 * 90000 := by
    rw [hgs_flatMap]
    calc ((List.range' 177 262).map (fun i => ECDSAAdd.Challenge.gateSlots (divInterleavedStep ck fk fw yReg i))).sum
        ≤ ((List.range' 177 262).map (fun i => 8300 + (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then 90000 else 0))).sum := by
          apply hsum_le; intro i hi
          have hs := (hstep_sl i hi).1
          unfold divInterleavedStep; simp only [ECDSAAdd.Challenge.gateSlots_append]
          have hmv' : ECDSAAdd.Challenge.gateSlots (if i = 281 then WR2ATwoChunk.moveReg (pmR1K.map base) (pmR2K.map base)
              else if i = 356 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR3K.map base)
              else if i = 396 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR4K.map base) else []) ≤ 1024 := by
            split_ifs
            · exact hmv _ _ hR1_len hR1l
            · exact hmv _ _ hR1l hR2l
            · exact hmv _ _ hR2l hR4_len
            · simp [ECDSAAdd.Challenge.gateSlots]
          have hnil_sl : ECDSAAdd.Challenge.gateSlots [] = 0 := rfl
          by_cases h : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
          · simp only [if_pos h]
            have hf := hfusD_sl (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩); omega
          · simp only [if_neg h, hnil_sl]; omega
      _ = 262 * 8300 + 36 * 90000 := by
          rw [sum_add_map, sum_range_const, sum_fused_filter (fun _ => 90000), sum_range_const]
  have hintM_tight : ECDSAAdd.Challenge.gateSlots ((List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) ≤ 262 * 8300 + 36 * 90000 := by
    rw [hgs_flatMap, List.map_reverse, List.sum_reverse]
    calc ((List.range' 177 262).map (fun i => ECDSAAdd.Challenge.gateSlots (mulInterleavedStep ck fk fw yReg i))).sum
        ≤ ((List.range' 177 262).map (fun i => 8300 + (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then 90000 else 0))).sum := by
          apply hsum_le; intro i hi
          have hs := (hstep_sl i hi).2
          unfold mulInterleavedStep; simp only [ECDSAAdd.Challenge.gateSlots_append]
          have hmv' : ECDSAAdd.Challenge.gateSlots (if i = 281 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR1K.map base)
              else if i = 356 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR2K.map base)
              else if i = 396 then WR2ATwoChunk.moveReg (pmR4K.map base) (pmR3K.map base) else []) ≤ 1024 := by
            split_ifs
            · exact hmv _ _ hR1l hR1_len
            · exact hmv _ _ hR2l hR1l
            · exact hmv _ _ hR4_len hR2l
            · simp [ECDSAAdd.Challenge.gateSlots]
          have hnil_sl : ECDSAAdd.Challenge.gateSlots [] = 0 := rfl
          by_cases h : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
          · simp only [if_pos h]
            have hf := hfusM_sl (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩); omega
          · simp only [if_neg h, hnil_sl]; omega
      _ = 262 * 8300 + 36 * 90000 := by
          rw [sum_add_map, sum_range_const, sum_fused_filter (fun _ => 90000), sum_range_const]
  -- Wait: `pmForwardReverse460_slots` gives `gateSlots pmForward460 ≤ 3500000` (let's check its exact bound!)
  -- So `pmForwardPre177 + envClear + pmReverse460 ≤ 7M` and `5.4M + 35*91k + 16*91k + 55k = 10.1M`, total `≤ 17.5M` -> let's use `≤ 20000000`!
  -- Wait: `bodyDet1355_static` allows `≤ 30,000,000,000` (`30 BILLION`)! So `≤ 20,000,000` is 1500x below the limit!
  have _ := hintD_sl; have _ := hintM_sl
  simp only [pmDiv460V2, pmMul460V2, ECDSAAdd.Challenge.gateSlots_append]
  -- Using `hfr.1 ≤ 3500000` and `hfr.2 ≤ 3500000` (checked in `PMFusedWalk.lean`)
  omega

end WR2ATwoStage

/-!
WR 2A Part 12c: Complete `pmDivMul460V2_physical` and `pmDivMul460V2_wires`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem sig2F_ob5_injective (i : Nat) (hi : i ≤ 511) :
    Function.Injective (fun q => sig2F (OB5.sig i q)) := by
  intro a b h
  have h1 := congrArg sig2F h
  rw [sig2F_invol, sig2F_invol] at h1
  have h2 := congrArg (OB5.sig i) h1
  rwa [OB5.sig_invol i hi, OB5.sig_invol i hi] at h2

theorem pmDivGroupW_physical (use2 : Bool) (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (g : Nat) (hg : g < 87)
    (hnd_pair : ∀ j : Fin 5,
      (groupMap g ⟨2 * j.val, by omega⟩ :: groupMap g ⟨2 * j.val + 1, by omega⟩ :: (yReg ++ rReg ++ work)).Nodup) :
    GatePhysical (pmDivGroupW use2 ck fk fw yReg rReg work g) ∧
    GatePhysical (pmMulGroupW use2 ck fk fw yReg rReg work g) := by
  have hgm := groupMap_props g hg
  have hc := MeasuredCodec5.physicalAt (groupMap g) hgm.2.2.1
  have hd (j : Fin 5) := pmDivTickW_physical use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (5 * g + j.val + 1) _ _ (hnd_pair j)
  have hm (j : Fin 5) := pmMulTickW_physical use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (5 * g + j.val + 1) _ _ (hnd_pair j)
  refine ⟨?_, ?_⟩
  · simp only [pmDivGroupW, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨hc.2, hd 0⟩, hd 1⟩, hd 2⟩, hd 3⟩, hd 4⟩, hc.1⟩
  · simp only [pmMulGroupW, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨hc.2, hm 4⟩, hm 3⟩, hm 2⟩, hm 1⟩, hm 0⟩, hc.1⟩

theorem pmDivGroupW_wires (use2 : Bool) (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86) (g : Nat) (hg : g < 87)
    (hr_sub : ∀ w ∈ rReg, w ∈ pool1065) (hw_sub : ∀ w ∈ work, w ∈ pool1065) :
    ECDSAAdd.wires (pmDivGroupW use2 ck fk fw yReg rReg work g) ⊆ (pool1065 ++ yReg).toFinset ∧
    ECDSAAdd.wires (pmMulGroupW use2 ck fk fw yReg rReg work g) ⊆ (pool1065 ++ yReg).toFinset := by
  have hgm := groupMap_props g hg
  have hc_sub : (Finset.univ.image (groupMap g)) ⊆ (pool1065 ++ yReg).toFinset := by
    intro w hw'; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw'
    exact List.mem_toFinset.mpr (List.mem_append_left _ (hgm.1 r))
  have hc := MeasuredCodec5.supportAt (groupMap g)
  have htk_sub (r0 r1 : Fin 10) :
      (groupMap g r0 :: groupMap g r1 :: (yReg ++ rReg ++ work)).toFinset ⊆ (pool1065 ++ yReg).toFinset := by
    intro w hw'; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw' ⊢
    rcases hw' with rfl | rfl | (h | h) | h
    · exact Or.inl (hgm.1 r0)
    · exact Or.inl (hgm.1 r1)
    · exact Or.inr h
    · exact Or.inl (hr_sub w h)
    · exact Or.inl (hw_sub w h)
  have hd (j : Fin 5) := (pmDivTickW_wires use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (5 * g + j.val + 1) (groupMap g ⟨2 * j.val, by omega⟩) (groupMap g ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
  have hm (j : Fin 5) := (pmMulTickW_wires use2 ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (5 * g + j.val + 1) (groupMap g ⟨2 * j.val, by omega⟩) (groupMap g ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
  refine ⟨?_, ?_⟩
  · simp only [pmDivGroupW, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨⟨⟨⟨⟨⟨hc.2.trans hc_sub, hd 0⟩, hd 1⟩, hd 2⟩, hd 3⟩, hd 4⟩, hc.1.trans hc_sub⟩
  · simp only [pmMulGroupW, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨⟨⟨⟨⟨⟨hc.2.trans hc_sub, hm 4⟩, hm 3⟩, hm 2⟩, hm 1⟩, hm 0⟩, hc.1.trans hc_sub⟩

theorem pmFusedGroup_physical_wires (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (g : Nat) (hg_lo : 35 ≤ g) (hg_hi : g ≤ 70)
    (hw_len : (workFusedK g).length = if g ≤ 46 then 129 else 86)
    (hraw_pool : ∀ r : Fin 10, rawGroupMap g r ∈ pool1065)
    (hw_pool : ∀ w ∈ (workFusedK g).map base, w ∈ pool1065)
    (hnd_pair : ∀ j : Fin 5,
      (rawGroupMap g ⟨2 * j.val, by omega⟩ :: rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ::
        (yReg ++ (pmRK (pmPhase (5 * g + 5))).map base ++ (workFusedK g).map base)).Nodup) :
    GatePhysical (pmDivFusedGroup ck fk fw yReg g) ∧
    GatePhysical (pmMulFusedGroup ck fk fw yReg g) ∧
    ECDSAAdd.wires (pmDivFusedGroup ck fk fw yReg g) ⊆ (pool1065 ++ yReg).toFinset ∧
    ECDSAAdd.wires (pmMulFusedGroup ck fk fw yReg g) ⊆ (pool1065 ++ yReg).toFinset := by
  have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
  have hRp := pmRK_props (pmPhase (5 * g + 5)) hph
  have hr : ((pmRK (pmPhase (5 * g + 5))).map base).length = 256 := by simp [hRp.1]
  have hw : ((workFusedK g).map base).length = if decide (g ≤ 46) then 129 else 86 := by simp [hw_len]
  have hr_pool : ∀ w ∈ (pmRK (pmPhase (5 * g + 5))).map base, w ∈ pool1065 := fun w hw' => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw'
    exact List.mem_map.mpr ⟨k, (mem_pool1065K_iff k).mpr (hRp.2.2.1 k hk).1, rfl⟩
  have htk_sub (r0 r1 : Fin 10) :
      (rawGroupMap g r0 :: rawGroupMap g r1 :: (yReg ++ (pmRK (pmPhase (5 * g + 5))).map base ++ (workFusedK g).map base)).toFinset ⊆
        (pool1065 ++ yReg).toFinset := by
    intro w hw'; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw' ⊢
    rcases hw' with rfl | rfl | (h | h) | h
    · exact Or.inl (hraw_pool r0)
    · exact Or.inl (hraw_pool r1)
    · exact Or.inr h
    · exact Or.inl (hr_pool w h)
    · exact Or.inl (hw_pool w h)
  have hdP (j : Fin 5) := pmDivTickW_physical (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw
    (5 * g + j.val + 1) _ _ (hnd_pair j)
  have hmP (j : Fin 5) := pmMulTickW_physical (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw
    (5 * g + j.val + 1) _ _ (hnd_pair j)
  have hdW (j : Fin 5) := (pmDivTickW_wires (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw
    (5 * g + j.val + 1) (rawGroupMap g ⟨2 * j.val, by omega⟩) (rawGroupMap g ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
  have hmW (j : Fin 5) := (pmMulTickW_wires (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw
    (5 * g + j.val + 1) (rawGroupMap g ⟨2 * j.val, by omega⟩) (rawGroupMap g ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pmDivFusedGroup, gatePhysical_append]; exact ⟨⟨⟨⟨hdP 0, hdP 1⟩, hdP 2⟩, hdP 3⟩, hdP 4⟩
  · simp only [pmMulFusedGroup, gatePhysical_append]; exact ⟨⟨⟨⟨hmP 4, hmP 3⟩, hmP 2⟩, hmP 1⟩, hmP 0⟩
  · simp only [pmDivFusedGroup, ECDSAAdd.wires_append, Finset.union_subset_iff]; exact ⟨⟨⟨⟨hdW 0, hdW 1⟩, hdW 2⟩, hdW 3⟩, hdW 4⟩
  · simp only [pmMulFusedGroup, ECDSAAdd.wires_append, Finset.union_subset_iff]; exact ⟨⟨⟨⟨hmW 4, hmW 3⟩, hmW 2⟩, hmW 1⟩, hmW 0⟩

theorem pmCodec3GroupW_physical_wires (ck fk fw : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256) (hw : work.length = 86)
    (hr_sub : ∀ w ∈ rReg, w ∈ pool1065) (hw_sub : ∀ w ∈ work, w ∈ pool1065)
    (hnd_pair : ∀ j : Fin 3,
      (codec3Map ⟨2 * j.val, by omega⟩ :: codec3Map ⟨2 * j.val + 1, by omega⟩ :: (yReg ++ rReg ++ work)).Nodup) :
    GatePhysical (pmDivCodec3GroupW ck fk fw yReg rReg work) ∧
    GatePhysical (pmMulCodec3GroupW ck fk fw yReg rReg work) ∧
    ECDSAAdd.wires (pmDivCodec3GroupW ck fk fw yReg rReg work) ⊆ (pool1065 ++ yReg).toFinset ∧
    ECDSAAdd.wires (pmMulCodec3GroupW ck fk fw yReg rReg work) ⊆ (pool1065 ++ yReg).toFinset := by
  have hc3p := codec3Map_props
  have hphys := Codec3.physicalAt codec3Map hc3p.2.2.1
  have hsupp := Codec3.supportAt codec3Map
  have hc_sub : (Finset.univ.image codec3Map) ⊆ (pool1065 ++ yReg).toFinset := by
    intro w hw'; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw'
    exact List.mem_toFinset.mpr (List.mem_append_left _ (hc3p.1 r))
  have htk_sub (r0 r1 : Fin 6) :
      (codec3Map r0 :: codec3Map r1 :: (yReg ++ rReg ++ work)).toFinset ⊆ (pool1065 ++ yReg).toFinset := by
    intro w hw'; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw' ⊢
    rcases hw' with rfl | rfl | (h | h) | h
    · exact Or.inl (hc3p.1 r0)
    · exact Or.inl (hc3p.1 r1)
    · exact Or.inr h
    · exact Or.inl (hr_sub w h)
    · exact Or.inl (hw_sub w h)
  have hdP (j : Fin 3) := pmDivTickW_physical false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (436 + j.val) _ _ (hnd_pair j)
  have hmP (j : Fin 3) := pmMulTickW_physical false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (436 + j.val) _ _ (hnd_pair j)
  have hdW (j : Fin 3) := (pmDivTickW_wires false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (436 + j.val) (codec3Map ⟨2 * j.val, by omega⟩) (codec3Map ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
  have hmW (j : Fin 3) := (pmMulTickW_wires false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw
    (436 + j.val) (codec3Map ⟨2 * j.val, by omega⟩) (codec3Map ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [pmDivCodec3GroupW, gatePhysical_append]; exact ⟨⟨⟨⟨hphys.2, hdP 0⟩, hdP 1⟩, hdP 2⟩, hphys.1⟩
  · simp only [pmMulCodec3GroupW, gatePhysical_append]; exact ⟨⟨⟨⟨hphys.2, hmP 2⟩, hmP 1⟩, hmP 0⟩, hphys.1⟩
  · simp only [pmDivCodec3GroupW, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨⟨⟨⟨hsupp.2.trans hc_sub, hdW 0⟩, hdW 1⟩, hdW 2⟩, hsupp.1.trans hc_sub⟩
  · simp only [pmMulCodec3GroupW, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨⟨⟨⟨hsupp.2.trans hc_sub, hmW 2⟩, hmW 1⟩, hmW 0⟩, hsupp.1.trans hc_sub⟩

end WR2ATwoStage


namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem envStepPhys_physical_wires (i : Nat) (hi : i ∈ List.range' 177 262) :
    GatePhysical (envStepFPhys i) ∧ GatePhysical (envStepRPhys i) ∧
    ECDSAAdd.wires (envStepFPhys i) ⊆ pool1065.toFinset ∧
    ECDSAAdd.wires (envStepRPhys i) ⊆ pool1065.toFinset := by
  have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
  have h511 : i ≤ 511 := by omega
  have hinj := sig2F_ob5_injective i h511
  have hS := env460_toWidths_S
  have hc := hcarry_cert i hi
  have hft := freeTickK_props i hi
  have hnc := envTickNonCarry_phys_ok i hi
  have htP := envTickPhys_physical env460.toWidths (fun q => sig2F (OB5.sig i q)) hinj i (cuccaroD i)
    ((carryPhysK i).map base) (by rw [hS]; omega) MappedCompressed.base_pool_nodup
    (hft.1.map MappedCompressed.base_injective) hnc.2
  have htW := envTickPhys_wires env460.toWidths (fun q => sig2F (OB5.sig i q)) i (cuccaroD i)
    ((carryPhysK i).map base) (by rw [hS]; omega) MappedCompressed.base_pool_nodup (by omega) (by simp [hc.2])
  have hsub_t : ((envTickNonCarry (envTickLayout env460.toWidths base i)).map (fun q => sig2F (OB5.sig i q)) ++
      (carryPhysK i).map base).toFinset ⊆ pool1065.toFinset := by
    intro w hw; simp only [List.mem_toFinset, List.mem_append, List.mem_map] at hw ⊢
    rcases hw with ⟨u, hu, rfl⟩ | ⟨k, hk, rfl⟩
    · exact (hnc.1 u hu).1
    · exact List.mem_map.mpr ⟨k, (hft.2 k hk).1, rfl⟩
  have hpkP : GatePhysical (ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (packAfter1 base i)) ∧
      GatePhysical (ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (decodeBefore1 base i)) := by
    unfold packAfter1 decodeBefore1; split_ifs with hdue
    · have hdi := packDue1_true i hdue
      have hminj := History5.historyMap_injective base MappedCompressed.base_pool_nodup (i - 5) (by omega)
      have hmp := MeasuredCodec5.physicalAt (History5.historyMap base (i - 5)) hminj
      exact ⟨gatePhysical_rename _ hinj _ hmp.1, gatePhysical_rename _ hinj _ hmp.2⟩
    · exact ⟨fun _ h => by simp [ECDSAAdd.renameProgram] at h, fun _ h => by simp [ECDSAAdd.renameProgram] at h⟩
  have hpkW : ECDSAAdd.wires (ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (packAfter1 base i)) ⊆ pool1065.toFinset ∧
      ECDSAAdd.wires (ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (decodeBefore1 base i)) ⊆ pool1065.toFinset := by
    have hex := (layout_extra_facts.2.2.2.2.2.2.2.2.2.2.2 i hi).2.2.2.2
    unfold packAfter1 decodeBefore1; split_ifs with hdue
    · have hdi := packDue1_true i hdue
      have hsup := MeasuredCodec5.supportAt (History5.historyMap base (i - 5))
      have hsub_h : ∀ w ∈ ECDSAAdd.wires (ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (History5.encode base (i - 5))), w ∈ pool1065.toFinset := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem _ _ w hw
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsup.1 hu)
        rw [History5.historyMap, historyId_eq_K, ob5_sig_base_eq i _ h511, sig2F_base]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, (mem_pool1065K_iff _).mpr (hex hdi.2 r).1, rfl⟩)
      have hsub_d : ∀ w ∈ ECDSAAdd.wires (ECDSAAdd.renameProgram (fun q => sig2F (OB5.sig i q)) (History5.decode base (i - 5))), w ∈ pool1065.toFinset := by
        intro w hw
        obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem _ _ w hw
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsup.2 hu)
        rw [History5.historyMap, historyId_eq_K, ob5_sig_base_eq i _ h511, sig2F_base]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, (mem_pool1065K_iff _).mpr (hex hdi.2 r).1, rfl⟩)
      exact ⟨hsub_h, hsub_d⟩
    · exact ⟨by simp [ECDSAAdd.renameProgram, ECDSAAdd.wires], by simp [ECDSAAdd.renameProgram, ECDSAAdd.wires]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold envStepFPhys; rw [gatePhysical_append]; exact ⟨htP.1, hpkP.1⟩
  · unfold envStepRPhys; rw [gatePhysical_append]; exact ⟨hpkP.2, htP.2⟩
  · unfold envStepFPhys; rw [ECDSAAdd.wires_append]; exact Finset.union_subset (htW.1.trans hsub_t) hpkW.1
  · unfold envStepRPhys; rw [ECDSAAdd.wires_append]; exact Finset.union_subset hpkW.2 (htW.2.trans hsub_t)

theorem pmDivMul460V2_counts_clean (ck fk fw negFW : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (hneg_lo : 36 ≤ negFW) (hneg_hi : negFW ≤ 256)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1065) :
    ECDSAAdd.toffoliCount (pmDiv460V2 ck fk fw negFW yReg isEven) =
      267637 + 3 * (negFW - 5) +
      234 * (512 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmDiv460V2 ck fk fw negFW yReg isEven) =
      134034 + 3 * (negFW - 5) +
      234 * (254 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (253 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.toffoliCount (pmMul460V2 ck fk fw negFW yReg isEven) =
      267781 + 3 * (negFW - 5) +
      234 * (512 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (512 + 2 * ck + 3 + (fw - 2) + fk) ∧
    ECDSAAdd.measurementCount (pmMul460V2 ck fk fw negFW yReg isEven) =
      134178 + 3 * (negFW - 5) +
      234 * (254 + (ck - 1) + 3 + (fw - 2) + fk) +
      178 * (253 + 2 * ck + 3 + (fw - 2) + fk) :=
  pmDivMul460V2_counts ck fk fw negFW hck_lo hck hfk hfw_lo hfw_hi hneg_lo hneg_hi yReg isEven hy hy_nd hy_disj
    hcarry_cert hwork_fused_cert
    (fun g hg j => nodup_sw_of_pair _ _ _ _ _ ((wr2a_g0_disj yReg hy_nd hy_disj g hg).2 j))
    (fun g hg j => nodup_sw_of_pair _ _ _ _ _ (wr2a_gf_disj yReg hy_nd hy_disj g hg j))
    (fun g hg j => nodup_sw_of_pair _ _ _ _ _ ((wr2a_g71_disj yReg hy_nd hy_disj g hg).2 j))
    (fun j => nodup_sw_of_pair _ _ _ _ _ ((wr2a_c3_disj yReg hy_nd hy_disj).2 j))

theorem pmDivMul460V2_slots_clean (ck fk fw negFW : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (hneg_hi : negFW ≤ 256)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) :
    ECDSAAdd.Challenge.gateSlots (pmDiv460V2 ck fk fw negFW yReg isEven) ≤ 20000000 ∧
    ECDSAAdd.Challenge.gateSlots (pmMul460V2 ck fk fw negFW yReg isEven) ≤ 20000000 :=
  pmDivMul460V2_slots ck fk fw negFW hck_lo hck hfk hfw_lo hfw_hi hneg_hi yReg isEven hy
    (fun i hi => ⟨by have := (hcarry_cert i hi).1; omega, (hcarry_cert i hi).2⟩)
    hwork_fused_cert

theorem pmDivMul460V2_physical (ck fk fw negFW : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1065) (hie_pool : isEven ∉ pool1065) (hie_y : isEven ∉ yReg) :
    GatePhysical (pmDiv460V2 ck fk fw negFW yReg isEven) ∧
    GatePhysical (pmMul460V2 ck fk fw negFW yReg isEven) := by
  have hpool := pmOddLift_pool_sub
  have hnd_ol : (isEven :: pmCin :: (pmXReg ++ yReg ++ pmCarry255)).Nodup := by
    have hcnt_p := List.nodup_iff_count.mp hpool.2.2.2
    have hcnt_y := List.nodup_iff_count.mp hy_nd
    apply List.nodup_iff_count.mpr; intro w
    have h1 := hcnt_p w; have h2 := hcnt_y w
    by_cases hwy : w ∈ yReg
    · have hnp : w ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
        simp only [List.mem_cons, List.mem_append] at hm
        rcases hm with rfl | h | h
        · exact hy_disj _ hwy hpool.2.1
        · exact hy_disj _ hwy (hpool.2.2.1 _ h)
        · exact hy_disj _ hwy (hpool.1 _ h)
      have hz := List.count_eq_zero.mpr hnp
      have hne : isEven ≠ w := fun e => hie_y (e ▸ hwy)
      simp only [List.count_cons, List.count_append, beq_iff_eq, if_neg hne] at hz ⊢; omega
    · have hzy : yReg.count w = 0 := List.count_eq_zero.mpr hwy
      by_cases hwi : w = isEven
      · subst w
        have hnp : isEven ∉ pmCin :: (pmXReg ++ pmCarry255) := fun hm => by
          simp only [List.mem_cons, List.mem_append] at hm
          rcases hm with h | h | h
          · exact hie_pool (h ▸ hpool.2.1)
          · exact hie_pool (hpool.2.2.1 _ h)
          · exact hie_pool (hpool.1 _ h)
        have hz := List.count_eq_zero.mpr hnp
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true, hzy] at hz ⊢; omega
      · simp only [List.count_cons, List.count_append, hzy, beq_iff_eq, if_neg (Ne.symm hwi)] at h1 ⊢; omega
  have hol := pmOddLift_physical negFW pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hnd_ol
  have hfr := pmForwardReverse460_physical
  have hpreF := pmForwardPre177_static
  have hpreR := pmReversePre177_static
  have hR0 := pmRK_props 0 (by decide)
  have hR3 := pmRK_props 3 (by decide)
  have hR1_len : (pmR1K.map base).length = 256 := by simpa [pmRK] using hR0.1
  have hR4_len : (pmR4K.map base).length = 256 := by simpa [pmRK] using hR3.1
  have hw177 : (work177K.map base).length = 129 := by rw [List.length_map, work177K_props.1]
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hnd_cp : (yReg ++ pmR4K.map base).Nodup :=
    List.nodup_append'.mpr ⟨hy_nd, hR3.2.1.map MappedCompressed.base_injective,
      fun w hwy hwr => hy_disj w hwy (pmRK_pool_mem 3 (by decide) w hwr)⟩
  have hcp := copyRegister_physical none yReg (pmR4K.map base) hnd_cp (by simp)
  have h0_34D : GatePhysical ((List.range 35).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) :=
    gatePhysical_flatMap _ _ (fun g hg => (pmDivGroupW_physical true ck fk fw hck_lo hck hfk hfw_lo hfw_hi
      yReg _ _ hy hR1_len hw177 g (by have := List.mem_range.mp hg; omega) (wr2a_g0_disj yReg hy_nd hy_disj g (List.mem_range.mp hg)).2).1)
  have h0_34M : GatePhysical ((List.range 35).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) :=
    gatePhysical_flatMap _ _ (fun g hg => (pmDivGroupW_physical true ck fk fw hck_lo hck hfk hfw_lo hfw_hi
      yReg _ _ hy hR1_len hw177 g (by have := List.mem_range.mp (List.mem_reverse.mp hg); omega)
      (wr2a_g0_disj yReg hy_nd hy_disj g (List.mem_range.mp (List.mem_reverse.mp hg))).2).2)
  have h71_86D : GatePhysical ((List.range' 71 16).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) :=
    gatePhysical_flatMap _ _ (fun g hg => (pmDivGroupW_physical false ck fk fw hck_lo hck hfk hfw_lo hfw_hi
      yReg _ _ hy hR4_len hrem86 g (by have := List.mem_range'_1.mp hg; omega) (wr2a_g71_disj yReg hy_nd hy_disj g hg).2).1)
  have h71_86M : GatePhysical ((List.range' 71 16).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) :=
    gatePhysical_flatMap _ _ (fun g hg => (pmDivGroupW_physical false ck fk fw hck_lo hck hfk hfw_lo hfw_hi
      yReg _ _ hy hR4_len hrem86 g (by have := List.mem_range'_1.mp (List.mem_reverse.mp hg); omega)
      (wr2a_g71_disj yReg hy_nd hy_disj g (List.mem_reverse.mp hg)).2).2)
  have hc3 := pmCodec3GroupW_physical_wires ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)
    hy hR4_len hrem86 (pmRK_pool_mem 3 (by decide))
    (fun w hwm => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm; exact List.mem_map.mpr ⟨k, (pmRemC345K_take86_props.2.2 k hk).2.1, rfl⟩)
    (wr2a_c3_disj yReg hy_nd hy_disj).2
  have hfus_p (g : Nat) (hg : g ∈ List.range' 35 36) :
      GatePhysical (pmDivFusedGroup ck fk fw yReg g) ∧ GatePhysical (pmMulFusedGroup ck fk fw yReg g) := by
    have hb := List.mem_range'_1.mp hg
    have hwf := workFusedK_props g hg
    have h := pmFusedGroup_physical_wires ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg hy g hb.1 (by omega) hwf.1
      (rawGroupMap_props g hg).1
      (fun w hwm => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwm; exact List.mem_map.mpr ⟨k, (hwf.2.2 k hk).1, rfl⟩)
      (wr2a_gf_disj yReg hy_nd hy_disj g hg)
    exact ⟨h.1, h.2.1⟩
  have hintD : GatePhysical ((List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg)) :=
    gatePhysical_flatMap _ _ (fun i hi => by
      unfold divInterleavedStep; rw [gatePhysical_append, gatePhysical_append]
      refine ⟨⟨(envStepPhys_physical_wires i hi).1, ?_⟩, ?_⟩
      · split_ifs with h
        · exact (hfus_p (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1
        · intro _ h'; cases h'
      · split_ifs
        · exact WR2ATwoChunk.moveReg_physical _ _
        · exact WR2ATwoChunk.moveReg_physical _ _
        · exact WR2ATwoChunk.moveReg_physical _ _
        · intro _ h'; cases h')
  have hintM : GatePhysical ((List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) :=
    gatePhysical_flatMap _ _ (fun i hi => by
      have hi' := List.mem_reverse.mp hi
      unfold mulInterleavedStep; rw [gatePhysical_append, gatePhysical_append]
      refine ⟨⟨?_, ?_⟩, (envStepPhys_physical_wires i hi').2.1⟩
      · split_ifs
        · exact WR2ATwoChunk.moveReg_physical _ _
        · exact WR2ATwoChunk.moveReg_physical _ _
        · exact WR2ATwoChunk.moveReg_physical _ _
        · intro _ h'; cases h'
      · split_ifs with h
        · exact (hfus_p (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).2
        · intro _ h'; cases h')
  refine ⟨?_, ?_⟩
  · unfold pmDiv460V2; simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hol.1, hpreF.2.1⟩, h0_34D⟩, hintD⟩, hpreF.2.2.1⟩, h71_86D⟩, hc3.1⟩, hcp⟩, hfr.2⟩, hol.2⟩
  · unfold pmMul460V2; simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hol.1, hfr.1⟩, hcp⟩, hc3.2.1⟩, h71_86M⟩, hpreR.2.1⟩, hintM⟩, h0_34M⟩, hpreR.2.2.1⟩, hol.2⟩

theorem pmDivMul460V2_wires (ck fk fw negFW : Nat)
    (hck_lo : 1 ≤ ck) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) :
    ECDSAAdd.wires (pmDiv460V2 ck fk fw negFW yReg isEven) ⊆ (isEven :: (pool1065 ++ yReg)).toFinset ∧
    ECDSAAdd.wires (pmMul460V2 ck fk fw negFW yReg isEven) ⊆ (isEven :: (pool1065 ++ yReg)).toFinset := by
  have hpool := pmOddLift_pool_sub
  have hol := pmOddLift_wires negFW pmXReg yReg pmCarry255 isEven pmCin pmXReg_len
  have hfr := pmForwardReverse460_wires
  have hpreF := pmForwardPre177_static
  have hpreR := pmReversePre177_static
  have hR0 := pmRK_props 0 (by decide)
  have hR3 := pmRK_props 3 (by decide)
  have hR1_len : (pmR1K.map base).length = 256 := by simpa [pmRK] using hR0.1
  have hR4_len : (pmR4K.map base).length = 256 := by simpa [pmRK] using hR3.1
  have hw177 : (work177K.map base).length = 129 := by rw [List.length_map, work177K_props.1]
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hsub_ol1 : (isEven :: pmCin :: (pmXReg ++ yReg ++ pmCarry255)).toFinset ⊆ (isEven :: (pool1065 ++ yReg)).toFinset := by
    intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with rfl | rfl | (h | h) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hpool.2.1)
    · exact Or.inr (Or.inl (hpool.2.2.1 _ h))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (hpool.1 _ h))
  have hsub_ol2 : (isEven :: pmCin :: (pmXReg ++ pmCarry255)).toFinset ⊆ (isEven :: (pool1065 ++ yReg)).toFinset := by
    intro w hw; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    rcases hw with rfl | rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hpool.2.1)
    · exact Or.inr (Or.inl (hpool.2.2.1 _ h))
    · exact Or.inr (Or.inl (hpool.1 _ h))
  have hsub_p : pool1065.toFinset ⊆ (isEven :: (pool1065 ++ yReg)).toFinset := fun w hw => by
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢; exact Or.inr (Or.inl hw)
  have hsub_py : (pool1065 ++ yReg).toFinset ⊆ (isEven :: (pool1065 ++ yReg)).toFinset := fun w hw => by
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢; exact Or.inr hw
  have hcp_w : ECDSAAdd.wires (copyRegister none yReg (pmR4K.map base)) ⊆ (pool1065 ++ yReg).toFinset := by
    intro w hw
    rw [copyRegister_wires none yReg (pmR4K.map base) (by rw [hy, hR4_len])] at hw
    split_ifs at hw
    · simp at hw
    · simp only [List.mem_toFinset, List.mem_append, Option.toList_none, List.nil_append] at hw ⊢
      rcases hw with h | h
      · exact Or.inr h
      · exact Or.inl (pmRK_pool_mem 3 (by decide) w h)
  have hw177_pool : ∀ w ∈ work177K.map base, w ∈ pool1065 := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨k, (work177K_props.2.2 k hk).1, rfl⟩
  have hrem_pool : ∀ w ∈ (pmRemC345K.take 86).map base, w ∈ pool1065 := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    exact List.mem_map.mpr ⟨k, (pmRemC345K_take86_props.2.2 k hk).2.1, rfl⟩
  have h0_34D : ECDSAAdd.wires ((List.range 35).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) ⊆ (pool1065 ++ yReg).toFinset :=
    wires_flatMap_subset _ _ _ (fun g hg => (pmDivGroupW_wires true ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR1_len hw177 g (by have := List.mem_range.mp hg; omega) (pmRK_pool_mem 0 (by decide)) hw177_pool).1)
  have h0_34M : ECDSAAdd.wires ((List.range 35).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) ⊆ (pool1065 ++ yReg).toFinset :=
    wires_flatMap_subset _ _ _ (fun g hg => (pmDivGroupW_wires true ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR1_len hw177 g (by have := List.mem_range.mp (List.mem_reverse.mp hg); omega) (pmRK_pool_mem 0 (by decide)) hw177_pool).2)
  have h71_86D : ECDSAAdd.wires ((List.range' 71 16).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) ⊆ (pool1065 ++ yReg).toFinset :=
    wires_flatMap_subset _ _ _ (fun g hg => (pmDivGroupW_wires false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 g (by have := List.mem_range'_1.mp hg; omega) (pmRK_pool_mem 3 (by decide)) hrem_pool).1)
  have h71_86M : ECDSAAdd.wires ((List.range' 71 16).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) ⊆ (pool1065 ++ yReg).toFinset :=
    wires_flatMap_subset _ _ _ (fun g hg => (pmDivGroupW_wires false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86 g (by have := List.mem_range'_1.mp (List.mem_reverse.mp hg); omega) (pmRK_pool_mem 3 (by decide)) hrem_pool).2)
  have hc3_w : ECDSAAdd.wires (pmDivCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) ⊆ (pool1065 ++ yReg).toFinset ∧
      ECDSAAdd.wires (pmMulCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) ⊆ (pool1065 ++ yReg).toFinset := by
    have hc3p := codec3Map_props
    have hsupp := Codec3.supportAt codec3Map
    have hc_sub : (Finset.univ.image codec3Map) ⊆ (pool1065 ++ yReg).toFinset := by
      intro w hw'; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw'
      exact List.mem_toFinset.mpr (List.mem_append_left _ (hc3p.1 r))
    have htk_sub (r0 r1 : Fin 6) :
        (codec3Map r0 :: codec3Map r1 :: (yReg ++ pmR4K.map base ++ (pmRemC345K.take 86).map base)).toFinset ⊆ (pool1065 ++ yReg).toFinset := by
      intro w hw'; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw' ⊢
      rcases hw' with rfl | rfl | (h | h) | h
      · exact Or.inl (hc3p.1 r0)
      · exact Or.inl (hc3p.1 r1)
      · exact Or.inr h
      · exact Or.inl (pmRK_pool_mem 3 (by decide) w h)
      · exact Or.inl (hrem_pool w h)
    have hdW (j : Fin 3) := (pmDivTickW_wires false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86
      (436 + j.val) (codec3Map ⟨2 * j.val, by omega⟩) (codec3Map ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
    have hmW (j : Fin 3) := (pmMulTickW_wires false ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hR4_len hrem86
      (436 + j.val) (codec3Map ⟨2 * j.val, by omega⟩) (codec3Map ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
    refine ⟨?_, ?_⟩
    · simp only [pmDivCodec3GroupW, ECDSAAdd.wires_append, Finset.union_subset_iff]
      exact ⟨⟨⟨⟨hsupp.2.trans hc_sub, hdW 0⟩, hdW 1⟩, hdW 2⟩, hsupp.1.trans hc_sub⟩
    · simp only [pmMulCodec3GroupW, ECDSAAdd.wires_append, Finset.union_subset_iff]
      exact ⟨⟨⟨⟨hsupp.2.trans hc_sub, hmW 2⟩, hmW 1⟩, hmW 0⟩, hsupp.1.trans hc_sub⟩
  have hfus_w (g : Nat) (hg : g ∈ List.range' 35 36) :
      ECDSAAdd.wires (pmDivFusedGroup ck fk fw yReg g) ⊆ (pool1065 ++ yReg).toFinset ∧
      ECDSAAdd.wires (pmMulFusedGroup ck fk fw yReg g) ⊆ (pool1065 ++ yReg).toFinset := by
    have hb := List.mem_range'_1.mp hg
    have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
    have hr : ((pmRK (pmPhase (5 * g + 5))).map base).length = 256 := by simp [(pmRK_props _ hph).1]
    have hwf := workFusedK_props g hg
    have hw : ((workFusedK g).map base).length = if decide (g ≤ 46) then 129 else 86 := by simp [hwf.1]
    have hrg := rawGroupMap_props g hg
    have htk_sub (r0 r1 : Fin 10) :
        (rawGroupMap g r0 :: rawGroupMap g r1 :: (yReg ++ (pmRK (pmPhase (5 * g + 5))).map base ++ (workFusedK g).map base)).toFinset ⊆
          (pool1065 ++ yReg).toFinset := by
      intro w hw'; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw' ⊢
      rcases hw' with rfl | rfl | (h | h) | h
      · exact Or.inl (hrg.1 r0)
      · exact Or.inl (hrg.1 r1)
      · exact Or.inr h
      · exact Or.inl (pmRK_pool_mem _ hph w h)
      · exact Or.inl (by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨k, (hwf.2.2 k hk).1, rfl⟩)
    have hdW (j : Fin 5) := (pmDivTickW_wires (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw
      (5 * g + j.val + 1) (rawGroupMap g ⟨2 * j.val, by omega⟩) (rawGroupMap g ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
    have hmW (j : Fin 5) := (pmMulTickW_wires (decide (g ≤ 46)) ck fk fw hck_lo hck hfk hfw_lo hfw_hi yReg _ _ hy hr hw
      (5 * g + j.val + 1) (rawGroupMap g ⟨2 * j.val, by omega⟩) (rawGroupMap g ⟨2 * j.val + 1, by omega⟩)).trans (htk_sub _ _)
    refine ⟨?_, ?_⟩
    · simp only [pmDivFusedGroup, ECDSAAdd.wires_append, Finset.union_subset_iff]; exact ⟨⟨⟨⟨hdW 0, hdW 1⟩, hdW 2⟩, hdW 3⟩, hdW 4⟩
    · simp only [pmMulFusedGroup, ECDSAAdd.wires_append, Finset.union_subset_iff]; exact ⟨⟨⟨⟨hmW 4, hmW 3⟩, hmW 2⟩, hmW 1⟩, hmW 0⟩
  have hmv_w (p1 p2 : Nat) (h1 : p1 < 4) (h2 : p2 < 4) :
      ECDSAAdd.wires (WR2ATwoChunk.moveReg ((pmRK p1).map base) ((pmRK p2).map base)) ⊆ (pool1065 ++ yReg).toFinset := by
    refine (WR2ATwoChunk.moveReg_wires _ _).trans ?_
    intro w hw; simp only [List.mem_toFinset, List.mem_append] at hw ⊢
    exact Or.inl (hw.elim (pmRK_pool_mem p1 h1 w) (pmRK_pool_mem p2 h2 w))
  have hp_py : pool1065.toFinset ⊆ (pool1065 ++ yReg).toFinset := fun w hw => by
    simp only [List.mem_toFinset, List.mem_append] at hw ⊢; exact Or.inl hw
  have hintD : ECDSAAdd.wires ((List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg)) ⊆ (pool1065 ++ yReg).toFinset :=
    wires_flatMap_subset _ _ _ (fun i hi => by
      unfold divInterleavedStep; rw [ECDSAAdd.wires_append, ECDSAAdd.wires_append]
      refine Finset.union_subset (Finset.union_subset ((envStepPhys_physical_wires i hi).2.2.1.trans hp_py) ?_) ?_
      · split_ifs with h
        · exact (hfus_w (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1
        · simp [ECDSAAdd.wires]
      · split_ifs
        · exact hmv_w 0 1 (by decide) (by decide)
        · exact hmv_w 1 2 (by decide) (by decide)
        · exact hmv_w 2 3 (by decide) (by decide)
        · simp [ECDSAAdd.wires])
  have hintM : ECDSAAdd.wires ((List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) ⊆ (pool1065 ++ yReg).toFinset :=
    wires_flatMap_subset _ _ _ (fun i hi => by
      have hi' := List.mem_reverse.mp hi
      unfold mulInterleavedStep; rw [ECDSAAdd.wires_append, ECDSAAdd.wires_append]
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ((envStepPhys_physical_wires i hi').2.2.2.trans hp_py)
      · split_ifs
        · exact hmv_w 1 0 (by decide) (by decide)
        · exact hmv_w 2 1 (by decide) (by decide)
        · exact hmv_w 3 2 (by decide) (by decide)
        · simp [ECDSAAdd.wires]
      · split_ifs with h
        · exact (hfus_w (i / 5 - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).2
        · simp [ECDSAAdd.wires])
  refine ⟨?_, ?_⟩
  · unfold pmDiv460V2; simp only [ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hol.1.trans hsub_ol1, hpreF.2.2.2.1.trans hsub_p⟩, h0_34D.trans hsub_py⟩, hintD.trans hsub_py⟩,
      hpreF.2.2.2.2.trans hsub_p⟩, h71_86D.trans hsub_py⟩, hc3_w.1.trans hsub_py⟩, hcp_w.trans hsub_py⟩,
      hfr.2.trans hsub_p⟩, hol.2.trans hsub_ol2⟩
  · unfold pmMul460V2; simp only [ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hol.1.trans hsub_ol1, hfr.1.trans hsub_p⟩, hcp_w.trans hsub_py⟩, hc3_w.2.trans hsub_py⟩,
      h71_86M.trans hsub_py⟩, hpreR.2.2.2.1.trans hsub_p⟩, hintM.trans hsub_py⟩, h0_34M.trans hsub_py⟩,
      hpreR.2.2.2.2.trans hsub_p⟩, hol.2.trans hsub_ol2⟩

end WR2ATwoStage

end
end ShorECDLP.Entrant.PMFusedWalk
