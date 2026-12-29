import ShorECDLP.Submission.Entrant.WR2AEnvCoupled
import ShorECDLP.Submission.Entrant.WR2ATicks
import ShorECDLP.Submission.Entrant.WR2AStatic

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
attribute [local irreducible] Nat.iterate NativeFirstDirect.forward NativeFirstKnown.inverse
  pmForwardHSegs pmReverseHSegs envForwardOB5 envReverseOB5

private theorem renameProgram_append_local (f : Wire → Wire) (p q : Program) :
    ECDSAAdd.renameProgram f (p ++ q) = ECDSAAdd.renameProgram f p ++ ECDSAAdd.renameProgram f q :=
  List.map_append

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
WR 2A Part 12d: Complete Zero-`sorry` Group Correctness Lemmas:
- `pmDivFusedGroup_correct` & `pmMulFusedGroup_correct` (`g = 35..70`, raw history, ZERO codec!)
- `pmDivGroupW_correct` & `pmMulGroupW_correct` (`g = 0..34` and `g = 71..86`)
- `pmDivCodec3GroupW_correct` & `pmMulCodec3GroupW_correct` (`t = 436..438`)
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

theorem split_run (p q : Program) (r : List Bool) (st : State) :
    ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) :=
  ⟨_, _, ECDSAAdd.run_append p q r st⟩

/-- Fused 5-tick forward division group (`35 ≤ g ≤ 70`): reads all 10 raw history bits directly at `rawGroupMap g`! -/
theorem pmDivFusedGroup_correct (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalkV2 ck fk fw x κ)
    (g : Nat) (hg_lo : 35 ≤ g) (hg_hi : g ≤ 70)
    (hw_len : (workFusedK g).length = if g ≤ 46 then 129 else 86)
    (hnd_pair : ∀ j : Fin 5,
      (rawGroupMap g ⟨2 * j.val, by omega⟩ :: rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ::
        (yReg ++ (pmRK (pmPhase (5 * g + 5))).map base ++ (workFusedK g).map base)).Nodup)
    (s : State) (m : List Bool)
    (hbits : ∀ j : Fin 5,
      s.basis (rawGroupMap g ⟨2 * j.val, by omega⟩) =
        (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      s.basis (rawGroupMap g ⟨2 * j.val + 1, by omega⟩) =
        (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hwork0 : ∀ w ∈ (workFusedK g).map base, s.basis w = false)
    (hpay : let z := ECDSAAdd.SkywalkNat.step^[5 * g + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue ((pmRK (pmPhase (5 * g + 5))).map base) s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let rReg := (pmRK (pmPhase (5 * g + 5))).map base
    let res := ECDSAAdd.run (pmDivFusedGroup ck fk fw yReg g) m s
    let z' := ECDSAAdd.SkywalkNat.step^[5 * (g + 1) + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
  set rReg := (pmRK (pmPhase (5 * g + 5))).map base
  set work := (workFusedK g).map base
  set use2 := decide (g ≤ 46)
  have hr : rReg.length = 256 := by simp [rReg, (pmRK_props _ hph).1]
  have hw : work.length = if use2 then 129 else 86 := by simp [work, use2, hw_len]
  have hdisj_ry (j : Fin 5) :
      rawGroupMap g ⟨2 * j.val, by omega⟩ ∉ rReg ∧ rawGroupMap g ⟨2 * j.val, by omega⟩ ∉ yReg ∧
      rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ∉ rReg ∧ rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ∉ yReg := by
    have hcnt := List.nodup_iff_count.mp (hnd_pair j)
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val + 1, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val + 1, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
  have hw_nry : ∀ w ∈ work, w ∉ rReg ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hnd_pair 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  have huse (j : Fin 5) : use2 = decide (5 * g + j.val + 1 ≤ 235) := by
    dsimp only [use2]; by_cases h46 : g ≤ 46 <;> simp [h46, show (5 * g + j.val + 1 ≤ 235) ↔ g ≤ 46 by omega]
  let body : Program :=
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9)
  have hdef : pmDivFusedGroup ck fk fw yReg g = body := by
    unfold pmDivFusedGroup; dsimp only [body, rReg, work, use2]
  dsimp only; rw [hdef]; dsimp only [body]
  obtain ⟨m03, m4, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨m02, m3, h'⟩ := split_run _ _ m03 s; rw [h']; clear h'
  obtain ⟨m01, m2, h'⟩ := split_run _ _ m02 s; rw [h']; clear h'
  obtain ⟨m0, m1, h'⟩ := split_run _ _ m01 s; rw [h']; clear h'
  obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1)) m0 s = u := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3)) m1 s1 = u := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5)) m2 s2 = u := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7)) m3 s3 = u := ⟨_, rfl⟩
  rw [hs1, hs2, hs3, hs4]
  have ht0 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 1) (by omega) (by omega) (huse 0) (rawGroupMap g 0) (rawGroupMap g 1) (hnd_pair 0) (by omega) s m0 (hbits 0).1 (hbits 0).2 hwork0 hpay
  rw [hs1] at ht0
  have hfr1 := ht0.2.1
  have ht1 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 2) (by omega) (by omega) (huse 1) (rawGroupMap g 2) (rawGroupMap g 3) (hnd_pair 1) (by omega) s1 m1
    ((hfr1 _ (hdisj_ry 1).1 (hdisj_ry 1).2.1).trans (hbits 1).1)
    ((hfr1 _ (hdisj_ry 1).2.2.1 (hdisj_ry 1).2.2.2).trans (hbits 1).2)
    (fun w hwm => (hfr1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht0.2.2.1, ht0.2.2.2⟩
  rw [hs2] at ht1
  have hfr2 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s2.basis q = s.basis q := (ht1.2.1 q hr' hy').trans (hfr1 q hr' hy')
  have ht2 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 3) (by omega) (by omega) (huse 2) (rawGroupMap g 4) (rawGroupMap g 5) (hnd_pair 2) (by omega) s2 m2
    ((hfr2 _ (hdisj_ry 2).1 (hdisj_ry 2).2.1).trans (hbits 2).1)
    ((hfr2 _ (hdisj_ry 2).2.2.1 (hdisj_ry 2).2.2.2).trans (hbits 2).2)
    (fun w hwm => (hfr2 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht1.2.2.1, ht1.2.2.2⟩
  rw [hs3] at ht2
  have hfr3 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s3.basis q = s.basis q := (ht2.2.1 q hr' hy').trans (hfr2 q hr' hy')
  have ht3 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 4) (by omega) (by omega) (huse 3) (rawGroupMap g 6) (rawGroupMap g 7) (hnd_pair 3) (by omega) s3 m3
    ((hfr3 _ (hdisj_ry 3).1 (hdisj_ry 3).2.1).trans (hbits 3).1)
    ((hfr3 _ (hdisj_ry 3).2.2.1 (hdisj_ry 3).2.2.2).trans (hbits 3).2)
    (fun w hwm => (hfr3 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht2.2.2.1, ht2.2.2.2⟩
  rw [hs4] at ht3
  have hfr4 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s4.basis q = s.basis q := (ht3.2.1 q hr' hy').trans (hfr3 q hr' hy')
  have ht4 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 5) (by omega) (by omega) (huse 4) (rawGroupMap g 8) (rawGroupMap g 9) (hnd_pair 4) (by omega) s4 m4
    ((hfr4 _ (hdisj_ry 4).1 (hdisj_ry 4).2.1).trans (hbits 4).1)
    ((hfr4 _ (hdisj_ry 4).2.2.1 (hdisj_ry 4).2.2.2).trans (hbits 4).2)
    (fun w hwm => (hfr4 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht3.2.2.1, ht3.2.2.2⟩
  have heq5 : 5 * (g + 1) + 1 = 5 * g + 5 + 1 := by omega
  refine ⟨ht4.1.trans (ht3.1.trans (ht2.1.trans (ht1.1.trans ht0.1))),
    fun q hr' hy' => (ht4.2.1 q hr' hy').trans (hfr4 q hr' hy'),
    heq5 ▸ ht4.2.2.1, heq5 ▸ ht4.2.2.2⟩

/-- Fused 5-tick reverse multiplication group (`35 ≤ g ≤ 70`): reads all 10 raw history bits directly at `rawGroupMap g`! -/
theorem pmMulFusedGroup_correct (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalkV2 ck fk fw x κ)
    (g : Nat) (hg_lo : 35 ≤ g) (hg_hi : g ≤ 70)
    (hw_len : (workFusedK g).length = if g ≤ 46 then 129 else 86)
    (hnd_pair : ∀ j : Fin 5,
      (rawGroupMap g ⟨2 * j.val, by omega⟩ :: rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ::
        (yReg ++ (pmRK (pmPhase (5 * g + 5))).map base ++ (workFusedK g).map base)).Nodup)
    (s : State) (m : List Bool)
    (hbits : ∀ j : Fin 5,
      s.basis (rawGroupMap g ⟨2 * j.val, by omega⟩) =
        (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      s.basis (rawGroupMap g ⟨2 * j.val + 1, by omega⟩) =
        (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hwork0 : ∀ w ∈ (workFusedK g).map base, s.basis w = false)
    (hpay : let z' := ECDSAAdd.SkywalkNat.step^[5 * (g + 1) + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue ((pmRK (pmPhase (5 * g + 5))).map base) s.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z'.u z'.v κ).2.val) :
    let rReg := (pmRK (pmPhase (5 * g + 5))).map base
    let res := ECDSAAdd.run (pmMulFusedGroup ck fk fw yReg g) m s
    let z := ECDSAAdd.SkywalkNat.step^[5 * g + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
  have hph : pmPhase (5 * g + 5) < 4 := by unfold pmPhase; split_ifs <;> omega
  set rReg := (pmRK (pmPhase (5 * g + 5))).map base
  set work := (workFusedK g).map base
  set use2 := decide (g ≤ 46)
  have hr : rReg.length = 256 := by simp [rReg, (pmRK_props _ hph).1]
  have hw : work.length = if use2 then 129 else 86 := by simp [work, use2, hw_len]
  have hdisj_ry (j : Fin 5) :
      rawGroupMap g ⟨2 * j.val, by omega⟩ ∉ rReg ∧ rawGroupMap g ⟨2 * j.val, by omega⟩ ∉ yReg ∧
      rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ∉ rReg ∧ rawGroupMap g ⟨2 * j.val + 1, by omega⟩ ∉ yReg := by
    have hcnt := List.nodup_iff_count.mp (hnd_pair j)
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val + 1, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
    · have := List.count_pos_iff.mpr hm; have h1 := hcnt (rawGroupMap g ⟨2 * j.val + 1, by omega⟩); simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1; omega
  have hw_nry : ∀ w ∈ work, w ∉ rReg ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hnd_pair 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  have huse (j : Fin 5) : use2 = decide (5 * g + j.val + 1 ≤ 235) := by
    dsimp only [use2]; by_cases h46 : g ≤ 46 <;> simp [h46, show (5 * g + j.val + 1 ≤ 235) ↔ g ≤ 46 by omega]
  let body : Program :=
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 1) (rawGroupMap g 0) (rawGroupMap g 1)
  have hdef : pmMulFusedGroup ck fk fw yReg g = body := by
    unfold pmMulFusedGroup; dsimp only [body, rReg, work, use2]
  dsimp only; rw [hdef]; dsimp only [body]
  obtain ⟨m41, m0, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨m42, m1, h'⟩ := split_run _ _ m41 s; rw [h']; clear h'
  obtain ⟨m43, m2, h'⟩ := split_run _ _ m42 s; rw [h']; clear h'
  obtain ⟨m4, m3, h'⟩ := split_run _ _ m43 s; rw [h']; clear h'
  obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 5) (rawGroupMap g 8) (rawGroupMap g 9)) m4 s = u := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 4) (rawGroupMap g 6) (rawGroupMap g 7)) m3 s4 = u := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 3) (rawGroupMap g 4) (rawGroupMap g 5)) m2 s3 = u := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 2) (rawGroupMap g 2) (rawGroupMap g 3)) m1 s2 = u := ⟨_, rfl⟩
  rw [hs4, hs3, hs2, hs1]
  have heq5 : 5 * (g + 1) + 1 = 5 * g + 5 + 1 := by omega
  have ht4 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 5) (by omega) (by omega) (huse 4) (rawGroupMap g 8) (rawGroupMap g 9) (hnd_pair 4) (by omega) s m4 (hbits 4).1 (hbits 4).2 hwork0 (by rw [← heq5]; exact hpay)
  rw [hs4] at ht4
  have hfr4 := ht4.2.1
  have ht3 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 4) (by omega) (by omega) (huse 3) (rawGroupMap g 6) (rawGroupMap g 7) (hnd_pair 3) (by omega) s4 m3
    ((hfr4 _ (hdisj_ry 3).1 (hdisj_ry 3).2.1).trans (hbits 3).1)
    ((hfr4 _ (hdisj_ry 3).2.2.1 (hdisj_ry 3).2.2.2).trans (hbits 3).2)
    (fun w hwm => (hfr4 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht4.2.2.1, ht4.2.2.2⟩
  rw [hs3] at ht3
  have hfr3 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s3.basis q = s.basis q := (ht3.2.1 q hr' hy').trans (hfr4 q hr' hy')
  have ht2 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 3) (by omega) (by omega) (huse 2) (rawGroupMap g 4) (rawGroupMap g 5) (hnd_pair 2) (by omega) s3 m2
    ((hfr3 _ (hdisj_ry 2).1 (hdisj_ry 2).2.1).trans (hbits 2).1)
    ((hfr3 _ (hdisj_ry 2).2.2.1 (hdisj_ry 2).2.2.2).trans (hbits 2).2)
    (fun w hwm => (hfr3 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht3.2.2.1, ht3.2.2.2⟩
  rw [hs2] at ht2
  have hfr2 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s2.basis q = s.basis q := (ht2.2.1 q hr' hy').trans (hfr3 q hr' hy')
  have ht1 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 2) (by omega) (by omega) (huse 1) (rawGroupMap g 2) (rawGroupMap g 3) (hnd_pair 1) (by omega) s2 m1
    ((hfr2 _ (hdisj_ry 1).1 (hdisj_ry 1).2.1).trans (hbits 1).1)
    ((hfr2 _ (hdisj_ry 1).2.2.1 (hdisj_ry 1).2.2.2).trans (hbits 1).2)
    (fun w hwm => (hfr2 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht2.2.2.1, ht2.2.2.2⟩
  rw [hs1] at ht1
  have hfr1 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s1.basis q = s.basis q := (ht1.2.1 q hr' hy').trans (hfr2 q hr' hy')
  have ht0 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
    (5 * g + 1) (by omega) (by omega) (huse 0) (rawGroupMap g 0) (rawGroupMap g 1) (hnd_pair 0) (by omega) s1 m0
    ((hfr1 _ (hdisj_ry 0).1 (hdisj_ry 0).2.1).trans (hbits 0).1)
    ((hfr1 _ (hdisj_ry 0).2.2.1 (hdisj_ry 0).2.2.2).trans (hbits 0).2)
    (fun w hwm => (hfr1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm)) ⟨ht1.2.2.1, ht1.2.2.2⟩
  refine ⟨ht0.1.trans (ht1.1.trans (ht2.1.trans (ht3.1.trans ht4.1))),
    fun q hr' hy' => (ht0.2.1 q hr' hy').trans (hfr1 q hr' hy'), ht0.2.2.1, ht0.2.2.2⟩

end WR2ATwoStage

/-!
WR 2A Part 12e: Complete Zero-`sorry` Codec-Wrapped Group Correctness Lemmas:
- `pmDivGroupW_correct` & `pmMulGroupW_correct` (`g < 35` with `use2 = true` and `71 ≤ g < 87` with `use2 = false`)
- `pmDivCodec3GroupW_correct` & `pmMulCodec3GroupW_correct` (`t = 436..438`)
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic

theorem pmDivGroupW_correct (use2 : Bool) (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalkV2 ck fk fw x κ)
    (g : Nat) (hg : g < 87) (huse2 : ∀ j : Fin 5, use2 = decide (5 * g + j.val + 1 ≤ 235))
    (hnd_pair : ∀ j : Fin 5,
      (groupMap g ⟨2 * j.val, by omega⟩ :: groupMap g ⟨2 * j.val + 1, by omega⟩ :: (yReg ++ rReg ++ work)).Nodup)
    (hdisj_gm_all : ∀ r : Fin 10, groupMap g r ∉ rReg ∧ groupMap g r ∉ yReg ∧ groupMap g r ∉ work)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : MeasuredCodec5.legalAt (History5.historyMap base (5 * g + 1)) rawCl.basis)
    (henc : ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis
          (History5.historyMap base (5 * g + 1) r))
    (hd0 : s.basis pmDec0 = false) (hd1 : s.basis pmDec1 = false)
    (hwork0 : ∀ w ∈ work, s.basis w = false)
    (hpay : let z := ECDSAAdd.SkywalkNat.step^[5 * g + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue rReg s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let res := ECDSAAdd.run (pmDivGroupW use2 ck fk fw yReg rReg work g) m s
    let z' := ECDSAAdd.SkywalkNat.step^[5 * (g + 1) + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  let body : Program :=
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 1) (groupMap g 0) (groupMap g 1) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 2) (groupMap g 2) (groupMap g 3) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 3) (groupMap g 4) (groupMap g 5) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 4) (groupMap g 6) (groupMap g 7) ++
    pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 5) (groupMap g 8) (groupMap g 9)
  have hdef : pmDivGroupW use2 ck fk fw yReg rReg work g =
      MeasuredCodec5.decodeAt (groupMap g) ++ body ++ MeasuredCodec5.encodeAt (groupMap g) := by
    unfold pmDivGroupW; dsimp only [body]; simp only [List.append_assoc]
  dsimp only; rw [hdef]
  obtain ⟨mDB, mE, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨mD, mB, h'⟩ := split_run _ _ mDB s; rw [h']; clear h'
  have hw_nry : ∀ w ∈ work, w ∉ rReg ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hnd_pair 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  have hbody_step (st : State)
      (hgm : ∀ r : Fin 10, st.basis (groupMap g r) = rawCl.basis (History5.historyMap base (5 * g + 1) r))
      (hout : ∀ q, (∀ r : Fin 10, q ≠ groupMap g r) → st.basis q = s.basis q) :
      let sMid := ECDSAAdd.run body mB st
      let z' := ECDSAAdd.SkywalkNat.step^[5 * (g + 1) + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      sMid.phase = st.phase ∧
      (∀ q, q ∉ rReg → q ∉ yReg → sMid.basis q = st.basis q) ∧
      ECDSAAdd.regValue rReg sMid.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
      ECDSAAdd.regValue yReg sMid.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
    have hst_r : ECDSAAdd.regValue rReg st.basis = ECDSAAdd.regValue rReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hout q (fun r hr => (hdisj_gm_all r).1 (hr ▸ hq)))
    have hst_y : ECDSAAdd.regValue yReg st.basis = ECDSAAdd.regValue yReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hout q (fun r hr => (hdisj_gm_all r).2.1 (hr ▸ hq)))
    have hst_w : ∀ w ∈ work, st.basis w = false := fun w hwm =>
      (hout w (fun r hr => (hdisj_gm_all r).2.2 (hr ▸ hwm))).trans (hwork0 w hwm)
    have hbits (j : Fin 5) :
        st.basis (groupMap g ⟨2 * j.val, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
        st.basis (groupMap g ⟨2 * j.val + 1, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
      rw [hgm _, hgm _, History5.historyMap, History5.historyMap]
      have h1 : History5.historyId (5 * g + 1) ⟨2 * j.val, by omega⟩ = 5 * g + j.val + 1 := by
        unfold History5.historyId; simp; omega
      have h2 : History5.historyId (5 * g + 1) ⟨2 * j.val + 1, by omega⟩ = 1028 + (5 * g + j.val + 1) := by
        unfold History5.historyId; simp [show ¬((2 * j.val + 1) % 2 = 0) by omega]; omega
      rw [h1, h2]; exact hraw_g (5 * g + j.val + 1) (by omega)
    dsimp only [body]
    obtain ⟨m03, m4, h'⟩ := split_run _ _ mB st; rw [h']; clear h'
    obtain ⟨m02, m3, h'⟩ := split_run _ _ m03 st; rw [h']; clear h'
    obtain ⟨m01, m2, h'⟩ := split_run _ _ m02 st; rw [h']; clear h'
    obtain ⟨m0, m1, h'⟩ := split_run _ _ m01 st; rw [h']; clear h'
    obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 1) (groupMap g 0) (groupMap g 1)) m0 st = u := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 2) (groupMap g 2) (groupMap g 3)) m1 s1 = u := ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 3) (groupMap g 4) (groupMap g 5)) m2 s2 = u := ⟨_, rfl⟩
    obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run (pmDivTickW use2 ck fk fw yReg rReg work (5 * g + 4) (groupMap g 6) (groupMap g 7)) m3 s3 = u := ⟨_, rfl⟩
    rw [hs1, hs2, hs3, hs4]
    have ht0 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 1) (by omega) (by omega) (huse2 0) (groupMap g 0) (groupMap g 1) (hnd_pair 0) (by omega) st m0 (hbits 0).1 (hbits 0).2 hst_w (by rw [hst_r, hst_y]; exact hpay)
    rw [hs1] at ht0
    have hfr1 := ht0.2.1
    have ht1 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 2) (by omega) (by omega) (huse2 1) (groupMap g 2) (groupMap g 3) (hnd_pair 1) (by omega) s1 m1
      ((hfr1 _ (hdisj_gm_all 2).1 (hdisj_gm_all 2).2.1).trans (hbits 1).1)
      ((hfr1 _ (hdisj_gm_all 3).1 (hdisj_gm_all 3).2.1).trans (hbits 1).2)
      (fun w hwm => (hfr1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht0.2.2.1, ht0.2.2.2⟩
    rw [hs2] at ht1
    have hfr2 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s2.basis q = st.basis q := (ht1.2.1 q hr' hy').trans (hfr1 q hr' hy')
    have ht2 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 3) (by omega) (by omega) (huse2 2) (groupMap g 4) (groupMap g 5) (hnd_pair 2) (by omega) s2 m2
      ((hfr2 _ (hdisj_gm_all 4).1 (hdisj_gm_all 4).2.1).trans (hbits 2).1)
      ((hfr2 _ (hdisj_gm_all 5).1 (hdisj_gm_all 5).2.1).trans (hbits 2).2)
      (fun w hwm => (hfr2 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht1.2.2.1, ht1.2.2.2⟩
    rw [hs3] at ht2
    have hfr3 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s3.basis q = st.basis q := (ht2.2.1 q hr' hy').trans (hfr2 q hr' hy')
    have ht3 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 4) (by omega) (by omega) (huse2 3) (groupMap g 6) (groupMap g 7) (hnd_pair 3) (by omega) s3 m3
      ((hfr3 _ (hdisj_gm_all 6).1 (hdisj_gm_all 6).2.1).trans (hbits 3).1)
      ((hfr3 _ (hdisj_gm_all 7).1 (hdisj_gm_all 7).2.1).trans (hbits 3).2)
      (fun w hwm => (hfr3 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht2.2.2.1, ht2.2.2.2⟩
    rw [hs4] at ht3
    have hfr4 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s4.basis q = st.basis q := (ht3.2.1 q hr' hy').trans (hfr3 q hr' hy')
    have ht4 := pmDivTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 5) (by omega) (by omega) (huse2 4) (groupMap g 8) (groupMap g 9) (hnd_pair 4) (by omega) s4 m4
      ((hfr4 _ (hdisj_gm_all 8).1 (hdisj_gm_all 8).2.1).trans (hbits 4).1)
      ((hfr4 _ (hdisj_gm_all 9).1 (hdisj_gm_all 9).2.1).trans (hbits 4).2)
      (fun w hwm => (hfr4 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht3.2.2.1, ht3.2.2.2⟩
    have heq5 : 5 * (g + 1) + 1 = 5 * g + 5 + 1 := by omega
    refine ⟨ht4.1.trans (ht3.1.trans (ht2.1.trans (ht1.1.trans ht0.1))),
      fun q hr' hy' => (ht4.2.1 q hr' hy').trans (hfr4 q hr' hy'),
      heq5 ▸ ht4.2.2.1, heq5 ▸ ht4.2.2.2⟩
  have hde := group_decode_body_encode g hg rawCl s body mD mB mE hleg henc hd0 hd1
    (fun st hgm hout => by
      have hb := hbody_step st hgm hout
      exact ⟨hb.1, fun r => hb.2.1 _ (hdisj_gm_all r).1 (hdisj_gm_all r).2.1⟩)
  set sRaw : State := ⟨s.phase, fun q =>
    if h : ∃ r : Fin 10, groupMap g r = q then rawCl.basis (History5.historyMap base (5 * g + 1) (Classical.choose h)) else s.basis q⟩
  have hb_raw := hbody_step sRaw (fun r => by
    have hex : ∃ r' : Fin 10, groupMap g r' = groupMap g r := ⟨r, rfl⟩
    simp only [sRaw, dif_pos hex]; rw [(groupMap_props g hg).2.2.1 (Classical.choose_spec hex)])
    (fun q hq => by have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hq r hr.symm; simp only [sRaw, dif_neg hn])
  refine ⟨hde.1, fun q hqr hqy => ?_, ?_, ?_⟩
  · by_cases hex : ∃ r : Fin 10, groupMap g r = q
    · obtain ⟨r, rfl⟩ := hex; exact hde.2.1 r
    · have hne : ∀ r : Fin 10, q ≠ groupMap g r := fun r hr => hex ⟨r, hr.symm⟩
      rw [hde.2.2 q hne, hb_raw.2.1 q hqr hqy]
      have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hne r hr.symm
      simp only [sRaw, dif_neg hn]
  · rw [ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_gm_all r).1 (hr ▸ hq)))]
    exact hb_raw.2.2.1
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_gm_all r).2.1 (hr ▸ hq)))]
    exact hb_raw.2.2.2

theorem pmMulGroupW_correct (use2 : Bool) (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256)
    (hw : work.length = if use2 then 129 else 86)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalkV2 ck fk fw x κ)
    (g : Nat) (hg : g < 87) (huse2 : ∀ j : Fin 5, use2 = decide (5 * g + j.val + 1 ≤ 235))
    (hnd_pair : ∀ j : Fin 5,
      (groupMap g ⟨2 * j.val, by omega⟩ :: groupMap g ⟨2 * j.val + 1, by omega⟩ :: (yReg ++ rReg ++ work)).Nodup)
    (hdisj_gm_all : ∀ r : Fin 10, groupMap g r ∉ rReg ∧ groupMap g r ∉ yReg ∧ groupMap g r ∉ work)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : MeasuredCodec5.legalAt (History5.historyMap base (5 * g + 1)) rawCl.basis)
    (henc : ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis
          (History5.historyMap base (5 * g + 1) r))
    (hd0 : s.basis pmDec0 = false) (hd1 : s.basis pmDec1 = false)
    (hwork0 : ∀ w ∈ work, s.basis w = false)
    (hpay : let z' := ECDSAAdd.SkywalkNat.step^[5 * (g + 1) + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue rReg s.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z'.u z'.v κ).2.val) :
    let res := ECDSAAdd.run (pmMulGroupW use2 ck fk fw yReg rReg work g) m s
    let z := ECDSAAdd.SkywalkNat.step^[5 * g + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
  let body : Program :=
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 5) (groupMap g 8) (groupMap g 9) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 4) (groupMap g 6) (groupMap g 7) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 3) (groupMap g 4) (groupMap g 5) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 2) (groupMap g 2) (groupMap g 3) ++
    pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 1) (groupMap g 0) (groupMap g 1)
  have hdef : pmMulGroupW use2 ck fk fw yReg rReg work g =
      MeasuredCodec5.decodeAt (groupMap g) ++ body ++ MeasuredCodec5.encodeAt (groupMap g) := by
    unfold pmMulGroupW; dsimp only [body]; simp only [List.append_assoc]
  dsimp only; rw [hdef]
  obtain ⟨mDB, mE, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨mD, mB, h'⟩ := split_run _ _ mDB s; rw [h']; clear h'
  have hw_nry : ∀ w ∈ work, w ∉ rReg ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hnd_pair 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  have hbody_step (st : State)
      (hgm : ∀ r : Fin 10, st.basis (groupMap g r) = rawCl.basis (History5.historyMap base (5 * g + 1) r))
      (hout : ∀ q, (∀ r : Fin 10, q ≠ groupMap g r) → st.basis q = s.basis q) :
      let sMid := ECDSAAdd.run body mB st
      let z := ECDSAAdd.SkywalkNat.step^[5 * g + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      sMid.phase = st.phase ∧
      (∀ q, q ∉ rReg → q ∉ yReg → sMid.basis q = st.basis q) ∧
      ECDSAAdd.regValue rReg sMid.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg sMid.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
    have hst_r : ECDSAAdd.regValue rReg st.basis = ECDSAAdd.regValue rReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hout q (fun r hr => (hdisj_gm_all r).1 (hr ▸ hq)))
    have hst_y : ECDSAAdd.regValue yReg st.basis = ECDSAAdd.regValue yReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hout q (fun r hr => (hdisj_gm_all r).2.1 (hr ▸ hq)))
    have hst_w : ∀ w ∈ work, st.basis w = false := fun w hwm =>
      (hout w (fun r hr => (hdisj_gm_all r).2.2 (hr ▸ hwm))).trans (hwork0 w hwm)
    have hbits (j : Fin 5) :
        st.basis (groupMap g ⟨2 * j.val, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
        st.basis (groupMap g ⟨2 * j.val + 1, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
      rw [hgm _, hgm _, History5.historyMap, History5.historyMap]
      have h1 : History5.historyId (5 * g + 1) ⟨2 * j.val, by omega⟩ = 5 * g + j.val + 1 := by
        unfold History5.historyId; simp; omega
      have h2 : History5.historyId (5 * g + 1) ⟨2 * j.val + 1, by omega⟩ = 1028 + (5 * g + j.val + 1) := by
        unfold History5.historyId; simp [show ¬((2 * j.val + 1) % 2 = 0) by omega]; omega
      rw [h1, h2]; exact hraw_g (5 * g + j.val + 1) (by omega)
    dsimp only [body]
    obtain ⟨m41, m0, h'⟩ := split_run _ _ mB st; rw [h']; clear h'
    obtain ⟨m42, m1, h'⟩ := split_run _ _ m41 st; rw [h']; clear h'
    obtain ⟨m43, m2, h'⟩ := split_run _ _ m42 st; rw [h']; clear h'
    obtain ⟨m4, m3, h'⟩ := split_run _ _ m43 st; rw [h']; clear h'
    obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 5) (groupMap g 8) (groupMap g 9)) m4 st = u := ⟨_, rfl⟩
    obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 4) (groupMap g 6) (groupMap g 7)) m3 s4 = u := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 3) (groupMap g 4) (groupMap g 5)) m2 s3 = u := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmMulTickW use2 ck fk fw yReg rReg work (5 * g + 2) (groupMap g 2) (groupMap g 3)) m1 s2 = u := ⟨_, rfl⟩
    rw [hs4, hs3, hs2, hs1]
    have heq5 : 5 * (g + 1) + 1 = 5 * g + 5 + 1 := by omega
    have ht4 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 5) (by omega) (by omega) (huse2 4) (groupMap g 8) (groupMap g 9) (hnd_pair 4) (by omega) st m4 (hbits 4).1 (hbits 4).2 hst_w
      (by rw [hst_r, hst_y, ← heq5]; exact hpay)
    rw [hs4] at ht4
    have hfr4 := ht4.2.1
    have ht3 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 4) (by omega) (by omega) (huse2 3) (groupMap g 6) (groupMap g 7) (hnd_pair 3) (by omega) s4 m3
      ((hfr4 _ (hdisj_gm_all 6).1 (hdisj_gm_all 6).2.1).trans (hbits 3).1)
      ((hfr4 _ (hdisj_gm_all 7).1 (hdisj_gm_all 7).2.1).trans (hbits 3).2)
      (fun w hwm => (hfr4 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht4.2.2.1, ht4.2.2.2⟩
    rw [hs3] at ht3
    have hfr3 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s3.basis q = st.basis q := (ht3.2.1 q hr' hy').trans (hfr4 q hr' hy')
    have ht2 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 3) (by omega) (by omega) (huse2 2) (groupMap g 4) (groupMap g 5) (hnd_pair 2) (by omega) s3 m2
      ((hfr3 _ (hdisj_gm_all 4).1 (hdisj_gm_all 4).2.1).trans (hbits 2).1)
      ((hfr3 _ (hdisj_gm_all 5).1 (hdisj_gm_all 5).2.1).trans (hbits 2).2)
      (fun w hwm => (hfr3 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht3.2.2.1, ht3.2.2.2⟩
    rw [hs2] at ht2
    have hfr2 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s2.basis q = st.basis q := (ht2.2.1 q hr' hy').trans (hfr3 q hr' hy')
    have ht1 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 2) (by omega) (by omega) (huse2 1) (groupMap g 2) (groupMap g 3) (hnd_pair 1) (by omega) s2 m1
      ((hfr2 _ (hdisj_gm_all 2).1 (hdisj_gm_all 2).2.1).trans (hbits 1).1)
      ((hfr2 _ (hdisj_gm_all 3).1 (hdisj_gm_all 3).2.1).trans (hbits 1).2)
      (fun w hwm => (hfr2 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht2.2.2.1, ht2.2.2.2⟩
    rw [hs1] at ht1
    have hfr1 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s1.basis q = st.basis q := (ht1.2.1 q hr' hy').trans (hfr2 q hr' hy')
    have ht0 := pmMulTickW_correct use2 ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      (5 * g + 1) (by omega) (by omega) (huse2 0) (groupMap g 0) (groupMap g 1) (hnd_pair 0) (by omega) s1 m0
      ((hfr1 _ (hdisj_gm_all 0).1 (hdisj_gm_all 0).2.1).trans (hbits 0).1)
      ((hfr1 _ (hdisj_gm_all 1).1 (hdisj_gm_all 1).2.1).trans (hbits 0).2)
      (fun w hwm => (hfr1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht1.2.2.1, ht1.2.2.2⟩
    refine ⟨ht0.1.trans (ht1.1.trans (ht2.1.trans (ht3.1.trans ht4.1))),
      fun q hr' hy' => (ht0.2.1 q hr' hy').trans (hfr1 q hr' hy'), ht0.2.2.1, ht0.2.2.2⟩
  have hde := group_decode_body_encode g hg rawCl s body mD mB mE hleg henc hd0 hd1
    (fun st hgm hout => by
      have hb := hbody_step st hgm hout
      exact ⟨hb.1, fun r => hb.2.1 _ (hdisj_gm_all r).1 (hdisj_gm_all r).2.1⟩)
  set sRaw : State := ⟨s.phase, fun q =>
    if h : ∃ r : Fin 10, groupMap g r = q then rawCl.basis (History5.historyMap base (5 * g + 1) (Classical.choose h)) else s.basis q⟩
  have hb_raw := hbody_step sRaw (fun r => by
    have hex : ∃ r' : Fin 10, groupMap g r' = groupMap g r := ⟨r, rfl⟩
    simp only [sRaw, dif_pos hex]; rw [(groupMap_props g hg).2.2.1 (Classical.choose_spec hex)])
    (fun q hq => by have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hq r hr.symm; simp only [sRaw, dif_neg hn])
  refine ⟨hde.1, fun q hqr hqy => ?_, ?_, ?_⟩
  · by_cases hex : ∃ r : Fin 10, groupMap g r = q
    · obtain ⟨r, rfl⟩ := hex; exact hde.2.1 r
    · have hne : ∀ r : Fin 10, q ≠ groupMap g r := fun r hr => hex ⟨r, hr.symm⟩
      rw [hde.2.2 q hne, hb_raw.2.1 q hqr hqy]
      have hn : ¬∃ r : Fin 10, groupMap g r = q := fun ⟨r, hr⟩ => hne r hr.symm
      simp only [sRaw, dif_neg hn]
  · rw [ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_gm_all r).1 (hr ▸ hq)))]
    exact hb_raw.2.2.1
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_gm_all r).2.1 (hr ▸ hq)))]
    exact hb_raw.2.2.2

theorem pmDivCodec3GroupW_correct (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256) (hw : work.length = 86)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalkV2 ck fk fw x κ)
    (hterm439 : (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1)
    (hnd_pair : ∀ j : Fin 3,
      (codec3Map ⟨2 * j.val, by omega⟩ :: codec3Map ⟨2 * j.val + 1, by omega⟩ :: (yReg ++ rReg ++ work)).Nodup)
    (hdisj_c3_all : ∀ r : Fin 6, codec3Map r ∉ rReg ∧ codec3Map r ∉ yReg ∧ codec3Map r ∉ work)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : Codec3.legalAt (codec3Base base) rawCl.basis)
    (henc : ∀ r : Fin 6,
      s.basis (codec3Map r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (codec3Base base r))
    (hwork0 : ∀ w ∈ work, s.basis w = false)
    (hpay : let z := ECDSAAdd.SkywalkNat.step^[436] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue rReg s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let res := ECDSAAdd.run (pmDivCodec3GroupW ck fk fw yReg rReg work) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = κ.val ∧
    ECDSAAdd.regValue yReg res.basis = κ.val := by
  let body : Program :=
    pmDivTickW false ck fk fw yReg rReg work 436 (codec3Map 0) (codec3Map 1) ++
    pmDivTickW false ck fk fw yReg rReg work 437 (codec3Map 2) (codec3Map 3) ++
    pmDivTickW false ck fk fw yReg rReg work 438 (codec3Map 4) (codec3Map 5)
  have hdef : pmDivCodec3GroupW ck fk fw yReg rReg work =
      Codec3.decodeAt codec3Map ++ body ++ Codec3.encodeAt codec3Map := by
    unfold pmDivCodec3GroupW; dsimp only [body]; simp only [List.append_assoc]
  dsimp only; rw [hdef]
  obtain ⟨mDB, mE, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨mD, mB, h'⟩ := split_run _ _ mDB s; rw [h']; clear h'
  have hw_nry : ∀ w ∈ work, w ∉ rReg ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hnd_pair 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  have hbody_step (st : State)
      (hcm : ∀ r : Fin 6, st.basis (codec3Map r) = rawCl.basis (codec3Base base r))
      (hout : ∀ q, (∀ r : Fin 6, q ≠ codec3Map r) → st.basis q = s.basis q) :
      let sMid := ECDSAAdd.run body mB st
      sMid.phase = st.phase ∧
      (∀ q, q ∉ rReg → q ∉ yReg → sMid.basis q = st.basis q) ∧
      ECDSAAdd.regValue rReg sMid.basis = κ.val ∧
      ECDSAAdd.regValue yReg sMid.basis = κ.val := by
    have hst_r : ECDSAAdd.regValue rReg st.basis = ECDSAAdd.regValue rReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hout q (fun r hr => (hdisj_c3_all r).1 (hr ▸ hq)))
    have hst_y : ECDSAAdd.regValue yReg st.basis = ECDSAAdd.regValue yReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hout q (fun r hr => (hdisj_c3_all r).2.1 (hr ▸ hq)))
    have hst_w : ∀ w ∈ work, st.basis w = false := fun w hwm =>
      (hout w (fun r hr => (hdisj_c3_all r).2.2 (hr ▸ hwm))).trans (hwork0 w hwm)
    have hbits (j : Fin 3) :
        st.basis (codec3Map ⟨2 * j.val, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[436 + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
        st.basis (codec3Map ⟨2 * j.val + 1, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[436 + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
      rw [hcm _, hcm _, codec3Base, codec3Base]
      have h1 : codec3Id ⟨2 * j.val, by omega⟩ = 436 + j.val := by rcases j with ⟨j, hj⟩; interval_cases j <;> simp [codec3Id]
      have h2 : codec3Id ⟨2 * j.val + 1, by omega⟩ = 1028 + (436 + j.val) := by rcases j with ⟨j, hj⟩; interval_cases j <;> simp [codec3Id]
      rw [h1, h2]; exact hraw_g (436 + j.val) (by omega)
    dsimp only [body]
    obtain ⟨m01, m2, h'⟩ := split_run _ _ mB st; rw [h']; clear h'
    obtain ⟨m0, m1, h'⟩ := split_run _ _ m01 st; rw [h']; clear h'
    obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmDivTickW false ck fk fw yReg rReg work 436 (codec3Map 0) (codec3Map 1)) m0 st = u := ⟨_, rfl⟩
    obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run (pmDivTickW false ck fk fw yReg rReg work 437 (codec3Map 2) (codec3Map 3)) m1 s1 = u := ⟨_, rfl⟩
    rw [hs1, hs2]
    have ht0 := pmDivTickW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      436 (by omega) (by omega) rfl (codec3Map 0) (codec3Map 1) (hnd_pair 0) (by omega) st m0 (hbits 0).1 (hbits 0).2 hst_w (by rw [hst_r, hst_y]; exact hpay)
    rw [hs1] at ht0
    have hfr1 := ht0.2.1
    have ht1 := pmDivTickW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      437 (by omega) (by omega) rfl (codec3Map 2) (codec3Map 3) (hnd_pair 1) (by omega) s1 m1
      ((hfr1 _ (hdisj_c3_all 2).1 (hdisj_c3_all 2).2.1).trans (hbits 1).1)
      ((hfr1 _ (hdisj_c3_all 3).1 (hdisj_c3_all 3).2.1).trans (hbits 1).2)
      (fun w hwm => (hfr1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht0.2.2.1, ht0.2.2.2⟩
    rw [hs2] at ht1
    have hfr2 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s2.basis q = st.basis q := (ht1.2.1 q hr' hy').trans (hfr1 q hr' hy')
    have ht2 := pmDivTickW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      438 (by omega) (by omega) rfl (codec3Map 4) (codec3Map 5) (hnd_pair 2) (fun _ => hterm439) s2 m2
      ((hfr2 _ (hdisj_c3_all 4).1 (hdisj_c3_all 4).2.1).trans (hbits 2).1)
      ((hfr2 _ (hdisj_c3_all 5).1 (hdisj_c3_all 5).2.1).trans (hbits 2).2)
      (fun w hwm => (hfr2 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht1.2.2.1, ht1.2.2.2⟩
    set s3 := ECDSAAdd.run (pmDivTickW false ck fk fw yReg rReg work 438 (codec3Map 4) (codec3Map 5)) m2 s2
    have hpay439_r : ECDSAAdd.regValue rReg s3.basis = κ.val := by
      have := ht2.2.2.1; rw [hterm439.1, hterm439.2] at this
      simpa only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul] using this
    have hpay439_y : ECDSAAdd.regValue yReg s3.basis = κ.val := by
      have := ht2.2.2.2; rw [hterm439.1, hterm439.2] at this
      simpa only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul] using this
    exact ⟨ht2.1.trans (ht1.1.trans ht0.1), fun q hr' hy' => (ht2.2.1 q hr' hy').trans (hfr2 q hr' hy'), hpay439_r, hpay439_y⟩
  have hde := codec3_decode_body_encode rawCl s body mD mB mE hleg henc
    (fun st hcm hout => by
      have hb := hbody_step st hcm hout
      exact ⟨hb.1, fun r => hb.2.1 _ (hdisj_c3_all r).1 (hdisj_c3_all r).2.1⟩)
  set sRaw : State := ⟨s.phase, fun q =>
    if h : ∃ r : Fin 6, codec3Map r = q then rawCl.basis (codec3Base base (Classical.choose h)) else s.basis q⟩
  have hb_raw := hbody_step sRaw (fun r => by
    have hex : ∃ r' : Fin 6, codec3Map r' = codec3Map r := ⟨r, rfl⟩
    simp only [sRaw, dif_pos hex]; rw [codec3Map_props.2.2.1 (Classical.choose_spec hex)])
    (fun q hq => by have hn : ¬∃ r : Fin 6, codec3Map r = q := fun ⟨r, hr⟩ => hq r hr.symm; simp only [sRaw, dif_neg hn])
  refine ⟨hde.1, fun q hqr hqy => ?_, ?_, ?_⟩
  · by_cases hex : ∃ r : Fin 6, codec3Map r = q
    · obtain ⟨r, rfl⟩ := hex; exact hde.2.1 r
    · have hne : ∀ r : Fin 6, q ≠ codec3Map r := fun r hr => hex ⟨r, hr.symm⟩
      rw [hde.2.2 q hne, hb_raw.2.1 q hqr hqy]
      have hn : ¬∃ r : Fin 6, codec3Map r = q := fun ⟨r, hr⟩ => hne r hr.symm
      simp only [sRaw, dif_neg hn]
  · rw [ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_c3_all r).1 (hr ▸ hq)))]
    exact hb_raw.2.2.1
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_c3_all r).2.1 (hr ▸ hq)))]
    exact hb_raw.2.2.2

theorem pmMulCodec3GroupW_correct (ck fk fw : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg rReg work : List Wire) (hy : yReg.length = 256) (hr : rReg.length = 256) (hw : work.length = 86)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalkV2 ck fk fw x κ)
    (hterm439 : (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).u = 0 ∧
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)).v = 1)
    (hnd_pair : ∀ j : Fin 3,
      (codec3Map ⟨2 * j.val, by omega⟩ :: codec3Map ⟨2 * j.val + 1, by omega⟩ :: (yReg ++ rReg ++ work)).Nodup)
    (hdisj_c3_all : ∀ r : Fin 6, codec3Map r ∉ rReg ∧ codec3Map r ∉ yReg ∧ codec3Map r ∉ work)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : Codec3.legalAt (codec3Base base) rawCl.basis)
    (henc : ∀ r : Fin 6,
      s.basis (codec3Map r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (codec3Base base r))
    (hwork0 : ∀ w ∈ work, s.basis w = false)
    (hpay : ECDSAAdd.regValue rReg s.basis = κ.val ∧ ECDSAAdd.regValue yReg s.basis = κ.val) :
    let res := ECDSAAdd.run (pmMulCodec3GroupW ck fk fw yReg rReg work) m s
    let z := ECDSAAdd.SkywalkNat.step^[436] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ rReg → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue rReg res.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
  let body : Program :=
    pmMulTickW false ck fk fw yReg rReg work 438 (codec3Map 4) (codec3Map 5) ++
    pmMulTickW false ck fk fw yReg rReg work 437 (codec3Map 2) (codec3Map 3) ++
    pmMulTickW false ck fk fw yReg rReg work 436 (codec3Map 0) (codec3Map 1)
  have hdef : pmMulCodec3GroupW ck fk fw yReg rReg work =
      Codec3.decodeAt codec3Map ++ body ++ Codec3.encodeAt codec3Map := by
    unfold pmMulCodec3GroupW; dsimp only [body]; simp only [List.append_assoc]
  dsimp only; rw [hdef]
  obtain ⟨mDB, mE, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨mD, mB, h'⟩ := split_run _ _ mDB s; rw [h']; clear h'
  have hw_nry : ∀ w ∈ work, w ∉ rReg ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hnd_pair 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  have hbody_step (st : State)
      (hcm : ∀ r : Fin 6, st.basis (codec3Map r) = rawCl.basis (codec3Base base r))
      (hout : ∀ q, (∀ r : Fin 6, q ≠ codec3Map r) → st.basis q = s.basis q) :
      let sMid := ECDSAAdd.run body mB st
      let z := ECDSAAdd.SkywalkNat.step^[436] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      sMid.phase = st.phase ∧
      (∀ q, q ∉ rReg → q ∉ yReg → sMid.basis q = st.basis q) ∧
      ECDSAAdd.regValue rReg sMid.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg sMid.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
    have hst_r : ECDSAAdd.regValue rReg st.basis = ECDSAAdd.regValue rReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hout q (fun r hr => (hdisj_c3_all r).1 (hr ▸ hq)))
    have hst_y : ECDSAAdd.regValue yReg st.basis = ECDSAAdd.regValue yReg s.basis :=
      ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hout q (fun r hr => (hdisj_c3_all r).2.1 (hr ▸ hq)))
    have hst_w : ∀ w ∈ work, st.basis w = false := fun w hwm =>
      (hout w (fun r hr => (hdisj_c3_all r).2.2 (hr ▸ hwm))).trans (hwork0 w hwm)
    have hbits (j : Fin 3) :
        st.basis (codec3Map ⟨2 * j.val, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[436 + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
        st.basis (codec3Map ⟨2 * j.val + 1, by omega⟩) =
          (SkywalkTrace.code (SkywalkTrace.next^[436 + j.val] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
      rw [hcm _, hcm _, codec3Base, codec3Base]
      have h1 : codec3Id ⟨2 * j.val, by omega⟩ = 436 + j.val := by rcases j with ⟨j, hj⟩; interval_cases j <;> simp [codec3Id]
      have h2 : codec3Id ⟨2 * j.val + 1, by omega⟩ = 1028 + (436 + j.val) := by rcases j with ⟨j, hj⟩; interval_cases j <;> simp [codec3Id]
      rw [h1, h2]; exact hraw_g (436 + j.val) (by omega)
    dsimp only [body]
    obtain ⟨m21, m0, h'⟩ := split_run _ _ mB st; rw [h']; clear h'
    obtain ⟨m2, m1, h'⟩ := split_run _ _ m21 st; rw [h']; clear h'
    obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run (pmMulTickW false ck fk fw yReg rReg work 438 (codec3Map 4) (codec3Map 5)) m2 st = u := ⟨_, rfl⟩
    obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmMulTickW false ck fk fw yReg rReg work 437 (codec3Map 2) (codec3Map 3)) m1 s2 = u := ⟨_, rfl⟩
    rw [hs2, hs1]
    have hpay439 : let z := ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
        ECDSAAdd.regValue rReg st.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
        ECDSAAdd.regValue yReg st.basis = (skywalkPayloadFor z.u z.v κ).2.val := by
      dsimp only; rw [hterm439.1, hterm439.2, hst_r, hst_y]
      simpa only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul] using hpay
    have ht2 := pmMulTickW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      438 (by omega) (by omega) rfl (codec3Map 4) (codec3Map 5) (hnd_pair 2) (fun _ => hterm439) st m2 (hbits 2).1 (hbits 2).2 hst_w hpay439
    rw [hs2] at ht2
    have hfr2 := ht2.2.1
    have ht1 := pmMulTickW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      437 (by omega) (by omega) rfl (codec3Map 2) (codec3Map 3) (hnd_pair 1) (by omega) s2 m1
      ((hfr2 _ (hdisj_c3_all 2).1 (hdisj_c3_all 2).2.1).trans (hbits 1).1)
      ((hfr2 _ (hdisj_c3_all 3).1 (hdisj_c3_all 3).2.1).trans (hbits 1).2)
      (fun w hwm => (hfr2 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht2.2.2.1, ht2.2.2.2⟩
    rw [hs1] at ht1
    have hfr1 (q : Wire) (hr' : q ∉ rReg) (hy' : q ∉ yReg) : s1.basis q = st.basis q := (ht1.2.1 q hr' hy').trans (hfr2 q hr' hy')
    have ht0 := pmMulTickW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg rReg work hy hr hw x hx_odd hx_lt κ hgood
      436 (by omega) (by omega) rfl (codec3Map 0) (codec3Map 1) (hnd_pair 0) (by omega) s1 m0
      ((hfr1 _ (hdisj_c3_all 0).1 (hdisj_c3_all 0).2.1).trans (hbits 0).1)
      ((hfr1 _ (hdisj_c3_all 1).1 (hdisj_c3_all 1).2.1).trans (hbits 0).2)
      (fun w hwm => (hfr1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hst_w w hwm)) ⟨ht1.2.2.1, ht1.2.2.2⟩
    exact ⟨ht0.1.trans (ht1.1.trans ht2.1), fun q hr' hy' => (ht0.2.1 q hr' hy').trans (hfr1 q hr' hy'), ht0.2.2.1, ht0.2.2.2⟩
  have hde := codec3_decode_body_encode rawCl s body mD mB mE hleg henc
    (fun st hcm hout => by
      have hb := hbody_step st hcm hout
      exact ⟨hb.1, fun r => hb.2.1 _ (hdisj_c3_all r).1 (hdisj_c3_all r).2.1⟩)
  set sRaw : State := ⟨s.phase, fun q =>
    if h : ∃ r : Fin 6, codec3Map r = q then rawCl.basis (codec3Base base (Classical.choose h)) else s.basis q⟩
  have hb_raw := hbody_step sRaw (fun r => by
    have hex : ∃ r' : Fin 6, codec3Map r' = codec3Map r := ⟨r, rfl⟩
    simp only [sRaw, dif_pos hex]; rw [codec3Map_props.2.2.1 (Classical.choose_spec hex)])
    (fun q hq => by have hn : ¬∃ r : Fin 6, codec3Map r = q := fun ⟨r, hr⟩ => hq r hr.symm; simp only [sRaw, dif_neg hn])
  refine ⟨hde.1, fun q hqr hqy => ?_, ?_, ?_⟩
  · by_cases hex : ∃ r : Fin 6, codec3Map r = q
    · obtain ⟨r, rfl⟩ := hex; exact hde.2.1 r
    · have hne : ∀ r : Fin 6, q ≠ codec3Map r := fun r hr => hex ⟨r, hr.symm⟩
      rw [hde.2.2 q hne, hb_raw.2.1 q hqr hqy]
      have hn : ¬∃ r : Fin 6, codec3Map r = q := fun ⟨r, hr⟩ => hne r hr.symm
      simp only [sRaw, dif_neg hn]
  · rw [ECDSAAdd.Arithmetic.regValue_congr rReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_c3_all r).1 (hr ▸ hq)))]
    exact hb_raw.2.2.1
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hde.2.2 q (fun r hr => (hdisj_c3_all r).2.1 (hr ▸ hq)))]
    exact hb_raw.2.2.2

end WR2ATwoStage


namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-! ### End-to-End Trajectory, Single-Step Coupled Env Lemmas, Loop Inductions, and `pmDiv460V2_correct` / `pmMul460V2_correct` -/

/-- Canonical physical ideal state at logical step `j` (`176 ≤ j ≤ 438`). -/
def sI_at (L : State) (j : Nat) : State :=
  ECDSAAdd.pullState sig2F (ECDSAAdd.pullState (OB5.sig j) (toggle1028 L))

theorem sI_at_basis (L : State) (j : Nat) (q : Wire) :
    (sI_at L j).basis q = (toggle1028 L).basis (OB5.sig j (sig2F q)) := rfl

theorem sI_at_phase (L : State) (j : Nat) : (sI_at L j).phase = L.phase := rfl

theorem envForwardLogical_succ_right (E : EnvWidths) (w : Nat → Wire) (i n : Nat) :
    envForwardLogical E w i (n + 1) =
      envForwardLogical E w i n ++ (envTickF E w (i + n) ++ packAfter1 w (i + n)) := by
  induction n generalizing i with
  | zero => simp [envForwardLogical]
  | succ k ih =>
    show (envTickF E w i ++ packAfter1 w i) ++ envForwardLogical E w (i + 1) (k + 1) =
      ((envTickF E w i ++ packAfter1 w i) ++ envForwardLogical E w (i + 1) k) ++
        (envTickF E w (i + (k + 1)) ++ packAfter1 w (i + (k + 1)))
    rw [ih (i + 1), show i + 1 + k = i + (k + 1) by omega]
    simp only [List.append_assoc]

/-- Canonical deterministic ideal trajectory `L_ideal L6 i` for `177 ≤ i ≤ 439`. -/
def L_ideal (L6 : State) (i : Nat) : State :=
  ECDSAAdd.run (envForwardLogical env460.toWidths base 177 (i - 177)) List.nil L6

theorem L_ideal_177 (L6 : State) : L_ideal L6 177 = L6 := by
  simp [L_ideal, envForwardLogical, ECDSAAdd.run]

theorem L_ideal_succ (L6 : State) (i : Nat) (hi : 177 ≤ i) :
    L_ideal L6 (i + 1) =
      ECDSAAdd.run (envTickF env460.toWidths base i ++ packAfter1 base i) List.nil (L_ideal L6 i) := by
  unfold L_ideal
  rw [show i + 1 - 177 = (i - 177) + 1 by omega, envForwardLogical_succ_right, ECDSAAdd.run_append,
    show 177 + (i - 177) = i by omega]
  simp only [List.take_nil, List.drop_nil]

theorem envStep_not_0_1028 (i : Nat) (hi1 : 177 ≤ i) (hi2 : i < 439) :
    base 0 ∉ ECDSAAdd.wires (envTickF env460.toWidths base i ++ packAfter1 base i) ∧
    base 1028 ∉ ECDSAAdd.wires (envTickF env460.toWidths base i ++ packAfter1 base i) ∧
    base 1028 ∉ ECDSAAdd.wires (envTickF env460.toWidths base i) ∧
    base 1028 ∉ ECDSAAdd.wires (packAfter1 base i) ∧
    base 1028 ∉ ECDSAAdd.wires (decodeBefore1 base i) ∧
    base 1028 ∉ ECDSAAdd.wires (envTickR env460.toWidths base i) := by
  have hS := env460_toWidths_S
  have hsup := envTick_support env460.toWidths base i (by rw [hS]; omega) MappedCompressed.base_pool_nodup
  have hnot_lay (k : Nat) (hk : k = 0 ∨ k = 1028) :
      base k ∉ (envTickLayout env460.toWidths base i).wires.toFinset := by
    intro hm
    obtain ⟨k2, hq2, hk2⟩ := envTickLayout_mem env460.toWidths base i (by rw [hS]; omega) _ (List.mem_toFinset.mp hm)
    have hkeq := MappedCompressed.base_injective hq2
    have hp : skywalkPoolPreviousId i = i - 1 := by simp [skywalkPoolPreviousId, show i ≠ 0 by omega]
    rw [hp] at hk2
    have hwb := env460.toWidths.width_bounds i (by rw [hS]; omega)
    rcases hk with rfl | rfl <;> omega
  have hnot_pk (k : Nat) (hk : k = 0 ∨ k = 1028) :
      base k ∉ ECDSAAdd.wires (packAfter1 base i) ∧ base k ∉ ECDSAAdd.wires (decodeBefore1 base i) := by
    unfold packAfter1 decodeBefore1; split_ifs with hdue
    · have hdi := packDue1_true i hdue
      have hsp := MeasuredCodec5.supportAt (History5.historyMap base (i - 5))
      constructor
      · intro hm
        obtain ⟨r, _, he⟩ := Finset.mem_image.mp (hsp.1 hm)
        have hkeq := MappedCompressed.base_injective he
        have hr := r.isLt; unfold History5.historyId at hkeq; rcases hk with rfl | rfl <;> (split_ifs at hkeq <;> omega)
      · intro hm
        obtain ⟨r, _, he⟩ := Finset.mem_image.mp (hsp.2 hm)
        have hkeq := MappedCompressed.base_injective he
        have hr := r.isLt; unfold History5.historyId at hkeq; rcases hk with rfl | rfl <;> (split_ifs at hkeq <;> omega)
    · simp [ECDSAAdd.wires]
  have hf0 : base 0 ∉ ECDSAAdd.wires (envTickF env460.toWidths base i) := fun h => hnot_lay 0 (Or.inl rfl) (hsup.1 h)
  have hf1 : base 1028 ∉ ECDSAAdd.wires (envTickF env460.toWidths base i) := fun h => hnot_lay 1028 (Or.inr rfl) (hsup.1 h)
  have hr1 : base 1028 ∉ ECDSAAdd.wires (envTickR env460.toWidths base i) := fun h => hnot_lay 1028 (Or.inr rfl) (hsup.2 h)
  refine ⟨fun h => ?_, fun h => ?_, hf1, (hnot_pk 1028 (Or.inr rfl)).1, (hnot_pk 1028 (Or.inr rfl)).2, hr1⟩
  · rw [ECDSAAdd.wires_append, Finset.mem_union] at h; exact h.elim hf0 (hnot_pk 0 (Or.inl rfl)).1
  · rw [ECDSAAdd.wires_append, Finset.mem_union] at h; exact h.elim hf1 (hnot_pk 1028 (Or.inr rfl)).1

theorem L_ideal_props (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p) (hgw : GoodStackW env460.toWidths x)
    (L6 : State) (hst6 : CompressedEnvStage5 env460.toWidths base x 177 L6.basis)
    (h0_6 : L6.basis (base 0) = false) (h1028_6 : L6.basis (base 1028) = true)
    (i : Nat) (hi1 : 177 ≤ i) (hi2 : i ≤ 439) :
    (L_ideal L6 i).phase = L6.phase ∧
    CompressedEnvStage5 env460.toWidths base x i (L_ideal L6 i).basis ∧
    (L_ideal L6 i).basis (base 0) = false ∧
    (L_ideal L6 i).basis (base 1028) = true := by
  have hS := env460_toWidths_S
  have hst := envForwardLogical_stage env460.toWidths x hx0 hx hgw (i - 177) 177 (by omega) (by rw [hS]; omega) L6 List.nil hst6
  rw [show 177 + (i - 177) = i by omega] at hst
  refine ⟨hst.1, hst.2, ?_, ?_⟩
  · have h0_gen : ∀ k, k ≤ 262 → (L_ideal L6 (177 + k)).basis (base 0) = false := by
      intro k; induction k with
      | zero => intro _; simpa [L_ideal_177] using h0_6
      | succ k ih =>
        intro hk
        rw [show 177 + (k + 1) = (177 + k) + 1 by omega, L_ideal_succ L6 (177 + k) (by omega),
          ECDSAAdd.run_preserves_outside _ List.nil _ _ (envStep_not_0_1028 (177 + k) (by omega) (by omega)).1]
        exact ih (by omega)
    rw [show i = 177 + (i - 177) by omega]; exact h0_gen (i - 177) (by omega)
  · have h1028_gen : ∀ k, k ≤ 262 → (L_ideal L6 (177 + k)).basis (base 1028) = true := by
      intro k; induction k with
      | zero => intro _; simpa [L_ideal_177] using h1028_6
      | succ k ih =>
        intro hk
        rw [show 177 + (k + 1) = (177 + k) + 1 by omega, L_ideal_succ L6 (177 + k) (by omega),
          ECDSAAdd.run_preserves_outside _ List.nil _ _ (envStep_not_0_1028 (177 + k) (by omega) (by omega)).2.1]
        exact ih (by omega)
    rw [show i = 177 + (i - 177) by omega]; exact h1028_gen (i - 177) (by omega)

private theorem sig2FK_lt_1798 (k : Nat) (hk : k ∈ pool1065K) : sig2FK k < 1798 := by
  have hp := (mem_pool1065K_iff k).mp hk
  have hk1798 : k < 1798 := by
    simp only [inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp; omega
  have hc : ∀ n, n < 1798 → cSwapK n < 1798 := fun n hn => by unfold cSwapK; split_ifs <;> omega
  have ha : ∀ n, n < 1798 → aSwapK n < 1798 := fun n hn => by unfold aSwapK; split_ifs <;> omega
  have hb : ∀ n, n < 1798 → bSwapK n < 1798 := fun n hn => by unfold bSwapK; split_ifs <;> omega
  have hh : ∀ n, n < 1798 → hSwapK 35 n < 1798 := fun n hn => by unfold hSwapK; dsimp only; split_ifs <;> omega
  unfold sig2FK; exact hc _ (ha _ (hb _ (hh k hk1798)))

private theorem renameInstr_comp (g f : Wire → Wire) (ins : Instr) :
    ECDSAAdd.renameInstr (fun q => g (f q)) ins = ECDSAAdd.renameInstr g (ECDSAAdd.renameInstr f ins) := by
  cases ins with
  | measureX target onZero onOne =>
    simp only [ECDSAAdd.renameInstr, List.map_map]
    have hc : ∀ c : Correction, ECDSAAdd.renameCorrection (fun q => g (f q)) c =
        ECDSAAdd.renameCorrection g (ECDSAAdd.renameCorrection f c) := fun c => by cases c <;> rfl
    congr 1 <;> exact List.map_congr_left (fun c _ => hc c)
  | _ => rfl

private theorem renameProgram_comp (g f : Wire → Wire) (p : Program) :
    ECDSAAdd.renameProgram (fun q => g (f q)) p = ECDSAAdd.renameProgram g (ECDSAAdd.renameProgram f p) := by
  unfold ECDSAAdd.renameProgram; rw [List.map_map]
  exact List.map_congr_left (fun ins _ => renameInstr_comp g f ins)

theorem sI_at_clean_of_not_live (x t k : Nat) (hx_odd : x % 2 = 1) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (ht1 : 1 ≤ t) (ht : t ≤ 439) (hj : t - 1 ≤ 511) (hk : k ∈ pool1065K)
    (L : State) (hst : CompressedEnvStage5 env460.toWidths base x t L.basis)
    (h0 : L.basis (base 0) = false) (h1028 : L.basis (base 1028) = true)
    (hnl : isLiveLog t (ob5SigK (t - 1) (sig2FK k)) = false) :
    (sI_at L (t - 1)).basis (base k) = false := by
  rw [sI_at_basis, sig2F_base, ob5_sig_base_eq (t - 1) (sig2FK k) hj]
  have hlt : ob5SigK (t - 1) (sig2FK k) < 1798 := by
    have hsig : sig2FK k < 1798 := sig2FK_lt_1798 k hk
    unfold ob5SigK; split_ifs <;> omega
  exact isLiveLog_sound x t (ob5SigK (t - 1) (sig2FK k)) hx_odd hx0 hx ht1 ht hlt L hst h0 h1028 hnl

private theorem run_pad_false_local (p : Program) (m : List Bool) (k : Nat) (s : State) :
    ECDSAAdd.run p (m ++ List.replicate k false) s = ECDSAAdd.run p m s := by
  induction p generalizing m k s with
  | nil => rfl
  | cons ins ps ih =>
    cases ins with
    | X t => exact ih m k _
    | CX c t => exact ih m k _
    | CCX a b t => exact ih m k _
    | measureX t c0 c1 =>
      cases m with
      | nil =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.nil_append, List.replicate_succ, ECDSAAdd.run, List.tail_cons, List.headD_cons, List.tail_nil, List.headD_nil]
          exact ih [] k' _
      | cons b bs =>
        simp only [List.cons_append, ECDSAAdd.run, List.tail_cons, List.headD_cons]
        exact ih bs k _

private theorem envTickNonCarry_mem_wires (L : SkywalkIntegerLayout) {u : Wire}
    (hu : u ∈ envTickNonCarry L) : u ∈ L.wires := by
  simp only [envTickNonCarry, SkywalkIntegerLayout.wires, List.mem_cons, List.mem_append] at hu ⊢
  rcases hu with h | h | h | h | h | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))))

/-- Single-step forward coupling for `envStepFPhys i` (`177 ≤ i < 439`). -/
theorem envStepFPhys_coupled_step (x : Nat) (hx_odd : x % 2 = 1) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgw : GoodStackW env460.toWidths x)
    (L6 : State) (hst6 : CompressedEnvStage5 env460.toWidths base x 177 L6.basis)
    (h0_6 : L6.basis (base 0) = false) (h1028_6 : L6.basis (base 1028) = true)
    (i : Nat) (hi : i ∈ List.range' 177 262)
    (sP : State) (mP : List Bool)
    (hcoup : TwoStageCoupled ((pmRK (pmPhase i)).map base) sP (sI_at (L_ideal L6 i) (i - 1))) :
    let R := (pmRK (pmPhase i)).map base
    let rP := ECDSAAdd.run (envStepFPhys i) mP sP
    rP.phase = sP.phase ∧
    TwoStageCoupled R rP (sI_at (L_ideal L6 (i + 1)) i) ∧
    (∀ w ∈ R, rP.basis w = sP.basis w) ∧
    (∀ q, q ∉ pool1065 → rP.basis q = sP.basis q) := by
  have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
  have h511 : i ≤ 511 := by omega
  have hS := env460_toWidths_S
  have hph : pmPhase i < 4 := by unfold pmPhase; split_ifs <;> omega
  set R := (pmRK (pmPhase i)).map base
  set f : Wire → Wire := fun q => sig2F (OB5.sig i q)
  have hinj := sig2F_ob5_injective i h511
  have hLi := L_ideal_props x hx0 hx hgw L6 hst6 h0_6 h1028_6 i hb.1 (by omega)
  have hLi1 := L_ideal_props x hx0 hx hgw L6 hst6 h0_6 h1028_6 (i + 1) (by omega) (by omega)
  have hz := envStage5_zero env460.toWidths x i (by omega) (by rw [hS]; omega) (L_ideal L6 i).basis hLi.2.1
  have htz1 : (toggle1028 (L_ideal L6 i)).basis (base (1028 + i)) = false := by
    simp [toggle1028, ECDSAAdd.writeBit, base_ne (1028 + i) 1028 (by omega), hz.1]
  have htz2 : 257 ≤ i → (toggle1028 (L_ideal L6 i)).basis (base (2053 - i)) = false := fun hbig => by
    simp [toggle1028, ECDSAAdd.writeBit, base_ne (2053 - i) 1028 (by omega), hz.2 hbig]
  have hsI_step : sI_at (L_ideal L6 i) (i - 1) = sI_at (L_ideal L6 i) i := by
    unfold sI_at; rw [OB5.pull_step i h511 (toggle1028 (L_ideal L6 i)) htz1 htz2]
  rw [hsI_step] at hcoup
  have hhc := hcarry_cert i hi
  have hft := freeTickK_props i hi
  have hnc := envTickNonCarry_phys_ok i hi
  have hcP_pool : ∀ w ∈ (carryPhysK i).map base, w ∈ pool1065 ∧ w ∉ R := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    refine ⟨List.mem_map.mpr ⟨k, (hft.2 k hk).1, rfl⟩, fun hm => ?_⟩
    obtain ⟨k', hk', he⟩ := List.mem_map.mp hm
    have hkk : k' = k := MappedCompressed.base_injective he; rw [hkk] at hk'
    have h1 := (hft.2 k hk).2.1; have h2 := ((pmRK_props _ hph).2.2.1 k hk').2; rw [h1] at h2; cases h2
  have hclP : ∀ w ∈ (carryPhysK i).map base, sP.basis w = false := fun w hw => by
    rw [hcoup.2 w (hcP_pool w hw).1 (hcP_pool w hw).2]
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    rw [sI_at_basis, sig2F_base, ob5_sig_base_eq i (sig2FK k) h511]
    have htu := (hft.2 k hk).2.2
    have hnl : isLiveLog i (ob5SigK i (sig2FK k)) = false := by
      simp only [isTickUsedLog, isTickUsedLogW, Bool.or_eq_false_iff] at htu; exact htu.1.1
    have hlt : ob5SigK i (sig2FK k) < 1798 := by
      have hsig : sig2FK k < 1798 := sig2FK_lt_1798 k (hft.2 k hk).1
      unfold ob5SigK; split_ifs <;> omega
    exact isLiveLog_sound x i (ob5SigK i (sig2FK k)) hx_odd hx0 hx (by omega) (by omega) hlt
      (L_ideal L6 i) hLi.2.1 hLi.2.2.1 hLi.2.2.2 hnl
  have hclI : ∀ u ∈ (envTickLayout env460.toWidths base i).carry, (sI_at (L_ideal L6 i) i).basis (f u) = false := fun u hu => by
    have hfu : OB5.sig i (sig2F (f u)) = u := by dsimp only [f]; rw [sig2F_invol, OB5.sig_invol i h511]
    rw [sI_at_basis, hfu]
    have hcl := envStage5_clean env460.toWidths x i (by omega) (by rw [hS]; omega) (L_ideal L6 i).basis hLi.2.1
    simp only [envTickLayout, wireBlock, List.mem_map, List.mem_range'_1] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    have hwb := env460.toWidths.width_bounds i (by rw [hS]; omega)
    simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne (base_ne k 1028 (by omega))]
    exact hcl.2.2.2.1 k (by omega) (by omega)
  dsimp only; unfold envStepFPhys
  obtain ⟨m1, m2, hsp⟩ := split_run _ _ mP sP; rw [hsp]
  obtain ⟨mI1, hc1⟩ := envTickFPhys_coupled env460.toWidths R f hinj i (cuccaroD i) ((carryPhysK i).map base)
    (by rw [hS]; omega) MappedCompressed.base_pool_nodup (by have := hhc.1; omega) (by simp [hhc.2])
    (hft.1.map MappedCompressed.base_injective) hnc.1 hcP_pool hnc.2 sP (sI_at (L_ideal L6 i) i) m1 hcoup hclP hclI
  dsimp only at hc1
  set sP1 := ECDSAAdd.run (envTickFPhys env460.toWidths base f i (cuccaroD i) ((carryPhysK i).map base)) m1 sP
  set sI1 := ECDSAAdd.run (ECDSAAdd.renameProgram f (envTickF env460.toWidths base i)) mI1 (sI_at (L_ideal L6 i) i)
  have hpk_sub : ECDSAAdd.wires (ECDSAAdd.renameProgram f (packAfter1 base i)) ⊆ pool1065.toFinset ∧
      ∀ w ∈ R, w ∉ ECDSAAdd.wires (ECDSAAdd.renameProgram f (packAfter1 base i)) := by
    have hex := (layout_extra_facts.2.2.2.2.2.2.2.2.2.2.2 i hi).2.2.2.2
    unfold packAfter1; split_ifs with hdue
    · have hdi := packDue1_true i hdue
      have hsup := (MeasuredCodec5.supportAt (History5.historyMap base (i - 5))).1
      refine ⟨fun w hw => ?_, fun w hwr hw => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem f _ w hw
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsup hu)
        dsimp only [f]; rw [History5.historyMap, historyId_eq_K, ob5_sig_base_eq i _ h511, sig2F_base]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, (mem_pool1065K_iff _).mpr (hex hdi.2 r).1, rfl⟩)
      · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem f _ w hw
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsup hu)
        obtain ⟨k, hk, hkw⟩ := List.mem_map.mp hwr
        dsimp only [f] at huw; rw [History5.historyMap, historyId_eq_K, ob5_sig_base_eq i _ h511, sig2F_base, ← hkw] at huw
        have hkeq := MappedCompressed.base_injective huw
        have h1 := ((pmRK_props _ hph).2.2.1 k hk).2
        have h2 := (hex hdi.2 r).2
        rw [hkeq, h1] at h2; cases h2
    · exact ⟨by simp [ECDSAAdd.renameProgram, ECDSAAdd.wires], fun _ _ h => by simp [ECDSAAdd.renameProgram, ECDSAAdd.wires] at h⟩
  have hc2 := coupled_of_disjoint_prog R (ECDSAAdd.renameProgram f (packAfter1 base i)) hpk_sub.1 hpk_sub.2 sP1 sI1 m2 hc1.1
  dsimp only at hc2
  -- Show `ECDSAAdd.run (renameProgram f (packAfter1 base i)) m2 sI1 = sI_at (L_ideal L6 (i + 1)) i`!
  have hren_comm : ∀ (p : Program) (st : State) (ms : List Bool),
      ECDSAAdd.run (ECDSAAdd.renameProgram f p) ms (ECDSAAdd.pullState sig2F (ECDSAAdd.pullState (OB5.sig i) st)) =
      ECDSAAdd.pullState sig2F (ECDSAAdd.pullState (OB5.sig i) (ECDSAAdd.run p ms st)) := fun p st ms => by
    have hcomp : ECDSAAdd.renameProgram f p = ECDSAAdd.renameProgram sig2F (ECDSAAdd.renameProgram (OB5.sig i) p) :=
      renameProgram_comp sig2F (OB5.sig i) p
    rw [hcomp, run_rename_invol sig2F sig2F_invol, OB5.run_rename i h511]
  have hnot1028 := envStep_not_0_1028 i hb.1 hb.2
  have hsI1_eq : sI1 = sI_at (ECDSAAdd.run (envTickF env460.toWidths base i) mI1 (L_ideal L6 i)) i := by
    dsimp only [sI1, sI_at]; rw [hren_comm, run_toggle1028_outside _ hnot1028.2.2.1]
  have hsI2_eq : ECDSAAdd.run (ECDSAAdd.renameProgram f (packAfter1 base i)) m2 sI1 =
      sI_at (ECDSAAdd.run (packAfter1 base i) m2 (ECDSAAdd.run (envTickF env460.toWidths base i) mI1 (L_ideal L6 i))) i := by
    rw [hsI1_eq]; dsimp only [sI_at]; rw [hren_comm, run_toggle1028_outside _ hnot1028.2.2.2.1]
  have hL_eq : ECDSAAdd.run (packAfter1 base i) m2 (ECDSAAdd.run (envTickF env460.toWidths base i) mI1 (L_ideal L6 i)) =
      L_ideal L6 (i + 1) := by
    let mFull := (mI1.take (ECDSAAdd.measurementCount (envTickF env460.toWidths base i))) ++
      List.replicate (ECDSAAdd.measurementCount (envTickF env460.toWidths base i) - mI1.length) false ++ m2
    have hlen_t : ((mI1.take (ECDSAAdd.measurementCount (envTickF env460.toWidths base i))) ++
        List.replicate (ECDSAAdd.measurementCount (envTickF env460.toWidths base i) - mI1.length) false).length =
        ECDSAAdd.measurementCount (envTickF env460.toWidths base i) := by simp; omega
    have hrun_pad : ECDSAAdd.run (envTickF env460.toWidths base i ++ packAfter1 base i) mFull (L_ideal L6 i) =
        ECDSAAdd.run (packAfter1 base i) m2 (ECDSAAdd.run (envTickF env460.toWidths base i) mI1 (L_ideal L6 i)) := by
      rw [ECDSAAdd.run_append]
      have ht1 : mFull.take (ECDSAAdd.measurementCount (envTickF env460.toWidths base i)) =
          mI1.take (ECDSAAdd.measurementCount (envTickF env460.toWidths base i)) ++
          List.replicate (ECDSAAdd.measurementCount (envTickF env460.toWidths base i) - mI1.length) false := by
        dsimp only [mFull]; rw [List.take_left' hlen_t]
      have hd1 : mFull.drop (ECDSAAdd.measurementCount (envTickF env460.toWidths base i)) = m2 := by
        dsimp only [mFull]; rw [List.drop_left' hlen_t]
      rw [ht1, hd1]
      have h1 := run_pad_false_local (envTickF env460.toWidths base i)
        (mI1.take (ECDSAAdd.measurementCount (envTickF env460.toWidths base i)))
        (ECDSAAdd.measurementCount (envTickF env460.toWidths base i) - mI1.length) (L_ideal L6 i)
      rw [h1, ← ECDSAAdd.run_take (envTickF env460.toWidths base i) mI1 (L_ideal L6 i)]
    rw [← hrun_pad, L_ideal_succ L6 i hb.1]
    have hst_m := envStage5_step env460.toWidths x i hx0 hx hgw (by omega) (by rw [hS]; omega) (L_ideal L6 i) mFull hLi.2.1
    have hst_0 := envStage5_step env460.toWidths x i hx0 hx hgw (by omega) (by rw [hS]; omega) (L_ideal L6 i) List.nil hLi.2.1
    apply ECDSAAdd.State.extensionality
    · exact hst_m.1.trans hst_0.1.symm
    · exact ECDSAAdd.Arithmetic.run_basis_records _ (L_ideal L6 i) (L_ideal L6 i) mFull List.nil rfl
  rw [hsI2_eq, hL_eq] at hc2
  refine ⟨?_, hc2.2.1, fun w hw => (hc2.2.2.1 w hw).trans (hc1.2.1 w hw), fun q hq => (hc2.2.2.2 q hq).trans (hc1.2.2.1 q hq)⟩
  have hph_eq : (sI_at (L_ideal L6 (i + 1)) i).phase = (sI_at (L_ideal L6 i) i).phase := by
    rw [sI_at_phase, sI_at_phase, hLi1.1, hLi.1]
  rw [hc2.1, hc1.2.2.2, hph_eq]
  generalize sP.phase = a; generalize (sI_at (L_ideal L6 i) i).phase = b; generalize sI1.phase = c
  cases a <;> cases b <;> cases c <;> decide

/-- Single-step reverse coupling for `envStepRPhys i` (`177 ≤ i < 439`). -/
theorem envStepRPhys_coupled_step (x : Nat) (hx_odd : x % 2 = 1) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgw : GoodStackW env460.toWidths x)
    (L6 : State) (hst6 : CompressedEnvStage5 env460.toWidths base x 177 L6.basis)
    (h0_6 : L6.basis (base 0) = false) (h1028_6 : L6.basis (base 1028) = true)
    (i : Nat) (hi : i ∈ List.range' 177 262)
    (sP : State) (mP : List Bool)
    (hcoup : TwoStageCoupled ((pmRK (pmPhase i)).map base) sP (sI_at (L_ideal L6 (i + 1)) i)) :
    let R := (pmRK (pmPhase i)).map base
    let rP := ECDSAAdd.run (envStepRPhys i) mP sP
    rP.phase = sP.phase ∧
    TwoStageCoupled R rP (sI_at (L_ideal L6 i) (i - 1)) ∧
    (∀ w ∈ R, rP.basis w = sP.basis w) ∧
    (∀ q, q ∉ pool1065 → rP.basis q = sP.basis q) := by
  have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
  have h511 : i ≤ 511 := by omega
  have hS := env460_toWidths_S
  have hph : pmPhase i < 4 := by unfold pmPhase; split_ifs <;> omega
  set R := (pmRK (pmPhase i)).map base
  set f : Wire → Wire := fun q => sig2F (OB5.sig i q)
  have hinj := sig2F_ob5_injective i h511
  have hLi := L_ideal_props x hx0 hx hgw L6 hst6 h0_6 h1028_6 i hb.1 (by omega)
  have hLi1 := L_ideal_props x hx0 hx hgw L6 hst6 h0_6 h1028_6 (i + 1) (by omega) (by omega)
  have hnot1028 := envStep_not_0_1028 i hb.1 hb.2
  have hren_comm : ∀ (p : Program) (st : State) (ms : List Bool),
      ECDSAAdd.run (ECDSAAdd.renameProgram f p) ms (ECDSAAdd.pullState sig2F (ECDSAAdd.pullState (OB5.sig i) st)) =
      ECDSAAdd.pullState sig2F (ECDSAAdd.pullState (OB5.sig i) (ECDSAAdd.run p ms st)) := fun p st ms => by
    have hcomp : ECDSAAdd.renameProgram f p = ECDSAAdd.renameProgram sig2F (ECDSAAdd.renameProgram (OB5.sig i) p) :=
      renameProgram_comp sig2F (OB5.sig i) p
    rw [hcomp, run_rename_invol sig2F sig2F_invol, OB5.run_rename i h511]
  -- Step 1: `decodeBefore1 base i` is disjoint from `R` and reverses `packAfter1 base i`
  have hdec_sub : ECDSAAdd.wires (ECDSAAdd.renameProgram f (decodeBefore1 base i)) ⊆ pool1065.toFinset ∧
      ∀ w ∈ R, w ∉ ECDSAAdd.wires (ECDSAAdd.renameProgram f (decodeBefore1 base i)) := by
    have hex := (layout_extra_facts.2.2.2.2.2.2.2.2.2.2.2 i hi).2.2.2.2
    unfold decodeBefore1; split_ifs with hdue
    · have hdi := packDue1_true i hdue
      have hsup := (MeasuredCodec5.supportAt (History5.historyMap base (i - 5))).2
      refine ⟨fun w hw => ?_, fun w hwr hw => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem f _ w hw
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsup hu)
        dsimp only [f]; rw [History5.historyMap, historyId_eq_K, ob5_sig_base_eq i _ h511, sig2F_base]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, (mem_pool1065K_iff _).mpr (hex hdi.2 r).1, rfl⟩)
      · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem f _ w hw
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hsup hu)
        obtain ⟨k, hk, hkw⟩ := List.mem_map.mp hwr
        dsimp only [f] at huw; rw [History5.historyMap, historyId_eq_K, ob5_sig_base_eq i _ h511, sig2F_base, ← hkw] at huw
        have hkeq := MappedCompressed.base_injective huw
        have h1 := ((pmRK_props _ hph).2.2.1 k hk).2
        have h2 := (hex hdi.2 r).2
        rw [hkeq, h1] at h2; cases h2
    · exact ⟨by simp [ECDSAAdd.renameProgram, ECDSAAdd.wires], fun _ _ h => by simp [ECDSAAdd.renameProgram, ECDSAAdd.wires] at h⟩
  dsimp only; unfold envStepRPhys
  obtain ⟨m1, m2, hsp⟩ := split_run _ _ mP sP; rw [hsp]
  have hc1 := coupled_of_disjoint_prog R (ECDSAAdd.renameProgram f (decodeBefore1 base i)) hdec_sub.1 hdec_sub.2 sP (sI_at (L_ideal L6 (i + 1)) i) m1 hcoup
  dsimp only at hc1
  set sP1 := ECDSAAdd.run (ECDSAAdd.renameProgram f (decodeBefore1 base i)) m1 sP
  set sI1 := ECDSAAdd.run (ECDSAAdd.renameProgram f (decodeBefore1 base i)) m1 (sI_at (L_ideal L6 (i + 1)) i)
  set uL := ECDSAAdd.run (envTickF env460.toWidths base i) List.nil (L_ideal L6 i)
  have hdec_uL : ECDSAAdd.run (decodeBefore1 base i) m1 (L_ideal L6 (i + 1)) = uL := by
    rw [L_ideal_succ L6 i hb.1, ECDSAAdd.run_append, List.take_nil, List.drop_nil]
    cases hdue : packDue1 i
    · simp [packAfter1, decodeBefore1, hdue, ECDSAAdd.run]; rfl
    · have hdi := packDue1_true i hdue
      obtain ⟨raw, hraw, hbits⟩ := hLi.2.1
      have hd := encodePrefix_disjoint_envTick env460.toWidths i (by omega) (by rw [hS]; omega)
      have hnext_raw := (envStage_step env460.toWidths base MappedCompressed.base_pool_nodup x i hx0 hx (goodStackW_to_512 hgw) (by omega) (by rw [hS]; omega) raw List.nil hraw).2
      have hcomm := ECDSAAdd.Arithmetic.run_disjoint_commute (encodePrefix1 base i) (envTickF env460.toWidths base i) hd.1 List.nil List.nil raw
      have hsame := ECDSAAdd.Arithmetic.run_basis_records (envTickF env460.toWidths base i) (L_ideal L6 i)
        (ECDSAAdd.run (encodePrefix1 base i) List.nil raw) List.nil List.nil hbits
      have hu_bits : uL.basis = (ECDSAAdd.run (encodePrefix1 base i) List.nil (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw)).basis :=
        hsame.trans (congrArg ECDSAAdd.State.basis hcomm.symm)
      have hleg := envStage_group_legal env460.toWidths base MappedCompressed.base_pool_nodup x (i + 1) (i - 5) (by omega) (by rw [hS]; omega) _ hnext_raw
      have hu_leg : MeasuredCodec5.legalAt (History5.historyMap base (i - 5)) uL.basis := by
        apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
        have h1' : uL.basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) =
            (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw).basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) := by
          rw [hu_bits]; exact ECDSAAdd.run_preserves_outside _ List.nil _ _ (encodePrefix_next_disjoint i (by omega) hdue _)
        have h2' : uL.basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) =
            (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw).basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) := by
          rw [hu_bits]; exact ECDSAAdd.run_preserves_outside _ List.nil _ _ (encodePrefix_next_disjoint i (by omega) hdue _)
        rw [h1', h2']; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg j
      simp only [packAfter1, decodeBefore1, hdue, if_true]
      rw [History5.decode, History5.encode]
      exact MeasuredCodec5.roundtripAt (History5.historyMap base (i - 5))
        (History5.historyMap_injective base MappedCompressed.base_pool_nodup (i - 5) (by omega)) uL List.nil m1 hu_leg
  have hsI1_eq : sI1 = sI_at uL i := by
    dsimp only [sI1, sI_at]; rw [hren_comm, run_toggle1028_outside _ hnot1028.2.2.2.2.1, hdec_uL]
  -- Step 2: Prepare hypotheses for `envTickRPhys_coupled`!
  have hhc := hcarry_cert i hi
  have hft := freeTickK_props i hi
  have hnc := envTickNonCarry_phys_ok i hi
  have hcP_pool : ∀ w ∈ (carryPhysK i).map base, w ∈ pool1065 ∧ w ∉ R := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    refine ⟨List.mem_map.mpr ⟨k, (hft.2 k hk).1, rfl⟩, fun hm => ?_⟩
    obtain ⟨k', hk', he⟩ := List.mem_map.mp hm
    have hkk : k' = k := MappedCompressed.base_injective he; rw [hkk] at hk'
    have h1 := (hft.2 k hk).2.1; have h2 := ((pmRK_props _ hph).2.2.1 k hk').2; rw [h1] at h2; cases h2
  -- Carries of `envTickLayout` are clean in `uL` (since `uL` = `L_{i+1}` outside `packAfter1`, and carries are `1540..1796` untouched by `packAfter1`!)
  have huL_car : ∀ u ∈ (envTickLayout env460.toWidths base i).carry, (toggle1028 uL).basis u = false := by
    intro u hu
    have hcl1 := envStage5_clean env460.toWidths x (i + 1) (by omega) (by rw [hS]; omega) (L_ideal L6 (i + 1)).basis hLi1.2.1
    simp only [envTickLayout, wireBlock, List.mem_map, List.mem_range'_1] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    have hwb := env460.toWidths.width_bounds i (by rw [hS]; omega)
    have hnpk : base k ∉ ECDSAAdd.wires (packAfter1 base i) := by
      unfold packAfter1; split_ifs with hdue
      · intro hm
        obtain ⟨r, _, he⟩ := Finset.mem_image.mp ((MeasuredCodec5.supportAt (History5.historyMap base (i - 5))).1 hm)
        have hkeq := MappedCompressed.base_injective he
        have hr := r.isLt; unfold History5.historyId at hkeq; split_ifs at hkeq <;> omega
      · simp [ECDSAAdd.wires]
    have hnot_eq : (L_ideal L6 (i + 1)).basis (base k) = uL.basis (base k) := by
      rw [L_ideal_succ L6 i hb.1, ECDSAAdd.run_append, List.take_nil, List.drop_nil]
      exact ECDSAAdd.run_preserves_outside (packAfter1 base i) List.nil uL (base k) hnpk
    simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne (base_ne k 1028 (by omega))]
    rw [← hnot_eq]; exact hcl1.2.2.2.1 k (by omega) (by omega)
  have hclI : ∀ u ∈ (envTickLayout env460.toWidths base i).carry, sI1.basis (f u) = false := fun u hu => by
    rw [hsI1_eq, sI_at_basis]
    have hfu : OB5.sig i (sig2F (f u)) = u := by dsimp only [f]; rw [sig2F_invol, OB5.sig_invol i h511]
    rw [hfu]; exact huL_car u hu
  have hclP : ∀ w ∈ (carryPhysK i).map base, sP1.basis w = false := fun w hw => by
    rw [hc1.2.1.2 w (hcP_pool w hw).1 (hcP_pool w hw).2, hsI1_eq, sI_at_basis]
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    rw [sig2F_base, ob5_sig_base_eq i (sig2FK k) h511]
    set l := ob5SigK i (sig2FK k)
    have htu := (hft.2 k hk).2.2
    have hnl : isLiveLog i l = false := by simp only [isTickUsedLog, isTickUsedLogW, Bool.or_eq_false_iff] at htu; exact htu.1.1
    by_cases hcar : base l ∈ (envTickLayout env460.toWidths base i).carry
    · exact huL_car (base l) hcar
    · have hnot_f : base l ∉ ECDSAAdd.wires (envTickF env460.toWidths base i) := by
        intro hm
        have hsup := (envTick_support env460.toWidths base i (by rw [hS]; omega) MappedCompressed.base_pool_nodup).1 hm
        have hmem_lay := List.mem_toFinset.mp hsup
        simp only [SkywalkIntegerLayout.wires, List.mem_cons, List.mem_append] at hmem_lay
        have hmem_nc : base l ∈ envTickNonCarry (envTickLayout env460.toWidths base i) := by
          simp only [envTickNonCarry, List.mem_cons, List.mem_append]
          rcases hmem_lay with h | h | h | h | h | ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          · exact absurd h hcar
        obtain ⟨l', _, he, htu'⟩ := envTickNonCarry_isTickUsedLog i hb.1 hb.2 (base l) hmem_nc
        have hll : l' = l := (MappedCompressed.base_injective he).symm
        rw [hll] at htu'
        change isTickUsedLog i l = false at htu
        rw [htu'] at htu; cases htu
      have hpres : (toggle1028 uL).basis (base l) = (toggle1028 (L_ideal L6 i)).basis (base l) := by
        have h1 := run_toggle1028_outside (envTickF env460.toWidths base i) hnot1028.2.2.1 List.nil (L_ideal L6 i)
        change (toggle1028 (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil (L_ideal L6 i))).basis (base l) = _
        rw [← h1, ECDSAAdd.run_preserves_outside _ List.nil _ (base l) hnot_f]
      rw [hpres]
      have hlt : l < 1798 := by
        have hsig : sig2FK k < 1798 := sig2FK_lt_1798 k (hft.2 k hk).1
        dsimp only [l]; unfold ob5SigK; split_ifs <;> omega
      exact isLiveLog_sound x i l hx_odd hx0 hx (by omega) (by omega) hlt (L_ideal L6 i) hLi.2.1 hLi.2.2.1 hLi.2.2.2 hnl
  -- Prove `hmsb` using `envTickF_eq_narrow` + `narrowSignedRecord_rev_msb`!
  have hmsb : let L := envTickLayout env460.toWidths base i
      let n := env460.toWidths.postW i
      let rL := renameRecordLayout f (narrowSkywalkRecordLayout L n)
      let sI1' := ECDSAAdd.run (ECDSAAdd.renameProgram f (envTickExpand env460.toWidths base i ++ [Instr.CX L.previous L.a0])) List.nil sI1
      let P1 := signComplement rL.q (rL.y.drop n) ++ skywalkSignToggle rL.sx rL.sy rL.q ++
        notRegister (rL.y.take n) ++ signComplement rL.q (rL.x.take n)
      let sI2' := ECDSAAdd.run P1 List.nil sI1'
      (ECDSAAdd.run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) List.nil sI2').basis rL.sy =
        sI2'.basis rL.sx := by
    set L := envTickLayout env460.toWidths base i
    set n := env460.toWidths.postW i
    set rL0 := narrowSkywalkRecordLayout L n
    set rL := renameRecordLayout f rL0
    have hwb := env460.toWidths.width_bounds i (by rw [hS]; omega)
    have hv := envTickLayout_valid env460.toWidths base i (by rw [hS]; omega) MappedCompressed.base_pool_nodup
    have hviews := envTickLayout_views env460.toWidths base i (by rw [hS]; omega)
    have hlenH : L.half.length = env460.toWidths.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
    have hlenB : L.b.length = env460.toWidths.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
    have hrw0 := narrowSkywalkRecord_widths L hv n (by omega) (by rw [hlenH]; omega)
    have hrn0 := narrowSkywalkRecord_nodup L hv n (by omega) (by rw [hlenH]; omega)
    obtain ⟨raw, hraw, hbits⟩ := hLi.2.1
    obtain ⟨m1', heqF⟩ := envTickF_eq_narrow env460.toWidths base MappedCompressed.base_pool_nodup x i hx0 hx (goodStackW_to_512 hgw) (by omega) (by rw [hS]; omega) raw List.nil hraw
    have hca := compactSkywalkSignRelease_counts (envTickARelease env460.toWidths base i)
    have hcb := compactSkywalkSignRelease_counts (envTickBRelease env460.toWidths base i)
    obtain ⟨hndH, hndB⟩ := envTickLayout_half_b_nodup env460.toWidths base i (by rw [hS]; omega) MappedCompressed.base_pool_nodup
    have hrtA := fun st ma mb => (compactSkywalkSignRelease_roundtrip (envTickARelease env460.toWidths base i)
      (compactSkywalkSignWord_valid _ _ (by omega) (by rw [hlenH]; omega) hndH) st ma mb).1
    have hrtB := fun st ma mb => (compactSkywalkSignRelease_roundtrip (envTickBRelease env460.toWidths base i)
      (compactSkywalkSignWord_valid _ _ (by omega) (by rw [hlenB]; omega) hndB) st ma mb).1
    have hclean_cancel :
        ECDSAAdd.run (envTickExpand env460.toWidths base i) List.nil (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw) =
        ECDSAAdd.run (narrowSkywalkTick L n) (m1'.take (ECDSAAdd.measurementCount (narrowSkywalkTick L n))) raw := by
      rw [heqF, ECDSAAdd.run_append]
      simp only [envTickExpand, envTickCleanup, ECDSAAdd.run_append, hrtB, hrtA]; rfl
    have hcx_invol : ∀ (st : State), ECDSAAdd.run [Instr.CX L.previous L.a0] List.nil (ECDSAAdd.run [Instr.CX L.previous L.a0] List.nil st) = st := by
      intro st
      have hne : L.previous ≠ L.a0 := by
        have hnd := hv.nodup
        unfold SkywalkIntegerLayout.wires at hnd
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
        exact hnd.1.2.2.1
      apply ECDSAAdd.State.extensionality; · rfl
      · funext q; by_cases hq : q = L.a0
        · subst hq; simp [ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_apply, hne, Bool.xor_assoc]
        · simp [ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_apply, hq]
    set mRec := (m1'.take (ECDSAAdd.measurementCount (narrowSkywalkTick L n)))
    set sPre := ECDSAAdd.run (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) List.nil raw
    have hpre_m : ECDSAAdd.measurementCount (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) = 0 := by
      have hsw := (swapRegisters_resources L.a0 L.ah L.bh (L.high_lengths hv) (envTick_swap_nodup L hv)).2.1
      simp [skywalkRoute, skywalkSignedHalf, ECDSAAdd.measurementCount_append, hsw, ECDSAAdd.measurementCount, List.foldr]
    have hcx_m : ECDSAAdd.measurementCount [Instr.CX L.previous L.a0] = 0 := rfl
    have hraw_post :
        ECDSAAdd.run (envTickExpand env460.toWidths base i ++ [Instr.CX L.previous L.a0]) List.nil
          (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw) =
        ECDSAAdd.run (narrowSignedRecord rL0 n) mRec sPre := by
      rw [ECDSAAdd.run_append, List.take_nil, List.drop_nil, hclean_cancel]
      have htk_eq : narrowSkywalkTick L n =
          ((skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) ++ narrowSignedRecord rL0 n) ++
            [Instr.CX L.previous L.a0] := by
        simp [narrowSkywalkTick, rL0, List.append_assoc]
      have hmc_inner : ECDSAAdd.measurementCount
          ((skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) ++ narrowSignedRecord rL0 n) =
          ECDSAAdd.measurementCount (narrowSignedRecord rL0 n) := by
        rw [ECDSAAdd.measurementCount_append, hpre_m, Nat.zero_add]
      rw [htk_eq, ECDSAAdd.run_append, ECDSAAdd.run_append, hmc_inner, hpre_m, List.drop_zero]
      rw [← ECDSAAdd.run_take [Instr.CX L.previous L.a0] (mRec.drop (ECDSAAdd.measurementCount (narrowSignedRecord rL0 n))), hcx_m, List.take_zero, hcx_invol]
      have htk1 := ECDSAAdd.run_take (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext)
        ((mRec.take (ECDSAAdd.measurementCount (narrowSignedRecord rL0 n))).take 0) raw
      rw [hpre_m, List.take_zero] at htk1; rw [← htk1]
      have hmc_eq : ECDSAAdd.measurementCount (narrowSkywalkTick L n) = ECDSAAdd.measurementCount (narrowSignedRecord rL0 n) := by
        rw [htk_eq, ECDSAAdd.measurementCount_append, hmc_inner, hcx_m, Nat.add_zero]
      have hsub_len : mRec.length ≤ ECDSAAdd.measurementCount (narrowSignedRecord rL0 n) := by
        rw [← hmc_eq]; exact List.length_take_le _ _
      have htk_id : mRec.take (ECDSAAdd.measurementCount (narrowSignedRecord rL0 n)) = mRec :=
        List.take_of_length_le hsub_len
      rw [htk_id]
    -- `sPre.basis rL0.q = false` and carries clean in `sPre`!
    have hin := envStage_local_input env460.toWidths base (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) i (by omega) (by rw [hS]; omega) raw.basis hraw
    have hpre_wires : ECDSAAdd.wires (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) ⊆
        (L.a0 :: L.b0 :: L.ext :: (L.ah ++ L.bh)).toFinset := by
      intro w hw
      rw [ECDSAAdd.wires_append, Finset.mem_union] at hw
      rcases hw with hw | hw
      · unfold skywalkRoute at hw; rw [ECDSAAdd.wires_append, Finset.mem_union] at hw
        rcases hw with hw | hw
        · have h1 := swapRegisters_wires L.a0 L.ah L.bh (L.high_lengths hv) hw
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1 ⊢
          rcases h1 with rfl | h | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
          simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
          rcases hw with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
      · simp only [skywalkSignedHalf, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
        simp only [SkywalkIntegerLayout.ah, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton]
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inl rfl))
    have hpre_q : sPre.basis rL0.q = false := by
      have hnq : rL0.q ∉ ECDSAAdd.wires (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) := by
        intro hm; have h1 := List.mem_toFinset.mp (hpre_wires hm)
        have hnd := hv.nodup
        unfold SkywalkIntegerLayout.wires at hnd
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
        have hqeq : rL0.q = L.history := rfl
        rw [hqeq] at h1; simp only [List.mem_cons, List.mem_append] at h1
        rcases h1 with h | h | h | h | h
        · exact hnd.2.1.2.1 h
        · exact hnd.2.1.2.2.1 h
        · exact hnd.2.1.1 h
        · exact hnd.2.1.2.2.2.1.1 h
        · exact hnd.2.1.2.2.2.1.2 h
      rw [ECDSAAdd.run_preserves_outside _ List.nil raw rL0.q hnq]; exact hin.2.2.2.2.1
    have hpre_car : ∀ w ∈ rL0.carry.take (n - 1), sPre.basis w = false := fun w hw => by
      have hwc : w ∈ L.carry := by
        have hv0 := narrowSkywalkRecord_views L hv n (by omega) (by rw [hlenH]; omega)
        have h1 := List.mem_of_mem_take hw
        rwa [hv0.2.2] at h1
      have hnc : w ∉ ECDSAAdd.wires (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) := by
        intro hm; have h1 := List.mem_toFinset.mp (hpre_wires hm)
        have hnd := hv.nodup
        unfold SkywalkIntegerLayout.wires at hnd
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
        have hdisj_c := (List.nodup_append.mp hnd.2.2.2.2.2).2.2
        simp only [List.mem_cons, List.mem_append] at h1
        rcases h1 with rfl | rfl | rfl | h | h
        · exact hnd.2.2.2.1.2.2 hwc
        · exact hnd.2.2.2.2.1.2 hwc
        · exact hnd.2.2.1.2.2.2 hwc
        · exact hdisj_c w (List.mem_append_left _ h) w hwc rfl
        · exact hdisj_c w (List.mem_append_right _ h) w hwc rfl
      rw [ECDSAAdd.run_preserves_outside _ List.nil raw w hnc]
      exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hin.2.2.2.2.2 w hwc
    have hmsb0 := narrowSignedRecord_rev_msb rL0 n hrw0 hrn0 sPre mRec hpre_q hpre_car
    -- Now transport `hmsb0` from `raw` to `uL` (same on `L.wires` since `encodePrefix1` is disjoint from `L.wires`) and then through `toggle1028` and `pullState f`!
    set P10 := signComplement rL0.q (rL0.y.drop n) ++ skywalkSignToggle rL0.sx rL0.sy rL0.q ++
      notRegister (rL0.y.take n) ++ signComplement rL0.q (rL0.x.take n)
    set Q0 := envTickExpand env460.toWidths base i ++ [Instr.CX L.previous L.a0]
    set A0 := addInPlace (rL0.x.take n) (rL0.y.take n) (rL0.carry.take (n - 1)) rL0.q
    have hren_P1 : ECDSAAdd.renameProgram f P10 =
        signComplement rL.q (rL.y.drop n) ++ skywalkSignToggle rL.sx rL.sy rL.q ++
        notRegister (rL.y.take n) ++ signComplement rL.q (rL.x.take n) := by
      dsimp only [P10, rL]
      have hxt : (rL0.x.map f).take n = (rL0.x.take n).map f := List.map_take.symm
      have hyt : (rL0.y.map f).take n = (rL0.y.take n).map f := List.map_take.symm
      have hyd : (rL0.y.map f).drop n = (rL0.y.drop n).map f := List.map_drop.symm
      have hmx : (renameRecordLayout f rL0).x = rL0.x.map f := by
        simp [renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp, List.map_append]
      have hmy : (renameRecordLayout f rL0).y = rL0.y.map f := by
        simp [renameRecordLayout, NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp, List.map_append]
      rw [hmx, hmy, hxt, hyt, hyd]
      rw [renameProgram_append_local, renameProgram_append_local, renameProgram_append_local,
        renameProgram_signComplement, renameProgram_signComplement, renameProgram_skywalkSignToggle, renameProgram_notRegister]
      rfl
    have hren_A : ECDSAAdd.renameProgram f A0 =
        addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q := by
      dsimp only [A0, rL]
      have hmx : (renameRecordLayout f rL0).x = rL0.x.map f := by
        simp [renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp, List.map_append]
      have hmy : (renameRecordLayout f rL0).y = rL0.y.map f := by
        simp [renameRecordLayout, NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp, List.map_append]
      have hmc : (renameRecordLayout f rL0).carry = rL0.carry.map f := by
        simp [renameRecordLayout, NarrowSignedRecordLayout.carry, List.map_append]
      rw [hmx, hmy, hmc, ← List.map_take, ← List.map_take, ← List.map_take]
      exact renameProgram_addInPlace f _ _ _ _
    have hQ0_m : ECDSAAdd.measurementCount Q0 = 0 := by
      simp [Q0, envTickExpand, ECDSAAdd.measurementCount_append, hca.2.2.2, hcb.2.2.2, ECDSAAdd.measurementCount]
    have hP10_m : ECDSAAdd.measurementCount P10 = 0 := by
      simp [P10, ECDSAAdd.measurementCount_append, (signComplement_counts _ _).2, (skywalkSignToggle_counts _ _ _).2, (notRegister_counts _).2]
    have hsub_all : ECDSAAdd.wires (Q0 ++ P10 ++ A0) ⊆ L.wires.toFinset := by
      have hsub_rL0 := narrowSkywalkRecord_noncarry_sub L hv n (by omega) (by rw [hlenH]; omega)
      have hnc_sub : ∀ u ∈ envTickNonCarry L, u ∈ L.wires := fun _ hu => envTickNonCarry_mem_wires L hu
      have hqsub : ECDSAAdd.wires Q0 ⊆ L.wires.toFinset := fun u hu =>
        List.mem_toFinset.mpr (hnc_sub u (List.mem_toFinset.mp ((envTickNonCarry_wires_sub env460.toWidths i (by rw [hS]; omega) MappedCompressed.base_pool_nodup).2.2.2.1 hu)))
      have hp1sub : ECDSAAdd.wires P10 ⊆ L.wires.toFinset := fun u hu => by
        simp only [P10, ECDSAAdd.wires_append, Finset.mem_union] at hu
        have hm : u ∈ rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y) := by
          rcases hu with ((h | h) | h) | h
          · have := signComplement_wires_subset rL0.q (rL0.y.drop n) h; simp at this ⊢
            exact Or.inr (Or.inr (this.imp id (fun h' => Or.inr (List.mem_of_mem_drop h'))))
          · rw [skywalkSignToggle_wires] at h; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
            simp only [List.mem_cons, List.mem_append]
            rcases h with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rw [notRegister_wires, List.mem_toFinset] at h
            simp only [List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h))))
          · have := signComplement_wires_subset rL0.q (rL0.x.take n) h; simp at this ⊢
            exact Or.inr (Or.inr (this.imp id (fun h' => Or.inl (List.mem_of_mem_take h'))))
        exact List.mem_toFinset.mpr (hnc_sub u (hsub_rL0 u hm))
      have ha_sub : ECDSAAdd.wires A0 ⊆ L.wires.toFinset := fun u hu => by
        have hv0w := rL0.views n hrw0
        have hlen_x : (rL0.x.take n).length = n := by rw [hv0w.1, hrw0.x]
        have hlen_y : (rL0.y.take n).length = n := by rw [hv0w.2.1, hrw0.y]
        have hlen_c : (rL0.carry.take (n - 1)).length + 1 = n := by rw [hv0w.2.2.1, hrw0.carry]
        have h1 : u ∈ (rL0.q :: ((rL0.x.take n) ++ (rL0.y.take n) ++ (rL0.carry.take (n - 1)))).toFinset := by
          dsimp only [A0] at hu
          rwa [addInPlace_wires (rL0.x.take n) (rL0.y.take n) (rL0.carry.take (n - 1)) rL0.q (by omega) (by omega)] at hu
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
        rcases h1 with rfl | ((h | h) | h)
        · exact List.mem_toFinset.mpr (hnc_sub _ (hsub_rL0 _ (by simp [rL0])))
        · exact List.mem_toFinset.mpr (hnc_sub u (hsub_rL0 u (by simp [rL0, List.mem_of_mem_take h])))
        · exact List.mem_toFinset.mpr (hnc_sub u (hsub_rL0 u (by simp [rL0, List.mem_of_mem_take h])))
        · have hv0 := narrowSkywalkRecord_views L hv n (by omega) (by rw [hlenH]; omega)
          have hwc : u ∈ L.carry := by
            have hmem := List.mem_of_mem_take h; rwa [hv0.2.2] at hmem
          exact List.mem_toFinset.mpr (by simp [SkywalkIntegerLayout.wires, hwc])
      rw [ECDSAAdd.wires_append, ECDSAAdd.wires_append, Finset.union_subset_iff, Finset.union_subset_iff]
      exact ⟨⟨hqsub, hp1sub⟩, ha_sub⟩
    have hnot1028_L : base 1028 ∉ L.wires.toFinset := by
      intro hm
      obtain ⟨k2, hq2, hk2⟩ := envTickLayout_mem env460.toWidths base i (by rw [hS]; omega) _ (List.mem_toFinset.mp hm)
      have hkeq := MappedCompressed.base_injective hq2
      have hp : skywalkPoolPreviousId i = i - 1 := by simp [skywalkPoolPreviousId, show i ≠ 0 by omega]
      rw [hp] at hk2; omega
    have hagree_L : ∀ q ∈ L.wires.toFinset, (toggle1028 uL).basis q = (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw).basis q := by
      intro q hq
      have hne : q ≠ base 1028 := fun e => hnot1028_L (e ▸ hq)
      simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne hne]
      have hdisj : q ∉ ECDSAAdd.wires (encodePrefix1 base i) := by
        intro hqp
        obtain ⟨m, hm_lt, hdm, r, rfl⟩ := encodePrefix_mem i q hqp
        have hdm' := packDue1_true m hdm
        obtain ⟨k2, hq2, hk2⟩ := envTickLayout_mem env460.toWidths base i (by rw [hS]; omega) _ (List.mem_toFinset.mp hq)
        have hp : skywalkPoolPreviousId i = i - 1 := by simp [skywalkPoolPreviousId, show i ≠ 0 by omega]
        rw [hp] at hk2
        have hkeq := MappedCompressed.base_injective hq2
        have hr := r.isLt; unfold History5.historyId at hkeq; split_ifs at hkeq <;> omega
      have hd := encodePrefix_disjoint_envTick env460.toWidths i (by omega) (by rw [hS]; omega)
      have hcomm := ECDSAAdd.Arithmetic.run_disjoint_commute (encodePrefix1 base i) (envTickF env460.toWidths base i) hd.1 List.nil List.nil raw
      have hsame := ECDSAAdd.Arithmetic.run_basis_records (envTickF env460.toWidths base i) (L_ideal L6 i)
        (ECDSAAdd.run (encodePrefix1 base i) List.nil raw) List.nil List.nil hbits
      have hu_bits : uL.basis = (ECDSAAdd.run (encodePrefix1 base i) List.nil (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw)).basis :=
        hsame.trans (congrArg ECDSAAdd.State.basis hcomm.symm)
      rw [hu_bits, ECDSAAdd.run_preserves_outside _ List.nil _ q hdisj]
    have hrun_ag1 := run_agrees_on_pool (Q0 ++ P10) L.wires.toFinset (by rw [ECDSAAdd.wires_append] at hsub_all; exact (Finset.union_subset_iff.mp hsub_all).1) List.nil (toggle1028 uL) (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw) hagree_L
    have hrun_ag2 := run_agrees_on_pool (Q0 ++ P10 ++ A0) L.wires.toFinset hsub_all List.nil (toggle1028 uL) (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw) hagree_L
    have hsy_L : rL0.sy ∈ L.wires.toFinset := List.mem_toFinset.mpr
      (envTickNonCarry_mem_wires L (narrowSkywalkRecord_noncarry_sub L hv n (by omega) (by rw [hlenH]; omega) rL0.sy (by simp [rL0])))
    have hsx_L : rL0.sx ∈ L.wires.toFinset := List.mem_toFinset.mpr
      (envTickNonCarry_mem_wires L (narrowSkywalkRecord_noncarry_sub L hv n (by omega) (by rw [hlenH]; omega) rL0.sx (by simp [rL0])))
    dsimp only
    rw [hsI1_eq, ← hren_P1, ← hren_A]
    change (ECDSAAdd.run (ECDSAAdd.renameProgram f A0) List.nil
      (ECDSAAdd.run (ECDSAAdd.renameProgram f P10) List.nil
        (ECDSAAdd.run (ECDSAAdd.renameProgram f Q0) List.nil (sI_at uL i)))).basis (f rL0.sy) =
      (ECDSAAdd.run (ECDSAAdd.renameProgram f P10) List.nil
        (ECDSAAdd.run (ECDSAAdd.renameProgram f Q0) List.nil (sI_at uL i))).basis (f rL0.sx)
    dsimp only [sI_at]
    rw [hren_comm, hren_comm, hren_comm]
    have hfu_sy : OB5.sig i (sig2F (f rL0.sy)) = rL0.sy := by dsimp only [f]; rw [sig2F_invol, OB5.sig_invol i h511]
    have hfu_sx : OB5.sig i (sig2F (f rL0.sx)) = rL0.sx := by dsimp only [f]; rw [sig2F_invol, OB5.sig_invol i h511]
    change (ECDSAAdd.run A0 List.nil (ECDSAAdd.run P10 List.nil (ECDSAAdd.run Q0 List.nil (toggle1028 uL)))).basis (OB5.sig i (sig2F (f rL0.sy))) =
      (ECDSAAdd.run P10 List.nil (ECDSAAdd.run Q0 List.nil (toggle1028 uL))).basis (OB5.sig i (sig2F (f rL0.sx)))
    rw [hfu_sy, hfu_sx]
    have hcat1 : ECDSAAdd.run P10 List.nil (ECDSAAdd.run Q0 List.nil (toggle1028 uL)) =
        ECDSAAdd.run (Q0 ++ P10) List.nil (toggle1028 uL) := by
      rw [ECDSAAdd.run_append Q0 P10, List.take_nil, List.drop_nil]
    have hcat2 : ECDSAAdd.run A0 List.nil (ECDSAAdd.run (Q0 ++ P10) List.nil (toggle1028 uL)) =
        ECDSAAdd.run (Q0 ++ P10 ++ A0) List.nil (toggle1028 uL) := by
      rw [ECDSAAdd.run_append (Q0 ++ P10) A0, List.take_nil, List.drop_nil]
    rw [hcat1, hcat2, hrun_ag2.2.1 rL0.sy hsy_L, hrun_ag1.2.1 rL0.sx hsx_L]
    simp only [ECDSAAdd.run_append, List.take_nil, List.drop_nil]
    rw [hraw_post]
    exact hmsb0
  -- Apply `envTickRPhys_coupled`!
  obtain ⟨mI2, hc2⟩ := envTickRPhys_coupled env460.toWidths R f hinj i (cuccaroD i) ((carryPhysK i).map base)
    (by rw [hS]; omega) MappedCompressed.base_pool_nodup hhc.1 (by simp [hhc.2])
    (hft.1.map MappedCompressed.base_injective) hnc.1 hcP_pool hnc.2 sP1 sI1 m2 hc1.2.1 hclP hclI hmsb
  dsimp only at hc2
  -- Show `ECDSAAdd.run (renameProgram f (envTickR ... i)) mI2 sI1 = sI_at (L_ideal L6 i) (i - 1)`!
  have hrt_L : ECDSAAdd.run (envTickR env460.toWidths base i) mI2 uL = L_ideal L6 i := by
    have hrt1 := envReverse_roundtrip_logical env460.toWidths x hx0 hx hgw 1 i (by omega) (by rw [hS]; omega) (L_ideal L6 i) List.nil
      (List.replicate (ECDSAAdd.measurementCount (decodeBefore1 base i)) false ++ mI2) hLi.2.1
    simp only [envReverseLogical, envForwardLogical, List.append_nil, List.nil_append] at hrt1
    rw [ECDSAAdd.run_append, List.take_left' (by simp), List.drop_left' (by simp)] at hrt1
    have hdec0 : ECDSAAdd.run (decodeBefore1 base i) (List.replicate (ECDSAAdd.measurementCount (decodeBefore1 base i)) false)
        (ECDSAAdd.run (envTickF env460.toWidths base i ++ packAfter1 base i) List.nil (L_ideal L6 i)) = uL := by
      have htmp := hdec_uL
      rw [← L_ideal_succ L6 i hb.1]
      -- Same roundtrip with `m1 := List.replicate ...`
      have hbas : (ECDSAAdd.run (decodeBefore1 base i) (List.replicate (ECDSAAdd.measurementCount (decodeBefore1 base i)) false) (L_ideal L6 (i + 1))).basis =
          (ECDSAAdd.run (decodeBefore1 base i) m1 (L_ideal L6 (i + 1))).basis :=
        ECDSAAdd.Arithmetic.run_basis_records _ _ _ _ _ rfl
      -- Actually `hrt1` already has the exact `decodeBefore1` phase too: wait, `decodeBefore1` has phase = id!
      rw [L_ideal_succ L6 i hb.1, ECDSAAdd.run_append, List.take_nil, List.drop_nil]
      cases hdue : packDue1 i
      · simp [packAfter1, decodeBefore1, hdue, ECDSAAdd.run]; rfl
      · have hdi := packDue1_true i hdue
        obtain ⟨raw, hraw, hbits⟩ := hLi.2.1
        have hd := encodePrefix_disjoint_envTick env460.toWidths i (by omega) (by rw [hS]; omega)
        have hnext_raw := (envStage_step env460.toWidths base MappedCompressed.base_pool_nodup x i hx0 hx (goodStackW_to_512 hgw) (by omega) (by rw [hS]; omega) raw List.nil hraw).2
        have hcomm := ECDSAAdd.Arithmetic.run_disjoint_commute (encodePrefix1 base i) (envTickF env460.toWidths base i) hd.1 List.nil List.nil raw
        have hsame := ECDSAAdd.Arithmetic.run_basis_records (envTickF env460.toWidths base i) (L_ideal L6 i)
          (ECDSAAdd.run (encodePrefix1 base i) List.nil raw) List.nil List.nil hbits
        have hu_bits : uL.basis = (ECDSAAdd.run (encodePrefix1 base i) List.nil (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw)).basis :=
          hsame.trans (congrArg ECDSAAdd.State.basis hcomm.symm)
        have hleg := envStage_group_legal env460.toWidths base MappedCompressed.base_pool_nodup x (i + 1) (i - 5) (by omega) (by rw [hS]; omega) _ hnext_raw
        have hu_leg : MeasuredCodec5.legalAt (History5.historyMap base (i - 5)) uL.basis := by
          apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
          have h1' : uL.basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) =
              (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw).basis (History5.historyMap base (i - 5) ⟨2 * j.val, by omega⟩) := by
            rw [hu_bits]; exact ECDSAAdd.run_preserves_outside _ List.nil _ _ (encodePrefix_next_disjoint i (by omega) hdue _)
          have h2' : uL.basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) =
              (ECDSAAdd.run (envTickF env460.toWidths base i) List.nil raw).basis (History5.historyMap base (i - 5) ⟨2 * j.val + 1, by omega⟩) := by
            rw [hu_bits]; exact ECDSAAdd.run_preserves_outside _ List.nil _ _ (encodePrefix_next_disjoint i (by omega) hdue _)
          rw [h1', h2']; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg j
        simp only [packAfter1, decodeBefore1, hdue, if_true]
        rw [History5.decode, History5.encode]
        exact MeasuredCodec5.roundtripAt (History5.historyMap base (i - 5))
          (History5.historyMap_injective base MappedCompressed.base_pool_nodup (i - 5) (by omega)) uL List.nil _ hu_leg
    rw [hdec0] at hrt1; exact hrt1
  have hz := envStage5_zero env460.toWidths x i (by omega) (by rw [hS]; omega) (L_ideal L6 i).basis hLi.2.1
  have htz1 : (toggle1028 (L_ideal L6 i)).basis (base (1028 + i)) = false := by
    simp [toggle1028, ECDSAAdd.writeBit, base_ne (1028 + i) 1028 (by omega), hz.1]
  have htz2 : 257 ≤ i → (toggle1028 (L_ideal L6 i)).basis (base (2053 - i)) = false := fun hbig => by
    simp [toggle1028, ECDSAAdd.writeBit, base_ne (2053 - i) 1028 (by omega), hz.2 hbig]
  have hsI2_eq : ECDSAAdd.run (ECDSAAdd.renameProgram f (envTickR env460.toWidths base i)) mI2 sI1 =
      sI_at (L_ideal L6 i) (i - 1) := by
    rw [hsI1_eq]; dsimp only [sI_at]
    rw [hren_comm, run_toggle1028_outside _ hnot1028.2.2.2.2.2, hrt_L,
      ← OB5.pull_step i h511 (toggle1028 (L_ideal L6 i)) htz1 htz2]
  rw [hsI2_eq] at hc2
  refine ⟨?_, hc2.1, fun w hw => (hc2.2.1 w hw).trans (hc1.2.2.1 w hw), fun q hq => (hc2.2.2.1 q hq).trans (hc1.2.2.2 q hq)⟩
  have hph_eq : (sI_at (L_ideal L6 i) (i - 1)).phase = (sI_at (L_ideal L6 (i + 1)) i).phase := by
    rw [sI_at_phase, sI_at_phase, hLi.1, hLi1.1]
  rw [hc2.2.2.2, hc1.1, hph_eq]
  generalize sP.phase = a; generalize (sI_at (L_ideal L6 (i + 1)) i).phase = b; generalize sI1.phase = c
  cases a <;> cases b <;> cases c <;> decide

/-- Helper: `L6` agrees with `L8` on all encoded group wires `g < 35` (`r ≠ 5, 9`), and `L_ideal L6 (5*g+6)`
    still has raw (unpacked) history wires for fused group `35 ≤ g ≤ 70`! -/
theorem L_ideal_raw_fused_bits (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgw : GoodStackW env460.toWidths x)
    (L6 : State) (hst6 : CompressedEnvStage5 env460.toWidths base x 177 L6.basis)
    (h0_6 : L6.basis (base 0) = false) (h1028_6 : L6.basis (base 1028) = true)
    (g : Nat) (hg : g ∈ List.range' 35 36) (j : Fin 5) :
    (sI_at (L_ideal L6 (5 * g + 6)) (5 * g + 5)).basis (rawGroupMap g ⟨2 * j.val, by omega⟩) =
      (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
    (sI_at (L_ideal L6 (5 * g + 6)) (5 * g + 5)).basis (rawGroupMap g ⟨2 * j.val + 1, by omega⟩) =
      (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := by
  have hb : 35 ≤ g ∧ g < 71 := by simpa [List.mem_range'_1] using hg
  have h511 : 5 * g + 5 ≤ 511 := by omega
  have hLg := L_ideal_props x hx0 hx hgw L6 hst6 h0_6 h1028_6 (5 * g + 6) (by omega) (by omega)
  obtain ⟨raw, hraw, hbits⟩ := hLg.2.1
  have hlf := (layout_cert_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg).2.2
  have hbit (r : Fin 10) :
      (sI_at (L_ideal L6 (5 * g + 6)) (5 * g + 5)).basis (rawGroupMap g r) =
      raw.basis (History5.historyMap base (5 * g + 1) r) := by
    have hlf_r := hlf r
    rw [rawGroupMap_eq_base, sI_at_basis, sig2F_base, ob5_sig_base_eq _ _ h511]
    have hinv : ob5SigK (5 * g + 5) (sig2FK (phi449K (historyIdK (5 * g + 1) r))) = historyIdK (5 * g + 1) r := by
      rw [historyId_eq_K] at hlf_r
      have h1 : sig2F (OB5.sig (5 * g + 5) (base (historyIdK (5 * g + 1) r))) = base (phi449K (historyIdK (5 * g + 1) r)) := by
        rw [ob5_sig_base_eq _ _ h511, sig2F_base, hlf_r.1]
      have h2 := congrArg (fun w => OB5.sig (5 * g + 5) (sig2F w)) h1
      dsimp only at h2
      rw [sig2F_invol, OB5.sig_invol _ h511, sig2F_base, ob5_sig_base_eq _ _ h511] at h2
      exact (MappedCompressed.base_injective h2).symm
    rw [hinv]
    have hne1028 : historyIdK (5 * g + 1) r ≠ 1028 := by
      have hr := r.isLt; unfold historyIdK; split_ifs <;> omega
    simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne (base_ne _ 1028 hne1028), hbits]
    have hnot_enc : base (historyIdK (5 * g + 1) r) ∉ ECDSAAdd.wires (encodePrefix1 base (5 * g + 6)) := by
      intro hm
      obtain ⟨m, hm_lt, hdm, r', he⟩ := encodePrefix_mem (5 * g + 6) _ hm
      have hdm' := packDue1_true m hdm
      have hkeq := MappedCompressed.base_injective he
      have hr := r.isLt; have hr' := r'.isLt
      unfold historyIdK History5.historyId at hkeq; split_ifs at hkeq <;> omega
    rw [ECDSAAdd.run_preserves_outside _ List.nil raw _ hnot_enc, History5.historyMap, historyId_eq_K]
  rw [hbit ⟨2 * j.val, by omega⟩, hbit ⟨2 * j.val + 1, by omega⟩]
  have hev : History5.historyId (5 * g + 1) ⟨2 * j.val, by omega⟩ = 5 * g + j.val + 1 := by
    unfold History5.historyId; simp; omega
  have hod : History5.historyId (5 * g + 1) ⟨2 * j.val + 1, by omega⟩ = 1028 + (5 * g + j.val + 1) := by
    unfold History5.historyId; simp [show ¬((2 * j.val + 1) % 2 = 0) by omega]; omega
  rw [History5.historyMap, History5.historyMap, hev, hod]
  exact hraw.2.2.2.1 (5 * g + j.val + 1) (by omega)

attribute [local irreducible] L_ideal envForwardLogical envReverseLogical encodePrefix1 allEncode1
  envClear envPackLast envDecodeLast Codec3.encodeAt Codec3.decodeAt
  pmForwardPre177 pmReversePre177 pmForward460 pmReverse460

/-- Combined `pmForwardPre177` + `pmForward460` + `pmReversePre177` + `pmReverse460` trajectory theorem! -/
theorem pmPre177_trajectory (x : Nat) (hx_odd : x % 2 = 1) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (hgood : GoodStack env460 x) (s : State)
    (hrx : ECDSAAdd.regValue pmXReg s.basis = x)
    (hcl : ∀ w ∈ pool1065, w ∉ pmXReg → s.basis w = false) :
    ∃ (L6 rawCl : State),
      let L7 := L_ideal L6 439
      let Lcl := ECDSAAdd.run (envClear env460) List.nil L7
      let L8 := ECDSAAdd.run (Codec3.encodeAt (codec3Base base)) List.nil Lcl
      L6.phase = s.phase ∧
      CompressedEnvStage5 env460.toWidths base x 177 L6.basis ∧
      L6.basis (base 0) = false ∧ L6.basis (base 1028) = true ∧
      L8.phase = s.phase ∧
      -- 1. `pmForwardPre177` on `s` matches `sI_at L6 176` on `pool1065`
      (∀ mPre : List Bool,
        let t := ECDSAAdd.run pmForwardPre177 mPre s
        t.phase = s.phase ∧
        (∀ q, q ∉ pool1065 → t.basis q = s.basis q) ∧
        (∀ w ∈ pool1065, t.basis w = (sI_at L6 176).basis w)) ∧
      -- 2. `pmReversePre177` roundtrip from any state matching `sI_at L6 176` on `pool1065`
      (∀ (t' : State) (mR : List Bool),
        (∀ w ∈ pool1065, t'.basis w = (sI_at L6 176).basis w) →
        (ECDSAAdd.run pmReversePre177 mR t').phase = t'.phase ∧
        (∀ w ∈ pool1065, (ECDSAAdd.run pmReversePre177 mR t').basis w = s.basis w) ∧
        (∀ q, q ∉ pool1065 → (ECDSAAdd.run pmReversePre177 mR t').basis q = t'.basis q)) ∧
      -- 3. `pmForward460` on `s` matches `sI_at L8 438` on `pool1065`, and `pmReverse460` roundtrip
      (∀ mF : List Bool,
        let t := ECDSAAdd.run pmForward460 mF s
        t.phase = s.phase ∧
        (∀ q, q ∉ pool1065 → t.basis q = s.basis q) ∧
        (∀ w ∈ pool1065, t.basis w = (sI_at L8 438).basis w)) ∧
      (∀ (t' : State) (mR : List Bool),
        (∀ w ∈ pool1065, t'.basis w = (sI_at L8 438).basis w) →
        (ECDSAAdd.run pmReverse460 mR t').phase = t'.phase ∧
        (∀ w ∈ pool1065, (ECDSAAdd.run pmReverse460 mR t').basis w = s.basis w) ∧
        (∀ q, q ∉ pool1065 → (ECDSAAdd.run pmReverse460 mR t').basis q = t'.basis q)) ∧
      -- 4. Terminal clear/pack/decode transitions between `sI_at L7 438` and `sI_at L8 438`
      (∀ mT : List Bool,
        ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) mT (sI_at L7 438) = sI_at L8 438) ∧
      (∀ mT : List Bool,
        ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) mT (sI_at L8 438) = sI_at L7 438) ∧
      -- 5. Encoded history bits at `sI_at L6 176` (`g < 35`) and `sI_at L8 438` (`g < 87`, `codec3`, `clean345`)
      (∀ g < 35, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
        (sI_at L6 176).basis (groupMap g r) =
          (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r)) ∧
      (∀ g < 87, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
        (sI_at L8 438).basis (groupMap g r) =
          (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r)) ∧
      (∀ r : Fin 6,
        (sI_at L8 438).basis (codec3Map r) =
          (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (codec3Base base r)) ∧
      (∀ w ∈ clean345, (sI_at L8 438).basis w = false) ∧
      (sI_at L8 438).basis pmDec1 = false ∧
      (∀ k < 439,
        rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
        rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2) ∧
      (∀ g < 87, MeasuredCodec5.legalAt (History5.historyMap base (5 * g + 1)) rawCl.basis) ∧
      Codec3.legalAt (codec3Base base) rawCl.basis := by
  let s0 : State := ⟨s.phase, fun q => if q ∈ pool1065 then s.basis q else false⟩
  have hs0_agree : ∀ q ∈ pool1065.toFinset, s.basis q = s0.basis q := fun q hq => by
    have hq' := List.mem_toFinset.mp hq; simp [s0, hq']
  have hs0_hin : SkywalkArithmeticInput base x 0 s0.basis := by
    have hdx : ECDSAAdd.regValue (wireBlock base 770 256) s0.basis = x := by
      rw [← hrx]; apply ECDSAAdd.Arithmetic.regValue_congr
      intro q hq; simp only [s0, if_pos (pmOddLift_pool_sub.2.2.1 q hq)]
    have hdy : ECDSAAdd.regValue (wireBlock base 2056 256) s0.basis = 0 := by
      apply (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr
      intro q hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
      have hnp : base k ∉ pool1065 := fun hm => by
        obtain ⟨k', hk', he⟩ := List.mem_map.mp hm
        have hkk : k' = k := MappedCompressed.base_injective he
        rw [hkk] at hk'
        have := (mem_pool1065K_iff k).mp hk'
        simp only [inPool1065K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this; omega
      simp only [s0, if_neg hnp]
    refine ⟨hdx, hdy, fun q _ hnx _ => ?_⟩
    dsimp only [s0]; split_ifs with hp
    · exact hcl q hp hnx
    · rfl
  have hcfg := MappedCompressed.LaneA.laneLogical_config
  have hready := NativeFirstDirect.caller_ready base hcfg.1 x 0 s0.basis hs0_hin
  have hS := env460_toWidths_S
  have hgw := goodStack_toWidths hgood
  obtain ⟨L0, hL0⟩ : ∃ u, ECDSAAdd.run (NativeFirstDirect.forward base) List.nil s0 = u := ⟨_, rfl⟩
  have hL0_first : SkywalkIntegerStage base (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) 1 L0.basis := by
    have hfirst_cmp := NativeFirstDirect.caller_first_stage base hcfg.1 x 0 hx0 hx s0 List.nil hs0_hin
    rw [hL0] at hfirst_cmp
    have hv1 : compactSkywalkStageVirtual base 1 L0.basis = L0.basis := by
      funext q; apply compactSkywalkStage_virtual_outside
      · change q ∉ (wireBlock base 1 258).drop (narrowSkywalkRouteWidth 1)
        have hw1 : narrowSkywalkRouteWidth 1 = 258 := by decide
        rw [hw1, show (wireBlock base 1 258).drop 258 = [] from by
          simpa only [wireBlock_length] using (List.drop_length (l := wireBlock base 1 258))]; simp
      · change q ∉ (wireBlock base 770 258).drop (narrowSkywalkRouteWidth 1)
        have hw1 : narrowSkywalkRouteWidth 1 = 258 := by decide
        rw [hw1, show (wireBlock base 770 258).drop 258 = [] from by
          simpa only [wireBlock_length] using (List.drop_length (l := wireBlock base 770 258))]; simp
    have h1 := hfirst_cmp.1; rwa [hv1] at h1
  have hL0_ph : L0.phase = s0.phase := by
    have hstage0 := ECDSAAdd.Arithmetic.DirectSkywalk.arith_seed_stage0 base hcfg.1 x 0 hx s0 List.nil hs0_hin
    have hseedEq := ECDSAAdd.Arithmetic.directSkywalkLiteralSeed_seed_eq base hcfg.1 x 0 hx s0 List.nil hs0_hin
    rw [← hseedEq] at hstage0
    have hcmp0 := (compactSkywalkStage_zero_iff base (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)) _).mpr hstage0
    have hstep0 := compactSkywalkStageStep base MappedCompressed.base_pool_nodup x ECDSAAdd.p 0
      (by norm_num [ECDSAAdd.p]) hx0 (by norm_num [ECDSAAdd.p]) (by norm_num [ECDSAAdd.p]) hx
      (arith_coprime x hx0 hx) (by omega)
      (ECDSAAdd.run (literalSkywalkSeed (literalSkywalkPoolSeed base) ECDSAAdd.p) List.nil s0) List.nil hcmp0
    have hseedPh := (literalSkywalkSeed_spec (literalSkywalkPoolSeed base) 258 ECDSAAdd.p x
      (literalSkywalkPoolSeed_widths base) (literalSkywalkPoolSeed_valid base MappedCompressed.base_pool_nodup)
      (by decide) (by norm_num [ECDSAAdd.p]) (hx.trans (by norm_num [ECDSAAdd.p])) s0 List.nil hready.1).1
    have href := NativeFirstDirect.forward_reference_eq base MappedCompressed.base_pool_nodup x hx s0 List.nil List.nil hready.1 hready.2
    have href_app : ECDSAAdd.run (NativeFirstDirect.reference base) List.nil s0 =
        ECDSAAdd.run (compactSkywalkTick base 0) List.nil (ECDSAAdd.run (literalSkywalkSeed (literalSkywalkPoolSeed base) ECDSAAdd.p) List.nil s0) := by
      rw [NativeFirstDirect.reference, ECDSAAdd.run_append]; simp only [List.take_nil, List.drop_nil]
    rw [← hL0, href, href_app, hstep0.1, hseedPh]
  have hpull_swap_eq (st : State) (h6 : st.basis (base 1796) = false) (h7 : st.basis (base 1797) = false) :
      ECDSAAdd.pullState swap1796 st = st := by
    apply ECDSAAdd.State.extensionality; · rfl
    funext q; show st.basis (swap1796 q) = st.basis q
    unfold swap1796 liftK; by_cases h16 : 16 ≤ q
    · rw [if_pos h16]
      have hq : base (q - 16) = q := by show (q - 16) + 16 = q; dsimp only [Wire, ECDSAAdd.Wire] at *; omega
      unfold swap1796K; split_ifs with ha hb
      · rw [← hq, ha]; exact h7.trans h6.symm
      · rw [← hq, hb]; exact h6.trans h7.symm
      · rw [show (q - 16) + 16 = q by dsimp only [Wire, ECDSAAdd.Wire] at *; omega]
    · rw [if_neg h16]
  have hs0_swap : ECDSAAdd.pullState swap1796 s0 = s0 := by
    apply hpull_swap_eq
    · have h1796 : base 1796 ∈ pool1065 := base_mem_pool1065 (by decide)
      have hnx : base 1796 ∉ pmXReg := fun hm => by
        obtain ⟨k, hk, he⟩ := List.mem_map.mp hm; simp only [List.mem_range'_1] at hk
        have := MappedCompressed.base_injective he; omega
      simp only [s0, if_pos h1796]; exact hcl _ h1796 hnx
    · have hnp : base 1797 ∉ pool1065 := fun hm => by
        obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
        have hkk : k = 1797 := MappedCompressed.base_injective he; subst hkk
        have := (mem_pool1065K_iff 1797).mp hk; simp [inPool1065K] at this
      simp only [s0, if_neg hnp]
  have hL0_swap : ECDSAAdd.pullState swap1796 L0 = L0 := by
    apply hpull_swap_eq
    · exact (ECDSAAdd.Arithmetic.regValue_zero _ _).mp hL0_first.2.2.2.2.2.1 (base 1796)
        (List.mem_map.mpr ⟨1796, by simp only [List.mem_range'_1]; omega, rfl⟩)
    · exact hL0_first.2.2.2.2.2.2
  have hL0_stage : CompressedEnvStage5 env460.toWidths base x 1 L0.basis :=
    ⟨L0, envStage_of_first env460.toWidths base _ L0.basis hL0_first, by
      have hpd0 : packDue1 0 = false := by decide
      simp only [encodePrefix1, packAfter1, hpd0, Bool.false_eq_true, ↓reduceIte, List.append_nil, ECDSAAdd.run]⟩
  have hpull_ob0 : ECDSAAdd.pullState (OB5.sig 0) L0 = L0 := by
    apply ECDSAAdd.State.extensionality; · rfl
    · funext q; show L0.basis (OB5.sig 0 q) = L0.basis q; rw [OB5.sig_zero]
  obtain ⟨L1, hL1⟩ : ∃ u, ECDSAAdd.run (envForwardLogical env460.toWidths base 1 1) List.nil L0 = u := ⟨_, rfl⟩
  have hst1 := envForwardLogical_stage env460.toWidths x hx0 hx hgw 1 1 (by omega) (by rw [hS]; omega) L0 List.nil hL0_stage
  rw [hL1] at hst1
  have hfix_ob1 : OB5.sig 1 (base 1028) = base 1028 := ob5_sig_fix_lt1285 1 (by omega) 1028 (by omega)
  have hL1_0_1028 : L1.basis (base 0) = false ∧ L1.basis (base 1028) = true := by
    obtain ⟨raw1, hraw1, hL1_bits⟩ := hst1.2
    have hL1_eq : L1.basis = raw1.basis := by
      have hpd0 : packDue1 0 = false := by decide
      have hpd1 : packDue1 1 = false := by decide
      simpa only [encodePrefix1, packAfter1, hpd0, hpd1, Bool.false_eq_true, ↓reduceIte, List.append_nil, ECDSAAdd.run] using hL1_bits
    have hp0 : 0 < ECDSAAdd.p := p_pos
    have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
    have hcls0 := SkywalkTrace.iter_code_classified 0 false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
    dsimp only [ECDSAAdd.SkywalkNat.init, Function.iterate_zero_apply] at hcls0
    have hraw1_0 := hraw1.2.2.2.1 0 (by omega)
    refine ⟨?_, ?_⟩
    · rw [hL1_eq, hraw1_0.1]; dsimp only [Function.iterate_zero_apply]; rw [hcls0.1]; simp [hx_odd]
    · rw [hL1_eq, hraw1_0.2]; dsimp only [Function.iterate_zero_apply]
      cases hc : (SkywalkTrace.code (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int))).2
      · exfalso; have hge := hcls0.2.2.2 (by omega) hc; omega
      · rfl
  have hcp_aSwap : ECDSAAdd.pullState (liftK (ahSwapK 0)) (ECDSAAdd.pullState (OB5.sig 1) (toggle1028 L1)) =
      ECDSAAdd.pullState (OB5.sig 1) (toggle1028 L1) := by
    have hcl1 := envStage5_clean env460.toWidths x 2 (by omega) (by rw [hS]; omega) L1.basis hst1.2
    have hsw2 : env460.toWidths.stageW 2 = 257 := by decide
    have h274_f : L1.basis (base 274) = false := hcl1.1 274 (by omega) (by omega)
    have h275_f : L1.basis (base 275) = false := hcl1.1 275 (by omega) (by omega)
    have htog_z (k : Nat) (hk : k = 0 ∨ k = 274 ∨ k = 1028 ∨ k = 275) : (toggle1028 L1).basis (base k) = false := by
      rcases hk with rfl | rfl | rfl | rfl
      · simp [toggle1028, ECDSAAdd.writeBit, base_ne 0 1028 (by omega), hL1_0_1028.1]
      · simp [toggle1028, ECDSAAdd.writeBit, base_ne 274 1028 (by omega), h274_f]
      · simp [toggle1028, ECDSAAdd.writeBit, hL1_0_1028.2]
      · simp [toggle1028, ECDSAAdd.writeBit, base_ne 275 1028 (by omega), h275_f]
    have hid_eq : ECDSAAdd.pullState (liftK id) (ECDSAAdd.pullState (OB5.sig 1) (toggle1028 L1)) =
        ECDSAAdd.pullState (OB5.sig 1) (toggle1028 L1) := by
      apply ECDSAAdd.State.extensionality; · rfl
      funext q; show (toggle1028 L1).basis (OB5.sig 1 (liftK id q)) = (toggle1028 L1).basis (OB5.sig 1 q)
      have hlid : liftK id q = q := by
        unfold liftK; split_ifs with h16
        · dsimp only [id_eq, Wire, ECDSAAdd.Wire] at *; omega
        · rfl
      rw [hlid]
    conv_rhs => rw [← hid_eq]
    exact checkpoint_pull_eq x 2 (by omega) (by omega) (toggle1028 L1) (liftK id) (liftK (ahSwapK 0)) id (ahSwapK 0)
      (fun _ => rfl) (fun _ => rfl) (fun k hne => by
        have hh0 : hSwapK 0 k = k := hSwapK_fix (by omega) (by omega)
        have hah : ahSwapK 0 k = aSwapK k := by unfold ahSwapK; rw [hh0]
        rw [hah] at hne ⊢
        by_cases h0 : k = 274
        · subst h0; exact ⟨by decide, by decide, by decide, htog_z 274 (by simp), htog_z 0 (by simp)⟩
        by_cases h1 : k = 0
        · subst h1; exact ⟨by decide, by decide, by decide, htog_z 0 (by simp), htog_z 274 (by simp)⟩
        by_cases h2 : k = 275
        · subst h2; exact ⟨by decide, by decide, by decide, htog_z 275 (by simp), htog_z 1028 (by simp)⟩
        by_cases h3 : k = 1028
        · subst h3; exact ⟨by decide, by decide, by decide, htog_z 1028 (by simp), htog_z 275 (by simp)⟩
        · have hf : aSwapK k = k := aSwapK_fix h0 h1 h2 h3
          rw [hf] at hne; exact absurd rfl hne)
  obtain ⟨L6, hL6_ph, hst6, hrunH, hrevH⟩ :=
    pmHSegs_correct_gen x hx0 hx hgw hSegs440 0 2 L1 List.nil (by omega) checkHSegs440_true hst1.2
  rw [show 2 - 1 = 1 from rfl] at hrunH hrevH
  have hL6_0_1028 : L6.basis (base 0) = false ∧ L6.basis (base 1028) = true := by
    obtain ⟨raw6, hraw6, hbits6⟩ := hst6
    have hp0 : 0 < ECDSAAdd.p := p_pos
    have hpodd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
    have hcls0 := SkywalkTrace.iter_code_classified 0 false false (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p) hp0 hpodd
    dsimp only [ECDSAAdd.SkywalkNat.init, Function.iterate_zero_apply] at hcls0
    have hraw6_0 := hraw6.2.2.2.1 0 (by omega)
    have hnot_enc (k : Nat) (hk : k = 0 ∨ k = 1028) : base k ∉ ECDSAAdd.wires (encodePrefix1 base 177) := by
      intro hm; obtain ⟨m, _, hdm, r, he⟩ := encodePrefix_mem 177 _ hm
      have hdm' := packDue1_true m hdm; have hkeq := MappedCompressed.base_injective he
      have hr := r.isLt; unfold History5.historyId at hkeq; rcases hk with rfl | rfl <;> (split_ifs at hkeq <;> omega)
    refine ⟨?_, ?_⟩
    · rw [hbits6, ECDSAAdd.run_preserves_outside _ List.nil raw6 _ (hnot_enc 0 (Or.inl rfl)), hraw6_0.1]
      dsimp only [Function.iterate_zero_apply]; rw [hcls0.1]; simp [hx_odd]
    · rw [hbits6, ECDSAAdd.run_preserves_outside _ List.nil raw6 _ (hnot_enc 1028 (Or.inr rfl)), hraw6_0.2]
      dsimp only [Function.iterate_zero_apply]
      cases hc : (SkywalkTrace.code (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int))).2
      · exfalso; have hge := hcls0.2.2.2 (by omega) hc; omega
      · rfl
  obtain ⟨L7, hL7⟩ : ∃ u, L_ideal L6 439 = u := ⟨_, rfl⟩
  obtain ⟨Lcl, hLcl⟩ : ∃ u, ECDSAAdd.run (envClear env460) List.nil L7 = u := ⟨_, rfl⟩
  obtain ⟨L8, hL8⟩ : ∃ u, ECDSAAdd.run (Codec3.encodeAt (codec3Base base)) List.nil Lcl = u := ⟨_, rfl⟩
  have hL7_props := L_ideal_props x hx0 hx hgw L6 hst6 hL6_0_1028.1 hL6_0_1028.2 439 (by omega) (le_refl 439)
  rw [hL7] at hL7_props
  obtain ⟨rawCl, hL8_ph, hL8_bits, hraw_g, hraw_z, hraw_leg, hraw_c3_leg, hL8_rev⟩ :=
    env460_clear_pack_logical x hx0 hx hgood L7 List.nil List.nil hL7_props.2.1
  rw [hLcl, hL8] at hL8_ph hL8_bits hL8_rev
  have hL6_ph_s : L6.phase = s.phase := hL6_ph.trans (hst1.1.trans hL0_ph)
  have hL8_ph_s : L8.phase = s.phase := hL8_ph.trans (hL7_props.1.trans hL6_ph_s)
  have hnot1028_cl : base 1028 ∉ ECDSAAdd.wires (envClear env460) := by
    rw [envClear, env460_S.1, skywalkTerminalClear_wires]
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h) <;> (have := MappedCompressed.base_injective h; omega)
  have hnot1028_c3 : base 1028 ∉ ECDSAAdd.wires (Codec3.encodeAt (codec3Base base)) ∧
      base 1028 ∉ ECDSAAdd.wires (Codec3.decodeAt (codec3Base base)) := by
    constructor
    · intro hm
      obtain ⟨r, _, he⟩ := Finset.mem_image.mp ((Codec3.supportAt (codec3Base base)).1 hm)
      have h := MappedCompressed.base_injective he; have hr := r.isLt; unfold codec3Id at h; split_ifs at h <;> omega
    · intro hm
      obtain ⟨r, _, he⟩ := Finset.mem_image.mp ((Codec3.supportAt (codec3Base base)).2 hm)
      have h := MappedCompressed.base_injective he; have hr := r.isLt; unfold codec3Id at h; split_ifs at h <;> omega
  -- `pmForwardPre177` on `s0` gives `sI_at L6 176` for ANY `mPre`!
  have hrun_pre_s0 : ∀ mPre : List Bool, ECDSAAdd.run pmForwardPre177 mPre s0 = sI_at L6 176 := by
    intro mPre
    have hpre_eq : ECDSAAdd.run pmForwardPre177 List.nil s0 = sI_at L6 176 := by
      unfold pmForwardPre177
      simp only [ECDSAAdd.run_append, List.take_nil, List.drop_nil]
      have hpPre : ECDSAAdd.run (ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base)) List.nil s0 = L0 := by
        conv_lhs => rw [← hs0_swap]
        rw [run_rename_invol swap1796 swap1796_invol, hL0]; exact hL0_swap
      have hpT1 : ECDSAAdd.run (envForwardOB5 env460.toWidths 1 1) List.nil L0 = ECDSAAdd.pullState (OB5.sig 1) L1 := by
        conv_lhs => rw [← hpull_ob0]
        have h := envForwardOB5_gen env460.toWidths x hx0 hx hgw 1 1 (by omega) (by rw [hS]; omega) L0 List.nil hL0_stage
        rw [show 1 - 1 = 0 from rfl, show 1 + 1 - 1 = 1 from rfl, hL1] at h; exact h
      have hpX : ECDSAAdd.run [Instr.X (base 1028)] List.nil (ECDSAAdd.pullState (OB5.sig 1) L1) =
          ECDSAAdd.pullState (OB5.sig 1) (toggle1028 L1) := by
        rw [run_X_toggle1028, ← toggle1028_pullState _ (OB5.sig_invol 1 (by omega)) hfix_ob1]
      rw [hpPre, hpT1, hpX, ← hcp_aSwap, hrunH, ← checkpoint_177 x L6 hst6]; rfl
    -- Basis independent of `mPre`, and phase equals `s0.phase` = `L6.phase`!
    obtain ⟨m123, mH, h1⟩ := split_run _ (pmForwardHSegs hSegs440) mPre s0
    obtain ⟨m12, mX, h2⟩ := split_run _ ([Instr.X (base 1028)]) m123 s0
    obtain ⟨m1, mT1, h3⟩ := split_run _ (envForwardOB5 env460.toWidths 1 1) m12 s0
    have hph_pre : (ECDSAAdd.run pmForwardPre177 mPre s0).phase = s0.phase := by
      -- Exact same phase chain as `pmForward460_correct`!
      have hL0_m : (ECDSAAdd.run (NativeFirstDirect.forward base) m1 s0).phase = s0.phase ∧
          (ECDSAAdd.run (NativeFirstDirect.forward base) m1 s0).basis = L0.basis := by
        have hbas := ECDSAAdd.Arithmetic.run_basis_records (NativeFirstDirect.forward base) s0 s0 m1 List.nil rfl
        rw [hL0] at hbas
        have href1 := NativeFirstDirect.forward_reference_eq base MappedCompressed.base_pool_nodup x hx s0 m1 List.nil hready.1 hready.2
        have href0 := NativeFirstDirect.forward_reference_eq base MappedCompressed.base_pool_nodup x hx s0 List.nil List.nil hready.1 hready.2
        rw [hL0] at href0
        exact ⟨by rw [href1, ← href0]; exact hL0_ph, hbas⟩
      have hL0_eq : ECDSAAdd.run (NativeFirstDirect.forward base) m1 s0 = L0 :=
        ECDSAAdd.State.extensionality _ _ (hL0_m.1.trans hL0_ph.symm) hL0_m.2
      have hpPre : ECDSAAdd.run (ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base)) m1 s0 = L0 := by
        conv_lhs => rw [← hs0_swap]
        rw [run_rename_invol swap1796 swap1796_invol, hL0_eq]; exact hL0_swap
      have hL1_eq : ECDSAAdd.run (envForwardLogical env460.toWidths base 1 1) mT1 L0 = L1 := by
        have hst1' := envForwardLogical_stage env460.toWidths x hx0 hx hgw 1 1 (by omega) (by rw [hS]; omega) L0 mT1 hL0_stage
        have hbas1 := ECDSAAdd.Arithmetic.run_basis_records (envForwardLogical env460.toWidths base 1 1) L0 L0 mT1 List.nil rfl
        rw [hL1] at hbas1
        exact ECDSAAdd.State.extensionality _ _ (hst1'.1.trans hst1.1.symm) hbas1
      have hpT1 : ECDSAAdd.run (envForwardOB5 env460.toWidths 1 1) mT1 L0 = ECDSAAdd.pullState (OB5.sig 1) L1 := by
        conv_lhs => rw [← hpull_ob0]
        have h := envForwardOB5_gen env460.toWidths x hx0 hx hgw 1 1 (by omega) (by rw [hS]; omega) L0 mT1 hL0_stage
        rw [show 1 - 1 = 0 from rfl, show 1 + 1 - 1 = 1 from rfl, hL1_eq] at h; exact h
      have hpX : ECDSAAdd.run [Instr.X (base 1028)] mX (ECDSAAdd.pullState (OB5.sig 1) L1) =
          ECDSAAdd.pullState (OB5.sig 1) (toggle1028 L1) := by
        rw [run_X_toggle1028, ← toggle1028_pullState _ (OB5.sig_invol 1 (by omega)) hfix_ob1]
      obtain ⟨L6', hL6'_ph, _, hrunH', _⟩ :=
        pmHSegs_correct_gen x hx0 hx hgw hSegs440 0 2 L1 mH (by omega) checkHSegs440_true hst1.2
      rw [show 2 - 1 = 1 from rfl] at hrunH'
      have hpm_un : pmForwardPre177 = ((ECDSAAdd.renameProgram swap1796 (NativeFirstDirect.forward base) ++
          envForwardOB5 env460.toWidths 1 1) ++ [Instr.X (base 1028)]) ++ pmForwardHSegs hSegs440 := by
        simp only [pmForwardPre177, List.append_assoc]
      rw [hpm_un, h1, h2, h3, hpPre, hpT1, hpX, ← hcp_aSwap, hrunH']
      exact hL6'_ph.trans (hst1.1.trans hL0_ph)
    apply ECDSAAdd.State.extensionality
    · exact hph_pre.trans hL6_ph_s.symm
    · exact (ECDSAAdd.Arithmetic.run_basis_records pmForwardPre177 s0 s0 mPre List.nil rfl).trans (congrArg ECDSAAdd.State.basis hpre_eq)
  -- `pmReversePre177` on `sI_at L6 176` restores `s0`!
  have hrev_pre_s0 : ∀ mR : List Bool, ECDSAAdd.run pmReversePre177 mR (sI_at L6 176) = s0 := by
    intro mR
    have hpm_un : pmReversePre177 = ((pmReverseHSegs hSegs440 ++ [Instr.X (base 1028)]) ++
        envReverseOB5 env460.toWidths 1 1) ++ ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base) := by
      simp only [pmReversePre177, List.append_assoc]
    rw [hpm_un]
    obtain ⟨mRH1X, mRpre, h4⟩ := split_run _ (ECDSAAdd.renameProgram swap1796 (NativeFirstKnown.inverse base)) mR (sI_at L6 176); rw [h4]
    obtain ⟨mRHX, mRT1, h5⟩ := split_run _ (envReverseOB5 env460.toWidths 1 1) mRH1X (sI_at L6 176); rw [h5]
    obtain ⟨mRH, mRX, h6⟩ := split_run (pmReverseHSegs hSegs440) ([Instr.X (base 1028)]) mRHX (sI_at L6 176); rw [h6]
    rw [show sI_at L6 176 = ECDSAAdd.pullState (liftK (ahSwapK 34)) (ECDSAAdd.pullState (OB5.sig 176) (toggle1028 L6)) from checkpoint_177 x L6 hst6]
    rw [hrevH mRH, hcp_aSwap, run_X_toggle1028, ← toggle1028_pullState _ (OB5.sig_invol 1 (by omega)) hfix_ob1, toggle1028_invol]
    have hstep_rt1 : ECDSAAdd.run (envReverseOB5 env460.toWidths 1 1) mRT1 (ECDSAAdd.pullState (OB5.sig 1) L1) = L0 := by
      have hr := envReverseOB5_gen env460.toWidths x hx0 hx hgw 1 1 (by omega) (by rw [hS]; omega) L0 L1 List.nil mRT1 hL0_stage
        (fun q _ => congrArg (fun st => st.basis q) hL1.symm)
      rw [show 1 + 1 - 1 = 1 from rfl, show 1 - 1 = 0 from rfl] at hr
      rw [hr, ← hL1, envReverse_roundtrip_logical env460.toWidths x hx0 hx hgw 1 1 (by omega) (by rw [hS]; omega) L0 List.nil mRT1 hL0_stage, hpull_ob0]
    rw [hstep_rt1]
    conv_lhs => rw [← hL0_swap]
    rw [run_rename_invol swap1796 swap1796_invol, ← hL0]
    rw [NativeFirstKnown.inverse_roundtrip base MappedCompressed.base_pool_nodup x s0 List.nil mRpre hready.1]
    exact hs0_swap
  -- Terminal clear+pack / decode+clear transitions!
  have hterm_F : ∀ mT : List Bool,
      ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) mT (sI_at L7 438) = sI_at L8 438 := by
    intro mT
    have hren : ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460) =
        ECDSAAdd.renameProgram sig2F (envClear env460) ++ ECDSAAdd.renameProgram sig2F (envPackLast env460) := List.map_append
    rw [hren]
    obtain ⟨mCl, mPk, hsp⟩ := split_run _ _ mT (sI_at L7 438); rw [hsp]
    have hcl_m : ECDSAAdd.measurementCount (envClear env460) = 0 := (envClear_counts env460).2.1
    have hcl_eq : ECDSAAdd.run (envClear env460) mCl L7 = Lcl := by
      rw [← hLcl]; have := ECDSAAdd.run_take (envClear env460) mCl L7; rw [hcl_m, List.take_zero] at this; exact this.symm
    have hpk_eq : ECDSAAdd.run (Codec3.encodeAt (codec3Base base)) mPk Lcl = L8 := by
      obtain ⟨_, hL8_ph', _, _, _, _, _, _⟩ := env460_clear_pack_logical x hx0 hx hgood L7 List.nil mPk hL7_props.2.1
      rw [hLcl] at hL8_ph'
      have hbas_pk := ECDSAAdd.Arithmetic.run_basis_records (Codec3.encodeAt (codec3Base base)) Lcl Lcl mPk List.nil rfl
      rw [hL8] at hbas_pk
      exact ECDSAAdd.State.extensionality _ _ (hL8_ph'.trans hL8_ph.symm) hbas_pk
    dsimp only [sI_at]
    rw [run_rename_invol sig2F sig2F_invol]
    have hcl_ren : envClear env460 = ECDSAAdd.renameProgram (OB5.sig 438) (envClear env460) := (envClear_rename env460).symm
    conv_lhs => rw [hcl_ren]
    rw [OB5.run_rename 438 (by omega), run_toggle1028_outside _ hnot1028_cl, hcl_eq,
      run_rename_invol sig2F sig2F_invol, envPackLast_env460, OB5.run_rename 438 (by omega),
      run_toggle1028_outside _ hnot1028_c3.1, hpk_eq]
  have hterm_R : ∀ mT : List Bool,
      ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) mT (sI_at L8 438) = sI_at L7 438 := by
    intro mT
    have hren : ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460) =
        ECDSAAdd.renameProgram sig2F (envDecodeLast env460) ++ ECDSAAdd.renameProgram sig2F (envClear env460) := List.map_append
    rw [hren]
    obtain ⟨mDec, mCl, hsp⟩ := split_run _ _ mT (sI_at L8 438); rw [hsp]
    dsimp only [sI_at]
    rw [run_rename_invol sig2F sig2F_invol, envDecodeLast_env460, OB5.run_rename 438 (by omega),
      run_toggle1028_outside _ hnot1028_c3.2, run_rename_invol sig2F sig2F_invol]
    have hcl_ren : envClear env460 = ECDSAAdd.renameProgram (OB5.sig 438) (envClear env460) := (envClear_rename env460).symm
    conv_lhs => rw [hcl_ren]
    rw [OB5.run_rename 438 (by omega), run_toggle1028_outside _ hnot1028_cl, hL8_rev mDec mCl]
  -- `pmForward460` on `s0` gives `sI_at L8 438`, and `pmReverse460` on `sI_at L8 438` gives `s0`!
  have hpmF_s0 : ∀ mF : List Bool, ECDSAAdd.run pmForward460 mF s0 = sI_at L8 438 := by
    intro mF
    have hdef : pmForward460 = (pmForwardPre177 ++ ECDSAAdd.renameProgram sig2F (envForwardOB5 env460.toWidths 177 262)) ++
        ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460) := by
      unfold pmForward460 pmForwardPre177
      rw [List.append_assoc (envForwardOB5 env460.toWidths 177 262), renameProgram_append_local]
      simp only [List.append_assoc]
    rw [hdef]
    obtain ⟨mA, mT, h1⟩ := split_run _ _ mF s0; rw [h1]
    obtain ⟨mPre, m6, h2⟩ := split_run _ _ mA s0; rw [h2, hrun_pre_s0 mPre]
    have hnot1028_6 := ob5_seg_not_1028 177 262 (by omega) (by omega)
    have hfix176 : OB5.sig 176 (base 1028) = base 1028 := ob5_sig_fix_lt1285 176 (by omega) 1028 (by omega)
    have hfix438 : OB5.sig 438 (base 1028) = base 1028 := ob5_sig_fix_lt1285 438 (by omega) 1028 (by omega)
    have hL7_m6 : ECDSAAdd.run (envForwardLogical env460.toWidths base 177 262) m6 L6 = L7 := by
      have hst7' := envForwardLogical_stage env460.toWidths x hx0 hx hgw 262 177 (by omega) (by rw [hS]) L6 m6 hst6
      have hL7_def : ECDSAAdd.run (envForwardLogical env460.toWidths base 177 262) List.nil L6 = L7 := by
        rw [← hL7]; unfold L_ideal; rfl
      have hbas7 := ECDSAAdd.Arithmetic.run_basis_records (envForwardLogical env460.toWidths base 177 262) L6 L6 m6 List.nil rfl
      rw [hL7_def] at hbas7
      exact ECDSAAdd.State.extensionality _ _ (hst7'.1.trans hL7_props.1.symm) hbas7
    have hp6 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envForwardOB5 env460.toWidths 177 262)) m6 (sI_at L6 176) = sI_at L7 438 := by
      dsimp only [sI_at]
      rw [run_rename_invol sig2F sig2F_invol, toggle1028_pullState _ (OB5.sig_invol 176 (by omega)) hfix176,
        run_toggle1028_outside _ hnot1028_6.1]
      have h := envForwardOB5_gen env460.toWidths x hx0 hx hgw 262 177 (by omega) (by rw [hS]) L6 m6 hst6
      rw [show 177 - 1 = 176 from rfl, show 177 + 262 - 1 = 438 from rfl, hL7_m6] at h
      rw [h, ← toggle1028_pullState _ (OB5.sig_invol 438 (by omega)) hfix438]
    rw [hp6, hterm_F mT]
  have hpmR_s0 : ∀ mR : List Bool, ECDSAAdd.run pmReverse460 mR (sI_at L8 438) = s0 := by
    intro mR
    have hdef : pmReverse460 = (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460) ++
        ECDSAAdd.renameProgram sig2F (envReverseOB5 env460.toWidths 177 262)) ++ pmReversePre177 := by
      unfold pmReverse460 pmReversePre177
      rw [renameProgram_append_local]
      simp only [List.append_assoc]
    rw [hdef]
    obtain ⟨mA, mPre, h1⟩ := split_run _ _ mR (sI_at L8 438); rw [h1]
    obtain ⟨mT, m6, h2⟩ := split_run _ _ mA (sI_at L8 438); rw [h2, hterm_R mT]
    have hnot1028_6 := ob5_seg_not_1028 177 262 (by omega) (by omega)
    have hfix176 : OB5.sig 176 (base 1028) = base 1028 := ob5_sig_fix_lt1285 176 (by omega) 1028 (by omega)
    have hfix438 : OB5.sig 438 (base 1028) = base 1028 := ob5_sig_fix_lt1285 438 (by omega) 1028 (by omega)
    have hp6 : ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envReverseOB5 env460.toWidths 177 262)) m6 (sI_at L7 438) = sI_at L6 176 := by
      dsimp only [sI_at]
      rw [run_rename_invol sig2F sig2F_invol, toggle1028_pullState _ (OB5.sig_invol 438 (by omega)) hfix438,
        run_toggle1028_outside _ hnot1028_6.2]
      have hL7_def : ECDSAAdd.run (envForwardLogical env460.toWidths base 177 262) List.nil L6 = L7 := by
        rw [← hL7]; unfold L_ideal; rfl
      have hr := envReverseOB5_gen env460.toWidths x hx0 hx hgw 262 177 (by omega) (by rw [hS]) L6 L7 List.nil m6 hst6 (fun q _ => congrArg (fun st => st.basis q) hL7_def.symm)
      rw [show 177 + 262 - 1 = 438 from rfl, show 177 - 1 = 176 from rfl] at hr
      rw [hr, ← hL7_def, envReverse_roundtrip_logical env460.toWidths x hx0 hx hgw 262 177 (by omega) (by rw [hS]) L6 List.nil m6 hst6,
        ← toggle1028_pullState _ (OB5.sig_invol 176 (by omega)) hfix176]
    rw [hp6, hrev_pre_s0 mPre]
  -- Now prove the `sI_at L8 438` and `sI_at L6 176` bit facts!
  have h8_gm : ∀ g < 87, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      (sI_at L8 438).basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r) := by
    intro g hg r h5 h9
    have hphi : sI_at L8 438 = ECDSAAdd.pullState phi449Inv (toggle1028 L8) := pullState_phi449Inv (toggle1028 L8)
    rw [hphi]
    show (toggle1028 L8).basis (phi449Inv (groupMap g r)) = _
    have hgm : groupMap g r = phi449 (History5.historyMap base (5 * g + 1) r) := by unfold groupMap; rw [if_neg h5, if_neg h9]
    have hne : History5.historyMap base (5 * g + 1) r ≠ base 1028 := fun e => by
      have h := MappedCompressed.base_injective e; have hr := r.isLt; unfold History5.historyId at h; split_ifs at h <;> omega
    rw [hgm, phi449_left_inv]; simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne hne]; rw [hL8_bits]
  have h8_c3 : ∀ r : Fin 6,
      (sI_at L8 438).basis (codec3Map r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (codec3Base base r) := by
    intro r
    have hphi : sI_at L8 438 = ECDSAAdd.pullState phi449Inv (toggle1028 L8) := pullState_phi449Inv (toggle1028 L8)
    rw [hphi]
    show (toggle1028 L8).basis (phi449Inv (codec3Map r)) = _
    have hne : codec3Base base r ≠ base 1028 := fun e => by
      have h := MappedCompressed.base_injective e; have hr := r.isLt; unfold codec3Id at h; split_ifs at h <;> omega
    rw [codec3Map, phi449_left_inv]; simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne hne]; rw [hL8_bits]
  have h8_clean : ∀ w ∈ clean345, (sI_at L8 438).basis w = false := by
    intro w hw
    have hphi : sI_at L8 438 = ECDSAAdd.pullState phi449Inv (toggle1028 L8) := pullState_phi449Inv (toggle1028 L8)
    rw [hphi]; show (toggle1028 L8).basis (phi449Inv w) = false
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    rw [phi449Inv_base]
    have hchk := clean345K_inv_prop k hk
    have hne1028 : base (phi449InvK k) ≠ base 1028 := base_ne _ 1028 (by rcases hchk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> omega)
    simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne hne1028]; rw [hL8_bits]
    have hall88 := allEncode90_clean_slots rawCl hraw_leg hraw_c3_leg
    rcases hchk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hmod⟩
    · have hnot : base (phi449InvK k) ∉ ECDSAAdd.wires (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) := by
        rw [ECDSAAdd.wires_append, Finset.mem_union]; rintro (hm | hm)
        · obtain ⟨j, _, hmj⟩ := allEncode1_member base 87 _ hm
          obtain ⟨r, he⟩ := History5.history_gate_mem base (5 * j + 1) _ (Or.inl rfl) _ hmj
          have := MappedCompressed.base_injective he; have hr := r.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
        · obtain ⟨r, _, he⟩ := Finset.mem_image.mp ((Codec3.supportAt (codec3Base base)).1 hm)
          have h := MappedCompressed.base_injective he; have hr := r.isLt; unfold codec3Id at h; split_ifs at h <;> omega
      rw [hall88.2.2 _ hnot]; exact hraw_z _ (Or.inl ⟨h1, h2⟩)
    · have hnot : base (phi449InvK k) ∉ ECDSAAdd.wires (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) := by
        rw [ECDSAAdd.wires_append, Finset.mem_union]; rintro (hm | hm)
        · obtain ⟨j, _, hmj⟩ := allEncode1_member base 87 _ hm
          obtain ⟨r, he⟩ := History5.history_gate_mem base (5 * j + 1) _ (Or.inl rfl) _ hmj
          have := MappedCompressed.base_injective he; have hr := r.isLt; unfold History5.historyId at this; split_ifs at this <;> omega
        · obtain ⟨r, _, he⟩ := Finset.mem_image.mp ((Codec3.supportAt (codec3Base base)).1 hm)
          have h := MappedCompressed.base_injective he; have hr := r.isLt; unfold codec3Id at h; split_ifs at h <;> omega
      rw [hall88.2.2 _ hnot]; exact hraw_z _ (Or.inr ⟨h1, h2⟩)
    · set g := (phi449InvK k - 1029) / 5
      rcases hmod with hm2 | hm4
      · have heq : base (phi449InvK k) = History5.historyMap base (5 * g + 1) 5 := by
          apply congrArg base; change phi449InvK k = History5.historyId (5 * g + 1) 5; unfold History5.historyId; split_ifs <;> omega
        rw [heq]; exact (hall88.1 g (by omega)).1
      · have heq : base (phi449InvK k) = History5.historyMap base (5 * g + 1) 9 := by
          apply congrArg base; change phi449InvK k = History5.historyId (5 * g + 1) 9; unfold History5.historyId; split_ifs <;> omega
        rw [heq]; exact (hall88.1 g (by omega)).2
  have h8_dec1 : (sI_at L8 438).basis pmDec1 = false := by
    have h1 : pmDec1 = codec3Map 5 := rfl
    have h2 : codec3Base base 5 = base 1466 := congrArg base (by decide)
    rw [h1, h8_c3 5, h2]
    exact (allEncode90_clean_slots rawCl hraw_leg hraw_c3_leg).2.1
  have h6_gm : ∀ g < 35, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      (sI_at L6 176).basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r) := by
    intro g hg r h5 h9
    rw [← h8_gm g (by omega) r h5 h9]
    have hgm : groupMap g r = base (phi449K (historyIdK (5 * g + 1) r)) := by
      rw [groupMap_eq_base]; unfold groupMapK; rw [if_neg h5, if_neg h9]
    have hex := (layout_extra_facts.1 g hg r).2.2 h5 h9
    have hinv176 : ob5SigK 176 (sig2FK (phi449K (historyIdK (5 * g + 1) r))) = historyIdK (5 * g + 1) r := by
      have h1 : sig2F (OB5.sig 176 (base (historyIdK (5 * g + 1) r))) = base (phi449K (historyIdK (5 * g + 1) r)) := by
        rw [ob5_sig_base_eq 176 _ (by omega), sig2F_base, hex.1]
      have h2 := congrArg (fun w => OB5.sig 176 (sig2F w)) h1
      dsimp only at h2
      rw [sig2F_invol, OB5.sig_invol 176 (by omega), sig2F_base, ob5_sig_base_eq 176 _ (by omega)] at h2
      exact (MappedCompressed.base_injective h2).symm
    have hinv438 : ob5SigK 438 (sig2FK (phi449K (historyIdK (5 * g + 1) r))) = historyIdK (5 * g + 1) r := by
      have h1 : phi449Inv (phi449 (base (historyIdK (5 * g + 1) r))) = base (historyIdK (5 * g + 1) r) := phi449_left_inv _
      rw [phi449_base, phi449Inv_base] at h1
      exact MappedCompressed.base_injective h1
    rw [hgm, sI_at_basis, sI_at_basis, sig2F_base, ob5_sig_base_eq 176 _ (by omega), ob5_sig_base_eq 438 _ (by omega),
      hinv176, hinv438]
    set l := historyIdK (5 * g + 1) r
    have hl_rng : (1 ≤ l ∧ l ≤ 175) ∨ (1029 ≤ l ∧ l ≤ 1203) := by
      have hr := r.isLt; dsimp only [l]; unfold historyIdK; split_ifs <;> omega
    have hne1028 : base l ≠ base 1028 := base_ne l 1028 (by omega)
    simp only [toggle1028, ECDSAAdd.writeBit, Function.update_of_ne hne1028]
    -- Show `L6.basis (base l) = L8.basis (base l)` because none of `envForwardLogical 177 262`, `envClear`, `Codec3.encodeAt` touch `base l`!
    have hnot_step : ∀ j, 177 ≤ j → j < 439 → base l ∉ ECDSAAdd.wires (envTickF env460.toWidths base j ++ packAfter1 base j) := by
      intro j hj1 hj2 hm
      rw [ECDSAAdd.wires_append, Finset.mem_union] at hm
      rcases hm with hm | hm
      · have hsup := (envTick_support env460.toWidths base j (by rw [hS]; omega) MappedCompressed.base_pool_nodup).1 hm
        obtain ⟨k2, hq2, hk2⟩ := envTickLayout_mem env460.toWidths base j (by rw [hS]; omega) _ (List.mem_toFinset.mp hsup)
        have hkeq := MappedCompressed.base_injective hq2
        have hp : skywalkPoolPreviousId j = j - 1 := by simp [skywalkPoolPreviousId, show j ≠ 0 by omega]
        have hwb := env460.toWidths.width_bounds j (by rw [hS]; omega)
        rw [hp] at hk2; omega
      · unfold packAfter1 at hm; split_ifs at hm with hdue
        · have hdi := packDue1_true j hdue
          obtain ⟨r', _, he⟩ := Finset.mem_image.mp ((MeasuredCodec5.supportAt (History5.historyMap base (j - 5))).1 hm)
          have hkeq := MappedCompressed.base_injective he
          have hr' := r'.isLt; unfold History5.historyId at hkeq; split_ifs at hkeq <;> omega
        · simp [ECDSAAdd.wires] at hm
    have hL6_L7 : L7.basis (base l) = L6.basis (base l) := by
      have hgen : ∀ k ≤ 262, (L_ideal L6 (177 + k)).basis (base l) = L6.basis (base l) := by
        intro k; induction k with
        | zero => intro _; rw [Nat.add_zero, L_ideal_177]
        | succ k ih =>
          intro hle
          rw [show 177 + (k + 1) = (177 + k) + 1 by omega, L_ideal_succ L6 (177 + k) (by omega),
            ECDSAAdd.run_preserves_outside _ List.nil _ _ (hnot_step (177 + k) (by omega) (by omega))]
          exact ih (by omega)
      rw [← hL7]; exact hgen 262 (le_refl 262)
    have hnot_cl : base l ∉ ECDSAAdd.wires (envClear env460) := by
      rw [envClear, env460_S.1, skywalkTerminalClear_wires]
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h) <;> (have := MappedCompressed.base_injective h; omega)
    have hnot_c3 : base l ∉ ECDSAAdd.wires (Codec3.encodeAt (codec3Base base)) := by
      intro hm; obtain ⟨r', _, he⟩ := Finset.mem_image.mp ((Codec3.supportAt (codec3Base base)).1 hm)
      have h := MappedCompressed.base_injective he; have hr' := r'.isLt; unfold codec3Id at h; split_ifs at h <;> omega
    rw [← hL8, ← hLcl, ECDSAAdd.run_preserves_outside _ List.nil _ _ hnot_c3,
      ECDSAAdd.run_preserves_outside _ List.nil _ _ hnot_cl, hL6_L7]
  -- Assemble final conjunctions using `run_agrees_on_pool`!
  refine ⟨L6, rawCl, ?_⟩
  dsimp only
  rw [hL7, hLcl, hL8]
  refine ⟨hL6_ph_s, hst6, hL6_0_1028.1, hL6_0_1028.2, hL8_ph_s, ?_, ?_, ?_, ?_, hterm_F, hterm_R,
    h6_gm, h8_gm, h8_c3, h8_clean, h8_dec1, hraw_g, hraw_leg, hraw_c3_leg⟩
  · intro mPre
    have hag := run_agrees_on_pool pmForwardPre177 pool1065.toFinset pmForwardPre177_static.2.2.2.1 mPre s s0 hs0_agree
    have hs0_ph : s0.phase = s.phase := rfl
    refine ⟨by rw [hag.1, hrun_pre_s0 mPre, sI_at_phase, hL6_ph_s, hs0_ph]; cases s.phase <;> decide,
      fun q hq => hag.2.2 q (fun hm => hq (List.mem_toFinset.mp hm)),
      fun w hw => by rw [hag.2.1 w (List.mem_toFinset.mpr hw), hrun_pre_s0 mPre]⟩
  · intro t' mR ht'
    have hag := run_agrees_on_pool pmReversePre177 pool1065.toFinset pmReversePre177_static.2.2.2.2 mR t' (sI_at L6 176)
      (fun q hq => ht' q (List.mem_toFinset.mp hq))
    refine ⟨by rw [hag.1, hrev_pre_s0 mR, sI_at_phase, hL6_ph_s]; change (s.phase ^^ (t'.phase ^^ s.phase)) = _; cases s.phase <;> cases t'.phase <;> decide,
      fun w hw => by rw [hag.2.1 w (List.mem_toFinset.mpr hw), hrev_pre_s0 mR]; simp [s0, hw],
      fun q hq => hag.2.2 q (fun hm => hq (List.mem_toFinset.mp hm))⟩
  · intro mF
    have hag := run_agrees_on_pool pmForward460 pool1065.toFinset pmForwardReverse460_wires.1 mF s s0 hs0_agree
    have hs0_ph : s0.phase = s.phase := rfl
    refine ⟨by rw [hag.1, hpmF_s0 mF, sI_at_phase, hL8_ph_s, hs0_ph]; cases s.phase <;> decide,
      fun q hq => hag.2.2 q (fun hm => hq (List.mem_toFinset.mp hm)),
      fun w hw => by rw [hag.2.1 w (List.mem_toFinset.mpr hw), hpmF_s0 mF]⟩
  · intro t' mR ht'
    have hag := run_agrees_on_pool pmReverse460 pool1065.toFinset pmForwardReverse460_wires.2 mR t' (sI_at L8 438)
      (fun q hq => ht' q (List.mem_toFinset.mp hq))
    refine ⟨by rw [hag.1, hpmR_s0 mR, sI_at_phase, hL8_ph_s]; change (s.phase ^^ (t'.phase ^^ s.phase)) = _; cases s.phase <;> cases t'.phase <;> decide,
      fun w hw => by rw [hag.2.1 w (List.mem_toFinset.mpr hw), hpmR_s0 mR]; simp [s0, hw],
      fun q hq => hag.2.2 q (fun hm => hq (List.mem_toFinset.mp hm))⟩

/-! ### Helper Loops: Early (`0..34`), Interleaved (`177..438`), and Late (`71..86`) -/

private theorem range_succ_eq (k : Nat) : List.range (k + 1) = List.range k ++ [k] :=
  List.range_succ

private theorem range'_succ_right (a k : Nat) : List.range' a (k + 1) = List.range' a k ++ [a + k] := by
  induction k generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, ih (a + 1), List.range'_succ, List.cons_append, show a + 1 + n = a + (n + 1) by omega]

theorem divEarly_loop (ck fk fw : Nat) (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalkV2 ck fk fw x κ)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : ∀ g < 87, MeasuredCodec5.legalAt (History5.historyMap base (5 * g + 1)) rawCl.basis)
    (henc : ∀ g < 35, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r))
    (hd0 : s.basis pmDec0 = false) (hd1 : s.basis pmDec1 = false)
    (hwork0 : ∀ w ∈ work177K.map base, s.basis w = false)
    (k : Nat) (hk : k ≤ 35)
    (hpay0 : let z := ECDSAAdd.SkywalkNat.step^[1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue (pmR1K.map base) s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let res := ECDSAAdd.run ((List.range k).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) m s
    let z' := ECDSAAdd.SkywalkNat.step^[5 * k + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ pmR1K.map base → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue (pmR1K.map base) res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  set R1 := pmR1K.map base
  have hR1_len : R1.length = 256 := by simpa [R1, pmRK] using (pmRK_props 0 (by decide)).1
  have hw177 : (work177K.map base).length = 129 := by simp [work177K_props.1]
  have hd0_nry : pmDec0 ∉ R1 ∧ pmDec0 ∉ yReg := by
    have h := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).1 5
    exact ⟨h.1, h.2.1⟩
  have hd1_nry : pmDec1 ∉ R1 ∧ pmDec1 ∉ yReg := by
    have h := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).1 9
    exact ⟨h.1, h.2.1⟩
  have hw_nry : ∀ w ∈ work177K.map base, w ∉ R1 ∧ w ∉ yReg := fun w hwm => by
    have hnd := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).2 0
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [R1, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [R1, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
  induction k generalizing m with
  | zero => exact ⟨rfl, fun _ _ _ => rfl, hpay0.1, hpay0.2⟩
  | succ k ih =>
    dsimp only
    rw [range_succ_eq, List.flatMap_append, List.flatMap_singleton]
    obtain ⟨m1, m2, hsp⟩ := split_run _ _ m s; rw [hsp]
    have hrec := ih m1 (by omega)
    set s1 := ECDSAAdd.run ((List.range k).flatMap (pmDivGroupW true ck fk fw yReg R1 (work177K.map base))) m1 s
    have hdisj := wr2a_g0_disj yReg hy_nd hy_disj k (by omega)
    have hstep := pmDivGroupW_correct true ck fk fw hck hfk hfw_lo hfw_hi yReg R1 (work177K.map base)
      hy hR1_len hw177 x hx_odd hx_lt κ hgood k (by omega) (fun j => by simp; omega) hdisj.2 hdisj.1
      rawCl s1 m2 hraw_g (hleg k (by omega))
      (fun r h5 h9 => (hrec.2.1 _ (hdisj.1 r).1 (hdisj.1 r).2.1).trans (henc k (by omega) r h5 h9))
      ((hrec.2.1 _ hd0_nry.1 hd0_nry.2).trans hd0)
      ((hrec.2.1 _ hd1_nry.1 hd1_nry.2).trans hd1)
      (fun w hwm => (hrec.2.1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm))
      ⟨hrec.2.2.1, hrec.2.2.2⟩
    exact ⟨hstep.1.trans hrec.1, fun q hr' hy' => (hstep.2.1 q hr' hy').trans (hrec.2.1 q hr' hy'),
      hstep.2.2.1, hstep.2.2.2⟩

theorem mulEarly_loop (ck fk fw : Nat) (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalkV2 ck fk fw x κ)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : ∀ g < 87, MeasuredCodec5.legalAt (History5.historyMap base (5 * g + 1)) rawCl.basis)
    (henc : ∀ g < 35, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r))
    (hd0 : s.basis pmDec0 = false) (hd1 : s.basis pmDec1 = false)
    (hwork0 : ∀ w ∈ work177K.map base, s.basis w = false)
    (k : Nat) (hk : k ≤ 35)
    (hpayk : let z := ECDSAAdd.SkywalkNat.step^[5 * k + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue (pmR1K.map base) s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let res := ECDSAAdd.run ((List.range k).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) m s
    let z' := ECDSAAdd.SkywalkNat.step^[1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ pmR1K.map base → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue (pmR1K.map base) res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  set R1 := pmR1K.map base
  have hR1_len : R1.length = 256 := by simpa [R1, pmRK] using (pmRK_props 0 (by decide)).1
  have hw177 : (work177K.map base).length = 129 := by simp [work177K_props.1]
  have hd0_nry : pmDec0 ∉ R1 ∧ pmDec0 ∉ yReg := by
    have h := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).1 5; exact ⟨h.1, h.2.1⟩
  have hd1_nry : pmDec1 ∉ R1 ∧ pmDec1 ∉ yReg := by
    have h := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).1 9; exact ⟨h.1, h.2.1⟩
  have hw_nry : ∀ w ∈ work177K.map base, w ∉ R1 ∧ w ∉ yReg := fun w hwm => by
    have hnd := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).2 0
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [R1, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [R1, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
  induction k generalizing s m with
  | zero => exact ⟨rfl, fun _ _ _ => rfl, hpayk.1, hpayk.2⟩
  | succ k ih =>
    dsimp only
    rw [range_succ_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons]
    obtain ⟨m1, m2, hsp⟩ := split_run _ _ m s; rw [hsp]
    have hdisj := wr2a_g0_disj yReg hy_nd hy_disj k (by omega)
    have hstep := pmMulGroupW_correct true ck fk fw hck hfk hfw_lo hfw_hi yReg R1 (work177K.map base)
      hy hR1_len hw177 x hx_odd hx_lt κ hgood k (by omega) (fun j => by simp; omega) hdisj.2 hdisj.1
      rawCl s m1 hraw_g (hleg k (by omega)) (henc k (by omega)) hd0 hd1 hwork0 hpayk
    set s1 := ECDSAAdd.run (pmMulGroupW true ck fk fw yReg R1 (work177K.map base) k) m1 s
    have hrec := ih s1 m2
      (fun g hg r h5 h9 => (hstep.2.1 _ ((wr2a_g0_disj yReg hy_nd hy_disj g hg).1 r).1 ((wr2a_g0_disj yReg hy_nd hy_disj g hg).1 r).2.1).trans (henc g hg r h5 h9))
      ((hstep.2.1 _ hd0_nry.1 hd0_nry.2).trans hd0)
      ((hstep.2.1 _ hd1_nry.1 hd1_nry.2).trans hd1)
      (fun w hwm => (hstep.2.1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm))
      (by omega) ⟨hstep.2.2.1, hstep.2.2.2⟩
    exact ⟨hrec.1.trans hstep.1, fun q hr' hy' => (hrec.2.1 q hr' hy').trans (hstep.2.1 q hr' hy'),
      hrec.2.2.1, hrec.2.2.2⟩

theorem divLate_loop (ck fk fw : Nat) (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalkV2 ck fk fw x κ)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : ∀ g < 87, MeasuredCodec5.legalAt (History5.historyMap base (5 * g + 1)) rawCl.basis)
    (henc : ∀ g ∈ List.range' 71 16, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r))
    (hd0 : s.basis pmDec0 = false) (hd1 : s.basis pmDec1 = false)
    (hwork0 : ∀ w ∈ (pmRemC345K.take 86).map base, s.basis w = false)
    (k : Nat) (hk : k ≤ 16)
    (hpay0 : let z := ECDSAAdd.SkywalkNat.step^[5 * 71 + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue (pmR4K.map base) s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let res := ECDSAAdd.run ((List.range' 71 k).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) m s
    let z' := ECDSAAdd.SkywalkNat.step^[5 * (71 + k) + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ pmR4K.map base → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue (pmR4K.map base) res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  set R4 := pmR4K.map base
  have hR4_len : R4.length = 256 := by simpa [R4, pmRK] using (pmRK_props 3 (by decide)).1
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hd0_nry : pmDec0 ∉ R4 ∧ pmDec0 ∉ yReg := by
    have h := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 5; exact ⟨h.1, h.2.1⟩
  have hd1_nry : pmDec1 ∉ R4 ∧ pmDec1 ∉ yReg := by
    have h := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 9; exact ⟨h.1, h.2.1⟩
  have hw_nry : ∀ w ∈ (pmRemC345K.take 86).map base, w ∉ R4 ∧ w ∉ yReg := fun w hwm => by
    have hnd := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).2 0
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [R4, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [R4, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
  induction k generalizing m with
  | zero => exact ⟨rfl, fun _ _ _ => rfl, hpay0.1, hpay0.2⟩
  | succ k ih =>
    dsimp only
    rw [range'_succ_right, List.flatMap_append, List.flatMap_singleton]
    obtain ⟨m1, m2, hsp⟩ := split_run _ _ m s; rw [hsp]
    have hrec := ih m1 (by omega)
    set s1 := ECDSAAdd.run ((List.range' 71 k).flatMap (pmDivGroupW false ck fk fw yReg R4 ((pmRemC345K.take 86).map base))) m1 s
    have hgk_mem : 71 + k ∈ List.range' 71 16 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hdisj := wr2a_g71_disj yReg hy_nd hy_disj (71 + k) hgk_mem
    have hstep := pmDivGroupW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg R4 ((pmRemC345K.take 86).map base)
      hy hR4_len hrem86 x hx_odd hx_lt κ hgood (71 + k) (by omega) (fun j => by simp; omega) hdisj.2 hdisj.1
      rawCl s1 m2 hraw_g (hleg (71 + k) (by omega))
      (fun r h5 h9 => (hrec.2.1 _ (hdisj.1 r).1 (hdisj.1 r).2.1).trans (henc (71 + k) hgk_mem r h5 h9))
      ((hrec.2.1 _ hd0_nry.1 hd0_nry.2).trans hd0)
      ((hrec.2.1 _ hd1_nry.1 hd1_nry.2).trans hd1)
      (fun w hwm => (hrec.2.1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm))
      ⟨hrec.2.2.1, hrec.2.2.2⟩
    have heq : 71 + (k + 1) = (71 + k) + 1 := by omega
    exact ⟨hstep.1.trans hrec.1, fun q hr' hy' => (hstep.2.1 q hr' hy').trans (hrec.2.1 q hr' hy'),
      heq ▸ hstep.2.2.1, heq ▸ hstep.2.2.2⟩

theorem mulLate_loop (ck fk fw : Nat) (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (x : Nat) (hx_odd : x % 2 = 1) (hx_lt : x < ECDSAAdd.p) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalkV2 ck fk fw x κ)
    (rawCl s : State) (m : List Bool)
    (hraw_g : ∀ k < 439,
      rawCl.basis (base k) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
      rawCl.basis (base (1028 + k)) = (SkywalkTrace.code (SkywalkTrace.next^[k] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2)
    (hleg : ∀ g < 87, MeasuredCodec5.legalAt (History5.historyMap base (5 * g + 1)) rawCl.basis)
    (henc : ∀ g ∈ List.range' 71 16, ∀ r : Fin 10, r.val ≠ 5 → r.val ≠ 9 →
      s.basis (groupMap g r) =
        (ECDSAAdd.run (allEncode1 base 87 ++ Codec3.encodeAt (codec3Base base)) List.nil rawCl).basis (History5.historyMap base (5 * g + 1) r))
    (hd0 : s.basis pmDec0 = false) (hd1 : s.basis pmDec1 = false)
    (hwork0 : ∀ w ∈ (pmRemC345K.take 86).map base, s.basis w = false)
    (k : Nat) (hk : k ≤ 16)
    (hpayk : let z := ECDSAAdd.SkywalkNat.step^[5 * (71 + k) + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue (pmR4K.map base) s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val) :
    let res := ECDSAAdd.run ((List.range' 71 k).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) m s
    let z' := ECDSAAdd.SkywalkNat.step^[5 * 71 + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    (∀ q, q ∉ pmR4K.map base → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue (pmR4K.map base) res.basis = (skywalkPayloadFor z'.u z'.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z'.u z'.v κ).2.val := by
  set R4 := pmR4K.map base
  have hR4_len : R4.length = 256 := by simpa [R4, pmRK] using (pmRK_props 3 (by decide)).1
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hd0_nry : pmDec0 ∉ R4 ∧ pmDec0 ∉ yReg := by
    have h := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 5; exact ⟨h.1, h.2.1⟩
  have hd1_nry : pmDec1 ∉ R4 ∧ pmDec1 ∉ yReg := by
    have h := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 9; exact ⟨h.1, h.2.1⟩
  have hw_nry : ∀ w ∈ (pmRemC345K.take 86).map base, w ∉ R4 ∧ w ∉ yReg := fun w hwm => by
    have hnd := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).2 0
    have hcnt := List.nodup_iff_count.mp hnd w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [R4, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [R4, List.count_cons, List.count_append] at hcnt h2 ⊢; omega
  induction k generalizing s m with
  | zero => exact ⟨rfl, fun _ _ _ => rfl, hpayk.1, hpayk.2⟩
  | succ k ih =>
    dsimp only
    rw [range'_succ_right, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons]
    obtain ⟨m1, m2, hsp⟩ := split_run _ _ m s; rw [hsp]
    have hgk_mem : 71 + k ∈ List.range' 71 16 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hdisj := wr2a_g71_disj yReg hy_nd hy_disj (71 + k) hgk_mem
    have heq : (71 + k) + 1 = 71 + (k + 1) := by omega
    have hstep := pmMulGroupW_correct false ck fk fw hck hfk hfw_lo hfw_hi yReg R4 ((pmRemC345K.take 86).map base)
      hy hR4_len hrem86 x hx_odd hx_lt κ hgood (71 + k) (by omega) (fun j => by simp; omega) hdisj.2 hdisj.1
      rawCl s m1 hraw_g (hleg (71 + k) (by omega)) (henc (71 + k) hgk_mem) hd0 hd1 hwork0 (heq ▸ hpayk)
    set s1 := ECDSAAdd.run (pmMulGroupW false ck fk fw yReg R4 ((pmRemC345K.take 86).map base) (71 + k)) m1 s
    have hrec := ih s1 m2
      (fun g hg r h5 h9 => (hstep.2.1 _ ((wr2a_g71_disj yReg hy_nd hy_disj g hg).1 r).1 ((wr2a_g71_disj yReg hy_nd hy_disj g hg).1 r).2.1).trans (henc g hg r h5 h9))
      ((hstep.2.1 _ hd0_nry.1 hd0_nry.2).trans hd0)
      ((hstep.2.1 _ hd1_nry.1 hd1_nry.2).trans hd1)
      (fun w hwm => (hstep.2.1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hwork0 w hwm))
      (by omega) ⟨hstep.2.2.1, hstep.2.2.2⟩
    exact ⟨hrec.1.trans hstep.1, fun q hr' hy' => (hrec.2.1 q hr' hy').trans (hstep.2.1 q hr' hy'),
      hrec.2.2.1, hrec.2.2.2⟩

private theorem idxOf_map_base (l : List Nat) (a : Nat) : (l.map base).idxOf (base a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · have hb : base x ≠ base a := fun e => h (MappedCompressed.base_injective e)
      simp [beq_false_of_ne h, beq_false_of_ne hb, ih]

/-- Forward interleaved loop (`177..438`, `k ≤ 262`). -/
theorem divInterleaved_loop (ck fk fw : Nat) (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (x : Nat) (hx_odd : x % 2 = 1) (hx0 : 0 < x) (hx_lt : x < ECDSAAdd.p)
    (hgw : GoodStackW env460.toWidths x) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMDivWalkV2 ck fk fw x κ)
    (L6 : State) (hst6 : CompressedEnvStage5 env460.toWidths base x 177 L6.basis)
    (h0_6 : L6.basis (base 0) = false) (h1028_6 : L6.basis (base 1028) = true)
    (s : State) (m : List Bool)
    (hcoup0 : TwoStageCoupled (pmR1K.map base) s (sI_at L6 176))
    (hpay0 : let z := ECDSAAdd.SkywalkNat.step^[176] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue (pmR1K.map base) s.basis = (skywalkPayloadFor z.u z.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor z.u z.v κ).2.val)
    (k : Nat) (hk : k ≤ 262) :
    let res := ECDSAAdd.run ((List.range' 177 k).flatMap (divInterleavedStep ck fk fw yReg)) m s
    let Rk := (pmRK (pmPhase (177 + k))).map base
    let gk := min 71 ((176 + k) / 5)
    let zk := ECDSAAdd.SkywalkNat.step^[5 * gk + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    TwoStageCoupled Rk res (sI_at (L_ideal L6 (177 + k)) (176 + k)) ∧
    (∀ q, q ∉ pool1065 → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue Rk res.basis = (skywalkPayloadFor zk.u zk.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor zk.u zk.v κ).2.val := by
  induction k generalizing m with
  | zero =>
    dsimp only
    rw [show pmPhase (177 + 0) = 0 by decide, show pmRK 0 = pmR1K from rfl,
      show min 71 ((176 + 0) / 5) = 35 by decide, show 5 * 35 + 1 = 176 by decide,
      Nat.add_zero, L_ideal_177]
    exact ⟨rfl, hcoup0, fun _ _ _ => rfl, hpay0.1, hpay0.2⟩
  | succ k ih =>
    dsimp only
    rw [range'_succ_right, List.flatMap_append, List.flatMap_singleton]
    obtain ⟨m1, m2, hsp⟩ := split_run _ _ m s; rw [hsp]
    have hrec := ih m1 (by omega)
    set i := 177 + k
    have hi_mem : i ∈ List.range' 177 262 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hph_i : pmPhase i < 4 := by unfold pmPhase; split_ifs <;> omega
    set Ri := (pmRK (pmPhase i)).map base
    set s1 := ECDSAAdd.run ((List.range' 177 k).flatMap (divInterleavedStep ck fk fw yReg)) m1 s
    unfold divInterleavedStep
    obtain ⟨m2a, m2c, hsp1⟩ := split_run _ _ m2 s1; rw [hsp1]
    obtain ⟨m2e, m2f, hsp2⟩ := split_run _ _ m2a s1; rw [hsp2]
    -- 1. `envStepFPhys i`
    have hstepE := envStepFPhys_coupled_step x hx_odd hx0 hx_lt hgw L6 hst6 h0_6 h1028_6 i hi_mem s1 m2e
      (by simpa only [show i - 1 = 176 + k by omega] using hrec.2.1)
    set s2 := ECDSAAdd.run (envStepFPhys i) m2e s1
    have hs2_R : ECDSAAdd.regValue Ri s2.basis = ECDSAAdd.regValue Ri s1.basis :=
      ECDSAAdd.Arithmetic.regValue_congr Ri _ _ hstepE.2.2.1
    have hs2_y : ECDSAAdd.regValue yReg s2.basis = ECDSAAdd.regValue yReg s1.basis :=
      ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hstepE.2.2.2 q (hy_disj q hq))
    -- 2. Optional `pmDivFusedGroup`
    set s3 := ECDSAAdd.run (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then pmDivFusedGroup ck fk fw yReg (i / 5 - 1) else []) m2f s2
    have hstepF : s3.phase = s2.phase ∧
        TwoStageCoupled Ri s3 (sI_at (L_ideal L6 (i + 1)) i) ∧
        (∀ q, q ∉ pool1065 → q ∉ yReg → s3.basis q = s2.basis q) ∧
        let g1 := min 71 ((176 + (k + 1)) / 5)
        let z1 := ECDSAAdd.SkywalkNat.step^[5 * g1 + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
        ECDSAAdd.regValue Ri s3.basis = (skywalkPayloadFor z1.u z1.v κ).1.val ∧
        ECDSAAdd.regValue yReg s3.basis = (skywalkPayloadFor z1.u z1.v κ).2.val := by
      dsimp only [s3]
      by_cases hf : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
      · rw [if_pos hf]
        set g := i / 5 - 1
        have hg_eq : 5 * g + 5 = i := by omega
        have hg_mem : g ∈ List.range' 35 36 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
        have hgk0 : min 71 ((176 + k) / 5) = g := by omega
        have hgk1 : min 71 ((176 + (k + 1)) / 5) = g + 1 := by omega
        have hLi1 := L_ideal_props x hx0 hx_lt hgw L6 hst6 h0_6 h1028_6 (i + 1) (by omega) (by omega)
        have hrg := rawGroupMap_props g hg_mem
        have hwf := workFusedK_props g hg_mem
        have hbits : ∀ j : Fin 5,
            s2.basis (rawGroupMap g ⟨2 * j.val, by omega⟩) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
            s2.basis (rawGroupMap g ⟨2 * j.val + 1, by omega⟩) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := fun j => by
          have hb1 := hstepE.2.1.2 (rawGroupMap g ⟨2 * j.val, by omega⟩) (hrg.1 _) (by rw [← hg_eq]; exact hrg.2.1 _)
          have hb2 := hstepE.2.1.2 (rawGroupMap g ⟨2 * j.val + 1, by omega⟩) (hrg.1 _) (by rw [← hg_eq]; exact hrg.2.1 _)
          rw [hb1, hb2, show i + 1 = 5 * g + 6 by omega, ← hg_eq]
          exact L_ideal_raw_fused_bits x hx0 hx_lt hgw L6 hst6 h0_6 h1028_6 g hg_mem j
        have hwork0 : ∀ w ∈ (workFusedK g).map base, s2.basis w = false := fun w hwm => by
          obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hwm
          have hkwp := hwf.2.2 kw hkw
          have hnr : base kw ∉ Ri := fun hm => by
            obtain ⟨kr, hkr, he⟩ := List.mem_map.mp hm
            have hkk : kr = kw := MappedCompressed.base_injective he; rw [hkk] at hkr
            have h1 := ((pmRK_props _ hph_i).2.2.1 kw hkr).2
            rw [← hg_eq, hkwp.2.1] at h1; cases h1
          rw [hstepE.2.1.2 _ (List.mem_map.mpr ⟨kw, hkwp.1, rfl⟩) hnr, show i + 1 = 5 * g + 6 by omega, ← hg_eq]
          exact sI_at_clean_of_not_live x (5 * g + 6) kw hx_odd hx0 hx_lt (by omega) (by omega) (by omega) hkwp.1
            (L_ideal L6 (5 * g + 6)) (by simpa only [show 5 * g + 6 = i + 1 by omega] using hLi1.2.1)
            (by simpa only [show 5 * g + 6 = i + 1 by omega] using hLi1.2.2.1)
            (by simpa only [show 5 * g + 6 = i + 1 by omega] using hLi1.2.2.2)
            (by simpa only [show 5 * g + 6 - 1 = 5 * g + 5 by omega] using hkwp.2.2)
        have hfcor := pmDivFusedGroup_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy x hx_odd hx_lt κ hgood
          g (by omega) (by omega) hwf.1 (wr2a_gf_disj yReg hy_nd hy_disj g hg_mem) s2 m2f hbits hwork0
          (by rw [hg_eq, hs2_R, hs2_y, ← hgk0]; exact ⟨hrec.2.2.2.1, hrec.2.2.2.2⟩)
        rw [hg_eq] at hfcor
        refine ⟨hfcor.1, ⟨hstepE.2.1.1, fun w hwp hwr => ?_⟩, fun q hnp hny => hfcor.2.1 q (fun hr => hnp (pmRK_pool_mem _ hph_i q hr)) hny,
          hgk1 ▸ hfcor.2.2.1, hgk1 ▸ hfcor.2.2.2⟩
        rw [hfcor.2.1 w hwr (fun hwy => hy_disj w hwy hwp)]; exact hstepE.2.1.2 w hwp hwr
      · rw [if_neg hf]
        dsimp only [ECDSAAdd.run]
        have hgk_eq : min 71 ((176 + (k + 1)) / 5) = min 71 ((176 + k) / 5) := by omega
        exact ⟨rfl, hstepE.2.1, fun _ _ _ => rfl, by rw [hs2_R, hgk_eq]; exact hrec.2.2.2.1, by rw [hs2_y, hgk_eq]; exact hrec.2.2.2.2⟩
    -- 3. Optional `moveReg` at `i = 281, 356, 396`
    have hLi1 := L_ideal_props x hx0 hx_lt hgw L6 hst6 h0_6 h1028_6 (i + 1) (by omega) (by omega)
    have hmv_step (ph1 ph2 : Nat) (h1 : ph1 < 4) (h2 : ph2 < 4)
        (hph_eq1 : pmPhase i = ph1) (hph_eq2 : pmPhase (177 + (k + 1)) = ph2)
        (hidx_k : ∀ a ∈ pmRK ph1, ∀ b ∈ pmRK ph2, a = b → (pmRK ph1).idxOf a = (pmRK ph2).idxOf b)
        (hclean_k : ∀ kw ∈ pmRK ph2, isLiveLog (i + 1) (ob5SigK i (sig2FK kw)) = false) :
        let res := ECDSAAdd.run (WR2ATwoChunk.moveReg ((pmRK ph1).map base) ((pmRK ph2).map base)) m2c s3
        res.phase = s3.phase ∧
        TwoStageCoupled ((pmRK ph2).map base) res (sI_at (L_ideal L6 (i + 1)) i) ∧
        (∀ q, q ∉ pool1065 → q ∉ yReg → res.basis q = s3.basis q) ∧
        ECDSAAdd.regValue ((pmRK ph2).map base) res.basis = ECDSAAdd.regValue ((pmRK ph1).map base) s3.basis ∧
        ECDSAAdd.regValue yReg res.basis = ECDSAAdd.regValue yReg s3.basis := by
      have hp1 := pmRK_props ph1 h1; have hp2 := pmRK_props ph2 h2
      have hidx_w : ∀ a ∈ (pmRK ph1).map base, ∀ b ∈ (pmRK ph2).map base, a = b →
          ((pmRK ph1).map base).idxOf a = ((pmRK ph2).map base).idxOf b := fun a ha b hb hab => by
        subst hab
        obtain ⟨ka, hka, rfl⟩ := List.mem_map.mp ha
        obtain ⟨kb, hkb, he⟩ := List.mem_map.mp hb
        have hkeq : kb = ka := MappedCompressed.base_injective he
        rw [hkeq] at hkb
        rw [idxOf_map_base, idxOf_map_base]
        exact hidx_k ka hka ka hkb rfl
      have hcl2 : ∀ w ∈ (pmRK ph2).map base, (sI_at (L_ideal L6 (i + 1)) i).basis w = false := fun w hw => by
        obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hw
        exact sI_at_clean_of_not_live x (i + 1) kw hx_odd hx0 hx_lt (by omega) (by omega) (by omega)
          ((mem_pool1065K_iff kw).mpr (hp2.2.2.1 kw hkw).1) (L_ideal L6 (i + 1)) hLi1.2.1 hLi1.2.2.1 hLi1.2.2.2
          (by simpa only [Nat.add_sub_cancel] using hclean_k kw hkw)
      have hm := moveReg_coupled ((pmRK ph1).map base) ((pmRK ph2).map base)
        (by simp [hp1.1, hp2.1]) (hp1.2.1.map MappedCompressed.base_injective) (hp2.2.1.map MappedCompressed.base_injective)
        hidx_w (pmRK_pool_mem ph1 h1) (pmRK_pool_mem ph2 h2) s3 (sI_at (L_ideal L6 (i + 1)) i) m2c
        (by simpa only [Ri, hph_eq1] using hstepF.2.1) hcl2
      exact ⟨hm.1, hm.2.2.1, fun q hnp _ => hm.2.2.2 q hnp, hm.2.1,
        ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hm.2.2.2 q (hy_disj q hq))⟩
    have hlf := layout_cert_facts
    have hsi := pmR_transitions_sameIdx
    have hi1_eq : 177 + (k + 1) = i + 1 := by omega
    have hi0_eq : 176 + (k + 1) = i := by omega
    rw [hi0_eq] at hstepF
    rw [hi1_eq, hi0_eq]
    by_cases h281 : i = 281
    · rw [if_pos h281]
      have hm := hmv_step 0 1 (by decide) (by decide) (by rw [h281]; decide) (by rw [hi1_eq, h281]; decide)
        hsi.1 (by rw [h281]; exact hlf.2.2.2.2.2.2.2.2.2.2.1)
      have hph2 : pmPhase (i + 1) = 1 := by rw [h281]; decide
      have hph1 : pmPhase i = 0 := by rw [h281]; decide
      rw [hph2]; dsimp only [pmRK] at hm ⊢
      exact ⟨hm.1.trans (hstepF.1.trans (hstepE.1.trans hrec.1)), hm.2.1,
        fun q hnp hny => (hm.2.2.1 q hnp hny).trans ((hstepF.2.2.1 q hnp hny).trans ((hstepE.2.2.2 q hnp).trans (hrec.2.2.1 q hnp hny))),
        by rw [hm.2.2.2.1]; simpa only [Ri, hph1, pmRK] using hstepF.2.2.2.1,
        by rw [hm.2.2.2.2]; exact hstepF.2.2.2.2⟩
    · rw [if_neg h281]
      by_cases h356 : i = 356
      · rw [if_pos h356]
        have hm := hmv_step 1 2 (by decide) (by decide) (by rw [h356]; decide) (by rw [hi1_eq, h356]; decide)
          hsi.2.1 (by rw [h356]; exact hlf.2.2.2.2.2.2.2.2.2.2.2.1)
        have hph2 : pmPhase (i + 1) = 2 := by rw [h356]; decide
        have hph1 : pmPhase i = 1 := by rw [h356]; decide
        rw [hph2]; dsimp only [pmRK] at hm ⊢
        exact ⟨hm.1.trans (hstepF.1.trans (hstepE.1.trans hrec.1)), hm.2.1,
          fun q hnp hny => (hm.2.2.1 q hnp hny).trans ((hstepF.2.2.1 q hnp hny).trans ((hstepE.2.2.2 q hnp).trans (hrec.2.2.1 q hnp hny))),
          by rw [hm.2.2.2.1]; simpa only [Ri, hph1, pmRK] using hstepF.2.2.2.1,
          by rw [hm.2.2.2.2]; exact hstepF.2.2.2.2⟩
      · rw [if_neg h356]
        by_cases h396 : i = 396
        · rw [if_pos h396]
          have hm := hmv_step 2 3 (by decide) (by decide) (by rw [h396]; decide) (by rw [hi1_eq, h396]; decide)
            hsi.2.2 (by rw [h396]; exact hlf.2.2.2.2.2.2.2.2.2.2.2.2.1)
          have hph2 : pmPhase (i + 1) = 3 := by rw [h396]; decide
          have hph1 : pmPhase i = 2 := by rw [h396]; decide
          rw [hph2]; dsimp only [pmRK] at hm ⊢
          exact ⟨hm.1.trans (hstepF.1.trans (hstepE.1.trans hrec.1)), hm.2.1,
            fun q hnp hny => (hm.2.2.1 q hnp hny).trans ((hstepF.2.2.1 q hnp hny).trans ((hstepE.2.2.2 q hnp).trans (hrec.2.2.1 q hnp hny))),
            by rw [hm.2.2.2.1]; simpa only [Ri, hph1, pmRK] using hstepF.2.2.2.1,
            by rw [hm.2.2.2.2]; exact hstepF.2.2.2.2⟩
        · rw [if_neg h396]
          dsimp only [ECDSAAdd.run]
          have hph_same : pmPhase (i + 1) = pmPhase i := by unfold pmPhase; split_ifs <;> omega
          rw [hph_same]
          exact ⟨hstepF.1.trans (hstepE.1.trans hrec.1), hstepF.2.1,
            fun q hnp hny => (hstepF.2.2.1 q hnp hny).trans ((hstepE.2.2.2 q hnp).trans (hrec.2.2.1 q hnp hny)),
            hstepF.2.2.2.1, hstepF.2.2.2.2⟩

/-- Reverse interleaved loop (`438` down to `177`, `k ≤ 262`). -/
theorem mulInterleaved_loop (ck fk fw : Nat) (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79)
    (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (yReg : List Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup) (hy_disj : ∀ w ∈ yReg, w ∉ pool1065)
    (x : Nat) (hx_odd : x % 2 = 1) (hx0 : 0 < x) (hx_lt : x < ECDSAAdd.p)
    (hgw : GoodStackW env460.toWidths x) (κ : ECDSAAdd.Fp)
    (hgood : GoodPMMulWalkV2 ck fk fw x κ)
    (L6 : State) (hst6 : CompressedEnvStage5 env460.toWidths base x 177 L6.basis)
    (h0_6 : L6.basis (base 0) = false) (h1028_6 : L6.basis (base 1028) = true)
    (k : Nat) (hk : k ≤ 262) (s : State) (m : List Bool)
    (hcoupk : TwoStageCoupled ((pmRK (pmPhase (177 + k))).map base) s (sI_at (L_ideal L6 (177 + k)) (176 + k)))
    (hpayk : let gk := min 71 ((176 + k) / 5)
      let zk := ECDSAAdd.SkywalkNat.step^[5 * gk + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
      ECDSAAdd.regValue ((pmRK (pmPhase (177 + k))).map base) s.basis = (skywalkPayloadFor zk.u zk.v κ).1.val ∧
      ECDSAAdd.regValue yReg s.basis = (skywalkPayloadFor zk.u zk.v κ).2.val) :
    let res := ECDSAAdd.run ((List.range' 177 k).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) m s
    let z0 := ECDSAAdd.SkywalkNat.step^[176] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
    res.phase = s.phase ∧
    TwoStageCoupled (pmR1K.map base) res (sI_at L6 176) ∧
    (∀ q, q ∉ pool1065 → q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue (pmR1K.map base) res.basis = (skywalkPayloadFor z0.u z0.v κ).1.val ∧
    ECDSAAdd.regValue yReg res.basis = (skywalkPayloadFor z0.u z0.v κ).2.val := by
  induction k generalizing s m with
  | zero =>
    dsimp only at hcoupk hpayk ⊢
    rw [show pmPhase (177 + 0) = 0 by decide, show pmRK 0 = pmR1K from rfl, Nat.add_zero, L_ideal_177] at hcoupk
    rw [show pmPhase (177 + 0) = 0 by decide, show pmRK 0 = pmR1K from rfl,
      show min 71 ((176 + 0) / 5) = 35 by decide, show 5 * 35 + 1 = 176 by decide] at hpayk
    exact ⟨rfl, hcoupk, fun _ _ _ => rfl, hpayk.1, hpayk.2⟩
  | succ k ih =>
    dsimp only
    rw [range'_succ_right, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons]
    obtain ⟨m1, m2, hsp⟩ := split_run _ _ m s; rw [hsp]
    set i := 177 + k
    have hi_mem : i ∈ List.range' 177 262 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hph_i : pmPhase i < 4 := by unfold pmPhase; split_ifs <;> omega
    set Ri := (pmRK (pmPhase i)).map base
    unfold mulInterleavedStep
    obtain ⟨m1a, m1e, hsp1⟩ := split_run _ _ m1 s; rw [hsp1]
    obtain ⟨m1c, m1f, hsp2⟩ := split_run _ _ m1a s; rw [hsp2]
    have hi1_eq : 177 + (k + 1) = i + 1 := by omega
    have hi0_eq : 176 + (k + 1) = i := by omega
    rw [hi1_eq, hi0_eq] at hcoupk
    -- 1. Optional reverse `moveReg` at `i = 281, 356, 396`
    have hLi1 := L_ideal_props x hx0 hx_lt hgw L6 hst6 h0_6 h1028_6 (i + 1) (by omega) (by omega)
    set s1 := ECDSAAdd.run (if i = 281 then WR2ATwoChunk.moveReg (pmR2K.map base) (pmR1K.map base)
      else if i = 356 then WR2ATwoChunk.moveReg (pmR3K.map base) (pmR2K.map base)
      else if i = 396 then WR2ATwoChunk.moveReg (pmR4K.map base) (pmR3K.map base) else []) m1c s
    have hstepM : s1.phase = s.phase ∧
        TwoStageCoupled Ri s1 (sI_at (L_ideal L6 (i + 1)) i) ∧
        (∀ q, q ∉ pool1065 → q ∉ yReg → s1.basis q = s.basis q) ∧
        let gk1 := min 71 ((176 + (k + 1)) / 5)
        let zk1 := ECDSAAdd.SkywalkNat.step^[5 * gk1 + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
        ECDSAAdd.regValue Ri s1.basis = (skywalkPayloadFor zk1.u zk1.v κ).1.val ∧
        ECDSAAdd.regValue yReg s1.basis = (skywalkPayloadFor zk1.u zk1.v κ).2.val := by
      have hmv_rev (ph2 ph1 : Nat) (h2 : ph2 < 4) (h1 : ph1 < 4)
          (hph_eq2 : pmPhase (i + 1) = ph2) (hph_eq1 : pmPhase i = ph1)
          (hidx_k : ∀ a ∈ pmRK ph1, ∀ b ∈ pmRK ph2, a = b → (pmRK ph1).idxOf a = (pmRK ph2).idxOf b)
          (hclean_k : ∀ kw ∈ pmRK ph1, isLiveLog (i + 1) (ob5SigK i (sig2FK kw)) = false) :
          let res := ECDSAAdd.run (WR2ATwoChunk.moveReg ((pmRK ph2).map base) ((pmRK ph1).map base)) m1c s
          res.phase = s.phase ∧
          TwoStageCoupled ((pmRK ph1).map base) res (sI_at (L_ideal L6 (i + 1)) i) ∧
          (∀ q, q ∉ pool1065 → q ∉ yReg → res.basis q = s.basis q) ∧
          ECDSAAdd.regValue ((pmRK ph1).map base) res.basis = ECDSAAdd.regValue ((pmRK ph2).map base) s.basis ∧
          ECDSAAdd.regValue yReg res.basis = ECDSAAdd.regValue yReg s.basis := by
        have hp1 := pmRK_props ph1 h1; have hp2 := pmRK_props ph2 h2
        have hidx_w : ∀ a ∈ (pmRK ph2).map base, ∀ b ∈ (pmRK ph1).map base, a = b →
            ((pmRK ph2).map base).idxOf a = ((pmRK ph1).map base).idxOf b := fun a ha b hb hab => by
          subst hab
          obtain ⟨ka, hka, rfl⟩ := List.mem_map.mp ha
          obtain ⟨kb, hkb, he⟩ := List.mem_map.mp hb
          have hkeq : kb = ka := MappedCompressed.base_injective he
          rw [hkeq] at hkb
          rw [idxOf_map_base, idxOf_map_base]
          exact (hidx_k ka hkb ka hka rfl).symm
        have hcl1 : ∀ w ∈ (pmRK ph1).map base, (sI_at (L_ideal L6 (i + 1)) i).basis w = false := fun w hw => by
          obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hw
          exact sI_at_clean_of_not_live x (i + 1) kw hx_odd hx0 hx_lt (by omega) (by omega) (by omega)
            ((mem_pool1065K_iff kw).mpr (hp1.2.2.1 kw hkw).1) (L_ideal L6 (i + 1)) hLi1.2.1 hLi1.2.2.1 hLi1.2.2.2
            (by simpa only [Nat.add_sub_cancel] using hclean_k kw hkw)
        have hm := moveReg_coupled ((pmRK ph2).map base) ((pmRK ph1).map base)
          (by simp [hp1.1, hp2.1]) (hp2.2.1.map MappedCompressed.base_injective) (hp1.2.1.map MappedCompressed.base_injective)
          hidx_w (pmRK_pool_mem ph2 h2) (pmRK_pool_mem ph1 h1) s (sI_at (L_ideal L6 (i + 1)) i) m1c
          (by simpa only [hph_eq2] using hcoupk) hcl1
        exact ⟨hm.1, hm.2.2.1, fun q hnp _ => hm.2.2.2 q hnp, hm.2.1,
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hm.2.2.2 q (hy_disj q hq))⟩
      have hex := layout_extra_facts
      have hsi := pmR_transitions_sameIdx
      dsimp only [s1]
      by_cases h281 : i = 281
      · rw [if_pos h281]
        have hph2 : pmPhase (i + 1) = 1 := by rw [h281]; decide
        have hph1 : pmPhase i = 0 := by rw [h281]; decide
        have hm := hmv_rev 1 0 (by decide) (by decide) hph2 hph1 hsi.1 (by rw [h281]; exact hex.2.2.2.2.1)
        dsimp only [pmRK] at hm
        exact ⟨hm.1, by simpa only [Ri, hph1, pmRK] using hm.2.1, hm.2.2.1,
          by rw [show Ri = pmR1K.map base by simp [Ri, hph1, pmRK], hm.2.2.2.1]; simpa only [hi1_eq, hph2, pmRK] using hpayk.1,
          by rw [hm.2.2.2.2]; exact hpayk.2⟩
      · rw [if_neg h281]
        by_cases h356 : i = 356
        · rw [if_pos h356]
          have hph2 : pmPhase (i + 1) = 2 := by rw [h356]; decide
          have hph1 : pmPhase i = 1 := by rw [h356]; decide
          have hm := hmv_rev 2 1 (by decide) (by decide) hph2 hph1 hsi.2.1 (by rw [h356]; exact hex.2.2.2.2.2.1)
          dsimp only [pmRK] at hm
          exact ⟨hm.1, by simpa only [Ri, hph1, pmRK] using hm.2.1, hm.2.2.1,
            by rw [show Ri = pmR2K.map base by simp [Ri, hph1, pmRK], hm.2.2.2.1]; simpa only [hi1_eq, hph2, pmRK] using hpayk.1,
            by rw [hm.2.2.2.2]; exact hpayk.2⟩
        · rw [if_neg h356]
          by_cases h396 : i = 396
          · rw [if_pos h396]
            have hph2 : pmPhase (i + 1) = 3 := by rw [h396]; decide
            have hph1 : pmPhase i = 2 := by rw [h396]; decide
            have hm := hmv_rev 3 2 (by decide) (by decide) hph2 hph1 hsi.2.2 (by rw [h396]; exact hex.2.2.2.2.2.2.1)
            dsimp only [pmRK] at hm
            exact ⟨hm.1, by simpa only [Ri, hph1, pmRK] using hm.2.1, hm.2.2.1,
              by rw [show Ri = pmR3K.map base by simp [Ri, hph1, pmRK], hm.2.2.2.1]; simpa only [hi1_eq, hph2, pmRK] using hpayk.1,
              by rw [hm.2.2.2.2]; exact hpayk.2⟩
          · rw [if_neg h396]
            dsimp only [ECDSAAdd.run]
            have hph_same : pmPhase (i + 1) = pmPhase i := by unfold pmPhase; split_ifs <;> omega
            exact ⟨rfl, by simpa only [Ri, hph_same] using hcoupk, fun _ _ _ => rfl,
              by simpa only [Ri, hi1_eq, hph_same] using hpayk.1, hpayk.2⟩
    -- 2. Optional `pmMulFusedGroup`
    set s2 := ECDSAAdd.run (if 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0 then pmMulFusedGroup ck fk fw yReg (i / 5 - 1) else []) m1f s1
    have hstepF : s2.phase = s1.phase ∧
        TwoStageCoupled Ri s2 (sI_at (L_ideal L6 (i + 1)) i) ∧
        (∀ q, q ∉ pool1065 → q ∉ yReg → s2.basis q = s1.basis q) ∧
        let g0 := min 71 ((176 + k) / 5)
        let z0 := ECDSAAdd.SkywalkNat.step^[5 * g0 + 1] (ECDSAAdd.SkywalkNat.init x ECDSAAdd.p)
        ECDSAAdd.regValue Ri s2.basis = (skywalkPayloadFor z0.u z0.v κ).1.val ∧
        ECDSAAdd.regValue yReg s2.basis = (skywalkPayloadFor z0.u z0.v κ).2.val := by
      dsimp only [s2]
      by_cases hf : 180 ≤ i ∧ i ≤ 355 ∧ i % 5 = 0
      · rw [if_pos hf]
        set g := i / 5 - 1
        have hg_eq : 5 * g + 5 = i := by omega
        have hg_mem : g ∈ List.range' 35 36 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
        have hgk0 : min 71 ((176 + k) / 5) = g := by omega
        have hgk1 : min 71 ((176 + (k + 1)) / 5) = g + 1 := by omega
        have hrg := rawGroupMap_props g hg_mem
        have hwf := workFusedK_props g hg_mem
        have hbits : ∀ j : Fin 5,
            s1.basis (rawGroupMap g ⟨2 * j.val, by omega⟩) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).1 ∧
            s1.basis (rawGroupMap g ⟨2 * j.val + 1, by omega⟩) =
              (SkywalkTrace.code (SkywalkTrace.next^[5 * g + j.val + 1] (SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)))).2 := fun j => by
          have hb1 := hstepM.2.1.2 (rawGroupMap g ⟨2 * j.val, by omega⟩) (hrg.1 _) (by dsimp only [Ri]; rw [← hg_eq]; exact hrg.2.1 _)
          have hb2 := hstepM.2.1.2 (rawGroupMap g ⟨2 * j.val + 1, by omega⟩) (hrg.1 _) (by dsimp only [Ri]; rw [← hg_eq]; exact hrg.2.1 _)
          rw [hb1, hb2, show i + 1 = 5 * g + 6 by omega, ← hg_eq]
          exact L_ideal_raw_fused_bits x hx0 hx_lt hgw L6 hst6 h0_6 h1028_6 g hg_mem j
        have hwork0 : ∀ w ∈ (workFusedK g).map base, s1.basis w = false := fun w hwm => by
          obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hwm
          have hkwp := hwf.2.2 kw hkw
          have hnr : base kw ∉ Ri := fun hm => by
            obtain ⟨kr, hkr, he⟩ := List.mem_map.mp hm
            have hkk : kr = kw := MappedCompressed.base_injective he; rw [hkk] at hkr
            have h1 := ((pmRK_props _ hph_i).2.2.1 kw hkr).2
            rw [← hg_eq, hkwp.2.1] at h1; cases h1
          rw [hstepM.2.1.2 _ (List.mem_map.mpr ⟨kw, hkwp.1, rfl⟩) hnr, show i + 1 = 5 * g + 6 by omega, ← hg_eq]
          exact sI_at_clean_of_not_live x (5 * g + 6) kw hx_odd hx0 hx_lt (by omega) (by omega) (by omega) hkwp.1
            (L_ideal L6 (5 * g + 6)) (by simpa only [show 5 * g + 6 = i + 1 by omega] using hLi1.2.1)
            (by simpa only [show 5 * g + 6 = i + 1 by omega] using hLi1.2.2.1)
            (by simpa only [show 5 * g + 6 = i + 1 by omega] using hLi1.2.2.2)
            (by simpa only [show 5 * g + 6 - 1 = 5 * g + 5 by omega] using hkwp.2.2)
        have hfcor := pmMulFusedGroup_correct ck fk fw hck hfk hfw_lo hfw_hi yReg hy x hx_odd hx_lt κ hgood
          g (by omega) (by omega) hwf.1 (wr2a_gf_disj yReg hy_nd hy_disj g hg_mem) s1 m1f hbits hwork0
          (by rw [hg_eq, ← hgk1]; exact ⟨hstepM.2.2.2.1, hstepM.2.2.2.2⟩)
        rw [hg_eq] at hfcor
        refine ⟨hfcor.1, ⟨hstepM.2.1.1, fun w hwp hwr => ?_⟩, fun q hnp hny => hfcor.2.1 q (fun hr => hnp (pmRK_pool_mem _ hph_i q hr)) hny,
          hgk0 ▸ hfcor.2.2.1, hgk0 ▸ hfcor.2.2.2⟩
        rw [hfcor.2.1 w hwr (fun hwy => hy_disj w hwy hwp)]; exact hstepM.2.1.2 w hwp hwr
      · rw [if_neg hf]
        dsimp only [ECDSAAdd.run]
        have hgk_eq : min 71 ((176 + (k + 1)) / 5) = min 71 ((176 + k) / 5) := by omega
        exact ⟨rfl, hstepM.2.1, fun _ _ _ => rfl, hgk_eq ▸ hstepM.2.2.2.1, hgk_eq ▸ hstepM.2.2.2.2⟩
    -- 3. `envStepRPhys i`
    have hstepE := envStepRPhys_coupled_step x hx_odd hx0 hx_lt hgw L6 hst6 h0_6 h1028_6 i hi_mem s2 m1e hstepF.2.1
    set s3 := ECDSAAdd.run (envStepRPhys i) m1e s2
    have hrec := ih (by omega) s3 m2
      (by simpa only [show i - 1 = 176 + k by omega] using hstepE.2.1)
      ⟨(ECDSAAdd.Arithmetic.regValue_congr Ri _ _ hstepE.2.2.1).trans hstepF.2.2.2.1,
       (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => hstepE.2.2.2 q (hy_disj q hq))).trans hstepF.2.2.2.2⟩
    exact ⟨hrec.1.trans (hstepE.1.trans (hstepF.1.trans hstepM.1)), hrec.2.1,
      fun q hnp hny => (hrec.2.2.1 q hnp hny).trans ((hstepE.2.2.2 q hnp).trans ((hstepF.2.2.1 q hnp hny).trans (hstepM.2.2.1 q hnp hny))),
      hrec.2.2.2.1, hrec.2.2.2.2⟩

/-! ### Master End-to-End Correctness: `pmDiv460V2_correct` & `pmMul460V2_correct` -/

theorem pmDiv460V2_correct (ck fk fw negFW : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (hneg_lo : 36 ≤ negFW) (hneg_hi : negFW ≤ 256)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1065) (hie_pool : isEven ∉ pool1065) (hie_y : isEven ∉ yReg)
    (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hXwin : X % 2 = 0 → X % 2 ^ negFW + cNat ≤ 2 ^ negFW)
    (hYwin : X % 2 = 0 → Y % 2 ^ negFW + cNat ≤ 2 ^ negFW)
    (hgood_env : GoodStack env460 (oddLiftNat X))
    (hgood_pm : GoodPMDivWalkV2 ck fk fw (oddLiftNat X) ((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)))
    (s : State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pmXReg s.basis = X) (hry : ECDSAAdd.regValue yReg s.basis = Y)
    (hie0 : s.basis isEven = false)
    (hcl : ∀ w ∈ pool1065, w ∉ pmXReg → s.basis w = false) :
    let res := ECDSAAdd.run (pmDiv460V2 ck fk fw negFW yReg isEven) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue yReg res.basis = ((Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)).val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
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
  have hnd_ol2 : (isEven :: pmCin :: (pmXReg ++ pmCarry255)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd_ol
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcin_nx : pmCin ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 pmCin; have := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
  have hcar_nx (w : Wire) (hw : w ∈ pmCarry255) : w ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 w; have := List.count_pos_iff.mpr hm; have := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at hcnt; omega
  dsimp only; unfold pmDiv460V2
  obtain ⟨m1_9, m10, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨m1_8, m9, h'⟩ := split_run _ _ m1_9 s; rw [h']; clear h'
  obtain ⟨m1_7, m8, h'⟩ := split_run _ _ m1_8 s; rw [h']; clear h'
  obtain ⟨m1_6, m7, h'⟩ := split_run _ _ m1_7 s; rw [h']; clear h'
  obtain ⟨m1_5, m6, h'⟩ := split_run _ _ m1_6 s; rw [h']; clear h'
  obtain ⟨m1_4, m5, h'⟩ := split_run _ _ m1_5 s; rw [h']; clear h'
  obtain ⟨m1_3, m4, h'⟩ := split_run _ _ m1_4 s; rw [h']; clear h'
  obtain ⟨m1_2, m3, h'⟩ := split_run _ _ m1_3 s; rw [h']; clear h'
  obtain ⟨m1, m2, h'⟩ := split_run _ _ m1_2 s; rw [h']; clear h'
  obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPre negFW pmXReg yReg pmCarry255 isEven pmCin) m1 s = u := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run pmForwardPre177 m2 s1 = u := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run ((List.range 35).flatMap (pmDivGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) m3 s2 = u := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run ((List.range' 177 262).flatMap (divInterleavedStep ck fk fw yReg)) m4 s3 = u := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ u, ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) m5 s4 = u := ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ u, ECDSAAdd.run ((List.range' 71 16).flatMap (pmDivGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) m6 s5 = u := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ u, ECDSAAdd.run (pmDivCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) m7 s6 = u := ⟨_, rfl⟩
  obtain ⟨s8, hs8⟩ : ∃ u, ECDSAAdd.run (copyRegister none yReg (pmR4K.map base)) m8 s7 = u := ⟨_, rfl⟩
  obtain ⟨s9, hs9⟩ : ∃ u, ECDSAAdd.run pmReverse460 m9 s8 = u := ⟨_, rfl⟩
  obtain ⟨s10, hs10⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPost negFW pmXReg pmCarry255 isEven pmCin) m10 s9 = u := ⟨_, rfl⟩
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
  -- Stage 1: `pmOddLiftPre`
  have h1 := pmOddLiftPre_correct negFW hneg_lo hneg_hi pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy pmCarry255_len hnd_ol s m1 X Y hX0 hX hY0 hY hXwin hYwin
    hrx hry hie0 (hcl pmCin hpool.2.1 hcin_nx) (fun w hw => hcl w (hpool.1 w hw) (hcar_nx w hw))
  rw [hs1] at h1
  have hodd := oddLiftNat_odd hX0 hX
  have hs1_cl : ∀ w ∈ pool1065, w ∉ pmXReg → s1.basis w = false := fun w hw hnx =>
    (h1.2.2.2.2 w hnx (fun hyw => hy_disj w hyw hw) (fun e => hie_pool (e ▸ hw))).trans (hcl w hw hnx)
  -- Trajectory
  obtain ⟨L6, rawCl, hL6_ph, hst6, hL6_0, hL6_1028, hL8_ph, hPreF, _, _, hRev460, hTermF, _, h6_gm, h8_gm, h8_c3, h8_cl, h8_dec1, hraw_g, hraw_leg, hraw_c3_leg⟩ :=
    pmPre177_trajectory (oddLiftNat X) hodd.1 hodd.2.1 hodd.2.2 hgood_env s1 h1.2.2.1 hs1_cl
  obtain ⟨L7, hL7⟩ : ∃ u, L_ideal L6 439 = u := ⟨_, rfl⟩
  obtain ⟨L8, hL8⟩ : ∃ u, ECDSAAdd.run (Codec3.encodeAt (codec3Base base)) List.nil (ECDSAAdd.run (envClear env460) List.nil L7) = u := ⟨_, rfl⟩
  rw [hL7, hL8] at hL8_ph hRev460 hTermF h8_gm h8_c3 h8_cl h8_dec1
  set κ : ECDSAAdd.Fp := (Y : ECDSAAdd.Fp) / (X : ECDSAAdd.Fp)
  have hx_ne : (X : ECDSAAdd.Fp) ≠ 0 := fun h => by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hX, ZMod.val_zero] at hv; omega
  -- Stage 2: `pmForwardPre177`
  have h2 := hPreF m2
  rw [hs2] at h2
  have hlf := layout_cert_facts
  have hR1_cl_sI : ∀ w ∈ pmR1K.map base, (sI_at L6 176).basis w = false := fun w hw => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    exact sI_at_clean_of_not_live (oddLiftNat X) 177 k hodd.1 hodd.2.1 hodd.2.2 (by decide) (by decide) (by decide)
      ((mem_pool1065K_iff k).mpr ((pmRK_props 0 (by decide)).2.2.1 k hk).1) L6 hst6 hL6_0 hL6_1028 (hlf.2.2.2.2.2.2.2.2.2.1 k hk)
  have hs2_y : ECDSAAdd.regValue yReg s2.basis = ((oddLiftNat X : ECDSAAdd.Fp) * κ).val := by
    rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h2.2.1 q (hy_disj q hq)), h1.2.2.2.1]
    have hprod : ((oddLiftNat X : ECDSAAdd.Fp) * κ) = ((if X % 2 = 0 then ECDSAAdd.p - Y else Y : Nat) : ECDSAAdd.Fp) := by
      unfold oddLiftNat; dsimp only [κ]
      by_cases he : X % 2 = 0
      · simp only [he, ↓reduceIte, Nat.cast_sub (le_of_lt hX), Nat.cast_sub (le_of_lt hY), ZMod.natCast_self]; field_simp [hx_ne]; ring
      · simp only [he, ↓reduceIte]; field_simp [hx_ne]
    rw [hprod, ZMod.val_natCast_of_lt (by split_ifs <;> omega)]
  have hs2_R1 : ECDSAAdd.regValue (pmR1K.map base) s2.basis = 0 :=
    (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => (h2.2.2 w (pmRK_pool_mem 0 (by decide) w hw)).trans (hR1_cl_sI w hw))
  have hst1_pay := skywalkPayload_step1_start (oddLiftNat X) hodd.1 hodd.2.2 κ
  -- Stage 3: Early groups `0..34`
  have hs2_d0 : s2.basis pmDec0 = false := by
    rw [h2.2.2 pmDec0 (clean345_sub_pool1065 pmDec0 pmWork_mem_clean345.2.2.2.2), pmDec0, clean345_getD_eq_base 342 (by decide)]
    exact sI_at_clean_of_not_live (oddLiftNat X) 177 _ hodd.1 hodd.2.1 hodd.2.2 (by decide) (by decide) (by decide)
      ((mem_pool1065K_iff _).mpr (clean345K_sub_pool1065K _ (by
        have hlt : 342 < clean345K.length := by rw [clean345K_len]; decide
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt)))
      L6 hst6 hL6_0 hL6_1028 hlf.2.2.2.2.2.2.2.1
  have hs2_d1 : s2.basis pmDec1 = false := by
    rw [h2.2.2 pmDec1 (codec3Map_props.1 5), pmDec1, codec3Base, codec3Id_eq_K, phi449_base]
    exact sI_at_clean_of_not_live (oddLiftNat X) 177 _ hodd.1 hodd.2.1 hodd.2.2 (by decide) (by decide) (by decide)
      ((mem_pool1065K_iff _).mpr (by decide))
      L6 hst6 hL6_0 hL6_1028 hlf.2.2.2.2.2.2.2.2.1
  have hs2_w177 : ∀ w ∈ work177K.map base, s2.basis w = false := fun w hw => by
    obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hw
    have hp := work177K_props.2.2 kw hkw
    rw [h2.2.2 _ (List.mem_map.mpr ⟨kw, hp.1, rfl⟩)]
    exact sI_at_clean_of_not_live (oddLiftNat X) 177 kw hodd.1 hodd.2.1 hodd.2.2 (by decide) (by decide) (by decide) hp.1 L6 hst6 hL6_0 hL6_1028 hp.2.2.1
  have h3 := divEarly_loop ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj (oddLiftNat X) hodd.1 hodd.2.2 κ hgood_pm
    rawCl s2 m3 hraw_g hraw_leg (fun g hg r h5 h9 => (h2.2.2 _ ((groupMap_props g (by omega)).1 r)).trans (h6_gm g hg r h5 h9))
    hs2_d0 hs2_d1 hs2_w177 35 (le_refl 35) (by dsimp only; rw [hst1_pay, ZMod.val_zero]; exact ⟨hs2_R1, hs2_y⟩)
  rw [hs3] at h3
  -- Stage 4: Interleaved `177..438`
  have hcoup3 : TwoStageCoupled (pmR1K.map base) s3 (sI_at L6 176) :=
    ⟨hR1_cl_sI, fun w hwp hwr => (h3.2.1 w hwr (fun hwy => hy_disj w hwy hwp)).trans (h2.2.2 w hwp)⟩
  have h4 := divInterleaved_loop ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj (oddLiftNat X) hodd.1 hodd.2.1 hodd.2.2
    (goodStack_toWidths hgood_env) κ hgood_pm L6 hst6 hL6_0 hL6_1028 s3 m4 hcoup3 ⟨h3.2.2.1, h3.2.2.2⟩ 262 (le_refl 262)
  have hph439 : pmPhase (177 + 262) = 3 := by decide
  have hg439 : min 71 ((176 + 262) / 5) = 71 := by decide
  rw [hs4, hph439, hg439, show 177 + 262 = 439 from rfl, show 176 + 262 = 438 from rfl, hL7] at h4
  -- Stage 5: `envClear ++ envPackLast`
  have hterm_disj : ∀ w ∈ pmR4K.map base, w ∉ ECDSAAdd.wires (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460)) := by
    intro w hwr hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwr
    have hren : ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460) =
        ECDSAAdd.renameProgram sig2F (envClear env460) ++ ECDSAAdd.renameProgram sig2F (envPackLast env460) := List.map_append
    rw [hren, ECDSAAdd.wires_append, Finset.mem_union] at hw
    have hex := layout_extra_facts
    have hR4_in := ((pmRK_props 3 (by decide)).2.2.1 k hk).2
    rcases hw with hw | hw
    · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem sig2F _ _ hw
      rw [envClear, env460_S.1, skywalkTerminalClear_wires] at hu
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · have h1 : sig2F (base 438) = base (phi449K 438) := by rw [sig2F_base]; exact congrArg base (by decide)
        rw [h1] at huw; rw [← MappedCompressed.base_injective huw, hex.2.2.2.2.2.2.2.2.1] at hR4_in; cases hR4_in
      · have h1 : sig2F (base 439) = base (phi449K 439) := by rw [sig2F_base]; exact congrArg base (by decide)
        rw [h1] at huw; rw [← MappedCompressed.base_injective huw, hex.2.2.2.2.2.2.2.2.2.1] at hR4_in; cases hR4_in
      · have h1 : sig2F (base 770) = base (phi449K 770) := by rw [sig2F_base]; exact congrArg base (by decide)
        rw [h1] at huw; rw [← MappedCompressed.base_injective huw, hex.2.2.2.2.2.2.2.2.2.2.1] at hR4_in; cases hR4_in
    · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem sig2F _ _ hw
      rw [envPackLast_env460] at hu
      obtain ⟨v, hv, rfl⟩ := renameProgram_wires_mem (OB5.sig 438) _ u hu
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ((Codec3.supportAt (codec3Base base)).1 hv)
      change phi449 (codec3Base base r) = base k at huw
      rw [show phi449 (codec3Base base r) = codec3Map r from rfl, codec3Map_eq_base] at huw
      rw [← MappedCompressed.base_injective huw, (hex.2.2.1 r).1] at hR4_in; cases hR4_in
  have h5 := coupled_of_disjoint_prog (pmR4K.map base) (ECDSAAdd.renameProgram sig2F (envClear env460 ++ envPackLast env460))
    pmForwardPre177_static.2.2.2.2 hterm_disj s4 (sI_at L7 438) m5 h4.2.1
  rw [hs5, hTermF m5] at h5
  have h5_ph : s5.phase = s4.phase := by
    have h1 := h5.1
    have hL7p := (L_ideal_props _ hodd.2.1 hodd.2.2 (goodStack_toWidths hgood_env) L6 hst6 hL6_0 hL6_1028 439 (by omega) (le_refl 439)).1
    rw [hL7] at hL7p
    have h2 : (sI_at L8 438).phase = (sI_at L7 438).phase := by
      rw [sI_at_phase, sI_at_phase, hL8_ph, hL7p, hL6_ph]
    rw [h2, Bool.xor_self, Bool.xor_false] at h1; exact h1
  -- Stage 6: Late groups `71..86`
  have hs5_d0 : s5.basis pmDec0 = false := by
    have hnr := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 5
    rw [h5.2.1.2 pmDec0 (clean345_sub_pool1065 _ pmWork_mem_clean345.2.2.2.2) hnr.1]
    exact h8_cl pmDec0 pmWork_mem_clean345.2.2.2.2
  have hs5_d1 : s5.basis pmDec1 = false := by
    have hnr := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 9
    rw [h5.2.1.2 pmDec1 (codec3Map_props.1 5) hnr.1]; exact h8_dec1
  have hs5_w86 : ∀ w ∈ (pmRemC345K.take 86).map base, s5.basis w = false := fun w hw => by
    obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hw
    have hp := pmRemC345K_take86_props.2.2 kw hkw
    have hnr : base kw ∉ pmR4K.map base := fun hm => by
      obtain ⟨kr, hkr, he⟩ := List.mem_map.mp hm
      have hkk : kr = kw := MappedCompressed.base_injective he; rw [hkk] at hkr
      have h1 := ((pmRK_props 3 (by decide)).2.2.1 kw hkr).2; rw [hp.2.2] at h1; cases h1
    rw [h5.2.1.2 _ (List.mem_map.mpr ⟨kw, hp.2.1, rfl⟩) hnr]
    exact h8_cl _ (pmRemC345K_sub_clean345 _ (List.mem_map.mpr ⟨kw, List.mem_of_mem_take hkw, rfl⟩))
  have hs5_R4 : ECDSAAdd.regValue (pmR4K.map base) s5.basis = ECDSAAdd.regValue (pmR4K.map base) s4.basis :=
    ECDSAAdd.Arithmetic.regValue_congr (pmR4K.map base) _ _ h5.2.2.1
  have hs5_y : ECDSAAdd.regValue yReg s5.basis = ECDSAAdd.regValue yReg s4.basis :=
    ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h5.2.2.2 q (hy_disj q hq))
  have h6 := divLate_loop ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj (oddLiftNat X) hodd.1 hodd.2.2 κ hgood_pm
    rawCl s5 m6 hraw_g hraw_leg
    (fun g hg r h5' h9' => (h5.2.1.2 _ ((groupMap_props g (by have := List.mem_range'_1.mp hg; omega)).1 r) ((wr2a_g71_disj yReg hy_nd hy_disj g hg).1 r).1).trans (h8_gm g (by have := List.mem_range'_1.mp hg; omega) r h5' h9'))
    hs5_d0 hs5_d1 hs5_w86 16 (le_refl 16) ⟨hs5_R4.trans h4.2.2.2.1, hs5_y.trans h4.2.2.2.2⟩
  rw [hs6] at h6
  -- Stage 7: Codec3 (`436..438`)
  have hc3d := wr2a_c3_disj yReg hy_nd hy_disj
  have hR4_len : (pmR4K.map base).length = 256 := by simpa [pmRK] using (pmRK_props 3 (by decide)).1
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hw_nry : ∀ w ∈ (pmRemC345K.take 86).map base, w ∉ pmR4K.map base ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hc3d.2 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  -- At `439`, `z.u = 0` and `z.v = 1` so payload is `(κ, κ)`!
  have hterm439 : (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init (oddLiftNat X) ECDSAAdd.p)).u = 0 ∧
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init (oddLiftNat X) ECDSAAdd.p)).v = 1 :=
    ⟨(goodStack_toWidths hgood_env).1, (skywalkNat_term_mono_local hodd.1 hodd.2.2 (goodStack_toWidths hgood_env).1 (le_refl 439)).2⟩
  have h7 := pmDivCodec3GroupW_correct ck fk fw hck hfk hfw_lo hfw_hi yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)
    hy hR4_len hrem86 (oddLiftNat X) hodd.1 hodd.2.2 κ hgood_pm hterm439 hc3d.2 hc3d.1 rawCl s6 m7 hraw_g hraw_c3_leg
    (fun r => (h6.2.1 _ (hc3d.1 r).1 (hc3d.1 r).2.1).trans ((h5.2.1.2 _ (codec3Map_props.1 r) (hc3d.1 r).1).trans (h8_c3 r)))
    (fun w hwm => (h6.2.1 w (hw_nry w hwm).1 (hw_nry w hwm).2).trans (hs5_w86 w hwm))
    ⟨h6.2.2.1, h6.2.2.2⟩
  rw [hs7] at h7
  -- Stage 8: `copyRegister none yReg (pmR4K.map base)` zeroes `R4`!
  have hnd_cp : (yReg ++ pmR4K.map base).Nodup :=
    List.nodup_append'.mpr ⟨hy_nd, (pmRK_props 3 (by decide)).2.1.map MappedCompressed.base_injective,
      fun w hwy hwr => hy_disj w hwy (pmRK_pool_mem 3 (by decide) w hwr)⟩
  have h8 := copyRegister_correct none yReg (pmR4K.map base) (by rw [hy, hR4_len]) hnd_cp (by simp) s7 m8
  rw [hs8] at h8
  have hR4_zero : ECDSAAdd.regValue (pmR4K.map base) s8.basis = 0 := by
    rw [h8.2.2, h7.2.2.1, h7.2.2.2, copyValue, Nat.xor_self]
  have hs8_pool : ∀ w ∈ pool1065, s8.basis w = (sI_at L8 438).basis w := by
    intro w hwp
    by_cases hwr : w ∈ pmR4K.map base
    · rw [(ECDSAAdd.Arithmetic.regValue_zero _ _).mp hR4_zero w hwr, h8_cl w (pmR4K_sub_clean345 w hwr)]
    · rw [h8.2.1 w hwr, h7.2.1 w hwr (fun hwy => hy_disj w hwy hwp), h6.2.1 w hwr (fun hwy => hy_disj w hwy hwp)]
      exact h5.2.1.2 w hwp hwr
  -- Stage 9: `pmReverse460`
  have h9 := hRev460 s8 m9 hs8_pool
  rw [hs9] at h9
  -- Stage 10: `pmOddLiftPost`
  have hs8_out (q : Wire) (hqp : q ∉ pool1065) (hqy : q ∉ yReg) : s8.basis q = s1.basis q := by
    have hqr4 : q ∉ pmR4K.map base := fun h => hqp (pmRK_pool_mem 3 (by decide) q h)
    have hqr1 : q ∉ pmR1K.map base := fun h => hqp (pmRK_pool_mem 0 (by decide) q h)
    exact (h8.2.1 q hqr4).trans ((h7.2.1 q hqr4 hqy).trans ((h6.2.1 q hqr4 hqy).trans
      ((h5.2.2.2 q hqp).trans ((h4.2.2.1 q hqp hqy).trans ((h3.2.1 q hqr1 hqy).trans (h2.2.1 q hqp))))))
  have hs9_x : ECDSAAdd.regValue pmXReg s9.basis = oddLiftNat X :=
    (ECDSAAdd.Arithmetic.regValue_congr pmXReg _ _ (fun q hq => h9.2.1 q (hpool.2.2.1 q hq))).trans h1.2.2.1
  have hs9_ie : s9.basis isEven = decide (X % 2 = 0) :=
    (h9.2.2 isEven hie_pool).trans ((hs8_out isEven hie_pool hie_y).trans h1.2.1)
  have hs9_cin : s9.basis pmCin = false := (h9.2.1 pmCin hpool.2.1).trans (hs1_cl pmCin hpool.2.1 hcin_nx)
  have hs9_car : ∀ w ∈ pmCarry255, s9.basis w = false := fun w hw =>
    (h9.2.1 w (hpool.1 w hw)).trans (hs1_cl w (hpool.1 w hw) (hcar_nx w hw))
  have h10 := pmOddLiftPost_correct negFW hneg_lo hneg_hi pmXReg pmCarry255 isEven pmCin pmXReg_len pmCarry255_len hnd_ol2 s9 m10 X hX0 hX hXwin
    hs9_x hs9_ie hs9_cin hs9_car
  rw [hs10] at h10
  have h10_x_eq : ∀ q ∈ pmXReg, s10.basis q = s.basis q := by
    have hv : ECDSAAdd.regValue pmXReg s10.basis = ECDSAAdd.regValue pmXReg s.basis := h10.2.2.1.trans hrx.symm
    have hnd_x : pmXReg.Nodup := by
      have hcnt := List.nodup_iff_count.mp hpool.2.2.2
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    exact fun q hq => regValue_inj_local pmXReg hnd_x s10.basis s.basis hv q hq
  have hs8_y : ECDSAAdd.regValue yReg s8.basis = κ.val :=
    (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h8.2.1 q (fun hr => hy_disj q hq (pmRK_pool_mem 3 (by decide) q hr)))).trans h7.2.2.2
  refine ⟨h10.1.trans (h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5_ph.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))))))),
    fun q hqy => ?_, ?_⟩
  · by_cases hqx : q ∈ pmXReg
    · exact h10_x_eq q hqx
    · by_cases hqi : q = isEven
      · subst hqi; rw [h10.2.1, hie0]
      · rw [h10.2.2.2 q hqx hqi]
        by_cases hqp : q ∈ pool1065
        · rw [h9.2.1 q hqp, hs1_cl q hqp hqx, hcl q hqp hqx]
        · exact (h9.2.2 q hqp).trans ((hs8_out q hqp hqy).trans (h1.2.2.2.2 q hqx hqy hqi))
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq =>
      (h10.2.2.2 q (fun hx' => hy_disj q hq (hpool.2.2.1 q hx')) (fun e => hie_y (e ▸ hq))).trans
        (h9.2.2 q (hy_disj q hq))), hs8_y]

theorem pmMul460V2_correct (ck fk fw negFW : Nat)
    (hck : 2 ≤ ck ∧ ck ≤ 80) (hfk : 1 ≤ fk ∧ fk ≤ 79) (hfw_lo : 36 ≤ fw) (hfw_hi : fw ≤ 81)
    (hneg_lo : 36 ≤ negFW) (hneg_hi : negFW ≤ 256)
    (yReg : List Wire) (isEven : Wire) (hy : yReg.length = 256) (hy_nd : yReg.Nodup)
    (hy_disj : ∀ w ∈ yReg, w ∉ pool1065) (hie_pool : isEven ∉ pool1065) (hie_y : isEven ∉ yReg)
    (X Y : Nat) (hX0 : 0 < X) (hX : X < ECDSAAdd.p) (hY0 : 0 < Y) (hY : Y < ECDSAAdd.p)
    (hXwin : X % 2 = 0 → X % 2 ^ negFW + cNat ≤ 2 ^ negFW)
    (hYwin : X % 2 = 0 → Y % 2 ^ negFW + cNat ≤ 2 ^ negFW)
    (hgood_env : GoodStack env460 (oddLiftNat X))
    (hgood_pm : GoodPMMulWalkV2 ck fk fw (oddLiftNat X) (if X % 2 = 0 then -(Y : ECDSAAdd.Fp) else (Y : ECDSAAdd.Fp)))
    (s : State) (m : List Bool)
    (hrx : ECDSAAdd.regValue pmXReg s.basis = X) (hry : ECDSAAdd.regValue yReg s.basis = Y)
    (hie0 : s.basis isEven = false)
    (hcl : ∀ w ∈ pool1065, w ∉ pmXReg → s.basis w = false) :
    let res := ECDSAAdd.run (pmMul460V2 ck fk fw negFW yReg isEven) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ yReg → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue yReg res.basis = ((Y : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp)).val := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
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
  have hnd_ol2 : (isEven :: pmCin :: (pmXReg ++ pmCarry255)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd_ol
    apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcin_nx : pmCin ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 pmCin; have := List.count_pos_iff.mpr hm
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hcnt; omega
  have hcar_nx (w : Wire) (hw : w ∈ pmCarry255) : w ∉ pmXReg := fun hm => by
    have hcnt := List.nodup_iff_count.mp hpool.2.2.2 w; have := List.count_pos_iff.mpr hm; have := List.count_pos_iff.mpr hw
    simp only [List.count_cons, List.count_append] at hcnt; omega
  dsimp only; unfold pmMul460V2
  obtain ⟨m1_9, m10, h'⟩ := split_run _ _ m s; rw [h']; clear h'
  obtain ⟨m1_8, m9, h'⟩ := split_run _ _ m1_9 s; rw [h']; clear h'
  obtain ⟨m1_7, m8, h'⟩ := split_run _ _ m1_8 s; rw [h']; clear h'
  obtain ⟨m1_6, m7, h'⟩ := split_run _ _ m1_7 s; rw [h']; clear h'
  obtain ⟨m1_5, m6, h'⟩ := split_run _ _ m1_6 s; rw [h']; clear h'
  obtain ⟨m1_4, m5, h'⟩ := split_run _ _ m1_5 s; rw [h']; clear h'
  obtain ⟨m1_3, m4, h'⟩ := split_run _ _ m1_4 s; rw [h']; clear h'
  obtain ⟨m1_2, m3, h'⟩ := split_run _ _ m1_3 s; rw [h']; clear h'
  obtain ⟨m1, m2, h'⟩ := split_run _ _ m1_2 s; rw [h']; clear h'
  obtain ⟨s1, hs1⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPre negFW pmXReg yReg pmCarry255 isEven pmCin) m1 s = u := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ u, ECDSAAdd.run pmForward460 m2 s1 = u := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ u, ECDSAAdd.run (copyRegister none yReg (pmR4K.map base)) m3 s2 = u := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ u, ECDSAAdd.run (pmMulCodec3GroupW ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)) m4 s3 = u := ⟨_, rfl⟩
  obtain ⟨s5, hs5⟩ : ∃ u, ECDSAAdd.run ((List.range' 71 16).reverse.flatMap (pmMulGroupW false ck fk fw yReg (pmR4K.map base) ((pmRemC345K.take 86).map base))) m5 s4 = u := ⟨_, rfl⟩
  obtain ⟨s6, hs6⟩ : ∃ u, ECDSAAdd.run (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) m6 s5 = u := ⟨_, rfl⟩
  obtain ⟨s7, hs7⟩ : ∃ u, ECDSAAdd.run ((List.range' 177 262).reverse.flatMap (mulInterleavedStep ck fk fw yReg)) m7 s6 = u := ⟨_, rfl⟩
  obtain ⟨s8, hs8⟩ : ∃ u, ECDSAAdd.run ((List.range 35).reverse.flatMap (pmMulGroupW true ck fk fw yReg (pmR1K.map base) (work177K.map base))) m8 s7 = u := ⟨_, rfl⟩
  obtain ⟨s9, hs9⟩ : ∃ u, ECDSAAdd.run pmReversePre177 m9 s8 = u := ⟨_, rfl⟩
  obtain ⟨s10, hs10⟩ : ∃ u, ECDSAAdd.run (pmOddLiftPost negFW pmXReg pmCarry255 isEven pmCin) m10 s9 = u := ⟨_, rfl⟩
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
  -- Stage 1: `pmOddLiftPre`
  have h1 := pmOddLiftPre_correct negFW hneg_lo hneg_hi pmXReg yReg pmCarry255 isEven pmCin pmXReg_len hy pmCarry255_len hnd_ol s m1 X Y hX0 hX hY0 hY hXwin hYwin
    hrx hry hie0 (hcl pmCin hpool.2.1 hcin_nx) (fun w hw => hcl w (hpool.1 w hw) (hcar_nx w hw))
  rw [hs1] at h1
  have hodd := oddLiftNat_odd hX0 hX
  have hs1_cl : ∀ w ∈ pool1065, w ∉ pmXReg → s1.basis w = false := fun w hw hnx =>
    (h1.2.2.2.2 w hnx (fun hyw => hy_disj w hyw hw) (fun e => hie_pool (e ▸ hw))).trans (hcl w hw hnx)
  -- Trajectory
  obtain ⟨L6, rawCl, hL6_ph, hst6, hL6_0, hL6_1028, hL8_ph, _, hRevPre, hFwd460, _, _, hTermR, h6_gm, h8_gm, h8_c3, h8_cl, h8_dec1, hraw_g, hraw_leg, hraw_c3_leg⟩ :=
    pmPre177_trajectory (oddLiftNat X) hodd.1 hodd.2.1 hodd.2.2 hgood_env s1 h1.2.2.1 hs1_cl
  obtain ⟨L7, hL7⟩ : ∃ u, L_ideal L6 439 = u := ⟨_, rfl⟩
  obtain ⟨L8, hL8⟩ : ∃ u, ECDSAAdd.run (Codec3.encodeAt (codec3Base base)) List.nil (ECDSAAdd.run (envClear env460) List.nil L7) = u := ⟨_, rfl⟩
  rw [hL7, hL8] at hL8_ph hFwd460 hTermR h8_gm h8_c3 h8_cl h8_dec1
  set κ : ECDSAAdd.Fp := if X % 2 = 0 then -(Y : ECDSAAdd.Fp) else (Y : ECDSAAdd.Fp)
  -- Stage 2: `pmForward460`
  have h2 := hFwd460 m2
  rw [hs2] at h2
  have hs2_y : ECDSAAdd.regValue yReg s2.basis = κ.val := by
    rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h2.2.1 q (hy_disj q hq)), h1.2.2.2.1]
    dsimp only [κ]
    by_cases he : X % 2 = 0
    · simp only [he, ↓reduceIte]
      have hneg : -(Y : ECDSAAdd.Fp) = ((ECDSAAdd.p - Y : Nat) : ECDSAAdd.Fp) := by
        rw [Nat.cast_sub (le_of_lt hY), ZMod.natCast_self]; ring
      rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    · simp only [he, ↓reduceIte, ZMod.val_natCast_of_lt hY]
  have hs2_R4 : ECDSAAdd.regValue (pmR4K.map base) s2.basis = 0 :=
    (ECDSAAdd.Arithmetic.regValue_zero _ _).mpr (fun w hw => (h2.2.2 w (pmRK_pool_mem 3 (by decide) w hw)).trans (h8_cl w (pmR4K_sub_clean345 w hw)))
  -- Stage 3: `copyRegister none yReg R4` loads `R4 ← κ.val`!
  have hR4_len : (pmR4K.map base).length = 256 := by simpa [pmRK] using (pmRK_props 3 (by decide)).1
  have hrem86 : ((pmRemC345K.take 86).map base).length = 86 := by rw [List.length_map, pmRemC345K_take86_props.1]
  have hnd_cp : (yReg ++ pmR4K.map base).Nodup :=
    List.nodup_append'.mpr ⟨hy_nd, (pmRK_props 3 (by decide)).2.1.map MappedCompressed.base_injective,
      fun w hwy hwr => hy_disj w hwy (pmRK_pool_mem 3 (by decide) w hwr)⟩
  have h3 := copyRegister_correct none yReg (pmR4K.map base) (by rw [hy, hR4_len]) hnd_cp (by simp) s2 m3
  rw [hs3] at h3
  have hs3_R4 : ECDSAAdd.regValue (pmR4K.map base) s3.basis = κ.val := by
    rw [h3.2.2, hs2_R4, hs2_y, copyValue, Nat.zero_xor]
  have hs3_y : ECDSAAdd.regValue yReg s3.basis = κ.val :=
    (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h3.2.1 q (fun hr => hy_disj q hq (pmRK_pool_mem 3 (by decide) q hr)))).trans hs2_y
  have hterm439 : (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init (oddLiftNat X) ECDSAAdd.p)).u = 0 ∧
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init (oddLiftNat X) ECDSAAdd.p)).v = 1 :=
    ⟨(goodStack_toWidths hgood_env).1, (skywalkNat_term_mono_local hodd.1 hodd.2.2 (goodStack_toWidths hgood_env).1 (le_refl 439)).2⟩
  have hpay439 : skywalkPayloadFor (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init (oddLiftNat X) ECDSAAdd.p)).u
      (ECDSAAdd.SkywalkNat.step^[439] (ECDSAAdd.SkywalkNat.init (oddLiftNat X) ECDSAAdd.p)).v κ = (κ, κ) := by
    rw [hterm439.1, hterm439.2]; simp only [skywalkPayloadFor, Nat.cast_zero, mul_zero, Nat.cast_one, zero_add, one_mul]
  -- Stage 4: `pmMulCodec3GroupW`
  have hc3d := wr2a_c3_disj yReg hy_nd hy_disj
  have hw_nry : ∀ w ∈ (pmRemC345K.take 86).map base, w ∉ pmR4K.map base ∧ w ∉ yReg := fun w hwm => by
    have hcnt := List.nodup_iff_count.mp (hc3d.2 0) w
    have h1 := List.count_pos_iff.mpr hwm
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
    · have h2 := List.count_pos_iff.mpr hm; simp only [List.count_cons, List.count_append] at hcnt; omega
  have hs3_w86 : ∀ w ∈ (pmRemC345K.take 86).map base, s3.basis w = false := fun w hw => by
    rw [h3.2.1 w (hw_nry w hw).1]
    obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hw
    have hp := pmRemC345K_take86_props.2.2 kw hkw
    rw [h2.2.2 _ (List.mem_map.mpr ⟨kw, hp.2.1, rfl⟩)]
    exact h8_cl _ (pmRemC345K_sub_clean345 _ (List.mem_map.mpr ⟨kw, List.mem_of_mem_take hkw, rfl⟩))
  have h4 := pmMulCodec3GroupW_correct ck fk fw hck hfk hfw_lo hfw_hi yReg (pmR4K.map base) ((pmRemC345K.take 86).map base)
    hy hR4_len hrem86 (oddLiftNat X) hodd.1 hodd.2.2 κ hgood_pm hterm439 hc3d.2 hc3d.1 rawCl s3 m4 hraw_g hraw_c3_leg
    (fun r => (h3.2.1 _ (hc3d.1 r).1).trans ((h2.2.2 _ (codec3Map_props.1 r)).trans (h8_c3 r)))
    hs3_w86 ⟨hs3_R4, hs3_y⟩
  rw [hs4] at h4
  -- Stage 5: Late groups `86` down to `71`
  have hd0_nry : pmDec0 ∉ pmR4K.map base ∧ pmDec0 ∉ yReg := by
    have h := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 5; exact ⟨h.1, h.2.1⟩
  have hd1_nry : pmDec1 ∉ pmR4K.map base ∧ pmDec1 ∉ yReg := by
    have h := (wr2a_g71_disj yReg hy_nd hy_disj 71 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)).1 9; exact ⟨h.1, h.2.1⟩
  have h5 := mulLate_loop ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj (oddLiftNat X) hodd.1 hodd.2.2 κ hgood_pm
    rawCl s4 m5 hraw_g hraw_leg
    (fun g hg r h5' h9' => (h4.2.1 _ ((wr2a_g71_disj yReg hy_nd hy_disj g hg).1 r).1 ((wr2a_g71_disj yReg hy_nd hy_disj g hg).1 r).2.1).trans
      ((h3.2.1 _ ((wr2a_g71_disj yReg hy_nd hy_disj g hg).1 r).1).trans
        ((h2.2.2 _ ((groupMap_props g (by have := List.mem_range'_1.mp hg; omega)).1 r)).trans
          (h8_gm g (by have := List.mem_range'_1.mp hg; omega) r h5' h9'))))
    ((h4.2.1 _ hd0_nry.1 hd0_nry.2).trans ((h3.2.1 _ hd0_nry.1).trans ((h2.2.2 _ (clean345_sub_pool1065 _ pmWork_mem_clean345.2.2.2.2)).trans (h8_cl _ pmWork_mem_clean345.2.2.2.2))))
    ((h4.2.1 _ hd1_nry.1 hd1_nry.2).trans ((h3.2.1 _ hd1_nry.1).trans ((h2.2.2 _ (codec3Map_props.1 5)).trans h8_dec1)))
    (fun w hw => (h4.2.1 w (hw_nry w hw).1 (hw_nry w hw).2).trans (hs3_w86 w hw))
    16 (le_refl 16) ⟨h4.2.2.1, h4.2.2.2⟩
  rw [hs5] at h5
  -- Stage 6: `envDecodeLast ++ envClear`
  have hcoup5 : TwoStageCoupled (pmR4K.map base) s5 (sI_at L8 438) :=
    ⟨fun w hw => h8_cl w (pmR4K_sub_clean345 w hw),
     fun w hwp hwr => (h5.2.1 w hwr (fun hwy => hy_disj w hwy hwp)).trans
       ((h4.2.1 w hwr (fun hwy => hy_disj w hwy hwp)).trans ((h3.2.1 w hwr).trans (h2.2.2 w hwp)))⟩
  have hterm_disj : ∀ w ∈ pmR4K.map base, w ∉ ECDSAAdd.wires (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460)) := by
    intro w hwr hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hwr
    have hren : ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460) =
        ECDSAAdd.renameProgram sig2F (envDecodeLast env460) ++ ECDSAAdd.renameProgram sig2F (envClear env460) := List.map_append
    rw [hren, ECDSAAdd.wires_append, Finset.mem_union] at hw
    have hex := layout_extra_facts
    have hR4_in := ((pmRK_props 3 (by decide)).2.2.1 k hk).2
    rcases hw with hw | hw
    · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem sig2F _ _ hw
      rw [envDecodeLast_env460] at hu
      obtain ⟨v, hv, rfl⟩ := renameProgram_wires_mem (OB5.sig 438) _ u hu
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ((Codec3.supportAt (codec3Base base)).2 hv)
      change phi449 (codec3Base base r) = base k at huw
      rw [show phi449 (codec3Base base r) = codec3Map r from rfl, codec3Map_eq_base] at huw
      rw [← MappedCompressed.base_injective huw, (hex.2.2.1 r).1] at hR4_in; cases hR4_in
    · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem sig2F _ _ hw
      rw [envClear, env460_S.1, skywalkTerminalClear_wires] at hu
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · have h1 : sig2F (base 438) = base (phi449K 438) := by rw [sig2F_base]; exact congrArg base (by decide)
        rw [h1] at huw; rw [← MappedCompressed.base_injective huw, hex.2.2.2.2.2.2.2.2.1] at hR4_in; cases hR4_in
      · have h1 : sig2F (base 439) = base (phi449K 439) := by rw [sig2F_base]; exact congrArg base (by decide)
        rw [h1] at huw; rw [← MappedCompressed.base_injective huw, hex.2.2.2.2.2.2.2.2.2.1] at hR4_in; cases hR4_in
      · have h1 : sig2F (base 770) = base (phi449K 770) := by rw [sig2F_base]; exact congrArg base (by decide)
        rw [h1] at huw; rw [← MappedCompressed.base_injective huw, hex.2.2.2.2.2.2.2.2.2.2.1] at hR4_in; cases hR4_in
  have h6 := coupled_of_disjoint_prog (pmR4K.map base) (ECDSAAdd.renameProgram sig2F (envDecodeLast env460 ++ envClear env460))
    pmReversePre177_static.2.2.2.1 hterm_disj s5 (sI_at L8 438) m6 hcoup5
  rw [hs6, hTermR m6] at h6
  have h6_ph : s6.phase = s5.phase := by
    have h1 := h6.1
    have hL7p := (L_ideal_props _ hodd.2.1 hodd.2.2 (goodStack_toWidths hgood_env) L6 hst6 hL6_0 hL6_1028 439 (by omega) (le_refl 439)).1
    rw [hL7] at hL7p
    have h2' : (sI_at L7 438).phase = (sI_at L8 438).phase := by
      rw [sI_at_phase, sI_at_phase, hL8_ph, hL7p, hL6_ph]
    rw [h2', Bool.xor_self, Bool.xor_false] at h1; exact h1
  -- Stage 7: Reverse interleaved `438` down to `177`
  have hph439 : pmPhase (177 + 262) = 3 := by decide
  have hg439 : min 71 ((176 + 262) / 5) = 71 := by decide
  have h7 := mulInterleaved_loop ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj (oddLiftNat X) hodd.1 hodd.2.1 hodd.2.2
    (goodStack_toWidths hgood_env) κ hgood_pm L6 hst6 hL6_0 hL6_1028 262 (le_refl 262) s6 m7
    (by rw [hph439, show 177 + 262 = 439 from rfl, show 176 + 262 = 438 from rfl, hL7]; exact h6.2.1)
    (by rw [hph439, hg439]; exact ⟨(ECDSAAdd.Arithmetic.regValue_congr (pmR4K.map base) _ _ h6.2.2.1).trans h5.2.2.1,
      (ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq => h6.2.2.2 q (hy_disj q hq))).trans h5.2.2.2⟩)
  rw [hs7] at h7
  -- Stage 8: Early groups `34` down to `0`
  have hlf := layout_cert_facts
  have hs7_d0 : s7.basis pmDec0 = false := by
    have hnr := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).1 5
    rw [h7.2.1.2 pmDec0 (clean345_sub_pool1065 pmDec0 pmWork_mem_clean345.2.2.2.2) hnr.1, pmDec0, clean345_getD_eq_base 342 (by decide)]
    exact sI_at_clean_of_not_live (oddLiftNat X) 177 _ hodd.1 hodd.2.1 hodd.2.2 (by decide) (by decide) (by decide)
      ((mem_pool1065K_iff _).mpr (clean345K_sub_pool1065K _ (by
        have hlt : 342 < clean345K.length := by rw [clean345K_len]; decide
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt)))
      L6 hst6 hL6_0 hL6_1028 hlf.2.2.2.2.2.2.2.1
  have hs7_d1 : s7.basis pmDec1 = false := by
    have hnr := (wr2a_g0_disj yReg hy_nd hy_disj 0 (by decide)).1 9
    rw [h7.2.1.2 pmDec1 (codec3Map_props.1 5) hnr.1, pmDec1, codec3Base, codec3Id_eq_K, phi449_base]
    exact sI_at_clean_of_not_live (oddLiftNat X) 177 _ hodd.1 hodd.2.1 hodd.2.2 (by decide) (by decide) (by decide)
      ((mem_pool1065K_iff _).mpr (by decide))
      L6 hst6 hL6_0 hL6_1028 hlf.2.2.2.2.2.2.2.2.1
  have hs7_w177 : ∀ w ∈ work177K.map base, s7.basis w = false := fun w hw => by
    obtain ⟨kw, hkw, rfl⟩ := List.mem_map.mp hw
    have hp := work177K_props.2.2 kw hkw
    have hnr : base kw ∉ pmR1K.map base := fun hm => by
      obtain ⟨kr, hkr, he⟩ := List.mem_map.mp hm
      have hkk : kr = kw := MappedCompressed.base_injective he; rw [hkk] at hkr
      have h1 := ((pmRK_props 0 (by decide)).2.2.1 kw hkr).2; rw [hp.2.1] at h1; cases h1
    rw [h7.2.1.2 _ (List.mem_map.mpr ⟨kw, hp.1, rfl⟩) hnr]
    exact sI_at_clean_of_not_live (oddLiftNat X) 177 kw hodd.1 hodd.2.1 hodd.2.2 (by decide) (by decide) (by decide) hp.1 L6 hst6 hL6_0 hL6_1028 hp.2.2.1
  have h8 := mulEarly_loop ck fk fw hck hfk hfw_lo hfw_hi yReg hy hy_nd hy_disj (oddLiftNat X) hodd.1 hodd.2.2 κ hgood_pm
    rawCl s7 m8 hraw_g hraw_leg
    (fun g hg r h5' h9' => (h7.2.1.2 _ ((groupMap_props g (by omega)).1 r) ((wr2a_g0_disj yReg hy_nd hy_disj g hg).1 r).1).trans (h6_gm g hg r h5' h9'))
    hs7_d0 hs7_d1 hs7_w177 35 (le_refl 35) ⟨h7.2.2.2.1, h7.2.2.2.2⟩
  have hst1_pay := skywalkPayload_step1_start (oddLiftNat X) hodd.1 hodd.2.2 κ
  rw [hs8] at h8
  have h8_r1 : ECDSAAdd.regValue (pmR1K.map base) s8.basis = 0 := by
    rw [h8.2.2.1, hst1_pay, ZMod.val_zero]
  have h8_y : ECDSAAdd.regValue yReg s8.basis = ((oddLiftNat X : ECDSAAdd.Fp) * κ).val := by
    rw [h8.2.2.2, hst1_pay]
  -- `R1 = 0`, so `s8` agrees with `sI_at L6 176` on ALL of `pool1065`!
  have hs8_pool : ∀ w ∈ pool1065, s8.basis w = (sI_at L6 176).basis w := by
    intro w hwp
    by_cases hwr : w ∈ pmR1K.map base
    · rw [(ECDSAAdd.Arithmetic.regValue_zero _ _).mp h8_r1 w hwr, h7.2.1.1 w hwr]
    · rw [h8.2.1 w hwr (fun hwy => hy_disj w hwy hwp)]; exact h7.2.1.2 w hwp hwr
  -- Stage 9: `pmReversePre177`
  have h9 := hRevPre s8 m9 hs8_pool
  rw [hs9] at h9
  -- Stage 10: `pmOddLiftPost`
  have hs8_out (q : Wire) (hqp : q ∉ pool1065) (hqy : q ∉ yReg) : s8.basis q = s1.basis q := by
    have hqr4 : q ∉ pmR4K.map base := fun h => hqp (pmRK_pool_mem 3 (by decide) q h)
    have hqr1 : q ∉ pmR1K.map base := fun h => hqp (pmRK_pool_mem 0 (by decide) q h)
    exact (h8.2.1 q hqr1 hqy).trans ((h7.2.2.1 q hqp hqy).trans ((h6.2.2.2 q hqp).trans
      ((h5.2.1 q hqr4 hqy).trans ((h4.2.1 q hqr4 hqy).trans ((h3.2.1 q hqr4).trans (h2.2.1 q hqp))))))
  have hs9_x : ECDSAAdd.regValue pmXReg s9.basis = oddLiftNat X :=
    (ECDSAAdd.Arithmetic.regValue_congr pmXReg _ _ (fun q hq => h9.2.1 q (hpool.2.2.1 q hq))).trans h1.2.2.1
  have hs9_ie : s9.basis isEven = decide (X % 2 = 0) :=
    (h9.2.2 isEven hie_pool).trans ((hs8_out isEven hie_pool hie_y).trans h1.2.1)
  have hs9_cin : s9.basis pmCin = false := (h9.2.1 pmCin hpool.2.1).trans (hs1_cl pmCin hpool.2.1 hcin_nx)
  have hs9_car : ∀ w ∈ pmCarry255, s9.basis w = false := fun w hw =>
    (h9.2.1 w (hpool.1 w hw)).trans (hs1_cl w (hpool.1 w hw) (hcar_nx w hw))
  have h10 := pmOddLiftPost_correct negFW hneg_lo hneg_hi pmXReg pmCarry255 isEven pmCin pmXReg_len pmCarry255_len hnd_ol2 s9 m10 X hX0 hX hXwin
    hs9_x hs9_ie hs9_cin hs9_car
  rw [hs10] at h10
  have h10_x_eq : ∀ q ∈ pmXReg, s10.basis q = s.basis q := by
    have hv : ECDSAAdd.regValue pmXReg s10.basis = ECDSAAdd.regValue pmXReg s.basis := h10.2.2.1.trans hrx.symm
    have hnd_x : pmXReg.Nodup := by
      have hcnt := List.nodup_iff_count.mp hpool.2.2.2
      apply List.nodup_iff_count.mpr; intro w; have := hcnt w; simp only [List.count_cons, List.count_append] at this ⊢; omega
    exact fun q hq => regValue_inj_local pmXReg hnd_x s10.basis s.basis hv q hq
  have hprod : (oddLiftNat X : ECDSAAdd.Fp) * κ = (Y : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp) := by
    unfold oddLiftNat; dsimp only [κ]
    by_cases he : X % 2 = 0
    · simp only [he, ↓reduceIte, Nat.cast_sub (le_of_lt hX), ZMod.natCast_self]; ring
    · simp only [he, ↓reduceIte]; ring
  refine ⟨h10.1.trans (h9.1.trans (h8.1.trans (h7.1.trans (h6_ph.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))))))),
    fun q hqy => ?_, ?_⟩
  · by_cases hqx : q ∈ pmXReg
    · exact h10_x_eq q hqx
    · by_cases hqi : q = isEven
      · subst hqi; rw [h10.2.1, hie0]
      · rw [h10.2.2.2 q hqx hqi]
        by_cases hqp : q ∈ pool1065
        · rw [h9.2.1 q hqp, hs1_cl q hqp hqx, hcl q hqp hqx]
        · exact (h9.2.2 q hqp).trans ((hs8_out q hqp hqy).trans (h1.2.2.2.2 q hqx hqy hqi))
  · rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun q hq =>
      (h10.2.2.2 q (fun hx' => hy_disj q hq (hpool.2.2.1 q hx')) (fun e => hie_y (e ▸ hq))).trans
        (h9.2.2 q (hy_disj q hq))), h8_y, hprod]

end WR2ATwoStage

end
end ShorECDLP.Entrant.PMFusedWalk
