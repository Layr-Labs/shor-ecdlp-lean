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
WR 2A Part 5: Layout Bridge (`isLiveLog_sound`), `TwoStageCoupled` Preservation Lemmas
(`moveReg_coupled`, `envTickFPhys_coupled`, `envTickRPhys_coupled`), and
Unified `pmDivTickW_correct` / `pmMulTickW_correct`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Clean-state bridge: whenever `L` satisfies `CompressedEnvStage5 env460.toWidths base x t L.basis`
    (with `1 ≤ t ≤ 439`, `x` odd `< p`) and `l < 1798` has `isLiveLog t l = false`,
    `(toggle1028 L).basis (base l) = false`! -/
theorem isLiveLog_sound (x t l : Nat) (hx_odd : x % 2 = 1) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (ht1 : 1 ≤ t) (ht : t ≤ 439) (hl : l < 1798)
    (L : State) (hst : CompressedEnvStage5 env460.toWidths base x t L.basis)
    (h0_f : L.basis (base 0) = false) (h1028_t : L.basis (base 1028) = true)
    (hnl : isLiveLog t l = false) :
    (toggle1028 L).basis (base l) = false := by
  have hcl := envStage5_clean env460.toWidths x t ht1 (by rw [env460_toWidths_S]; exact ht) L.basis hst
  have hstW : env460.toWidths.stageW t = env460StageWK t := by
    unfold EnvWidths.stageW env460StageWK env460 EnvWidths.postW; rfl
  simp only [isLiveLog, isLiveLogW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, not_lt, not_le, beq_iff_eq] at hnl
  by_cases hl0 : l = 0
  · subst hl0; simp [toggle1028, writeBit, base_ne 0 1028 (by omega), h0_f]
  · by_cases hl1028 : l = 1028
    · subst hl1028; simp [toggle1028, writeBit, h1028_t]
    · have htog : (toggle1028 L).basis (base l) = L.basis (base l) := by
        simp [toggle1028, writeBit, base_ne l 1028 hl1028]
      rw [htog]
      by_cases hlt770 : l < 770
      · have hge : t + env460.toWidths.stageW t ≤ l := by
          rw [hstW]; rcases hnl.1.1 with h1 | h2 <;> omega
        exact hcl.1 l hge hlt770
      · by_cases hlt1028 : l < 1028
        · have hge : 770 + env460.toWidths.stageW t ≤ l := by
            rw [hstW]; rcases hnl.1.2 with h1 | h2 <;> omega
          exact hcl.2.1 l hge hlt1028
        · by_cases hlt1540 : l < 1540
          · by_cases hge_hist : 1028 + t ≤ l
            · exact hcl.2.2.1 l hge_hist hlt1540
            · -- `1029 ≤ l < 1028 + t`: must be a cleared `(r = 2 ∨ r = 4)` wire with `5*g + 6 < t`!
              have h1029 : 1029 ≤ l := by omega
              rcases hnl.2 with (h1 | h2) | h3
              · omega
              · omega
              · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h3
                set g := (l - 1029) / 5
                have hdiv := Nat.div_add_mod (l - 1029) 5
                have hclg := hcl.2.2.2.2 g h3.1
                rcases h3.2 with hr2 | hr4
                · have hl_eq : l = 1029 + 5 * g + 2 := by omega
                  rw [hl_eq]; exact hclg.1
                · have hl_eq : l = 1029 + 5 * g + 4 := by omega
                  rw [hl_eq]; exact hclg.2
          · exact hcl.2.2.2.1 l (by omega) hl

/-- `moveReg R1 R2` preserves `TwoStageCoupled` (moving `R1 → R2` at zero Toffoli cost!). -/
theorem moveReg_coupled (R1 R2 : List Wire)
    (hlen : R1.length = R2.length) (hnd1 : R1.Nodup) (hnd2 : R2.Nodup)
    (hidx : ∀ a ∈ R1, ∀ b ∈ R2, a = b → R1.idxOf a = R2.idxOf b)
    (hsub1 : ∀ w ∈ R1, w ∈ pool1065) (hsub2 : ∀ w ∈ R2, w ∈ pool1065)
    (sP sI : State) (m : List Bool)
    (hcoup : TwoStageCoupled R1 sP sI)
    (hclean2 : ∀ w ∈ R2, sI.basis w = false) :
    let res := run (WR2ATwoChunk.moveReg R1 R2) m sP
    res.phase = sP.phase ∧
    ECDSAAdd.regValue R2 res.basis = ECDSAAdd.regValue R1 sP.basis ∧
    TwoStageCoupled R2 res sI ∧
    (∀ q, q ∉ pool1065 → res.basis q = sP.basis q) := by
  have hcl_in : ∀ w ∈ R2, w ∉ R1 → sP.basis w = false := fun w hw2 hnr1 =>
    (hcoup.2 w (hsub2 w hw2) hnr1).trans (hclean2 w hw2)
  have hm := WR2ATwoChunk.moveReg_correct R1 R2 hlen hnd1 hnd2 hidx sP m hcl_in
  refine ⟨hm.1, hm.2.1, ⟨hclean2, fun w hwp hnr2 => ?_⟩, fun q hnp =>
    hm.2.2.2 q (fun h1 => hnp (hsub1 q h1)) (fun h2 => hnp (hsub2 q h2))⟩
  by_cases hwr1 : w ∈ R1
  · rw [hm.2.2.1 w hwr1 hnr2, hcoup.1 w hwr1]
  · rw [hm.2.2.2 w hwr1 hnr2]; exact hcoup.2 w hwp hwr1

/-- Generic non-carry program preservation under `TwoStageCoupled`:
    any program `P` whose wires lie in `pool1065 \ R` updates `sP` and `sI` identically on `pool1065 \ R`,
    leaves `R` and outside `pool1065` untouched, and preserves `TwoStageCoupled R`! -/
theorem coupled_of_disjoint_prog (R : List Wire) (P : Program)
    (hsub : ECDSAAdd.wires P ⊆ pool1065.toFinset)
    (hdisj : ∀ w ∈ R, w ∉ ECDSAAdd.wires P)
    (sP sI : State) (m : List Bool)
    (hcoup : TwoStageCoupled R sP sI) :
    let rP := run P m sP
    let rI := run P m sI
    rP.phase = (sP.phase ^^ (rI.phase ^^ sI.phase)) ∧
    TwoStageCoupled R rP rI ∧
    (∀ w ∈ R, rP.basis w = sP.basis w) ∧
    (∀ q, q ∉ pool1065 → rP.basis q = sP.basis q) := by
  let S : Finset Wire := ECDSAAdd.wires P
  have hag : ∀ q ∈ S, sP.basis q = sI.basis q := fun q hq => by
    have hqp : q ∈ pool1065 := List.mem_toFinset.mp (hsub hq)
    have hqr : q ∉ R := fun hr => hdisj q hr hq
    exact hcoup.2 q hqp hqr
  have hrun := run_agrees_on_pool P S (Finset.Subset.refl S) m sP sI hag
  refine ⟨by rw [hrun.1]; cases sP.phase <;> cases sI.phase <;> cases (run P m sI).phase <;> rfl,
    ⟨fun w hw => ?_, fun w hwp hwr => ?_⟩,
    fun w hw => run_preserves_outside P m sP w (hdisj w hw),
    fun q hnp => run_preserves_outside P m sP q (fun hm => hnp (List.mem_toFinset.mp (hsub hm)))⟩
  · rw [run_preserves_outside P m sI w (hdisj w hw)]; exact hcoup.1 w hw
  · by_cases hws : w ∈ S
    · exact hrun.2.1 w hws
    · rw [run_preserves_outside P m sP w hws, run_preserves_outside P m sI w hws]
      exact hcoup.2 w hwp hwr

/-- Master coupling theorem for `narrowSignedRecordHybrid`:
    replaces `addInPlace` on ideal carries `cI` with `addInPlaceHybrid d` on physical carries `cP`
    (disjoint from `R` and all non-carry wires of `L`, clean in `sP`), keeping `TwoStageCoupled R`! -/
theorem narrowSignedRecordHybrid_coupled (R : List Wire) (d n : Nat)
    (rL : NarrowSignedRecordLayout) (cP : List Wire)
    (hw : rL.Widths n) (hn_rL : rL.wires.Nodup)
    (hd : d + 1 ≤ n) (hcP : cP.length + 1 + d = n)
    (hndP : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ cP)).Nodup)
    (hnoncar_pool : ∀ w ∈ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)), w ∈ pool1065 ∧ w ∉ R)
    (hcP_pool : ∀ w ∈ cP, w ∈ pool1065 ∧ w ∉ R)
    (hcP_disj_drop : ∀ w ∈ cP, w ∉ rL.y.drop n)
    (hcP_disj_noncar : ∀ w ∈ cP, w ∉ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)))
    (sP sI : State) (mP mI : List Bool)
    (hcoup : TwoStageCoupled R sP sI)
    (hclP : ∀ w ∈ cP, sP.basis w = false)
    (hclI : ∀ w ∈ rL.carry.take (n - 1), sI.basis w = false) :
    let rP := run (WR2AHybrid.narrowSignedRecordHybrid d rL cP n) mP sP
    let rI := run (narrowSignedRecord rL n) mI sI
    rP.phase = sP.phase ∧ rI.phase = sI.phase ∧
    TwoStageCoupled R rP rI ∧
    (∀ w ∈ R, rP.basis w = sP.basis w) ∧
    (∀ q, q ∉ pool1065 → rP.basis q = sP.basis q) := by
  -- Prefix `P1 = skywalkSignToggle ++ signComplement q (x.take n)` (0 meas, non-carry wires only)
  -- Middle `M_P = addInPlaceHybrid d (x.take n) (y.take n) cP q`, `M_I = addInPlace (x.take n) (y.take n) (carry.take (n-1)) q`
  -- Suffix `P3 = signComplement q (x.take n) ++ skywalkSignToggle ++ signComplement q (y.drop n)` (0 meas, non-carry wires only)
  let P1 : Program := skywalkSignToggle rL.sx rL.sy rL.q ++ signComplement rL.q (rL.x.take n)
  let P3 : Program := signComplement rL.q (rL.x.take n) ++ skywalkSignToggle rL.sx rL.sy rL.q ++ signComplement rL.q (rL.y.drop n)
  have hP1_m : measurementCount P1 = 0 := by
    simp [P1, measurementCount_append, (skywalkSignToggle_counts _ _ _).2, (signComplement_counts _ _).2]
  have hP3_m : measurementCount P3 = 0 := by
    simp [P3, measurementCount_append, (skywalkSignToggle_counts _ _ _).2, (signComplement_counts _ _).2]
  have hnoncar_set : ∀ P' : Program,
      (ECDSAAdd.wires P' ⊆ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)).toFinset) →
      ECDSAAdd.wires P' ⊆ pool1065.toFinset ∧ (∀ w ∈ R, w ∉ ECDSAAdd.wires P') ∧ (∀ w ∈ cP, w ∉ ECDSAAdd.wires P') := by
    intro P' hP'
    refine ⟨fun w hw => List.mem_toFinset.mpr (hnoncar_pool w (List.mem_toFinset.mp (hP' hw))).1,
      fun w hw hm => (hnoncar_pool w (List.mem_toFinset.mp (hP' hm))).2 hw,
      fun w hw hm => hcP_disj_noncar w hw (List.mem_toFinset.mp (hP' hm))⟩
  have hP1_sub : ECDSAAdd.wires P1 ⊆ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)).toFinset := by
    intro w hw; simp only [P1, ECDSAAdd.wires_append, Finset.mem_union] at hw
    rcases hw with h | h
    · have := skywalkSignToggle_wires rL.sx rL.sy rL.q; rw [this] at h; simp at h ⊢; tauto
    · have := signComplement_wires_subset rL.q (rL.x.take n) h
      have ht : w ∈ rL.x.take n → w ∈ rL.x := List.mem_of_mem_take
      simp at this ⊢; tauto
  have hP3_sub : ECDSAAdd.wires P3 ⊆ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)).toFinset := by
    intro w hw; simp only [P3, ECDSAAdd.wires_append, Finset.mem_union] at hw
    rcases hw with (h | h) | h
    · have := signComplement_wires_subset rL.q (rL.x.take n) h
      have ht : w ∈ rL.x.take n → w ∈ rL.x := List.mem_of_mem_take
      simp at this ⊢; tauto
    · have := skywalkSignToggle_wires rL.sx rL.sy rL.q; rw [this] at h; simp at h ⊢; tauto
    · have := signComplement_wires_subset rL.q (rL.y.drop n) h
      have hd' : w ∈ rL.y.drop n → w ∈ rL.y := List.mem_of_mem_drop
      simp at this ⊢; tauto
  have hP1_ok := hnoncar_set P1 hP1_sub
  have hP3_ok := hnoncar_set P3 hP3_sub
  have hcnt_rL := List.nodup_iff_count.mp hn_rL
  have hsx_q : rL.sx ≠ rL.q := fun e => by
    have hm : rL.sx ∈ rL.x := by simp [NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsy_q : rL.sy ≠ rL.q := fun e => by
    have hm : rL.sy ∈ rL.y := by simp [NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hxn_nd : (rL.x.take n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt_rL u; have h1 := (List.take_sublist n rL.x).count_le u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
  have hq_nxn : rL.q ∉ rL.x.take n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hyd_nd : (rL.y.drop n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt_rL u; have h1 := (List.drop_sublist n rL.y).count_le u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
  have hq_nyd : rL.q ∉ rL.y.drop n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm); have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hP1_ph : ∀ st : State, (run P1 List.nil st).phase = st.phase := fun st => by
    simp only [P1, run_append, (skywalkSignToggle_counts _ _ _).2, List.take_zero, List.drop_zero]
    rw [(signComplement_correct rL.q (rL.x.take n) hxn_nd hq_nxn _ _).1, skywalkSignToggle_correct rL.sx rL.sy rL.q hsx_q hsy_q]
  have hP3_ph : ∀ st : State, (run P3 List.nil st).phase = st.phase := fun st => by
    simp only [P3, run_append, (signComplement_counts _ _).2, (skywalkSignToggle_counts _ _ _).2, List.take_zero, List.drop_zero]
    rw [(signComplement_correct rL.q (rL.y.drop n) hyd_nd hq_nyd _ _).1, skywalkSignToggle_correct rL.sx rL.sy rL.q hsx_q hsy_q,
      (signComplement_correct rL.q (rL.x.take n) hxn_nd hq_nxn _ _).1]
  -- Split both programs into `P1 ++ M ++ P3`!
  have hprogP : WR2AHybrid.narrowSignedRecordHybrid d rL cP n =
      (P1 ++ WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) ++ P3 := by
    simp [WR2AHybrid.narrowSignedRecordHybrid, WR2AHybrid.signedRecordHybrid, WR2AHybrid.signedAddHybrid, P1, P3, List.append_assoc]
  have hprogI : narrowSignedRecord rL n =
      (P1 ++ addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) ++ P3 := by
    simp [narrowSignedRecord, signedRecord, signedAdd, P1, P3, List.append_assoc]
  dsimp only; rw [hprogP, hprogI]
  rw [run_append (P1 ++ WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) P3,
      run_append (P1 ++ addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) P3]
  rw [run_append P1 (WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q),
      run_append P1 (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q),
      hP1_m, List.take_zero, List.drop_zero]
  let mcP := measurementCount (P1 ++ WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q)
  let mcI := measurementCount (P1 ++ addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q)
  set sP1 := run P1 List.nil sP; set sI1 := run P1 List.nil sI
  have h1 := coupled_of_disjoint_prog R P1 hP1_ok.1 hP1_ok.2.1 sP sI List.nil hcoup
  -- Check `cP` still clean in `sP1`, `carry.take (n-1)` still clean in `sI1`, and `sP1`/`sI1` agree on `q :: x.take n ++ y.take n`!
  have hclP1 : ∀ w ∈ cP, sP1.basis w = false := fun w hw =>
    (run_preserves_outside P1 List.nil sP w (hP1_ok.2.2 w hw)).trans (hclP w hw)
  have hcarI_disj : ∀ w ∈ rL.carry.take (n - 1), w ∉ ECDSAAdd.wires P1 := fun w hw hm => by
    have hm' := List.mem_toFinset.mp (hP1_sub hm)
    have hcnt := List.nodup_iff_count.mp hn_rL w
    have hwc : w ∈ rL.carry := List.mem_of_mem_take hw
    have h1 := List.count_pos_iff.mpr hwc
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at hcnt
    simp only [List.mem_cons, List.mem_append] at hm'
    rcases hm' with rfl | rfl | rfl | h | h
    · have := List.count_pos_iff.mpr (show rL.sx ∈ rL.x by simp [NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp]); omega
    · have := List.count_pos_iff.mpr (show rL.sy ∈ rL.y by simp [NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp]); omega
    · simp only [beq_self_eq_true, if_true] at hcnt; omega
    · have := List.count_pos_iff.mpr h; omega
    · have := List.count_pos_iff.mpr h; omega
  have hclI1 : ∀ w ∈ rL.carry.take (n - 1), sI1.basis w = false := fun w hw =>
    (run_preserves_outside P1 List.nil sI w (hcarI_disj w hw)).trans (hclI w hw)
  have hagr1 : ∀ w ∈ rL.q :: (rL.x.take n ++ rL.y.take n), sP1.basis w = sI1.basis w := fun w hw => by
    have hm : w ∈ rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y) := by
      simp only [List.mem_cons, List.mem_append] at hw ⊢
      rcases hw with rfl | h | h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h))))
    exact h1.2.1.2 w (hnoncar_pool w hm).1 (hnoncar_pool w hm).2
  have hndI : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ rL.carry.take (n - 1))).Nodup := by
    have hcnt := List.nodup_iff_count.mp hn_rL
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.take_sublist n rL.x).count_le u
    have h2 := (List.take_sublist n rL.y).count_le u
    have h3 := (List.take_sublist (n - 1) rL.carry).count_le u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
  have hv := rL.views n hw
  have hadd := addInPlaceHybrid_coupled d (rL.x.take n) (rL.y.take n) cP (rL.carry.take (n - 1)) rL.q
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.1, hw.y]; omega)
    (by rw [hv.2.1, hw.y]; omega) (by rw [hv.2.2.1, hv.2.1, hw.carry, hw.y])
    hndP hndI sP1 sI1 (mP.take mcP) (mI.take mcI) hclP1 hclI1 hagr1
  set sP2 := run (WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1
  set sI2 := run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1
  have hI_frame := (addInPlace_correct (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q hndI
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.2.1, hv.2.1, hw.carry, hw.y])
    sI1 (mI.take mcI) hclI1).2.1
  have hcoup2 : TwoStageCoupled R sP2 sI2 := by
    refine ⟨fun w hw => ?_, fun w hwp hwr => ?_⟩
    · have hny : w ∉ rL.y.take n := fun hm => (hnoncar_pool w (by simp [List.mem_of_mem_take hm])).2 hw
      rw [hI_frame w hny]; exact h1.2.1.1 w hw
    · by_cases hwy : w ∈ rL.y.take n
      · exact hadd.2.2.1 w (by simp [hwy])
      · rw [hadd.2.2.2 w hwy, hI_frame w hwy]; exact h1.2.1.2 w hwp hwr
  have h3 := coupled_of_disjoint_prog R P3 hP3_ok.1 hP3_ok.2.1 sP2 sI2 List.nil hcoup2
  have htkP : run P3 (mP.drop mcP) sP2 = run P3 List.nil sP2 := by
    have := run_take P3 (mP.drop mcP) sP2; rw [hP3_m, List.take_zero] at this; exact this.symm
  have htkI : run P3 (mI.drop mcI) sI2 = run P3 List.nil sI2 := by
    have := run_take P3 (mI.drop mcI) sI2; rw [hP3_m, List.take_zero] at this; exact this.symm
  change (run P3 (mP.drop mcP) sP2).phase = sP.phase ∧ (run P3 (mI.drop mcI) sI2).phase = sI.phase ∧
    TwoStageCoupled R (run P3 (mP.drop mcP) sP2) (run P3 (mI.drop mcI) sI2) ∧
    (∀ w ∈ R, (run P3 (mP.drop mcP) sP2).basis w = sP.basis w) ∧
    (∀ q ∉ pool1065, (run P3 (mP.drop mcP) sP2).basis q = sP.basis q)
  rw [htkP, htkI]
  refine ⟨by rw [hP3_ph, hadd.1, hP1_ph], by rw [hP3_ph, hadd.2.1, hP1_ph], h3.2.1,
    fun w hw => (h3.2.2.1 w hw).trans ((hadd.2.2.2 w (fun hm => (hnoncar_pool w (by simp [List.mem_of_mem_take hm])).2 hw)).trans (h1.2.2.1 w hw)),
    fun q hnp => (h3.2.2.2 q hnp).trans ((hadd.2.2.2 q (fun hm => hnp (hnoncar_pool q (by simp [List.mem_of_mem_take hm])).1)).trans (h1.2.2.2 q hnp))⟩

end WR2ATwoStage

/-!
WR 2A Part 5b: `narrowReceiverHybrid_coupled`, `envTickFPhys` / `envTickRPhys` counts, slots,
physicality, wire support, and `envTickFPhys_coupled` / `envTickRPhys_coupled`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Master coupling theorem for `narrowReceiverHybrid`:
    replaces `receiverAdd` on ideal carries `cI` with `receiverAddHybrid d` on physical carries `cP`
    (disjoint from `R` and all non-carry wires of `L`, clean in `sP`), keeping `TwoStageCoupled R`
    whenever the ideal MSB sign condition holds (`receiver_eq`)! -/
theorem narrowReceiverHybrid_coupled (R : List Wire) (d n : Nat)
    (rL : NarrowSignedRecordLayout) (cP : List Wire)
    (hw : rL.Widths n) (hn_rL : rL.wires.Nodup)
    (hd : d + 2 ≤ n) (hcP : cP.length + 1 + d = n)
    (hndP : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ cP)).Nodup)
    (hnoncar_pool : ∀ w ∈ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)), w ∈ pool1065 ∧ w ∉ R)
    (hcP_pool : ∀ w ∈ cP, w ∈ pool1065 ∧ w ∉ R)
    (hcP_disj_noncar : ∀ w ∈ cP, w ∉ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)))
    (sP sI : State) (mP mI : List Bool)
    (hcoup : TwoStageCoupled R sP sI)
    (hclP : ∀ w ∈ cP, sP.basis w = false)
    (hclI : ∀ w ∈ rL.carry.take (n - 1), sI.basis w = false)
    (hmsb : let P1 := signComplement rL.q (rL.y.drop n) ++ skywalkSignToggle rL.sx rL.sy rL.q ++
              notRegister (rL.y.take n) ++ signComplement rL.q (rL.x.take n)
            let sI1 := run P1 List.nil sI
            (run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) List.nil sI1).basis rL.sy =
              sI1.basis rL.sx) :
    let rP := run (WR2AHybrid.narrowReceiverHybrid d rL cP n) mP sP
    let rI := run (narrowReceiver rL n) mI sI
    rP.phase = sP.phase ∧ rI.phase = sI.phase ∧
    TwoStageCoupled R rP rI ∧
    (∀ w ∈ R, rP.basis w = sP.basis w) ∧
    (∀ q, q ∉ pool1065 → rP.basis q = sP.basis q) := by
  let P1 : Program := signComplement rL.q (rL.y.drop n) ++ skywalkSignToggle rL.sx rL.sy rL.q ++
    notRegister (rL.y.take n) ++ signComplement rL.q (rL.x.take n)
  let P3 : Program := signComplement rL.q (rL.x.take n) ++ notRegister (rL.y.take n) ++
    skywalkSignToggle rL.sx rL.sy rL.q
  have hP1_m : measurementCount P1 = 0 := by
    simp [P1, measurementCount_append, (skywalkSignToggle_counts _ _ _).2,
      (signComplement_counts _ _).2, (notRegister_counts _).2]
  have hP3_m : measurementCount P3 = 0 := by
    simp [P3, measurementCount_append, (skywalkSignToggle_counts _ _ _).2,
      (signComplement_counts _ _).2, (notRegister_counts _).2]
  have hnoncar_set : ∀ P' : Program,
      (ECDSAAdd.wires P' ⊆ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)).toFinset) →
      ECDSAAdd.wires P' ⊆ pool1065.toFinset ∧ (∀ w ∈ R, w ∉ ECDSAAdd.wires P') ∧ (∀ w ∈ cP, w ∉ ECDSAAdd.wires P') := by
    intro P' hP'
    refine ⟨fun w hw => List.mem_toFinset.mpr (hnoncar_pool w (List.mem_toFinset.mp (hP' hw))).1,
      fun w hw hm => (hnoncar_pool w (List.mem_toFinset.mp (hP' hm))).2 hw,
      fun w hw hm => hcP_disj_noncar w hw (List.mem_toFinset.mp (hP' hm))⟩
  have hP1_sub : ECDSAAdd.wires P1 ⊆ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)).toFinset := by
    intro w hw; simp only [P1, ECDSAAdd.wires_append, Finset.mem_union] at hw
    rcases hw with ((h | h) | h) | h
    · have := signComplement_wires_subset rL.q (rL.y.drop n) h
      have hd' : w ∈ rL.y.drop n → w ∈ rL.y := List.mem_of_mem_drop
      simp at this ⊢; tauto
    · have := skywalkSignToggle_wires rL.sx rL.sy rL.q; rw [this] at h; simp at h ⊢; tauto
    · rw [notRegister_wires] at h
      have ht : w ∈ rL.y.take n → w ∈ rL.y := List.mem_of_mem_take
      simp at h ⊢; tauto
    · have := signComplement_wires_subset rL.q (rL.x.take n) h
      have ht : w ∈ rL.x.take n → w ∈ rL.x := List.mem_of_mem_take
      simp at this ⊢; tauto
  have hP3_sub : ECDSAAdd.wires P3 ⊆ (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y)).toFinset := by
    intro w hw; simp only [P3, ECDSAAdd.wires_append, Finset.mem_union] at hw
    rcases hw with (h | h) | h
    · have := signComplement_wires_subset rL.q (rL.x.take n) h
      have ht : w ∈ rL.x.take n → w ∈ rL.x := List.mem_of_mem_take
      simp at this ⊢; tauto
    · rw [notRegister_wires] at h
      have ht : w ∈ rL.y.take n → w ∈ rL.y := List.mem_of_mem_take
      simp at h ⊢; tauto
    · have := skywalkSignToggle_wires rL.sx rL.sy rL.q; rw [this] at h; simp at h ⊢; tauto
  have hP1_ok := hnoncar_set P1 hP1_sub
  have hP3_ok := hnoncar_set P3 hP3_sub
  have hcnt_rL := List.nodup_iff_count.mp hn_rL
  have hsx_q : rL.sx ≠ rL.q := fun e => by
    have hm : rL.sx ∈ rL.x := by simp [NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsy_q : rL.sy ≠ rL.q := fun e => by
    have hm : rL.sy ∈ rL.y := by simp [NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hxn_nd : (rL.x.take n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt_rL u; have h1 := (List.take_sublist n rL.x).count_le u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
  have hyn_nd : (rL.y.take n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt_rL u; have h1 := (List.take_sublist n rL.y).count_le u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
  have hq_nxn : rL.q ∉ rL.x.take n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hyd_nd : (rL.y.drop n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt_rL u; have h1 := (List.drop_sublist n rL.y).count_le u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
  have hq_nyd : rL.q ∉ rL.y.drop n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm); have h2 := hcnt_rL rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hP1_ph : ∀ st : State, (run P1 List.nil st).phase = st.phase := fun st => by
    simp only [P1, run_append, (signComplement_counts _ _).2, (skywalkSignToggle_counts _ _ _).2,
      (notRegister_counts _).2, List.take_zero, List.drop_zero]
    rw [(signComplement_correct rL.q (rL.x.take n) hxn_nd hq_nxn _ _).1,
      notRegister_correct (rL.y.take n) hyn_nd,
      skywalkSignToggle_correct rL.sx rL.sy rL.q hsx_q hsy_q,
      (signComplement_correct rL.q (rL.y.drop n) hyd_nd hq_nyd _ _).1]
  have hP3_ph : ∀ st : State, (run P3 List.nil st).phase = st.phase := fun st => by
    simp only [P3, run_append, (signComplement_counts _ _).2, (skywalkSignToggle_counts _ _ _).2,
      (notRegister_counts _).2, List.take_zero, List.drop_zero]
    rw [skywalkSignToggle_correct rL.sx rL.sy rL.q hsx_q hsy_q,
      notRegister_correct (rL.y.take n) hyn_nd,
      (signComplement_correct rL.q (rL.x.take n) hxn_nd hq_nxn _ _).1]
  have hprogP : WR2AHybrid.narrowReceiverHybrid d rL cP n =
      (P1 ++ WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) ++ P3 := by
    simp [WR2AHybrid.narrowReceiverHybrid, WR2AHybrid.receiverUnrecordHybrid, WR2AHybrid.receiverSubHybrid, P1, P3, List.append_assoc]
  have hprogI : narrowReceiver rL n =
      (P1 ++ receiverAdd (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) ++ P3 := by
    simp [narrowReceiver, receiverUnrecord, receiverSub, P1, P3, List.append_assoc]
  dsimp only; rw [hprogP, hprogI]
  rw [run_append (P1 ++ WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) P3,
      run_append (P1 ++ receiverAdd (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) P3]
  rw [run_append P1 (WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q),
      run_append P1 (receiverAdd (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q),
      hP1_m, List.take_zero, List.drop_zero]
  let mcP := measurementCount (P1 ++ WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q)
  let mcI := measurementCount (P1 ++ receiverAdd (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q)
  set sP1 := run P1 List.nil sP; set sI1 := run P1 List.nil sI
  have h1 := coupled_of_disjoint_prog R P1 hP1_ok.1 hP1_ok.2.1 sP sI List.nil hcoup
  have hclP1 : ∀ w ∈ cP, sP1.basis w = false := fun w hw =>
    (run_preserves_outside P1 List.nil sP w (hP1_ok.2.2 w hw)).trans (hclP w hw)
  have hcarI_disj : ∀ w ∈ rL.carry.take (n - 1), w ∉ ECDSAAdd.wires P1 := fun w hw hm => by
    have hm' := List.mem_toFinset.mp (hP1_sub hm)
    have hcnt := hcnt_rL w
    have hwc : w ∈ rL.carry := List.mem_of_mem_take hw
    have h1 := List.count_pos_iff.mpr hwc
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at hcnt
    simp only [List.mem_cons, List.mem_append] at hm'
    rcases hm' with rfl | rfl | rfl | h | h
    · have := List.count_pos_iff.mpr (show rL.sx ∈ rL.x by simp [NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp]); omega
    · have := List.count_pos_iff.mpr (show rL.sy ∈ rL.y by simp [NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp]); omega
    · simp only [beq_self_eq_true, if_true] at hcnt; omega
    · have := List.count_pos_iff.mpr h; omega
    · have := List.count_pos_iff.mpr h; omega
  have hclI1 : ∀ w ∈ rL.carry.take (n - 1), sI1.basis w = false := fun w hw =>
    (run_preserves_outside P1 List.nil sI w (hcarI_disj w hw)).trans (hclI w hw)
  have hagr1 : ∀ w ∈ rL.q :: (rL.x.take n ++ rL.y.take n), sP1.basis w = sI1.basis w := fun w hw => by
    have hm : w ∈ rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y) := by
      simp only [List.mem_cons, List.mem_append] at hw ⊢
      rcases hw with rfl | h | h
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h))))
    exact h1.2.1.2 w (hnoncar_pool w hm).1 (hnoncar_pool w hm).2
  have hv := rL.views n hw
  have hndI : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ rL.carry.take (n - 1))).Nodup := by
    rw [hv.1, hv.2.1, hv.2.2.1]; exact rL.short_nodup hn_rL
  -- Reduce `receiverAddHybrid` to `addInPlaceHybrid` on `sP1` AND `receiverAdd` to `addInPlace` on `sI1`!
  have hadd_mP := addInPlaceHybrid_coupled d (rL.x.take n) (rL.y.take n) cP (rL.carry.take (n - 1)) rL.q
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.1, hw.y]; omega)
    (by rw [hv.2.1, hw.y]; omega) (by rw [hv.2.2.1, hv.2.1, hw.carry, hw.y])
    hndP hndI sP1 sI1 (mP.take mcP) List.nil hclP1 hclI1 hagr1
  have hadd_mI := addInPlaceHybrid_coupled d (rL.x.take n) (rL.y.take n) cP (rL.carry.take (n - 1)) rL.q
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.1, hw.y]; omega)
    (by rw [hv.2.1, hw.y]; omega) (by rw [hv.2.2.1, hv.2.1, hw.carry, hw.y])
    hndP hndI sP1 sI1 (mP.take mcP) (mI.take mcI) hclP1 hclI1 hagr1
  have hsx_mem : rL.sx ∈ rL.q :: (rL.x.take n ++ rL.y.take n) := by rw [hv.1]; simp [NarrowSignedRecordLayout.xp]
  have hsy_mem : rL.sy ∈ rL.q :: (rL.x.take n ++ rL.y.take n) := by rw [hv.2.1]; simp [NarrowSignedRecordLayout.yp]
  have hmsbP : (run (WR2AHybrid.addInPlaceHybrid d (rL.xlo ++ [rL.sx]) (rL.ylo ++ [rL.sy]) cP rL.q) (mP.take mcP) sP1).basis rL.sy = sP1.basis rL.sx := by
    have h1' : (run (WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1).basis rL.sy =
        (run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) List.nil sI1).basis rL.sy :=
      hadd_mP.2.2.1 rL.sy hsy_mem
    have h2' := h1'.trans (hmsb.trans (hagr1 rL.sx hsx_mem).symm)
    rw [hv.1, hv.2.1] at h2'
    exact h2'
  have hmsbI : (run (addInPlace (rL.xlo ++ [rL.sx]) (rL.ylo ++ [rL.sy]) (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1).basis rL.sy = sI1.basis rL.sx := by
    have h1' := (hadd_mI.2.2.1 rL.sy hsy_mem).symm.trans (hadd_mP.2.2.1 rL.sy hsy_mem)
    have h2' := h1'.trans hmsb
    change (run (addInPlace rL.xp rL.yp (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1).basis rL.sy = sI1.basis rL.sx
    rw [← hv.1, ← hv.2.1]
    exact h2'
  have hrecP : run (WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1 =
      run (WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1 := by
    rw [hv.1, hv.2.1]
    exact WR2AHybrid.receiverAddHybrid_eq d rL.xlo rL.ylo cP rL.sx rL.sy rL.q
      (by change (rL.q :: (rL.xp ++ rL.yp ++ cP)).Nodup; rw [← hv.1, ← hv.2.1]; exact hndP)
      (by have := hw.x.trans hw.y.symm; simp [NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp] at this; exact this)
      (by have := hw.y; simp [NarrowSignedRecordLayout.yp] at this; omega)
      (by have := hw.y; simp [NarrowSignedRecordLayout.yp] at this; omega)
      sP1 (mP.take mcP) hclP1 hmsbP
  have hrecI : run (receiverAdd (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1 =
      run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1 := by
    rw [hv.1, hv.2.1]
    exact receiver_eq rL.xlo rL.ylo (rL.carry.take (n - 1)) rL.sx rL.sy rL.q
      (by change (rL.q :: (rL.xp ++ rL.yp ++ rL.carry.take (n - 1))).Nodup; rw [← hv.1, ← hv.2.1]; exact hndI)
      (by have := hw.x.trans hw.y.symm; simp [NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp] at this; exact this)
      (by rw [hv.2.2.1]; have := hw.carry.trans hw.y.symm; simp [NarrowSignedRecordLayout.yp] at this; omega)
      sI1 (mI.take mcI) hclI1 hmsbI
  change (run P3 (mP.drop mcP) (run (WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1)).phase = sP.phase ∧
    (run P3 (mI.drop mcI) (run (receiverAdd (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1)).phase = sI.phase ∧
    TwoStageCoupled R
      (run P3 (mP.drop mcP) (run (WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1))
      (run P3 (mI.drop mcI) (run (receiverAdd (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1)) ∧
    (∀ w ∈ R, (run P3 (mP.drop mcP) (run (WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1)).basis w = sP.basis w) ∧
    (∀ q ∉ pool1065, (run P3 (mP.drop mcP) (run (WR2AHybrid.receiverAddHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1)).basis q = sP.basis q)
  rw [hrecP, hrecI]
  set sP2 := run (WR2AHybrid.addInPlaceHybrid d (rL.x.take n) (rL.y.take n) cP rL.q) (mP.take mcP) sP1
  set sI2 := run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) (mI.take mcI) sI1
  have hI_frame := (addInPlace_correct (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q hndI
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.2.1, hv.2.1, hw.carry, hw.y])
    sI1 (mI.take mcI) hclI1).2.1
  have hcoup2 : TwoStageCoupled R sP2 sI2 := by
    refine ⟨fun w hw => ?_, fun w hwp hwr => ?_⟩
    · have hny : w ∉ rL.y.take n := fun hm => (hnoncar_pool w (by simp [List.mem_of_mem_take hm])).2 hw
      rw [hI_frame w hny]; exact h1.2.1.1 w hw
    · by_cases hwy : w ∈ rL.y.take n
      · exact hadd_mI.2.2.1 w (by simp [hwy])
      · rw [hadd_mI.2.2.2 w hwy, hI_frame w hwy]; exact h1.2.1.2 w hwp hwr
  have h3 := coupled_of_disjoint_prog R P3 hP3_ok.1 hP3_ok.2.1 sP2 sI2 List.nil hcoup2
  have htkP : run P3 (mP.drop mcP) sP2 = run P3 List.nil sP2 := by
    have := run_take P3 (mP.drop mcP) sP2; rw [hP3_m, List.take_zero] at this; exact this.symm
  have htkI : run P3 (mI.drop mcI) sI2 = run P3 List.nil sI2 := by
    have := run_take P3 (mI.drop mcI) sI2; rw [hP3_m, List.take_zero] at this; exact this.symm
  rw [htkP, htkI]
  refine ⟨by rw [hP3_ph, hadd_mI.1, hP1_ph], by rw [hP3_ph, hadd_mI.2.1, hP1_ph], h3.2.1,
    fun w hw => (h3.2.2.1 w hw).trans ((hadd_mI.2.2.2 w (fun hm => (hnoncar_pool w (by simp [List.mem_of_mem_take hm])).2 hw)).trans (h1.2.2.1 w hw)),
    fun q hnp => (h3.2.2.2 q hnp).trans ((hadd_mI.2.2.2 q (fun hm => hnp (hnoncar_pool q (by simp [List.mem_of_mem_take hm])).1)).trans (h1.2.2.2 q hnp))⟩

end WR2ATwoStage

/-!
WR 2A Part 8: `envTickFPhys` & `envTickRPhys` Counts, Slots, Physicality, Wires, and Coupled Theorems!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem renameRecordLayout_widths (f : Wire → Wire) (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n) :
    (renameRecordLayout f L).Widths n where
  x := by simpa [renameRecordLayout, NarrowSignedRecordLayout.xp] using hw.x
  y := by simpa [renameRecordLayout, NarrowSignedRecordLayout.yp] using hw.y
  carry := by simpa [renameRecordLayout] using hw.carry

theorem narrowSignedRecordHybrid_counts (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire)
    (hw : L.Widths n) (hd : d + 1 ≤ n) (hc : c.length + 1 + d = n) :
    toffoliCount (WR2AHybrid.narrowSignedRecordHybrid d L c n) = (n - 1) + d ∧
    measurementCount (WR2AHybrid.narrowSignedRecordHybrid d L c n) = (n - 1) - d := by
  have hv := L.views n hw
  have ha := WR2AHybrid.addInPlaceHybrid_counts d (L.x.take n) (L.y.take n) c L.q
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.1, hw.y]; exact hd) (by rw [hv.2.1, hw.y]; exact hc)
  have hs := skywalkSignToggle_counts L.sx L.sy L.q
  have hc1 := signComplement_counts L.q (L.x.take n)
  have hc2 := signComplement_counts L.q (L.y.drop n)
  simp only [WR2AHybrid.narrowSignedRecordHybrid, WR2AHybrid.signedRecordHybrid, WR2AHybrid.signedAddHybrid,
    toffoliCount_append, measurementCount_append, ha.1, ha.2, hs.1, hs.2, hc1.1, hc1.2, hc2.1, hc2.2]
  rw [hv.2.1, hw.y]; omega

theorem narrowReceiverHybrid_counts (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire)
    (hw : L.Widths n) (hd : d + 2 ≤ n) (hc : c.length + 1 + d = n) :
    toffoliCount (WR2AHybrid.narrowReceiverHybrid d L c n) = (n - 2) + d ∧
    measurementCount (WR2AHybrid.narrowReceiverHybrid d L c n) = (n - 1) - d := by
  have hv := L.views n hw
  have ha := WR2AHybrid.receiverAddHybrid_counts d (L.x.take n) (L.y.take n) c L.q
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.1, hw.y]; exact hd) (by rw [hv.2.1, hw.y]; exact hc)
  have hs := skywalkSignToggle_counts L.sx L.sy L.q
  have hc1 := signComplement_counts L.q (L.x.take n)
  have hc2 := signComplement_counts L.q (L.y.drop n)
  have hn := notRegister_counts (L.y.take n)
  simp only [WR2AHybrid.narrowReceiverHybrid, WR2AHybrid.receiverUnrecordHybrid, WR2AHybrid.receiverSubHybrid,
    toffoliCount_append, measurementCount_append, ha.1, ha.2, hs.1, hs.2, hc1.1, hc1.2, hc2.1, hc2.2,
    hn.1, hn.2]
  rw [hv.2.1, hw.y]; omega

theorem envTickPhys_counts (E : EnvWidths) (f : Wire → Wire) (i d : Nat) (c : List Wire)
    (hi : i < E.S) (hn : (skywalkPoolWires base).Nodup)
    (hd : d + 2 ≤ E.postW i) (hc : c.length + 1 + d = E.postW i) :
    toffoliCount (envTickFPhys E base f i d c) = envTickFTofW E i + d ∧
    measurementCount (envTickFPhys E base f i d c) = envTickFMeasW E i - d ∧
    toffoliCount (envTickRPhys E base f i d c) = envTickRTofW E i + d ∧
    measurementCount (envTickRPhys E base f i d c) = envTickRMeasW E i - d := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E base i hi hn
  have hviews := envTickLayout_views E base i hi
  have hlenAh : (envTickLayout E base i).ah.length = E.preW i - 1 := by rw [hviews.1, wireBlock_length]
  have hlenAmid : (envTickLayout E base i).aMid.length = E.preW i - 2 := by simp [envTickLayout, wireBlock_length]
  have hca := compactSkywalkSignRelease_counts (envTickARelease E base i)
  have hcb := compactSkywalkSignRelease_counts (envTickBRelease E base i)
  have hclT : toffoliCount (envTickCleanup E base i) = 0 := by simp [envTickCleanup, toffoliCount_append, hca.1, hcb.1]
  have hclM : measurementCount (envTickCleanup E base i) = 0 := by simp [envTickCleanup, measurementCount_append, hca.2.1, hcb.2.1]
  have hexT : toffoliCount (envTickExpand E base i) = 0 := by simp [envTickExpand, toffoliCount_append, hca.2.2.1, hcb.2.2.1]
  have hexM : measurementCount (envTickExpand E base i) = 0 := by simp [envTickExpand, measurementCount_append, hca.2.2.2, hcb.2.2.2]
  have hsh := skywalkSignedHalf_counts (envTickLayout E base i).aSign (envTickLayout E base i).ext
  have hsw := swapRegisters_resources (envTickLayout E base i).a0 (envTickLayout E base i).ah (envTickLayout E base i).bh
    ((envTickLayout E base i).high_lengths hv) (envTick_swap_nodup (envTickLayout E base i) hv)
  have hroute : toffoliCount (skywalkRoute (envTickLayout E base i).a0 (envTickLayout E base i).b0 (envTickLayout E base i).ah (envTickLayout E base i).bh) = E.preW i - 1 ∧
      measurementCount (skywalkRoute (envTickLayout E base i).a0 (envTickLayout E base i).b0 (envTickLayout E base i).ah (envTickLayout E base i).bh) = 0 := by
    simp only [skywalkRoute, toffoliCount_append, measurementCount_append, hsw.1, hsw.2.1, hlenAh]
    exact ⟨by simp [toffoliCount], by simp [measurementCount]⟩
  have hlenH : (envTickLayout E base i).half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hrep := W.repairedRoute_counts (envTickLayout E base i) hv
  have hrw := renameRecordLayout_widths f _ (E.postW i) (narrowSkywalkRecord_widths (envTickLayout E base i) hv (E.postW i) (by omega) (by omega))
  have hsf := narrowSignedRecordHybrid_counts d (E.postW i) _ c hrw (by omega) hc
  have hsr := narrowReceiverHybrid_counts d (E.postW i) _ c hrw hd hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hdrop : E.postW i < E.preW i
    · simp only [envTickFPhys, envTickFTofW, if_pos hdrop, toffoliCount_append, (renameProgram_counts _ _).1,
        hrep.1, hsh.1, hsf.1, hclT, hlenAmid, toffoliCount, List.foldr]; omega
    · simp only [envTickFPhys, envTickFTofW, if_neg hdrop, toffoliCount_append, (renameProgram_counts _ _).1,
        hroute.1, hsh.1, hsf.1, hclT, toffoliCount, List.foldr]; omega
  · by_cases hdrop : E.postW i < E.preW i
    · simp only [envTickFPhys, envTickFMeasW, if_pos hdrop, measurementCount_append, (renameProgram_counts _ _).2,
        hrep.2, hsh.2, hsf.2, hclM, measurementCount, List.foldr]; omega
    · simp only [envTickFPhys, envTickFMeasW, if_neg hdrop, measurementCount_append, (renameProgram_counts _ _).2,
        hroute.2, hsh.2, hsf.2, hclM, measurementCount, List.foldr]; omega
  · by_cases hdrop : E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1)
    · simp only [W.repairedRoute, toffoliCount_append, toffoliCount, List.foldr, Nat.add_zero] at hrep
      simp only [envTickRPhys, envTickRTofW, if_pos hdrop, toffoliCount_append, (renameProgram_counts _ _).1,
        hexT, hsr.1, hsh.1, hrep.1, hlenAmid, toffoliCount, List.foldr]; omega
    · simp only [envTickRPhys, envTickRTofW, if_neg hdrop, toffoliCount_append, (renameProgram_counts _ _).1,
        hexT, hsr.1, hsh.1, hsw.1, hlenAh, toffoliCount, List.foldr]; omega
  · by_cases hdrop : E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1)
    · simp only [W.repairedRoute, measurementCount_append, measurementCount, List.foldr, Nat.add_zero] at hrep
      simp only [envTickRPhys, envTickRMeasW, if_pos hdrop, measurementCount_append, (renameProgram_counts _ _).2,
        hexM, hsr.2, hsh.2, hrep.2, measurementCount, List.foldr]; omega
    · simp only [envTickRPhys, envTickRMeasW, if_neg hdrop, measurementCount_append, (renameProgram_counts _ _).2,
        hexM, hsr.2, hsh.2, hsw.2.1, measurementCount, List.foldr]; omega

end WR2ATwoStage

/-!
WR 2A Part 8b: `envTickFPhys` & `envTickRPhys` Slots, Physicality, Wires, and Coupled Theorems!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem narrowSignedRecordHybrid_slots (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire)
    (hw : L.Widths n) :
    ECDSAAdd.Challenge.gateSlots (WR2AHybrid.narrowSignedRecordHybrid d L c n) ≤ 15 * n + 2 * L.y.length + 10 := by
  have hv := L.views n hw
  have ha := WR2AHybrid.addInPlaceHybrid_slots d (L.x.take n) (L.y.take n) c L.q
  have hs : ECDSAAdd.Challenge.gateSlots (skywalkSignToggle L.sx L.sy L.q) = 3 := rfl
  have hc1 := ECDSAAdd.Baselines.signComplement_gateSlots L.q (L.x.take n)
  have hc2 := ECDSAAdd.Baselines.signComplement_gateSlots L.q (L.y.drop n)
  simp only [WR2AHybrid.narrowSignedRecordHybrid, WR2AHybrid.signedRecordHybrid, WR2AHybrid.signedAddHybrid,
    ECDSAAdd.Challenge.gateSlots_append, hs, hc1, hc2]
  rw [hv.1, hw.x] at ha ⊢
  simp only [List.length_drop]
  omega

theorem narrowReceiverHybrid_slots (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire)
    (hw : L.Widths n) (hd : d + 1 ≤ n) (hc : c.length + 1 + d = n) :
    ECDSAAdd.Challenge.gateSlots (WR2AHybrid.narrowReceiverHybrid d L c n) ≤ 17 * n + 2 * L.y.length + 10 := by
  have hv := L.views n hw
  have ha := WR2AHybrid.receiverAddHybrid_slots d (L.x.take n) (L.y.take n) c L.q
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.1, hw.y]; exact hd) (by rw [hv.2.1, hw.y]; exact hc)
  have hs : ECDSAAdd.Challenge.gateSlots (skywalkSignToggle L.sx L.sy L.q) = 3 := rfl
  have hc1 := ECDSAAdd.Baselines.signComplement_gateSlots L.q (L.x.take n)
  have hc2 := ECDSAAdd.Baselines.signComplement_gateSlots L.q (L.y.drop n)
  have hn := ECDSAAdd.Baselines.notRegister_gateSlots (L.y.take n)
  have hxn : (L.x.take n).length = n := by rw [hv.1, hw.x]
  have hyn : (L.y.take n).length = n := by rw [hv.2.1, hw.y]
  simp only [WR2AHybrid.narrowReceiverHybrid, WR2AHybrid.receiverUnrecordHybrid, WR2AHybrid.receiverSubHybrid,
    ECDSAAdd.Challenge.gateSlots_append, hs, hc1, hc2, hn, hxn, hyn, List.length_drop]
  omega

theorem narrowSignedRecordHybrid_physical (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire)
    (hn_L : (L.q :: (L.x ++ L.y)).Nodup)
    (hnd_add : (L.q :: ((L.x.take n) ++ (L.y.take n) ++ c)).Nodup) :
    GatePhysical (WR2AHybrid.narrowSignedRecordHybrid d L c n) := by
  have hcnt := List.nodup_iff_count.mp hn_L
  have hsx_q : L.sx ≠ L.q := fun e => by
    have hm : L.sx ∈ L.x := by simp [NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsy_q : L.sy ≠ L.q := fun e => by
    have hm : L.sy ∈ L.y := by simp [NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hq_x : L.q ∉ L.x.take n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hq_yd : L.q ∉ L.y.drop n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm); have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hst : GatePhysical (skywalkSignToggle L.sx L.sy L.q) := fun i hi => by
    simp only [skywalkSignToggle, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · trivial
    · exact hsx_q
    · exact hsy_q
  simp only [WR2AHybrid.narrowSignedRecordHybrid, WR2AHybrid.signedRecordHybrid, WR2AHybrid.signedAddHybrid,
    gatePhysical_append]
  exact ⟨⟨⟨hst, ⟨⟨signComplement_physical L.q _ hq_x, WR2AHybrid.addInPlaceHybrid_physical d _ _ _ _ hnd_add⟩,
    signComplement_physical L.q _ hq_x⟩⟩, hst⟩, signComplement_physical L.q _ hq_yd⟩

theorem narrowReceiverHybrid_physical (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire)
    (hn_L : (L.q :: (L.x ++ L.y)).Nodup)
    (hnd_add : (L.q :: ((L.x.take n) ++ (L.y.take n) ++ c)).Nodup) :
    GatePhysical (WR2AHybrid.narrowReceiverHybrid d L c n) := by
  have hcnt := List.nodup_iff_count.mp hn_L
  have hsx_q : L.sx ≠ L.q := fun e => by
    have hm : L.sx ∈ L.x := by simp [NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsy_q : L.sy ≠ L.q := fun e => by
    have hm : L.sy ∈ L.y := by simp [NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hq_x : L.q ∉ L.x.take n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_take hm); have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hq_yd : L.q ∉ L.y.drop n := fun hm => by
    have h1 := List.count_pos_iff.mpr (List.mem_of_mem_drop hm); have h2 := hcnt L.q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hst : GatePhysical (skywalkSignToggle L.sx L.sy L.q) := fun i hi => by
    simp only [skywalkSignToggle, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · trivial
    · exact hsx_q
    · exact hsy_q
  have hnot : GatePhysical (notRegister (L.y.take n)) := fun i hi => by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hi; trivial
  simp only [WR2AHybrid.narrowReceiverHybrid, WR2AHybrid.receiverUnrecordHybrid, WR2AHybrid.receiverSubHybrid,
    gatePhysical_append]
  exact ⟨signComplement_physical L.q _ hq_yd,
    ⟨⟨hst, ⟨⟨⟨⟨hnot, signComplement_physical L.q _ hq_x⟩, WR2AHybrid.receiverAddHybrid_physical d _ _ _ _ hnd_add⟩,
      signComplement_physical L.q _ hq_x⟩, hnot⟩⟩, hst⟩⟩

theorem narrowSignedRecordHybrid_wires (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire) :
    ECDSAAdd.wires (WR2AHybrid.narrowSignedRecordHybrid d L c n) ⊆
      (L.sx :: L.sy :: L.q :: (L.x ++ L.y ++ c)).toFinset := by
  intro w hw
  simp only [WR2AHybrid.narrowSignedRecordHybrid, WR2AHybrid.signedRecordHybrid, WR2AHybrid.signedAddHybrid,
    ECDSAAdd.wires_append, Finset.mem_union] at hw
  have hst := skywalkSignToggle_wires L.sx L.sy L.q
  rcases hw with (((h | ((h | h) | h)) | h) | h)
  · rw [hst] at h; simp at h ⊢; tauto
  · have := signComplement_wires_subset L.q (L.x.take n) h; have ht : w ∈ L.x.take n → w ∈ L.x := List.mem_of_mem_take; simp at this ⊢; tauto
  · have := WR2AHybrid.addInPlaceHybrid_wires d (L.x.take n) (L.y.take n) c L.q h
    have ht1 : w ∈ L.x.take n → w ∈ L.x := List.mem_of_mem_take
    have ht2 : w ∈ L.y.take n → w ∈ L.y := List.mem_of_mem_take
    simp at this ⊢; tauto
  · have := signComplement_wires_subset L.q (L.x.take n) h; have ht : w ∈ L.x.take n → w ∈ L.x := List.mem_of_mem_take; simp at this ⊢; tauto
  · rw [hst] at h; simp at h ⊢; tauto
  · have := signComplement_wires_subset L.q (L.y.drop n) h; have hd : w ∈ L.y.drop n → w ∈ L.y := List.mem_of_mem_drop; simp at this ⊢; tauto

theorem narrowReceiverHybrid_wires (d n : Nat) (L : NarrowSignedRecordLayout) (c : List Wire)
    (hw : L.Widths n) (hd : d + 1 ≤ n) (hc : c.length + 1 + d = n) :
    ECDSAAdd.wires (WR2AHybrid.narrowReceiverHybrid d L c n) ⊆
      (L.sx :: L.sy :: L.q :: (L.x ++ L.y ++ c)).toFinset := by
  have hv := L.views n hw
  intro w h
  simp only [WR2AHybrid.narrowReceiverHybrid, WR2AHybrid.receiverUnrecordHybrid, WR2AHybrid.receiverSubHybrid,
    ECDSAAdd.wires_append, Finset.mem_union] at h
  have hst := skywalkSignToggle_wires L.sx L.sy L.q
  rcases h with h | ((h | ((((h | h) | h) | h) | h)) | h)
  · have := signComplement_wires_subset L.q (L.y.drop n) h; have hd' : w ∈ L.y.drop n → w ∈ L.y := List.mem_of_mem_drop; simp at this ⊢; tauto
  · rw [hst] at h; simp at h ⊢; tauto
  · rw [notRegister_wires] at h; have ht : w ∈ L.y.take n → w ∈ L.y := List.mem_of_mem_take; simp at h ⊢; tauto
  · have := signComplement_wires_subset L.q (L.x.take n) h; have ht : w ∈ L.x.take n → w ∈ L.x := List.mem_of_mem_take; simp at this ⊢; tauto
  · have := WR2AHybrid.receiverAddHybrid_wires d (L.x.take n) (L.y.take n) c L.q
      (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.1, hw.y]; exact hd) (by rw [hv.2.1, hw.y]; exact hc) h
    have ht1 : w ∈ L.x.take n → w ∈ L.x := List.mem_of_mem_take
    have ht2 : w ∈ L.y.take n → w ∈ L.y := List.mem_of_mem_take
    simp at this ⊢; tauto
  · have := signComplement_wires_subset L.q (L.x.take n) h; have ht : w ∈ L.x.take n → w ∈ L.x := List.mem_of_mem_take; simp at this ⊢; tauto
  · rw [notRegister_wires] at h; have ht : w ∈ L.y.take n → w ∈ L.y := List.mem_of_mem_take; simp at h ⊢; tauto
  · rw [hst] at h; simp at h ⊢; tauto

end WR2ATwoStage

/-!
WR 2A Part 10: `envTickFPhys` / `envTickRPhys` Slots, Physicality, and Wires!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Non-carry wires of a `SkywalkIntegerLayout` (every wire except `L.carry`). -/
def envTickNonCarry (L : SkywalkIntegerLayout) : List Wire :=
  L.previous :: L.history :: L.a0 :: L.b0 :: L.ext :: (L.ah ++ L.bh)

theorem narrowSkywalkRecord_noncarry_sub (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) :
    let rL0 := narrowSkywalkRecordLayout L n
    ∀ u ∈ rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y), u ∈ envTickNonCarry L := by
  have hv0 := narrowSkywalkRecord_views L hv n hn hle
  have hl := L.record_lengths hv
  dsimp only
  intro u hu
  simp only [hv0.1, hv0.2.1, List.mem_cons, List.mem_append] at hu
  have hsx : (narrowSkywalkRecordLayout L n).sx ∈ L.half := by
    simp only [narrowSkywalkRecordLayout]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hsy : (narrowSkywalkRecordLayout L n).sy ∈ L.b := by
    simp only [narrowSkywalkRecordLayout]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  have hhalf_sub : ∀ v ∈ L.half, v ∈ envTickNonCarry L := fun v hv' => by
    simp only [SkywalkIntegerLayout.half, List.mem_append, List.mem_singleton] at hv'
    simp only [envTickNonCarry, List.mem_cons, List.mem_append]
    rcases hv' with h | rfl <;> tauto
  have hb_sub : ∀ v ∈ L.b, v ∈ envTickNonCarry L := fun v hv' => by
    simp only [SkywalkIntegerLayout.b, List.mem_cons] at hv'
    simp only [envTickNonCarry, List.mem_cons, List.mem_append]
    rcases hv' with rfl | h <;> tauto
  rcases hu with rfl | rfl | rfl | h | h
  · exact hhalf_sub _ hsx
  · exact hb_sub _ hsy
  · simp [narrowSkywalkRecordLayout, envTickNonCarry]
  · exact hhalf_sub _ h
  · exact hb_sub _ h

theorem envTickPhys_slots (E : EnvWidths) (f : Wire → Wire) (i d : Nat) (c : List Wire)
    (hi : i < E.S) (hn : (skywalkPoolWires base).Nodup)
    (hd : d + 1 ≤ E.postW i) (hc : c.length + 1 + d = E.postW i) :
    ECDSAAdd.Challenge.gateSlots (envTickFPhys E base f i d c) ≤ 7000 ∧
    ECDSAAdd.Challenge.gateSlots (envTickRPhys E base f i d c) ≤ 7000 := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E base i hi hn
  have hviews := envTickLayout_views E base i hi
  have hlenAh : (envTickLayout E base i).ah.length = E.preW i - 1 := by rw [hviews.1, wireBlock_length]
  have hlenBh : (envTickLayout E base i).bh.length = E.preW i - 1 := by rw [hviews.2.1, wireBlock_length]
  have hlenB : (envTickLayout E base i).b.length = E.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
  have hlenH : (envTickLayout E base i).half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hrep_sw : ECDSAAdd.Challenge.gateSlots (W.repairedSwap (envTickLayout E base i)) ≤ 3 * E.preW i + 40 := by
    have hsr7 : ECDSAAdd.Challenge.gateSlots (W.signRepair (envTickLayout E base i).aSign (envTickLayout E base i).bSign
        (envTickLayout E base i).previous ((envTickLayout E base i).bMid.getD ((envTickLayout E base i).bMid.length - 1) 0)) = 7 := rfl
    have hmidA : (envTickLayout E base i).aMid.length = E.preW i - 2 := by simp [envTickLayout, wireBlock_length]
    have hmidB : (envTickLayout E base i).bMid.length = E.preW i - 2 := by simp [envTickLayout, wireBlock_length]
    simp only [W.repairedSwap, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.swapRegisters_gateSlots, hsr7]
    rw [hmidA, hmidB]; omega
  have hrep_rt : ECDSAAdd.Challenge.gateSlots (W.repairedRoute (envTickLayout E base i)) ≤ 3 * E.preW i + 45 := by
    simp only [W.repairedRoute, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.gateSlots_cons,
      ECDSAAdd.Baselines.gateSlots_nil, ECDSAAdd.Challenge.instructionSlots]; omega
  have hsw : ECDSAAdd.Challenge.gateSlots (swapRegisters (envTickLayout E base i).a0 (envTickLayout E base i).ah (envTickLayout E base i).bh) ≤ 3 * E.preW i := by
    rw [ECDSAAdd.Baselines.swapRegisters_gateSlots, hlenAh, hlenBh]; omega
  have hrt : ECDSAAdd.Challenge.gateSlots (skywalkRoute (envTickLayout E base i).a0 (envTickLayout E base i).b0 (envTickLayout E base i).ah (envTickLayout E base i).bh) ≤ 3 * E.preW i + 2 := by
    simp only [skywalkRoute, ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.gateSlots_cons,
      ECDSAAdd.Baselines.gateSlots_nil, ECDSAAdd.Challenge.instructionSlots]; omega
  have hsh : ECDSAAdd.Challenge.gateSlots (skywalkSignedHalf (envTickLayout E base i).aSign (envTickLayout E base i).ext) ≤ 4 := by
    simp [skywalkSignedHalf, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots]
  have hcl : ECDSAAdd.Challenge.gateSlots (envTickCleanup E base i) ≤ 2 * E.preW i := by
    simp only [envTickCleanup, compactSkywalkSignRelease, ECDSAAdd.Challenge.gateSlots_append,
      ECDSAAdd.Baselines.signComplement_gateSlots, envTickARelease, envTickBRelease,
      compactSkywalkSignWord, List.length_drop, hlenH, hlenB]; omega
  have hex : ECDSAAdd.Challenge.gateSlots (envTickExpand E base i) ≤ 2 * E.preW i := by
    simp only [envTickExpand, compactSkywalkSignExpand, ECDSAAdd.Challenge.gateSlots_append,
      ECDSAAdd.Baselines.signComplement_gateSlots, envTickARelease, envTickBRelease,
      compactSkywalkSignWord, List.length_drop, hlenH, hlenB]; omega
  have hrw := renameRecordLayout_widths f _ (E.postW i)
    (narrowSkywalkRecord_widths (envTickLayout E base i) hv (E.postW i) (by omega) (by omega))
  have hly : (renameRecordLayout f (narrowSkywalkRecordLayout (envTickLayout E base i) (E.postW i))).y.length = E.preW i := by
    simp [renameRecordLayout, NarrowSignedRecordLayout.y, narrowSkywalkRecordLayout,
      NarrowSignedRecordLayout.yp, hlenB]; omega
  have hsf := narrowSignedRecordHybrid_slots d (E.postW i) _ c hrw
  have hsr := narrowReceiverHybrid_slots d (E.postW i) _ c hrw hd hc
  rw [hly] at hsf hsr
  refine ⟨?_, ?_⟩
  · unfold envTickFPhys; split_ifs <;>
      (simp only [ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.rename_gateSlots,
        ECDSAAdd.Baselines.gateSlots_cons, ECDSAAdd.Baselines.gateSlots_nil, ECDSAAdd.Challenge.instructionSlots]; omega)
  · unfold envTickRPhys; split_ifs <;>
      (simp only [ECDSAAdd.Challenge.gateSlots_append, ECDSAAdd.Baselines.rename_gateSlots,
        ECDSAAdd.Baselines.gateSlots_cons, ECDSAAdd.Baselines.gateSlots_nil, ECDSAAdd.Challenge.instructionSlots]; omega)

theorem envTickPhys_physical (E : EnvWidths) (f : Wire → Wire) (hf : Function.Injective f)
    (i d : Nat) (c : List Wire) (hi : i < E.S) (hn : (skywalkPoolWires base).Nodup)
    (hnd_c : c.Nodup)
    (hdisj_c : ∀ w ∈ c, ∀ u ∈ envTickNonCarry (envTickLayout E base i), w ≠ f u) :
    GatePhysical (envTickFPhys E base f i d c) ∧
    GatePhysical (envTickRPhys E base f i d c) := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E base i hi hn
  have hviews := envTickLayout_views E base i hi
  have ht_phys := envTick_physical E base i hi hn
  set L := envTickLayout E base i
  set n := E.postW i
  set rL0 := narrowSkywalkRecordLayout L n
  set rL := renameRecordLayout f rL0
  have hlenH : L.half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hnd_rL0 : rL0.wires.Nodup := narrowSkywalkRecord_nodup L hv n (by omega) (by omega)
  have hsub_rL0 := narrowSkywalkRecord_noncarry_sub L hv n (by omega) (by omega)
  have hnd_nc0 : (rL0.q :: (rL0.x ++ rL0.y)).Nodup := by
    have hcnt := List.nodup_iff_count.mp hnd_rL0
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
  have hmap_nc : rL.q :: (rL.x ++ rL.y) = (rL0.q :: (rL0.x ++ rL0.y)).map f := by
    simp [rL, renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.y,
      NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp, List.map_append]
  have hnd_nc : (rL.q :: (rL.x ++ rL.y)).Nodup := by
    rw [hmap_nc]; exact List.Nodup.map hf hnd_nc0
  have hnd_add : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ c)).Nodup := by
    have hnd_base : (rL.q :: ((rL.x.take n) ++ (rL.y.take n))).Nodup := by
      have hcnt := List.nodup_iff_count.mp hnd_nc
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      have hx1 := (List.take_sublist n rL.x).count_le u
      have hy1 := (List.take_sublist n rL.y).count_le u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj : (rL.q :: ((rL.x.take n) ++ (rL.y.take n))).Disjoint c := by
      intro w hw hwc
      have hmem_nc : w ∈ rL.q :: (rL.x ++ rL.y) := by
        simp only [List.mem_cons, List.mem_append] at hw ⊢
        rcases hw with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.mem_of_mem_take h))
        · exact Or.inr (Or.inr (List.mem_of_mem_take h))
      rw [hmap_nc] at hmem_nc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem_nc
      have hu_in : u ∈ rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y) := by
        dsimp only [rL0] at hu ⊢
        simp only [List.mem_cons, List.mem_append] at hu ⊢
        rcases hu with rfl | h | h
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      exact hdisj_c (f u) hwc u (hsub_rL0 u hu_in) rfl
    have heq : rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ c) =
        (rL.q :: ((rL.x.take n) ++ (rL.y.take n))) ++ c := rfl
    rw [heq]; exact List.nodup_append'.mpr ⟨hnd_base, hnd_c, hdisj⟩
  have hpf_hyb := narrowSignedRecordHybrid_physical d n rL c hnd_nc hnd_add
  have hpr_hyb := narrowReceiverHybrid_physical d n rL c hnd_nc hnd_add
  refine ⟨?_, ?_⟩
  · have hF := ht_phys.1
    by_cases hdrop : E.postW i < E.preW i
    · simp only [envTickF, if_pos hdrop, gatePhysical_append] at hF
      simp only [envTickFPhys, if_pos hdrop, gatePhysical_append]
      exact ⟨⟨gatePhysical_rename f hf _ ((gatePhysical_append _ _).mpr hF.1.1.1), hpf_hyb⟩,
        gatePhysical_rename f hf _ ((gatePhysical_append _ _).mpr ⟨hF.1.2, hF.2⟩)⟩
    · simp only [envTickF, if_neg hdrop, narrowSkywalkTick, gatePhysical_append] at hF
      simp only [envTickFPhys, if_neg hdrop, gatePhysical_append]
      exact ⟨⟨gatePhysical_rename f hf _ ((gatePhysical_append _ _).mpr hF.1.1.1), hpf_hyb⟩,
        gatePhysical_rename f hf _ ((gatePhysical_append _ _).mpr ⟨hF.1.2, hF.2⟩)⟩
  · have hR := ht_phys.2
    by_cases hdrop : E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1)
    · simp only [envTickR, if_pos hdrop, gatePhysical_append] at hR
      simp only [envTickRPhys, if_pos hdrop, gatePhysical_append]
      have hcx2 : GatePhysical ([Instr.CX L.a0 L.b0] ++ [Instr.CX L.a0 L.previous]) :=
        (gatePhysical_append _ _).mpr ⟨hR.2.1.1.1.2, hR.2.1.1.2⟩
      exact ⟨⟨gatePhysical_rename f hf _ ((gatePhysical_append _ _).mpr ⟨hR.1, hR.2.1.1.1.1.1.1⟩), hpr_hyb⟩,
        gatePhysical_rename f hf _ (by
          simp only [gatePhysical_append]
          exact ⟨⟨⟨hR.2.1.1.1.1.2, hcx2⟩, hR.2.1.2⟩, hR.2.2⟩)⟩
    · simp only [envTickR, if_neg hdrop, W.ReverseCarry.receiverUntick, gatePhysical_append] at hR
      simp only [envTickRPhys, if_neg hdrop, gatePhysical_append]
      exact ⟨⟨gatePhysical_rename f hf _ ((gatePhysical_append _ _).mpr ⟨hR.1, hR.2.1.1.1.1⟩), hpr_hyb⟩,
        gatePhysical_rename f hf _ (by
          simp only [gatePhysical_append]
          exact ⟨⟨hR.2.1.1.2, hR.2.1.2⟩, hR.2.2⟩)⟩

theorem envTickNonCarry_wires_sub (E : EnvWidths) (i : Nat) (hi : i < E.S)
    (hn : (skywalkPoolWires base).Nodup) :
    let L := envTickLayout E base i
    (ECDSAAdd.wires (W.repairedRoute L ++ skywalkSignedHalf L.aSign L.ext) ⊆ (envTickNonCarry L).toFinset) ∧
    (ECDSAAdd.wires (skywalkRoute L.a0 L.b0 L.ah L.bh ++ skywalkSignedHalf L.aSign L.ext) ⊆ (envTickNonCarry L).toFinset) ∧
    (ECDSAAdd.wires ([Instr.CX L.previous L.a0] ++ envTickCleanup E base i) ⊆ (envTickNonCarry L).toFinset) ∧
    (ECDSAAdd.wires (envTickExpand E base i ++ [Instr.CX L.previous L.a0]) ⊆ (envTickNonCarry L).toFinset) ∧
    (ECDSAAdd.wires (skywalkSignedHalf L.aSign L.ext ++ [Instr.CX L.a0 L.b0, Instr.CX L.a0 L.previous] ++
      W.repairedSwap L ++ [Instr.CX L.a0 L.previous]) ⊆ (envTickNonCarry L).toFinset) ∧
    (ECDSAAdd.wires (skywalkSignedHalf L.aSign L.ext ++ [Instr.CX L.a0 L.b0] ++ swapRegisters L.a0 L.ah L.bh) ⊆ (envTickNonCarry L).toFinset) := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E base i hi hn
  have hviews := envTickLayout_views E base i hi
  set L := envTickLayout E base i
  have hlenH : L.half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hlenB : L.b.length = E.preW i := by rw [hviews.2.2.2.1, wireBlock_length]
  have hsubH : L.half.toFinset ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    simp only [SkywalkIntegerLayout.half, envTickNonCarry, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with h | rfl
    · simp only [h, or_true, true_or]
    · simp only [or_true, true_or]
  have hsubB : L.b.toFinset ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    simp only [SkywalkIntegerLayout.b, envTickNonCarry, List.mem_toFinset, List.mem_cons, List.mem_append] at hq ⊢
    rcases hq with rfl | h
    · simp only [or_true, true_or]
    · simp only [h, or_true, true_or]
  have hsa := compactSkywalkSignWord_support L.half (E.postW i) (by omega) (by omega)
  have hsb := compactSkywalkSignWord_support L.b (E.postW i) (by omega) (by omega)
  have hcl : ECDSAAdd.wires (envTickCleanup E base i) ⊆ (envTickNonCarry L).toFinset := by
    simp only [envTickCleanup, envTickARelease, envTickBRelease, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨hsa.1.trans hsubH, hsb.1.trans hsubB⟩
  have hex : ECDSAAdd.wires (envTickExpand E base i) ⊆ (envTickNonCarry L).toFinset := by
    simp only [envTickExpand, envTickARelease, envTickBRelease, ECDSAAdd.wires_append, Finset.union_subset_iff]
    exact ⟨hsb.2.trans hsubB, hsa.2.trans hsubH⟩
  have hcx_pa : ECDSAAdd.wires [Instr.CX L.previous L.a0] ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
    simp only [envTickNonCarry, List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases hq with rfl | rfl <;> simp only [or_true, true_or]
  have hcx_ap : ECDSAAdd.wires [Instr.CX L.a0 L.previous] ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
    simp only [envTickNonCarry, List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases hq with rfl | rfl <;> simp only [or_true, true_or]
  have hcx_ab : ECDSAAdd.wires [Instr.CX L.a0 L.b0] ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
    simp only [envTickNonCarry, List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases hq with rfl | rfl <;> simp only [or_true, true_or]
  have hsh : ECDSAAdd.wires (skywalkSignedHalf L.aSign L.ext) ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    simp only [skywalkSignedHalf, ECDSAAdd.wires, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
    simp only [envTickNonCarry, SkywalkIntegerLayout.ah, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton]
    rcases hq with rfl | rfl <;> simp only [or_true, true_or]
  have hsw : ECDSAAdd.wires (swapRegisters L.a0 L.ah L.bh) ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    have h1 := swapRegisters_wires L.a0 L.ah L.bh (L.high_lengths hv) hq
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h1
    simp only [envTickNonCarry, List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases h1 with rfl | h | h
    · simp only [or_true, true_or]
    · simp only [h, or_true, true_or]
    · simp only [h, or_true, true_or]
  have hrt : ECDSAAdd.wires (skywalkRoute L.a0 L.b0 L.ah L.bh) ⊆ (envTickNonCarry L).toFinset := by
    simp only [skywalkRoute, ECDSAAdd.wires_append, Finset.union_subset_iff]; exact ⟨hsw, hcx_ab⟩
  have hrep_sw : ECDSAAdd.wires (W.repairedSwap L) ⊆ (envTickNonCarry L).toFinset := fun q hq => by
    simp only [W.repairedSwap, W.signRepair, ECDSAAdd.wires_append, Finset.mem_union] at hq
    rcases hq with hq | hq
    · have h2 := swapRegisters_wires L.a0 L.aMid L.bMid (by simp [L, envTickLayout, wireBlock_length]) hq
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h2
      simp only [envTickNonCarry, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
        List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h2 with rfl | h | h
      · simp only [or_true, true_or]
      · simp only [h, or_true, true_or]
      · simp only [h, or_true, true_or]
    · simp only [ECDSAAdd.wires, ECDSAAdd.Instr.wires, ECDSAAdd.correctionWires, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, false_or, or_assoc] at hq
      have ht_mem : L.bMid.getD (L.bMid.length - 1) 0 ∈ L.bMid :=
        W.repair_member_getD L.bMid (L.bMid.length - 1) (by simp [L, envTickLayout, wireBlock_length]; omega)
      simp only [envTickNonCarry, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
        List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [ht_mem, or_true, true_or]
  have hrep_rt : ECDSAAdd.wires (W.repairedRoute L) ⊆ (envTickNonCarry L).toFinset := by
    simp only [W.repairedRoute, ECDSAAdd.wires_append, Finset.union_subset_iff]; exact ⟨hrep_sw, hcx_ab⟩
  refine ⟨by rw [ECDSAAdd.wires_append]; exact Finset.union_subset hrep_rt hsh,
    by rw [ECDSAAdd.wires_append]; exact Finset.union_subset hrt hsh,
    by rw [ECDSAAdd.wires_append]; exact Finset.union_subset hcx_pa hcl,
    by rw [ECDSAAdd.wires_append]; exact Finset.union_subset hex hcx_pa, ?_, ?_⟩
  · simp only [ECDSAAdd.wires_append, Finset.union_subset_iff]
    have hcx2 : ECDSAAdd.wires [Instr.CX L.a0 L.b0, Instr.CX L.a0 L.previous] ⊆ (envTickNonCarry L).toFinset := by
      rw [show [Instr.CX L.a0 L.b0, Instr.CX L.a0 L.previous] = [Instr.CX L.a0 L.b0] ++ [Instr.CX L.a0 L.previous] from rfl,
        ECDSAAdd.wires_append]
      exact Finset.union_subset hcx_ab hcx_ap
    exact ⟨⟨⟨hsh, hcx2⟩, hrep_sw⟩, hcx_ap⟩
  · simp only [ECDSAAdd.wires_append, Finset.union_subset_iff]; exact ⟨⟨hsh, hcx_ab⟩, hsw⟩

private theorem correctionWires_map_mem (f : Wire → Wire) (cs : List Correction) (w : Wire)
    (hw : w ∈ ECDSAAdd.correctionWires (cs.map (renameCorrection f))) :
    ∃ u ∈ ECDSAAdd.correctionWires cs, f u = w := by
  induction cs with
  | nil => simp [ECDSAAdd.correctionWires] at hw
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [List.map_cons, renameCorrection, ECDSAAdd.correctionWires, Finset.mem_union, Finset.mem_singleton] at hw
      rcases hw with rfl | h
      · exact ⟨t, by simp [ECDSAAdd.correctionWires], rfl⟩
      · obtain ⟨u, hu, rfl⟩ := ih h
        exact ⟨u, Finset.mem_union_right _ hu, rfl⟩
    | CZ a b =>
      simp only [List.map_cons, renameCorrection, ECDSAAdd.correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with (rfl | rfl) | h
      · exact ⟨a, by simp [ECDSAAdd.correctionWires], rfl⟩
      · exact ⟨b, by simp [ECDSAAdd.correctionWires], rfl⟩
      · obtain ⟨u, hu, rfl⟩ := ih h
        exact ⟨u, Finset.mem_union_right _ hu, rfl⟩

theorem renameProgram_wires_mem (f : Wire → Wire) (p : Program) (w : Wire)
    (hw : w ∈ ECDSAAdd.wires (renameProgram f p)) :
    ∃ u ∈ ECDSAAdd.wires p, f u = w := by
  induction p with
  | nil => simp [renameProgram, ECDSAAdd.wires] at hw
  | cons g gs ih =>
    simp only [renameProgram, List.map_cons, ECDSAAdd.wires, Finset.mem_union] at hw
    rcases hw with hg | hgs
    · cases g with
      | X a => simp only [renameInstr, ECDSAAdd.Instr.wires, Finset.mem_singleton] at hg; exact ⟨a, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires], hg.symm⟩
      | CX a b =>
        simp only [renameInstr, ECDSAAdd.Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact ⟨a, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires], rfl⟩
        · exact ⟨b, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires], rfl⟩
      | CCX a b c =>
        simp only [renameInstr, ECDSAAdd.Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        · exact ⟨a, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires], rfl⟩
        · exact ⟨b, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires], rfl⟩
        · exact ⟨c, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires], rfl⟩
      | measureX t c0 c1 =>
        simp only [renameInstr, ECDSAAdd.Instr.wires, Finset.mem_union, Finset.mem_singleton] at hg
        rcases hg with (rfl | h) | h
        · exact ⟨t, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires], rfl⟩
        · obtain ⟨u, hu, rfl⟩ := correctionWires_map_mem f c0 w h
          exact ⟨u, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires, hu], rfl⟩
        · obtain ⟨u, hu, rfl⟩ := correctionWires_map_mem f c1 w h
          exact ⟨u, by simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires, hu], rfl⟩
    · obtain ⟨u, hu, rfl⟩ := ih hgs
      exact ⟨u, Finset.mem_union_right _ hu, rfl⟩

theorem envTickPhys_wires (E : EnvWidths) (f : Wire → Wire) (i d : Nat) (c : List Wire)
    (hi : i < E.S) (hn : (skywalkPoolWires base).Nodup)
    (hd : d + 1 ≤ E.postW i) (hc : c.length + 1 + d = E.postW i) :
    ECDSAAdd.wires (envTickFPhys E base f i d c) ⊆
      ((envTickNonCarry (envTickLayout E base i)).map f ++ c).toFinset ∧
    ECDSAAdd.wires (envTickRPhys E base f i d c) ⊆
      ((envTickNonCarry (envTickLayout E base i)).map f ++ c).toFinset := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E base i hi hn
  have hviews := envTickLayout_views E base i hi
  set L := envTickLayout E base i
  set n := E.postW i
  set rL0 := narrowSkywalkRecordLayout L n
  set rL := renameRecordLayout f rL0
  have hlenH : L.half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hsub_nc := envTickNonCarry_wires_sub E i hi hn
  have hren_sub : ∀ p : Program, ECDSAAdd.wires p ⊆ (envTickNonCarry L).toFinset →
      ECDSAAdd.wires (renameProgram f p) ⊆ ((envTickNonCarry L).map f ++ c).toFinset := by
    intro p hp w hw
    have hmem := renameProgram_wires_mem f p w hw
    obtain ⟨u, hu, rfl⟩ := hmem
    simp only [List.mem_toFinset, List.mem_append, List.mem_map]
    exact Or.inl ⟨u, List.mem_toFinset.mp (hp hu), rfl⟩
  have hsub_rL0 := narrowSkywalkRecord_noncarry_sub L hv n (by omega) (by omega)
  have hhyb_sub : (rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y ++ c)).toFinset ⊆
      ((envTickNonCarry L).map f ++ c).toFinset := by
    intro w hw
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hw ⊢
    have hmap_nc : rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y) =
        (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := by
      simp [rL, renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.y,
        NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp, List.map_append]
    rcases hw with rfl | rfl | rfl | (h | h) | h
    · have hm : rL.sx ∈ (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := hmap_nc ▸ by simp
      obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm; exact Or.inl (List.mem_map.mpr ⟨u, hsub_rL0 u hu, huw⟩)
    · have hm : rL.sy ∈ (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := hmap_nc ▸ by simp
      obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm; exact Or.inl (List.mem_map.mpr ⟨u, hsub_rL0 u hu, huw⟩)
    · have hm : rL.q ∈ (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := hmap_nc ▸ by simp
      obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm; exact Or.inl (List.mem_map.mpr ⟨u, hsub_rL0 u hu, huw⟩)
    · have hm : w ∈ (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := hmap_nc ▸ by simp [h]
      obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm; exact Or.inl (List.mem_map.mpr ⟨u, hsub_rL0 u hu, huw⟩)
    · have hm : w ∈ (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := hmap_nc ▸ by simp [h]
      obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm; exact Or.inl (List.mem_map.mpr ⟨u, hsub_rL0 u hu, huw⟩)
    · exact Or.inr h
  have hrw := renameRecordLayout_widths f rL0 n (narrowSkywalkRecord_widths L hv n (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · unfold envTickFPhys; split_ifs <;>
      simp only [ECDSAAdd.wires_append, Finset.union_subset_iff]
    · exact ⟨⟨hren_sub _ hsub_nc.1, (narrowSignedRecordHybrid_wires d n rL c).trans hhyb_sub⟩,
        hren_sub _ hsub_nc.2.2.1⟩
    · exact ⟨⟨hren_sub _ hsub_nc.2.1, (narrowSignedRecordHybrid_wires d n rL c).trans hhyb_sub⟩,
        hren_sub _ hsub_nc.2.2.1⟩
  · unfold envTickRPhys
    by_cases hdrop : E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1)
    · simp only [if_pos hdrop, ECDSAAdd.wires_append, Finset.union_subset_iff]
      exact ⟨⟨hren_sub _ hsub_nc.2.2.2.1, (narrowReceiverHybrid_wires d n rL c hrw hd hc).trans hhyb_sub⟩,
        hren_sub _ hsub_nc.2.2.2.2.1⟩
    · simp only [if_neg hdrop, ECDSAAdd.wires_append, Finset.union_subset_iff]
      exact ⟨⟨hren_sub _ hsub_nc.2.2.2.1, (narrowReceiverHybrid_wires d n rL c hrw hd hc).trans hhyb_sub⟩,
        hren_sub _ hsub_nc.2.2.2.2.2⟩

end WR2ATwoStage

/-!
WR 2A Part 10b: `renameProgram` Commutation for `narrowSignedRecord`/`narrowReceiver`,
plus ZERO-`sorry` `envTickFPhys_coupled` and `envTickRPhys_coupled`!
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

theorem renameProgram_append_eq (f : Wire → Wire) (p q : Program) :
    renameProgram f (p ++ q) = renameProgram f p ++ renameProgram f q :=
  List.map_append

theorem renameProgram_notRegister (f : Wire → Wire) (xs : List Wire) :
    renameProgram f (notRegister xs) = notRegister (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [notRegister, renameProgram, renameInstr] at ih ⊢

theorem renameProgram_signComplement (f : Wire → Wire) (q : Wire) (xs : List Wire) :
    renameProgram f (signComplement q xs) = signComplement (f q) (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [signComplement, renameProgram, renameInstr] at ih ⊢

theorem renameProgram_skywalkSignToggle (f : Wire → Wire) (sx sy q : Wire) :
    renameProgram f (skywalkSignToggle sx sy q) = skywalkSignToggle (f sx) (f sy) (f q) := rfl

theorem renameProgram_addInPlace (f : Wire → Wire) :
    ∀ (x y c : List Wire) (cin : Wire),
      renameProgram f (addInPlace x y c cin) = addInPlace (x.map f) (y.map f) (c.map f) (f cin) := by
  intro x
  induction x with
  | nil => intro y c cin; cases y <;> cases c <;> rfl
  | cons a as ih =>
    intro y c cin
    cases y with
    | nil => cases as <;> cases c <;> rfl
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil => rfl
        | cons _ _ => rfl
      | cons a' as' =>
        cases bs with
        | nil => rfl
        | cons b' bs' =>
          cases c with
          | nil => rfl
          | cons k ks =>
            simp only [addInPlace, List.map_cons, renameProgram_append_eq]
            rw [ih (b' :: bs') ks k]
            rfl

private theorem renameProgram_receiverAdd (f : Wire → Wire) :
    ∀ (x y c : List Wire) (cin : Wire),
      renameProgram f (receiverAdd x y c cin) = receiverAdd (x.map f) (y.map f) (c.map f) (f cin) := by
  intro x
  induction x with
  | nil => intro y c cin; cases y <;> cases c <;> rfl
  | cons a as ih =>
    intro y c cin
    cases y with
    | nil => cases as <;> cases c <;> rfl
    | cons b bs =>
      cases as with
      | nil => cases bs <;> rfl
      | cons a' as' =>
        cases bs with
        | nil => rfl
        | cons b' bs' =>
          cases c with
          | nil => rfl
          | cons k ks =>
            cases as' with
            | nil =>
              cases bs' with
              | nil => rfl
              | cons _ _ =>
                simp only [receiverAdd, List.map_cons, List.map_nil, List.cons_ne_nil, and_false, ↓reduceIte, renameProgram_append_eq]
                rfl
            | cons a'' as'' =>
              cases bs' with
              | nil =>
                simp only [receiverAdd, List.map_cons, List.map_nil, List.cons_ne_nil, false_and, ↓reduceIte, renameProgram_append_eq]
                rfl
              | cons b'' bs'' =>
                simp only [receiverAdd, List.map_cons, List.cons_ne_nil, and_self, ↓reduceIte, renameProgram_append_eq]
                rw [ih (b' :: b'' :: bs'') ks k]
                rfl

theorem renameProgram_narrowSignedRecord (f : Wire → Wire) (L : NarrowSignedRecordLayout) (n : Nat) :
    renameProgram f (narrowSignedRecord L n) = narrowSignedRecord (renameRecordLayout f L) n := by
  have hx : (renameRecordLayout f L).x = L.x.map f := by
    simp [renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp, List.map_append]
  have hy : (renameRecordLayout f L).y = L.y.map f := by
    simp [renameRecordLayout, NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp, List.map_append]
  have hc : (renameRecordLayout f L).carry = L.carry.map f := by
    simp [renameRecordLayout, NarrowSignedRecordLayout.carry, List.map_append]
  simp only [narrowSignedRecord, signedRecord, signedAdd, renameProgram_append_eq,
    renameProgram_skywalkSignToggle, renameProgram_signComplement, renameProgram_addInPlace]
  rw [hx, hy, hc, List.map_take, List.map_take, List.map_take, List.map_drop]
  rfl

theorem renameProgram_narrowReceiver (f : Wire → Wire) (L : NarrowSignedRecordLayout) (n : Nat) :
    renameProgram f (narrowReceiver L n) = narrowReceiver (renameRecordLayout f L) n := by
  have hx : (renameRecordLayout f L).x = L.x.map f := by
    simp [renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp, List.map_append]
  have hy : (renameRecordLayout f L).y = L.y.map f := by
    simp [renameRecordLayout, NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp, List.map_append]
  have hc : (renameRecordLayout f L).carry = L.carry.map f := by
    simp [renameRecordLayout, NarrowSignedRecordLayout.carry, List.map_append]
  simp only [narrowReceiver, receiverUnrecord, receiverSub, renameProgram_append_eq,
    renameProgram_skywalkSignToggle, renameProgram_signComplement, renameProgram_notRegister, renameProgram_receiverAdd]
  rw [hx, hy, hc, List.map_take, List.map_take, List.map_take, List.map_drop]
  rfl

/-- Master tick-level forward coupling: running `envTickFPhys E base f i d cP` on `sP`
    maintains `TwoStageCoupled R` relative to running `renameProgram f (envTickF E base i)` on `sI`
    for an explicitly matched ideal measurement stream `mI`! -/
theorem envTickFPhys_coupled (E : EnvWidths) (R : List Wire) (f : Wire → Wire) (hf : Function.Injective f)
    (i d : Nat) (cP : List Wire) (hi : i < E.S) (hn : (skywalkPoolWires base).Nodup)
    (hd : d + 1 ≤ E.postW i) (hcP : cP.length + 1 + d = E.postW i) (hnd_cP : cP.Nodup)
    (hnc_pool : ∀ u ∈ envTickNonCarry (envTickLayout E base i), f u ∈ pool1065 ∧ f u ∉ R)
    (hcP_pool : ∀ w ∈ cP, w ∈ pool1065 ∧ w ∉ R)
    (hdisj_cP : ∀ w ∈ cP, ∀ u ∈ envTickNonCarry (envTickLayout E base i), w ≠ f u)
    (sP sI : State) (mP : List Bool)
    (hcoup : TwoStageCoupled R sP sI)
    (hclP : ∀ w ∈ cP, sP.basis w = false)
    (hclI : ∀ u ∈ (envTickLayout E base i).carry, sI.basis (f u) = false) :
    ∃ mI : List Bool,
      let rP := run (envTickFPhys E base f i d cP) mP sP
      let rI := run (renameProgram f (envTickF E base i)) mI sI
      TwoStageCoupled R rP rI ∧
      (∀ w ∈ R, rP.basis w = sP.basis w) ∧
      (∀ q, q ∉ pool1065 → rP.basis q = sP.basis q) ∧
      rP.phase = (sP.phase ^^ (rI.phase ^^ sI.phase)) := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E base i hi hn
  have hviews := envTickLayout_views E base i hi
  set L := envTickLayout E base i
  set n := E.postW i
  set rL0 := narrowSkywalkRecordLayout L n
  set rL := renameRecordLayout f rL0
  have hlenH : L.half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hsub_nc := envTickNonCarry_wires_sub E i hi hn
  have hsub_rL0 := narrowSkywalkRecord_noncarry_sub L hv n (by omega) (by omega)
  have hren_ok : ∀ p : Program, ECDSAAdd.wires p ⊆ (envTickNonCarry L).toFinset →
      ECDSAAdd.wires (renameProgram f p) ⊆ pool1065.toFinset ∧
      (∀ w ∈ R, w ∉ ECDSAAdd.wires (renameProgram f p)) ∧
      (∀ w ∈ cP, w ∉ ECDSAAdd.wires (renameProgram f p)) ∧
      (∀ u ∈ L.carry, f u ∉ ECDSAAdd.wires (renameProgram f p)) := by
    intro p hp
    refine ⟨fun w hw => ?_, fun w hw hm => ?_, fun w hw hm => ?_, fun u hu hm => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem f p w hw
      exact List.mem_toFinset.mpr (hnc_pool u (List.mem_toFinset.mp (hp hu))).1
    · obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem f p w hm
      exact (hnc_pool u (List.mem_toFinset.mp (hp hu))).2 hw
    · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem f p w hm
      exact hdisj_cP w hw u (List.mem_toFinset.mp (hp hu)) huw.symm
    · obtain ⟨v, hv', hfv⟩ := renameProgram_wires_mem f p (f u) hm
      have heq : v = u := hf hfv; subst heq
      have hvm := List.mem_toFinset.mp (hp hv')
      have hcnt := List.nodup_iff_count.mp hv.nodup v
      have h1 := List.count_pos_iff.mpr hu
      simp only [SkywalkIntegerLayout.wires, List.count_cons, List.count_append] at hcnt
      simp only [envTickNonCarry, List.mem_cons, List.mem_append] at hvm
      rcases hvm with rfl | rfl | rfl | rfl | rfl | h | h
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · have := List.count_pos_iff.mpr h; omega
      · have := List.count_pos_iff.mpr h; omega
  have hrw := renameRecordLayout_widths f rL0 n (narrowSkywalkRecord_widths L hv n (by omega) (by omega))
  have hnd_rL0 : rL0.wires.Nodup := narrowSkywalkRecord_nodup L hv n (by omega) (by omega)
  have hnd_rL : rL.wires.Nodup := by
    have hmap : rL.wires = rL0.wires.map f := by
      simp [rL, renameRecordLayout, NarrowSignedRecordLayout.wires, NarrowSignedRecordLayout.x,
        NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp,
        NarrowSignedRecordLayout.carry, List.map_append]
    rw [hmap]; exact List.Nodup.map hf hnd_rL0
  have hmap_nc : rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y) =
      (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := by
    simp [rL, renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.y,
      NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp, List.map_append]
  have hrL_pool : ∀ w ∈ rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y), w ∈ pool1065 ∧ w ∉ R := fun w hw => by
    rw [hmap_nc] at hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact hnc_pool u (hsub_rL0 u hu)
  have hcP_disj_nc : ∀ w ∈ cP, w ∉ rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y) := fun w hw hm => by
    rw [hmap_nc] at hm; obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm
    exact hdisj_cP w hw u (hsub_rL0 u hu) huw.symm
  have hcP_disj_drop : ∀ w ∈ cP, w ∉ rL.y.drop n := fun w hw hm =>
    hcP_disj_nc w hw (by simp [List.mem_of_mem_drop hm])
  have hndP : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ cP)).Nodup := by
    have hnd_nc : (rL.q :: (rL.x ++ rL.y)).Nodup := by
      have hcnt := List.nodup_iff_count.mp hnd_rL
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
    have hnd_base : (rL.q :: ((rL.x.take n) ++ (rL.y.take n))).Nodup := by
      have hcnt := List.nodup_iff_count.mp hnd_nc
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      have hx1 := (List.take_sublist n rL.x).count_le u
      have hy1 := (List.take_sublist n rL.y).count_le u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj : (rL.q :: ((rL.x.take n) ++ (rL.y.take n))).Disjoint cP := fun w hw hwc =>
      hcP_disj_nc w hwc (by
        simp only [List.mem_cons, List.mem_append] at hw ⊢
        rcases hw with rfl | h | h
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))))
    exact List.nodup_append'.mpr ⟨hnd_base, hnd_cP, hdisj⟩
  let A : Program := renameProgram f ((if E.postW i < E.preW i then W.repairedRoute L else skywalkRoute L.a0 L.b0 L.ah L.bh) ++ skywalkSignedHalf L.aSign L.ext)
  let B : Program := renameProgram f ([Instr.CX L.previous L.a0] ++ envTickCleanup E base i)
  have hA_ok : ECDSAAdd.wires A ⊆ pool1065.toFinset ∧ (∀ w ∈ R, w ∉ ECDSAAdd.wires A) ∧
      (∀ w ∈ cP, w ∉ ECDSAAdd.wires A) ∧ (∀ u ∈ L.carry, f u ∉ ECDSAAdd.wires A) := by
    dsimp only [A]; split_ifs
    · exact hren_ok _ hsub_nc.1
    · exact hren_ok _ hsub_nc.2.1
  have hB_ok := hren_ok _ hsub_nc.2.2.1
  have hB_m : measurementCount B = 0 := by
    have hca := compactSkywalkSignRelease_counts (envTickARelease E base i)
    have hcb := compactSkywalkSignRelease_counts (envTickBRelease E base i)
    simp only [B, (renameProgram_counts _ _).2, measurementCount_append, envTickCleanup, hca.2.1, hcb.2.1, measurementCount, List.foldr]
  have hP_eq : envTickFPhys E base f i d cP = (A ++ WR2AHybrid.narrowSignedRecordHybrid d rL cP n) ++ B := by
    unfold envTickFPhys; dsimp only [A, B, L, n, rL, rL0]
    split_ifs <;> simp only [List.append_assoc]
  have hI_eq : renameProgram f (envTickF E base i) = (A ++ narrowSignedRecord rL n) ++ B := by
    unfold envTickF; dsimp only [A, B, L, n, rL, rL0]
    split_ifs
    · simp only [renameProgram_append_eq, renameProgram_narrowSignedRecord, List.append_assoc]
    · simp only [narrowSkywalkTick, renameProgram_append_eq, renameProgram_narrowSignedRecord, List.append_assoc]
  let mA := mP.take (measurementCount A)
  let mA_pad := mA ++ List.replicate (measurementCount A - mA.length) false
  have hlen_mA : mA_pad.length = measurementCount A := by
    simp only [mA_pad, mA, List.length_append, List.length_replicate, List.length_take]; omega
  have hrun_pad : ∀ st, run A mA_pad st = run A mA st := fun st => by
    by_cases hle : measurementCount A ≤ mP.length
    · have : measurementCount A - mA.length = 0 := by simp [mA, Nat.min_eq_left hle]
      simp [mA_pad, this]
    · have hA_le1 : measurementCount A ≤ 1 := by
        have hsh := skywalkSignedHalf_counts L.aSign L.ext
        have hrep := W.repairedRoute_counts L hv
        have hsw := swapRegisters_resources L.a0 L.ah L.bh (L.high_lengths hv) (envTick_swap_nodup L hv)
        dsimp only [A]; split_ifs <;>
          simp only [(renameProgram_counts _ _).2, measurementCount_append, skywalkRoute, hsh.2, hrep.2, hsw.2.1,
            measurementCount, List.foldr] <;> omega
      have hmP0 : mP = List.nil := List.eq_nil_of_length_eq_zero (by omega)
      have hmA0 : mA = List.nil := by simp [mA, hmP0]
      have hmA1 : mA_pad = List.cons false List.nil := by
        simp [mA_pad, hmA0, show measurementCount A = 1 by omega]
      rw [hmA0, hmA1]
      have hpad_gen : ∀ (p : Program) (st : State), run p (List.cons false List.nil) st = run p List.nil st := by
        intro p
        induction p with
        | nil => intro st; rfl
        | cons g gs ih =>
          intro st; cases g with
          | X _ => exact ih _
          | CX _ _ => exact ih _
          | CCX _ _ _ => exact ih _
          | measureX _ _ _ => rfl
      exact hpad_gen A st
  refine ⟨mA_pad, ?_⟩
  dsimp only
  rw [hP_eq, hI_eq, run_append, run_append, run_append, run_append]
  have htakeI : mA_pad.take (measurementCount A + measurementCount (narrowSignedRecord rL n)) = mA_pad :=
    List.take_of_length_le (by omega)
  have htakeA_I : mA_pad.take (measurementCount A) = mA_pad :=
    List.take_of_length_le (by omega)
  have htakeA_P : (mP.take (measurementCount A + measurementCount (WR2AHybrid.narrowSignedRecordHybrid d rL cP n))).take (measurementCount A) = mA := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
  rw [measurementCount_append, measurementCount_append, htakeI, htakeA_I, htakeA_P, hrun_pad]
  set sP1 := run A mA sP
  set sI1 := run A mA sI
  have h1 := coupled_of_disjoint_prog R A hA_ok.1 hA_ok.2.1 sP sI mA hcoup
  have hclP1 : ∀ w ∈ cP, sP1.basis w = false := fun w hw =>
    (run_preserves_outside A mA sP w (hA_ok.2.2.1 w hw)).trans (hclP w hw)
  have hclI1 : ∀ w ∈ rL.carry.take (n - 1), sI1.basis w = false := fun w hw => by
    have hwc : w ∈ rL.carry := List.mem_of_mem_take hw
    have hcar_map : rL.carry = L.carry.map f := by
      have hv0 := narrowSkywalkRecord_views L hv n (by omega) (by omega)
      have hrc : rL0.carryLow ++ rL0.carryHigh = L.carry := hv0.2.2
      simp only [rL, renameRecordLayout, NarrowSignedRecordLayout.carry, ← List.map_append, hrc]
    rw [hcar_map] at hwc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwc
    exact (run_preserves_outside A mA sI (f u) (hA_ok.2.2.2 u hu)).trans (hclI u hu)
  let mRecP := (mP.take (measurementCount A + measurementCount (WR2AHybrid.narrowSignedRecordHybrid d rL cP n))).drop (measurementCount A)
  let mRecI := mA_pad.drop (measurementCount A)
  have h2 := narrowSignedRecordHybrid_coupled R d n rL cP hrw hnd_rL hd hcP hndP hrL_pool hcP_pool hcP_disj_drop hcP_disj_nc
    sP1 sI1 mRecP mRecI h1.2.1 hclP1 hclI1
  set sP2 := run (WR2AHybrid.narrowSignedRecordHybrid d rL cP n) mRecP sP1
  set sI2 := run (narrowSignedRecord rL n) mRecI sI1
  have hB_P : run B (mP.drop (measurementCount A + measurementCount (WR2AHybrid.narrowSignedRecordHybrid d rL cP n))) sP2 = run B List.nil sP2 := by
    have := run_take B (mP.drop (measurementCount A + measurementCount (WR2AHybrid.narrowSignedRecordHybrid d rL cP n))) sP2
    rw [hB_m, List.take_zero] at this; exact this.symm
  have hB_I : run B (mA_pad.drop (measurementCount A + measurementCount (narrowSignedRecord rL n))) sI2 = run B List.nil sI2 := by
    have := run_take B (mA_pad.drop (measurementCount A + measurementCount (narrowSignedRecord rL n))) sI2
    rw [hB_m, List.take_zero] at this; exact this.symm
  rw [hB_P, hB_I]
  have h3 := coupled_of_disjoint_prog R B hB_ok.1 hB_ok.2.1 sP2 sI2 List.nil h2.2.2.1
  refine ⟨h3.2.1,
    fun w hw => (h3.2.2.1 w hw).trans ((h2.2.2.2.1 w hw).trans (h1.2.2.1 w hw)),
    fun q hnp => (h3.2.2.2 q hnp).trans ((h2.2.2.2.2 q hnp).trans (h1.2.2.2 q hnp)), ?_⟩
  rw [h3.1, h2.1, h2.2.1, h1.1]
  generalize sP.phase = pP; generalize sI.phase = pI; generalize sI1.phase = p1; generalize (run B List.nil sI2).phase = p3
  cases pP <;> cases pI <;> cases p1 <;> cases p3 <;> decide

/-- Master tick-level reverse coupling: running `envTickRPhys E base f i d cP` on `sP`
    maintains `TwoStageCoupled R` relative to running `renameProgram f (envTickR E base i)` on `sI`
    for an explicitly matched ideal measurement stream `mI` (given the ideal MSB sign condition `hmsb`)! -/
theorem envTickRPhys_coupled (E : EnvWidths) (R : List Wire) (f : Wire → Wire) (hf : Function.Injective f)
    (i d : Nat) (cP : List Wire) (hi : i < E.S) (hn : (skywalkPoolWires base).Nodup)
    (hd : d + 2 ≤ E.postW i) (hcP : cP.length + 1 + d = E.postW i) (hnd_cP : cP.Nodup)
    (hnc_pool : ∀ u ∈ envTickNonCarry (envTickLayout E base i), f u ∈ pool1065 ∧ f u ∉ R)
    (hcP_pool : ∀ w ∈ cP, w ∈ pool1065 ∧ w ∉ R)
    (hdisj_cP : ∀ w ∈ cP, ∀ u ∈ envTickNonCarry (envTickLayout E base i), w ≠ f u)
    (sP sI : State) (mP : List Bool)
    (hcoup : TwoStageCoupled R sP sI)
    (hclP : ∀ w ∈ cP, sP.basis w = false)
    (hclI : ∀ u ∈ (envTickLayout E base i).carry, sI.basis (f u) = false)
    (hmsb : let L := envTickLayout E base i
            let n := E.postW i
            let rL := renameRecordLayout f (narrowSkywalkRecordLayout L n)
            let sI1 := run (renameProgram f (envTickExpand E base i ++ [Instr.CX L.previous L.a0])) List.nil sI
            let P1 := signComplement rL.q (rL.y.drop n) ++ skywalkSignToggle rL.sx rL.sy rL.q ++
              notRegister (rL.y.take n) ++ signComplement rL.q (rL.x.take n)
            let sI2 := run P1 List.nil sI1
            (run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) List.nil sI2).basis rL.sy =
              sI2.basis rL.sx) :
    ∃ mI : List Bool,
      let rP := run (envTickRPhys E base f i d cP) mP sP
      let rI := run (renameProgram f (envTickR E base i)) mI sI
      TwoStageCoupled R rP rI ∧
      (∀ w ∈ R, rP.basis w = sP.basis w) ∧
      (∀ q, q ∉ pool1065 → rP.basis q = sP.basis q) ∧
      rP.phase = (sP.phase ^^ (rI.phase ^^ sI.phase)) := by
  have hb := E.width_bounds i hi
  have hv := envTickLayout_valid E base i hi hn
  have hviews := envTickLayout_views E base i hi
  set L := envTickLayout E base i
  set n := E.postW i
  set rL0 := narrowSkywalkRecordLayout L n
  set rL := renameRecordLayout f rL0
  have hlenH : L.half.length = E.preW i := by rw [hviews.2.2.2.2, wireBlock_length]
  have hsub_nc := envTickNonCarry_wires_sub E i hi hn
  have hsub_rL0 := narrowSkywalkRecord_noncarry_sub L hv n (by omega) (by omega)
  have hren_ok : ∀ p : Program, ECDSAAdd.wires p ⊆ (envTickNonCarry L).toFinset →
      ECDSAAdd.wires (renameProgram f p) ⊆ pool1065.toFinset ∧
      (∀ w ∈ R, w ∉ ECDSAAdd.wires (renameProgram f p)) ∧
      (∀ w ∈ cP, w ∉ ECDSAAdd.wires (renameProgram f p)) ∧
      (∀ u ∈ L.carry, f u ∉ ECDSAAdd.wires (renameProgram f p)) := by
    intro p hp
    refine ⟨fun w hw => ?_, fun w hw hm => ?_, fun w hw hm => ?_, fun u hu hm => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem f p w hw
      exact List.mem_toFinset.mpr (hnc_pool u (List.mem_toFinset.mp (hp hu))).1
    · obtain ⟨u, hu, rfl⟩ := renameProgram_wires_mem f p w hm
      exact (hnc_pool u (List.mem_toFinset.mp (hp hu))).2 hw
    · obtain ⟨u, hu, huw⟩ := renameProgram_wires_mem f p w hm
      exact hdisj_cP w hw u (List.mem_toFinset.mp (hp hu)) huw.symm
    · obtain ⟨v, hv', hfv⟩ := renameProgram_wires_mem f p (f u) hm
      have heq : v = u := hf hfv; subst heq
      have hvm := List.mem_toFinset.mp (hp hv')
      have hcnt := List.nodup_iff_count.mp hv.nodup v
      have h1 := List.count_pos_iff.mpr hu
      simp only [SkywalkIntegerLayout.wires, List.count_cons, List.count_append] at hcnt
      simp only [envTickNonCarry, List.mem_cons, List.mem_append] at hvm
      rcases hvm with rfl | rfl | rfl | rfl | rfl | h | h
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · simp only [beq_self_eq_true, if_true] at hcnt; omega
      · have := List.count_pos_iff.mpr h; omega
      · have := List.count_pos_iff.mpr h; omega
  have hrw := renameRecordLayout_widths f rL0 n (narrowSkywalkRecord_widths L hv n (by omega) (by omega))
  have hnd_rL0 : rL0.wires.Nodup := narrowSkywalkRecord_nodup L hv n (by omega) (by omega)
  have hnd_rL : rL.wires.Nodup := by
    have hmap : rL.wires = rL0.wires.map f := by
      simp [rL, renameRecordLayout, NarrowSignedRecordLayout.wires, NarrowSignedRecordLayout.x,
        NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp,
        NarrowSignedRecordLayout.carry, List.map_append]
    rw [hmap]; exact List.Nodup.map hf hnd_rL0
  have hmap_nc : rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y) =
      (rL0.sx :: rL0.sy :: rL0.q :: (rL0.x ++ rL0.y)).map f := by
    simp [rL, renameRecordLayout, NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.y,
      NarrowSignedRecordLayout.xp, NarrowSignedRecordLayout.yp, List.map_append]
  have hrL_pool : ∀ w ∈ rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y), w ∈ pool1065 ∧ w ∉ R := fun w hw => by
    rw [hmap_nc] at hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    exact hnc_pool u (hsub_rL0 u hu)
  have hcP_disj_nc : ∀ w ∈ cP, w ∉ rL.sx :: rL.sy :: rL.q :: (rL.x ++ rL.y) := fun w hw hm => by
    rw [hmap_nc] at hm; obtain ⟨u, hu, huw⟩ := List.mem_map.mp hm
    exact hdisj_cP w hw u (hsub_rL0 u hu) huw.symm
  have hndP : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ cP)).Nodup := by
    have hnd_nc : (rL.q :: (rL.x ++ rL.y)).Nodup := by
      have hcnt := List.nodup_iff_count.mp hnd_rL
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at this ⊢; omega
    have hnd_base : (rL.q :: ((rL.x.take n) ++ (rL.y.take n))).Nodup := by
      have hcnt := List.nodup_iff_count.mp hnd_nc
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      have hx1 := (List.take_sublist n rL.x).count_le u
      have hy1 := (List.take_sublist n rL.y).count_le u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj : (rL.q :: ((rL.x.take n) ++ (rL.y.take n))).Disjoint cP := fun w hw hwc =>
      hcP_disj_nc w hwc (by
        simp only [List.mem_cons, List.mem_append] at hw ⊢
        rcases hw with rfl | h | h
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h)))))
    exact List.nodup_append'.mpr ⟨hnd_base, hnd_cP, hdisj⟩
  let A : Program := renameProgram f (envTickExpand E base i ++ [Instr.CX L.previous L.a0])
  let B : Program := renameProgram f (if E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1) then
    skywalkSignedHalf L.aSign L.ext ++ [Instr.CX L.a0 L.b0, Instr.CX L.a0 L.previous] ++ W.repairedSwap L ++ [Instr.CX L.a0 L.previous]
    else skywalkSignedHalf L.aSign L.ext ++ [Instr.CX L.a0 L.b0] ++ swapRegisters L.a0 L.ah L.bh)
  have hA_ok := hren_ok _ hsub_nc.2.2.2.1
  have hB_ok : ECDSAAdd.wires B ⊆ pool1065.toFinset ∧ (∀ w ∈ R, w ∉ ECDSAAdd.wires B) := by
    dsimp only [B]
    by_cases hdrop : E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1)
    · rw [if_pos hdrop]; have h := hren_ok _ hsub_nc.2.2.2.2.1; exact ⟨h.1, h.2.1⟩
    · rw [if_neg hdrop]; have h := hren_ok _ hsub_nc.2.2.2.2.2; exact ⟨h.1, h.2.1⟩
  have hA_m : measurementCount A = 0 := by
    have hca := compactSkywalkSignRelease_counts (envTickARelease E base i)
    have hcb := compactSkywalkSignRelease_counts (envTickBRelease E base i)
    simp only [A, (renameProgram_counts _ _).2, measurementCount_append, envTickExpand, hca.2.2.2, hcb.2.2.2, measurementCount, List.foldr]
  have hP_eq : envTickRPhys E base f i d cP = (A ++ WR2AHybrid.narrowReceiverHybrid d rL cP n) ++ B := by
    unfold envTickRPhys; dsimp only [A, B, L, n, rL, rL0]
    by_cases hdrop : E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1)
    · simp only [if_pos hdrop, List.append_assoc]
    · simp only [if_neg hdrop, List.append_assoc]
  have hI_eq : renameProgram f (envTickR E base i) = (A ++ narrowReceiver rL n) ++ B := by
    unfold envTickR; dsimp only [A, B, L, n, rL, rL0]
    by_cases hdrop : E.postW i < E.preW i ∧ E.postW i < (if E.S = 512 then 512 - i else E.S - i + 1)
    · simp only [if_pos hdrop]
      rw [show [Instr.CX L.a0 L.b0, Instr.CX L.a0 L.previous] = [Instr.CX L.a0 L.b0] ++ [Instr.CX L.a0 L.previous] from rfl]
      simp only [renameProgram_append_eq, renameProgram_narrowReceiver, List.append_assoc]; rfl
    · simp only [if_neg hdrop, W.ReverseCarry.receiverUntick, renameProgram_append_eq, renameProgram_narrowReceiver, List.append_assoc]
  let mB := mP.drop (measurementCount (WR2AHybrid.narrowReceiverHybrid d rL cP n))
  let mI := List.replicate (measurementCount (narrowReceiver rL n)) false ++ mB
  refine ⟨mI, ?_⟩
  dsimp only
  rw [hP_eq, hI_eq, run_append, run_append, run_append, run_append,
    measurementCount_append, measurementCount_append, hA_m, Nat.zero_add, Nat.zero_add,
    List.take_zero, List.drop_zero, List.take_zero, List.drop_zero]
  set sP1 := run A List.nil sP
  set sI1 := run A List.nil sI
  have h1 := coupled_of_disjoint_prog R A hA_ok.1 hA_ok.2.1 sP sI List.nil hcoup
  have hclP1 : ∀ w ∈ cP, sP1.basis w = false := fun w hw =>
    (run_preserves_outside A List.nil sP w (hA_ok.2.2.1 w hw)).trans (hclP w hw)
  have hclI1 : ∀ w ∈ rL.carry.take (n - 1), sI1.basis w = false := fun w hw => by
    have hwc : w ∈ rL.carry := List.mem_of_mem_take hw
    have hcar_map : rL.carry = L.carry.map f := by
      have hv0 := narrowSkywalkRecord_views L hv n (by omega) (by omega)
      have hrc : rL0.carryLow ++ rL0.carryHigh = L.carry := hv0.2.2
      simp only [rL, renameRecordLayout, NarrowSignedRecordLayout.carry, ← List.map_append, hrc]
    rw [hcar_map] at hwc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwc
    exact (run_preserves_outside A List.nil sI (f u) (hA_ok.2.2.2 u hu)).trans (hclI u hu)
  let mRecP := mP.take (measurementCount (WR2AHybrid.narrowReceiverHybrid d rL cP n))
  let mRecI := mI.take (measurementCount (narrowReceiver rL n))
  have h2 := narrowReceiverHybrid_coupled R d n rL cP hrw hnd_rL hd hcP hndP hrL_pool hcP_pool hcP_disj_nc
    sP1 sI1 mRecP mRecI h1.2.1 hclP1 hclI1 hmsb
  set sP2 := run (WR2AHybrid.narrowReceiverHybrid d rL cP n) mRecP sP1
  set sI2 := run (narrowReceiver rL n) mRecI sI1
  have hdropI : mI.drop (measurementCount (narrowReceiver rL n)) = mB := by
    simp [mI]
  rw [hdropI]
  have h3 := coupled_of_disjoint_prog R B hB_ok.1 hB_ok.2 sP2 sI2 mB h2.2.2.1
  refine ⟨h3.2.1,
    fun w hw => (h3.2.2.1 w hw).trans ((h2.2.2.2.1 w hw).trans (h1.2.2.1 w hw)),
    fun q hnp => (h3.2.2.2 q hnp).trans ((h2.2.2.2.2 q hnp).trans (h1.2.2.2 q hnp)), ?_⟩
  rw [h3.1, h2.1, h2.2.1, h1.1]
  generalize sP.phase = pP; generalize sI.phase = pI; generalize sI1.phase = p1; generalize (run B mB sI2).phase = p3
  cases pP <;> cases pI <;> cases p1 <;> cases p3 <;> decide

end WR2ATwoStage

/-!
WR 2A Part 12f:
1. Standalone `narrowSignedRecord_rev_msb` (proves `hmsb` for `envTickRPhys_coupled` from `s0.basis rL.q = false` and clean carries!).
2. Helper lemmas extracting `Nodup` / disjointness / `isLiveLog` properties directly from `checkTwoStageLayout_true`.
-/

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Standalone MSB-equality lemma for `narrowReceiverHybrid_coupled`:
    whenever `sPost = run (narrowSignedRecord rL n) mF sPre` with `sPre.basis rL.q = false` and clean carries,
    running the `narrowReceiver` prefix `P1` + `addInPlace` yields `.basis rL.sy = sI1.basis rL.sx`! -/
theorem narrowSignedRecord_rev_msb (rL : NarrowSignedRecordLayout) (n : Nat)
    (hw : rL.Widths n) (hn : rL.wires.Nodup)
    (sPre : State) (mF : List Bool)
    (hq0 : sPre.basis rL.q = false)
    (hcar0 : ∀ w ∈ rL.carry.take (n - 1), sPre.basis w = false) :
    let sPost := run (narrowSignedRecord rL n) mF sPre
    let P1 := signComplement rL.q (rL.y.drop n) ++ skywalkSignToggle rL.sx rL.sy rL.q ++
      notRegister (rL.y.take n) ++ signComplement rL.q (rL.x.take n)
    let sI1 := run P1 List.nil sPost
    (run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) List.nil sI1).basis rL.sy =
      sI1.basis rL.sx := by
  have hv := rL.views n hw
  have hndI : (rL.q :: ((rL.x.take n) ++ (rL.y.take n) ++ rL.carry.take (n - 1))).Nodup := by
    rw [hv.1, hv.2.1, hv.2.2.1]; exact rL.short_nodup hn
  have hcnt := List.nodup_iff_count.mp hn
  have hcntI := List.nodup_iff_count.mp hndI
  have hx_nd : (rL.x.take n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcntI u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hy_nd : (rL.y.take n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcntI u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hyd_nd : (rL.y.drop n).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := hcnt u; have h2 := (List.drop_sublist n rL.y).count_le u
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append] at h1 ⊢; omega
  have hq_nx : rL.q ∉ rL.x.take n := fun hm => by
    have := List.count_pos_iff.mpr hm; have h := hcntI rL.q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h; omega
  have hq_ny : rL.q ∉ rL.y.take n := fun hm => by
    have := List.count_pos_iff.mpr hm; have h := hcntI rL.q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h; omega
  have hq_nyd : rL.q ∉ rL.y.drop n := fun hm => by
    have := List.count_pos_iff.mpr (List.mem_of_mem_drop hm); have h := hcnt rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h; omega
  have hsx_q : rL.sx ≠ rL.q := fun e => by
    have hm : rL.sx ∈ rL.x := by simp [NarrowSignedRecordLayout.x, NarrowSignedRecordLayout.xp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsy_q : rL.sy ≠ rL.q := fun e => by
    have hm : rL.sy ∈ rL.y := by simp [NarrowSignedRecordLayout.y, NarrowSignedRecordLayout.yp]
    rw [e] at hm; have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt rL.q
    simp only [NarrowSignedRecordLayout.wires, List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsx_in : rL.sx ∈ rL.x.take n := by rw [hv.1]; simp [NarrowSignedRecordLayout.xp]
  have hsy_in : rL.sy ∈ rL.y.take n := by rw [hv.2.1]; simp [NarrowSignedRecordLayout.yp]
  have hsx_ny : rL.sx ∉ rL.y.take n := fun hm => by
    have h1 := List.count_pos_iff.mpr hsx_in; have h2 := List.count_pos_iff.mpr hm
    have h := hcntI rL.sx; simp only [List.count_cons, List.count_append] at h; omega
  have hsy_nx : rL.sy ∉ rL.x.take n := fun hm => by
    have h1 := List.count_pos_iff.mpr hsy_in; have h2 := List.count_pos_iff.mpr hm
    have h := hcntI rL.sy; simp only [List.count_cons, List.count_append] at h; omega
  have hsc_basis : ∀ (xs : List Wire), rL.q ∉ xs → xs.Nodup → ∀ (st : State) (w : Wire), w ∈ xs →
      (run (signComplement rL.q xs) List.nil st).basis w = (st.basis w ^^ st.basis rL.q) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ hw'; cases hw'
    | cons a as ih =>
      intro hq_na hnd_a st w hw'
      have hqa : rL.q ≠ a := fun e => hq_na (by simp [e])
      have hq_nas : rL.q ∉ as := fun hm => hq_na (List.mem_cons_of_mem _ hm)
      obtain ⟨ha_nas, hnd_as⟩ := List.nodup_cons.mp hnd_a
      change (run (signComplement rL.q as) List.nil (run [Instr.CX rL.q a] List.nil st)).basis w = _
      have hcx : run [Instr.CX rL.q a] List.nil st = ⟨st.phase, writeBit st.basis a (st.basis a ^^ st.basis rL.q)⟩ := rfl
      rw [hcx]
      rcases List.mem_cons.mp hw' with rfl | hwa
      · have hpres := (signComplement_correct rL.q as hnd_as hq_nas ⟨st.phase, writeBit st.basis w (st.basis w ^^ st.basis rL.q)⟩ List.nil).2.1 w ha_nas
        rw [hpres]; simp [writeBit]
      · have h1 := ih hq_nas hnd_as ⟨st.phase, writeBit st.basis a (st.basis a ^^ st.basis rL.q)⟩ w hwa
        have hwa_ne : w ≠ a := fun e => ha_nas (e ▸ hwa)
        rw [h1]; simp [writeBit, Function.update_of_ne hwa_ne, Function.update_of_ne hqa]
  -- Cancel the trailing `signComplement rL.q (rL.y.drop n)`!
  set sRec := run (signedRecord rL.sx rL.sy rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) mF sPre
  have hpost_cancel : run (signComplement rL.q (rL.y.drop n)) List.nil (run (narrowSignedRecord rL n) mF sPre) = sRec := by
    unfold narrowSignedRecord
    rw [run_append]
    let mcRec := measurementCount (signedRecord rL.sx rL.sy rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)))
    have hmc0 := (signComplement_counts rL.q (rL.y.drop n)).2
    have htk1 := run_take (signComplement rL.q (rL.y.drop n)) (mF.drop mcRec)
      (run (signedRecord rL.sx rL.sy rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) (mF.take mcRec) sPre)
    rw [hmc0, List.take_zero] at htk1
    rw [← htk1]
    have htk2 := run_take (signedRecord rL.sx rL.sy rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) mF sPre
    rw [htk2]
    set s1 := run (signComplement rL.q (rL.y.drop n)) List.nil sRec
    have h1c := signComplement_correct rL.q (rL.y.drop n) hyd_nd hq_nyd sRec List.nil
    have h2c := signComplement_correct rL.q (rL.y.drop n) hyd_nd hq_nyd s1 List.nil
    apply State.extensionality
    · exact h2c.1.trans h1c.1
    · funext w
      by_cases hw' : w ∈ rL.y.drop n
      · rw [hsc_basis (rL.y.drop n) hq_nyd hyd_nd s1 w hw', hsc_basis (rL.y.drop n) hq_nyd hyd_nd sRec w hw', h1c.2.1 rL.q hq_nyd]
        cases sRec.basis w <;> cases sRec.basis rL.q <;> decide
      · exact (h2c.2.1 w hw').trans (h1c.2.1 w hw')
  have hst0 := (skywalkSignToggle_counts rL.sx rL.sy rL.q).2
  have hsc0 := (signComplement_counts rL.q (rL.x.take n)).2
  have hsc_d0 := (signComplement_counts rL.q (rL.y.drop n)).2
  have hnr0 := (notRegister_counts (rL.y.take n)).2
  dsimp only
  simp only [run_append, measurementCount_append, hsc_d0, hst0, hnr0, hsc0, Nat.add_zero, List.take_zero, List.drop_zero, hpost_cancel]
  set sTog := run (skywalkSignToggle rL.sx rL.sy rL.q) List.nil sRec
  set sNot := run (notRegister (rL.y.take n)) List.nil sTog
  set sI1 := run (signComplement rL.q (rL.x.take n)) List.nil sNot
  set u := run (addInPlace (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) rL.q) List.nil sI1
  have hI1_sx : sI1.basis rL.sx = (sTog.basis rL.sx ^^ sTog.basis rL.q) := by
    have h1 := hsc_basis (rL.x.take n) hq_nx hx_nd sNot rL.sx hsx_in
    have hsNot_sx : sNot.basis rL.sx = sTog.basis rL.sx := by
      unfold sNot; rw [notRegister_correct (rL.y.take n) hy_nd sTog List.nil]; simp [hsx_ny]
    have hsNot_q : sNot.basis rL.q = sTog.basis rL.q := by
      unfold sNot; rw [notRegister_correct (rL.y.take n) hy_nd sTog List.nil]; simp [hq_ny]
    exact h1.trans (by rw [hsNot_sx, hsNot_q])
  have hsub_u : (run (signedSub rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) List.nil sTog).basis rL.sy = !u.basis rL.sy := by
    unfold signedSub signedAdd
    simp only [List.append_assoc, run_append, measurementCount_append, hnr0, hsc0, Nat.zero_add,
      List.take_zero, List.drop_zero, List.take_nil, List.drop_nil]
    have h1 := (signComplement_correct rL.q (rL.x.take n) hx_nd hq_nx u List.nil).2.1 rL.sy hsy_nx
    change (run (notRegister (rL.y.take n)) List.nil (run (signComplement rL.q (rL.x.take n)) List.nil u)).basis rL.sy = !u.basis rL.sy
    rw [notRegister_correct (rL.y.take n) hy_nd _ List.nil]
    dsimp only; rw [if_pos hsy_in, h1]
  have hst_invol : ∀ st, run (skywalkSignToggle rL.sx rL.sy rL.q) List.nil (run (skywalkSignToggle rL.sx rL.sy rL.q) List.nil st) = st := fun st => by
    rw [skywalkSignToggle_correct _ _ _ hsx_q hsy_q, skywalkSignToggle_correct _ _ _ hsx_q hsy_q]
    apply State.extensionality
    · rfl
    · funext w
      by_cases hw' : w = rL.q
      · subst hw'; simp only [writeBit, Function.update_self, Function.update_of_ne hsx_q, Function.update_of_ne hsy_q]
        cases st.basis rL.q <;> cases st.basis rL.sx <;> cases st.basis rL.sy <;> decide
      · simp [writeBit, Function.update, hw']
  set sMid := run (skywalkSignToggle rL.sx rL.sy rL.q) List.nil sPre
  have hsTog_eq : sTog = run (signedAdd rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) mF sMid := by
    have hrec_eq : sRec = run (skywalkSignToggle rL.sx rL.sy rL.q) List.nil
        (run (signedAdd rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) mF sMid) := by
      unfold sRec signedRecord
      rw [run_append, run_append, measurementCount_append, hst0, Nat.zero_add, List.take_zero, List.drop_zero]
      let mcAdd := measurementCount (signedAdd rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)))
      have htk := run_take (skywalkSignToggle rL.sx rL.sy rL.q) (mF.drop mcAdd)
        (run (signedAdd rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) (mF.take mcAdd) sMid)
      rw [hst0, List.take_zero] at htk; rw [← htk]
      have htk2 := run_take (signedAdd rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) mF sMid
      rw [htk2]
    unfold sTog; rw [hrec_eq, hst_invol]
  have hsMid_eq : sMid = ⟨sPre.phase, writeBit sPre.basis rL.q ((!sPre.basis rL.q) ^^ sPre.basis rL.sx ^^ sPre.basis rL.sy)⟩ :=
    skywalkSignToggle_correct _ _ _ hsx_q hsy_q sPre List.nil
  have htog_pre_sx : sMid.basis rL.sx = sPre.basis rL.sx := by rw [hsMid_eq]; simp [writeBit, Function.update, hsx_q]
  have htog_pre_sy : sMid.basis rL.sy = sPre.basis rL.sy := by rw [hsMid_eq]; simp [writeBit, Function.update, hsy_q]
  have htog_pre_q : sMid.basis rL.q = !(sPre.basis rL.sx ^^ sPre.basis rL.sy) := by
    rw [hsMid_eq]; simp only [writeBit, Function.update_self, hq0]
    cases sPre.basis rL.sx <;> cases sPre.basis rL.sy <;> decide
  have hcar_mid : ECDSAAdd.regValue (rL.carry.take (n - 1)) sMid.basis = 0 := by
    apply (regValue_zero _ _).mpr; intro w hwm
    have hne : w ≠ rL.q := fun e => by
      subst e; have := List.count_pos_iff.mpr hwm; have h := hcntI rL.q
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h; omega
    rw [hsMid_eq]; simp only [writeBit, Function.update_of_ne hne]; exact hcar0 w hwm
  have hadd := signedAdd_spec rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) hndI
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.2.1, hv.2.1, hw.carry, hw.y])
    (sMid.basis rL.q) (ECDSAAdd.regValue (rL.x.take n) sMid.basis) (ECDSAAdd.regValue (rL.y.take n) sMid.basis)
    sMid mF ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcar_mid⟩
  have hsub := signedSub_spec rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1)) hndI
    (by rw [hv.1, hv.2.1, hw.x, hw.y]) (by rw [hv.2.2.1, hv.2.1, hw.carry, hw.y])
    (sMid.basis rL.q) (ECDSAAdd.regValue (rL.x.take n) sMid.basis)
    (signedWordValue (rL.y.take n).length (sMid.basis rL.q)
      (ECDSAAdd.regValue (rL.x.take n) sMid.basis) (ECDSAAdd.regValue (rL.y.take n) sMid.basis))
    sTog List.nil (by rw [hsTog_eq]; exact hadd.2)
  have hmsb_of_reg : ∀ (lo : List Wire) (top : Wire) (b1 b2 : BasisState),
      ECDSAAdd.regValue (lo ++ [top]) b1 = ECDSAAdd.regValue (lo ++ [top]) b2 → b1 top = b2 top := by
    intro lo top b1 b2 heq
    have h1 := regValue_lt lo b1
    have h2 := regValue_lt lo b2
    have htop : ∀ b : BasisState, ECDSAAdd.regValue [top] b = (b top).toNat := fun b => by
      cases hb : b top <;> simp [ECDSAAdd.regValue, hb]
    rw [regValue_append, regValue_append, htop, htop] at heq
    cases hb1 : b1 top <;> cases hb2 : b2 top <;>
      simp only [hb1, hb2, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at heq
    · rfl
    · omega
    · omega
    · rfl
  have hsTog_q : sTog.basis rL.q = !(sPre.basis rL.sx ^^ sPre.basis rL.sy) := by
    rw [hsTog_eq]; exact hadd.2.1.1.1.trans htog_pre_q
  have hsTog_sx : sTog.basis rL.sx = sPre.basis rL.sx := by
    have hrv : ECDSAAdd.regValue (rL.x.take n) sTog.basis = ECDSAAdd.regValue (rL.x.take n) sMid.basis := by
      rw [hsTog_eq]; exact hadd.2.1.1.2
    rw [hv.1] at hrv
    exact (hmsb_of_reg rL.xlo rL.sx sTog.basis sMid.basis hrv).trans htog_pre_sx
  have hsw_inv : ∀ (w : Nat) (Q : Bool) (X Y : Nat), X < 2 ^ w → Y < 2 ^ w →
      signedWordValue w (!Q) X (signedWordValue w Q X Y) = Y := by
    intro w Q X Y hX hY
    cases Q <;> simp only [signedWordValue, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · by_cases hlt : Y + X < 2 ^ w
      · rw [Nat.mod_eq_of_lt hlt, show Y + X + 2 ^ w - X = Y + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hY]
      · rw [show Y + X = (Y + X - 2 ^ w) + 2 ^ w by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : Y + X - 2 ^ w < 2 ^ w),
          show Y + X - 2 ^ w + 2 ^ w - X = Y by omega, Nat.mod_eq_of_lt hY]
    · by_cases hle : X ≤ Y
      · rw [show Y + 2 ^ w - X = (Y - X) + 2 ^ w by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : Y - X < 2 ^ w), show Y - X + X = Y by omega, Nat.mod_eq_of_lt hY]
      · rw [Nat.mod_eq_of_lt (by omega : Y + 2 ^ w - X < 2 ^ w),
          show Y + 2 ^ w - X + X = Y + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hY]
  have hu_sy : (!u.basis rL.sy) = sPre.basis rL.sy := by
    rw [← hsub_u]
    set bSub := (run (signedSub rL.q (rL.x.take n) (rL.y.take n) (rL.carry.take (n - 1))) List.nil sTog).basis
    have hrv : ECDSAAdd.regValue (rL.y.take n) bSub = ECDSAAdd.regValue (rL.y.take n) sMid.basis := by
      have h1 : ECDSAAdd.regValue (rL.y.take n) bSub =
          signedWordValue (rL.y.take n).length (!sMid.basis rL.q) (ECDSAAdd.regValue (rL.x.take n) sMid.basis)
            (signedWordValue (rL.y.take n).length (sMid.basis rL.q) (ECDSAAdd.regValue (rL.x.take n) sMid.basis) (ECDSAAdd.regValue (rL.y.take n) sMid.basis)) :=
        hsub.2.1.2
      rw [h1]
      exact hsw_inv _ _ _ _ (by rw [← (show (rL.x.take n).length = (rL.y.take n).length by rw [hv.1, hv.2.1, hw.x, hw.y])]; exact regValue_lt _ _) (regValue_lt _ _)
    rw [hv.2.1] at hrv
    exact (hmsb_of_reg rL.ylo rL.sy bSub sMid.basis hrv).trans htog_pre_sy
  rw [hI1_sx, hsTog_sx, hsTog_q]
  revert hu_sy
  generalize u.basis rL.sy = bu; generalize sPre.basis rL.sx = bx; generalize sPre.basis rL.sy = by_
  cases bu <;> cases bx <;> cases by_ <;> decide

end WR2ATwoStage

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

/-- Physical non-carry wires of `envTickLayout env460.toWidths base i` (`177 ≤ i < 439`) all have
    `isTickUsedLog i l = true`! -/
theorem envTickNonCarry_isTickUsedLog (i : Nat) (hi1 : 177 ≤ i) (hi2 : i < 439)
    (u : Wire) (hu : u ∈ envTickNonCarry (envTickLayout env460.toWidths base i)) :
    ∃ l < 1798, u = base l ∧ isTickUsedLog i l = true := by
  have hb := env460.toWidths.width_bounds i (by rw [env460_toWidths_S]; omega)
  have hpre_eq : env460.toWidths.preW i = env460StageWK i := by
    unfold EnvWidths.preW EnvWidths.stageW env460StageWK
    rw [if_neg (by omega), if_neg (by omega)]; rfl
  simp only [envTickNonCarry, envTickLayout, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
    List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | h | h
  · -- `previous = base (skywalkPoolPreviousId i) = base (i - 1)`
    refine ⟨i - 1, by omega, by simp [skywalkPoolPreviousId, show i ≠ 0 by omega], ?_⟩
    unfold isTickUsedLog isTickUsedLogW isLiveLogW; rw [← hpre_eq]
    simp [show 1 ≤ i - 1 by omega, show i - 1 < i + env460.toWidths.preW i by omega]
  · -- `history = base (1028 + i)`
    exact ⟨1028 + i, by omega, rfl, by simp [isTickUsedLog, isTickUsedLogW]⟩
  · -- `a0 = base i`
    refine ⟨i, by omega, rfl, ?_⟩
    unfold isTickUsedLog isTickUsedLogW isLiveLogW; rw [← hpre_eq]; simp [show 1 ≤ i by omega, show i < i + env460.toWidths.preW i by omega]
  · -- `b0 = base 770`
    refine ⟨770, by omega, rfl, ?_⟩
    unfold isTickUsedLog isTickUsedLogW isLiveLogW; rw [← hpre_eq]; simp [show 770 < 770 + env460.toWidths.preW i by omega]
  · -- `ext = base (i + preW i)`
    exact ⟨i + env460.toWidths.preW i, by omega, rfl, by simp [isTickUsedLog, isTickUsedLogW, hpre_eq]⟩
  · -- `ah = wireBlock base (i + 1) (preW i - 2) ++ [base (i + preW i - 1)]`
    rcases h with h | rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_range'_1] at hl
      refine ⟨l, by omega, rfl, ?_⟩
      unfold isTickUsedLog isTickUsedLogW isLiveLogW; rw [← hpre_eq]; simp [show 1 ≤ l by omega, show l < i + env460.toWidths.preW i by omega]
    · refine ⟨i + env460.toWidths.preW i - 1, by omega, rfl, ?_⟩
      unfold isTickUsedLog isTickUsedLogW isLiveLogW; rw [← hpre_eq]; simp [show 1 ≤ i + env460.toWidths.preW i - 1 by omega, show i + env460.toWidths.preW i - 1 < i + env460.toWidths.preW i by omega]
  · -- `bh = wireBlock base 771 (preW i - 2) ++ [base (770 + preW i - 1)]`
    rcases h with h | rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      simp only [List.mem_range'_1] at hl
      refine ⟨l, by omega, rfl, ?_⟩
      unfold isTickUsedLog isTickUsedLogW isLiveLogW; rw [← hpre_eq]; simp [show 770 ≤ l by omega, show l < 770 + env460.toWidths.preW i by omega]
    · refine ⟨770 + env460.toWidths.preW i - 1, by omega, rfl, ?_⟩
      have h7a : 770 ≤ 770 + env460.toWidths.preW i - 1 := by omega
      have h7b : 770 + env460.toWidths.preW i - 1 < 770 + env460.toWidths.preW i := by omega
      simp only [isTickUsedLog, isTickUsedLogW, isLiveLogW, ← hpre_eq, h7a, h7b, decide_true, Bool.and_true, Bool.true_or, Bool.or_true]

/-- Physical wires of `packAfter1 base i` / `decodeBefore1 base i` (`177 ≤ i < 439`) all have
    `isLiveLog i l = true` (hence disjoint from `pmRK (pmPhase i)`)! -/
theorem packAfter1_isLiveLog (i : Nat) (hi1 : 177 ≤ i) (hi2 : i < 439) (hdue : packDue1 i = true)
    (r : Fin 10) :
    let l := History5.historyId (i - 5) r
    l < 1798 ∧ isLiveLog i l = true := by
  have hi_mod : i % 5 = 1 := (packDue1_true i hdue).2
  have hr := r.isLt
  refine ⟨by unfold History5.historyId; split_ifs <;> omega, ?_⟩
  unfold isLiveLog isLiveLogW History5.historyId
  split_ifs with hev
  · have h1 : 1 ≤ i - 5 + r.val / 2 := by omega
    have h2 : i - 5 + r.val / 2 < i + env460StageWK i := by omega
    simp [h1, h2]
  · have h1 : 1029 ≤ 1028 + (i - 5) + r.val / 2 := by omega
    have h2 : 1028 + (i - 5) + r.val / 2 < 1028 + i := by omega
    have h3 : ¬(5 * ((1028 + (i - 5) + r.val / 2 - 1029) / 5) + 6 < i) := by omega
    simp [h1, h2, h3]

end WR2ATwoStage

namespace WR2ATwoStage
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Frontier.W ECDSAAdd.Frontier.W.ReverseCarry

private theorem inPool1065K_prev_range :
    (List.range' 176 262).all (fun l => inPool1065K (sig2FK l)) = true := by decide

theorem envTickNonCarry_phys_ok (i : Nat) (hi : i ∈ List.range' 177 262) :
    (∀ u ∈ envTickNonCarry (envTickLayout env460.toWidths base i),
      sig2F (OB5.sig i u) ∈ pool1065 ∧ sig2F (OB5.sig i u) ∉ (pmRK (pmPhase i)).map base) ∧
    (∀ w ∈ (carryPhysK i).map base, ∀ u ∈ envTickNonCarry (envTickLayout env460.toWidths base i),
      w ≠ sig2F (OB5.sig i u)) := by
  have hb : 177 ≤ i ∧ i < 439 := by simpa [List.mem_range'_1] using hi
  have h511 : i ≤ 511 := by omega
  have hph : pmPhase i < 4 := by unfold pmPhase; split_ifs <;> omega
  have hft := freeTickK_props i hi
  have hlf := (layout_cert_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi).1
  have hex := layout_extra_facts.2.2.2.2.2.2.2.2.2.2.2 i hi
  have hpre_eq : env460.toWidths.preW i = env460StageWK i := by
    unfold EnvWidths.preW EnvWidths.stageW env460StageWK
    rw [if_neg (by omega), if_neg (by omega)]; rfl
  have h_in_pool : ∀ u ∈ envTickNonCarry (envTickLayout env460.toWidths base i),
      ∃ l < 1798, u = base l ∧ isTickUsedLog i l = true ∧ inPool1065K (sig2FK (ob5SigK i l)) = true := by
    intro u hu
    obtain ⟨l, hlt, rfl, htu⟩ := envTickNonCarry_isTickUsedLog i hb.1 hb.2 u hu
    refine ⟨l, hlt, rfl, htu, ?_⟩
    simp only [envTickNonCarry, envTickLayout, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
      List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hu
    have hwb := env460.toWidths.width_bounds i (by rw [env460_toWidths_S]; omega)
    rcases hu with h | h | h | h | h | h | h
    · have hl : l = i - 1 := by
        have h1 := MappedCompressed.base_injective h
        simpa [skywalkPoolPreviousId, show i ≠ 0 by omega] using h1
      rw [hl]
      have hob : ob5SigK i (i - 1) = i - 1 := by unfold ob5SigK; rw [if_neg (by omega)]
      rw [hob]
      exact List.all_eq_true.mp inPool1065K_prev_range (i - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · have hl : l = 1028 + i := MappedCompressed.base_injective h
      rw [hl]; exact hex.2.2.2.1
    · have hl : l = i := MappedCompressed.base_injective h
      rw [hl]; exact hex.1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · have hl : l = 770 := MappedCompressed.base_injective h
      rw [hl]; exact hex.2.1 770 (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · have hl : l = i + env460StageWK i := by rw [← hpre_eq]; exact MappedCompressed.base_injective h
      rw [hl]; exact hex.1 (i + env460StageWK i) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · rcases h with h | h
      · obtain ⟨l', hl', he⟩ := List.mem_map.mp h
        have hl : l = l' := (MappedCompressed.base_injective he).symm
        simp only [List.mem_range'_1] at hl'
        rw [hl]; exact hex.1 l' (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · have hl : l = i + env460StageWK i - 1 := by rw [← hpre_eq]; exact MappedCompressed.base_injective h
        rw [hl]; exact hex.1 (i + env460StageWK i - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    · rcases h with h | h
      · obtain ⟨l', hl', he⟩ := List.mem_map.mp h
        have hl : l = l' := (MappedCompressed.base_injective he).symm
        simp only [List.mem_range'_1] at hl'
        rw [hl]; exact hex.2.1 l' (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · have hl : l = 770 + env460StageWK i - 1 := by rw [← hpre_eq]; exact MappedCompressed.base_injective h
        rw [hl]; exact hex.2.1 (770 + env460StageWK i - 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have hinv_k (l : Nat) : ob5SigK i (sig2FK (sig2FK (ob5SigK i l))) = l := by
    have h1 : OB5.sig i (sig2F (sig2F (OB5.sig i (base l)))) = base l := by
      rw [sig2F_invol, OB5.sig_invol i h511]
    rw [ob5_sig_base_eq i l h511, sig2F_base, sig2F_base, ob5_sig_base_eq i _ h511] at h1
    exact MappedCompressed.base_injective h1
  refine ⟨fun u hu => ?_, fun w hw u hu heq => ?_⟩
  · obtain ⟨l, _, rfl, htu, hpool⟩ := h_in_pool u hu
    rw [ob5_sig_base_eq i l h511, sig2F_base]
    refine ⟨List.mem_map.mpr ⟨_, (mem_pool1065K_iff _).mpr hpool, rfl⟩, fun hm => ?_⟩
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    have hkeq := MappedCompressed.base_injective he
    have h0 := (hlf k hk).1
    rw [hkeq, hinv_k l, htu] at h0; cases h0
  · obtain ⟨l, _, rfl, htu, _⟩ := h_in_pool u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    rw [ob5_sig_base_eq i l h511, sig2F_base] at heq
    have hkeq := MappedCompressed.base_injective heq
    have h0 := (hft.2 k hk).2.2
    rw [hkeq, hinv_k l, htu] at h0; cases h0

end WR2ATwoStage

end
end ShorECDLP.Entrant.PMFusedWalk
