import ShorECDLP.Submission.Entrant.SkyMathR9

set_option Elab.async false

namespace ShorECDLP.Entrant.SkywalkTail485
open ECDSAAdd ECDSAAdd.SkywalkNat
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 7: Round-2 Global V2 (`M`-Split, Hyperbolic ODD, Smart Global `B+C`, Global `R2`) -/

def d_TWELFTH_r10 : DyadicHi := ⟨2863311531, -35⟩
private theorem d_TWELFTH_r10_eq : DyadicHi.ofRat 1 12 = d_TWELFTH_r10 := by decide
private theorem d_TWELFTH_r10_ge_rat : (1 : ℝ) / (12 : ℝ) ≤ d_TWELFTH_r10.toReal := by
  rw [← d_TWELFTH_r10_eq]; simpa using DyadicHi.ofRat_sound 1 12 (by decide)

def d_SIXTH_r10 : DyadicHi := ⟨2863311531, -34⟩
private theorem d_SIXTH_r10_eq : DyadicHi.ofRat 1 6 = d_SIXTH_r10 := by decide
private theorem d_SIXTH_r10_ge_rat : (1 : ℝ) / (6 : ℝ) ≤ d_SIXTH_r10.toReal := by
  rw [← d_SIXTH_r10_eq]; simpa using DyadicHi.ofRat_sound 1 6 (by decide)

private theorem boostERat_le2 (k : Nat) : (boostERat k).1 ≤ 2 * (boostERat k).2 := by
  unfold boostERat; split_ifs <;> decide

private theorem sum_range_two_k_plus_1 (n : Nat) :
    (∑ k ∈ Finset.range n, (2 * k + 1 : Nat)) = n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_range_two_k (n : Nat) :
    (∑ k ∈ Finset.range n, (2 * k : Nat)) ≤ n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith

private theorem sum_range_four_k_plus_2 (n : Nat) :
    (∑ k ∈ Finset.range n, (4 * k + 2 : Nat)) = 2 * n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Fiber bound `≤ 2` per state `(u_j, v_j)` when `p < 4 * u_j * v_j`. -/
private theorem r2_big_fiber_card_le_two (j : Nat) (hj1 : 1 ≤ j)
    (U : Finset (Nat × Nat)) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
       (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U) :
    (S.card : ℝ) ≤ 2 * (U.card : ℝ) := by
  let fU : Nat → Nat × Nat := fun x =>
    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
  have hcovU : S ⊆ U.biUnion (fun uv => S.filter (fun x => fU x = uv)) := by
    intro x hx; exact Finset.mem_biUnion.mpr ⟨fU x, (hS x hx).2.2.2.2, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hsumU : (S.card : ℝ) ≤ ∑ uv ∈ U, ((S.filter (fun x => fU x = uv)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcovU).trans Finset.card_biUnion_le
  have hper : ∀ uv ∈ U, ((S.filter (fun x => fU x = uv)).card : ℝ) ≤ 2 := by
    intro uv _
    set F := S.filter (fun x => fU x = uv)
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0S := (Finset.mem_filter.mp hx0).1
      have hfx0 : fU x0 = uv := (Finset.mem_filter.mp hx0).2
      have hf0 := hS x0 hx0S
      obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp hf0.1
      have hval0 := SkywalkNat.iter_valid j (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
      have hst0 : SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p) = ⟨uv.1, uv.2⟩ :=
        SkywalkNat.State.ext (congrArg Prod.fst hfx0) (congrArg Prod.snd hfx0)
      have hu_pos : 0 < uv.1 := by rw [← hfx0]; exact hf0.2.2.1
      have hv_pos : 0 < uv.2 := by rw [← hfx0]; exact hval0.1
      have hv_odd : uv.2 % 2 = 1 := by rw [← hfx0]; exact hval0.2.1
      have hcop : uv.1.Coprime uv.2 := by
        have hg := hval0.2.2.trans (canonical_coprime_p hx0_0 hx0_p); rw [hst0] at hg; exact hg
      have hbig : ECDSAAdd.p < 4 * (uv.1 * uv.2) := by rw [← hfx0]; exact hf0.2.2.2.1
      have hcard := backward_state_fiber_card_sharp F
        (fun x hx => Finset.mem_Ioo.mp (hS x (Finset.mem_filter.mp hx).1).1)
        ⟨1, fun x hx => (hS x (Finset.mem_filter.mp hx).1).2.1⟩
        j uv.1 uv.2 hu_pos hv_pos hv_odd hcop
        (fun x hx => by
          have hxf := hS x (Finset.mem_filter.mp hx).1
          obtain ⟨hx0', hxp'⟩ := Finset.mem_Ioo.mp hxf.1
          have hfx : fU x = uv := (Finset.mem_filter.mp hx).2
          have hst : SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p) = ⟨uv.1, uv.2⟩ :=
            SkywalkNat.State.ext (congrArg Prod.fst hfx) (congrArg Prod.snd hfx)
          have hC := odd_trace_C_pos_even hx0' hxp' hxf.2.1 hj1
          exact ⟨hst, hC.2.1, hC.2.2⟩)
      have hdiv1 : ECDSAAdd.p / (2 * uv.1 * uv.2) ≤ 1 := by
        have hlt : ECDSAAdd.p < (2 * uv.1 * uv.2) * 2 := by linarith
        have := Nat.div_lt_of_lt_mul hlt; omega
      exact_mod_cast (hcard.trans (by omega : ECDSAAdd.p / (2 * uv.1 * uv.2) + 1 ≤ 2))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; norm_num
  have htot := hsumU.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at htot
  exact htot

/-- Direct Triangle `S_lo` bound for `R2_big` (`u_j + v_j < 2^mc`, `2 ≤ mc`, `1 ≤ cong`). -/
private theorem r2_big_tri_lo_bound (is_O : Bool) (j mc cong : Nat)
    (hj1 : 1 ≤ j) (hmc : 2 ≤ mc) (hc : 1 ≤ cong) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ mc ∧
      (if is_O then
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (2 ^ cong : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                             ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ cong ∣ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u)) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((if is_O then (1 / 6 : ℝ) else (1 / 12 : ℝ)) * (2 : ℝ) ^ ((2 * mc : Int) - 256 - (cong : Int)) +
       (2 : ℝ) ^ ((mc : Int) - 256)) := by
  have h2mc1 : 2 ^ mc = 2 * 2 ^ (mc - 1) := by rw [← pow_succ']; congr 1; omega
  have h2mc2 : 2 ^ mc = 4 * 2 ^ (mc - 2) := by
    have : 2 ^ mc = 2 ^ 2 * 2 ^ (mc - 2) := by rw [← pow_add]; congr 1; omega
    simpa using this
  have hpow256_mc : (2 : ℝ) ^ 256 * (2 : ℝ) ^ ((mc : Int) - 256) = (2 : ℝ) ^ mc := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_ofNat]; field_simp
  have hpow256_2mc : (2 : ℝ) ^ 256 * (2 : ℝ) ^ ((2 * mc : Int) - 256 - (cong : Int)) =
      (2 : ℝ) ^ (2 * mc) / (2 : ℝ) ^ cong := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
        show (2 * mc : Int) = ((2 * mc : Nat) : Int) by push_cast; ring,
        zpow_natCast, zpow_ofNat, zpow_natCast]; field_simp
  cases is_O
  · simp only [Bool.false_eq_true, ↓reduceIte] at hS ⊢
    let U : Finset (Nat × Nat) := (Finset.range (2 ^ (mc - 1))).biUnion (fun k =>
      let s := 2 * k + 1
      ((Finset.Icc ((s + 2) / 3) (s / 2)).filter (fun u => 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
    have hfib := r2_big_fiber_card_le_two j hj1 U S (fun x hx => by
      have hf := hS x hx
      have hval := SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
      have huev : u % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp ((dvd_pow_self 2 (by omega)).trans hf.2.2.2.2.2.2.2)
      have hsodd : (u + v) % 2 = 1 := by have := hval.2.1; omega
      have hbal := hf.2.2.2.2.1
      have hlt := hf.2.2.2.2.2.2.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, Finset.mem_biUnion.mpr ⟨(u + v) / 2, Finset.mem_range.mpr (by omega), ?_⟩⟩
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hf.2.2.2.2.2.2.2⟩, ?_⟩
      · unfold inBal at hbal; omega
      · omega
      · exact Prod.ext rfl (by dsimp only; omega))
    have hUcard : (U.card : ℝ) ≤ (2 : ℝ) ^ (2 * mc) / (24 * (2 : ℝ) ^ cong) + (2 : ℝ) ^ (mc - 1) := by
      have h1 : (U.card : ℝ) ≤ ∑ k ∈ Finset.range (2 ^ (mc - 1)),
          ((((Finset.Icc (((2 * k + 1) + 2) / 3) ((2 * k + 1) / 2)).filter (fun u => 2 ^ cong ∣ u)).image
            (fun u => (u, (2 * k + 1) - u))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hper : ∀ k ∈ Finset.range (2 ^ (mc - 1)),
          ((((Finset.Icc (((2 * k + 1) + 2) / 3) ((2 * k + 1) / 2)).filter (fun u => 2 ^ cong ∣ u)).image
            (fun u => (u, (2 * k + 1) - u))).card : ℝ) ≤
            ((2 * k + 1 : Nat) : ℝ) / (6 * (2 : ℝ) ^ cong) + 1 := by
        intro k _
        have him : ((((Finset.Icc (((2 * k + 1) + 2) / 3) ((2 * k + 1) / 2)).filter (fun u => 2 ^ cong ∣ u)).image
            (fun u => (u, (2 * k + 1) - u))).card : ℝ) ≤
            (((Finset.Icc (((2 * k + 1) + 2) / 3) ((2 * k + 1) / 2)).filter (fun u => 2 ^ cong ∣ u)).card : ℝ) := by
          exact_mod_cast Finset.card_image_le
        have hc0 := card_Icc_dvd_le (((2 * k + 1) + 2) / 3) ((2 * k + 1) / 2) (2 ^ cong) (Nat.two_pow_pos cong)
        have hw : ((((2 * k + 1) / 2 - ((2 * k + 1) + 2) / 3 : Nat) : ℝ)) ≤ ((2 * k + 1 : Nat) : ℝ) / 6 := by
          have hnat : 6 * ((2 * k + 1) / 2 - ((2 * k + 1) + 2) / 3) ≤ 2 * k + 1 := by omega
          have hR : (6 : ℝ) * (((2 * k + 1) / 2 - ((2 * k + 1) + 2) / 3 : Nat) : ℝ) ≤ ((2 * k + 1 : Nat) : ℝ) := by exact_mod_cast hnat
          linarith
        have h2c : (0 : ℝ) < (2 : ℝ) ^ cong := by positivity
        have hdiv := div_le_div_of_nonneg_right hw h2c.le
        simp only [Nat.cast_pow, Nat.cast_ofNat] at hc0
        rw [div_div] at hdiv; linarith
      have h2 := h1.trans (Finset.sum_le_sum hper)
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
      have hsumN : (∑ k ∈ Finset.range (2 ^ (mc - 1)), ((2 * k + 1 : Nat) : ℝ)) = ((2 ^ (mc - 1) * 2 ^ (mc - 1) : Nat) : ℝ) := by
        rw [← Nat.cast_sum, sum_range_two_k_plus_1]
      have hsq : ((2 ^ (mc - 1) * 2 ^ (mc - 1) : Nat) : ℝ) = (2 : ℝ) ^ (2 * mc) / 4 := by
        have hnat : 4 * (2 ^ (mc - 1) * 2 ^ (mc - 1)) = 2 ^ (2 * mc) := by
          rw [show (4 : Nat) = 2 * 2 from rfl, show 2 * 2 * (2 ^ (mc - 1) * 2 ^ (mc - 1)) = (2 * 2 ^ (mc - 1)) * (2 * 2 ^ (mc - 1)) by ring,
              ← h2mc1, ← pow_add, show mc + mc = 2 * mc by ring]
        have hR : (4 : ℝ) * ((2 ^ (mc - 1) * 2 ^ (mc - 1) : Nat) : ℝ) = (2 : ℝ) ^ (2 * mc) := by exact_mod_cast hnat
        linarith
      rw [hsumN, hsq] at h2
      refine h2.trans_eq ?_; push_cast; ring
    have h2mc1_R : (2 : ℝ) * (2 : ℝ) ^ (mc - 1) = (2 : ℝ) ^ mc := by exact_mod_cast h2mc1.symm
    calc (S.card : ℝ) ≤ 2 * (U.card : ℝ) := hfib
      _ ≤ 2 * ((2 : ℝ) ^ (2 * mc) / (24 * (2 : ℝ) ^ cong) + (2 : ℝ) ^ (mc - 1)) := by linarith
      _ = (1 / 12 : ℝ) * ((2 : ℝ) ^ (2 * mc) / (2 : ℝ) ^ cong) + (2 : ℝ) ^ mc := by rw [mul_add, h2mc1_R]; ring
      _ = (2 : ℝ) ^ 256 * ((1 / 12 : ℝ) * (2 : ℝ) ^ ((2 * mc : Int) - 256 - (cong : Int)) + (2 : ℝ) ^ ((mc : Int) - 256)) := by
          rw [mul_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ 256) (1 / 12 : ℝ), mul_assoc, hpow256_2mc, hpow256_mc]
  · simp only [↓reduceIte] at hS ⊢
    by_cases hc1 : cong = 1
    · subst hc1
      let U : Finset (Nat × Nat) := (Finset.range (2 ^ (mc - 1))).biUnion (fun k =>
        let s := 2 * k
        ((Finset.Icc ((s + 2) / 3) (2 * s / 3)).filter (fun u => u % 2 = 1)).image (fun u => (u, s - u)))
      have hfib := r2_big_fiber_card_le_two j hj1 U S (fun x hx => by
        have hf := hS x hx
        have hval := SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
        set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
        set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
        have hsev : (u + v) % 2 = 0 := by have := hval.2.1; have := hf.2.2.2.2.2.2.1; omega
        have hbal := hf.2.2.2.2.1
        refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, Finset.mem_biUnion.mpr ⟨(u + v) / 2, Finset.mem_range.mpr (by omega), ?_⟩⟩
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hf.2.2.2.2.2.2.1⟩, ?_⟩
        · unfold inBal at hbal; omega
        · unfold inBal at hbal; omega
        · exact Prod.ext rfl (by dsimp only; omega))
      have hUcard : (U.card : ℝ) ≤ (2 : ℝ) ^ (2 * mc) / 24 + (2 : ℝ) ^ (mc - 1) := by
        have h1 : (U.card : ℝ) ≤ ∑ k ∈ Finset.range (2 ^ (mc - 1)),
            ((((Finset.Icc (((2 * k) + 2) / 3) (2 * (2 * k) / 3)).filter (fun u => u % 2 = 1)).image
              (fun u => (u, (2 * k) - u))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hper : ∀ k ∈ Finset.range (2 ^ (mc - 1)),
            ((((Finset.Icc (((2 * k) + 2) / 3) (2 * (2 * k) / 3)).filter (fun u => u % 2 = 1)).image
              (fun u => (u, (2 * k) - u))).card : ℝ) ≤ ((2 * k : Nat) : ℝ) / 6 + 1 := by
          intro k _
          have him : ((((Finset.Icc (((2 * k) + 2) / 3) (2 * (2 * k) / 3)).filter (fun u => u % 2 = 1)).image
              (fun u => (u, (2 * k) - u))).card : ℝ) ≤
              (((Finset.Icc (((2 * k) + 2) / 3) (2 * (2 * k) / 3)).filter (fun u => u % 2 = 1)).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          have hc0 := card_Icc_mod_le (((2 * k) + 2) / 3) (2 * (2 * k) / 3) 2 1 (by decide)
          have hw : ((((2 * (2 * k) / 3 - ((2 * k) + 2) / 3 : Nat) : ℝ))) ≤ ((2 * k : Nat) : ℝ) / 3 := by
            have hnat : 3 * (2 * (2 * k) / 3 - ((2 * k) + 2) / 3) ≤ 2 * k := by omega
            have hR : (3 : ℝ) * (((2 * (2 * k) / 3 - ((2 * k) + 2) / 3 : Nat) : ℝ)) ≤ ((2 * k : Nat) : ℝ) := by exact_mod_cast hnat
            linarith
          simp only [Nat.cast_ofNat] at hc0; linarith
        have h2 := h1.trans (Finset.sum_le_sum hper)
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
        have hsumN : (∑ k ∈ Finset.range (2 ^ (mc - 1)), ((2 * k : Nat) : ℝ)) ≤ ((2 ^ (mc - 1) * 2 ^ (mc - 1) : Nat) : ℝ) := by
          rw [← Nat.cast_sum]; exact_mod_cast sum_range_two_k (2 ^ (mc - 1))
        have hsq : ((2 ^ (mc - 1) * 2 ^ (mc - 1) : Nat) : ℝ) = (2 : ℝ) ^ (2 * mc) / 4 := by
          have hnat : 4 * (2 ^ (mc - 1) * 2 ^ (mc - 1)) = 2 ^ (2 * mc) := by
            rw [show (4 : Nat) = 2 * 2 from rfl, show 2 * 2 * (2 ^ (mc - 1) * 2 ^ (mc - 1)) = (2 * 2 ^ (mc - 1)) * (2 * 2 ^ (mc - 1)) by ring,
                ← h2mc1, ← pow_add, show mc + mc = 2 * mc by ring]
          have hR : (4 : ℝ) * ((2 ^ (mc - 1) * 2 ^ (mc - 1) : Nat) : ℝ) = (2 : ℝ) ^ (2 * mc) := by exact_mod_cast hnat
          linarith
        have hdiv := div_le_div_of_nonneg_right (hsumN.trans_eq hsq) (by norm_num : (0 : ℝ) ≤ 6)
        have h2' : (U.card : ℝ) ≤ ((2 : ℝ) ^ (2 * mc) / 4) / 6 + ((2 ^ (mc - 1) : Nat) : ℝ) := by linarith
        push_cast at h2'; linarith
      have h2mc1_R : (2 : ℝ) * (2 : ℝ) ^ (mc - 1) = (2 : ℝ) ^ mc := by exact_mod_cast h2mc1.symm
      calc (S.card : ℝ) ≤ 2 * (U.card : ℝ) := hfib
        _ ≤ 2 * ((2 : ℝ) ^ (2 * mc) / 24 + (2 : ℝ) ^ (mc - 1)) := by linarith
        _ = (1 / 6 : ℝ) * ((2 : ℝ) ^ (2 * mc) / (2 : ℝ) ^ (1 : Nat)) + (2 : ℝ) ^ mc := by rw [mul_add, h2mc1_R]; ring
        _ = (2 : ℝ) ^ 256 * ((1 / 6 : ℝ) * (2 : ℝ) ^ ((2 * mc : Int) - 256 - ((1 : Nat) : Int)) + (2 : ℝ) ^ ((mc : Int) - 256)) := by
            rw [mul_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ 256) (1 / 6 : ℝ), mul_assoc, hpow256_2mc, hpow256_mc]
    · have hc2 : 2 ≤ cong := by omega
      let M := 2 ^ (cong - 1)
      let U : Finset (Nat × Nat) := (Finset.range (2 ^ (mc - 2))).biUnion (fun k =>
        let s := 4 * k + 2
        ((Finset.Icc ((s + 2) / 3) (2 * s / 3)).filter (fun u => u % M = (s / 2) % M)).image (fun u => (u, s - u)))
      have hfib := r2_big_fiber_card_le_two j hj1 U S (fun x hx => by
        have hf := hS x hx
        have hval := SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
        set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
        set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
        have huodd := hf.2.2.2.2.2.2.1
        have hvodd := hval.2.1
        obtain ⟨q, hq⟩ := hf.2.2.2.2.2.2.2
        have h4d : (4 : Int) ∣ ((u : Int) - (v : Int)) := by
          have h2c : (4 : Int) ∣ (2 ^ cong : Int) := by
            have : 4 ∣ 2 ^ cong := by
              rw [show (4 : Nat) = 2 ^ 2 from rfl]; exact Nat.pow_dvd_pow 2 hc2
            exact_mod_cast this
          exact dvd_trans h2c ⟨q, hq⟩
        have hs4 : (u + v) % 4 = 2 := by obtain ⟨r, hr⟩ := h4d; omega
        have hpow : (2 ^ cong : Int) = 2 * (M : Int) := by
          have : 2 ^ cong = 2 * M := by dsimp only [M]; rw [← pow_succ']; congr 1; omega
          exact_mod_cast this
        have hdiv : (M : Int) ∣ ((u : Int) - (((u + v) / 2 : Nat) : Int)) := by
          refine ⟨q, ?_⟩
          have h2m : (u : Int) - (v : Int) = 2 * ((u : Int) - (((u + v) / 2 : Nat) : Int)) := by omega
          rw [hpow] at hq; linarith
        have hmod : u % M = ((u + v) / 2) % M := by
          have hmodI : (u : Int) % (M : Int) = (((u + v) / 2 : Nat) : Int) % (M : Int) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
          exact_mod_cast hmodI
        have hbal := hf.2.2.2.2.1
        refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, Finset.mem_biUnion.mpr ⟨(u + v) / 4, Finset.mem_range.mpr (by omega), ?_⟩⟩
        have hseq : 4 * ((u + v) / 4) + 2 = u + v := by omega
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [hseq]; unfold inBal at hbal; omega
        · rw [hseq]; unfold inBal at hbal; omega
        · rw [hseq]; exact hmod
        · rw [hseq]; exact Prod.ext rfl (by dsimp only; omega))
      have hUcard : (U.card : ℝ) ≤ (2 : ℝ) ^ (2 * mc) / (12 * (2 : ℝ) ^ cong) + (2 : ℝ) ^ (mc - 2) := by
        have h1 : (U.card : ℝ) ≤ ∑ k ∈ Finset.range (2 ^ (mc - 2)),
            ((((Finset.Icc (((4 * k + 2) + 2) / 3) (2 * (4 * k + 2) / 3)).filter (fun u => u % M = ((4 * k + 2) / 2) % M)).image
              (fun u => (u, (4 * k + 2) - u))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have hMpos : 0 < M := Nat.two_pow_pos _
        have hper : ∀ k ∈ Finset.range (2 ^ (mc - 2)),
            ((((Finset.Icc (((4 * k + 2) + 2) / 3) (2 * (4 * k + 2) / 3)).filter (fun u => u % M = ((4 * k + 2) / 2) % M)).image
              (fun u => (u, (4 * k + 2) - u))).card : ℝ) ≤
              ((4 * k + 2 : Nat) : ℝ) / (3 * (M : ℝ)) + 1 := by
          intro k _
          have him : ((((Finset.Icc (((4 * k + 2) + 2) / 3) (2 * (4 * k + 2) / 3)).filter (fun u => u % M = ((4 * k + 2) / 2) % M)).image
              (fun u => (u, (4 * k + 2) - u))).card : ℝ) ≤
              (((Finset.Icc (((4 * k + 2) + 2) / 3) (2 * (4 * k + 2) / 3)).filter (fun u => u % M = ((4 * k + 2) / 2) % M)).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
          have hc0 := card_Icc_mod_le (((4 * k + 2) + 2) / 3) (2 * (4 * k + 2) / 3) M (((4 * k + 2) / 2) % M) hMpos
          have hw : ((((2 * (4 * k + 2) / 3 - ((4 * k + 2) + 2) / 3 : Nat) : ℝ))) ≤ ((4 * k + 2 : Nat) : ℝ) / 3 := by
            have hnat : 3 * (2 * (4 * k + 2) / 3 - ((4 * k + 2) + 2) / 3) ≤ 4 * k + 2 := by omega
            have hR : (3 : ℝ) * (((2 * (4 * k + 2) / 3 - ((4 * k + 2) + 2) / 3 : Nat) : ℝ)) ≤ ((4 * k + 2 : Nat) : ℝ) := by exact_mod_cast hnat
            linarith
          have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
          have hdiv := div_le_div_of_nonneg_right hw hMR.le
          rw [div_div] at hdiv; linarith
        have h2 := h1.trans (Finset.sum_le_sum hper)
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
        have hsumN : (∑ k ∈ Finset.range (2 ^ (mc - 2)), ((4 * k + 2 : Nat) : ℝ)) = ((2 * 2 ^ (mc - 2) * 2 ^ (mc - 2) : Nat) : ℝ) := by
          rw [← Nat.cast_sum, sum_range_four_k_plus_2]
        have hsq : ((2 * 2 ^ (mc - 2) * 2 ^ (mc - 2) : Nat) : ℝ) = (2 : ℝ) ^ (2 * mc) / 8 := by
          have hnat : 8 * (2 * 2 ^ (mc - 2) * 2 ^ (mc - 2)) = 2 ^ (2 * mc) := by
            rw [show 8 * (2 * 2 ^ (mc - 2) * 2 ^ (mc - 2)) = (4 * 2 ^ (mc - 2)) * (4 * 2 ^ (mc - 2)) by ring,
                ← h2mc2, ← pow_add, show mc + mc = 2 * mc by ring]
          have hR : (8 : ℝ) * ((2 * 2 ^ (mc - 2) * 2 ^ (mc - 2) : Nat) : ℝ) = (2 : ℝ) ^ (2 * mc) := by exact_mod_cast hnat
          linarith
        have h2M : (2 : ℝ) * (M : ℝ) = (2 : ℝ) ^ cong := by
          have : 2 * M = 2 ^ cong := by dsimp only [M]; rw [← pow_succ']; congr 1; omega
          exact_mod_cast this
        rw [hsumN, hsq] at h2
        refine h2.trans_eq ?_
        have hMR0 : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hMpos).ne'
        push_cast; rw [← h2M]; field_simp; ring
      have h2mc2_le : (2 : ℝ) * (2 : ℝ) ^ (mc - 2) ≤ (2 : ℝ) ^ mc := by
        have : 2 * 2 ^ (mc - 2) ≤ 2 ^ mc := by omega
        exact_mod_cast this
      have hdiv_eq : 2 * ((2 : ℝ) ^ (2 * mc) / (12 * (2 : ℝ) ^ cong)) = (1 / 6 : ℝ) * ((2 : ℝ) ^ (2 * mc) / (2 : ℝ) ^ cong) := by ring
      calc (S.card : ℝ) ≤ 2 * (U.card : ℝ) := hfib
        _ ≤ 2 * ((2 : ℝ) ^ (2 * mc) / (12 * (2 : ℝ) ^ cong) + (2 : ℝ) ^ (mc - 2)) := by linarith
        _ ≤ (1 / 6 : ℝ) * ((2 : ℝ) ^ (2 * mc) / (2 : ℝ) ^ cong) + (2 : ℝ) ^ mc := by rw [mul_add, hdiv_eq]; linarith
        _ = (2 : ℝ) ^ 256 * ((1 / 6 : ℝ) * (2 : ℝ) ^ ((2 * mc : Int) - 256 - (cong : Int)) + (2 : ℝ) ^ ((mc : Int) - 256)) := by
            rw [mul_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ 256) (1 / 6 : ℝ), mul_assoc, hpow256_2mc, hpow256_mc]

/-- Hyperbolic ODD `r_pre = 0` product bound: `|u_j - v_j| * min(u_j, v_j) < 2^(255 + t - j)`. -/
private theorem r2_hyper_rpre0_O {m j x : Nat} (hj1 : 1 ≤ j) (hjt : j < 1 + m)
    (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) (hxodd : x % 2 = 1)
    (halive : 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hnS1 : x ∉ S1_tilde_R10 m)
    (huodd : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
    (hne : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ≠
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
    (hc1 : ∀ k ≤ 1 + m - (j + 1),
      inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
           (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v) :
    Int.natAbs (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) *
    min (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (255 + (1 + m) - j) := by
  set t := 1 + m
  have hval := SkywalkNat.iter_valid (j + 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have hval_j := SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_j1 : 0 < (SkywalkNat.step^[t - (j + 1)] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply, show t - (j + 1) + (j + 1) = t by omega]; exact halive
  obtain ⟨_, hu_eq, hv_eq⟩ := iter_C1_allE _ (t - (j + 1)) hval.1 hval.2.1 halive_j1 hc1
  rw [← Function.iterate_add_apply, show t - (j + 1) + (j + 1) = t by omega] at hu_eq hv_eq
  have halive_j : 0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u :=
    iter_alive_of_u_ne_zero _ (by omega : j ≤ t) (Nat.ne_of_gt halive)
  set zj := SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)
  have hst : SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p) = SkywalkNat.step zj :=
    Function.iterate_succ_apply' SkywalkNat.step j _
  have hstep_u : 2 * (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u = Int.natAbs ((zj.u : Int) - (zj.v : Int)) ∧
                 (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).v = min zj.u zj.v := by
    rw [hst]; unfold SkywalkNat.step
    rw [if_neg (Nat.ne_of_gt halive_j), if_neg (by omega : ¬ zj.u % 2 = 0)]
    have hvodd : zj.v % 2 = 1 := hval_j.2.1
    split_ifs with hge
    · dsimp only; rw [min_eq_right hge]; constructor <;> omega
    · dsimp only; rw [min_eq_left (by omega)]; constructor <;> omega
  have h4t := (not_S1_uv_le_quarter_p hx0 hxp hxodd halive hnS1).2
  have hprod : Int.natAbs ((zj.u : Int) - (zj.v : Int)) * min zj.u zj.v =
      2 ^ (t - j) * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                     (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) := by
    rw [← hstep_u.1, ← hstep_u.2, ← hu_eq, ← hv_eq]
    have h2p : 2 * 2 ^ (t - (j + 1)) = 2 ^ (t - j) := by rw [← pow_succ']; congr 1; omega
    calc 2 * (2 ^ (t - (j + 1)) * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u) *
           (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
        = (2 * 2 ^ (t - (j + 1))) * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) := by ring
      _ = _ := by rw [h2p]
  have h8lt : 8 * (Int.natAbs ((zj.u : Int) - (zj.v : Int)) * min zj.u zj.v) < 8 * 2 ^ (255 + t - j) := by
    rw [hprod]
    have hlt258 : 8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                       (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) < 4 * 2 ^ 256 := by
      have hp3 : 3 * ECDSAAdd.p < 4 * 2 ^ 256 := by have := p_lt_256; omega
      exact lt_of_le_of_lt h4t hp3
    have hpow : 2 ^ (t - j) * (4 * 2 ^ 256) = 8 * 2 ^ (255 + t - j) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, show (8 : Nat) = 2 ^ 3 from rfl, ← pow_add, ← pow_add, ← pow_add]
      congr 1; omega
    calc 8 * (2 ^ (t - j) * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
            (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v))
        = 2 ^ (t - j) * (8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
            (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v)) := by ring
      _ < 2 ^ (t - j) * (4 * 2 ^ 256) := Nat.mul_lt_mul_of_pos_left hlt258 (Nat.two_pow_pos _)
      _ = 8 * 2 ^ (255 + t - j) := hpow
  omega

private theorem card_Ico_odd_pow_le (k : Nat) (hk : 1 ≤ k) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1)).card ≤ 2 ^ (k - 1) := by
  have hsub : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1) ⊆
      (Finset.range (2 ^ (k - 1))).image (fun m => 2 ^ k + 2 * m + 1) := by
    intro v hv
    have hf := Finset.mem_filter.mp hv
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hf.1
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have hpow1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    refine Finset.mem_image.mpr ⟨(v - 2 ^ k) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Hyperbolic ODD `r_pre = 0` `S_lo` cardinality bound (`2^sb_h ≤ u_j + v_j < 2^(sb_h + dm)`). -/
private theorem r2_big_hyper_O_lo_bound (m j sb_h dm cong : Nat)
    (hj1 : 1 ≤ j) (hjt : j < 1 + m) (hsb : 3 ≤ sb_h) (hdm : 1 ≤ dm) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ≠
        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (2 ^ cong : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                          ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) ∧
      2 ^ sb_h ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                 (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (sb_h + dm) ∧
      Int.natAbs (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                  ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) *
      min (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
          (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (255 + (1 + m) - j)) :
    (S.card : ℝ) ≤ ((dm + 1 : Nat) : ℝ) * (2 : ℝ) ^ (((1 + m : Nat) : Int) - (j : Int) - (cong : Int)) * (2 : ℝ) ^ 256 := by
  set t := 1 + m
  let U_oct : Nat → Finset (Nat × Nat) := fun k =>
    if 255 + t - j ≤ cong + k then ∅
    else
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1)).biUnion (fun v =>
        (Finset.Ico 1 (2 ^ (255 + t - j - cong - k))).biUnion (fun q =>
          {(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)}))
  let U : Finset (Nat × Nat) := (Finset.Ico (sb_h - 2) (sb_h + dm - 1)).biUnion U_oct
  have hfib := r2_big_fiber_card_le_two j hj1 U S (fun x hx => by
    have hf := hS x hx
    have hval := SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
    set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
    set vm := min u v
    set d := Int.natAbs ((u : Int) - (v : Int))
    have hbal := hf.2.2.2.2.1
    have hlo_vm : 2 ^ (sb_h - 2) ≤ vm := by
      have h3m : u + v ≤ 3 * vm := by unfold inBal at hbal; dsimp only [vm]; rcases le_total u v with h | h <;> simp [h] <;> omega
      have h4p : 4 * 2 ^ (sb_h - 2) = 2 ^ sb_h := by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
      have hge := hf.2.2.2.2.2.2.2.2.1
      omega
    have hhi_vm : vm < 2 ^ (sb_h + dm - 1) := by
      have h2m : 2 * vm ≤ u + v := by dsimp only [vm]; rcases le_total u v with h | h <;> simp [h] <;> omega
      have h2p : 2 * 2 ^ (sb_h + dm - 1) = 2 ^ (sb_h + dm) := by rw [← pow_succ']; congr 1; omega
      have hlt := hf.2.2.2.2.2.2.2.2.2.1
      omega
    have hvm_pos : 0 < vm := lt_of_lt_of_le (Nat.two_pow_pos _) hlo_vm
    set k := Nat.log 2 vm
    have hk_lo : sb_h - 2 ≤ k := Nat.le_log_of_pow_le (by decide) hlo_vm
    have hk_hi : k < sb_h + dm - 1 := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hvm_pos) hhi_vm
    have h2k_le : 2 ^ k ≤ vm := Nat.pow_log_le_self 2 (Nat.ne_of_gt hvm_pos)
    have hvm_lt : vm < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) vm
    have hvm_odd : vm % 2 = 1 := by
      have huo := hf.2.2.2.2.2.1; have hvo := hval.2.1
      dsimp only [vm]; rcases le_total u v with h | h <;> simp [h, huo, hvo]
    have hd_pos : 0 < d := by have hne := hf.2.2.2.2.2.2.1; dsimp only [d]; omega
    have hd_dvd : 2 ^ cong ∣ d := by
      obtain ⟨z, hz⟩ := hf.2.2.2.2.2.2.2.1
      refine ⟨Int.natAbs z, ?_⟩
      have := congrArg Int.natAbs hz
      simpa only [d, Int.natAbs_mul, Int.natAbs_pow] using this
    obtain ⟨q, hq⟩ := hd_dvd
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hq; omega)
    have hprod_lt := hf.2.2.2.2.2.2.2.2.2.2
    have hck_lt : cong + k < 255 + t - j := by
      have hle1 : 2 ^ (cong + k) ≤ d * vm := by
        rw [pow_add, hq]
        calc 2 ^ cong * 2 ^ k ≤ (2 ^ cong * q) * 2 ^ k := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
          _ ≤ (2 ^ cong * q) * vm := Nat.mul_le_mul_left _ h2k_le
      have hltp : 2 ^ (cong + k) < 2 ^ (255 + t - j) := lt_of_le_of_lt hle1 hprod_lt
      by_contra hge; push_neg at hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge; omega
    have hq_lt : q < 2 ^ (255 + t - j - cong - k) := by
      have hmul : 2 ^ (cong + k) * q < 2 ^ (cong + k) * 2 ^ (255 + t - j - cong - k) := by
        rw [← pow_add, show cong + k + (255 + t - j - cong - k) = 255 + t - j by omega]
        calc 2 ^ (cong + k) * q = (2 ^ cong * q) * 2 ^ k := by rw [pow_add]; ring
          _ ≤ (2 ^ cong * q) * vm := Nat.mul_le_mul_left _ h2k_le
          _ = d * vm := by rw [hq]
          _ < 2 ^ (255 + t - j) := hprod_lt
      exact Nat.lt_of_mul_lt_mul_left hmul
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk_lo, hk_hi⟩, ?_⟩⟩
    dsimp only [U_oct]; rw [if_neg (by omega : ¬ 255 + t - j ≤ cong + k)]
    refine Finset.mem_biUnion.mpr ⟨vm, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2k_le, hvm_lt⟩, hvm_odd⟩,
      Finset.mem_biUnion.mpr ⟨q, Finset.mem_Ico.mpr ⟨hq_pos, hq_lt⟩, ?_⟩⟩
    rcases le_total v u with hvu | huv
    · have hvm_eq : vm = v := min_eq_right hvu
      have hu_eq : u = vm + 2 ^ cong * q := by rw [← hq, hvm_eq]; dsimp only [d]; omega
      simp [hu_eq, hvm_eq]
    · have hvm_eq : vm = u := min_eq_left huv
      have hv_eq : v = vm + 2 ^ cong * q := by rw [← hq, hvm_eq]; dsimp only [d]; omega
      simp [hv_eq, hvm_eq])
  have hU_le : (U.card : ℝ) ≤ ((dm + 1 : Nat) : ℝ) * (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int) - 1)) * (2 : ℝ) ^ 256 := by
    have h1 : (U.card : ℝ) ≤ ∑ k ∈ Finset.Ico (sb_h - 2) (sb_h + dm - 1), ((U_oct k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hper : ∀ k ∈ Finset.Ico (sb_h - 2) (sb_h + dm - 1),
        ((U_oct k).card : ℝ) ≤ (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int) - 1)) * (2 : ℝ) ^ 256 := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      dsimp only [U_oct]
      split_ifs with hle
      · rw [Finset.card_empty, Nat.cast_zero]; positivity
      · have hc1 : (U_oct k).card ≤
            ∑ v ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1),
              ((Finset.Ico 1 (2 ^ (255 + t - j - cong - k))).biUnion (fun q =>
                ({(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)} : Finset (Nat × Nat)))).card := by
          dsimp only [U_oct]; rw [if_neg hle]; exact Finset.card_biUnion_le
        have hinner : ∀ v ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1),
            ((Finset.Ico 1 (2 ^ (255 + t - j - cong - k))).biUnion (fun q =>
              ({(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)} : Finset (Nat × Nat)))).card ≤
              2 * 2 ^ (255 + t - j - cong - k) := by
          intro v _
          have ha := Finset.card_biUnion_le (s := Finset.Ico 1 (2 ^ (255 + t - j - cong - k)))
            (t := fun q => ({(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)} : Finset (Nat × Nat)))
          have hb : ∑ q ∈ Finset.Ico 1 (2 ^ (255 + t - j - cong - k)),
              ({(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)} : Finset (Nat × Nat)).card ≤
              ∑ _q ∈ Finset.Ico 1 (2 ^ (255 + t - j - cong - k)), 2 :=
            Finset.sum_le_sum (fun q _ => by
              exact (Finset.card_insert_le _ _).trans (by simp))
          have hc := ha.trans hb
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm] at hc
          exact hc.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
        have hc2 := hc1.trans (Finset.sum_le_sum hinner)
        rw [Finset.sum_const, smul_eq_mul] at hc2
        have hv_card := card_Ico_odd_pow_le k hk1
        have hc3 : (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1)).biUnion (fun v =>
            (Finset.Ico 1 (2 ^ (255 + t - j - cong - k))).biUnion (fun q =>
              ({(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)} : Finset (Nat × Nat))))).card ≤
            2 ^ (255 + t - j - cong) := by
          have hc2' : (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1)).biUnion (fun v =>
              (Finset.Ico 1 (2 ^ (255 + t - j - cong - k))).biUnion (fun q =>
                ({(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)} : Finset (Nat × Nat))))).card ≤
              2 ^ (k - 1) * (2 * 2 ^ (255 + t - j - cong - k)) := by
            have := hc2; dsimp only [U_oct] at this; rw [if_neg hle] at this
            exact this.trans (Nat.mul_le_mul_right _ hv_card)
          refine hc2'.trans_eq ?_
          rw [show 2 ^ (k - 1) * (2 * 2 ^ (255 + t - j - cong - k)) = (2 * 2 ^ (k - 1)) * 2 ^ (255 + t - j - cong - k) by ring,
              show 2 * 2 ^ (k - 1) = 2 ^ k by rw [← pow_succ']; congr 1; omega,
              ← pow_add]; congr 1; omega
        have hc3R : ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun v => v % 2 = 1)).biUnion (fun v =>
            (Finset.Ico 1 (2 ^ (255 + t - j - cong - k))).biUnion (fun q =>
              ({(v + 2 ^ cong * q, v), (v, v + 2 ^ cong * q)} : Finset (Nat × Nat))))).card : ℝ) ≤
            (2 : ℝ) ^ (255 + t - j - cong) := by exact_mod_cast hc3
        refine hc3R.trans_eq ?_
        have hexp : ((255 + t - j - cong : Nat) : Int) = ((t : Int) - (j : Int) - (cong : Int) - 1) + (256 : Int) := by omega
        rw [← zpow_natCast (2 : ℝ), hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_ofNat]
    have h2 := h1.trans (Finset.sum_le_sum hper)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show (sb_h + dm - 1) - (sb_h - 2) = dm + 1 by omega] at h2
    refine h2.trans_eq ?_; ring
  calc (S.card : ℝ) ≤ 2 * (U.card : ℝ) := hfib
    _ ≤ 2 * (((dm + 1 : Nat) : ℝ) * (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int) - 1)) * (2 : ℝ) ^ 256) := by linarith
    _ = ((dm + 1 : Nat) : ℝ) * (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int))) * (2 : ℝ) ^ 256 := by
        have h2p : (2 : ℝ) * (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int) - 1)) =
            (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int))) := by
          rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        calc 2 * (((dm + 1 : Nat) : ℝ) * (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int) - 1)) * (2 : ℝ) ^ 256)
            = ((dm + 1 : Nat) : ℝ) * (2 * (2 : ℝ) ^ (((t : Int) - (j : Int) - (cong : Int) - 1))) * (2 : ℝ) ^ 256 := by ring
          _ = _ := by rw [h2p]

/-- Computable single-`s` `R2_big` V2 evaluator (PureFwd + Triangle M-Split + Hyperbolic ODD `r_pre = 0`). -/
def evalR2BigTriCand (j r_pre mc cong : Nat) (is_O : Bool) : DyadicHi :=
  let v_hi := evalR2BigV375 j r_pre mc is_O false
  let c_tri := if is_O then d_SIXTH_r10 else d_TWELFTH_r10
  let v_lo := dyAddFast (c_tri.shift ((2 * mc : Int) - 256 - (cong : Int))) (DyadicHi.one.shift ((mc : Int) - 256))
  dyAddFast v_hi v_lo

def evalR2BigHyperCand (t j sb_h dm cong : Nat) : DyadicHi :=
  let v_hi := evalR2BigV375 j 0 (sb_h + dm) true false
  let v_lo := (d_natR10 (dm + 1)).shift ((t : Int) - (j : Int) - (cong : Int))
  dyAddFast v_hi v_lo

def d_EPS_R2 : DyadicHi := ⟨1, -44⟩

private theorem mc_est_ge (sb_h : Nat) (x : Int) :
    sb_h + 1 ≤ (if decide (23 * ((sb_h + 1 : Nat) : Int) < x) then (x / 23).toNat else sb_h + 1) := by
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · exact le_rfl

private theorem dm0_ge (x : Int) :
    1 ≤ (if 15 < x then (x / 15).toNat else 1) := by
  split_ifs <;> omega

def evalR2BigSingleV2 (t j r_pre sb_h cong : Nat) (is_O use_43 use_hyper : Bool) : DyadicHi :=
  let base_num : Int := 4 * (966 + (r_pre : Int) + (cong : Int) - (1117 * ((j - 1 : Nat) : Int)) / 1000)
  let tri_dom : Bool := decide (23 * ((sb_h + 1 : Nat) : Int) < base_num)
  let mc_est : Nat := if tri_dom then (base_num / 23).toNat else sb_h + 1
  let v1 :=
    if tri_dom then
      let v_t1 := evalR2BigTriCand j r_pre mc_est cong is_O
      if dyLeFast v_t1 d_EPS_R2 then v_t1
      else
        let v_t2 := evalR2BigTriCand j r_pre (mc_est + 1) cong is_O
        let v_tri := if sb_h + 1 < mc_est then dyMinR10 (evalR2BigTriCand j r_pre (mc_est - 1) cong is_O) (dyMinR10 v_t1 v_t2)
                     else dyMinR10 v_t1 v_t2
        if dyLeFast v_tri d_EPS_R2 then v_tri
        else
          let v_fwd := dyMinR10 (evalR2BigV375 j r_pre sb_h is_O use_43) (evalR2BigV2125 j r_pre sb_h is_O use_43)
          dyMinR10 v_fwd v_tri
    else
      let v_375 := evalR2BigV375 j r_pre sb_h is_O use_43
      if dyLeFast v_375 d_EPS_R2 then v_375
      else
        let v_fwd := dyMinR10 v_375 (evalR2BigV2125 j r_pre sb_h is_O use_43)
        if dyLeFast v_fwd d_EPS_R2 then v_fwd
        else
          let v_t1 := evalR2BigTriCand j r_pre mc_est cong is_O
          let v_t2 := evalR2BigTriCand j r_pre (mc_est + 1) cong is_O
          dyMinR10 v_fwd (dyMinR10 v_t1 v_t2)
  if dyLeFast v1 d_EPS_R2 then v1
  else if use_hyper && is_O && decide (j < t) then
    let h_num : Int := 4 * (707 + (cong : Int) + (j : Int) - (t : Int) - (1117 * ((j - 1 : Nat) : Int)) / 1000) - 15 * (sb_h : Int)
    let dm0 : Nat := if 15 < h_num then (h_num / 15).toNat else 1
    let vh1 := evalR2BigHyperCand t j sb_h dm0 cong
    let vh2 := evalR2BigHyperCand t j sb_h (dm0 + 1) cong
    let vh3 := evalR2BigHyperCand t j sb_h (dm0 + 2) cong
    let vh := if 1 < dm0 then dyMinR10 (evalR2BigHyperCand t j sb_h (dm0 - 1) cong) (dyMinR10 vh1 (dyMinR10 vh2 vh3))
              else dyMinR10 vh1 (dyMinR10 vh2 vh3)
    dyMinR10 v1 vh
  else v1

attribute [local irreducible] evalR2BigV375 evalR2BigV2125 evalR2BigTriCand evalR2BigHyperCand dyMinR10 dyLeFast d_EPS_R2

private theorem evalR2BigSingleV2_sound (m j r_pre sb_h cong : Nat) (is_O use_43 use_hyper : Bool)
    (hj1 : 1 ≤ j) (hjt : j ≤ 1 + m) (hsb : 128 ≤ sb_h) (hc : 1 ≤ cong)
    (sufList : List (List StepKind))
    (hsuf_len : ∀ suf ∈ sufList, suf.length = 1 + m - j)
    (hsuf_card : sufList.length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      (if use_43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ sb_h ≤
        ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
      traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - j) ∈ sufList ∧
      (if is_O then
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ≠
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         (2 ^ cong : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                             ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ cong ∣ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u) ∧
      (use_hyper = true → is_O = true → j < 1 + m →
        r_pre = 0 ∧
        Int.natAbs (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) *
        min (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (255 + (1 + m) - j))) :
    (S.card : ℝ) ≤ (evalR2BigSingleV2 (1 + m) j r_pre sb_h cong is_O use_43 use_hyper).toReal * (2 : ℝ) ^ 256 := by
  have hS_fwd375 : ∀ (mc : Nat) (u43 : Bool) (T : Finset Nat),
      (∀ x ∈ T, x ∈ S ∧ (if u43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ mc ≤
        ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) →
      (T.card : ℝ) ≤ (evalR2BigV375 j r_pre mc is_O u43).toReal * (2 : ℝ) ^ 256 := by
    intro mc u43 T hT
    set S_big : ℝ := (if u43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ mc
    have hSbig : 0 < S_big := by dsimp only [S_big]; split_ifs <;> positivity
    have hb := r2_big_fwd_375_bound m j hj1 hjt sufList hsuf_len S_big hSbig T (fun x hx => by
      have hf := hS x (hT x hx).1
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (hT x hx).2, hf.2.2.2.2.2.2.2.1⟩)
    have hlenR : (sufList.length : ℝ) * (2 : ℝ) ^ 704 = (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) := by
      rw [hsuf_card]; cases is_O <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, zpow_natCast] <;> push_cast <;> rw [pow_add] <;> ring
    have hSb_pow : S_big ^ (-(15 / 4 : ℝ)) = (2 : ℝ) ^ (-((30 * mc : Nat) : ℝ) / 8) * (if u43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1) := by
      dsimp only [S_big]; rw [Real.mul_rpow (by split_ifs <;> positivity) (by positivity)]
      have h2p : ((2 : ℝ) ^ mc) ^ (-(15 / 4 : ℝ)) = (2 : ℝ) ^ (-((30 * mc : Nat) : ℝ) / 8) := by
        rw [← Real.rpow_natCast (2 : ℝ) mc, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      rw [h2p]; cases u43
      · simp
      · simp only [↓reduceIte, mul_comm]; congr 1
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
    have hv := evalR2BigV375_sound j r_pre mc is_O u43
    have hrew : (sufList.length : ℝ) * ((61552 / 1000 : ℝ) * (787319 / 1000000 : ℝ) / (13422 / 1000 : ℝ)) *
        (2 : ℝ) ^ 704 * rhoF375_R8 ^ (j - 1) * S_big ^ (-(15 / 4 : ℝ)) =
        ((61552 / 1000 : ℝ) * (787319 / 1000000 : ℝ) / (13422 / 1000 : ℝ)) *
        rhoF375_R8 ^ (j - 1) * (2 : ℝ) ^ (-((30 * mc : Nat) : ℝ) / 8) *
        (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
        (if u43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1) := by
      rw [hSb_pow, show (sufList.length : ℝ) * ((61552 / 1000 : ℝ) * (787319 / 1000000 : ℝ) / (13422 / 1000 : ℝ)) *
          (2 : ℝ) ^ 704 = ((61552 / 1000 : ℝ) * (787319 / 1000000 : ℝ) / (13422 / 1000 : ℝ)) *
          ((sufList.length : ℝ) * (2 : ℝ) ^ 704) by ring, hlenR]; ring
    rw [hrew] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_comm _ _))
  have hS_fwd : (S.card : ℝ) ≤ (dyMinR10 (evalR2BigV375 j r_pre sb_h is_O use_43) (evalR2BigV2125 j r_pre sb_h is_O use_43)).toReal * (2 : ℝ) ^ 256 := by
    refine dyMinR10_sound (hS_fwd375 sb_h use_43 S (fun x hx => ⟨hx, (hS x hx).2.2.2.2.2.2.1⟩)) ?_
    set S_big : ℝ := (if use_43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ sb_h
    have hSbig : 0 < S_big := by dsimp only [S_big]; split_ifs <;> positivity
    have hb := r2_big_fwd_2125_bound m j hj1 hjt sufList hsuf_len S_big hSbig S (fun x hx => by
      have hf := hS x hx
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩)
    have hlenR : (sufList.length : ℝ) * (2 : ℝ) ^ 288 = (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) := by
      rw [hsuf_card]; cases is_O <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, zpow_natCast] <;> push_cast <;> rw [pow_add] <;> ring
    have hSb_pow : S_big ^ (-(17 / 8 : ℝ)) = (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) * (if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) := by
      dsimp only [S_big]; rw [Real.mul_rpow (by split_ifs <;> positivity) (by positivity)]
      have h2p : ((2 : ℝ) ^ sb_h) ^ (-(17 / 8 : ℝ)) = (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) := by
        rw [← Real.rpow_natCast (2 : ℝ) sb_h, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      rw [h2p]; cases use_43
      · simp
      · simp only [↓reduceIte, mul_comm]; congr 1
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
    have hv := evalR2BigV2125_sound j r_pre sb_h is_O use_43
    have hrew : (sufList.length : ℝ) * ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
        (2 : ℝ) ^ 288 * rhoF2125_R8 ^ (j - 1) * S_big ^ (-(17 / 8 : ℝ)) =
        ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
        rhoF2125_R8 ^ (j - 1) * (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) *
        (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
        (if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) := by
      rw [hSb_pow, show (sufList.length : ℝ) * ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
          (2 : ℝ) ^ 288 = ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
          ((sufList.length : ℝ) * (2 : ℝ) ^ 288) by ring, hlenR]; ring
    rw [hrew] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_comm _ _))
  have hS_tri : ∀ mc : Nat, 2 ≤ mc → (S.card : ℝ) ≤ (evalR2BigTriCand j r_pre mc cong is_O).toReal * (2 : ℝ) ^ 256 := by
    intro mc hmc
    set Shi := S.filter (fun x => 2 ^ mc ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
    set Slo := S.filter (fun x => (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ mc)
    have hcov : S ⊆ Shi ∪ Slo := fun x hx => by
      by_cases h : 2 ^ mc ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    have hcu : (S.card : ℝ) ≤ (Shi.card : ℝ) + (Slo.card : ℝ) := by exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hhi := hS_fwd375 mc false Shi (fun x hx => ⟨(Finset.mem_filter.mp hx).1, by
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact_mod_cast (Finset.mem_filter.mp hx).2⟩)
    have hlo_raw := r2_big_tri_lo_bound is_O j mc cong hj1 hmc hc Slo (fun x hx => by
      have hf := hS x (Finset.mem_filter.mp hx).1
      have halive_j := iter_alive_of_u_ne_zero _ hjt (Nat.ne_of_gt hf.2.2.2.1)
      refine ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.2.1, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2, ?_⟩
      have hpar := hf.2.2.2.2.2.2.2.2.1
      cases is_O <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢
      · exact hpar
      · exact ⟨hpar.1, hpar.2.2⟩)
    have hlo_d : (Slo.card : ℝ) ≤
        (dyAddFast ((if is_O then d_SIXTH_r10 else d_TWELFTH_r10).shift ((2 * mc : Int) - 256 - (cong : Int)))
                   (DyadicHi.one.shift ((mc : Int) - 256))).toReal * (2 : ℝ) ^ 256 := by
      have hc_le : (if is_O then (1 / 6 : ℝ) else (1 / 12 : ℝ)) ≤ (if is_O then d_SIXTH_r10 else d_TWELFTH_r10).toReal := by
        cases is_O
        · simpa using d_TWELFTH_r10_ge_rat
        · simpa using d_SIXTH_r10_ge_rat
      have ht1 := (mul_le_mul_of_nonneg_right hc_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 * mc : Int) - 256 - (cong : Int)))).trans (DyadicHi.shift_sound _ _)
      have ht2 : (2 : ℝ) ^ ((mc : Int) - 256) ≤ (DyadicHi.one.shift ((mc : Int) - 256)).toReal := by
        have := DyadicHi.shift_sound DyadicHi.one ((mc : Int) - 256)
        simpa [DyadicHi.toReal_one] using this
      have hsum := (add_le_add ht1 ht2).trans (dyAddFast_sound _ _)
      exact hlo_raw.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))
    unfold evalR2BigTriCand; dsimp only
    exact add_dyadic_fast_bound hcu hhi hlo_d
  unfold evalR2BigSingleV2; dsimp only
  set base_num : Int := 4 * (966 + (r_pre : Int) + (cong : Int) - (1117 * ((j - 1 : Nat) : Int)) / 1000)
  set tri_dom : Bool := decide (23 * ((sb_h + 1 : Nat) : Int) < base_num)
  set mc_est : Nat := if tri_dom then (base_num / 23).toNat else sb_h + 1
  have hmc_ge : sb_h + 1 ≤ mc_est := mc_est_ge sb_h base_num
  have hS_fwd375_base : (S.card : ℝ) ≤ (evalR2BigV375 j r_pre sb_h is_O use_43).toReal * (2 : ℝ) ^ 256 :=
    hS_fwd375 sb_h use_43 S (fun x hx => ⟨hx, (hS x hx).2.2.2.2.2.2.1⟩)
  set v_t1 := evalR2BigTriCand j r_pre mc_est cong is_O
  set v_t2 := evalR2BigTriCand j r_pre (mc_est + 1) cong is_O
  set v_tri := if sb_h + 1 < mc_est then dyMinR10 (evalR2BigTriCand j r_pre (mc_est - 1) cong is_O) (dyMinR10 v_t1 v_t2) else dyMinR10 v_t1 v_t2
  set v_375 := evalR2BigV375 j r_pre sb_h is_O use_43
  set v_fwd := dyMinR10 v_375 (evalR2BigV2125 j r_pre sb_h is_O use_43)
  set v1 : DyadicHi :=
    if tri_dom then
      if dyLeFast v_t1 d_EPS_R2 then v_t1
      else if dyLeFast v_tri d_EPS_R2 then v_tri
      else dyMinR10 v_fwd v_tri
    else
      if dyLeFast v_375 d_EPS_R2 then v_375
      else if dyLeFast v_fwd d_EPS_R2 then v_fwd
      else dyMinR10 v_fwd (dyMinR10 v_t1 v_t2)
  have hv1 : (S.card : ℝ) ≤ v1.toReal * (2 : ℝ) ^ 256 := by
    dsimp only [v1]
    by_cases htd : tri_dom = true
    · rw [if_pos htd]
      by_cases he1 : dyLeFast v_t1 d_EPS_R2 = true
      · rw [if_pos he1]; exact hS_tri mc_est (by omega)
      · rw [if_neg he1]
        have hv_tri_b : (S.card : ℝ) ≤ v_tri.toReal * (2 : ℝ) ^ 256 := by
          dsimp only [v_tri]
          by_cases hlt : sb_h + 1 < mc_est
          · rw [if_pos hlt]; exact dyMinR10_sound (hS_tri (mc_est - 1) (by omega)) (dyMinR10_sound (hS_tri mc_est (by omega)) (hS_tri (mc_est + 1) (by omega)))
          · rw [if_neg hlt]; exact dyMinR10_sound (hS_tri mc_est (by omega)) (hS_tri (mc_est + 1) (by omega))
        by_cases he2 : dyLeFast v_tri d_EPS_R2 = true
        · rw [if_pos he2]; exact hv_tri_b
        · rw [if_neg he2]; exact dyMinR10_sound hS_fwd hv_tri_b
    · rw [if_neg htd]
      by_cases he1 : dyLeFast v_375 d_EPS_R2 = true
      · rw [if_pos he1]; exact hS_fwd375_base
      · rw [if_neg he1]
        by_cases he2 : dyLeFast v_fwd d_EPS_R2 = true
        · rw [if_pos he2]; exact hS_fwd
        · rw [if_neg he2]; exact dyMinR10_sound hS_fwd (dyMinR10_sound (hS_tri mc_est (by omega)) (hS_tri (mc_est + 1) (by omega)))
  by_cases hev1 : dyLeFast v1 d_EPS_R2 = true
  · rw [if_pos hev1]; exact hv1
  rw [if_neg hev1]
  by_cases hh : (use_hyper && is_O && decide (j < 1 + m)) = true
  · rw [if_pos hh]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨hhy, hisO⟩, hjl⟩ := hh
    subst hisO
    have hS_hyp : ∀ dm : Nat, 1 ≤ dm → (S.card : ℝ) ≤ (evalR2BigHyperCand (1 + m) j sb_h dm cong).toReal * (2 : ℝ) ^ 256 := by
      intro dm hdm
      by_cases hne : S.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hr0 : r_pre = 0 := ((hS x0 hx0).2.2.2.2.2.2.2.2.2 hhy rfl hjl).1
        subst hr0
        set Shi := S.filter (fun x => 2 ^ (sb_h + dm) ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
        set Slo := S.filter (fun x => (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (sb_h + dm))
        have hcov : S ⊆ Shi ∪ Slo := fun x hx => by
          by_cases h : 2 ^ (sb_h + dm) ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
        have hcu : (S.card : ℝ) ≤ (Shi.card : ℝ) + (Slo.card : ℝ) := by exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hhi := hS_fwd375 (sb_h + dm) false Shi (fun x hx => ⟨(Finset.mem_filter.mp hx).1, by
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact_mod_cast (Finset.mem_filter.mp hx).2⟩)
        have hlo_raw := r2_big_hyper_O_lo_bound m j sb_h dm cong hj1 hjl (by omega) hdm Slo (fun x hx => by
          have hf := hS x (Finset.mem_filter.mp hx).1
          have halive_j := iter_alive_of_u_ne_zero _ hjt (Nat.ne_of_gt hf.2.2.2.1)
          have hge_sb : 2 ^ sb_h ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
            have hR := hf.2.2.2.2.2.2.1
            have h1R : (2 : ℝ) ^ sb_h ≤ ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
                ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) := by
              cases use_43 <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hR <;> linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) sb_h]
            exact_mod_cast h1R
          have hpar := hf.2.2.2.2.2.2.2.2.1
          simp only [↓reduceIte] at hpar
          exact ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.2.1, hf.2.2.2.2.1, hpar.1, hpar.2.1, hpar.2.2,
                 hge_sb, (Finset.mem_filter.mp hx).2, (hf.2.2.2.2.2.2.2.2.2 hhy rfl hjl).2⟩)
        have hlo_d : (Slo.card : ℝ) ≤ ((d_natR10 (dm + 1)).shift (((1 + m : Nat) : Int) - (j : Int) - (cong : Int))).toReal * (2 : ℝ) ^ 256 := by
          have h1 := (mul_le_mul_of_nonneg_right (d_natR10_sound (dm + 1)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (((1 + m : Nat) : Int) - (j : Int) - (cong : Int)))).trans (DyadicHi.shift_sound _ _)
          exact hlo_raw.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
        unfold evalR2BigHyperCand; dsimp only
        exact add_dyadic_fast_bound hcu hhi hlo_d
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (DyadicHi.toReal_nonneg _) (by positivity)
    set h_num : Int := 4 * (707 + (cong : Int) + (j : Int) - ((1 + m : Nat) : Int) - (1117 * ((j - 1 : Nat) : Int)) / 1000) - 15 * (sb_h : Int)
    set dm0 : Nat := if 15 < h_num then (h_num / 15).toNat else 1
    have hdm0 : 1 ≤ dm0 := dm0_ge h_num
    refine dyMinR10_sound hv1 ?_
    by_cases h1lt : 1 < dm0
    · rw [if_pos h1lt]
      exact dyMinR10_sound (hS_hyp (dm0 - 1) (by omega)) (dyMinR10_sound (hS_hyp dm0 hdm0) (dyMinR10_sound (hS_hyp (dm0 + 1) (by omega)) (hS_hyp (dm0 + 2) (by omega))))
    · rw [if_neg h1lt]
      exact dyMinR10_sound (hS_hyp dm0 hdm0) (dyMinR10_sound (hS_hyp (dm0 + 1) (by omega)) (hS_hyp (dm0 + 2) (by omega)))
  · rw [if_neg hh]; exact hv1

/-- Computable `R2_big` V2 range loop over `s ∈ [s_start, s_start + len)`. -/
def evalR2BigRangeLoop (t j0 r_pre sb_base : Nat) (is_O use_43_base use_hyper : Bool) (s_start : Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | len + 1 =>
    let s := s_start + len
    let prev := evalR2BigRangeLoop t j0 r_pre sb_base is_O use_43_base use_hyper s_start len
    let sb := max sb_base (s + 1)
    let u43 := use_43_base && decide (s + 1 ≤ sb_base)
    dyAddFast prev (evalR2BigSingleV2 t (j0 - s) r_pre sb (s + 1) is_O u43 use_hyper)

/-- Computable `R2_big` V2 side evaluator: O(1) pure-forward prefix `[s_lo', s_L]` + exact single-`s` loop `[s_L + 1, s_hi]`. -/
def evalR2BigSideV2 (t j0 hE r_pre s_lo s_hi : Nat) (is_O use_43 use_cap_rpre0 : Bool) : DyadicHi :=
  let s_lo' :=
    if use_cap_rpre0 && !is_O && decide (258 ≤ 2 * hE) then
      max s_lo (j0 - (t + 256 - 2 * hE))
    else s_lo
  if s_hi < s_lo' then DyadicHi.zero
  else
    let sb_base := max 128 hE
    if 349 + r_pre ≤ (17 * sb_base) / 8 then ⟨2147483648, -79⟩
    else
      let use_43_base := use_43 && decide (128 ≤ hE)
      let thr_lo := if use_43_base then 32602 else 32656
      let s_cut := min s_hi (sb_base - 1)
      let pf1 := if s_lo' ≤ s_cut then
        let j_lo := j0 - s_cut
        dyMinPick (decide (thr_lo < 130 * sb_base + 83 * j_lo))
          (dyMulFast (evalR2BigV375 j_lo r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
          (dyMulFast (evalR2BigV2125 j_lo r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)
        else DyadicHi.zero
      let s2_lo := max s_lo' (s_cut + 1)
      let pf2 := if s2_lo ≤ s_hi then
        let j2_hi := j0 - s2_lo
        dyMinPick (decide (32920 < 130 * (s2_lo + 1) + 83 * j2_hi))
          (dyMulFast (evalR2BigV375 j2_hi r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
          (dyMulFast (evalR2BigV2125 j2_hi r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
        else DyadicHi.zero
      let pf_all := dyAddFast pf1 pf2
      if dyLeFast pf_all d_EPS_TT then pf_all
      else
        let num_s := 1119 * j0 + 5750 * sb_base
        let s_star := if 960000 < num_s then (num_s - 960000) / 2119 else 0
        let s_L := min s_cut (if 10 < s_star then s_star - 10 else 0)
        let pl := if s_lo' ≤ s_L then
          let jm := j0 - s_L
          dyMinPick (decide (thr_lo < 130 * sb_base + 83 * jm))
            (dyMulFast (evalR2BigV375 jm r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
            (dyMulFast (evalR2BigV2125 jm r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)
          else DyadicHi.zero
        let s_mlo := if s_lo' ≤ s_L then s_L + 1 else s_lo'
        let pr := if s_mlo ≤ s_hi then
          evalR2BigRangeLoop t j0 r_pre sb_base is_O use_43_base use_cap_rpre0 s_mlo (s_hi - s_mlo + 1)
          else DyadicHi.zero
        dyMinR10 pf_all (dyAddFast pl pr)

def evalR2FixedRV2 (t j0 hE r_pre s_lo s_hi : Nat) (use_cap_rpre0 : Bool) : DyadicHi :=
  if s_hi < s_lo then DyadicHi.zero
  else
    let r2_small :=
      if 129 ≤ hE then DyadicHi.zero
      else if hE < 3 then DyadicHi.one
      else
        let n_s := s_hi - s_lo + 1
        let n_oct := 129 - hE
        let t_main := (dyMulFast (d_HARM_E_r10.add d_HARM_O_r10) (d_natR10 n_oct)).shift (-(s_lo : Int))
        let t_rem := (dyMulFast d_HARM_REM_r10 (d_natR10 (2 * n_s))).shift (1 - (hE : Int))
        dyAddFast t_main t_rem
    let r2_bigE := evalR2BigSideV2 t j0 hE r_pre s_lo s_hi false false use_cap_rpre0
    let r2_bigO := evalR2BigSideV2 t j0 hE r_pre s_lo s_hi true true use_cap_rpre0
    dyAddFast r2_small (dyAddFast r2_bigE r2_bigO)

private theorem evalR2BigSideV2_sound (m j0 hE r_pre s_lo s_hi : Nat) (is_O use_43 use_cap_rpre0 : Bool)
    (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m)
    (sufOf : Nat → List (List StepKind))
    (hsuf_len : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ suf ∈ sufOf s, suf.length = 1 + m - (j0 - s))
    (hsuf_card : ∀ s ∈ Finset.Icc s_lo s_hi, (sufOf s).length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S_s : Nat → Finset Nat)
    (hSs : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_s s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      (if use_43 then 4 else 1) * 2 ^ hE ≤ (if use_43 then 3 else 1) *
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      2 ^ (s + 1) ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                    (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s ∧
      (if is_O then
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u ≠
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                                ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ (s + 1) ∣ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u) ∧
      (use_cap_rpre0 = true → is_O = false → 258 ≤ 2 * hE → j0 - s ≤ 1 + m + 256 - 2 * hE) ∧
      (use_cap_rpre0 = true → is_O = true → j0 - s < 1 + m →
        r_pre = 0 ∧
        Int.natAbs (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                    ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) *
        min (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (255 + (1 + m) - (j0 - s)))) :
    ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤
      (evalR2BigSideV2 (1 + m) j0 hE r_pre s_lo s_hi is_O use_43 use_cap_rpre0).toReal * (2 : ℝ) ^ 256 := by
  unfold evalR2BigSideV2; dsimp only
  set s_lo' := if use_cap_rpre0 && !is_O && decide (258 ≤ 2 * hE) then max s_lo (j0 - (1 + m + 256 - 2 * hE)) else s_lo
  have hsub_lo' : (Finset.Icc s_lo s_hi).biUnion S_s ⊆ (Finset.Icc s_lo' s_hi).biUnion S_s := by
    intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, hb⟩, hxs⟩
    dsimp only [s_lo']; split_ifs with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      have hcap := (hSs s hs x hxs).2.2.2.2.2.2.2.2.2.2.1 hcond.1.1 hcond.1.2 hcond.2
      omega
    · exact ha
  have hcard_le : ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ ((((Finset.Icc s_lo' s_hi).biUnion S_s).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card hsub_lo'
  have hs_lo_le : s_lo ≤ s_lo' := by dsimp only [s_lo']; split_ifs <;> omega
  by_cases hlt : s_hi < s_lo'
  · rw [if_pos hlt, DyadicHi.toReal_zero, zero_mul]
    have hemp : Finset.Icc s_lo' s_hi = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero] at hcard_le; exact hcard_le
  · rw [if_neg hlt]
    set sb_base := max 128 hE
    set use_43_base := use_43 && decide (128 ≤ hE)
    set s_cut := min s_hi (sb_base - 1)
    set s2_lo := max s_lo' (s_cut + 1)
    have hsb_sum : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_s s,
        (if use_43_base then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ sb_base ≤
          ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
          ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
        2 ^ max sb_base (s + 1) ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                                   (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v := by
      intro s hs x hxs
      have hf := hSs s hs x hxs
      have h128 := r2_big_sum_ge_128 hf.2.2.2.2.2.1
      have hge_hE : 2 ^ hE ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                              (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v := by
        have h := hf.2.2.2.2.2.2.1; cases use_43 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
      have hge_sb : 2 ^ sb_base ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                                  (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v := by
        dsimp only [sb_base]; by_cases h128le : 128 ≤ hE
        · rwa [max_eq_right h128le]
        · rwa [max_eq_left (by omega)]
      refine ⟨?_, ?_⟩
      · dsimp only [use_43_base]; by_cases h43 : use_43 = true ∧ 128 ≤ hE
        · rw [show (use_43 && decide (128 ≤ hE)) = true by simp [h43.1, h43.2], if_pos rfl]
          have h := hf.2.2.2.2.2.2.1; rw [if_pos h43.1, if_pos h43.1] at h
          dsimp only [sb_base]; rw [max_eq_right h43.2]
          have hR : (4 : ℝ) * (2 : ℝ) ^ hE ≤ 3 * (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
              ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) := by exact_mod_cast h
          linarith
        · rw [show (use_43 && decide (128 ≤ hE)) = false by cases use_43 <;> simp_all, if_neg Bool.false_ne_true, one_mul]
          exact_mod_cast hge_sb
      · by_cases hm : sb_base ≤ s + 1
        · rw [max_eq_right hm]; exact hf.2.2.2.2.2.2.2.1
        · rw [max_eq_left (by omega)]; exact hge_sb
    have hpf_lo_bound : ∀ (pick : Bool) (s_end : Nat), s_lo' ≤ s_end → s_end ≤ s_cut →
        ((((Finset.Icc s_lo' s_end).biUnion S_s).card : ℝ)) ≤
          (dyMinPick pick
            (dyMulFast (evalR2BigV375 (j0 - s_end) r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
            (dyMulFast (evalR2BigV2125 (j0 - s_end) r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)).toReal * (2 : ℝ) ^ 256 := by
      intro pick s_end hle1 hle2
      have hmemI : ∀ s ∈ Finset.Icc s_lo' s_end, s ∈ Finset.Icc s_lo s_hi := fun s hs => by
        obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hb375 := r2_big_fwd_geom_lo_375 m j0 s_lo' s_end r_pre sb_base is_O use_43_base hle1 (by omega) (by omega)
        sufOf (fun s hs => hsuf_len s (hmemI s hs)) (fun s hs => hsuf_card s (hmemI s hs)) S_s (fun s hs x hxs => by
          have hf := hSs s (hmemI s hs) x hxs
          exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (hsb_sum s (hmemI s hs) x hxs).1, hf.2.2.2.2.2.2.2.2.1⟩)
      have hb2125 := r2_big_fwd_geom_lo_2125 m j0 s_lo' s_end r_pre sb_base is_O use_43_base hle1 (by omega) (by omega)
        sufOf (fun s hs => hsuf_len s (hmemI s hs)) (fun s hs => hsuf_card s (hmemI s hs)) S_s (fun s hs x hxs => by
          have hf := hSs s (hmemI s hs) x hxs
          exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (hsb_sum s (hmemI s hs) x hxs).1, hf.2.2.2.2.2.2.2.2.1⟩)
      refine dyMinPick_sound ?_ ?_
      · have hm := (mul_le_mul (evalR2BigV375_sound (j0 - s_end) r_pre sb_base is_O use_43_base) d_GEOM_F375_r10_ge_rat
          (by norm_num) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
        exact hb375.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_comm _ _))
      · have hm := (mul_le_mul (evalR2BigV2125_sound (j0 - s_end) r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10_ge_rat
          (by norm_num) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
        exact hb2125.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_comm _ _))
    by_cases hgate : 349 + r_pre ≤ (17 * sb_base) / 8
    · rw [if_pos hgate]
      have hO1 := evalR2BigSideO1_sound m j0 hE r_pre s_lo s_hi is_O use_43 use_cap_rpre0 hj1 hjt sufOf hsuf_len hsuf_card S_s (fun s hs x hxs => by
        have hf := hSs s hs x hxs
        refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
                hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, ?_, hf.2.2.2.2.2.2.2.2.2.2.1⟩
        have hpar := hf.2.2.2.2.2.2.2.2.2.1
        cases is_O <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢
        · exact hpar
        · exact ⟨hpar.1, hpar.2.2⟩)
      unfold evalR2BigSideO1 at hO1; dsimp only at hO1
      rw [if_neg hlt, if_pos hgate] at hO1
      exact hO1
    · rw [if_neg hgate]
      set thr_lo := if use_43_base then 32602 else 32656
      have hpf_all : ((((Finset.Icc s_lo' s_hi).biUnion S_s).card : ℝ)) ≤
          (dyAddFast
            (if s_lo' ≤ s_cut then
              dyMinPick (decide (thr_lo < 130 * sb_base + 83 * (j0 - s_cut)))
                (dyMulFast (evalR2BigV375 (j0 - s_cut) r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
                (dyMulFast (evalR2BigV2125 (j0 - s_cut) r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)
             else DyadicHi.zero)
            (if s2_lo ≤ s_hi then
              dyMinPick (decide (32920 < 130 * (s2_lo + 1) + 83 * (j0 - s2_lo)))
                (dyMulFast (evalR2BigV375 (j0 - s2_lo) r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
                (dyMulFast (evalR2BigV2125 (j0 - s2_lo) r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
             else DyadicHi.zero)).toReal * (2 : ℝ) ^ 256 := by
        let Q1 := if s_lo' ≤ s_cut then (Finset.Icc s_lo' s_cut).biUnion S_s else ∅
        let Q2 := if s2_lo ≤ s_hi then (Finset.Icc s2_lo s_hi).biUnion S_s else ∅
        have hcovQ : (Finset.Icc s_lo' s_hi).biUnion S_s ⊆ Q1 ∪ Q2 := by
          intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
          by_cases h1 : s ≤ s_cut
          · exact Finset.mem_union_left _ (by dsimp only [Q1]; rw [if_pos (by omega)]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨ha, h1⟩, hxs⟩)
          · exact Finset.mem_union_right _ (by dsimp only [Q2]; rw [if_pos (by dsimp only [s2_lo]; omega)]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by dsimp only [s2_lo]; omega, hb⟩, hxs⟩)
        have hq1 : (Q1.card : ℝ) ≤ (if s_lo' ≤ s_cut then
            dyMinPick (decide (thr_lo < 130 * sb_base + 83 * (j0 - s_cut)))
              (dyMulFast (evalR2BigV375 (j0 - s_cut) r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
              (dyMulFast (evalR2BigV2125 (j0 - s_cut) r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)
            else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
          dsimp only [Q1]; split_ifs with h1
          · exact hpf_lo_bound _ s_cut h1 le_rfl
          · simp [DyadicHi.toReal_zero]
        have hq2 : (Q2.card : ℝ) ≤ (if s2_lo ≤ s_hi then
            dyMinPick (decide (32920 < 130 * (s2_lo + 1) + 83 * (j0 - s2_lo)))
              (dyMulFast (evalR2BigV375 (j0 - s2_lo) r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
              (dyMulFast (evalR2BigV2125 (j0 - s2_lo) r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
            else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
          dsimp only [Q2]; split_ifs with h2
          · have hmemI : ∀ s ∈ Finset.Icc s2_lo s_hi, s ∈ Finset.Icc s_lo s_hi := fun s hs => by
              obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by dsimp only [s2_lo] at ha; omega, hb⟩
            have hb375 := r2_big_fwd_geom_hi_375 m j0 s2_lo s_hi r_pre is_O h2 hj1 (by dsimp only [s2_lo]; omega)
              sufOf (fun s hs => hsuf_len s (hmemI s hs)) (fun s hs => hsuf_card s (hmemI s hs)) S_s (fun s hs x hxs => by
                have hf := hSs s (hmemI s hs) x hxs
                exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by exact_mod_cast hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1⟩)
            have hb2125 := r2_big_fwd_geom_hi_2125 m j0 s2_lo s_hi r_pre is_O h2 hj1 (by dsimp only [s2_lo]; omega)
              sufOf (fun s hs => hsuf_len s (hmemI s hs)) (fun s hs => hsuf_card s (hmemI s hs)) S_s (fun s hs x hxs => by
                have hf := hSs s (hmemI s hs) x hxs
                exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by exact_mod_cast hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1⟩)
            refine dyMinPick_sound ?_ ?_
            · have hv := evalR2BigV375_sound (j0 - s2_lo) r_pre (s2_lo + 1) is_O false
              simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hv
              have hm := (mul_le_mul hv d_FOUR_THIRDS_r10_ge_rat (by norm_num) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
              exact hb375.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_comm _ _))
            · have hv := evalR2BigV2125_sound (j0 - s2_lo) r_pre (s2_lo + 1) is_O false
              simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hv
              have hm := (mul_le_mul hv d_FOUR_THIRDS_r10_ge_rat (by norm_num) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
              exact hb2125.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_comm _ _))
          · simp [DyadicHi.toReal_zero]
        have hcu : ((((Finset.Icc s_lo' s_hi).biUnion S_s).card : ℝ)) ≤ (Q1.card : ℝ) + (Q2.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcovQ).trans (Finset.card_union_le _ _)
        exact add_dyadic_fast_bound hcu hq1 hq2
      refine hcard_le.trans ?_
      set pf_all :=
        dyAddFast
          (if s_lo' ≤ s_cut then
            dyMinPick (decide (thr_lo < 130 * sb_base + 83 * (j0 - s_cut)))
              (dyMulFast (evalR2BigV375 (j0 - s_cut) r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
              (dyMulFast (evalR2BigV2125 (j0 - s_cut) r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)
           else DyadicHi.zero)
          (if s2_lo ≤ s_hi then
            dyMinPick (decide (32920 < 130 * (s2_lo + 1) + 83 * (j0 - s2_lo)))
              (dyMulFast (evalR2BigV375 (j0 - s2_lo) r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
              (dyMulFast (evalR2BigV2125 (j0 - s2_lo) r_pre (s2_lo + 1) is_O false) d_FOUR_THIRDS_r10)
           else DyadicHi.zero)
      by_cases heps : dyLeFast pf_all d_EPS_TT = true
      · rw [if_pos heps]; exact hpf_all
      · rw [if_neg heps]
        refine dyMinR10_sound hpf_all ?_
        set num_s := 1119 * j0 + 5750 * sb_base
        set s_star := if 960000 < num_s then (num_s - 960000) / 2119 else 0
        set s_L := min s_cut (if 10 < s_star then s_star - 10 else 0)
        set s_mlo := if s_lo' ≤ s_L then s_L + 1 else s_lo'
        have hloop_bound : ∀ (a len : Nat), s_lo' ≤ a → a + len ≤ s_hi + 1 →
            ((((Finset.Ico a (a + len)).biUnion S_s).card : ℝ)) ≤
              (evalR2BigRangeLoop (1 + m) j0 r_pre sb_base is_O use_43_base use_cap_rpre0 a len).toReal * (2 : ℝ) ^ 256 := by
          intro a len; induction len with
          | zero => intro _ _; simp [evalR2BigRangeLoop, DyadicHi.toReal_zero]
          | succ len ih =>
            intro ha hle
            have hih := ih ha (by omega)
            set s := a + len
            have hs_mem : s ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hcovL : (Finset.Ico a (a + (len + 1))).biUnion S_s ⊆ (Finset.Ico a (a + len)).biUnion S_s ∪ S_s s := by
              intro x hx; obtain ⟨s', hs', hxs'⟩ := Finset.mem_biUnion.mp hx; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hs'
              by_cases hlt' : s' < a + len
              · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s', Finset.mem_Ico.mpr ⟨h1, hlt'⟩, hxs'⟩)
              · have : s' = s := by omega
                subst this; exact Finset.mem_union_right _ hxs'
            have hcuL : ((((Finset.Ico a (a + (len + 1))).biUnion S_s).card : ℝ)) ≤
                ((((Finset.Ico a (a + len)).biUnion S_s).card : ℝ)) + ((S_s s).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hcovL).trans (Finset.card_union_le _ _)
            have hsingle := evalR2BigSingleV2_sound m (j0 - s) r_pre (max sb_base (s + 1)) (s + 1) is_O
              (use_43_base && decide (s + 1 ≤ sb_base)) use_cap_rpre0
              (by omega) (by omega) (by dsimp only [sb_base]; omega) (by omega)
              (sufOf s) (hsuf_len s hs_mem) (hsuf_card s hs_mem) (S_s s) (fun x hx => by
                have hf := hSs s hs_mem x hx
                refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, ?_,
                        hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2⟩
                by_cases h43 : use_43_base = true ∧ s + 1 ≤ sb_base
                · rw [show (use_43_base && decide (s + 1 ≤ sb_base)) = true by simp [h43.1, h43.2], if_pos rfl,
                      max_eq_left h43.2]
                  have h1 := (hsb_sum s hs_mem x hx).1; rwa [if_pos h43.1] at h1
                · have hbf : (use_43_base && decide (s + 1 ≤ sb_base)) = false := by
                    by_cases hu : use_43_base = true
                    · rw [hu, Bool.true_and, decide_eq_false_iff_not]; exact fun hle => h43 ⟨hu, hle⟩
                    · rw [Bool.eq_false_iff.mpr hu, Bool.false_and]
                  rw [hbf, if_neg Bool.false_ne_true, one_mul]
                  exact_mod_cast (hsb_sum s hs_mem x hx).2)
            unfold evalR2BigRangeLoop; dsimp only
            exact add_dyadic_fast_bound hcuL hih hsingle
        let PL := if s_lo' ≤ s_L then (Finset.Icc s_lo' s_L).biUnion S_s else ∅
        let PR := if s_mlo ≤ s_hi then (Finset.Ico s_mlo (s_mlo + (s_hi - s_mlo + 1))).biUnion S_s else ∅
        have hcovLR : (Finset.Icc s_lo' s_hi).biUnion S_s ⊆ PL ∪ PR := by
          intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
          by_cases h1 : s_lo' ≤ s_L ∧ s ≤ s_L
          · exact Finset.mem_union_left _ (by dsimp only [PL]; rw [if_pos h1.1]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨ha, h1.2⟩, hxs⟩)
          · have hml : s_mlo ≤ s := by dsimp only [s_mlo]; split_ifs <;> omega
            exact Finset.mem_union_right _ (by dsimp only [PR]; rw [if_pos (by omega)]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Ico.mpr ⟨hml, by omega⟩, hxs⟩)
        have hcuLR : ((((Finset.Icc s_lo' s_hi).biUnion S_s).card : ℝ)) ≤ (PL.card : ℝ) + (PR.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcovLR).trans (Finset.card_union_le _ _)
        have hpl : (PL.card : ℝ) ≤ (if s_lo' ≤ s_L then
            dyMinPick (decide (thr_lo < 130 * sb_base + 83 * (j0 - s_L)))
              (dyMulFast (evalR2BigV375 (j0 - s_L) r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
              (dyMulFast (evalR2BigV2125 (j0 - s_L) r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)
            else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
          dsimp only [PL]; split_ifs with h1
          · exact hpf_lo_bound _ s_L h1 (Nat.min_le_left _ _)
          · simp [DyadicHi.toReal_zero]
        have hpr : (PR.card : ℝ) ≤ (if s_mlo ≤ s_hi then
            evalR2BigRangeLoop (1 + m) j0 r_pre sb_base is_O use_43_base use_cap_rpre0 s_mlo (s_hi - s_mlo + 1)
            else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
          dsimp only [PR]; split_ifs with h2
          · exact hloop_bound s_mlo (s_hi - s_mlo + 1) (by dsimp only [s_mlo]; split_ifs <;> omega) (by omega)
          · simp [DyadicHi.toReal_zero]
        exact add_dyadic_fast_bound hcuLR hpl hpr

private theorem evalR2FixedRV2_sound (m j0 hE r_pre s_lo s_hi : Nat) (use_cap_rpre0 : Bool)
    (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m)
    (sufE sufO : Nat → List (List StepKind))
    (hsufE_len : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ suf ∈ sufE s, suf.length = 1 + m - (j0 - s))
    (hsufO_len : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ suf ∈ sufO s, suf.length = 1 + m - (j0 - s))
    (hsufE_card : ∀ s ∈ Finset.Icc s_lo s_hi, (sufE s).length = 1 * 2 ^ r_pre)
    (hsufO_card : ∀ s ∈ Finset.Icc s_lo s_hi, (sufO s).length = 2 * 2 ^ r_pre)
    (S_E S_O : Nat → Finset Nat)
    (hSE : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_E s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u <
        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      2 ^ (s + 1) ∣ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ hE ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
               (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufE s ∧
      (use_cap_rpre0 = true → 258 ≤ 2 * hE → j0 - s ≤ 1 + m + 256 - 2 * hE))
    (hSO : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_O s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
      (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u ≠
        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                             ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) ∧
      4 * 2 ^ hE ≤ 3 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufO s ∧
      (use_cap_rpre0 = true → j0 - s < 1 + m →
        r_pre = 0 ∧
        Int.natAbs (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                    ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) *
        min (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ (255 + (1 + m) - (j0 - s)))) :
    ((((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card : ℝ)) ≤
      (evalR2FixedRV2 (1 + m) j0 hE r_pre s_lo s_hi use_cap_rpre0).toReal * (2 : ℝ) ^ 256 := by
  unfold evalR2FixedRV2
  by_cases hlt : s_hi < s_lo
  · simp [hlt, Finset.Icc_eq_empty (by omega : ¬ s_lo ≤ s_hi), DyadicHi.toReal_zero]
  · rw [if_neg hlt]; dsimp only
    let SmE : Nat → Finset Nat := fun s => (S_E s).filter (fun x =>
      4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p)
    let SmO : Nat → Finset Nat := fun s => (S_O s).filter (fun x =>
      4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p)
    let BgE : Nat → Finset Nat := fun s => (S_E s).filter (fun x =>
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v))
    let BgO : Nat → Finset Nat := fun s => (S_O s).filter (fun x =>
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v))
    have hcov : (Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O ⊆
        ((Finset.Icc s_lo s_hi).biUnion SmE ∪ (Finset.Icc s_lo s_hi).biUnion SmO) ∪
        ((Finset.Icc s_lo s_hi).biUnion BgE ∪ (Finset.Icc s_lo s_hi).biUnion BgO) := by
      intro x hx; rcases Finset.mem_union.mp hx with hE' | hO'
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hE'
        by_cases h4 : 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, h4⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, by omega⟩⟩))
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hO'
        by_cases h4 : 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, h4⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, by omega⟩⟩))
    have hsm_le : ((((Finset.Icc s_lo s_hi).biUnion SmE ∪ (Finset.Icc s_lo s_hi).biUnion SmO).card : ℝ)) ≤
        (if 129 ≤ hE then DyadicHi.zero
         else if hE < 3 then DyadicHi.one
         else dyAddFast ((dyMulFast (d_HARM_E_r10.add d_HARM_O_r10) (d_natR10 (129 - hE))).shift (-(s_lo : Int)))
              ((dyMulFast d_HARM_REM_r10 (d_natR10 (2 * (s_hi - s_lo + 1)))).shift (1 - (hE : Int)))).toReal * (2 : ℝ) ^ 256 := by
      have hb := r2_small_range_bound j0 hE s_lo s_hi (by omega) hj1 SmE SmO
        (fun s hs x hx => by
          have hf := hSE s hs x (Finset.mem_filter.mp hx).1
          have halive_j := iter_alive_of_u_ne_zero _ (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
          exact ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩)
        (fun s hs x hx => by
          have hf := hSO s hs x (Finset.mem_filter.mp hx).1
          have halive_j := iter_alive_of_u_ne_zero _ (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
          exact ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, by have := hf.2.2.2.2.2.2.2.2.1; omega⟩)
      split_ifs with h129 hh3
      · rw [if_pos h129, mul_zero] at hb; simpa [DyadicHi.toReal_zero] using hb
      · rw [if_neg h129, if_pos hh3, mul_one] at hb; simpa [DyadicHi.toReal_one] using hb
      · rw [if_neg h129, if_neg hh3] at hb
        have h1 := (mul_le_mul ((add_le_add d_HARM_E_r10_ge_rat d_HARM_O_r10_ge_rat).trans (DyadicHi.add_sound _ _))
          (d_natR10_sound (129 - hE)) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
        have ht1 := (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(s_lo : Int)))).trans (DyadicHi.shift_sound _ _)
        have h2 := (mul_le_mul d_HARM_REM_r10_ge_rat (d_natR10_sound (2 * (s_hi - s_lo + 1))) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
        have ht2 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : Int) - (hE : Int)))).trans (DyadicHi.shift_sound _ _)
        have hsum := (add_le_add ht1 ht2).trans (dyAddFast_sound _ _)
        exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))
    have hbgE := evalR2BigSideV2_sound m j0 hE r_pre s_lo s_hi false false use_cap_rpre0 hj1 hjt sufE hsufE_len
      (fun s hs => by simpa only [Bool.false_eq_true, ↓reduceIte] using hsufE_card s hs) BgE (fun s hs x hx => by
        have hf := hSE s hs x (Finset.mem_filter.mp hx).1
        have halive_j := iter_alive_of_u_ne_zero _ (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
        have hfl := bal_E_cong_floor hf.2.2.2.2.1 halive_j hf.2.2.2.2.2.2.1
        refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2,
                by simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hf.2.2.2.2.2.2.2.1, by omega,
                hf.2.2.2.2.2.2.2.2.1, by simpa only [Bool.false_eq_true, ↓reduceIte] using And.intro hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1,
                fun hc _ h2h => hf.2.2.2.2.2.2.2.2.2 hc h2h, fun _ h => Bool.noConfusion h⟩)
    have hbgO := evalR2BigSideV2_sound m j0 hE r_pre s_lo s_hi true true use_cap_rpre0 hj1 hjt sufO hsufO_len
      (fun s hs => by simpa only [↓reduceIte] using hsufO_card s hs) BgO (fun s hs x hx => by
        have hf := hSO s hs x (Finset.mem_filter.mp hx).1
        have hfl := bal_O_cong_floor hf.2.2.2.2.1 hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1
        refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2,
                by simpa only [↓reduceIte] using hf.2.2.2.2.2.2.2.2.1, by rw [pow_succ'] at hfl; omega,
                hf.2.2.2.2.2.2.2.2.2.1, by simpa only [↓reduceIte] using And.intro hf.2.2.2.2.2.1 (And.intro hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1),
                fun _ h => Bool.noConfusion h, fun hc _ hjl => hf.2.2.2.2.2.2.2.2.2.2 hc hjl⟩)
    have hcu : ((((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card : ℝ)) ≤
        ((((Finset.Icc s_lo s_hi).biUnion SmE ∪ (Finset.Icc s_lo s_hi).biUnion SmO).card : ℝ)) +
        (((((Finset.Icc s_lo s_hi).biUnion BgE).card : ℝ)) + ((((Finset.Icc s_lo s_hi).biUnion BgO).card : ℝ))) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ((Finset.Icc s_lo s_hi).biUnion BgE) ((Finset.Icc s_lo s_hi).biUnion BgO)
      have hnat : ((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card ≤
          ((Finset.Icc s_lo s_hi).biUnion SmE ∪ (Finset.Icc s_lo s_hi).biUnion SmO).card +
          (((Finset.Icc s_lo s_hi).biUnion BgE).card + ((Finset.Icc s_lo s_hi).biUnion BgO).card) := by omega
      exact_mod_cast hnat
    exact add_dyadic_fast_bound hcu hsm_le (add_dyadic_fast_bound le_rfl hbgE hbgO)

/-! ### Section 7b: Global `sufMinDrop`, Smart Global `B+C`, Global `R2`, and Slice Master Theorem -/

def isActiveDropV2 (S : Nat) (pw : Nat → Nat) (i : Nat) : Bool :=
  decide (1 ≤ i ∧ i < S ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1)

/-- Linear O(S) verifier certifying that `kBound k` is a sound lower bound on `min_{k ≤ i < S, active i} (i + pw i)`
    and satisfies `k + 2 ≤ kBound k` for every `k < S`. Replaces O(S²) runtime `sufMinDrop` in kernel proofs! -/
def checkSufBoundAux (S : Nat) (pw kBound : Nat → Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, curMin =>
    let m := if isActiveDropV2 S pw k then min (k + pw k) curMin else curMin
    decide (k + 2 ≤ kBound k) && decide (kBound k ≤ m) && checkSufBoundAux S pw kBound k m

def checkSufBound (S : Nat) (pw kBound : Nat → Nat) : Bool :=
  checkSufBoundAux S pw kBound S 1000

private theorem checkSufBoundAux_sound (S : Nat) (pw kBound : Nat → Nat) :
    ∀ (n curMin : Nat),
      checkSufBoundAux S pw kBound n curMin = true →
      (∀ k, k < n → k + 2 ≤ kBound k ∧ kBound k ≤ curMin ∧
        ∀ i, k ≤ i → i < n → isActiveDropV2 S pw i = true → kBound k ≤ i + pw i) := by
  intro n; induction n with
  | zero => intro _ _ k hk; omega
  | succ n ih =>
    intro curMin hchk k hk
    unfold checkSufBoundAux at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hge, hle⟩, hrest⟩ := hchk
    set m := if isActiveDropV2 S pw n then min (n + pw n) curMin else curMin
    have hm_le_cur : m ≤ curMin := by dsimp only [m]; split_ifs <;> [exact Nat.min_le_right _ _; exact le_rfl]
    by_cases hkn : k = n
    · rw [hkn]
      refine ⟨hge, hle.trans hm_le_cur, fun i hki hin hact => ?_⟩
      have hin' : i = n := by omega
      rw [hin'] at hact ⊢
      have hm_le : m ≤ n + pw n := by dsimp only [m]; rw [if_pos hact]; exact Nat.min_le_left _ _
      exact hle.trans hm_le
    · have hih := ih m hrest k (by omega)
      refine ⟨hih.1, hih.2.1.trans hm_le_cur, fun i hki hin hact => ?_⟩
      by_cases hin' : i = n
      · rw [hin'] at hact ⊢
        have hm_le : m ≤ n + pw n := by dsimp only [m]; rw [if_pos hact]; exact Nat.min_le_left _ _
        exact hih.2.1.trans hm_le
      · exact hih.2.2 i hki (by omega) hact

private theorem checkSufBound_sound (S : Nat) (pw kBound : Nat → Nat)
    (hchk : checkSufBound S pw kBound = true) (k : Nat) (hk : k < S) :
    k + 2 ≤ kBound k ∧ ∀ i, k ≤ i → i < S → isActiveDropV2 S pw i = true → kBound k ≤ i + pw i := by
  have h := checkSufBoundAux_sound S pw kBound S 1000 hchk k hk
  exact ⟨h.1, h.2.2⟩

theorem slices_all_nil {P : Nat × Nat × DyadicHi → Prop} : ∀ sl ∈ ([] : List (Nat × Nat × DyadicHi)), P sl :=
  fun _ h => absurd h (List.not_mem_nil)

theorem slices_all_cons {P : Nat × Nat × DyadicHi → Prop} {hd : Nat × Nat × DyadicHi} {tl : List (Nat × Nat × DyadicHi)}
    (h1 : P hd) (h2 : ∀ sl ∈ tl, P sl) : ∀ sl ∈ hd :: tl, P sl := by
  intro sl hsl; rcases List.mem_cons.mp hsl with rfl | htl
  · exact h1
  · exact h2 sl htl

/-- Computable per-drop `LateA + LateJ0` evaluator (`i > 1 + m`). -/
def evalLateAJ0V2 (m i d : Nat) (d_invT0 : DyadicHi) : DyadicHi :=
  let a := evalS3BalR10 (i - (1 + m)) (256 - d) 1 1 0 0 d_invT0
  let h := 256 - d
  let j0_a := (d_natR10 2).shift (-(i : Int))
  let j0_b := if d = 0 then DyadicHi.zero
              else
                let r_max := min (i - 2) (d - 1)
                ((d_natR10 2).shift (-((i - 1 - r_max : Nat) : Int))).add ((d_natR10 (r_max + 1)).shift (-(256 : Int)))
  let j0_c := if i + h < 257 then DyadicHi.one else DyadicHi.zero
  a.add ((j0_a.add j0_b).add j0_c)

/-- Computable slice evaluator for Early drops + Late `Case A` + `LateJ0` over `[lo, lo + len)`. -/
def evalDropAJ0SliceV2 (S m : Nat) (pw : Nat → Nat) (d_invT0 : DyadicHi) (lo : Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | len + 1 =>
    let n := lo + len
    let prev := evalDropAJ0SliceV2 S m pw d_invT0 lo len
    if isActiveDropV2 S pw n then
      let d := 257 - pw n
      let step := if 1 + m < n then evalLateAJ0V2 m n d d_invT0 else evalBadDropStepK0ZeroG4_R9 S pw n d
      dyAddFast prev step
    else prev

/-- Computable Smart Global `Case B + Case C` loop for fixed `q` over `cong = 1 .. n`.
    When `useB = true` (i.e. `q` is an active drop with `hB + 1 ≤ hC`), `GB ∪ GC` merges at full `Case B` strength! -/
def evalGlobalBCLoopV2 (t q hBC : Nat) (useB : Bool) (d_invT0 : DyadicHi) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let cong := n + 1
    let Lb := q - cong - t
    let e_bn := if useB then (boostERat cong).1 else 1
    let e_bd := if useB then (boostERat cong).2 else 1
    let o_h := if useB then hBC + 1 else hBC
    let o_bn := if useB then 1 else 4
    let o_bd := if useB then 1 else 3
    let c1 := dyMinIfLeft (decide (2560 ≤ 21 * hBC + 13 * Lb)) (evalS3BalR10 Lb hBC e_bn e_bd cong 1 d_invT0) (evalHarmBalR10 Lb hBC e_bn e_bd cong false)
    let c2 := dyMinIfLeft (decide (2560 ≤ 21 * cong + 13 * Lb)) (evalS3BalR10 Lb cong 3 2 cong 1 d_invT0) (evalHarmBalR10 Lb cong 3 2 cong false)
    let co1 := dyMinIfLeft (decide (2560 ≤ 21 * o_h + 13 * Lb)) (evalS3BalR10 Lb o_h o_bn o_bd cong 2 d_invT0) (evalHarmBalR10 Lb o_h o_bn o_bd cong true)
    let co2 := dyMinIfLeft (decide (2560 ≤ 21 * (cong + 1) + 13 * Lb)) (evalS3BalR10 Lb (cong + 1) 3 2 cong 2 d_invT0) (evalHarmBalR10 Lb (cong + 1) 3 2 cong true)
    let termE := dyMinFloor (decide (cong + 1 ≤ hBC)) (decide (hBC + 2 ≤ cong)) c1 c2
    let termO := dyMinFloor (decide (cong + 1 ≤ hBC)) (decide (hBC + 2 ≤ cong)) co1 co2
    dyAddFast (dyAddFast (evalGlobalBCLoopV2 t q hBC useB d_invT0 n) termE) termO

def evalGlobalBCAtQ (S m : Nat) (pw kBound : Nat → Nat) (d_invT0 : DyadicHi) (q : Nat) : DyadicHi :=
  let t := 1 + m
  let isD := isActiveDropV2 S pw q
  let kC := kBound (q + 1)
  let hasC := decide (kC < 1000)
  if !isD && !hasC then DyadicHi.zero
  else
    let hC := if hasC then kC - 1 - q else 1000
    let hB := if isD then pw q - 1 else 1000
    let useB := isD && decide (hB + 1 ≤ hC)
    let hBC := min hB hC
    if 129 ≤ hBC then DyadicHi.zero
    else
      let head := evalGlobalBCLoopV2 t q hBC useB d_invT0 (min (q - t) 48)
      let tail := if t + 49 ≤ q then
        (((d_HARM_E_r10.add d_HARM_O_r10).mul (d_natR10 80)).shift (-(48 : Int))).add
        ((d_HARM_REM_r10.mul (d_natR10 4)).shift (-(48 : Int)))
        else DyadicHi.zero
      dyAddFast head tail

def evalGlobalBCSliceV2 (S m : Nat) (pw kBound : Nat → Nat) (d_invT0 : DyadicHi) (lo : Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | len + 1 =>
    let q := lo + len
    dyAddFast (evalGlobalBCSliceV2 S m pw kBound d_invT0 lo len) (evalGlobalBCAtQ S m pw kBound d_invT0 q)

/-- Computable Global `R2` (`2a + 2b` merged) evaluator at `j0`. -/
def evalGlobalR2AtJ0 (m : Nat) (kBound : Nat → Nat) (j0 : Nat) : DyadicHi :=
  let t := 1 + m
  let kR := kBound (max (t + 1) (j0 + 1))
  if 1000 ≤ kR then DyadicHi.zero
  else if kR < j0 + 2 then DyadicHi.one
  else
    let hE := kR - 2 - j0
    if 257 ≤ hE then DyadicHi.zero
    else
      let r_pre := t - 2 - j0
      let s_lo := j0 + 1 - t
      let s_hi := j0 - 1
      if s_hi < s_lo ∨ j0 = 0 then DyadicHi.zero
      else if t ≤ j0 + 1 then
        if 1 ≤ hE then
          let v_tt := evalTightTickTR10 s_lo (hE - 1)
          if dyLeFast v_tt d_EPS_TT then v_tt
          else dyMinR10 v_tt (evalR2FixedRV2 t j0 hE 0 s_lo s_hi true)
        else evalR2FixedRV2 t j0 hE 0 s_lo s_hi true
      else evalR2FixedRV2 t j0 hE r_pre s_lo s_hi false

def evalGlobalR2SliceV2 (m : Nat) (kBound : Nat → Nat) (lo : Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | len + 1 =>
    let j0 := lo + len
    dyAddFast (evalGlobalR2SliceV2 m kBound lo len) (evalGlobalR2AtJ0 m kBound j0)

/-- Master V2 Global-Union soundness theorem for `Schedule27Core.lean`!
    Discharges `BadS_k0 ∪ ⋃ BadDrop_k0` via 3 independent slice lists (`slicesAJ0`, `slicesBC`, `slicesR2`). -/
theorem card_le_of_evalGlobalV2SlicesR10 (S m e tNum tDen : Nat) (pw kBound : Nat → Nat) (badSet : Finset Nat)
    (hS : S ≤ 512) (hm : 1 + m + 2 ≤ S) (htN : 0 < tNum) (htD : 0 < tDen)
    (hdrops_ok : ∀ i, 1 ≤ i → i < S → pw i < (if i = 0 then 258 else pw (i - 1)) → pw i < S - i + 1 →
      2 ≤ i ∧ 2 ≤ pw i ∧ pw i ≤ 257)
    (hkb : checkSufBound S pw kBound = true)
    (hcov : badSet ⊆ BadS_k0 S 0 ∪
      ((Finset.range S).filter (fun i => 1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1)).biUnion
        (fun i => BadDrop_k0 i (257 - pw i) (dropGap S pw i (257 - pw i)) 0))
    (slicesAJ0 slicesBC slicesR2 : List (Nat × Nat × DyadicHi))
    (hcovAJ0 : slicesCoverR10 0 S slicesAJ0 = true)
    (hcovBC : slicesCoverR10 (1 + m + 1) S slicesBC = true)
    (hcovR2 : slicesCoverR10 1 (S - 1) slicesR2 = true)
    (hslicesAJ0 : ∀ sl ∈ slicesAJ0,
      evalDropAJ0SliceV2 S m pw (((DyadicHi.ofRat tDen tNum).pow 7).shift (7 * (e : Int))) sl.1 (sl.2.1 - sl.1) = sl.2.2)
    (hslicesBC : ∀ sl ∈ slicesBC,
      evalGlobalBCSliceV2 S m pw kBound (((DyadicHi.ofRat tDen tNum).pow 7).shift (7 * (e : Int))) sl.1 (sl.2.1 - sl.1) = sl.2.2)
    (hslicesR2 : ∀ sl ∈ slicesR2,
      evalGlobalR2SliceV2 m kBound sl.1 (sl.2.1 - sl.1) = sl.2.2)
    (num den : Nat) (hden : 0 < den)
    (hle : ((((evalK0ZeroQ1_440_R9 S m e tNum tDen).add (slicesSumR10 slicesAJ0)).add
             (slicesSumR10 slicesBC)).add (slicesSumR10 slicesR2)).leRat num den = true) :
    (badSet.card : ℝ) ≤ (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ 256 := by
  set t : Nat := 1 + m
  set s : ℝ := ((tNum : ℝ) / (tDen : ℝ)) / (2 : ℝ) ^ e
  have hs : 0 < s := by dsimp only [s]; positivity
  set T0 : ℝ := s ^ 7
  have hT0 : 0 < T0 := pow_pos hs 7
  set d_invT0 := ((DyadicHi.ofRat tDen tNum).pow 7).shift (7 * (e : Int))
  have hinv : 1 / T0 ≤ d_invT0.toReal := by
    have ht7 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tDen tNum htN) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    have hrew : 1 / T0 = ((tDen : ℝ) / (tNum : ℝ)) ^ 7 * (2 : ℝ) ^ (7 * (e : Int)) := by
      dsimp only [T0, s]
      rw [show (7 * (e : Int)) = (((7 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (7 * e) = ((2 : ℝ) ^ e) ^ 7 by rw [mul_comm, pow_mul]]
      have htn : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htN)
      have htd : (tDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htD)
      field_simp
    rw [hrew]; exact (mul_le_mul_of_nonneg_right ht7 (by positivity)).trans (DyadicHi.shift_sound _ _)
  let dropPred : Nat → Prop := fun i => 1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1
  let dropIdx := (Finset.range S).filter dropPred
  let dropIdxLate := dropIdx.filter (fun i => t < i)
  have hisAct : ∀ i, i < S → (isActiveDropV2 S pw i = true ↔ dropPred i) := fun i hiS => by
    unfold isActiveDropV2; simp only [decide_eq_true_eq, dropPred]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hiS, h.2⟩⟩
  let LD : Nat → Finset Nat := fun i => LateDropS m i (257 - pw i) (dropGap S pw i (257 - pw i)) s
  -- Bucket 1: Early drops + LateA + LateJ0
  let AJ0_set : Nat → Finset Nat := fun i =>
    if t < i then (LD i).filter (LateDrop_P_A i) ∪ (LD i).filter (LateDrop_P_j0 i)
    else BadDrop_k0 i (257 - pw i) (dropGap S pw i (257 - pw i)) 0
  -- Bucket 2: Smart Global B+C indexed by q ∈ [t+1 .. S-1] and cong ∈ [1 .. q-t]
  let GB_qc : Nat → Nat → Finset Nat := fun q cong =>
    if isActiveDropV2 S pw q ∧ t < q ∧ 1 ≤ cong ∧ cong ≤ q - t then
      (LD q).filter (LateDrop_P_stay q (q - cong))
    else ∅
  let GC_qc : Nat → Nat → Finset Nat := fun q cong =>
    (dropIdxLate.filter (fun i => q + 1 ≤ i)).biUnion (fun i =>
      if 1 ≤ cong ∧ cong ≤ q - t then
        (LD i).filter (LateDrop_P_leave (q - cong) (cong - 1) (i - q - 1))
      else ∅)
  let GBC_q : Nat → Finset Nat := fun q => (Finset.Icc 1 (q - t)).biUnion (fun cong => GB_qc q cong ∪ GC_qc q cong)
  -- Bucket 3: Unified Global R2 (2a + 2b) indexed by j0 ∈ [1 .. S-2] and s_idx ∈ [s_lo .. s_hi]
  let GR2_j0s : Nat → Nat → Finset Nat := fun j0 s_idx =>
    (if isActiveDropV2 S pw (j0 + 1) ∧ t < j0 + 1 then (LD (j0 + 1)).filter (LateDrop_P_stay (j0 + 1) (j0 - s_idx)) else ∅) ∪
    (dropIdxLate.filter (fun i => j0 + 2 ≤ i)).biUnion (fun i =>
      (LD i).filter (LateDrop_P_leave (j0 - s_idx) s_idx (i - j0 - 2)))
  let GR2_j0 : Nat → Finset Nat := fun j0 => (Finset.Icc (j0 + 1 - t) (j0 - 1)).biUnion (GR2_j0s j0)
  -- Step 1: Global set covering!
  have hcov_all : badSet ⊆
      ((S1_tilde_R10 m ∪ S2_global m s) ∪ (BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s))) ∪
      (dropIdx.biUnion AJ0_set ∪ ((Finset.Ico (t + 1) S).biUnion GBC_q ∪ (Finset.Ico 1 (S - 1)).biUnion GR2_j0)) := by
    intro x hx
    rcases Finset.mem_union.mp (hcov hx) with hB | hE
    · by_cases h12 : x ∈ S1_tilde_R10 m ∪ S2_global m s
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h12)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB, h12⟩))
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hE
      have hiR := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hip := (Finset.mem_filter.mp hi).2
      have hact_i : isActiveDropV2 S pw i = true := (hisAct i hiR).mpr hip
      have hok_i := hdrops_ok i hip.1 hiR hip.2.1 hip.2.2
      by_cases hgt : t < i
      · by_cases h12 : x ∈ S1_tilde_R10 m ∪ S2_global m s
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h12)
        · have hxLD : x ∈ LD i := Finset.mem_sdiff.mpr ⟨hxi, h12⟩
          have hiLate : i ∈ dropIdxLate := Finset.mem_filter.mpr ⟨hi, hgt⟩
          obtain ⟨_, hcases⟩ := classify_late_drop hgt (by omega : 257 - pw i ≤ 255) hxLD
          rcases hcases with hj0 | hA | ⟨j, hj1, hji, hbal, hstay⟩ | ⟨j, s_idx, r, hj1, hjeq, hbal, hc1, hO1, huo, hlt2, hc2⟩
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, by dsimp only [AJ0_set]; rw [if_pos hgt]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxLD, hj0⟩)⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, by dsimp only [AJ0_set]; rw [if_pos hgt]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxLD, hA⟩)⟩))
          · by_cases hjt : t ≤ j
            · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, hiR⟩, ?_⟩)))
              refine Finset.mem_biUnion.mpr ⟨i - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_left _ ?_⟩
              dsimp only [GB_qc]; rw [if_pos ⟨hact_i, hgt, by omega, by omega⟩]
              exact Finset.mem_filter.mpr ⟨hxLD, by simpa only [show i - (i - j) = j by omega] using And.intro hbal hstay⟩
            · set j0 := i - 1
              set s_idx := j0 - j
              refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩)))
              refine Finset.mem_biUnion.mpr ⟨s_idx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_left _ ?_⟩
              have hj01 : j0 + 1 = i := by omega
              rw [hj01, if_pos ⟨hact_i, hgt⟩]
              exact Finset.mem_filter.mpr ⟨hxLD, by simpa only [show j0 - s_idx = j by omega] using And.intro hbal hstay⟩
          · by_cases hjt : t ≤ j
            · set q := j + s_idx + 1
              set cong := s_idx + 1
              refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩)))
              refine Finset.mem_biUnion.mpr ⟨cong, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ ?_⟩
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hiLate, by omega⟩, ?_⟩
              rw [if_pos ⟨by omega, by omega⟩]
              exact Finset.mem_filter.mpr ⟨hxLD, by
                simpa only [show q - cong = j by omega, show cong - 1 = s_idx by omega, show i - q - 1 = r by omega]
                  using And.intro hbal (And.intro hc1 (And.intro hO1 (And.intro huo (And.intro hlt2 hc2))))⟩
            · set j0 := j + s_idx
              refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩)))
              refine Finset.mem_biUnion.mpr ⟨s_idx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ ?_⟩
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hiLate, by omega⟩, ?_⟩
              exact Finset.mem_filter.mpr ⟨hxLD, by
                simpa only [show j0 - s_idx = j by omega, show i - j0 - 2 = r by omega]
                  using And.intro hbal (And.intro hc1 (And.intro hO1 (And.intro huo (And.intro hlt2 hc2))))⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, by dsimp only [AJ0_set]; rw [if_neg hgt]; exact hxi⟩))
  -- Step 2: Cardinality split
  have hcard_all : (badSet.card : ℝ) ≤
      (((S1_tilde_R10 m).card : ℝ) + ((S2_global m s).card : ℝ) + ((BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s)).card : ℝ)) +
      (∑ i ∈ dropIdx, ((AJ0_set i).card : ℝ)) +
      (∑ q ∈ Finset.Ico (t + 1) S, ((GBC_q q).card : ℝ)) +
      (∑ j0 ∈ Finset.Ico 1 (S - 1), ((GR2_j0 j0).card : ℝ)) := by
    have h1 := (Finset.card_le_card hcov_all).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (S1_tilde_R10 m ∪ S2_global m s) (BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s))
    have h3 := Finset.card_union_le (S1_tilde_R10 m) (S2_global m s)
    have h4 := Finset.card_union_le (dropIdx.biUnion AJ0_set) ((Finset.Ico (t + 1) S).biUnion GBC_q ∪ (Finset.Ico 1 (S - 1)).biUnion GR2_j0)
    have h5 := Finset.card_union_le ((Finset.Ico (t + 1) S).biUnion GBC_q) ((Finset.Ico 1 (S - 1)).biUnion GR2_j0)
    have h6 := Finset.card_biUnion_le (s := dropIdx) (t := AJ0_set)
    have h7 := Finset.card_biUnion_le (s := Finset.Ico (t + 1) S) (t := GBC_q)
    have h8 := Finset.card_biUnion_le (s := Finset.Ico 1 (S - 1)) (t := GR2_j0)
    have hnat : badSet.card ≤
        (((S1_tilde_R10 m).card + (S2_global m s).card) + (BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s)).card) +
        (∑ i ∈ dropIdx, (AJ0_set i).card) + (∑ q ∈ Finset.Ico (t + 1) S, (GBC_q q).card) + (∑ j0 ∈ Finset.Ico 1 (S - 1), (GR2_j0 j0).card) := by omega
    exact_mod_cast hnat
  -- Step 3: Generic slice-list accumulator helper!
  have hlist_gen : ∀ (lo0 hi0 : Nat) (F_set : Nat → ℝ) (F_eval : Nat → Nat → DyadicHi) (ls : List (Nat × Nat × DyadicHi)),
      (∀ lo len, lo0 ≤ lo → lo + len ≤ hi0 → (∑ idx ∈ Finset.Ico lo (lo + len), F_set idx) ≤ (F_eval lo len).toReal * (2 : ℝ) ^ 256) →
      slicesCoverR10 lo0 hi0 ls = true →
      (∀ sl ∈ ls, F_eval sl.1 (sl.2.1 - sl.1) = sl.2.2) →
      (∑ idx ∈ Finset.Ico lo0 hi0, F_set idx) ≤ (slicesSumR10 ls).toReal * (2 : ℝ) ^ 256 := by
    intro lo0 hi0 F_set F_eval ls hseg hcovL hls
    suffices h : ∀ (cur : Nat) (rem : List (Nat × Nat × DyadicHi)),
        lo0 ≤ cur → slicesCoverR10 cur hi0 rem = true → (∀ sl ∈ rem, F_eval sl.1 (sl.2.1 - sl.1) = sl.2.2) →
        (∑ idx ∈ Finset.Ico cur hi0, F_set idx) ≤ (slicesSumR10 rem).toReal * (2 : ℝ) ^ 256 from h lo0 ls le_rfl hcovL hls
    intro cur rem; induction rem generalizing cur with
    | nil =>
      intro _ hc _; simp only [slicesCoverR10, beq_iff_eq] at hc; subst hc; simp [slicesSumR10, DyadicHi.toReal_zero]
    | cons hd tl ih =>
      rcases hd with ⟨lo, hi, b⟩
      intro hlo0 hc hsl
      simp only [slicesCoverR10, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hlo, hch⟩, hhi⟩, hrest⟩ := hc
      rcases hlo with rfl
      have hhead := hseg lo (hi - lo) hlo0 (by omega)
      rw [show lo + (hi - lo) = hi by omega, hsl (lo, hi, b) List.mem_cons_self] at hhead
      have htl := ih hi (by omega) hrest (fun sl hsl' => hsl sl (List.mem_cons_of_mem _ hsl'))
      have hunion : Finset.Ico lo hi0 = Finset.Ico lo hi ∪ Finset.Ico hi hi0 := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico lo hi) (Finset.Ico hi hi0) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj, slicesSumR10]
      exact add_dyadic_bound le_rfl hhead htl
  -- Step 4: Bound AJ0 slices!
  have hAJ0_le : (∑ i ∈ dropIdx, ((AJ0_set i).card : ℝ)) ≤ (slicesSumR10 slicesAJ0).toReal * (2 : ℝ) ^ 256 := by
    have hrew : (∑ i ∈ dropIdx, ((AJ0_set i).card : ℝ)) =
        ∑ i ∈ Finset.Ico 0 S, if isActiveDropV2 S pw i then ((AJ0_set i).card : ℝ) else 0 := by
      have h0 : Finset.Ico 0 S = Finset.range S := by ext k; simp only [Finset.mem_Ico, Finset.mem_range]; omega
      rw [h0, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext k; simp only [dropIdx, Finset.mem_filter, Finset.mem_range]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hisAct k h1).mpr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hisAct k h1).mp h2⟩⟩) (fun _ _ => rfl)
    rw [hrew]
    refine hlist_gen 0 S (fun i => if isActiveDropV2 S pw i then ((AJ0_set i).card : ℝ) else 0)
      (evalDropAJ0SliceV2 S m pw d_invT0) slicesAJ0 ?_ hcovAJ0 hslicesAJ0
    intro lo len _ hleS; induction len with
    | zero => simp [evalDropAJ0SliceV2, DyadicHi.toReal_zero]
    | succ len ih =>
      have hih := ih (by omega)
      set n := lo + len
      have hico : Finset.Ico lo (lo + (len + 1)) = insert n (Finset.Ico lo n) := by ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), evalDropAJ0SliceV2]; dsimp only
      by_cases hact : isActiveDropV2 S pw n = true
      · rw [if_pos hact, if_pos hact]
        have hp := (hisAct n (by omega)).mp hact
        have hok := hdrops_ok n hp.1 (by omega) hp.2.1 hp.2.2
        have hstep : ((AJ0_set n).card : ℝ) ≤
            (if t < n then evalLateAJ0V2 m n (257 - pw n) d_invT0 else evalBadDropStepK0ZeroG4_R9 S pw n (257 - pw n)).toReal * (2 : ℝ) ^ 256 := by
          dsimp only [AJ0_set]; split_ifs with hgt
          · have hA := lateDrop_A_sound m n (257 - pw n) (dropGap S pw n (257 - pw n)) hgt (by omega) s hs d_invT0 hinv
            have hJ := lateDrop_j0_sound m n (257 - pw n) (dropGap S pw n (257 - pw n)) hgt (by omega) s
            have hcu : ((((LD n).filter (LateDrop_P_A n) ∪ (LD n).filter (LateDrop_P_j0 n)).card : ℝ)) ≤
                (((LD n).filter (LateDrop_P_A n)).card : ℝ) + (((LD n).filter (LateDrop_P_j0 n)).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
            unfold evalLateAJ0V2; dsimp only; exact add_dyadic_bound hcu hA hJ
          · exact evalBadDropStepK0ZeroG4_R9_sound S pw n (257 - pw n) hp.1 (by omega) (by omega)
        exact add_dyadic_fast_bound (le_of_eq (add_comm _ _)) hih hstep
      · rw [if_neg hact, if_neg hact, zero_add]; exact hih
  -- Step 5: Bound Smart Global B+C slices!
  have hBC_per_q : ∀ q ∈ Finset.Ico (t + 1) S, ((GBC_q q).card : ℝ) ≤ (evalGlobalBCAtQ S m pw kBound d_invT0 q).toReal * (2 : ℝ) ^ 256 := by
    intro q hq; obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Ico.mp hq
    unfold evalGlobalBCAtQ; dsimp only
    set isD := isActiveDropV2 S pw q
    set kC := kBound (q + 1)
    set hasC := decide (kC < 1000)
    -- Common facts for any x ∈ GB_qc q cong ∪ GC_qc q cong!
    have hmem_facts : ∀ cong ∈ Finset.Icc 1 (q - t), ∀ x ∈ GB_qc q cong ∪ GC_qc q cong,
        let j := q - cong
        let zj := SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)
        (isD = true ∨ hasC = true) ∧
        x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
        0 < zj.u ∧ inBal zj.u zj.v ∧
        (T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
              ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
              psiB4625_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                          ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) ∧
        (let hC := if hasC then kC - 1 - q else 1000
         let hB := if isD then pw q - 1 else 1000
         let useB := isD && decide (hB + 1 ≤ hC)
         let hBC := min hB hC
         (zj.u % 2 = 0 ∧ zj.u < zj.v ∧ 2 ^ cong ∣ zj.u ∧
          (if useB then (boostERat cong).1 else 1) * 2 ^ hBC ≤ (if useB then (boostERat cong).2 else 1) * (zj.u + zj.v) ∧
          2 ^ hBC ≤ zj.u + zj.v ∧ 3 * 2 ^ cong ≤ 2 * (zj.u + zj.v)) ∨
         (zj.u % 2 = 1 ∧ zj.u ≠ zj.v ∧ (2 ^ cong : Int) ∣ ((zj.u : Int) - (zj.v : Int)) ∧
          (if useB then 1 else 4) * 2 ^ (if useB then hBC + 1 else hBC) ≤ (if useB then 1 else 3) * (zj.u + zj.v) ∧
          2 ^ hBC ≤ zj.u + zj.v ∧ 3 * 2 ^ (cong + 1) ≤ 2 * (zj.u + zj.v))) := by
      intro cong hcong x hx; obtain ⟨hc1, hcq⟩ := Finset.mem_Icc.mp hcong
      rcases Finset.mem_union.mp hx with hxB | hxC
      · dsimp only [GB_qc] at hxB
        split_ifs at hxB with hBcond
        · have hxLD := (Finset.mem_filter.mp hxB).1
          have hst_p := (Finset.mem_filter.mp hxB).2
          have hpq := (hisAct q hq_hi).mp hBcond.1
          have hokq := hdrops_ok q hpq.1 hq_hi hpq.2.1 hpq.2.2
          obtain ⟨hf, _⟩ := classify_late_drop hBcond.2.1 (by omega : 257 - pw q ≤ 255) hxLD
          have hst := lateDrop_stay_facts hBcond.2.1 (by omega : 257 - pw q ≤ 255) (q - cong) (by omega) (by omega) x hxLD hst_p
          have hq_c : q - (q - cong) = cong := by omega
          have hhB_eq : 256 - (257 - pw q) = pw q - 1 := by omega
          have halive_j := iter_alive_of_u_ne_zero _ (by omega : q - cong ≤ q) (Nat.ne_of_gt hf.2.2.2.1)
          refine ⟨Or.inl hBcond.1, hf.1, hf.2.1, hf.2.2.1, halive_j, hst_p.1, hf.2.2.2.2.2.2, ?_⟩
          have hBC_le : min (if isD then pw q - 1 else 1000) (if hasC then kC - 1 - q else 1000) ≤ pw q - 1 := by
            rw [if_pos hBcond.1]; exact Nat.min_le_left _ _
          have hpow_le : 2 ^ min (if isD then pw q - 1 else 1000) (if hasC then kC - 1 - q else 1000) ≤ 2 ^ (pw q - 1) :=
            Nat.pow_le_pow_right (by decide) hBC_le
          rcases hst with ⟨he, hlt, hdvd, hboost, hsum, hfl⟩ | ⟨huo, hne, hdvd, hsum, hfl⟩
          · left; rw [hq_c] at hdvd hboost hfl; rw [hhB_eq] at hboost hsum
            refine ⟨he, hlt, hdvd, ?_, hpow_le.trans hsum, hfl⟩
            dsimp only
            by_cases huB : (isD && decide ((if isD = true then pw q - 1 else 1000) + 1 ≤ if hasC = true then kC - 1 - q else 1000)) = true
            · rw [if_pos huB, if_pos huB]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at huB
              have hmin_eq : min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) = pw q - 1 := by
                rw [if_pos hBcond.1] at huB ⊢; exact Nat.min_eq_left (by omega)
              rw [hmin_eq]; exact hboost
            · rw [if_neg huB, if_neg huB]; simpa only [one_mul] using hpow_le.trans hsum
          · right; rw [hq_c] at hdvd hfl; rw [hhB_eq] at hsum
            refine ⟨huo, hne, hdvd, ?_, (hpow_le.trans (by rw [pow_succ'] at hsum; omega)), hfl⟩
            dsimp only
            by_cases huB : (isD && decide ((if isD = true then pw q - 1 else 1000) + 1 ≤ if hasC = true then kC - 1 - q else 1000)) = true
            · rw [if_pos huB, if_pos huB, if_pos huB]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at huB
              have hmin_eq : min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) = pw q - 1 := by
                rw [if_pos hBcond.1] at huB ⊢; exact Nat.min_eq_left (by omega)
              rw [hmin_eq]; simpa only [one_mul] using hsum
            · rw [if_neg huB, if_neg huB, if_neg huB]
              have h2p : 2 ^ (min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) + 1) ≤ 2 ^ (pw q - 1 + 1) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ'] at h2p; omega
        · exact absurd hxB (Finset.notMem_empty _)
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxC
        have hiLate := (Finset.mem_filter.mp hi).1; have hqi := (Finset.mem_filter.mp hi).2
        have hi_idx := (Finset.mem_filter.mp hiLate).1; have hti := (Finset.mem_filter.mp hiLate).2
        have hiR := Finset.mem_range.mp (Finset.mem_filter.mp hi_idx).1
        have hip := (Finset.mem_filter.mp hi_idx).2
        have hact_i : isActiveDropV2 S pw i = true := (hisAct i hiR).mpr hip
        have hok_i := hdrops_ok i hip.1 hiR hip.2.1 hip.2.2
        rw [if_pos ⟨hc1, hcq⟩] at hxi
        have hxLD := (Finset.mem_filter.mp hxi).1
        have hlv_p := (Finset.mem_filter.mp hxi).2
        obtain ⟨hf, _⟩ := classify_late_drop hti (by omega : 257 - pw i ≤ 255) hxLD
        have hlv := (lateDrop_leave_facts hti (by omega : 257 - pw i ≤ 255) (q - cong) (cong - 1) (i - q - 1)
          (by omega) (by omega) x hxLD hlv_p).2
        have hkC_le : kC ≤ i + pw i := (checkSufBound_sound S pw kBound hkb (q + 1) (by omega)).2 i hqi hiR hact_i
        have hhasC : hasC = true := by dsimp only [hasC]; rw [decide_eq_true_eq]; omega
        have hhr_eq : (256 - (257 - pw i)) + (i - q - 1) + 1 = i + pw i - 1 - q := by omega
        have hhC_le : kC - 1 - q ≤ i + pw i - 1 - q := by omega
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : q - cong ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        refine ⟨Or.inr hhasC, hf.1, hf.2.1, hf.2.2.1, halive_j, hlv_p.1, hf.2.2.2.2.2.2, ?_⟩
        have hBC_le_C : min (if isD then pw q - 1 else 1000) (if hasC then kC - 1 - q else 1000) ≤ kC - 1 - q := by
          rw [if_pos hhasC]; exact Nat.min_le_right _ _
        have hpow_C : 2 ^ (kC - 1 - q) ≤ 2 ^ (i + pw i - 1 - q) := Nat.pow_le_pow_right (by decide) hhC_le
        have hpow_BC : 2 ^ min (if isD then pw q - 1 else 1000) (if hasC then kC - 1 - q else 1000) ≤ 2 ^ (kC - 1 - q) :=
          Nat.pow_le_pow_right (by decide) hBC_le_C
        rcases hlv with ⟨he, hlt, hdvd, hsum, hfl⟩ | ⟨huo, hne, hdvd, hsum, hfl⟩
        · left; rw [show cong - 1 + 1 = cong by omega] at hdvd hfl; rw [hhr_eq] at hsum
          refine ⟨he, hlt, hdvd, ?_, (hpow_BC.trans hpow_C).trans hsum, hfl⟩
          dsimp only
          by_cases huB : (isD && decide ((if isD = true then pw q - 1 else 1000) + 1 ≤ if hasC = true then kC - 1 - q else 1000)) = true
          · rw [if_pos huB, if_pos huB]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at huB
            have hmin_le : min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) + 1 ≤ kC - 1 - q := by
              rw [if_pos huB.1, if_pos hhasC] at huB ⊢; omega
            have h2p : 2 * 2 ^ min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) ≤ 2 ^ (kC - 1 - q) := by
              rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hmin_le
            have hle2 := boostERat_le2 cong
            calc (boostERat cong).1 * 2 ^ min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000)
                ≤ (2 * (boostERat cong).2) * 2 ^ min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) := Nat.mul_le_mul_right _ hle2
              _ = (boostERat cong).2 * (2 * 2 ^ min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000)) := by ring
              _ ≤ (boostERat cong).2 * ((SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).v) :=
                  Nat.mul_le_mul_left _ (h2p.trans (hpow_C.trans hsum))
          · rw [if_neg huB, if_neg huB]; simpa only [one_mul] using (hpow_BC.trans hpow_C).trans hsum
        · right; rw [show cong - 1 + 1 = cong by omega] at hdvd; rw [show cong - 1 + 2 = cong + 1 by omega] at hfl; rw [hhr_eq] at hsum
          refine ⟨huo, hne, hdvd, ?_, by have := hpow_BC.trans hpow_C; omega, hfl⟩
          dsimp only
          by_cases huB : (isD && decide ((if isD = true then pw q - 1 else 1000) + 1 ≤ if hasC = true then kC - 1 - q else 1000)) = true
          · rw [if_pos huB, if_pos huB, if_pos huB]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at huB
            have hmin_le : min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) + 1 ≤ kC - 1 - q := by
              rw [if_pos huB.1, if_pos hhasC] at huB ⊢; omega
            have h2p : 2 ^ (min (if isD = true then pw q - 1 else 1000) (if hasC = true then kC - 1 - q else 1000) + 1) ≤ 2 ^ (i + pw i - 1 - q) :=
              (Nat.pow_le_pow_right (by decide) hmin_le).trans hpow_C
            omega
          · rw [if_neg huB, if_neg huB, if_neg huB]; have := hpow_BC.trans hpow_C; omega
    by_cases hnone : (!isD && !hasC) = true
    · rw [if_pos hnone, DyadicHi.toReal_zero, zero_mul]
      have hemp : GBC_q q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        obtain ⟨cong, hcong, hxc⟩ := Finset.mem_biUnion.mp hx
        have h1 := (hmem_facts cong hcong x hxc).1
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnone
        rcases h1 with h | h <;> simp_all
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    · rw [if_neg hnone]
      set hC := if hasC then kC - 1 - q else 1000
      set hB := if isD then pw q - 1 else 1000
      set useB := isD && decide (hB + 1 ≤ hC)
      set hBC := min hB hC
      by_cases h129 : 129 ≤ hBC
      · rw [if_pos h129, DyadicHi.toReal_zero, zero_mul]
        have hemp : GBC_q q = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
          obtain ⟨cong, hcong, hxc⟩ := Finset.mem_biUnion.mp hx
          have hf := hmem_facts cong hcong x hxc
          obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.2.1
          have hup := bal_upper_from_t (by have := (Finset.mem_Icc.mp hcong).2; omega : t ≤ q - cong) hx0 hxp hf.2.2.1 hf.2.2.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1
          have hlt129 := bal_lt_hi_oct hup.1
          have hge129 : 2 ^ 129 ≤ (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).v := by
            have hpow : 2 ^ 129 ≤ 2 ^ hBC := Nat.pow_le_pow_right (by decide) h129
            have hsum' : 2 ^ hBC ≤ (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).v := by
              rcases hf.2.2.2.2.2.2.2 with ⟨_, _, _, _, hsum, _⟩ | ⟨_, _, _, _, hsum, _⟩ <;> exact hsum
            exact hpow.trans hsum'
          have hle129 : 2 ^ (129 - (q - cong - (1 + m)) / 2) ≤ 2 ^ 129 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]
      · rw [if_neg h129]
        let S_head := (Finset.Icc 1 (min (q - t) 48)).biUnion (fun cong => GB_qc q cong ∪ GC_qc q cong)
        let S_tail := (Finset.Icc 49 (q - t)).biUnion (fun cong => GB_qc q cong ∪ GC_qc q cong)
        have hcovHT : GBC_q q ⊆ S_head ∪ S_tail := by
          intro x hx; obtain ⟨cong, hcong, hxc⟩ := Finset.mem_biUnion.mp hx; obtain ⟨hc1, hcq⟩ := Finset.mem_Icc.mp hcong
          by_cases h48 : cong ≤ 48
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨cong, Finset.mem_Icc.mpr ⟨hc1, by omega⟩, hxc⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cong, Finset.mem_Icc.mpr ⟨by omega, hcq⟩, hxc⟩)
        have hcuHT : ((GBC_q q).card : ℝ) ≤ (S_head.card : ℝ) + (S_tail.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcovHT).trans (Finset.card_union_le _ _)
        -- Head bound by induction on n ≤ min (q - t) 48
        have hhead_le : ∀ n ≤ min (q - t) 48,
            ((((Finset.Icc 1 n).biUnion (fun cong => GB_qc q cong ∪ GC_qc q cong)).card : ℝ)) ≤
              (evalGlobalBCLoopV2 t q hBC useB d_invT0 n).toReal * (2 : ℝ) ^ 256 := by
          intro n hn; induction n with
          | zero => simp [evalGlobalBCLoopV2, DyadicHi.toReal_zero]
          | succ n ih =>
            set cong := n + 1
            set Lb := q - cong - t
            have hj_eq : t + Lb = q - cong := by omega
            have hc_mem : cong ∈ Finset.Icc 1 (q - t) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            set SE := (GB_qc q cong ∪ GC_qc q cong).filter (fun x => (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
            set SO := (GB_qc q cong ∪ GC_qc q cong).filter (fun x => (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
            have hcovN : (Finset.Icc 1 cong).biUnion (fun c => GB_qc q c ∪ GC_qc q c) ⊆
                ((Finset.Icc 1 n).biUnion (fun c => GB_qc q c ∪ GC_qc q c) ∪ SE) ∪ SO := by
              intro x hx; obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hc
              by_cases hcn : c ≤ n
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_Icc.mpr ⟨h1, hcn⟩, hxc⟩))
              · have : c = cong := by omega
                subst this
                by_cases he : (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxc, he⟩))
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxc, by omega⟩)
            have hSE_gen : ∀ (tryS3 : Bool) hb_h bn bd, 0 < bd → bd ≤ bn →
                (∀ x ∈ SE, bn * 2 ^ hb_h ≤ bd * ((SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u +
                                                 (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).v)) →
                (SE.card : ℝ) ≤ (dyMinIfLeft tryS3 (evalS3BalR10 Lb hb_h bn bd cong 1 d_invT0) (evalHarmBalR10 Lb hb_h bn bd cong false)).toReal * (2 : ℝ) ^ 256 := by
              intro tryS3 hb_h bn bd hbd hbn hfl
              refine dyMinIfLeft_sound ?_ ?_
              · have h1 := bal_S3_bound_E m Lb hb_h bn bd cong T0 hT0 hbd hbn (by omega) SE (fun x hx => by
                  have hxc := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
                  have hf := hmem_facts cong hc_mem x hxc
                  rcases hf.2.2.2.2.2.2.2 with ⟨_, hlt, hdvd, _, _, _⟩ | ⟨huo, _⟩
                  · rw [hj_eq]; exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hlt, hdvd, hfl x hx, hf.2.2.2.2.2.2.1⟩
                  · omega)
                have h2 := evalS3BalR10_sound_E Lb hb_h bn bd cong T0 hT0 d_invT0 hinv hbd hbn
                exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
              · have h1 := bal_harm_bound_E (q - cong) Lb hb_h bn bd cong (by omega) hbd hbn (by omega) SE (fun x hx => by
                  have hxc := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
                  have hf := hmem_facts cong hc_mem x hxc
                  obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.2.1
                  have hup := bal_upper_from_t (by omega : t ≤ q - cong) hx0 hxp hf.2.2.1 hf.2.2.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1
                  rw [show q - cong - t = Lb by omega] at hup
                  rcases hf.2.2.2.2.2.2.2 with ⟨_, hlt, hdvd, _, _, _⟩ | ⟨huo, _⟩
                  · exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hup.2, hup.1, hlt, hdvd, hfl x hx⟩
                  · omega)
                have h2 := evalHarmBalR10_sound Lb hb_h bn bd cong false
                simp only [Bool.false_eq_true, ↓reduceIte] at h2
                exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
            have hSO_gen : ∀ (tryS3 : Bool) hb_h bn bd, 0 < bd → bd ≤ bn →
                (∀ x ∈ SO, bn * 2 ^ hb_h ≤ bd * ((SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u +
                                                 (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).v)) →
                (SO.card : ℝ) ≤ (dyMinIfLeft tryS3 (evalS3BalR10 Lb hb_h bn bd cong 2 d_invT0) (evalHarmBalR10 Lb hb_h bn bd cong true)).toReal * (2 : ℝ) ^ 256 := by
              intro tryS3 hb_h bn bd hbd hbn hfl
              refine dyMinIfLeft_sound ?_ ?_
              · have h1 := bal_S3_bound_O m Lb hb_h bn bd cong T0 hT0 hbd hbn (by omega) SO (fun x hx => by
                  have hxc := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
                  have hf := hmem_facts cong hc_mem x hxc
                  rcases hf.2.2.2.2.2.2.2 with ⟨he, _⟩ | ⟨huo, _, hdvd, _, _, _⟩
                  · omega
                  · rw [hj_eq]; exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, huo, hdvd, hfl x hx, hf.2.2.2.2.2.2.1⟩)
                have h2 := evalS3BalR10_sound_O Lb hb_h bn bd cong T0 hT0 d_invT0 hinv hbd hbn
                exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
              · have h1 := bal_harm_bound_O (q - cong) Lb hb_h bn bd cong (by omega) hbd hbn (by omega) SO (fun x hx => by
                  have hxc := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
                  have hf := hmem_facts cong hc_mem x hxc
                  obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.2.1
                  have hup := bal_upper_from_t (by omega : t ≤ q - cong) hx0 hxp hf.2.2.1 hf.2.2.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1
                  rw [show q - cong - t = Lb by omega] at hup
                  rcases hf.2.2.2.2.2.2.2 with ⟨he, _⟩ | ⟨huo, _, hdvd, _, _, _⟩
                  · omega
                  · exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hup.2, hup.1, huo, hdvd, hfl x hx⟩)
                have h2 := evalHarmBalR10_sound Lb hb_h bn bd cong true
                simp only [↓reduceIte] at h2
                exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
            have hE_ok : 0 < (if useB then (boostERat cong).2 else 1) ∧ (if useB then (boostERat cong).2 else 1) ≤ (if useB then (boostERat cong).1 else 1) := by
              cases useB <;> simp [boostERat_spec]
            have hO_ok : 0 < (if useB then 1 else 3) ∧ (if useB then 1 else 3) ≤ (if useB then 1 else 4) := by
              cases useB <;> decide
            have hbE := dyMinFloor_sound (use1 := decide (cong + 1 ≤ hBC)) (use2 := decide (hBC + 2 ≤ cong))
              (hSE_gen (decide (2560 ≤ 21 * hBC + 13 * Lb)) hBC (if useB then (boostERat cong).1 else 1) (if useB then (boostERat cong).2 else 1) hE_ok.1 hE_ok.2 (fun x hx => by
                have hf := hmem_facts cong hc_mem x (Finset.mem_filter.mp hx).1
                have he := (Finset.mem_filter.mp hx).2
                rcases hf.2.2.2.2.2.2.2 with ⟨_, _, _, h1, _, _⟩ | ⟨huo, _⟩
                · exact h1
                · omega))
              (hSE_gen (decide (2560 ≤ 21 * cong + 13 * Lb)) cong 3 2 (by decide) (by decide) (fun x hx => by
                have hf := hmem_facts cong hc_mem x (Finset.mem_filter.mp hx).1
                have he := (Finset.mem_filter.mp hx).2
                rcases hf.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, hfl⟩ | ⟨huo, _⟩
                · exact hfl
                · omega))
            have hbO := dyMinFloor_sound (use1 := decide (cong + 1 ≤ hBC)) (use2 := decide (hBC + 2 ≤ cong))
              (hSO_gen (decide (2560 ≤ 21 * (if useB then hBC + 1 else hBC) + 13 * Lb)) (if useB then hBC + 1 else hBC) (if useB then 1 else 4) (if useB then 1 else 3) hO_ok.1 hO_ok.2 (fun x hx => by
                have hf := hmem_facts cong hc_mem x (Finset.mem_filter.mp hx).1
                have ho := (Finset.mem_filter.mp hx).2
                rcases hf.2.2.2.2.2.2.2 with ⟨he, _⟩ | ⟨_, _, _, h1, _, _⟩
                · omega
                · exact h1))
              (hSO_gen (decide (2560 ≤ 21 * (cong + 1) + 13 * Lb)) (cong + 1) 3 2 (by decide) (by decide) (fun x hx => by
                have hf := hmem_facts cong hc_mem x (Finset.mem_filter.mp hx).1
                have ho := (Finset.mem_filter.mp hx).2
                rcases hf.2.2.2.2.2.2.2 with ⟨he, _⟩ | ⟨_, _, _, _, _, hfl⟩
                · omega
                · exact hfl))
            have hih := ih (by omega)
            have hcuN : ((((Finset.Icc 1 cong).biUnion (fun c => GB_qc q c ∪ GC_qc q c)).card : ℝ)) ≤
                ((((Finset.Icc 1 n).biUnion (fun c => GB_qc q c ∪ GC_qc q c)).card : ℝ) + (SE.card : ℝ)) + (SO.card : ℝ) := by
              have h1 := (Finset.card_le_card hcovN).trans (Finset.card_union_le _ _)
              have h2 := Finset.card_union_le ((Finset.Icc 1 n).biUnion (fun c => GB_qc q c ∪ GC_qc q c)) SE
              have hnat : ((Finset.Icc 1 cong).biUnion (fun c => GB_qc q c ∪ GC_qc q c)).card ≤
                  (((Finset.Icc 1 n).biUnion (fun c => GB_qc q c ∪ GC_qc q c)).card + SE.card) + SO.card := by omega
              exact_mod_cast hnat
            unfold evalGlobalBCLoopV2; dsimp only
            exact add_dyadic_fast_bound hcuN (add_dyadic_fast_bound le_rfl hih hbE) hbO
        -- Tail bound (cong ≥ 49)
        have htail_le : (S_tail.card : ℝ) ≤
            (if t + 49 ≤ q then
              (((d_HARM_E_r10.add d_HARM_O_r10).mul (d_natR10 80)).shift (-(48 : Int))).add
              ((d_HARM_REM_r10.mul (d_natR10 4)).shift (-(48 : Int)))
             else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
          split_ifs with h49
          · let SE : Nat → Finset Nat := fun idx => (GB_qc q (49 + idx) ∪ GC_qc q (49 + idx)).filter
              (fun x => (SkywalkNat.step^[q - (49 + idx)] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
            let SO : Nat → Finset Nat := fun idx => (GB_qc q (49 + idx) ∪ GC_qc q (49 + idx)).filter
              (fun x => (SkywalkNat.step^[q - (49 + idx)] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
            have hcovT : S_tail ⊆ (Finset.range (q - t - 48)).biUnion SE ∪ (Finset.range (q - t - 48)).biUnion SO := by
              intro x hx; obtain ⟨cong, hcong, hxc⟩ := Finset.mem_biUnion.mp hx; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hcong
              by_cases he : (SkywalkNat.step^[q - cong] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
              · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨cong - 49, Finset.mem_range.mpr (by omega),
                  by dsimp only [SE]; rw [show 49 + (cong - 49) = cong by omega]; exact Finset.mem_filter.mpr ⟨hxc, he⟩⟩)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨cong - 49, Finset.mem_range.mpr (by omega),
                  by dsimp only [SO]; rw [show 49 + (cong - 49) = cong by omega]; exact Finset.mem_filter.mpr ⟨hxc, by omega⟩⟩)
            have hbt := harm_cong_tail_49_bound (q - t - 48) (fun idx => q - (49 + idx)) SE SO (fun idx hidx => by dsimp only; omega)
              (fun idx hidx x hx => by
                have hxc := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
                have hf := hmem_facts (49 + idx) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) x hxc
                obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.2.1
                have hup := bal_upper_from_t (by omega : t ≤ q - (49 + idx)) hx0 hxp hf.2.2.1 hf.2.2.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1
                rcases hf.2.2.2.2.2.2.2 with ⟨_, hlt, hdvd, _, _, _⟩ | ⟨huo, _⟩
                · exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hup.2, hlt, hdvd⟩
                · omega)
              (fun idx hidx x hx => by
                have hxc := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
                have hf := hmem_facts (49 + idx) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) x hxc
                obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.2.1
                have hup := bal_upper_from_t (by omega : t ≤ q - (49 + idx)) hx0 hxp hf.2.2.1 hf.2.2.2.2.1 hf.2.2.2.1 hf.2.2.2.2.2.1
                rcases hf.2.2.2.2.2.2.2 with ⟨he, _⟩ | ⟨huo, hne, hdvd, _, _, _⟩
                · omega
                · exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hup.2, huo, hne, hdvd⟩)
            exact ((Nat.cast_le.mpr (Finset.card_le_card hcovT)).trans hbt).trans ((mul_le_mul_of_nonneg_left tail49_sound (by positivity)).trans_eq (mul_comm _ _))
          · rw [DyadicHi.toReal_zero, zero_mul]
            have hemp : S_tail = ∅ := by dsimp only [S_tail]; rw [Finset.Icc_eq_empty (by omega), Finset.biUnion_empty]
            rw [hemp, Finset.card_empty, Nat.cast_zero]
        exact add_dyadic_fast_bound hcuHT (hhead_le (min (q - t) 48) le_rfl) htail_le
  have hBC_le : (∑ q ∈ Finset.Ico (t + 1) S, ((GBC_q q).card : ℝ)) ≤ (slicesSumR10 slicesBC).toReal * (2 : ℝ) ^ 256 := by
    refine hlist_gen (t + 1) S (fun q => ((GBC_q q).card : ℝ)) (evalGlobalBCSliceV2 S m pw kBound d_invT0) slicesBC ?_ hcovBC hslicesBC
    intro lo len hlo hleS; induction len with
    | zero => simp [evalGlobalBCSliceV2, DyadicHi.toReal_zero]
    | succ len ih =>
      have hih := ih (by omega)
      set q := lo + len
      have hico : Finset.Ico lo (lo + (len + 1)) = insert q (Finset.Ico lo q) := by ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), evalGlobalBCSliceV2]
      exact add_dyadic_fast_bound (le_of_eq (add_comm _ _)) hih (hBC_per_q q (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  -- Step 6: Bound Unified Global R2 (2a + 2b) slices!
  have hR2_per_j0 : ∀ j0 ∈ Finset.Ico 1 (S - 1), ((GR2_j0 j0).card : ℝ) ≤ (evalGlobalR2AtJ0 m kBound j0).toReal * (2 : ℝ) ^ 256 := by
    intro j0 hj0; obtain ⟨hj0_lo, hj0_hi⟩ := Finset.mem_Ico.mp hj0
    unfold evalGlobalR2AtJ0; dsimp only
    set kR := kBound (max (t + 1) (j0 + 1))
    set s_lo := j0 + 1 - t
    set s_hi := j0 - 1
    set r_pre := t - 2 - j0
    -- Common facts for any x ∈ GR2_j0s j0 s_idx (s_idx ∈ [s_lo .. s_hi])!
    have hR2_facts : ∀ s_idx ∈ Finset.Icc s_lo s_hi, ∀ x ∈ GR2_j0s j0 s_idx,
        kR < 1000 ∧ j0 + 2 ≤ kR ∧
        (let hE := kR - 2 - j0
         let j := j0 - s_idx
         let zj := SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)
         x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
         0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
         inBal zj.u zj.v ∧
         (t ≤ j0 + 1 →
            2 ^ s_lo ∣ (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
            (1 ≤ hE → 2 ^ (hE - 1) ≤ (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
            ∀ k ≤ t - (j + 1), inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                                    (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v) ∧
         (¬ t ≤ j0 + 1 →
            traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j) ∈
              r2SufList (decide (zj.u % 2 = 1)) s_idx true r_pre) ∧
         ((zj.u % 2 = 0 ∧ zj.u < zj.v ∧ 2 ^ (s_idx + 1) ∣ zj.u ∧ 2 ^ hE ≤ zj.u + zj.v) ∨
          (zj.u % 2 = 1 ∧ zj.u ≠ zj.v ∧ (2 ^ (s_idx + 1) : Int) ∣ ((zj.u : Int) - (zj.v : Int)) ∧
           4 * 2 ^ hE ≤ 3 * (zj.u + zj.v)))) := by
      intro s_idx hs_idx x hx; obtain ⟨hs_a, hs_b⟩ := Finset.mem_Icc.mp hs_idx
      rcases Finset.mem_union.mp hx with hx2a | hx2b
      · split_ifs at hx2a with h2ac
        · have hxLD := (Finset.mem_filter.mp hx2a).1
          have hst_p := (Finset.mem_filter.mp hx2a).2
          have hp1 := (hisAct (j0 + 1) (by omega)).mp h2ac.1
          have hok1 := hdrops_ok (j0 + 1) hp1.1 (by omega) hp1.2.1 hp1.2.2
          obtain ⟨hf, _⟩ := classify_late_drop h2ac.2 (by omega : 257 - pw (j0 + 1) ≤ 255) hxLD
          have hkR_both := checkSufBound_sound S pw kBound hkb (max (t + 1) (j0 + 1)) (by omega)
          have hkR_le : kR ≤ (j0 + 1) + pw (j0 + 1) := hkR_both.2 (j0 + 1) (by omega) (by omega) h2ac.1
          have hst := lateDrop_stay_facts h2ac.2 (by omega : 257 - pw (j0 + 1) ≤ 255) (j0 - s_idx) (by omega) (by omega) x hxLD hst_p
          have hpow_i : (j0 + 1) - (j0 - s_idx) = s_idx + 1 := by omega
          have hh_eq : 256 - (257 - pw (j0 + 1)) = pw (j0 + 1) - 1 := by omega
          have hkR_ge : j0 + 2 ≤ kR := by have := hkR_both.1; omega
          have hhE_le : kR - 2 - j0 ≤ pw (j0 + 1) - 1 := by omega
          refine ⟨by omega, hkR_ge, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hst_p.1, ?_, fun hnt => absurd (by omega) hnt, ?_⟩
          · intro _
            have hc1_t : ∀ k ≤ t - (j0 - s_idx + 1),
                inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s_idx + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                     (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s_idx + 1] (SkywalkNat.init x ECDSAAdd.p))).v :=
              fun k hk => hst_p.2 k (by omega)
            have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
            have hc1_post : ∀ k ≤ s_lo,
                inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u
                     (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).v := by
              intro k hk
              have h1 := hst_p.2 (k + (t - (j0 - s_idx + 1))) (by omega)
              rw [← Function.iterate_add_apply, show k + (t - (j0 - s_idx + 1)) + (j0 - s_idx + 1) = k + t by omega] at h1
              rwa [← Function.iterate_add_apply]
            have halive_post : 0 < (SkywalkNat.step^[s_lo] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
              rw [← Function.iterate_add_apply, show s_lo + t = j0 + 1 by omega]; exact hf.2.2.2.1
            obtain ⟨_, hu_p, hv_p⟩ := iter_C1_allE _ s_lo hval_t.1 hval_t.2.1 halive_post hc1_post
            rw [← Function.iterate_add_apply, show s_lo + t = j0 + 1 by omega] at hu_p hv_p
            refine ⟨⟨_, hu_p.symm⟩, ?_, hc1_t⟩
            intro hh1
            have hc1_end := hc1_post s_lo le_rfl
            rw [← Function.iterate_add_apply, show s_lo + t = j0 + 1 by omega] at hc1_end
            have hge := hf.2.2.2.2.2.1
            rw [hh_eq] at hge
            have h2p : 2 * 2 ^ (kR - 2 - j0 - 1) = 2 ^ (kR - 2 - j0) := by rw [← pow_succ']; congr 1; omega
            have hpow_le : 2 ^ (kR - 2 - j0) ≤ 2 ^ (pw (j0 + 1) - 1) := Nat.pow_le_pow_right (by decide) hhE_le
            unfold inC1 at hc1_end; rw [← hv_p]; omega
          · have hpow_le : 2 ^ (kR - 2 - j0) ≤ 2 ^ (pw (j0 + 1) - 1) := Nat.pow_le_pow_right (by decide) hhE_le
            rcases hst with ⟨he, hlt, hdvd, _, hsum, _⟩ | ⟨huo, hne, hdvd, hsum, _⟩
            · left; rw [hpow_i] at hdvd; rw [hh_eq] at hsum; exact ⟨he, hlt, hdvd, hpow_le.trans hsum⟩
            · right; rw [hpow_i] at hdvd; rw [hh_eq] at hsum
              have h2p : 2 ^ (kR - 2 - j0 + 1) ≤ 2 ^ (pw (j0 + 1) - 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ'] at h2p; exact ⟨huo, hne, hdvd, by omega⟩
        · exact absurd hx2a (Finset.notMem_empty _)
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx2b
        have hiLate := (Finset.mem_filter.mp hi).1; have hj2i := (Finset.mem_filter.mp hi).2
        have hi_idx := (Finset.mem_filter.mp hiLate).1; have hti := (Finset.mem_filter.mp hiLate).2
        have hiR := Finset.mem_range.mp (Finset.mem_filter.mp hi_idx).1
        have hip := (Finset.mem_filter.mp hi_idx).2
        have hact_i : isActiveDropV2 S pw i = true := (hisAct i hiR).mpr hip
        have hok_i := hdrops_ok i hip.1 hiR hip.2.1 hip.2.2
        have hxLD := (Finset.mem_filter.mp hxi).1
        have hlv_p := (Finset.mem_filter.mp hxi).2
        obtain ⟨hf, _⟩ := classify_late_drop hti (by omega : 257 - pw i ≤ 255) hxLD
        have hkR_both := checkSufBound_sound S pw kBound hkb (max (t + 1) (j0 + 1)) (by omega)
        have hkR_le : kR ≤ i + pw i := hkR_both.2 i (by omega) hiR hact_i
        have hkR_ge : j0 + 2 ≤ kR := by have := hkR_both.1; omega
        have hlv := lateDrop_leave_facts hti (by omega : 257 - pw i ≤ 255) (j0 - s_idx) s_idx (i - j0 - 2)
          (by omega) (by omega) x hxLD hlv_p
        have hh_eq : (256 - (257 - pw i)) + (i - j0 - 2) + 1 = i + pw i - 2 - j0 := by omega
        have hhE_le : kR - 2 - j0 ≤ i + pw i - 2 - j0 := by omega
        refine ⟨by omega, hkR_ge, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hlv_p.1, ?_, ?_, ?_⟩
        · intro htj
          have hc1_t : ∀ k ≤ t - (j0 - s_idx + 1),
              inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s_idx + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                   (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s_idx + 1] (SkywalkNat.init x ECDSAAdd.p))).v :=
            fun k hk => hlv_p.2.1 k (by omega)
          have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
          have hc1_post : ∀ k ≤ s_lo,
              inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u
                   (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).v := by
            intro k hk
            have h1 := hlv_p.2.1 (k + (t - (j0 - s_idx + 1))) (by omega)
            rw [← Function.iterate_add_apply, show k + (t - (j0 - s_idx + 1)) + (j0 - s_idx + 1) = k + t by omega] at h1
            rwa [← Function.iterate_add_apply]
          have halive_post : 0 < (SkywalkNat.step^[s_lo] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
            rw [← Function.iterate_add_apply, show s_lo + t = j0 + 1 by omega]
            exact iter_alive_of_u_ne_zero _ (by omega : j0 + 1 ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
          obtain ⟨_, hu_p, hv_p⟩ := iter_C1_allE _ s_lo hval_t.1 hval_t.2.1 halive_post hc1_post
          rw [← Function.iterate_add_apply, show s_lo + t = j0 + 1 by omega] at hu_p hv_p
          refine ⟨⟨_, hu_p.symm⟩, ?_, hc1_t⟩
          intro hh1
          have h3v := hlv.1
          rw [show j0 - s_idx + 1 + s_idx = j0 + 1 by omega] at h3v
          have hpow_le : 2 ^ (kR - 2 - j0 - 1) ≤ 2 ^ ((256 - (257 - pw i)) + (i - j0 - 2)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          rw [← hv_p]; omega
        · intro hnt
          have htr := traceKinds_mem_r2SufList_rpre (by omega : j0 - s_idx + s_idx + 2 ≤ t) (by omega)
            hf.2.2.2.2.1 hlv_p.2.1 hlv_p.2.2.1 hlv_p.2.2.2.2.2
          rwa [show t - (j0 - s_idx + s_idx + 2) = r_pre by omega] at htr
        · have hpow_le : 2 ^ (kR - 2 - j0) ≤ 2 ^ (i + pw i - 2 - j0) := Nat.pow_le_pow_right (by decide) hhE_le
          rcases hlv.2 with ⟨he, hlt, hdvd, hsum, _⟩ | ⟨huo, hne, hdvd, hsum, _⟩
          · left; rw [hh_eq] at hsum; exact ⟨he, hlt, hdvd, hpow_le.trans hsum⟩
          · right; rw [hh_eq] at hsum; exact ⟨huo, hne, hdvd, by omega⟩
    by_cases hk10 : 1000 ≤ kR
    · rw [if_pos hk10, DyadicHi.toReal_zero, zero_mul]
      have hemp : GR2_j0 j0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        obtain ⟨s_idx, hs_idx, hxs⟩ := Finset.mem_biUnion.mp hx
        have := (hR2_facts s_idx hs_idx x hxs).1; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    · rw [if_neg hk10]
      by_cases hk2 : kR < j0 + 2
      · rw [if_pos hk2, DyadicHi.toReal_one, one_mul]
        have hsub : GR2_j0 j0 ⊆ Finset.Ioo 0 ECDSAAdd.p := fun x hx => by
          obtain ⟨s_idx, hs_idx, hxs⟩ := Finset.mem_biUnion.mp hx
          exact (hR2_facts s_idx hs_idx x hxs).2.2.1
        have := (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioo]; have := p_lt_256; omega : (Finset.Ioo 0 ECDSAAdd.p).card ≤ 2 ^ 256)
        exact_mod_cast this
      · rw [if_neg hk2]
        set hE := kR - 2 - j0
        by_cases h257 : 257 ≤ hE
        · rw [if_pos h257, DyadicHi.toReal_zero, zero_mul]
          have hemp : GR2_j0 j0 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
            obtain ⟨s_idx, hs_idx, hxs⟩ := Finset.mem_biUnion.mp hx
            obtain ⟨_, _, hxI, hxodd, _, _, _, _, _, heo⟩ := hR2_facts s_idx hs_idx x hxs
            obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
            have hltp := lt_trans (iter_sum_lt_p hx0 hxp hxodd (by have := (Finset.mem_Icc.mp hs_idx).2; omega : 1 ≤ j0 - s_idx)) p_lt_256
            have hpow : 2 ^ 256 ≤ 2 ^ hE := Nat.pow_le_pow_right (by decide) (by omega)
            rcases heo with ⟨_, _, _, hsum⟩ | ⟨_, _, _, hsum⟩ <;> omega
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        · rw [if_neg h257]
          by_cases hbad : s_hi < s_lo ∨ j0 = 0
          · rw [if_pos hbad, DyadicHi.toReal_zero, zero_mul]
            have hemp : GR2_j0 j0 = ∅ := by dsimp only [GR2_j0]; rw [Finset.Icc_eq_empty (by omega), Finset.biUnion_empty]
            rw [hemp, Finset.card_empty, Nat.cast_zero]
          · rw [if_neg hbad]
            let SE : Nat → Finset Nat := fun s_idx => (GR2_j0s j0 s_idx).filter (fun x => (SkywalkNat.step^[j0 - s_idx] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
            let SO : Nat → Finset Nat := fun s_idx => (GR2_j0s j0 s_idx).filter (fun x => (SkywalkNat.step^[j0 - s_idx] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
            have hcovEO : GR2_j0 j0 ⊆ (Finset.Icc s_lo s_hi).biUnion SE ∪ (Finset.Icc s_lo s_hi).biUnion SO := by
              intro x hx; obtain ⟨s_idx, hs_idx, hxs⟩ := Finset.mem_biUnion.mp hx
              by_cases he : (SkywalkNat.step^[j0 - s_idx] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
              · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s_idx, hs_idx, Finset.mem_filter.mpr ⟨hxs, he⟩⟩)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s_idx, hs_idx, Finset.mem_filter.mpr ⟨hxs, by omega⟩⟩)
            by_cases htj : t ≤ j0 + 1
            · rw [if_pos htj]
              have hr2 : ((GR2_j0 j0).card : ℝ) ≤ (evalR2FixedRV2 t j0 hE 0 s_lo s_hi true).toReal * (2 : ℝ) ^ 256 := by
                refine (Nat.cast_le.mpr (Finset.card_le_card hcovEO)).trans ?_
                exact evalR2FixedRV2_sound m j0 hE 0 s_lo s_hi true (by omega) (by omega)
                  (fun s_idx => r2SufList false (t - (j0 - s_idx) - 1) false 0)
                  (fun s_idx => r2SufList true (t - (j0 - s_idx) - 1) false 0)
                  (fun s_idx hs suf hsuf => by have := r2SufList_mem_len false (t - (j0 - s_idx) - 1) false 0 suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
                  (fun s_idx hs suf hsuf => by have := r2SufList_mem_len true (t - (j0 - s_idx) - 1) false 0 suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
                  (fun _ _ => by simp [r2SufList_length]) (fun _ _ => by simp [r2SufList_length]) SE SO
                  (fun s_idx hs x hx => by
                    have hxs := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
                    obtain ⟨_, _, hxI, hxodd, hnS1, halive_t, hbal, hge_t, _, heo⟩ := hR2_facts s_idx hs x hxs
                    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
                    have hc1_t := (hge_t htj).2.2
                    have htr := traceKinds_mem_r2SufList_rpre0 (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s_idx < t) halive_t hc1_t
                    have his : decide ((SkywalkNat.step^[j0 - s_idx] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = false := by rw [he]; decide
                    rw [his] at htr
                    rcases heo with ⟨_, hlt, hdvd, hsum⟩ | ⟨huo, _⟩
                    · refine ⟨hxI, hxodd, hnS1, halive_t, hbal, hlt, hdvd, hsum, htr, fun _ h2h => ?_⟩
                      exact r2_cap_rpre0_E (by have := (Finset.mem_Icc.mp hs).2; omega) (by have := (Finset.mem_Icc.mp hs).1; omega)
                        hx0 hxp hxodd halive_t hnS1 hbal he hc1_t hsum h2h
                    · omega)
                  (fun s_idx hs x hx => by
                    have hxs := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
                    obtain ⟨_, _, hxI, hxodd, hnS1, halive_t, hbal, hge_t, _, heo⟩ := hR2_facts s_idx hs x hxs
                    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
                    have hc1_t := (hge_t htj).2.2
                    have htr := traceKinds_mem_r2SufList_rpre0 (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s_idx < t) halive_t hc1_t
                    have his : decide ((SkywalkNat.step^[j0 - s_idx] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = true := by simp [ho]
                    rw [his] at htr
                    rcases heo with ⟨he, _⟩ | ⟨huo, hne, hdvd, hsum⟩
                    · omega
                    · refine ⟨hxI, hxodd, hnS1, halive_t, hbal, huo, hne, hdvd, hsum, htr, fun _ hjl => ⟨rfl, ?_⟩⟩
                      exact r2_hyper_rpre0_O (by have := (Finset.mem_Icc.mp hs).2; omega) hjl
                        hx0 hxp hxodd halive_t hnS1 huo hne hc1_t)
              by_cases hh1 : 1 ≤ hE
              · rw [if_pos hh1]
                have htt : ((GR2_j0 j0).card : ℝ) ≤ (evalTightTickTR10 s_lo (hE - 1)).toReal * (2 : ℝ) ^ 256 := by
                  refine evalTightTickTR10_sound m s_lo (hE - 1) (GR2_j0 j0) (fun x hx => ?_)
                  obtain ⟨s_idx, hs_idx, hxs⟩ := Finset.mem_biUnion.mp hx
                  obtain ⟨_, _, hxI, hxodd, hnS1, halive_t, _, hge_t, _, _⟩ := hR2_facts s_idx hs_idx x hxs
                  have ht_f := hge_t htj
                  exact ⟨hxI, hxodd, hnS1, halive_t, ht_f.1, ht_f.2.1 hh1⟩
                split_ifs
                · exact htt
                · exact dyMinR10_sound htt hr2
              · rw [if_neg hh1]; exact hr2
            · rw [if_neg htj]
              refine (Nat.cast_le.mpr (Finset.card_le_card hcovEO)).trans ?_
              exact evalR2FixedRV2_sound m j0 hE r_pre s_lo s_hi false (by omega) (by omega)
                (fun s_idx => r2SufList false s_idx true r_pre)
                (fun s_idx => r2SufList true s_idx true r_pre)
                (fun s_idx hs suf hsuf => by have := r2SufList_mem_len false s_idx true r_pre suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
                (fun s_idx hs suf hsuf => by have := r2SufList_mem_len true s_idx true r_pre suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
                (fun _ _ => by simp [r2SufList_length]) (fun _ _ => by simp [r2SufList_length]) SE SO
                (fun s_idx hs x hx => by
                  have hxs := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
                  obtain ⟨_, _, hxI, hxodd, hnS1, halive_t, hbal, _, hlt_t, heo⟩ := hR2_facts s_idx hs x hxs
                  have htr := hlt_t htj
                  have his : decide ((SkywalkNat.step^[j0 - s_idx] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = false := by rw [he]; decide
                  rw [his] at htr
                  rcases heo with ⟨_, hlt, hdvd, hsum⟩ | ⟨huo, _⟩
                  · exact ⟨hxI, hxodd, hnS1, halive_t, hbal, hlt, hdvd, hsum, htr, fun h => Bool.noConfusion h⟩
                  · omega)
                (fun s_idx hs x hx => by
                  have hxs := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
                  obtain ⟨_, _, hxI, hxodd, hnS1, halive_t, hbal, _, hlt_t, heo⟩ := hR2_facts s_idx hs x hxs
                  have htr := hlt_t htj
                  have his : decide ((SkywalkNat.step^[j0 - s_idx] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = true := by simp [ho]
                  rw [his] at htr
                  rcases heo with ⟨he, _⟩ | ⟨huo, hne, hdvd, hsum⟩
                  · omega
                  · exact ⟨hxI, hxodd, hnS1, halive_t, hbal, huo, hne, hdvd, hsum, htr, fun h => Bool.noConfusion h⟩)
  have hR2_le : (∑ j0 ∈ Finset.Ico 1 (S - 1), ((GR2_j0 j0).card : ℝ)) ≤ (slicesSumR10 slicesR2).toReal * (2 : ℝ) ^ 256 := by
    refine hlist_gen 1 (S - 1) (fun j0 => ((GR2_j0 j0).card : ℝ)) (evalGlobalR2SliceV2 m kBound) slicesR2 ?_ hcovR2 hslicesR2
    intro lo len hlo hleS; induction len with
    | zero => simp [evalGlobalR2SliceV2, DyadicHi.toReal_zero]
    | succ len ih =>
      have hih := ih (by omega)
      set j0 := lo + len
      have hico : Finset.Ico lo (lo + (len + 1)) = insert j0 (Finset.Ico lo j0) := by ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), evalGlobalR2SliceV2]
      exact add_dyadic_fast_bound (le_of_eq (add_comm _ _)) hih (hR2_per_j0 j0 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  -- Step 7: Combine K0 + AJ0 + BC + R2!
  have hk0_le := evalK0ZeroQ1_440_R9_global_sound S m e tNum tDen hS (by omega) htN htD
  have htot1 := add_dyadic_bound le_rfl hk0_le hAJ0_le
  have htot2 := add_dyadic_bound le_rfl htot1 hBC_le
  have htot3 := add_dyadic_bound hcard_all htot2 hR2_le
  have hrat := mul_le_mul_of_nonneg_right
    (DyadicHi.leRat_sound ((((evalK0ZeroQ1_440_R9 S m e tNum tDen).add (slicesSumR10 slicesAJ0)).add (slicesSumR10 slicesBC)).add (slicesSumR10 slicesR2)) num den hden hle)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  exact htot3.trans hrat


end
end ShorECDLP.Entrant.SkywalkTail485
