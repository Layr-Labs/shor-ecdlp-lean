import ShorECDLP.Submission.Entrant.SkyMath
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

set_option Elab.async false

namespace ShorECDLP.Entrant.SkywalkTail485
open ECDSAAdd ECDSAAdd.SkywalkNat
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

-- === Pruned live core from SkyMathR6 ===
namespace HPoly
theorem evalH_u1 (X Y : ℝ) : evalH [0, 1] X Y = X := by simp [evalH]

end HPoly

def S1_k0_zero (m : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
    x % 2 = 1 ∧
    0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
    (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
    (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2 ≤ ECDSAAdd.p)

theorem S1_k0_zero_card (F1 : FwdSpec) (m : Nat) :
    ((S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi 2 1 * F1.rho ^ m) := by
  set S1 := S1_k0_zero m
  set t : Nat := 1 + m
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
  have hfib := card_le_list_sum_fiber S1 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
  have hper : ∀ γ ∈ pathsOf allKinds m,
      ((S1.filter (fun x => f1 x = γ)).card : ℝ) ≤
        (2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
    intro γ _
    set F := S1.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
    have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0_S1 := (Finset.mem_filter.mp hx0).1
      have hmem0 := Finset.mem_filter.mp hx0_S1
      obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp hmem0.1
      obtain ⟨_, _, htr1_0, _⟩ := leading_E_steps x0 0 (by simp) (by simpa using hmem0.2.1) hx0_p
      have htr_t0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = .O1 :: γ := by
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
        dsimp only [f1] at hfx0
        have ha := traceKinds_add (SkywalkNat.init x0 ECDSAAdd.p) 1 m
        simpa only [htr1_0, List.replicate_zero, List.nil_append, List.cons_append, hfx0] using ha
      have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
      have hCD_le : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ ECDSAAdd.p := by
        have hc := hmem0.2.2.2; rwa [htr_t0, hF_eq] at hc
      have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
      have hcF := forward_prefix_fiber_card F
        (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
        t (.O1 :: γ)
        (fun x hx => by
          have hm := Finset.mem_filter.mp (Finset.mem_filter.mp hx).1
          obtain ⟨_, hxp⟩ := Finset.mem_Ioo.mp hm.1
          obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (by simpa using hm.2.1) hxp
          have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2
          dsimp only [f1] at hfx
          have ha := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
          exact ⟨by simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append, hfx] using ha, hm.2.2.1⟩)
        hpos.1 hpos.2 hcop
      rw [hF_eq] at hcF
      have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
          2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
        have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
            (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
        have h2 : (1 : ℝ) ≤ (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          rw [one_le_div (by positivity)]; exact_mod_cast hCD_le
        have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
            (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
        push_cast; linarith [show (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) +
            (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
            2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) by ring]
      have hCD_R : ((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ 256 := by
        exact_mod_cast hCD_le.trans p_lt_256.le
      have hq4 : ((2 : ℝ) ^ 256) ^ (F1.twoA - 4) ≤ ((2 : ℝ) ^ (64 * (F1.twoA - 4))) ^ 4 := by
        rw [← pow_mul, ← pow_mul]; exact le_of_eq (congrArg _ (by ring))
      have hinv := F1.hinv _ _ ((2 : ℝ) ^ 256) ((2 : ℝ) ^ (64 * (F1.twoA - 4))) hC_R hD_R (by positivity) (by positivity) hCD_R hq4
      have hcardR : (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
        (Nat.cast_le.mpr hcF).trans hdiv
      calc (F.card : ℝ) ≤ 2 * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by
            linarith [show 2 * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
              2 * (2 : ℝ) ^ 256 * (1 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) by ring]
        _ ≤ 2 * (2 : ℝ) ^ 256 * (((2 : ℝ) ^ (64 * (F1.twoA - 4)) / 2) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := F1.hpos _ _ hC_R hD_R; positivity
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_mul_left] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (sum_pathsAll_F F1.phi F1.rho F1.hrho_nn F1.hcontract m 2 1 (by omega) (by omega)) (by positivity))
  refine h2.trans_eq ?_; simp only [Nat.cast_ofNat, Nat.cast_one]; ring

def dyMin (a b : DyadicHi) : DyadicHi := if DyadicHi.le a b then a else b


-- === Pruned live core from SkyMathR7 ===
private theorem sqrt_ratio_amgm100 {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    Real.sqrt (a / b) ≤ (T ^ 2 + 10000 * (a * b)) / (200 * T * b) := by
  have hsq : 0 ≤ (T - 100 * Real.sqrt (a * b)) ^ 2 := sq_nonneg _
  have hs : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have h1 : 200 * T * Real.sqrt (a * b) ≤ T ^ 2 + 10000 * (a * b) := by nlinarith
  have h2 : Real.sqrt (a / b) = Real.sqrt (a * b) / b := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hsb2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    field_simp; exact (Real.sq_sqrt hb.le).symm
  rw [h2, div_le_div_iff₀ hb (by positivity)]
  nlinarith

private theorem sqrt_half_ratio_amgm100 {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    Real.sqrt (a / (2 * b)) ≤ (T ^ 2 + 5000 * (a * b)) / (200 * T * b) := by
  have h3 := sqrt_ratio_amgm100 (a := a / 2) (b := b) (T := T) (by positivity) hb hT
  have h4 : a / 2 / b = a / (2 * b) := by ring
  have h5 : (T ^ 2 + 10000 * (a / 2 * b)) / (200 * T * b) = (T ^ 2 + 5000 * (a * b)) / (200 * T * b) := by ring
  rwa [h4, h5] at h3

private theorem rpow_three_quarter_amgm {a b T U : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hU : 0 < U) :
    (a / b) ^ (3 / 4 : ℝ) ≤ (3 * a * U ^ 4 + b * T ^ 4) / (4 * b * T * U ^ 3) := by
  set x : ℝ := (a / b) ^ (1 / 4 : ℝ)
  set t : ℝ := T / U
  have hx : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have ht : 0 < t := by positivity
  have hx4 : x ^ 4 = a / b := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hx3 : x ^ 3 = (a / b) ^ (3 / 4 : ℝ) := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hdiff : 3 * x ^ 4 + t ^ 4 - 4 * x ^ 3 * t = (x - t) ^ 2 * (3 * x ^ 2 + 2 * x * t + t ^ 2) := by ring
  have hnn : 0 ≤ (x - t) ^ 2 * (3 * x ^ 2 + 2 * x * t + t ^ 2) := by positivity
  have h4 : 4 * (a / b) ^ (3 / 4 : ℝ) * t ≤ 3 * (a / b) + t ^ 4 := by rw [← hx3, ← hx4]; linarith
  have hclear : (3 * (a / b) + (T / U) ^ 4) / (4 * (T / U)) = (3 * a * U ^ 4 + b * T ^ 4) / (4 * b * T * U ^ 3) := by
    field_simp
  rw [← hclear, le_div_iff₀ (by positivity)]
  dsimp only [t] at h4; linarith

private theorem rpow_one_quarter_amgm {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ^ (1 / 4 : ℝ) ≤ (x + 3 * t ^ 4) / (4 * t ^ 3) := by
  set y : ℝ := x ^ (1 / 4 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hy4 : y ^ 4 = x := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hdiff : y ^ 4 + 3 * t ^ 4 - 4 * y * t ^ 3 = (y - t) ^ 2 * (y ^ 2 + 2 * y * t + 3 * t ^ 2) := by ring
  have hnn : 0 ≤ (y - t) ^ 2 * (y ^ 2 + 2 * y * t + 3 * t ^ 2) := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem rpow_one_eighth_amgm {a b T t : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (ht : 0 < t) :
    (a / b) ^ (1 / 8 : ℝ) ≤ ((T ^ 2 + 10000 * (a * b)) / (200 * T * b) + 3 * t ^ 4) / (4 * t ^ 3) := by
  have hsq : Real.sqrt (a / b) ≤ (T ^ 2 + 10000 * (a * b)) / (200 * T * b) := sqrt_ratio_amgm100 ha hb hT
  have heq : (a / b) ^ (1 / 8 : ℝ) = (Real.sqrt (a / b)) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  rw [heq]
  exact (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by norm_num)).trans
    (rpow_one_quarter_amgm (by positivity) ht)

private theorem rpow_two_neg_half_le : 1 / Real.sqrt 2 ≤ (70711 / 100000 : ℝ) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h : (1 : ℝ) ^ 2 ≤ ((70711 / 100000 : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact le_of_sq_le_sq h (by positivity)

private theorem le_rpow_of_pow_le {x y : ℝ} {n : Nat} (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ n ≤ y ^ n) : x ≤ y := by
  have h1 := Real.rpow_le_rpow (pow_nonneg hx n) h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, ← Real.rpow_natCast y n, ← Real.rpow_mul hy] at h1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_one_div_cancel hn0, Real.rpow_one, Real.rpow_one] at h1
  exact h1

def P_F2125 (C D : ℝ) : ℝ :=
  2013147895746432698423885757391637390930477056 * D ^ 36 + 256446477010792210680496923581330979837092781096960 * C * D ^ 35 + 12236069467240685019413586616991026417939146528559988736 * C ^ 2 * D ^ 34 + 181596076339772088262328415638959569530156366849897037561856 * C ^ 3 * D ^ 33 +
  2393921817860118364550113629278248164505828915452285772101582848 * C ^ 4 * D ^ 32 + 5389903259834322784935524981338510266409519112454156923197963894784 * C ^ 5 * D ^ 31 + 14590535426052510128681959923115964190921022754370286884501316561797120 * C ^ 6 * D ^ 30 + 60155080820395730808831063577881285096681942242778107914075775112478457856 * C ^ 7 * D ^ 29 +
  34962107516712244614292645212719177474421829591048246517941976634362131644416 * C ^ 8 * D ^ 28 + 24194419021865051812269930391751085660815559146258917187741936149355934857035776 * C ^ 9 * D ^ 27 + 5096997683607650733907842788079720828079771508135230335966977725706650297907019776 * C ^ 10 * D ^ 26 + 680891700965361033758976489957795151752683155246969190580785955752666091707449737216 * C ^ 11 * D ^ 25 +
  43889368222557899316962704343987157733681083188460152520315605224866545386457736937472 * C ^ 12 * D ^ 24 + 1471291672149089488573103703266333011812016367001346523050124907776329778740770142945280 * C ^ 13 * D ^ 23 + 27993001789173820721961001727516067479455583478606496094794828890065523234477885049798656 * C ^ 14 * D ^ 22 + 282486450868335812442468005224215506649820540799940975712915905283143159959401822223859712 * C ^ 15 * D ^ 21 +
  1605160721442788360674654474654155583291887058955291793247746706316842383583361060906729472 * C ^ 16 * D ^ 20 + 4810632429065194307380618490356682701561906942186403413347127912953402407963576800569720832 * C ^ 17 * D ^ 19 + 7025772167107321306749054244235563305629843756705693690056062772135888667557492010390650880 * C ^ 18 * D ^ 18 + 4948528381897331216546407089698795229737922497688960161922551141041249600541438677683798016 * C ^ 19 * D ^ 17 +
  1651571386678133198395682080638424202088313834583812817244454011240349950443686090009214976 * C ^ 20 * D ^ 16 + 313059862968240018665715113905776029354317037411603107714059610705619108887118048118439936 * C ^ 21 * D ^ 15 + 30687805178190220747515733929186160627031633126737418324534034608031886376561730232778752 * C ^ 22 * D ^ 14 + 1858874715612065474627844195855211831196290523237028561489895500521771777724779484676096 * C ^ 23 * D ^ 13 +
  59296475826511077260650884368849651578663236847348155708468330498096331790713958170624 * C ^ 24 * D ^ 12 + 1149407110959137218893740781061903383380979950080670346348821454705329662929238228992 * C ^ 25 * D ^ 11 + 12148243050837107807498818078748808239684072436208006720541378459338545544000700416 * C ^ 26 * D ^ 10 + 74486752840521497273402138797394908833674717358507367302912293811523260323463168 * C ^ 27 * D ^ 9 +
  250100467631831496843358286046611442266971370399967965092767943829111319822336 * C ^ 28 * D ^ 8 + 445817802702841604530623016662596145948174026948701262125633117701441323008 * C ^ 29 * D ^ 7 + 416800188275721441408294637961217595256496075588219941870453851408039936 * C ^ 30 * D ^ 6 + 195326051363614712080829564501138827464443298307692742389223131185152 * C ^ 31 * D ^ 5 +
  46171268948116516970249846726234514085898312130022839044295098368 * C ^ 32 * D ^ 4 + 5298052130629497518187318782143106206259531112728487033569280 * C ^ 33 * D ^ 3 + 282205222499808211289888282261680738272338223089701617664 * C ^ 34 * D ^ 2 + 6465189562171767679169440755175811669094051614818304 * C ^ 35 * D +
  49304327501695252047303816837760304503580524544 * C ^ 36

noncomputable def phiF2125 (C D : ℝ) : ℝ :=
  P_F2125 C D / (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) * DR_B6 C D * Q_F C D)

namespace HPoly
def pF2125n : List Nat := [2013147895746432698423885757391637390930477056, 256446477010792210680496923581330979837092781096960, 12236069467240685019413586616991026417939146528559988736, 181596076339772088262328415638959569530156366849897037561856, 2393921817860118364550113629278248164505828915452285772101582848, 5389903259834322784935524981338510266409519112454156923197963894784, 14590535426052510128681959923115964190921022754370286884501316561797120, 60155080820395730808831063577881285096681942242778107914075775112478457856, 34962107516712244614292645212719177474421829591048246517941976634362131644416, 24194419021865051812269930391751085660815559146258917187741936149355934857035776, 5096997683607650733907842788079720828079771508135230335966977725706650297907019776, 680891700965361033758976489957795151752683155246969190580785955752666091707449737216, 43889368222557899316962704343987157733681083188460152520315605224866545386457736937472, 1471291672149089488573103703266333011812016367001346523050124907776329778740770142945280, 27993001789173820721961001727516067479455583478606496094794828890065523234477885049798656, 282486450868335812442468005224215506649820540799940975712915905283143159959401822223859712, 1605160721442788360674654474654155583291887058955291793247746706316842383583361060906729472, 4810632429065194307380618490356682701561906942186403413347127912953402407963576800569720832, 7025772167107321306749054244235563305629843756705693690056062772135888667557492010390650880, 4948528381897331216546407089698795229737922497688960161922551141041249600541438677683798016, 1651571386678133198395682080638424202088313834583812817244454011240349950443686090009214976, 313059862968240018665715113905776029354317037411603107714059610705619108887118048118439936, 30687805178190220747515733929186160627031633126737418324534034608031886376561730232778752, 1858874715612065474627844195855211831196290523237028561489895500521771777724779484676096, 59296475826511077260650884368849651578663236847348155708468330498096331790713958170624, 1149407110959137218893740781061903383380979950080670346348821454705329662929238228992, 12148243050837107807498818078748808239684072436208006720541378459338545544000700416, 74486752840521497273402138797394908833674717358507367302912293811523260323463168, 250100467631831496843358286046611442266971370399967965092767943829111319822336, 445817802702841604530623016662596145948174026948701262125633117701441323008, 416800188275721441408294637961217595256496075588219941870453851408039936, 195326051363614712080829564501138827464443298307692742389223131185152, 46171268948116516970249846726234514085898312130022839044295098368, 5298052130629497518187318782143106206259531112728487033569280, 282205222499808211289888282261680738272338223089701617664, 6465189562171767679169440755175811669094051614818304, 49304327501695252047303816837760304503580524544]
def bpF2125l : List (Nat × Nat) := [(1, 65536), (1, 16384), (2, 20480), (3, 24576), (4, 28672), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
set_option maxRecDepth 100000 in
theorem evalH_pF2125n (X Y : ℝ) : evalH (pF2125n.map Int.ofNat) X Y = P_F2125 X Y := by
  simp only [pF2125n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F2125; push_cast; ring

theorem evalH_qF2125 (X Y : ℝ) : evalH [22, 7953, 560] X Y = 560 * X ^ 2 + 7953 * X * Y + 22 * Y ^ 2 := by
  simp [evalH]; ring

theorem evalH_tE21 (X Y : ℝ) : evalH [100, 141] X Y = 141 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_tO021 (X Y : ℝ) : evalH [100, 173] X Y = 173 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_tO121 (X Y : ℝ) : evalH [173, 100] X Y = 100 * X + 173 * Y := by simp [evalH]; ring

def loF2125A : FPoly := [(1, [⟨pF2125n, 1, 0, 0, 1, 1⟩])]
def loF2125B : FPoly := [(1000, [⟨[22, 7953, 560], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF2125_ident (C D : ℝ) : fEvR loF2125A C D - fEvR loF2125B C D =
    P_F2125 C D - 1000 * (560 * C ^ 2 + 7953 * C * D + 22 * D ^ 2) * DR_B6 C D * Q_F C D := by
  simp only [loF2125A, loF2125B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF2125n, evalH_qFn3, evalH_qF2125]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF2125_cert : checkPiecesF loF2125A loF2125B 36 750 ((0, 1) :: bpF2125l) = true := by decide +kernel
end HPoly

theorem phiF2125_lowerQ {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((560 * C ^ 2 + 7953 * C * D + 22 * D ^ 2) / 10000) /
      (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) ≤ phiF2125 C D := by
  unfold phiF2125
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hr : 0 < (C + D) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) * DR_B6 C D * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F2125 C D - 1000 * (560 * C ^ 2 + 7953 * C * D + 22 * D ^ 2) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF2125A HPoly.loF2125B 36 750 HPoly.bpF2125l 1 HPoly.loF2125_cert (by decide) C D hC hD
    have hid := HPoly.loF2125_ident C D; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) := by positivity
  have hid : (560 * C ^ 2 + 7953 * C * D + 22 * D ^ 2) / 10000 *
      (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) * DR_B6 C D * Q_F C D) =
      (1000 * (560 * C ^ 2 + 7953 * C * D + 22 * D ^ 2) * DR_B6 C D * Q_F C D) *
      (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem phiF2125_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF2125 C D := by
  have hl := phiF2125_lowerQ hC hD
  have hr : 0 < (C + D) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hpos : 0 < ((560 * C ^ 2 + 7953 * C * D + 22 * D ^ 2) / 10000) /
      (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) := by positivity
  exact lt_of_lt_of_le hpos hl

namespace HPoly
def nEB375n : List Nat := [20000, 58200, 39881]
theorem evalH_tBE375 (X Y : ℝ) : evalH [100, 141] X Y = 141 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_nEB375 (u v : ℝ) : evalH (nEB375n.map Int.ofNat) u v =
    (141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v) := by
  simp only [nEB375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

end HPoly

def invPow8Num : Nat → Nat
  | 0 => 1000000 | 1 => 917005 | 2 => 840897 | 3 => 771106
  | 4 => 707107  | 5 => 648420 | 6 => 594604 | _ => 545254

def invPow28Num : Nat → Nat
  | 0  => 1000000 | 1  => 975549 | 2  => 951696 | 3  => 928425 | 4  => 905724 | 5  => 883578 | 6  => 861973
  | 7  => 840897  | 8  => 820336 | 9  => 800278 | 10 => 780710 | 11 => 761620 | 12 => 742998 | 13 => 724830
  | 14 => 707107  | 15 => 689818 | 16 => 672951 | 17 => 656496 | 18 => 640444 | 19 => 624784 | 20 => 609507
  | 21 => 594604  | 22 => 580065 | 23 => 565882 | 24 => 552045 | 25 => 538547 | 26 => 525379 | _  => 512533


-- === Pruned live core from SkyMathR8 ===
private theorem rpow_one_eighth_amgm_UV {a b T U V : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hU : 0 < U) (hV : 0 < V) :
    (a / b) ^ (1 / 8 : ℝ) ≤ ((T ^ 2 + 10000 * (a * b)) * V ^ 4 + 600 * T * b * U ^ 4) / (800 * T * b * U ^ 3 * V) := by
  have h1 := rpow_one_eighth_amgm (a := a) (b := b) (T := T) (t := U / V) ha hb hT (by positivity)
  exact h1.trans_eq (by field_simp; ring)

def P_F375_R8 (C D : ℝ) : ℝ :=
  36082475550873261915263686653932426424544657408 * D ^ 36 + 3333584421849958688149880186925010516803907078848512 * C * D ^ 35 + 109771492902572191057435591423897095815213030945929035776 * C ^ 2 * D ^ 34 + 3580029130621607834695994676727301498716350950856361905225728 * C ^ 3 * D ^ 33 +
  39088272803391502120803503763793767915191518294021470512327163904 * C ^ 4 * D ^ 32 + 221986704638940971474890662244058379823381967577225751777180928442368 * C ^ 5 * D ^ 31 + 601287822085237881366076387699205707954293552436861516365698989675249664 * C ^ 6 * D ^ 30 + 816043109154030443155530826424968405215312130518315564830638901887827443712 * C ^ 7 * D ^ 29 +
  550395480102324058083829756587101687079643019600227591705517292198756104536064 * C ^ 8 * D ^ 28 + 187066234252528868616943602753206742377338365015604742652426440927465684766556160 * C ^ 9 * D ^ 27 + 32165755882301054234550941450830871418521294914695578071344329723744477072418930688 * C ^ 10 * D ^ 26 + 2845784667705277357051700261867299330578244402843441164410093732167589037151778504704 * C ^ 11 * D ^ 25 +
  132056407896542989040661207679279351798879483286984702628184878883679492625920757334016 * C ^ 12 * D ^ 24 + 3323227827973551168568011979719700481531482821676853889257626268102434160173209264062464 * C ^ 13 * D ^ 23 + 46704741379522955382743019883821096468002574306337954508585651802705410922814350601224192 * C ^ 14 * D ^ 22 + 375430266384472577887737879936424896616453793819382737526870916649676554046368239732129792 * C ^ 15 * D ^ 21 +
  1719940846866160969591687253948465648330959184562822893958279897394903194972988885285470208 * C ^ 16 * D ^ 20 + 4494099840837246668245842580971553595996530917246109044910944445234516920394236342027943936 * C ^ 17 * D ^ 19 + 6621364360750630662442225285344255231491799190946957276049018213692728028674391512230920192 * C ^ 18 * D ^ 18 + 5602550100529810106230284676909436789168549184552081248291562474707738830031645541528502272 * C ^ 19 * D ^ 17 +
  2460608932321369778564331993535470672161048245995118415767185068010688101118816200721170432 * C ^ 20 * D ^ 16 + 584241707763762209879965574314627206588418770408447109541276690909769310723723999225839616 * C ^ 21 * D ^ 15 + 76705350133813817821146382111703430717190020467777763060670539074665917820743586804662272 * C ^ 22 * D ^ 14 + 5672717468267324823102392035969642530874852826983152437810847910029186783315825187094528 * C ^ 23 * D ^ 13 +
  233123374498232994155896781766449862318590948353243143629845786229358613006648000643072 * C ^ 24 * D ^ 12 + 5196393515704644447606911709281755827252716357902856035160058638668621049076255817728 * C ^ 25 * D ^ 11 + 61216270764437365208666375624261555908589904172334686811247893864589835987712999424 * C ^ 26 * D ^ 10 + 374996465550871614066669470582484923085110732016243891436975784140515146729521152 * C ^ 27 * D ^ 9 +
  1183850732695269126372585779218305143491118774320891493872771058269074111856640 * C ^ 28 * D ^ 8 + 1919476289102499243564000777896234602245338823688307869619589931617537228800 * C ^ 29 * D ^ 7 + 1596225945534844200123072662202016017294476111605890506109012068565778432 * C ^ 30 * D ^ 6 + 678808250627293325317771601834866491115583079595549669492921433325568 * C ^ 31 * D ^ 5 +
  146712386116435149753670381901737135624679689039705908695986601984 * C ^ 32 * D ^ 4 + 15821536624186322390930192437602559401942793394513847336828928 * C ^ 33 * D ^ 3 + 824532385694604811777841635587279343150217304203000283136 * C ^ 34 * D ^ 2 + 18892383302779991957738352602869438092268029924605952 * C ^ 35 * D +
  159172216489505689297998404068934007885471416320 * C ^ 36
noncomputable def phiF375_R8 (C D : ℝ) : ℝ :=
  P_F375_R8 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) * DR_B6 C D * Q_F C D)

def phiFr375_R8 (C D : ℝ) : ℝ :=
  P_F375_R8 C D / (10000000 * C ^ 2 * D ^ 2 * DR_B6 C D * Q_F C D)

def rhoF375_R8 : ℝ := 46053 / 100000

namespace HPoly
def bpR9 : List (Nat × Nat) := [(1, 131072), (1, 65536), (1, 32768), (1, 16384), (1, 8192), (1, 4096), (1, 2048), (1, 1024), (1, 512), (1, 256), (1, 128), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (128, 1), (256, 1), (512, 1), (1024, 1), (2048, 1), (4096, 1), (8192, 1), (16384, 1), (32768, 1), (65536, 1), (131072, 1), (1, 0)]
def bpRatio2125 : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 16), (1, 4), (1, 1), (4, 1), (16, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def pF375R8n : List Nat := [36082475550873261915263686653932426424544657408, 3333584421849958688149880186925010516803907078848512, 109771492902572191057435591423897095815213030945929035776, 3580029130621607834695994676727301498716350950856361905225728, 39088272803391502120803503763793767915191518294021470512327163904, 221986704638940971474890662244058379823381967577225751777180928442368, 601287822085237881366076387699205707954293552436861516365698989675249664, 816043109154030443155530826424968405215312130518315564830638901887827443712, 550395480102324058083829756587101687079643019600227591705517292198756104536064, 187066234252528868616943602753206742377338365015604742652426440927465684766556160, 32165755882301054234550941450830871418521294914695578071344329723744477072418930688, 2845784667705277357051700261867299330578244402843441164410093732167589037151778504704, 132056407896542989040661207679279351798879483286984702628184878883679492625920757334016, 3323227827973551168568011979719700481531482821676853889257626268102434160173209264062464, 46704741379522955382743019883821096468002574306337954508585651802705410922814350601224192, 375430266384472577887737879936424896616453793819382737526870916649676554046368239732129792, 1719940846866160969591687253948465648330959184562822893958279897394903194972988885285470208, 4494099840837246668245842580971553595996530917246109044910944445234516920394236342027943936, 6621364360750630662442225285344255231491799190946957276049018213692728028674391512230920192, 5602550100529810106230284676909436789168549184552081248291562474707738830031645541528502272, 2460608932321369778564331993535470672161048245995118415767185068010688101118816200721170432, 584241707763762209879965574314627206588418770408447109541276690909769310723723999225839616, 76705350133813817821146382111703430717190020467777763060670539074665917820743586804662272, 5672717468267324823102392035969642530874852826983152437810847910029186783315825187094528, 233123374498232994155896781766449862318590948353243143629845786229358613006648000643072, 5196393515704644447606911709281755827252716357902856035160058638668621049076255817728, 61216270764437365208666375624261555908589904172334686811247893864589835987712999424, 374996465550871614066669470582484923085110732016243891436975784140515146729521152, 1183850732695269126372585779218305143491118774320891493872771058269074111856640, 1919476289102499243564000777896234602245338823688307869619589931617537228800, 1596225945534844200123072662202016017294476111605890506109012068565778432, 678808250627293325317771601834866491115583079595549669492921433325568, 146712386116435149753670381901737135624679689039705908695986601984, 15821536624186322390930192437602559401942793394513847336828928, 824532385694604811777841635587279343150217304203000283136, 18892383302779991957738352602869438092268029924605952, 159172216489505689297998404068934007885471416320]
def nE375R8n : List Nat := [1562500, 11078125, 31210000, 43663400, 30319184, 8352560]
def nO0a375R8n : List Nat := [10041, 8408, 576]
def nO0b375R8n : List Nat := [1562500, 13843750, 48270000, 82772500, 69659164, 22916886]
def nO1a375R8n : List Nat := [576, 8408, 10041]
def nO1b375R8n : List Nat := [1562838, 4809700, 5793580, 3427320, 997438, 114244]

set_option maxRecDepth 100000 in
theorem evalH_pF375R8n (X Y : ℝ) : evalH (pF375R8n.map Int.ofNat) X Y = P_F375_R8 X Y := by
  simp only [pF375R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F375_R8; push_cast; ring

theorem evalH_tE375R8 (X Y : ℝ) : evalH [25, 32] X Y = 32 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_uE375R8 (X Y : ℝ) : evalH [25, 38] X Y = 38 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_tO0a375R8 (X Y : ℝ) : evalH [71, 24] X Y = 24 * X + 71 * Y := by simp [evalH]; ring
theorem evalH_tO0b375R8 (X Y : ℝ) : evalH [25, 37] X Y = 37 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_uO0b375R8 (X Y : ℝ) : evalH [25, 49] X Y = 49 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_tO1a375R8 (X Y : ℝ) : evalH [24, 71] X Y = 71 * X + 24 * Y := by simp [evalH]; ring
theorem evalH_tO1b375R8 (X Y : ℝ) : evalH [19, 13] X Y = 13 * X + 19 * Y := by simp [evalH]; ring
theorem evalH_uO1b375R8 (X Y : ℝ) : evalH [25, 13] X Y = 13 * X + 25 * Y := by simp [evalH]; ring

theorem evalH_nE375R8 (C D : ℝ) : evalH (nE375R8n.map Int.ofNat) C D =
    3 * (C + D) * (38 * C + 25 * D) ^ 4 + (2 * C + D) * (32 * C + 25 * D) ^ 4 := by
  simp only [nE375R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO0a375R8 (C D : ℝ) : evalH (nO0a375R8n.map Int.ofNat) C D =
    (24 * C + 71 * D) ^ 2 + 5000 * D * (C + D) := by
  simp only [nO0a375R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO0b375R8 (C D : ℝ) : evalH (nO0b375R8n.map Int.ofNat) C D =
    3 * (C + D) * (49 * C + 25 * D) ^ 4 + (3 * C + D) * (37 * C + 25 * D) ^ 4 := by
  simp only [nO0b375R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO1a375R8 (C D : ℝ) : evalH (nO1a375R8n.map Int.ofNat) C D =
    (71 * C + 24 * D) ^ 2 + 5000 * C * (C + D) := by
  simp only [nO1a375R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO1b375R8 (C D : ℝ) : evalH (nO1b375R8n.map Int.ofNat) C D =
    3 * (C + D) * (13 * C + 25 * D) ^ 4 + (C + 3 * D) * (13 * C + 19 * D) ^ 4 := by
  simp only [nO1b375R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

def e375R8Den : List Fac :=
  [⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[25, 32], 1, 0, 0, 1, 1⟩, ⟨[25, 38], 1, 0, 0, 1, 3⟩] ++
  substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩]
def o0_375R8Den : List Fac :=
  [⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[71, 24], 1, 0, 0, 1, 1⟩, ⟨[25, 37], 1, 0, 0, 1, 1⟩, ⟨[25, 49], 1, 0, 0, 1, 3⟩] ++
  substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]
def o1_375R8Den : List Fac :=
  [⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[24, 71], 1, 0, 0, 1, 1⟩, ⟨[19, 13], 1, 0, 0, 1, 1⟩, ⟨[25, 13], 1, 0, 0, 1, 3⟩] ++
  substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]

def cF375R8A : FPoly := [(736848, [⟨pF375R8n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ e375R8Den ++ o0_375R8Den ++ o1_375R8Den)]
def cF375R8B : FPoly := [
  (70711, [⟨pF375R8n, 2, 0, 0, 1, 1⟩, ⟨nE375R8n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ o0_375R8Den ++ o1_375R8Den),
  (500, [⟨pF375R8n, 2, 0, 1, 1, 1⟩, ⟨nO0a375R8n, 1, 0, 0, 1, 1⟩, ⟨nO0b375R8n, 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e375R8Den ++ o1_375R8Den),
  (500, [⟨pF375R8n, 0, 2, 1, 1, 1⟩, ⟨nO1a375R8n, 1, 0, 0, 1, 1⟩, ⟨nO1b375R8n, 1, 0, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e375R8Den ++ o0_375R8Den)]

set_option maxRecDepth 100000 in
theorem cF375R8_ident (C D : ℝ) : fEvR cF375R8A C D - fEvR cF375R8B C D =
    (736848 : ℝ) * P_F375_R8 C D * (C + D) ^ 3 *
      ((2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3 * DR_B6 (2 * C) D * Q_F (2 * C) D) *
      ((3 * C + D) * (24 * C + 71 * D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
      ((C + 3 * D) * (71 * C + 24 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
    - (70711 * P_F375_R8 (2 * C) D * (3 * (C + D) * (38 * C + 25 * D) ^ 4 + (2 * C + D) * (32 * C + 25 * D) ^ 4) * (C + D) ^ 3 *
        DR_B6 C D * Q_F C D *
        ((3 * C + D) * (24 * C + 71 * D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
        ((C + 3 * D) * (71 * C + 24 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 500 * P_F375_R8 (2 * C) (C + D) * ((24 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) *
        (3 * (C + D) * (49 * C + 25 * D) ^ 4 + (3 * C + D) * (37 * C + 25 * D) ^ 4) * D ^ 2 *
        DR_B6 C D * Q_F C D *
        ((2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3 * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((C + 3 * D) * (71 * C + 24 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 500 * P_F375_R8 (2 * D) (C + D) * ((71 * C + 24 * D) ^ 2 + 5000 * C * (C + D)) *
        (3 * (C + D) * (13 * C + 25 * D) ^ 4 + (C + 3 * D) * (13 * C + 19 * D) ^ 4) * C ^ 2 *
        DR_B6 C D * Q_F C D *
        ((2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3 * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((3 * C + D) * (24 * C + 71 * D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))) := by
  simp only [cF375R8A, cF375R8B, e375R8Den, o0_375R8Den, o1_375R8Den, fEvR, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF375R8n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc,
    evalH_tE375R8, evalH_uE375R8, evalH_tO0a375R8, evalH_tO0b375R8, evalH_uO0b375R8,
    evalH_tO1a375R8, evalH_tO1b375R8, evalH_uO1b375R8,
    evalH_nE375R8, evalH_nO0a375R8, evalH_nO0b375R8, evalH_nO1a375R8, evalH_nO1b375R8]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF375R8_cert : checkPiecesF cF375R8A cF375R8B 158 3640 ((0, 1) :: bpR9) = true := by decide +kernel

theorem evalH_qF375R12 (X Y : ℝ) : evalH [300, 15770, 1683] X Y = 1683 * X ^ 2 + 15770 * X * Y + 300 * Y ^ 2 := by
  simp [evalH]; ring

def loF375R8A : FPoly := [(1, [⟨pF375R8n, 1, 0, 0, 1, 1⟩])]
def loF375R8B : FPoly := [(1000, [⟨[300, 15770, 1683], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF375R8_ident (C D : ℝ) : fEvR loF375R8A C D - fEvR loF375R8B C D =
    P_F375_R8 C D - 1000 * (1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) * DR_B6 C D * Q_F C D := by
  simp only [loF375R8A, loF375R8B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF375R8n, evalH_qFn3, evalH_qF375R12]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF375R8_cert : checkPiecesF loF375R8A loF375R8B 36 815 ((0, 1) :: bpR9) = true := by decide +kernel

end HPoly

theorem phiFr375_R8_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ phiFr375_R8 C D := by
  have := DR_B6_pos hC hD; unfold phiFr375_R8 P_F375_R8 Q_F; positivity

theorem phiF375_R8_eq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF375_R8 C D = (1 / (Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ))) * phiFr375_R8 C D := by
  unfold phiF375_R8 phiFr375_R8
  have := DR_B6_pos hC hD; have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < (C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  field_simp

theorem phiF375_R8_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF375_R8 (2 * C) D + phiF375_R8 (2 * C) (C + D) + phiF375_R8 (2 * D) (C + D) ≤ rhoF375_R8 * phiF375_R8 C D := by
  set S0 : ℝ := Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) with hS0def
  have hS0 : 0 < S0 := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  have hE : phiF375_R8 (2 * C) D ≤ (1 / S0) *
      ((70711 / 100000 : ℝ) * ((3 * (C + D) * (38 * C + 25 * D) ^ 4 + (2 * C + D) * (32 * C + 25 * D) ^ 4) /
        (4 * (2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3)) * phiFr375_R8 (2 * C) D) := by
    rw [phiF375_R8_eq (by positivity) hD]
    have hrat : 1 / (Real.sqrt (2 * C * D) * (2 * C + D) ^ (3 / 4 : ℝ)) =
        (1 / S0) * ((1 / Real.sqrt 2) * ((C + D) / (2 * C + D)) ^ (3 / 4 : ℝ)) := by
      rw [hS0def, Real.div_rpow (by positivity) (by positivity)]
      have hsq : Real.sqrt (2 * C * D) = Real.sqrt 2 * Real.sqrt (C * D) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      rw [hsq]
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < C * D by positivity)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < C + D by positivity) (3 / 4 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * C + D by positivity) (3 / 4 : ℝ)
      field_simp
    have h34 := rpow_three_quarter_amgm (a := C + D) (b := 2 * C + D) (T := 32 * C + 25 * D) (U := 38 * C + 25 * D)
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hm := mul_le_mul rpow_two_neg_half_le h34 (Real.rpow_nonneg (by positivity) _) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (phiFr375_R8_nonneg (by positivity) hD)) (by positivity)
  have hO0 : phiF375_R8 (2 * C) (C + D) ≤ (1 / S0) *
      ((((24 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (24 * C + 71 * D) * (C + D))) *
       ((3 * (C + D) * (49 * C + 25 * D) ^ 4 + (3 * C + D) * (37 * C + 25 * D) ^ 4) /
        (4 * (3 * C + D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3)) * phiFr375_R8 (2 * C) (C + D)) := by
    rw [phiF375_R8_eq (by positivity) (by positivity)]
    have hsum : 2 * C + (C + D) = 3 * C + D := by ring
    have hrat : 1 / (Real.sqrt (2 * C * (C + D)) * (2 * C + (C + D)) ^ (3 / 4 : ℝ)) =
        (1 / S0) * (Real.sqrt (D / (2 * (C + D))) * ((C + D) / (3 * C + D)) ^ (3 / 4 : ℝ)) := by
      rw [hS0def, hsum, Real.div_rpow (by positivity) (by positivity), Real.sqrt_div hD.le]
      have h1 : Real.sqrt (2 * C * (C + D)) = Real.sqrt C * Real.sqrt (2 * (C + D)) := by
        rw [← Real.sqrt_mul hC.le]; congr 1; ring
      have h2 : Real.sqrt (C * D) = Real.sqrt C * Real.sqrt D := Real.sqrt_mul hC.le D
      rw [h1, h2]
      have := Real.sqrt_pos.mpr hC; have := Real.sqrt_pos.mpr hD
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 * (C + D) by positivity)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < C + D by positivity) (3 / 4 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 3 * C + D by positivity) (3 / 4 : ℝ)
      field_simp
    have ha : Real.sqrt (D / (2 * (C + D))) ≤
        ((24 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (24 * C + 71 * D) * (C + D)) :=
      (sqrt_half_ratio_amgm100 (a := D) (b := C + D) (T := 24 * C + 71 * D) hD (by positivity) (by positivity)).trans_eq (by ring)
    have hb := rpow_three_quarter_amgm (a := C + D) (b := 3 * C + D) (T := 37 * C + 25 * D) (U := 49 * C + 25 * D)
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hm := mul_le_mul ha hb (Real.rpow_nonneg (by positivity) _) (by positivity)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (phiFr375_R8_nonneg (by positivity) (by positivity))) (by positivity)
  have hO1 : phiF375_R8 (2 * D) (C + D) ≤ (1 / S0) *
      ((((71 * C + 24 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 24 * D) * (C + D))) *
       ((3 * (C + D) * (13 * C + 25 * D) ^ 4 + (C + 3 * D) * (13 * C + 19 * D) ^ 4) /
        (4 * (C + 3 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3)) * phiFr375_R8 (2 * D) (C + D)) := by
    rw [phiF375_R8_eq (by positivity) (by positivity)]
    have hsum : 2 * D + (C + D) = C + 3 * D := by ring
    have hrat : 1 / (Real.sqrt (2 * D * (C + D)) * (2 * D + (C + D)) ^ (3 / 4 : ℝ)) =
        (1 / S0) * (Real.sqrt (C / (2 * (C + D))) * ((C + D) / (C + 3 * D)) ^ (3 / 4 : ℝ)) := by
      rw [hS0def, hsum, Real.div_rpow (by positivity) (by positivity), Real.sqrt_div hC.le]
      have h1 : Real.sqrt (2 * D * (C + D)) = Real.sqrt D * Real.sqrt (2 * (C + D)) := by
        rw [← Real.sqrt_mul hD.le]; congr 1; ring
      have h2 : Real.sqrt (C * D) = Real.sqrt C * Real.sqrt D := Real.sqrt_mul hC.le D
      rw [h1, h2]
      have := Real.sqrt_pos.mpr hC; have := Real.sqrt_pos.mpr hD
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 * (C + D) by positivity)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < C + D by positivity) (3 / 4 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < C + 3 * D by positivity) (3 / 4 : ℝ)
      field_simp
    have ha : Real.sqrt (C / (2 * (C + D))) ≤
        ((71 * C + 24 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 24 * D) * (C + D)) :=
      (sqrt_half_ratio_amgm100 (a := C) (b := C + D) (T := 71 * C + 24 * D) hC (by positivity) (by positivity)).trans_eq (by ring)
    have hb := rpow_three_quarter_amgm (a := C + D) (b := C + 3 * D) (T := 13 * C + 19 * D) (U := 13 * C + 25 * D)
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hm := mul_le_mul ha hb (Real.rpow_nonneg (by positivity) _) (by positivity)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (phiFr375_R8_nonneg (by positivity) (by positivity))) (by positivity)
  have hrat_con :
      (70711 / 100000 : ℝ) * ((3 * (C + D) * (38 * C + 25 * D) ^ 4 + (2 * C + D) * (32 * C + 25 * D) ^ 4) /
        (4 * (2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3)) * phiFr375_R8 (2 * C) D +
      (((24 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (24 * C + 71 * D) * (C + D))) *
       ((3 * (C + D) * (49 * C + 25 * D) ^ 4 + (3 * C + D) * (37 * C + 25 * D) ^ 4) /
        (4 * (3 * C + D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3)) * phiFr375_R8 (2 * C) (C + D) +
      (((71 * C + 24 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 24 * D) * (C + D))) *
       ((3 * (C + D) * (13 * C + 25 * D) ^ 4 + (C + 3 * D) * (13 * C + 19 * D) ^ 4) /
        (4 * (C + 3 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3)) * phiFr375_R8 (2 * D) (C + D) ≤
      rhoF375_R8 * phiFr375_R8 C D := by
    have h := HPoly.le_of_piecesF HPoly.cF375R8A HPoly.cF375R8B 158 3640 HPoly.bpR9 1 HPoly.cF375R8_cert (by decide) C D hC hD
    have h2 : 0 ≤ HPoly.fEvR HPoly.cF375R8A C D - HPoly.fEvR HPoly.cF375R8B C D := by linarith
    rw [HPoly.cF375R8_ident] at h2
    unfold phiFr375_R8 rhoF375_R8
    have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
    have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
    have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
    have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
    have hR0 := DR_B6_pos hC hD
    have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
    have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
    have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
    generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
    generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢; generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
    generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢; generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
    set M := (1600000 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 3 * d0 * q0 *
        ((2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3 * dE * qe) *
        ((3 * C + D) * (24 * C + 71 * D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3 * dO0 * qo0) *
        ((C + 3 * D) * (71 * C + 24 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3 * dO1 * qo1) with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((46053 / 100000 : ℝ) * (P_F375_R8 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((70711 / 100000 : ℝ) * ((3 * (C + D) * (38 * C + 25 * D) ^ 4 + (2 * C + D) * (32 * C + 25 * D) ^ 4) /
          (4 * (2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3)) * (P_F375_R8 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (((24 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (24 * C + 71 * D) * (C + D))) *
          ((3 * (C + D) * (49 * C + 25 * D) ^ 4 + (3 * C + D) * (37 * C + 25 * D) ^ 4) /
           (4 * (3 * C + D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3)) * (P_F375_R8 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (((71 * C + 24 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 24 * D) * (C + D))) *
          ((3 * (C + D) * (13 * C + 25 * D) ^ 4 + (C + 3 * D) * (13 * C + 19 * D) ^ 4) /
           (4 * (C + 3 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3)) * (P_F375_R8 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((46053 / 100000 : ℝ) * (P_F375_R8 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((70711 / 100000 : ℝ) * ((3 * (C + D) * (38 * C + 25 * D) ^ 4 + (2 * C + D) * (32 * C + 25 * D) ^ 4) /
          (4 * (2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3)) * (P_F375_R8 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (((24 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (24 * C + 71 * D) * (C + D))) *
          ((3 * (C + D) * (49 * C + 25 * D) ^ 4 + (3 * C + D) * (37 * C + 25 * D) ^ 4) /
           (4 * (3 * C + D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3)) * (P_F375_R8 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (((71 * C + 24 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 24 * D) * (C + D))) *
          ((3 * (C + D) * (13 * C + 25 * D) ^ 4 + (C + 3 * D) * (13 * C + 19 * D) ^ 4) /
           (4 * (C + 3 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3)) * (P_F375_R8 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) =
        (736848 : ℝ) * P_F375_R8 C D * (C + D) ^ 3 *
          ((2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3 * dE * qe) *
          ((3 * C + D) * (24 * C + 71 * D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3 * dO0 * qo0) *
          ((C + 3 * D) * (71 * C + 24 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3 * dO1 * qo1)
        - (70711 * P_F375_R8 (2 * C) D * (3 * (C + D) * (38 * C + 25 * D) ^ 4 + (2 * C + D) * (32 * C + 25 * D) ^ 4) * (C + D) ^ 3 *
            d0 * q0 *
            ((3 * C + D) * (24 * C + 71 * D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3 * dO0 * qo0) *
            ((C + 3 * D) * (71 * C + 24 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3 * dO1 * qo1)
          + 500 * P_F375_R8 (2 * C) (C + D) * ((24 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) *
            (3 * (C + D) * (49 * C + 25 * D) ^ 4 + (3 * C + D) * (37 * C + 25 * D) ^ 4) * D ^ 2 *
            d0 * q0 *
            ((2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3 * dE * qe) *
            ((C + 3 * D) * (71 * C + 24 * D) * (13 * C + 19 * D) * (13 * C + 25 * D) ^ 3 * dO1 * qo1)
          + 500 * P_F375_R8 (2 * D) (C + D) * ((71 * C + 24 * D) ^ 2 + 5000 * C * (C + D)) *
            (3 * (C + D) * (13 * C + 25 * D) ^ 4 + (C + 3 * D) * (13 * C + 19 * D) ^ 4) * C ^ 2 *
            d0 * q0 *
            ((2 * C + D) * (32 * C + 25 * D) * (38 * C + 25 * D) ^ 3 * dE * qe) *
            ((3 * C + D) * (24 * C + 71 * D) * (37 * C + 25 * D) * (49 * C + 25 * D) ^ 3 * dO0 * qo0)) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [phiF375_R8_eq hC hD]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / S0)
  linarith

theorem phiF375_R8_lowerQ {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) / 10000) /
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) ≤ phiF375_R8 C D := by
  unfold phiF375_R8
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < (C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) * DR_B6 C D * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F375_R8 C D - 1000 * (1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF375R8A HPoly.loF375R8B 36 815 HPoly.bpR9 1 HPoly.loF375R8_cert (by decide) C D hC hD
    have hid := HPoly.loF375R8_ident C D; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) := by positivity
  have hid : P_F375_R8 C D * (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) -
      (1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) / 10000 *
        (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) * DR_B6 C D * Q_F C D) =
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) *
        (P_F375_R8 C D - 1000 * (1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) * DR_B6 C D * Q_F C D) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem phiF375_R8_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF375_R8 C D := by
  have hl := phiF375_R8_lowerQ hC hD
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < (C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hpos : 0 < ((1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) / 10000) /
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) := by positivity
  exact lt_of_lt_of_le hpos hl

theorem phiF375_R8_21_le : phiF375_R8 2 1 ≤ (787322 / 1000000 : ℝ) := by
  have h108 : (3223709 / 1000000 : ℝ) ≤ Real.sqrt (2 * 1) * (2 + 1 : ℝ) ^ (3 / 4 : ℝ) := by
    apply le_rpow_of_pow_le (n := 4) (by decide) (by norm_num) (by positivity)
    rw [mul_pow, show (Real.sqrt (2 * 1)) ^ 4 = (Real.sqrt (2 * 1) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((2 + 1 : ℝ) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]
    norm_num
  have h1 : phiF375_R8 2 1 ≤ P_F375_R8 2 1 / (10000000 * 2 ^ 2 * 1 ^ 2 * (3223709 / 1000000 : ℝ) * DR_B6 2 1 * Q_F 2 1) := by
    unfold phiF375_R8
    have hQ : 0 < Q_F 2 1 := by unfold Q_F; positivity
    have hR := DR_B6_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    have hP : 0 ≤ P_F375_R8 2 1 := by unfold P_F375_R8; positivity
    have hrew1 : 10000000 * 2 ^ 2 * 1 ^ 2 * Real.sqrt (2 * 1) * (2 + 1 : ℝ) ^ (3 / 4 : ℝ) * DR_B6 2 1 * Q_F 2 1 =
        (10000000 * 2 ^ 2 * 1 ^ 2 * DR_B6 2 1 * Q_F 2 1) * (Real.sqrt (2 * 1) * (2 + 1 : ℝ) ^ (3 / 4 : ℝ)) := by ring
    have hrew2 : 10000000 * 2 ^ 2 * 1 ^ 2 * (3223709 / 1000000 : ℝ) * DR_B6 2 1 * Q_F 2 1 =
        (10000000 * 2 ^ 2 * 1 ^ 2 * DR_B6 2 1 * Q_F 2 1) * (3223709 / 1000000 : ℝ) := by ring
    rw [hrew1, hrew2]
    apply div_le_div_of_nonneg_left hP (by positivity)
    exact mul_le_mul_of_nonneg_left h108 (by positivity)
  refine h1.trans ?_
  unfold P_F375_R8 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

def P_G4_R9 (C D : ℝ) : ℝ :=
  1448199843904755160736006520527228127408818225152 * D ^ 36 + 183902463511065069406905104626206386068034799968190464 * C * D ^ 35 + 8242613996658586351469391033758141680493772400245986033664 * C ^ 2 * D ^ 34 + 175405646793788058833524478557612194743546391035840906930421760 * C ^ 3 * D ^ 33 +
  1227867324398301966001431848088022699725001951111214520941957611520 * C ^ 4 * D ^ 32 + 5755896604360666848763821237680654746066164567907330845219472258629632 * C ^ 5 * D ^ 31 + 11955753485139283170522186755145119741759374151323537450333264952025939968 * C ^ 6 * D ^ 30 + 12726889650952337605734079978127837270007873721433198770931210981332536524800 * C ^ 7 * D ^ 29 +
  6714693206957621812184386728560963177182320666904475168433056381924004132290560 * C ^ 8 * D ^ 28 + 1793599761995802932093902247325122634888679155808352439643292536940490370714697728 * C ^ 9 * D ^ 27 + 243584581261054511517684568126251178710910744344878809429717632006123405472163692544 * C ^ 10 * D ^ 26 + 17174280141883057900656647368705075675719446889302924502260638996130239372522468409344 * C ^ 11 * D ^ 25 +
  644142872706235617406991186055272453654338674740156312035839595851601751499261142368256 * C ^ 12 * D ^ 24 + 13339160861417819641473859574136161550893710137713111465949254707176069217333727897583616 * C ^ 13 * D ^ 23 + 157290978667062228089961317968586329346138297273913306554594409480046125954201340277161984 * C ^ 14 * D ^ 22 + 1079313403055866981914634486314413751102992620191196051217625615335387505275033642338353152 * C ^ 15 * D ^ 21 +
  4320444783080584515462775837471696887181175718600929965492873526105198011862522640906321920 * C ^ 16 * D ^ 20 + 10195569814218375567392541293607678553243240372313278850976102989277715829342454532263641088 * C ^ 17 * D ^ 19 + 14235258101187905066467901721798135160890504906594971747449525990502277702874289448129921024 * C ^ 18 * D ^ 18 + 11927240235155847926719591758023949661177860080911078978844188276526920162286913359154511872 * C ^ 19 * D ^ 17 +
  5672264247427715082161141582323903877347297387277419825984795360543757694393873898942758912 * C ^ 20 * D ^ 16 + 1523131898527385805195134724777411175357726749842313909826900670348916149491717972126859264 * C ^ 21 * D ^ 15 + 232385054347633421461949539640310894609545865850441690196801967623036683700733361973624832 * C ^ 22 * D ^ 14 + 20244510588734426076811986623754046379524433016408149529491466091697439069395227678605312 * C ^ 23 * D ^ 13 +
  995098281342434509794047308166429911078920694642786479928855031799625704617229860995072 * C ^ 24 * D ^ 12 + 26794618496935255599822506809527658047222195818500242260229249882623187310432223232000 * C ^ 25 * D ^ 11 + 382895489856444957035469981910521319502568554407768711556963677162745584152276369408 * C ^ 26 * D ^ 10 + 2831232729188663896848139841495207907665372228411213414626894418684750420303151104 * C ^ 27 * D ^ 9 +
  10667304311318190555476314133257293893376074866012074465345156225061446586728448 * C ^ 28 * D ^ 8 + 20276622191463692103503692389151132029203530580478104826832327203459466002432 * C ^ 29 * D ^ 7 + 19346514262720542514468239555299140089801570692025767617824441199822372864 * C ^ 30 * D ^ 6 + 9200142265252151382704472725222490256101437080505628407292846531411968 * C ^ 31 * D ^ 5 +
  2173061380274331069696951371572225354651241133092832682241073086464 * C ^ 32 * D ^ 4 + 247906300833319981074198951959541996291374093875453857204535296 * C ^ 33 * D ^ 3 + 13879545307930271807944331510729450757281966497602111275008 * C ^ 34 * D ^ 2 + 296051159258048990216280793940790201519618856172126208 * C ^ 35 * D +
  2326587620665505036668205591387583114080562446336 * C ^ 36

noncomputable def psiG04_R9 (C D : ℝ) : ℝ :=
  P_G4_R9 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D)

def psiGr4_R9 (C D : ℝ) : ℝ :=
  P_G4_R9 C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * DR_B6 C D) * Q_F C D)

def muG4_R9 : ℝ := 50917 / 100000

namespace HPoly
def pG4R9n : List Nat := [1448199843904755160736006520527228127408818225152, 183902463511065069406905104626206386068034799968190464, 8242613996658586351469391033758141680493772400245986033664, 175405646793788058833524478557612194743546391035840906930421760, 1227867324398301966001431848088022699725001951111214520941957611520, 5755896604360666848763821237680654746066164567907330845219472258629632, 11955753485139283170522186755145119741759374151323537450333264952025939968, 12726889650952337605734079978127837270007873721433198770931210981332536524800, 6714693206957621812184386728560963177182320666904475168433056381924004132290560, 1793599761995802932093902247325122634888679155808352439643292536940490370714697728, 243584581261054511517684568126251178710910744344878809429717632006123405472163692544, 17174280141883057900656647368705075675719446889302924502260638996130239372522468409344, 644142872706235617406991186055272453654338674740156312035839595851601751499261142368256, 13339160861417819641473859574136161550893710137713111465949254707176069217333727897583616, 157290978667062228089961317968586329346138297273913306554594409480046125954201340277161984, 1079313403055866981914634486314413751102992620191196051217625615335387505275033642338353152, 4320444783080584515462775837471696887181175718600929965492873526105198011862522640906321920, 10195569814218375567392541293607678553243240372313278850976102989277715829342454532263641088, 14235258101187905066467901721798135160890504906594971747449525990502277702874289448129921024, 11927240235155847926719591758023949661177860080911078978844188276526920162286913359154511872, 5672264247427715082161141582323903877347297387277419825984795360543757694393873898942758912, 1523131898527385805195134724777411175357726749842313909826900670348916149491717972126859264, 232385054347633421461949539640310894609545865850441690196801967623036683700733361973624832, 20244510588734426076811986623754046379524433016408149529491466091697439069395227678605312, 995098281342434509794047308166429911078920694642786479928855031799625704617229860995072, 26794618496935255599822506809527658047222195818500242260229249882623187310432223232000, 382895489856444957035469981910521319502568554407768711556963677162745584152276369408, 2831232729188663896848139841495207907665372228411213414626894418684750420303151104, 10667304311318190555476314133257293893376074866012074465345156225061446586728448, 20276622191463692103503692389151132029203530580478104826832327203459466002432, 19346514262720542514468239555299140089801570692025767617824441199822372864, 9200142265252151382704472725222490256101437080505628407292846531411968, 2173061380274331069696951371572225354651241133092832682241073086464, 247906300833319981074198951959541996291374093875453857204535296, 13879545307930271807944331510729450757281966497602111275008, 296051159258048990216280793940790201519618856172126208, 2326587620665505036668205591387583114080562446336]
set_option maxRecDepth 100000 in
theorem evalH_pG4R9n (X Y : ℝ) : evalH (pG4R9n.map Int.ofNat) X Y = P_G4_R9 X Y := by
  simp only [pG4R9n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_G4_R9; push_cast; ring

def cG4R9A : FPoly := [(40733600, [⟨pG4R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++ [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩] ++ [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]
def cG4R9B : FPoly := [(10000, [⟨pG4R9n, 2, 0, 0, 1, 1⟩, ⟨[2000000, 5828000, 3999396], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩] ++ [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pG4R9n, 2, 0, 1, 1, 1⟩, ⟨[2000000, 7464000, 5999824], 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++ [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 2⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pG4R9n, 0, 2, 1, 1, 1⟩, ⟨[5999824, 7464000, 2000000], 1, 0, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++ [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cG4R9_ident (C D : ℝ) : fEvR cG4R9A C D - fEvR cG4R9B C D =
    (40733600 : ℝ) * P_G4_R9 C D * (C + D) ^ 2 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      - (10000 * P_G4_R9 (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 3 * DR_B6 C D * Q_F C D * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
        + 10000 * P_G4_R9 (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 * (C + D) * DR_B6 C D * Q_F C D * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
        + 10000 * P_G4_R9 (2 * D) (C + D) * ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) * C ^ 2 * (C + D) * DR_B6 C D * Q_F C D * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * DR_B6 (2 * C) D * Q_F (2 * C) D) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))) := by
  simp only [cG4R9A, cG4R9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pG4R9n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc,
    evalH_tE, evalH_tO0, evalH_tO1, evalH_nE, evalH_nO0, evalH_nO1]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cG4R9_cert : checkPiecesF cG4R9A cG4R9B 149 3460 ((0, 1) :: bpR9) = true := by decide +kernel

def loG4R9A : FPoly := [(1, [⟨pG4R9n, 1, 0, 0, 1, 1⟩])]
def loG4R9Bq : FPoly := [(100000, [⟨[164, 514, 262], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loG4R9q_ident (C D : ℝ) : fEvR loG4R9A C D - fEvR loG4R9Bq C D =
    P_G4_R9 C D - 100000 * (262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) * DR_B6 C D * Q_F C D := by
  simp only [loG4R9A, loG4R9Bq, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pG4R9n, evalH_qFn3, evalH_qG4]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loG4R9q_cert : checkPiecesF loG4R9A loG4R9Bq 36 802 ((0, 1) :: bpR9) = true := by decide +kernel

theorem evalH_qG4R12 (X Y : ℝ) : evalH [164, 545, 230] X Y = 230 * X ^ 2 + 545 * X * Y + 164 * Y ^ 2 := by
  simp [evalH]; ring

def loG4R9Bq2 : FPoly := [(100000, [⟨[164, 545, 230], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loG4R9q2_ident (C D : ℝ) : fEvR loG4R9A C D - fEvR loG4R9Bq2 C D =
    P_G4_R9 C D - 100000 * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) * DR_B6 C D * Q_F C D := by
  simp only [loG4R9A, loG4R9Bq2, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pG4R9n, evalH_qFn3, evalH_qG4R12]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loG4R9q2_cert : checkPiecesF loG4R9A loG4R9Bq2 36 802 ((0, 1) :: bpR9) = true := by decide +kernel

def inv4R12A : FPoly := [(158532181921, [⟨[164, 545, 230], 1, 0, 0, 1, 4⟩])]
def inv4R12B : FPoly := [(1600000000000000000000, [⟨[0, 1, 0], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 6⟩])]

theorem inv4R12_ident (C D : ℝ) : fEvR inv4R12A C D - fEvR inv4R12B C D =
    (158532181921 : ℝ) * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) ^ 4 -
    (1600000000000000000000 : ℝ) * (C * D) * (C + D) ^ 6 := by
  simp only [inv4R12A, inv4R12B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    prodEvR, Fac.evR, List.prod_cons, List.prod_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_qG4R12, evalH_xy4, evalH_g11]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

theorem inv4R12_cert : checkPiecesF inv4R12A inv4R12B 8 113 ((0, 1) :: bpInv4) = true := by decide +kernel

theorem evalH_qB54R12 (X Y : ℝ) : evalH [100, 3000, 389] X Y = 389 * X ^ 2 + 3000 * X * Y + 100 * Y ^ 2 := by
  simp [evalH]; ring

end HPoly

theorem psiGr4_R9_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ psiGr4_R9 C D := by
  have := DR_B6_pos hC hD; unfold psiGr4_R9 P_G4_R9 Q_F; positivity

theorem psiG04_R9_eq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : psiG04_R9 C D = (1 / Real.sqrt (C + D)) * psiGr4_R9 C D := by
  unfold psiG04_R9 psiGr4_R9
  have := DR_B6_pos hC hD; have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  field_simp

theorem psiG04_R9_child {x y a b T : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hT : 0 < T) (hb : x + y = b) :
    psiG04_R9 x y ≤ (1 / Real.sqrt a) * ((T ^ 2 + 1000000 * (a * b)) / (2000 * T * b) * psiGr4_R9 x y) := by
  have hb0 : 0 < b := by rw [← hb]; positivity
  rw [psiG04_R9_eq hx hy, hb]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hre : 1 / Real.sqrt b = (1 / Real.sqrt a) * Real.sqrt (a / b) := by rw [Real.sqrt_div ha.le]; field_simp
  rw [hre, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sqrt_ratio_amgm ha hb0 hT) (psiGr4_R9_nonneg hx hy)) (by positivity)

theorem psiGr4_R9_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * psiGr4_R9 (2 * C) D +
    ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * psiGr4_R9 (2 * C) (C + D) +
    ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * psiGr4_R9 (2 * D) (C + D) ≤
    muG4_R9 * psiGr4_R9 C D := by
  have h := HPoly.le_of_piecesF HPoly.cG4R9A HPoly.cG4R9B 149 3460 HPoly.bpR9 1 HPoly.cG4R9_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cG4R9A C D - HPoly.fEvR HPoly.cG4R9B C D := by linarith
  rw [HPoly.cG4R9_ident] at h2
  unfold psiGr4_R9 muG4_R9
  have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
  have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
  have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
  have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
  have hR0 := DR_B6_pos hC hD
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
  have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
  have h31 : 2 * C + (C + D) = 3 * C + D := by ring
  have h13 : 2 * D + (C + D) = C + 3 * D := by ring
  rw [h31, h13]
  generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
  generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢; generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
  generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
  generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢; generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
  have hTE : 0 < 1414 * C + 1000 * D := by positivity
  have hTO0 : 0 < 1732 * C + 1000 * D := by positivity
  have hTO1 : 0 < 1000 * C + 1732 * D := by positivity
  set M := (10000 * 10000000 * 2000 * 4 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 2 * ((C + D) * d0) * q0 *
      ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1) with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((50917 / 100000 : ℝ) * (P_G4_R9 C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_G4_R9 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_G4_R9 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0)) +
       ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * (P_G4_R9 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * ((C + 3 * D) * dO1) * qo1)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((50917 / 100000 : ℝ) * (P_G4_R9 C D / (10000000 * C ^ 2 * D ^ 2 * ((C + D) * d0) * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_G4_R9 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * ((2 * C + D) * dE) * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_G4_R9 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * ((3 * C + D) * dO0) * qo0)) +
       ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * (P_G4_R9 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * ((C + 3 * D) * dO1) * qo1)))) =
      (40733600 : ℝ) * P_G4_R9 C D * (C + D) ^ 2 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1)
      - (10000 * P_G4_R9 (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 3 * d0 * q0 * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1)
        + 10000 * P_G4_R9 (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 * (C + D) * d0 * q0 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1000 * C + 1732 * D) * (C + 3 * D) ^ 2 * dO1 * qo1)
        + 10000 * P_G4_R9 (2 * D) (C + D) * ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) * C ^ 2 * (C + D) * d0 * q0 * ((1414 * C + 1000 * D) * (2 * C + D) ^ 2 * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) ^ 2 * dO0 * qo0)) := by
    rw [hMdef]; field_simp; ring
  rw [hclear]; exact h2

theorem psiG04_R9_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    psiG04_R9 (2 * C) D + psiG04_R9 (2 * C) (C + D) + psiG04_R9 (2 * D) (C + D) ≤ muG4_R9 * psiG04_R9 C D := by
  have hCD : 0 < C + D := by positivity
  have hE := psiG04_R9_child (x := 2 * C) (y := D) (a := C + D) (b := 2 * C + D) (T := 1414 * C + 1000 * D) (by positivity) hD hCD (by positivity) rfl
  have hO0 := psiG04_R9_child (x := 2 * C) (y := C + D) (a := C + D) (b := 3 * C + D) (T := 1732 * C + 1000 * D) (by positivity) hCD hCD (by positivity) (by ring)
  have hO1 := psiG04_R9_child (x := 2 * D) (y := C + D) (a := C + D) (b := C + 3 * D) (T := 1000 * C + 1732 * D) (by positivity) hCD hCD (by positivity) (by ring)
  have hr := psiGr4_R9_contract hC hD
  have hs : 0 ≤ 1 / Real.sqrt (C + D) := by positivity
  rw [psiG04_R9_eq hC hD]
  have := mul_le_mul_of_nonneg_left hr hs; nlinarith

theorem psiG04_R9_lowerQ {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)) ≤ psiG04_R9 C D := by
  unfold psiG04_R9
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_G4_R9 C D - 100000 * (262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loG4R9A HPoly.loG4R9Bq 36 802 HPoly.bpR9 1 HPoly.loG4R9q_cert (by decide) C D hC hD
    have hid := HPoly.loG4R9q_ident C D; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D) := by positivity
  have hid : (262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) / 100 *
      (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D) =
      (100000 * (262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) * DR_B6 C D * Q_F C D) *
      (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem psiG04_R9_lowerQ2 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)) ≤ psiG04_R9 C D := by
  unfold psiG04_R9
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_G4_R9 C D - 100000 * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loG4R9A HPoly.loG4R9Bq2 36 802 HPoly.bpR9 1 HPoly.loG4R9q2_cert (by decide) C D hC hD
    have hid := HPoly.loG4R9q2_ident C D; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D) := by positivity
  have hid : (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) / 100 *
      (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * ((C + D) * DR_B6 C D) * Q_F C D) =
      (100000 * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) * DR_B6 C D * Q_F C D) *
      (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)) := by ring
  nlinarith [mul_nonneg hm hpol]

noncomputable def phiG4_R9 (C D : ℝ) : ℝ := (631 / 1000 : ℝ) * psiG04_R9 C D

theorem phiG4_R9_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiG4_R9 C D := by
  unfold phiG4_R9
  have hl := psiG04_R9_lowerQ hC hD
  have hpos : 0 < ((262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)) := by positivity
  have : 0 < psiG04_R9 C D := lt_of_lt_of_le hpos hl
  positivity

theorem phiG4_R9_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiG4_R9 (2 * C) D + phiG4_R9 (2 * C) (C + D) + phiG4_R9 (2 * D) (C + D) ≤ muG4_R9 * phiG4_R9 C D := by
  unfold phiG4_R9; have := psiG04_R9_contract hC hD; nlinarith

theorem phiG4_R9_inv {C D M Mq : ℝ} (hC : 0 < C) (hD : 0 < D) (_hM : 0 < M) (hMq : 0 < Mq)
    (hCD : C * D ≤ M) (hq4 : M ^ 3 ≤ Mq ^ 4) :
    1 / (C * D) ≤ (Mq / 2) * phiG4_R9 C D := by
  have hfl : (631 / 1000 : ℝ) * (((230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D))) ≤ phiG4_R9 C D :=
    mul_le_mul_of_nonneg_left (psiG04_R9_lowerQ2 hC hD) (by norm_num)
  have hpow : (C * D) ^ 3 ≤ Mq ^ 4 := (pow_le_pow_left₀ (by positivity) hCD 3).trans hq4
  have hinv_p : (1600000000000000000000 : ℝ) * (C * D) * (C + D) ^ 6 ≤ (158532181921 : ℝ) * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) ^ 4 := by
    have h := HPoly.le_of_piecesF HPoly.inv4R12A HPoly.inv4R12B 8 113 HPoly.bpInv4 1 HPoly.inv4R12_cert (by decide) C D hC hD
    have hid := HPoly.inv4R12_ident C D; linarith
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hs4 : Real.sqrt (C + D) ^ 4 = (C + D) ^ 2 := by
    calc Real.sqrt (C + D) ^ 4 = (Real.sqrt (C + D) ^ 2) ^ 2 := by ring
      _ = (C + D) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have hle4 : (200000 * C * D * Real.sqrt (C + D) * (C + D)) ^ 4 ≤
      (631 * Mq * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2)) ^ 4 := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hs4]
    have h1 := mul_le_mul hpow hinv_p (by positivity) (by positivity)
    have hL : (200000 : ℝ) ^ 4 * C ^ 4 * D ^ 4 * (C + D) ^ 2 * (C + D) ^ 4 =
        (C * D) ^ 3 * ((1600000000000000000000 : ℝ) * (C * D) * (C + D) ^ 6) := by ring
    have hR : (631 : ℝ) ^ 4 * Mq ^ 4 * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) ^ 4 =
        Mq ^ 4 * ((158532181921 : ℝ) * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) ^ 4) := by ring
    rw [hL, hR]; exact h1
  have hle : 200000 * C * D * Real.sqrt (C + D) * (C + D) ≤
      631 * Mq * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hle4
  have hstep : 1 / (C * D) ≤ (Mq / 2) * ((631 / 1000 : ℝ) * (((230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)))) := by
    have hden : 0 < 2 * 1000 * 100 * (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)) := by positivity
    have hrhs : (Mq / 2) * ((631 / 1000 : ℝ) * (((230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)))) =
        (631 * Mq * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2)) / (2 * 1000 * 100 * (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D))) := by
      field_simp [hC.ne', hD.ne', hs.ne']
    rw [hrhs, div_le_div_iff₀ (by positivity) hden]
    have hL : 1 * (2 * 1000 * 100 * (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D))) =
        (C * D) * (200000 * C * D * Real.sqrt (C + D) * (C + D)) := by ring
    have hR : 631 * Mq * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2) * (C * D) =
        (C * D) * (631 * Mq * (230 * C ^ 2 + 545 * C * D + 164 * D ^ 2)) := by ring
    rw [hL, hR]; exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact hstep.trans (mul_le_mul_of_nonneg_left hfl (by positivity))

theorem psiG04_R9_21_le : psiG04_R9 2 1 ≤ (1120547544 / 1000000000 : ℝ) := by
  have hsq : (692820323 / 400000000 : ℝ) ≤ Real.sqrt (2 + 1) := by
    rw [show (692820323 / 400000000 : ℝ) = Real.sqrt ((692820323 / 400000000 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : psiG04_R9 2 1 ≤ P_G4_R9 2 1 / (10000000 * 2 ^ 2 * 1 ^ 2 * (692820323 / 400000000 : ℝ) * ((2 + 1) * DR_B6 2 1) * Q_F 2 1) := by
    unfold psiG04_R9
    have hQ : 0 < Q_F 2 1 := by unfold Q_F; positivity
    have hR := DR_B6_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    have hP : 0 ≤ P_G4_R9 2 1 := by unfold P_G4_R9; positivity
    apply div_le_div_of_nonneg_left hP (by positivity); gcongr
  refine h1.trans ?_
  unfold P_G4_R9 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem phiG4_R9_21_le : phiG4_R9 2 1 ≤ (707065501 / 1000000000 : ℝ) := by
  unfold phiG4_R9; have := psiG04_R9_21_le; linarith

def fwdSpecG4_R9 : FwdSpec where
  twoA := 7; htwoA := by decide
  phi := phiG4_R9; rho := muG4_R9; rhoEO := muG4_R9
  hrho_nn := by unfold muG4_R9; norm_num
  hrhoEO_nn := by unfold muG4_R9; norm_num
  hpos := fun _ _ hC hD => phiG4_R9_pos hC hD
  hcontract := fun _ _ hC hD => phiG4_R9_contract hC hD
  heo0 := fun C D hD hCD => by
    have hC : 0 < C := lt_of_lt_of_le hD hCD
    have hc := phiG4_R9_contract hC hD
    have hp := phiG4_R9_pos (by positivity : 0 < 2 * D) (by positivity : 0 < C + D)
    linarith
  hinv := fun _ _ _ _ hC hD hM hMq hCD hq4 => phiG4_R9_inv hC hD hM hMq hCD hq4

def d_phiF375_R8_21 : DyadicHi := DyadicHi.ofRat 787322 1000000
def d_rhoF375_R8_R8 : DyadicHi := DyadicHi.ofRat 46053 100000
def d_phiG4_R9_21 : DyadicHi := DyadicHi.ofRat 707065501 1000000000
def d_muG4_R9 : DyadicHi := DyadicHi.ofRat 50917 100000
def P_F2125_R9 (C D : ℝ) : ℝ :=
  4405633824033898491353542763927925297527128064 * D ^ 36 + 325757032908969069683103220116833354170085614288896 * C * D ^ 35 + 6042094012625587159517425310319041649784537251233923072 * C ^ 2 * D ^ 34 + 245677440188667864325780876369626042517445557596506267058176 * C ^ 3 * D ^ 33 +
  556477785424833603260255804370084825338291973185047985179852800 * C ^ 4 * D ^ 32 + 5552726162893441833707306537650776635089827800785571478261664317440 * C ^ 5 * D ^ 31 + 23733027809268874325362196008925116742395087391938604043186956394299392 * C ^ 6 * D ^ 30 + 45530465185132916171115365584446844539393140107910400632398065001989931008 * C ^ 7 * D ^ 29 +
  44896889667157809837169235326443979355009967370863426795913975694142270865408 * C ^ 8 * D ^ 28 + 21934112924029995793936105884141197819281969362878848537019680854519860447674368 * C ^ 9 * D ^ 27 + 5416179731326261779415944176742584418299558718599585640085689436376220709855166464 * C ^ 10 * D ^ 26 + 679011962239300033509605734302778043294438263736660018483784995542531927421996761088 * C ^ 11 * D ^ 25 +
  43962728739435704022379215943548215871518161562297374256868406868190344497844902166528 * C ^ 12 * D ^ 24 + 1502502539525943276626354332075628823750042278499627386120524083161630047947679061770240 * C ^ 13 * D ^ 23 + 27872206373064452172232899854647685091500125282928612929071929628901462928063580361195520 * C ^ 14 * D ^ 22 + 286096075432220889502723286471407538571582043126218324674498353287646239115342407773716480 * C ^ 15 * D ^ 21 +
  1614391123776533319854579159362740707142913951581144933785495359671894306768542222663024640 * C ^ 16 * D ^ 20 + 4813949331686125384017591696793810949033382071236374266995852981255513380893732103910326272 * C ^ 17 * D ^ 19 + 7108293456633680827035684904324868286929546879789392105471076929629358182168693869346029568 * C ^ 18 * D ^ 18 + 4899623810492800435758048681512783317722666465751387403704187062361311406890110248588148736 * C ^ 19 * D ^ 17 +
  1673872573565602131400862637159711567365802103981242579319705611266585372089557145238896640 * C ^ 20 * D ^ 16 + 303860242038826682447965121726775616365827211529463263672125228750646266638118094783905792 * C ^ 21 * D ^ 15 + 30636531703597477722261077843465830073581490621471095854945410897887667289921036627214336 * C ^ 22 * D ^ 14 + 1744128314090884742395266654678478971280623415655842045025285696004204069263876219207680 * C ^ 23 * D ^ 13 +
  55870097748705432504639142001259699968814906516902801920468220519132521471052787744768 * C ^ 24 * D ^ 12 + 1004502675065060425162818510306268879341013484670507391501000951155282223210917003264 * C ^ 25 * D ^ 11 + 10180154453874985586431792368676634543837965794419496201208107274969520507602337792 * C ^ 26 * D ^ 10 + 58367540419971773725238332787135486909739753871301766371313486433361930716446720 * C ^ 27 * D ^ 9 +
  187167904827242401596066461187933667083550931043073084759323101743029378088960 * C ^ 28 * D ^ 8 + 327133054348502458788850359720875434446281025934286723040487978308034625536 * C ^ 29 * D ^ 7 + 301986251986142261438560654363144969821013974999204548857653356648202240 * C ^ 30 * D ^ 6 + 143357127662652478297010431729028998287491838639102843076915434094592 * C ^ 31 * D ^ 5 +
  34148971203301191600167855231103793029605707582273067052527779840 * C ^ 32 * D ^ 4 + 3986313740787461711607500387196597953251466008784117111455744 * C ^ 33 * D ^ 3 + 219026450739339935442744520388326601791478787223813357568 * C ^ 34 * D ^ 2 + 5088238475787845185128937795594387813275496234352640 * C ^ 35 * D +
  40797707172881217989960465236038975857669177344 * C ^ 36

noncomputable def phiF2125_R9 (C D : ℝ) : ℝ :=
  P_F2125_R9 C D / (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) * DR_B6 C D * Q_F C D)

def phiFr2125_R9 (C D : ℝ) : ℝ :=
  P_F2125_R9 C D / (10000000 * C ^ 2 * D ^ 2 * DR_B6 C D * Q_F C D)

def rhoF2125_R8 : ℝ := 94403 / 100000
namespace HPoly
def nE21R8n : List Nat := [40000000000, 281800000000, 809756500000, 1218652880000, 1015806558400, 445657019008, 80547344416]
def nO021R8n : List Nat := [40000000000, 323600000000, 1024918500000, 1648939020000, 1437036211100, 648567839259, 119164657877]
def nO121R8n : List Nat := [119164657877, 648567839259, 1437036211100, 1648939020000, 1024918500000, 323600000000, 40000000000]

def pF2125R9n : List Nat := [4405633824033898491353542763927925297527128064, 325757032908969069683103220116833354170085614288896, 6042094012625587159517425310319041649784537251233923072, 245677440188667864325780876369626042517445557596506267058176, 556477785424833603260255804370084825338291973185047985179852800, 5552726162893441833707306537650776635089827800785571478261664317440, 23733027809268874325362196008925116742395087391938604043186956394299392, 45530465185132916171115365584446844539393140107910400632398065001989931008, 44896889667157809837169235326443979355009967370863426795913975694142270865408, 21934112924029995793936105884141197819281969362878848537019680854519860447674368, 5416179731326261779415944176742584418299558718599585640085689436376220709855166464, 679011962239300033509605734302778043294438263736660018483784995542531927421996761088, 43962728739435704022379215943548215871518161562297374256868406868190344497844902166528, 1502502539525943276626354332075628823750042278499627386120524083161630047947679061770240, 27872206373064452172232899854647685091500125282928612929071929628901462928063580361195520, 286096075432220889502723286471407538571582043126218324674498353287646239115342407773716480, 1614391123776533319854579159362740707142913951581144933785495359671894306768542222663024640, 4813949331686125384017591696793810949033382071236374266995852981255513380893732103910326272, 7108293456633680827035684904324868286929546879789392105471076929629358182168693869346029568, 4899623810492800435758048681512783317722666465751387403704187062361311406890110248588148736, 1673872573565602131400862637159711567365802103981242579319705611266585372089557145238896640, 303860242038826682447965121726775616365827211529463263672125228750646266638118094783905792, 30636531703597477722261077843465830073581490621471095854945410897887667289921036627214336, 1744128314090884742395266654678478971280623415655842045025285696004204069263876219207680, 55870097748705432504639142001259699968814906516902801920468220519132521471052787744768, 1004502675065060425162818510306268879341013484670507391501000951155282223210917003264, 10180154453874985586431792368676634543837965794419496201208107274969520507602337792, 58367540419971773725238332787135486909739753871301766371313486433361930716446720, 187167904827242401596066461187933667083550931043073084759323101743029378088960, 327133054348502458788850359720875434446281025934286723040487978308034625536, 301986251986142261438560654363144969821013974999204548857653356648202240, 143357127662652478297010431729028998287491838639102843076915434094592, 34148971203301191600167855231103793029605707582273067052527779840, 3986313740787461711607500387196597953251466008784117111455744, 219026450739339935442744520388326601791478787223813357568, 5088238475787845185128937795594387813275496234352640, 40797707172881217989960465236038975857669177344]

set_option maxRecDepth 100000 in
theorem evalH_pF2125R9n (X Y : ℝ) : evalH (pF2125R9n.map Int.ofNat) X Y = P_F2125_R9 X Y := by
  simp only [pF2125R9n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F2125_R9; push_cast; ring

def ratioF2125R9A : FPoly := [(100, [⟨pF2125R9n, 1, 0, 0, 1, 1⟩])]
def ratioF2125R9B : FPoly := [(73, [⟨pF2125n, 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem ratioF2125R9_ident (C D : ℝ) : fEvR ratioF2125R9A C D - fEvR ratioF2125R9B C D =
    100 * P_F2125_R9 C D - 73 * P_F2125 C D := by
  simp only [ratioF2125R9A, ratioF2125R9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    prodEvR, Fac.evR, List.prod_cons, List.prod_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF2125R9n, evalH_pF2125n, zero_mul, add_zero, zero_add, one_mul, mul_one]; ring

set_option maxRecDepth 100000 in
theorem ratioF2125R9_cert : checkPiecesF ratioF2125R9A ratioF2125R9B 36 754 ((0, 1) :: bpRatio2125) = true := by decide +kernel

theorem evalH_uE21R8 (X Y : ℝ) : evalH [100, 92] X Y = 92 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_uO021R8 (X Y : ℝ) : evalH [100, 87] X Y = 87 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_uO121R8 (X Y : ℝ) : evalH [87, 100] X Y = 100 * X + 87 * Y := by simp [evalH]; ring

theorem evalH_nE21R8 (C D : ℝ) : evalH (nE21R8n.map Int.ofNat) C D =
    500000 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) * (C + D) ^ 4 +
      3 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 4 := by
  simp only [nE21R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO021R8 (C D : ℝ) : evalH (nO021R8n.map Int.ofNat) C D =
    500000 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) * (C + D) ^ 4 +
      3 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 4 := by
  simp only [nO021R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO121R8 (C D : ℝ) : evalH (nO121R8n.map Int.ofNat) C D =
    500000 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) * (C + D) ^ 4 +
      3 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 4 := by
  simp only [nO121R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

def e21R8Den : List Fac :=
  [⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩, ⟨[100, 92], 1, 0, 0, 1, 3⟩] ++
  substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩]
def o0_21R8Den : List Fac :=
  [⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[100, 173], 1, 0, 0, 1, 1⟩, ⟨[100, 87], 1, 0, 0, 1, 3⟩] ++
  substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]
def o1_21R8Den : List Fac :=
  [⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[173, 100], 1, 0, 0, 1, 1⟩, ⟨[87, 100], 1, 0, 0, 1, 3⟩] ++
  substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]

def cF2125R8A : FPoly := [(377612, [⟨pF2125R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ e21R8Den ++ o0_21R8Den ++ o1_21R8Den)]
def cF2125R8B : FPoly := [
  (250, [⟨pF2125R9n, 2, 0, 0, 1, 1⟩, ⟨nE21R8n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ o0_21R8Den ++ o1_21R8Den),
  (250, [⟨pF2125R9n, 2, 0, 1, 1, 1⟩, ⟨nO021R8n, 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e21R8Den ++ o1_21R8Den),
  (250, [⟨pF2125R9n, 0, 2, 1, 1, 1⟩, ⟨nO121R8n, 1, 0, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e21R8Den ++ o0_21R8Den)]

set_option maxRecDepth 100000 in
theorem cF2125R8_ident (C D : ℝ) : fEvR cF2125R8A C D - fEvR cF2125R8B C D =
    (377612 : ℝ) * P_F2125_R9 C D * (C + D) ^ 3 *
      ((2 * C + D) * (141 * C + 100 * D) * (92 * C + 100 * D) ^ 3 * DR_B6 (2 * C) D * Q_F (2 * C) D) *
      ((3 * C + D) * (173 * C + 100 * D) * (87 * C + 100 * D) ^ 3 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
      ((C + 3 * D) * (100 * C + 173 * D) * (100 * C + 87 * D) ^ 3 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
    - (250 * P_F2125_R9 (2 * C) D *
        (500000 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) * (C + D) ^ 4 + 3 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 4) *
        (C + D) ^ 2 * DR_B6 C D * Q_F C D *
        ((3 * C + D) * (173 * C + 100 * D) * (87 * C + 100 * D) ^ 3 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
        ((C + 3 * D) * (100 * C + 173 * D) * (100 * C + 87 * D) ^ 3 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 250 * P_F2125_R9 (2 * C) (C + D) *
        (500000 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) * (C + D) ^ 4 + 3 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 4) *
        D ^ 2 * DR_B6 C D * Q_F C D *
        ((2 * C + D) * (141 * C + 100 * D) * (92 * C + 100 * D) ^ 3 * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((C + 3 * D) * (100 * C + 173 * D) * (100 * C + 87 * D) ^ 3 * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 250 * P_F2125_R9 (2 * D) (C + D) *
        (500000 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) * (C + D) ^ 4 + 3 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 4) *
        C ^ 2 * DR_B6 C D * Q_F C D *
        ((2 * C + D) * (141 * C + 100 * D) * (92 * C + 100 * D) ^ 3 * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((3 * C + D) * (173 * C + 100 * D) * (87 * C + 100 * D) ^ 3 * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))) := by
  simp only [cF2125R8A, cF2125R8B, e21R8Den, o0_21R8Den, o1_21R8Den, fEvR, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF2125R9n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc,
    evalH_tE21, evalH_tO021, evalH_tO121, evalH_uE21R8, evalH_uO021R8, evalH_uO121R8,
    evalH_nE21R8, evalH_nO021R8, evalH_nO121R8]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF2125R8_cert : checkPiecesF cF2125R8A cF2125R8B 156 3640 ((0, 1) :: bpR9) = true := by decide +kernel

def nOB375R8n : List Nat := [87958225, 1281477014, 6209492655, 14208086580, 16975796255, 10300075350, 2517104513]

theorem evalH_tBO375R8 (X Y : ℝ) : evalH [25, 141] X Y = 141 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_uBO375R8 (X Y : ℝ) : evalH [19, 23] X Y = 23 * X + 19 * Y := by simp [evalH]; ring

theorem evalH_nOB375R8 (u v : ℝ) : evalH (nOB375R8n.map Int.ofNat) u v =
    15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
      24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4 := by
  simp only [nOB375R8n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_qF2125R12 (X Y : ℝ) : evalH [168, 5060, 4190] X Y = 4190 * X ^ 2 + 5060 * X * Y + 168 * Y ^ 2 := by
  simp [evalH]; ring

def loF2125R12A : FPoly := [(1, [⟨pF2125R9n, 1, 0, 0, 1, 1⟩])]
def loF2125R12B : FPoly := [(100, [⟨[168, 5060, 4190], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF2125R12_ident (C D : ℝ) : fEvR loF2125R12A C D - fEvR loF2125R12B C D =
    P_F2125_R9 C D - 100 * (4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2) * DR_B6 C D * Q_F C D := by
  simp only [loF2125R12A, loF2125R12B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF2125R9n, evalH_qFn3, evalH_qF2125R12]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF2125R12_cert : checkPiecesF loF2125R12A loF2125R12B 36 815 ((0, 1) :: bpR9) = true := by decide +kernel

theorem evalH_lB375R12 (X Y : ℝ) : evalH [822, 986] X Y = 986 * X + 822 * Y := by
  simp [evalH]; ring

end HPoly

theorem phiFr2125_R9_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ phiFr2125_R9 C D := by
  have := DR_B6_pos hC hD; unfold phiFr2125_R9 P_F2125_R9 Q_F; positivity

theorem phiF2125_R9_eq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF2125_R9 C D = (1 / (C + D) ^ (1 / 8 : ℝ)) * phiFr2125_R9 C D := by
  unfold phiF2125_R9 phiFr2125_R9
  have := DR_B6_pos hC hD; have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hr : 0 < (C + D) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  field_simp

theorem phiF2125_R9_ge_ratio {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (73 / 100 : ℝ) * phiF2125 C D ≤ phiF2125_R9 C D := by
  unfold phiF2125_R9 phiF2125
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hr : 0 < (C + D) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) * DR_B6 C D * Q_F C D := by positivity
  have hpol : 0 ≤ 100 * P_F2125_R9 C D - 73 * P_F2125 C D := by
    have h := HPoly.le_of_piecesF HPoly.ratioF2125R9A HPoly.ratioF2125R9B 36 754 HPoly.bpRatio2125 1 HPoly.ratioF2125R9_cert (by decide) C D hC hD
    have hid := HPoly.ratioF2125R9_ident C D; linarith
  rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hden.le

theorem phiF2125_R9_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF2125_R9 C D :=
  lt_of_lt_of_le (mul_pos (by norm_num) (phiF2125_pos hC hD)) (phiF2125_R9_ge_ratio hC hD)

theorem phiF2125_R9_lowerQ {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2) / 100000) / (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) ≤ phiF2125_R9 C D := by
  unfold phiF2125_R9
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hr : 0 < (C + D) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) * DR_B6 C D * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F2125_R9 C D - 100 * (4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF2125R12A HPoly.loF2125R12B 36 815 HPoly.bpR9 1 HPoly.loF2125R12_cert (by decide) C D hC hD
    have hid := HPoly.loF2125R12_ident C D; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) := by positivity
  have hid : P_F2125_R9 C D * (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) -
      (4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2) / 100000 *
        (10000000 * C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ) * DR_B6 C D * Q_F C D) =
      (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) *
        (P_F2125_R9 C D - 100 * (4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2) * DR_B6 C D * Q_F C D) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem phiF2125_R9_21_le : phiF2125_R9 2 1 ≤ (1784264 / 1000000 : ℝ) := by
  have h3 : (1147202 / 1000000 : ℝ) ≤ (2 + 1 : ℝ) ^ (1 / 8 : ℝ) := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((2 + 1 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1 : phiF2125_R9 2 1 ≤ P_F2125_R9 2 1 / (10000000 * 2 ^ 2 * 1 ^ 2 * (1147202 / 1000000 : ℝ) * DR_B6 2 1 * Q_F 2 1) := by
    unfold phiF2125_R9
    have hQ : 0 < Q_F 2 1 := by unfold Q_F; positivity
    have hR := DR_B6_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    have hP : 0 ≤ P_F2125_R9 2 1 := by unfold P_F2125_R9; positivity
    apply div_le_div_of_nonneg_left hP (by positivity); gcongr
  refine h1.trans ?_
  unfold P_F2125_R9 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem phiF2125_child_R8 {x y a b T U : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hT : 0 < T) (hU : 0 < U) (hb : x + y = b) :
    phiF2125_R9 x y ≤ (1 / a ^ (1 / 8 : ℝ)) *
      ((500000 * (T ^ 2 + 10000 * a * b) * a ^ 4 + 3 * T * b * U ^ 4) / (400 * T * b * U ^ 3 * a) * phiFr2125_R9 x y) := by
  have hb0 : 0 < b := by rw [← hb]; positivity
  rw [phiF2125_R9_eq hx hy, hb]
  have hra : 0 < a ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ha _
  have hrb : 0 < b ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hre : 1 / b ^ (1 / 8 : ℝ) = (1 / a ^ (1 / 8 : ℝ)) * (a / b) ^ (1 / 8 : ℝ) := by
    rw [Real.div_rpow ha.le hb0.le]; field_simp
  have h8 := rpow_one_eighth_amgm_UV (a := a) (b := b) (T := T) (U := U) (V := 100 * a) ha hb0 hT hU (by positivity)
  have h8' : (a / b) ^ (1 / 8 : ℝ) ≤
      (500000 * (T ^ 2 + 10000 * a * b) * a ^ 4 + 3 * T * b * U ^ 4) / (400 * T * b * U ^ 3 * a) :=
    h8.trans_eq (by field_simp; ring)
  rw [hre, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8' (phiFr2125_R9_nonneg hx hy)) (by positivity)

theorem phiF2125_contract_R8 {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF2125_R9 (2 * C) D + phiF2125_R9 (2 * C) (C + D) + phiF2125_R9 (2 * D) (C + D) ≤ rhoF2125_R8 * phiF2125_R9 C D := by
  have hCD : 0 < C + D := by positivity
  have hE := phiF2125_child_R8 (x := 2 * C) (y := D) (a := C + D) (b := 2 * C + D)
    (T := 141 * C + 100 * D) (U := 92 * C + 100 * D) (by positivity) hD hCD (by positivity) (by positivity) rfl
  have hO0 := phiF2125_child_R8 (x := 2 * C) (y := C + D) (a := C + D) (b := 3 * C + D)
    (T := 173 * C + 100 * D) (U := 87 * C + 100 * D) (by positivity) hCD hCD (by positivity) (by positivity) (by ring)
  have hO1 := phiF2125_child_R8 (x := 2 * D) (y := C + D) (a := C + D) (b := C + 3 * D)
    (T := 100 * C + 173 * D) (U := 100 * C + 87 * D) (by positivity) hCD hCD (by positivity) (by positivity) (by ring)
  have hrat_con :
      (500000 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) * (C + D) ^ 4 + 3 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 4) /
        (400 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 3 * (C + D)) * phiFr2125_R9 (2 * C) D +
      (500000 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) * (C + D) ^ 4 + 3 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 4) /
        (400 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 3 * (C + D)) * phiFr2125_R9 (2 * C) (C + D) +
      (500000 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) * (C + D) ^ 4 + 3 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 4) /
        (400 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 3 * (C + D)) * phiFr2125_R9 (2 * D) (C + D) ≤
      rhoF2125_R8 * phiFr2125_R9 C D := by
    have h := HPoly.le_of_piecesF HPoly.cF2125R8A HPoly.cF2125R8B 156 3640 HPoly.bpR9 1 HPoly.cF2125R8_cert (by decide) C D hC hD
    have h2 : 0 ≤ HPoly.fEvR HPoly.cF2125R8A C D - HPoly.fEvR HPoly.cF2125R8B C D := by linarith
    rw [HPoly.cF2125R8_ident] at h2
    unfold phiFr2125_R9 rhoF2125_R8
    have hQ0 : 0 < Q_F C D := by unfold Q_F; positivity
    have hQE : 0 < Q_F (2 * C) D := by unfold Q_F; positivity
    have hQO0 : 0 < Q_F (2 * C) (C + D) := by unfold Q_F; positivity
    have hQO1 : 0 < Q_F (2 * D) (C + D) := by unfold Q_F; positivity
    have hR0 := DR_B6_pos hC hD
    have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) hD
    have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * C) (by positivity : (0 : ℝ) < C + D)
    have hRO1 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * D) (by positivity : (0 : ℝ) < C + D)
    generalize DR_B6 C D = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * C) D = dE at hRE h2 ⊢
    generalize DR_B6 (2 * C) (C + D) = dO0 at hRO0 h2 ⊢; generalize DR_B6 (2 * D) (C + D) = dO1 at hRO1 h2 ⊢
    generalize Q_F C D = q0 at hQ0 h2 ⊢; generalize Q_F (2 * C) D = qe at hQE h2 ⊢
    generalize Q_F (2 * C) (C + D) = qo0 at hQO0 h2 ⊢; generalize Q_F (2 * D) (C + D) = qo1 at hQO1 h2 ⊢
    set M := (400000 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 3 * d0 * q0 *
        ((2 * C + D) * (141 * C + 100 * D) * (92 * C + 100 * D) ^ 3 * dE * qe) *
        ((3 * C + D) * (173 * C + 100 * D) * (87 * C + 100 * D) ^ 3 * dO0 * qo0) *
        ((C + 3 * D) * (100 * C + 173 * D) * (100 * C + 87 * D) ^ 3 * dO1 * qo1) with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((94403 / 100000 : ℝ) * (P_F2125_R9 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((500000 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) * (C + D) ^ 4 + 3 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 4) /
          (400 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 3 * (C + D)) * (P_F2125_R9 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (500000 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) * (C + D) ^ 4 + 3 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 4) /
          (400 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 3 * (C + D)) * (P_F2125_R9 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (500000 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) * (C + D) ^ 4 + 3 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 4) /
          (400 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 3 * (C + D)) * (P_F2125_R9 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((94403 / 100000 : ℝ) * (P_F2125_R9 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((500000 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) * (C + D) ^ 4 + 3 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 4) /
          (400 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 3 * (C + D)) * (P_F2125_R9 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (500000 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) * (C + D) ^ 4 + 3 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 4) /
          (400 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 3 * (C + D)) * (P_F2125_R9 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (500000 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) * (C + D) ^ 4 + 3 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 4) /
          (400 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 3 * (C + D)) * (P_F2125_R9 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) =
        (377612 : ℝ) * P_F2125_R9 C D * (C + D) ^ 3 *
          ((2 * C + D) * (141 * C + 100 * D) * (92 * C + 100 * D) ^ 3 * dE * qe) *
          ((3 * C + D) * (173 * C + 100 * D) * (87 * C + 100 * D) ^ 3 * dO0 * qo0) *
          ((C + 3 * D) * (100 * C + 173 * D) * (100 * C + 87 * D) ^ 3 * dO1 * qo1)
        - (250 * P_F2125_R9 (2 * C) D *
            (500000 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) * (C + D) ^ 4 + 3 * (141 * C + 100 * D) * (2 * C + D) * (92 * C + 100 * D) ^ 4) *
            (C + D) ^ 2 * d0 * q0 *
            ((3 * C + D) * (173 * C + 100 * D) * (87 * C + 100 * D) ^ 3 * dO0 * qo0) *
            ((C + 3 * D) * (100 * C + 173 * D) * (100 * C + 87 * D) ^ 3 * dO1 * qo1)
          + 250 * P_F2125_R9 (2 * C) (C + D) *
            (500000 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) * (C + D) ^ 4 + 3 * (173 * C + 100 * D) * (3 * C + D) * (87 * C + 100 * D) ^ 4) *
            D ^ 2 * d0 * q0 *
            ((2 * C + D) * (141 * C + 100 * D) * (92 * C + 100 * D) ^ 3 * dE * qe) *
            ((C + 3 * D) * (100 * C + 173 * D) * (100 * C + 87 * D) ^ 3 * dO1 * qo1)
          + 250 * P_F2125_R9 (2 * D) (C + D) *
            (500000 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) * (C + D) ^ 4 + 3 * (100 * C + 173 * D) * (C + 3 * D) * (100 * C + 87 * D) ^ 4) *
            C ^ 2 * d0 * q0 *
            ((2 * C + D) * (141 * C + 100 * D) * (92 * C + 100 * D) ^ 3 * dE * qe) *
            ((3 * C + D) * (173 * C + 100 * D) * (87 * C + 100 * D) ^ 3 * dO0 * qo0)) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [phiF2125_R9_eq hC hD]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / (C + D) ^ (1 / 8 : ℝ))
  linarith

def d_S2facR8 : DyadicHi := DyadicHi.ofRat 50000 176
def d_phiF2125_R8_21 : DyadicHi := DyadicHi.ofRat 1784264 1000000
def d_rhoF2125_R8_R8 : DyadicHi := DyadicHi.ofRat 94403 100000
def d_s2BaseR8_216 : DyadicHi := (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow 216))).shift 288
def d_s2BaseR8_217 : DyadicHi := (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow 217))).shift 288

theorem psiG04_lowerL {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) ≤ psiG04_R9 C D := by
  have hq := psiG04_R9_lowerQ hC hD
  refine le_trans ?_ hq
  have hCD : 0 < C + D := by positivity
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr hCD
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : (262 * C + 164 * D) * (C + D) ≤ 262 * C ^ 2 + 514 * C * D + 164 * D ^ 2 := by nlinarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C + D) := by positivity
  have heq1 : (262 * C + 164 * D) / 100 * (C ^ 2 * D ^ 2 * Real.sqrt (C + D) * (C + D)) =
      ((262 * C + 164 * D) * (C + D) / 100) * (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by ring
  have heq2 : (262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) / 100 * (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) =
      ((262 * C ^ 2 + 514 * C * D + 164 * D ^ 2) / 100) * (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by ring
  rw [heq1, heq2]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

noncomputable def psiG4 (C D : ℝ) : ℝ := (123 / 200 : ℝ) * psiG04_R9 C D

theorem psiG4_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ psiG4 C D := by
  have h1 := psiG04_lowerL hC hD
  have h2 : 0 ≤ ((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by positivity
  unfold psiG4; linarith

theorem psiG4_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    psiG4 (2 * C) D + psiG4 (2 * C) (C + D) + psiG4 (2 * D) (C + D) ≤ muG4_R9 * psiG4 C D := by
  unfold psiG4; have := psiG04_R9_contract hC hD; nlinarith

theorem psiG4_21_le : psiG4 2 1 ≤ (689137 / 1000000 : ℝ) := by
  unfold psiG4
  have h := psiG04_R9_21_le
  linarith

def d_psiG4_21 : DyadicHi := DyadicHi.ofRat 689137 1000000

theorem psiG4_exit (X C D a b : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X)
    (hform : (a = 2 * C ∧ b = D) ∨ (a = 2 * C ∧ b = C + D) ∨ (a = 2 * D ∧ b = C + D))
    (hout : X < a ∨ X < b) (hmin : min a b ≤ X) :
    X / (a * b * min a b) ≤ X * Real.sqrt X * psiG4 a b := by
  have hX0 : 0 < X := by linarith
  have ha : 0 < a := by rcases hform with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hb : 0 < b := by rcases hform with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> linarith
  have hkey : (max a b) ^ 2 * (a + b) ≤ 15129 / 40000 * X * ((262 * a + 164 * b) / 100) ^ 2 := by
    rcases hform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h2C : X < 2 * C := by
        rcases hout with h | h
        · exact h
        · linarith
      rw [max_eq_left (by linarith)]
      exact kap_exE hC hD hCX hDX h2C
    · rcases le_total D C with hDC | hCD
      · rw [max_eq_left (by linarith)]
        have hm : C + D ≤ X := by rwa [min_eq_right (by linarith)] at hmin
        exact kap_exO0a hC hD hDC hm
      · rw [max_eq_right (by linarith)]
        have hm : 2 * C ≤ X := by rwa [min_eq_left (by linarith)] at hmin
        exact kap_exO0b hC hD hCD hDX hm
    · rcases le_total C D with hCD | hDC
      · rw [max_eq_left (by linarith)]
        have hm : C + D ≤ X := by rwa [min_eq_right (by linarith)] at hmin
        exact kap_exO1a hC hD hCD hm
      · rw [max_eq_right (by linarith)]
        have hm : 2 * D ≤ X := by rwa [min_eq_left (by linarith)] at hmin
        exact kap_exO1b hC hD hDC hCX hm
  have hmaxpos : 0 < max a b := lt_max_of_lt_left ha
  have hminpos : 0 < min a b := lt_min ha hb
  have hLpos : 0 ≤ (262 * a + 164 * b) / 100 := by positivity
  have hs : 0 < Real.sqrt (a + b) := Real.sqrt_pos.mpr (by positivity)
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hmono : max a b * Real.sqrt (a + b) ≤ (123 / 200) * Real.sqrt X * ((262 * a + 164 * b) / 100) := by
    rw [← kap_sqrt_eq X _ hX0.le hLpos,
      show max a b * Real.sqrt (a + b) = Real.sqrt ((max a b) ^ 2 * (a + b)) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hmaxpos.le]]
    exact Real.sqrt_le_sqrt hkey
  have hab : a * b = min a b * max a b := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring
  have hstep : X / (a * b * min a b) ≤
      X * Real.sqrt X * ((123 / 200) * (((262 * a + 164 * b) / 100) / (a ^ 2 * b ^ 2 * Real.sqrt (a + b)))) := by
    rw [div_le_iff₀ (by positivity)]
    have e : X * Real.sqrt X * ((123 / 200) * (((262 * a + 164 * b) / 100) / (a ^ 2 * b ^ 2 * Real.sqrt (a + b)))) *
        (a * b * min a b) = X * ((123 / 200) * Real.sqrt X * ((262 * a + 164 * b) / 100)) / (max a b * Real.sqrt (a + b)) := by
      rw [show a ^ 2 * b ^ 2 = (a * b) * (a * b) by ring, hab]
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hmono hX0.le
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold psiG4
  exact mul_le_mul_of_nonneg_left (psiG04_lowerL ha hb) (by norm_num)


theorem psiG4_base (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    1 / (C * D) ≤ X * Real.sqrt X * psiG4 C D := by
  have hX0 : 0 < X := by linarith
  have hkey := kap_exBase hC hD hCX hDX
  have hLpos : 0 ≤ (262 * C + 164 * D) / 100 := by positivity
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hmono : C * D * Real.sqrt (C + D) ≤ X * ((123 / 200) * Real.sqrt X * ((262 * C + 164 * D) / 100)) := by
    have h1 : C * D * Real.sqrt (C + D) = Real.sqrt (C ^ 2 * D ^ 2 * (C + D)) := by
      rw [Real.sqrt_mul (by positivity), show C ^ 2 * D ^ 2 = (C * D) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2 : X * ((123 / 200) * Real.sqrt X * ((262 * C + 164 * D) / 100)) =
        Real.sqrt (15129 / 40000 * X ^ 3 * ((262 * C + 164 * D) / 100) ^ 2) := by
      rw [show 15129 / 40000 * X ^ 3 * ((262 * C + 164 * D) / 100) ^ 2 =
          X ^ 2 * (15129 / 40000 * X * ((262 * C + 164 * D) / 100) ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hX0.le, kap_sqrt_eq X _ hX0.le hLpos]
    rw [h1, h2]; exact Real.sqrt_le_sqrt hkey
  have hstep : 1 / (C * D) ≤
      X * Real.sqrt X * ((123 / 200) * (((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)))) := by
    rw [div_le_iff₀ (by positivity)]
    have e : X * Real.sqrt X * ((123 / 200) * (((262 * C + 164 * D) / 100) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)))) *
        (C * D) = X * ((123 / 200) * Real.sqrt X * ((262 * C + 164 * D) / 100)) / (C * D * Real.sqrt (C + D)) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    exact hmono
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold psiG4
  exact mul_le_mul_of_nonneg_left (psiG04_lowerL hC hD) (by norm_num)


theorem sum_fMinInv_suffix_box_G4 (X : ℝ) (n g m C D : Nat) (hgn : g ≤ n) (hC : 0 < C) (hD : 0 < D)
    (hCX : (C : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X) (hm : X ^ 2 < (2 : ℝ) ^ m * ((C : ℝ) * (D : ℝ))) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then fMinInv X (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      (1 / 2 : ℝ) ^ g * (X * Real.sqrt X * phM muG4_R9 m (n - g) * psiG4 C D) := by
  refine (wMin_suffix X n g C D hgn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact wMin_boxK psiG4 muG4_R9 (by unfold muG4_R9; norm_num) (fun C D hC hD => psiG4_contract hC hD)
    (fun C D hC hD => psiG4_nonneg hC hD) psiG4_base psiG4_exit X (n - g) m C D hC hD hCX hDX hm



end
end ShorECDLP.Entrant.SkywalkTail485
