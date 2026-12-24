import ShorECDLP.Submission.Entrant.SkyMathR7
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

/-! ### 18. Round 8: General Degree-1 Padé AM-GM Super-Eigenfunctions (`F375_R8`, `F2125_R8`, `B375_R8`, `psiG4`) -/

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

private theorem rpow_two_neg_eighth_le : (2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (91701 / 100000 : ℝ) := by
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  have h8 : (1 : ℝ) ^ 8 ≤ ((91701 / 100000 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ)) ^ 8 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have hpow := Real.rpow_le_rpow (by norm_num) h8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [← Real.rpow_natCast (1 : ℝ) 8, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((91701 / 100000 : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by positivity)] at hpow
  simpa using hpow

private theorem le_rpow_of_pow_le {x y : ℝ} {n : Nat} (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ n ≤ y ^ n) : x ≤ y := by
  have h1 := Real.rpow_le_rpow (pow_nonneg hx n) h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, ← Real.rpow_natCast y n, ← Real.rpow_mul hy] at h1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_one_div_cancel hn0, Real.rpow_one, Real.rpow_one] at h1
  exact h1

private theorem weighted_amgm_rpow {X Y p q r : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hr : 0 < r) :
    (p ^ p * q ^ q) ^ (-r) * X ^ (r * p) * Y ^ (r * q) ≤ (X + Y) ^ r := by
  have h1 := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le (by positivity : (0 : ℝ) ≤ X / p)
    (by positivity : (0 : ℝ) ≤ Y / q) hpq
  have hsum : p * (X / p) + q * (Y / q) = X + Y := by field_simp
  rw [hsum] at h1
  have h2 := Real.rpow_le_rpow (by positivity) h1 hr.le
  refine le_trans (le_of_eq ?_) h2
  rw [Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hp.le, ← Real.rpow_mul hq.le]
  conv_rhs =>
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow hX.le hp.le, Real.div_rpow hY.le hq.le,
        Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hX.le, ← Real.rpow_mul hp.le,
        ← Real.rpow_mul hY.le, ← Real.rpow_mul hq.le]
  have hp_r : p * r = r * p := mul_comm _ _
  have hq_r : q * r = r * q := mul_comm _ _
  rw [hp_r, hq_r]
  have hne1 : p ^ (r * p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hne2 : q ^ (r * q) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  field_simp

private theorem rpow_three_quarter_le_lin {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ (3 / 4 : ℝ) ≤ 1 + (3 / 4 : ℝ) * t := by
  apply le_rpow_of_pow_le (n := 4) (by decide) (Real.rpow_nonneg (by linarith) _) (by linarith)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have h3 : ((3 / 4 : ℝ) * (4 : Nat)) = 3 := by norm_num
  rw [h3, show (3 : ℝ) = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
  have hdiff : (1 + (3 / 4 : ℝ) * t) ^ 4 - (1 + t) ^ 3 =
      (3 / 8 : ℝ) * t ^ 2 + (11 / 16 : ℝ) * t ^ 3 + (81 / 256 : ℝ) * t ^ 4 := by ring
  have hnn : 0 ≤ (3 / 8 : ℝ) * t ^ 2 + (11 / 16 : ℝ) * t ^ 3 + (81 / 256 : ℝ) * t ^ 4 := by positivity
  linarith

private theorem rpow_one_eighth_le_lin {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ (1 / 8 : ℝ) ≤ 1 + (1 / 8 : ℝ) * t := by
  apply le_rpow_of_pow_le (n := 8) (by decide) (Real.rpow_nonneg (by linarith) _) (by linarith)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have h1 : ((1 / 8 : ℝ) * (8 : Nat)) = 1 := by norm_num
  rw [h1, Real.rpow_one]
  have hdiff : (1 + (1 / 8 : ℝ) * t) ^ 8 - (1 + t) =
      (7 / 16 : ℝ) * t ^ 2 + (7 / 64 : ℝ) * t ^ 3 + (35 / 2048 : ℝ) * t ^ 4 +
      (7 / 4096 : ℝ) * t ^ 5 + (7 / 65536 : ℝ) * t ^ 6 + (1 / 262144 : ℝ) * t ^ 7 +
      (1 / 16777216 : ℝ) * t ^ 8 := by ring
  have hnn : 0 ≤ (7 / 16 : ℝ) * t ^ 2 + (7 / 64 : ℝ) * t ^ 3 + (35 / 2048 : ℝ) * t ^ 4 +
      (7 / 4096 : ℝ) * t ^ 5 + (7 / 65536 : ℝ) * t ^ 6 + (1 / 262144 : ℝ) * t ^ 7 +
      (1 / 16777216 : ℝ) * t ^ 8 := by positivity
  linarith

private theorem rpow_convex_seg {r a b t : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) ^ r ≤ (1 - t) * a ^ r + t * b ^ r := by
  have hcv := convexOn_rpow hr
  have h := hcv.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (sub_nonneg.mpr ht1) ht0 (by ring)
  simpa only [smul_eq_mul] using h

private theorem rpow_one_eighth_amgm_UV {a b T U V : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hU : 0 < U) (hV : 0 < V) :
    (a / b) ^ (1 / 8 : ℝ) ≤ ((T ^ 2 + 10000 * (a * b)) * V ^ 4 + 600 * T * b * U ^ 4) / (800 * T * b * U ^ 3 * V) := by
  have h1 := rpow_one_eighth_amgm (a := a) (b := b) (T := T) (t := U / V) ha hb hT (by positivity)
  exact h1.trans_eq (by field_simp; ring)

/-! #### Part A: `phiF375_R8` (`rhoF375_R8 = 4612 / 10000`, `phi21 ≤ 787320 / 1000000`) -/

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

private theorem amgm_15_4_a {z : ℝ} (hz : 0 < z) :
    (1088002 / 100000 : ℝ) * z ^ (5 / 4 : ℝ) ≤ (z + 1) ^ (15 / 4 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 1 / 3) (q := 2 / 3) (r := 15 / 4)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (15 / 4 : ℝ) * (1 / 3 : ℝ) = 5 / 4 := by norm_num
  have h2 : (1 : ℝ) ^ ((15 / 4 : ℝ) * (2 / 3 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (1088002 / 100000 : ℝ) ≤ ((1 / 3 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ (-(15 / 4 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 4) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((1 / 3 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ (-(15 / 4 : ℝ))) 4,
        ← Real.rpow_mul (by positivity),
        show -(15 / 4 : ℝ) * (4 : Nat) = -15 by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_15_4_b {z : ℝ} (hz : 0 < z) :
    (1088002 / 100000 : ℝ) * z ^ (5 / 2 : ℝ) ≤ (z + 1) ^ (15 / 4 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 2 / 3) (q := 1 / 3) (r := 15 / 4)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (15 / 4 : ℝ) * (2 / 3 : ℝ) = 5 / 2 := by norm_num
  have h2 : (1 : ℝ) ^ ((15 / 4 : ℝ) * (1 / 3 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (1088002 / 100000 : ℝ) ≤ ((2 / 3 : ℝ) ^ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ (-(15 / 4 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 4) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((2 / 3 : ℝ) ^ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ (-(15 / 4 : ℝ))) 4,
        ← Real.rpow_mul (by positivity),
        show -(15 / 4 : ℝ) * (4 : Nat) = -15 by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_15_4_c {z : ℝ} (hz : 0 < z) :
    (1247583 / 100000 : ℝ) * z ^ (3 / 2 : ℝ) ≤ (z + 1) ^ (15 / 4 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 2 / 5) (q := 3 / 5) (r := 15 / 4)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (15 / 4 : ℝ) * (2 / 5 : ℝ) = 3 / 2 := by norm_num
  have h2 : (1 : ℝ) ^ ((15 / 4 : ℝ) * (3 / 5 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (1247583 / 100000 : ℝ) ≤ ((2 / 5 : ℝ) ^ (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ (3 / 5 : ℝ)) ^ (-(15 / 4 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 4) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((2 / 5 : ℝ) ^ (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ (3 / 5 : ℝ)) ^ (-(15 / 4 : ℝ))) 4,
        ← Real.rpow_mul (by positivity),
        show -(15 / 4 : ℝ) * (4 : Nat) = -15 by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

/-! #### Part A2: Round 9 Upgrades `psiG04_R9` (`muG4_R9 = 50919/100000`) & `psiB54_R9` (`rhoB54_R9 = 28237/100000`) -/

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

def P_B54_R9 (u v : ℝ) : ℝ :=
  879837456914041452185494925737749722835516915712 * v ^ 35 + 109418793522742106713859290027277127210393991785742336 * u * v ^ 34 + 5989606082113037058344757854245399215635787553818003111936 * u ^ 2 * v ^ 33 + 130430743578573864698394178840733553228987805536114531813556224 * u ^ 3 * v ^ 32 +
  1269640755431230850914167763313888860874308433295757693012504739840 * u ^ 4 * v ^ 31 + 6232103327648719961920194171318180512929092975773222106957732961583104 * u ^ 5 * v ^ 30 + 14502665686387842004960955242469779980561508428650178046700569722714324992 * u ^ 6 * v ^ 29 + 17277654970081920739533085968626244665978183659202156583180389076940072419328 * u ^ 7 * v ^ 28 +
  10124388035555890241995377894467329781855565093072136095592216992953531887517696 * u ^ 8 * v ^ 27 + 3057374283257711500748593624923318110432958279346256630063086299728373819205746688 * u ^ 9 * v ^ 26 + 469916910979947627304399870319791962295432049256364769498928726202782172589150175232 * u ^ 10 * v ^ 25 + 38518220518359293962496232799389542905799257243920148598669480653231523017312159399936 * u ^ 11 * v ^ 24 +
  1703449638099456633234970934944190544689085598845628482802148623718138224925169286119424 * u ^ 12 * v ^ 23 + 42624118518919851906244250184351518071829713887618290481464282237751957355041493872541696 * u ^ 13 * v ^ 22 + 601206005712568083086464445386463589935422822687820992380377862768347479808246447479980032 * u ^ 14 * v ^ 21 + 4810696981680197970119164735610690047033478338298005909824877680611823864361068209368989696 * u ^ 15 * v ^ 20 +
  21009211843953421466973129551222052418595604998002312732750187308239155820273786593768112128 * u ^ 16 * v ^ 19 + 49199803067972162573216831341778928777671571310644920457680749612073169046417262726438977536 * u ^ 17 * v ^ 18 + 57328097726342002166506285800052861805054608590955538997177662428869167320304976933125357568 * u ^ 18 * v ^ 17 + 31441054095392935093565758941961230592893902539955513895107276755634448982694098920248705024 * u ^ 19 * v ^ 16 +
  8862098138534340326011508474332315697987246823320857007516848766406936528581024658686476288 * u ^ 20 * v ^ 15 + 1339501659439770340748613864766456407189353069515314274255580614515481187197133703666991104 * u ^ 21 * v ^ 14 + 112793194425306636644675754989899855728549990515839362102652431473634094062196826405076992 * u ^ 22 * v ^ 13 + 5249015763432165849011583860336271029319184177281018792695137674620189493923062080339968 * u ^ 23 * v ^ 12 +
  132463600969399100522520173218242278884409658535570650443186800158552544028213972566016 * u ^ 24 * v ^ 11 + 1761152320963203361193287398492697188293999193761663400990682049291631001300795129856 * u ^ 25 * v ^ 10 + 12101375660893765118427864776433439802901207248043018188625101749205378083946758144 * u ^ 26 * v ^ 9 + 42452940006316586166027501714966481059592523696218482076176226940317505572306944 * u ^ 27 * v ^ 8 +
  75382552275456311762584300886933145055531569202147062735758482162982143918080 * u ^ 28 * v ^ 7 + 67632546672407412149604223518755281919765000201399430293764413483521146880 * u ^ 29 * v ^ 6 + 30378614190834183591050920471635062508019176715480153159478065410080768 * u ^ 30 * v ^ 5 + 6818978347110602146969312040611985631403393573226162951779902291968 * u ^ 31 * v ^ 4 +
  747577926584966013064463322629995498801615670757920634929414144 * u ^ 32 * v ^ 3 + 38830952030831630098871942465620073028182058315500906086400 * u ^ 33 * v ^ 2 + 886839036018754100436758465644269590182660481015087104 * u ^ 34 * v + 6801438490974185021519063171526022332645143216128 * u ^ 35

def psiB54_R9 (u v : ℝ) : ℝ :=
  P_B54_R9 u v / (10000000 * u ^ 2 * v ^ 2 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v)

def rhoB54_R9 : ℝ := 28235 / 100000

namespace HPoly

def pG4R9n : List Nat := [1448199843904755160736006520527228127408818225152, 183902463511065069406905104626206386068034799968190464, 8242613996658586351469391033758141680493772400245986033664, 175405646793788058833524478557612194743546391035840906930421760, 1227867324398301966001431848088022699725001951111214520941957611520, 5755896604360666848763821237680654746066164567907330845219472258629632, 11955753485139283170522186755145119741759374151323537450333264952025939968, 12726889650952337605734079978127837270007873721433198770931210981332536524800, 6714693206957621812184386728560963177182320666904475168433056381924004132290560, 1793599761995802932093902247325122634888679155808352439643292536940490370714697728, 243584581261054511517684568126251178710910744344878809429717632006123405472163692544, 17174280141883057900656647368705075675719446889302924502260638996130239372522468409344, 644142872706235617406991186055272453654338674740156312035839595851601751499261142368256, 13339160861417819641473859574136161550893710137713111465949254707176069217333727897583616, 157290978667062228089961317968586329346138297273913306554594409480046125954201340277161984, 1079313403055866981914634486314413751102992620191196051217625615335387505275033642338353152, 4320444783080584515462775837471696887181175718600929965492873526105198011862522640906321920, 10195569814218375567392541293607678553243240372313278850976102989277715829342454532263641088, 14235258101187905066467901721798135160890504906594971747449525990502277702874289448129921024, 11927240235155847926719591758023949661177860080911078978844188276526920162286913359154511872, 5672264247427715082161141582323903877347297387277419825984795360543757694393873898942758912, 1523131898527385805195134724777411175357726749842313909826900670348916149491717972126859264, 232385054347633421461949539640310894609545865850441690196801967623036683700733361973624832, 20244510588734426076811986623754046379524433016408149529491466091697439069395227678605312, 995098281342434509794047308166429911078920694642786479928855031799625704617229860995072, 26794618496935255599822506809527658047222195818500242260229249882623187310432223232000, 382895489856444957035469981910521319502568554407768711556963677162745584152276369408, 2831232729188663896848139841495207907665372228411213414626894418684750420303151104, 10667304311318190555476314133257293893376074866012074465345156225061446586728448, 20276622191463692103503692389151132029203530580478104826832327203459466002432, 19346514262720542514468239555299140089801570692025767617824441199822372864, 9200142265252151382704472725222490256101437080505628407292846531411968, 2173061380274331069696951371572225354651241133092832682241073086464, 247906300833319981074198951959541996291374093875453857204535296, 13879545307930271807944331510729450757281966497602111275008, 296051159258048990216280793940790201519618856172126208, 2326587620665505036668205591387583114080562446336]
def pB54R9n : List Nat := [879837456914041452185494925737749722835516915712, 109418793522742106713859290027277127210393991785742336, 5989606082113037058344757854245399215635787553818003111936, 130430743578573864698394178840733553228987805536114531813556224, 1269640755431230850914167763313888860874308433295757693012504739840, 6232103327648719961920194171318180512929092975773222106957732961583104, 14502665686387842004960955242469779980561508428650178046700569722714324992, 17277654970081920739533085968626244665978183659202156583180389076940072419328, 10124388035555890241995377894467329781855565093072136095592216992953531887517696, 3057374283257711500748593624923318110432958279346256630063086299728373819205746688, 469916910979947627304399870319791962295432049256364769498928726202782172589150175232, 38518220518359293962496232799389542905799257243920148598669480653231523017312159399936, 1703449638099456633234970934944190544689085598845628482802148623718138224925169286119424, 42624118518919851906244250184351518071829713887618290481464282237751957355041493872541696, 601206005712568083086464445386463589935422822687820992380377862768347479808246447479980032, 4810696981680197970119164735610690047033478338298005909824877680611823864361068209368989696, 21009211843953421466973129551222052418595604998002312732750187308239155820273786593768112128, 49199803067972162573216831341778928777671571310644920457680749612073169046417262726438977536, 57328097726342002166506285800052861805054608590955538997177662428869167320304976933125357568, 31441054095392935093565758941961230592893902539955513895107276755634448982694098920248705024, 8862098138534340326011508474332315697987246823320857007516848766406936528581024658686476288, 1339501659439770340748613864766456407189353069515314274255580614515481187197133703666991104, 112793194425306636644675754989899855728549990515839362102652431473634094062196826405076992, 5249015763432165849011583860336271029319184177281018792695137674620189493923062080339968, 132463600969399100522520173218242278884409658535570650443186800158552544028213972566016, 1761152320963203361193287398492697188293999193761663400990682049291631001300795129856, 12101375660893765118427864776433439802901207248043018188625101749205378083946758144, 42452940006316586166027501714966481059592523696218482076176226940317505572306944, 75382552275456311762584300886933145055531569202147062735758482162982143918080, 67632546672407412149604223518755281919765000201399430293764413483521146880, 30378614190834183591050920471635062508019176715480153159478065410080768, 6818978347110602146969312040611985631403393573226162951779902291968, 747577926584966013064463322629995498801615670757920634929414144, 38830952030831630098871942465620073028182058315500906086400, 886839036018754100436758465644269590182660481015087104, 6801438490974185021519063171526022332645143216128]

set_option maxRecDepth 100000 in
theorem evalH_pG4R9n (X Y : ℝ) : evalH (pG4R9n.map Int.ofNat) X Y = P_G4_R9 X Y := by
  simp only [pG4R9n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_G4_R9; push_cast; ring

set_option maxRecDepth 100000 in
theorem evalH_pB54R9n (X Y : ℝ) : evalH (pB54R9n.map Int.ofNat) X Y = P_B54_R9 X Y := by
  simp only [pB54R9n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B54_R9; push_cast; ring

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

def cB54R9A : FPoly := [(112940, [⟨pB54R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩] ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]
def cB54R9B : FPoly := [
  (100000, [⟨pB54R9n, 2, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (100000, [⟨pB54R9n, 2, 1, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (100000, [⟨pB54R9n, 0, 1, 2, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB54R9_ident (u v : ℝ) : fEvR cB54R9A u v - fEvR cB54R9B u v =
    (112940 : ℝ) * P_B54_R9 u v * (2 * u + v) ^ 2 *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (100000 * P_B54_R9 (2 * u) v * (u + v) ^ 2 *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 100000 * P_B54_R9 (2 * u + v) v * u ^ 2 *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 100000 * P_B54_R9 v (2 * u + v) * u ^ 2 *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB54R9A, cB54R9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB54R9n, evalH_b21, evalH_b11, evalH_uu, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB54R9_cert : checkPiecesF cB54R9A cB54R9B 139 3330 ((0, 1) :: bpR9) = true := by decide +kernel

def loB54R9A : FPoly := [(1, [⟨pB54R9n, 1, 0, 0, 1, 1⟩])]
def loB54R9B : FPoly := [(1000000, [⟨[10, 38], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB54R9_ident (u v : ℝ) : fEvR loB54R9A u v - fEvR loB54R9B u v =
    P_B54_R9 u v - 1000000 * (38 * u + 10 * v) * DR_B6 u v * Q_B u v := by
  simp only [loB54R9A, loB54R9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB54R9n, evalH_b1038, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB54R9_cert : checkPiecesF loB54R9A loB54R9B 35 790 ((0, 1) :: bpR9) = true := by decide +kernel

theorem evalH_qB54R12 (X Y : ℝ) : evalH [100, 3000, 389] X Y = 389 * X ^ 2 + 3000 * X * Y + 100 * Y ^ 2 := by
  simp [evalH]; ring

def loB54R9QA : FPoly := [(1, [⟨pB54R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩])]
def loB54R9QB : FPoly := [(100000, [⟨[100, 3000, 389], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB54R9Q_ident (u v : ℝ) : fEvR loB54R9QA u v - fEvR loB54R9QB u v =
    P_B54_R9 u v * (u + v) - 100000 * (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) * DR_B6 u v * Q_B u v := by
  simp only [loB54R9QA, loB54R9QB, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB54R9n, evalH_g11, evalH_qB54R12, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB54R9Q_cert : checkPiecesF loB54R9QA loB54R9QB 36 815 ((0, 1) :: bpR9) = true := by decide +kernel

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

theorem psiB54_R9_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB54_R9 u v := by
  have hR := DR_B6_pos hu hv; unfold psiB54_R9 P_B54_R9 Q_B; positivity

theorem psiB54_R9_lower2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (38 * u + 10 * v) / (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2)) ≤ psiB54_R9 u v := by
  unfold psiB54_R9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hden : 0 < 10000000 * u ^ 2 * v ^ 2 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B54_R9 u v - 1000000 * (38 * u + 10 * v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB54R9A HPoly.loB54R9B 35 790 HPoly.bpR9 1 HPoly.loB54R9_cert (by decide) u v hu hv
    have hid := HPoly.loB54R9_ident u v; linarith
  have hm : 0 ≤ 10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2) := by positivity
  have hid : P_B54_R9 u v * (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2)) - (38 * u + 10 * v) * (10000000 * u ^ 2 * v ^ 2 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v) =
      (10 * (u ^ 2 * v ^ 2 * (u + v) ^ 2)) * (P_B54_R9 u v - 1000000 * (38 * u + 10 * v) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem psiB54_R9_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB54_R9 (2 * u) v + psiB54_R9 (2 * u + v) v + psiB54_R9 v (2 * u + v) ≤ rhoB54_R9 * psiB54_R9 u v := by
  have h := HPoly.le_of_piecesF HPoly.cB54R9A HPoly.cB54R9B 139 3330 HPoly.bpR9 1 HPoly.cB54R9_cert (by decide) u v hu hv
  have h2 : 0 ≤ HPoly.fEvR HPoly.cB54R9A u v - HPoly.fEvR HPoly.cB54R9B u v := by linarith
  rw [HPoly.cB54R9_ident] at h2
  unfold psiB54_R9 rhoB54_R9
  have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
  have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
  have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
  have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
  have hR0 := DR_B6_pos hu hv
  have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u) hv
  have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u + v) hv
  have hRO1 := DR_B6_pos hv (by positivity : (0 : ℝ) < 2 * u + v)
  have h2uv1 : (2 * u + v + v) ^ 2 = 4 * (u + v) ^ 2 := by ring
  have h2uv2 : (v + (2 * u + v)) ^ 2 = 4 * (u + v) ^ 2 := by ring
  rw [h2uv1, h2uv2]
  generalize DR_B6 u v = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * u) v = dE at hRE h2 ⊢
  generalize DR_B6 (2 * u + v) v = dO0 at hRO0 h2 ⊢; generalize DR_B6 v (2 * u + v) = dO1 at hRO1 h2 ⊢
  generalize Q_B u v = q0 at hQ0 h2 ⊢; generalize Q_B (2 * u) v = qe at hQE h2 ⊢
  generalize Q_B (2 * u + v) v = qo0 at hQO0 h2 ⊢; generalize Q_B v (2 * u + v) = qo1 at hQO1 h2 ⊢
  set M := (100000 * 10000000 * 4 : ℝ) * u ^ 2 * v ^ 2 * (u + v) ^ 2 * (2 * u + v) ^ 2 * d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((28235 / 100000 : ℝ) * (P_B54_R9 u v / (10000000 * u ^ 2 * v ^ 2 * ((u + v) ^ 2 * d0) * q0)) -
      (P_B54_R9 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * ((2 * u + v) ^ 2 * dE) * qe) +
       P_B54_R9 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * (4 * (u + v) ^ 2 * dO0) * qo0) +
       P_B54_R9 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * (4 * (u + v) ^ 2 * dO1) * qo1))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((28235 / 100000 : ℝ) * (P_B54_R9 u v / (10000000 * u ^ 2 * v ^ 2 * ((u + v) ^ 2 * d0) * q0)) -
      (P_B54_R9 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * ((2 * u + v) ^ 2 * dE) * qe) +
       P_B54_R9 (2 * u + v) v / (10000000 * (2 * u + v) ^ 2 * v ^ 2 * (4 * (u + v) ^ 2 * dO0) * qo0) +
       P_B54_R9 v (2 * u + v) / (10000000 * v ^ 2 * (2 * u + v) ^ 2 * (4 * (u + v) ^ 2 * dO1) * qo1))) =
      (112940 : ℝ) * P_B54_R9 u v * (2 * u + v) ^ 2 * dE * dO0 * dO1 * qe * qo0 * qo1
      - (100000 * P_B54_R9 (2 * u) v * (u + v) ^ 2 * d0 * dO0 * dO1 * q0 * qo0 * qo1
        + 100000 * P_B54_R9 (2 * u + v) v * u ^ 2 * d0 * dE * dO1 * q0 * qe * qo1
        + 100000 * P_B54_R9 v (2 * u + v) * u ^ 2 * d0 * dE * dO0 * q0 * qe * qo0) := by
    rw [hMdef]; field_simp; ring
  rw [hclear]; exact h2

theorem psiB54_R9_11_le : psiB54_R9 1 1 ≤ (4403495814 / 1000000000 : ℝ) := by
  unfold psiB54_R9 P_B54_R9 Q_B
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem coupling_lower_34b_R9 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (3105 / 200 : ℝ) ≤ phiF34 C D * ((u * v) * psiB54_R9 u v) * powHalf (C * u + D * v) 6 := by
  have hpow6 : powHalf (C * u + D * v) 6 = (C * u + D * v) ^ 3 := by unfold powHalf; simp
  rw [hpow6]
  have hf := phiF34_lower2 hC hD
  have hb : (38 * u + 10 * v) / (10 * (u * v * (u + v) ^ 2)) ≤ (u * v) * psiB54_R9 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB54_R9_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    field_simp [hu.ne', hv.ne', (show (0 : ℝ) < u + v by positivity).ne']
  have hfb := mul_le_mul hf hb (by positivity) (phiF34_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 3))
  have hpoly (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : (27 / 4 : ℝ) * X * Y ^ 2 ≤ (X + Y) ^ 3 := by
    nlinarith [sq_nonneg (2 * X - Y), hX, hY]
  have h1 := mul_le_mul_of_nonneg_left (hpoly (C * u) (D * v) (by positivity) (by positivity)) hC.le
  have h2 := mul_le_mul_of_nonneg_left (hpoly (D * v) (C * u) (by positivity) (by positivity)) hD.le
  have hw : (27 / 4 : ℝ) * (C ^ 2 * D ^ 2 * u * v) * (23 * v + 10 * u) ≤ (23 * C + 10 * D) * (C * u + D * v) ^ 3 := by
    have e1 : C * ((27 / 4 : ℝ) * (C * u) * (D * v) ^ 2) = (27 / 4 : ℝ) * (C ^ 2 * D ^ 2 * u * v) * v := by ring
    have e2 : D * ((27 / 4 : ℝ) * (D * v) * (C * u) ^ 2) = (27 / 4 : ℝ) * (C ^ 2 * D ^ 2 * u * v) * u := by ring
    have e3 : D * (D * v + C * u) ^ 3 = D * (C * u + D * v) ^ 3 := by rw [add_comm (D * v) (C * u)]
    rw [e1] at h1; rw [e2, e3] at h2; nlinarith
  have hquad : 230 * (u + v) ^ 2 ≤ (23 * v + 10 * u) * (38 * u + 10 * v) := by nlinarith [mul_pos hu hv, sq_nonneg u]
  have hA : 0 ≤ (27 / 4 : ℝ) * (C ^ 2 * D ^ 2 * u * v) := by positivity
  have hchain : (27 / 4 : ℝ) * (C ^ 2 * D ^ 2 * u * v) * (230 * (u + v) ^ 2) ≤
      (23 * C + 10 * D) * (38 * u + 10 * v) * (C * u + D * v) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hquad hA
    have := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 38 * u + 10 * v)
    nlinarith
  have hden : 0 < 10 * (C ^ 2 * D ^ 2) * (10 * (u * v * (u + v) ^ 2)) := by positivity
  have hlhs : (23 * C + 10 * D) / (10 * (C ^ 2 * D ^ 2)) * ((38 * u + 10 * v) / (10 * (u * v * (u + v) ^ 2))) * (C * u + D * v) ^ 3 =
      (23 * C + 10 * D) * (38 * u + 10 * v) * (C * u + D * v) ^ 3 / (10 * (C ^ 2 * D ^ 2) * (10 * (u * v * (u + v) ^ 2))) := by
    field_simp
  rw [hlhs, le_div_iff₀ hden]
  have hdenEq : 10 * (C ^ 2 * D ^ 2) * (10 * (u * v * (u + v) ^ 2)) = 100 * (C ^ 2 * D ^ 2 * u * v) * (u + v) ^ 2 := by ring
  rw [hdenEq]; nlinarith

def backSpec34_R9 : BackSpec where
  fwd := fwdSpec34; psiB := psiB54_R9; rhoB := rhoB54_R9; qL := 50 / 100; K := 3105 / 200
  hrhoB_nn := by unfold rhoB54_R9; norm_num
  hqL_pos := by norm_num
  hqL_lt1 := by norm_num
  hrhoB_lt_qL := by unfold rhoB54_R9; norm_num
  hK_pos := by norm_num
  hpsi_pos := fun _ _ hu hv => psiB54_R9_pos hu hv
  hpsi_contract := fun _ _ hu hv => psiB54_R9_contract hu hv
  hcoup := fun _ _ _ _ hC hD hu hv => coupling_lower_34b_R9 hC hD hu hv

theorem psiB54_R9_lowerQ {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) / (u ^ 2 * v ^ 2 * (u + v) ^ 3) ≤ psiB54_R9 u v := by
  unfold psiB54_R9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hden : 0 < 10000000 * u ^ 2 * v ^ 2 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B54_R9 u v * (u + v) - 100000 * (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB54R9QA HPoly.loB54R9QB 36 815 HPoly.bpR9 1 HPoly.loB54R9Q_cert (by decide) u v hu hv
    have hid := HPoly.loB54R9Q_ident u v; linarith
  have hm : 0 ≤ u ^ 2 * v ^ 2 * (u + v) ^ 2 := by positivity
  have hid : P_B54_R9 u v * (u ^ 2 * v ^ 2 * (u + v) ^ 3) -
      (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100 * (10000000 * u ^ 2 * v ^ 2 * ((u + v) ^ 2 * DR_B6 u v) * Q_B u v) =
      (u ^ 2 * v ^ 2 * (u + v) ^ 2) *
        (P_B54_R9 u v * (u + v) - 100000 * (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem coupling_lower_375_R8_54 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (891 / 500 : ℝ) ≤ phiF375_R8 C D * ((u * v) * psiB54_R9 u v) ^ (5 / 4 : ℝ) * (C * u + D * v) ^ (15 / 4 : ℝ) := by
  have hf := phiF375_R8_lowerQ hC hD
  have hb0 : ((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) / (u * v * (u + v) ^ 3) ≤ (u * v) * psiB54_R9 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB54_R9_lowerQ hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1; field_simp
  have hb := Real.rpow_le_rpow (by positivity) hb0 (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have hfb := mul_le_mul hf hb (by positivity) (phiF375_R8_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : (0 : ℝ) ≤ (C * u + D * v) ^ (15 / 4 : ℝ)))
  set x : ℝ := C / D with hxdef
  set y : ℝ := u / v with hydef
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hxy : 0 < x * y := by positivity
  have hhom : ((1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) / 10000) /
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) *
      (((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) / (u * v * (u + v) ^ 3)) ^ (5 / 4 : ℝ) * (C * u + D * v) ^ (15 / 4 : ℝ) =
      ((1683 * x ^ 2 + 15770 * x + 300) / 10000) * (x * y + 1) ^ (15 / 4 : ℝ) /
      (x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ)) := by
    have hCeq : C = x * D := by rw [hxdef]; field_simp
    have hueq : u = y * v := by rw [hydef]; field_simp
    rw [hCeq, hueq]
    have hsq : Real.sqrt (x * D * D) = x ^ (1 / 2 : ℝ) * D := by
      rw [show x * D * D = x * D ^ 2 by ring, Real.sqrt_mul hx.le, Real.sqrt_sq hD.le, Real.sqrt_eq_rpow]
    have h1 : (x * D + D) ^ (3 / 4 : ℝ) = (x + 1) ^ (3 / 4 : ℝ) * D ^ (3 / 4 : ℝ) := by
      rw [show x * D + D = (x + 1) * D by ring, Real.mul_rpow (by positivity) hD.le]
    have h2 : (x * D * (y * v) + D * v) ^ (15 / 4 : ℝ) = (x * y + 1) ^ (15 / 4 : ℝ) * D ^ (15 / 4 : ℝ) * v ^ (15 / 4 : ℝ) := by
      rw [show x * D * (y * v) + D * v = (x * y + 1) * D * v by ring,
          Real.mul_rpow (by positivity) hv.le, Real.mul_rpow (by positivity) hD.le]
    have h3 : (((389 * (y * v) ^ 2 + 3000 * (y * v) * v + 100 * v ^ 2) / 100) / (y * v * v * (y * v + v) ^ 3)) ^ (5 / 4 : ℝ) =
        (((389 * y ^ 2 + 3000 * y + 100) / 100) / (y * (y + 1) ^ 3)) ^ (5 / 4 : ℝ) * v ^ (-(15 / 4 : ℝ)) := by
      have hid : ((389 * (y * v) ^ 2 + 3000 * (y * v) * v + 100 * v ^ 2) / 100) / (y * v * v * (y * v + v) ^ 3) =
          (((389 * y ^ 2 + 3000 * y + 100) / 100) / (y * (y + 1) ^ 3)) * (v ^ 3)⁻¹ := by field_simp
      rw [hid, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_natCast v 3, ← Real.rpow_mul hv.le, ← Real.rpow_neg hv.le]
      norm_num
    have h4 : (((389 * y ^ 2 + 3000 * y + 100) / 100) / (y * (y + 1) ^ 3)) ^ (5 / 4 : ℝ) =
        1 / (y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ)) := by
      have hid : ((389 * y ^ 2 + 3000 * y + 100) / 100) / (y * (y + 1) ^ 3) =
          1 / (y * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100))) := by field_simp
      rw [hid, Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, Real.mul_rpow hy.le (by positivity)]
    have hDpow : D ^ 2 * D ^ 2 * D * D ^ (3 / 4 : ℝ) = D ^ (23 / 4 : ℝ) := by
      have : D ^ 2 * D ^ 2 * D = D ^ (5 : ℝ) := by
        rw [show (5 : ℝ) = ((5 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [this, ← Real.rpow_add hD]; norm_num
    have hD2 : D ^ (15 / 4 : ℝ) * D ^ 2 = D ^ (23 / 4 : ℝ) := by
      rw [show D ^ 2 = D ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hD]; norm_num
    have hvpow : v ^ (-(15 / 4 : ℝ)) * v ^ (15 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hv]; norm_num
    have hxpow : x ^ 2 * x ^ (1 / 2 : ℝ) = x ^ (5 / 2 : ℝ) := by
      rw [show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hx]; norm_num
    rw [hsq, h1, h2, h3, h4]
    have hpoly : 1683 * (x * D) ^ 2 + 15770 * (x * D) * D + 300 * D ^ 2 = (1683 * x ^ 2 + 15770 * x + 300) * D ^ 2 := by ring
    rw [hpoly]
    have hneD : D ^ (23 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have hneX : x ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hneY : y ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hneX1 : (x + 1) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hneY1 : ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc ((1683 * x ^ 2 + 15770 * x + 300) * D ^ 2 / 10000) /
          ((x * D) ^ 2 * D ^ 2 * (x ^ (1 / 2 : ℝ) * D) * ((x + 1) ^ (3 / 4 : ℝ) * D ^ (3 / 4 : ℝ))) *
          (1 / (y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ)) * v ^ (-(15 / 4 : ℝ))) *
          ((x * y + 1) ^ (15 / 4 : ℝ) * D ^ (15 / 4 : ℝ) * v ^ (15 / 4 : ℝ))
        = ((1683 * x ^ 2 + 15770 * x + 300) / 10000) * (x * y + 1) ^ (15 / 4 : ℝ) * (D ^ (15 / 4 : ℝ) * D ^ 2) *
          (v ^ (-(15 / 4 : ℝ)) * v ^ (15 / 4 : ℝ)) /
          ((x ^ 2 * x ^ (1 / 2 : ℝ)) * (D ^ 2 * D ^ 2 * D * D ^ (3 / 4 : ℝ)) * (x + 1) ^ (3 / 4 : ℝ) *
           y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ)) := by ring
      _ = _ := by rw [hDpow, hD2, hvpow, hxpow]; field_simp
  rw [hhom, le_div_iff₀ (by positivity)]
  have hy_le1 (hy1 : y ≤ 1) : ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ) ≤ 1 := by
    have hle : (y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg y]
    exact (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans_eq (Real.one_rpow _)
  have hy_ge1 (hy1 : 1 ≤ y) : ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ) ≤
      (183073 / 1000000 : ℝ) * y ^ (5 / 4 : ℝ) := by
    have hfrac : (y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100) ≤ (100 / 389 : ℝ) * y := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (y - 1)]
    have ha5 : (100 / 389 : ℝ) ^ (5 / 4 : ℝ) ≤ 183073 / 1000000 := by
      apply le_rpow_of_pow_le (n := 4) (by decide) (by positivity) (by norm_num)
      rw [← Real.rpow_natCast ((100 / 389 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    have hpow := (Real.rpow_le_rpow (by positivity) hfrac (by norm_num : (0 : ℝ) ≤ 5 / 4)).trans_eq
      (Real.mul_rpow (by norm_num) hy.le)
    exact hpow.trans (mul_le_mul_of_nonneg_right ha5 (by positivity))
  have hx_le1 (hx1 : x ≤ 1) : (x + 1) ^ (3 / 4 : ℝ) ≤ 1 + (3 / 4 : ℝ) * x := by
    rw [add_comm]; exact rpow_three_quarter_le_lin hx.le
  have hx_ge1 (hx1 : 1 ≤ x) : (x + 1) ^ (3 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
    have h1 : (x + 1) ^ (3 / 4 : ℝ) = x ^ (3 / 4 : ℝ) * (1 + 1 / x) ^ (3 / 4 : ℝ) := by
      rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (rpow_three_quarter_le_lin (by positivity : (0 : ℝ) ≤ 1 / x)) (by positivity : (0 : ℝ) ≤ x ^ (3 / 4 : ℝ))
    refine h2.trans_eq ?_
    rw [mul_add, mul_one, mul_left_comm (x ^ (3 / 4 : ℝ)) (3 / 4 : ℝ),
        show x ^ (3 / 4 : ℝ) * (1 / x) = x ^ (-(1 / 4 : ℝ)) by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx]; norm_num]
  have hamA := amgm_15_4_a hxy
  have hamB := amgm_15_4_b hxy
  have hxyA : (x * y) ^ (5 / 4 : ℝ) = x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) := Real.mul_rpow hx.le hy.le
  have hxyB : (x * y) ^ (5 / 2 : ℝ) = x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ) := Real.mul_rpow hx.le hy.le
  rw [hxyA] at hamA; rw [hxyB] at hamB
  by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1
  · -- Quad 1: x ≤ 1, y ≤ 1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ) ≤
        (x ^ (5 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (9 / 4 : ℝ)) * (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hs1 : x ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
      have hs2 : x ^ (9 / 4 : ℝ) * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) * x := by
        calc x ^ (9 / 4 : ℝ) * x ^ (5 / 4 : ℝ) = x ^ ((9 / 4 : ℝ) + 5 / 4) := (Real.rpow_add hx _ _).symm
          _ = x ^ ((5 / 2 : ℝ) + 1) := by congr 1; norm_num
          _ = x ^ (5 / 2 : ℝ) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
          _ = x ^ (5 / 2 : ℝ) * x := by rw [Real.rpow_one]
      symm
      calc (x ^ (5 / 4 : ℝ) + 3 / 4 * x ^ (9 / 4 : ℝ)) * (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))
          = (x ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ)) * y ^ (5 / 4 : ℝ) +
            3 / 4 * (x ^ (9 / 4 : ℝ) * x ^ (5 / 4 : ℝ)) * y ^ (5 / 4 : ℝ) := by ring
        _ = x ^ (5 / 2 : ℝ) * (1 + 3 / 4 * x) * (y ^ (5 / 4 : ℝ) * 1) := by rw [hs1, hs2]; ring
    have hx_a : x ^ (5 / 4 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (1 : ℝ) ≤ 5 / 4); simpa using this
    have hx_b : x ^ (9 / 4 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (2 : ℝ) ≤ 9 / 4)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hpoly : (891 / 500 : ℝ) * (x ^ (5 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (9 / 4 : ℝ)) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamA (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 891 / 500)]
  · -- Quad 2: x ≤ 1, 1 ≤ y
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ) ≤
        ((183073 / 1000000 : ℝ) * (1 + (3 / 4 : ℝ) * x)) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy25 : y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) = y ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      calc x ^ (5 / 2 : ℝ) * (1 + 3 / 4 * x) * (y ^ (5 / 4 : ℝ) * (183073 / 1000000 * y ^ (5 / 4 : ℝ)))
          = 183073 / 1000000 * (1 + 3 / 4 * x) * (x ^ (5 / 2 : ℝ) * (y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))) := by ring
        _ = _ := by rw [hy25]
    have hpoly : (891 / 500 : ℝ) * ((183073 / 1000000 : ℝ) * (1 + (3 / 4 : ℝ) * x)) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamB (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 891 / 500)]
  · -- Quad 3: 1 ≤ x, y ≤ 1
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ) ≤
        (x ^ 2 + (3 / 4 : ℝ) * x) * (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hx2 : x ^ 2 * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) * x ^ (3 / 4 : ℝ) := by
        calc x ^ 2 * x ^ (5 / 4 : ℝ) = x ^ ((2 : Nat) : ℝ) * x ^ (5 / 4 : ℝ) := by rw [Real.rpow_natCast]
          _ = x ^ ((2 : ℝ) + 5 / 4) := by push_cast; exact (Real.rpow_add hx _ _).symm
          _ = x ^ ((5 / 2 : ℝ) + 3 / 4) := by congr 1; norm_num
          _ = x ^ (5 / 2 : ℝ) * x ^ (3 / 4 : ℝ) := Real.rpow_add hx _ _
      have hx1a : x * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
        calc x * x ^ (5 / 4 : ℝ) = x ^ (1 : ℝ) * x ^ (5 / 4 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + 5 / 4) := (Real.rpow_add hx _ _).symm
          _ = x ^ ((5 / 2 : ℝ) + -(1 / 4 : ℝ)) := by congr 1; norm_num
          _ = x ^ (5 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := Real.rpow_add hx _ _
      symm
      calc (x ^ 2 + 3 / 4 * x) * (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))
          = ((x ^ 2 * x ^ (5 / 4 : ℝ)) + 3 / 4 * (x * x ^ (5 / 4 : ℝ))) * y ^ (5 / 4 : ℝ) := by ring
        _ = x ^ (5 / 2 : ℝ) * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) * (y ^ (5 / 4 : ℝ) * 1) := by
            rw [hx2, hx1a]; ring
    have hpoly : (891 / 500 : ℝ) * (x ^ 2 + (3 / 4 : ℝ) * x) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamA (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 891 / 500)]
  · -- Quad 4: 1 ≤ x, 1 ≤ y
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 3 / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (5 / 4 : ℝ) ≤
        ((183073 / 1000000 : ℝ) * (x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)))) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy25 : y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) = y ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      calc x ^ (5 / 2 : ℝ) * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) *
            (y ^ (5 / 4 : ℝ) * (183073 / 1000000 * y ^ (5 / 4 : ℝ)))
          = 183073 / 1000000 * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) *
            (x ^ (5 / 2 : ℝ) * (y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))) := by ring
        _ = _ := by rw [hy25]
    have hx_m : x ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : -(1 / 4 : ℝ) ≤ 0); simpa using this
    have hx_a : x ^ (3 / 4 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (3 / 4 : ℝ) ≤ 1); simpa using this
    have hpoly : (891 / 500 : ℝ) * ((183073 / 1000000 : ℝ) * (x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)))) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamB (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 891 / 500)]



/-! #### Part A Theorem: `badS_k0_zero_union_S1_R8` & `evalK0ZeroQ1_440_R8` -/

theorem badS_k0_zero_union_S1_R8 (S m : Nat) (s : ℝ) (hS : S ≤ 512) (hm : 1 + m ≤ S) (hs : 0 < s) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m +
      (500 / 891 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 5 +
      (3 / 4 : ℝ) * psiB54_R9 1 1 * rhoB54_R9 ^ (S - (1 + m)) / (1 - rhoB54_R9) / s ^ 4) := by
  set T0 : ℝ := s ^ 4
  have hT0 : 0 < T0 := by positivity
  have hS1 := S1_k0_zero_card fwdSpecG4_R9 m
  have h192 : 64 * (fwdSpecG4_R9.twoA - 4) = 192 := by decide
  rw [h192] at hS1
  change ((S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m) at hS1
  set S0 := BadS_k0 S 0 \ S1_k0_zero m
  set t : Nat := 1 + m
  let c3Pred : Nat → Prop := fun x =>
    T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
         ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
         psiB54_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S2 := S0.filter (fun x => ¬ c3Pred x)
  set S3 := S0.filter c3Pred
  have hsplit : (S0.card : ℝ) ≤ (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : S0 ⊆ S2 ∪ S3 := fun x hx => by
      by_cases h3 : c3Pred x
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h3⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hx_facts : ∀ x ∈ S0,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 ∧
      x % 2 = 1 ∧
      ECDSAAdd.p < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
                   (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 := by
    intro x hx
    obtain ⟨hxB0, hxnS1⟩ := Finset.mem_sdiff.mp hx
    have hmem := Finset.mem_filter.mp hxB0
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    have hu_S : 0 < (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u := Nat.pos_of_ne_zero hbad.2
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u :=
      iter_alive_of_u_ne_zero _ hm (Nat.ne_of_gt hu_S)
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) hmem.2.2 hxp
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m := by
      simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append] using traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_cons]; exact (runF_pos _ (by omega : 0 < 2) (by omega : 0 < 1)).1
    have hCeven : (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 := by
      rw [htr_t, runF_cons]
      exact (runF_coprime_even_odd _ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).2.1
    have hxodd : x % 2 = 1 := by simpa using hmem.2.2
    have hCD_gt : ECDSAAdd.p < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
        (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 := by
      by_contra hle; push_neg at hle
      exact hxnS1 (Finset.mem_filter.mpr ⟨hbad.1, hxodd, hu_t, hle⟩)
    exact ⟨hx0, hxp, hu_S, hu_t, htr_t, hCpos, hCeven, hxodd, hCD_gt⟩
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((500 / 891 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 5) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S2 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper_γ : ∀ γ ∈ pathsOf allKinds m,
        ((S2.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (500 / 891 : ℝ) * (2 : ℝ) ^ 960 * s ^ 5 * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
      intro γ _
      set F := S2.filter (fun x => f1 x = γ)
      have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S2 := (Finset.mem_filter.mp hx0).1
        have hx0_S0 := (Finset.mem_filter.mp hx0_S2).1
        have hnc3 : ¬ c3Pred x0 := (Finset.mem_filter.mp hx0_S2).2
        have hpsi_le : ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) *
            psiB54_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                   ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ T0 := by
          dsimp only [c3Pred] at hnc3; linarith
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2; dsimp only [f1] at hfx0
        have hf0 := hx_facts x0 hx0_S0
        have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = .O1 :: γ := by rw [hf0.2.2.2.2.1, hfx0]
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        have hCD_gt : ECDSAAdd.p < (runF (2, 1) γ).1 * (runF (2, 1) γ).2 := by
          have := hf0.2.2.2.2.2.2.2.2; rwa [htr0, hF_eq] at this
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          t (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
            have hf := hx_facts x hxS0; exact ⟨by rw [hf.2.2.2.2.1, hfx], hf.2.2.2.1⟩)
          hpos.1 hpos.2 hcop
        rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
        have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
        have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
          (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf0.2.2.2.1))
        rw [htr0] at hB0
        have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
          (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
        rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
        have hcoup := coupling_lower_375_R8_54 hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1)
        have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
          exact_mod_cast hdot0.le.trans p_lt_256.le
        have hpow960 : (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (15 / 4 : ℝ) ≤ (2 : ℝ) ^ 960 := by
          refine (Real.rpow_le_rpow (by positivity) hlinR (by norm_num)).trans_eq ?_
          rw [← Real.rpow_natCast (2 : ℝ) 256, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) 960]
          norm_num
        have hpsi_pow : (((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) *
            psiB54_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                   ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (5 / 4 : ℝ) ≤ s ^ 5 := by
          refine (Real.rpow_le_rpow (by
            have := psiB54_R9_pos (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1); positivity)
            hpsi_le (by norm_num)).trans_eq ?_
          dsimp only [T0]
          rw [← Real.rpow_natCast s 4, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 5]; norm_num
        have hphiF_pos := phiF375_R8_pos hC_R hD_R
        have h1 : (891 / 500 : ℝ) ≤ phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s ^ 5 * (2 : ℝ) ^ 960 :=
          hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_pow hphiF_pos.le) hpow960 (by positivity) (by positivity))
        have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
        have h2 : (1 : ℝ) ≤ (500 / 891 : ℝ) * (2 : ℝ) ^ 960 * s ^ 5 * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
          have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 500 / 891)
          have heq1 : (500 / 891 : ℝ) * (891 / 500 : ℝ) = 1 := by norm_num
          have heq2 : (500 / 891 : ℝ) * (phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s ^ 5 * (2 : ℝ) ^ 960) =
              (500 / 891 : ℝ) * (2 : ℝ) ^ 960 * s ^ 5 * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
            generalize (2 : ℝ) ^ 960 = P960; ring
          rwa [heq1, heq2] at hm'
        exact hcard1.trans h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF375_R8_pos hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF375_R8 rhoF375_R8 (by unfold rhoF375_R8; norm_num) (fun _ _ hC hD => phiF375_R8_contract hC hD) m 2 1 (by omega) (by omega))
      (by positivity))
    refine h2.trans_eq ?_
    have hpow : (2 : ℝ) ^ 960 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 704 := by
      rw [show (960 : Nat) = 256 + 704 from rfl, pow_add]
    rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 704 = P704; ring
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((3 / 4 : ℝ) * psiB54_R9 1 1 * rhoB54_R9 ^ (S - t) / (1 - rhoB54_R9) / s ^ 4) := by
    have hS3_sub : S3 ⊆ BadS S := fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1
    have h3 := case3_card_bound_qL1 backSpec34_R9 S hS S3 hS3_sub t hm T0 (3 / 4 : ℝ) hT0 (by norm_num)
      ⟨1, fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.1⟩
      (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.1)
      (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.1)
      (fun x hx => by
        have hf := hx_facts x (Finset.mem_filter.mp hx).1
        have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
        have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd
          (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf.2.2.2.1))
        have hdot := runF_runB_dot (traceKinds (SkywalkNat.init x ECDSAAdd.p) t) 0 1
          (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
        rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
        have hCD_gt := hf.2.2.2.2.2.2.2.2
        have ham : 4 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
            (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
            (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p * ECDSAAdd.p := by
          set a := (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
          set b := (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
          have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by
            have hz : ((a : Int) - (b : Int)) ^ 2 ≥ 0 := sq_nonneg _
            zify; nlinarith
          have hsum : a + b = ECDSAAdd.p := hdot
          rw [hsum, sq] at h4ab
          have hmul : 4 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
              (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2) *
              ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
              (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) = 4 * a * b := by dsimp only [a, b]; ring
          linarith
        have huv_lt : 4 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
            (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p := by nlinarith
        have huv_pos : (0 : ℝ) < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) := by
          have := hf.2.2.2.1; have := hval.1; positivity
        have hp_le : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
        have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ 256 / (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) := by
          rw [le_div_iff₀ huv_pos]
          have h4r : 4 * (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) ≤ (ECDSAAdd.p : ℝ) := by exact_mod_cast huv_lt
          linarith
        have h2 : (ECDSAAdd.p : ℝ) / (2 * (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ))) ≤
            (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) := by
          rw [show (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
              ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) =
              (2 : ℝ) ^ 256 / (2 * (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
              ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ))) by ring]
          exact div_le_div_of_nonneg_right hp_le (by positivity)
        linarith [show (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) +
            (1 / 4 : ℝ) * (2 : ℝ) ^ 256 / (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) =
            (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / (((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) by ring])
      (fun x hx => (Finset.mem_filter.mp hx).2)
    exact h3.trans_eq (by dsimp only [t, T0, backSpec34_R9]; ring)
  generalize (2 : ℝ) ^ 256 = P256 at hS1 hS2 hS3 ⊢
  generalize (2 : ℝ) ^ 704 = P704 at hS2 ⊢
  linarith

def d_S2fac375_R8 : DyadicHi := DyadicHi.ofRat 500 891
def d_phiF375_R8_21 : DyadicHi := DyadicHi.ofRat 787322 1000000
def d_rhoF375_R8_R8 : DyadicHi := DyadicHi.ofRat 46053 100000
def d_phiG4_R9_21 : DyadicHi := DyadicHi.ofRat 707065501 1000000000
def d_muG4_R9 : DyadicHi := DyadicHi.ofRat 50917 100000
def d_rhoB54_R9 : DyadicHi := DyadicHi.ofRat 28235 100000
def d_S3o1Q1_34_R9 : DyadicHi := DyadicHi.ofRat 6605243721 1435300000

def evalK0ZeroQ1_440_R8 (S m e tNum tDen : Nat) : DyadicHi :=
  let s1 := (d_phiG4_R9_21.mul (d_muG4_R9.pow m)).shift 192
  let s2 := ((d_S2fac375_R8.mul ((DyadicHi.ofRat tNum tDen).pow 5)).mul (d_phiF375_R8_21.mul (d_rhoF375_R8_R8.pow m))).shift (704 - 5 * (e : Int))
  let s3 := ((d_S3o1Q1_34_R9.mul ((DyadicHi.ofRat tDen tNum).pow 4)).mul (d_rhoB54_R9.pow (S - (1 + m)))).shift (4 * (e : Int))
  (s1.add s2).add s3

theorem evalK0ZeroQ1_440_R8_sound (S m e tNum tDen : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (htN : 0 < tNum) (htD : 0 < tDen) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalK0ZeroQ1_440_R8 S m e tNum tDen).toReal * (2 : ℝ) ^ 256 := by
  set s : ℝ := ((tNum : ℝ) / (tDen : ℝ)) / (2 : ℝ) ^ e
  have hs : 0 < s := by dsimp [s]; positivity
  have hb := badS_k0_zero_union_S1_R8 S m s hS hm hs
  have hm_lt : m < 4096 := by omega
  have hmb_lt : S - (1 + m) < 4096 := by omega
  have hf21_1 : phiG4_R9 2 1 ≤ d_phiG4_R9_21.toReal :=
    phiG4_R9_21_le.trans (DyadicHi.ofRat_sound 707065501 1000000000 (by decide))
  have hrF1 : muG4_R9 ≤ d_muG4_R9.toReal :=
    (le_of_eq (by unfold muG4_R9; norm_num)).trans (DyadicHi.ofRat_sound 50917 100000 (by decide))
  have hf21_2 : phiF375_R8 2 1 ≤ d_phiF375_R8_21.toReal :=
    phiF375_R8_21_le.trans (DyadicHi.ofRat_sound 787322 1000000 (by decide))
  have hrF2 : rhoF375_R8 ≤ d_rhoF375_R8_R8.toReal :=
    (le_of_eq (by unfold rhoF375_R8; norm_num)).trans (DyadicHi.ofRat_sound 46053 100000 (by decide))
  have hrB : rhoB54_R9 ≤ d_rhoB54_R9.toReal :=
    (le_of_eq (by unfold rhoB54_R9; norm_num)).trans (DyadicHi.ofRat_sound 28235 100000 (by decide))
  have h1 : (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m ≤ ((d_phiG4_R9_21.mul (d_muG4_R9.pow m)).shift 192).toReal := by
    have hmu_nn : (0 : ℝ) ≤ muG4_R9 := by unfold muG4_R9; norm_num
    have hp := (pow_le_pow_left₀ hmu_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg hmu_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ 192)]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ 192)
  have hS2_le : (500 / 891 : ℝ) ≤ d_S2fac375_R8.toReal := DyadicHi.ofRat_sound 500 891 (by decide)
  have hS3_le : (3 / 4 : ℝ) * psiB54_R9 1 1 / (1 - rhoB54_R9) ≤ d_S3o1Q1_34_R9.toReal := by
    have hp11 : psiB54_R9 1 1 ≤ 4403495814 / 1000000000 := psiB54_R9_11_le
    have hrb : rhoB54_R9 = 28235 / 100000 := rfl
    rw [hrb]
    have hnum : (3 / 4 : ℝ) * psiB54_R9 1 1 / (1 - 28235 / 100000) ≤ (6605243721 : ℝ) / 1435300000 := by
      calc (3 / 4 : ℝ) * psiB54_R9 1 1 / (1 - 28235 / 100000)
          ≤ (3 / 4 : ℝ) * (4403495814 / 1000000000) / (1 - 28235 / 100000) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp11 (by norm_num)) (by norm_num)
        _ = (6605243721 : ℝ) / 1435300000 := by norm_num
    exact hnum.trans (DyadicHi.ofRat_sound 6605243721 1435300000 (by decide))
  have h2 : (500 / 891 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 5 ≤
      (((d_S2fac375_R8.mul ((DyadicHi.ofRat tNum tDen).pow 5)).mul (d_phiF375_R8_21.mul (d_rhoF375_R8_R8.pow m))).shift (704 - 5 * (e : Int))).toReal := by
    have hr_nn : (0 : ℝ) ≤ rhoF375_R8 := by unfold rhoF375_R8; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hrF2 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1' := (mul_le_mul hf21_2 hp (pow_nonneg hr_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have ht5 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tNum tDen htD) 5).trans (DyadicHi.pow_sound _ 5 (by decide))
    have hfac := (mul_le_mul hS2_le ht5 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2' := (mul_le_mul hfac h1' (mul_nonneg (phiF375_R8_pos (by norm_num) (by norm_num)).le (pow_nonneg hr_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (500 / 891 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 5 =
        (((500 / 891 : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) ^ 5) * (phiF375_R8 2 1 * rhoF375_R8 ^ m)) *
          (2 : ℝ) ^ ((704 : Int) - 5 * (e : Int)) := by
      dsimp only [s]
      rw [div_pow, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (704 : Int) = ((704 : Nat) : Int) from rfl,
          zpow_natCast, show (5 * (e : Int)) = (((5 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (5 * e) = ((2 : ℝ) ^ e) ^ 5 by rw [mul_comm, pow_mul]]
      generalize (2 : ℝ) ^ 704 = P704; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have h3 : (3 / 4 : ℝ) * psiB54_R9 1 1 * rhoB54_R9 ^ (S - (1 + m)) / (1 - rhoB54_R9) / s ^ 4 ≤
      (((d_S3o1Q1_34_R9.mul ((DyadicHi.ofRat tDen tNum).pow 4)).mul (d_rhoB54_R9.pow (S - (1 + m)))).shift (4 * (e : Int))).toReal := by
    have hr_nn : (0 : ℝ) ≤ rhoB54_R9 := by unfold rhoB54_R9; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have ht4 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tDen tNum htN) 4).trans (DyadicHi.pow_sound _ 4 (by decide))
    have hfac := (mul_le_mul hS3_le ht4 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h1' := (mul_le_mul hfac hp (pow_nonneg hr_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (3 / 4 : ℝ) * psiB54_R9 1 1 * rhoB54_R9 ^ (S - (1 + m)) / (1 - rhoB54_R9) / s ^ 4 =
        ((((3 / 4 : ℝ) * psiB54_R9 1 1 / (1 - rhoB54_R9)) * ((tDen : ℝ) / (tNum : ℝ)) ^ 4) *
          rhoB54_R9 ^ (S - (1 + m))) * (2 : ℝ) ^ (4 * (e : Int)) := by
      dsimp only [s]
      rw [div_pow, show (4 * (e : Int)) = (((4 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (4 * e) = ((2 : ℝ) ^ e) ^ 4 by rw [mul_comm, pow_mul]]
      field_simp
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hsum : _ ≤ (evalK0ZeroQ1_440_R8 S m e tNum tDen).toReal :=
    (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))



/-! #### Part B: Round 9 `phiF2125_R9` (`94405/100000`) & `psiB375` (`4602/10000`) -/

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
def rhoB375_R8 : ℝ := 46017 / 100000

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

def cB375R8A : FPoly := [(147254400, [⟨pB375n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 3⟩,
  ⟨[100, 141], 1, 0, 0, 1, 1⟩, ⟨[25, 141], 1, 0, 0, 1, 1⟩, ⟨[19, 23], 1, 0, 0, 1, 3⟩] ++
  substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
  [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]

def cB375R8B : FPoly := [
  (733608, [⟨pB375n, 2, 0, 0, 1, 1⟩, ⟨nEB375n, 1, 0, 0, 1, 1⟩,
    ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[25, 141], 1, 0, 0, 1, 1⟩, ⟨[19, 23], 1, 0, 0, 1, 3⟩] ++
    dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (70711, [⟨pB375n, 2, 1, 0, 1, 1⟩, ⟨nOB375R8n, 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (70711, [⟨pB375n, 0, 1, 2, 1, 1⟩, ⟨nOB375R8n, 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB375R8_ident (u v : ℝ) : fEvR cB375R8A u v - fEvR cB375R8B u v =
    (147254400 : ℝ) * P_B375 u v * (u + v) * (2 * u + v) ^ 3 * (141 * u + 100 * v) * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) *
      Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (733608 * P_B375 (2 * u) v * ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) *
        (u + v) ^ 3 * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) *
        Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 70711 * P_B375 (2 * u + v) v *
        (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
        u * (2 * u + v) * (141 * u + 100 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) *
        Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 70711 * P_B375 v (2 * u + v) *
        (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
        u * (2 * u + v) * (141 * u + 100 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v *
        Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB375R8A, cB375R8B, fEvR, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375n, evalH_qBn, evalH_b21, evalH_b11, evalH_u1,
    evalH_tBE375, evalH_tBO375R8, evalH_uBO375R8, evalH_nEB375, evalH_nOB375R8]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB375R8_cert : checkPiecesF cB375R8A cB375R8B 146 3298 ((0, 1) :: bpB375) = true := by decide +kernel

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

def loB375R12A : FPoly := [(1, [⟨pB375n, 1, 0, 0, 1, 1⟩])]
def loB375R12B : FPoly := [(10000, [⟨[822, 986], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB375R12_ident (u v : ℝ) : fEvR loB375R12A u v - fEvR loB375R12B u v =
    P_B375 u v - 10000 * (986 * u + 822 * v) * DR_B6 u v * Q_B u v := by
  simp only [loB375R12A, loB375R12B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375n, evalH_lB375R12, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB375R12_cert : checkPiecesF loB375R12A loB375R12B 35 790 ((0, 1) :: bpB375) = true := by decide +kernel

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

theorem psiB375_lower_lin {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((986 * u + 822 * v) / 1000) / (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) ≤ psiB375 u v := by
  unfold psiB375
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hs : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < (u * v) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 10000000 * u * v * (u + v) ^ 2 * (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B375 u v - 10000 * (986 * u + 822 * v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB375R12A HPoly.loB375R12B 35 790 HPoly.bpB375 1 HPoly.loB375R12_cert (by decide) u v hu hv
    have hid := HPoly.loB375R12_ident u v; linarith
  have hm : 0 ≤ u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) := by positivity
  have hid : P_B375 u v * (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) -
      (986 * u + 822 * v) / 1000 *
        (10000000 * u * v * (u + v) ^ 2 * (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v) =
      (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) *
        (P_B375 u v - 10000 * (986 * u + 822 * v) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

private theorem amgm_17_8_a1_R8 {z : ℝ} (hz : 0 < z) :
    (17277 / 10000 : ℝ) * z ^ (17 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 1 / 14) (q := 13 / 14) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (1 / 14 : ℝ) = 17 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (13 / 14 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (17277 / 10000 : ℝ) ≤ ((1 / 14 : ℝ) ^ (1 / 14 : ℝ) * (13 / 14 : ℝ) ^ (13 / 14 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((1 / 14 : ℝ) ^ (1 / 14 : ℝ) * (13 / 14 : ℝ) ^ (13 / 14 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_a2_R8 {z : ℝ} (hz : 0 < z) :
    (17277 / 10000 : ℝ) * z ^ (221 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 13 / 14) (q := 1 / 14) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (13 / 14 : ℝ) = 221 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (1 / 14 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (17277 / 10000 : ℝ) ≤ ((13 / 14 : ℝ) ^ (13 / 14 : ℝ) * (1 / 14 : ℝ) ^ (1 / 14 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((13 / 14 : ℝ) ^ (13 / 14 : ℝ) * (1 / 14 : ℝ) ^ (1 / 14 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_b1_R8 {z : ℝ} (hz : 0 < z) :
    (43293 / 10000 : ℝ) * z ^ (129 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 129 / 238) (q := 109 / 238) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (129 / 238 : ℝ) = 129 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (109 / 238 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (43293 / 10000 : ℝ) ≤ ((129 / 238 : ℝ) ^ (129 / 238 : ℝ) * (109 / 238 : ℝ) ^ (109 / 238 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((129 / 238 : ℝ) ^ (129 / 238 : ℝ) * (109 / 238 : ℝ) ^ (109 / 238 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_b2_R8 {z : ℝ} (hz : 0 < z) :
    (43293 / 10000 : ℝ) * z ^ (109 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 109 / 238) (q := 129 / 238) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (109 / 238 : ℝ) = 109 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (129 / 238 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (43293 / 10000 : ℝ) ≤ ((109 / 238 : ℝ) ^ (109 / 238 : ℝ) * (129 / 238 : ℝ) ^ (129 / 238 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((109 / 238 : ℝ) ^ (109 / 238 : ℝ) * (129 / 238 : ℝ) ^ (129 / 238 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem rpow_frac_le_lin {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hx : 0 < x) :
    x ^ p ≤ p * x + q := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le hx.le zero_le_one hpq
  simpa only [Real.one_rpow, mul_one] using h

private theorem sqrt_one_add_le_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 + t) ≤ 1 + t / 2 - t ^ 2 / 16 := by
  have hpos : 0 ≤ 1 + t / 2 - t ^ 2 / 16 := by nlinarith
  rw [← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg t, sq_nonneg (t - 1)]

theorem coupling_lower_2125_375_R9 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (176 / 50000 : ℝ) ≤ phiF2125_R9 C D * ((u * v) * psiB375 u v) ^ (17 / 14 : ℝ) * (C * u + D * v) ^ (17 / 8 : ℝ) := by
  have hf := phiF2125_R9_lowerQ hC hD
  have hb0 : ((986 * u + 822 * v) / 1000) / ((u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) ≤ (u * v) * psiB375 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB375_lower_lin hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < u * v by positivity) (1 / 8 : ℝ)
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
    field_simp
  have hb := Real.rpow_le_rpow (by positivity) hb0 (by norm_num : (0 : ℝ) ≤ 17 / 14)
  have hfb := mul_le_mul hf hb (by positivity) (phiF2125_R9_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : (0 : ℝ) ≤ (C * u + D * v) ^ (17 / 8 : ℝ)))
  set x : ℝ := C / D with hxdef
  set y : ℝ := u / v with hydef
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hxy : 0 < x * y := by positivity
  have hhom : ((4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2) / 100000) / (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) *
      (((986 * u + 822 * v) / 1000) / ((u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v))) ^ (17 / 14 : ℝ) *
      (C * u + D * v) ^ (17 / 8 : ℝ) =
      ((4190 * x ^ 2 + 5060 * x + 168) / 100000) * (x * y + 1) ^ (17 / 8 : ℝ) /
      (x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) *
        ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ)) := by
    have hCeq : C = x * D := by rw [hxdef]; field_simp
    have hueq : u = y * v := by rw [hydef]; field_simp
    rw [hCeq, hueq]
    have h1 : (x * D + D) ^ (1 / 8 : ℝ) = (x + 1) ^ (1 / 8 : ℝ) * D ^ (1 / 8 : ℝ) := by
      rw [show x * D + D = (x + 1) * D by ring, Real.mul_rpow (by positivity) hD.le]
    have h2 : (x * D * (y * v) + D * v) ^ (17 / 8 : ℝ) = (x * y + 1) ^ (17 / 8 : ℝ) * D ^ (17 / 8 : ℝ) * v ^ (17 / 8 : ℝ) := by
      rw [show x * D * (y * v) + D * v = (x * y + 1) * D * v by ring,
          Real.mul_rpow (by positivity) hv.le, Real.mul_rpow (by positivity) hD.le]
    have huv : (y * v * v) ^ (1 / 8 : ℝ) * (y * v + v) ^ 2 * Real.sqrt (y * v + v) =
        (y ^ (1 / 8 : ℝ) * ((y + 1) ^ 2 * Real.sqrt (y + 1))) * v ^ (11 / 4 : ℝ) := by
      rw [show y * v * v = y * v ^ 2 by ring, Real.mul_rpow hy.le (by positivity),
          ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le,
          show y * v + v = (y + 1) * v by ring, mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow v]
      have hv11 : v ^ ((2 : Nat) * (1 / 8 : ℝ)) * v ^ 2 * v ^ (1 / 2 : ℝ) = v ^ (11 / 4 : ℝ) := by
        rw [show v ^ 2 = v ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hv, ← Real.rpow_add hv]; norm_num
      calc y ^ (1 / 8 : ℝ) * v ^ ((2 : Nat) * (1 / 8 : ℝ)) * ((y + 1) ^ 2 * v ^ 2) * (Real.sqrt (y + 1) * v ^ (1 / 2 : ℝ))
          = (y ^ (1 / 8 : ℝ) * ((y + 1) ^ 2 * Real.sqrt (y + 1))) * (v ^ ((2 : Nat) * (1 / 8 : ℝ)) * v ^ 2 * v ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hv11]
    have hnum_uv : (986 * (y * v) + 822 * v) / 1000 = ((986 * y + 822) / 1000) * v := by ring
    have hdiv_uv : (((986 * y + 822) / 1000) * v) /
        ((y ^ (1 / 8 : ℝ) * ((y + 1) ^ 2 * Real.sqrt (y + 1))) * v ^ (11 / 4 : ℝ)) =
        (1 / (y ^ (1 / 8 : ℝ) * ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)))) * v ^ (-(7 / 4 : ℝ)) := by
      have hv1 : v / v ^ (11 / 4 : ℝ) = v ^ (-(7 / 4 : ℝ)) := by
        calc v / v ^ (11 / 4 : ℝ) = v ^ (1 : ℝ) / v ^ (11 / 4 : ℝ) := by rw [Real.rpow_one]
          _ = v ^ ((1 : ℝ) - 11 / 4) := (Real.rpow_sub hv 1 (11 / 4)).symm
          _ = v ^ (-(7 / 4 : ℝ)) := by norm_num
      have hne1 : y ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      have hne2 : Real.sqrt (y + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne3 : v ^ (11 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
      calc (((986 * y + 822) / 1000) * v) / ((y ^ (1 / 8 : ℝ) * ((y + 1) ^ 2 * Real.sqrt (y + 1))) * v ^ (11 / 4 : ℝ))
          = (1 / (y ^ (1 / 8 : ℝ) * ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)))) * (v / v ^ (11 / 4 : ℝ)) := by
            field_simp
        _ = _ := by rw [hv1]
    rw [huv, hnum_uv, hdiv_uv, Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le, ← Real.rpow_mul hv.le]
    have he1 : (1 / 8 : ℝ) * (17 / 14 : ℝ) = 17 / 112 := by norm_num
    have he3 : (-(7 / 4 : ℝ)) * (17 / 14 : ℝ) = -(17 / 8 : ℝ) := by norm_num
    rw [he1, he3, h1, h2]
    have hpoly : 4190 * (x * D) ^ 2 + 5060 * (x * D) * D + 168 * D ^ 2 = (4190 * x ^ 2 + 5060 * x + 168) * D ^ 2 := by ring
    rw [hpoly]
    have hDpow : D ^ 2 * D ^ 2 * D ^ (1 / 8 : ℝ) = D ^ (33 / 8 : ℝ) := by
      have : D ^ 2 * D ^ 2 = D ^ (4 : ℝ) := by rw [show (4 : ℝ) = ((4 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [this, ← Real.rpow_add hD]; norm_num
    have hD2 : D ^ (17 / 8 : ℝ) * D ^ 2 = D ^ (33 / 8 : ℝ) := by
      rw [show D ^ 2 = D ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hD]; norm_num
    have hvpow : v ^ (-(17 / 8 : ℝ)) * v ^ (17 / 8 : ℝ) = 1 := by rw [← Real.rpow_add hv]; norm_num
    have hneD : D ^ (33 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have hneX1 : (x + 1) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hneY : y ^ (17 / 112 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hneY1 : ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc ((4190 * x ^ 2 + 5060 * x + 168) * D ^ 2 / 100000) / ((x * D) ^ 2 * D ^ 2 * ((x + 1) ^ (1 / 8 : ℝ) * D ^ (1 / 8 : ℝ))) *
          (1 / (y ^ (17 / 112 : ℝ) * ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ)) * v ^ (-(17 / 8 : ℝ))) *
          ((x * y + 1) ^ (17 / 8 : ℝ) * D ^ (17 / 8 : ℝ) * v ^ (17 / 8 : ℝ))
        = ((4190 * x ^ 2 + 5060 * x + 168) / 100000) * (x * y + 1) ^ (17 / 8 : ℝ) *
          (D ^ (17 / 8 : ℝ) * D ^ 2) * (v ^ (-(17 / 8 : ℝ)) * v ^ (17 / 8 : ℝ)) /
          (x ^ 2 * (D ^ 2 * D ^ 2 * D ^ (1 / 8 : ℝ)) * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) *
            ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ)) := by ring
      _ = _ := by rw [hDpow, hD2, hvpow]; field_simp
  rw [hhom, le_div_iff₀ (by positivity)]
  have h1217 : (1217 / 1000 : ℝ) ^ (17 / 14 : ℝ) ≤ 12694 / 10000 := by
    apply le_rpow_of_pow_le (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((1217 / 1000 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have h330 : (330 / 100 : ℝ) ^ (17 / 14 : ℝ) ≤ 42630 / 10000 := by
    apply le_rpow_of_pow_le (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((330 / 100 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1015 : (1015 / 1000 : ℝ) ^ (17 / 14 : ℝ) ≤ 10183 / 10000 := by
    apply le_rpow_of_pow_le (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((1015 / 1000 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have h320 : (320 / 100 : ℝ) ^ (17 / 14 : ℝ) ≤ 41060 / 10000 := by
    apply le_rpow_of_pow_le (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((320 / 100 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have hy_le1 (hy1 : y ≤ 1) : ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
      (12694 / 10000 : ℝ) + (29936 / 10000 : ℝ) * y := by
    have hsq := sqrt_one_add_le_quad hy.le hy1
    have hfrac : (y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000) ≤ (1 - y) * (1217 / 1000 : ℝ) + y * (330 / 100 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using hsq) (by positivity : (0 : ℝ) ≤ (y + 1) ^ 2)
      have hpoly : (y + 1) ^ 2 * (1 + y / 2 - y ^ 2 / 16) ≤ ((1 - y) * (1217 / 1000 : ℝ) + y * (330 / 100 : ℝ)) * ((986 * y + 822) / 1000) := by
        nlinarith [sq_nonneg y, sq_nonneg (y - 1), mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - y by linarith)]
      exact hm.trans hpoly
    have hcv := rpow_convex_seg (r := 17 / 14) (a := 1217 / 1000) (b := 330 / 100) (t := y)
      (by norm_num) (by norm_num) (by norm_num) hy.le hy1
    exact (Real.rpow_le_rpow (by positivity) hfrac (by norm_num : (0 : ℝ) ≤ 17 / 14)).trans (by nlinarith)
  have hy_ge1 (hy1 : 1 ≤ y) : ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
      (10183 / 10000 : ℝ) * y ^ (51 / 28 : ℝ) + (30877 / 10000 : ℝ) * y ^ (23 / 28 : ℝ) := by
    set t : ℝ := 1 / y
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one hy]; exact hy1
    have hsq := sqrt_one_add_le_quad ht0 ht1
    have hrew_y : (y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000) =
        y ^ (3 / 2 : ℝ) * ((1 + t) ^ 2 * Real.sqrt (1 + t) / ((986 + 822 * t) / 1000)) := by
      dsimp only [t]
      have h1 : y + 1 = y * (1 + 1 / y) := by field_simp
      have hsq1 : Real.sqrt (y + 1) = y ^ (1 / 2 : ℝ) * Real.sqrt (1 + 1 / y) := by
        rw [h1, Real.sqrt_mul hy.le, Real.sqrt_eq_rpow]
      have hy32 : y ^ 2 * y ^ (1 / 2 : ℝ) / y = y ^ (3 / 2 : ℝ) := by
        rw [show y ^ 2 = y ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hy, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hy]; norm_num
      have hden : (986 * y + 822) / 1000 = y * ((986 + 822 * (1 / y)) / 1000) := by field_simp
      rw [hsq1, hden, h1, mul_pow]
      have hne : (986 + 822 * (1 / y)) / 1000 ≠ 0 := by positivity
      calc y ^ 2 * (1 + 1 / y) ^ 2 * (y ^ (1 / 2 : ℝ) * Real.sqrt (1 + 1 / y)) / (y * ((986 + 822 * (1 / y)) / 1000))
          = (y ^ 2 * y ^ (1 / 2 : ℝ) / y) * ((1 + 1 / y) ^ 2 * Real.sqrt (1 + 1 / y) / ((986 + 822 * (1 / y)) / 1000)) := by
            field_simp
        _ = _ := by rw [hy32]
    have hfrac : (1 + t) ^ 2 * Real.sqrt (1 + t) / ((986 + 822 * t) / 1000) ≤ (1 - t) * (1015 / 1000 : ℝ) + t * (320 / 100 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (1 + t) ^ 2)
      have hpoly : (1 + t) ^ 2 * (1 + t / 2 - t ^ 2 / 16) ≤ ((1 - t) * (1015 / 1000 : ℝ) + t * (320 / 100 : ℝ)) * ((986 + 822 * t) / 1000) := by
        nlinarith [sq_nonneg t, sq_nonneg (t - 1), mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - t by linarith)]
      exact hm.trans hpoly
    have hcv := rpow_convex_seg (r := 17 / 14) (a := 1015 / 1000) (b := 320 / 100) (t := t)
      (by norm_num) (by norm_num) (by norm_num) ht0 ht1
    have hlin : ((1 + t) ^ 2 * Real.sqrt (1 + t) / ((986 + 822 * t) / 1000)) ^ (17 / 14 : ℝ) ≤
        (10183 / 10000 : ℝ) + (30877 / 10000 : ℝ) * t :=
      (Real.rpow_le_rpow (by positivity) hfrac (by norm_num : (0 : ℝ) ≤ 17 / 14)).trans (by nlinarith)
    rw [hrew_y, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le,
        show (3 / 2 : ℝ) * (17 / 14 : ℝ) = 51 / 28 by norm_num]
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ y ^ (51 / 28 : ℝ))
    refine hmul.trans_eq ?_
    dsimp only [t]
    rw [mul_add, mul_left_comm (y ^ (51 / 28 : ℝ)) (30877 / 10000 : ℝ),
        show y ^ (51 / 28 : ℝ) * (1 / y) = y ^ (23 / 28 : ℝ) by
          rw [show (1 / y : ℝ) = y ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hy]; norm_num]
    ring
  have hx_le1 (hx1 : x ≤ 1) : (x + 1) ^ (1 / 8 : ℝ) ≤ 1 + (1 / 8 : ℝ) * x := by
    have h := rpow_frac_le_lin (p := 1 / 8) (q := 7 / 8) (x := x + 1) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    linarith
  have hx_ge1 (hx1 : 1 ≤ x) : (x + 1) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * x ^ (-(7 / 8 : ℝ)) := by
    have h1 : (x + 1) ^ (1 / 8 : ℝ) = x ^ (1 / 8 : ℝ) * (1 + 1 / x) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp
    have hlin : (1 + 1 / x) ^ (1 / 8 : ℝ) ≤ 1 + (1 / 8 : ℝ) * (1 / x) := by
      have h := rpow_frac_le_lin (p := 1 / 8) (q := 7 / 8) (x := 1 + 1 / x) (by norm_num) (by norm_num) (by norm_num) (by positivity)
      linarith
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ x ^ (1 / 8 : ℝ))
    refine h2.trans_eq ?_
    rw [mul_add, mul_one, mul_left_comm (x ^ (1 / 8 : ℝ)) (1 / 8 : ℝ),
        show x ^ (1 / 8 : ℝ) * (1 / x) = x ^ (-(7 / 8 : ℝ)) by
          rw [show (1 / x : ℝ) = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hx]; norm_num]
  have ha1 := amgm_17_8_a1_R8 hxy
  have ha2 := amgm_17_8_a2_R8 hxy
  have hb1 := amgm_17_8_b1_R8 hxy
  have hb2 := amgm_17_8_b2_R8 hxy
  rw [Real.mul_rpow hx.le hy.le] at ha1 ha2 hb1 hb2
  by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1
  · -- Quad 1: x ≤ 1, y ≤ 1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) *
          ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
        ((12694 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (207 / 112 : ℝ)) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
        ((29936 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (95 / 112 : ℝ)) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy_sum : y ^ (17 / 112 : ℝ) * y = y ^ (129 / 112 : ℝ) := by
        rw [← Real.rpow_add_one hy.ne']; norm_num
      have hx_s1 : x ^ (207 / 112 : ℝ) * x ^ (17 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (207 / 112 : ℝ) + 17 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hx_s2 : x ^ (95 / 112 : ℝ) * x ^ (129 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (95 / 112 : ℝ) + 129 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      calc x ^ 2 * (1 + 1 / 8 * x) * (y ^ (17 / 112 : ℝ) * (12694 / 10000 + 29936 / 10000 * y))
          = 12694 / 10000 * (1 + 1 / 8 * x) * x ^ 2 * y ^ (17 / 112 : ℝ) +
            29936 / 10000 * (1 + 1 / 8 * x) * x ^ 2 * (y ^ (17 / 112 : ℝ) * y) := by ring
        _ = _ := by
            rw [hy_sum]; symm
            rw [show (12694 / 10000 : ℝ) * (1 + 1 / 8 * x) * x ^ (207 / 112 : ℝ) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
                (29936 / 10000 : ℝ) * (1 + 1 / 8 * x) * x ^ (95 / 112 : ℝ) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ)) =
                (12694 / 10000 : ℝ) * (1 + 1 / 8 * x) * (x ^ (207 / 112 : ℝ) * x ^ (17 / 112 : ℝ)) * y ^ (17 / 112 : ℝ) +
                (29936 / 10000 : ℝ) * (1 + 1 / 8 * x) * (x ^ (95 / 112 : ℝ) * x ^ (129 / 112 : ℝ)) * y ^ (129 / 112 : ℝ) by ring,
                hx_s1, hx_s2]
    have hA : x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ) ≤ (10000 / 17277 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hB : x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ) ≤ (10000 / 43293 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hx_a : x ^ (207 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (1 : ℝ) ≤ 207 / 112); simpa using this
    have hx_b : x ^ (95 / 112 : ℝ) ≤ (95 / 112 : ℝ) * x + 17 / 112 :=
      rpow_frac_le_lin (p := 95 / 112) (q := 17 / 112) (by norm_num) (by norm_num) (by norm_num) hx
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (12694 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (207 / 112 : ℝ)))
      (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (29936 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (95 / 112 : ℝ)))
    have hpoly : (176 / 50000 : ℝ) *
        ((12694 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (207 / 112 : ℝ) * (10000 / 17277 : ℝ) +
         (29936 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (95 / 112 : ℝ) * (10000 / 43293 : ℝ)) ≤
        (4190 * x ^ 2 + 5060 * x + 168) / 100000 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 176 / 50000)
    linarith
  · -- Quad 2: x ≤ 1, 1 ≤ y (tangent bound at x0 = 1/1024 on x^(3/112)!)
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) *
          ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
        ((10183 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (3 / 112 : ℝ)) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
        ((30877 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (115 / 112 : ℝ)) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy_s1 : y ^ (17 / 112 : ℝ) * y ^ (51 / 28 : ℝ) = y ^ (221 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hy_s2 : y ^ (17 / 112 : ℝ) * y ^ (23 / 28 : ℝ) = y ^ (109 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hx_s1 : x ^ (3 / 112 : ℝ) * x ^ (221 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (3 / 112 : ℝ) + 221 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hx_s2 : x ^ (115 / 112 : ℝ) * x ^ (109 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (115 / 112 : ℝ) + 109 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      calc x ^ 2 * (1 + 1 / 8 * x) * (y ^ (17 / 112 : ℝ) * (10183 / 10000 * y ^ (51 / 28 : ℝ) + 30877 / 10000 * y ^ (23 / 28 : ℝ)))
          = 10183 / 10000 * (1 + 1 / 8 * x) * x ^ 2 * (y ^ (17 / 112 : ℝ) * y ^ (51 / 28 : ℝ)) +
            30877 / 10000 * (1 + 1 / 8 * x) * x ^ 2 * (y ^ (17 / 112 : ℝ) * y ^ (23 / 28 : ℝ)) := by ring
        _ = _ := by
            rw [hy_s1, hy_s2]; symm
            rw [show (10183 / 10000 : ℝ) * (1 + 1 / 8 * x) * x ^ (3 / 112 : ℝ) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
                (30877 / 10000 : ℝ) * (1 + 1 / 8 * x) * x ^ (115 / 112 : ℝ) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ)) =
                (10183 / 10000 : ℝ) * (1 + 1 / 8 * x) * (x ^ (3 / 112 : ℝ) * x ^ (221 / 112 : ℝ)) * y ^ (221 / 112 : ℝ) +
                (30877 / 10000 : ℝ) * (1 + 1 / 8 * x) * (x ^ (115 / 112 : ℝ) * x ^ (109 / 112 : ℝ)) * y ^ (109 / 112 : ℝ) by ring,
                hx_s1, hx_s2]
    have hA : x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ) ≤ (10000 / 17277 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hB : x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ) ≤ (10000 / 43293 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hc1024 : ((1 / 1024 : ℝ) ^ (3 / 112 : ℝ)) ≤ 8306 / 10000 := by
      apply le_rpow_of_pow_le (n := 56) (by decide) (by positivity) (by norm_num)
      rw [← Real.rpow_natCast ((1 / 1024 : ℝ) ^ (3 / 112 : ℝ)) 56, ← Real.rpow_mul (by norm_num),
          show (3 / 112 : ℝ) * (56 : Nat) = 3 / 2 by norm_num]
      have h15 : (1 / 1024 : ℝ) ^ (3 / 2 : ℝ) = (1 / 32768 : ℝ) := by
        rw [show (1 / 1024 : ℝ) = (1 / 32 : ℝ) ^ (2 : Nat) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h15]; norm_num
    have hx_a : x ^ (3 / 112 : ℝ) ≤ (8306 / 10000 : ℝ) * ((3 / 112 : ℝ) * (1024 * x) + 109 / 112) := by
      have h1 : x ^ (3 / 112 : ℝ) = (1 / 1024 : ℝ) ^ (3 / 112 : ℝ) * (1024 * x) ^ (3 / 112 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
      rw [h1]
      have h2 := rpow_frac_le_lin (p := 3 / 112) (q := 109 / 112) (x := 1024 * x) (by norm_num) (by norm_num) (by norm_num) (by positivity)
      exact mul_le_mul hc1024 h2 (by positivity) (by norm_num)
    have hx_b : x ^ (115 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (1 : ℝ) ≤ 115 / 112); simpa using this
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (10183 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (3 / 112 : ℝ)))
      (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (30877 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (115 / 112 : ℝ)))
    have hpoly : (176 / 50000 : ℝ) *
        ((10183 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (3 / 112 : ℝ) * (10000 / 17277 : ℝ) +
         (30877 / 10000 : ℝ) * (1 + (1 / 8 : ℝ) * x) * x ^ (115 / 112 : ℝ) * (10000 / 43293 : ℝ)) ≤
        (4190 * x ^ 2 + 5060 * x + 168) / 100000 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 176 / 50000)
    linarith
  · -- Quad 3: 1 ≤ x, y ≤ 1
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) *
          ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
        ((12694 / 10000 : ℝ) * (x ^ (221 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (109 / 112 : ℝ))) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
        ((29936 / 10000 : ℝ) * (x ^ (109 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(3 / 112 : ℝ)))) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy_sum : y ^ (17 / 112 : ℝ) * y = y ^ (129 / 112 : ℝ) := by
        rw [← Real.rpow_add_one hy.ne']; norm_num
      have hx1a : x ^ (221 / 112 : ℝ) * x ^ (17 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx1b : x ^ (109 / 112 : ℝ) * x ^ (17 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx2a : x ^ (109 / 112 : ℝ) * x ^ (129 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx2b : x ^ (-(3 / 112 : ℝ)) * x ^ (129 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      calc x ^ 2 * (x ^ (1 / 8 : ℝ) + 1 / 8 * x ^ (-(7 / 8 : ℝ))) * (y ^ (17 / 112 : ℝ) * (12694 / 10000 + 29936 / 10000 * y))
          = 12694 / 10000 * (x ^ 2 * x ^ (1 / 8 : ℝ) + 1 / 8 * (x ^ 2 * x ^ (-(7 / 8 : ℝ)))) * y ^ (17 / 112 : ℝ) +
            29936 / 10000 * (x ^ 2 * x ^ (1 / 8 : ℝ) + 1 / 8 * (x ^ 2 * x ^ (-(7 / 8 : ℝ)))) * (y ^ (17 / 112 : ℝ) * y) := by ring
        _ = _ := by
            rw [hy_sum]; symm
            rw [show (12694 / 10000 : ℝ) * (x ^ (221 / 112 : ℝ) + 1 / 8 * x ^ (109 / 112 : ℝ)) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
                (29936 / 10000 : ℝ) * (x ^ (109 / 112 : ℝ) + 1 / 8 * x ^ (-(3 / 112 : ℝ))) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ)) =
                (12694 / 10000 : ℝ) * (x ^ (221 / 112 : ℝ) * x ^ (17 / 112 : ℝ) + 1 / 8 * (x ^ (109 / 112 : ℝ) * x ^ (17 / 112 : ℝ))) * y ^ (17 / 112 : ℝ) +
                (29936 / 10000 : ℝ) * (x ^ (109 / 112 : ℝ) * x ^ (129 / 112 : ℝ) + 1 / 8 * (x ^ (-(3 / 112 : ℝ)) * x ^ (129 / 112 : ℝ))) * y ^ (129 / 112 : ℝ) by ring,
                hx1a, hx1b, hx2a, hx2b]
    have hA : x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ) ≤ (10000 / 17277 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hB : x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ) ≤ (10000 / 43293 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hx_221 : x ^ (221 / 112 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (221 / 112 : ℝ) ≤ 2)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hx_109 : x ^ (109 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (109 / 112 : ℝ) ≤ 1); simpa using this
    have hx_m3 : x ^ (-(3 / 112 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : -(3 / 112 : ℝ) ≤ 0); simpa using this
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (12694 / 10000 : ℝ) * (x ^ (221 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (109 / 112 : ℝ))))
      (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (29936 / 10000 : ℝ) * (x ^ (109 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(3 / 112 : ℝ)))))
    have hpoly : (176 / 50000 : ℝ) *
        ((12694 / 10000 : ℝ) * (x ^ (221 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (109 / 112 : ℝ)) * (10000 / 17277 : ℝ) +
         (29936 / 10000 : ℝ) * (x ^ (109 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(3 / 112 : ℝ))) * (10000 / 43293 : ℝ)) ≤
        (4190 * x ^ 2 + 5060 * x + 168) / 100000 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 176 / 50000)
    linarith
  · -- Quad 4: 1 ≤ x, 1 ≤ y
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) *
          ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
        ((10183 / 10000 : ℝ) * (x ^ (17 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(95 / 112 : ℝ)))) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
        ((30877 / 10000 : ℝ) * (x ^ (129 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (17 / 112 : ℝ))) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy_s1 : y ^ (17 / 112 : ℝ) * y ^ (51 / 28 : ℝ) = y ^ (221 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hy_s2 : y ^ (17 / 112 : ℝ) * y ^ (23 / 28 : ℝ) = y ^ (109 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hx1a : x ^ (17 / 112 : ℝ) * x ^ (221 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx1b : x ^ (-(95 / 112 : ℝ)) * x ^ (221 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx2a : x ^ (129 / 112 : ℝ) * x ^ (109 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx2b : x ^ (17 / 112 : ℝ) * x ^ (109 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      calc x ^ 2 * (x ^ (1 / 8 : ℝ) + 1 / 8 * x ^ (-(7 / 8 : ℝ))) *
            (y ^ (17 / 112 : ℝ) * (10183 / 10000 * y ^ (51 / 28 : ℝ) + 30877 / 10000 * y ^ (23 / 28 : ℝ)))
          = 10183 / 10000 * (x ^ 2 * x ^ (1 / 8 : ℝ) + 1 / 8 * (x ^ 2 * x ^ (-(7 / 8 : ℝ)))) * (y ^ (17 / 112 : ℝ) * y ^ (51 / 28 : ℝ)) +
            30877 / 10000 * (x ^ 2 * x ^ (1 / 8 : ℝ) + 1 / 8 * (x ^ 2 * x ^ (-(7 / 8 : ℝ)))) * (y ^ (17 / 112 : ℝ) * y ^ (23 / 28 : ℝ)) := by ring
        _ = _ := by
            rw [hy_s1, hy_s2]; symm
            rw [show (10183 / 10000 : ℝ) * (x ^ (17 / 112 : ℝ) + 1 / 8 * x ^ (-(95 / 112 : ℝ))) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
                (30877 / 10000 : ℝ) * (x ^ (129 / 112 : ℝ) + 1 / 8 * x ^ (17 / 112 : ℝ)) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ)) =
                (10183 / 10000 : ℝ) * (x ^ (17 / 112 : ℝ) * x ^ (221 / 112 : ℝ) + 1 / 8 * (x ^ (-(95 / 112 : ℝ)) * x ^ (221 / 112 : ℝ))) * y ^ (221 / 112 : ℝ) +
                (30877 / 10000 : ℝ) * (x ^ (129 / 112 : ℝ) * x ^ (109 / 112 : ℝ) + 1 / 8 * (x ^ (17 / 112 : ℝ) * x ^ (109 / 112 : ℝ))) * y ^ (109 / 112 : ℝ) by ring,
                hx1a, hx1b, hx2a, hx2b]
    have hA : x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ) ≤ (10000 / 17277 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hB : x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ) ≤ (10000 / 43293 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by linarith
    have hx_17 : x ^ (17 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (17 / 112 : ℝ) ≤ 1); simpa using this
    have hx_m95 : x ^ (-(95 / 112 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : -(95 / 112 : ℝ) ≤ 0); simpa using this
    have hx_129 : x ^ (129 / 112 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (129 / 112 : ℝ) ≤ 2)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (10183 / 10000 : ℝ) * (x ^ (17 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(95 / 112 : ℝ)))))
      (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (30877 / 10000 : ℝ) * (x ^ (129 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (17 / 112 : ℝ))))
    have hpoly : (176 / 50000 : ℝ) *
        ((10183 / 10000 : ℝ) * (x ^ (17 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(95 / 112 : ℝ))) * (10000 / 17277 : ℝ) +
         (30877 / 10000 : ℝ) * (x ^ (129 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (17 / 112 : ℝ)) * (10000 / 43293 : ℝ)) ≤
        (4190 * x ^ 2 + 5060 * x + 168) / 100000 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 176 / 50000)
    linarith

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

theorem psiB375_contract_R8 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB375 (2 * u) v + psiB375 (2 * u + v) v + psiB375 v (2 * u + v) ≤ rhoB375_R8 * psiB375 u v := by
  set S0 : ℝ := (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) with hS0def
  have hS0 : 0 < S0 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))
  have hE : psiB375 (2 * u) v ≤ (1 / S0) *
      ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
        (200 * (141 * u + 100 * v) * (2 * u + v))) * psiBr375 (2 * u) v) := by
    rw [psiB375_eq (by positivity) hv]
    have hrat : 1 / ((2 * u * v) ^ (1 / 8 : ℝ) * Real.sqrt (2 * u + v)) =
        (1 / S0) * ((2 : ℝ) ^ (-(1 / 8 : ℝ)) * Real.sqrt ((u + v) / (2 * u + v))) := by
      rw [hS0def, Real.sqrt_div (by positivity), Real.rpow_neg (by norm_num),
          show 2 * u * v = 2 * (u * v) by ring, Real.mul_rpow (by norm_num) (by positivity)]
      have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 8 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < u * v by positivity) (1 / 8 : ℝ)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 * u + v by positivity)
      field_simp
    have hsq : Real.sqrt ((u + v) / (2 * u + v)) ≤
        ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) / (200 * (141 * u + 100 * v) * (2 * u + v)) :=
      (sqrt_ratio_amgm100 (a := u + v) (b := 2 * u + v) (T := 141 * u + 100 * v)
        (by positivity) (by positivity) (by positivity)).trans_eq (by ring)
    have hm := mul_le_mul rpow_two_neg_eighth_le hsq (Real.sqrt_nonneg _) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr375_nonneg (by positivity) hv)) (by positivity)
  have hO_fac : (u / (2 * u + v)) ^ (1 / 8 : ℝ) ≤
      (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
        (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v)) := by
    have h8 := rpow_one_eighth_amgm_UV (a := u) (b := 2 * u + v) (T := 141 * u + 25 * v) (U := 23 * u + 19 * v) (V := 25 * (u + v))
      hu (by positivity) (by positivity) (by positivity) (by positivity)
    exact h8.trans_eq (by field_simp; ring)
  have hO0 : psiB375 (2 * u + v) v ≤ (1 / S0) *
      ((70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
         (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375 (2 * u + v) v) := by
    rw [psiB375_eq (by positivity) hv]
    have hrat : 1 / (((2 * u + v) * v) ^ (1 / 8 : ℝ) * Real.sqrt (2 * u + v + v)) =
        (1 / S0) * ((1 / Real.sqrt 2) * (u / (2 * u + v)) ^ (1 / 8 : ℝ)) := by
      rw [hS0def, show 2 * u + v + v = 2 * (u + v) by ring, Real.sqrt_mul (by norm_num),
          Real.mul_rpow (by positivity) hv.le, Real.mul_rpow hu.le hv.le, Real.div_rpow hu.le (by positivity)]
      have := Real.rpow_pos_of_pos hu (1 / 8 : ℝ); have := Real.rpow_pos_of_pos hv (1 / 8 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * u + v by positivity) (1 / 8 : ℝ)
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
      field_simp
    have hm := mul_le_mul rpow_two_neg_half_le hO_fac (Real.rpow_nonneg (by positivity) _) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr375_nonneg (by positivity) hv)) (by positivity)
  have hO1_child : psiB375 v (2 * u + v) ≤ (1 / S0) *
      ((70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
         (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375 v (2 * u + v)) := by
    rw [psiB375_eq hv (by positivity)]
    have hrat : 1 / ((v * (2 * u + v)) ^ (1 / 8 : ℝ) * Real.sqrt (v + (2 * u + v))) =
        (1 / S0) * ((1 / Real.sqrt 2) * (u / (2 * u + v)) ^ (1 / 8 : ℝ)) := by
      rw [hS0def, show v + (2 * u + v) = 2 * (u + v) by ring, Real.sqrt_mul (by norm_num),
          Real.mul_rpow hv.le (by positivity), Real.mul_rpow hu.le hv.le, Real.div_rpow hu.le (by positivity)]
      have := Real.rpow_pos_of_pos hu (1 / 8 : ℝ); have := Real.rpow_pos_of_pos hv (1 / 8 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * u + v by positivity) (1 / 8 : ℝ)
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
      field_simp
    have hm := mul_le_mul rpow_two_neg_half_le hO_fac (Real.rpow_nonneg (by positivity) _) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr375_nonneg hv (by positivity))) (by positivity)
  have hrat_con :
      (91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
        (200 * (141 * u + 100 * v) * (2 * u + v))) * psiBr375 (2 * u) v +
      (70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
         (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375 (2 * u + v) v +
      (70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
         (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375 v (2 * u + v) ≤
      rhoB375_R8 * psiBr375 u v := by
    have h := HPoly.le_of_piecesF HPoly.cB375R8A HPoly.cB375R8B 146 3298 HPoly.bpB375 1 HPoly.cB375R8_cert (by decide) u v hu hv
    have h2 : 0 ≤ HPoly.fEvR HPoly.cB375R8A u v - HPoly.fEvR HPoly.cB375R8B u v := by linarith
    rw [HPoly.cB375R8_ident] at h2
    unfold psiBr375 rhoB375_R8
    have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
    have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
    have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
    have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
    have hR0 := DR_B6_pos hu hv
    have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u) hv
    have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u + v) hv
    have hRO1 := DR_B6_pos hv (by positivity : (0 : ℝ) < 2 * u + v)
    have h2uv1 : 2 * u + v + v = 2 * (u + v) := by ring
    have h2uv2 : v + (2 * u + v) = 2 * (u + v) := by ring
    rw [h2uv1, h2uv2]
    generalize DR_B6 u v = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * u) v = dE at hRE h2 ⊢
    generalize DR_B6 (2 * u + v) v = dO0 at hRO0 h2 ⊢; generalize DR_B6 v (2 * u + v) = dO1 at hRO1 h2 ⊢
    generalize Q_B u v = q0 at hQ0 h2 ⊢; generalize Q_B (2 * u) v = qe at hQE h2 ⊢
    generalize Q_B (2 * u + v) v = qo0 at hQO0 h2 ⊢; generalize Q_B v (2 * u + v) = qo1 at hQO1 h2 ⊢
    set M := (320000000 * 10000000 : ℝ) * u * v * (u + v) ^ 3 * (2 * u + v) ^ 3 *
        (141 * u + 100 * v) * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
        d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((46017 / 100000 : ℝ) * (P_B375 u v / (10000000 * u * v * (u + v) ^ 2 * d0 * q0)) -
        ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
          (200 * (141 * u + 100 * v) * (2 * u + v))) * (P_B375 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) ^ 2 * dE * qe)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) ^ 2 * dO0 * qo0)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((46017 / 100000 : ℝ) * (P_B375 u v / (10000000 * u * v * (u + v) ^ 2 * d0 * q0)) -
        ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
          (200 * (141 * u + 100 * v) * (2 * u + v))) * (P_B375 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) ^ 2 * dE * qe)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) ^ 2 * dO0 * qo0)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) ^ 2 * dO1 * qo1)))) =
        (147254400 : ℝ) * P_B375 u v * (u + v) * (2 * u + v) ^ 3 * (141 * u + 100 * v) * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
          dE * dO0 * dO1 * qe * qo0 * qo1
        - (733608 * P_B375 (2 * u) v * ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) *
            (u + v) ^ 3 * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
            d0 * dO0 * dO1 * q0 * qo0 * qo1
          + 70711 * P_B375 (2 * u + v) v *
            (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
            u * (2 * u + v) * (141 * u + 100 * v) *
            d0 * dE * dO1 * q0 * qe * qo1
          + 70711 * P_B375 v (2 * u + v) *
            (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
            u * (2 * u + v) * (141 * u + 100 * v) *
            d0 * dE * dO0 * q0 * qe * qo0) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [psiB375_eq hu hv]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / S0)
  linarith

theorem badDrop_k0_zero_gtS1_card_R8 (m i d g : Nat) (T0 : ℝ)
    (hm : 1 + m < i) (hd : d ≤ 236) (hT0 : 0 < T0) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (50000 / 176 : ℝ) * (2 : ℝ) ^ 288 * phiF2125_R9 2 1 * rhoF2125_R8 ^ m * T0 ^ (17 / 14 : ℝ) +
      (957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
  set S0 := BadDrop_k0 i d g 0 \ S1_k0_zero m
  set t : Nat := 1 + m
  let c3Pred : Nat → Prop := fun x =>
    T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
         ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
         psiB375 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)
  set S2 := S0.filter (fun x => ¬ c3Pred x)
  set S3 := S0.filter c3Pred
  have hsplit : (S0.card : ℝ) ≤ (S2.card : ℝ) + (S3.card : ℝ) := by
    have hsub : S0 ⊆ S2 ∪ S3 := fun x hx => by
      by_cases h3 : c3Pred x
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h3⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h3⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hx_facts : ∀ x ∈ S0,
      0 < x ∧ x < ECDSAAdd.p ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ (256 - d) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
                      (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 ∧
      x % 2 = 1 ∧
      ECDSAAdd.p < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
                   (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 := by
    intro x hx
    obtain ⟨hxD0, hxnS1⟩ := Finset.mem_sdiff.mp hx
    have hmem := Finset.mem_filter.mp hxD0
    have hdrop := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hdrop.1
    have hu_i : 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := badDrop_alive i d (by omega) hmem.1
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u :=
      iter_alive_of_u_ne_zero _ (by omega : t ≤ i) (Nat.ne_of_gt hu_i)
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) hmem.2.2.1 hxp
    have htr_t : traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m := by
      simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append] using traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
    have hCpos : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 := by
      rw [htr_t, runF_cons]; exact (runF_pos _ (by omega : 0 < 2) (by omega : 0 < 1)).1
    have hCeven : (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 := by
      rw [htr_t, runF_cons]
      exact (runF_coprime_even_odd _ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).2.1
    have hxodd : x % 2 = 1 := by simpa using hmem.2.2.1
    have hCD_gt : ECDSAAdd.p < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
        (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 := by
      by_contra hle; push_neg at hle
      exact hxnS1 (Finset.mem_filter.mpr ⟨hdrop.1, hxodd, hu_t, hle⟩)
    exact ⟨hx0, hxp, hu_i, hu_t, hdrop.2, htr_t, hCpos, hCeven, hxodd, hCD_gt⟩
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((50000 / 176 : ℝ) * (2 : ℝ) ^ 288 * phiF2125_R9 2 1 * rhoF2125_R8 ^ m * T0 ^ (17 / 14 : ℝ)) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S2 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper_γ : ∀ γ ∈ pathsOf allKinds m,
        ((S2.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (50000 / 176 : ℝ) * (2 : ℝ) ^ 544 * T0 ^ (17 / 14 : ℝ) * phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
      intro γ _
      set F := S2.filter (fun x => f1 x = γ)
      have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0_S2 := (Finset.mem_filter.mp hx0).1
        have hx0_S0 := (Finset.mem_filter.mp hx0_S2).1
        have hnc3 : ¬ c3Pred x0 := (Finset.mem_filter.mp hx0_S2).2
        have hpsi_le : ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) *
            psiB375 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                    ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ T0 := by
          dsimp only [c3Pred] at hnc3; linarith
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2; dsimp only [f1] at hfx0
        have hf0 := hx_facts x0 hx0_S0
        have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = .O1 :: γ := by rw [hf0.2.2.2.2.2.1, hfx0]
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        have hCD_gt : ECDSAAdd.p < (runF (2, 1) γ).1 * (runF (2, 1) γ).2 := by
          have := hf0.2.2.2.2.2.2.2.2.2; rwa [htr0, hF_eq] at this
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          t (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
            have hf := hx_facts x hxS0; exact ⟨by rw [hf.2.2.2.2.2.1, hfx], hf.2.2.2.1⟩)
          hpos.1 hpos.2 hcop
        rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
        have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
        have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
          (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf0.2.2.2.1))
        rw [htr0] at hB0
        have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
          (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
        rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
        have hcoup := coupling_lower_2125_375_R9 hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1)
        have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
          exact_mod_cast hdot0.le.trans p_lt_256.le
        have hpow544 : (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (17 / 8 : ℝ) ≤ (2 : ℝ) ^ 544 := by
          refine (Real.rpow_le_rpow (by positivity) hlinR (by norm_num)).trans_eq ?_
          rw [← Real.rpow_natCast (2 : ℝ) 256, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) 544]
          norm_num
        have hpsi_pow : (((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) *
            psiB375 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                    ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (17 / 14 : ℝ) ≤ T0 ^ (17 / 14 : ℝ) :=
          Real.rpow_le_rpow (by
            have := psiB375_pos (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1); positivity)
            hpsi_le (by norm_num)
        have hphiF_pos := phiF2125_R9_pos hC_R hD_R
        have h1 : (176 / 50000 : ℝ) ≤ phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * T0 ^ (17 / 14 : ℝ) * (2 : ℝ) ^ 544 :=
          hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_pow hphiF_pos.le) hpow544 (by positivity) (by positivity))
        have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
        have h2 : (1 : ℝ) ≤ (50000 / 176 : ℝ) * (2 : ℝ) ^ 544 * T0 ^ (17 / 14 : ℝ) * phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
          have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 50000 / 176)
          have heq1 : (50000 / 176 : ℝ) * (176 / 50000 : ℝ) = 1 := by norm_num
          have heq2 : (50000 / 176 : ℝ) * (phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * T0 ^ (17 / 14 : ℝ) * (2 : ℝ) ^ 544) =
              (50000 / 176 : ℝ) * (2 : ℝ) ^ 544 * T0 ^ (17 / 14 : ℝ) * phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
            generalize (2 : ℝ) ^ 544 = P544; ring
          rwa [heq1, heq2] at hm'
        exact hcard1.trans h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF2125_R9_pos hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF2125_R9 rhoF2125_R8 (by unfold rhoF2125_R8; norm_num) (fun _ _ hC hD => phiF2125_contract_R8 hC hD) m 2 1 (by omega) (by omega))
      (by positivity))
    refine h2.trans_eq ?_
    have hpow : (2 : ℝ) ^ 544 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 288 := by
      rw [show (544 : Nat) = 256 + 288 from rfl, pow_add]
    rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 288 = P288; ring
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((957 / 100 : ℝ) * rhoB375_R8 ^ (i - t) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
    obtain ⟨Np, hNp⟩ : ∃ Np : Nat, Np = ECDSAAdd.p := ⟨ECDSAAdd.p, rfl⟩
    let Pset : Finset (Nat × Nat) := (Finset.Icc 1 Np ×ˢ Finset.Icc 1 Np).filter (fun p => 2 ^ (256 - d) ≤ p.1 + p.2)
    let endSt : Nat → Nat × Nat := fun x =>
      let st := SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)
      (st.u, st.v)
    have hcov_end : S3 ⊆ Pset.biUnion (fun uv => S3.filter (fun x => endSt x = uv)) := by
      intro x hx
      have hxS0 := (Finset.mem_filter.mp hx).1
      have hf := hx_facts x hxS0
      have hval := SkywalkNat.iter_valid i (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) i p_pos p_odd
        (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf.2.2.1))
      have hdot := runF_runB_dot (traceKinds (SkywalkNat.init x ECDSAAdd.p) i) 0 1
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v
      rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
      have htr_i : traceKinds (SkywalkNat.init x ECDSAAdd.p) i =
          .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1) := by
        obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (by simpa using hf.2.2.2.2.2.2.2.2.1) hf.2.1
        have ha := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 (i - 1)
        rw [show 1 + (i - 1) = i by omega] at ha
        simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append] using ha
      have hCDpos := runF_pos (traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1)) (by omega : 0 < 2) (by omega : 0 < 1)
      have hF_i : runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) i) =
          runF (2, 1) (traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1)) := by
        rw [htr_i]; rfl
      have hC1 : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) i)).1 := by rw [hF_i]; exact hCDpos.1
      have hD1 : 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) i)).2 := by rw [hF_i]; exact hCDpos.2
      have hdot' : (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) i)).1 *
          (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
          (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) i)).2 *
          (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v = Np := hdot.trans hNp.symm
      have hu_le : (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ≤ Np :=
        (Nat.le_mul_of_pos_left _ hC1).trans (Nat.le_trans (Nat.le_add_right _ _) hdot'.le)
      have hv_le : (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ≤ Np :=
        (Nat.le_mul_of_pos_left _ hD1).trans (Nat.le_trans (Nat.le_add_left _ _) hdot'.le)
      have hmemP : endSt x ∈ Pset := by
        simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, endSt]
        exact ⟨⟨⟨hf.2.2.1, hu_le⟩, ⟨hval.1, hv_le⟩⟩, hf.2.2.2.2.1⟩
      exact Finset.mem_biUnion.mpr ⟨endSt x, hmemP, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hcard_end : (S3.card : ℝ) ≤ ∑ uv ∈ Pset, ((S3.filter (fun x => endSt x = uv)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov_end).trans Finset.card_biUnion_le
    set Lb : Nat := i - t
    have hper_uv : ∀ uv ∈ Pset,
        ((S3.filter (fun x => endSt x = uv)).card : ℝ) ≤
          ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * (rhoB375_R8 ^ Lb * psiB375 (uv.1 : ℝ) (uv.2 : ℝ)) := by
      intro uv huv
      have huv' : (1 ≤ uv.1 ∧ uv.1 ≤ Np) ∧ (1 ≤ uv.2 ∧ uv.2 ≤ Np) := by
        simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
        exact huv.1
      have hu1 : 0 < uv.1 := huv'.1.1
      have hv1 : 0 < uv.2 := huv'.2.1
      set Suv := S3.filter (fun x => endSt x = uv)
      let fB : Nat → List StepKind := fun x =>
        (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb).reverse
      have hfib := card_le_list_sum_fiber Suv (pathsOf allKinds Lb) fB
        (fun x _ => mem_pathsOf_all (by simp [fB, traceKinds_length]))
      have hper_γ : ∀ γ ∈ pathsOf allKinds Lb,
          ((Suv.filter (fun x => fB x = γ)).card : ℝ) ≤
            ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB375 ((runBL uv γ).1 : ℝ) ((runBL uv γ).2 : ℝ) := by
        intro γ _
        set F := Suv.filter (fun x => fB x = γ)
        have huv_pos := runBL_pos γ hu1 hv1
        have huR : (0 : ℝ) < ((runBL uv γ).1 : ℝ) := by exact_mod_cast huv_pos.1
        have hvR : (0 : ℝ) < ((runBL uv γ).2 : ℝ) := by exact_mod_cast huv_pos.2
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0F⟩ := hne
          have hx0Suv := (Finset.mem_filter.mp hx0F).1
          have hx0S3 := (Finset.mem_filter.mp hx0Suv).1
          have hx0S0 := (Finset.mem_filter.mp hx0S3).1
          have hf0 := hx_facts x0 hx0S0
          set uv_t := runBL uv γ
          have hstate_all : ∀ x ∈ F, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨uv_t.1, uv_t.2⟩ := by
            intro x hxF
            have hxSuv := (Finset.mem_filter.mp hxF).1
            have hfx : fB x = γ := (Finset.mem_filter.mp hxF).2
            have hend : endSt x = uv := (Finset.mem_filter.mp hxSuv).2
            have hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hxSuv).1).1
            have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
            have halive : ∀ j < Lb, 0 < (SkywalkNat.step^[j] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
              intro j hj; rw [← Function.iterate_add_apply]
              exact iter_alive_of_u_ne_zero _ (show j + t ≤ i by omega) (Nat.ne_of_gt hf.2.2.1)
            have hB := runB_traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb hval.1 hval.2.1 halive
            rw [← Function.iterate_add_apply, show Lb + t = i by omega] at hB
            have hend_eq : ((SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u,
                            (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v) = uv := hend
            rw [hend_eq] at hB
            have hrev : runB uv (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb) = uv_t := by
              dsimp only [uv_t]; rw [← hfx]; exact (runBL_reverse uv _).symm
            rw [hrev] at hB
            exact SkywalkNat.State.ext (congrArg Prod.fst hB).symm (congrArg Prod.snd hB).symm
          have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
          have hcop_uv : uv_t.1.Coprime uv_t.2 := by
            have hg0 := hval0.2.2.trans (canonical_coprime_p hf0.1 hf0.2.1)
            rw [hstate_all x0 hx0F] at hg0; exact hg0
          have hv_odd : uv_t.2 % 2 = 1 := by
            have ho := hval0.2.1; rw [hstate_all x0 hx0F] at ho; exact ho
          have hcardF := backward_state_fiber_card_sharp F
            (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1; ⟨hf.1, hf.2.1⟩)
            ⟨1, fun x hx => (hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).2.2.2.2.2.2.2.2.1⟩
            t uv_t.1 uv_t.2 huv_pos.1 huv_pos.2 hv_odd hcop_uv
            (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1;
              ⟨hstate_all x hx, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩)
          have hcfac : (ECDSAAdd.p : ℝ) / (2 * ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) + 1 ≤
              (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) := by
            have hB := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
              (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hf0.2.2.2.1))
            have hdot := runF_runB_dot (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t) 0 1
              (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
            rw [hB, hstate_all x0 hx0F] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
            have hCD_gt := hf0.2.2.2.2.2.2.2.2.2
            have ham : 4 * ((runF (0, 1) (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t)).1 *
                (runF (0, 1) (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t)).2) * (uv_t.1 * uv_t.2) ≤ ECDSAAdd.p * ECDSAAdd.p := by
              set a := (runF (0, 1) (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t)).1 * uv_t.1
              set b := (runF (0, 1) (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t)).2 * uv_t.2
              have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by
                have hz : ((a : Int) - (b : Int)) ^ 2 ≥ 0 := sq_nonneg _
                zify; nlinarith
              have hsum : a + b = ECDSAAdd.p := hdot
              rw [hsum, sq] at h4ab
              have hmul : 4 * ((runF (0, 1) (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t)).1 *
                  (runF (0, 1) (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t)).2) * (uv_t.1 * uv_t.2) = 4 * a * b := by
                dsimp only [a, b]; ring
              linarith
            have huv_lt : 4 * (uv_t.1 * uv_t.2) ≤ ECDSAAdd.p := by nlinarith
            have hp_le : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
            have huvR_pos : (0 : ℝ) < (uv_t.1 : ℝ) * (uv_t.2 : ℝ) := mul_pos huR hvR
            have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) := by
              rw [le_div_iff₀ huvR_pos]
              have h4r : 4 * ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) ≤ (ECDSAAdd.p : ℝ) := by exact_mod_cast huv_lt
              linarith
            have h2 : (ECDSAAdd.p : ℝ) / (2 * ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) ≤
                (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) := by
              rw [show (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) =
                  (2 : ℝ) ^ 256 / (2 * ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) by ring]
              exact div_le_div_of_nonneg_right hp_le (mul_nonneg (by norm_num) huvR_pos.le)
            linarith [show (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) +
                (1 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) =
                (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) by ring]
          have hcardF_real : (F.card : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) := by
            have hcR : (F.card : ℝ) ≤ ((ECDSAAdd.p / (2 * uv_t.1 * uv_t.2) + 1 : Nat) : ℝ) := by exact_mod_cast hcardF
            have hdiv : ((ECDSAAdd.p / (2 * uv_t.1 * uv_t.2) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) := by
              have h := Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := 2 * uv_t.1 * uv_t.2)
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
              exact h.trans_eq (by rw [mul_assoc])
            push_cast at hcR; linarith
          have hpsi_gt : T0 < (uv_t.1 : ℝ) * (uv_t.2 : ℝ) * psiB375 (uv_t.1 : ℝ) (uv_t.2 : ℝ) := by
            have h1 : c3Pred x0 := (Finset.mem_filter.mp hx0S3).2
            dsimp only [c3Pred] at h1; rwa [hstate_all x0 hx0F] at h1
          have h1le : 1 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) ≤ psiB375 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0 := by
            rw [div_le_div_iff₀ (mul_pos huR hvR) hT0]; linarith
          have hfac_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ 256 := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)
          refine hcardF_real.trans ?_
          calc (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))
              = ((3 / 4 : ℝ) * (2 : ℝ) ^ 256) * (1 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) := by ring
            _ ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ 256) * (psiB375 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0) :=
                mul_le_mul_of_nonneg_left h1le hfac_nn
            _ = ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB375 (uv_t.1 : ℝ) (uv_t.2 : ℝ) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)) hT0.le) (psiB375_pos huR hvR).le
      have hsum1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
      rw [list_sum_mul_left] at hsum1
      have htree := sum_pathsAll_B psiB375 rhoB375_R8 (by unfold rhoB375_R8; norm_num) (fun _ _ hu hv => psiB375_contract_R8 hu hv) Lb uv.1 uv.2 hu1 hv1
      rw [Prod.mk.eta, mul_comm (psiB375 (uv.1 : ℝ) (uv.2 : ℝ))] at htree
      exact hsum1.trans (mul_le_mul_of_nonneg_left htree (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)) hT0.le))
    have hsum_all := hcard_end.trans (Finset.sum_le_sum hper_uv)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    have hpow20 : 2 ^ 20 ≤ 2 ^ (256 - d) := Nat.pow_le_pow_right (by decide) (by omega)
    have htail := psiB375_tail_sum_le (2 ^ (256 - d)) Np hpow20
    have hcomb := hsum_all.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (pow_nonneg (by unfold rhoB375_R8; norm_num : (0 : ℝ) ≤ rhoB375_R8) Lb)) (by positivity))
    refine hcomb.trans_eq ?_
    push_cast; field_simp; ring
  exact hsplit.trans ((add_le_add hS2 hS3).trans_eq (by rw [mul_add]))

/-! #### Round 7 DyadicHi Evaluator (`evalBadDropTailStepR8` & `evalBadDropRangeK0ZeroR7`) -/

private theorem two_rpow_neg_div8_le (r : Nat) (hr : r < 8) :
    (2 : ℝ) ^ (-((r : ℝ) / 8)) ≤ (invPow8Num r : ℝ) / 1000000 := by
  have hcheck : ∀ k < 8, (1 : ℝ) ≤ ((invPow8Num k : ℝ) / 1000000) ^ 8 * (2 : ℝ) ^ k := by
    intro k hk; interval_cases k <;> unfold invPow8Num <;> norm_num
  apply le_rpow_of_pow_le (n := 8) (by decide) (by positivity) (by positivity)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((r : ℝ) / 8))) 8, ← Real.rpow_mul (by norm_num)]
  have heq : (-((r : ℝ) / 8)) * (8 : Nat) = -((r : Nat) : ℝ) := by push_cast; ring
  rw [heq, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact hcheck r hr

private theorem two_rpow_neg_div28_le (r : Nat) (hr : r < 28) :
    (2 : ℝ) ^ (-((r : ℝ) / 28)) ≤ (invPow28Num r : ℝ) / 1000000 := by
  have hcheck : ∀ k < 28, (1 : ℝ) ≤ ((invPow28Num k : ℝ) / 1000000) ^ 28 * (2 : ℝ) ^ k := by
    intro k hk; interval_cases k <;> unfold invPow28Num <;> norm_num
  apply le_rpow_of_pow_le (n := 28) (by decide) (by positivity) (by positivity)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((r : ℝ) / 28))) 28, ← Real.rpow_mul (by norm_num)]
  have heq : (-((r : ℝ) / 28)) * (28 : Nat) = -((r : Nat) : ℝ) := by push_cast; ring
  rw [heq, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact hcheck r hr

private theorem two_rpow_half_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1414214 / 1000000 := by
  apply le_rpow_of_pow_le (n := 2) (by decide) (by positivity) (by norm_num)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num

def d_S2facR8 : DyadicHi := DyadicHi.ofRat 50000 176
def d_phiF2125_R8_21 : DyadicHi := DyadicHi.ofRat 1784264 1000000
def d_rhoF2125_R8_R8 : DyadicHi := DyadicHi.ofRat 94403 100000
def d_S3facR8 : DyadicHi := DyadicHi.ofRat 957 100
def d_rhoB375_R8_R8 : DyadicHi := DyadicHi.ofRat 46017 100000
def d_s2BaseR8_216 : DyadicHi := (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow 216))).shift 288
def d_s2BaseR8_217 : DyadicHi := (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow 217))).shift 288

/-- Evaluate `s2 * 2^(-17*k/28) + s3 * 2^(k/2)` for `T0 = 2^(-k/2)`. -/
def evalTailCandR8 (s2 s3 : DyadicHi) (k : Int) : DyadicHi :=
  let n2 : Int := 17 * k
  let q2 : Int := n2.ediv 28
  let r2 : Nat := (n2.emod 28).toNat
  let t2 := (s2.mul (DyadicHi.ofRat (invPow28Num r2) 1000000)).shift (-q2)
  let q3 : Int := k.ediv 2
  let r3 : Nat := (k.emod 2).toNat
  let f3 := if r3 = 0 then DyadicHi.one else DyadicHi.ofRat 1414214 1000000
  let t3 := (s3.mul f3).shift q3
  t2.add t3

def evalBadDropTailStepR8 (m i d : Nat) : DyadicHi :=
  if 1 + m < i ∧ d ≤ 236 then
    let s2 := if m = 216 then d_s2BaseR8_216 else if m = 217 then d_s2BaseR8_217 else (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow m))).shift 288
    let md : Nat := 13 * (256 - d)
    let qd : Int := (md / 8 : Nat)
    let rd : Nat := md % 8
    let s3 := ((d_S3facR8.mul (d_rhoB375_R8_R8.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num rd) 1000000)).shift (-qd)
    let l2 : Int := (bitLen s2.m : Int) + s2.e
    let l3 : Int := (bitLen s3.m : Int) + s3.e
    let k0 : Int := (28 * (l2 - l3)) / 31
    dyMin (dyMin (evalTailCandR8 s2 s3 (k0 - 1)) (evalTailCandR8 s2 s3 k0))
          (dyMin (evalTailCandR8 s2 s3 (k0 + 1)) (evalTailCandR8 s2 s3 (k0 + 2)))
  else DyadicHi.one

theorem evalTailCandR8_sound (m i d g : Nat) (k : Int)
    (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalTailCandR8
        (if m = 216 then d_s2BaseR8_216 else if m = 217 then d_s2BaseR8_217 else (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow m))).shift 288)
        (((d_S3facR8.mul (d_rhoB375_R8_R8.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num ((13 * (256 - d)) % 8)) 1000000)).shift (-((13 * (256 - d) / 8 : Nat) : Int)))
        k).toReal * (2 : ℝ) ^ 256 := by
  set T0 : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hT0 : 0 < T0 := Real.rpow_pos_of_pos (by norm_num) _
  have hb := badDrop_k0_zero_gtS1_card_R8 m i d g T0 hm hd hT0
  have hm_lt : m < 4096 := by omega
  have hmb_lt : i - (1 + m) < 4096 := by omega
  have hs2_eq : (if m = 216 then d_s2BaseR8_216 else if m = 217 then d_s2BaseR8_217 else (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow m))).shift 288) =
      (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow m))).shift 288 := by
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rfl
  rw [hs2_eq]
  set s2 := (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow m))).shift 288
  set md : Nat := 13 * (256 - d)
  set qd : Int := ((md / 8 : Nat) : Int)
  set rd : Nat := md % 8
  set s3 := ((d_S3facR8.mul (d_rhoB375_R8_R8.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num rd) 1000000)).shift (-qd)
  have hs2_le : (50000 / 176 : ℝ) * (2 : ℝ) ^ 288 * phiF2125_R9 2 1 * rhoF2125_R8 ^ m ≤ s2.toReal := by
    have hK : (50000 / 176 : ℝ) ≤ d_S2facR8.toReal := DyadicHi.ofRat_sound 50000 176 (by decide)
    have hf : phiF2125_R9 2 1 ≤ d_phiF2125_R8_21.toReal := phiF2125_R9_21_le.trans (DyadicHi.ofRat_sound 1784264 1000000 (by decide))
    have hr : rhoF2125_R8 ≤ d_rhoF2125_R8_R8.toReal := (le_of_eq (by unfold rhoF2125_R8; norm_num)).trans (DyadicHi.ofRat_sound 94403 100000 (by decide))
    have hr_nn : (0 : ℝ) ≤ rhoF2125_R8 := by unfold rhoF2125_R8; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hr m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1 := (mul_le_mul hf hp (pow_nonneg hr_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2 := (mul_le_mul hK h1 (mul_nonneg (phiF2125_R9_pos (by norm_num) (by norm_num)).le (pow_nonneg hr_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (50000 / 176 : ℝ) * (2 : ℝ) ^ 288 * phiF2125_R9 2 1 * rhoF2125_R8 ^ m =
        ((50000 / 176 : ℝ) * (phiF2125_R9 2 1 * rhoF2125_R8 ^ m)) * (2 : ℝ) ^ (288 : Int) := by
      rw [show (288 : Int) = ((288 : Nat) : Int) from rfl, zpow_natCast]
      generalize (2 : ℝ) ^ 288 = P288; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ 288)
  have hs3_le : (957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) ≤ s3.toReal := by
    have hC : (957 / 100 : ℝ) ≤ d_S3facR8.toReal := DyadicHi.ofRat_sound 957 100 (by decide)
    have hr : rhoB375_R8 ≤ d_rhoB375_R8_R8.toReal := (le_of_eq (by unfold rhoB375_R8; norm_num)).trans (DyadicHi.ofRat_sound 46017 100000 (by decide))
    have hr_nn : (0 : ℝ) ≤ rhoB375_R8 := by unfold rhoB375_R8; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hr (i - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have h1 := (mul_le_mul hC hp (pow_nonneg hr_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrd_lt : rd < 8 := Nat.mod_lt _ (by decide)
    have hpow8 := (two_rpow_neg_div8_le rd hrd_lt).trans (DyadicHi.ofRat_sound (invPow8Num rd) 1000000 (by decide))
    have h2 := (mul_le_mul h1 hpow8 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hdiv_eq : 1 / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) = (2 : ℝ) ^ (-((rd : ℝ) / 8)) * (2 : ℝ) ^ (-qd) := by
      have hdm : md = 8 * (md / 8) + rd := (Nat.div_add_mod md 8).symm
      rw [← Real.rpow_natCast (2 : ℝ) (256 - d), ← Real.rpow_mul (by norm_num), one_div,
          ← Real.rpow_neg (by norm_num), ← Real.rpow_intCast (2 : ℝ) (-qd), ← Real.rpow_add (by norm_num)]
      congr 1
      have hdmR : (md : ℝ) = 8 * ((md / 8 : Nat) : ℝ) + (rd : ℝ) := by exact_mod_cast hdm
      have hmdR : (md : ℝ) = 13 * ((256 - d : Nat) : ℝ) := by dsimp only [md]; push_cast; ring
      have hqdR : (qd : ℝ) = ((md / 8 : Nat) : ℝ) := by dsimp only [qd]; norm_cast
      rw [Int.cast_neg, hqdR]; linarith
    have hrew : (957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) =
        ((957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) * (2 : ℝ) ^ (-((rd : ℝ) / 8))) * (2 : ℝ) ^ (-qd) := by
      rw [div_eq_mul_one_div, hdiv_eq]; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ (-qd))
  -- Now bound T0^(17/14) = 2^(-17*k/28) and 1/T0 = 2^(k/2):
  set n2 : Int := 17 * k
  set q2 : Int := n2.ediv 28
  set r2 : Nat := (n2.emod 28).toNat
  have hr2_nn : 0 ≤ n2.emod 28 := Int.emod_nonneg n2 (by decide)
  have hr2_lt : r2 < 28 := by
    have hlt : n2.emod 28 < 28 := Int.emod_lt_of_pos n2 (by decide)
    omega
  have hn2_eq : (n2 : ℝ) = 28 * (q2 : ℝ) + (r2 : ℝ) := by
    have he := Int.mul_ediv_add_emod n2 28
    have hr2c : (r2 : Int) = n2.emod 28 := Int.toNat_of_nonneg hr2_nn
    have he' : 28 * q2 + (r2 : Int) = n2 := by dsimp only [q2]; rw [hr2c]; exact he
    exact_mod_cast he'.symm
  have hT2_eq : T0 ^ (17 / 14 : ℝ) = (2 : ℝ) ^ (-((r2 : ℝ) / 28)) * (2 : ℝ) ^ (-q2) := by
    dsimp only [T0]
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_intCast (2 : ℝ) (-q2), ← Real.rpow_add (by norm_num)]
    congr 1
    have hn2k : (n2 : ℝ) = 17 * (k : ℝ) := by dsimp only [n2]; push_cast; ring
    push_cast; linarith
  have hT2_le : (50000 / 176 : ℝ) * (2 : ℝ) ^ 288 * phiF2125_R9 2 1 * rhoF2125_R8 ^ m * T0 ^ (17 / 14 : ℝ) ≤
      ((s2.mul (DyadicHi.ofRat (invPow28Num r2) 1000000)).shift (-q2)).toReal := by
    have hp28 := (two_rpow_neg_div28_le r2 hr2_lt).trans (DyadicHi.ofRat_sound (invPow28Num r2) 1000000 (by decide))
    have hm1 := (mul_le_mul hs2_le hp28 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    rw [hT2_eq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ (-q2))
  set q3 : Int := k.ediv 2
  set r3 : Nat := (k.emod 2).toNat
  have hr3_nn : 0 ≤ k.emod 2 := Int.emod_nonneg k (by decide)
  have hr3_lt : r3 < 2 := by
    have hlt : k.emod 2 < 2 := Int.emod_lt_of_pos k (by decide)
    omega
  have hk_eq : (k : ℝ) = 2 * (q3 : ℝ) + (r3 : ℝ) := by
    have he := Int.mul_ediv_add_emod k 2
    have hr3c : (r3 : Int) = k.emod 2 := Int.toNat_of_nonneg hr3_nn
    have he' : 2 * q3 + (r3 : Int) = k := by dsimp only [q3]; rw [hr3c]; exact he
    exact_mod_cast he'.symm
  have hT3_eq : 1 / T0 = (2 : ℝ) ^ ((r3 : ℝ) / 2) * (2 : ℝ) ^ q3 := by
    dsimp only [T0]
    rw [one_div, ← Real.rpow_neg (by norm_num), ← Real.rpow_intCast (2 : ℝ) q3, ← Real.rpow_add (by norm_num)]
    congr 1; linarith
  set f3 := if r3 = 0 then DyadicHi.one else DyadicHi.ofRat 1414214 1000000
  have hf3_le : (2 : ℝ) ^ ((r3 : ℝ) / 2) ≤ f3.toReal := by
    dsimp only [f3]
    by_cases h0 : r3 = 0
    · rw [if_pos h0, h0]; simp [DyadicHi.toReal_one]
    · have h1 : r3 = 1 := by omega
      rw [if_neg h0, h1]; push_cast
      exact two_rpow_half_le.trans (DyadicHi.ofRat_sound 1414214 1000000 (by decide))
  have hT3_le : (957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) ≤
      ((s3.mul f3).shift q3).toReal := by
    have hm1 := (mul_le_mul hs3_le hf3_le (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) =
        ((957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ ((r3 : ℝ) / 2)) * (2 : ℝ) ^ q3 := by
      rw [show (957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) =
          ((957 / 100 : ℝ) * rhoB375_R8 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ)) * (1 / T0) by ring, hT3_eq]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ q3)
  have hsum : _ ≤ (evalTailCandR8 s2 s3 k).toReal := (add_le_add hT2_le hT3_le).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalBadDropTailStepR8_sound (m i d g : Nat) (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (evalBadDropTailStepR8 m i d).toReal * (2 : ℝ) ^ 256 := by
  unfold evalBadDropTailStepR8
  rw [if_pos ⟨hm, hd⟩]
  dsimp only
  have hdiv : ∀ a b : DyadicHi,
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ a.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ b.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (dyMin a b).toReal * (2 : ℝ) ^ 256 := fun a b ha hb => by
    unfold dyMin; split_ifs <;> assumption
  exact hdiv _ _
    (hdiv _ _ (evalTailCandR8_sound m i d g _ hm hi hd) (evalTailCandR8_sound m i d g _ hm hi hd))
    (hdiv _ _ (evalTailCandR8_sound m i d g _ hm hi hd) (evalTailCandR8_sound m i d g _ hm hi hd))




/-! #### Part C: `psiG4 = (123/200) * psiG04` (`muG4_R9 = 5093/10000`) Left-Half `BadDrop` Tightening -/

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

def evalBadDropStepK0ZeroT1_G4 (i d t g : Nat) : DyadicHi :=
  let c : DyadicHi := d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩
  let k := min (i - 1 - g) (2 * d)
  let d1 := ((c.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))
  let d2 := if i + d + t ≤ 255 then DyadicHi.zero else
    (DyadicHi.ofRat 29 37).shift ((2 * d : Int) - 256 + (t : Int))
  d1.add d2

def evalBadDropStepK0ZeroU1_G4 (i d g : Nat) : DyadicHi :=
  let k := min (i - 1 - g) (2 * d)
  let d1 := ((d_psiG4_21.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))
  let d2 := (DyadicHi.ofRat 29 37).shift ((2 * d : Int) - 256)
  d1.add d2

def evalBadDropStepK0ZeroG4 (S : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  let g := dropGap S pw i d
  let dd := max d 1
  let u := evalBadDropStepK0ZeroU1_G4 i dd g
  if i + dd ≤ 255 then
    let sp := evalBadDropStepK0ZeroT1_G4 i dd (min 32 (255 - (i + dd))) g
    if DyadicHi.le u sp then u else sp
  else u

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


theorem badDrop_k0_zero_bound_G4 (i d t g : Nat) (hi1 : 1 ≤ i) (hd : d ≤ 255) (hg : g + 1 ≤ i) (hd1 : 1 ≤ d) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) := by
  set S0 := BadDrop_k0 i d g 0
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1)
  let c1Pred : Nat → Prop := fun x =>
    let γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) i
    2 ^ t * ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) ≤ ECDSAAdd.p
  set D1 := S0.filter c1Pred
  set D2 := S0.filter (fun x => ¬ c1Pred x)
  have hsplit : (S0.card : ℝ) ≤ (D1.card : ℝ) + (D2.card : ℝ) := by
    have hsub : S0 ⊆ D1 ∪ D2 := fun x hx => by
      by_cases h : c1Pred x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htr_fact : ∀ x ∈ S0, traceKinds (SkywalkNat.init x ECDSAAdd.p) i = .O1 :: f1 x ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
    intro x hx
    have hxD := (Finset.mem_filter.mp hx).1
    obtain ⟨_, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (Finset.mem_filter.mp hx).2.2.1 hxp
    have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 (i - 1)
    rw [show 1 + (i - 1) = i by omega, htr1] at h1
    exact ⟨by simpa only [List.replicate_zero, List.nil_append, List.cons_append] using h1, badDrop_alive i d hd hxD⟩
  -- Shared geometric facts on a nonempty fiber `F ⊆ S0` with `f1 x = γ`
  have hgeom : ∀ (γ : List StepKind), γ.length = i - 1 → ∀ x0 ∈ S0, f1 x0 = γ →
      min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d ∧
      (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ 2 ^ (i + d) := by
    intro γ hγl x0 hx0 hfx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    have htf := htr_fact x0 hx0
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = .O1 :: γ := by rw [htf.1, hfx0]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt htf.2))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
    rw [hF_eq] at hdot0
    have hdotR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have hmin : min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
        (by exact_mod_cast htf.2) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
      refine h.trans_eq ?_
      rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
      field_simp
    have hmin_nat : min (runF (2, 1) γ).1 (runF (2, 1) γ).2 ≤ 2 ^ d := by
      have : ((min (runF (2, 1) γ).1 (runF (2, 1) γ).2 : Nat) : ℝ) ≤ (2 : ℝ) ^ d := by simpa only [Nat.cast_min] using hmin
      exact_mod_cast this
    have hmax_nat : max (runF (2, 1) γ).1 (runF (2, 1) γ).2 ≤ 2 ^ i := by
      have h := runF_max_le γ 2 1
      rw [hγl, show max 2 1 = 2 by decide, ← pow_succ, Nat.sub_add_cancel hi1] at h; exact h
    have hprod : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 ≤ 2 ^ (i + d) := by
      have hm : (runF (2, 1) γ).1 * (runF (2, 1) γ).2 = min (runF (2, 1) γ).1 (runF (2, 1) γ).2 * max (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        rcases le_total (runF (2, 1) γ).1 (runF (2, 1) γ).2 with h | h <;> simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, mul_comm]
      rw [hm, pow_add, mul_comm (2 ^ i) (2 ^ d)]
      exact Nat.mul_le_mul hmin_nat hmax_nat
    exact ⟨hmin, hprod⟩
  -- Bound D1
  have hD1 : (D1.card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) := by
    have hfib := card_le_list_sum_fiber D1 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    set fac : ℝ := 1 + 1 / (2 : ℝ) ^ t
    have hfac_pos : 0 < fac := by dsimp [fac]; positivity
    have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
        ((D1.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (2 : ℝ) ^ 256 * fac *
            (if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) := by
      intro γ hγ
      set F := D1.filter (fun x => f1 x = γ)
      have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
      have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0S0 := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
        have hsE : eSuf g γ := by
          rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
        rw [if_pos hsE]
        obtain ⟨hmin, hprod⟩ := hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0
        have hCD_le : 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) ≤ ECDSAAdd.p := by
          dsimp only [c1Pred] at hc1_0; rwa [(htr_fact x0 hx0S0).1, hfx0] at hc1_0
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
          i (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
          hpos.1 hpos.2 hcop
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        rw [hF_eq] at hcF
        have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
            fac * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
              (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
            simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
          have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
          have hCDR : (2 : ℝ) ^ t * (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) ≤ (ECDSAAdd.p : ℝ) := by
            exact_mod_cast hCD_le
          have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) * ((ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hCDR
          have h5 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t := by positivity
          have h6 := mul_le_mul_of_nonneg_left h3 h5
          dsimp only [fac]; push_cast
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) +
                1 / (2 : ℝ) ^ t * ((2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by ring
          rw [h4]; linarith
        have hcardR : (F.card : ℝ) ≤ fac * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          (Nat.cast_le.mpr hcF).trans hdiv
        have hfm : fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 =
            1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) := by
          unfold fMinInv; rw [if_pos hmin]
        rw [hfm]
        refine hcardR.trans_eq ?_; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2
        split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1
    have hbox := sum_fMinInv_suffix_box_G4 ((2 : ℝ) ^ d) (i - 1) g (2 * d) 2 1 (by omega) (by norm_num) (by norm_num)
      (by have h21 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
          push_cast; linarith)
      (by push_cast; exact one_le_pow₀ (by norm_num))
      (by rw [← pow_mul, mul_comm d 2]; push_cast
          have := pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * d); nlinarith)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hbox (by positivity))
    refine h2.trans_eq ?_
    rw [sqrt_two_pow_eq d]; simp only [Nat.cast_ofNat, Nat.cast_one, one_div_pow]; ring
  -- Bound D2
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else (29 / 37 : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxS0 := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hprod := (hgeom (f1 x) (traceKinds_length _ _) x hxS0 rfl).2
        have hle255 : 2 ^ t * 2 ^ (i + d) ≤ 2 ^ 255 := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hp255 := p_gt_255
        apply hnc1; dsimp only [c1Pred]; rw [(htr_fact x hxS0).1]
        change 2 ^ t * ((runF (2, 1) (f1 x)).1 * (runF (2, 1) (f1 x)).2) ≤ ECDSAAdd.p
        exact (Nat.mul_le_mul_left (2 ^ t) hprod).trans (hle255.trans hp255.le)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
      have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
          ((D2.filter (fun x => f1 x = γ)).card : ℝ) ≤
            (2 : ℝ) ^ t * (if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
        intro γ hγ
        set F := D2.filter (fun x => f1 x = γ)
        have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0S0 := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
          have hmin := (hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0).1
          have hCD_gt : ECDSAAdd.p < 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) := by
            dsimp only [c1Pred] at hnc1; rw [(htr_fact x0 hx0S0).1, hfx0] at hnc1
            change ¬ 2 ^ t * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) ≤ ECDSAAdd.p at hnc1; omega
          have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
          have hcF := forward_prefix_fiber_card F
            (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1).1)
            i (.O1 :: γ)
            (fun x hx => by
              have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
              have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
            hpos.1 hpos.2 hcop
          have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
          rw [hF_eq] at hcF
          have hq : ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) < 2 ^ t :=
            (Nat.div_lt_iff_lt_mul (Nat.mul_pos hpos.1 hpos.2)).mpr hCD_gt
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by
            have : F.card ≤ 2 ^ t := by omega
            exact_mod_cast this
          rw [if_pos hmin, mul_one]; exact hc1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left] at h1
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1
      have hc := cntMin_21 ((2 : ℝ) ^ d) h2le (i - 1)
      unfold cntMin at hc
      have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      rw [h2d] at hc
      exact (h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring)
  exact hsplit.trans (add_le_add hD1 hD2)


theorem badDrop_k0_zero_bound_u_G4 (i d g : Nat) (hi1 : 1 ≤ i) (hd : d ≤ 255) (hg : g + 1 ≤ i) (hd1 : 1 ≤ d) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) +
      (29 / 37 : ℝ) * (2 : ℝ) ^ (2 * d) := by
  set S0 := BadDrop_k0 i d g 0
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (i - 1)
  have htr_fact : ∀ x ∈ S0, traceKinds (SkywalkNat.init x ECDSAAdd.p) i = .O1 :: f1 x ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
    intro x hx
    have hxD := (Finset.mem_filter.mp hx).1
    obtain ⟨_, hxp⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hxD).1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (Finset.mem_filter.mp hx).2.2.1 hxp
    have h1 := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 (i - 1)
    rw [show 1 + (i - 1) = i by omega, htr1] at h1
    exact ⟨by simpa only [List.replicate_zero, List.nil_append, List.cons_append] using h1, badDrop_alive i d hd hxD⟩
  have hgeom : ∀ (γ : List StepKind), γ.length = i - 1 → ∀ x0 ∈ S0, f1 x0 = γ →
      min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d := by
    intro γ _ x0 hx0 hfx0
    have hx0D := (Finset.mem_filter.mp hx0).1
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    have htf := htr_fact x0 hx0
    have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i = .O1 :: γ := by rw [htf.1, hfx0]
    have hval0 := SkywalkNat.iter_valid i (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
    have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) i p_pos p_odd
      (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt htf.2))
    rw [htr0] at hB0
    have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
      (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v
    rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
    have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
    rw [hF_eq] at hdot0
    have hdotR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
      exact_mod_cast hdot0.le.trans p_lt_256.le
    have hsumR : (2 : ℝ) ^ (256 - d) ≤ ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[i] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hx0D).2
    have h := min_le_of_dot (by exact_mod_cast hpos.1) (by exact_mod_cast hpos.2)
      (by exact_mod_cast htf.2) (by exact_mod_cast hval0.1) (by positivity) hsumR hdotR
    refine h.trans_eq ?_
    rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ d * (2 : ℝ) ^ (256 - d) by rw [← pow_add, show d + (256 - d) = 256 by omega]]
    field_simp
  have hfib := card_le_list_sum_fiber S0 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
  have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
      ((S0.filter (fun x => f1 x = γ)).card : ℝ) ≤
        (2 : ℝ) ^ 256 * (if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) +
        (if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
    intro γ hγ
    set F := S0.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0S0 := (Finset.mem_filter.mp hx0).1
      have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
      have hsE : eSuf g γ := by
        rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
      have hmin := hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0
      rw [if_pos hsE, if_pos hmin]
      have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
      have hcF := forward_prefix_fiber_card F
        (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
        i (.O1 :: γ)
        (fun x hx => by
          have hxS0 := (Finset.mem_filter.mp hx).1
          have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
        hpos.1 hpos.2 hcop
      have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
      rw [hF_eq] at hcF
      have hdiv : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) + 1 : Nat) : ℝ) ≤
          (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) + 1 := by
        have h1 : ((ECDSAAdd.p / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) : Nat) : ℝ) ≤
            (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) := by
          simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := (runF (2, 1) γ).1 * (runF (2, 1) γ).2))
        have h3 : (ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) ≤
            (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) (by positivity)
        push_cast; linarith
      have hfm : fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 =
          1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) := by unfold fMinInv; rw [if_pos hmin]
      rw [hfm]
      exact ((Nat.cast_le.mpr hcF).trans hdiv).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2
      have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ 256 * (if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) := by split_ifs <;> positivity
      have hnn2 : (0 : ℝ) ≤ (if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by split_ifs <;> positivity
      linarith
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_add_real, list_sum_mul_left] at h1
  have hbox := sum_fMinInv_suffix_box_G4 ((2 : ℝ) ^ d) (i - 1) g (2 * d) 2 1 (by omega) (by norm_num) (by norm_num)
    (by have h21 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1; push_cast; linarith)
    (by push_cast; exact one_le_pow₀ (by norm_num))
    (by rw [← pow_mul, mul_comm d 2]; push_cast; have := pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * d); nlinarith)
  have ht1 : (2 : ℝ) ^ 256 * ((pathsOf allKinds (i - 1)).map (fun γ => if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0)).sum ≤
      (2 : ℝ) ^ 256 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) := by
    refine (mul_le_mul_of_nonneg_left hbox (by positivity)).trans_eq ?_
    rw [sqrt_two_pow_eq d]; simp only [Nat.cast_ofNat, Nat.cast_one, one_div_pow]; ring
  have ht2 : ((pathsOf allKinds (i - 1)).map (fun γ => if min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0)).sum ≤
      (29 / 37 : ℝ) * (2 : ℝ) ^ (2 * d) := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1
    have hc := cntMin_21 ((2 : ℝ) ^ d) h2le (i - 1)
    unfold cntMin at hc
    have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
    rw [h2d] at hc; exact hc
  exact h1.trans (add_le_add ht1 ht2)


theorem evalBadDropStepK0ZeroT1_G4_sound (i d t g : Nat) (hi1 : 1 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : g + 1 ≤ i) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤ (evalBadDropStepK0ZeroT1_G4 i d t g).toReal * (2 : ℝ) ^ 256 := by
  have hb := badDrop_k0_zero_bound_G4 i d t g hi1 hd hg hd1
  have hmu0 : 0 < muG4_R9 := by unfold muG4_R9; norm_num
  have hpsi_le : psiG4 2 1 ≤ d_psiG4_21.toReal :=
    psiG4_21_le.trans (DyadicHi.ofRat_sound 689137 1000000 (by decide))
  have hpsi_nn : 0 ≤ psiG4 2 1 := psiG4_nonneg (C := 2) (D := 1) (by norm_num) (by norm_num)
  have hph : Real.sqrt 2 ^ d ≤ (d_powHalfHi d).toReal := (sqrt_two_pow_le_powHalfHi d).trans (d_powHalfHi_sound d)
  have hmuD : muG4_R9 ≤ d_muG4_R9.toReal := (le_of_eq (by unfold muG4_R9; norm_num)).trans (DyadicHi.ofRat_sound 50917 100000 (by decide))
  set k := min (i - 1 - g) (2 * d)
  have hp : muG4_R9 ^ k ≤ (d_muG4_R9.pow k).toReal :=
    (pow_le_pow_left₀ hmu0.le hmuD k).trans (DyadicHi.pow_sound _ k (by omega))
  have hfac_eq : (1 + 1 / (2 : ℝ) ^ t) = (⟨2 ^ t + 1, -(t : Int)⟩ : DyadicHi).toReal := by
    unfold DyadicHi.toReal; push_cast; rw [zpow_neg, zpow_natCast]; field_simp
  have hc : psiG4 2 1 * (1 + 1 / (2 : ℝ) ^ t) ≤ (d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩).toReal := by
    rw [hfac_eq]
    exact (mul_le_mul_of_nonneg_right hpsi_le (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h1 := (mul_le_mul hc hph (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have hrew : (1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g =
      (psiG4 2 1 * (1 + 1 / (2 : ℝ) ^ t) * Real.sqrt 2 ^ d * muG4_R9 ^ k) *
        (2 : ℝ) ^ ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)) := by
    unfold phM; dsimp only [k]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_natCast, zpow_natCast, zpow_natCast, one_div_pow]
    field_simp
  have hd1 : (1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g ≤
      ((((d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩).mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift
        ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))).toReal := by
    rw [hrew]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hd2 : (if i + d + t ≤ 255 then (0 : ℝ) else (29 / 37 : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) ≤
      (if i + d + t ≤ 255 then DyadicHi.zero else (DyadicHi.ofRat 29 37).shift ((2 * d : Int) - 256 + (t : Int))).toReal * (2 : ℝ) ^ 256 := by
    split_ifs
    · simp [DyadicHi.toReal_zero]
    · have hn := DyadicHi.ofRat_sound 29 37 (by decide)
      have hrew2 : (29 / 37 : ℝ) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d) =
          (((29 : Nat) : ℝ) / ((37 : Nat) : ℝ)) * (2 : ℝ) ^ ((2 * d : Int) - 256 + (t : Int)) * (2 : ℝ) ^ 256 := by
        have he : ((2 * d : Int) - 256 + (t : Int)) = ((2 * d + t : Nat) : Int) - ((256 : Nat) : Int) := by push_cast; omega
        rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; push_cast; field_simp; ring
      rw [hrew2]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn (by positivity)).trans (DyadicHi.shift_sound _ _)) (by positivity)
  have htot := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hd1 (by positivity)) hd2)
  have hsum := DyadicHi.add_sound
    ((((d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩).mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift
      ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)))
    (if i + d + t ≤ 255 then DyadicHi.zero else (DyadicHi.ofRat 29 37).shift ((2 * d : Int) - 256 + (t : Int)))
  have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  unfold evalBadDropStepK0ZeroT1_G4; dsimp only [k] at htot hmul ⊢; linarith


theorem evalBadDropStepK0ZeroU1_G4_sound (i d g : Nat) (hi1 : 1 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : g + 1 ≤ i) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤ (evalBadDropStepK0ZeroU1_G4 i d g).toReal * (2 : ℝ) ^ 256 := by
  have hb := badDrop_k0_zero_bound_u_G4 i d g hi1 hd hg hd1
  have hmu0 : 0 < muG4_R9 := by unfold muG4_R9; norm_num
  have hpsi_le : psiG4 2 1 ≤ d_psiG4_21.toReal :=
    psiG4_21_le.trans (DyadicHi.ofRat_sound 689137 1000000 (by decide))
  have hph : Real.sqrt 2 ^ d ≤ (d_powHalfHi d).toReal := (sqrt_two_pow_le_powHalfHi d).trans (d_powHalfHi_sound d)
  have hmuD : muG4_R9 ≤ d_muG4_R9.toReal := (le_of_eq (by unfold muG4_R9; norm_num)).trans (DyadicHi.ofRat_sound 50917 100000 (by decide))
  set k := min (i - 1 - g) (2 * d)
  have hp : muG4_R9 ^ k ≤ (d_muG4_R9.pow k).toReal :=
    (pow_le_pow_left₀ hmu0.le hmuD k).trans (DyadicHi.pow_sound _ k (by omega))
  have h1 := (mul_le_mul hpsi_le hph (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have hrew : ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g =
      (psiG4 2 1 * Real.sqrt 2 ^ d * muG4_R9 ^ k) *
        (2 : ℝ) ^ ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)) := by
    unfold phM; dsimp only [k]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_natCast, zpow_natCast, zpow_natCast, one_div_pow]
    field_simp
  have hd1 : ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g ≤
      (((d_psiG4_21.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift
        ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))).toReal := by
    rw [hrew]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hd2 : (29 / 37 : ℝ) * (2 : ℝ) ^ (2 * d) ≤
      ((DyadicHi.ofRat 29 37).shift ((2 * d : Int) - 256)).toReal * (2 : ℝ) ^ 256 := by
    have hn := DyadicHi.ofRat_sound 29 37 (by decide)
    have hrew2 : (29 / 37 : ℝ) * (2 : ℝ) ^ (2 * d) =
        (((29 : Nat) : ℝ) / ((37 : Nat) : ℝ)) * (2 : ℝ) ^ ((2 * d : Int) - 256) * (2 : ℝ) ^ 256 := by
      have he : ((2 * d : Int) - 256) = ((2 * d : Nat) : Int) - ((256 : Nat) : Int) := by push_cast; omega
      rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; push_cast; field_simp
    rw [hrew2]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn (by positivity)).trans (DyadicHi.shift_sound _ _)) (by positivity)
  have htot := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hd1 (by positivity)) hd2)
  have hsum := DyadicHi.add_sound
    (((d_psiG4_21.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift
      ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)))
    ((DyadicHi.ofRat 29 37).shift ((2 * d : Int) - 256))
  have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  unfold evalBadDropStepK0ZeroU1_G4; dsimp only [k] at htot hmul ⊢; linarith


theorem evalBadDropStepK0ZeroG4_sound (S : Nat) (pw : Nat → Nat) (i d : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096)
    (hd : d ≤ 255) :
    ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) ≤ (evalBadDropStepK0ZeroG4 S pw i d).toReal * (2 : ℝ) ^ 256 := by
  have hspec := dropGap_spec S pw i d
  have hg : dropGap S pw i d + 1 ≤ i := by
    rcases hspec with h0 | h
    · rw [h0]; omega
    · have := h.2.1; omega
  have hsub := badDrop_k0_zero_mono (i := i) (g := dropGap S pw i d) (le_max_left d 1)
  have hc : ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) ≤
      ((BadDrop_k0 i (max d 1) (dropGap S pw i d) 0).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  unfold evalBadDropStepK0ZeroG4; dsimp only
  split_ifs
  · exact hc.trans (evalBadDropStepK0ZeroU1_G4_sound i (max d 1) _ (by omega) hi_lt (by omega) (by omega) hg)
  · exact hc.trans (evalBadDropStepK0ZeroT1_G4_sound i (max d 1) _ _ (by omega) hi_lt (by omega) (by omega) hg)
  · exact hc.trans (evalBadDropStepK0ZeroU1_G4_sound i (max d 1) _ (by omega) hi_lt (by omega) (by omega) hg)


/-! #### Combined Round 8 Step & Range Evaluators (`evalBadDropRangeK0ZeroR8`) -/

def evalBadDropStepK0ZeroR8 (S m : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  let old := dyMin (evalBadDropStepK0ZeroR6 S m pw i d) (evalBadDropStepK0ZeroG4 S pw i d)
  if 1 + m < i ∧ d ≤ 236 then
    dyMin old (evalBadDropTailStepR8 m i d)
  else old

theorem evalBadDropStepK0ZeroR8_sound (S m : Nat) (pw : Nat → Nat) (i d : Nat)
    (hi : 2 ≤ i) (hiS : i ≤ 512) (hd : d ≤ 255) :
    (if 1 + m < i then ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ)
     else ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ)) ≤
      (evalBadDropStepK0ZeroR8 S m pw i d).toReal * (2 : ℝ) ^ 256 := by
  have hold6 := evalBadDropStepK0ZeroR6_sound S m pw i d hi hiS hd
  have holdG4 := evalBadDropStepK0ZeroG4_sound S pw i d hi (by omega) hd
  have hsdiff : ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ) ≤
      ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hdy : ∀ {x : ℝ} {a b : DyadicHi}, x ≤ a.toReal * (2 : ℝ) ^ 256 → x ≤ b.toReal * (2 : ℝ) ^ 256 →
      x ≤ (dyMin a b).toReal * (2 : ℝ) ^ 256 := fun ha hb => by
    unfold dyMin; split_ifs <;> assumption
  have hmin_old :
      (if 1 + m < i then ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ)
       else ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ)) ≤
      (dyMin (evalBadDropStepK0ZeroR6 S m pw i d) (evalBadDropStepK0ZeroG4 S pw i d)).toReal * (2 : ℝ) ^ 256 :=
    hdy hold6 (by by_cases h1 : 1 + m < i <;> [rw [if_pos h1]; rw [if_neg h1]] <;> [exact hsdiff.trans holdG4; exact holdG4])
  unfold evalBadDropStepK0ZeroR8
  dsimp only
  by_cases h1 : 1 + m < i
  · rw [if_pos h1] at hmin_old ⊢
    by_cases h2 : d ≤ 236
    · rw [if_pos ⟨h1, h2⟩]
      exact hdy hmin_old (evalBadDropTailStepR8_sound m i d (dropGap S pw i d) h1 hiS h2)
    · rw [if_neg (fun h => h2 h.2)]
      exact hmin_old
  · rw [if_neg h1] at hmin_old ⊢
    rw [if_neg (fun h => h1 h.1)]
    exact hmin_old

def evalBadDropRangeK0ZeroR8 (S m : Nat) (pw : Nat → Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let prev := evalBadDropRangeK0ZeroR8 S m pw n
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      prev.add (evalBadDropStepK0ZeroR8 S m pw n (257 - pw n))
    else prev

end
end ShorECDLP.Entrant.SkywalkTail485
