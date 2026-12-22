import ShorECDLP.Submission.Entrant.SkyMathR6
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

/-! ### 17. Round 7: Fractional-Exponent Super-Eigenfunctions (`F375/psiB54` & `F2125/B375`) -/

/-! #### Elementary AM-GM and `rpow` helpers -/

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

/-! #### Part A: `a = 15/4` (`F375 / psiB54`) for `BadS_k0(440, 0)` -/

def P_F375 (C D : ℝ) : ℝ :=
  34262836324610393368868118261400793626726891520 * D ^ 36 + 4574007487937586243024869886896779757378826680664064 * C * D ^ 35 + 185629498567354594786069232080891777732886070620141387776 * C ^ 2 * D ^ 34 + 4349609350258801561910846069663721371323556988733636883775488 * C ^ 3 * D ^ 33 +
  17429788521698235040356068342939778003794756682468513303658233856 * C ^ 4 * D ^ 32 + 250806943124774443696571644660515403835078948680051718692591483486208 * C ^ 5 * D ^ 31 + 427781349089234225132315391673336250676259011055485718070956499469860864 * C ^ 6 * D ^ 30 + 758203921150032632480959529755431047969015567220583913965216929384700575744 * C ^ 7 * D ^ 29 +
  467216679590394351354144461088111937439656161128994322780855579168636028321792 * C ^ 8 * D ^ 28 + 160115169094328724108393230635925231448996762688511686591353547924455526366183424 * C ^ 9 * D ^ 27 + 28589249363213106552654108044973587863549580021227793239249815699020494595046768640 * C ^ 10 * D ^ 26 + 2416602178768679109816666292427926998057402990701624485178642649258335481946733281280 * C ^ 11 * D ^ 25 +
  117019334579783533807027586427168555440730096782918930212037119504816597179776666435584 * C ^ 12 * D ^ 24 + 2877861143534820459619850853358351291717249568132057685619298622854325138423951982067712 * C ^ 13 * D ^ 23 + 40894234949434070725300849732849433257639333815811497601590471911326660643063955500040192 * C ^ 14 * D ^ 22 + 329725486979024835759696860202594054316770994614300109921970997110721842645984127639093248 * C ^ 15 * D ^ 21 +
  1508274977061337984713735532809152964926620156839142567813977580645387515563170483633389568 * C ^ 16 * D ^ 20 + 3952296013982266758634781316167830368955019358243099374477985011123566817449712968882192384 * C ^ 17 * D ^ 19 + 5845862500924420610273750160173115340056642160116180092533054241318769451527997159362265088 * C ^ 18 * D ^ 18 + 4934384724003865436740461777657355709355554526788470597407022528283394204545058317946322944 * C ^ 19 * D ^ 17 +
  2191498732860706404790672336362128540656445683228748512553760215358017057734291651951591424 * C ^ 20 * D ^ 16 + 518566437775598177234319703105893269608727116393156796539510010228309917097058451492700160 * C ^ 21 * D ^ 15 + 69153695527999530622063715411521272194437214913150726668286299077296773558437515842551808 * C ^ 22 * D ^ 14 + 5132443382012860855993955823146879311761637996663619663425419280795129873892306615009280 * C ^ 23 * D ^ 13 +
  214824725388568119780549542471373560576619932113835016495472072391633950850153657139200 * C ^ 24 * D ^ 12 + 4882211017645534243712866014522905886697184168786507738145999417118187346714075070464 * C ^ 25 * D ^ 11 + 58879123223547424432853222313218430327155167599136844038795164666692755356230090752 * C ^ 26 * D ^ 10 + 376680994617978817030943586022878628808290198281595405099200130373320627663667200 * C ^ 27 * D ^ 9 +
  1229238698664351925637194969192915534314873259279845280306957762369440421249024 * C ^ 28 * D ^ 8 + 2126959642430375853067502935670942889158114602136650061031414536448591790080 * C ^ 29 * D ^ 7 + 1853384964248782719024275203543345567815796376648260874225948089596772352 * C ^ 30 * D ^ 6 + 840468823742850996313121477600393173052900523524273942590325830713344 * C ^ 31 * D ^ 5 +
  191278350241978920361734689894680553514608273713040045329937858560 * C ^ 32 * D ^ 4 + 21132975203882904487627375264489078151206681163613315975348224 * C ^ 33 * D ^ 3 + 1150816599177070129970110587088773160148325664849146150912 * C ^ 34 * D ^ 2 + 26149844204794378446029046057215440333680452550262784 * C ^ 35 * D +
  199889507568967285873193523257133599451800141824 * C ^ 36

noncomputable def phiF375 (C D : ℝ) : ℝ :=
  P_F375 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) * DR_B6 C D * Q_F C D)

def phiFr375 (C D : ℝ) : ℝ :=
  P_F375 C D / (10000000 * C ^ 2 * D ^ 2 * DR_B6 C D * Q_F C D)

def rhoF375 : ℝ := 4628 / 10000

namespace HPoly

def pF375n : List Nat := [34262836324610393368868118261400793626726891520, 4574007487937586243024869886896779757378826680664064, 185629498567354594786069232080891777732886070620141387776, 4349609350258801561910846069663721371323556988733636883775488, 17429788521698235040356068342939778003794756682468513303658233856, 250806943124774443696571644660515403835078948680051718692591483486208, 427781349089234225132315391673336250676259011055485718070956499469860864, 758203921150032632480959529755431047969015567220583913965216929384700575744, 467216679590394351354144461088111937439656161128994322780855579168636028321792, 160115169094328724108393230635925231448996762688511686591353547924455526366183424, 28589249363213106552654108044973587863549580021227793239249815699020494595046768640, 2416602178768679109816666292427926998057402990701624485178642649258335481946733281280, 117019334579783533807027586427168555440730096782918930212037119504816597179776666435584, 2877861143534820459619850853358351291717249568132057685619298622854325138423951982067712, 40894234949434070725300849732849433257639333815811497601590471911326660643063955500040192, 329725486979024835759696860202594054316770994614300109921970997110721842645984127639093248, 1508274977061337984713735532809152964926620156839142567813977580645387515563170483633389568, 3952296013982266758634781316167830368955019358243099374477985011123566817449712968882192384, 5845862500924420610273750160173115340056642160116180092533054241318769451527997159362265088, 4934384724003865436740461777657355709355554526788470597407022528283394204545058317946322944, 2191498732860706404790672336362128540656445683228748512553760215358017057734291651951591424, 518566437775598177234319703105893269608727116393156796539510010228309917097058451492700160, 69153695527999530622063715411521272194437214913150726668286299077296773558437515842551808, 5132443382012860855993955823146879311761637996663619663425419280795129873892306615009280, 214824725388568119780549542471373560576619932113835016495472072391633950850153657139200, 4882211017645534243712866014522905886697184168786507738145999417118187346714075070464, 58879123223547424432853222313218430327155167599136844038795164666692755356230090752, 376680994617978817030943586022878628808290198281595405099200130373320627663667200, 1229238698664351925637194969192915534314873259279845280306957762369440421249024, 2126959642430375853067502935670942889158114602136650061031414536448591790080, 1853384964248782719024275203543345567815796376648260874225948089596772352, 840468823742850996313121477600393173052900523524273942590325830713344, 191278350241978920361734689894680553514608273713040045329937858560, 21132975203882904487627375264489078151206681163613315975348224, 1150816599177070129970110587088773160148325664849146150912, 26149844204794378446029046057215440333680452550262784, 199889507568967285873193523257133599451800141824]
def bpF375 : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def bpF375l : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def nE375n : List Nat := [1562500, 7953125, 15997500, 15952350, 7906056, 1560837]
def nO0a375n : List Nat := [10041, 8550, 625]
def nO0b375n : List Nat := [1562500, 8218750, 16635000, 16465900, 8047396, 1562838]
def nO1a375n : List Nat := [625, 8550, 10041]
def nO1b375n : List Nat := [1562838, 8047396, 16465900, 16635000, 8218750, 1562500]

set_option maxRecDepth 100000 in
theorem evalH_pF375n (X Y : ℝ) : evalH (pF375n.map Int.ofNat) X Y = P_F375 X Y := by
  simp only [pF375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F375; push_cast; ring

theorem evalH_qF375 (X Y : ℝ) : evalH [39, 3390, 227] X Y = 227 * X ^ 2 + 3390 * X * Y + 39 * Y ^ 2 := by
  simp [evalH]; ring

theorem evalH_tE375 (X Y : ℝ) : evalH [25, 21] X Y = 21 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_tO0a375 (X Y : ℝ) : evalH [71, 25] X Y = 25 * X + 71 * Y := by simp [evalH]; ring
theorem evalH_tO0b375 (X Y : ℝ) : evalH [25, 19] X Y = 19 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_tO1a375 (X Y : ℝ) : evalH [25, 71] X Y = 71 * X + 25 * Y := by simp [evalH]; ring
theorem evalH_tO1b375 (X Y : ℝ) : evalH [19, 25] X Y = 25 * X + 19 * Y := by simp [evalH]; ring

theorem evalH_nE375 (C D : ℝ) : evalH (nE375n.map Int.ofNat) C D =
    3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4 := by
  simp only [nE375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO0a375 (C D : ℝ) : evalH (nO0a375n.map Int.ofNat) C D =
    (25 * C + 71 * D) ^ 2 + 5000 * D * (C + D) := by
  simp only [nO0a375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO0b375 (C D : ℝ) : evalH (nO0b375n.map Int.ofNat) C D =
    3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4 := by
  simp only [nO0b375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO1a375 (C D : ℝ) : evalH (nO1a375n.map Int.ofNat) C D =
    (71 * C + 25 * D) ^ 2 + 5000 * C * (C + D) := by
  simp only [nO1a375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO1b375 (C D : ℝ) : evalH (nO1b375n.map Int.ofNat) C D =
    3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4 := by
  simp only [nO1b375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

def e375Den : List Fac :=
  [⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[25, 21], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩]
def o0_375Den : List Fac :=
  [⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[71, 25], 1, 0, 0, 1, 1⟩, ⟨[25, 19], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]
def o1_375Den : List Fac :=
  [⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[25, 71], 1, 0, 0, 1, 1⟩, ⟨[19, 25], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]

def cF375A : FPoly := [(11570000000, [⟨pF375n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 6⟩] ++ e375Den ++ o0_375Den ++ o1_375Den)]
def cF375B : FPoly := [
  (70711, [⟨pF375n, 2, 0, 0, 1, 1⟩, ⟨nE375n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ o0_375Den ++ o1_375Den),
  (500, [⟨pF375n, 2, 0, 1, 1, 1⟩, ⟨nO0a375n, 1, 0, 0, 1, 1⟩, ⟨nO0b375n, 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e375Den ++ o1_375Den),
  (500, [⟨pF375n, 0, 2, 1, 1, 1⟩, ⟨nO1a375n, 1, 0, 0, 1, 1⟩, ⟨nO1b375n, 1, 0, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e375Den ++ o0_375Den)]

set_option maxRecDepth 100000 in
theorem cF375_ident (C D : ℝ) : fEvR cF375A C D - fEvR cF375B C D =
    (11570000000 : ℝ) * P_F375 C D * (C + D) ^ 6 *
      ((2 * C + D) * (21 * C + 25 * D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
      ((3 * C + D) * (25 * C + 71 * D) * (19 * C + 25 * D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
      ((C + 3 * D) * (71 * C + 25 * D) * (25 * C + 19 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
    - (70711 * P_F375 (2 * C) D * (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4) * (C + D) ^ 3 *
        DR_B6 C D * Q_F C D *
        ((3 * C + D) * (25 * C + 71 * D) * (19 * C + 25 * D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
        ((C + 3 * D) * (71 * C + 25 * D) * (25 * C + 19 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 500 * P_F375 (2 * C) (C + D) * ((25 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) *
        (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4) * D ^ 2 *
        DR_B6 C D * Q_F C D *
        ((2 * C + D) * (21 * C + 25 * D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((C + 3 * D) * (71 * C + 25 * D) * (25 * C + 19 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 500 * P_F375 (2 * D) (C + D) * ((71 * C + 25 * D) ^ 2 + 5000 * C * (C + D)) *
        (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4) * C ^ 2 *
        DR_B6 C D * Q_F C D *
        ((2 * C + D) * (21 * C + 25 * D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((3 * C + D) * (25 * C + 71 * D) * (19 * C + 25 * D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))) := by
  simp only [cF375A, cF375B, e375Den, o0_375Den, o1_375Den, fEvR, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF375n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc,
    evalH_tE375, evalH_tO0a375, evalH_tO0b375, evalH_tO1a375, evalH_tO1b375,
    evalH_nE375, evalH_nO0a375, evalH_nO0b375, evalH_nO1a375, evalH_nO1b375]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF375_cert : checkPiecesF cF375A cF375B 152 3315 ((0, 1) :: bpF375) = true := by decide +kernel

def loF375A : FPoly := [(1, [⟨pF375n, 1, 0, 0, 1, 1⟩])]
def loF375B : FPoly := [(10000, [⟨[39, 3390, 227], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF375_ident (C D : ℝ) : fEvR loF375A C D - fEvR loF375B C D =
    P_F375 C D - 10000 * (227 * C ^ 2 + 3390 * C * D + 39 * D ^ 2) * DR_B6 C D * Q_F C D := by
  simp only [loF375A, loF375B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF375n, evalH_qFn3, evalH_qF375]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF375_cert : checkPiecesF loF375A loF375B 36 752 ((0, 1) :: bpF375l) = true := by decide +kernel
end HPoly

theorem phiFr375_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ phiFr375 C D := by
  have := DR_B6_pos hC hD; unfold phiFr375 P_F375 Q_F; positivity

theorem phiF375_eq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF375 C D = (1 / (Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ))) * phiFr375 C D := by
  unfold phiF375 phiFr375
  have := DR_B6_pos hC hD; have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < (C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  field_simp

theorem phiF375_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF375 (2 * C) D + phiF375 (2 * C) (C + D) + phiF375 (2 * D) (C + D) ≤ rhoF375 * phiF375 C D := by
  set S0 : ℝ := Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) with hS0def
  have hS0 : 0 < S0 := mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.rpow_pos_of_pos (by positivity) _)
  have hE : phiF375 (2 * C) D ≤ (1 / S0) *
      ((70711 / 100000 : ℝ) * ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4) /
        (62500 * (2 * C + D) * (21 * C + 25 * D) * (C + D) ^ 3)) * phiFr375 (2 * C) D) := by
    rw [phiF375_eq (by positivity) hD]
    have hrat : 1 / (Real.sqrt (2 * C * D) * (2 * C + D) ^ (3 / 4 : ℝ)) =
        (1 / S0) * ((1 / Real.sqrt 2) * ((C + D) / (2 * C + D)) ^ (3 / 4 : ℝ)) := by
      rw [hS0def, Real.div_rpow (by positivity) (by positivity)]
      have hsq : Real.sqrt (2 * C * D) = Real.sqrt 2 * Real.sqrt (C * D) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      rw [hsq]
      have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2 : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
      have h3 : 0 < (C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have h4 : 0 < (2 * C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      field_simp
    have h34 := rpow_three_quarter_amgm (a := C + D) (b := 2 * C + D) (T := 21 * C + 25 * D) (U := 25 * (C + D))
      (by positivity) (by positivity) (by positivity) (by positivity)
    have h34' : ((C + D) / (2 * C + D)) ^ (3 / 4 : ℝ) ≤
        (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4) /
        (62500 * (2 * C + D) * (21 * C + 25 * D) * (C + D) ^ 3) :=
      h34.trans_eq (by ring)
    have hm := mul_le_mul rpow_two_neg_half_le h34' (Real.rpow_nonneg (by positivity) _) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (phiFr375_nonneg (by positivity) hD)) (by positivity)
  have hO0 : phiF375 (2 * C) (C + D) ≤ (1 / S0) *
      ((((25 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (25 * C + 71 * D) * (C + D))) *
       ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4) /
        (62500 * (3 * C + D) * (19 * C + 25 * D) * (C + D) ^ 3)) * phiFr375 (2 * C) (C + D)) := by
    rw [phiF375_eq (by positivity) (by positivity)]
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
        ((25 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (25 * C + 71 * D) * (C + D)) :=
      (sqrt_half_ratio_amgm100 (a := D) (b := C + D) (T := 25 * C + 71 * D) hD (by positivity) (by positivity)).trans_eq (by ring)
    have hb := rpow_three_quarter_amgm (a := C + D) (b := 3 * C + D) (T := 19 * C + 25 * D) (U := 25 * (C + D))
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hb' : ((C + D) / (3 * C + D)) ^ (3 / 4 : ℝ) ≤
        (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4) /
        (62500 * (3 * C + D) * (19 * C + 25 * D) * (C + D) ^ 3) :=
      hb.trans_eq (by ring)
    have hm := mul_le_mul ha hb' (Real.rpow_nonneg (by positivity) _) (by positivity)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (phiFr375_nonneg (by positivity) (by positivity))) (by positivity)
  have hO1 : phiF375 (2 * D) (C + D) ≤ (1 / S0) *
      ((((71 * C + 25 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 25 * D) * (C + D))) *
       ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4) /
        (62500 * (C + 3 * D) * (25 * C + 19 * D) * (C + D) ^ 3)) * phiFr375 (2 * D) (C + D)) := by
    rw [phiF375_eq (by positivity) (by positivity)]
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
        ((71 * C + 25 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 25 * D) * (C + D)) :=
      (sqrt_half_ratio_amgm100 (a := C) (b := C + D) (T := 71 * C + 25 * D) hC (by positivity) (by positivity)).trans_eq (by ring)
    have hb := rpow_three_quarter_amgm (a := C + D) (b := C + 3 * D) (T := 25 * C + 19 * D) (U := 25 * (C + D))
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hb' : ((C + D) / (C + 3 * D)) ^ (3 / 4 : ℝ) ≤
        (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4) /
        (62500 * (C + 3 * D) * (25 * C + 19 * D) * (C + D) ^ 3) :=
      hb.trans_eq (by ring)
    have hm := mul_le_mul ha hb' (Real.rpow_nonneg (by positivity) _) (by positivity)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (phiFr375_nonneg (by positivity) (by positivity))) (by positivity)
  have hrat_con :
      (70711 / 100000 : ℝ) * ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4) /
        (62500 * (2 * C + D) * (21 * C + 25 * D) * (C + D) ^ 3)) * phiFr375 (2 * C) D +
      (((25 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (25 * C + 71 * D) * (C + D))) *
       ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4) /
        (62500 * (3 * C + D) * (19 * C + 25 * D) * (C + D) ^ 3)) * phiFr375 (2 * C) (C + D) +
      (((71 * C + 25 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 25 * D) * (C + D))) *
       ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4) /
        (62500 * (C + 3 * D) * (25 * C + 19 * D) * (C + D) ^ 3)) * phiFr375 (2 * D) (C + D) ≤
      rhoF375 * phiFr375 C D := by
    have h := HPoly.le_of_piecesF HPoly.cF375A HPoly.cF375B 152 3315 HPoly.bpF375 1 HPoly.cF375_cert (by decide) C D hC hD
    have h2 : 0 ≤ HPoly.fEvR HPoly.cF375A C D - HPoly.fEvR HPoly.cF375B C D := by linarith
    rw [HPoly.cF375_ident] at h2
    unfold phiFr375 rhoF375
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
    set M := (25000000000 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 6 * d0 * q0 *
        ((2 * C + D) * (21 * C + 25 * D) * dE * qe) *
        ((3 * C + D) * (25 * C + 71 * D) * (19 * C + 25 * D) * dO0 * qo0) *
        ((C + 3 * D) * (71 * C + 25 * D) * (25 * C + 19 * D) * dO1 * qo1) with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((4628 / 10000 : ℝ) * (P_F375 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((70711 / 100000 : ℝ) * ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4) /
          (62500 * (2 * C + D) * (21 * C + 25 * D) * (C + D) ^ 3)) * (P_F375 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (((25 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (25 * C + 71 * D) * (C + D))) *
          ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4) /
           (62500 * (3 * C + D) * (19 * C + 25 * D) * (C + D) ^ 3)) * (P_F375 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (((71 * C + 25 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 25 * D) * (C + D))) *
          ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4) /
           (62500 * (C + 3 * D) * (25 * C + 19 * D) * (C + D) ^ 3)) * (P_F375 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((4628 / 10000 : ℝ) * (P_F375 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((70711 / 100000 : ℝ) * ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4) /
          (62500 * (2 * C + D) * (21 * C + 25 * D) * (C + D) ^ 3)) * (P_F375 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (((25 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) / (200 * (25 * C + 71 * D) * (C + D))) *
          ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4) /
           (62500 * (3 * C + D) * (19 * C + 25 * D) * (C + D) ^ 3)) * (P_F375 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (((71 * C + 25 * D) ^ 2 + 5000 * C * (C + D)) / (200 * (71 * C + 25 * D) * (C + D))) *
          ((3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4) /
           (62500 * (C + 3 * D) * (25 * C + 19 * D) * (C + D) ^ 3)) * (P_F375 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) =
        (11570000000 : ℝ) * P_F375 C D * (C + D) ^ 6 *
          ((2 * C + D) * (21 * C + 25 * D) * dE * qe) *
          ((3 * C + D) * (25 * C + 71 * D) * (19 * C + 25 * D) * dO0 * qo0) *
          ((C + 3 * D) * (71 * C + 25 * D) * (25 * C + 19 * D) * dO1 * qo1)
        - (70711 * P_F375 (2 * C) D * (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (2 * C + D) * (21 * C + 25 * D) ^ 4) * (C + D) ^ 3 *
            d0 * q0 *
            ((3 * C + D) * (25 * C + 71 * D) * (19 * C + 25 * D) * dO0 * qo0) *
            ((C + 3 * D) * (71 * C + 25 * D) * (25 * C + 19 * D) * dO1 * qo1)
          + 500 * P_F375 (2 * C) (C + D) * ((25 * C + 71 * D) ^ 2 + 5000 * D * (C + D)) *
            (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (3 * C + D) * (19 * C + 25 * D) ^ 4) * D ^ 2 *
            d0 * q0 *
            ((2 * C + D) * (21 * C + 25 * D) * dE * qe) *
            ((C + 3 * D) * (71 * C + 25 * D) * (25 * C + 19 * D) * dO1 * qo1)
          + 500 * P_F375 (2 * D) (C + D) * ((71 * C + 25 * D) ^ 2 + 5000 * C * (C + D)) *
            (3 * (25 : ℝ) ^ 4 * (C + D) ^ 5 + (C + 3 * D) * (25 * C + 19 * D) ^ 4) * C ^ 2 *
            d0 * q0 *
            ((2 * C + D) * (21 * C + 25 * D) * dE * qe) *
            ((3 * C + D) * (25 * C + 71 * D) * (19 * C + 25 * D) * dO0 * qo0)) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [phiF375_eq hC hD]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / S0)
  linarith

theorem phiF375_lowerQ {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((227 * C ^ 2 + 3390 * C * D + 39 * D ^ 2) / 1000) /
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) ≤ phiF375 C D := by
  unfold phiF375
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < (C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) * DR_B6 C D * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F375 C D - 10000 * (227 * C ^ 2 + 3390 * C * D + 39 * D ^ 2) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF375A HPoly.loF375B 36 752 HPoly.bpF375l 1 HPoly.loF375_cert (by decide) C D hC hD
    have hid := HPoly.loF375_ident C D; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) := by positivity
  have hid : (227 * C ^ 2 + 3390 * C * D + 39 * D ^ 2) / 1000 *
      (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ) * DR_B6 C D * Q_F C D) =
      (10000 * (227 * C ^ 2 + 3390 * C * D + 39 * D ^ 2) * DR_B6 C D * Q_F C D) *
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem phiF375_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF375 C D := by
  have hl := phiF375_lowerQ hC hD
  have hs : 0 < Real.sqrt (C * D) := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < (C + D) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hpos : 0 < ((227 * C ^ 2 + 3390 * C * D + 39 * D ^ 2) / 1000) /
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) := by positivity
  exact lt_of_lt_of_le hpos hl

theorem phiF375_21_le : phiF375 2 1 ≤ (697078 / 1000000 : ℝ) := by
  have h108 : (3223709 / 1000000 : ℝ) ≤ Real.sqrt (2 * 1) * (2 + 1 : ℝ) ^ (3 / 4 : ℝ) := by
    apply le_rpow_of_pow_le (n := 4) (by decide) (by norm_num) (by positivity)
    rw [mul_pow, show (Real.sqrt (2 * 1)) ^ 4 = (Real.sqrt (2 * 1) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num), ← Real.rpow_natCast ((2 + 1 : ℝ) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]
    norm_num
  have h1 : phiF375 2 1 ≤ P_F375 2 1 / (10000000 * 2 ^ 2 * 1 ^ 2 * (3223709 / 1000000 : ℝ) * DR_B6 2 1 * Q_F 2 1) := by
    unfold phiF375
    have hQ : 0 < Q_F 2 1 := by unfold Q_F; positivity
    have hR := DR_B6_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    have hP : 0 ≤ P_F375 2 1 := by unfold P_F375; positivity
    have hrew1 : 10000000 * 2 ^ 2 * 1 ^ 2 * Real.sqrt (2 * 1) * (2 + 1 : ℝ) ^ (3 / 4 : ℝ) * DR_B6 2 1 * Q_F 2 1 =
        (10000000 * 2 ^ 2 * 1 ^ 2 * DR_B6 2 1 * Q_F 2 1) * (Real.sqrt (2 * 1) * (2 + 1 : ℝ) ^ (3 / 4 : ℝ)) := by ring
    have hrew2 : 10000000 * 2 ^ 2 * 1 ^ 2 * (3223709 / 1000000 : ℝ) * DR_B6 2 1 * Q_F 2 1 =
        (10000000 * 2 ^ 2 * 1 ^ 2 * DR_B6 2 1 * Q_F 2 1) * (3223709 / 1000000 : ℝ) := by ring
    rw [hrew1, hrew2]
    apply div_le_div_of_nonneg_left hP (by positivity)
    exact mul_le_mul_of_nonneg_left h108 (by positivity)
  refine h1.trans ?_
  unfold P_F375 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

/-! #### Coupling 1 (`F375 / psiB54`, `K1 = 9 / 4 = 2.25`) -/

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

theorem coupling_lower_375_54 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (9 / 4 : ℝ) ≤ phiF375 C D * ((u * v) * psiB54 u v) ^ (5 / 4 : ℝ) * (C * u + D * v) ^ (15 / 4 : ℝ) := by
  have hf := phiF375_lowerQ hC hD
  have hb0 : (38 * u + 10 * v) / (10 * (u * v * (u + v) ^ 2)) ≤ (u * v) * psiB54 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB54_lower2 hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1; field_simp
  have hb := Real.rpow_le_rpow (by positivity) hb0 (by norm_num : (0 : ℝ) ≤ 5 / 4)
  have hfb := mul_le_mul hf hb (by positivity) (phiF375_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : (0 : ℝ) ≤ (C * u + D * v) ^ (15 / 4 : ℝ)))
  set x : ℝ := C / D with hxdef
  set y : ℝ := u / v with hydef
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hxy : 0 < x * y := by positivity
  -- Reduce to dimensionless (x, y) via homogeneity!
  have hhom : ((227 * C ^ 2 + 3390 * C * D + 39 * D ^ 2) / 1000) /
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) *
      ((38 * u + 10 * v) / (10 * (u * v * (u + v) ^ 2))) ^ (5 / 4 : ℝ) * (C * u + D * v) ^ (15 / 4 : ℝ) =
      ((227 * x ^ 2 + 3390 * x + 39) / 1000) * (x * y + 1) ^ (15 / 4 : ℝ) /
      (x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ)) := by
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
    have h3 : ((38 * (y * v) + 10 * v) / (10 * (y * v * v * (y * v + v) ^ 2))) ^ (5 / 4 : ℝ) =
        (((38 * y + 10) / 10) / (y * (y + 1) ^ 2)) ^ (5 / 4 : ℝ) * v ^ (-(15 / 4 : ℝ)) := by
      have hid : (38 * (y * v) + 10 * v) / (10 * (y * v * v * (y * v + v) ^ 2)) =
          (((38 * y + 10) / 10) / (y * (y + 1) ^ 2)) * (v ^ 3)⁻¹ := by field_simp
      rw [hid, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_natCast v 3, ← Real.rpow_mul hv.le, ← Real.rpow_neg hv.le]
      norm_num
    have h4 : (((38 * y + 10) / 10) / (y * (y + 1) ^ 2)) ^ (5 / 4 : ℝ) =
        1 / (y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ)) := by
      have hid : ((38 * y + 10) / 10) / (y * (y + 1) ^ 2) = 1 / (y * ((y + 1) ^ 2 / ((38 * y + 10) / 10))) := by field_simp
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
    have hpoly : 227 * (x * D) ^ 2 + 3390 * (x * D) * D + 39 * D ^ 2 = (227 * x ^ 2 + 3390 * x + 39) * D ^ 2 := by ring
    rw [hpoly]
    have hneD : D ^ (23 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have hneX : x ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hneY : y ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hneX1 : (x + 1) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hneY1 : ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc ((227 * x ^ 2 + 3390 * x + 39) * D ^ 2 / 1000) /
          ((x * D) ^ 2 * D ^ 2 * (x ^ (1 / 2 : ℝ) * D) * ((x + 1) ^ (3 / 4 : ℝ) * D ^ (3 / 4 : ℝ))) *
          (1 / (y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ)) * v ^ (-(15 / 4 : ℝ))) *
          ((x * y + 1) ^ (15 / 4 : ℝ) * D ^ (15 / 4 : ℝ) * v ^ (15 / 4 : ℝ))
        = ((227 * x ^ 2 + 3390 * x + 39) / 1000) * (x * y + 1) ^ (15 / 4 : ℝ) * (D ^ (15 / 4 : ℝ) * D ^ 2) *
          (v ^ (-(15 / 4 : ℝ)) * v ^ (15 / 4 : ℝ)) /
          ((x ^ 2 * x ^ (1 / 2 : ℝ)) * (D ^ 2 * D ^ 2 * D * D ^ (3 / 4 : ℝ)) * (x + 1) ^ (3 / 4 : ℝ) *
           y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ)) := by ring
      _ = _ := by rw [hDpow, hD2, hvpow, hxpow]; field_simp
  rw [hhom, le_div_iff₀ (by positivity)]
  -- 4-quadrant split: x ≤ 1 vs 1 ≤ x, y ≤ 1 vs 1 ≤ y
  have hy_le1 (hy1 : y ≤ 1) : ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≤ 1 := by
    have hle : (y + 1) ^ 2 / ((38 * y + 10) / 10) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans_eq (Real.one_rpow _)
  have hy_ge1 (hy1 : 1 ≤ y) : ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≤
      (188506 / 1000000 : ℝ) * y ^ (5 / 4 : ℝ) + (607723 / 1000000 : ℝ) * y ^ (1 / 4 : ℝ) := by
    set t : ℝ := 1 / y
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one hy]; exact hy1
    have hfrac : (y + 1) ^ 2 / ((38 * y + 10) / 10) ≤ y * ((1 - t) * (5 / 19 : ℝ) + t * (5 / 6 : ℝ)) := by
      dsimp only [t]
      have hid : y * ((1 - 1 / y) * (5 / 19 : ℝ) + 1 / y * (5 / 6 : ℝ)) = (5 / 19 : ℝ) * y + 65 / 114 := by field_simp; ring
      rw [hid, div_le_iff₀ (by positivity)]; nlinarith
    have hcv := rpow_convex_seg (r := 5 / 4) (a := 5 / 19) (b := 5 / 6) (t := t)
      (by norm_num) (by norm_num) (by norm_num) ht0 ht1
    have ha5 : (5 / 19 : ℝ) ^ (5 / 4 : ℝ) ≤ 188506 / 1000000 := by
      apply le_rpow_of_pow_le (n := 4) (by decide) (by positivity) (by norm_num)
      rw [← Real.rpow_natCast ((5 / 19 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    have hb5 : (5 / 6 : ℝ) ^ (5 / 4 : ℝ) ≤ 796229 / 1000000 := by
      apply le_rpow_of_pow_le (n := 4) (by decide) (by positivity) (by norm_num)
      rw [← Real.rpow_natCast ((5 / 6 : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
    have hlin : ((1 - t) * (5 / 19 : ℝ) + t * (5 / 6 : ℝ)) ^ (5 / 4 : ℝ) ≤
        (188506 / 1000000 : ℝ) + (607723 / 1000000 : ℝ) * t := by nlinarith
    have hpow : ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≤
        y ^ (5 / 4 : ℝ) * ((188506 / 1000000 : ℝ) + (607723 / 1000000 : ℝ) * t) :=
      (Real.rpow_le_rpow (by positivity) hfrac (by norm_num : (0 : ℝ) ≤ 5 / 4)).trans
        (by rw [Real.mul_rpow hy.le (by nlinarith)]; exact mul_le_mul_of_nonneg_left hlin (by positivity))
    refine hpow.trans_eq ?_
    dsimp only [t]
    rw [mul_add, mul_left_comm (y ^ (5 / 4 : ℝ)) (607723 / 1000000 : ℝ),
        show y ^ (5 / 4 : ℝ) * (1 / y) = y ^ (1 / 4 : ℝ) by
          rw [show (1 / y) = y⁻¹ from one_div y, ← Real.rpow_neg_one, ← Real.rpow_add hy]; norm_num]
    ring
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
  have hamC := amgm_15_4_c hxy
  have hxyA : (x * y) ^ (5 / 4 : ℝ) = x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) := Real.mul_rpow hx.le hy.le
  have hxyB : (x * y) ^ (5 / 2 : ℝ) = x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ) := Real.mul_rpow hx.le hy.le
  have hxyC : (x * y) ^ (3 / 2 : ℝ) = x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := Real.mul_rpow hx.le hy.le
  rw [hxyA] at hamA; rw [hxyB] at hamB; rw [hxyC] at hamC
  by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1
  · -- Quad 1: x ≤ 1, y ≤ 1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≤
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
    have hpoly : (9 / 4 : ℝ) * (x ^ (5 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (9 / 4 : ℝ)) ≤
        (1088002 / 100000 : ℝ) * ((227 * x ^ 2 + 3390 * x + 39) / 1000) := by nlinarith
    have hmul := mul_le_mul hpoly hamA (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  · -- Quad 2: x ≤ 1, 1 ≤ y
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≤
        ((188506 / 1000000 : ℝ) * (1 + (3 / 4 : ℝ) * x)) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) +
        ((607723 / 1000000 : ℝ) * (x + (3 / 4 : ℝ) * x ^ 2)) * (x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy25 : y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) = y ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hy15 : y ^ (5 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hx25 : x * x ^ (3 / 2 : ℝ) = x ^ (5 / 2 : ℝ) := by
        calc x * x ^ (3 / 2 : ℝ) = x ^ (1 : ℝ) * x ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + 3 / 2) := (Real.rpow_add hx _ _).symm
          _ = x ^ (5 / 2 : ℝ) := by congr 1; norm_num
      have hx35 : x ^ 2 * x ^ (3 / 2 : ℝ) = x ^ (5 / 2 : ℝ) * x := by
        calc x ^ 2 * x ^ (3 / 2 : ℝ) = x ^ ((2 : Nat) : ℝ) * x ^ (3 / 2 : ℝ) := by rw [Real.rpow_natCast]
          _ = x ^ ((2 : ℝ) + 3 / 2) := by push_cast; exact (Real.rpow_add hx _ _).symm
          _ = x ^ ((5 / 2 : ℝ) + 1) := by congr 1; norm_num
          _ = x ^ (5 / 2 : ℝ) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
          _ = x ^ (5 / 2 : ℝ) * x := by rw [Real.rpow_one]
      symm
      calc 188506 / 1000000 * (1 + 3 / 4 * x) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) +
            607723 / 1000000 * (x + 3 / 4 * x ^ 2) * (x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ))
          = 188506 / 1000000 * (1 + 3 / 4 * x) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) +
            607723 / 1000000 * ((x * x ^ (3 / 2 : ℝ)) + 3 / 4 * (x ^ 2 * x ^ (3 / 2 : ℝ))) * y ^ (3 / 2 : ℝ) := by ring
        _ = x ^ (5 / 2 : ℝ) * (1 + 3 / 4 * x) *
              (y ^ (5 / 4 : ℝ) * (188506 / 1000000 * y ^ (5 / 4 : ℝ) + 607723 / 1000000 * y ^ (1 / 4 : ℝ))) := by
            rw [hx25, hx35, ← hy25, ← hy15]; ring
    have hB : x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ) ≤ (100000 / 1088002 : ℝ) * (x * y + 1) ^ (15 / 4 : ℝ) := by linarith
    have hC' : x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) ≤ (100000 / 1247583 : ℝ) * (x * y + 1) ^ (15 / 4 : ℝ) := by linarith
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (188506 / 1000000 : ℝ) * (1 + (3 / 4 : ℝ) * x)))
      (mul_le_mul_of_nonneg_left hC' (by positivity : 0 ≤ (607723 / 1000000 : ℝ) * (x + (3 / 4 : ℝ) * x ^ 2)))
    have hpoly : (9 / 4 : ℝ) * ((188506 / 1000000 : ℝ) * (1 + (3 / 4 : ℝ) * x) * (100000 / 1088002 : ℝ) +
        (607723 / 1000000 : ℝ) * (x + (3 / 4 : ℝ) * x ^ 2) * (100000 / 1247583 : ℝ)) ≤
        (227 * x ^ 2 + 3390 * x + 39) / 1000 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (15 / 4 : ℝ))
    have h94 := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 9 / 4)
    linarith
  · -- Quad 3: 1 ≤ x, y ≤ 1
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≤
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
    have hpoly : (9 / 4 : ℝ) * (x ^ 2 + (3 / 4 : ℝ) * x) ≤
        (1088002 / 100000 : ℝ) * ((227 * x ^ 2 + 3390 * x + 39) / 1000) := by nlinarith
    have hmul := mul_le_mul hpoly hamA (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  · -- Quad 4: 1 ≤ x, 1 ≤ y
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) * ((y + 1) ^ 2 / ((38 * y + 10) / 10)) ^ (5 / 4 : ℝ) ≤
        ((188506 / 1000000 : ℝ) * (x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)))) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) +
        ((607723 / 1000000 : ℝ) * (x ^ (7 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ))) * (x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy25 : y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) = y ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hy15 : y ^ (5 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hx74 : x ^ (7 / 4 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ (5 / 2 : ℝ) * x ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
      have hx34 : x ^ (3 / 4 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ (5 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
      calc x ^ (5 / 2 : ℝ) * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) *
            (y ^ (5 / 4 : ℝ) * (188506 / 1000000 * y ^ (5 / 4 : ℝ) + 607723 / 1000000 * y ^ (1 / 4 : ℝ)))
          = 188506 / 1000000 * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) * (x ^ (5 / 2 : ℝ) * (y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))) +
            607723 / 1000000 * ((x ^ (5 / 2 : ℝ) * x ^ (3 / 4 : ℝ) + 3 / 4 * (x ^ (5 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)))) * (y ^ (5 / 4 : ℝ) * y ^ (1 / 4 : ℝ))) := by ring
        _ = _ := by rw [hy25, hy15, ← hx74, ← hx34]; ring
    have hB : x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ) ≤ (100000 / 1088002 : ℝ) * (x * y + 1) ^ (15 / 4 : ℝ) := by linarith
    have hC' : x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) ≤ (100000 / 1247583 : ℝ) * (x * y + 1) ^ (15 / 4 : ℝ) := by linarith
    have hx_m : x ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : -(1 / 4 : ℝ) ≤ 0); simpa using this
    have hx_a : x ^ (3 / 4 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (3 / 4 : ℝ) ≤ 1); simpa using this
    have hx_b : x ^ (7 / 4 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (7 / 4 : ℝ) ≤ 2)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ (188506 / 1000000 : ℝ) * (x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)))))
      (mul_le_mul_of_nonneg_left hC' (by positivity : 0 ≤ (607723 / 1000000 : ℝ) * (x ^ (7 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ))))
    have hpoly : (9 / 4 : ℝ) * ((188506 / 1000000 : ℝ) * (x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ))) * (100000 / 1088002 : ℝ) +
        (607723 / 1000000 : ℝ) * (x ^ (7 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ)) * (100000 / 1247583 : ℝ)) ≤
        (227 * x ^ 2 + 3390 * x + 39) / 1000 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (15 / 4 : ℝ))
    have h94 := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 9 / 4)
    linarith

/-! #### Part A Theorem: `badS_k0_zero_union_S1_R7` & `evalK0ZeroQ1_440_R7` -/

theorem badS_k0_zero_union_S1_R7 (S m : Nat) (s : ℝ) (hS : S ≤ 512) (hm : 1 + m ≤ S) (hs : 0 < s) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ 192 * phiG4 2 1 * muG4 ^ m +
      (4 / 9 : ℝ) * (2 : ℝ) ^ 704 * phiF375 2 1 * rhoF375 ^ m * s ^ 5 +
      (3 / 4 : ℝ) * psiB54 1 1 * rhoB54 ^ (S - (1 + m)) / (1 - rhoB54) / s ^ 4) := by
  set T0 : ℝ := s ^ 4
  have hT0 : 0 < T0 := by positivity
  have hS1 := S1_k0_zero_card fwdSpecG4 m
  have h192 : 64 * (fwdSpecG4.twoA - 4) = 192 := by decide
  rw [h192] at hS1
  change ((S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 192 * phiG4 2 1 * muG4 ^ m) at hS1
  set S0 := BadS_k0 S 0 \ S1_k0_zero m
  set t : Nat := 1 + m
  let c3Pred : Nat → Prop := fun x =>
    T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
         ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
         psiB54 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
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
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((4 / 9 : ℝ) * (2 : ℝ) ^ 704 * phiF375 2 1 * rhoF375 ^ m * s ^ 5) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S2 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper_γ : ∀ γ ∈ pathsOf allKinds m,
        ((S2.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (4 / 9 : ℝ) * (2 : ℝ) ^ 960 * s ^ 5 * phiF375 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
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
            psiB54 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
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
        have hcoup := coupling_lower_375_54 hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1)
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
            psiB54 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                   ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (5 / 4 : ℝ) ≤ s ^ 5 := by
          refine (Real.rpow_le_rpow (by
            have := psiB54_pos (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1); positivity)
            hpsi_le (by norm_num)).trans_eq ?_
          dsimp only [T0]
          rw [← Real.rpow_natCast s 4, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 5]; norm_num
        have hphiF_pos := phiF375_pos hC_R hD_R
        have h1 : (9 / 4 : ℝ) ≤ phiF375 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s ^ 5 * (2 : ℝ) ^ 960 :=
          hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_pow hphiF_pos.le) hpow960 (by positivity) (by positivity))
        have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
        have h2 : (1 : ℝ) ≤ (4 / 9 : ℝ) * (2 : ℝ) ^ 960 * s ^ 5 * phiF375 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
          have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4 / 9)
          have heq1 : (4 / 9 : ℝ) * (9 / 4 : ℝ) = 1 := by norm_num
          have heq2 : (4 / 9 : ℝ) * (phiF375 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s ^ 5 * (2 : ℝ) ^ 960) =
              (4 / 9 : ℝ) * (2 : ℝ) ^ 960 * s ^ 5 * phiF375 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
            generalize (2 : ℝ) ^ 960 = P960; ring
          rwa [heq1, heq2] at hm'
        exact hcard1.trans h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF375_pos hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF375 rhoF375 (by unfold rhoF375; norm_num) (fun _ _ hC hD => phiF375_contract hC hD) m 2 1 (by omega) (by omega))
      (by positivity))
    refine h2.trans_eq ?_
    have hpow : (2 : ℝ) ^ 960 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 704 := by
      rw [show (960 : Nat) = 256 + 704 from rfl, pow_add]
    rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 704 = P704; ring
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((3 / 4 : ℝ) * psiB54 1 1 * rhoB54 ^ (S - t) / (1 - rhoB54) / s ^ 4) := by
    have hS3_sub : S3 ⊆ BadS S := fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1
    have h3 := case3_card_bound_qL1 backSpec34 S hS S3 hS3_sub t hm T0 (3 / 4 : ℝ) hT0 (by norm_num)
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
    exact h3.trans_eq (by dsimp only [t, T0, backSpec34]; ring)
  generalize (2 : ℝ) ^ 256 = P256 at hS1 hS2 hS3 ⊢
  generalize (2 : ℝ) ^ 704 = P704 at hS2 ⊢
  linarith

def d_S2fac375 : DyadicHi := DyadicHi.ofRat 4 9
def d_phiF375_21 : DyadicHi := DyadicHi.ofRat 697078 1000000
def d_rhoF375 : DyadicHi := DyadicHi.ofRat 4628 10000

def evalK0ZeroQ1_440_R7 (S m e tNum tDen : Nat) : DyadicHi :=
  let s1 := (d_phiG4_21.mul (d_muG4.pow m)).shift 192
  let s2 := ((d_S2fac375.mul ((DyadicHi.ofRat tNum tDen).pow 5)).mul (d_phiF375_21.mul (d_rhoF375.pow m))).shift (704 - 5 * (e : Int))
  let s3 := ((d_S3o1Q1_34.mul ((DyadicHi.ofRat tDen tNum).pow 4)).mul (d_rhoB54.pow (S - (1 + m)))).shift (4 * (e : Int))
  (s1.add s2).add s3

theorem evalK0ZeroQ1_440_R7_sound (S m e tNum tDen : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (htN : 0 < tNum) (htD : 0 < tDen) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalK0ZeroQ1_440_R7 S m e tNum tDen).toReal * (2 : ℝ) ^ 256 := by
  set s : ℝ := ((tNum : ℝ) / (tDen : ℝ)) / (2 : ℝ) ^ e
  have hs : 0 < s := by dsimp [s]; positivity
  have hb := badS_k0_zero_union_S1_R7 S m s hS hm hs
  have hm_lt : m < 4096 := by omega
  have hmb_lt : S - (1 + m) < 4096 := by omega
  have hf21_1 : phiG4 2 1 ≤ d_phiG4_21.toReal :=
    phiG4_21_le.trans (DyadicHi.ofRat_sound 719503577 1000000000 (by decide))
  have hrF1 : muG4 ≤ d_muG4.toReal :=
    (le_of_eq (by unfold muG4; norm_num)).trans (DyadicHi.ofRat_sound 5093 10000 (by decide))
  have hf21_2 : phiF375 2 1 ≤ d_phiF375_21.toReal :=
    phiF375_21_le.trans (DyadicHi.ofRat_sound 697078 1000000 (by decide))
  have hrF2 : rhoF375 ≤ d_rhoF375.toReal :=
    (le_of_eq (by unfold rhoF375; norm_num)).trans (DyadicHi.ofRat_sound 4628 10000 (by decide))
  have hrB : rhoB54 ≤ d_rhoB54.toReal :=
    (le_of_eq (by unfold rhoB54; norm_num)).trans (DyadicHi.ofRat_sound 2824 10000 (by decide))
  have h1 : (2 : ℝ) ^ 192 * phiG4 2 1 * muG4 ^ m ≤ ((d_phiG4_21.mul (d_muG4.pow m)).shift 192).toReal := by
    have hmu_nn : (0 : ℝ) ≤ muG4 := by unfold muG4; norm_num
    have hp := (pow_le_pow_left₀ hmu_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg hmu_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ 192)]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ 192)
  have hS2_le : (4 / 9 : ℝ) ≤ d_S2fac375.toReal := DyadicHi.ofRat_sound 4 9 (by decide)
  have hS3_le : (3 / 4 : ℝ) * psiB54 1 1 / (1 - rhoB54) ≤ d_S3o1Q1_34.toReal := by
    have hp11 : psiB54 1 1 ≤ 4403495812 / 1000000000 := psiB54_11_le
    have hrb : rhoB54 = 2824 / 10000 := rfl
    rw [hrb]
    have hnum : (3 / 4 : ℝ) * psiB54 1 1 / (1 - 2824 / 10000) ≤ (1100873953 : ℝ) / 239200000 := by
      calc (3 / 4 : ℝ) * psiB54 1 1 / (1 - 2824 / 10000)
          ≤ (3 / 4 : ℝ) * (4403495812 / 1000000000) / (1 - 2824 / 10000) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp11 (by norm_num)) (by norm_num)
        _ = (1100873953 : ℝ) / 239200000 := by norm_num
    exact hnum.trans (DyadicHi.ofRat_sound 1100873953 239200000 (by decide))
  have h2 : (4 / 9 : ℝ) * (2 : ℝ) ^ 704 * phiF375 2 1 * rhoF375 ^ m * s ^ 5 ≤
      (((d_S2fac375.mul ((DyadicHi.ofRat tNum tDen).pow 5)).mul (d_phiF375_21.mul (d_rhoF375.pow m))).shift (704 - 5 * (e : Int))).toReal := by
    have hr_nn : (0 : ℝ) ≤ rhoF375 := by unfold rhoF375; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hrF2 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1' := (mul_le_mul hf21_2 hp (pow_nonneg hr_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have ht5 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tNum tDen htD) 5).trans (DyadicHi.pow_sound _ 5 (by decide))
    have hfac := (mul_le_mul hS2_le ht5 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2' := (mul_le_mul hfac h1' (mul_nonneg (phiF375_pos (by norm_num) (by norm_num)).le (pow_nonneg hr_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (4 / 9 : ℝ) * (2 : ℝ) ^ 704 * phiF375 2 1 * rhoF375 ^ m * s ^ 5 =
        (((4 / 9 : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) ^ 5) * (phiF375 2 1 * rhoF375 ^ m)) *
          (2 : ℝ) ^ ((704 : Int) - 5 * (e : Int)) := by
      dsimp only [s]
      rw [div_pow, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (704 : Int) = ((704 : Nat) : Int) from rfl,
          zpow_natCast, show (5 * (e : Int)) = (((5 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (5 * e) = ((2 : ℝ) ^ e) ^ 5 by rw [mul_comm, pow_mul]]
      generalize (2 : ℝ) ^ 704 = P704; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have h3 : (3 / 4 : ℝ) * psiB54 1 1 * rhoB54 ^ (S - (1 + m)) / (1 - rhoB54) / s ^ 4 ≤
      (((d_S3o1Q1_34.mul ((DyadicHi.ofRat tDen tNum).pow 4)).mul (d_rhoB54.pow (S - (1 + m)))).shift (4 * (e : Int))).toReal := by
    have hr_nn : (0 : ℝ) ≤ rhoB54 := by unfold rhoB54; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have ht4 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tDen tNum htN) 4).trans (DyadicHi.pow_sound _ 4 (by decide))
    have hfac := (mul_le_mul hS3_le ht4 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h1' := (mul_le_mul hfac hp (pow_nonneg hr_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (3 / 4 : ℝ) * psiB54 1 1 * rhoB54 ^ (S - (1 + m)) / (1 - rhoB54) / s ^ 4 =
        ((((3 / 4 : ℝ) * psiB54 1 1 / (1 - rhoB54)) * ((tDen : ℝ) / (tNum : ℝ)) ^ 4) *
          rhoB54 ^ (S - (1 + m))) * (2 : ℝ) ^ (4 * (e : Int)) := by
      dsimp only [s]
      rw [div_pow, show (4 * (e : Int)) = (((4 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (4 * e) = ((2 : ℝ) ^ e) ^ 4 by rw [mul_comm, pow_mul]]
      field_simp
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hsum : _ ≤ (evalK0ZeroQ1_440_R7 S m e tNum tDen).toReal :=
    (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

/-! #### Part B: `a = 17/8, b = 15/4` (`F2125 / B375`) for `BadDropTail` -/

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

def phiFr2125 (C D : ℝ) : ℝ :=
  P_F2125 C D / (10000000 * C ^ 2 * D ^ 2 * DR_B6 C D * Q_F C D)

def rhoF2125 : ℝ := 9485 / 10000

namespace HPoly

def pF2125n : List Nat := [2013147895746432698423885757391637390930477056, 256446477010792210680496923581330979837092781096960, 12236069467240685019413586616991026417939146528559988736, 181596076339772088262328415638959569530156366849897037561856, 2393921817860118364550113629278248164505828915452285772101582848, 5389903259834322784935524981338510266409519112454156923197963894784, 14590535426052510128681959923115964190921022754370286884501316561797120, 60155080820395730808831063577881285096681942242778107914075775112478457856, 34962107516712244614292645212719177474421829591048246517941976634362131644416, 24194419021865051812269930391751085660815559146258917187741936149355934857035776, 5096997683607650733907842788079720828079771508135230335966977725706650297907019776, 680891700965361033758976489957795151752683155246969190580785955752666091707449737216, 43889368222557899316962704343987157733681083188460152520315605224866545386457736937472, 1471291672149089488573103703266333011812016367001346523050124907776329778740770142945280, 27993001789173820721961001727516067479455583478606496094794828890065523234477885049798656, 282486450868335812442468005224215506649820540799940975712915905283143159959401822223859712, 1605160721442788360674654474654155583291887058955291793247746706316842383583361060906729472, 4810632429065194307380618490356682701561906942186403413347127912953402407963576800569720832, 7025772167107321306749054244235563305629843756705693690056062772135888667557492010390650880, 4948528381897331216546407089698795229737922497688960161922551141041249600541438677683798016, 1651571386678133198395682080638424202088313834583812817244454011240349950443686090009214976, 313059862968240018665715113905776029354317037411603107714059610705619108887118048118439936, 30687805178190220747515733929186160627031633126737418324534034608031886376561730232778752, 1858874715612065474627844195855211831196290523237028561489895500521771777724779484676096, 59296475826511077260650884368849651578663236847348155708468330498096331790713958170624, 1149407110959137218893740781061903383380979950080670346348821454705329662929238228992, 12148243050837107807498818078748808239684072436208006720541378459338545544000700416, 74486752840521497273402138797394908833674717358507367302912293811523260323463168, 250100467631831496843358286046611442266971370399967965092767943829111319822336, 445817802702841604530623016662596145948174026948701262125633117701441323008, 416800188275721441408294637961217595256496075588219941870453851408039936, 195326051363614712080829564501138827464443298307692742389223131185152, 46171268948116516970249846726234514085898312130022839044295098368, 5298052130629497518187318782143106206259531112728487033569280, 282205222499808211289888282261680738272338223089701617664, 6465189562171767679169440755175811669094051614818304, 49304327501695252047303816837760304503580524544]
def bpF2125 : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def bpF2125l : List (Nat × Nat) := [(1, 65536), (1, 16384), (2, 20480), (3, 24576), (4, 28672), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def nE21n : List Nat := [1108762400, 3624629784, 2868600593]
def nO021n : List Nat := [1108762400, 4931946152, 5068992481]
def nO121n : List Nat := [5068992481, 4931946152, 1108762400]

set_option maxRecDepth 100000 in
theorem evalH_pF2125n (X Y : ℝ) : evalH (pF2125n.map Int.ofNat) X Y = P_F2125 X Y := by
  simp only [pF2125n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F2125; push_cast; ring

theorem evalH_qF2125 (X Y : ℝ) : evalH [22, 7953, 560] X Y = 560 * X ^ 2 + 7953 * X * Y + 22 * Y ^ 2 := by
  simp [evalH]; ring

theorem evalH_tE21 (X Y : ℝ) : evalH [100, 141] X Y = 141 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_tO021 (X Y : ℝ) : evalH [100, 173] X Y = 173 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_tO121 (X Y : ℝ) : evalH [173, 100] X Y = 100 * X + 173 * Y := by simp [evalH]; ring

theorem evalH_nE21 (C D : ℝ) : evalH (nE21n.map Int.ofNat) C D =
    15625 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (141 * C + 100 * D) * (2 * C + D) := by
  simp only [nE21n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO021 (C D : ℝ) : evalH (nO021n.map Int.ofNat) C D =
    15625 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (173 * C + 100 * D) * (3 * C + D) := by
  simp only [nO021n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO121 (C D : ℝ) : evalH (nO121n.map Int.ofNat) C D =
    15625 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) + 3 * (24 : ℝ) ^ 4 * 8 * (100 * C + 173 * D) * (C + 3 * D) := by
  simp only [nO121n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

def e21Den : List Fac :=
  [⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩]
def o0_21Den : List Fac :=
  [⟨[1, 3], 1, 0, 0, 1, 1⟩, ⟨[100, 173], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩]
def o1_21Den : List Fac :=
  [⟨[3, 1], 1, 0, 0, 1, 1⟩, ⟨[173, 100], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]

def cF2125A : FPoly := [(209793024, [⟨pF2125n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ e21Den ++ o0_21Den ++ o1_21Den)]
def cF2125B : FPoly := [
  (5, [⟨pF2125n, 2, 0, 0, 1, 1⟩, ⟨nE21n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ o0_21Den ++ o1_21Den),
  (5, [⟨pF2125n, 2, 0, 1, 1, 1⟩, ⟨nO021n, 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e21Den ++ o1_21Den),
  (5, [⟨pF2125n, 0, 2, 1, 1, 1⟩, ⟨nO121n, 1, 0, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++ e21Den ++ o0_21Den)]

set_option maxRecDepth 100000 in
theorem cF2125_ident (C D : ℝ) : fEvR cF2125A C D - fEvR cF2125B C D =
    (209793024 : ℝ) * P_F2125 C D * (C + D) ^ 2 *
      ((2 * C + D) * (141 * C + 100 * D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
      ((3 * C + D) * (173 * C + 100 * D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
      ((C + 3 * D) * (100 * C + 173 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
    - (5 * P_F2125 (2 * C) D *
        (15625 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (141 * C + 100 * D) * (2 * C + D)) *
        (C + D) ^ 2 * DR_B6 C D * Q_F C D *
        ((3 * C + D) * (173 * C + 100 * D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
        ((C + 3 * D) * (100 * C + 173 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 5 * P_F2125 (2 * C) (C + D) *
        (15625 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (173 * C + 100 * D) * (3 * C + D)) *
        D ^ 2 * DR_B6 C D * Q_F C D *
        ((2 * C + D) * (141 * C + 100 * D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((C + 3 * D) * (100 * C + 173 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 5 * P_F2125 (2 * D) (C + D) *
        (15625 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) + 3 * (24 : ℝ) ^ 4 * 8 * (100 * C + 173 * D) * (C + 3 * D)) *
        C ^ 2 * DR_B6 C D * Q_F C D *
        ((2 * C + D) * (141 * C + 100 * D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((3 * C + D) * (173 * C + 100 * D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))) := by
  simp only [cF2125A, cF2125B, e21Den, o0_21Den, o1_21Den, fEvR, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF2125n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc,
    evalH_tE21, evalH_tO021, evalH_tO121, evalH_nE21, evalH_nO021, evalH_nO121]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF2125_cert : checkPiecesF cF2125A cF2125B 146 3206 ((0, 1) :: bpF2125) = true := by decide +kernel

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

theorem phiFr2125_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ phiFr2125 C D := by
  have := DR_B6_pos hC hD; unfold phiFr2125 P_F2125 Q_F; positivity

theorem phiF2125_eq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF2125 C D = (1 / (C + D) ^ (1 / 8 : ℝ)) * phiFr2125 C D := by
  unfold phiF2125 phiFr2125
  have := DR_B6_pos hC hD; have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hr : 0 < (C + D) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  field_simp

theorem phiF2125_child {x y a b T : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hT : 0 < T) (hb : x + y = b) :
    phiF2125 x y ≤ (1 / a ^ (1 / 8 : ℝ)) *
      ((15625 * (T ^ 2 + 10000 * a * b) + 3 * (24 : ℝ) ^ 4 * 8 * T * b) / (11059200 * T * b) * phiFr2125 x y) := by
  have hb0 : 0 < b := by rw [← hb]; positivity
  rw [phiF2125_eq hx hy, hb]
  have hra : 0 < a ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ha _
  have hrb : 0 < b ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hre : 1 / b ^ (1 / 8 : ℝ) = (1 / a ^ (1 / 8 : ℝ)) * (a / b) ^ (1 / 8 : ℝ) := by
    rw [Real.div_rpow ha.le hb0.le]; field_simp
  have h8 := rpow_one_eighth_amgm (a := a) (b := b) (T := T) (t := 24 / 25) ha hb0 hT (by norm_num)
  have h8' : (a / b) ^ (1 / 8 : ℝ) ≤
      (15625 * (T ^ 2 + 10000 * a * b) + 3 * (24 : ℝ) ^ 4 * 8 * T * b) / (11059200 * T * b) :=
    h8.trans_eq (by field_simp; ring)
  rw [hre, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8' (phiFr2125_nonneg hx hy)) (by positivity)

theorem phiF2125_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF2125 (2 * C) D + phiF2125 (2 * C) (C + D) + phiF2125 (2 * D) (C + D) ≤ rhoF2125 * phiF2125 C D := by
  have hCD : 0 < C + D := by positivity
  have hE := phiF2125_child (x := 2 * C) (y := D) (a := C + D) (b := 2 * C + D) (T := 141 * C + 100 * D) (by positivity) hD hCD (by positivity) rfl
  have hO0 := phiF2125_child (x := 2 * C) (y := C + D) (a := C + D) (b := 3 * C + D) (T := 173 * C + 100 * D) (by positivity) hCD hCD (by positivity) (by ring)
  have hO1 := phiF2125_child (x := 2 * D) (y := C + D) (a := C + D) (b := C + 3 * D) (T := 100 * C + 173 * D) (by positivity) hCD hCD (by positivity) (by ring)
  have hrat_con :
      (15625 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (141 * C + 100 * D) * (2 * C + D)) /
        (11059200 * (141 * C + 100 * D) * (2 * C + D)) * phiFr2125 (2 * C) D +
      (15625 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (173 * C + 100 * D) * (3 * C + D)) /
        (11059200 * (173 * C + 100 * D) * (3 * C + D)) * phiFr2125 (2 * C) (C + D) +
      (15625 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) + 3 * (24 : ℝ) ^ 4 * 8 * (100 * C + 173 * D) * (C + 3 * D)) /
        (11059200 * (100 * C + 173 * D) * (C + 3 * D)) * phiFr2125 (2 * D) (C + D) ≤
      rhoF2125 * phiFr2125 C D := by
    have h := HPoly.le_of_piecesF HPoly.cF2125A HPoly.cF2125B 146 3206 HPoly.bpF2125 1 HPoly.cF2125_cert (by decide) C D hC hD
    have h2 : 0 ≤ HPoly.fEvR HPoly.cF2125A C D - HPoly.fEvR HPoly.cF2125B C D := by linarith
    rw [HPoly.cF2125_ident] at h2
    unfold phiFr2125 rhoF2125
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
    set M := (5 * 44236800 * 10000000 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 2 * d0 * q0 *
        ((2 * C + D) * (141 * C + 100 * D) * dE * qe) *
        ((3 * C + D) * (173 * C + 100 * D) * dO0 * qo0) *
        ((C + 3 * D) * (100 * C + 173 * D) * dO1 * qo1) with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((9485 / 10000 : ℝ) * (P_F2125 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((15625 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (141 * C + 100 * D) * (2 * C + D)) /
          (11059200 * (141 * C + 100 * D) * (2 * C + D)) * (P_F2125 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (15625 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (173 * C + 100 * D) * (3 * C + D)) /
          (11059200 * (173 * C + 100 * D) * (3 * C + D)) * (P_F2125 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (15625 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) + 3 * (24 : ℝ) ^ 4 * 8 * (100 * C + 173 * D) * (C + 3 * D)) /
          (11059200 * (100 * C + 173 * D) * (C + 3 * D)) * (P_F2125 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((9485 / 10000 : ℝ) * (P_F2125 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
        ((15625 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (141 * C + 100 * D) * (2 * C + D)) /
          (11059200 * (141 * C + 100 * D) * (2 * C + D)) * (P_F2125 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
         (15625 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (173 * C + 100 * D) * (3 * C + D)) /
          (11059200 * (173 * C + 100 * D) * (3 * C + D)) * (P_F2125 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
         (15625 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) + 3 * (24 : ℝ) ^ 4 * 8 * (100 * C + 173 * D) * (C + 3 * D)) /
          (11059200 * (100 * C + 173 * D) * (C + 3 * D)) * (P_F2125 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) =
        (209793024 : ℝ) * P_F2125 C D * (C + D) ^ 2 *
          ((2 * C + D) * (141 * C + 100 * D) * dE * qe) *
          ((3 * C + D) * (173 * C + 100 * D) * dO0 * qo0) *
          ((C + 3 * D) * (100 * C + 173 * D) * dO1 * qo1)
        - (5 * P_F2125 (2 * C) D *
            (15625 * ((141 * C + 100 * D) ^ 2 + 10000 * (C + D) * (2 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (141 * C + 100 * D) * (2 * C + D)) *
            (C + D) ^ 2 * d0 * q0 *
            ((3 * C + D) * (173 * C + 100 * D) * dO0 * qo0) *
            ((C + 3 * D) * (100 * C + 173 * D) * dO1 * qo1)
          + 5 * P_F2125 (2 * C) (C + D) *
            (15625 * ((173 * C + 100 * D) ^ 2 + 10000 * (C + D) * (3 * C + D)) + 3 * (24 : ℝ) ^ 4 * 8 * (173 * C + 100 * D) * (3 * C + D)) *
            D ^ 2 * d0 * q0 *
            ((2 * C + D) * (141 * C + 100 * D) * dE * qe) *
            ((C + 3 * D) * (100 * C + 173 * D) * dO1 * qo1)
          + 5 * P_F2125 (2 * D) (C + D) *
            (15625 * ((100 * C + 173 * D) ^ 2 + 10000 * (C + D) * (C + 3 * D)) + 3 * (24 : ℝ) ^ 4 * 8 * (100 * C + 173 * D) * (C + 3 * D)) *
            C ^ 2 * d0 * q0 *
            ((2 * C + D) * (141 * C + 100 * D) * dE * qe) *
            ((3 * C + D) * (173 * C + 100 * D) * dO0 * qo0)) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [phiF2125_eq hC hD]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / (C + D) ^ (1 / 8 : ℝ))
  linarith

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

theorem phiF2125_21_le : phiF2125 2 1 ≤ (1784262 / 1000000 : ℝ) := by
  have h38 : (1147202 / 1000000 : ℝ) ≤ (2 + 1 : ℝ) ^ (1 / 8 : ℝ) := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((2 + 1 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1 : phiF2125 2 1 ≤ P_F2125 2 1 / (10000000 * 2 ^ 2 * 1 ^ 2 * (1147202 / 1000000 : ℝ) * DR_B6 2 1 * Q_F 2 1) := by
    unfold phiF2125
    have hQ : 0 < Q_F 2 1 := by unfold Q_F; positivity
    have hR := DR_B6_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    have hP : 0 ≤ P_F2125 2 1 := by unfold P_F2125; positivity
    apply div_le_div_of_nonneg_left hP (by positivity); gcongr
  refine h1.trans ?_
  unfold P_F2125 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

def P_B375 (u v : ℝ) : ℝ :=
  716896457344087664819834022933789716809590505472 * v ^ 35 + 93877891308084515848940721127032551250368382346723328 * u * v ^ 34 + 4108437472365077247715861625145405502281724630541315080192 * u ^ 2 * v ^ 33 + 77166173931084150113871948657994387088205481877109316228481024 * u ^ 3 * v ^ 32 +
  676829172423451762471697442627349791760041866407175039538832605184 * u ^ 4 * v ^ 31 + 2874791242953401477617068356829304055812314680161779542787450239713280 * u ^ 5 * v ^ 30 + 6020622718426637006389635790532706785100038057258593688137820535691149312 * u ^ 6 * v ^ 29 + 6284723220045013673419348991977022402001959165582070014542570282453517205504 * u ^ 7 * v ^ 28 +
  3299488810289861175477273707670500592836708427552395752661818702193207208312832 * u ^ 8 * v ^ 27 + 880777715808371202845486752172959852353526997785495639739194280013378460644802560 * u ^ 9 * v ^ 26 + 121527512435638199563796932505253876322856373277901370224347536168464219140582801408 * u ^ 10 * v ^ 25 + 8882960297922371751325338256354809474315794612954257058562457668874545943460827889664 * u ^ 11 * v ^ 24 +
  354768945013123688960909526096311513809814679751552781812442967137301181015448266735616 * u ^ 12 * v ^ 23 + 7948603236090811410742079990985281791175277059202466030177884591639102383903669856763904 * u ^ 13 * v ^ 22 + 100597859035624890525775973039873276463251860161811629715081808057887768605207973951700992 * u ^ 14 * v ^ 21 + 708122842195001116695015034185562627431773407849508930607867664557747659413347075694264320 * u ^ 15 * v ^ 20 +
  2702970974495122118147869539367821777977882072981832222504824132652692306991931254565240832 * u ^ 16 * v ^ 19 + 5467934660311201853258624757815137532857557105714940891383365194606480660337681482173644800 * u ^ 17 * v ^ 18 + 5765423881864261088264945669998512112238435593776315577956306771935023935295931159674880000 * u ^ 18 * v ^ 17 + 3158602877654351081123112913455233262392263271240013942035175917346459541498802635647483904 * u ^ 19 * v ^ 16 +
  922186241950110161427375499466380784609428983978971314638361271881556937234439037077422080 * u ^ 20 * v ^ 15 + 148149582251690128645172628072665427167205545618095085761477718746849098035477621736734720 * u ^ 21 * v ^ 14 + 13362704568244003629880188213473891252825107639611238365696133969393607560634005675048960 * u ^ 22 * v ^ 13 + 673729883991659291500304540504885199099789755937921181977895887043568943029957649498112 * u ^ 23 * v ^ 12 +
  18517113416912934061428212506831752255170349030668393657446537570431102623039470174208 * u ^ 24 * v ^ 11 + 269201191957814839594106694982827628897174984935613146660211104185104467817838673920 * u ^ 25 * v ^ 10 + 2021396374835785405294143126581950697675801989941992246952199478227703075960782848 * u ^ 26 * v ^ 9 + 7719844087932943643202856751672304665234748621913627038642595331474543330983936 * u ^ 27 * v ^ 8 +
  14854172731146077232438724518738602729030834569772214528382972266128909271040 * u ^ 28 * v ^ 7 + 14305353032245132915734912320049109890237122228693094921196416186315702272 * u ^ 29 * v ^ 6 + 6850335569598681672911398782522850601284575663221372728831544039309312 * u ^ 30 * v ^ 5 + 1615755003894206581099003139924166904010009170748372323238838009856 * u ^ 31 * v ^ 4 +
  184499002257338575444567611724396311761063593162277415181877248 * u ^ 32 * v ^ 3 + 9839983504421327940619970843484721912016099901070817361920 * u ^ 33 * v ^ 2 + 225334858490588755916424335349305792981870316676448256 * u ^ 34 * v + 1725529984620312427330889880835860754292004618240 * u ^ 35

noncomputable def psiB375 (u v : ℝ) : ℝ :=
  P_B375 u v / (10000000 * u * v * (u + v) ^ 2 * (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v)

def psiBr375 (u v : ℝ) : ℝ :=
  P_B375 u v / (10000000 * u * v * (u + v) ^ 2 * DR_B6 u v * Q_B u v)

def rhoB375 : ℝ := 4622 / 10000

namespace HPoly

def pB375n : List Nat := [716896457344087664819834022933789716809590505472, 93877891308084515848940721127032551250368382346723328, 4108437472365077247715861625145405502281724630541315080192, 77166173931084150113871948657994387088205481877109316228481024, 676829172423451762471697442627349791760041866407175039538832605184, 2874791242953401477617068356829304055812314680161779542787450239713280, 6020622718426637006389635790532706785100038057258593688137820535691149312, 6284723220045013673419348991977022402001959165582070014542570282453517205504, 3299488810289861175477273707670500592836708427552395752661818702193207208312832, 880777715808371202845486752172959852353526997785495639739194280013378460644802560, 121527512435638199563796932505253876322856373277901370224347536168464219140582801408, 8882960297922371751325338256354809474315794612954257058562457668874545943460827889664, 354768945013123688960909526096311513809814679751552781812442967137301181015448266735616, 7948603236090811410742079990985281791175277059202466030177884591639102383903669856763904, 100597859035624890525775973039873276463251860161811629715081808057887768605207973951700992, 708122842195001116695015034185562627431773407849508930607867664557747659413347075694264320, 2702970974495122118147869539367821777977882072981832222504824132652692306991931254565240832, 5467934660311201853258624757815137532857557105714940891383365194606480660337681482173644800, 5765423881864261088264945669998512112238435593776315577956306771935023935295931159674880000, 3158602877654351081123112913455233262392263271240013942035175917346459541498802635647483904, 922186241950110161427375499466380784609428983978971314638361271881556937234439037077422080, 148149582251690128645172628072665427167205545618095085761477718746849098035477621736734720, 13362704568244003629880188213473891252825107639611238365696133969393607560634005675048960, 673729883991659291500304540504885199099789755937921181977895887043568943029957649498112, 18517113416912934061428212506831752255170349030668393657446537570431102623039470174208, 269201191957814839594106694982827628897174984935613146660211104185104467817838673920, 2021396374835785405294143126581950697675801989941992246952199478227703075960782848, 7719844087932943643202856751672304665234748621913627038642595331474543330983936, 14854172731146077232438724518738602729030834569772214528382972266128909271040, 14305353032245132915734912320049109890237122228693094921196416186315702272, 6850335569598681672911398782522850601284575663221372728831544039309312, 1615755003894206581099003139924166904010009170748372323238838009856, 184499002257338575444567611724396311761063593162277415181877248, 9839983504421327940619970843484721912016099901070817361920, 225334858490588755916424335349305792981870316676448256, 1725529984620312427330889880835860754292004618240]
def bpB375 : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def bpB375l : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def bpB375h : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def nEB375n : List Nat := [20000, 58200, 39881]
def nOB375n : List Nat := [5863050, 45646595, 71200222]

set_option maxRecDepth 100000 in
theorem evalH_pB375n (X Y : ℝ) : evalH (pB375n.map Int.ofNat) X Y = P_B375 X Y := by
  simp only [pB375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B375; push_cast; ring

theorem evalH_tBE375 (X Y : ℝ) : evalH [100, 141] X Y = 141 * X + 100 * Y := by simp [evalH]; ring
theorem evalH_tBO375 (X Y : ℝ) : evalH [30, 141] X Y = 141 * X + 30 * Y := by simp [evalH]; ring

theorem evalH_nEB375 (u v : ℝ) : evalH (nEB375n.map Int.ofNat) u v =
    (141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v) := by
  simp only [nEB375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nOB375 (u v : ℝ) : evalH (nOB375n.map Int.ofNat) u v =
    512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v) := by
  simp only [nOB375n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

def cB375A : FPoly := [(50731072000, [⟨pB375n, 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 3⟩,
  ⟨[100, 141], 1, 0, 0, 1, 1⟩, ⟨[30, 141], 1, 0, 0, 1, 1⟩] ++
  substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
  [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]

def cB375B : FPoly := [
  (251627544, [⟨pB375n, 2, 0, 0, 1, 1⟩, ⟨nEB375n, 1, 0, 0, 1, 1⟩,
    ⟨[1, 1], 1, 0, 0, 1, 2⟩, ⟨[30, 141], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (70711, [⟨pB375n, 2, 1, 0, 1, 1⟩, ⟨nOB375n, 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (70711, [⟨pB375n, 0, 1, 2, 1, 1⟩, ⟨nOB375n, 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB375_ident (u v : ℝ) : fEvR cB375A u v - fEvR cB375B u v =
    (50731072000 : ℝ) * P_B375 u v * (2 * u + v) ^ 3 * (141 * u + 100 * v) * (141 * u + 30 * v) *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (251627544 * P_B375 (2 * u) v * ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) * (u + v) ^ 2 * (141 * u + 30 * v) *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 70711 * P_B375 (2 * u + v) v *
        (512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) *
        u * (2 * u + v) * (141 * u + 100 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 70711 * P_B375 v (2 * u + v) *
        (512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) *
        u * (2 * u + v) * (141 * u + 100 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB375A, cB375B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375n, evalH_b21, evalH_b11, evalH_u1, evalH_qBn, evalH_tBE375, evalH_tBO375, evalH_nEB375, evalH_nOB375]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB375_cert : checkPiecesF cB375A cB375B 142 3231 ((0, 1) :: bpB375) = true := by decide +kernel

def loB375A : FPoly := [(1, [⟨pB375n, 1, 0, 0, 1, 1⟩])]
def loB375B : FPoly := [(8220000, [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB375_ident (u v : ℝ) : fEvR loB375A u v - fEvR loB375B u v =
    P_B375 u v - 8220000 * (u + v) * DR_B6 u v * Q_B u v := by
  simp only [loB375A, loB375B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375n, evalH_b11, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB375_cert : checkPiecesF loB375A loB375B 35 739 ((0, 1) :: bpB375l) = true := by decide +kernel

def hiB375A : FPoly := [(10010000, [⟨[1, 1], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]
def hiB375B : FPoly := [(1, [⟨pB375n, 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem hiB375_ident (u v : ℝ) : fEvR hiB375A u v - fEvR hiB375B u v =
    10010000 * (u + v) * DR_B6 u v * Q_B u v - P_B375 u v := by
  simp only [hiB375A, hiB375B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375n, evalH_b11, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem hiB375_cert : checkPiecesF hiB375A hiB375B 35 739 ((0, 1) :: bpB375h) = true := by decide +kernel
end HPoly

theorem psiBr375_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ psiBr375 u v := by
  have := DR_B6_pos hu hv; unfold psiBr375 P_B375 Q_B; positivity

theorem psiB375_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB375 u v = (1 / ((u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v))) * psiBr375 u v := by
  unfold psiB375 psiBr375
  have := DR_B6_pos hu hv; have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hr1 : 0 < (u * v) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem psiB375_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB375 u v := by
  have hR := DR_B6_pos hu hv; unfold psiB375 P_B375 Q_B
  have hr1 : 0 < (u * v) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem psiB375_lower {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (822 / 1000 : ℝ) / (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) * Real.sqrt (u + v)) ≤ psiB375 u v := by
  unfold psiB375
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hr1 : 0 < (u * v) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * u * v * (u + v) ^ 2 * (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B375 u v - 8220000 * (u + v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB375A HPoly.loB375B 35 739 HPoly.bpB375l 1 HPoly.loB375_cert (by decide) u v hu hv
    have hid := HPoly.loB375_ident u v; linarith
  have hm : 0 ≤ u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) * Real.sqrt (u + v) := by positivity
  have hid : (822 / 1000 : ℝ) * (10000000 * u * v * (u + v) ^ 2 * (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v) =
      (8220000 * (u + v) * DR_B6 u v * Q_B u v) * (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) * Real.sqrt (u + v)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem psiB375_upper {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB375 u v ≤ (1001 / 1000 : ℝ) / ((u * v) ^ (9 / 8 : ℝ) * (u + v) * Real.sqrt (u + v)) := by
  have h98 : (u * v) ^ (9 / 8 : ℝ) = u * v * (u * v) ^ (1 / 8 : ℝ) := by
    rw [show u * v * (u * v) ^ (1 / 8 : ℝ) = (u * v) ^ (1 : ℝ) * (u * v) ^ (1 / 8 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add (by positivity)]; norm_num
  rw [h98]
  unfold psiB375
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hr1 : 0 < (u * v) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * u * v * (u + v) ^ 2 * (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hpol : 0 ≤ 10010000 * (u + v) * DR_B6 u v * Q_B u v - P_B375 u v := by
    have h := HPoly.le_of_piecesF HPoly.hiB375A HPoly.hiB375B 35 739 HPoly.bpB375h 1 HPoly.hiB375_cert (by decide) u v hu hv
    have hid := HPoly.hiB375_ident u v; linarith
  have hm : 0 ≤ u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) * Real.sqrt (u + v) := by positivity
  have hid : (1001 / 1000 : ℝ) * (10000000 * u * v * (u + v) ^ 2 * (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v) =
      (10010000 * (u + v) * DR_B6 u v * Q_B u v) * (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) * Real.sqrt (u + v)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem psiB375_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB375 (2 * u) v + psiB375 (2 * u + v) v + psiB375 v (2 * u + v) ≤ rhoB375 * psiB375 u v := by
  set S0 := (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) with hS0def
  have hS0 : 0 < S0 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))
  have hE_child : psiB375 (2 * u) v ≤ (1 / S0) *
      ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
        (200 * (141 * u + 100 * v) * (2 * u + v))) * psiBr375 (2 * u) v) := by
    rw [psiB375_eq (by positivity) hv]
    have hrat : 1 / ((2 * u * v) ^ (1 / 8 : ℝ) * Real.sqrt (2 * u + v)) =
        (1 / S0) * ((2 : ℝ) ^ (-(1 / 8 : ℝ)) * Real.sqrt ((u + v) / (2 * u + v))) := by
      rw [hS0def, show 2 * u * v = 2 * (u * v) by ring, Real.mul_rpow (by norm_num) (by positivity),
          Real.sqrt_div (by positivity), Real.rpow_neg (by norm_num)]
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (1 / 8 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < u * v by positivity) (1 / 8 : ℝ)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 * u + v by positivity)
      field_simp
    have hsq := sqrt_ratio_amgm100 (a := u + v) (b := 2 * u + v) (T := 141 * u + 100 * v) (by positivity) (by positivity) (by positivity)
    have hsq' : Real.sqrt ((u + v) / (2 * u + v)) ≤
        ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) / (200 * (141 * u + 100 * v) * (2 * u + v)) :=
      hsq.trans_eq (by ring)
    have hm := mul_le_mul rpow_two_neg_eighth_le hsq' (Real.sqrt_nonneg _) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr375_nonneg (by positivity) hv)) (by positivity)
  have hO_fac : (u / (2 * u + v)) ^ (1 / 8 : ℝ) ≤
      (512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
      (274400 * (141 * u + 30 * v) * (2 * u + v)) := by
    have h8 := rpow_one_eighth_amgm (a := u) (b := 2 * u + v) (T := 141 * u + 30 * v) (t := 7 / 8)
      hu (by positivity) (by positivity) (by norm_num)
    exact h8.trans_eq (by field_simp; ring)
  have hO0_child : psiB375 (2 * u + v) v ≤ (1 / S0) *
      ((70711 / 100000 : ℝ) *
        ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
         (274400 * (141 * u + 30 * v) * (2 * u + v))) * psiBr375 (2 * u + v) v) := by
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
        ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
         (274400 * (141 * u + 30 * v) * (2 * u + v))) * psiBr375 v (2 * u + v)) := by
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
        ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
         (274400 * (141 * u + 30 * v) * (2 * u + v))) * psiBr375 (2 * u + v) v +
      (70711 / 100000 : ℝ) *
        ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
         (274400 * (141 * u + 30 * v) * (2 * u + v))) * psiBr375 v (2 * u + v) ≤
      rhoB375 * psiBr375 u v := by
    have h := HPoly.le_of_piecesF HPoly.cB375A HPoly.cB375B 142 3231 HPoly.bpB375 1 HPoly.cB375_cert (by decide) u v hu hv
    have h2 : 0 ≤ HPoly.fEvR HPoly.cB375A u v - HPoly.fEvR HPoly.cB375B u v := by linarith
    rw [HPoly.cB375_ident] at h2
    unfold psiBr375 rhoB375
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
    set M := (109760000000 * 10000000 : ℝ) * u * v * (u + v) ^ 2 * (2 * u + v) ^ 3 *
        (141 * u + 100 * v) * (141 * u + 30 * v) *
        d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((4622 / 10000 : ℝ) * (P_B375 u v / (10000000 * u * v * (u + v) ^ 2 * d0 * q0)) -
        ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
          (200 * (141 * u + 100 * v) * (2 * u + v))) * (P_B375 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) ^ 2 * dE * qe)) +
         (70711 / 100000 : ℝ) *
          ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
           (274400 * (141 * u + 30 * v) * (2 * u + v))) * (P_B375 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) ^ 2 * dO0 * qo0)) +
         (70711 / 100000 : ℝ) *
          ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
           (274400 * (141 * u + 30 * v) * (2 * u + v))) * (P_B375 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((4622 / 10000 : ℝ) * (P_B375 u v / (10000000 * u * v * (u + v) ^ 2 * d0 * q0)) -
        ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
          (200 * (141 * u + 100 * v) * (2 * u + v))) * (P_B375 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) ^ 2 * dE * qe)) +
         (70711 / 100000 : ℝ) *
          ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
           (274400 * (141 * u + 30 * v) * (2 * u + v))) * (P_B375 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) ^ 2 * dO0 * qo0)) +
         (70711 / 100000 : ℝ) *
          ((512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) /
           (274400 * (141 * u + 30 * v) * (2 * u + v))) * (P_B375 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) ^ 2 * dO1 * qo1)))) =
        (50731072000 : ℝ) * P_B375 u v * (2 * u + v) ^ 3 * (141 * u + 100 * v) * (141 * u + 30 * v) *
          dE * dO0 * dO1 * qe * qo0 * qo1
        - (251627544 * P_B375 (2 * u) v * ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) * (u + v) ^ 2 * (141 * u + 30 * v) *
            d0 * dO0 * dO1 * q0 * qo0 * qo1
          + 70711 * P_B375 (2 * u + v) v *
            (512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) *
            u * (2 * u + v) * (141 * u + 100 * v) *
            d0 * dE * dO1 * q0 * qe * qo1
          + 70711 * P_B375 v (2 * u + v) *
            (512 * ((141 * u + 30 * v) ^ 2 + 10000 * u * (2 * u + v)) + 3 * (7 : ℝ) ^ 4 * 25 * (141 * u + 30 * v) * (2 * u + v)) *
            u * (2 * u + v) * (141 * u + 100 * v) *
            d0 * dE * dO0 * q0 * qe * qo0) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [psiB375_eq hu hv]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / S0)
  linarith

/-! #### Coupling 2 (`F2125 / B375`, `K2 = 394 / 100000`) -/

private theorem amgm_17_8_a1 {z : ℝ} (hz : 0 < z) :
    (17277 / 10000 : ℝ) * z ^ (17 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 1 / 14) (q := 13 / 14) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (1 / 14 : ℝ) = 17 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (13 / 14 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (17277 / 10000 : ℝ) ≤ ((1 / 14 : ℝ) ^ (1 / 14 : ℝ) * (13 / 14 : ℝ) ^ (13 / 14 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((1 / 14 : ℝ) ^ (1 / 14 : ℝ) * (13 / 14 : ℝ) ^ (13 / 14 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity),
        show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_a2 {z : ℝ} (hz : 0 < z) :
    (17277 / 10000 : ℝ) * z ^ (221 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 13 / 14) (q := 1 / 14) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (13 / 14 : ℝ) = 221 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (1 / 14 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (17277 / 10000 : ℝ) ≤ ((13 / 14 : ℝ) ^ (13 / 14 : ℝ) * (1 / 14 : ℝ) ^ (1 / 14 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((13 / 14 : ℝ) ^ (13 / 14 : ℝ) * (1 / 14 : ℝ) ^ (1 / 14 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity),
        show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_b1 {z : ℝ} (hz : 0 < z) :
    (43293 / 10000 : ℝ) * z ^ (129 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 129 / 238) (q := 109 / 238) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (129 / 238 : ℝ) = 129 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (109 / 238 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (43293 / 10000 : ℝ) ≤ ((129 / 238 : ℝ) ^ (129 / 238 : ℝ) * (109 / 238 : ℝ) ^ (109 / 238 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((129 / 238 : ℝ) ^ (129 / 238 : ℝ) * (109 / 238 : ℝ) ^ (109 / 238 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity),
        show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_b2 {z : ℝ} (hz : 0 < z) :
    (43293 / 10000 : ℝ) * z ^ (109 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow (X := z) (Y := 1) (p := 109 / 238) (q := 129 / 238) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (109 / 238 : ℝ) = 109 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (129 / 238 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (43293 / 10000 : ℝ) ≤ ((109 / 238 : ℝ) ^ (109 / 238 : ℝ) * (129 / 238 : ℝ) ^ (129 / 238 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((109 / 238 : ℝ) ^ (109 / 238 : ℝ) * (129 / 238 : ℝ) ^ (129 / 238 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity),
        show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

theorem coupling_lower_2125_375 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (394 / 100000 : ℝ) ≤ phiF2125 C D * ((u * v) * psiB375 u v) ^ (17 / 14 : ℝ) * (C * u + D * v) ^ (17 / 8 : ℝ) := by
  have hf := phiF2125_lowerQ hC hD
  have hb0 : (822 / 1000 : ℝ) / ((u * v) ^ (1 / 8 : ℝ) * (u + v) * Real.sqrt (u + v)) ≤ (u * v) * psiB375 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB375_lower hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < u * v by positivity) (1 / 8 : ℝ)
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
    field_simp
  have hb := Real.rpow_le_rpow (by positivity) hb0 (by norm_num : (0 : ℝ) ≤ 17 / 14)
  have hfb := mul_le_mul hf hb (by positivity) (phiF2125_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : (0 : ℝ) ≤ (C * u + D * v) ^ (17 / 8 : ℝ)))
  have hbf : (78786 / 100000 : ℝ) ≤ (822 / 1000 : ℝ) ^ (17 / 14 : ℝ) := by
    apply le_rpow_of_pow_le (n := 14) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((822 / 1000 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  set x : ℝ := C / D with hxdef
  set y : ℝ := u / v with hydef
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hxy : 0 < x * y := by positivity
  have hhom : ((560 * C ^ 2 + 7953 * C * D + 22 * D ^ 2) / 10000) / (C ^ 2 * D ^ 2 * (C + D) ^ (1 / 8 : ℝ)) *
      ((822 / 1000 : ℝ) / ((u * v) ^ (1 / 8 : ℝ) * (u + v) * Real.sqrt (u + v))) ^ (17 / 14 : ℝ) * (C * u + D * v) ^ (17 / 8 : ℝ) =
      (822 / 1000 : ℝ) ^ (17 / 14 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) * (x * y + 1) ^ (17 / 8 : ℝ) /
      (x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ)) := by
    have hCeq : C = x * D := by rw [hxdef]; field_simp
    have hueq : u = y * v := by rw [hydef]; field_simp
    rw [hCeq, hueq]
    have h1 : (x * D + D) ^ (1 / 8 : ℝ) = (x + 1) ^ (1 / 8 : ℝ) * D ^ (1 / 8 : ℝ) := by
      rw [show x * D + D = (x + 1) * D by ring, Real.mul_rpow (by positivity) hD.le]
    have h2 : (x * D * (y * v) + D * v) ^ (17 / 8 : ℝ) = (x * y + 1) ^ (17 / 8 : ℝ) * D ^ (17 / 8 : ℝ) * v ^ (17 / 8 : ℝ) := by
      rw [show x * D * (y * v) + D * v = (x * y + 1) * D * v by ring,
          Real.mul_rpow (by positivity) hv.le, Real.mul_rpow (by positivity) hD.le]
    have huv : (y * v * v) ^ (1 / 8 : ℝ) * (y * v + v) * Real.sqrt (y * v + v) =
        (y ^ (1 / 8 : ℝ) * (y + 1) ^ (3 / 2 : ℝ)) * v ^ (7 / 4 : ℝ) := by
      rw [show y * v * v = y * v ^ 2 by ring, Real.mul_rpow hy.le (by positivity),
          ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le,
          show y * v + v = (y + 1) * v by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow (y + 1), Real.sqrt_eq_rpow v]
      have hy32 : (y + 1) * (y + 1) ^ (1 / 2 : ℝ) = (y + 1) ^ (3 / 2 : ℝ) := by
        calc (y + 1) * (y + 1) ^ (1 / 2 : ℝ) = (y + 1) ^ (1 : ℝ) * (y + 1) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (y + 1) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add (by positivity) _ _).symm
          _ = (y + 1) ^ (3 / 2 : ℝ) := by congr 1; norm_num
      have hv74 : v ^ ((2 : Nat) * (1 / 8 : ℝ)) * v * v ^ (1 / 2 : ℝ) = v ^ (7 / 4 : ℝ) := by
        rw [show v ^ ((2 : Nat) * (1 / 8 : ℝ)) * v = v ^ ((2 : Nat) * (1 / 8 : ℝ)) * v ^ (1 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add hv, ← Real.rpow_add hv]; norm_num
      calc y ^ (1 / 8 : ℝ) * v ^ ((2 : Nat) * (1 / 8 : ℝ)) * ((y + 1) * v) * ((y + 1) ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ))
          = (y ^ (1 / 8 : ℝ) * ((y + 1) * (y + 1) ^ (1 / 2 : ℝ))) * (v ^ ((2 : Nat) * (1 / 8 : ℝ)) * v * v ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hy32, hv74]
    rw [huv, Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hv.le]
    have he1 : (1 / 8 : ℝ) * (17 / 14 : ℝ) = 17 / 112 := by norm_num
    have he2 : (3 / 2 : ℝ) * (17 / 14 : ℝ) = 51 / 28 := by norm_num
    have he3 : (7 / 4 : ℝ) * (17 / 14 : ℝ) = 17 / 8 := by norm_num
    rw [he1, he2, he3, h1, h2]
    have hpoly : 560 * (x * D) ^ 2 + 7953 * (x * D) * D + 22 * D ^ 2 = (560 * x ^ 2 + 7953 * x + 22) * D ^ 2 := by ring
    rw [hpoly]
    have hDpow : D ^ 2 * D ^ 2 * D ^ (1 / 8 : ℝ) = D ^ (33 / 8 : ℝ) := by
      have : D ^ 2 * D ^ 2 = D ^ (4 : ℝ) := by rw [show (4 : ℝ) = ((4 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [this, ← Real.rpow_add hD]; norm_num
    have hD2 : D ^ (17 / 8 : ℝ) * D ^ 2 = D ^ (33 / 8 : ℝ) := by
      rw [show D ^ 2 = D ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hD]; norm_num
    have hneD : D ^ (33 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have hneV : v ^ (17 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
    have hneY : y ^ (17 / 112 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hneX1 : (x + 1) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hneY1 : (y + 1) ^ (51 / 28 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc ((560 * x ^ 2 + 7953 * x + 22) * D ^ 2 / 10000) / ((x * D) ^ 2 * D ^ 2 * ((x + 1) ^ (1 / 8 : ℝ) * D ^ (1 / 8 : ℝ))) *
          ((822 / 1000 : ℝ) ^ (17 / 14 : ℝ) / (y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ) * v ^ (17 / 8 : ℝ))) *
          ((x * y + 1) ^ (17 / 8 : ℝ) * D ^ (17 / 8 : ℝ) * v ^ (17 / 8 : ℝ))
        = (822 / 1000 : ℝ) ^ (17 / 14 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) * (x * y + 1) ^ (17 / 8 : ℝ) *
          (D ^ (17 / 8 : ℝ) * D ^ 2) * v ^ (17 / 8 : ℝ) /
          (x ^ 2 * (D ^ 2 * D ^ 2 * D ^ (1 / 8 : ℝ)) * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ) * v ^ (17 / 8 : ℝ)) := by ring
      _ = _ := by rw [hDpow, hD2]; field_simp
  rw [hhom]
  have hstep_bf : (78786 / 100000 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) * (x * y + 1) ^ (17 / 8 : ℝ) /
      (x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ)) ≤
      (822 / 1000 : ℝ) ^ (17 / 14 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) * (x * y + 1) ^ (17 / 8 : ℝ) /
      (x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbf (by positivity)) (by positivity)
  refine le_trans ?_ hstep_bf
  rw [le_div_iff₀ (by positivity)]
  have h2_51 : (2 : ℝ) ^ (51 / 28 : ℝ) ≤ 354 / 100 := by
    apply le_rpow_of_pow_le (n := 28) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (51 / 28 : ℝ)) 28, ← Real.rpow_mul (by norm_num)]; norm_num
  have hy_le1 (hy1 : y ≤ 1) : (y + 1) ^ (51 / 28 : ℝ) ≤ 1 + (254 / 100 : ℝ) * y := by
    have hcv := rpow_convex_seg (r := 51 / 28) (a := 1) (b := 2) (t := y) (by norm_num) (by norm_num) (by norm_num) hy.le hy1
    have heq : (1 - y) * 1 + y * 2 = y + 1 := by ring
    rw [heq, Real.one_rpow] at hcv
    nlinarith
  have hy_ge1 (hy1 : 1 ≤ y) : (y + 1) ^ (51 / 28 : ℝ) ≤ y ^ (51 / 28 : ℝ) + (254 / 100 : ℝ) * y ^ (23 / 28 : ℝ) := by
    have h1 : (y + 1) ^ (51 / 28 : ℝ) = y ^ (51 / 28 : ℝ) * (1 + 1 / y) ^ (51 / 28 : ℝ) := by
      rw [← Real.mul_rpow hy.le (by positivity)]; congr 1; field_simp
    have hcv := rpow_convex_seg (r := 51 / 28) (a := 1) (b := 2) (t := 1 / y) (by norm_num) (by norm_num) (by norm_num) (by positivity) (by rw [div_le_one hy]; exact hy1)
    have heq : (1 - 1 / y) * 1 + 1 / y * 2 = 1 + 1 / y := by ring
    rw [heq, Real.one_rpow] at hcv
    have hlin : (1 + 1 / y) ^ (51 / 28 : ℝ) ≤ 1 + (254 / 100 : ℝ) * (1 / y) := by
      have hm := mul_le_mul_of_nonneg_left h2_51 (by positivity : (0 : ℝ) ≤ 1 / y)
      linarith
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ y ^ (51 / 28 : ℝ))
    refine h2.trans_eq ?_
    rw [mul_add, mul_one, mul_left_comm (y ^ (51 / 28 : ℝ)) (254 / 100 : ℝ),
        show y ^ (51 / 28 : ℝ) * (1 / y) = y ^ (23 / 28 : ℝ) by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hy]; norm_num]
  have hx_le1 (hx1 : x ≤ 1) : (x + 1) ^ (1 / 8 : ℝ) ≤ 1 + (1 / 8 : ℝ) * x := by
    rw [add_comm]; exact rpow_one_eighth_le_lin hx.le
  have hx_ge1 (hx1 : 1 ≤ x) : (x + 1) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * x ^ (-(7 / 8 : ℝ)) := by
    have h1 : (x + 1) ^ (1 / 8 : ℝ) = x ^ (1 / 8 : ℝ) * (1 + 1 / x) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (rpow_one_eighth_le_lin (by positivity : (0 : ℝ) ≤ 1 / x)) (by positivity : (0 : ℝ) ≤ x ^ (1 / 8 : ℝ))
    refine h2.trans_eq ?_
    rw [mul_add, mul_one, mul_left_comm (x ^ (1 / 8 : ℝ)) (1 / 8 : ℝ),
        show x ^ (1 / 8 : ℝ) * (1 / x) = x ^ (-(7 / 8 : ℝ)) by
          rw [show (1 / x) = x⁻¹ from one_div x, ← Real.rpow_neg_one, ← Real.rpow_add hx]; norm_num]
  have ha1 : x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ) ≤ (10000 / 17277 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by
    have h := amgm_17_8_a1 hxy; rw [Real.mul_rpow hx.le hy.le] at h; linarith
  have ha2 : x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ) ≤ (10000 / 17277 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by
    have h := amgm_17_8_a2 hxy; rw [Real.mul_rpow hx.le hy.le] at h; linarith
  have hb1 : x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ) ≤ (10000 / 43293 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by
    have h := amgm_17_8_b1 hxy; rw [Real.mul_rpow hx.le hy.le] at h; linarith
  have hb2 : x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ) ≤ (10000 / 43293 : ℝ) * (x * y + 1) ^ (17 / 8 : ℝ) := by
    have h := amgm_17_8_b2 hxy; rw [Real.mul_rpow hx.le hy.le] at h; linarith
  by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1
  · -- Quad 1: x ≤ 1, y ≤ 1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ) ≤
        (x ^ (207 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (319 / 112 : ℝ)) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
        ((254 / 100 : ℝ) * (x ^ (95 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (207 / 112 : ℝ))) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hx2 : x ^ (207 / 112 : ℝ) * x ^ (17 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (207 / 112 : ℝ) + 17 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hx3 : x ^ (319 / 112 : ℝ) * x ^ (17 / 112 : ℝ) = x ^ 2 * x := by
        rw [← Real.rpow_add hx, show (319 / 112 : ℝ) + 17 / 112 = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hx2b : x ^ (95 / 112 : ℝ) * x ^ (129 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (95 / 112 : ℝ) + 129 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hx3b : x ^ (207 / 112 : ℝ) * x ^ (129 / 112 : ℝ) = x ^ 2 * x := by
        rw [← Real.rpow_add hx, show (207 / 112 : ℝ) + 129 / 112 = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hy129 : y ^ (17 / 112 : ℝ) * y = y ^ (129 / 112 : ℝ) := by
        calc y ^ (17 / 112 : ℝ) * y = y ^ (17 / 112 : ℝ) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = y ^ ((17 / 112 : ℝ) + 1) := (Real.rpow_add hy _ _).symm
          _ = y ^ (129 / 112 : ℝ) := by congr 1; norm_num
      symm
      calc (x ^ (207 / 112 : ℝ) + 1 / 8 * x ^ (319 / 112 : ℝ)) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
            254 / 100 * (x ^ (95 / 112 : ℝ) + 1 / 8 * x ^ (207 / 112 : ℝ)) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ))
          = ((x ^ (207 / 112 : ℝ) * x ^ (17 / 112 : ℝ)) + 1 / 8 * (x ^ (319 / 112 : ℝ) * x ^ (17 / 112 : ℝ))) * y ^ (17 / 112 : ℝ) +
            254 / 100 * ((x ^ (95 / 112 : ℝ) * x ^ (129 / 112 : ℝ)) + 1 / 8 * (x ^ (207 / 112 : ℝ) * x ^ (129 / 112 : ℝ))) * y ^ (129 / 112 : ℝ) := by ring
        _ = x ^ 2 * (1 + 1 / 8 * x) * (y ^ (17 / 112 : ℝ) * (1 + 254 / 100 * y)) := by
            rw [hx2, hx3, hx2b, hx3b, ← hy129]; ring
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ x ^ (207 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (319 / 112 : ℝ)))
      (mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ (254 / 100 : ℝ) * (x ^ (95 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (207 / 112 : ℝ))))
    have hx_207 : x ^ (207 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (1 : ℝ) ≤ 207 / 112); simpa using this
    have hx_319 : x ^ (319 / 112 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (2 : ℝ) ≤ 319 / 112)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hx_95 : x ^ (95 / 112 : ℝ) ≤ (95 / 112 : ℝ) * (2 * x) + (17 / 112 : ℝ) * (21 / 1000 : ℝ) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 95 / 112) (by norm_num : (0 : ℝ) ≤ 17 / 112)
        (by positivity : (0 : ℝ) ≤ 2 * x) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(95 / 17 : ℝ))) (by norm_num)
      have hlhs : (2 * x) ^ (95 / 112 : ℝ) * ((2 : ℝ) ^ (-(95 / 17 : ℝ))) ^ (17 / 112 : ℝ) = x ^ (95 / 112 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hx.le, ← Real.rpow_mul (by norm_num)]
        have h2e : (2 : ℝ) ^ (95 / 112 : ℝ) * (2 : ℝ) ^ (-(95 / 17 : ℝ) * (17 / 112 : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        calc (2 : ℝ) ^ (95 / 112 : ℝ) * x ^ (95 / 112 : ℝ) * (2 : ℝ) ^ (-(95 / 17 : ℝ) * (17 / 112 : ℝ))
            = ((2 : ℝ) ^ (95 / 112 : ℝ) * (2 : ℝ) ^ (-(95 / 17 : ℝ) * (17 / 112 : ℝ))) * x ^ (95 / 112 : ℝ) := by ring
          _ = x ^ (95 / 112 : ℝ) := by rw [h2e, one_mul]
      have h2b : (2 : ℝ) ^ (-(95 / 17 : ℝ)) ≤ 21 / 1000 := by
        apply le_rpow_of_pow_le (n := 17) (by decide) (by positivity) (by norm_num)
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(95 / 17 : ℝ))) 17, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hpoly : (394 / 100000 : ℝ) *
        ((x ^ (207 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (319 / 112 : ℝ)) * (10000 / 17277 : ℝ) +
         (254 / 100 : ℝ) * (x ^ (95 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (207 / 112 : ℝ)) * (10000 / 43293 : ℝ)) ≤
        (78786 / 100000 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 394 / 100000)
    linarith
  · -- Quad 2: x ≤ 1, 1 ≤ y
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ) ≤
        (x ^ (3 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (115 / 112 : ℝ)) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
        ((254 / 100 : ℝ) * (x ^ (115 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (227 / 112 : ℝ))) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hx2 : x ^ (3 / 112 : ℝ) * x ^ (221 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (3 / 112 : ℝ) + 221 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hx3 : x ^ (115 / 112 : ℝ) * x ^ (221 / 112 : ℝ) = x ^ 2 * x := by
        rw [← Real.rpow_add hx, show (115 / 112 : ℝ) + 221 / 112 = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hx2b : x ^ (115 / 112 : ℝ) * x ^ (109 / 112 : ℝ) = x ^ 2 := by
        rw [← Real.rpow_add hx, show (115 / 112 : ℝ) + 109 / 112 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hx3b : x ^ (227 / 112 : ℝ) * x ^ (109 / 112 : ℝ) = x ^ 2 * x := by
        rw [← Real.rpow_add hx, show (227 / 112 : ℝ) + 109 / 112 = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      have hy221 : y ^ (17 / 112 : ℝ) * y ^ (51 / 28 : ℝ) = y ^ (221 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hy109 : y ^ (17 / 112 : ℝ) * y ^ (23 / 28 : ℝ) = y ^ (109 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      symm
      calc (x ^ (3 / 112 : ℝ) + 1 / 8 * x ^ (115 / 112 : ℝ)) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
            254 / 100 * (x ^ (115 / 112 : ℝ) + 1 / 8 * x ^ (227 / 112 : ℝ)) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ))
          = ((x ^ (3 / 112 : ℝ) * x ^ (221 / 112 : ℝ)) + 1 / 8 * (x ^ (115 / 112 : ℝ) * x ^ (221 / 112 : ℝ))) * y ^ (221 / 112 : ℝ) +
            254 / 100 * ((x ^ (115 / 112 : ℝ) * x ^ (109 / 112 : ℝ)) + 1 / 8 * (x ^ (227 / 112 : ℝ) * x ^ (109 / 112 : ℝ))) * y ^ (109 / 112 : ℝ) := by ring
        _ = x ^ 2 * (1 + 1 / 8 * x) * (y ^ (17 / 112 : ℝ) * (y ^ (51 / 28 : ℝ) + 254 / 100 * y ^ (23 / 28 : ℝ))) := by
            rw [hx2, hx3, hx2b, hx3b, ← hy221, ← hy109]; ring
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ x ^ (3 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (115 / 112 : ℝ)))
      (mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ (254 / 100 : ℝ) * (x ^ (115 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (227 / 112 : ℝ))))
    have hx_115 : x ^ (115 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (1 : ℝ) ≤ 115 / 112); simpa using this
    have hx_227 : x ^ (227 / 112 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num : (2 : ℝ) ≤ 227 / 112)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hx_3 : x ^ (3 / 112 : ℝ) ≤ (3 / 112 : ℝ) * (8192 * x) + (109 / 112 : ℝ) * (7804 / 10000 : ℝ) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 3 / 112) (by norm_num : (0 : ℝ) ≤ 109 / 112)
        (by positivity : (0 : ℝ) ≤ 8192 * x) (by positivity : (0 : ℝ) ≤ (8192 : ℝ) ^ (-(3 / 109 : ℝ))) (by norm_num)
      have hlhs : (8192 * x) ^ (3 / 112 : ℝ) * ((8192 : ℝ) ^ (-(3 / 109 : ℝ))) ^ (109 / 112 : ℝ) = x ^ (3 / 112 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hx.le, ← Real.rpow_mul (by norm_num)]
        have h2e : (8192 : ℝ) ^ (3 / 112 : ℝ) * (8192 : ℝ) ^ (-(3 / 109 : ℝ) * (109 / 112 : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; norm_num
        calc (8192 : ℝ) ^ (3 / 112 : ℝ) * x ^ (3 / 112 : ℝ) * (8192 : ℝ) ^ (-(3 / 109 : ℝ) * (109 / 112 : ℝ))
            = ((8192 : ℝ) ^ (3 / 112 : ℝ) * (8192 : ℝ) ^ (-(3 / 109 : ℝ) * (109 / 112 : ℝ))) * x ^ (3 / 112 : ℝ) := by ring
          _ = x ^ (3 / 112 : ℝ) := by rw [h2e, one_mul]
      have h8b : (8192 : ℝ) ^ (-(3 / 109 : ℝ)) ≤ 7804 / 10000 := by
        apply le_rpow_of_pow_le (n := 109) (by decide) (by positivity) (by norm_num)
        rw [← Real.rpow_natCast ((8192 : ℝ) ^ (-(3 / 109 : ℝ))) 109, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hpoly : (394 / 100000 : ℝ) *
        ((x ^ (3 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (115 / 112 : ℝ)) * (10000 / 17277 : ℝ) +
         (254 / 100 : ℝ) * (x ^ (115 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (227 / 112 : ℝ)) * (10000 / 43293 : ℝ)) ≤
        (78786 / 100000 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 394 / 100000)
    linarith
  · -- Quad 3: 1 ≤ x, y ≤ 1
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ) ≤
        (x ^ (221 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (109 / 112 : ℝ)) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
        ((254 / 100 : ℝ) * (x ^ (109 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(3 / 112 : ℝ)))) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hx_a : x ^ (221 / 112 : ℝ) * x ^ (17 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx_b : x ^ (109 / 112 : ℝ) * x ^ (17 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx_c : x ^ (109 / 112 : ℝ) * x ^ (129 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx_d : x ^ (-(3 / 112 : ℝ)) * x ^ (129 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hy129 : y ^ (17 / 112 : ℝ) * y = y ^ (129 / 112 : ℝ) := by
        calc y ^ (17 / 112 : ℝ) * y = y ^ (17 / 112 : ℝ) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = y ^ ((17 / 112 : ℝ) + 1) := (Real.rpow_add hy _ _).symm
          _ = y ^ (129 / 112 : ℝ) := by congr 1; norm_num
      symm
      calc (x ^ (221 / 112 : ℝ) + 1 / 8 * x ^ (109 / 112 : ℝ)) * (x ^ (17 / 112 : ℝ) * y ^ (17 / 112 : ℝ)) +
            254 / 100 * (x ^ (109 / 112 : ℝ) + 1 / 8 * x ^ (-(3 / 112 : ℝ))) * (x ^ (129 / 112 : ℝ) * y ^ (129 / 112 : ℝ))
          = ((x ^ (221 / 112 : ℝ) * x ^ (17 / 112 : ℝ)) + 1 / 8 * (x ^ (109 / 112 : ℝ) * x ^ (17 / 112 : ℝ))) * y ^ (17 / 112 : ℝ) +
            254 / 100 * ((x ^ (109 / 112 : ℝ) * x ^ (129 / 112 : ℝ)) + 1 / 8 * (x ^ (-(3 / 112 : ℝ)) * x ^ (129 / 112 : ℝ))) * y ^ (129 / 112 : ℝ) := by ring
        _ = x ^ 2 * (x ^ (1 / 8 : ℝ) + 1 / 8 * x ^ (-(7 / 8 : ℝ))) * (y ^ (17 / 112 : ℝ) * (1 + 254 / 100 * y)) := by
            rw [hx_a, hx_b, hx_c, hx_d, ← hy129]; ring
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ x ^ (221 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (109 / 112 : ℝ)))
      (mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ (254 / 100 : ℝ) * (x ^ (109 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(3 / 112 : ℝ)))))
    have hx_m : x ^ (-(3 / 112 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : -(3 / 112 : ℝ) ≤ 0); simpa using this
    have hx_109 : x ^ (109 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (109 / 112 : ℝ) ≤ 1); simpa using this
    have hx_221 : x ^ (221 / 112 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (221 / 112 : ℝ) ≤ 2)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hpoly : (394 / 100000 : ℝ) *
        ((x ^ (221 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (109 / 112 : ℝ)) * (10000 / 17277 : ℝ) +
         (254 / 100 : ℝ) * (x ^ (109 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(3 / 112 : ℝ))) * (10000 / 43293 : ℝ)) ≤
        (78786 / 100000 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 394 / 100000)
    linarith
  · -- Quad 4: 1 ≤ x, 1 ≤ y
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ 2 * (x + 1) ^ (1 / 8 : ℝ) * y ^ (17 / 112 : ℝ) * (y + 1) ^ (51 / 28 : ℝ) ≤
        (x ^ (17 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(95 / 112 : ℝ))) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
        ((254 / 100 : ℝ) * (x ^ (129 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (17 / 112 : ℝ))) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ 2))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (17 / 112 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hx_a : x ^ (17 / 112 : ℝ) * x ^ (221 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx_b : x ^ (-(95 / 112 : ℝ)) * x ^ (221 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx_c : x ^ (129 / 112 : ℝ) * x ^ (109 / 112 : ℝ) = x ^ 2 * x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hx_d : x ^ (17 / 112 : ℝ) * x ^ (109 / 112 : ℝ) = x ^ 2 * x ^ (-(7 / 8 : ℝ)) := by
        rw [← Real.rpow_add hx, show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx]; norm_num
      have hy221 : y ^ (17 / 112 : ℝ) * y ^ (51 / 28 : ℝ) = y ^ (221 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      have hy109 : y ^ (17 / 112 : ℝ) * y ^ (23 / 28 : ℝ) = y ^ (109 / 112 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      symm
      calc (x ^ (17 / 112 : ℝ) + 1 / 8 * x ^ (-(95 / 112 : ℝ))) * (x ^ (221 / 112 : ℝ) * y ^ (221 / 112 : ℝ)) +
            254 / 100 * (x ^ (129 / 112 : ℝ) + 1 / 8 * x ^ (17 / 112 : ℝ)) * (x ^ (109 / 112 : ℝ) * y ^ (109 / 112 : ℝ))
          = ((x ^ (17 / 112 : ℝ) * x ^ (221 / 112 : ℝ)) + 1 / 8 * (x ^ (-(95 / 112 : ℝ)) * x ^ (221 / 112 : ℝ))) * y ^ (221 / 112 : ℝ) +
            254 / 100 * ((x ^ (129 / 112 : ℝ) * x ^ (109 / 112 : ℝ)) + 1 / 8 * (x ^ (17 / 112 : ℝ) * x ^ (109 / 112 : ℝ))) * y ^ (109 / 112 : ℝ) := by ring
        _ = x ^ 2 * (x ^ (1 / 8 : ℝ) + 1 / 8 * x ^ (-(7 / 8 : ℝ))) * (y ^ (17 / 112 : ℝ) * (y ^ (51 / 28 : ℝ) + 254 / 100 * y ^ (23 / 28 : ℝ))) := by
            rw [hx_a, hx_b, hx_c, hx_d, ← hy221, ← hy109]; ring
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ x ^ (17 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(95 / 112 : ℝ))))
      (mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ (254 / 100 : ℝ) * (x ^ (129 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (17 / 112 : ℝ))))
    have hx_m : x ^ (-(95 / 112 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : -(95 / 112 : ℝ) ≤ 0); simpa using this
    have hx_17 : x ^ (17 / 112 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (17 / 112 : ℝ) ≤ 1); simpa using this
    have hx_129 : x ^ (129 / 112 : ℝ) ≤ x ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (129 / 112 : ℝ) ≤ 2)
      simpa [show x ^ (2 : ℝ) = x ^ 2 by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hpoly : (394 / 100000 : ℝ) *
        ((x ^ (17 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (-(95 / 112 : ℝ))) * (10000 / 17277 : ℝ) +
         (254 / 100 : ℝ) * (x ^ (129 / 112 : ℝ) + (1 / 8 : ℝ) * x ^ (17 / 112 : ℝ)) * (10000 / 43293 : ℝ)) ≤
        (78786 / 100000 : ℝ) * ((560 * x ^ 2 + 7953 * x + 22) / 10000) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ (x * y + 1) ^ (17 / 8 : ℝ))
    have hK := mul_le_mul_of_nonneg_left (hden.trans hcomb) (by norm_num : (0 : ℝ) ≤ 394 / 100000)
    linarith

/-! #### Elementary finite-sum tail bound for `psiB375` (`C_tail = 319 / 25 = 12.76`) -/

private theorem finset_sum_union_le_r7 {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private theorem finset_sum_biUnion_le_r7 {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le_r7 _ _ f hf).trans (add_le_add le_rfl ih)

private theorem inv_pow98_le_telescope (k : Nat) (hk : 2 ≤ k) :
    (1 : ℝ) / ((k : ℝ) ^ (9 / 8 : ℝ)) ≤ 8 / (((k - 1 : Nat) : ℝ) ^ (1 / 8 : ℝ)) - 8 / ((k : ℝ) ^ (1 / 8 : ℝ)) := by
  have hk1 : (0 : ℝ) < ((k - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set a : ℝ := ((k - 1 : Nat) : ℝ) ^ (1 / 8 : ℝ)
  set b : ℝ := (k : ℝ) ^ (1 / 8 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hk1 _
  have hb : 0 < b := Real.rpow_pos_of_pos hk0 _
  have hab : a ≤ b := Real.rpow_le_rpow hk1.le (by exact_mod_cast (by omega : k - 1 ≤ k)) (by norm_num)
  have ha8 : a ^ 8 = ((k - 1 : Nat) : ℝ) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk1.le]; norm_num
  have hb8 : b ^ 8 = (k : ℝ) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hb9 : b ^ 9 = (k : ℝ) ^ (9 / 8 : ℝ) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
  have hsub1 : b ^ 8 - a ^ 8 = 1 := by
    rw [hb8, ha8]
    have : (k - 1 : Nat) + 1 = k := by omega
    have hR : (((k - 1 : Nat) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
    linarith
  have hfac : b ^ 8 - a ^ 8 = (b - a) * (b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
      b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7) := by ring
  have hsum_le : b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
      b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7 ≤ 8 * b ^ 7 := by
    have h1 : a ≤ b := hab
    have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha.le hab 3
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha.le hab 4
    have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha.le hab 5
    have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha.le hab 6
    have h7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ ha.le hab 7
    nlinarith [pow_nonneg hb.le 6, pow_nonneg hb.le 5, pow_nonneg hb.le 4, pow_nonneg hb.le 3, pow_nonneg hb.le 2]
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hstep : 1 ≤ (b - a) * (8 * b ^ 7) := by
    rw [← hsub1, hfac]; exact mul_le_mul_of_nonneg_left hsum_le hba_nn
  rw [← hb9]
  have hrhs : 8 / a - 8 / b = 8 * (b - a) / (a * b) := by field_simp
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have h9 : a * b ≤ b ^ 2 := by nlinarith
  have hmul : a * b * 1 ≤ b ^ 2 * ((b - a) * (8 * b ^ 7)) := mul_le_mul h9 hstep (by norm_num) (by positivity)
  linarith

private theorem sum_inv_pow98_Icc (A B : Nat) (hA : 1 ≤ A) :
    (∑ u ∈ Finset.Icc (A + 1) B, (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤
      8 / ((A : ℝ) ^ (1 / 8 : ℝ)) - 8 / (((max A B : Nat) : ℝ) ^ (1 / 8 : ℝ)) := by
  by_cases hAB : A ≤ B
  · rw [Nat.max_eq_right hAB]
    have hstrong : ∀ r, (∑ u ∈ Finset.Icc (A + 1) (A + r), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤
        8 / ((A : ℝ) ^ (1 / 8 : ℝ)) - 8 / (((A + r : Nat) : ℝ) ^ (1 / 8 : ℝ)) := by
      intro r
      induction r with
      | zero =>
        have hemp : Finset.Icc (A + 1) (A + 0) = ∅ := by ext x; simp
        rw [hemp]; simp
      | succ r' ihr =>
        have hins : Finset.Icc (A + 1) (A + (r' + 1)) = insert (A + r' + 1) (Finset.Icc (A + 1) (A + r')) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have ht := inv_pow98_le_telescope (A + r' + 1) (by omega)
        have hsub : (A + r' + 1 - 1 : Nat) = A + r' := by omega
        have hadd : A + (r' + 1) = A + r' + 1 := by omega
        rw [hsub] at ht; rw [hadd]; linarith
    have h := hstrong (B - A)
    rwa [show A + (B - A) = B by omega] at h
  · rw [Nat.max_eq_left (by omega)]
    have hemp : Finset.Icc (A + 1) B = ∅ := by ext x; simp; omega
    rw [hemp]; simp

private theorem sum_inv_pow98_le (M : Nat) :
    (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤ 869 / 100 := by
  have hsub : Finset.Icc 1 M ⊆ ({1, 2, 3, 4} : Finset Nat) ∪ Finset.Icc 5 M := by
    intro x hx; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; omega
  have h1 : (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤
      (∑ u ∈ ({1, 2, 3, 4} : Finset Nat), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) +
      (∑ u ∈ Finset.Icc 5 M, (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (finset_sum_union_le_r7 _ _ _ (fun _ => by positivity))
  have htail : (∑ u ∈ Finset.Icc 5 M, (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤ 8 / (4 : ℝ) ^ (1 / 8 : ℝ) := by
    have h := sum_inv_pow98_Icc 4 M (by decide)
    have hnn : 0 ≤ 8 / ((max 4 M : Nat) : ℝ) ^ (1 / 8 : ℝ) := by positivity
    simpa only [Nat.cast_ofNat] using (h.trans (by linarith))
  have h2 : (2181 / 1000 : ℝ) ≤ (2 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h3 : (3441 / 1000 : ℝ) ≤ (3 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : (4756 / 1000 : ℝ) ≤ (4 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((4 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4_18 : (1189 / 1000 : ℝ) ≤ (4 : ℝ) ^ (1 / 8 : ℝ) := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h14 : (∑ u ∈ ({1, 2, 3, 4} : Finset Nat), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤
      1 + 1000 / 2181 + 1000 / 3441 + 1000 / 4756 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast; rw [Real.one_rpow]
    have d2 : (1 : ℝ) / (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 1000 / 2181 := by
      rw [show (1000 / 2181 : ℝ) = 1 / (2181 / 1000) by norm_num]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
    have d3 : (1 : ℝ) / (3 : ℝ) ^ (9 / 8 : ℝ) ≤ 1000 / 3441 := by
      rw [show (1000 / 3441 : ℝ) = 1 / (3441 / 1000) by norm_num]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    have d4 : (1 : ℝ) / (4 : ℝ) ^ (9 / 8 : ℝ) ≤ 1000 / 4756 := by
      rw [show (1000 / 4756 : ℝ) = 1 / (4756 / 1000) by norm_num]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
    linarith
  have ht2 : 8 / (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 8000 / 1189 := by
    rw [show (8000 / 1189 : ℝ) = 8 / (1189 / 1000) by norm_num]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4_18
  linarith

private theorem inv_pow218_le_telescope (s : Nat) (hs : 2 ≤ s) :
    (1 : ℝ) / ((s : ℝ) ^ (21 / 8 : ℝ)) ≤
      (8 / 13 : ℝ) / (((s - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ)) - (8 / 13 : ℝ) / ((s : ℝ) ^ (13 / 8 : ℝ)) := by
  have hs1 : (0 : ℝ) < ((s - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  set a : ℝ := ((s - 1 : Nat) : ℝ) ^ (1 / 8 : ℝ)
  set b : ℝ := (s : ℝ) ^ (1 / 8 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hs1 _
  have hb : 0 < b := Real.rpow_pos_of_pos hs0 _
  have hab : a ≤ b := Real.rpow_le_rpow hs1.le (by exact_mod_cast (by omega : s - 1 ≤ s)) (by norm_num)
  have ha8 : a ^ 8 = ((s - 1 : Nat) : ℝ) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs1.le]; norm_num
  have hb8 : b ^ 8 = (s : ℝ) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have ha13 : a ^ 13 = ((s - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs1.le]; norm_num
  have hb13 : b ^ 13 = (s : ℝ) ^ (13 / 8 : ℝ) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hb21 : b ^ 21 = (s : ℝ) ^ (21 / 8 : ℝ) := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hsub1 : b ^ 8 - a ^ 8 = 1 := by
    rw [hb8, ha8]
    have : (s - 1 : Nat) + 1 = s := by omega
    have hR : (((s - 1 : Nat) : ℝ) + 1) = (s : ℝ) := by exact_mod_cast this
    linarith
  have hfac8 : b ^ 8 - a ^ 8 = (b - a) * (b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
      b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7) := by ring
  have hfac13 : b ^ 13 - a ^ 13 = (b - a) * (b ^ 12 + b ^ 11 * a + b ^ 10 * a ^ 2 + b ^ 9 * a ^ 3 +
      b ^ 8 * a ^ 4 + b ^ 7 * a ^ 5 + b ^ 6 * a ^ 6 + b ^ 5 * a ^ 7 + b ^ 4 * a ^ 8 +
      b ^ 3 * a ^ 9 + b ^ 2 * a ^ 10 + b * a ^ 11 + a ^ 12) := by ring
  have hS8_le : b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
      b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7 ≤ 8 * b ^ 7 := by
    have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha.le hab 3
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha.le hab 4
    have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha.le hab 5
    have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha.le hab 6
    have h7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ ha.le hab 7
    nlinarith [pow_nonneg hb.le 6, pow_nonneg hb.le 5, pow_nonneg hb.le 4, pow_nonneg hb.le 3, pow_nonneg hb.le 2]
  have hS13_ge : 13 * a ^ 12 ≤ b ^ 12 + b ^ 11 * a + b ^ 10 * a ^ 2 + b ^ 9 * a ^ 3 +
      b ^ 8 * a ^ 4 + b ^ 7 * a ^ 5 + b ^ 6 * a ^ 6 + b ^ 5 * a ^ 7 + b ^ 4 * a ^ 8 +
      b ^ 3 * a ^ 9 + b ^ 2 * a ^ 10 + b * a ^ 11 + a ^ 12 := by
    have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha.le hab 3
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha.le hab 4
    have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha.le hab 5
    have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha.le hab 6
    have h7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ ha.le hab 7
    have h8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ ha.le hab 8
    have h9 : a ^ 9 ≤ b ^ 9 := pow_le_pow_left₀ ha.le hab 9
    have h10 : a ^ 10 ≤ b ^ 10 := pow_le_pow_left₀ ha.le hab 10
    have h11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ ha.le hab 11
    have h12 : a ^ 12 ≤ b ^ 12 := pow_le_pow_left₀ ha.le hab 12
    nlinarith [pow_nonneg ha.le 11, pow_nonneg ha.le 10, pow_nonneg ha.le 9, pow_nonneg ha.le 8,
               pow_nonneg ha.le 7, pow_nonneg ha.le 6, pow_nonneg ha.le 5, pow_nonneg ha.le 4,
               pow_nonneg ha.le 3, pow_nonneg ha.le 2]
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : 13 * a ^ 13 * (b ^ 8 - a ^ 8) ≤ 8 * b ^ 8 * (b ^ 13 - a ^ 13) := by
    rw [hfac8, hfac13]
    have hL : 13 * a ^ 13 * ((b - a) * (b ^ 7 + b ^ 6 * a + b ^ 5 * a ^ 2 + b ^ 4 * a ^ 3 +
        b ^ 3 * a ^ 4 + b ^ 2 * a ^ 5 + b * a ^ 6 + a ^ 7)) ≤ 104 * (b - a) * a ^ 13 * b ^ 7 := by
      have := mul_le_mul_of_nonneg_left hS8_le (by positivity : 0 ≤ 13 * a ^ 13 * (b - a))
      linarith
    have hR : 104 * (b - a) * a ^ 12 * b ^ 8 ≤ 8 * b ^ 8 * ((b - a) * (b ^ 12 + b ^ 11 * a + b ^ 10 * a ^ 2 + b ^ 9 * a ^ 3 +
        b ^ 8 * a ^ 4 + b ^ 7 * a ^ 5 + b ^ 6 * a ^ 6 + b ^ 5 * a ^ 7 + b ^ 4 * a ^ 8 +
        b ^ 3 * a ^ 9 + b ^ 2 * a ^ 10 + b * a ^ 11 + a ^ 12)) := by
      have := mul_le_mul_of_nonneg_left hS13_ge (by positivity : 0 ≤ 8 * b ^ 8 * (b - a))
      linarith
    have hM : 104 * (b - a) * a ^ 13 * b ^ 7 ≤ 104 * (b - a) * a ^ 12 * b ^ 8 := by
      have : 104 * (b - a) * a ^ 12 * b ^ 8 - 104 * (b - a) * a ^ 13 * b ^ 7 = 104 * (b - a) ^ 2 * a ^ 12 * b ^ 7 := by ring
      have : 0 ≤ 104 * (b - a) ^ 2 * a ^ 12 * b ^ 7 := by positivity
      linarith
    linarith
  rw [hsub1, mul_one] at h1
  rw [← hb21, ← ha13, ← hb13]
  have hrhs : (8 / 13 : ℝ) / a ^ 13 - (8 / 13 : ℝ) / b ^ 13 = 8 * (b ^ 13 - a ^ 13) / (13 * a ^ 13 * b ^ 13) := by field_simp
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ b ^ 13)
  linarith [show 8 * b ^ 8 * (b ^ 13 - a ^ 13) * b ^ 13 = 8 * (b ^ 13 - a ^ 13) * b ^ 21 by ring]

private theorem sum_inv_pow218_le (X M : Nat) (hX : 2 ≤ X) :
    (∑ s ∈ Finset.Icc X M, (1 : ℝ) / ((s : ℝ) ^ (21 / 8 : ℝ))) ≤
      (8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ)) := by
  by_cases hXM : X ≤ M
  · have hstrong : ∀ r, (∑ s ∈ Finset.Icc X (X + r), (1 : ℝ) / ((s : ℝ) ^ (21 / 8 : ℝ))) ≤
        (8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ)) - (8 / 13 : ℝ) / (((X + r : Nat) : ℝ) ^ (13 / 8 : ℝ)) := by
      intro r
      induction r with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
        exact inv_pow218_le_telescope X hX
      | succ r' ihr =>
        have hins : Finset.Icc X (X + (r' + 1)) = insert (X + r' + 1) (Finset.Icc X (X + r')) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have ht := inv_pow218_le_telescope (X + r' + 1) (by omega)
        have hsub : (X + r' + 1 - 1 : Nat) = X + r' := by omega
        have hadd : X + (r' + 1) = X + r' + 1 := by omega
        rw [hsub] at ht; rw [hadd]; linarith
    have h := hstrong (M - X)
    rw [show X + (M - X) = M by omega] at h
    have hnn : 0 ≤ (8 / 13 : ℝ) / ((M : ℝ) ^ (13 / 8 : ℝ)) := by positivity
    linarith
  · have hemp : Finset.Icc X M = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity

private theorem inner_uv_sum_le_375 (s : Nat) (hs : 2 ^ 20 ≤ s) :
    (∑ u ∈ Finset.Icc 1 (s - 1), (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ))) ≤
      (2071 / 100 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  let f : Nat → ℝ := fun u => (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ))
  have hf_nn : ∀ u, 0 ≤ f u := fun u => by dsimp only [f]; positivity
  have hpart : (∑ u ∈ Finset.Icc 1 (s - 1), f u) ≤ 2 * (∑ u ∈ Finset.Icc 1 (s / 2), f u) := by
    have hsub : Finset.Icc 1 (s - 1) ⊆ Finset.Icc 1 (s / 2) ∪ (Finset.Icc 1 (s / 2)).image (fun u => s - u) := by
      intro x hx
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image] at hx ⊢
      by_cases hle : x ≤ s / 2
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨s - x, ⟨by omega, by omega⟩, by omega⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans
      (finset_sum_union_le_r7 _ _ f hf_nn)
    have h2 : (∑ x ∈ (Finset.Icc 1 (s / 2)).image (fun u => s - u), f x) ≤ ∑ u ∈ Finset.Icc 1 (s / 2), f u := by
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => hf_nn _)).trans (le_of_eq (Finset.sum_congr rfl fun u hu => ?_))
      have hu' := Finset.mem_Icc.mp hu
      have hssu : s - (s - u) = u := by omega
      dsimp only [f]; rw [hssu, mul_comm ((s - u : Nat) : ℝ) (u : ℝ)]
    linarith
  have hsplit2 : (∑ u ∈ Finset.Icc 1 (s / 2), f u) ≤
      (∑ u ∈ Finset.Icc 1 (s / 16), f u) + (∑ u ∈ Finset.Icc (s / 16 + 1) (s / 2), f u) := by
    have hsub : Finset.Icc 1 (s / 2) ⊆ Finset.Icc 1 (s / 16) ∪ Finset.Icc (s / 16 + 1) (s / 2) := by
      intro x hx; simp only [Finset.mem_Icc, Finset.mem_union] at hx ⊢; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans (finset_sum_union_le_r7 _ _ f hf_nn)
  have h16_15 : (16 / 15 : ℝ) ^ (9 / 8 : ℝ) ≤ 1076 / 1000 := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((16 / 15 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2_98 : (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 2182 / 1000 := by
    apply le_rpow_of_pow_le (n := 8) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have hA : (∑ u ∈ Finset.Icc 1 (s / 16), f u) ≤ (1076 / 1000 : ℝ) * (869 / 100) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by
    have hterm : ∀ u ∈ Finset.Icc 1 (s / 16),
        f u ≤ ((1076 / 1000 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ))) * ((1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) := by
      intro u hu
      have hu' := Finset.mem_Icc.mp hu
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
      have hge : (15 : ℝ) * (s : ℝ) ≤ 16 * ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 15 * s ≤ 16 * (s - u))
      have h15 : (15 / 16 : ℝ) * (s : ℝ) ≤ ((s - u : Nat) : ℝ) := by linarith
      have hinv : (1 : ℝ) / (((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ)) ≤ (1076 / 1000 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by
        have hp := Real.rpow_le_rpow (by positivity) h15 (by norm_num : (0 : ℝ) ≤ 9 / 8)
        rw [Real.mul_rpow (by norm_num) hs0.le] at hp
        have h16 : (1 : ℝ) / ((15 / 16 : ℝ) ^ (9 / 8 : ℝ)) = (16 / 15 : ℝ) ^ (9 / 8 : ℝ) := by
          rw [show (15 / 16 : ℝ) = (16 / 15 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num), one_div, inv_inv]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle1 : (s : ℝ) ^ (9 / 8 : ℝ) ≤ (16 / 15 : ℝ) ^ (9 / 8 : ℝ) * ((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ) := by
          rw [← h16]; rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        nlinarith [mul_le_mul_of_nonneg_right h16_15 (by positivity : 0 ≤ ((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ))]
      dsimp only [f]
      rw [Real.mul_rpow huR.le hvR.le]
      have hid : (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ) * ((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ)) =
          ((1 : ℝ) / (((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ))) * ((1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) := by field_simp
      rw [hid]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have h1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_pow98_le (s / 16)) (by positivity : (0 : ℝ) ≤ (1076 / 1000 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)))
    exact (h1.trans h2).trans_eq (by ring)
  have hB : (∑ u ∈ Finset.Icc (s / 16 + 1) (s / 2), f u) ≤
      (2182 / 1000 : ℝ) * (4582 / 10000) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by
    have hterm : ∀ u ∈ Finset.Icc (s / 16 + 1) (s / 2),
        f u ≤ ((2182 / 1000 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ))) * ((1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) := by
      intro u hu
      have hu' := Finset.mem_Icc.mp hu
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
      have h2v : (s : ℝ) / 2 ≤ ((s - u : Nat) : ℝ) := by
        have : s ≤ 2 * (s - u) := by omega
        have hR : (s : ℝ) ≤ 2 * ((s - u : Nat) : ℝ) := by exact_mod_cast this
        linarith
      have hinv : (1 : ℝ) / (((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ)) ≤ (2182 / 1000 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by
        have hp := Real.rpow_le_rpow (by positivity) h2v (by norm_num : (0 : ℝ) ≤ 9 / 8)
        rw [Real.div_rpow hs0.le (by norm_num)] at hp
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle1 : (s : ℝ) ^ (9 / 8 : ℝ) ≤ (2 : ℝ) ^ (9 / 8 : ℝ) * ((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at hp; linarith
        nlinarith [mul_le_mul_of_nonneg_right h2_98 (by positivity : 0 ≤ ((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ))]
      dsimp only [f]
      rw [Real.mul_rpow huR.le hvR.le]
      have hid : (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ) * ((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ)) =
          ((1 : ℝ) / (((s - u : Nat) : ℝ) ^ (9 / 8 : ℝ))) * ((1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) := by field_simp
      rw [hid]
      exact mul_le_mul_of_nonneg_right hinv (by positivity)
    have h1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have htel := sum_inv_pow98_Icc (s / 16) (s / 2) (by omega)
    rw [Nat.max_eq_right (by omega : s / 16 ≤ s / 2)] at htel
    -- Bound 8 / (s/16)^(1/8) - 8 / (s/2)^(1/8) ≤ 4582 / 10000:
    have hs16_pos : (0 : ℝ) < ((s / 16 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s / 16)
    have hs2_pos : (0 : ℝ) < ((s / 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s / 2)
    have hs16_lo : (65535 / 65536 : ℝ) * ((s : ℝ) / 16) ≤ ((s / 16 : Nat) : ℝ) := by
      have h16 : s - 15 ≤ 16 * (s / 16) := by omega
      have h65 : 65535 * s ≤ 65536 * 16 * (s / 16) := by omega
      have hR : (65535 : ℝ) * (s : ℝ) ≤ 65536 * 16 * ((s / 16 : Nat) : ℝ) := by exact_mod_cast h65
      linarith
    have hs2_hi : ((s / 2 : Nat) : ℝ) ≤ (s : ℝ) / 2 := by
      have : 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
      have hR : (2 : ℝ) * ((s / 2 : Nat) : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    have h_s16_ge4 : (4 : ℝ) ≤ ((s : ℝ) / 16) ^ (1 / 8 : ℝ) := by
      apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
      rw [← Real.rpow_natCast (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by positivity)]
      have hge : (65536 : ℝ) ≤ (s : ℝ) / 16 := by
        have hR : (1048576 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1048576 ≤ s by omega)
        linarith
      norm_num; linarith
    have h_c1 : (1 : ℝ) / (((s / 16 : Nat) : ℝ) ^ (1 / 8 : ℝ)) ≤ (10001 / 10000 : ℝ) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) := by
      have hc : (1 : ℝ) ≤ (10001 / 10000 : ℝ) * (65535 / 65536 : ℝ) ^ (1 / 8 : ℝ) := by
        apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
        rw [mul_pow, ← Real.rpow_natCast ((65535 / 65536 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
      have hp := Real.rpow_le_rpow (by positivity) hs16_lo (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ((s : ℝ) / 16) ^ (1 / 8 : ℝ))
      nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 10001 / 10000)]
    have h_c2 : (771 / 1000 : ℝ) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) ≤ (1 : ℝ) / (((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ)) := by
      have h8_lo : (771 / 1000 : ℝ) * (8 : ℝ) ^ (1 / 8 : ℝ) ≤ 1 := by
        apply le_rpow_of_pow_le (n := 8) (by decide) (by positivity) (by norm_num)
        rw [mul_pow, ← Real.rpow_natCast ((8 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
      have hp := Real.rpow_le_rpow hs2_pos.le hs2_hi (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have h8eq : ((s : ℝ) / 2) ^ (1 / 8 : ℝ) = (8 : ℝ) ^ (1 / 8 : ℝ) * ((s : ℝ) / 16) ^ (1 / 8 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
      rw [h8eq] at hp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm := mul_le_mul_of_nonneg_right h8_lo (by positivity : 0 ≤ ((s : ℝ) / 16) ^ (1 / 8 : ℝ))
      nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 771 / 1000)]
    have hdiff_tel : 8 / (((s / 16 : Nat) : ℝ) ^ (1 / 8 : ℝ)) - 8 / (((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ)) ≤ 4582 / 10000 := by
      have hsub1 : 8 / (((s / 16 : Nat) : ℝ) ^ (1 / 8 : ℝ)) - 8 / (((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ)) ≤
          8 * (10001 / 10000 - 771 / 1000 : ℝ) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) := by
        have hA' : 8 / (((s / 16 : Nat) : ℝ) ^ (1 / 8 : ℝ)) ≤ (8 * (10001 / 10000 : ℝ)) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left h_c1 (by norm_num : (0 : ℝ) ≤ 8)
          ring_nf at this ⊢; linarith
        have hB' : (8 * (771 / 1000 : ℝ)) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) ≤ 8 / (((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left h_c2 (by norm_num : (0 : ℝ) ≤ 8)
          ring_nf at this ⊢; linarith
        linarith [show (8 * (10001 / 10000 : ℝ)) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) -
            (8 * (771 / 1000 : ℝ)) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) =
            8 * (10001 / 10000 - 771 / 1000 : ℝ) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) by ring]
      have hdiv4 : 8 * (10001 / 10000 - 771 / 1000 : ℝ) / (((s : ℝ) / 16) ^ (1 / 8 : ℝ)) ≤
          8 * (10001 / 10000 - 771 / 1000 : ℝ) / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_s16_ge4
      linarith [show (8 * (10001 / 10000 - 771 / 1000 : ℝ) / 4 : ℝ) = 4582 / 10000 by norm_num]
    have h2 := mul_le_mul_of_nonneg_left (htel.trans hdiff_tel) (by positivity : (0 : ℝ) ≤ (2182 / 1000 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)))
    exact (h1.trans h2).trans_eq (by ring)
  have hcomb : (∑ u ∈ Finset.Icc 1 (s - 1), f u) ≤
      (2 * ((1076 / 1000 : ℝ) * (869 / 100) + (2182 / 1000) * (4582 / 10000))) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by
    have : (1076 / 1000 : ℝ) * (869 / 100) / ((s : ℝ) ^ (9 / 8 : ℝ)) +
        (2182 / 1000 : ℝ) * (4582 / 10000) / ((s : ℝ) ^ (9 / 8 : ℝ)) =
        ((1076 / 1000 : ℝ) * (869 / 100) + (2182 / 1000) * (4582 / 10000)) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by ring
    have : 2 * (((1076 / 1000 : ℝ) * (869 / 100) + (2182 / 1000) * (4582 / 10000)) / ((s : ℝ) ^ (9 / 8 : ℝ))) =
        (2 * ((1076 / 1000 : ℝ) * (869 / 100) + (2182 / 1000) * (4582 / 10000))) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by ring
    linarith
  exact hcomb.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem psiB375_tail_sum_le (X N : Nat) (hX : 2 ^ 20 ≤ X) :
    (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => X ≤ p.1 + p.2),
      psiB375 (p.1 : ℝ) (p.2 : ℝ)) ≤ (319 / 25 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ)) := by
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => X ≤ p.1 + p.2)
  have hcov : S ⊆ (Finset.Icc X (2 * N)).biUnion (fun s => (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u))) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_Icc.mpr ⟨hp.2, by omega⟩,
      Finset.mem_image.mpr ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1.1.1, by omega⟩, Prod.ext rfl (by omega)⟩⟩
  have h1 : (∑ p ∈ S, psiB375 (p.1 : ℝ) (p.2 : ℝ)) ≤
      ∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375 (p.1 : ℝ) (p.2 : ℝ) := by
    have hnn_p : ∀ p : Nat × Nat, 0 ≤ (if 0 < p.1 ∧ 0 < p.2 then psiB375 (p.1 : ℝ) (p.2 : ℝ) else 0) := fun p => by
      split_ifs with hp
      · exact (psiB375_pos (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)).le
      · exact le_rfl
    have hS_eq : (∑ p ∈ S, psiB375 (p.1 : ℝ) (p.2 : ℝ)) =
        ∑ p ∈ S, (if 0 < p.1 ∧ 0 < p.2 then psiB375 (p.1 : ℝ) (p.2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p hp => by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [if_pos ⟨by omega, by omega⟩]
    have hR_eq : (∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)),
          (if 0 < p.1 ∧ 0 < p.2 then psiB375 (p.1 : ℝ) (p.2 : ℝ) else 0)) =
        ∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375 (p.1 : ℝ) (p.2 : ℝ) :=
      Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have hs' := Finset.mem_Icc.mp hs; have hu' := Finset.mem_Icc.mp hu
        rw [if_pos ⟨by omega, by omega⟩]
    rw [hS_eq, ← hR_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => hnn_p p)).trans
      (finset_sum_biUnion_le_r7 _ _ _ hnn_p)
  have hper_s : ∀ s ∈ Finset.Icc X (2 * N),
      (∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375 (p.1 : ℝ) (p.2 : ℝ)) ≤
        ((1001 / 1000 : ℝ) * (2071 / 100)) / ((s : ℝ) ^ (21 / 8 : ℝ)) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hs20 : 2 ^ 20 ≤ s := le_trans hX hs'.1
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hss : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs0
    have himg : (∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375 (p.1 : ℝ) (p.2 : ℝ)) ≤
        ∑ u ∈ Finset.Icc 1 (s - 1), psiB375 (u : ℝ) ((s - u : Nat) : ℝ) :=
      Finset.sum_image_le_of_nonneg (fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have hu' := Finset.mem_Icc.mp hu
        exact (psiB375_pos (by exact_mod_cast (by omega : 0 < u)) (by exact_mod_cast (by omega : 0 < s - u))).le)
    have hup : (∑ u ∈ Finset.Icc 1 (s - 1), psiB375 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
        ((1001 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) *
          (∑ u ∈ Finset.Icc 1 (s - 1), (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' := Finset.mem_Icc.mp hu
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
      have hadd : (u : ℝ) + ((s - u : Nat) : ℝ) = (s : ℝ) := by exact_mod_cast (by omega : u + (s - u) = s)
      have hpu := psiB375_upper huR hvR
      rw [hadd] at hpu
      exact hpu.trans_eq (by
        have := Real.rpow_pos_of_pos (mul_pos huR hvR) (9 / 8 : ℝ)
        field_simp)
    have hin := inner_uv_sum_le_375 s hs20
    have h2 := (himg.trans hup).trans (mul_le_mul_of_nonneg_left hin (by positivity))
    have h21 : ((s : ℝ) * Real.sqrt (s : ℝ)) * (s : ℝ) ^ (9 / 8 : ℝ) = (s : ℝ) ^ (21 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (s : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
    refine h2.trans_eq ?_
    rw [div_mul_div_comm, h21]
  have h2 := h1.trans (Finset.sum_le_sum hper_s)
  have h3 : (∑ s ∈ Finset.Icc X (2 * N), ((1001 / 1000 : ℝ) * (2071 / 100)) / ((s : ℝ) ^ (21 / 8 : ℝ))) =
      ((1001 / 1000 : ℝ) * (2071 / 100)) * (∑ s ∈ Finset.Icc X (2 * N), (1 : ℝ) / ((s : ℝ) ^ (21 / 8 : ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [h3] at h2
  have htel := sum_inv_pow218_le X (2 * N) (by omega)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left htel (by norm_num))
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXm1 : (0 : ℝ) < ((X - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
  have hX1 : (1048575 / 1048576 : ℝ) * (X : ℝ) ≤ ((X - 1 : Nat) : ℝ) := by
    have : 1048575 * X ≤ 1048576 * (X - 1) := by omega
    have hR : (1048575 : ℝ) * (X : ℝ) ≤ 1048576 * ((X - 1 : Nat) : ℝ) := by exact_mod_cast this
    linarith
  have hrat13 : (1 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ)) ≤ (100001 / 100000 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ)) := by
    have hc : (1 : ℝ) ≤ (100001 / 100000 : ℝ) * (1048575 / 1048576 : ℝ) ^ (13 / 8 : ℝ) := by
      apply le_rpow_of_pow_le (n := 8) (by decide) (by norm_num) (by positivity)
      rw [mul_pow, ← Real.rpow_natCast ((1048575 / 1048576 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
    have hp := Real.rpow_le_rpow (by positivity) hX1 (by norm_num : (0 : ℝ) ≤ 13 / 8)
    rw [Real.mul_rpow (by norm_num) hX0.le] at hp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (X : ℝ) ^ (13 / 8 : ℝ))
    nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 100001 / 100000)]
  have hfin : ((1001 / 1000 : ℝ) * (2071 / 100)) * ((8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ))) ≤
      (319 / 25 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ)) := by
    have h5 : ((1001 / 1000 : ℝ) * (2071 / 100)) * ((8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ))) =
        ((1001 / 1000 : ℝ) * (2071 / 100) * (8 / 13)) * ((1 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ))) := by ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left hrat13 (by norm_num : (0 : ℝ) ≤ (1001 / 1000 : ℝ) * (2071 / 100) * (8 / 13))
    have hnum : (1001 / 1000 : ℝ) * (2071 / 100) * (8 / 13) * (100001 / 100000) ≤ 319 / 25 := by norm_num
    have h7 := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (13 / 8 : ℝ))
    linarith [show ((1001 / 1000 : ℝ) * (2071 / 100) * (8 / 13)) * ((100001 / 100000 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ))) =
        ((1001 / 1000 : ℝ) * (2071 / 100) * (8 / 13) * (100001 / 100000)) / ((X : ℝ) ^ (13 / 8 : ℝ)) by ring]
  exact h4.trans hfin

/-! #### Part B Theorem: `badDrop_k0_zero_gtS1_card_R7` & `evalBadDropTailStepR7` -/

theorem badDrop_k0_zero_gtS1_card_R7 (m i d g : Nat) (T0 : ℝ)
    (hm : 1 + m < i) (hd : d ≤ 236) (hT0 : 0 < T0) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (100000 / 394 : ℝ) * (2 : ℝ) ^ 288 * phiF2125 2 1 * rhoF2125 ^ m * T0 ^ (17 / 14 : ℝ) +
      (957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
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
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((100000 / 394 : ℝ) * (2 : ℝ) ^ 288 * phiF2125 2 1 * rhoF2125 ^ m * T0 ^ (17 / 14 : ℝ)) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S2 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper_γ : ∀ γ ∈ pathsOf allKinds m,
        ((S2.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (100000 / 394 : ℝ) * (2 : ℝ) ^ 544 * T0 ^ (17 / 14 : ℝ) * phiF2125 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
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
        have hcoup := coupling_lower_2125_375 hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1)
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
        have hphiF_pos := phiF2125_pos hC_R hD_R
        have h1 : (394 / 100000 : ℝ) ≤ phiF2125 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * T0 ^ (17 / 14 : ℝ) * (2 : ℝ) ^ 544 :=
          hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_pow hphiF_pos.le) hpow544 (by positivity) (by positivity))
        have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
        have h2 : (1 : ℝ) ≤ (100000 / 394 : ℝ) * (2 : ℝ) ^ 544 * T0 ^ (17 / 14 : ℝ) * phiF2125 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
          have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 100000 / 394)
          have heq1 : (100000 / 394 : ℝ) * (394 / 100000 : ℝ) = 1 := by norm_num
          have heq2 : (100000 / 394 : ℝ) * (phiF2125 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * T0 ^ (17 / 14 : ℝ) * (2 : ℝ) ^ 544) =
              (100000 / 394 : ℝ) * (2 : ℝ) ^ 544 * T0 ^ (17 / 14 : ℝ) * phiF2125 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
            generalize (2 : ℝ) ^ 544 = P544; ring
          rwa [heq1, heq2] at hm'
        exact hcard1.trans h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF2125_pos hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF2125 rhoF2125 (by unfold rhoF2125; norm_num) (fun _ _ hC hD => phiF2125_contract hC hD) m 2 1 (by omega) (by omega))
      (by positivity))
    refine h2.trans_eq ?_
    have hpow : (2 : ℝ) ^ 544 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 288 := by
      rw [show (544 : Nat) = 256 + 288 from rfl, pow_add]
    rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 288 = P288; ring
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((957 / 100 : ℝ) * rhoB375 ^ (i - t) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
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
          ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * (rhoB375 ^ Lb * psiB375 (uv.1 : ℝ) (uv.2 : ℝ)) := by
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
      have htree := sum_pathsAll_B psiB375 rhoB375 (by unfold rhoB375; norm_num) (fun _ _ hu hv => psiB375_contract hu hv) Lb uv.1 uv.2 hu1 hv1
      rw [Prod.mk.eta, mul_comm (psiB375 (uv.1 : ℝ) (uv.2 : ℝ))] at htree
      exact hsum1.trans (mul_le_mul_of_nonneg_left htree (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)) hT0.le))
    have hsum_all := hcard_end.trans (Finset.sum_le_sum hper_uv)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    have hpow20 : 2 ^ 20 ≤ 2 ^ (256 - d) := Nat.pow_le_pow_right (by decide) (by omega)
    have htail := psiB375_tail_sum_le (2 ^ (256 - d)) Np hpow20
    have hcomb := hsum_all.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (pow_nonneg (by unfold rhoB375; norm_num : (0 : ℝ) ≤ rhoB375) Lb)) (by positivity))
    refine hcomb.trans_eq ?_
    push_cast; field_simp; ring
  exact hsplit.trans ((add_le_add hS2 hS3).trans_eq (by rw [mul_add]))

/-! #### Round 7 DyadicHi Evaluator (`evalBadDropTailStepR7` & `evalBadDropRangeK0ZeroR7`) -/

def invPow8Num : Nat → Nat
  | 0 => 1000000 | 1 => 917005 | 2 => 840897 | 3 => 771106
  | 4 => 707107  | 5 => 648420 | 6 => 594604 | _ => 545254

def invPow28Num : Nat → Nat
  | 0  => 1000000 | 1  => 975549 | 2  => 951696 | 3  => 928425 | 4  => 905724 | 5  => 883578 | 6  => 861973
  | 7  => 840897  | 8  => 820336 | 9  => 800278 | 10 => 780710 | 11 => 761620 | 12 => 742998 | 13 => 724830
  | 14 => 707107  | 15 => 689818 | 16 => 672951 | 17 => 656496 | 18 => 640444 | 19 => 624784 | 20 => 609507
  | 21 => 594604  | 22 => 580065 | 23 => 565882 | 24 => 552045 | 25 => 538547 | 26 => 525379 | _  => 512533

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

def d_S2facR7 : DyadicHi := DyadicHi.ofRat 100000 394
def d_phiF2125_21 : DyadicHi := DyadicHi.ofRat 1784262 1000000
def d_rhoF2125 : DyadicHi := DyadicHi.ofRat 9485 10000
def d_S3facR7 : DyadicHi := DyadicHi.ofRat 957 100
def d_rhoB375 : DyadicHi := DyadicHi.ofRat 4622 10000
def d_s2BaseR7_216 : DyadicHi := (d_S2facR7.mul (d_phiF2125_21.mul (d_rhoF2125.pow 216))).shift 288

/-- Evaluate `s2 * 2^(-17*k/28) + s3 * 2^(k/2)` for `T0 = 2^(-k/2)`. -/
def evalTailCandR7 (s2 s3 : DyadicHi) (k : Int) : DyadicHi :=
  let n2 : Int := 17 * k
  let q2 : Int := n2.ediv 28
  let r2 : Nat := (n2.emod 28).toNat
  let t2 := (s2.mul (DyadicHi.ofRat (invPow28Num r2) 1000000)).shift (-q2)
  let q3 : Int := k.ediv 2
  let r3 : Nat := (k.emod 2).toNat
  let f3 := if r3 = 0 then DyadicHi.one else DyadicHi.ofRat 1414214 1000000
  let t3 := (s3.mul f3).shift q3
  t2.add t3

def evalBadDropTailStepR7 (m i d : Nat) : DyadicHi :=
  if 1 + m < i ∧ d ≤ 236 then
    let s2 := if m = 216 then d_s2BaseR7_216 else (d_S2facR7.mul (d_phiF2125_21.mul (d_rhoF2125.pow m))).shift 288
    let md : Nat := 13 * (256 - d)
    let qd : Int := (md / 8 : Nat)
    let rd : Nat := md % 8
    let s3 := ((d_S3facR7.mul (d_rhoB375.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num rd) 1000000)).shift (-qd)
    let l2 : Int := (bitLen s2.m : Int) + s2.e
    let l3 : Int := (bitLen s3.m : Int) + s3.e
    let k0 : Int := (28 * (l2 - l3)) / 31
    dyMin (dyMin (evalTailCandR7 s2 s3 (k0 - 1)) (evalTailCandR7 s2 s3 k0))
          (dyMin (evalTailCandR7 s2 s3 (k0 + 1)) (evalTailCandR7 s2 s3 (k0 + 2)))
  else DyadicHi.one

theorem evalTailCandR7_sound (m i d g : Nat) (k : Int)
    (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalTailCandR7
        (if m = 216 then d_s2BaseR7_216 else (d_S2facR7.mul (d_phiF2125_21.mul (d_rhoF2125.pow m))).shift 288)
        (((d_S3facR7.mul (d_rhoB375.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num ((13 * (256 - d)) % 8)) 1000000)).shift (-((13 * (256 - d) / 8 : Nat) : Int)))
        k).toReal * (2 : ℝ) ^ 256 := by
  set T0 : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hT0 : 0 < T0 := Real.rpow_pos_of_pos (by norm_num) _
  have hb := badDrop_k0_zero_gtS1_card_R7 m i d g T0 hm hd hT0
  have hm_lt : m < 4096 := by omega
  have hmb_lt : i - (1 + m) < 4096 := by omega
  have hs2_eq : (if m = 216 then d_s2BaseR7_216 else (d_S2facR7.mul (d_phiF2125_21.mul (d_rhoF2125.pow m))).shift 288) =
      (d_S2facR7.mul (d_phiF2125_21.mul (d_rhoF2125.pow m))).shift 288 := by
    split_ifs with h; subst h; rfl; rfl
  rw [hs2_eq]
  set s2 := (d_S2facR7.mul (d_phiF2125_21.mul (d_rhoF2125.pow m))).shift 288
  set md : Nat := 13 * (256 - d)
  set qd : Int := ((md / 8 : Nat) : Int)
  set rd : Nat := md % 8
  set s3 := ((d_S3facR7.mul (d_rhoB375.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num rd) 1000000)).shift (-qd)
  have hs2_le : (100000 / 394 : ℝ) * (2 : ℝ) ^ 288 * phiF2125 2 1 * rhoF2125 ^ m ≤ s2.toReal := by
    have hK : (100000 / 394 : ℝ) ≤ d_S2facR7.toReal := DyadicHi.ofRat_sound 100000 394 (by decide)
    have hf : phiF2125 2 1 ≤ d_phiF2125_21.toReal := phiF2125_21_le.trans (DyadicHi.ofRat_sound 1784262 1000000 (by decide))
    have hr : rhoF2125 ≤ d_rhoF2125.toReal := (le_of_eq (by unfold rhoF2125; norm_num)).trans (DyadicHi.ofRat_sound 9485 10000 (by decide))
    have hr_nn : (0 : ℝ) ≤ rhoF2125 := by unfold rhoF2125; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hr m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1 := (mul_le_mul hf hp (pow_nonneg hr_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2 := (mul_le_mul hK h1 (mul_nonneg (phiF2125_pos (by norm_num) (by norm_num)).le (pow_nonneg hr_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (100000 / 394 : ℝ) * (2 : ℝ) ^ 288 * phiF2125 2 1 * rhoF2125 ^ m =
        ((100000 / 394 : ℝ) * (phiF2125 2 1 * rhoF2125 ^ m)) * (2 : ℝ) ^ (288 : Int) := by
      rw [show (288 : Int) = ((288 : Nat) : Int) from rfl, zpow_natCast]
      generalize (2 : ℝ) ^ 288 = P288; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ 288)
  have hs3_le : (957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) ≤ s3.toReal := by
    have hC : (957 / 100 : ℝ) ≤ d_S3facR7.toReal := DyadicHi.ofRat_sound 957 100 (by decide)
    have hr : rhoB375 ≤ d_rhoB375.toReal := (le_of_eq (by unfold rhoB375; norm_num)).trans (DyadicHi.ofRat_sound 4622 10000 (by decide))
    have hr_nn : (0 : ℝ) ≤ rhoB375 := by unfold rhoB375; norm_num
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
    have hrew : (957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) =
        ((957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) * (2 : ℝ) ^ (-((rd : ℝ) / 8))) * (2 : ℝ) ^ (-qd) := by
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
  have hT2_le : (100000 / 394 : ℝ) * (2 : ℝ) ^ 288 * phiF2125 2 1 * rhoF2125 ^ m * T0 ^ (17 / 14 : ℝ) ≤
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
  have hT3_le : (957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) ≤
      ((s3.mul f3).shift q3).toReal := by
    have hm1 := (mul_le_mul hs3_le hf3_le (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) =
        ((957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ ((r3 : ℝ) / 2)) * (2 : ℝ) ^ q3 := by
      rw [show (957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) =
          ((957 / 100 : ℝ) * rhoB375 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ)) * (1 / T0) by ring, hT3_eq]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ q3)
  have hsum : _ ≤ (evalTailCandR7 s2 s3 k).toReal := (add_le_add hT2_le hT3_le).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalBadDropTailStepR7_sound (m i d g : Nat) (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (evalBadDropTailStepR7 m i d).toReal * (2 : ℝ) ^ 256 := by
  unfold evalBadDropTailStepR7
  rw [if_pos ⟨hm, hd⟩]
  dsimp only
  have hdiv : ∀ a b : DyadicHi,
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ a.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ b.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (dyMin a b).toReal * (2 : ℝ) ^ 256 := fun a b ha hb => by
    unfold dyMin; split_ifs <;> assumption
  exact hdiv _ _
    (hdiv _ _ (evalTailCandR7_sound m i d g _ hm hi hd) (evalTailCandR7_sound m i d g _ hm hi hd))
    (hdiv _ _ (evalTailCandR7_sound m i d g _ hm hi hd) (evalTailCandR7_sound m i d g _ hm hi hd))

def evalBadDropStepK0ZeroR7 (S m : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  let old := evalBadDropStepK0ZeroR6 S m pw i d
  if 1 + m < i ∧ d ≤ 236 then
    dyMin old (evalBadDropTailStepR7 m i d)
  else old

theorem evalBadDropStepK0ZeroR7_sound (S m : Nat) (pw : Nat → Nat) (i d : Nat)
    (hi : 2 ≤ i) (hiS : i ≤ 512) (hd : d ≤ 255) :
    (if 1 + m < i then ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ)
     else ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ)) ≤
      (evalBadDropStepK0ZeroR7 S m pw i d).toReal * (2 : ℝ) ^ 256 := by
  have hold := evalBadDropStepK0ZeroR6_sound S m pw i d hi hiS hd
  unfold evalBadDropStepK0ZeroR7
  dsimp only
  by_cases h1 : 1 + m < i
  · rw [if_pos h1] at hold ⊢
    by_cases h2 : d ≤ 236
    · rw [if_pos ⟨h1, h2⟩]
      have ht := evalBadDropTailStepR7_sound m i d (dropGap S pw i d) h1 hiS h2
      unfold dyMin; split_ifs
      · exact hold
      · exact ht
    · rw [if_neg (fun h => h2 h.2)]
      exact hold
  · rw [if_neg h1] at hold ⊢
    rw [if_neg (fun h => h1 h.1)]
    exact hold

def evalBadDropRangeK0ZeroR7 (S m : Nat) (pw : Nat → Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let prev := evalBadDropRangeK0ZeroR7 S m pw n
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      prev.add (evalBadDropStepK0ZeroR7 S m pw n (257 - pw n))
    else prev

end
end ShorECDLP.Entrant.SkywalkTail485
