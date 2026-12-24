import ShorECDLP.Submission.Entrant.SkyMathR8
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

/-! ### 19. Round 9: `psiB4625_R9` (`32620/100000`), `psiB375_R9` (`45975/100000` + K=16 secant `S3fac`), and Bernstein-certified `cntMinEg` (`g = 0, 1, 2`) -/

private theorem sqrt_ratio_amgm100_r9 {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    Real.sqrt (a / b) ≤ (T ^ 2 + 10000 * (a * b)) / (200 * T * b) := by
  have hsq : 0 ≤ (T - 100 * Real.sqrt (a * b)) ^ 2 := sq_nonneg _
  have hs : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have h1 : 200 * T * Real.sqrt (a * b) ≤ T ^ 2 + 10000 * (a * b) := by nlinarith
  have h2 : Real.sqrt (a / b) = Real.sqrt (a * b) / b := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    field_simp; exact (Real.sq_sqrt hb.le).symm
  rw [h2, div_le_div_iff₀ hb (by positivity)]
  nlinarith

private theorem rpow_three_quarter_amgm_r9 {a b T U : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hU : 0 < U) :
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

private theorem rpow_one_quarter_amgm_r9 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ^ (1 / 4 : ℝ) ≤ (x + 3 * t ^ 4) / (4 * t ^ 3) := by
  set y : ℝ := x ^ (1 / 4 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hy4 : y ^ 4 = x := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hdiff : y ^ 4 + 3 * t ^ 4 - 4 * y * t ^ 3 = (y - t) ^ 2 * (y ^ 2 + 2 * y * t + 3 * t ^ 2) := by ring
  have hnn : 0 ≤ (y - t) ^ 2 * (y ^ 2 + 2 * y * t + 3 * t ^ 2) := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem rpow_one_eighth_amgm_UV_r9 {a b T U V : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) (hU : 0 < U) (hV : 0 < V) :
    (a / b) ^ (1 / 8 : ℝ) ≤ ((T ^ 2 + 10000 * (a * b)) * V ^ 4 + 600 * T * b * U ^ 4) / (800 * T * b * U ^ 3 * V) := by
  have hsq : Real.sqrt (a / b) ≤ (T ^ 2 + 10000 * (a * b)) / (200 * T * b) := sqrt_ratio_amgm100_r9 ha hb hT
  have heq : (a / b) ^ (1 / 8 : ℝ) = (Real.sqrt (a / b)) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  have h1 : (a / b) ^ (1 / 8 : ℝ) ≤ ((T ^ 2 + 10000 * (a * b)) / (200 * T * b) + 3 * (U / V) ^ 4) / (4 * (U / V) ^ 3) := by
    rw [heq]; exact (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by norm_num)).trans (rpow_one_quarter_amgm_r9 (by positivity) (by positivity))
  exact h1.trans_eq (by field_simp; ring)

private theorem le_rpow_of_pow_le_r9 {x y : ℝ} {n : Nat} (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ n ≤ y ^ n) : x ≤ y := by
  have h1 := Real.rpow_le_rpow (pow_nonneg hx n) h (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, ← Real.rpow_natCast y n, ← Real.rpow_mul hy] at h1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_one_div_cancel hn0, Real.rpow_one, Real.rpow_one] at h1
  exact h1

private theorem rpow_two_eighth_le_r9 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (109051 / 100000 : ℝ) := by
  apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by positivity) (by norm_num)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num

private theorem rpow_two_neg_15_8_le_r9 : (2 : ℝ) ^ (-(15 / 8 : ℝ)) ≤ (27263 / 100000 : ℝ) := by
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (15 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num

private theorem rpow_two_neg_half_le_r9 : 1 / Real.sqrt 2 ≤ (70711 / 100000 : ℝ) := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h : (1 : ℝ) ^ 2 ≤ ((70711 / 100000 : ℝ) * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact le_of_sq_le_sq h (by positivity)

private theorem rpow_two_neg_eighth_le_r9 : (2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (91701 / 100000 : ℝ) := by
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
  apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num

private theorem weighted_amgm_rpow_r9 {X Y p q r : ℝ} (hX : 0 < X) (hY : 0 < Y)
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
  rw [mul_comm p r, mul_comm q r]
  have hne1 : p ^ (r * p) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hne2 : q ^ (r * q) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  field_simp

private theorem amgm_15_4_a_r9 {z : ℝ} (hz : 0 < z) :
    (1088002 / 100000 : ℝ) * z ^ (5 / 4 : ℝ) ≤ (z + 1) ^ (15 / 4 : ℝ) := by
  have h := weighted_amgm_rpow_r9 (X := z) (Y := 1) (p := 1 / 3) (q := 2 / 3) (r := 15 / 4)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (15 / 4 : ℝ) * (1 / 3 : ℝ) = 5 / 4 := by norm_num
  have h2 : (1 : ℝ) ^ ((15 / 4 : ℝ) * (2 / 3 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (1088002 / 100000 : ℝ) ≤ ((1 / 3 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ (-(15 / 4 : ℝ)) := by
    apply le_rpow_of_pow_le_r9 (n := 4) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((1 / 3 : ℝ) ^ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ)) ^ (-(15 / 4 : ℝ))) 4,
        ← Real.rpow_mul (by positivity), show -(15 / 4 : ℝ) * (4 : Nat) = -15 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_15_4_b_r9 {z : ℝ} (hz : 0 < z) :
    (1088002 / 100000 : ℝ) * z ^ (5 / 2 : ℝ) ≤ (z + 1) ^ (15 / 4 : ℝ) := by
  have h := weighted_amgm_rpow_r9 (X := z) (Y := 1) (p := 2 / 3) (q := 1 / 3) (r := 15 / 4)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (15 / 4 : ℝ) * (2 / 3 : ℝ) = 5 / 2 := by norm_num
  have h2 : (1 : ℝ) ^ ((15 / 4 : ℝ) * (1 / 3 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (1088002 / 100000 : ℝ) ≤ ((2 / 3 : ℝ) ^ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ (-(15 / 4 : ℝ)) := by
    apply le_rpow_of_pow_le_r9 (n := 4) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((2 / 3 : ℝ) ^ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (1 / 3 : ℝ)) ^ (-(15 / 4 : ℝ))) 4,
        ← Real.rpow_mul (by positivity), show -(15 / 4 : ℝ) * (4 : Nat) = -15 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem rpow_three_quarter_le_lin_r9 {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ (3 / 4 : ℝ) ≤ 1 + (3 / 4 : ℝ) * t := by
  apply le_rpow_of_pow_le_r9 (n := 4) (by decide) (Real.rpow_nonneg (by linarith) _) (by linarith)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have h3 : ((3 / 4 : ℝ) * (4 : Nat)) = 3 := by norm_num
  rw [h3, show (3 : ℝ) = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
  have hdiff : (1 + (3 / 4 : ℝ) * t) ^ 4 - (1 + t) ^ 3 =
      (3 / 8 : ℝ) * t ^ 2 + (11 / 16 : ℝ) * t ^ 3 + (81 / 256 : ℝ) * t ^ 4 := by ring
  have hnn : 0 ≤ (3 / 8 : ℝ) * t ^ 2 + (11 / 16 : ℝ) * t ^ 3 + (81 / 256 : ℝ) * t ^ 4 := by positivity
  linarith

private theorem rpow_convex_seg_r9 {r a b t : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) ^ r ≤ (1 - t) * a ^ r + t * b ^ r := by
  have hcv := convexOn_rpow hr
  have h := hcv.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (sub_nonneg.mpr ht1) ht0 (by ring)
  simpa only [smul_eq_mul] using h

private theorem rpow_frac_le_lin_r9 {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hx : 0 ≤ x) :
    x ^ p ≤ p * x + q := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le hx zero_le_one hpq
  simpa only [Real.one_rpow, mul_one] using h

private theorem finset_sum_union_le_r9 {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private theorem finset_sum_biUnion_le_r9 {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le_r9 _ _ f hf).trans (add_le_add le_rfl ih)


/-! #### Part A: `psiB4625_R9` (`rho = 32620/100000`) & `evalK0ZeroQ1_440_R9` -/

def P_B4625_R9 (u v : ℝ) : ℝ :=
  874208653772450998979590540953402020717807009792 * v ^ 35 + 110296260204413796679023809475063008081029043469680640 * u * v ^ 34 + 7294708383512387503319729641224893776522136473822715445248 * u ^ 2 * v ^ 33 + 158858563695737460430984838194233833281733316200279900139028480 * u ^ 3 * v ^ 32 +
  1717794956434232396032567810005897910670338162828674253002073178112 * u ^ 4 * v ^ 31 + 8711985129685705617462257267543002147415225191327971840582025094365184 * u ^ 5 * v ^ 30 + 21856168738095055636442735281503204202831648445591715040244406913981218816 * u ^ 6 * v ^ 29 + 27279591204574773255839507567857245738543979202725459947700314558433564033024 * u ^ 7 * v ^ 28 +
  17036037901749991252402325343864529940685544426754064752891670090489577745678336 * u ^ 8 * v ^ 27 + 5410981586492587649690045423653403338846585658599718730330106059837550395339571200 * u ^ 9 * v ^ 26 + 880176873904233657558161033115739626723616552685700493517130823783143482362339262464 * u ^ 10 * v ^ 25 + 75692448093496306653686888253666406794087414565732697501903554536028708772758486515712 * u ^ 11 * v ^ 24 +
  3512015021120001945718497954402726303817932173685293383175956603559153131404264489353216 * u ^ 12 * v ^ 23 + 91605780687623529338393985250153638701389762566216322140929052633349518837131999738593280 * u ^ 13 * v ^ 22 + 1343343745818608286983701983076411377563395979305161878989056629937229259836080277627600896 * u ^ 14 * v ^ 21 + 11116702414670100594732420569866092225490193479280836268312438326701886988124484347206041600 * u ^ 15 * v ^ 20 +
  49616649363205295746797302074865653045833735695377662570800348234470408800779334913135476736 * u ^ 16 * v ^ 19 + 117001303972475657137820285919621936949848677687740871365083575585733280679827005142493822976 * u ^ 17 * v ^ 18 + 132842544721215348677088797537690157523756270961108982594568610772914075325243524659963494400 * u ^ 18 * v ^ 17 + 69964131950603167537116694523549205229315353411478599775257473723751513940593085271330783232 * u ^ 19 * v ^ 16 +
  18922984386732716401735774523294914287434106727196914439302021620526658144507355508894597120 * u ^ 20 * v ^ 15 + 2737551223433712577385754114497582459392357000302624178531801211221561594292171443651215360 * u ^ 21 * v ^ 14 + 221118691082184226161788669301817106959649084427496129663105371376810122543350045791485952 * u ^ 22 * v ^ 13 + 9834355829851643557655703203705985260397538751685892342437657910700211785635569535549440 * u ^ 23 * v ^ 12 +
  237401186487823078426143166646844333610384312921719060850911980527501846051218188664832 * u ^ 24 * v ^ 11 + 3012866429403036761403821985343827886865582871601661832712798991014528855063895474176 * u ^ 25 * v ^ 10 + 19824723837368603351411759749834947234191214996174204470729262872592177530453098496 * u ^ 26 * v ^ 9 + 66644014157333091778881231234081888335007361349387275930837166595418599335133184 * u ^ 27 * v ^ 8 +
  114058382090593985558106794559454409611353961226285195215448288760025841664000 * u ^ 28 * v ^ 7 + 98803047520104903337601235840451803973360430018215522966492277659802796032 * u ^ 29 * v ^ 6 + 43214712121395308071540156701809387309134964429250747453965928056750080 * u ^ 30 * v ^ 5 + 9447279249613717769160376556257496225829902776406510667586647097344 * u ^ 31 * v ^ 4 +
  1020564085317320621224396531067980043686571271492400815655616512 * u ^ 32 * v ^ 3 + 52018618080619185611662181869704864701783072527179069784064 * u ^ 33 * v ^ 2 + 1178417287804333542789122877973044926365742089226944512 * u ^ 34 * v + 9017426813511659609722524551574712588746052599808 * u ^ 35

noncomputable def psiB4625_R9 (u v : ℝ) : ℝ :=
  (u * v * (u + v)) ^ (1 / 8 : ℝ) * P_B4625_R9 u v /
    (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * DR_B6 u v * Q_B u v)

def psiBr4625_R9 (u v : ℝ) : ℝ :=
  P_B4625_R9 u v / (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * DR_B6 u v * Q_B u v)

def rhoB4625_R9 : ℝ := 32620 / 100000

namespace HPoly

def pB4625R9n : List Nat := [874208653772450998979590540953402020717807009792, 110296260204413796679023809475063008081029043469680640, 7294708383512387503319729641224893776522136473822715445248, 158858563695737460430984838194233833281733316200279900139028480, 1717794956434232396032567810005897910670338162828674253002073178112, 8711985129685705617462257267543002147415225191327971840582025094365184, 21856168738095055636442735281503204202831648445591715040244406913981218816, 27279591204574773255839507567857245738543979202725459947700314558433564033024, 17036037901749991252402325343864529940685544426754064752891670090489577745678336, 5410981586492587649690045423653403338846585658599718730330106059837550395339571200, 880176873904233657558161033115739626723616552685700493517130823783143482362339262464, 75692448093496306653686888253666406794087414565732697501903554536028708772758486515712, 3512015021120001945718497954402726303817932173685293383175956603559153131404264489353216, 91605780687623529338393985250153638701389762566216322140929052633349518837131999738593280, 1343343745818608286983701983076411377563395979305161878989056629937229259836080277627600896, 11116702414670100594732420569866092225490193479280836268312438326701886988124484347206041600, 49616649363205295746797302074865653045833735695377662570800348234470408800779334913135476736, 117001303972475657137820285919621936949848677687740871365083575585733280679827005142493822976, 132842544721215348677088797537690157523756270961108982594568610772914075325243524659963494400, 69964131950603167537116694523549205229315353411478599775257473723751513940593085271330783232, 18922984386732716401735774523294914287434106727196914439302021620526658144507355508894597120, 2737551223433712577385754114497582459392357000302624178531801211221561594292171443651215360, 221118691082184226161788669301817106959649084427496129663105371376810122543350045791485952, 9834355829851643557655703203705985260397538751685892342437657910700211785635569535549440, 237401186487823078426143166646844333610384312921719060850911980527501846051218188664832, 3012866429403036761403821985343827886865582871601661832712798991014528855063895474176, 19824723837368603351411759749834947234191214996174204470729262872592177530453098496, 66644014157333091778881231234081888335007361349387275930837166595418599335133184, 114058382090593985558106794559454409611353961226285195215448288760025841664000, 98803047520104903337601235840451803973360430018215522966492277659802796032, 43214712121395308071540156701809387309134964429250747453965928056750080, 9447279249613717769160376556257496225829902776406510667586647097344, 1020564085317320621224396531067980043686571271492400815655616512, 52018618080619185611662181869704864701783072527179069784064, 1178417287804333542789122877973044926365742089226944512, 9017426813511659609722524551574712588746052599808]
def nE4625n : List Nat := [40000000000, 272200000000, 767726500000, 1149591260000, 964452615100, 430038257203, 79650402103]
def nO3_4625n : List Nat := [16, 2579, 49428, 376506, 1280157, 1560837]

set_option maxRecDepth 100000 in
theorem evalH_pB4625R9n (u v : ℝ) : evalH (pB4625R9n.map Int.ofNat) u v = P_B4625_R9 u v := by
  simp only [pB4625R9n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B4625_R9; push_cast; ring

theorem evalH_uE4625 (u v : ℝ) : evalH [100, 109] u v = 109 * u + 100 * v := by simp [evalH]; ring
theorem evalH_tO3_4625 (u v : ℝ) : evalH [2, 21] u v = 21 * u + 2 * v := by simp [evalH]; ring
theorem evalH_uO3_4625 (u v : ℝ) : evalH [5, 25] u v = 25 * u + 5 * v := by simp [evalH]; ring

theorem evalH_nE4625 (u v : ℝ) : evalH (nE4625n.map Int.ofNat) u v =
    500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
      3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4 := by
  simp only [nE4625n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

theorem evalH_nO3_4625 (u v : ℝ) : evalH (nO3_4625n.map Int.ofNat) u v =
    3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4 := by
  simp only [nO3_4625n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; push_cast; ring

def cB4625R9A : FPoly := [(104384000, [⟨pB4625R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 3⟩,
  ⟨[100, 141], 1, 0, 0, 1, 1⟩, ⟨[100, 109], 1, 0, 0, 1, 3⟩,
  ⟨[2, 21], 1, 0, 0, 1, 1⟩, ⟨[5, 25], 1, 0, 0, 1, 3⟩,
  ⟨[25, 141], 1, 0, 0, 1, 1⟩, ⟨[19, 23], 1, 0, 0, 1, 3⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++
  substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
  [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]

def cB4625R9B : FPoly := [
  (218102, [⟨pB4625R9n, 2, 0, 0, 1, 1⟩, ⟨nE4625n, 1, 0, 0, 1, 1⟩,
    ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[2, 21], 1, 0, 0, 1, 1⟩, ⟨[5, 25], 1, 0, 0, 1, 3⟩,
    ⟨[25, 141], 1, 0, 0, 1, 1⟩, ⟨[19, 23], 1, 0, 0, 1, 3⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (27263, [⟨pB4625R9n, 2, 1, 0, 1, 1⟩, ⟨[0, 1], 1, 0, 0, 1, 1⟩,
    ⟨nO3_4625n, 1, 0, 0, 1, 1⟩, ⟨nOB375R8n, 1, 0, 0, 1, 1⟩,
    ⟨[100, 141], 1, 0, 0, 1, 1⟩, ⟨[100, 109], 1, 0, 0, 1, 3⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (27263, [⟨pB4625R9n, 0, 1, 2, 1, 1⟩, ⟨[0, 1], 1, 0, 0, 1, 1⟩,
    ⟨nO3_4625n, 1, 0, 0, 1, 1⟩, ⟨nOB375R8n, 1, 0, 0, 1, 1⟩,
    ⟨[100, 141], 1, 0, 0, 1, 1⟩, ⟨[100, 109], 1, 0, 0, 1, 3⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB4625R9_ident (u v : ℝ) : fEvR cB4625R9A u v - fEvR cB4625R9B u v =
    (104384000 : ℝ) * P_B4625_R9 u v * (2 * u + v) ^ 3 *
      (141 * u + 100 * v) * (109 * u + 100 * v) ^ 3 * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3 *
      (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 * (u + v) *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) *
      Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (218102 * P_B4625_R9 (2 * u) v *
        (500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
          3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4) *
        (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3 *
        (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 * (u + v) *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) *
        Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 27263 * P_B4625_R9 (2 * u + v) v * u *
        (3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) *
        (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
        (141 * u + 100 * v) * (109 * u + 100 * v) ^ 3 *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) *
        Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 27263 * P_B4625_R9 v (2 * u + v) * u *
        (3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) *
        (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
        (141 * u + 100 * v) * (109 * u + 100 * v) ^ 3 *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v *
        Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB4625R9A, cB4625R9B, fEvR, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB4625R9n, evalH_qBn, evalH_b21, evalH_b11, evalH_u1,
    evalH_tBE375, evalH_uE4625, evalH_tO3_4625, evalH_uO3_4625,
    evalH_tBO375R8, evalH_uBO375R8, evalH_nE4625, evalH_nO3_4625, evalH_nOB375R8]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB4625R9_cert : checkPiecesF cB4625R9A cB4625R9B 153 3660 ((0, 1) :: bpR9) = true := by decide +kernel

def loB4625R9QA : FPoly := [(1, [⟨pB4625R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩])]
def loB4625R9QB : FPoly := [(100000, [⟨[100, 3000, 389], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB4625R9Q_ident (u v : ℝ) : fEvR loB4625R9QA u v - fEvR loB4625R9QB u v =
    P_B4625_R9 u v * (u + v) - 100000 * (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) * DR_B6 u v * Q_B u v := by
  simp only [loB4625R9QA, loB4625R9QB, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB4625R9n, evalH_g11, evalH_qB54R12, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB4625R9Q_cert : checkPiecesF loB4625R9QA loB4625R9QB 36 825 ((0, 1) :: bpR9) = true := by decide +kernel

end HPoly

theorem psiB4625_R9_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB4625_R9 u v := by
  have hR := DR_B6_pos hu hv; unfold psiB4625_R9 P_B4625_R9 Q_B; positivity

theorem psiBr4625_R9_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ psiBr4625_R9 u v := by
  have hR := DR_B6_pos hu hv; unfold psiBr4625_R9 P_B4625_R9 Q_B; positivity

theorem psiB4625_R9_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB4625_R9 u v = (u * v * (u + v)) ^ (1 / 8 : ℝ) * psiBr4625_R9 u v := by
  unfold psiB4625_R9 psiBr4625_R9; ring

theorem psiB4625_R9_lowerQ {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u * v * (u + v)) ^ (1 / 8 : ℝ) * ((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) /
      (u ^ 2 * v ^ 2 * (u + v) ^ 3) ≤ psiB4625_R9 u v := by
  unfold psiB4625_R9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hden : 0 < 10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * DR_B6 u v * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B4625_R9 u v * (u + v) - 100000 * (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB4625R9QA HPoly.loB4625R9QB 36 825 HPoly.bpR9 1 HPoly.loB4625R9Q_cert (by decide) u v hu hv
    have hid := HPoly.loB4625R9Q_ident u v; linarith
  have hm : 0 ≤ (u * v * (u + v)) ^ (1 / 8 : ℝ) * u ^ 2 * v ^ 2 * (u + v) ^ 2 := by positivity
  have hid : (u * v * (u + v)) ^ (1 / 8 : ℝ) * P_B4625_R9 u v * (u ^ 2 * v ^ 2 * (u + v) ^ 3) -
      (u * v * (u + v)) ^ (1 / 8 : ℝ) * ((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) *
        (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * DR_B6 u v * Q_B u v) =
      ((u * v * (u + v)) ^ (1 / 8 : ℝ) * u ^ 2 * v ^ 2 * (u + v) ^ 2) *
        (P_B4625_R9 u v * (u + v) - 100000 * (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem psiB4625_R9_11_le : psiB4625_R9 1 1 ≤ (11097953510 / 1000000000 : ℝ) := by
  have h1 : psiB4625_R9 1 1 ≤ (109051 / 100000 : ℝ) * P_B4625_R9 1 1 /
      (10000000 * 1 ^ 2 * 1 ^ 2 * (1 + 1) ^ 2 * DR_B6 1 1 * Q_B 1 1) := by
    unfold psiB4625_R9
    have hQ : 0 < Q_B 1 1 := by unfold Q_B; positivity
    have hR := DR_B6_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    have hP : 0 ≤ P_B4625_R9 1 1 := by unfold P_B4625_R9; positivity
    have h2 : (1 * 1 * (1 + 1) : ℝ) ^ (1 / 8 : ℝ) ≤ 109051 / 100000 := by
      simpa only [one_mul, show (1 + 1 : ℝ) = 2 by norm_num] using rpow_two_eighth_le_r9
    apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hP) (by positivity)
  refine h1.trans ?_
  unfold P_B4625_R9 Q_B
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

theorem psiB4625_R9_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB4625_R9 (2 * u) v + psiB4625_R9 (2 * u + v) v + psiB4625_R9 v (2 * u + v) ≤
      rhoB4625_R9 * psiB4625_R9 u v := by
  set S0 : ℝ := (u * v * (u + v)) ^ (1 / 8 : ℝ) with hS0def
  have hS0 : 0 < S0 := Real.rpow_pos_of_pos (by positivity) _
  have hE : psiB4625_R9 (2 * u) v ≤ S0 *
      ((109051 / 100000 : ℝ) *
        ((500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
          3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4) /
        (400 * (141 * u + 100 * v) * (u + v) ^ 2 * (109 * u + 100 * v) ^ 3)) * psiBr4625_R9 (2 * u) v) := by
    rw [psiB4625_R9_eq (by positivity) hv]
    have hrat : (2 * u * v * (2 * u + v)) ^ (1 / 8 : ℝ) = S0 * ((2 : ℝ) ^ (1 / 8 : ℝ) * ((2 * u + v) / (u + v)) ^ (1 / 8 : ℝ)) := by
      rw [hS0def, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
          ← Real.mul_rpow (by positivity : (0 : ℝ) ≤ u * v * (u + v)) (by positivity)]
      congr 1; field_simp
    have h8 := rpow_one_eighth_amgm_UV_r9 (a := 2 * u + v) (b := u + v)
      (T := 141 * u + 100 * v) (U := 109 * u + 100 * v) (V := 100 * (u + v))
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    have h8' : ((2 * u + v) / (u + v)) ^ (1 / 8 : ℝ) ≤
        (500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
          3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4) /
        (400 * (141 * u + 100 * v) * (u + v) ^ 2 * (109 * u + 100 * v) ^ 3) :=
      h8.trans_eq (by field_simp; ring)
    have hm := mul_le_mul rpow_two_eighth_le_r9 h8' (by positivity) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr4625_R9_nonneg (by positivity) hv)) hS0.le
  have hO_fac : (2 : ℝ) ^ (-(15 / 8 : ℝ)) * (u / (2 * u + v)) ^ (7 / 8 : ℝ) ≤
      (27263 / 100000 : ℝ) *
        ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
          (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) := by
    have h78 : (u / (2 * u + v)) ^ (7 / 8 : ℝ) = (u / (2 * u + v)) ^ (3 / 4 : ℝ) * (u / (2 * u + v)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have h34 := rpow_three_quarter_amgm_r9 (a := u) (b := 2 * u + v) (T := 21 * u + 2 * v) (U := 25 * u + 5 * v)
      hu (by positivity) (by positivity) (by positivity)
    have h18 := rpow_one_eighth_amgm_UV_r9 (a := u) (b := 2 * u + v)
      (T := 141 * u + 25 * v) (U := 23 * u + 19 * v) (V := 25 * (u + v))
      hu (by positivity) (by positivity) (by positivity) (by positivity)
    have h18' : (u / (2 * u + v)) ^ (1 / 8 : ℝ) ≤
        (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v)) :=
      h18.trans_eq (by field_simp; ring)
    rw [h78, ← mul_assoc]
    exact mul_le_mul (mul_le_mul rpow_two_neg_15_8_le_r9 h34 (by positivity) (by norm_num)) h18' (by positivity) (by positivity)
  have hO_rew : ((2 * u + v) * v * (2 * u + v + v)) ^ (1 / 8 : ℝ) / ((2 * u + v) ^ 2 * (2 * u + v + v) ^ 2) =
      S0 * ((2 : ℝ) ^ (-(15 / 8 : ℝ)) * (u / (2 * u + v)) ^ (7 / 8 : ℝ)) / (u * (2 * u + v) * (u + v) ^ 2) := by
    have h2uv : 2 * u + v + v = 2 * (u + v) := by ring
    rw [h2uv, hS0def, show (2 * u + v) * v * (2 * (u + v)) = 2 * ((2 * u + v) * v * (u + v)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have h2pow : (2 : ℝ) ^ (1 / 8 : ℝ) / (2 : ℝ) ^ 2 = (2 : ℝ) ^ (-(15 / 8 : ℝ)) := by
      rw [show (2 : ℝ) ^ 2 = (2 : ℝ) ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_sub (by norm_num)]; norm_num
    have hpow78 : (u * v * (u + v)) ^ (1 / 8 : ℝ) * (u / (2 * u + v)) ^ (7 / 8 : ℝ) / (u * (2 * u + v)) =
        ((2 * u + v) * v * (u + v)) ^ (1 / 8 : ℝ) / (2 * u + v) ^ 2 := by
      rw [Real.div_rpow hu.le (by positivity),
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hu.le hv.le,
          Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hv.le]
      have hu1 : u ^ (1 / 8 : ℝ) * u ^ (7 / 8 : ℝ) = u := by rw [← Real.rpow_add hu]; norm_num
      have h2u1 : (2 * u + v) ^ (1 / 8 : ℝ) * (2 * u + v) ^ (7 / 8 : ℝ) = 2 * u + v := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hne1 : (2 * u + v) ^ (7 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc u ^ (1 / 8 : ℝ) * v ^ (1 / 8 : ℝ) * (u + v) ^ (1 / 8 : ℝ) * (u ^ (7 / 8 : ℝ) / (2 * u + v) ^ (7 / 8 : ℝ)) * (2 * u + v) ^ 2
          = (u ^ (1 / 8 : ℝ) * u ^ (7 / 8 : ℝ)) * v ^ (1 / 8 : ℝ) * (u + v) ^ (1 / 8 : ℝ) * ((2 * u + v) ^ 2 / (2 * u + v) ^ (7 / 8 : ℝ)) := by ring
        _ = u * v ^ (1 / 8 : ℝ) * (u + v) ^ (1 / 8 : ℝ) * ((2 * u + v) ^ (1 / 8 : ℝ) * (2 * u + v)) := by
            rw [hu1]; congr 1
            rw [div_eq_iff hne1]; calc (2 * u + v) ^ 2 = (2 * u + v) * (2 * u + v) := sq _
              _ = ((2 * u + v) ^ (1 / 8 : ℝ) * (2 * u + v) ^ (7 / 8 : ℝ)) * (2 * u + v) := by rw [h2u1]
              _ = _ := by ring
        _ = _ := by ring
    have hne : (u + v) ^ 2 ≠ 0 := by positivity
    calc (2 : ℝ) ^ (1 / 8 : ℝ) * ((2 * u + v) * v * (u + v)) ^ (1 / 8 : ℝ) / ((2 * u + v) ^ 2 * (2 * (u + v)) ^ 2)
        = ((2 : ℝ) ^ (1 / 8 : ℝ) / (2 : ℝ) ^ 2) * (((2 * u + v) * v * (u + v)) ^ (1 / 8 : ℝ) / (2 * u + v) ^ 2) / (u + v) ^ 2 := by field_simp
      _ = (2 : ℝ) ^ (-(15 / 8 : ℝ)) * ((u * v * (u + v)) ^ (1 / 8 : ℝ) * (u / (2 * u + v)) ^ (7 / 8 : ℝ) / (u * (2 * u + v))) / (u + v) ^ 2 := by
          rw [h2pow, hpow78]
      _ = _ := by field_simp
  have hO0 : psiB4625_R9 (2 * u + v) v ≤ S0 *
      ((27263 / 100000 : ℝ) *
        ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
          (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
        (P_B4625_R9 (2 * u + v) v / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * DR_B6 (2 * u + v) v * Q_B (2 * u + v) v))) := by
    unfold psiB4625_R9
    have hQ : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
    have hR := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u + v) hv
    have hP : 0 ≤ P_B4625_R9 (2 * u + v) v := by unfold P_B4625_R9; positivity
    have hstep : ((2 * u + v) * v * (2 * u + v + v)) ^ (1 / 8 : ℝ) * P_B4625_R9 (2 * u + v) v /
        (10000000 * (2 * u + v) ^ 2 * v ^ 2 * (2 * u + v + v) ^ 2 * DR_B6 (2 * u + v) v * Q_B (2 * u + v) v) =
        (((2 * u + v) * v * (2 * u + v + v)) ^ (1 / 8 : ℝ) / ((2 * u + v) ^ 2 * (2 * u + v + v) ^ 2)) *
          (P_B4625_R9 (2 * u + v) v / (10000000 * v ^ 2 * DR_B6 (2 * u + v) v * Q_B (2 * u + v) v)) := by field_simp
    rw [hstep, hO_rew]
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hO_fac hS0.le) (by positivity : 0 ≤ u * (2 * u + v) * (u + v) ^ 2))
      (by positivity : 0 ≤ P_B4625_R9 (2 * u + v) v / (10000000 * v ^ 2 * DR_B6 (2 * u + v) v * Q_B (2 * u + v) v))
    exact hmul.trans_eq (by field_simp)
  have hO1 : psiB4625_R9 v (2 * u + v) ≤ S0 *
      ((27263 / 100000 : ℝ) *
        ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
          (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
        (P_B4625_R9 v (2 * u + v) / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * DR_B6 v (2 * u + v) * Q_B v (2 * u + v)))) := by
    unfold psiB4625_R9
    have hQ : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
    have hR := DR_B6_pos hv (by positivity : (0 : ℝ) < 2 * u + v)
    have hP : 0 ≤ P_B4625_R9 v (2 * u + v) := by unfold P_B4625_R9; positivity
    have hcomm : v * (2 * u + v) * (v + (2 * u + v)) = (2 * u + v) * v * (2 * u + v + v) := by ring
    have hcomm2 : v + (2 * u + v) = 2 * u + v + v := by ring
    rw [hcomm, hcomm2]
    have hstep : ((2 * u + v) * v * (2 * u + v + v)) ^ (1 / 8 : ℝ) * P_B4625_R9 v (2 * u + v) /
        (10000000 * v ^ 2 * (2 * u + v) ^ 2 * (2 * u + v + v) ^ 2 * DR_B6 v (2 * u + v) * Q_B v (2 * u + v)) =
        (((2 * u + v) * v * (2 * u + v + v)) ^ (1 / 8 : ℝ) / ((2 * u + v) ^ 2 * (2 * u + v + v) ^ 2)) *
          (P_B4625_R9 v (2 * u + v) / (10000000 * v ^ 2 * DR_B6 v (2 * u + v) * Q_B v (2 * u + v))) := by field_simp
    rw [hstep, hO_rew]
    have hmul := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hO_fac hS0.le) (by positivity : 0 ≤ u * (2 * u + v) * (u + v) ^ 2))
      (by positivity : 0 ≤ P_B4625_R9 v (2 * u + v) / (10000000 * v ^ 2 * DR_B6 v (2 * u + v) * Q_B v (2 * u + v)))
    exact hmul.trans_eq (by field_simp)
  have hrat_con :
      (109051 / 100000 : ℝ) *
        ((500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
          3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4) /
        (400 * (141 * u + 100 * v) * (u + v) ^ 2 * (109 * u + 100 * v) ^ 3)) * psiBr4625_R9 (2 * u) v +
      (27263 / 100000 : ℝ) *
        ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
          (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
        (P_B4625_R9 (2 * u + v) v / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * DR_B6 (2 * u + v) v * Q_B (2 * u + v) v)) +
      (27263 / 100000 : ℝ) *
        ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
          (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
        (P_B4625_R9 v (2 * u + v) / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * DR_B6 v (2 * u + v) * Q_B v (2 * u + v))) ≤
      rhoB4625_R9 * psiBr4625_R9 u v := by
    have h := HPoly.le_of_piecesF HPoly.cB4625R9A HPoly.cB4625R9B 153 3660 HPoly.bpR9 1 HPoly.cB4625R9_cert (by decide) u v hu hv
    have h2 : 0 ≤ HPoly.fEvR HPoly.cB4625R9A u v - HPoly.fEvR HPoly.cB4625R9B u v := by linarith
    rw [HPoly.cB4625R9_ident] at h2
    unfold psiBr4625_R9 rhoB4625_R9
    have hQ0 : 0 < Q_B u v := by unfold Q_B; positivity
    have hQE : 0 < Q_B (2 * u) v := by unfold Q_B; positivity
    have hQO0 : 0 < Q_B (2 * u + v) v := by unfold Q_B; positivity
    have hQO1 : 0 < Q_B v (2 * u + v) := by unfold Q_B; positivity
    have hR0 := DR_B6_pos hu hv
    have hRE := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u) hv
    have hRO0 := DR_B6_pos (by positivity : (0 : ℝ) < 2 * u + v) hv
    have hRO1 := DR_B6_pos hv (by positivity : (0 : ℝ) < 2 * u + v)
    generalize DR_B6 u v = d0 at hR0 h2 ⊢; generalize DR_B6 (2 * u) v = dE at hRE h2 ⊢
    generalize DR_B6 (2 * u + v) v = dO0 at hRO0 h2 ⊢; generalize DR_B6 v (2 * u + v) = dO1 at hRO1 h2 ⊢
    generalize Q_B u v = q0 at hQ0 h2 ⊢; generalize Q_B (2 * u) v = qe at hQE h2 ⊢
    generalize Q_B (2 * u + v) v = qo0 at hQO0 h2 ⊢; generalize Q_B v (2 * u + v) = qo1 at hQO1 h2 ⊢
    set M := (320000000 * 10000000 : ℝ) * u ^ 2 * v ^ 2 * (u + v) ^ 3 * (2 * u + v) ^ 3 *
        (141 * u + 100 * v) * (109 * u + 100 * v) ^ 3 * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3 *
        (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 * d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((32620 / 100000 : ℝ) * (P_B4625_R9 u v / (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * d0 * q0)) -
        ((109051 / 100000 : ℝ) *
          ((500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
            3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4) /
          (400 * (141 * u + 100 * v) * (u + v) ^ 2 * (109 * u + 100 * v) ^ 3)) *
          (P_B4625_R9 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * (2 * u + v) ^ 2 * dE * qe)) +
         (27263 / 100000 : ℝ) *
          ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
            (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
            24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
            (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
          (P_B4625_R9 (2 * u + v) v / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * dO0 * qo0)) +
         (27263 / 100000 : ℝ) *
          ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
            (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
            24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
            (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
          (P_B4625_R9 v (2 * u + v) / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((32620 / 100000 : ℝ) * (P_B4625_R9 u v / (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * d0 * q0)) -
        ((109051 / 100000 : ℝ) *
          ((500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
            3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4) /
          (400 * (141 * u + 100 * v) * (u + v) ^ 2 * (109 * u + 100 * v) ^ 3)) *
          (P_B4625_R9 (2 * u) v / (10000000 * (2 * u) ^ 2 * v ^ 2 * (2 * u + v) ^ 2 * dE * qe)) +
         (27263 / 100000 : ℝ) *
          ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
            (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
            24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
            (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
          (P_B4625_R9 (2 * u + v) v / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * dO0 * qo0)) +
         (27263 / 100000 : ℝ) *
          ((3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) /
            (4 * (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3)) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
            24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
            (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) *
          (P_B4625_R9 v (2 * u + v) / (10000000 * u * (2 * u + v) * v ^ 2 * (u + v) ^ 2 * dO1 * qo1)))) =
        (104384000 : ℝ) * P_B4625_R9 u v * (2 * u + v) ^ 3 *
          (141 * u + 100 * v) * (109 * u + 100 * v) ^ 3 * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3 *
          (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 * (u + v) *
          dE * dO0 * dO1 * qe * qo0 * qo1
        - (218102 * P_B4625_R9 (2 * u) v *
            (500000 * ((141 * u + 100 * v) ^ 2 + 10000 * (2 * u + v) * (u + v)) * (u + v) ^ 4 +
              3 * (141 * u + 100 * v) * (u + v) * (109 * u + 100 * v) ^ 4) *
            (2 * u + v) * (21 * u + 2 * v) * (25 * u + 5 * v) ^ 3 *
            (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 * (u + v) *
            d0 * dO0 * dO1 * q0 * qo0 * qo1
          + 27263 * P_B4625_R9 (2 * u + v) v * u *
            (3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) *
            (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
              24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
            (141 * u + 100 * v) * (109 * u + 100 * v) ^ 3 *
            d0 * dE * dO1 * q0 * qe * qo1
          + 27263 * P_B4625_R9 v (2 * u + v) * u *
            (3 * u * (25 * u + 5 * v) ^ 4 + (2 * u + v) * (21 * u + 2 * v) ^ 4) *
            (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
              24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
            (141 * u + 100 * v) * (109 * u + 100 * v) ^ 3 *
            d0 * dE * dO0 * q0 * qe * qo0) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [psiB4625_R9_eq hu hv]
  have := mul_le_mul_of_nonneg_left hrat_con hS0.le
  linarith

theorem coupling_lower_375_4625_R9 {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (1831 / 1000 : ℝ) ≤ phiF375_R8 C D * ((u * v) * psiB4625_R9 u v) ^ (10 / 7 : ℝ) * (C * u + D * v) ^ (15 / 4 : ℝ) := by
  have hf := phiF375_R8_lowerQ hC hD
  have hb0 : ((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) / ((u * v) ^ (7 / 8 : ℝ) * (u + v) ^ (23 / 8 : ℝ)) ≤
      (u * v) * psiB4625_R9 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB4625_R9_lowerQ hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    rw [Real.mul_rpow (by positivity : 0 ≤ u * v) (by positivity : 0 ≤ u + v)]
    have huv1 : (u * v) ^ (1 / 8 : ℝ) * (u * v) ^ (7 / 8 : ℝ) = u * v := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have huv2 : (u + v) ^ (1 / 8 : ℝ) * (u + v) ^ (23 / 8 : ℝ) = (u + v) ^ 3 := by
      rw [← Real.rpow_add (by positivity), show (1 / 8 : ℝ) + 23 / 8 = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
    have hne1 : (u * v) ^ (7 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hne2 : (u + v) ^ (23 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hne3 : (u * v) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hne4 : (u + v) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [show u * v * ((u * v) ^ (1 / 8 : ℝ) * (u + v) ^ (1 / 8 : ℝ) * ((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) /
        (u ^ 2 * v ^ 2 * (u + v) ^ 3)) =
        ((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) * ((u * v) ^ (1 / 8 : ℝ) * (u + v) ^ (1 / 8 : ℝ)) /
          ((u * v) * (u + v) ^ 3) by field_simp]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100 * (u * v * (u + v) ^ 3)
        = (389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100 *
          (((u * v) ^ (1 / 8 : ℝ) * (u * v) ^ (7 / 8 : ℝ)) * ((u + v) ^ (1 / 8 : ℝ) * (u + v) ^ (23 / 8 : ℝ))) := by
            rw [huv1, huv2]
      _ = _ := by ring
  have hb := Real.rpow_le_rpow (by positivity) hb0 (by norm_num : (0 : ℝ) ≤ 10 / 7)
  have hfb := mul_le_mul hf hb (by positivity) (phiF375_R8_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : (0 : ℝ) ≤ (C * u + D * v) ^ (15 / 4 : ℝ)))
  set x : ℝ := C / D with hxdef
  set y : ℝ := u / v with hydef
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hxy : 0 < x * y := by positivity
  have hhom : ((1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) / 10000) /
      (C ^ 2 * D ^ 2 * Real.sqrt (C * D) * (C + D) ^ (3 / 4 : ℝ)) *
      (((389 * u ^ 2 + 3000 * u * v + 100 * v ^ 2) / 100) / ((u * v) ^ (7 / 8 : ℝ) * (u + v) ^ (23 / 8 : ℝ))) ^ (10 / 7 : ℝ) *
      (C * u + D * v) ^ (15 / 4 : ℝ) =
      ((1683 * x ^ 2 + 15770 * x + 300) / 10000) * (x * y + 1) ^ (15 / 4 : ℝ) /
      (x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) *
        ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ)) := by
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
    have huv : (y * v * v) ^ (7 / 8 : ℝ) * (y * v + v) ^ (23 / 8 : ℝ) =
        (y ^ (7 / 8 : ℝ) * (y + 1) ^ (23 / 8 : ℝ)) * v ^ (37 / 8 : ℝ) := by
      rw [show y * v * v = y * v ^ 2 by ring, Real.mul_rpow hy.le (by positivity),
          ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le,
          show y * v + v = (y + 1) * v by ring, Real.mul_rpow (by positivity) hv.le]
      have hv37 : v ^ ((2 : Nat) * (7 / 8 : ℝ)) * v ^ (23 / 8 : ℝ) = v ^ (37 / 8 : ℝ) := by
        rw [← Real.rpow_add hv]; norm_num
      calc y ^ (7 / 8 : ℝ) * v ^ ((2 : Nat) * (7 / 8 : ℝ)) * ((y + 1) ^ (23 / 8 : ℝ) * v ^ (23 / 8 : ℝ))
          = (y ^ (7 / 8 : ℝ) * (y + 1) ^ (23 / 8 : ℝ)) * (v ^ ((2 : Nat) * (7 / 8 : ℝ)) * v ^ (23 / 8 : ℝ)) := by ring
        _ = _ := by rw [hv37]
    have hnum_uv : (389 * (y * v) ^ 2 + 3000 * (y * v) * v + 100 * v ^ 2) / 100 = ((389 * y ^ 2 + 3000 * y + 100) / 100) * v ^ 2 := by ring
    have hdiv_uv : (((389 * y ^ 2 + 3000 * y + 100) / 100) * v ^ 2) /
        ((y ^ (7 / 8 : ℝ) * (y + 1) ^ (23 / 8 : ℝ)) * v ^ (37 / 8 : ℝ)) =
        (1 / (y ^ (7 / 8 : ℝ) * ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)))) * v ^ (-(21 / 8 : ℝ)) := by
      have hv1 : v ^ 2 / v ^ (37 / 8 : ℝ) = v ^ (-(21 / 8 : ℝ)) := by
        rw [show v ^ 2 = v ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_sub hv]; norm_num
      have hne1 : y ^ (7 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      have hne2 : (y + 1) ^ (23 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hne3 : v ^ (37 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv _).ne'
      calc (((389 * y ^ 2 + 3000 * y + 100) / 100) * v ^ 2) / ((y ^ (7 / 8 : ℝ) * (y + 1) ^ (23 / 8 : ℝ)) * v ^ (37 / 8 : ℝ))
          = (1 / (y ^ (7 / 8 : ℝ) * ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)))) * (v ^ 2 / v ^ (37 / 8 : ℝ)) := by field_simp
        _ = _ := by rw [hv1]
    rw [huv, hnum_uv, hdiv_uv, Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le, ← Real.rpow_mul hv.le]
    have he1 : (7 / 8 : ℝ) * (10 / 7 : ℝ) = 5 / 4 := by norm_num
    have he3 : (-(21 / 8 : ℝ)) * (10 / 7 : ℝ) = -(15 / 4 : ℝ) := by norm_num
    rw [he1, he3, hsq, h1, h2]
    have hpoly : 1683 * (x * D) ^ 2 + 15770 * (x * D) * D + 300 * D ^ 2 = (1683 * x ^ 2 + 15770 * x + 300) * D ^ 2 := by ring
    rw [hpoly]
    have hDpow : D ^ 2 * D ^ 2 * D * D ^ (3 / 4 : ℝ) = D ^ (23 / 4 : ℝ) := by
      have : D ^ 2 * D ^ 2 * D = D ^ (5 : ℝ) := by rw [show (5 : ℝ) = ((5 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [this, ← Real.rpow_add hD]; norm_num
    have hD2 : D ^ (15 / 4 : ℝ) * D ^ 2 = D ^ (23 / 4 : ℝ) := by
      rw [show D ^ 2 = D ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hD]; norm_num
    have hxpow : x ^ 2 * x ^ (1 / 2 : ℝ) = x ^ (5 / 2 : ℝ) := by
      rw [show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hx]; norm_num
    have hvpow : v ^ (-(15 / 4 : ℝ)) * v ^ (15 / 4 : ℝ) = 1 := by rw [← Real.rpow_add hv]; norm_num
    have hneD : D ^ (23 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have hneX : x ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hneX1 : (x + 1) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hneY : y ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    have hneY1 : ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc ((1683 * x ^ 2 + 15770 * x + 300) * D ^ 2 / 10000) / ((x * D) ^ 2 * D ^ 2 * (x ^ (1 / 2 : ℝ) * D) * ((x + 1) ^ (3 / 4 : ℝ) * D ^ (3 / 4 : ℝ))) *
          (1 / (y ^ (5 / 4 : ℝ) * ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ)) * v ^ (-(15 / 4 : ℝ))) *
          ((x * y + 1) ^ (15 / 4 : ℝ) * D ^ (15 / 4 : ℝ) * v ^ (15 / 4 : ℝ))
        = ((1683 * x ^ 2 + 15770 * x + 300) / 10000) * (x * y + 1) ^ (15 / 4 : ℝ) *
          (D ^ (15 / 4 : ℝ) * D ^ 2) * (v ^ (-(15 / 4 : ℝ)) * v ^ (15 / 4 : ℝ)) /
          ((x ^ 2 * x ^ (1 / 2 : ℝ)) * (D ^ 2 * D ^ 2 * D * D ^ (3 / 4 : ℝ)) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) *
            ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ)) := by ring
      _ = _ := by rw [hDpow, hD2, hxpow, hvpow]; field_simp
  rw [hhom, le_div_iff₀ (by positivity)]
  have hy_le1 (hy1 : y ≤ 1) : ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ) ≤ 1 := by
    have h23 : (y + 1) ^ (23 / 8 : ℝ) ≤ (y + 1) ^ 3 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ y + 1) (by norm_num : (23 / 8 : ℝ) ≤ 3)
      simpa [show (y + 1) ^ (3 : ℝ) = (y + 1) ^ 3 by rw [show (3 : ℝ) = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hq : (y + 1) ^ 3 ≤ (389 * y ^ 2 + 3000 * y + 100) / 100 := by
      nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - y by linarith)]
    have hfrac : (y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100) ≤ 1 :=
      (div_le_one (by positivity)).mpr (h23.trans hq)
    simpa using Real.rpow_le_rpow (by positivity) hfrac (by norm_num : (0 : ℝ) ≤ 10 / 7)
  have hy_ge1 (hy1 : 1 ≤ y) : ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ) ≤
      (143700 / 1000000 : ℝ) * y ^ (5 / 4 : ℝ) := by
    set t : ℝ := 1 / y
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one hy]; exact hy1
    have hrew : (y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100) =
        y ^ (7 / 8 : ℝ) * ((1 + t) ^ (23 / 8 : ℝ) / ((389 + 3000 * t + 100 * t ^ 2) / 100)) := by
      dsimp only [t]
      have h1 : (y + 1) ^ (23 / 8 : ℝ) = y ^ (23 / 8 : ℝ) * (1 + 1 / y) ^ (23 / 8 : ℝ) := by
        rw [← Real.mul_rpow hy.le (by positivity)]; congr 1; field_simp
      have h2 : (389 * y ^ 2 + 3000 * y + 100) / 100 = y ^ 2 * ((389 + 3000 * (1 / y) + 100 * (1 / y) ^ 2) / 100) := by field_simp
      have h3 : y ^ (23 / 8 : ℝ) / y ^ 2 = y ^ (7 / 8 : ℝ) := by
        rw [show y ^ 2 = y ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_sub hy]; norm_num
      rw [h1, h2]
      have hne : (389 + 3000 * (1 / y) + 100 * (1 / y) ^ 2) / 100 ≠ 0 := by positivity
      calc y ^ (23 / 8 : ℝ) * (1 + 1 / y) ^ (23 / 8 : ℝ) / (y ^ 2 * ((389 + 3000 * (1 / y) + 100 * (1 / y) ^ 2) / 100))
          = (y ^ (23 / 8 : ℝ) / y ^ 2) * ((1 + 1 / y) ^ (23 / 8 : ℝ) / ((389 + 3000 * (1 / y) + 100 * (1 / y) ^ 2) / 100)) := by field_simp
        _ = _ := by rw [h3]
    have h23 : (1 + t) ^ (23 / 8 : ℝ) ≤ (1 + t) ^ 3 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + t) (by norm_num : (23 / 8 : ℝ) ≤ 3)
      simpa [show (1 + t) ^ (3 : ℝ) = (1 + t) ^ 3 by rw [show (3 : ℝ) = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]] using this
    have hq : (1 + t) ^ 3 / ((389 + 3000 * t + 100 * t ^ 2) / 100) ≤ 100 / 389 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - t by linarith)]
    have hbase : (1 + t) ^ (23 / 8 : ℝ) / ((389 + 3000 * t + 100 * t ^ 2) / 100) ≤ 100 / 389 :=
      (div_le_div_of_nonneg_right h23 (by positivity)).trans hq
    have hpow : (100 / 389 : ℝ) ^ (10 / 7 : ℝ) ≤ 143700 / 1000000 := by
      apply le_rpow_of_pow_le_r9 (n := 7) (by decide) (by positivity) (by norm_num)
      rw [← Real.rpow_natCast ((100 / 389 : ℝ) ^ (10 / 7 : ℝ)) 7, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hrew, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le,
        show (7 / 8 : ℝ) * (10 / 7 : ℝ) = 5 / 4 by norm_num, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 10 / 7)).trans hpow) (by positivity)
  have hx_le1 (hx1 : x ≤ 1) : (x + 1) ^ (3 / 4 : ℝ) ≤ 1 + (3 / 4 : ℝ) * x := by
    simpa only [add_comm] using rpow_three_quarter_le_lin_r9 hx.le
  have hx_ge1 (hx1 : 1 ≤ x) : (x + 1) ^ (3 / 4 : ℝ) ≤ x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
    have h1 : (x + 1) ^ (3 / 4 : ℝ) = x ^ (3 / 4 : ℝ) * (1 + 1 / x) ^ (3 / 4 : ℝ) := by
      rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left (rpow_three_quarter_le_lin_r9 (by positivity : (0 : ℝ) ≤ 1 / x)) (by positivity : (0 : ℝ) ≤ x ^ (3 / 4 : ℝ))
    refine h2.trans_eq ?_
    rw [mul_add, mul_one, mul_left_comm (x ^ (3 / 4 : ℝ)) (3 / 4 : ℝ),
        show x ^ (3 / 4 : ℝ) * (1 / x) = x ^ (-(1 / 4 : ℝ)) by
          rw [show (1 / x : ℝ) = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hx]; norm_num]
  have hamA := amgm_15_4_a_r9 hxy
  have hamB := amgm_15_4_b_r9 hxy
  rw [Real.mul_rpow hx.le hy.le] at hamA hamB
  by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1
  · have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) *
        ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ) ≤
        (x ^ (5 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (9 / 4 : ℝ)) * (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hs1 : x ^ (5 / 4 : ℝ) * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
      have hs2 : x ^ (9 / 4 : ℝ) * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) * x := by
        rw [← Real.rpow_add hx, show x ^ (5 / 2 : ℝ) * x = x ^ (5 / 2 : ℝ) * x ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hx]; norm_num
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
    have hpoly : (1831 / 1000 : ℝ) * (x ^ (5 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (9 / 4 : ℝ)) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamA (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 1831 / 1000)]
  · have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) *
        ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ) ≤
        ((143700 / 1000000 : ℝ) * (1 + (3 / 4 : ℝ) * x)) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_le1 hx1) (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy25 : y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) = y ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      calc x ^ (5 / 2 : ℝ) * (1 + 3 / 4 * x) * (y ^ (5 / 4 : ℝ) * (143700 / 1000000 * y ^ (5 / 4 : ℝ)))
          = 143700 / 1000000 * (1 + 3 / 4 * x) * (x ^ (5 / 2 : ℝ) * (y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))) := by ring
        _ = _ := by rw [hy25]
    have hpoly : (1831 / 1000 : ℝ) * ((143700 / 1000000 : ℝ) * (1 + (3 / 4 : ℝ) * x)) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamB (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 1831 / 1000)]
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) *
        ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ) ≤
        (x ^ 2 + (3 / 4 : ℝ) * x) * (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_le1 hy1) (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hx2 : x ^ 2 * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) * x ^ (3 / 4 : ℝ) := by
        rw [show x ^ 2 = x ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
      have hx1a : x * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
        have h : x ^ (1 : ℝ) * x ^ (5 / 4 : ℝ) = x ^ (5 / 2 : ℝ) * x ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
        simpa only [Real.rpow_one] using h
      symm
      calc (x ^ 2 + 3 / 4 * x) * (x ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))
          = ((x ^ 2 * x ^ (5 / 4 : ℝ)) + 3 / 4 * (x * x ^ (5 / 4 : ℝ))) * y ^ (5 / 4 : ℝ) := by ring
        _ = x ^ (5 / 2 : ℝ) * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) * (y ^ (5 / 4 : ℝ) * 1) := by
            rw [hx2, hx1a]; ring
    have hpoly : (1831 / 1000 : ℝ) * (x ^ 2 + (3 / 4 : ℝ) * x) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamA (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 1831 / 1000)]
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hy1' : 1 ≤ y := le_of_not_ge hy1
    have hden : x ^ (5 / 2 : ℝ) * (x + 1) ^ (3 / 4 : ℝ) * y ^ (5 / 4 : ℝ) *
        ((y + 1) ^ (23 / 8 : ℝ) / ((389 * y ^ 2 + 3000 * y + 100) / 100)) ^ (10 / 7 : ℝ) ≤
        ((143700 / 1000000 : ℝ) * (x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)))) * (x ^ (5 / 2 : ℝ) * y ^ (5 / 2 : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hx_ge1 hx1') (by positivity : (0 : ℝ) ≤ x ^ (5 / 2 : ℝ)))
        (mul_le_mul_of_nonneg_left (hy_ge1 hy1') (by positivity : (0 : ℝ) ≤ y ^ (5 / 4 : ℝ))) (by positivity) (by positivity)
      refine (le_of_eq (by ring)).trans (h1.trans_eq ?_)
      have hy25 : y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ) = y ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hy]; norm_num
      calc x ^ (5 / 2 : ℝ) * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) *
            (y ^ (5 / 4 : ℝ) * (143700 / 1000000 * y ^ (5 / 4 : ℝ)))
          = 143700 / 1000000 * (x ^ (3 / 4 : ℝ) + 3 / 4 * x ^ (-(1 / 4 : ℝ))) *
            (x ^ (5 / 2 : ℝ) * (y ^ (5 / 4 : ℝ) * y ^ (5 / 4 : ℝ))) := by ring
        _ = _ := by rw [hy25]
    have hx_m : x ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : -(1 / 4 : ℝ) ≤ 0); simpa using this
    have hx_a : x ^ (3 / 4 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num : (3 / 4 : ℝ) ≤ 1); simpa using this
    have hpoly : (1831 / 1000 : ℝ) * ((143700 / 1000000 : ℝ) * (x ^ (3 / 4 : ℝ) + (3 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)))) ≤
        (1088002 / 100000 : ℝ) * ((1683 * x ^ 2 + 15770 * x + 300) / 10000) := by nlinarith
    have hmul := mul_le_mul hpoly hamB (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 1831 / 1000)]

private theorem case3_card_bound_psiB (psiB : ℝ → ℝ → ℝ) (rhoB : ℝ)
    (hrhoB_nn : 0 ≤ rhoB) (hrhoB_lt1 : rhoB < 1)
    (hpsi_pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < psiB u v)
    (hpsi_contract : ∀ u v : ℝ, 0 < u → 0 < v → psiB (2 * u) v + psiB (2 * u + v) v + psiB v (2 * u + v) ≤ rhoB * psiB u v)
    (S_step : Nat) (hS_le : S_step ≤ 512)
    (S : Finset Nat) (hS_sub : S ⊆ BadS S_step) (t : Nat) (ht : t ≤ S_step)
    (T0 cfac : ℝ) (hT0 : 0 < T0) (hcfac : 0 < cfac)
    (hpar : ∃ b, ∀ x ∈ S, x % 2 = b)
    (hC_pos : ∀ x ∈ S, 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1)
    (hC_even : ∀ x ∈ S, (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0)
    (huv_fac : ∀ x ∈ S,
      let u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      let v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) + 1 ≤ cfac * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)))
    (hPsiB : ∀ x ∈ S,
      T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) *
      (cfac * psiB 1 1 * rhoB ^ (S_step - t) / (1 - rhoB)) := by
  let SL : Nat → Finset Nat := fun j =>
    S.filter (fun x => SkywalkNat.step^[S_step + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩)
  have hcov : S ⊆ (Finset.range (512 - S_step)).biUnion SL := by
    intro x hx
    have hbad := Finset.mem_filter.mp (hS_sub hx)
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨L, hL1, hL2, hterm, _⟩ := exists_term_time S_step hS_le hx0 hxp hbad.2
    refine Finset.mem_biUnion.mpr ⟨L - (S_step + 1), Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    rwa [show S_step + (L - (S_step + 1)) = L - 1 by omega]
  have hcard_sum : (S.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S_step), ((SL j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hper_j : ∀ j ∈ Finset.range (512 - S_step),
      ((SL j).card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) * (cfac * psiB 1 1 * rhoB ^ (S_step - t) * rhoB ^ j) := by
    intro j hj
    set Lb := (S_step - t) + j
    let fB : Nat → List StepKind := fun x => (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb).reverse
    have hfib := card_le_list_sum_fiber (SL j) (pathsOf allKinds Lb) fB
      (fun x _ => mem_pathsOf_all (by simp [fB, traceKinds_length]))
    have hper_γ : ∀ γ ∈ pathsOf allKinds Lb,
        (((SL j).filter (fun x => fB x = γ)).card : ℝ) ≤
          (cfac * (2 : ℝ) ^ 256 / T0) * psiB ((runBL (1, 1) γ).1 : ℝ) ((runBL (1, 1) γ).2 : ℝ) := by
      intro γ _
      set F := (SL j).filter (fun x => fB x = γ)
      have huv_pos := runBL_pos γ (by omega : 0 < 1) (by omega : 0 < 1)
      have huR : (0 : ℝ) < ((runBL (1, 1) γ).1 : ℝ) := by exact_mod_cast huv_pos.1
      have hvR : (0 : ℝ) < ((runBL (1, 1) γ).2 : ℝ) := by exact_mod_cast huv_pos.2
      by_cases hFne : F.Nonempty
      · obtain ⟨x0, hx0F⟩ := hFne
        have hx0SL := (Finset.mem_filter.mp hx0F).1
        have hx0S := (Finset.mem_filter.mp hx0SL).1
        obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub hx0S)).1
        set uv := runBL (1, 1) γ
        have hstate_all : ∀ x ∈ F, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨uv.1, uv.2⟩ := by
          intro x hxF
          have hxSL := (Finset.mem_filter.mp hxF).1
          have hfx : fB x = γ := (Finset.mem_filter.mp hxF).2
          have hterm := (Finset.mem_filter.mp hxSL).2
          have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
          have halive : ∀ i < Lb, 0 < (SkywalkNat.step^[i] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
            intro i hi; rw [← Function.iterate_add_apply]
            exact iter_alive_of_u_ne_zero _ (show i + t ≤ S_step + j by omega) (by rw [hterm]; decide)
          have hB := runB_traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb hval.1 hval.2.1 halive
          rw [← Function.iterate_add_apply, show Lb + t = S_step + j by omega, hterm] at hB
          have hrev : runB (1, 1) (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb) = uv := by
            dsimp only [uv]; rw [← hfx]; exact (runBL_reverse (1, 1) _).symm
          rw [hrev] at hB
          exact SkywalkNat.State.ext (congrArg Prod.fst hB).symm (congrArg Prod.snd hB).symm
        have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
        have hcop_uv : uv.1.Coprime uv.2 := by
          have hg0 := hval0.2.2.trans (canonical_coprime_p hx0_0 hx0_p); rw [hstate_all x0 hx0F] at hg0; exact hg0
        have hv_odd : uv.2 % 2 = 1 := by have ho := hval0.2.1; rw [hstate_all x0 hx0F] at ho; exact ho
        obtain ⟨bp, hbp⟩ := hpar
        have hcardF := backward_state_fiber_card_sharp F
          (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
          ⟨bp, fun x hx => hbp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩
          t uv.1 uv.2 huv_pos.1 huv_pos.2 hv_odd hcop_uv
          (fun x hx => ⟨hstate_all x hx,
            hC_pos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
            hC_even x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩)
        have hfac0 := huv_fac x0 hx0S
        rw [hstate_all x0 hx0F] at hfac0
        have hcardF_real : (F.card : ℝ) ≤ cfac * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ)) := by
          have hcR : (F.card : ℝ) ≤ ((ECDSAAdd.p / (2 * uv.1 * uv.2) + 1 : Nat) : ℝ) := by exact_mod_cast hcardF
          have hdiv : ((ECDSAAdd.p / (2 * uv.1 * uv.2) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((uv.1 : ℝ) * (uv.2 : ℝ))) := by
            have h := Nat.cast_div_le (α := ℝ) (m := ECDSAAdd.p) (n := 2 * uv.1 * uv.2)
            push_cast at h; exact h.trans_eq (by congr 1; ring)
          have hcR2 : (F.card : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((uv.1 : ℝ) * (uv.2 : ℝ))) + 1 := by push_cast at hcR; linarith
          exact hcR2.trans hfac0
        have hpsi_gt : T0 < (uv.1 : ℝ) * (uv.2 : ℝ) * psiB (uv.1 : ℝ) (uv.2 : ℝ) := by
          have h1 := hPsiB x0 hx0S; rw [hstate_all x0 hx0F] at h1; exact h1
        have h1le : 1 / ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤ psiB (uv.1 : ℝ) (uv.2 : ℝ) / T0 := by
          rw [div_le_div_iff₀ (by positivity) hT0]; linarith
        refine hcardF_real.trans ?_
        calc cfac * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ))
            = (cfac * (2 : ℝ) ^ 256) * (1 / ((uv.1 : ℝ) * (uv.2 : ℝ))) := by ring
          _ ≤ (cfac * (2 : ℝ) ^ 256) * (psiB (uv.1 : ℝ) (uv.2 : ℝ) / T0) := mul_le_mul_of_nonneg_left h1le (by positivity)
          _ = (cfac * (2 : ℝ) ^ 256 / T0) * psiB (uv.1 : ℝ) (uv.2 : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
        have h1 := hpsi_pos _ _ huR hvR; positivity
    have hsum1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at hsum1
    have htree := sum_pathsAll_B psiB rhoB hrhoB_nn hpsi_contract Lb 1 1 (by omega) (by omega)
    have hsum2 := hsum1.trans (mul_le_mul_of_nonneg_left htree (by positivity))
    refine hsum2.trans_eq ?_
    dsimp only [Lb]; rw [pow_add rhoB]; simp only [Nat.cast_one]; field_simp [hT0.ne']
  have hsum_all := hcard_sum.trans (Finset.sum_le_sum hper_j)
  rw [← Finset.mul_sum] at hsum_all
  have hg := geom_sum_le_inv hrhoB_nn hrhoB_lt1 (512 - S_step)
  have hpsi11 : 0 ≤ psiB 1 1 := (hpsi_pos 1 1 (by norm_num) (by norm_num)).le
  have hrp : 0 ≤ rhoB ^ (S_step - t) := pow_nonneg hrhoB_nn _
  have hmul : (∑ j ∈ Finset.range (512 - S_step), cfac * psiB 1 1 * rhoB ^ (S_step - t) * rhoB ^ j) ≤
      cfac * psiB 1 1 * rhoB ^ (S_step - t) / (1 - rhoB) := by
    rw [← Finset.mul_sum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hg) (by positivity)
  exact hsum_all.trans (mul_le_mul_of_nonneg_left hmul (by positivity))

theorem badS_k0_zero_union_S1_R9 (S m : Nat) (s : ℝ) (hS : S ≤ 512) (hm : 1 + m ≤ S) (hs : 0 < s) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m +
      (1000 / 1831 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 10 +
      (3 / 4 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - (1 + m)) / (1 - rhoB4625_R9) / s ^ 7) := by
  set T0 : ℝ := s ^ 7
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
         psiB4625_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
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
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((1000 / 1831 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 10) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S2 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper_γ : ∀ γ ∈ pathsOf allKinds m,
        ((S2.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s ^ 10 * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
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
            psiB4625_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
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
        have hcoup := coupling_lower_375_4625_R9 hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1)
        have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
          exact_mod_cast hdot0.le.trans p_lt_256.le
        have hpow960 : (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (15 / 4 : ℝ) ≤ (2 : ℝ) ^ 960 := by
          refine (Real.rpow_le_rpow (by positivity) hlinR (by norm_num)).trans_eq ?_
          rw [← Real.rpow_natCast (2 : ℝ) 256, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) 960]; norm_num
        have hpsi_pow : (((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) *
            psiB4625_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                        ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (10 / 7 : ℝ) ≤ s ^ 10 := by
          refine (Real.rpow_le_rpow (by
            have := psiB4625_R9_pos (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1); positivity)
            hpsi_le (by norm_num)).trans_eq ?_
          dsimp only [T0]
          rw [← Real.rpow_natCast s 7, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 10]; norm_num
        have hphiF_pos := phiF375_R8_pos hC_R hD_R
        have h1 : (1831 / 1000 : ℝ) ≤ phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s ^ 10 * (2 : ℝ) ^ 960 :=
          hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_pow hphiF_pos.le) hpow960 (by positivity) (by positivity))
        have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
        have h2 : (1 : ℝ) ≤ (1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s ^ 10 * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
          have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1000 / 1831)
          have heq1 : (1000 / 1831 : ℝ) * (1831 / 1000 : ℝ) = 1 := by norm_num
          have heq2 : (1000 / 1831 : ℝ) * (phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s ^ 10 * (2 : ℝ) ^ 960) =
              (1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s ^ 10 * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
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
    have hpow : (2 : ℝ) ^ 960 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 704 := by rw [show (960 : Nat) = 256 + 704 from rfl, pow_add]
    rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 704 = P704; ring
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((3 / 4 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - t) / (1 - rhoB4625_R9) / s ^ 7) := by
    have hS3_sub : S3 ⊆ BadS S := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1
    have h3 := case3_card_bound_psiB psiB4625_R9 rhoB4625_R9 (by unfold rhoB4625_R9; norm_num) (by unfold rhoB4625_R9; norm_num)
      (fun _ _ hu hv => psiB4625_R9_pos hu hv) (fun _ _ hu hv => psiB4625_R9_contract hu hv)
      S hS S3 hS3_sub t hm T0 (3 / 4 : ℝ) hT0 (by norm_num)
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
          have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by have hz : ((a : Int) - (b : Int)) ^ 2 ≥ 0 := sq_nonneg _; zify; nlinarith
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
    exact h3.trans_eq (by dsimp only [t, T0]; ring)
  generalize (2 : ℝ) ^ 256 = P256 at hS1 hS2 hS3 ⊢
  generalize (2 : ℝ) ^ 704 = P704 at hS2 ⊢
  linarith

def d_S2fac375_4625_R9 : DyadicHi := DyadicHi.ofRat 1000 1831
def d_rhoB4625_R9 : DyadicHi := DyadicHi.ofRat 32620 100000
def d_S3o1Q1_4625_R9 : DyadicHi := DyadicHi.ofRat 1109795351 89840000

def evalK0ZeroQ1_440_R9 (S m e tNum tDen : Nat) : DyadicHi :=
  let s1 := (d_phiG4_R9_21.mul (d_muG4_R9.pow m)).shift 192
  let s2 := ((d_S2fac375_4625_R9.mul ((DyadicHi.ofRat tNum tDen).pow 10)).mul (d_phiF375_R8_21.mul (d_rhoF375_R8_R8.pow m))).shift (704 - 10 * (e : Int))
  let s3 := ((d_S3o1Q1_4625_R9.mul ((DyadicHi.ofRat tDen tNum).pow 7)).mul (d_rhoB4625_R9.pow (S - (1 + m)))).shift (7 * (e : Int))
  (s1.add s2).add s3

theorem evalK0ZeroQ1_440_R9_sound (S m e tNum tDen : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (htN : 0 < tNum) (htD : 0 < tDen) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalK0ZeroQ1_440_R9 S m e tNum tDen).toReal * (2 : ℝ) ^ 256 := by
  set s : ℝ := ((tNum : ℝ) / (tDen : ℝ)) / (2 : ℝ) ^ e
  have hs : 0 < s := by dsimp [s]; positivity
  have hb := badS_k0_zero_union_S1_R9 S m s hS hm hs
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
  have hrB : rhoB4625_R9 ≤ d_rhoB4625_R9.toReal :=
    (le_of_eq (by unfold rhoB4625_R9; norm_num)).trans (DyadicHi.ofRat_sound 32620 100000 (by decide))
  have h1 : (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m ≤ ((d_phiG4_R9_21.mul (d_muG4_R9.pow m)).shift 192).toReal := by
    have hmu_nn : (0 : ℝ) ≤ muG4_R9 := by unfold muG4_R9; norm_num
    have hp := (pow_le_pow_left₀ hmu_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg hmu_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ 192)]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ 192)
  have hS2_le : (1000 / 1831 : ℝ) ≤ d_S2fac375_4625_R9.toReal := DyadicHi.ofRat_sound 1000 1831 (by decide)
  have hS3_le : (3 / 4 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9) ≤ d_S3o1Q1_4625_R9.toReal := by
    have hp11 : psiB4625_R9 1 1 ≤ 11097953510 / 1000000000 := psiB4625_R9_11_le
    have hrb : rhoB4625_R9 = 32620 / 100000 := rfl
    rw [hrb]
    have hnum : (3 / 4 : ℝ) * psiB4625_R9 1 1 / (1 - 32620 / 100000) ≤ (1109795351 : ℝ) / 89840000 := by
      calc (3 / 4 : ℝ) * psiB4625_R9 1 1 / (1 - 32620 / 100000)
          ≤ (3 / 4 : ℝ) * (11097953510 / 1000000000) / (1 - 32620 / 100000) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp11 (by norm_num)) (by norm_num)
        _ = (1109795351 : ℝ) / 89840000 := by norm_num
    exact hnum.trans (DyadicHi.ofRat_sound 1109795351 89840000 (by decide))
  have h2 : (1000 / 1831 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 10 ≤
      (((d_S2fac375_4625_R9.mul ((DyadicHi.ofRat tNum tDen).pow 10)).mul (d_phiF375_R8_21.mul (d_rhoF375_R8_R8.pow m))).shift (704 - 10 * (e : Int))).toReal := by
    have hr_nn : (0 : ℝ) ≤ rhoF375_R8 := by unfold rhoF375_R8; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hrF2 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1' := (mul_le_mul hf21_2 hp (pow_nonneg hr_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have ht10 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tNum tDen htD) 10).trans (DyadicHi.pow_sound _ 10 (by decide))
    have hfac := (mul_le_mul hS2_le ht10 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2' := (mul_le_mul hfac h1' (mul_nonneg (phiF375_R8_pos (by norm_num) (by norm_num)).le (pow_nonneg hr_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (1000 / 1831 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 10 =
        (((1000 / 1831 : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) ^ 10) * (phiF375_R8 2 1 * rhoF375_R8 ^ m)) *
          (2 : ℝ) ^ ((704 : Int) - 10 * (e : Int)) := by
      dsimp only [s]
      rw [div_pow, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show (704 : Int) = ((704 : Nat) : Int) from rfl,
          zpow_natCast, show (10 * (e : Int)) = (((10 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (10 * e) = ((2 : ℝ) ^ e) ^ 10 by rw [mul_comm, pow_mul]]
      generalize (2 : ℝ) ^ 704 = P704; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have h3 : (3 / 4 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - (1 + m)) / (1 - rhoB4625_R9) / s ^ 7 ≤
      (((d_S3o1Q1_4625_R9.mul ((DyadicHi.ofRat tDen tNum).pow 7)).mul (d_rhoB4625_R9.pow (S - (1 + m)))).shift (7 * (e : Int))).toReal := by
    have hr_nn : (0 : ℝ) ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have ht7 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tDen tNum htN) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    have hfac := (mul_le_mul hS3_le ht7 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h1' := (mul_le_mul hfac hp (pow_nonneg hr_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (3 / 4 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - (1 + m)) / (1 - rhoB4625_R9) / s ^ 7 =
        ((((3 / 4 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9)) * ((tDen : ℝ) / (tNum : ℝ)) ^ 7) *
          rhoB4625_R9 ^ (S - (1 + m))) * (2 : ℝ) ^ (7 * (e : Int)) := by
      dsimp only [s]
      rw [div_pow, show (7 * (e : Int)) = (((7 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (7 * e) = ((2 : ℝ) ^ e) ^ 7 by rw [mul_comm, pow_mul]]
      field_simp
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hsum : _ ≤ (evalK0ZeroQ1_440_R9 S m e tNum tDen).toReal :=
    (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))


/-! #### Part B: `psiB375_R9` (`rho = 45975/100000`, `S3facR9 = 7462/1000`) & `evalBadDropTailStepR9` -/

def P_B375_R9 (u v : ℝ) : ℝ :=
  727235791003378656304835861043817762002923683840 * v ^ 35 + 90592634676585053931963798477117307203488964537221120 * u * v ^ 34 + 4467286398502484850899334090532536892870149188677059739648 * u ^ 2 * v ^ 33 + 65920738351762591281517960471048186158477717046142553506709504 * u ^ 3 * v ^ 32 +
  812938630066336291056623379209575928571799988454575334908166668288 * u ^ 4 * v ^ 31 + 2171954026041066894804071350324389528308084361448586048510058217603072 * u ^ 5 * v ^ 30 + 7439953746717791341078297921810682158231914195547549200310980287787958272 * u ^ 6 * v ^ 29 + 4995482714371182554842012953762169718918584547926891302997316534911446810624 * u ^ 7 * v ^ 28 +
  3672457256174292314694001762282468744521509928630355700606046460126990985854976 * u ^ 8 * v ^ 27 + 817909368622140295853817575059523838177349397478611625617305595103731455363121152 * u ^ 9 * v ^ 26 + 121222657595986004372737179186435400298699148147386479096150040025526996905804955648 * u ^ 10 * v ^ 25 + 8651186194340494770845562177887313155953451369500594028321884848495444098982879428608 * u ^ 11 * v ^ 24 +
  347665572684293292853012706808307264177647204199786644231089155384213277897728091750400 * u ^ 12 * v ^ 23 + 7763620027249401086476027878234352500694998632377457956546283184119881351014267215675392 * u ^ 13 * v ^ 22 + 98222968740221236997440059333368436829561697123712402222290490805433962335707561382117376 * u ^ 14 * v ^ 21 + 691431492596715929003353853911684072861289034696173299799103751014573522391497024634617856 * u ^ 15 * v ^ 20 +
  2642588652175176724500033910183772378136352840388997974625895284289346572169065938221531136 * u ^ 16 * v ^ 19 + 5357957762642551706052398630225201758313354620376860119216155951364541925418014380144984064 * u ^ 17 * v ^ 18 + 5639552697456709384262603816032851802733028604270873117636422760153537678978243738189430784 * u ^ 18 * v ^ 17 + 3085746745175555221764049986722944039655699432798073571651588161254952502990622753099350016 * u ^ 19 * v ^ 16 +
  902093583317258181443364586888900678771431263860719895198069835323189907554412926276206592 * u ^ 20 * v ^ 15 + 145057703068845381500446320893630677780859688489674531343514838225947415893755243719032832 * u ^ 21 * v ^ 14 + 13115549673101271630395446324865102812698469166336306410535512049861273484243548904620032 * u ^ 22 * v ^ 13 + 661498128972147561311202988963655162267008626057025139366297599102588171120784730750976 * u ^ 23 * v ^ 12 +
  18278973652104622171597651129677288995639381149455091676471929028823069994194760105984 * u ^ 24 * v ^ 11 + 264436614166652456416139489191442644565894234736705047149931470171940101722585694208 * u ^ 25 * v ^ 10 + 2036745871852104935684967182721922549100280407826003201903120022814614246966427648 * u ^ 26 * v ^ 9 + 7442123387431210106825312702764812387531887546083579263303592411863047903117312 * u ^ 27 * v ^ 8 +
  15382776697094399470240638737657277192059410066367220846970089652814851604480 * u ^ 28 * v ^ 7 + 13646305047921479166541380580357504618742816218172919187114524739461185536 * u ^ 29 * v ^ 6 + 7093186445159598613711573537222679272149947037011202488043179501158400 * u ^ 30 * v ^ 5 + 1570778482433842095613556876517610168661928004047724844674587820032 * u ^ 31 * v ^ 4 +
  187555891743137562312710804968944696204918561172657353783246848 * u ^ 32 * v ^ 3 + 9829362440490746183414123539230306168598370034416017735680 * u ^ 33 * v ^ 2 + 225564628956008485595758986109932033281080863274041344 * u ^ 34 * v + 1740563648811741955373097151189324622425697026048 * u ^ 35

noncomputable def psiB375_R9 (u v : ℝ) : ℝ :=
  P_B375_R9 u v / (10000000 * u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) * DR_B6 u v * Q_B u v)

def psiBr375_R9 (u v : ℝ) : ℝ :=
  P_B375_R9 u v / (10000000 * u * v * (u + v) ^ 2 * DR_B6 u v * Q_B u v)

def rhoB375_R9 : ℝ := 45975 / 100000

namespace HPoly

def pB375R9n : List Nat := [727235791003378656304835861043817762002923683840, 90592634676585053931963798477117307203488964537221120, 4467286398502484850899334090532536892870149188677059739648, 65920738351762591281517960471048186158477717046142553506709504, 812938630066336291056623379209575928571799988454575334908166668288, 2171954026041066894804071350324389528308084361448586048510058217603072, 7439953746717791341078297921810682158231914195547549200310980287787958272, 4995482714371182554842012953762169718918584547926891302997316534911446810624, 3672457256174292314694001762282468744521509928630355700606046460126990985854976, 817909368622140295853817575059523838177349397478611625617305595103731455363121152, 121222657595986004372737179186435400298699148147386479096150040025526996905804955648, 8651186194340494770845562177887313155953451369500594028321884848495444098982879428608, 347665572684293292853012706808307264177647204199786644231089155384213277897728091750400, 7763620027249401086476027878234352500694998632377457956546283184119881351014267215675392, 98222968740221236997440059333368436829561697123712402222290490805433962335707561382117376, 691431492596715929003353853911684072861289034696173299799103751014573522391497024634617856, 2642588652175176724500033910183772378136352840388997974625895284289346572169065938221531136, 5357957762642551706052398630225201758313354620376860119216155951364541925418014380144984064, 5639552697456709384262603816032851802733028604270873117636422760153537678978243738189430784, 3085746745175555221764049986722944039655699432798073571651588161254952502990622753099350016, 902093583317258181443364586888900678771431263860719895198069835323189907554412926276206592, 145057703068845381500446320893630677780859688489674531343514838225947415893755243719032832, 13115549673101271630395446324865102812698469166336306410535512049861273484243548904620032, 661498128972147561311202988963655162267008626057025139366297599102588171120784730750976, 18278973652104622171597651129677288995639381149455091676471929028823069994194760105984, 264436614166652456416139489191442644565894234736705047149931470171940101722585694208, 2036745871852104935684967182721922549100280407826003201903120022814614246966427648, 7442123387431210106825312702764812387531887546083579263303592411863047903117312, 15382776697094399470240638737657277192059410066367220846970089652814851604480, 13646305047921479166541380580357504618742816218172919187114524739461185536, 7093186445159598613711573537222679272149947037011202488043179501158400, 1570778482433842095613556876517610168661928004047724844674587820032, 187555891743137562312710804968944696204918561172657353783246848, 9829362440490746183414123539230306168598370034416017735680, 225564628956008485595758986109932033281080863274041344, 1740563648811741955373097151189324622425697026048]

set_option maxRecDepth 100000 in
theorem evalH_pB375R9n (u v : ℝ) : evalH (pB375R9n.map Int.ofNat) u v = P_B375_R9 u v := by
  simp only [pB375R9n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B375_R9; push_cast; ring

theorem evalH_hB375R9 (u v : ℝ) : evalH [867, 1011] u v = 1011 * u + 867 * v := by simp [evalH]; ring

def cB375R9A : FPoly := [(147120000, [⟨pB375R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 3⟩,
  ⟨[100, 141], 1, 0, 0, 1, 1⟩, ⟨[25, 141], 1, 0, 0, 1, 1⟩, ⟨[19, 23], 1, 0, 0, 1, 3⟩] ++
  substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
  [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]

def cB375R9B : FPoly := [
  (733608, [⟨pB375R9n, 2, 0, 0, 1, 1⟩, ⟨nEB375n, 1, 0, 0, 1, 1⟩,
    ⟨[1, 1], 1, 0, 0, 1, 3⟩, ⟨[25, 141], 1, 0, 0, 1, 1⟩, ⟨[19, 23], 1, 0, 0, 1, 3⟩] ++
    dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (70711, [⟨pB375R9n, 2, 1, 0, 1, 1⟩, ⟨nOB375R8n, 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (70711, [⟨pB375R9n, 0, 1, 2, 1, 1⟩, ⟨nOB375R8n, 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[100, 141], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB375R9_ident (u v : ℝ) : fEvR cB375R9A u v - fEvR cB375R9B u v =
    (147120000 : ℝ) * P_B375_R9 u v * (u + v) * (2 * u + v) ^ 3 * (141 * u + 100 * v) * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) *
      Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (733608 * P_B375_R9 (2 * u) v * ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) *
        (u + v) ^ 3 * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) *
        Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 70711 * P_B375_R9 (2 * u + v) v *
        (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
        u * (2 * u + v) * (141 * u + 100 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) *
        Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 70711 * P_B375_R9 v (2 * u + v) *
        (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
        u * (2 * u + v) * (141 * u + 100 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v *
        Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB375R9A, cB375R9B, fEvR, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375R9n, evalH_qBn, evalH_b21, evalH_b11, evalH_u1,
    evalH_tBE375, evalH_tBO375R8, evalH_uBO375R8, evalH_nEB375, evalH_nOB375R8]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB375R9_cert : checkPiecesF cB375R9A cB375R9B 146 3520 ((0, 1) :: bpR9) = true := by decide +kernel

def loB375R9A : FPoly := [(1, [⟨pB375R9n, 1, 0, 0, 1, 1⟩])]
def loB375R9B : FPoly := [(10000, [⟨[822, 986], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB375R9_ident (u v : ℝ) : fEvR loB375R9A u v - fEvR loB375R9B u v =
    P_B375_R9 u v - 10000 * (986 * u + 822 * v) * DR_B6 u v * Q_B u v := by
  simp only [loB375R9A, loB375R9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375R9n, evalH_lB375R12, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB375R9_cert : checkPiecesF loB375R9A loB375R9B 35 800 ((0, 1) :: bpR9) = true := by decide +kernel

def hiB375R9A : FPoly := [(10000, [⟨[867, 1011], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]
def hiB375R9B : FPoly := [(1, [⟨pB375R9n, 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem hiB375R9_ident (u v : ℝ) : fEvR hiB375R9A u v - fEvR hiB375R9B u v =
    10000 * (1011 * u + 867 * v) * DR_B6 u v * Q_B u v - P_B375_R9 u v := by
  simp only [hiB375R9A, hiB375R9B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB375R9n, evalH_hB375R9, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem hiB375R9_cert : checkPiecesF hiB375R9A hiB375R9B 35 800 ((0, 1) :: bpR9) = true := by decide +kernel

end HPoly

theorem psiB375_R9_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB375_R9 u v := by
  have hR := DR_B6_pos hu hv; unfold psiB375_R9 P_B375_R9 Q_B; positivity

theorem psiBr375_R9_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ psiBr375_R9 u v := by
  have hR := DR_B6_pos hu hv; unfold psiBr375_R9 P_B375_R9 Q_B; positivity

theorem psiB375_R9_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB375_R9 u v = (1 / ((u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v))) * psiBr375_R9 u v := by
  unfold psiB375_R9 psiBr375_R9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hs := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < u + v)
  have hr := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < u * v) (1 / 8 : ℝ)
  field_simp

theorem psiB375_R9_lower_lin {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ((986 * u + 822 * v) / 1000) / (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) ≤ psiB375_R9 u v := by
  unfold psiB375_R9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hs := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < u + v)
  have hr := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < u * v) (1 / 8 : ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpol : 0 ≤ P_B375_R9 u v - 10000 * (986 * u + 822 * v) * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB375R9A HPoly.loB375R9B 35 800 HPoly.bpR9 1 HPoly.loB375R9_cert (by decide) u v hu hv
    have hid := HPoly.loB375R9_ident u v; linarith
  have hm : 0 ≤ u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) := by positivity
  have hid : P_B375_R9 u v * (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) -
      (986 * u + 822 * v) / 1000 * (10000000 * u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) * DR_B6 u v * Q_B u v) =
      (u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) *
        (P_B375_R9 u v - 10000 * (986 * u + 822 * v) * DR_B6 u v * Q_B u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem psiB375_R9_upper_lin {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB375_R9 u v ≤ ((1011 * u + 867 * v) / 1000) / ((u * v) ^ (9 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) := by
  unfold psiB375_R9
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hs := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < u + v)
  have huv98 : (u * v) * (u * v) ^ (1 / 8 : ℝ) = (u * v) ^ (9 / 8 : ℝ) := by
    have h : (u * v) ^ (1 : ℝ) * (u * v) ^ (1 / 8 : ℝ) = (u * v) ^ (9 / 8 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    simpa only [Real.rpow_one] using h
  have hden_eq : 10000000 * u * v * (u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) * DR_B6 u v * Q_B u v =
      10000000 * (u * v) ^ (9 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) * DR_B6 u v * Q_B u v := by
    rw [← huv98]; ring
  rw [hden_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpol : 0 ≤ 10000 * (1011 * u + 867 * v) * DR_B6 u v * Q_B u v - P_B375_R9 u v := by
    have h := HPoly.le_of_piecesF HPoly.hiB375R9A HPoly.hiB375R9B 35 800 HPoly.bpR9 1 HPoly.hiB375R9_cert (by decide) u v hu hv
    have hid := HPoly.hiB375R9_ident u v; linarith
  have hm : 0 ≤ (u * v) ^ (9 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) := by positivity
  have hid : (1011 * u + 867 * v) / 1000 * (10000000 * (u * v) ^ (9 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v) * DR_B6 u v * Q_B u v) -
      P_B375_R9 u v * ((u * v) ^ (9 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) =
      ((u * v) ^ (9 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) *
        (10000 * (1011 * u + 867 * v) * DR_B6 u v * Q_B u v - P_B375_R9 u v) := by ring
  nlinarith [mul_nonneg hm hpol]

theorem psiB375_R9_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB375_R9 (2 * u) v + psiB375_R9 (2 * u + v) v + psiB375_R9 v (2 * u + v) ≤ rhoB375_R9 * psiB375_R9 u v := by
  set S0 : ℝ := (u * v) ^ (1 / 8 : ℝ) * Real.sqrt (u + v) with hS0def
  have hS0 : 0 < S0 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))
  have hE : psiB375_R9 (2 * u) v ≤ (1 / S0) *
      ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
        (200 * (141 * u + 100 * v) * (2 * u + v))) * psiBr375_R9 (2 * u) v) := by
    rw [psiB375_R9_eq (by positivity) hv]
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
      (sqrt_ratio_amgm100_r9 (a := u + v) (b := 2 * u + v) (T := 141 * u + 100 * v)
        (by positivity) (by positivity) (by positivity)).trans_eq (by ring)
    have hm := mul_le_mul rpow_two_neg_eighth_le_r9 hsq (Real.sqrt_nonneg _) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr375_R9_nonneg (by positivity) hv)) (by positivity)
  have hO_fac : (u / (2 * u + v)) ^ (1 / 8 : ℝ) ≤
      (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
        24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
        (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v)) :=
    (rpow_one_eighth_amgm_UV_r9 (a := u) (b := 2 * u + v) (T := 141 * u + 25 * v) (U := 23 * u + 19 * v) (V := 25 * (u + v))
      hu (by positivity) (by positivity) (by positivity) (by positivity)).trans_eq (by field_simp; ring)
  have hO0 : psiB375_R9 (2 * u + v) v ≤ (1 / S0) *
      ((70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375_R9 (2 * u + v) v) := by
    rw [psiB375_R9_eq (by positivity) hv]
    have hrat : 1 / (((2 * u + v) * v) ^ (1 / 8 : ℝ) * Real.sqrt (2 * u + v + v)) =
        (1 / S0) * ((1 / Real.sqrt 2) * (u / (2 * u + v)) ^ (1 / 8 : ℝ)) := by
      rw [hS0def, show 2 * u + v + v = 2 * (u + v) by ring, Real.sqrt_mul (by norm_num),
          Real.mul_rpow (by positivity) hv.le, Real.mul_rpow hu.le hv.le, Real.div_rpow hu.le (by positivity)]
      have := Real.rpow_pos_of_pos hu (1 / 8 : ℝ); have := Real.rpow_pos_of_pos hv (1 / 8 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * u + v by positivity) (1 / 8 : ℝ)
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
      field_simp
    have hm := mul_le_mul rpow_two_neg_half_le_r9 hO_fac (by positivity) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr375_R9_nonneg (by positivity) hv)) (by positivity)
  have hO1 : psiB375_R9 v (2 * u + v) ≤ (1 / S0) *
      ((70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375_R9 v (2 * u + v)) := by
    rw [psiB375_R9_eq hv (by positivity)]
    have hrat : 1 / ((v * (2 * u + v)) ^ (1 / 8 : ℝ) * Real.sqrt (v + (2 * u + v))) =
        (1 / S0) * ((1 / Real.sqrt 2) * (u / (2 * u + v)) ^ (1 / 8 : ℝ)) := by
      rw [hS0def, show v + (2 * u + v) = 2 * (u + v) by ring, Real.sqrt_mul (by norm_num),
          Real.mul_rpow hv.le (by positivity), Real.mul_rpow hu.le hv.le, Real.div_rpow hu.le (by positivity)]
      have := Real.rpow_pos_of_pos hu (1 / 8 : ℝ); have := Real.rpow_pos_of_pos hv (1 / 8 : ℝ)
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * u + v by positivity) (1 / 8 : ℝ)
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < u + v by positivity)
      field_simp
    have hm := mul_le_mul rpow_two_neg_half_le_r9 hO_fac (by positivity) (by norm_num)
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (psiBr375_R9_nonneg hv (by positivity))) (by positivity)
  have hrat_con :
      (91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
        (200 * (141 * u + 100 * v) * (2 * u + v))) * psiBr375_R9 (2 * u) v +
      (70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375_R9 (2 * u + v) v +
      (70711 / 100000 : ℝ) *
        ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 +
          24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
          (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * psiBr375_R9 v (2 * u + v) ≤
      rhoB375_R9 * psiBr375_R9 u v := by
    have h := HPoly.le_of_piecesF HPoly.cB375R9A HPoly.cB375R9B 146 3520 HPoly.bpR9 1 HPoly.cB375R9_cert (by decide) u v hu hv
    have h2 : 0 ≤ HPoly.fEvR HPoly.cB375R9A u v - HPoly.fEvR HPoly.cB375R9B u v := by linarith
    rw [HPoly.cB375R9_ident] at h2
    unfold psiBr375_R9 rhoB375_R9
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
    suffices hsub : 0 ≤ M * ((45975 / 100000 : ℝ) * (P_B375_R9 u v / (10000000 * u * v * (u + v) ^ 2 * d0 * q0)) -
        ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
          (200 * (141 * u + 100 * v) * (2 * u + v))) * (P_B375_R9 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) ^ 2 * dE * qe)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375_R9 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) ^ 2 * dO0 * qo0)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375_R9 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) ^ 2 * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((45975 / 100000 : ℝ) * (P_B375_R9 u v / (10000000 * u * v * (u + v) ^ 2 * d0 * q0)) -
        ((91701 / 100000 : ℝ) * (((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) /
          (200 * (141 * u + 100 * v) * (2 * u + v))) * (P_B375_R9 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) ^ 2 * dE * qe)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375_R9 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) ^ 2 * dO0 * qo0)) +
         (70711 / 100000 : ℝ) *
          ((15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) /
           (800 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 3 * (u + v))) * (P_B375_R9 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) ^ 2 * dO1 * qo1)))) =
        (147120000 : ℝ) * P_B375_R9 u v * (u + v) * (2 * u + v) ^ 3 * (141 * u + 100 * v) * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
          dE * dO0 * dO1 * qe * qo0 * qo1
        - (733608 * P_B375_R9 (2 * u) v * ((141 * u + 100 * v) ^ 2 + 10000 * (u + v) * (2 * u + v)) *
            (u + v) ^ 3 * (141 * u + 25 * v) * (23 * u + 19 * v) ^ 3 *
            d0 * dO0 * dO1 * q0 * qo0 * qo1
          + 70711 * P_B375_R9 (2 * u + v) v *
            (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
            u * (2 * u + v) * (141 * u + 100 * v) *
            d0 * dE * dO1 * q0 * qe * qo1
          + 70711 * P_B375_R9 v (2 * u + v) *
            (15625 * ((141 * u + 25 * v) ^ 2 + 10000 * u * (2 * u + v)) * (u + v) ^ 4 + 24 * (141 * u + 25 * v) * (2 * u + v) * (23 * u + 19 * v) ^ 4) *
            u * (2 * u + v) * (141 * u + 100 * v) *
            d0 * dE * dO0 * q0 * qe * qo0) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [psiB375_R9_eq hu hv]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / S0)
  linarith

private theorem amgm_17_8_a1_R9b {z : ℝ} (hz : 0 < z) :
    (17277 / 10000 : ℝ) * z ^ (17 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow_r9 (X := z) (Y := 1) (p := 1 / 14) (q := 13 / 14) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (1 / 14 : ℝ) = 17 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (13 / 14 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (17277 / 10000 : ℝ) ≤ ((1 / 14 : ℝ) ^ (1 / 14 : ℝ) * (13 / 14 : ℝ) ^ (13 / 14 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le_r9 (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((1 / 14 : ℝ) ^ (1 / 14 : ℝ) * (13 / 14 : ℝ) ^ (13 / 14 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_a2_R9b {z : ℝ} (hz : 0 < z) :
    (17277 / 10000 : ℝ) * z ^ (221 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow_r9 (X := z) (Y := 1) (p := 13 / 14) (q := 1 / 14) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (13 / 14 : ℝ) = 221 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (1 / 14 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (17277 / 10000 : ℝ) ≤ ((13 / 14 : ℝ) ^ (13 / 14 : ℝ) * (1 / 14 : ℝ) ^ (1 / 14 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le_r9 (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((13 / 14 : ℝ) ^ (13 / 14 : ℝ) * (1 / 14 : ℝ) ^ (1 / 14 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_b1_R9b {z : ℝ} (hz : 0 < z) :
    (43293 / 10000 : ℝ) * z ^ (129 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow_r9 (X := z) (Y := 1) (p := 129 / 238) (q := 109 / 238) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (129 / 238 : ℝ) = 129 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (109 / 238 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (43293 / 10000 : ℝ) ≤ ((129 / 238 : ℝ) ^ (129 / 238 : ℝ) * (109 / 238 : ℝ) ^ (109 / 238 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le_r9 (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((129 / 238 : ℝ) ^ (129 / 238 : ℝ) * (109 / 238 : ℝ) ^ (109 / 238 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem amgm_17_8_b2_R9b {z : ℝ} (hz : 0 < z) :
    (43293 / 10000 : ℝ) * z ^ (109 / 112 : ℝ) ≤ (z + 1) ^ (17 / 8 : ℝ) := by
  have h := weighted_amgm_rpow_r9 (X := z) (Y := 1) (p := 109 / 238) (q := 129 / 238) (r := 17 / 8)
    hz (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (17 / 8 : ℝ) * (109 / 238 : ℝ) = 109 / 112 := by norm_num
  have h2 : (1 : ℝ) ^ ((17 / 8 : ℝ) * (129 / 238 : ℝ)) = 1 := Real.one_rpow _
  rw [h1, h2, mul_one] at h
  have hc : (43293 / 10000 : ℝ) ≤ ((109 / 238 : ℝ) ^ (109 / 238 : ℝ) * (129 / 238 : ℝ) ^ (129 / 238 : ℝ)) ^ (-(17 / 8 : ℝ)) := by
    apply le_rpow_of_pow_le_r9 (n := 112) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast (((109 / 238 : ℝ) ^ (109 / 238 : ℝ) * (129 / 238 : ℝ) ^ (129 / 238 : ℝ)) ^ (-(17 / 8 : ℝ))) 112,
        ← Real.rpow_mul (by positivity), show -(17 / 8 : ℝ) * (112 : Nat) = -238 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans h

private theorem rpow_frac_le_lin_r9b {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hx : 0 < x) :
    x ^ p ≤ p * x + q := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le hx.le zero_le_one hpq
  simpa only [Real.one_rpow, mul_one] using h

private theorem sqrt_one_add_le_quad_r9b {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 + t) ≤ 1 + t / 2 - t ^ 2 / 16 := by
  have hpos : 0 ≤ 1 + t / 2 - t ^ 2 / 16 := by nlinarith
  rw [← Real.sqrt_sq hpos]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg t, sq_nonneg (t - 1)]

theorem coupling_lower_2125_375_R9b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (176 / 50000 : ℝ) ≤ phiF2125_R9 C D * ((u * v) * psiB375_R9 u v) ^ (17 / 14 : ℝ) * (C * u + D * v) ^ (17 / 8 : ℝ) := by
  have hf := phiF2125_R9_lowerQ hC hD
  have hb0 : ((986 * u + 822 * v) / 1000) / ((u * v) ^ (1 / 8 : ℝ) * (u + v) ^ 2 * Real.sqrt (u + v)) ≤ (u * v) * psiB375_R9 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB375_R9_lower_lin hu hv) (by positivity : (0 : ℝ) ≤ u * v)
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
    apply le_rpow_of_pow_le_r9 (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((1217 / 1000 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have h330 : (330 / 100 : ℝ) ^ (17 / 14 : ℝ) ≤ 42630 / 10000 := by
    apply le_rpow_of_pow_le_r9 (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((330 / 100 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1015 : (1015 / 1000 : ℝ) ^ (17 / 14 : ℝ) ≤ 10183 / 10000 := by
    apply le_rpow_of_pow_le_r9 (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((1015 / 1000 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have h320 : (320 / 100 : ℝ) ^ (17 / 14 : ℝ) ≤ 41060 / 10000 := by
    apply le_rpow_of_pow_le_r9 (n := 14) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((320 / 100 : ℝ) ^ (17 / 14 : ℝ)) 14, ← Real.rpow_mul (by norm_num)]; norm_num
  have hy_le1 (hy1 : y ≤ 1) : ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
      (12694 / 10000 : ℝ) + (29936 / 10000 : ℝ) * y := by
    have hsq := sqrt_one_add_le_quad_r9b hy.le hy1
    have hfrac : (y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000) ≤ (1 - y) * (1217 / 1000 : ℝ) + y * (330 / 100 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using hsq) (by positivity : (0 : ℝ) ≤ (y + 1) ^ 2)
      have hpoly : (y + 1) ^ 2 * (1 + y / 2 - y ^ 2 / 16) ≤ ((1 - y) * (1217 / 1000 : ℝ) + y * (330 / 100 : ℝ)) * ((986 * y + 822) / 1000) := by
        nlinarith [sq_nonneg y, sq_nonneg (y - 1), mul_nonneg (sq_nonneg y) (show 0 ≤ 1 - y by linarith)]
      exact hm.trans hpoly
    have hcv := rpow_convex_seg_r9 (r := 17 / 14) (a := 1217 / 1000) (b := 330 / 100) (t := y)
      (by norm_num) (by norm_num) (by norm_num) hy.le hy1
    exact (Real.rpow_le_rpow (by positivity) hfrac (by norm_num : (0 : ℝ) ≤ 17 / 14)).trans (by nlinarith)
  have hy_ge1 (hy1 : 1 ≤ y) : ((y + 1) ^ 2 * Real.sqrt (y + 1) / ((986 * y + 822) / 1000)) ^ (17 / 14 : ℝ) ≤
      (10183 / 10000 : ℝ) * y ^ (51 / 28 : ℝ) + (30877 / 10000 : ℝ) * y ^ (23 / 28 : ℝ) := by
    set t : ℝ := 1 / y
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one hy]; exact hy1
    have hsq := sqrt_one_add_le_quad_r9b ht0 ht1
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
    have hcv := rpow_convex_seg_r9 (r := 17 / 14) (a := 1015 / 1000) (b := 320 / 100) (t := t)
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
    have h := rpow_frac_le_lin_r9b (p := 1 / 8) (q := 7 / 8) (x := x + 1) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    linarith
  have hx_ge1 (hx1 : 1 ≤ x) : (x + 1) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) + (1 / 8 : ℝ) * x ^ (-(7 / 8 : ℝ)) := by
    have h1 : (x + 1) ^ (1 / 8 : ℝ) = x ^ (1 / 8 : ℝ) * (1 + 1 / x) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow hx.le (by positivity)]; congr 1; field_simp
    have hlin : (1 + 1 / x) ^ (1 / 8 : ℝ) ≤ 1 + (1 / 8 : ℝ) * (1 / x) := by
      have h := rpow_frac_le_lin_r9b (p := 1 / 8) (q := 7 / 8) (x := 1 + 1 / x) (by norm_num) (by norm_num) (by norm_num) (by positivity)
      linarith
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ x ^ (1 / 8 : ℝ))
    refine h2.trans_eq ?_
    rw [mul_add, mul_one, mul_left_comm (x ^ (1 / 8 : ℝ)) (1 / 8 : ℝ),
        show x ^ (1 / 8 : ℝ) * (1 / x) = x ^ (-(7 / 8 : ℝ)) by
          rw [show (1 / x : ℝ) = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div], ← Real.rpow_add hx]; norm_num]
  have ha1 := amgm_17_8_a1_R9b hxy
  have ha2 := amgm_17_8_a2_R9b hxy
  have hb1 := amgm_17_8_b1_R9b hxy
  have hb2 := amgm_17_8_b2_R9b hxy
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
      rpow_frac_le_lin_r9b (p := 95 / 112) (q := 17 / 112) (by norm_num) (by norm_num) (by norm_num) hx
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
      apply le_rpow_of_pow_le_r9 (n := 56) (by decide) (by positivity) (by norm_num)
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
      have h2 := rpow_frac_le_lin_r9b (p := 3 / 112) (q := 109 / 112) (x := 1024 * x) (by norm_num) (by norm_num) (by norm_num) (by positivity)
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


private theorem inv_pow98_le_telescope_r9 (k : Nat) (hk : 2 ≤ k) :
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

private theorem sum_inv_pow98_Icc_r9 (A B : Nat) (hA : 1 ≤ A) :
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
        have ht := inv_pow98_le_telescope_r9 (A + r' + 1) (by omega)
        have hsub : (A + r' + 1 - 1 : Nat) = A + r' := by omega
        have hadd : A + (r' + 1) = A + r' + 1 := by omega
        rw [hsub] at ht; rw [hadd]; linarith
    have h := hstrong (B - A)
    rwa [show A + (B - A) = B by omega] at h
  · rw [Nat.max_eq_left (by omega)]
    have hemp : Finset.Icc (A + 1) B = ∅ := by ext x; simp; omega
    rw [hemp]; simp


private theorem inv_pow218_le_telescope_r9 (s : Nat) (hs : 2 ≤ s) :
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

private theorem sum_inv_pow218_le_r9 (X M : Nat) (hX : 2 ≤ X) :
    (∑ s ∈ Finset.Icc X M, (1 : ℝ) / ((s : ℝ) ^ (21 / 8 : ℝ))) ≤
      (8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ)) := by
  by_cases hXM : X ≤ M
  · have hstrong : ∀ r, (∑ s ∈ Finset.Icc X (X + r), (1 : ℝ) / ((s : ℝ) ^ (21 / 8 : ℝ))) ≤
        (8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ)) - (8 / 13 : ℝ) / (((X + r : Nat) : ℝ) ^ (13 / 8 : ℝ)) := by
      intro r
      induction r with
      | zero =>
        simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
        exact inv_pow218_le_telescope_r9 X hX
      | succ r' ihr =>
        have hins : Finset.Icc X (X + (r' + 1)) = insert (X + r' + 1) (Finset.Icc X (X + r')) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp)]
        have ht := inv_pow218_le_telescope_r9 (X + r' + 1) (by omega)
        have hsub : (X + r' + 1 - 1 : Nat) = X + r' := by omega
        have hadd : X + (r' + 1) = X + r' + 1 := by omega
        rw [hsub] at ht; rw [hadd]; linarith
    have h := hstrong (M - X)
    rw [show X + (M - X) = M by omega] at h
    have hnn : 0 ≤ (8 / 13 : ℝ) / ((M : ℝ) ^ (13 / 8 : ℝ)) := by positivity
    linarith
  · have hemp : Finset.Icc X M = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity



private theorem inv_pow18_le_telescope_r9 (u : Nat) (hu : 1 ≤ u) :
    (1 : ℝ) / ((u : ℝ) ^ (1 / 8 : ℝ)) ≤ (8 / 7 : ℝ) * ((u : ℝ) ^ (7 / 8 : ℝ) - ((u - 1 : Nat) : ℝ) ^ (7 / 8 : ℝ)) := by
  have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hu7 : 0 < (u : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hsub : ((u - 1 : Nat) : ℝ) = (u : ℝ) * (1 - 1 / (u : ℝ)) := by
    have : ((u - 1 : Nat) : ℝ) = (u : ℝ) - 1 := by
      have : (u - 1 : Nat) + 1 = u := by omega
      have hR : (((u - 1 : Nat) : ℝ) + 1) = (u : ℝ) := by exact_mod_cast this
      linarith
    rw [this]; field_simp
  have h1u : 0 ≤ 1 - 1 / (u : ℝ) := by
    have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have : 1 / (u : ℝ) ≤ 1 := (div_le_one hu0).mpr this
    linarith
  have hlin : (1 - 1 / (u : ℝ)) ^ (7 / 8 : ℝ) ≤ 1 - (7 / 8 : ℝ) * (1 / (u : ℝ)) := by
    have h := rpow_frac_le_lin_r9 (p := 7 / 8) (q := 1 / 8) (x := 1 - 1 / (u : ℝ)) (by norm_num) (by norm_num) (by norm_num) h1u
    linarith
  have hmul : ((u - 1 : Nat) : ℝ) ^ (7 / 8 : ℝ) ≤ (u : ℝ) ^ (7 / 8 : ℝ) * (1 - (7 / 8 : ℝ) * (1 / (u : ℝ))) := by
    rw [hsub, Real.mul_rpow hu0.le h1u]
    exact mul_le_mul_of_nonneg_left hlin hu7.le
  have hstep : (1 : ℝ) / ((u : ℝ) ^ (1 / 8 : ℝ)) = (u : ℝ) ^ (7 / 8 : ℝ) * (1 / (u : ℝ)) := by
    have h : (u : ℝ) ^ (-(1 / 8 : ℝ)) = (u : ℝ) ^ (7 / 8 : ℝ) * (u : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu0]; norm_num
    rw [Real.rpow_neg hu0.le, Real.rpow_neg_one, ← one_div, ← one_div] at h
    exact h
  rw [hstep]; linarith

private theorem sum_inv_pow18_le_r9 (M : Nat) :
    (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / ((u : ℝ) ^ (1 / 8 : ℝ))) ≤ (8 / 7 : ℝ) * ((M : ℝ) ^ (7 / 8 : ℝ)) := by
  induction M with
  | zero => simp
  | succ m ihm =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    have ht := inv_pow18_le_telescope_r9 (m + 1) (by omega)
    have hsub : (m + 1 - 1 : Nat) = m := by omega
    rw [hsub] at ht; linarith

private theorem rpow_neg98_secant_r9 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 : ℝ) / ((1 - t) ^ (9 / 8 : ℝ)) ≤ 1 + (23621 / 10000 : ℝ) * t := by
  have h1t : 0 < 1 - t := by linarith
  have hinv : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ h1t]; nlinarith [mul_nonneg ht0 (show 0 ≤ 1 - 2 * t by linarith)]
  have h98 : (1 : ℝ) / ((1 - t) ^ (9 / 8 : ℝ)) ≤ (1 + 2 * t) ^ (9 / 8 : ℝ) := by
    rw [show (1 : ℝ) / ((1 - t) ^ (9 / 8 : ℝ)) = (1 / (1 - t)) ^ (9 / 8 : ℝ) by
      rw [Real.div_rpow (by norm_num) h1t.le, Real.one_rpow]]
    exact Real.rpow_le_rpow (by positivity) hinv (by norm_num)
  have hcv := rpow_convex_seg_r9 (r := 9 / 8) (a := 1) (b := 2) (t := 2 * t)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have heq : (1 - 2 * t) * (1 : ℝ) + 2 * t * 2 = 1 + 2 * t := by ring
  rw [heq, Real.one_rpow, mul_one] at hcv
  have h2_98 : (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 218105 / 100000 := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have hfin : (1 - 2 * t) + 2 * t * (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 1 + (23621 / 10000 : ℝ) * t := by nlinarith
  exact h98.trans (hcv.trans hfin)

private theorem inner_uv_sum_le_375_R9 (s : Nat) (hs : 2 ^ 20 ≤ s) :
    (∑ u ∈ Finset.Icc 1 (s - 1), (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ))) ≤
      (17217 / 1000 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  let f : Nat → ℝ := fun u => (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ))
  have hf_nn : ∀ u, 0 ≤ f u := fun u => by dsimp only [f]; positivity
  have hpart : (∑ u ∈ Finset.Icc 1 (s - 1), f u) ≤ 2 * (∑ u ∈ Finset.Icc 1 (s / 2), f u) := by
    have hsub : Finset.Icc 1 (s - 1) ⊆ Finset.Icc 1 (s / 2) ∪ (Finset.Icc 1 (s / 2)).image (fun u => s - u) := by
      intro x hx; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image] at hx ⊢
      by_cases hle : x ≤ s / 2
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨s - x, ⟨by omega, by omega⟩, by omega⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans (finset_sum_union_le_r9 _ _ f hf_nn)
    have h2 : (∑ x ∈ (Finset.Icc 1 (s / 2)).image (fun u => s - u), f x) ≤ ∑ u ∈ Finset.Icc 1 (s / 2), f u := by
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => hf_nn _)).trans (le_of_eq (Finset.sum_congr rfl fun u hu => ?_))
      have hu' := Finset.mem_Icc.mp hu; have hssu : s - (s - u) = u := by omega
      dsimp only [f]; rw [hssu, mul_comm ((s - u : Nat) : ℝ) (u : ℝ)]
    linarith
  have hsec : (∑ u ∈ Finset.Icc 1 (s / 2), f u) ≤
      ((1 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ))) *
        ((∑ u ∈ Finset.Icc 1 (s / 2), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) +
         ((23621 / 10000 : ℝ) / (s : ℝ)) * (∑ u ∈ Finset.Icc 1 (s / 2), (1 : ℝ) / ((u : ℝ) ^ (1 / 8 : ℝ)))) := by
    rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu' := Finset.mem_Icc.mp hu
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
    have h2u : 2 * u ≤ s := by omega
    have ht1 : (u : ℝ) / (s : ℝ) ≤ 1 / 2 := by
      have h2uR : 2 * (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2u
      rw [div_le_iff₀ hs0]; linarith
    have hsub_eq : ((s - u : Nat) : ℝ) = (s : ℝ) * (1 - (u : ℝ) / (s : ℝ)) := by
      have h1 : ((s - u : Nat) : ℝ) = (s : ℝ) - (u : ℝ) := by
        have : (s - u : Nat) + u = s := by omega
        have hR : (((s - u : Nat) : ℝ) + (u : ℝ)) = (s : ℝ) := by exact_mod_cast this
        linarith
      rw [h1]; field_simp
    have h1t : 0 < 1 - (u : ℝ) / (s : ℝ) := by linarith
    have hse := rpow_neg98_secant_r9 (t := (u : ℝ) / (s : ℝ)) (by positivity) ht1
    dsimp only [f]
    rw [Real.mul_rpow huR.le hvR.le, hsub_eq, Real.mul_rpow hs0.le h1t.le]
    have hsplit_f : (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ) * ((s : ℝ) ^ (9 / 8 : ℝ) * (1 - (u : ℝ) / (s : ℝ)) ^ (9 / 8 : ℝ))) =
        ((1 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)) * ((1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ)))) *
          ((1 : ℝ) / ((1 - (u : ℝ) / (s : ℝ)) ^ (9 / 8 : ℝ))) := by field_simp
    rw [hsplit_f]
    have hle := mul_le_mul_of_nonneg_left hse (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((s : ℝ) ^ (9 / 8 : ℝ)) * ((1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))))
    refine hle.trans_eq ?_
    have hu_rew : (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ)) * (u : ℝ) = (1 : ℝ) / ((u : ℝ) ^ (1 / 8 : ℝ)) := by
      have hu9 : (u : ℝ) ^ (9 / 8 : ℝ) = (u : ℝ) * (u : ℝ) ^ (1 / 8 : ℝ) := by
        have h : (u : ℝ) ^ (9 / 8 : ℝ) = (u : ℝ) ^ (1 : ℝ) * (u : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_add huR]; norm_num
        simpa only [Real.rpow_one] using h
      rw [hu9]; field_simp
    calc (1 : ℝ) / (s : ℝ) ^ (9 / 8 : ℝ) * (1 / (u : ℝ) ^ (9 / 8 : ℝ)) * (1 + 23621 / 10000 * ((u : ℝ) / (s : ℝ)))
        = (1 : ℝ) / (s : ℝ) ^ (9 / 8 : ℝ) * (1 / (u : ℝ) ^ (9 / 8 : ℝ)) +
          (1 : ℝ) / (s : ℝ) ^ (9 / 8 : ℝ) * (23621 / 10000 / (s : ℝ)) * (1 / (u : ℝ) ^ (9 / 8 : ℝ) * (u : ℝ)) := by ring
      _ = _ := by rw [hu_rew]
  -- Bound the first sum via K = 16 explicit + telescoping:
  have h16_split : (∑ u ∈ Finset.Icc 1 (s / 2), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤
      (∑ u ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Finset Nat), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) +
      (∑ u ∈ Finset.Icc 17 (s / 2), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) := by
    have hsub : Finset.Icc 1 (s / 2) ⊆ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Finset Nat) ∪ Finset.Icc 17 (s / 2) := by
      intro x hx; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (finset_sum_union_le_r9 _ _ _ (fun _ => by positivity))
  have h_u2 : (21810 / 10000 : ℝ) ≤ (2 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u3 : (34416 / 10000 : ℝ) ≤ (3 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u4 : (47568 / 10000 : ℝ) ≤ (4 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((4 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u5 : (61142 / 10000 : ℝ) ≤ (5 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((5 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u6 : (75062 / 10000 : ℝ) ≤ (6 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((6 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u7 : (89276 / 10000 : ℝ) ≤ (7 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((7 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u8 : (103747 / 10000 : ℝ) ≤ (8 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((8 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u9 : (118446 / 10000 : ℝ) ≤ (9 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((9 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u10 : (133352 / 10000 : ℝ) ≤ (10 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((10 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u11 : (148445 / 10000 : ℝ) ≤ (11 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((11 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u12 : (163711 / 10000 : ℝ) ≤ (12 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((12 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u13 : (179137 / 10000 : ℝ) ≤ (13 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((13 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u14 : (194712 / 10000 : ℝ) ≤ (14 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((14 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u15 : (210427 / 10000 : ℝ) ≤ (15 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((15 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have h_u16 : (226274 / 10000 : ℝ) ≤ (16 : ℝ) ^ (9 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((16 : ℝ) ^ (9 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have d_u2 : (1 : ℝ) / (2 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 21810 := by
    rw [show (10000 / 21810 : ℝ) = 1 / (21810 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u2
  have d_u3 : (1 : ℝ) / (3 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 34416 := by
    rw [show (10000 / 34416 : ℝ) = 1 / (34416 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u3
  have d_u4 : (1 : ℝ) / (4 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 47568 := by
    rw [show (10000 / 47568 : ℝ) = 1 / (47568 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u4
  have d_u5 : (1 : ℝ) / (5 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 61142 := by
    rw [show (10000 / 61142 : ℝ) = 1 / (61142 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u5
  have d_u6 : (1 : ℝ) / (6 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 75062 := by
    rw [show (10000 / 75062 : ℝ) = 1 / (75062 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u6
  have d_u7 : (1 : ℝ) / (7 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 89276 := by
    rw [show (10000 / 89276 : ℝ) = 1 / (89276 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u7
  have d_u8 : (1 : ℝ) / (8 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 103747 := by
    rw [show (10000 / 103747 : ℝ) = 1 / (103747 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u8
  have d_u9 : (1 : ℝ) / (9 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 118446 := by
    rw [show (10000 / 118446 : ℝ) = 1 / (118446 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u9
  have d_u10 : (1 : ℝ) / (10 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 133352 := by
    rw [show (10000 / 133352 : ℝ) = 1 / (133352 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u10
  have d_u11 : (1 : ℝ) / (11 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 148445 := by
    rw [show (10000 / 148445 : ℝ) = 1 / (148445 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u11
  have d_u12 : (1 : ℝ) / (12 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 163711 := by
    rw [show (10000 / 163711 : ℝ) = 1 / (163711 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u12
  have d_u13 : (1 : ℝ) / (13 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 179137 := by
    rw [show (10000 / 179137 : ℝ) = 1 / (179137 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u13
  have d_u14 : (1 : ℝ) / (14 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 194712 := by
    rw [show (10000 / 194712 : ℝ) = 1 / (194712 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u14
  have d_u15 : (1 : ℝ) / (15 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 210427 := by
    rw [show (10000 / 210427 : ℝ) = 1 / (210427 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u15
  have d_u16 : (1 : ℝ) / (16 : ℝ) ^ (9 / 8 : ℝ) ≤ 10000 / 226274 := by
    rw [show (10000 / 226274 : ℝ) = 1 / (226274 / 10000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_u16
  have h_16_18 : (1414213 / 1000000 : ℝ) ≤ (16 : ℝ) ^ (1 / 8 : ℝ) := by
    apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
    rw [← Real.rpow_natCast ((16 : ℝ) ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
  have hsum16 : (∑ u ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Finset Nat), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) ≤ 1 + (10000 / 21810 : ℝ) + (10000 / 34416 : ℝ) + (10000 / 47568 : ℝ) + (10000 / 61142 : ℝ) + (10000 / 75062 : ℝ) + (10000 / 89276 : ℝ) + (10000 / 103747 : ℝ) + (10000 / 118446 : ℝ) + (10000 / 133352 : ℝ) + (10000 / 148445 : ℝ) + (10000 / 163711 : ℝ) + (10000 / 179137 : ℝ) + (10000 / 194712 : ℝ) + (10000 / 210427 : ℝ) + (10000 / 226274 : ℝ) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast; rw [Real.one_rpow]; linarith
  have htail16 := sum_inv_pow98_Icc_r9 16 (s / 2) (by decide)
  rw [Nat.max_eq_right (by omega : 16 ≤ s / 2)] at htail16
  have ht16 : 8 / (16 : ℝ) ^ (1 / 8 : ℝ) ≤ 8000000 / 1414213 := by
    rw [show (8000000 / 1414213 : ℝ) = 8 / (1414213 / 1000000) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_16_18
  have hsum18 := sum_inv_pow18_le_r9 (s / 2)
  -- Show the negative `-8 / (s/2)^(1/8)` CRUSHES the positive `+(23621/10000 / s) * (8/7) * (s/2)^(7/8)`!
  have hs2_pos : (0 : ℝ) < ((s / 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s / 2)
  have hs2_le : ((s / 2 : Nat) : ℝ) ≤ (s : ℝ) / 2 := by
    have : 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
    have hR : (2 : ℝ) * ((s / 2 : Nat) : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
    linarith
  have hcrush : ((23621 / 10000 : ℝ) / (s : ℝ)) * ((8 / 7 : ℝ) * ((s / 2 : Nat) : ℝ) ^ (7 / 8 : ℝ)) ≤
      8 / (((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ)) := by
    have h78 : ((s / 2 : Nat) : ℝ) ^ (7 / 8 : ℝ) * ((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ) = ((s / 2 : Nat) : ℝ) := by
      rw [← Real.rpow_add hs2_pos]; norm_num
    have hs2_18 : 0 < ((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hs2_pos _
    rw [le_div_iff₀ hs2_18]
    calc ((23621 / 10000 : ℝ) / (s : ℝ)) * ((8 / 7 : ℝ) * ((s / 2 : Nat) : ℝ) ^ (7 / 8 : ℝ)) * ((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ)
        = ((23621 / 10000 : ℝ) * (8 / 7)) * ((((s / 2 : Nat) : ℝ) ^ (7 / 8 : ℝ) * ((s / 2 : Nat) : ℝ) ^ (1 / 8 : ℝ)) / (s : ℝ)) := by ring
      _ = ((23621 / 10000 : ℝ) * (8 / 7)) * (((s / 2 : Nat) : ℝ) / (s : ℝ)) := by rw [h78]
      _ ≤ ((23621 / 10000 : ℝ) * (8 / 7)) * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [div_le_iff₀ hs0]; linarith
      _ ≤ 8 := by norm_num
  have hhalf_tot : (∑ u ∈ Finset.Icc 1 (s / 2), (1 : ℝ) / ((u : ℝ) ^ (9 / 8 : ℝ))) +
      ((23621 / 10000 : ℝ) / (s : ℝ)) * (∑ u ∈ Finset.Icc 1 (s / 2), (1 : ℝ) / ((u : ℝ) ^ (1 / 8 : ℝ))) ≤
      (17217 / 2000 : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left hsum18 (by positivity : (0 : ℝ) ≤ (23621 / 10000 : ℝ) / (s : ℝ))
    have hnum : (1 + (10000 / 21810 : ℝ) + (10000 / 34416 : ℝ) + (10000 / 47568 : ℝ) + (10000 / 61142 : ℝ) + (10000 / 75062 : ℝ) + (10000 / 89276 : ℝ) + (10000 / 103747 : ℝ) + (10000 / 118446 : ℝ) + (10000 / 133352 : ℝ) + (10000 / 148445 : ℝ) + (10000 / 163711 : ℝ) + (10000 / 179137 : ℝ) + (10000 / 194712 : ℝ) + (10000 / 210427 : ℝ) + (10000 / 226274 : ℝ)) + (8000000 / 1414213 : ℝ) ≤ (17217 / 2000 : ℝ) := by norm_num
    push_cast at htail16
    linarith
  have hcomb := hpart.trans (mul_le_mul_of_nonneg_left (hsec.trans (mul_le_mul_of_nonneg_left hhalf_tot (by positivity))) (by norm_num))
  refine hcomb.trans_eq ?_; ring

theorem psiB375_R9_tail_sum_le (X N : Nat) (hX : 2 ^ 20 ≤ X) :
    (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => X ≤ p.1 + p.2),
      psiB375_R9 (p.1 : ℝ) (p.2 : ℝ)) ≤ (9949 / 1000 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ)) := by
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => X ≤ p.1 + p.2)
  have hcov : S ⊆ (Finset.Icc X (2 * N)).biUnion (fun s => (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u))) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_Icc.mpr ⟨hp.2, by omega⟩,
      Finset.mem_image.mpr ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1.1.1, by omega⟩, Prod.ext rfl (by omega)⟩⟩
  have h1 : (∑ p ∈ S, psiB375_R9 (p.1 : ℝ) (p.2 : ℝ)) ≤
      ∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375_R9 (p.1 : ℝ) (p.2 : ℝ) := by
    have hnn_p : ∀ p : Nat × Nat, 0 ≤ (if 0 < p.1 ∧ 0 < p.2 then psiB375_R9 (p.1 : ℝ) (p.2 : ℝ) else 0) := fun p => by
      split_ifs with hp
      · exact (psiB375_R9_pos (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)).le
      · exact le_rfl
    have hS_eq : (∑ p ∈ S, psiB375_R9 (p.1 : ℝ) (p.2 : ℝ)) =
        ∑ p ∈ S, (if 0 < p.1 ∧ 0 < p.2 then psiB375_R9 (p.1 : ℝ) (p.2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p hp => by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp; rw [if_pos ⟨by omega, by omega⟩]
    have hR_eq : (∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)),
          (if 0 < p.1 ∧ 0 < p.2 then psiB375_R9 (p.1 : ℝ) (p.2 : ℝ) else 0)) =
        ∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375_R9 (p.1 : ℝ) (p.2 : ℝ) :=
      Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have hs' := Finset.mem_Icc.mp hs; have hu' := Finset.mem_Icc.mp hu; rw [if_pos ⟨by omega, by omega⟩]
    rw [hS_eq, ← hR_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => hnn_p p)).trans (finset_sum_biUnion_le_r9 _ _ _ hnn_p)
  have hper_s : ∀ s ∈ Finset.Icc X (2 * N),
      (∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375_R9 (p.1 : ℝ) (p.2 : ℝ)) ≤
        ((1878 / 2000 : ℝ) * (17217 / 1000)) / ((s : ℝ) ^ (21 / 8 : ℝ)) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hs20 : 2 ^ 20 ≤ s := le_trans hX hs'.1
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hss : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs0
    have himg : (∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB375_R9 (p.1 : ℝ) (p.2 : ℝ)) ≤
        ∑ u ∈ Finset.Icc 1 (s - 1), psiB375_R9 (u : ℝ) ((s - u : Nat) : ℝ) :=
      Finset.sum_image_le_of_nonneg (fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; have hu' := Finset.mem_Icc.mp hu
        exact (psiB375_R9_pos (by exact_mod_cast (by omega : 0 < u)) (by exact_mod_cast (by omega : 0 < s - u))).le)
    -- Average (au375*u + bv375*(s-u)) with its reflection u ↦ s - u!
    have hsum_lin : (∑ u ∈ Finset.Icc 1 (s - 1), psiB375_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
        ∑ u ∈ Finset.Icc 1 (s - 1), ((1011 * (u : ℝ) + 867 * ((s - u : Nat) : ℝ)) / 1000) /
          (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (s : ℝ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' := Finset.mem_Icc.mp hu
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
      have hadd : (u : ℝ) + ((s - u : Nat) : ℝ) = (s : ℝ) := by exact_mod_cast (by omega : u + (s - u) = s)
      have hpu := psiB375_R9_upper_lin huR hvR; rwa [hadd] at hpu
    have hsym : (∑ u ∈ Finset.Icc 1 (s - 1), ((1011 * (u : ℝ) + 867 * ((s - u : Nat) : ℝ)) / 1000) /
          (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (s : ℝ))) =
        ((1878 / 2000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) *
          (∑ u ∈ Finset.Icc 1 (s - 1), (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ))) := by
      set g : Nat → ℝ := fun u => ((1011 * (u : ℝ) + 867 * ((s - u : Nat) : ℝ)) / 1000) /
          (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (s : ℝ))
      have hrev : (∑ u ∈ Finset.Icc 1 (s - 1), g u) = ∑ u ∈ Finset.Icc 1 (s - 1), g (s - u) := by
        refine Finset.sum_bij (fun u _ => s - u) ?_ ?_ ?_ ?_
        · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
        · intro a ha b hb h; dsimp only at h; simp only [Finset.mem_Icc] at ha hb; omega
        · intro b hb; refine ⟨s - b, ?_, by dsimp only; simp only [Finset.mem_Icc] at hb; omega⟩
          simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro u hu; dsimp only; simp only [Finset.mem_Icc] at hu; exact congrArg g (by omega)
      have h2g : 2 * (∑ u ∈ Finset.Icc 1 (s - 1), g u) =
          ∑ u ∈ Finset.Icc 1 (s - 1), (g u + g (s - u)) := by
        rw [two_mul, Finset.sum_add_distrib, ← hrev]
      have hpair : ∀ u ∈ Finset.Icc 1 (s - 1),
          g u + g (s - u) = 2 * (((1878 / 2000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) *
            ((1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) ^ (9 / 8 : ℝ)))) := by
        intro u hu
        have hu' := Finset.mem_Icc.mp hu
        have hssu : s - (s - u) = u := by omega
        have hadd : (u : ℝ) + ((s - u : Nat) : ℝ) = (s : ℝ) := by exact_mod_cast (by omega : u + (s - u) = s)
        have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
        have := Real.rpow_pos_of_pos (mul_pos huR hvR) (9 / 8 : ℝ)
        dsimp only [g]; rw [hssu, mul_comm ((s - u : Nat) : ℝ) (u : ℝ)]
        have hnum : (1011 * (u : ℝ) + 867 * ((s - u : Nat) : ℝ)) + (1011 * ((s - u : Nat) : ℝ) + 867 * (u : ℝ)) =
            1878 * (s : ℝ) := by linarith
        field_simp; linarith
      rw [Finset.mul_sum]
      have := h2g.trans (Finset.sum_congr rfl hpair)
      rw [← Finset.mul_sum] at this; linarith
    have hin := inner_uv_sum_le_375_R9 s hs20
    have h2 := ((himg.trans hsum_lin).trans_eq hsym).trans (mul_le_mul_of_nonneg_left hin (by positivity))
    have h21 : ((s : ℝ) * Real.sqrt (s : ℝ)) * (s : ℝ) ^ (9 / 8 : ℝ) = (s : ℝ) ^ (21 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (s : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
    refine h2.trans_eq ?_; rw [div_mul_div_comm, h21]
  have h2 := h1.trans (Finset.sum_le_sum hper_s)
  have h3 : (∑ s ∈ Finset.Icc X (2 * N), ((1878 / 2000 : ℝ) * (17217 / 1000)) / ((s : ℝ) ^ (21 / 8 : ℝ))) =
      ((1878 / 2000 : ℝ) * (17217 / 1000)) * (∑ s ∈ Finset.Icc X (2 * N), (1 : ℝ) / ((s : ℝ) ^ (21 / 8 : ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [h3] at h2
  have htel := sum_inv_pow218_le_r9 X (2 * N) (by omega)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left htel (by norm_num))
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXm1 : (0 : ℝ) < ((X - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
  have hX1 : (1048575 / 1048576 : ℝ) * (X : ℝ) ≤ ((X - 1 : Nat) : ℝ) := by
    have : 1048575 * X ≤ 1048576 * (X - 1) := by omega
    have hR : (1048575 : ℝ) * (X : ℝ) ≤ 1048576 * ((X - 1 : Nat) : ℝ) := by exact_mod_cast this
    linarith
  have hrat13 : (1 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ)) ≤ (100001 / 100000 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ)) := by
    have hc : (1 : ℝ) ≤ (100001 / 100000 : ℝ) * (1048575 / 1048576 : ℝ) ^ (13 / 8 : ℝ) := by
      apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by norm_num) (by positivity)
      rw [mul_pow, ← Real.rpow_natCast ((1048575 / 1048576 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]; norm_num
    have hp := Real.rpow_le_rpow (by positivity) hX1 (by norm_num : (0 : ℝ) ≤ 13 / 8)
    rw [Real.mul_rpow (by norm_num) hX0.le] at hp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (X : ℝ) ^ (13 / 8 : ℝ))
    nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 100001 / 100000)]
  have hfin : ((1878 / 2000 : ℝ) * (17217 / 1000)) * ((8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ))) ≤
      (9949 / 1000 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ)) := by
    have h5 : ((1878 / 2000 : ℝ) * (17217 / 1000)) * ((8 / 13 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ))) =
        ((1878 / 2000 : ℝ) * (17217 / 1000) * (8 / 13)) * ((1 : ℝ) / (((X - 1 : Nat) : ℝ) ^ (13 / 8 : ℝ))) := by ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left hrat13 (by norm_num : (0 : ℝ) ≤ (1878 / 2000 : ℝ) * (17217 / 1000) * (8 / 13))
    have hnum : (1878 / 2000 : ℝ) * (17217 / 1000) * (8 / 13) * (100001 / 100000) ≤ (9949 / 1000 : ℝ) := by norm_num
    have h7 := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (13 / 8 : ℝ))
    linarith [show ((1878 / 2000 : ℝ) * (17217 / 1000) * (8 / 13)) * ((100001 / 100000 : ℝ) / ((X : ℝ) ^ (13 / 8 : ℝ))) =
        ((1878 / 2000 : ℝ) * (17217 / 1000) * (8 / 13) * (100001 / 100000)) / ((X : ℝ) ^ (13 / 8 : ℝ)) by ring]
  exact h4.trans hfin

theorem badDrop_k0_zero_gtS1_card_R9 (m i d g : Nat) (T0 : ℝ)
    (hm : 1 + m < i) (hd : d ≤ 236) (hT0 : 0 < T0) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (50000 / 176 : ℝ) * (2 : ℝ) ^ 288 * phiF2125_R9 2 1 * rhoF2125_R8 ^ m * T0 ^ (17 / 14 : ℝ) +
      (7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
  set S0 := BadDrop_k0 i d g 0 \ S1_k0_zero m
  set t : Nat := 1 + m
  let c3Pred : Nat → Prop := fun x =>
    T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
         ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
         psiB375_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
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
            psiB375_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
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
        have hcoup := coupling_lower_2125_375_R9b hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1)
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
            psiB375_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                    ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (17 / 14 : ℝ) ≤ T0 ^ (17 / 14 : ℝ) :=
          Real.rpow_le_rpow (by
            have := psiB375_R9_pos (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1); positivity)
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
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - t) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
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
          ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * (rhoB375_R9 ^ Lb * psiB375_R9 (uv.1 : ℝ) (uv.2 : ℝ)) := by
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
            ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB375_R9 ((runBL uv γ).1 : ℝ) ((runBL uv γ).2 : ℝ) := by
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
          have hpsi_gt : T0 < (uv_t.1 : ℝ) * (uv_t.2 : ℝ) * psiB375_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) := by
            have h1 : c3Pred x0 := (Finset.mem_filter.mp hx0S3).2
            dsimp only [c3Pred] at h1; rwa [hstate_all x0 hx0F] at h1
          have h1le : 1 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) ≤ psiB375_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0 := by
            rw [div_le_div_iff₀ (mul_pos huR hvR) hT0]; linarith
          have hfac_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ 256 := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)
          refine hcardF_real.trans ?_
          calc (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))
              = ((3 / 4 : ℝ) * (2 : ℝ) ^ 256) * (1 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) := by ring
            _ ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ 256) * (psiB375_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0) :=
                mul_le_mul_of_nonneg_left h1le hfac_nn
            _ = ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB375_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)) hT0.le) (psiB375_R9_pos huR hvR).le
      have hsum1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
      rw [list_sum_mul_left] at hsum1
      have htree := sum_pathsAll_B psiB375_R9 rhoB375_R9 (by unfold rhoB375_R9; norm_num) (fun _ _ hu hv => psiB375_R9_contract hu hv) Lb uv.1 uv.2 hu1 hv1
      rw [Prod.mk.eta, mul_comm (psiB375_R9 (uv.1 : ℝ) (uv.2 : ℝ))] at htree
      exact hsum1.trans (mul_le_mul_of_nonneg_left htree (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)) hT0.le))
    have hsum_all := hcard_end.trans (Finset.sum_le_sum hper_uv)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    have hpow20 : 2 ^ 20 ≤ 2 ^ (256 - d) := Nat.pow_le_pow_right (by decide) (by omega)
    have htail := psiB375_R9_tail_sum_le (2 ^ (256 - d)) Np hpow20
    have hcomb := hsum_all.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (pow_nonneg (by unfold rhoB375_R9; norm_num : (0 : ℝ) ≤ rhoB375_R9) Lb)) (by positivity))
    refine hcomb.trans ?_
    have hnum : (3 / 4 : ℝ) * (9949 / 1000 : ℝ) ≤ (7462 / 1000 : ℝ) := by norm_num
    have hrew1 : (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0 * (rhoB375_R9 ^ Lb * ((9949 / 1000 : ℝ) / (((2 ^ (256 - d) : Nat) : ℝ) ^ (13 / 8 : ℝ)))) =
        ((3 / 4 : ℝ) * (9949 / 1000 : ℝ)) * ((2 : ℝ) ^ 256 * rhoB375_R9 ^ Lb / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
      push_cast; field_simp
    have hrew2 : (2 : ℝ) ^ 256 * ((7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - t) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) =
        (7462 / 1000 : ℝ) * ((2 : ℝ) ^ 256 * rhoB375_R9 ^ Lb / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0)) := by
      dsimp only [Lb]; ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right hnum (by unfold rhoB375_R9; positivity)
  exact hsplit.trans ((add_le_add hS2 hS3).trans_eq (by rw [mul_add]))

/-! #### Round 7 DyadicHi Evaluator (`evalBadDropTailStepR9` & `evalBadDropRangeK0ZeroR7`) -/

private theorem two_rpow_neg_div8_le_r9 (r : Nat) (hr : r < 8) :
    (2 : ℝ) ^ (-((r : ℝ) / 8)) ≤ (invPow8Num r : ℝ) / 1000000 := by
  have hcheck : ∀ k < 8, (1 : ℝ) ≤ ((invPow8Num k : ℝ) / 1000000) ^ 8 * (2 : ℝ) ^ k := by
    intro k hk; interval_cases k <;> unfold invPow8Num <;> norm_num
  apply le_rpow_of_pow_le_r9 (n := 8) (by decide) (by positivity) (by positivity)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((r : ℝ) / 8))) 8, ← Real.rpow_mul (by norm_num)]
  have heq : (-((r : ℝ) / 8)) * (8 : Nat) = -((r : Nat) : ℝ) := by push_cast; ring
  rw [heq, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact hcheck r hr

private theorem two_rpow_neg_div28_le_r9 (r : Nat) (hr : r < 28) :
    (2 : ℝ) ^ (-((r : ℝ) / 28)) ≤ (invPow28Num r : ℝ) / 1000000 := by
  have hcheck : ∀ k < 28, (1 : ℝ) ≤ ((invPow28Num k : ℝ) / 1000000) ^ 28 * (2 : ℝ) ^ k := by
    intro k hk; interval_cases k <;> unfold invPow28Num <;> norm_num
  apply le_rpow_of_pow_le_r9 (n := 28) (by decide) (by positivity) (by positivity)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((r : ℝ) / 28))) 28, ← Real.rpow_mul (by norm_num)]
  have heq : (-((r : ℝ) / 28)) * (28 : Nat) = -((r : Nat) : ℝ) := by push_cast; ring
  rw [heq, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div, div_le_iff₀ (by positivity)]
  exact hcheck r hr

private theorem two_rpow_half_le_r9 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1414214 / 1000000 := by
  apply le_rpow_of_pow_le_r9 (n := 2) (by decide) (by positivity) (by norm_num)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num

def d_S3facR9 : DyadicHi := DyadicHi.ofRat 7462 1000
def d_rhoB375_R9_R8 : DyadicHi := DyadicHi.ofRat 45975 100000

/-- Evaluate `s2 * 2^(-17*k/28) + s3 * 2^(k/2)` for `T0 = 2^(-k/2)`. -/
def evalTailCandR9 (s2 s3 : DyadicHi) (k : Int) : DyadicHi :=
  let n2 : Int := 17 * k
  let q2 : Int := n2.ediv 28
  let r2 : Nat := (n2.emod 28).toNat
  let t2 := (s2.mul (DyadicHi.ofRat (invPow28Num r2) 1000000)).shift (-q2)
  let q3 : Int := k.ediv 2
  let r3 : Nat := (k.emod 2).toNat
  let f3 := if r3 = 0 then DyadicHi.one else DyadicHi.ofRat 1414214 1000000
  let t3 := (s3.mul f3).shift q3
  t2.add t3

def evalBadDropTailStepR9 (m i d : Nat) : DyadicHi :=
  if 1 + m < i ∧ d ≤ 236 then
    let s2 := if m = 216 then d_s2BaseR8_216 else if m = 217 then d_s2BaseR8_217 else (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow m))).shift 288
    let md : Nat := 13 * (256 - d)
    let qd : Int := (md / 8 : Nat)
    let rd : Nat := md % 8
    let s3 := ((d_S3facR9.mul (d_rhoB375_R9_R8.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num rd) 1000000)).shift (-qd)
    let l2 : Int := (bitLen s2.m : Int) + s2.e
    let l3 : Int := (bitLen s3.m : Int) + s3.e
    let k0 : Int := (28 * (l2 - l3)) / 31
    dyMin (dyMin (evalTailCandR9 s2 s3 (k0 - 1)) (evalTailCandR9 s2 s3 k0))
          (dyMin (evalTailCandR9 s2 s3 (k0 + 1)) (evalTailCandR9 s2 s3 (k0 + 2)))
  else DyadicHi.one

theorem evalTailCandR9_sound (m i d g : Nat) (k : Int)
    (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalTailCandR9
        (if m = 216 then d_s2BaseR8_216 else if m = 217 then d_s2BaseR8_217 else (d_S2facR8.mul (d_phiF2125_R8_21.mul (d_rhoF2125_R8_R8.pow m))).shift 288)
        (((d_S3facR9.mul (d_rhoB375_R9_R8.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num ((13 * (256 - d)) % 8)) 1000000)).shift (-((13 * (256 - d) / 8 : Nat) : Int)))
        k).toReal * (2 : ℝ) ^ 256 := by
  set T0 : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 2)
  have hT0 : 0 < T0 := Real.rpow_pos_of_pos (by norm_num) _
  have hb := badDrop_k0_zero_gtS1_card_R9 m i d g T0 hm hd hT0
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
  set s3 := ((d_S3facR9.mul (d_rhoB375_R9_R8.pow (i - (1 + m)))).mul (DyadicHi.ofRat (invPow8Num rd) 1000000)).shift (-qd)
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
  have hs3_le : (7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) ≤ s3.toReal := by
    have hC : (7462 / 1000 : ℝ) ≤ d_S3facR9.toReal := DyadicHi.ofRat_sound 7462 1000 (by decide)
    have hr : rhoB375_R9 ≤ d_rhoB375_R9_R8.toReal := (le_of_eq (by unfold rhoB375_R9; norm_num)).trans (DyadicHi.ofRat_sound 45975 100000 (by decide))
    have hr_nn : (0 : ℝ) ≤ rhoB375_R9 := by unfold rhoB375_R9; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hr (i - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have h1 := (mul_le_mul hC hp (pow_nonneg hr_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrd_lt : rd < 8 := Nat.mod_lt _ (by decide)
    have hpow8 := (two_rpow_neg_div8_le_r9 rd hrd_lt).trans (DyadicHi.ofRat_sound (invPow8Num rd) 1000000 (by decide))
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
    have hrew : (7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) =
        ((7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) * (2 : ℝ) ^ (-((rd : ℝ) / 8))) * (2 : ℝ) ^ (-qd) := by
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
    have hp28 := (two_rpow_neg_div28_le_r9 r2 hr2_lt).trans (DyadicHi.ofRat_sound (invPow28Num r2) 1000000 (by decide))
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
      exact two_rpow_half_le_r9.trans (DyadicHi.ofRat_sound 1414214 1000000 (by decide))
  have hT3_le : (7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) ≤
      ((s3.mul f3).shift q3).toReal := by
    have hm1 := (mul_le_mul hs3_le hf3_le (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) =
        ((7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ ((r3 : ℝ) / 2)) * (2 : ℝ) ^ q3 := by
      rw [show (7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ) * T0) =
          ((7462 / 1000 : ℝ) * rhoB375_R9 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ (13 / 8 : ℝ)) * (1 / T0) by ring, hT3_eq]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ q3)
  have hsum : _ ≤ (evalTailCandR9 s2 s3 k).toReal := (add_le_add hT2_le hT3_le).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalBadDropTailStepR9_sound (m i d g : Nat) (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (evalBadDropTailStepR9 m i d).toReal * (2 : ℝ) ^ 256 := by
  unfold evalBadDropTailStepR9
  rw [if_pos ⟨hm, hd⟩]
  dsimp only
  have hdiv : ∀ a b : DyadicHi,
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ a.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ b.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (dyMin a b).toReal * (2 : ℝ) ^ 256 := fun a b ha hb => by
    unfold dyMin; split_ifs <;> assumption
  exact hdiv _ _
    (hdiv _ _ (evalTailCandR9_sound m i d g _ hm hi hd) (evalTailCandR9_sound m i d g _ hm hi hd))
    (hdiv _ _ (evalTailCandR9_sound m i d g _ hm hi hd) (evalTailCandR9_sound m i d g _ hm hi hd))






/-! #### Part C: Suffix-Aware `cntMinEg` (`g = 0: 1501/2000`, `g = 1: 901/2000`, `g ≥ 2: 788/2000`) & `evalBadDropRangeK0ZeroR9` -/

noncomputable def cntMinEg (X : ℝ) (g n C D : Nat) : ℝ :=
  ((pathsOf allKinds n).map (fun γ =>
    if eSuf g γ ∧ min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) ≤ X then (1 : ℝ) else 0)).sum

theorem cntMinEg_nonneg (X : ℝ) (g n C D : Nat) : 0 ≤ cntMinEg X g n C D := by
  unfold cntMinEg
  apply List.sum_nonneg
  intro y hy; obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy; split_ifs <;> norm_num

theorem cntMinEg_mono {g1 g2 : Nat} (h : g1 ≤ g2) (X : ℝ) (n C D : Nat) :
    cntMinEg X g2 n C D ≤ cntMinEg X g1 n C D := by
  unfold cntMinEg
  apply list_sum_map_le
  intro γ _
  split_ifs with h2 h1
  · exact le_rfl
  · exfalso; apply h1
    refine ⟨?_, h2.2⟩
    have hrep : γ.drop (γ.length - g2) = List.replicate g2 StepKind.E := h2.1
    by_cases hle : g2 ≤ γ.length
    · have heq : γ.drop (γ.length - g1) = (γ.drop (γ.length - g2)).drop (g2 - g1) := by
        rw [List.drop_drop]; congr 1; omega
      unfold eSuf; rw [heq, hrep, List.drop_replicate]; congr 1; omega
    · have hlen := congrArg List.length hrep
      simp only [List.length_drop, List.length_replicate] at hlen; omega
  · norm_num
  · exact le_rfl

theorem cntMinEg_dead (X : ℝ) (g n C D : Nat) (h : X < (C : ℝ)) (h' : X < (D : ℝ)) :
    cntMinEg X g n C D = 0 := by
  unfold cntMinEg
  apply List.sum_eq_zero
  intro y hy; obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy
  have hm := runF_min_ge γ C D
  have hmR : min (C : ℝ) (D : ℝ) ≤ min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) := by
    have : ((min C D : Nat) : ℝ) ≤ ((min (runF (C, D) γ).1 (runF (C, D) γ).2 : Nat) : ℝ) := by exact_mod_cast hm
    simpa only [Nat.cast_min] using this
  rw [if_neg]; intro hcond; have := lt_min h h'; linarith [hcond.2]

theorem cntMinEg_base_eq (X : ℝ) (g C D : Nat) :
    cntMinEg X g g C D = if min ((2 ^ g * C : Nat) : ℝ) (D : ℝ) ≤ X then 1 else 0 := by
  have hrec : ∀ k C0, ((pathsOf allKinds k).map (fun γ =>
      if γ = List.replicate k StepKind.E ∧ min ((runF (C0, D) γ).1 : ℝ) ((runF (C0, D) γ).2 : ℝ) ≤ X then (1 : ℝ) else 0)).sum =
      if min ((2 ^ k * C0 : Nat) : ℝ) (D : ℝ) ≤ X then 1 else 0 := by
    intro k
    induction k with
    | zero => intro C0; simp [pathsOf, runF]
    | succ k ih =>
      intro C0
      rw [pathsOf_allKinds_succ]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, runF_cons, stepF, List.replicate_succ]
      have h0 : ∀ γ, (StepKind.O0 :: γ = StepKind.E :: List.replicate k StepKind.E) ↔ False := by intro γ; simp
      have h1 : ∀ γ, (StepKind.O1 :: γ = StepKind.E :: List.replicate k StepKind.E) ↔ False := by intro γ; simp
      have hE : ∀ γ, (StepKind.E :: γ = StepKind.E :: List.replicate k StepKind.E) ↔ (γ = List.replicate k StepKind.E) := by intro γ; simp
      simp only [h0, h1, hE, false_and, ↓reduceIte, List.map_const', List.sum_replicate, smul_zero, add_zero]
      rw [ih (2 * C0)]
      have hpow : 2 ^ k * (2 * C0) = 2 ^ (k + 1) * C0 := by ring
      rw [hpow]
  unfold cntMinEg
  have hcongr : ∀ γ ∈ pathsOf allKinds g,
      (if eSuf g γ ∧ min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) ≤ X then (1 : ℝ) else 0) =
      (if γ = List.replicate g StepKind.E ∧ min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) ≤ X then (1 : ℝ) else 0) := by
    intro γ hγ
    have hlen : γ.length = g := (mem_pathsOf.mp hγ).1
    have heq : eSuf g γ ↔ γ = List.replicate g StepKind.E := by unfold eSuf; rw [hlen, Nat.sub_self, List.drop_zero]
    simp only [heq]
  rw [List.map_congr_left hcongr]
  exact hrec g C

theorem cntMinEg_succ (X : ℝ) (g k C D : Nat) :
    cntMinEg X g (k + g + 1) C D =
      cntMinEg X g (k + g) (2 * C) D + cntMinEg X g (k + g) (2 * C) (C + D) + cntMinEg X g (k + g) (2 * D) (C + D) := by
  unfold cntMinEg
  rw [pathsOf_allKinds_succ]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, runF_cons, stepF]
  have hcongr : ∀ (sk : StepKind) (a b : Nat),
      ((pathsOf allKinds (k + g)).map (fun γ =>
        if eSuf g (sk :: γ) ∧ min ((runF (a, b) γ).1 : ℝ) ((runF (a, b) γ).2 : ℝ) ≤ X then (1 : ℝ) else 0)) =
      ((pathsOf allKinds (k + g)).map (fun γ =>
        if eSuf g γ ∧ min ((runF (a, b) γ).1 : ℝ) ((runF (a, b) γ).2 : ℝ) ≤ X then (1 : ℝ) else 0)) := by
    intro sk a b
    apply List.map_congr_left
    intro γ hγ
    have hlen : γ.length = k + g := (mem_pathsOf.mp hγ).1
    rw [eSuf_cons (by omega : g ≤ γ.length)]
  rw [hcongr .E (2 * C) D, hcongr .O0 (2 * C) (C + D), hcongr .O1 (2 * D) (C + D)]; ring

theorem cntMinEg_B (X : ℝ) (g k C D : Nat) (hD : X < (D : ℝ)) :
    cntMinEg X g (k + g) C D ≤ if (2 : ℝ) ^ (k + g) * (C : ℝ) ≤ X then (2 : ℝ) ^ k else 0 := by
  induction k generalizing C D with
  | zero =>
    simp only [zero_add, pow_zero]
    rw [cntMinEg_base_eq]
    by_cases hC : (2 : ℝ) ^ g * (C : ℝ) ≤ X
    · have hC' : ((2 ^ g * C : Nat) : ℝ) ≤ X := by push_cast; exact hC
      rw [if_pos (min_le_of_left_le hC'), if_pos hC]
    · push_neg at hC
      have hC' : X < ((2 ^ g * C : Nat) : ℝ) := by push_cast; exact hC
      rw [if_neg (not_le.mpr (lt_min hC' hD)), if_neg (not_le.mpr hC)]
  | succ k ih =>
    have hrew : k + 1 + g = k + g + 1 := by omega
    rw [hrew, cntMinEg_succ]
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; have : (0 : ℝ) ≤ C := Nat.cast_nonneg _; linarith
    have h1 := ih (2 * C) D hD
    have h2 := ih (2 * C) (C + D) hCD
    have h3 : cntMinEg X g (k + g) (2 * D) (C + D) = 0 := by
      apply cntMinEg_dead X g _ _ _ _ hCD; push_cast; have : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith
    rw [h3, add_zero]
    have he : (2 : ℝ) ^ (k + g) * ((2 * C : Nat) : ℝ) = (2 : ℝ) ^ (k + g + 1) * (C : ℝ) := by push_cast; ring
    rw [he] at h1 h2
    split_ifs at h1 h2 ⊢ with hc
    · have : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by ring
      linarith
    · linarith

theorem cntMinEg_B_val (X : ℝ) (hX : 0 < X) (g k C D : Nat) (hC : 0 < C) (hD : X < (D : ℝ)) :
    cntMinEg X g (k + g) C D ≤ if (2 : ℝ) ^ g * (C : ℝ) ≤ X then X / ((2 : ℝ) ^ g * (C : ℝ)) else 0 := by
  have hB := cntMinEg_B X g k C D hD
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  by_cases h1 : (2 : ℝ) ^ (k + g) * (C : ℝ) ≤ X
  · have h2 : (2 : ℝ) ^ g * (C : ℝ) ≤ X := by
      have hle : (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (k + g) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    rw [if_pos h1] at hB; rw [if_pos h2]
    refine hB.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ k * ((2 : ℝ) ^ g * (C : ℝ)) = ((2 : ℝ) ^ k * (2 : ℝ) ^ g) * (C : ℝ) := by ring
      _ = (2 : ℝ) ^ (k + g) * (C : ℝ) := by rw [← pow_add]
      _ ≤ X := h1
  · rw [if_neg h1] at hB
    split_ifs
    · exact hB.trans (by positivity)
    · exact hB

theorem cntMinEg_A (X : ℝ) (hX : 0 < X) (g k C D : Nat) (hD : 0 < D) (hDX : (D : ℝ) ≤ X) (hC : X < (C : ℝ)) :
    cntMinEg X g (k + g) C D ≤
      min ((2 : ℝ) ^ k) (if (2 : ℝ) ^ (g + 1) * (D : ℝ) ≤ X then X / ((2 : ℝ) ^ g * (D : ℝ)) else 1) := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  induction k generalizing C with
  | zero =>
    simp only [zero_add, pow_zero]
    rw [cntMinEg_base_eq, if_pos (min_le_of_right_le hDX)]
    apply le_min le_rfl
    split_ifs with h
    · rw [le_div_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ^ g * (D : ℝ) ≤ (2 : ℝ) ^ (g + 1) * (D : ℝ) := by
        rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) g]
      linarith
    · exact le_rfl
  | succ k ih =>
    have hrew : k + 1 + g = k + g + 1 := by omega
    rw [hrew, cntMinEg_succ]
    have hC2 : X < ((2 * C : Nat) : ℝ) := by push_cast; linarith
    have h1 := ih (2 * C) hC2
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; linarith
    have h2 : cntMinEg X g (k + g) (2 * C) (C + D) = 0 := cntMinEg_dead X g _ _ _ hC2 hCD
    have h3 := cntMinEg_B X g k (2 * D) (C + D) hCD
    rw [h2, add_zero]
    have he : (2 : ℝ) ^ (k + g) * ((2 * D : Nat) : ℝ) = (2 : ℝ) ^ (k + g + 1) * (D : ℝ) := by push_cast; ring
    rw [he] at h3
    have hm1 : min ((2 : ℝ) ^ k) (if (2 : ℝ) ^ (g + 1) * (D : ℝ) ≤ X then X / ((2 : ℝ) ^ g * (D : ℝ)) else 1) ≤ (2 : ℝ) ^ k := min_le_left _ _
    have hm2 : min ((2 : ℝ) ^ k) (if (2 : ℝ) ^ (g + 1) * (D : ℝ) ≤ X then X / ((2 : ℝ) ^ g * (D : ℝ)) else 1) ≤
        (if (2 : ℝ) ^ (g + 1) * (D : ℝ) ≤ X then X / ((2 : ℝ) ^ g * (D : ℝ)) else 1) := min_le_right _ _
    split_ifs at h3 with hc
    · have h2g1 : (2 : ℝ) ^ (g + 1) * (D : ℝ) ≤ X := by
        have hle : (2 : ℝ) ^ (g + 1) ≤ (2 : ℝ) ^ (k + g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      rw [if_pos h2g1]
      have hle_div : (2 : ℝ) ^ (k + 1) ≤ X / ((2 : ℝ) ^ g * (D : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ g * (D : ℝ)) = ((2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ g) * (D : ℝ) := by ring
          _ = (2 : ℝ) ^ (k + 1 + g) * (D : ℝ) := by rw [← pow_add]
          _ = (2 : ℝ) ^ (k + g + 1) * (D : ℝ) := by rw [show k + 1 + g = k + g + 1 by omega]
          _ ≤ X := hc
      have h2k : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by ring
      exact le_min (by linarith) (by linarith)
    · apply le_min
      · have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · linarith

noncomputable def VcEg (g : Nat) (Qhat : ℝ → ℝ → ℝ) (X a b : ℝ) : ℝ :=
  if a ≤ X then
    (if b ≤ X then X ^ 2 * Qhat (a / X) (b / X) / (a * b)
     else if (2 : ℝ) ^ g * a ≤ X then X / ((2 : ℝ) ^ g * a) else 0)
  else
    (if b ≤ X then (if (2 : ℝ) ^ (g + 1) * b ≤ X then X / ((2 : ℝ) ^ g * b) else 1) else 0)

theorem cntMinEg_le_VcEg (g : Nat) (Qhat : ℝ → ℝ → ℝ)
    (hbase : ∀ c d : ℝ, 0 < c → 0 < d → c ≤ 1 → d ≤ 1 → c * d ≤ Qhat c d)
    (hstep : ∀ X C D : ℝ, 0 < C → 0 < D → C ≤ X → D ≤ X →
      VcEg g Qhat X (2 * C) D + VcEg g Qhat X (2 * C) (C + D) + VcEg g Qhat X (2 * D) (C + D) ≤
        X ^ 2 * Qhat (C / X) (D / X) / (C * D))
    (X : ℝ) (hX : 0 < X) (k C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    cntMinEg X g (k + g) C D ≤ VcEg g Qhat X (C : ℝ) (D : ℝ) := by
  induction k generalizing C D with
  | zero =>
    simp only [zero_add]
    unfold VcEg
    by_cases hCX : (C : ℝ) ≤ X <;> by_cases hDX : (D : ℝ) ≤ X
    · rw [if_pos hCX, if_pos hDX, cntMinEg_base_eq, if_pos (min_le_of_right_le hDX)]
      have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
      have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have hb := hbase ((C : ℝ) / X) ((D : ℝ) / X) (div_pos hCR hX) (div_pos hDR hX)
        ((div_le_one hX).mpr hCX) ((div_le_one hX).mpr hDX)
      rw [le_div_iff₀ (by positivity)]
      have : X ^ 2 * ((C : ℝ) / X * ((D : ℝ) / X)) = (C : ℝ) * (D : ℝ) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg X)]
    · rw [if_pos hCX, if_neg hDX]
      simpa only [zero_add] using cntMinEg_B_val X hX g 0 C D hC (lt_of_not_ge hDX)
    · rw [if_neg hCX, if_pos hDX]
      simpa only [zero_add] using (cntMinEg_A X hX g 0 C D hD hDX (lt_of_not_ge hCX)).trans (min_le_right _ _)
    · rw [if_neg hCX, if_neg hDX]
      rw [cntMinEg_dead X g g C D (lt_of_not_ge hCX) (lt_of_not_ge hDX)]
  | succ k ih =>
    unfold VcEg
    by_cases hCX : (C : ℝ) ≤ X <;> by_cases hDX : (D : ℝ) ≤ X
    · rw [if_pos hCX, if_pos hDX]
      have hrew : k + 1 + g = k + g + 1 := by omega
      rw [hrew, cntMinEg_succ]
      have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
      have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
      have h1 := ih (2 * C) D (by omega) hD
      have h2 := ih (2 * C) (C + D) (by omega) (by omega)
      have h3 := ih (2 * D) (C + D) (by omega) (by omega)
      push_cast at h1 h2 h3
      have hs := hstep X (C : ℝ) (D : ℝ) hCR hDR hCX hDX
      linarith
    · rw [if_pos hCX, if_neg hDX]
      exact cntMinEg_B_val X hX g (k + 1) C D hC (lt_of_not_ge hDX)
    · rw [if_neg hCX, if_pos hDX]
      exact (cntMinEg_A X hX g (k + 1) C D hD hDX (lt_of_not_ge hCX)).trans (min_le_right _ _)
    · rw [if_neg hCX, if_neg hDX]
      rw [cntMinEg_dead X g _ C D (lt_of_not_ge hCX) (lt_of_not_ge hDX)]

def Qhat_Eg0 (c d : ℝ) : ℝ :=
  (15002 - 860 * d + 1364 * d ^ 2 - 5186 * d ^ 3 + 210 * c - 1522 * c * d + 3312 * c * d ^ 2 + 623 * c ^ 2 + 1018 * c ^ 2 * d - 672 * c ^ 3) / 10000

theorem Qhat_Eg0_ge_cd {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (hc1 : c ≤ 1) (hd1 : d ≤ 1) :
    c * d ≤ Qhat_Eg0 c d := by
  suffices h : 0 ≤ Qhat_Eg0 c d - c * d by linarith
  set u : ℝ := c
  set up : ℝ := (1 : ℝ) - c
  set v : ℝ := d
  set vp : ℝ := (1 : ℝ) - d
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp]; linarith
  suffices hpos : 0 ≤ (7501 / 5000 : ℝ) * up ^ 3 * vp ^ 3 +
      (22073 / 5000 : ℝ) * up ^ 3 * v * vp ^ 2 +
      (893 / 200 : ℝ) * up ^ 3 * v ^ 2 * vp +
      (129 / 125 : ℝ) * up ^ 3 * v ^ 3 +
      (2826 / 625 : ℝ) * u * up ^ 2 * vp ^ 3 +
      (60773 / 5000 : ℝ) * u * up ^ 2 * v * vp ^ 2 +
      (7178 / 625 : ℝ) * u * up ^ 2 * v ^ 2 * vp +
      (287 / 125 : ℝ) * u * up ^ 2 * v ^ 3 +
      (46049 / 10000 : ℝ) * u ^ 2 * up * vp ^ 3 +
      (113541 / 10000 : ℝ) * u ^ 2 * up * v * vp ^ 2 +
      (99651 / 10000 : ℝ) * u ^ 2 * up * v ^ 2 * vp +
      (16601 / 10000 : ℝ) * u ^ 2 * up * v ^ 3 +
      (15163 / 10000 : ℝ) * u ^ 3 * vp ^ 3 +
      (273 / 80 : ℝ) * u ^ 3 * v * vp ^ 2 +
      (27437 / 10000 : ℝ) * u ^ 3 * v ^ 2 * vp +
      (3289 / 10000 : ℝ) * u ^ 3 * v ^ 3 by
    exact hpos.trans_eq (by dsimp only [u, up, v, vp]; unfold Qhat_Eg0; ring)
  positivity

theorem Qhat_Eg0_le_K {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    Qhat_Eg0 (2 * t) t ≤ (1501 / 1000 : ℝ) := by
  suffices h : 0 ≤ (1501 / 1000 : ℝ) - Qhat_Eg0 (2 * t) t by linarith
  set u1 : ℝ := 2 * t
  set u2 : ℝ := 1 - 2 * t
  have hu1 : 0 ≤ u1 := by dsimp only [u1]; linarith
  have hu2 : 0 ≤ u2 := by dsimp only [u2]; linarith
  suffices hpos : 0 ≤ (1 / 1250 : ℝ) * u2 ^ 3 + (61 / 2500 : ℝ) * u1 * u2 ^ 2 + (261 / 10000 : ℝ) * u1 ^ 2 * u2 + (33 / 40000 : ℝ) * u1 ^ 3 by
    have hid : (1 / 1250 : ℝ) * u2 ^ 3 + (61 / 2500 : ℝ) * u1 * u2 ^ 2 + (261 / 10000 : ℝ) * u1 ^ 2 * u2 + (33 / 40000 : ℝ) * u1 ^ 3 = (1501 / 1000 : ℝ) - Qhat_Eg0 (2 * t) t := by dsimp only [u1, u2]; unfold Qhat_Eg0; ring
    linarith
  positivity

private theorem Qhat_Eg0_r1 {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (h2c : 2 * c ≤ 1) (h2d : 2 * d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg0 c d - ((c + d) * Qhat_Eg0 (2 * c) d + d * Qhat_Eg0 (2 * c) (c + d) + c * Qhat_Eg0 (2 * d) (c + d)) := by
  by_cases hcd : d ≤ c
  ·
    set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * c
    set t2 : ℝ := (2 : ℝ) * c - (2 : ℝ) * d
    set t3 : ℝ := (2 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (731 / 8000 : ℝ) * t3 ^ 4 +
      (23947 / 80000 : ℝ) * t2 * t3 ^ 3 +
      (3149 / 8000 : ℝ) * t2 ^ 2 * t3 ^ 2 +
      (4643 / 20000 : ℝ) * t2 ^ 3 * t3 +
      (3719 / 80000 : ℝ) * t2 ^ 4 +
      (9 / 20000 : ℝ) * t1 * t3 ^ 3 +
      (17 / 40000 : ℝ) * t1 * t2 * t3 ^ 2 +
      (207 / 20000 : ℝ) * t1 * t2 ^ 2 * t3 +
      (83 / 8000 : ℝ) * t1 * t2 ^ 3 +
      (11 / 500 : ℝ) * t1 ^ 2 * t3 ^ 2 +
      (87 / 2000 : ℝ) * t1 ^ 2 * t2 * t3 +
      (43 / 2000 : ℝ) * t1 ^ 2 * t2 ^ 2 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg0; ring)
    positivity
  · have hdc : c ≤ d := le_of_not_ge hcd
    set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * d
    set t2 : ℝ := -(2 : ℝ) * c + (2 : ℝ) * d
    set t3 : ℝ := (2 : ℝ) * c
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (731 / 8000 : ℝ) * t3 ^ 4 +
      (5329 / 80000 : ℝ) * t2 * t3 ^ 3 +
      (5343 / 80000 : ℝ) * t2 ^ 2 * t3 ^ 2 +
      (543 / 16000 : ℝ) * t2 ^ 3 * t3 +
      (9 / 20000 : ℝ) * t1 * t3 ^ 3 +
      (1797 / 40000 : ℝ) * t1 * t2 * t3 ^ 2 +
      (237 / 20000 : ℝ) * t1 * t2 ^ 2 * t3 +
      (11 / 500 : ℝ) * t1 ^ 2 * t3 ^ 2 +
      (1 / 2000 : ℝ) * t1 ^ 2 * t2 * t3 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg0; ring)
    positivity

private theorem Qhat_Eg0_r2 {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (h2c : 2 * c ≤ 1) (h2d : 1 < 2 * d) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg0 c d - ((c + d) * Qhat_Eg0 (2 * c) d + d * Qhat_Eg0 (2 * c) (c + d) + 2 * c * d * (c + d)) := by
  set t1 : ℝ := (2 : ℝ) - (2 : ℝ) * c - (2 : ℝ) * d
  set t2 : ℝ := -(1 : ℝ) + (2 : ℝ) * d
  set t3 : ℝ := (2 : ℝ) * c
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (10233 / 40000 : ℝ) * t3 ^ 4 +
      (11577 / 40000 : ℝ) * t2 * t3 ^ 3 +
      (1 / 2000 : ℝ) * t2 ^ 2 * t3 ^ 2 +
      (1 / 2000 : ℝ) * t2 ^ 3 * t3 +
      (79937 / 80000 : ℝ) * t1 * t3 ^ 3 +
      (59423 / 40000 : ℝ) * t1 * t2 * t3 ^ 2 +
      (6469 / 10000 : ℝ) * t1 * t2 ^ 2 * t3 +
      (104209 / 80000 : ℝ) * t1 ^ 2 * t3 ^ 2 +
      (24077 / 20000 : ℝ) * t1 ^ 2 * t2 * t3 +
      (21361 / 40000 : ℝ) * t1 ^ 3 * t3 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg0; ring)
  positivity

private theorem Qhat_Eg0_r3 {c d : ℝ} (hc0 : 0 < c) (hd1 : d ≤ 1) (h2c : 2 * c ≤ 1) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg0 c d - ((c + d) * Qhat_Eg0 (2 * c) d + (1 : ℝ) * d * (c + d)) := by
  set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * c
  set t2 : ℝ := (2 : ℝ) - (2 : ℝ) * d
  set t3 : ℝ := -(2 : ℝ) + (2 : ℝ) * c + (2 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (21 / 40000 : ℝ) * t3 ^ 4 +
      (36337 / 20000 : ℝ) * t2 * t3 ^ 3 +
      (86203 / 20000 : ℝ) * t2 ^ 2 * t3 ^ 2 +
      (275721 / 80000 : ℝ) * t2 ^ 3 * t3 +
      (36811 / 40000 : ℝ) * t2 ^ 4 +
      (851 / 40000 : ℝ) * t1 * t3 ^ 3 +
      (48203 / 10000 : ℝ) * t1 * t2 * t3 ^ 2 +
      (150103 / 20000 : ℝ) * t1 * t2 ^ 2 * t3 +
      (23587 / 8000 : ℝ) * t1 * t2 ^ 3 +
      (3159 / 20000 : ℝ) * t1 ^ 2 * t3 ^ 2 +
      (88273 / 20000 : ℝ) * t1 ^ 2 * t2 * t3 +
      (16543 / 5000 : ℝ) * t1 ^ 2 * t2 ^ 2 +
      (18 / 125 : ℝ) * t1 ^ 3 * t3 +
      (21 / 16 : ℝ) * t1 ^ 3 * t2 +
      (4 / 125 : ℝ) * t1 ^ 4 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg0; ring)
  positivity

private theorem Qhat_Eg0_r4 {c d : ℝ} (hd0 : 0 < d) (h2c : 1 < 2 * c) (h2d : 2 * d ≤ 1) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg0 c d - ((2 : ℝ) * c * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg0 (2 * d) (c + d)) := by
  set t1 : ℝ := (2 : ℝ) - (2 : ℝ) * c - (2 : ℝ) * d
  set t2 : ℝ := -(1 : ℝ) + (2 : ℝ) * c
  set t3 : ℝ := (2 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (189 / 250 : ℝ) * t3 ^ 4 +
      (36739 / 20000 : ℝ) * t2 * t3 ^ 3 +
      (5139 / 4000 : ℝ) * t2 ^ 2 * t3 ^ 2 +
      (119 / 500 : ℝ) * t2 ^ 3 * t3 +
      (3 / 5000 : ℝ) * t2 ^ 4 +
      (120457 / 40000 : ℝ) * t1 * t3 ^ 3 +
      (44263 / 8000 : ℝ) * t1 * t2 * t3 ^ 2 +
      (58003 / 20000 : ℝ) * t1 * t2 ^ 2 * t3 +
      (467 / 1250 : ℝ) * t1 * t2 ^ 3 +
      (77497 / 20000 : ℝ) * t1 ^ 2 * t3 ^ 2 +
      (192231 / 40000 : ℝ) * t1 ^ 2 * t2 * t3 +
      (24333 / 20000 : ℝ) * t1 ^ 2 * t2 ^ 2 +
      (159111 / 80000 : ℝ) * t1 ^ 3 * t3 +
      (44971 / 40000 : ℝ) * t1 ^ 3 * t2 +
      (24371 / 80000 : ℝ) * t1 ^ 4 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg0; ring)
  positivity

private theorem Qhat_Eg0_r5 {c d : ℝ} (hc1 : c ≤ 1) (hd0 : 0 < d) (h2c : 1 < 2 * c) (h2d : 2 * d ≤ 1) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg0 c d - ((3 : ℝ) * c * (c + d)) := by
  set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * d
  set t2 : ℝ := (2 : ℝ) - (2 : ℝ) * c
  set t3 : ℝ := -(2 : ℝ) + (2 : ℝ) * c + (2 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (21 / 40000 : ℝ) * t3 ^ 4 +
      (86927 / 40000 : ℝ) * t2 * t3 ^ 3 +
      (229053 / 40000 : ℝ) * t2 ^ 2 * t3 ^ 2 +
      (199301 / 40000 : ℝ) * t2 ^ 3 * t3 +
      (28409 / 20000 : ℝ) * t2 ^ 4 +
      (1771 / 20000 : ℝ) * t1 * t3 ^ 3 +
      (15783 / 2500 : ℝ) * t1 * t2 * t3 ^ 2 +
      (426757 / 40000 : ℝ) * t1 * t2 ^ 2 * t3 +
      (44959 / 10000 : ℝ) * t1 * t2 ^ 3 +
      (9 / 10000 : ℝ) * t1 ^ 2 * t3 ^ 2 +
      (27207 / 5000 : ℝ) * t1 ^ 2 * t2 * t3 +
      (91857 / 20000 : ℝ) * t1 ^ 2 * t2 ^ 2 +
      (103 / 10000 : ℝ) * t1 ^ 3 * t3 +
      (31 / 20 : ℝ) * t1 ^ 3 * t2 +
      (163 / 5000 : ℝ) * t1 ^ 4 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg0; ring)
  positivity

private theorem Qhat_Eg0_r6 {c d : ℝ} (hc1 : c ≤ 1) (hd1 : d ≤ 1) (h2c : 1 < 2 * c) (h2d : 1 < 2 * d) :
    0 ≤ 2 * (c + d) * Qhat_Eg0 c d - (2 * c * d * (c + d)) := by
  set u : ℝ := (2 : ℝ) * c - (1 : ℝ)
  set up : ℝ := (2 : ℝ) - (2 : ℝ) * c
  set v : ℝ := (2 : ℝ) * d - (1 : ℝ)
  set vp : ℝ := (2 : ℝ) - (2 : ℝ) * d
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp]; linarith
  suffices hpos : 0 ≤ (48409 / 20000 : ℝ) * up ^ 4 * vp ^ 4 +
      (406737 / 40000 : ℝ) * up ^ 4 * v * vp ^ 3 +
      (615313 / 40000 : ℝ) * up ^ 4 * v ^ 2 * vp ^ 2 +
      (193871 / 20000 : ℝ) * up ^ 4 * v ^ 3 * vp +
      (15951 / 8000 : ℝ) * up ^ 4 * v ^ 4 +
      (419301 / 40000 : ℝ) * u * up ^ 3 * vp ^ 4 +
      (859009 / 20000 : ℝ) * u * up ^ 3 * v * vp ^ 3 +
      (2533649 / 40000 : ℝ) * u * up ^ 3 * v ^ 2 * vp ^ 2 +
      (1549731 / 40000 : ℝ) * u * up ^ 3 * v ^ 3 * vp +
      (304427 / 40000 : ℝ) * u * up ^ 3 * v ^ 4 +
      (669053 / 40000 : ℝ) * u ^ 2 * up ^ 2 * vp ^ 4 +
      (1337907 / 20000 : ℝ) * u ^ 2 * up ^ 2 * v * vp ^ 3 +
      (480679 / 5000 : ℝ) * u ^ 2 * up ^ 2 * v ^ 2 * vp ^ 2 +
      (2277153 / 40000 : ℝ) * u ^ 2 * up ^ 2 * v ^ 3 * vp +
      (105731 / 10000 : ℝ) * u ^ 2 * up ^ 2 * v ^ 4 +
      (466927 / 40000 : ℝ) * u ^ 3 * up * vp ^ 4 +
      (1822503 / 40000 : ℝ) * u ^ 3 * up * v * vp ^ 3 +
      (6371 / 100 : ℝ) * u ^ 3 * up * v ^ 2 * vp ^ 2 +
      (181801 / 5000 : ℝ) * u ^ 3 * up * v ^ 3 * vp +
      (62803 / 10000 : ℝ) * u ^ 3 * up * v ^ 4 +
      (120021 / 40000 : ℝ) * u ^ 4 * vp ^ 4 +
      (228313 / 20000 : ℝ) * u ^ 4 * v * vp ^ 3 +
      (77411 / 5000 : ℝ) * u ^ 4 * v ^ 2 * vp ^ 2 +
      (3379 / 400 : ℝ) * u ^ 4 * v ^ 3 * vp +
      (3289 / 2500 : ℝ) * u ^ 4 * v ^ 4 by
    exact hpos.trans_eq (by dsimp only [u, up, v, vp]; unfold Qhat_Eg0; ring)
  positivity

theorem VcEg0_step (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    VcEg 0 Qhat_Eg0 X (2 * C) D + VcEg 0 Qhat_Eg0 X (2 * C) (C + D) + VcEg 0 Qhat_Eg0 X (2 * D) (C + D) ≤
      X ^ 2 * Qhat_Eg0 (C / X) (D / X) / (C * D) := by
  have hX : 0 < X := by linarith
  set c : ℝ := C / X
  set d : ℝ := D / X
  have hc0 : 0 < c := div_pos hC hX
  have hd0 : 0 < d := div_pos hD hX
  have hc1 : c ≤ 1 := (div_le_one hX).mpr hCX
  have hd1 : d ≤ 1 := (div_le_one hX).mpr hDX
  have hCeq : C = c * X := by dsimp only [c]; field_simp
  have hDeq : D = d * X := by dsimp only [d]; field_simp
  have h2C : (2 * C) / X = 2 * c := by dsimp only [c]; ring
  have h2D : (2 * D) / X = 2 * d := by dsimp only [d]; ring
  have hCD : (C + D) / X = c + d := by dsimp only [c, d]; ring
  have hDdiv : D / X = d := rfl
  have hden : 0 < 2 * c * d * (c + d) := by positivity
  unfold VcEg
  rw [h2C, h2D, hCD, hDdiv]
  have hle_c2 : (2 * C ≤ X) ↔ (2 * c ≤ 1) := by rw [hCeq]; constructor <;> intro h <;> nlinarith
  have hle_d2 : (2 * D ≤ X) ↔ (2 * d ≤ 1) := by rw [hDeq]; constructor <;> intro h <;> nlinarith
  have hle_cd : (C + D ≤ X) ↔ (c + d ≤ 1) := by rw [hCeq, hDeq]; constructor <;> intro h <;> nlinarith
  have hle_D : D ≤ X := hDX
  simp only [hle_D, if_true, hle_c2, hle_d2, hle_cd]
  by_cases h2c : 2 * c ≤ 1 <;> by_cases h2d : 2 * d ≤ 1
  · have hcd : c + d ≤ 1 := by linarith
    simp only [h2c, h2d, hcd, if_true]
    have hkey := Qhat_Eg0_r1 hc0 hd0 h2c h2d
    rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg0 (2 * c) d / (2 * (c * X) * (d * X)) +
        X ^ 2 * Qhat_Eg0 (2 * c) (c + d) / (2 * (c * X) * (c * X + d * X)) +
        X ^ 2 * Qhat_Eg0 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
        ((c + d) * Qhat_Eg0 (2 * c) d + d * Qhat_Eg0 (2 * c) (c + d) + c * Qhat_Eg0 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
      show X ^ 2 * Qhat_Eg0 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg0 c d) / (2 * c * d * (c + d)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2d' : 1 < 2 * d := lt_of_not_ge h2d
    by_cases hcd : c + d ≤ 1
    · have hnotA : ¬ ((2 : ℝ) ^ (0 + 1) * (C + D) ≤ X) := by rw [hCeq, hDeq]; norm_num at *; nlinarith
      simp only [h2c, h2d, hcd, hnotA, if_true, if_false]
      have hkey := Qhat_Eg0_r2 hc0 hd0 h2c h2d' hcd
      rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg0 (2 * c) d / (2 * (c * X) * (d * X)) +
          X ^ 2 * Qhat_Eg0 (2 * c) (c + d) / (2 * (c * X) * (c * X + d * X)) + 1 =
          ((c + d) * Qhat_Eg0 (2 * c) d + d * Qhat_Eg0 (2 * c) (c + d) + 2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
        show X ^ 2 * Qhat_Eg0 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg0 c d) / (2 * c * d * (c + d)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    · have hcd' : 1 < c + d := lt_of_not_ge hcd
      have hB : (2 : ℝ) ^ 0 * (2 * C) ≤ X := by rw [hCeq]; norm_num; nlinarith
      simp only [h2c, h2d, hcd, hB, if_true, if_false, add_zero]
      have hkey := Qhat_Eg0_r3 hc0 hd1 h2c hcd'
      rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg0 (2 * c) d / (2 * (c * X) * (d * X)) +
          X / ((2 : ℝ) ^ 0 * (2 * (c * X))) =
          ((c + d) * Qhat_Eg0 (2 * c) d + (1 : ℝ) * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
        show X ^ 2 * Qhat_Eg0 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg0 c d) / (2 * c * d * (c + d)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2c' : 1 < 2 * c := lt_of_not_ge h2c
    by_cases hcd : c + d ≤ 1
    · have hnotA2 : ¬ ((2 : ℝ) ^ (0 + 1) * (C + D) ≤ X) := by rw [hCeq, hDeq]; norm_num at *; nlinarith
      have hA1 : (2 : ℝ) ^ (0 + 1) * D ≤ X := by rw [hDeq]; norm_num; nlinarith
      simp only [h2c, h2d, hcd, hA1, hnotA2, if_true, if_false]
      have hkey := Qhat_Eg0_r4 hd0 h2c' h2d hcd
      rw [hCeq, hDeq]; rw [show X / ((2 : ℝ) ^ 0 * (d * X)) + 1 +
          X ^ 2 * Qhat_Eg0 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
          ((2 : ℝ) * c * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg0 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
        show X ^ 2 * Qhat_Eg0 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg0 c d) / (2 * c * d * (c + d)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    · have hcd' : 1 < c + d := lt_of_not_ge hcd
      have hA1 : (2 : ℝ) ^ (0 + 1) * D ≤ X := by rw [hDeq]; norm_num; nlinarith
      have hB1 : (2 : ℝ) ^ 0 * (2 * D) ≤ X := by rw [hDeq]; norm_num; nlinarith
      simp only [h2c, h2d, hcd, hA1, hB1, if_true, if_false, add_zero]
      have hkey := Qhat_Eg0_r5 hc1 hd0 h2c' h2d hcd'
      rw [hCeq, hDeq]; rw [show X / ((2 : ℝ) ^ 0 * (d * X)) + X / ((2 : ℝ) ^ 0 * (2 * (d * X))) =
          ((3 : ℝ) * c * (c + d)) / (2 * c * d * (c + d)) by field_simp; ring,
        show X ^ 2 * Qhat_Eg0 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg0 c d) / (2 * c * d * (c + d)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2c' : 1 < 2 * c := lt_of_not_ge h2c
    have h2d' : 1 < 2 * d := lt_of_not_ge h2d
    have hcd : ¬ (c + d ≤ 1) := by linarith
    have hnotA : ¬ ((2 : ℝ) ^ (0 + 1) * D ≤ X) := by rw [hDeq]; norm_num at *; nlinarith
    simp only [h2c, h2d, hcd, hnotA, if_true, if_false, add_zero]
    have hkey := Qhat_Eg0_r6 hc1 hd1 h2c' h2d'
    rw [hCeq, hDeq]; rw [show (1 : ℝ) = (2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
      show X ^ 2 * Qhat_Eg0 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg0 c d) / (2 * c * d * (c + d)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hden.le

def Qhat_Eg1 (c d : ℝ) : ℝ :=
  (9002 - 1720 * d - 160 * d ^ 2 + 25069 * d ^ 3 - 26834 * d ^ 4 + 425 * c - 2540 * c * d - 5184 * c * d ^ 2 + 8602 * c * d ^ 3 + 2640 * c ^ 2 - 8686 * c ^ 2 * d + 9067 * c ^ 2 * d ^ 2 - 4165 * c ^ 3 + 3075 * c ^ 3 * d + 1414 * c ^ 4) / 10000

theorem Qhat_Eg1_ge_cd {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (hc1 : c ≤ 1) (hd1 : d ≤ 1) :
    c * d ≤ Qhat_Eg1 c d := by
  suffices h : 0 ≤ Qhat_Eg1 c d - c * d by linarith
  set u : ℝ := c
  set up : ℝ := (1 : ℝ) - c
  set v : ℝ := d
  set vp : ℝ := (1 : ℝ) - d
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp]; linarith
  suffices hpos : 0 ≤ (4501 / 5000 : ℝ) * up ^ 4 * vp ^ 4 +
      (2143 / 625 : ℝ) * up ^ 4 * v * vp ^ 3 +
      (12173 / 2500 : ℝ) * up ^ 4 * v ^ 2 * vp ^ 2 +
      (55597 / 10000 : ℝ) * up ^ 4 * v ^ 3 * vp +
      (5357 / 10000 : ℝ) * up ^ 4 * v ^ 4 +
      (36433 / 10000 : ℝ) * u * up ^ 3 * vp ^ 4 +
      (15789 / 1250 : ℝ) * u * up ^ 3 * v * vp ^ 3 +
      (77257 / 5000 : ℝ) * u * up ^ 3 * v ^ 2 * vp ^ 2 +
      (92351 / 5000 : ℝ) * u * up ^ 3 * v ^ 3 * vp +
      (12731 / 10000 : ℝ) * u * up ^ 3 * v ^ 4 +
      (57927 / 10000 : ℝ) * u ^ 2 * up ^ 2 * vp ^ 4 +
      (87541 / 5000 : ℝ) * u ^ 2 * up ^ 2 * v * vp ^ 3 +
      (170239 / 10000 : ℝ) * u ^ 2 * up ^ 2 * v ^ 2 * vp ^ 2 +
      (5579 / 250 : ℝ) * u ^ 2 * up ^ 2 * v ^ 3 * vp +
      (567 / 625 : ℝ) * u ^ 2 * up ^ 2 * v ^ 4 +
      (19199 / 5000 : ℝ) * u ^ 3 * up * vp ^ 4 +
      (18959 / 2000 : ℝ) * u ^ 3 * up * v * vp ^ 3 +
      (55939 / 10000 : ℝ) * u ^ 3 * up * v ^ 2 * vp ^ 2 +
      (107167 / 10000 : ℝ) * u ^ 3 * up * v ^ 3 * vp +
      (289 / 10000 : ℝ) * u ^ 3 * up * v ^ 4 +
      (2329 / 2500 : ℝ) * u ^ 4 * vp ^ 4 +
      (17393 / 10000 : ℝ) * u ^ 4 * v * vp ^ 3 +
      (3 / 5000 : ℝ) * u ^ 4 * v ^ 2 * vp ^ 2 +
      (1173 / 625 : ℝ) * u ^ 4 * v ^ 3 * vp +
      (1 / 2000 : ℝ) * u ^ 4 * v ^ 4 by
    exact hpos.trans_eq (by dsimp only [u, up, v, vp]; unfold Qhat_Eg1; ring)
  positivity

theorem Qhat_Eg1_le_K {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    Qhat_Eg1 (2 * t) t ≤ (901 / 1000 : ℝ) := by
  suffices h : 0 ≤ (901 / 1000 : ℝ) - Qhat_Eg1 (2 * t) t by linarith
  set u1 : ℝ := 2 * t
  set u2 : ℝ := 1 - 2 * t
  have hu1 : 0 ≤ u1 := by dsimp only [u1]; linarith
  have hu2 : 0 ≤ u2 := by dsimp only [u2]; linarith
  suffices hpos : 0 ≤ (1 / 1250 : ℝ) * u2 ^ 4 + (467 / 10000 : ℝ) * u1 * u2 ^ 3 + (23 / 10000 : ℝ) * u1 ^ 2 * u2 ^ 2 + (42779 / 80000 : ℝ) * u1 ^ 3 * u2 + (1167 / 10000 : ℝ) * u1 ^ 4 by
    have hid : (1 / 1250 : ℝ) * u2 ^ 4 + (467 / 10000 : ℝ) * u1 * u2 ^ 3 + (23 / 10000 : ℝ) * u1 ^ 2 * u2 ^ 2 + (42779 / 80000 : ℝ) * u1 ^ 3 * u2 + (1167 / 10000 : ℝ) * u1 ^ 4 = (901 / 1000 : ℝ) - Qhat_Eg1 (2 * t) t := by dsimp only [u1, u2]; unfold Qhat_Eg1; ring
    linarith
  positivity

private theorem Qhat_Eg1_r1 {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (h2c : 2 * c ≤ 1) (h2d : 2 * d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - ((c + d) * Qhat_Eg1 (2 * c) d + d * Qhat_Eg1 (2 * c) (c + d) + c * Qhat_Eg1 (2 * d) (c + d)) := by
  by_cases hcd : d ≤ c
  ·
    set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * c
    set t2 : ℝ := (2 : ℝ) * c - (2 : ℝ) * d
    set t3 : ℝ := (2 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (1 / 2000 : ℝ) * t3 ^ 5 +
      (1 / 1000 : ℝ) * t2 * t3 ^ 4 +
      (577 / 20000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (7217 / 80000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (4989 / 80000 : ℝ) * t2 ^ 4 * t3 +
      (1 / 2000 : ℝ) * t2 ^ 5 +
      (799 / 80000 : ℝ) * t1 * t3 ^ 4 +
      (91 / 160000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (4531 / 80000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (213 / 3200 : ℝ) * t1 * t2 ^ 3 * t3 +
      (81 / 160000 : ℝ) * t1 * t2 ^ 4 +
      (1 / 2000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (67 / 1000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (263 / 2000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (13 / 200 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (87 / 2000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (173 / 2000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (43 / 1000 : ℝ) * t1 ^ 3 * t2 ^ 2 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity
  · have hdc : c ≤ d := le_of_not_ge hcd
    set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * d
    set t2 : ℝ := -(2 : ℝ) * c + (2 : ℝ) * d
    set t3 : ℝ := (2 : ℝ) * c
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (1 / 2000 : ℝ) * t3 ^ 5 +
      (919 / 80000 : ℝ) * t2 * t3 ^ 4 +
      (11157 / 160000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (14111 / 160000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (8231 / 160000 : ℝ) * t2 ^ 4 * t3 +
      (799 / 80000 : ℝ) * t1 * t3 ^ 4 +
      (6461 / 160000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (18297 / 160000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (13513 / 160000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (1 / 2000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (13 / 200 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (1 / 2000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (87 / 2000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (1 / 2000 : ℝ) * t1 ^ 3 * t2 * t3 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity

private theorem Qhat_Eg1_r2 {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (h2c : 2 * c ≤ 1) (h2d : 1 < 2 * d) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - ((c + d) * Qhat_Eg1 (2 * c) d + d * Qhat_Eg1 (2 * c) (c + d) + 2 * c * d * (c + d)) := by
  set t1 : ℝ := (2 : ℝ) - (2 : ℝ) * c - (2 : ℝ) * d
  set t2 : ℝ := -(1 : ℝ) + (2 : ℝ) * d
  set t3 : ℝ := (2 : ℝ) * c
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (3 / 4000 : ℝ) * t3 ^ 5 +
      (43 / 80000 : ℝ) * t2 * t3 ^ 4 +
      (1829 / 3200 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (53883 / 40000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (423 / 500 : ℝ) * t2 ^ 4 * t3 +
      (7699 / 16000 : ℝ) * t1 * t3 ^ 4 +
      (133091 / 160000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (32001 / 40000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (3981 / 5000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (123837 / 160000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (114633 / 160000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (15363 / 40000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (549 / 1000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (34373 / 80000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (1239 / 6400 : ℝ) * t1 ^ 4 * t3 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
  positivity

private theorem Qhat_Eg1_r3a {c d : ℝ} (hc0 : 0 < c) (hd1 : d ≤ 1) (hcut : c ≤ (1 / 4 : ℝ)) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - ((c + d) * Qhat_Eg1 (2 * c) d + (1 / 2 : ℝ) * d * (c + d)) := by
  set t1 : ℝ := (1 : ℝ) - (4 : ℝ) * c
  set t2 : ℝ := (4 : ℝ) - (4 : ℝ) * d
  set t3 : ℝ := -(4 : ℝ) + (4 : ℝ) * c + (4 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (271 / 512000 : ℝ) * t3 ^ 5 +
      (6515133 / 5120000 : ℝ) * t2 * t3 ^ 4 +
      (1328087 / 320000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (26203871 / 5120000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (14474929 / 5120000 : ℝ) * t2 ^ 4 * t3 +
      (755361 / 1280000 : ℝ) * t2 ^ 5 +
      (31133 / 320000 : ℝ) * t1 * t3 ^ 4 +
      (260851 / 51200 : ℝ) * t1 * t2 * t3 ^ 3 +
      (7725633 / 640000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (25101729 / 2560000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (3441791 / 1280000 : ℝ) * t1 * t2 ^ 4 +
      (95373 / 320000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (1198289 / 160000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (1485321 / 128000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (2992419 / 640000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (5679 / 16000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (773741 / 160000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (23673 / 6400 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (7497 / 40000 : ℝ) * t1 ^ 4 * t3 +
      (46309 / 40000 : ℝ) * t1 ^ 4 * t2 +
      (357 / 10000 : ℝ) * t1 ^ 5 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
  positivity

private theorem Qhat_Eg1_r3d {c d : ℝ} (hd1 : d ≤ 1) (hcut : (1 / 4 : ℝ) < c) (h2c : 2 * c ≤ 1) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - ((c + d) * Qhat_Eg1 (2 * c) d) := by
  by_cases hdiag : (1 / 4 : ℝ) * (d - (3 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * (c - (1 / 4 : ℝ))
  ·
    set t1 : ℝ := (2 : ℝ) - (4 : ℝ) * c
    set t2 : ℝ := (1 : ℝ) + (2 : ℝ) * c - (2 : ℝ) * d
    set t3 : ℝ := -(2 : ℝ) + (2 : ℝ) * c + (2 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (41121 / 80000 : ℝ) * t3 ^ 5 +
      (878187 / 160000 : ℝ) * t2 * t3 ^ 4 +
      (495647 / 40000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (482211 / 40000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (55559 / 10000 : ℝ) * t2 ^ 4 * t3 +
      (1001 / 1000 : ℝ) * t2 ^ 5 +
      (1394403 / 320000 : ℝ) * t1 * t3 ^ 4 +
      (749261 / 32000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (715573 / 20000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (7118773 / 320000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (801639 / 160000 : ℝ) * t1 * t2 ^ 4 +
      (655277 / 64000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (1380183 / 40000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (21223233 / 640000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (3210081 / 320000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (678349 / 64000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (5542667 / 256000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (256499 / 25600 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (13191347 / 2560000 : ℝ) * t1 ^ 4 * t3 +
      (6351819 / 1280000 : ℝ) * t1 ^ 4 * t2 +
      (1235361 / 1280000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity
  · have hdiag' : (1 / 4 : ℝ) * (c - (1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * (d - (3 / 4 : ℝ)) := le_of_not_ge hdiag
    set t1 : ℝ := (4 : ℝ) - (4 : ℝ) * d
    set t2 : ℝ := -(1 : ℝ) + (4 : ℝ) * c
    set t3 : ℝ := -(2 : ℝ) - (4 : ℝ) * c + (4 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (320271 / 512000 : ℝ) * t3 ^ 5 +
      (4042243 / 1280000 : ℝ) * t2 * t3 ^ 4 +
      (503271 / 80000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (245627 / 40000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (463713 / 160000 : ℝ) * t2 ^ 4 * t3 +
      (41121 / 80000 : ℝ) * t2 ^ 5 +
      (21075133 / 5120000 : ℝ) * t1 * t3 ^ 4 +
      (21668991 / 1280000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (1659473 / 64000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (5595271 / 320000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (1394403 / 320000 : ℝ) * t1 * t2 ^ 4 +
      (2978087 / 320000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (18531411 / 640000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (19138161 / 640000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (655277 / 64000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (50043871 / 5120000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (52186013 / 2560000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (678349 / 64000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (25194929 / 5120000 : ℝ) * t1 ^ 4 * t3 +
      (13191347 / 2560000 : ℝ) * t1 ^ 4 * t2 +
      (1235361 / 1280000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity

private theorem Qhat_Eg1_r4hi {c d : ℝ} (h2c : 1 < 2 * c) (hcut : (1 / 4 : ℝ) < d) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - (2 * c * d * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg1 (2 * d) (c + d)) := by
  set t1 : ℝ := (4 : ℝ) - (4 : ℝ) * c - (4 : ℝ) * d
  set t2 : ℝ := -(2 : ℝ) + (4 : ℝ) * c
  set t3 : ℝ := -(1 : ℝ) + (4 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (5701 / 20000 : ℝ) * t3 ^ 5 +
      (93017 / 80000 : ℝ) * t2 * t3 ^ 4 +
      (332343 / 160000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (702763 / 320000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (879609 / 640000 : ℝ) * t2 ^ 4 * t3 +
      (240337 / 640000 : ℝ) * t2 ^ 5 +
      (271271 / 160000 : ℝ) * t1 * t3 ^ 4 +
      (114311 / 20000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (2550333 / 320000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (3638119 / 640000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (4395681 / 2560000 : ℝ) * t1 * t2 ^ 4 +
      (2371931 / 640000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (12630459 / 1280000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (24686543 / 2560000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (17921083 / 5120000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (2529101 / 640000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (18905337 / 2560000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (19203021 / 5120000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (1068629 / 512000 : ℝ) * t1 ^ 4 * t3 +
      (10399983 / 5120000 : ℝ) * t1 ^ 4 * t2 +
      (558637 / 1280000 : ℝ) * t1 ^ 5 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
  positivity

private theorem Qhat_Eg1_r4lo {c d : ℝ} (hd0 : 0 < d) (h2c : 1 < 2 * c) (hcut : d ≤ (1 / 4 : ℝ)) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - ((1 : ℝ) * c * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg1 (2 * d) (c + d)) := by
  by_cases hdiag : (1 / 4 : ℝ) * d ≤ (1 / 4 : ℝ) * (c - 1 / 2)
  ·
    set t1 : ℝ := (2 : ℝ) - (2 : ℝ) * c - (2 : ℝ) * d
    set t2 : ℝ := -(1 : ℝ) + (2 : ℝ) * c - (2 : ℝ) * d
    set t3 : ℝ := (4 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (337 / 640000 : ℝ) * t3 ^ 5 +
      (3761 / 640000 : ℝ) * t2 * t3 ^ 4 +
      (111067 / 320000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (20629 / 20000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (40777 / 40000 : ℝ) * t2 ^ 4 * t3 +
      (131 / 400 : ℝ) * t2 ^ 5 +
      (156463 / 1280000 : ℝ) * t1 * t3 ^ 4 +
      (333 / 320000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (7457 / 80000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (9867 / 16000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (3787 / 10000 : ℝ) * t1 * t2 ^ 4 +
      (1379659 / 1280000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (813491 / 320000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (381999 / 160000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (8677 / 10000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (594219 / 320000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (1046873 / 320000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (15001 / 10000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (359221 / 320000 : ℝ) * t1 ^ 4 * t3 +
      (31763 / 32000 : ℝ) * t1 ^ 4 * t2 +
      (2163 / 10000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity
  · have hdiag' : (1 / 4 : ℝ) * (c - 1 / 2) ≤ (1 / 4 : ℝ) * d := le_of_not_ge hdiag
    set t1 : ℝ := (1 : ℝ) - (4 : ℝ) * d
    set t2 : ℝ := -(2 : ℝ) + (4 : ℝ) * c
    set t3 : ℝ := (2 : ℝ) - (4 : ℝ) * c + (4 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (318637 / 1280000 : ℝ) * t3 ^ 5 +
      (4799983 / 5120000 : ℝ) * t2 * t3 ^ 4 +
      (6243021 / 5120000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (3041083 / 5120000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (155681 / 2560000 : ℝ) * t2 ^ 4 * t3 +
      (337 / 640000 : ℝ) * t2 ^ 5 +
      (621919 / 512000 : ℝ) * t1 * t3 ^ 4 +
      (1978919 / 512000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (263063 / 64000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (400969 / 256000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (156463 / 1280000 : ℝ) * t1 * t2 ^ 4 +
      (1535551 / 640000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (3897173 / 640000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (6077309 / 1280000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (1379659 / 1280000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (305857 / 128000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (2766887 / 640000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (594219 / 320000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (186723 / 160000 : ℝ) * t1 ^ 4 * t3 +
      (359221 / 320000 : ℝ) * t1 ^ 4 * t2 +
      (2163 / 10000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity

private theorem Qhat_Eg1_r5lo {c d : ℝ} (hc1 : c ≤ 1) (hd0 : 0 < d) (hcut : d ≤ (1 / 4 : ℝ)) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - ((3 / 2 : ℝ) * c * (c + d)) := by
  set t1 : ℝ := (1 : ℝ) - (4 : ℝ) * d
  set t2 : ℝ := (4 : ℝ) - (4 : ℝ) * c
  set t3 : ℝ := -(4 : ℝ) + (4 : ℝ) * c + (4 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (57 / 102400 : ℝ) * t3 ^ 5 +
      (332951 / 512000 : ℝ) * t2 * t3 ^ 4 +
      (12572809 / 5120000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (3547077 / 1024000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (5536121 / 2560000 : ℝ) * t2 ^ 4 * t3 +
      (322699 / 640000 : ℝ) * t2 ^ 5 +
      (54657 / 256000 : ℝ) * t1 * t3 ^ 4 +
      (4136653 / 1280000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (10220413 / 1280000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (4558971 / 640000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (1381901 / 640000 : ℝ) * t1 * t2 ^ 4 +
      (176289 / 160000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (102829 / 16000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (2923847 / 320000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (48789 / 12800 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (38883 / 20000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (7021 / 1250 : ℝ) * t1 ^ 3 * t2 * t3 +
      (283807 / 80000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (5653 / 4000 : ℝ) * t1 ^ 4 * t3 +
      (35083 / 20000 : ℝ) * t1 ^ 4 * t2 +
      (227 / 625 : ℝ) * t1 ^ 5 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
  positivity

private theorem Qhat_Eg1_r5hi {c d : ℝ} (hc1 : c ≤ 1) (hcut : (1 / 4 : ℝ) < d) (h2d : 2 * d ≤ 1) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - (2 * c * d * (c + d)) := by
  by_cases hdiag : (1 / 4 : ℝ) * (d - (1 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * (c - (3 / 4 : ℝ))
  ·
    set t1 : ℝ := (4 : ℝ) - (4 : ℝ) * c
    set t2 : ℝ := -(2 : ℝ) + (4 : ℝ) * c - (4 : ℝ) * d
    set t3 : ℝ := -(1 : ℝ) + (4 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (8529 / 10000 : ℝ) * t3 ^ 5 +
      (711317 / 160000 : ℝ) * t2 * t3 ^ 4 +
      (75697 / 8000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (3293133 / 320000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (90673 / 16000 : ℝ) * t2 ^ 4 * t3 +
      (128057 / 102400 : ℝ) * t2 ^ 5 +
      (15491 / 3200 : ℝ) * t1 * t3 ^ 4 +
      (1301601 / 64000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (20851731 / 640000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (30002367 / 1280000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (3244951 / 512000 : ℝ) * t1 * t2 ^ 4 +
      (1383383 / 128000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (43572163 / 1280000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (92317601 / 2560000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (65372809 / 5120000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (15018401 / 1280000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (31297443 / 1280000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (13083077 / 1024000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (7892319 / 1280000 : ℝ) * t1 ^ 4 * t3 +
      (16256121 / 2560000 : ℝ) * t1 ^ 4 * t2 +
      (802699 / 640000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity
  · have hdiag' : (1 / 4 : ℝ) * (c - (3 / 4 : ℝ)) ≤ (1 / 4 : ℝ) * (d - (1 / 4 : ℝ)) := le_of_not_ge hdiag
    set t1 : ℝ := (2 : ℝ) - (4 : ℝ) * d
    set t2 : ℝ := -(2 : ℝ) + (2 : ℝ) * c + (2 : ℝ) * d
    set t3 : ℝ := (1 : ℝ) - (2 : ℝ) * c + (2 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (12853 / 10000 : ℝ) * t3 ^ 5 +
      (511407 / 80000 : ℝ) * t2 * t3 ^ 4 +
      (1970599 / 160000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (1827169 / 160000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (404393 / 80000 : ℝ) * t2 ^ 4 * t3 +
      (8529 / 10000 : ℝ) * t2 ^ 5 +
      (98733 / 16000 : ℝ) * t1 * t3 ^ 4 +
      (78629 / 3200 : ℝ) * t1 * t2 * t3 ^ 3 +
      (11362399 / 320000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (350711 / 16000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (15491 / 3200 : ℝ) * t1 * t2 ^ 4 +
      (382827 / 32000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (5739399 / 160000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (4446757 / 128000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (1383383 / 128000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (3786101 / 320000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (7645117 / 320000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (15018401 / 1280000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (3845089 / 640000 : ℝ) * t1 ^ 4 * t3 +
      (7892319 / 1280000 : ℝ) * t1 ^ 4 * t2 +
      (802699 / 640000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg1; ring)
    positivity

private theorem Qhat_Eg1_r6 {c d : ℝ} (hc1 : c ≤ 1) (hd1 : d ≤ 1) (h2c : 1 < 2 * c) (h2d : 1 < 2 * d) :
    0 ≤ 2 * (c + d) * Qhat_Eg1 c d - (2 * c * d * (c + d)) := by
  set u : ℝ := (2 : ℝ) * c - (1 : ℝ)
  set up : ℝ := (2 : ℝ) - (2 : ℝ) * c
  set v : ℝ := (2 : ℝ) * d - (1 : ℝ)
  set vp : ℝ := (2 : ℝ) - (2 : ℝ) * d
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp]; linarith
  suffices hpos : 0 ≤ (12853 / 10000 : ℝ) * up ^ 5 * vp ^ 5 +
      (552317 / 80000 : ℝ) * up ^ 5 * v * vp ^ 4 +
      (2375391 / 160000 : ℝ) * up ^ 5 * v ^ 2 * vp ^ 3 +
      (617733 / 40000 : ℝ) * up ^ 5 * v ^ 3 * vp ^ 2 +
      (1103723 / 160000 : ℝ) * up ^ 5 * v ^ 4 * vp +
      (41181 / 80000 : ℝ) * up ^ 5 * v ^ 5 +
      (511407 / 80000 : ℝ) * u * up ^ 4 * vp ^ 5 +
      (2680009 / 80000 : ℝ) * u * up ^ 4 * v * vp ^ 4 +
      (2264937 / 32000 : ℝ) * u * up ^ 4 * v ^ 2 * vp ^ 3 +
      (5812341 / 80000 : ℝ) * u * up ^ 4 * v ^ 3 * vp ^ 2 +
      (5071759 / 160000 : ℝ) * u * up ^ 4 * v ^ 4 * vp +
      (75097 / 40000 : ℝ) * u * up ^ 4 * v ^ 5 +
      (1970599 / 160000 : ℝ) * u ^ 2 * up ^ 3 * vp ^ 5 +
      (5026727 / 80000 : ℝ) * u ^ 2 * up ^ 3 * v * vp ^ 4 +
      (20887181 / 160000 : ℝ) * u ^ 2 * up ^ 3 * v ^ 2 * vp ^ 3 +
      (5308507 / 40000 : ℝ) * u ^ 2 * up ^ 3 * v ^ 3 * vp ^ 2 +
      (4535883 / 80000 : ℝ) * u ^ 2 * up ^ 3 * v ^ 4 * vp +
      (93431 / 40000 : ℝ) * u ^ 2 * up ^ 3 * v ^ 5 +
      (1827169 / 160000 : ℝ) * u ^ 3 * up ^ 2 * vp ^ 5 +
      (2260503 / 40000 : ℝ) * u ^ 3 * up ^ 2 * v * vp ^ 4 +
      (18503397 / 160000 : ℝ) * u ^ 3 * up ^ 2 * v ^ 2 * vp ^ 3 +
      (9378363 / 80000 : ℝ) * u ^ 3 * up ^ 2 * v ^ 3 * vp ^ 2 +
      (987929 / 20000 : ℝ) * u ^ 3 * up ^ 2 * v ^ 4 * vp +
      (4173 / 4000 : ℝ) * u ^ 3 * up ^ 2 * v ^ 5 +
      (404393 / 80000 : ℝ) * u ^ 4 * up * vp ^ 5 +
      (1930599 / 80000 : ℝ) * u ^ 4 * up * v * vp ^ 4 +
      (3908641 / 80000 : ℝ) * u ^ 4 * up * v ^ 2 * vp ^ 3 +
      (400733 / 8000 : ℝ) * u ^ 4 * up * v ^ 3 * vp ^ 2 +
      (424261 / 20000 : ℝ) * u ^ 4 * up * v ^ 4 * vp +
      (633 / 10000 : ℝ) * u ^ 4 * up * v ^ 5 +
      (8529 / 10000 : ℝ) * u ^ 5 * vp ^ 5 +
      (312163 / 80000 : ℝ) * u ^ 5 * v * vp ^ 4 +
      (158239 / 20000 : ℝ) * u ^ 5 * v ^ 2 * vp ^ 3 +
      (42261 / 5000 : ℝ) * u ^ 5 * v ^ 3 * vp ^ 2 +
      (37591 / 10000 : ℝ) * u ^ 5 * v ^ 4 * vp +
      (1 / 500 : ℝ) * u ^ 5 * v ^ 5 by
    exact hpos.trans_eq (by dsimp only [u, up, v, vp]; unfold Qhat_Eg1; ring)
  positivity

theorem VcEg1_step (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    VcEg 1 Qhat_Eg1 X (2 * C) D + VcEg 1 Qhat_Eg1 X (2 * C) (C + D) + VcEg 1 Qhat_Eg1 X (2 * D) (C + D) ≤
      X ^ 2 * Qhat_Eg1 (C / X) (D / X) / (C * D) := by
  have hX : 0 < X := by linarith
  set c : ℝ := C / X
  set d : ℝ := D / X
  have hc0 : 0 < c := div_pos hC hX
  have hd0 : 0 < d := div_pos hD hX
  have hc1 : c ≤ 1 := (div_le_one hX).mpr hCX
  have hd1 : d ≤ 1 := (div_le_one hX).mpr hDX
  have hCeq : C = c * X := by dsimp only [c]; field_simp
  have hDeq : D = d * X := by dsimp only [d]; field_simp
  have h2C : (2 * C) / X = 2 * c := by dsimp only [c]; ring
  have h2D : (2 * D) / X = 2 * d := by dsimp only [d]; ring
  have hCD : (C + D) / X = c + d := by dsimp only [c, d]; ring
  have hDdiv : D / X = d := rfl
  have hden : 0 < 2 * c * d * (c + d) := by positivity
  unfold VcEg
  rw [h2C, h2D, hCD, hDdiv]
  have hle_c2 : (2 * C ≤ X) ↔ (2 * c ≤ 1) := by rw [hCeq]; constructor <;> intro h <;> nlinarith
  have hle_d2 : (2 * D ≤ X) ↔ (2 * d ≤ 1) := by rw [hDeq]; constructor <;> intro h <;> nlinarith
  have hle_cd : (C + D ≤ X) ↔ (c + d ≤ 1) := by rw [hCeq, hDeq]; constructor <;> intro h <;> nlinarith
  have hle_D : D ≤ X := hDX
  simp only [hle_D, if_true, hle_c2, hle_d2, hle_cd]
  by_cases h2c : 2 * c ≤ 1 <;> by_cases h2d : 2 * d ≤ 1
  · have hcd : c + d ≤ 1 := by linarith
    simp only [h2c, h2d, hcd, if_true]
    have hkey := Qhat_Eg1_r1 hc0 hd0 h2c h2d
    rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg1 (2 * c) d / (2 * (c * X) * (d * X)) +
        X ^ 2 * Qhat_Eg1 (2 * c) (c + d) / (2 * (c * X) * (c * X + d * X)) +
        X ^ 2 * Qhat_Eg1 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
        ((c + d) * Qhat_Eg1 (2 * c) d + d * Qhat_Eg1 (2 * c) (c + d) + c * Qhat_Eg1 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
      show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2d' : 1 < 2 * d := lt_of_not_ge h2d
    by_cases hcd : c + d ≤ 1
    · have hnotA : ¬ ((2 : ℝ) ^ (1 + 1) * (C + D) ≤ X) := by rw [hCeq, hDeq]; norm_num at *; nlinarith
      simp only [h2c, h2d, hcd, hnotA, if_true, if_false]
      have hkey := Qhat_Eg1_r2 hc0 hd0 h2c h2d' hcd
      rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg1 (2 * c) d / (2 * (c * X) * (d * X)) +
          X ^ 2 * Qhat_Eg1 (2 * c) (c + d) / (2 * (c * X) * (c * X + d * X)) + 1 =
          ((c + d) * Qhat_Eg1 (2 * c) d + d * Qhat_Eg1 (2 * c) (c + d) + 2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
        show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    · have hcd' : 1 < c + d := lt_of_not_ge hcd
      have hB_iff : ((2 : ℝ) ^ 1 * (2 * C) ≤ X) ↔ (c ≤ (1 / 4 : ℝ)) := by rw [hCeq]; norm_num; constructor <;> intro h <;> nlinarith
      by_cases hcut : c ≤ (1 / 4 : ℝ)
      · have hB : (2 : ℝ) ^ 1 * (2 * C) ≤ X := hB_iff.mpr hcut
        simp only [h2c, h2d, hcd, hB, if_true, if_false, add_zero]
        have hkey := Qhat_Eg1_r3a hc0 hd1 hcut hcd'
        rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg1 (2 * c) d / (2 * (c * X) * (d * X)) +
            X / ((2 : ℝ) ^ 1 * (2 * (c * X))) =
            ((c + d) * Qhat_Eg1 (2 * c) d + (1 / 2 : ℝ) * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      · have hB : ¬ ((2 : ℝ) ^ 1 * (2 * C) ≤ X) := by rwa [hB_iff]
        simp only [h2c, h2d, hcd, hB, if_true, if_false, add_zero]
        have hkey := Qhat_Eg1_r3d hd1 (lt_of_not_ge hcut) h2c hcd'
        rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg1 (2 * c) d / (2 * (c * X) * (d * X)) =
            ((c + d) * Qhat_Eg1 (2 * c) d) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2c' : 1 < 2 * c := lt_of_not_ge h2c
    by_cases hcd : c + d ≤ 1
    · have hnotA2 : ¬ ((2 : ℝ) ^ (1 + 1) * (C + D) ≤ X) := by rw [hCeq, hDeq]; norm_num at *; nlinarith
      have hA1_iff : ((2 : ℝ) ^ (1 + 1) * D ≤ X) ↔ (d ≤ (1 / 4 : ℝ)) := by rw [hDeq]; norm_num; constructor <;> intro h <;> nlinarith
      by_cases hcut : d ≤ (1 / 4 : ℝ)
      · have hA1 : (2 : ℝ) ^ (1 + 1) * D ≤ X := hA1_iff.mpr hcut
        simp only [h2c, h2d, hcd, hA1, hnotA2, if_true, if_false]
        have hkey := Qhat_Eg1_r4lo hd0 h2c' hcut hcd
        rw [hCeq, hDeq]; rw [show X / ((2 : ℝ) ^ 1 * (d * X)) + 1 +
            X ^ 2 * Qhat_Eg1 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
            ((1 : ℝ) * c * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg1 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      · have hA1 : ¬ ((2 : ℝ) ^ (1 + 1) * D ≤ X) := by rwa [hA1_iff]
        simp only [h2c, h2d, hcd, hA1, hnotA2, if_true, if_false]
        have hkey := Qhat_Eg1_r4hi h2c' (lt_of_not_ge hcut) hcd
        rw [hCeq, hDeq]; rw [show (1 : ℝ) + 1 +
            X ^ 2 * Qhat_Eg1 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
            (2 * c * d * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg1 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
    · have hcd' : 1 < c + d := lt_of_not_ge hcd
      have hA1_iff : ((2 : ℝ) ^ (1 + 1) * D ≤ X) ↔ (d ≤ (1 / 4 : ℝ)) := by rw [hDeq]; norm_num; constructor <;> intro h <;> nlinarith
      have hB1_iff : ((2 : ℝ) ^ 1 * (2 * D) ≤ X) ↔ (d ≤ (1 / 4 : ℝ)) := by rw [hDeq]; norm_num; constructor <;> intro h <;> nlinarith
      by_cases hcut : d ≤ (1 / 4 : ℝ)
      · have hA1 : (2 : ℝ) ^ (1 + 1) * D ≤ X := hA1_iff.mpr hcut
        have hB1 : (2 : ℝ) ^ 1 * (2 * D) ≤ X := hB1_iff.mpr hcut
        simp only [h2c, h2d, hcd, hA1, hB1, if_true, if_false, add_zero]
        have hkey := Qhat_Eg1_r5lo hc1 hd0 hcut hcd'
        rw [hCeq, hDeq]; rw [show X / ((2 : ℝ) ^ 1 * (d * X)) + X / ((2 : ℝ) ^ 1 * (2 * (d * X))) =
            ((3 / 2 : ℝ) * c * (c + d)) / (2 * c * d * (c + d)) by field_simp; ring,
          show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      · have hA1 : ¬ ((2 : ℝ) ^ (1 + 1) * D ≤ X) := by rwa [hA1_iff]
        have hB1 : ¬ ((2 : ℝ) ^ 1 * (2 * D) ≤ X) := by rwa [hB1_iff]
        simp only [h2c, h2d, hcd, hA1, hB1, if_true, if_false, add_zero]
        have hkey := Qhat_Eg1_r5hi hc1 (lt_of_not_ge hcut) h2d hcd'
        rw [hCeq, hDeq]; rw [show (1 : ℝ) =
            (2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2c' : 1 < 2 * c := lt_of_not_ge h2c
    have h2d' : 1 < 2 * d := lt_of_not_ge h2d
    have hcd : ¬ (c + d ≤ 1) := by linarith
    have hnotA : ¬ ((2 : ℝ) ^ (1 + 1) * D ≤ X) := by rw [hDeq]; norm_num at *; nlinarith
    simp only [h2c, h2d, hcd, hnotA, if_true, if_false, add_zero]
    have hkey := Qhat_Eg1_r6 hc1 hd1 h2c' h2d'
    rw [hCeq, hDeq]; rw [show (1 : ℝ) = (2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
      show X ^ 2 * Qhat_Eg1 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg1 c d) / (2 * c * d * (c + d)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hden.le

def Qhat_Eg2 (c d : ℝ) : ℝ :=
  (1574 - 147 * d + 1353 * d ^ 2 + 1911 * d ^ 3 - 4188 * d ^ 4 + 36 * c - 469 * c * d - 189 * c * d ^ 2 + 1955 * c * d ^ 3 - 299 * c ^ 2 - 539 * c ^ 2 * d + 1009 * c ^ 2 * d ^ 2 - 531 * c ^ 3 + 178 * c ^ 3 * d + 347 * c ^ 4) / 2000

theorem Qhat_Eg2_ge_cd {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (hc1 : c ≤ 1) (hd1 : d ≤ 1) :
    c * d ≤ Qhat_Eg2 c d := by
  suffices h : 0 ≤ Qhat_Eg2 c d - c * d by linarith
  set u : ℝ := c
  set up : ℝ := (1 : ℝ) - c
  set v : ℝ := d
  set vp : ℝ := (1 : ℝ) - d
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp]; linarith
  suffices hpos : 0 ≤ (787 / 1000 : ℝ) * up ^ 4 * vp ^ 4 +
      (6149 / 2000 : ℝ) * up ^ 4 * v * vp ^ 3 +
      (2589 / 500 : ℝ) * up ^ 4 * v ^ 2 * vp ^ 2 +
      (1309 / 250 : ℝ) * up ^ 4 * v ^ 3 * vp +
      (503 / 2000 : ℝ) * up ^ 4 * v ^ 4 +
      (1583 / 500 : ℝ) * u * up ^ 3 * vp ^ 4 +
      (22271 / 2000 : ℝ) * u * up ^ 3 * v * vp ^ 3 +
      (8511 / 500 : ℝ) * u * up ^ 3 * v ^ 2 * vp ^ 2 +
      (18101 / 1000 : ℝ) * u * up ^ 3 * v ^ 3 * vp +
      (269 / 400 : ℝ) * u * up ^ 3 * v ^ 4 +
      (9253 / 2000 : ℝ) * u ^ 2 * up ^ 2 * vp ^ 4 +
      (3523 / 250 : ℝ) * u ^ 2 * up ^ 2 * v * vp ^ 3 +
      (18797 / 1000 : ℝ) * u ^ 2 * up ^ 2 * v ^ 2 * vp ^ 2 +
      (44979 / 2000 : ℝ) * u ^ 2 * up ^ 2 * v ^ 3 * vp +
      (297 / 500 : ℝ) * u ^ 2 * up ^ 2 * v ^ 4 +
      (211 / 80 : ℝ) * u ^ 3 * up * vp ^ 4 +
      (2441 / 400 : ℝ) * u ^ 3 * up * v * vp ^ 3 +
      (2957 / 500 : ℝ) * u ^ 3 * up * v ^ 2 * vp ^ 2 +
      (433 / 40 : ℝ) * u ^ 3 * up * v ^ 3 * vp +
      (1127 / 2000 : ℝ) * u ^ 4 * vp ^ 4 +
      (1531 / 2000 : ℝ) * u ^ 4 * v * vp ^ 3 +
      (1 / 500 : ℝ) * u ^ 4 * v ^ 2 * vp ^ 2 +
      (3789 / 2000 : ℝ) * u ^ 4 * v ^ 3 * vp +
      (1 / 2000 : ℝ) * u ^ 4 * v ^ 4 by
    exact hpos.trans_eq (by dsimp only [u, up, v, vp]; unfold Qhat_Eg2; ring)
  positivity

theorem Qhat_Eg2_le_K {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    Qhat_Eg2 (2 * t) t ≤ (788 / 1000 : ℝ) := by
  suffices h : 0 ≤ (788 / 1000 : ℝ) - Qhat_Eg2 (2 * t) t by linarith
  set u1 : ℝ := 2 * t
  set u2 : ℝ := 1 - 2 * t
  have hu1 : 0 ≤ u1 := by dsimp only [u1]; linarith
  have hu2 : 0 ≤ u2 := by dsimp only [u2]; linarith
  suffices hpos : 0 ≤ (1 / 1000 : ℝ) * u2 ^ 4 + (91 / 4000 : ℝ) * u1 * u2 ^ 3 + (1279 / 8000 : ℝ) * u1 ^ 2 * u2 ^ 2 + (8959 / 16000 : ℝ) * u1 ^ 3 * u2 + (691 / 8000 : ℝ) * u1 ^ 4 by
    have hid : (1 / 1000 : ℝ) * u2 ^ 4 + (91 / 4000 : ℝ) * u1 * u2 ^ 3 + (1279 / 8000 : ℝ) * u1 ^ 2 * u2 ^ 2 + (8959 / 16000 : ℝ) * u1 ^ 3 * u2 + (691 / 8000 : ℝ) * u1 ^ 4 = (788 / 1000 : ℝ) - Qhat_Eg2 (2 * t) t := by dsimp only [u1, u2]; unfold Qhat_Eg2; ring
    linarith
  positivity

private theorem Qhat_Eg2_r1 {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (h2c : 2 * c ≤ 1) (h2d : 2 * d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - ((c + d) * Qhat_Eg2 (2 * c) d + d * Qhat_Eg2 (2 * c) (c + d) + c * Qhat_Eg2 (2 * d) (c + d)) := by
  by_cases hcd : d ≤ c
  ·
    set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * c
    set t2 : ℝ := (2 : ℝ) * c - (2 : ℝ) * d
    set t3 : ℝ := (2 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (7 / 16000 : ℝ) * t3 ^ 5 +
      (401 / 32000 : ℝ) * t2 * t3 ^ 4 +
      (879 / 32000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (1669 / 32000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (239 / 6400 : ℝ) * t2 ^ 4 * t3 +
      (9 / 16000 : ℝ) * t2 ^ 5 +
      (303 / 16000 : ℝ) * t1 * t3 ^ 4 +
      (2083 / 32000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (1897 / 16000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (73 / 1000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (19 / 32000 : ℝ) * t1 * t2 ^ 4 +
      (61 / 8000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (1 / 3200 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (1 / 1600 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (127 / 16000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (3 / 160 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (297 / 8000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (147 / 8000 : ℝ) * t1 ^ 3 * t2 ^ 2 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity
  · have hdc : c ≤ d := le_of_not_ge hcd
    set t1 : ℝ := (1 : ℝ) - (2 : ℝ) * d
    set t2 : ℝ := -(2 : ℝ) * c + (2 : ℝ) * d
    set t3 : ℝ := (2 : ℝ) * c
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (7 / 16000 : ℝ) * t3 ^ 5 +
      (11 / 1280 : ℝ) * t2 * t3 ^ 4 +
      (241 / 6400 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (1131 / 32000 : ℝ) * t2 ^ 4 * t3 +
      (303 / 16000 : ℝ) * t1 * t3 ^ 4 +
      (829 / 32000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (177 / 1280 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (2927 / 32000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (61 / 8000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (1261 / 16000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (3 / 125 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (3 / 160 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (3 / 8000 : ℝ) * t1 ^ 3 * t2 * t3 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity

private theorem Qhat_Eg2_r2 {c d : ℝ} (hc0 : 0 < c) (hd0 : 0 < d) (h2c : 2 * c ≤ 1) (h2d : 1 < 2 * d) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - ((c + d) * Qhat_Eg2 (2 * c) d + d * Qhat_Eg2 (2 * c) (c + d) + 2 * c * d * (c + d)) := by
  set t1 : ℝ := (2 : ℝ) - (2 : ℝ) * c - (2 : ℝ) * d
  set t2 : ℝ := -(1 : ℝ) + (2 : ℝ) * d
  set t3 : ℝ := (2 : ℝ) * c
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (11 / 16000 : ℝ) * t3 ^ 5 +
      (1 / 4000 : ℝ) * t2 * t3 ^ 4 +
      (4141 / 16000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (2987 / 4000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (2297 / 4000 : ℝ) * t2 ^ 4 * t3 +
      (15447 / 32000 : ℝ) * t1 * t3 ^ 4 +
      (18743 / 32000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (1981 / 16000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (1497 / 4000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (11377 / 16000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (11717 / 32000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (13 / 16000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (2823 / 6400 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (807 / 4000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (4357 / 32000 : ℝ) * t1 ^ 4 * t3 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
  positivity

private theorem Qhat_Eg2_r3a {c d : ℝ} (hc0 : 0 < c) (hd1 : d ≤ 1) (hcut : c ≤ (1 / 8 : ℝ)) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - ((c + d) * Qhat_Eg2 (2 * c) d + (1 / 4 : ℝ) * d * (c + d)) := by
  set t1 : ℝ := (1 : ℝ) - (8 : ℝ) * c
  set t2 : ℝ := (8 : ℝ) - (8 : ℝ) * d
  set t3 : ℝ := -(8 : ℝ) + (8 : ℝ) * c + (8 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (11187 / 32768000 : ℝ) * t3 ^ 5 +
      (10404913 / 16384000 : ℝ) * t2 * t3 ^ 4 +
      (75616131 / 32768000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (6450871 / 2048000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (31342319 / 16384000 : ℝ) * t2 ^ 4 * t3 +
      (893143 / 2048000 : ℝ) * t2 ^ 5 +
      (6899 / 2048000 : ℝ) * t1 * t3 ^ 4 +
      (5057337 / 2048000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (13761109 / 2048000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (50052181 / 8192000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (3797617 / 2048000 : ℝ) * t1 * t2 ^ 4 +
      (63 / 6400 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (922017 / 256000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (3339903 / 512000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (3034701 / 1024000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (837 / 64000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (74733 / 32000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (16891 / 8000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (123 / 16000 : ℝ) * t1 ^ 4 * t3 +
      (227 / 400 : ℝ) * t1 ^ 4 * t2 +
      (3 / 2000 : ℝ) * t1 ^ 5 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
  positivity

private theorem Qhat_Eg2_r3d {c d : ℝ} (hd1 : d ≤ 1) (hcut : (1 / 8 : ℝ) < c) (h2c : 2 * c ≤ 1) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - ((c + d) * Qhat_Eg2 (2 * c) d) := by
  by_cases hdiag : (3 / 8 : ℝ) * (d - (7 / 8 : ℝ)) ≤ (1 / 8 : ℝ) * (c - (1 / 8 : ℝ))
  ·
    set t1 : ℝ := (4 / 3 : ℝ) - (8 / 3 : ℝ) * c
    set t2 : ℝ := (5 / 3 : ℝ) + (2 / 3 : ℝ) * c - (2 : ℝ) * d
    set t3 : ℝ := -(2 : ℝ) + (2 : ℝ) * c + (2 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (9087 / 32000 : ℝ) * t3 ^ 5 +
      (77201 / 16000 : ℝ) * t2 * t3 ^ 4 +
      (378127 / 32000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (76091 / 6400 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (177579 / 32000 : ℝ) * t2 ^ 4 * t3 +
      (3203 / 3200 : ℝ) * t2 ^ 5 +
      (32419 / 12800 : ℝ) * t1 * t3 ^ 4 +
      (1274581 / 64000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (4315857 / 128000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (2798847 / 128000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (320111 / 64000 : ℝ) * t1 * t2 ^ 4 +
      (3107683 / 512000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (14710797 / 512000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (15775047 / 512000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (2496331 / 256000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (13346011 / 2048000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (36793629 / 2048000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (9476941 / 1024000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (13612617 / 4096000 : ℝ) * t1 ^ 4 * t3 +
      (8518009 / 2048000 : ℝ) * t1 ^ 4 * t2 +
      (1341143 / 2048000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity
  · have hdiag' : (1 / 8 : ℝ) * (c - (1 / 8 : ℝ)) ≤ (3 / 8 : ℝ) * (d - (7 / 8 : ℝ)) := le_of_not_ge hdiag
    set t1 : ℝ := (8 : ℝ) - (8 : ℝ) * d
    set t2 : ℝ := -(1 / 3 : ℝ) + (8 / 3 : ℝ) * c
    set t3 : ℝ := -(20 / 3 : ℝ) - (8 / 3 : ℝ) * c + (8 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (9227187 / 32768000 : ℝ) * t3 ^ 5 +
      (12261147 / 8192000 : ℝ) * t2 * t3 ^ 4 +
      (3245079 / 1024000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (170667 / 51200 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (215223 / 128000 : ℝ) * t2 ^ 4 * t3 +
      (9087 / 32000 : ℝ) * t2 ^ 5 +
      (32356913 / 16384000 : ℝ) * t1 * t3 ^ 4 +
      (3471563 / 409600 : ℝ) * t1 * t2 * t3 ^ 3 +
      (1742253 / 128000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (1240741 / 128000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (32419 / 12800 : ℝ) * t1 * t2 ^ 4 +
      (159200131 / 32768000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (25744617 / 1638400 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (6930057 / 409600 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (3107683 / 512000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (11418871 / 2048000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (98799329 / 8192000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (13346011 / 2048000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (50222319 / 16384000 : ℝ) * t1 ^ 4 * t3 +
      (13612617 / 4096000 : ℝ) * t1 ^ 4 * t2 +
      (1341143 / 2048000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity

private theorem Qhat_Eg2_r4hi {c d : ℝ} (h2c : 1 < 2 * c) (hcut : (1 / 8 : ℝ) < d) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - (2 * c * d * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg2 (2 * d) (c + d)) := by
  set t1 : ℝ := (8 / 3 : ℝ) - (8 / 3 : ℝ) * c - (8 / 3 : ℝ) * d
  set t2 : ℝ := -(4 / 3 : ℝ) + (8 / 3 : ℝ) * c
  set t3 : ℝ := -(1 / 3 : ℝ) + (8 / 3 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (3237 / 16000 : ℝ) * t3 ^ 5 +
      (13611 / 32000 : ℝ) * t2 * t3 ^ 4 +
      (1917 / 64000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (2991 / 512000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (2326011 / 4096000 : ℝ) * t2 ^ 4 * t3 +
      (713457 / 2048000 : ℝ) * t2 ^ 5 +
      (33231 / 25600 : ℝ) * t1 * t3 ^ 4 +
      (323877 / 128000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (1767771 / 1024000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (3212043 / 2048000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (32102031 / 32768000 : ℝ) * t1 * t2 ^ 4 +
      (1337583 / 512000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (9854451 / 2048000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (31767309 / 8192000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (57266337 / 32768000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (2696001 / 1024000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (1337583 / 327680 : ℝ) * t1 ^ 3 * t2 * t3 +
      (67121379 / 32768000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (5589417 / 4096000 : ℝ) * t1 ^ 4 * t3 +
      (1007373 / 819200 : ℝ) * t1 ^ 4 * t2 +
      (2289999 / 8192000 : ℝ) * t1 ^ 5 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
  positivity

private theorem Qhat_Eg2_r4lo {c d : ℝ} (hd0 : 0 < d) (h2c : 1 < 2 * c) (hcut : d ≤ (1 / 8 : ℝ)) (hcd : c + d ≤ 1) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - ((1 / 2 : ℝ) * c * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg2 (2 * d) (c + d)) := by
  by_cases hdiag : (3 / 8 : ℝ) * d ≤ (1 / 8 : ℝ) * (c - 1 / 2)
  ·
    set t1 : ℝ := (2 : ℝ) - (2 : ℝ) * c - (2 : ℝ) * d
    set t2 : ℝ := -(1 : ℝ) + (2 : ℝ) * c - (6 : ℝ) * d
    set t3 : ℝ := (8 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (265457 / 2048000 : ℝ) * t3 ^ 5 +
      (3233423 / 4096000 : ℝ) * t2 * t3 ^ 4 +
      (1006361 / 512000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (157359 / 64000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (24457 / 16000 : ℝ) * t2 ^ 4 * t3 +
      (751 / 2000 : ℝ) * t2 ^ 5 +
      (62003 / 8192000 : ℝ) * t1 * t3 ^ 4 +
      (1443 / 128000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (13541 / 64000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (167 / 400 : ℝ) * t1 * t2 ^ 3 * t3 +
      (833 / 4000 : ℝ) * t1 * t2 ^ 4 +
      (648681 / 2048000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (154151 / 256000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (409 / 1000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (243 / 2000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (121947 / 128000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (205051 / 128000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (10943 / 16000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (22743 / 32000 : ℝ) * t1 ^ 4 * t3 +
      (20121 / 32000 : ℝ) * t1 ^ 4 * t2 +
      (2517 / 16000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity
  · have hdiag' : (1 / 8 : ℝ) * (c - 1 / 2) ≤ (3 / 8 : ℝ) * d := le_of_not_ge hdiag
    set t1 : ℝ := (1 : ℝ) - (8 : ℝ) * d
    set t2 : ℝ := -(4 / 3 : ℝ) + (8 / 3 : ℝ) * c
    set t3 : ℝ := (4 / 3 : ℝ) - (8 / 3 : ℝ) * c + (8 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (1649999 / 8192000 : ℝ) * t3 ^ 5 +
      (600973 / 819200 : ℝ) * t2 * t3 ^ 4 +
      (26545379 / 32768000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (7474337 / 32768000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (2022031 / 32768000 : ℝ) * t2 ^ 4 * t3 +
      (265457 / 2048000 : ℝ) * t2 ^ 5 +
      (3914191 / 4096000 : ℝ) * t1 * t3 ^ 4 +
      (4701607 / 1638400 : ℝ) * t1 * t2 * t3 ^ 3 +
      (5109069 / 2048000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (2035417 / 4096000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (62003 / 8192000 : ℝ) * t1 * t2 ^ 4 +
      (1864257 / 1024000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (4361847 / 1024000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (5411229 / 2048000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (648681 / 2048000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (889977 / 512000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (1452087 / 512000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (121947 / 128000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (106119 / 128000 : ℝ) * t1 ^ 4 * t3 +
      (22743 / 32000 : ℝ) * t1 ^ 4 * t2 +
      (2517 / 16000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity

private theorem Qhat_Eg2_r5lo {c d : ℝ} (hc1 : c ≤ 1) (hd0 : 0 < d) (hcut : d ≤ (1 / 8 : ℝ)) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - ((3 / 4 : ℝ) * c * (c + d)) := by
  set t1 : ℝ := (1 : ℝ) - (8 : ℝ) * d
  set t2 : ℝ := (8 : ℝ) - (8 : ℝ) * c
  set t3 : ℝ := -(8 : ℝ) + (8 : ℝ) * c + (8 : ℝ) * d
  have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
  have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
  have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
  suffices hpos : 0 ≤ (544401 / 1638400 : ℝ) * t3 ^ 5 +
      (60654861 / 32768000 : ℝ) * t2 * t3 ^ 4 +
      (16629057 / 4096000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (143971967 / 32768000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (77036067 / 32768000 : ℝ) * t2 ^ 4 * t3 +
      (2041171 / 4096000 : ℝ) * t2 ^ 5 +
      (3409047 / 2048000 : ℝ) * t1 * t3 ^ 4 +
      (15112483 / 2048000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (9900227 / 819200 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (17790983 / 2048000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (9488907 / 4096000 : ℝ) * t1 * t2 ^ 4 +
      (1734583 / 512000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (89417 / 8000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (6208951 / 512000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (2219799 / 512000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (55819 / 16000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (486539 / 64000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (16371 / 4000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (181 / 100 : ℝ) * t1 ^ 4 * t3 +
      (781 / 400 : ℝ) * t1 ^ 4 * t2 +
      (377 / 1000 : ℝ) * t1 ^ 5 by
    exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
  positivity

private theorem Qhat_Eg2_r5hi {c d : ℝ} (hc1 : c ≤ 1) (hcut : (1 / 8 : ℝ) < d) (h2d : 2 * d ≤ 1) (hcd : 1 < c + d) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - (2 * c * d * (c + d)) := by
  by_cases hdiag : (1 / 8 : ℝ) * (d - (1 / 8 : ℝ)) ≤ (3 / 8 : ℝ) * (c - (7 / 8 : ℝ))
  ·
    set t1 : ℝ := (8 : ℝ) - (8 : ℝ) * c
    set t2 : ℝ := -(20 / 3 : ℝ) + (8 : ℝ) * c - (8 / 3 : ℝ) * d
    set t3 : ℝ := -(1 / 3 : ℝ) + (8 / 3 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (4839 / 8000 : ℝ) * t3 ^ 5 +
      (45957 / 16000 : ℝ) * t2 * t3 ^ 4 +
      (742041 / 128000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (3314733 / 512000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (1949721 / 512000 : ℝ) * t2 ^ 4 * t3 +
      (1466001 / 1638400 : ℝ) * t2 ^ 5 +
      (398929 / 128000 : ℝ) * t1 * t3 ^ 4 +
      (400573 / 32000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (21060273 / 1024000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (8063353 / 512000 : ℝ) * t1 * t2 ^ 3 * t3 +
      (148462861 / 32768000 : ℝ) * t1 * t2 ^ 4 +
      (1716853 / 256000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (1385937 / 64000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (99717279 / 4096000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (37525057 / 4096000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (3096187 / 409600 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (68282069 / 4096000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (302947967 / 32768000 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (279605 / 65536 : ℝ) * t1 ^ 4 * t3 +
      (152556067 / 32768000 : ℝ) * t1 ^ 4 * t2 +
      (3833171 / 4096000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity
  · have hdiag' : (3 / 8 : ℝ) * (c - (7 / 8 : ℝ)) ≤ (1 / 8 : ℝ) * (d - (1 / 8 : ℝ)) := le_of_not_ge hdiag
    set t1 : ℝ := (4 / 3 : ℝ) - (8 / 3 : ℝ) * d
    set t2 : ℝ := -(2 : ℝ) + (2 : ℝ) * c + (2 : ℝ) * d
    set t3 : ℝ := (5 / 3 : ℝ) - (2 : ℝ) * c + (2 / 3 : ℝ) * d
    have ht1 : 0 ≤ t1 := by dsimp only [t1]; linarith
    have ht2 : 0 ≤ t2 := by dsimp only [t2]; linarith
    have ht3 : 0 ≤ t3 := by dsimp only [t3]; linarith
    suffices hpos : 0 ≤ (19241 / 16000 : ℝ) * t3 ^ 5 +
      (188041 / 32000 : ℝ) * t2 * t3 ^ 4 +
      (351869 / 32000 : ℝ) * t2 ^ 2 * t3 ^ 3 +
      (155677 / 16000 : ℝ) * t2 ^ 3 * t3 ^ 2 +
      (128053 / 32000 : ℝ) * t2 ^ 4 * t3 +
      (4839 / 8000 : ℝ) * t2 ^ 5 +
      (173633 / 32000 : ℝ) * t1 * t3 ^ 4 +
      (166423 / 8000 : ℝ) * t1 * t2 * t3 ^ 3 +
      (3631689 / 128000 : ℝ) * t1 * t2 ^ 2 * t3 ^ 2 +
      (51349 / 3200 : ℝ) * t1 * t2 ^ 3 * t3 +
      (398929 / 128000 : ℝ) * t1 * t2 ^ 4 +
      (616643 / 64000 : ℝ) * t1 ^ 2 * t3 ^ 3 +
      (6966327 / 256000 : ℝ) * t1 ^ 2 * t2 * t3 ^ 2 +
      (12393939 / 512000 : ℝ) * t1 ^ 2 * t2 ^ 2 * t3 +
      (1716853 / 256000 : ℝ) * t1 ^ 2 * t2 ^ 3 +
      (4524169 / 512000 : ℝ) * t1 ^ 3 * t3 ^ 2 +
      (4275029 / 256000 : ℝ) * t1 ^ 3 * t2 * t3 +
      (3096187 / 409600 : ℝ) * t1 ^ 3 * t2 ^ 2 +
      (17860699 / 4096000 : ℝ) * t1 ^ 4 * t3 +
      (279605 / 65536 : ℝ) * t1 ^ 4 * t2 +
      (3833171 / 4096000 : ℝ) * t1 ^ 5 by
      exact hpos.trans_eq (by dsimp only [t1, t2, t3]; unfold Qhat_Eg2; ring)
    positivity

private theorem Qhat_Eg2_r6 {c d : ℝ} (hc1 : c ≤ 1) (hd1 : d ≤ 1) (h2c : 1 < 2 * c) (h2d : 1 < 2 * d) :
    0 ≤ 2 * (c + d) * Qhat_Eg2 c d - (2 * c * d * (c + d)) := by
  set u : ℝ := (2 : ℝ) * c - (1 : ℝ)
  set up : ℝ := (2 : ℝ) - (2 : ℝ) * c
  set v : ℝ := (2 : ℝ) * d - (1 : ℝ)
  set vp : ℝ := (2 : ℝ) - (2 : ℝ) * d
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hup : 0 ≤ up := by dsimp only [up]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hvp : 0 ≤ vp := by dsimp only [vp]; linarith
  suffices hpos : 0 ≤ (19241 / 16000 : ℝ) * up ^ 5 * vp ^ 5 +
      (213077 / 32000 : ℝ) * up ^ 5 * v * vp ^ 4 +
      (464693 / 32000 : ℝ) * up ^ 5 * v ^ 2 * vp ^ 3 +
      (476733 / 32000 : ℝ) * up ^ 5 * v ^ 3 * vp ^ 2 +
      (99967 / 16000 : ℝ) * up ^ 5 * v ^ 4 * vp +
      (9111 / 32000 : ℝ) * up ^ 5 * v ^ 5 +
      (188041 / 32000 : ℝ) * u * up ^ 4 * vp ^ 5 +
      (513871 / 16000 : ℝ) * u * up ^ 4 * v * vp ^ 4 +
      (1113743 / 16000 : ℝ) * u * up ^ 4 * v ^ 2 * vp ^ 3 +
      (35599 / 500 : ℝ) * u * up ^ 4 * v ^ 3 * vp ^ 2 +
      (945989 / 32000 : ℝ) * u * up ^ 4 * v ^ 4 * vp +
      (17249 / 16000 : ℝ) * u * up ^ 4 * v ^ 5 +
      (351869 / 32000 : ℝ) * u ^ 2 * up ^ 3 * vp ^ 5 +
      (1901583 / 32000 : ℝ) * u ^ 2 * up ^ 3 * v * vp ^ 4 +
      (4114301 / 32000 : ℝ) * u ^ 2 * up ^ 3 * v ^ 2 * vp ^ 3 +
      (4219779 / 32000 : ℝ) * u ^ 2 * up ^ 3 * v ^ 3 * vp ^ 2 +
      (4353 / 80 : ℝ) * u ^ 2 * up ^ 3 * v ^ 4 * vp +
      (1379 / 1000 : ℝ) * u ^ 2 * up ^ 3 * v ^ 5 +
      (155677 / 16000 : ℝ) * u ^ 3 * up ^ 2 * vp ^ 5 +
      (833633 / 16000 : ℝ) * u ^ 3 * up ^ 2 * v * vp ^ 4 +
      (362717 / 3200 : ℝ) * u ^ 3 * up ^ 2 * v ^ 2 * vp ^ 3 +
      (1882973 / 16000 : ℝ) * u ^ 3 * up ^ 2 * v ^ 3 * vp ^ 2 +
      (194471 / 4000 : ℝ) * u ^ 3 * up ^ 2 * v ^ 4 * vp +
      (3 / 5 : ℝ) * u ^ 3 * up ^ 2 * v ^ 5 +
      (128053 / 32000 : ℝ) * u ^ 4 * up * vp ^ 5 +
      (681881 / 32000 : ℝ) * u ^ 4 * up * v * vp ^ 4 +
      (377999 / 8000 : ℝ) * u ^ 4 * up * v ^ 2 * vp ^ 3 +
      (404341 / 8000 : ℝ) * u ^ 4 * up * v ^ 3 * vp ^ 2 +
      (85039 / 4000 : ℝ) * u ^ 4 * up * v ^ 4 * vp +
      (11 / 2000 : ℝ) * u ^ 4 * up * v ^ 5 +
      (4839 / 8000 : ℝ) * u ^ 5 * vp ^ 5 +
      (25817 / 8000 : ℝ) * u ^ 5 * v * vp ^ 4 +
      (59951 / 8000 : ℝ) * u ^ 5 * v ^ 2 * vp ^ 3 +
      (34133 / 4000 : ℝ) * u ^ 5 * v ^ 3 * vp ^ 2 +
      (7589 / 2000 : ℝ) * u ^ 5 * v ^ 4 * vp +
      (1 / 500 : ℝ) * u ^ 5 * v ^ 5 by
    exact hpos.trans_eq (by dsimp only [u, up, v, vp]; unfold Qhat_Eg2; ring)
  positivity

theorem VcEg2_step (X C D : ℝ) (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    VcEg 2 Qhat_Eg2 X (2 * C) D + VcEg 2 Qhat_Eg2 X (2 * C) (C + D) + VcEg 2 Qhat_Eg2 X (2 * D) (C + D) ≤
      X ^ 2 * Qhat_Eg2 (C / X) (D / X) / (C * D) := by
  have hX : 0 < X := by linarith
  set c : ℝ := C / X
  set d : ℝ := D / X
  have hc0 : 0 < c := div_pos hC hX
  have hd0 : 0 < d := div_pos hD hX
  have hc1 : c ≤ 1 := (div_le_one hX).mpr hCX
  have hd1 : d ≤ 1 := (div_le_one hX).mpr hDX
  have hCeq : C = c * X := by dsimp only [c]; field_simp
  have hDeq : D = d * X := by dsimp only [d]; field_simp
  have h2C : (2 * C) / X = 2 * c := by dsimp only [c]; ring
  have h2D : (2 * D) / X = 2 * d := by dsimp only [d]; ring
  have hCD : (C + D) / X = c + d := by dsimp only [c, d]; ring
  have hDdiv : D / X = d := rfl
  have hden : 0 < 2 * c * d * (c + d) := by positivity
  unfold VcEg
  rw [h2C, h2D, hCD, hDdiv]
  have hle_c2 : (2 * C ≤ X) ↔ (2 * c ≤ 1) := by rw [hCeq]; constructor <;> intro h <;> nlinarith
  have hle_d2 : (2 * D ≤ X) ↔ (2 * d ≤ 1) := by rw [hDeq]; constructor <;> intro h <;> nlinarith
  have hle_cd : (C + D ≤ X) ↔ (c + d ≤ 1) := by rw [hCeq, hDeq]; constructor <;> intro h <;> nlinarith
  have hle_D : D ≤ X := hDX
  simp only [hle_D, if_true, hle_c2, hle_d2, hle_cd]
  by_cases h2c : 2 * c ≤ 1 <;> by_cases h2d : 2 * d ≤ 1
  · have hcd : c + d ≤ 1 := by linarith
    simp only [h2c, h2d, hcd, if_true]
    have hkey := Qhat_Eg2_r1 hc0 hd0 h2c h2d
    rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg2 (2 * c) d / (2 * (c * X) * (d * X)) +
        X ^ 2 * Qhat_Eg2 (2 * c) (c + d) / (2 * (c * X) * (c * X + d * X)) +
        X ^ 2 * Qhat_Eg2 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
        ((c + d) * Qhat_Eg2 (2 * c) d + d * Qhat_Eg2 (2 * c) (c + d) + c * Qhat_Eg2 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
      show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2d' : 1 < 2 * d := lt_of_not_ge h2d
    by_cases hcd : c + d ≤ 1
    · have hnotA : ¬ ((2 : ℝ) ^ (2 + 1) * (C + D) ≤ X) := by rw [hCeq, hDeq]; norm_num at *; nlinarith
      simp only [h2c, h2d, hcd, hnotA, if_true, if_false]
      have hkey := Qhat_Eg2_r2 hc0 hd0 h2c h2d' hcd
      rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg2 (2 * c) d / (2 * (c * X) * (d * X)) +
          X ^ 2 * Qhat_Eg2 (2 * c) (c + d) / (2 * (c * X) * (c * X + d * X)) + 1 =
          ((c + d) * Qhat_Eg2 (2 * c) d + d * Qhat_Eg2 (2 * c) (c + d) + 2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
        show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    · have hcd' : 1 < c + d := lt_of_not_ge hcd
      have hB_iff : ((2 : ℝ) ^ 2 * (2 * C) ≤ X) ↔ (c ≤ (1 / 8 : ℝ)) := by rw [hCeq]; norm_num; constructor <;> intro h <;> nlinarith
      by_cases hcut : c ≤ (1 / 8 : ℝ)
      · have hB : (2 : ℝ) ^ 2 * (2 * C) ≤ X := hB_iff.mpr hcut
        simp only [h2c, h2d, hcd, hB, if_true, if_false, add_zero]
        have hkey := Qhat_Eg2_r3a hc0 hd1 hcut hcd'
        rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg2 (2 * c) d / (2 * (c * X) * (d * X)) +
            X / ((2 : ℝ) ^ 2 * (2 * (c * X))) =
            ((c + d) * Qhat_Eg2 (2 * c) d + (1 / 4 : ℝ) * d * (c + d)) / (2 * c * d * (c + d)) by field_simp; ring,
          show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      · have hB : ¬ ((2 : ℝ) ^ 2 * (2 * C) ≤ X) := by rwa [hB_iff]
        simp only [h2c, h2d, hcd, hB, if_true, if_false, add_zero]
        have hkey := Qhat_Eg2_r3d hd1 (lt_of_not_ge hcut) h2c hcd'
        rw [hCeq, hDeq]; rw [show X ^ 2 * Qhat_Eg2 (2 * c) d / (2 * (c * X) * (d * X)) =
            ((c + d) * Qhat_Eg2 (2 * c) d) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2c' : 1 < 2 * c := lt_of_not_ge h2c
    by_cases hcd : c + d ≤ 1
    · have hnotA2 : ¬ ((2 : ℝ) ^ (2 + 1) * (C + D) ≤ X) := by rw [hCeq, hDeq]; norm_num at *; nlinarith
      have hA1_iff : ((2 : ℝ) ^ (2 + 1) * D ≤ X) ↔ (d ≤ (1 / 8 : ℝ)) := by rw [hDeq]; norm_num; constructor <;> intro h <;> nlinarith
      by_cases hcut : d ≤ (1 / 8 : ℝ)
      · have hA1 : (2 : ℝ) ^ (2 + 1) * D ≤ X := hA1_iff.mpr hcut
        simp only [h2c, h2d, hcd, hA1, hnotA2, if_true, if_false]
        have hkey := Qhat_Eg2_r4lo hd0 h2c' hcut hcd
        rw [hCeq, hDeq]; rw [show X / ((2 : ℝ) ^ 2 * (d * X)) + 1 +
            X ^ 2 * Qhat_Eg2 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
            ((1 / 2 : ℝ) * c * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg2 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      · have hA1 : ¬ ((2 : ℝ) ^ (2 + 1) * D ≤ X) := by rwa [hA1_iff]
        simp only [h2c, h2d, hcd, hA1, hnotA2, if_true, if_false]
        have hkey := Qhat_Eg2_r4hi h2c' (lt_of_not_ge hcut) hcd
        rw [hCeq, hDeq]; rw [show (1 : ℝ) + 1 +
            X ^ 2 * Qhat_Eg2 (2 * d) (c + d) / (2 * (d * X) * (c * X + d * X)) =
            (2 * c * d * (c + d) + 2 * c * d * (c + d) + c * Qhat_Eg2 (2 * d) (c + d)) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
    · have hcd' : 1 < c + d := lt_of_not_ge hcd
      have hA1_iff : ((2 : ℝ) ^ (2 + 1) * D ≤ X) ↔ (d ≤ (1 / 8 : ℝ)) := by rw [hDeq]; norm_num; constructor <;> intro h <;> nlinarith
      have hB1_iff : ((2 : ℝ) ^ 2 * (2 * D) ≤ X) ↔ (d ≤ (1 / 8 : ℝ)) := by rw [hDeq]; norm_num; constructor <;> intro h <;> nlinarith
      by_cases hcut : d ≤ (1 / 8 : ℝ)
      · have hA1 : (2 : ℝ) ^ (2 + 1) * D ≤ X := hA1_iff.mpr hcut
        have hB1 : (2 : ℝ) ^ 2 * (2 * D) ≤ X := hB1_iff.mpr hcut
        simp only [h2c, h2d, hcd, hA1, hB1, if_true, if_false, add_zero]
        have hkey := Qhat_Eg2_r5lo hc1 hd0 hcut hcd'
        rw [hCeq, hDeq]; rw [show X / ((2 : ℝ) ^ 2 * (d * X)) + X / ((2 : ℝ) ^ 2 * (2 * (d * X))) =
            ((3 / 4 : ℝ) * c * (c + d)) / (2 * c * d * (c + d)) by field_simp; ring,
          show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      · have hA1 : ¬ ((2 : ℝ) ^ (2 + 1) * D ≤ X) := by rwa [hA1_iff]
        have hB1 : ¬ ((2 : ℝ) ^ 2 * (2 * D) ≤ X) := by rwa [hB1_iff]
        simp only [h2c, h2d, hcd, hA1, hB1, if_true, if_false, add_zero]
        have hkey := Qhat_Eg2_r5hi hc1 (lt_of_not_ge hcut) h2d hcd'
        rw [hCeq, hDeq]; rw [show (1 : ℝ) =
            (2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
          show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
  · have h2c' : 1 < 2 * c := lt_of_not_ge h2c
    have h2d' : 1 < 2 * d := lt_of_not_ge h2d
    have hcd : ¬ (c + d ≤ 1) := by linarith
    have hnotA : ¬ ((2 : ℝ) ^ (2 + 1) * D ≤ X) := by rw [hDeq]; norm_num at *; nlinarith
    simp only [h2c, h2d, hcd, hnotA, if_true, if_false, add_zero]
    have hkey := Qhat_Eg2_r6 hc1 hd1 h2c' h2d'
    rw [hCeq, hDeq]; rw [show (1 : ℝ) = (2 * c * d * (c + d)) / (2 * c * d * (c + d)) by field_simp,
      show X ^ 2 * Qhat_Eg2 c d / (c * X * (d * X)) = (2 * (c + d) * Qhat_Eg2 c d) / (2 * c * d * (c + d)) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hden.le



theorem cntMinEg0_21 (X : ℝ) (hX : 2 ≤ X) (n : Nat) :
    cntMinEg X 0 n 2 1 ≤ (1501 / 2000 : ℝ) * X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have h := cntMinEg_le_VcEg 0 Qhat_Eg0 (fun _ _ hc hd hc1 hd1 => Qhat_Eg0_ge_cd hc hd hc1 hd1)
    VcEg0_step X hX0 n 2 1 (by decide) (by decide)
  rw [add_zero] at h
  unfold VcEg at h
  have h2X : ((2 : Nat) : ℝ) ≤ X := by push_cast; linarith
  have h1X : ((1 : Nat) : ℝ) ≤ X := by push_cast; linarith
  rw [if_pos h2X, if_pos h1X] at h
  push_cast at h
  have hK := Qhat_Eg0_le_K (t := 1 / X) (by positivity) (by rw [div_le_iff₀ hX0]; linarith)
  have h2t : 2 * (1 / X) = 2 / X := by ring
  rw [h2t] at hK
  refine h.trans ?_
  have heq : X ^ 2 * Qhat_Eg0 (2 / X) (1 / X) / (2 * 1) = (Qhat_Eg0 (2 / X) (1 / X) / 2) * X ^ 2 := by ring
  rw [heq]; nlinarith [sq_nonneg X]

theorem cntMinEg1_21 (X : ℝ) (hX : 2 ≤ X) (n : Nat) (hn : 1 ≤ n) :
    cntMinEg X 1 n 2 1 ≤ (901 / 2000 : ℝ) * X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have h := cntMinEg_le_VcEg 1 Qhat_Eg1 (fun _ _ hc hd hc1 hd1 => Qhat_Eg1_ge_cd hc hd hc1 hd1)
    VcEg1_step X hX0 (n - 1) 2 1 (by decide) (by decide)
  rw [Nat.sub_add_cancel hn] at h
  unfold VcEg at h
  have h2X : ((2 : Nat) : ℝ) ≤ X := by push_cast; linarith
  have h1X : ((1 : Nat) : ℝ) ≤ X := by push_cast; linarith
  rw [if_pos h2X, if_pos h1X] at h
  push_cast at h
  have hK := Qhat_Eg1_le_K (t := 1 / X) (by positivity) (by rw [div_le_iff₀ hX0]; linarith)
  have h2t : 2 * (1 / X) = 2 / X := by ring
  rw [h2t] at hK
  refine h.trans ?_
  have heq : X ^ 2 * Qhat_Eg1 (2 / X) (1 / X) / (2 * 1) = (Qhat_Eg1 (2 / X) (1 / X) / 2) * X ^ 2 := by ring
  rw [heq]; nlinarith [sq_nonneg X]

theorem cntMinEg2_21 (X : ℝ) (hX : 2 ≤ X) (n : Nat) (hn : 2 ≤ n) :
    cntMinEg X 2 n 2 1 ≤ (788 / 2000 : ℝ) * X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have h := cntMinEg_le_VcEg 2 Qhat_Eg2 (fun _ _ hc hd hc1 hd1 => Qhat_Eg2_ge_cd hc hd hc1 hd1)
    VcEg2_step X hX0 (n - 2) 2 1 (by decide) (by decide)
  rw [Nat.sub_add_cancel hn] at h
  unfold VcEg at h
  have h2X : ((2 : Nat) : ℝ) ≤ X := by push_cast; linarith
  have h1X : ((1 : Nat) : ℝ) ≤ X := by push_cast; linarith
  rw [if_pos h2X, if_pos h1X] at h
  push_cast at h
  have hK := Qhat_Eg2_le_K (t := 1 / X) (by positivity) (by rw [div_le_iff₀ hX0]; linarith)
  have h2t : 2 * (1 / X) = 2 / X := by ring
  rw [h2t] at hK
  refine h.trans ?_
  have heq : X ^ 2 * Qhat_Eg2 (2 / X) (1 / X) / (2 * 1) = (Qhat_Eg2 (2 / X) (1 / X) / 2) * X ^ 2 := by ring
  rw [heq]; nlinarith [sq_nonneg X]

def cntMinEgNum (g : Nat) : Nat :=
  if g = 0 then 1501 else if g = 1 then 901 else 788

theorem cntMinEg_21_all (X : ℝ) (hX : 2 ≤ X) (g n : Nat) (hg : g ≤ n) :
    cntMinEg X g n 2 1 ≤ ((cntMinEgNum g : ℝ) / 2000) * X ^ 2 := by
  unfold cntMinEgNum
  by_cases h0 : g = 0
  · subst h0; simp only [↓reduceIte, Nat.cast_ofNat]; exact cntMinEg0_21 X hX n
  · by_cases h1 : g = 1
    · subst h1; simp only [OfNat.one_ne_ofNat, ↓reduceIte, Nat.cast_ofNat]; exact cntMinEg1_21 X hX n (by omega)
    · simp only [h0, h1, ↓reduceIte, Nat.cast_ofNat]
      exact (cntMinEg_mono (by omega : 2 ≤ g) X n 2 1).trans (cntMinEg2_21 X hX n (by omega))

theorem badDrop_k0_zero_bound_G4_R9 (i d t g : Nat) (hi1 : 1 ≤ i) (hd : d ≤ 255) (hg : g + 1 ≤ i) (hd1 : 1 ≤ d) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) +
      (if i + d + t ≤ 255 then 0 else ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) := by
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
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0D1 := (Finset.mem_filter.mp hx0).1
        have hx0S0 := (Finset.mem_filter.mp hx0D1).1
        have hc1_0 : c1Pred x0 := (Finset.mem_filter.mp hx0D1).2
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
        have hsE : eSuf g γ := by rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
        rw [if_pos hsE]
        obtain ⟨hmin, _⟩ := hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0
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
          have hCDR : (2 : ℝ) ^ t * (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) ≤ (ECDSAAdd.p : ℝ) := by exact_mod_cast hCD_le
          have hp1 : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
          have hp2 : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
          have h2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ t) * ((ECDSAAdd.p : ℝ) / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by
            rw [div_mul_div_comm, one_mul, one_le_div (by positivity)]; exact hCDR
          have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ t)
          dsimp only [fac]; push_cast
          have h4 : (1 + 1 / (2 : ℝ) ^ t) * (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) =
              (2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ) +
                1 / (2 : ℝ) ^ t * ((2 : ℝ) ^ 256 / ((runF (2, 1) γ).1 * (runF (2, 1) γ).2 : ℝ)) := by ring
          rw [h4]; linarith
        have hfm : fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 =
            1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) := by unfold fMinInv; rw [if_pos hmin]
        rw [hfm]; exact ((Nat.cast_le.mpr hcF).trans hdiv).trans_eq (by ring)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2; split_ifs <;> positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
    rw [list_sum_mul_left] at h1
    have hbox := sum_fMinInv_suffix_box_G4 ((2 : ℝ) ^ d) (i - 1) g (2 * d) 2 1 (by omega) (by norm_num) (by norm_num)
      (by have h21 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1; push_cast; linarith)
      (by push_cast; exact one_le_pow₀ (by norm_num))
      (by rw [← pow_mul, mul_comm d 2]; push_cast; have := pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * d); nlinarith)
    refine (h1.trans (mul_le_mul_of_nonneg_left hbox (by positivity))).trans_eq ?_
    rw [sqrt_two_pow_eq d]; simp only [Nat.cast_ofNat, Nat.cast_one, one_div_pow]; ring
  have hD2 : (D2.card : ℝ) ≤ (if i + d + t ≤ 255 then 0 else ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) := by
    split_ifs with h255
    · have hempty : D2 = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have hxS0 := (Finset.mem_filter.mp hx).1
        have hnc1 : ¬ c1Pred x := (Finset.mem_filter.mp hx).2
        have hprod := (hgeom (f1 x) (traceKinds_length _ _) x hxS0 rfl).2
        have hle255 : 2 ^ t * 2 ^ (i + d) ≤ 2 ^ 255 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        apply hnc1; dsimp only [c1Pred]; rw [(htr_fact x hxS0).1]
        change 2 ^ t * ((runF (2, 1) (f1 x)).1 * (runF (2, 1) (f1 x)).2) ≤ ECDSAAdd.p
        exact (Nat.mul_le_mul_left (2 ^ t) hprod).trans (hle255.trans p_gt_255.le)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    · have hfib := card_le_list_sum_fiber D2 (pathsOf allKinds (i - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
      have hper : ∀ γ ∈ pathsOf allKinds (i - 1),
          ((D2.filter (fun x => f1 x = γ)).card : ℝ) ≤
            (2 : ℝ) ^ t * (if eSuf g γ ∧ min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
        intro γ hγ
        set F := D2.filter (fun x => f1 x = γ)
        have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
        by_cases hne : F.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0D2 := (Finset.mem_filter.mp hx0).1
          have hx0S0 := (Finset.mem_filter.mp hx0D2).1
          have hnc1 : ¬ c1Pred x0 := (Finset.mem_filter.mp hx0D2).2
          have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
          have hsE : eSuf g γ := by rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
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
          have hleF : F.card ≤ 2 ^ t := by omega
          have hc1 : (F.card : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast hleF
          rw [if_pos ⟨hsE, hmin⟩, mul_one]; exact hc1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; split_ifs <;> positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
      rw [list_sum_mul_left] at h1
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1)
      have hc := cntMinEg_21_all ((2 : ℝ) ^ d) h2le g (i - 1) (by omega)
      unfold cntMinEg at hc
      have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      rw [h2d] at hc
      exact (h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring)
  exact hsplit.trans (add_le_add hD1 hD2)

theorem badDrop_k0_zero_bound_u_G4_R9 (i d g : Nat) (hi1 : 1 ≤ i) (hd : d ≤ 255) (hg : g + 1 ≤ i) (hd1 : 1 ≤ d) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g) +
      ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ (2 * d) := by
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
        (if eSuf g γ ∧ min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by
    intro γ hγ
    set F := S0.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0S0 := (Finset.mem_filter.mp hx0).1
      have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
      have hsE : eSuf g γ := by rw [← hfx0]; exact eSuf_of_sufE x0 i g 1 (by omega) (Finset.mem_filter.mp hx0S0).2.2.2
      have hmin := hgeom γ (mem_pathsOf.mp hγ).1 x0 hx0S0 hfx0
      rw [if_pos hsE, if_pos ⟨hsE, hmin⟩]
      have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
      have hcF := forward_prefix_fiber_card F
        (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
        i (.O1 :: γ)
        (fun x hx => by have hxS0 := (Finset.mem_filter.mp hx).1; have htf := htr_fact x hxS0; exact ⟨by rw [htf.1, (Finset.mem_filter.mp hx).2], htf.2⟩)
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
      rw [hfm]; exact ((Nat.cast_le.mpr hcF).trans hdiv).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := fMinInv_nonneg ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2
      have hnn1 : (0 : ℝ) ≤ (2 : ℝ) ^ 256 * (if eSuf g γ then fMinInv ((2 : ℝ) ^ d) (runF (2, 1) γ).1 (runF (2, 1) γ).2 else 0) := by split_ifs <;> positivity
      have hnn2 : (0 : ℝ) ≤ (if eSuf g γ ∧ min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0) := by split_ifs <;> positivity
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
  have ht2 : ((pathsOf allKinds (i - 1)).map (fun γ => if eSuf g γ ∧ min ((runF (2, 1) γ).1 : ℝ) ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ d then (1 : ℝ) else 0)).sum ≤
      ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ (2 * d) := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd1)
    have hc := cntMinEg_21_all ((2 : ℝ) ^ d) h2le g (i - 1) (by omega)
    unfold cntMinEg at hc
    have h2d : ((2 : ℝ) ^ d) ^ 2 = (2 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
    rw [h2d] at hc; exact hc
  exact h1.trans (add_le_add ht1 ht2)

def evalBadDropStepK0ZeroT1_G4_R9 (i d t g : Nat) : DyadicHi :=
  let c : DyadicHi := d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩
  let k := min (i - 1 - g) (2 * d)
  let d1 := ((c.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))
  let d2 := if i + d + t ≤ 255 then DyadicHi.zero else
    (DyadicHi.ofRat (cntMinEgNum g) 2000).shift ((2 * d : Int) - 256 + (t : Int))
  d1.add d2

def evalBadDropStepK0ZeroU1_G4_R9 (i d g : Nat) : DyadicHi :=
  let k := min (i - 1 - g) (2 * d)
  let d1 := ((d_psiG4_21.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))
  let d2 := (DyadicHi.ofRat (cntMinEgNum g) 2000).shift ((2 * d : Int) - 256)
  d1.add d2

def evalBadDropStepK0ZeroG4_R9 (S : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  let g := dropGap S pw i d
  let dd := max d 1
  let u := evalBadDropStepK0ZeroU1_G4_R9 i dd g
  if i + dd ≤ 255 then
    let sp := evalBadDropStepK0ZeroT1_G4_R9 i dd (min 32 (255 - (i + dd))) g
    if DyadicHi.le u sp then u else sp
  else u

theorem evalBadDropStepK0ZeroT1_G4_R9_sound (i d t g : Nat) (hi1 : 1 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : g + 1 ≤ i) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤ (evalBadDropStepK0ZeroT1_G4_R9 i d t g).toReal * (2 : ℝ) ^ 256 := by
  have hb := badDrop_k0_zero_bound_G4_R9 i d t g hi1 hd hg hd1
  have hmu0 : 0 < muG4_R9 := by unfold muG4_R9; norm_num
  have hpsi_le : psiG4 2 1 ≤ d_psiG4_21.toReal := psiG4_21_le.trans (DyadicHi.ofRat_sound 689137 1000000 (by decide))
  have hph : Real.sqrt 2 ^ d ≤ (d_powHalfHi d).toReal := (sqrt_two_pow_le_powHalfHi d).trans (d_powHalfHi_sound d)
  have hmuD : muG4_R9 ≤ d_muG4_R9.toReal := (le_of_eq (by unfold muG4_R9; norm_num)).trans (DyadicHi.ofRat_sound 50917 100000 (by decide))
  set k := min (i - 1 - g) (2 * d)
  have hp : muG4_R9 ^ k ≤ (d_muG4_R9.pow k).toReal := (pow_le_pow_left₀ hmu0.le hmuD k).trans (DyadicHi.pow_sound _ k (by omega))
  have hfac_eq : (1 + 1 / (2 : ℝ) ^ t) = (⟨2 ^ t + 1, -(t : Int)⟩ : DyadicHi).toReal := by
    unfold DyadicHi.toReal; push_cast; rw [zpow_neg, zpow_natCast]; field_simp
  have hc : psiG4 2 1 * (1 + 1 / (2 : ℝ) ^ t) ≤ (d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩).toReal := by
    rw [hfac_eq]; exact (mul_le_mul_of_nonneg_right hpsi_le (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h1 := (mul_le_mul hc hph (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have hrew : (1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g =
      (psiG4 2 1 * (1 + 1 / (2 : ℝ) ^ t) * Real.sqrt 2 ^ d * muG4_R9 ^ k) *
        (2 : ℝ) ^ ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)) := by
    unfold phM; dsimp only [k]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, zpow_natCast, one_div_pow]; field_simp
  have hd1' : (1 + 1 / (2 : ℝ) ^ t) * ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g ≤
      ((((d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩).mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift
        ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))).toReal := by
    rw [hrew]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hd2 : (if i + d + t ≤ 255 then (0 : ℝ) else ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d)) ≤
      (if i + d + t ≤ 255 then DyadicHi.zero else (DyadicHi.ofRat (cntMinEgNum g) 2000).shift ((2 * d : Int) - 256 + (t : Int))).toReal * (2 : ℝ) ^ 256 := by
    split_ifs
    · simp [DyadicHi.toReal_zero]
    · have hn := DyadicHi.ofRat_sound (cntMinEgNum g) 2000 (by decide)
      have hrew2 : ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ t * (2 : ℝ) ^ (2 * d) =
          (((cntMinEgNum g : Nat) : ℝ) / ((2000 : Nat) : ℝ)) * (2 : ℝ) ^ ((2 * d : Int) - 256 + (t : Int)) * (2 : ℝ) ^ 256 := by
        have he : ((2 * d : Int) - 256 + (t : Int)) = ((2 * d + t : Nat) : Int) - ((256 : Nat) : Int) := by push_cast; omega
        rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; push_cast; field_simp; ring
      rw [hrew2]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn (by positivity)).trans (DyadicHi.shift_sound _ _)) (by positivity)
  have htot := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hd1' (by positivity)) hd2)
  have hsum := DyadicHi.add_sound
    ((((d_psiG4_21.mul ⟨2 ^ t + 1, -(t : Int)⟩).mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift
      ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)))
    (if i + d + t ≤ 255 then DyadicHi.zero else (DyadicHi.ofRat (cntMinEgNum g) 2000).shift ((2 * d : Int) - 256 + (t : Int)))
  have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  unfold evalBadDropStepK0ZeroT1_G4_R9; dsimp only [k] at htot hmul ⊢; linarith

theorem evalBadDropStepK0ZeroU1_G4_R9_sound (i d g : Nat) (hi1 : 1 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) (hd1 : 1 ≤ d)
    (hg : g + 1 ≤ i) :
    ((BadDrop_k0 i d g 0).card : ℝ) ≤ (evalBadDropStepK0ZeroU1_G4_R9 i d g).toReal * (2 : ℝ) ^ 256 := by
  have hb := badDrop_k0_zero_bound_u_G4_R9 i d g hi1 hd hg hd1
  have hmu0 : 0 < muG4_R9 := by unfold muG4_R9; norm_num
  have hpsi_le : psiG4 2 1 ≤ d_psiG4_21.toReal := psiG4_21_le.trans (DyadicHi.ofRat_sound 689137 1000000 (by decide))
  have hph : Real.sqrt 2 ^ d ≤ (d_powHalfHi d).toReal := (sqrt_two_pow_le_powHalfHi d).trans (d_powHalfHi_sound d)
  have hmuD : muG4_R9 ≤ d_muG4_R9.toReal := (le_of_eq (by unfold muG4_R9; norm_num)).trans (DyadicHi.ofRat_sound 50917 100000 (by decide))
  set k := min (i - 1 - g) (2 * d)
  have hp : muG4_R9 ^ k ≤ (d_muG4_R9.pow k).toReal := (pow_le_pow_left₀ hmu0.le hmuD k).trans (DyadicHi.pow_sound _ k (by omega))
  have h1 := (mul_le_mul hpsi_le hph (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have hrew : ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g =
      (psiG4 2 1 * Real.sqrt 2 ^ d * muG4_R9 ^ k) * (2 : ℝ) ^ ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)) := by
    unfold phM; dsimp only [k]
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, zpow_natCast, one_div_pow]; field_simp
  have hd1' : ((2 : ℝ) ^ d * Real.sqrt 2 ^ d) * psiG4 2 1 * phM muG4_R9 (2 * d) (i - 1 - g) / (2 : ℝ) ^ g ≤
      (((d_psiG4_21.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int))).toReal := by
    rw [hrew]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hd2 : ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ (2 * d) ≤
      ((DyadicHi.ofRat (cntMinEgNum g) 2000).shift ((2 * d : Int) - 256)).toReal * (2 : ℝ) ^ 256 := by
    have hn := DyadicHi.ofRat_sound (cntMinEgNum g) 2000 (by decide)
    have hrew2 : ((cntMinEgNum g : ℝ) / 2000) * (2 : ℝ) ^ (2 * d) =
        (((cntMinEgNum g : Nat) : ℝ) / ((2000 : Nat) : ℝ)) * (2 : ℝ) ^ ((2 * d : Int) - 256) * (2 : ℝ) ^ 256 := by
      have he : ((2 * d : Int) - 256) = ((2 * d : Nat) : Int) - ((256 : Nat) : Int) := by push_cast; omega
      rw [he, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]; push_cast; field_simp
    rw [hrew2]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn (by positivity)).trans (DyadicHi.shift_sound _ _)) (by positivity)
  have htot := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hd1' (by positivity)) hd2)
  have hsum := DyadicHi.add_sound
    (((d_psiG4_21.mul (d_powHalfHi d)).mul (d_muG4_R9.pow k)).shift ((d : Int) - (g : Int) - ((i - 1 - g - k : Nat) : Int)))
    ((DyadicHi.ofRat (cntMinEgNum g) 2000).shift ((2 * d : Int) - 256))
  have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  unfold evalBadDropStepK0ZeroU1_G4_R9; dsimp only [k] at htot hmul ⊢; linarith

theorem evalBadDropStepK0ZeroG4_R9_sound (S : Nat) (pw : Nat → Nat) (i d : Nat) (hi2 : 2 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) :
    ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) ≤ (evalBadDropStepK0ZeroG4_R9 S pw i d).toReal * (2 : ℝ) ^ 256 := by
  have hspec := dropGap_spec S pw i d
  have hg : dropGap S pw i d + 1 ≤ i := by
    rcases hspec with h0 | h
    · rw [h0]; omega
    · have := h.2.1; omega
  have hsub := badDrop_k0_zero_mono (i := i) (g := dropGap S pw i d) (le_max_left d 1)
  have hc : ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) ≤
      ((BadDrop_k0 i (max d 1) (dropGap S pw i d) 0).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  unfold evalBadDropStepK0ZeroG4_R9; dsimp only
  split_ifs
  · exact hc.trans (evalBadDropStepK0ZeroU1_G4_R9_sound i (max d 1) _ (by omega) hi_lt (by omega) (by omega) hg)
  · exact hc.trans (evalBadDropStepK0ZeroT1_G4_R9_sound i (max d 1) _ _ (by omega) hi_lt (by omega) (by omega) hg)
  · exact hc.trans (evalBadDropStepK0ZeroU1_G4_R9_sound i (max d 1) _ (by omega) hi_lt (by omega) (by omega) hg)

/-! #### Combined Round 9 Step & Range Evaluators (`evalBadDropRangeK0ZeroR9`) -/

def evalBadDropStepK0ZeroR9 (S m : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  let g4 := evalBadDropStepK0ZeroG4_R9 S pw i d
  if 1 + m < i ∧ d ≤ 236 then
    dyMin g4 (evalBadDropTailStepR9 m i d)
  else g4

theorem evalBadDropStepK0ZeroR9_sound (S m : Nat) (pw : Nat → Nat) (i d : Nat)
    (hi : 2 ≤ i) (hiS : i ≤ 512) (hd : d ≤ 255) :
    (if 1 + m < i then ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ)
     else ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ)) ≤
      (evalBadDropStepK0ZeroR9 S m pw i d).toReal * (2 : ℝ) ^ 256 := by
  have holdG4 := evalBadDropStepK0ZeroG4_R9_sound S pw i d hi (by omega) hd
  have hsdiff : ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ) ≤
      ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hdy : ∀ {x : ℝ} {a b : DyadicHi}, x ≤ a.toReal * (2 : ℝ) ^ 256 → x ≤ b.toReal * (2 : ℝ) ^ 256 →
      x ≤ (dyMin a b).toReal * (2 : ℝ) ^ 256 := fun ha hb => by unfold dyMin; split_ifs <;> assumption
  unfold evalBadDropStepK0ZeroR9; dsimp only
  by_cases h1 : 1 + m < i
  · rw [if_pos h1]
    by_cases h2 : d ≤ 236
    · rw [if_pos ⟨h1, h2⟩]
      exact hdy (hsdiff.trans holdG4) (evalBadDropTailStepR9_sound m i d (dropGap S pw i d) h1 hiS h2)
    · rw [if_neg (fun h => h2 h.2)]; exact hsdiff.trans holdG4
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]; exact holdG4

def evalBadDropRangeK0ZeroR9 (S m : Nat) (pw : Nat → Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let prev := evalBadDropRangeK0ZeroR9 S m pw n
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      prev.add (evalBadDropStepK0ZeroR9 S m pw n (257 - pw n))
    else prev

end
end ShorECDLP.Entrant.SkywalkTail485
