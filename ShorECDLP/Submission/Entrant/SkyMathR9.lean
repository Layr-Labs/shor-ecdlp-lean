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

/-! ### 19. Round 9: `psiB4625_R9` (`32620/100000`) and Bernstein-certified `cntMinEg` (`g = 0, 1, 2`) -/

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

/-- Sharp fiber bound under `2 * p < 3 * C * D` (`θ = 2/3`): the quadratic constraint
`3*v*D^2 + 2*p*u < 3*p*D` + the exact SOS identity `2028*(N-1)^2 - (1728*N^2 - 2496*N) = 12*(5*N - 13)^2 ≥ 0`
proves `24 * u * v * S.card ≤ 13 * p`, giving factor `13/24`. -/
private theorem backward_state_fiber_card_3CD_gt_2p (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (hpar : ∃ b, ∀ x ∈ S, x % 2 = b)
    (t u v : Nat) (hu : 0 < u) (hv : 0 < v) (hv_odd : v % 2 = 1) (hcop : u.Coprime v)
    (hreach : ∀ x ∈ S, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨u, v⟩ ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 ∧
      2 * ECDSAAdd.p < 3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
                            (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2)) :
    (S.card : ℝ) ≤ (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) := by
  have hnat : 24 * u * v * S.card ≤ 13 * ECDSAAdd.p := by
    by_cases hN0 : S.card = 0
    · simp [hN0]
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    letI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
    obtain ⟨bp, hbp⟩ := hpar
    let g : Nat → Nat := fun x => (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2
    have hD_pres : ∀ (l : List StepKind) (C0 D0 : Nat), 0 < D0 → 0 < (runF (C0, D0) l).2 := by
      intro l; induction l with
      | nil => intro _ _ h0; exact h0
      | cons k l ih => intro C0 D0 h0; rw [runF_cons]; apply ih; cases k <;> dsimp [stepF] <;> omega
    have hdot_all : ∀ x ∈ S,
        (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 * u + g x * v = ECDSAAdd.p := by
      intro x hx
      obtain ⟨hstate, _, _, _⟩ := hreach x hx
      set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
      have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
        iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
      have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
      rw [hstate] at hB
      have hdot := runF_runB_dot γ 0 1 u v
      rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
      exact hdot
    have hDbounds : ∀ x ∈ S, 0 < g x ∧ g x < ECDSAAdd.p := by
      intro x hx
      obtain ⟨_, hCpos, _, _⟩ := hreach x hx
      have hdot := hdot_all x hx
      have hDpos : 0 < g x := hD_pres _ 0 1 (by omega)
      have h1 : 1 ≤ (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 * u := Nat.mul_pos hCpos hu
      have h2 : g x ≤ g x * v := Nat.le_mul_of_pos_right _ hv
      exact ⟨hDpos, by linarith⟩
    have h8uv : 8 * (u * v) < 3 * ECDSAAdd.p := by
      obtain ⟨x0, hx0⟩ := hne
      have hdot := hdot_all x0 hx0
      have hCD := (hreach x0 hx0).2.2.2
      set C0 := (runF (0, 1) (traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t)).1
      set D0 := g x0
      have hp0 := p_pos
      have hsq : ((C0 : ℤ) * (u : ℤ) - (D0 : ℤ) * (v : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
      zify at hdot hCD hp0 ⊢
      nlinarith
    by_cases hN1 : S.card = 1
    · rw [hN1, mul_one]; nlinarith
    have hinj : Set.InjOn g (S : Set Nat) := by
      intro x₁ hx₁ x₂ hx₂ hgeq
      have hx₁S := Finset.mem_coe.mp hx₁
      have hx₂S := Finset.mem_coe.mp hx₂
      obtain ⟨hx₁0, hx₁p⟩ := hS_sub x₁ hx₁S
      obtain ⟨hx₂0, hx₂p⟩ := hS_sub x₂ hx₂S
      have hcong : ∀ x ∈ S, ∃ sgn : Bool,
          ((g x : ECDSAAdd.Fp) * (x : ECDSAAdd.Fp) =
            (if sgn then (1 : ECDSAAdd.Fp) else -1) * ((2 : ECDSAAdd.Fp) ^ t * (u : ECDSAAdd.Fp))) ∧
          (g x : ECDSAAdd.Fp) ≠ 0 := by
        intro x hx
        obtain ⟨hstate, _, _, _⟩ := hreach x hx
        set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
        have hlen : γ.length = t := traceKinds_length _ _
        have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
          iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
        have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
        rw [hstate] at hB
        have hdotC := runF_runB_dot γ 0 1 u v
        have hdotA := runF_runB_dot γ 1 0 u v
        rw [hB] at hdotC hdotA
        simp only [SkywalkNat.init, zero_mul, one_mul, zero_add, add_zero] at hdotC hdotA
        obtain ⟨sgn, hdet⟩ := runF_det_abs γ 1 0 0 1
        rw [hlen] at hdet; simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero] at hdet
        have helim : ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p =
            (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by
          have h1 : ((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v = x := by exact_mod_cast hdotA
          have h2 : ((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v = ECDSAAdd.p := by exact_mod_cast hdotC
          calc ((runF (0, 1) γ).2 : ℤ) * x - ((runF (1, 0) γ).2 : ℤ) * ECDSAAdd.p
              = ((runF (0, 1) γ).2 : ℤ) * (((runF (1, 0) γ).1 : ℤ) * u + ((runF (1, 0) γ).2 : ℤ) * v) -
                ((runF (1, 0) γ).2 : ℤ) * (((runF (0, 1) γ).1 : ℤ) * u + ((runF (0, 1) γ).2 : ℤ) * v) := by rw [h1, h2]
            _ = (((runF (1, 0) γ).1 : ℤ) * (runF (0, 1) γ).2 - ((runF (1, 0) γ).2 : ℤ) * (runF (0, 1) γ).1) * u := by ring
            _ = (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ t * u := by rw [hdet]
        have hcast := congrArg (Int.cast (R := ECDSAAdd.Fp)) helim
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
          ZMod.natCast_self, mul_zero, sub_zero] at hcast
        have hif : (Int.cast (if sgn then (1 : ℤ) else -1) : ECDSAAdd.Fp) = (if sgn then (1 : ECDSAAdd.Fp) else -1) := by
          cases sgn <;> simp
        rw [hif, mul_assoc] at hcast
        obtain ⟨hDpos, hDlt⟩ := hDbounds x hx
        have hDne : (g x : ECDSAAdd.Fp) ≠ 0 := by
          intro hz
          exact (Nat.not_le_of_lt hDlt) (Nat.le_of_dvd hDpos ((ZMod.natCast_eq_zero_iff _ _).mp hz))
        exact ⟨sgn, hcast, hDne⟩
      obtain ⟨s1, hc1, hne1⟩ := hcong x₁ hx₁S
      obtain ⟨s2, hc2, _⟩ := hcong x₂ hx₂S
      rw [← hgeq] at hc2
      by_cases hs : s1 = s2
      · rw [← hs] at hc2
        have hx_fp : (x₁ : ECDSAAdd.Fp) = (x₂ : ECDSAAdd.Fp) := mul_left_cancel₀ hne1 (hc1.trans hc2.symm)
        have hv1 : (x₁ : ECDSAAdd.Fp).val = x₁ := ZMod.val_natCast_of_lt hx₁p
        have hv2 : (x₂ : ECDSAAdd.Fp).val = x₂ := ZMod.val_natCast_of_lt hx₂p
        rw [← hv1, ← hv2, hx_fp]
      · have hsum_fp : (g x₁ : ECDSAAdd.Fp) * ((x₁ : ECDSAAdd.Fp) + (x₂ : ECDSAAdd.Fp)) = 0 := by
          rw [mul_add, hc1, hc2]; cases s1 <;> cases s2 <;> simp_all
        have h0 : ((x₁ + x₂ : Nat) : ECDSAAdd.Fp) = 0 := by
          push_cast; exact (mul_eq_zero.mp hsum_fp).resolve_left hne1
        have hdvd : ECDSAAdd.p ∣ (x₁ + x₂) := (ZMod.natCast_eq_zero_iff _ _).mp h0
        obtain ⟨q, hq⟩ := hdvd
        have hq1 : q = 1 := by nlinarith [p_pos]
        have hsum_eq : x₁ + x₂ = ECDSAAdd.p := by rw [hq, hq1, mul_one]
        have hp1 := hbp x₁ hx₁S; have hp2 := hbp x₂ hx₂S; have hpo := p_odd
        omega
    set Im := S.image g
    have hIm_card : Im.card = S.card := Finset.card_image_of_injOn hinj
    have hIm_ne : Im.Nonempty := hne.image g
    set Dmin := Im.min' hIm_ne
    set Dmax := Im.max' hIm_ne
    have hDmin_mem : Dmin ∈ Im := Finset.min'_mem Im hIm_ne
    have hDmax_mem : Dmax ∈ Im := Finset.max'_mem Im hIm_ne
    have hDmin_le : ∀ d ∈ Im, Dmin ≤ d := fun d hd => Finset.min'_le Im d hd
    have hDle_max : ∀ d ∈ Im, d ≤ Dmax := fun d hd => Finset.le_max' Im d hd
    have h2cop : (2 * u).Coprime v :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hv_odd)).mul_left hcop
    have hdvd_diff : ∀ d ∈ Im, 2 * u ∣ (d - Dmin) := by
      intro d hd
      obtain ⟨x1, hx1S, hx1g⟩ := Finset.mem_image.mp hDmin_mem
      obtain ⟨x2, hx2S, hx2g⟩ := Finset.mem_image.mp hd
      have hd1 := hdot_all x1 hx1S; rw [hx1g] at hd1
      have hd2 := hdot_all x2 hx2S; rw [hx2g] at hd2
      have hev1 := (hreach x1 hx1S).2.2.1
      have hev2 := (hreach x2 hx2S).2.2.1
      set c1 := (runF (0, 1) (traceKinds (SkywalkNat.init x1 ECDSAAdd.p) t)).1 / 2
      set c2 := (runF (0, 1) (traceKinds (SkywalkNat.init x2 ECDSAAdd.p) t)).1 / 2
      have h1 : 2 * u * c1 + Dmin * v = ECDSAAdd.p := by
        have hc1 : 2 * c1 = (runF (0, 1) (traceKinds (SkywalkNat.init x1 ECDSAAdd.p) t)).1 := by omega
        rw [show 2 * u * c1 = (2 * c1) * u by ring, hc1]; exact hd1
      have h2 : 2 * u * c2 + d * v = ECDSAAdd.p := by
        have hc2 : 2 * c2 = (runF (0, 1) (traceKinds (SkywalkNat.init x2 ECDSAAdd.p) t)).1 := by omega
        rw [show 2 * u * c2 = (2 * c2) * u by ring, hc2]; exact hd2
      have hle_d : Dmin ≤ d := hDmin_le d hd
      have hc2_le : c2 ≤ c1 := by nlinarith
      have hvd : v * (d - Dmin) = (2 * u) * (c1 - c2) := by
        have hsub1 : (d - Dmin) * v = d * v - Dmin * v := Nat.sub_mul d Dmin v
        have hsub2 : 2 * u * (c1 - c2) = 2 * u * c1 - 2 * u * c2 := Nat.mul_sub_left_distrib (2 * u) c1 c2
        rw [mul_comm v (d - Dmin), hsub1, hsub2]; omega
      exact h2cop.dvd_of_dvd_mul_left ⟨c1 - c2, hvd⟩
    have hstep_span : (S.card - 1) * (2 * u) ≤ Dmax - Dmin := by
      let qf : Nat → Nat := fun d => (d - Dmin) / (2 * u)
      have hq_mem : ∀ d ∈ Im, qf d ∈ Finset.Icc 0 ((Dmax - Dmin) / (2 * u)) := by
        intro d hd
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Nat.sub_le_sub_right (hDle_max d hd) Dmin)⟩
      have hq_inj : Set.InjOn qf (Im : Set Nat) := by
        intro d1 hd1 d2 hd2 hqeq
        have hd1' := Finset.mem_coe.mp hd1; have hd2' := Finset.mem_coe.mp hd2
        have hle1 := hDmin_le d1 hd1'; have hle2 := hDmin_le d2 hd2'
        have hm1 : 2 * u * qf d1 = d1 - Dmin := Nat.mul_div_cancel' (hdvd_diff d1 hd1')
        have hm2 : 2 * u * qf d2 = d2 - Dmin := Nat.mul_div_cancel' (hdvd_diff d2 hd2')
        rw [hqeq] at hm1; omega
      have hcard_le : Im.card ≤ (Finset.Icc 0 ((Dmax - Dmin) / (2 * u))).card :=
        Finset.card_le_card_of_injOn qf (fun d hd => Finset.mem_coe.mpr (hq_mem d (Finset.mem_coe.mp hd))) hq_inj
      rw [hIm_card, Nat.card_Icc, Nat.sub_zero] at hcard_le
      have hsub_le : S.card - 1 ≤ (Dmax - Dmin) / (2 * u) := by omega
      exact (Nat.mul_le_mul_right (2 * u) hsub_le).trans (Nat.div_mul_le_self (Dmax - Dmin) (2 * u))
    have hquad : ∀ d ∈ Im, 3 * (2 * (v : ℤ) * (d : ℤ) - (ECDSAAdd.p : ℤ)) ^ 2 <
        3 * (ECDSAAdd.p : ℤ) ^ 2 - 8 * (ECDSAAdd.p : ℤ) * (u : ℤ) * (v : ℤ) := by
      intro d hd
      obtain ⟨x, hxS, hxg⟩ := Finset.mem_image.mp hd
      have hdot := hdot_all x hxS; rw [hxg] at hdot
      have hCD := (hreach x hxS).2.2.2; rw [show (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 = d from hxg] at hCD
      set C := (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1
      zify at hdot hCD hu hv ⊢
      have h1 : 2 * (ECDSAAdd.p : ℤ) * (u : ℤ) + 3 * (v : ℤ) * (d : ℤ) ^ 2 < 3 * (ECDSAAdd.p : ℤ) * (d : ℤ) := by nlinarith
      nlinarith
    have ha := hquad Dmin hDmin_mem
    have hb := hquad Dmax hDmax_mem
    set a : ℤ := 2 * (v : ℤ) * (Dmin : ℤ) - (ECDSAAdd.p : ℤ)
    set b : ℤ := 2 * (v : ℤ) * (Dmax : ℤ) - (ECDSAAdd.p : ℤ)
    have hba_le : (b - a) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have hba_eq : (b - a) ^ 2 = 4 * ((v : ℤ) * ((Dmax : ℤ) - (Dmin : ℤ))) ^ 2 := by dsimp only [a, b]; ring
    have hvD_sq : 3 * ((v : ℤ) * ((Dmax : ℤ) - (Dmin : ℤ))) ^ 2 <
        3 * (ECDSAAdd.p : ℤ) ^ 2 - 8 * (ECDSAAdd.p : ℤ) * (u : ℤ) * (v : ℤ) := by nlinarith
    have hmin_le_max : Dmin ≤ Dmax := hDmin_le Dmax hDmax_mem
    by_contra hgt; push_neg at hgt
    set X : ℤ := ((S.card - 1 : Nat) : ℤ) * (2 * (u : ℤ) * (v : ℤ))
    have hX_le : X ≤ (v : ℤ) * ((Dmax : ℤ) - (Dmin : ℤ)) := by
      have h1 : (((S.card - 1) * (2 * u) : Nat) : ℤ) ≤ ((Dmax - Dmin : Nat) : ℤ) := by exact_mod_cast hstep_span
      rw [Nat.cast_sub hmin_le_max] at h1
      push_cast at h1; dsimp only [X]; nlinarith
    have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
    have hX_sq : 3 * X ^ 2 < 3 * (ECDSAAdd.p : ℤ) ^ 2 - 8 * (ECDSAAdd.p : ℤ) * (u : ℤ) * (v : ℤ) := by nlinarith
    have hN2 : 1 ≤ S.card := by omega
    set k : ℤ := (u : ℤ) * (v : ℤ)
    set Nz : ℤ := (S.card : ℤ)
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    have hX_eq : X = 2 * (Nz - 1) * k := by
      dsimp only [X, Nz, k]; rw [Nat.cast_sub hN2]; push_cast; ring
    have hgtZ : 13 * (ECDSAAdd.p : ℤ) < 24 * k * Nz := by
      have h1 : ((13 * ECDSAAdd.p : Nat) : ℤ) < ((24 * u * v * S.card : Nat) : ℤ) := by exact_mod_cast hgt
      push_cast at h1; dsimp only [k, Nz]; linarith
    have h8Z : 8 * k < 3 * (ECDSAAdd.p : ℤ) := by
      have h1 : ((8 * (u * v) : Nat) : ℤ) < ((3 * ECDSAAdd.p : Nat) : ℤ) := by exact_mod_cast h8uv
      push_cast at h1; dsimp only [k]; linarith
    have hpoly_inc : 169 * (3 * (ECDSAAdd.p : ℤ) ^ 2 - 8 * (ECDSAAdd.p : ℤ) * k) <
        (1728 * Nz ^ 2 - 2496 * Nz) * k ^ 2 := by
      have hA : 3 * (13 * (ECDSAAdd.p : ℤ) + 24 * k * Nz) - 104 * k > 0 := by nlinarith
      have hdiff : (1728 * Nz ^ 2 - 2496 * Nz) * k ^ 2 -
          169 * (3 * (ECDSAAdd.p : ℤ) ^ 2 - 8 * (ECDSAAdd.p : ℤ) * k) =
          (24 * k * Nz - 13 * (ECDSAAdd.p : ℤ)) * (3 * (13 * (ECDSAAdd.p : ℤ) + 24 * k * Nz) - 104 * k) := by ring
      nlinarith
    have hX_scaled : 2028 * (Nz - 1) ^ 2 * k ^ 2 < (1728 * Nz ^ 2 - 2496 * Nz) * k ^ 2 := by
      have hX169 : 169 * (3 * X ^ 2) = 2028 * (Nz - 1) ^ 2 * k ^ 2 := by rw [hX_eq]; ring
      have hX_lt : 169 * (3 * X ^ 2) < 169 * (3 * (ECDSAAdd.p : ℤ) ^ 2 - 8 * (ECDSAAdd.p : ℤ) * k) := by
        dsimp only [k]; nlinarith
      linarith
    have hsos : 2028 * (Nz - 1) ^ 2 * k ^ 2 - (1728 * Nz ^ 2 - 2496 * Nz) * k ^ 2 =
        12 * ((5 * Nz - 13) * k) ^ 2 := by ring
    nlinarith [sq_nonneg ((5 * Nz - 13) * k)]
  have hle : (24 * ((u : ℝ) * (v : ℝ))) * (S.card : ℝ) ≤ 13 * (2 : ℝ) ^ 256 := by
    have h1 : ((24 * u * v * S.card : Nat) : ℝ) ≤ ((13 * ECDSAAdd.p : Nat) : ℝ) := by exact_mod_cast hnat
    have h2 : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
    push_cast at h1; linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Sharp half-budget `S1` set (`θ = 2/3`): all odd alive inputs with `3*C*D ≤ 2*p`, plus all
non-maximum elements of each `2*p < 3*C*D ≤ 3*p` trace fiber (`card ≤ 2`), so `|S1_tilde_R10 m|` is
EXACTLY HALF of `S1_k0_zero`, while every trace fiber outside `S1_tilde_R10 m` still has `card ≤ 1`
AND `2 * p < 3 * C * D`. -/
def S1_tilde_R10 (m : Nat) : Finset Nat :=
  let base := (Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
    x % 2 = 1 ∧ 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u)
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
  let S_lo := base.filter (fun x =>
    3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
         (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2) ≤ 2 * ECDSAAdd.p)
  let S_band := base.filter (fun x =>
    2 * ECDSAAdd.p < 3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
                          (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2) ∧
    (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
    (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2 ≤ ECDSAAdd.p)
  let S_extra := S_band.filter (fun x => ∃ y ∈ S_band, f1 y = f1 x ∧ x < y)
  S_lo ∪ S_extra

private theorem not_S1_tilde_3CD_gt_2p {m x : Nat}
    (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) (hxodd : x % 2 = 1)
    (halive : 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hnS1 : x ∉ S1_tilde_R10 m) :
    2 * ECDSAAdd.p < 3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
                          (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2) := by
  by_contra hle; push_neg at hle
  apply hnS1; unfold S1_tilde_R10; dsimp only
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hx0, hxp⟩, hxodd, halive⟩, hle⟩)

private theorem not_S1_tilde_forward_fiber_le_one (m : Nat) (γ : List StepKind) (F : Finset Nat)
    (hF : ∀ x ∈ F, 0 < x ∧ x < ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      x ∉ S1_tilde_R10 m ∧
      traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m = γ) :
    F.card ≤ 1 := by
  by_cases hne : F.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hf0 := hF x0 hx0
    have htr_all : ∀ x ∈ F, traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m) = .O1 :: γ := by
      intro x hx
      have hf := hF x hx
      obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (by simpa using hf.2.2.1) hf.2.1
      have ha := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
      simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append, hf.2.2.2.2.2] using ha
    have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
    by_cases hCD : ECDSAAdd.p < (runF (2, 1) γ).1 * (runF (2, 1) γ).2
    · have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
      have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
      have hc := forward_prefix_fiber_card F (fun x hx => ⟨(hF x hx).1, (hF x hx).2.1⟩) (1 + m) (.O1 :: γ)
        (fun x hx => ⟨htr_all x hx, (hF x hx).2.2.2.1⟩) hpos.1 hpos.2 hcop
      rw [hF_eq, Nat.div_eq_of_lt hCD] at hc; exact hc
    · push_neg at hCD
      have h3gt : 2 * ECDSAAdd.p < 3 * ((runF (2, 1) γ).1 * (runF (2, 1) γ).2) := by
        have h := not_S1_tilde_3CD_gt_2p hf0.1 hf0.2.1 hf0.2.2.1 hf0.2.2.2.1 hf0.2.2.2.2.1
        rwa [htr_all x0 hx0, hF_eq] at h
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      have hfa := hF a ha; have hfb := hF b hb
      have hmem_band : ∀ x ∈ F, x ∈ ((Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
          x % 2 = 1 ∧ 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u)).filter (fun x =>
          2 * ECDSAAdd.p < 3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
                                (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2) ∧
          (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
          (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2 ≤ ECDSAAdd.p) := by
        intro x hx; have hf := hF x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hf.1, hf.2.1⟩, hf.2.2.1, hf.2.2.2.1⟩, ?_⟩
        rw [htr_all x hx, hF_eq]; exact ⟨h3gt, hCD⟩
      have hna : ¬ (a < b) := fun hlt => hfa.2.2.2.2.1 (by
        unfold S1_tilde_R10; dsimp only
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_band a ha, ⟨b, hmem_band b hb, hfb.2.2.2.2.2.trans hfa.2.2.2.2.2.symm, hlt⟩⟩))
      have hnb : ¬ (b < a) := fun hlt => hfb.2.2.2.2.1 (by
        unfold S1_tilde_R10; dsimp only
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem_band b hb, ⟨a, hmem_band a ha, hfa.2.2.2.2.2.trans hfb.2.2.2.2.2.symm, hlt⟩⟩))
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

theorem S1_tilde_R10_card (m : Nat) :
    ((S1_tilde_R10 m).card : ℝ) ≤ (2 : ℝ) ^ 256 * ((1 / 2 : ℝ) * (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m) := by
  set S1 := S1_tilde_R10 m
  set t : Nat := 1 + m
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
  have hfib := card_le_list_sum_fiber S1 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
  have hper : ∀ γ ∈ pathsOf allKinds m,
      ((S1.filter (fun x => f1 x = γ)).card : ℝ) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ 256 * (2 : ℝ) ^ 192 * phiG4_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
    intro γ _
    set F := S1.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by omega : 0 < 2) (by omega : 0 < 1)
    have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
    have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
    have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
    by_cases hne : F.Nonempty
    · have hmem_base : ∀ x ∈ F, 0 < x ∧ x < ECDSAAdd.p ∧ x % 2 = 1 ∧
          0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
          traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: γ := by
        intro x hx
        have hxS1 := (Finset.mem_filter.mp hx).1
        have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2
        have hbase : x ∈ (Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
            x % 2 = 1 ∧ 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u) := by
          dsimp only [S1, S1_tilde_R10] at hxS1
          rcases Finset.mem_union.mp hxS1 with hlo | hex
          · exact (Finset.mem_filter.mp hlo).1
          · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hex).1).1
        have hbf := Finset.mem_filter.mp hbase
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbf.1
        obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (by simpa using hbf.2.1) hxp
        have ha := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
        exact ⟨hx0, hxp, hbf.2.1, hbf.2.2, by simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append, f1, hfx] using ha⟩
      have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
      set CD := (runF (2, 1) γ).1 * (runF (2, 1) γ).2
      have hCD_R_pos : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ) := mul_pos hC_R hD_R
      have hcF := forward_prefix_fiber_card F (fun x hx => ⟨(hmem_base x hx).1, (hmem_base x hx).2.1⟩) t (.O1 :: γ)
        (fun x hx => ⟨(hmem_base x hx).2.2.2.2, (hmem_base x hx).2.2.2.1⟩) hpos.1 hpos.2 hcop
      rw [hF_eq] at hcF
      by_cases h2CD : 2 * CD ≤ ECDSAAdd.p
      · -- Case A1: 2*CD ≤ p => F.card ≤ (3/2)*2^256/CD, M = 2^255, Mq = (2/3)*2^192
        have hdiv : (F.card : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 256 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) := by
          have hCD_pos : (0 : ℝ) < (CD : ℝ) := by exact_mod_cast Nat.mul_pos hpos.1 hpos.2
          have h0 : (F.card : ℝ) ≤ ((ECDSAAdd.p / CD + 1 : Nat) : ℝ) := by exact_mod_cast hcF
          have h1 : ((ECDSAAdd.p / CD : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / (CD : ℝ) := Nat.cast_div_le
          have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * ((ECDSAAdd.p : ℝ) / (CD : ℝ)) := by
            rw [show (1 / 2 : ℝ) * ((ECDSAAdd.p : ℝ) / (CD : ℝ)) = (ECDSAAdd.p : ℝ) / (2 * (CD : ℝ)) by ring,
                one_le_div (by linarith : (0 : ℝ) < 2 * (CD : ℝ))]
            exact_mod_cast h2CD
          have h3 : (ECDSAAdd.p : ℝ) / (CD : ℝ) ≤ (2 : ℝ) ^ 256 / (CD : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast p_lt_256.le) hCD_pos.le
          have hCD_eq : (CD : ℝ) = ((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ) := by
            dsimp only [CD]; push_cast; rfl
          have h4 : (F.card : ℝ) ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ 256 / (CD : ℝ)) := by
            push_cast at h0; linarith
          calc (F.card : ℝ)
              ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ 256 / (CD : ℝ)) := h4
            _ = (3 / 2 : ℝ) * (2 : ℝ) ^ 256 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) := by
                rw [← hCD_eq]; ring
        have hCD_M : ((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ 255 := by
          have h1 : 2 * (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) ≤ (2 : ℝ) ^ 256 := by
            exact_mod_cast h2CD.trans p_lt_256.le
          have h2 : (2 : ℝ) ^ 256 = 2 * (2 : ℝ) ^ 255 := by rw [show (256 : Nat) = 1 + 255 from rfl, pow_add, pow_one]
          linarith
        have hq4 : ((2 : ℝ) ^ 255) ^ 3 ≤ ((2 / 3 : ℝ) * (2 : ℝ) ^ 192) ^ 4 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show 255 * 3 = 765 by decide, show 192 * 4 = 765 + 3 by decide, pow_add]
          have hP : (0 : ℝ) ≤ (2 : ℝ) ^ 765 := by positivity
          generalize (2 : ℝ) ^ 765 = P at hP ⊢
          calc P = 1 * P := (one_mul _).symm
            _ ≤ ((2 / 3 : ℝ) ^ 4 * (2 : ℝ) ^ 3) * P :=
                mul_le_mul_of_nonneg_right (by norm_num) hP
            _ = (2 / 3 : ℝ) ^ 4 * (P * (2 : ℝ) ^ 3) := by ring
        have hinv := phiG4_R9_inv hC_R hD_R (by positivity) (by positivity) hCD_M hq4
        calc (F.card : ℝ)
            ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 256 * (1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ))) := by
              rw [show (3 / 2 : ℝ) * (2 : ℝ) ^ 256 * (1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ))) =
                (3 / 2 : ℝ) * (2 : ℝ) ^ 256 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) by ring]; exact hdiv
          _ ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ 256 * (((2 / 3 : ℝ) * (2 : ℝ) ^ 192 / 2) * phiG4_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (1 / 2 : ℝ) * (2 : ℝ) ^ 256 * (2 : ℝ) ^ 192 * phiG4_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by ring
      · by_cases h3CD : 3 * CD ≤ 2 * ECDSAAdd.p
        · -- Case A2: p/2 < CD ≤ 2p/3 => F.card ≤ 2 ≤ (4/3)*2^256/CD, M = (2/3)*2^256, Mq = (3/4)*2^192
          have hdiv1 : ECDSAAdd.p / CD ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
          have hF2 : (F.card : ℝ) ≤ 2 := by exact_mod_cast hcF.trans (by omega : ECDSAAdd.p / CD + 1 ≤ 2)
          have hCD_M : ((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ) ≤ (2 / 3 : ℝ) * (2 : ℝ) ^ 256 := by
            have h1 : 3 * (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ)) ≤ 2 * (2 : ℝ) ^ 256 := by
              exact_mod_cast h3CD.trans (Nat.mul_le_mul_left 2 p_lt_256.le)
            linarith
          have h2le : (2 : ℝ) ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ 256 * (1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ))) := by
            rw [mul_one_div, le_div_iff₀ hCD_R_pos]; linarith
          have hq4 : ((2 / 3 : ℝ) * (2 : ℝ) ^ 256) ^ 3 ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ 192) ^ 4 := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          have hinv := phiG4_R9_inv hC_R hD_R (by positivity) (by positivity) hCD_M hq4
          calc (F.card : ℝ)
              ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ 256 * (1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ))) := hF2.trans h2le
            _ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ 256 * (((3 / 4 : ℝ) * (2 : ℝ) ^ 192 / 2) * phiG4_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = (1 / 2 : ℝ) * (2 : ℝ) ^ 256 * (2 : ℝ) ^ 192 * phiG4_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by ring
        · -- Case B: 2p < 3*CD => every x ∈ F must be in S_extra (so CD ≤ p and F.card ≤ 1!)
          obtain ⟨x0, hx0⟩ := hne
          have hCD_le_p : CD ≤ ECDSAAdd.p := by
            have hxS1 := (Finset.mem_filter.mp hx0).1
            dsimp only [S1, S1_tilde_R10] at hxS1
            rcases Finset.mem_union.mp hxS1 with hlo | hex
            · have h := (Finset.mem_filter.mp hlo).2; rw [(hmem_base x0 hx0).2.2.2.2, hF_eq] at h; exact absurd h h3CD
            · have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hex).1).2.2; rw [(hmem_base x0 hx0).2.2.2.2, hF_eq] at h; exact h
          -- Total band fiber has card ≤ 2, and its maximum is NOT in S_extra, so F.card ≤ 1!
          let S_band := ((Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
            x % 2 = 1 ∧ 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u)).filter (fun x =>
            2 * ECDSAAdd.p < 3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
                                  (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2) ∧
            (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
            (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 ≤ ECDSAAdd.p)
          let B := S_band.filter (fun x => f1 x = γ)
          have hF_sub_B : F ⊆ B := by
            intro x hx
            have hxS1 := (Finset.mem_filter.mp hx).1
            have hfx := (Finset.mem_filter.mp hx).2
            dsimp only [S1, S1_tilde_R10] at hxS1
            rcases Finset.mem_union.mp hxS1 with hlo | hex
            · have h := (Finset.mem_filter.mp hlo).2; rw [(hmem_base x hx).2.2.2.2, hF_eq] at h; exact absurd h h3CD
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hex).1, hfx⟩
          have hB_ne : B.Nonempty := ⟨x0, hF_sub_B hx0⟩
          have hB_card2 : B.card ≤ 2 := by
            have hdiv1 : ECDSAAdd.p / CD ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
            have hB_f := forward_prefix_fiber_card B
              (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1) t (.O1 :: γ)
              (fun x hx => by
                have hbf := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
                obtain ⟨hx0', hxp'⟩ := Finset.mem_Ioo.mp hbf.1
                obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) (by simpa using hbf.2.1) hxp'
                have ha := traceKinds_add (SkywalkNat.init x ECDSAAdd.p) 1 m
                have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2
                exact ⟨by simpa only [htr1, List.replicate_zero, List.nil_append, List.cons_append, f1, hfx] using ha, hbf.2.2⟩)
              hpos.1 hpos.2 hcop
            rw [hF_eq] at hB_f
            change B.card ≤ ECDSAAdd.p / CD + 1 at hB_f
            exact hB_f.trans (by omega)
          have hmax_not_F : B.max' hB_ne ∉ F := by
            intro hmf
            have hxS1 := (Finset.mem_filter.mp hmf).1
            dsimp only [S1, S1_tilde_R10] at hxS1
            rcases Finset.mem_union.mp hxS1 with hlo | hex
            · have h := (Finset.mem_filter.mp hlo).2; rw [(hmem_base _ hmf).2.2.2.2, hF_eq] at h; exact absurd h h3CD
            · obtain ⟨y, hyB, hyf, hlt⟩ := (Finset.mem_filter.mp hex).2
              have hfx : f1 (B.max' hB_ne) = γ := (Finset.mem_filter.mp hmf).2
              have hy_in_B : y ∈ B := Finset.mem_filter.mpr ⟨hyB, hyf.trans hfx⟩
              exact absurd (Finset.le_max' B y hy_in_B) (not_le_of_gt hlt)
          have hF_sub_er : F ⊆ B.erase (B.max' hB_ne) := fun x hx =>
            Finset.mem_erase.mpr ⟨fun heq => hmax_not_F (heq ▸ hx), hF_sub_B hx⟩
          have hF_le1 : F.card ≤ 1 := by
            have h1 := Finset.card_le_card hF_sub_er
            rw [Finset.card_erase_of_mem (Finset.max'_mem B hB_ne)] at h1; omega
          have hCD_M : ((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ) ≤ (2 : ℝ) ^ 256 := by
            exact_mod_cast hCD_le_p.trans p_lt_256.le
          have h1le : (F.card : ℝ) ≤ (2 : ℝ) ^ 256 * (1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ))) := by
            have hF1R : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF_le1
            have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ 256 * (1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ))) := by
              rw [mul_one_div, one_le_div hCD_R_pos]; exact hCD_M
            exact hF1R.trans h1'
          have hq4 : ((2 : ℝ) ^ 256) ^ 3 ≤ ((2 : ℝ) ^ 192) ^ 4 := by
            rw [← pow_mul, ← pow_mul]
          have hinv := phiG4_R9_inv hC_R hD_R (by positivity) (by positivity) hCD_M hq4
          calc (F.card : ℝ)
              ≤ (2 : ℝ) ^ 256 * (1 / (((runF (2, 1) γ).1 : ℝ) * ((runF (2, 1) γ).2 : ℝ))) := h1le
            _ ≤ (2 : ℝ) ^ 256 * (((2 : ℝ) ^ 192 / 2) * phiG4_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = (1 / 2 : ℝ) * (2 : ℝ) ^ 256 * (2 : ℝ) ^ 192 * phiG4_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := phiG4_R9_pos hC_R hD_R; positivity
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_mul_left] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left
    (sum_pathsAll_F phiG4_R9 muG4_R9 (by unfold muG4_R9; norm_num) (fun _ _ hC hD => phiG4_R9_contract hC hD) m 2 1 (by omega) (by omega))
    (by positivity))
  refine h2.trans_eq ?_; simp only [Nat.cast_ofNat, Nat.cast_one]; ring

private theorem case3_card_bound_psiB (psiB : ℝ → ℝ → ℝ) (rhoB : ℝ)
    (hrhoB_nn : 0 ≤ rhoB) (hrhoB_lt1 : rhoB < 1)
    (hpsi_pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < psiB u v)
    (hpsi_contract : ∀ u v : ℝ, 0 < u → 0 < v → psiB (2 * u) v + psiB (2 * u + v) v + psiB v (2 * u + v) ≤ rhoB * psiB u v)
    (S_step : Nat) (hS_le : S_step ≤ 512)
    (S : Finset Nat) (hS_sub : S ⊆ BadS S_step) (t : Nat) (ht : t ≤ S_step)
    (T0 : ℝ) (hT0 : 0 < T0)
    (hpar : ∃ b, ∀ x ∈ S, x % 2 = b)
    (hC_pos : ∀ x ∈ S, 0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1)
    (hC_even : ∀ x ∈ S, (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0)
    (hCD_gt : ∀ x ∈ S, 2 * ECDSAAdd.p < 3 * (
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2))
    (hPsiB : ∀ x ∈ S,
      T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) *
      ((13 / 24 : ℝ) * psiB 1 1 * rhoB ^ (S_step - t) / (1 - rhoB)) := by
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
      ((SL j).card : ℝ) ≤ ((2 : ℝ) ^ 256 / T0) * ((13 / 24 : ℝ) * psiB 1 1 * rhoB ^ (S_step - t) * rhoB ^ j) := by
    intro j hj
    set Lb := (S_step - t) + j
    let fB : Nat → List StepKind := fun x => (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb).reverse
    have hfib := card_le_list_sum_fiber (SL j) (pathsOf allKinds Lb) fB
      (fun x _ => mem_pathsOf_all (by simp [fB, traceKinds_length]))
    have hper_γ : ∀ γ ∈ pathsOf allKinds Lb,
        (((SL j).filter (fun x => fB x = γ)).card : ℝ) ≤
          ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB ((runBL (1, 1) γ).1 : ℝ) ((runBL (1, 1) γ).2 : ℝ) := by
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
        have hcardF_real : (F.card : ℝ) ≤ (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ)) :=
          backward_state_fiber_card_3CD_gt_2p F
            (fun x hx => Finset.mem_Ioo.mp (Finset.mem_filter.mp (hS_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1)
            ⟨bp, fun x hx => hbp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩
            t uv.1 uv.2 huv_pos.1 huv_pos.2 hv_odd hcop_uv
            (fun x hx => ⟨hstate_all x hx,
              hC_pos x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
              hC_even x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
              hCD_gt x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1⟩)
        have hpsi_gt : T0 < (uv.1 : ℝ) * (uv.2 : ℝ) * psiB (uv.1 : ℝ) (uv.2 : ℝ) := by
          have h1 := hPsiB x0 hx0S; rw [hstate_all x0 hx0F] at h1; exact h1
        have h1le : 1 / ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤ psiB (uv.1 : ℝ) (uv.2 : ℝ) / T0 := by
          rw [div_le_div_iff₀ (by positivity) hT0]; linarith
        refine hcardF_real.trans ?_
        calc (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ))
            = ((13 / 24 : ℝ) * (2 : ℝ) ^ 256) * (1 / ((uv.1 : ℝ) * (uv.2 : ℝ))) := by ring
          _ ≤ ((13 / 24 : ℝ) * (2 : ℝ) ^ 256) * (psiB (uv.1 : ℝ) (uv.2 : ℝ) / T0) := mul_le_mul_of_nonneg_left h1le (by positivity)
          _ = ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB (uv.1 : ℝ) (uv.2 : ℝ) := by ring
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
  have hmul : (∑ j ∈ Finset.range (512 - S_step), (13 / 24 : ℝ) * psiB 1 1 * rhoB ^ (S_step - t) * rhoB ^ j) ≤
      (13 / 24 : ℝ) * psiB 1 1 * rhoB ^ (S_step - t) / (1 - rhoB) := by
    rw [← Finset.mul_sum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hg) (by positivity)
  exact hsum_all.trans (mul_le_mul_of_nonneg_left hmul (by positivity))

theorem badS_k0_zero_union_S1_R9 (S m : Nat) (s : ℝ) (hS : S ≤ 512) (hm : 1 + m ≤ S) (hs : 0 < s) :
    ((S1_tilde_R10 m).card : ℝ) + ((BadS_k0 S 0 \ S1_tilde_R10 m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (1 / 2 : ℝ) * (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m +
      (1000 / 1831 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 10 +
      (13 / 24 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - (1 + m)) / (1 - rhoB4625_R9) / s ^ 7) := by
  set T0 : ℝ := s ^ 7
  have hT0 : 0 < T0 := by positivity
  have hS1 := S1_tilde_R10_card m
  set S0 := BadS_k0 S 0 \ S1_tilde_R10 m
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
      2 * ECDSAAdd.p < 3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
                            (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2) := by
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
    have hCD_gt := not_S1_tilde_3CD_gt_2p hx0 hxp hxodd hu_t hxnS1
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
        have hcF : F.card ≤ 1 := not_S1_tilde_forward_fiber_le_one m γ F (fun x hx => by
          have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
          have hf := hx_facts x hxS0
          exact ⟨hf.1, hf.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.1, (Finset.mem_sdiff.mp hxS0).2, hfx⟩)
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
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((13 / 24 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - t) / (1 - rhoB4625_R9) / s ^ 7) := by
    have hS3_sub : S3 ⊆ BadS S := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1
    have h3 := case3_card_bound_psiB psiB4625_R9 rhoB4625_R9 (by unfold rhoB4625_R9; norm_num) (by unfold rhoB4625_R9; norm_num)
      (fun _ _ hu hv => psiB4625_R9_pos hu hv) (fun _ _ hu hv => psiB4625_R9_contract hu hv)
      S hS S3 hS3_sub t hm T0 hT0
      ⟨1, fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.1⟩
      (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.1)
      (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.1)
      (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.2.2)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    exact h3.trans_eq (by dsimp only [t, T0]; ring)
  generalize (2 : ℝ) ^ 256 = P256 at hS1 hS2 hS3 ⊢
  generalize (2 : ℝ) ^ 704 = P704 at hS2 ⊢
  linarith

def d_S2fac375_4625_R9 : DyadicHi := DyadicHi.ofRat 1000 1831
def d_rhoB4625_R9 : DyadicHi := DyadicHi.ofRat 32620 100000
def d_S3o1Q1_4625_R9 : DyadicHi := DyadicHi.ofRat 14427339563 1617120000

def evalK0ZeroQ1_440_R9 (S m e tNum tDen : Nat) : DyadicHi :=
  let s1 := (d_phiG4_R9_21.mul (d_muG4_R9.pow m)).shift 191
  let s2 := ((d_S2fac375_4625_R9.mul ((DyadicHi.ofRat tNum tDen).pow 10)).mul (d_phiF375_R8_21.mul (d_rhoF375_R8_R8.pow m))).shift (704 - 10 * (e : Int))
  let s3 := ((d_S3o1Q1_4625_R9.mul ((DyadicHi.ofRat tDen tNum).pow 7)).mul (d_rhoB4625_R9.pow (S - (1 + m)))).shift (7 * (e : Int))
  (s1.add s2).add s3

theorem evalK0ZeroQ1_440_R9_sound (S m e tNum tDen : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (htN : 0 < tNum) (htD : 0 < tDen) :
    ((S1_tilde_R10 m).card : ℝ) + ((BadS_k0 S 0 \ S1_tilde_R10 m).card : ℝ) ≤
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
  have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m ≤ ((d_phiG4_R9_21.mul (d_muG4_R9.pow m)).shift 191).toReal := by
    have hmu_nn : (0 : ℝ) ≤ muG4_R9 := by unfold muG4_R9; norm_num
    have hp := (pow_le_pow_left₀ hmu_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg hmu_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h191 : (1 / 2 : ℝ) * (2 : ℝ) ^ 192 = (2 : ℝ) ^ 191 := by norm_num
    rw [h191, mul_assoc, mul_comm ((2 : ℝ) ^ 191)]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ 191)
  have hS2_le : (1000 / 1831 : ℝ) ≤ d_S2fac375_4625_R9.toReal := DyadicHi.ofRat_sound 1000 1831 (by decide)
  have hS3_le : (13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9) ≤ d_S3o1Q1_4625_R9.toReal := by
    have hp11 : psiB4625_R9 1 1 ≤ 11097953510 / 1000000000 := psiB4625_R9_11_le
    have hrb : rhoB4625_R9 = 32620 / 100000 := rfl
    rw [hrb]
    have hnum : (13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - 32620 / 100000) ≤ (14427339563 : ℝ) / 1617120000 := by
      calc (13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - 32620 / 100000)
          ≤ (13 / 24 : ℝ) * (11097953510 / 1000000000) / (1 - 32620 / 100000) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp11 (by norm_num)) (by norm_num)
        _ = (14427339563 : ℝ) / 1617120000 := by norm_num
    exact hnum.trans (DyadicHi.ofRat_sound 14427339563 1617120000 (by decide))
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
  have h3 : (13 / 24 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - (1 + m)) / (1 - rhoB4625_R9) / s ^ 7 ≤
      (((d_S3o1Q1_4625_R9.mul ((DyadicHi.ofRat tDen tNum).pow 7)).mul (d_rhoB4625_R9.pow (S - (1 + m)))).shift (7 * (e : Int))).toReal := by
    have hr_nn : (0 : ℝ) ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have ht7 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tDen tNum htN) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    have hfac := (mul_le_mul hS3_le ht7 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h1' := (mul_le_mul hfac hp (pow_nonneg hr_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (13 / 24 : ℝ) * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - (1 + m)) / (1 - rhoB4625_R9) / s ^ 7 =
        ((((13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9)) * ((tDen : ℝ) / (tNum : ℝ)) ^ 7) *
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


/-! #### Part C: Suffix-Aware `cntMinEg` (`g = 0: 1501/2000`, `g = 1: 901/2000`, `g ≥ 2: 788/2000`) -/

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
  if d = 0 then DyadicHi.zero
  else
    let g := dropGap S pw i d
    let u := evalBadDropStepK0ZeroU1_G4_R9 i d g
    if i + d ≤ 255 then
      let sp := evalBadDropStepK0ZeroT1_G4_R9 i d (min 32 (255 - (i + d))) g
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

theorem evalBadDropStepK0ZeroG4_R9_sound (S : Nat) (pw : Nat → Nat) (i d : Nat) (hi1 : 1 ≤ i) (hi_lt : i < 4096) (hd : d ≤ 255) :
    ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) ≤ (evalBadDropStepK0ZeroG4_R9 S pw i d).toReal * (2 : ℝ) ^ 256 := by
  unfold evalBadDropStepK0ZeroG4_R9; dsimp only
  by_cases hd0 : d = 0
  · subst hd0
    rw [if_pos rfl, DyadicHi.toReal_zero, zero_mul]
    have hemp : BadDrop_k0 i 0 (dropGap S pw i 0) 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have h1 := Finset.mem_filter.mp hx
      have h2 := Finset.mem_filter.mp h1.1
      obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp h2.1
      have hxodd : x % 2 = 1 := by simpa only [pow_zero, Nat.div_one] using h1.2.2.1
      have hle := skywalkNat_iter_sum_le x 1 i (by omega)
      have hst1 : SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x) / 2, x⟩ := by
        rw [Function.iterate_one]; unfold SkywalkNat.step SkywalkNat.init; dsimp only
        have hne0 : x ≠ 0 := by omega
        have hne2 : x % 2 ≠ 0 := by omega
        have hnge : ¬ (ECDSAAdd.p ≤ x) := by omega
        simp [hne0, hne2, hnge]
      rw [hst1] at hle; dsimp only at hle
      have hge : 2 ^ 256 ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
          (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v := h2.2
      have hplt := p_lt_256
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hd0]
    have hspec := dropGap_spec S pw i d
    have hg : dropGap S pw i d + 1 ≤ i := by
      rcases hspec with h0 | h
      · rw [h0]; omega
      · have := h.2.1; omega
    split_ifs
    · exact evalBadDropStepK0ZeroU1_G4_R9_sound i d _ (by omega) hi_lt hd (by omega) hg
    · exact evalBadDropStepK0ZeroT1_G4_R9_sound i d _ _ (by omega) hi_lt hd (by omega) hg
    · exact evalBadDropStepK0ZeroU1_G4_R9_sound i d _ (by omega) hi_lt hd (by omega) hg


end
end ShorECDLP.Entrant.SkywalkTail485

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

/-!
# SkyMathR10: Global Shared-`T0` Balanced-Interior + Corner-Escape Tail Proof

Reuses `phiG4_R9`, `phiF375_R8`, `phiF2125_R9`, `psiB4625_R9`, and `coupling_lower_375_4625_R9`
from `SkyMathR8`/`SkyMathR9` with zero new polynomials and zero new couplings.
-/

/-! ## Section 1: Elementary `rpow`, Telescoping Sum, and Dyadic Harmonic Lemmas -/

/-- Bernoulli's inequality `1 + p * u ≤ (1 + u) ^ p` for `1 ≤ p` and `0 ≤ u`, via weighted AM-GM. -/
private theorem bernoulli_rpow {p u : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) :
    1 + p * u ≤ (1 + u) ^ p := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 < 1 / p := by positivity
  have hw2 : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  have hsum : 1 / p + (1 - 1 / p) = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2 (Real.rpow_nonneg (by linarith : 0 ≤ 1 + u) p) zero_le_one hsum
  rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul (by linarith : 0 ≤ 1 + u), mul_one_div_cancel hp0.ne', Real.rpow_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp0.le
  have h1 : p * ((1 / p) * (1 + u) ^ p + (1 - 1 / p)) = (1 + u) ^ p + (p - 1) := by field_simp
  linarith

/-- Telescoping bound `δ * p * s ^ (-(p + 1)) ≤ (s - δ) ^ (-p) - s ^ (-p)` for `1 ≤ p`, `0 < δ < s`. -/
private theorem step_rpow_diff_le {p s δ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (hs : δ < s) :
    δ * p * s ^ (-(p + 1)) ≤ (s - δ) ^ (-p) - s ^ (-p) := by
  have hsd : 0 < s - δ := by linarith
  have hs0 : 0 < s := by linarith
  have hu : 0 ≤ δ / (s - δ) := by positivity
  have hb := bernoulli_rpow hp hu
  have h1u : 1 + δ / (s - δ) = s / (s - δ) := by field_simp; ring
  rw [h1u, Real.div_rpow hs0.le hsd.le] at hb
  have hsp : 0 < s ^ (-p) := Real.rpow_pos_of_pos hs0 (-p)
  have hmul := mul_le_mul_of_nonneg_right hb hsp.le
  have hrhs : s ^ p / (s - δ) ^ p * s ^ (-p) = (s - δ) ^ (-p) := by
    rw [div_mul_eq_mul_div, ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero, one_div, Real.rpow_neg hsd.le]
  rw [hrhs] at hmul
  have hlhs : δ * p * s ^ (-(p + 1)) ≤ (p * (δ / (s - δ))) * s ^ (-p) := by
    have hsp1 : s ^ (-(p + 1)) = s ^ (-p) * s⁻¹ := by
      rw [show -(p + 1) = -p + (-1 : ℝ) by ring, Real.rpow_add hs0, Real.rpow_neg_one]
    rw [hsp1]
    have hinv : s⁻¹ ≤ (s - δ)⁻¹ := inv_anti₀ hsd (by linarith)
    have hp0 : 0 < p := by linarith
    calc δ * p * (s ^ (-p) * s⁻¹)
        = (δ * p * s ^ (-p)) * s⁻¹ := by ring
      _ ≤ (δ * p * s ^ (-p)) * (s - δ)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = p * (δ / (s - δ)) * s ^ (-p) := by rw [div_eq_mul_inv]; ring
  linarith

/-- Exact discrete telescoping sum over an arithmetic progression `N + k * δ`. -/
private theorem sum_arith_rpow_le {p : ℝ} (hp : 1 ≤ p) (N δ K : Nat) (hδ : 0 < δ) (hN : δ < N) :
    (∑ k ∈ Finset.range K, ((N + k * δ : Nat) : ℝ) ^ (-(p + 1))) ≤
      (1 / ((δ : ℝ) * p)) * ((N - δ : Nat) : ℝ) ^ (-p) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hp0 : 0 < p := by linarith
  have hterm : ∀ k ∈ Finset.range K,
      (δ : ℝ) * p * ((N + k * δ : Nat) : ℝ) ^ (-(p + 1)) ≤
        ((N - δ + k * δ : Nat) : ℝ) ^ (-p) - ((N - δ + (k + 1) * δ : Nat) : ℝ) ^ (-p) := by
    intro k _
    have hlt : (δ : ℝ) < ((N + k * δ : Nat) : ℝ) := by exact_mod_cast (show δ < N + k * δ by omega)
    have h1 := step_rpow_diff_le hp hδR hlt
    have heq1 : ((N + k * δ : Nat) : ℝ) - (δ : ℝ) = ((N - δ + k * δ : Nat) : ℝ) := by
      have hn : N + k * δ = (N - δ + k * δ) + δ := by omega
      have hcast : ((N + k * δ : Nat) : ℝ) = ((N - δ + k * δ : Nat) : ℝ) + (δ : ℝ) := by exact_mod_cast hn
      linarith
    have heq2 : ((N + k * δ : Nat) : ℝ) = ((N - δ + (k + 1) * δ : Nat) : ℝ) := by
      exact_mod_cast (show N + k * δ = N - δ + (k + 1) * δ by rw [Nat.add_mul, one_mul]; omega)
    rw [heq1] at h1
    rw [← heq2]; exact h1
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have htel : ∀ M : Nat, ∑ k ∈ Finset.range M,
      (((N - δ + k * δ : Nat) : ℝ) ^ (-p) - ((N - δ + (k + 1) * δ : Nat) : ℝ) ^ (-p)) =
      ((N - δ + 0 * δ : Nat) : ℝ) ^ (-p) - ((N - δ + M * δ : Nat) : ℝ) ^ (-p) := by
    intro M; induction M with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel K] at hsum
  simp only [zero_mul, add_zero] at hsum
  have hnn : 0 ≤ ((N - δ + K * δ : Nat) : ℝ) ^ (-p) := Real.rpow_nonneg (by positivity) _
  have hle : (δ : ℝ) * p * ∑ k ∈ Finset.range K, ((N + k * δ : Nat) : ℝ) ^ (-(p + 1)) ≤
      ((N - δ : Nat) : ℝ) ^ (-p) := by linarith
  have hdp : 0 < (δ : ℝ) * p := mul_pos hδR hp0
  calc ∑ k ∈ Finset.range K, ((N + k * δ : Nat) : ℝ) ^ (-(p + 1))
      = (1 / ((δ : ℝ) * p)) * ((δ : ℝ) * p * ∑ k ∈ Finset.range K, ((N + k * δ : Nat) : ℝ) ^ (-(p + 1))) := by
        field_simp
    _ ≤ (1 / ((δ : ℝ) * p)) * ((N - δ : Nat) : ℝ) ^ (-p) := mul_le_mul_of_nonneg_left hle (by positivity)

/-- Subset wrapper: any finite set `S` of naturals `≥ N` all congruent to `r` mod `δ` (`δ < N`). -/
private theorem sum_congr_set_rpow_le {p : ℝ} (hp : 1 ≤ p) (S : Finset Nat) (N δ r : Nat)
    (hδ : 0 < δ) (hN : δ < N) (hsub : ∀ s ∈ S, N ≤ s ∧ s % δ = r) :
    (∑ s ∈ S, (s : ℝ) ^ (-(p + 1))) ≤ (1 / ((δ : ℝ) * p)) * ((N - δ : Nat) : ℝ) ^ (-p) := by
  by_cases hne : S.Nonempty
  · set N0 := S.min' hne
    have hN0_mem : N0 ∈ S := Finset.min'_mem S hne
    have hN0_ge : N ≤ N0 := (hsub N0 hN0_mem).1
    have hN0_mod : N0 % δ = r := (hsub N0 hN0_mem).2
    set M := S.max' hne
    set K := (M - N0) / δ + 1
    let img : Finset Nat := (Finset.range K).image (fun k => N0 + k * δ)
    have hS_sub : S ⊆ img := by
      intro s hs
      have hge : N0 ≤ s := Finset.min'_le S s hs
      have hle : s ≤ M := Finset.le_max' S s hs
      have hmod : s % δ = N0 % δ := by rw [(hsub s hs).2, hN0_mod]
      have hdvd : δ ∣ (s - N0) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
      refine Finset.mem_image.mpr ⟨(s - N0) / δ, Finset.mem_range.mpr ?_, ?_⟩
      · have h1 : (s - N0) / δ ≤ (M - N0) / δ := Nat.div_le_div_right (by omega)
        omega
      · have hmul : ((s - N0) / δ) * δ = s - N0 := Nat.div_mul_cancel hdvd
        omega
    have h1 : (∑ s ∈ S, (s : ℝ) ^ (-(p + 1))) ≤ ∑ s ∈ img, (s : ℝ) ^ (-(p + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun x _ _ => Real.rpow_nonneg (by positivity) _)
    have hinj : Set.InjOn (fun k => N0 + k * δ) (Finset.range K : Set Nat) := by
      intro a _ b _ hab; dsimp only at hab
      have hmul : a * δ = b * δ := by omega
      exact Nat.eq_of_mul_eq_mul_right hδ hmul
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)] at h1
    have h2 := sum_arith_rpow_le hp N0 δ K hδ (by omega)
    have hmono : ((N0 - δ : Nat) : ℝ) ^ (-p) ≤ ((N - δ : Nat) : ℝ) ^ (-p) := by
      have hpos : (0 : ℝ) < ((N - δ : Nat) : ℝ) := by exact_mod_cast (show 0 < N - δ by omega)
      have hle' : ((N - δ : Nat) : ℝ) ≤ ((N0 - δ : Nat) : ℝ) := by exact_mod_cast (show N - δ ≤ N0 - δ by omega)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos p) (Real.rpow_le_rpow hpos.le hle' (by linarith))
    have hdp : 0 ≤ (1 / ((δ : ℝ) * p)) := by positivity
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hmono hdp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hpos : (0 : ℝ) < ((N - δ : Nat) : ℝ) := by exact_mod_cast (show 0 < N - δ by omega)
    positivity

/-- Simple 1-step inverse-square tail bound `∑ s ∈ S, s^(-2) ≤ (1 / δ) * (N - δ)^(-1)`. -/
private theorem sum_congr_set_inv_sq_le (S : Finset Nat) (N δ r : Nat)
    (hδ : 0 < δ) (hN : δ < N) (hsub : ∀ s ∈ S, N ≤ s ∧ s % δ = r) :
    (∑ s ∈ S, (1 : ℝ) / ((s : ℝ) ^ 2)) ≤ (1 / (δ : ℝ)) / ((N - δ : Nat) : ℝ) := by
  have h := sum_congr_set_rpow_le (p := 1) le_rfl S N δ r hδ hN hsub
  have heq : (∑ s ∈ S, (1 : ℝ) / ((s : ℝ) ^ 2)) = ∑ s ∈ S, (s : ℝ) ^ (-((1 : ℝ) + 1)) := by
    apply Finset.sum_congr rfl; intro s hs
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by have := (hsub s hs).1; omega)
    rw [show -((1 : ℝ) + 1) = -((2 : Nat) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast, one_div]
  rw [heq]
  refine h.trans_eq ?_
  have hpos : (0 : ℝ) < ((N - δ : Nat) : ℝ) := by exact_mod_cast (show 0 < N - δ by omega)
  rw [Real.rpow_neg_one, mul_one, ← div_eq_mul_inv]

/-- 4-quarter-shell dyadic octave harmonic bound: `∑_{2^k ≤ s < 2^(k+1)} 1/s ≤ 319/420` for `k ≥ 2`. -/
private theorem sum_octave_inv_le (k : Nat) (hk : 2 ≤ k) :
    (∑ s ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)), (1 : ℝ) / (s : ℝ)) ≤ (319 / 420 : ℝ) := by
  set q := 2 ^ (k - 2)
  have hq : 0 < q := Nat.two_pow_pos (k - 2)
  have h2k : 2 ^ k = 4 * q := by
    have : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add]; congr 1; omega
    omega
  have h2k1 : 2 ^ (k + 1) = 8 * q := by rw [pow_succ]; omega
  rw [h2k, h2k1]
  have hsplit : ∀ a b c : Nat, a ≤ b → b ≤ c →
      (∑ s ∈ Finset.Ico a c, (1 : ℝ) / (s : ℝ)) =
        (∑ s ∈ Finset.Ico a b, (1 : ℝ) / (s : ℝ)) + (∑ s ∈ Finset.Ico b c, (1 : ℝ) / (s : ℝ)) := fun a b c h1 h2 =>
    (Finset.sum_Ico_consecutive (f := fun s => (1 : ℝ) / (s : ℝ)) h1 h2).symm
  rw [hsplit (4 * q) (5 * q) (8 * q) (by omega) (by omega),
      hsplit (5 * q) (6 * q) (8 * q) (by omega) (by omega),
      hsplit (6 * q) (7 * q) (8 * q) (by omega) (by omega)]
  have hseg : ∀ m : Nat, 0 < m →
      (∑ s ∈ Finset.Ico (m * q) ((m + 1) * q), (1 : ℝ) / (s : ℝ)) ≤ (1 : ℝ) / (m : ℝ) := by
    intro m hm
    have hle : ∀ s ∈ Finset.Ico (m * q) ((m + 1) * q), (1 : ℝ) / (s : ℝ) ≤ (1 : ℝ) / ((m * q : Nat) : ℝ) := by
      intro s hs
      have hge : m * q ≤ s := (Finset.mem_Ico.mp hs).1
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hm hq) (by exact_mod_cast hge)
    have hs := Finset.sum_le_sum hle
    rw [Finset.sum_const, Nat.card_Ico, show (m + 1) * q - m * q = q by rw [Nat.add_mul, one_mul]; omega, nsmul_eq_mul] at hs
    refine hs.trans_eq ?_
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    push_cast; field_simp
  have h4 := hseg 4 (by decide)
  have h5 := hseg 5 (by decide)
  have h6 := hseg 6 (by decide)
  have h7 := hseg 7 (by decide)
  simp only [show 4 + 1 = 5 from rfl, show 5 + 1 = 6 from rfl, show 6 + 1 = 7 from rfl, show 7 + 1 = 8 from rfl] at h4 h5 h6 h7
  norm_num at h4 h5 h6 h7 ⊢
  linarith

/-- Octave bound for all `k` (`≤ 1` always). -/
private theorem sum_octave_inv_le_one (k : Nat) :
    (∑ s ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)), (1 : ℝ) / (s : ℝ)) ≤ 1 := by
  have hle : ∀ s ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)), (1 : ℝ) / (s : ℝ) ≤ (1 : ℝ) / ((2 ^ k : Nat) : ℝ) := by
    intro s hs
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.two_pow_pos k) (by exact_mod_cast (Finset.mem_Ico.mp hs).1)
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega, nsmul_eq_mul] at hs
  refine hs.trans_eq ?_
  have hne : ((2 ^ k : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos k))
  field_simp

/-- Count of numbers in `[a, a + 2*n)` with fixed parity `b ∈ {0, 1}` is `n`. -/
private theorem card_Ico_parity (a n b : Nat) (hb : b < 2) :
    ((Finset.Ico a (a + 2 * n)).filter (fun s => s % 2 = b)).card = n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico a (a + 2 * (n + 1)) = insert a (insert (a + 1) (Finset.Ico (a + 2) ((a + 2) + 2 * n))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert, Finset.filter_insert]
    have hna : a ∉ (Finset.Ico (a + 2) (a + 2 + 2 * n)).filter (fun s => s % 2 = b) := by simp
    have hna1 : a + 1 ∉ (Finset.Ico (a + 2) (a + 2 + 2 * n)).filter (fun s => s % 2 = b) := by simp
    have hne : a ≠ a + 1 := by omega
    by_cases hpar : a % 2 = b
    · have hpar1 : (a + 1) % 2 ≠ b := by omega
      rw [if_neg hpar1, if_pos hpar, Finset.card_insert_of_notMem hna, ih (a + 2)]
    · have hpar1 : (a + 1) % 2 = b := by omega
      rw [if_pos hpar1, if_neg hpar, Finset.card_insert_of_notMem hna1, ih (a + 2)]

/-- 4-quarter-shell dyadic octave bound for fixed parity `b ∈ {0, 1}` (`k ≥ 3`): `≤ 319/840`. -/
private theorem sum_octave_parity_inv_le (k b : Nat) (hk : 3 ≤ k) (hb : b < 2) :
    (∑ s ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun s => s % 2 = b), (1 : ℝ) / (s : ℝ)) ≤ (319 / 840 : ℝ) := by
  set q := 2 ^ (k - 2)
  set hq2 := 2 ^ (k - 3)
  have hq_eq : q = 2 * hq2 := by
    have : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by rw [← pow_succ']; congr 1; omega
    exact this
  have hq : 0 < q := Nat.two_pow_pos (k - 2)
  have h2k : 2 ^ k = 4 * q := by
    have : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add]; congr 1; omega
    omega
  have h2k1 : 2 ^ (k + 1) = 8 * q := by rw [pow_succ]; omega
  rw [h2k, h2k1]
  have hsplit : ∀ a b1 c : Nat, a ≤ b1 → b1 ≤ c →
      (∑ s ∈ (Finset.Ico a c).filter (fun s => s % 2 = b), (1 : ℝ) / (s : ℝ)) =
        (∑ s ∈ (Finset.Ico a b1).filter (fun s => s % 2 = b), (1 : ℝ) / (s : ℝ)) +
        (∑ s ∈ (Finset.Ico b1 c).filter (fun s => s % 2 = b), (1 : ℝ) / (s : ℝ)) := by
    intro a b1 c h1 h2
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit (4 * q) (5 * q) (8 * q) (by omega) (by omega),
      hsplit (5 * q) (6 * q) (8 * q) (by omega) (by omega),
      hsplit (6 * q) (7 * q) (8 * q) (by omega) (by omega)]
  have hseg : ∀ m : Nat, 0 < m →
      (∑ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun s => s % 2 = b), (1 : ℝ) / (s : ℝ)) ≤
        (1 : ℝ) / (2 * (m : ℝ)) := by
    intro m hm
    have hle : ∀ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun s => s % 2 = b),
        (1 : ℝ) / (s : ℝ) ≤ (1 : ℝ) / ((m * q : Nat) : ℝ) := by
      intro s hs
      have hge : m * q ≤ s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hm hq) (by exact_mod_cast hge)
    have hs := Finset.sum_le_sum hle
    have hcard : ((Finset.Ico (m * q) ((m + 1) * q)).filter (fun s => s % 2 = b)).card = hq2 := by
      rw [show (m + 1) * q = m * q + 2 * hq2 by rw [Nat.add_mul, one_mul, hq_eq]]
      exact card_Ico_parity (m * q) hq2 b hb
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hs
    refine hs.trans_eq ?_
    have hq2R : (hq2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos (k - 3)))
    rw [hq_eq]; push_cast; field_simp
  have h4 := hseg 4 (by decide)
  have h5 := hseg 5 (by decide)
  have h6 := hseg 6 (by decide)
  have h7 := hseg 7 (by decide)
  simp only [show 4 + 1 = 5 from rfl, show 5 + 1 = 6 from rfl, show 6 + 1 = 7 from rfl, show 7 + 1 = 8 from rfl] at h4 h5 h6 h7
  norm_num at h4 h5 h6 h7 ⊢
  linarith

/-- Fixed-parity harmonic sum over `[2^a, 2^b)` (`3 ≤ a ≤ b`): `≤ (b - a) * 319 / 840`. -/
private theorem sum_Ico_parity_inv_le (a b par : Nat) (ha : 3 ≤ a) (hab : a ≤ b) (hpar : par < 2) :
    (∑ s ∈ (Finset.Ico (2 ^ a) (2 ^ b)).filter (fun s => s % 2 = par), (1 : ℝ) / (s : ℝ)) ≤
      ((b - a : Nat) : ℝ) * (319 / 840 : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : (Finset.Ico (2 ^ a) (2 ^ (a + (d + 1)))).filter (fun s => s % 2 = par) =
        (Finset.Ico (2 ^ a) (2 ^ (a + d))).filter (fun s => s % 2 = par) ∪
        (Finset.Ico (2 ^ (a + d)) (2 ^ (a + d + 1))).filter (fun s => s % 2 = par) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
      have hle : 2 ^ a ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show a + (d + 1) = a + d + 1 by omega]; omega
    rw [hsplit, Finset.sum_union]
    · have ho := sum_octave_parity_inv_le (a + d) par (by omega) hpar
      push_cast; linarith
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega

/-- Fixed-parity harmonic sum over `[2^a, 2^b)` for ANY `a ≤ b` (allows `a < 3` with `+1` fallback). -/
private theorem sum_Ico_parity_inv_le_any (a b par : Nat) (hab : a ≤ b) (hpar : par < 2) :
    (∑ s ∈ (Finset.Ico (2 ^ a) (2 ^ b)).filter (fun s => s % 2 = par), (1 : ℝ) / (s : ℝ)) ≤
      if 3 ≤ a then ((b - a : Nat) : ℝ) * (319 / 840 : ℝ) else ((b - a : Nat) : ℝ) := by
  split_ifs with ha
  · exact sum_Ico_parity_inv_le a b par ha hab hpar
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : (Finset.Ico (2 ^ a) (2 ^ (a + (d + 1)))).filter (fun s => s % 2 = par) =
          (Finset.Ico (2 ^ a) (2 ^ (a + d))).filter (fun s => s % 2 = par) ∪
          (Finset.Ico (2 ^ (a + d)) (2 ^ (a + d + 1))).filter (fun s => s % 2 = par) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
        have hle : 2 ^ a ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [show a + (d + 1) = a + d + 1 by omega]; omega
      rw [hsplit, Finset.sum_union]
      · have hsub : (Finset.Ico (2 ^ (a + d)) (2 ^ (a + d + 1))).filter (fun s => s % 2 = par) ⊆
            Finset.Ico (2 ^ (a + d)) (2 ^ (a + d + 1)) := Finset.filter_subset _ _
        have ho := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)).trans
          (sum_octave_inv_le_one (a + d))
        push_cast; linarith
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega

/-- Odd-integer octave harmonic bound for ALL `k ≥ 1` (`≤ 319/840`). -/
private theorem sum_octave_odd_inv_le (k : Nat) (hk : 1 ≤ k) :
    (∑ s ∈ (Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1))).filter (fun s => s % 2 = 1), (1 : ℝ) / (s : ℝ)) ≤ (319 / 840 : ℝ) := by
  by_cases h1 : k = 1
  · subst h1
    have hf : (Finset.Ico (2 ^ 1 : Nat) (2 ^ 2)).filter (fun s => s % 2 = 1) = {3} := by decide
    rw [hf]; simp; norm_num
  · by_cases h2 : k = 2
    · subst h2
      have hf : (Finset.Ico (2 ^ 2 : Nat) (2 ^ 3)).filter (fun s => s % 2 = 1) = {5, 7} := by decide
      rw [hf]; simp; norm_num
    · exact sum_octave_parity_inv_le k 1 (by omega) (by decide)

/-- Odd-integer harmonic sum over `[2^a, 2^b)` for ALL `a ≤ b`: `≤ (if a = 0 then 3 else 1) * (b - a) * (319 / 840)`. -/
private theorem sum_Ico_odd_inv_le (a b : Nat) (hab : a ≤ b) :
    (∑ s ∈ (Finset.Ico (2 ^ a : Nat) (2 ^ b)).filter (fun s => s % 2 = 1), (1 : ℝ) / (s : ℝ)) ≤
      (if a = 0 then (3 : ℝ) else 1) * (((b - a : Nat) : ℝ) * (319 / 840 : ℝ)) := by
  have hge1 : ∀ a1 b1 : Nat, 1 ≤ a1 → a1 ≤ b1 →
      (∑ s ∈ (Finset.Ico (2 ^ a1 : Nat) (2 ^ b1)).filter (fun s => s % 2 = 1), (1 : ℝ) / (s : ℝ)) ≤
        ((b1 - a1 : Nat) : ℝ) * (319 / 840 : ℝ) := by
    intro a1 b1 ha1 hab1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab1; clear hab1
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : (Finset.Ico (2 ^ a1 : Nat) (2 ^ (a1 + (d + 1)))).filter (fun s => s % 2 = 1) =
          (Finset.Ico (2 ^ a1 : Nat) (2 ^ (a1 + d))).filter (fun s => s % 2 = 1) ∪
          (Finset.Ico (2 ^ (a1 + d) : Nat) (2 ^ (a1 + d + 1))).filter (fun s => s % 2 = 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
        have hle : 2 ^ a1 ≤ 2 ^ (a1 + d) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [show a1 + (d + 1) = a1 + d + 1 by omega]; omega
      rw [hsplit, Finset.sum_union]
      · have ho := sum_octave_odd_inv_le (a1 + d) (by omega)
        push_cast; linarith
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
  split_ifs with ha0
  · subst ha0; rw [Nat.sub_zero]
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hsplit : (Finset.Ico (2 ^ 0 : Nat) (2 ^ b)).filter (fun s => s % 2 = 1) =
          insert 1 ((Finset.Ico (2 ^ 1 : Nat) (2 ^ b)).filter (fun s => s % 2 = 1)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
        have h2b : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ b by omega)
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htail := hge1 1 b le_rfl (by omega)
      have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
      have hsub : ((b - 1 : Nat) : ℝ) = (b : ℝ) - 1 := by
        simpa only [Nat.cast_one] using Nat.cast_sub (show 1 ≤ b by omega)
      rw [hsub] at htail
      norm_num at htail ⊢; linarith
  · rw [one_mul]; exact hge1 a b (by omega) hab

/-- Double harmonic bound for tick-`t` C1 pairs `(u', v)` with `1 ≤ u'`, odd `v ≥ 2^hV`, and `u' * v < 2^(K + hV)`. -/
private theorem sum_double_tick_t_harmonic_le (K hV : Nat) :
    (∑ u' ∈ Finset.Ico (1 : Nat) (2 ^ K),
      ((1 : ℝ) / (u' : ℝ)) *
        ∑ v ∈ (Finset.Ico (2 ^ hV : Nat) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV)),
          (1 : ℝ) / (v : ℝ)) ≤
      (if hV = 0 then (3 : ℝ) else 1) *
        (((319 / 420 : ℝ) * (319 / 840 : ℝ) / 2) * (((K + 1) * (K + 2) : Nat) : ℝ) +
         (319 / 840 : ℝ) * ((K + 1 : Nat) : ℝ)) := by
  by_cases hK0 : K = 0
  · subst hK0; simp; split_ifs <;> positivity
  have hcov : Finset.Ico (1 : Nat) (2 ^ K) = (Finset.range K).biUnion (fun k => Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1))) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨Nat.log 2 x, ?_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) x⟩
      exact Nat.lt_of_not_le (fun hge => by
        have := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge).trans (Nat.pow_log_le_self 2 (by omega))
        omega)
    · rintro ⟨k, hk, h1, h2⟩
      exact ⟨(Nat.one_le_two_pow).trans h1, lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))⟩
  rw [hcov, Finset.sum_biUnion]
  · set fac : ℝ := if hV = 0 then 3 else 1
    have hfac_nn : 0 ≤ fac := by dsimp only [fac]; split_ifs <;> norm_num
    have hper : ∀ k ∈ Finset.range K,
        (∑ u' ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)),
          ((1 : ℝ) / (u' : ℝ)) *
            ∑ v ∈ (Finset.Ico (2 ^ hV : Nat) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV)),
              (1 : ℝ) / (v : ℝ)) ≤
          fac * ((if k < 2 then (1 : ℝ) else (319 / 420 : ℝ)) * (((K - k : Nat) : ℝ) * (319 / 840 : ℝ))) := by
      intro k hk
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hinner : ∀ u' ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)),
          (∑ v ∈ (Finset.Ico (2 ^ hV : Nat) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV)),
            (1 : ℝ) / (v : ℝ)) ≤ fac * (((K - k : Nat) : ℝ) * (319 / 840 : ℝ)) := by
        intro u' hu'
        have hu'_ge : 2 ^ k ≤ u' := (Finset.mem_Ico.mp hu').1
        have hsub : (Finset.Ico (2 ^ hV : Nat) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV)) ⊆
            (Finset.Ico (2 ^ hV : Nat) (2 ^ (hV + (K - k)))).filter (fun v => v % 2 = 1) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_Ico] at hv ⊢
          refine ⟨⟨hv.1.1, ?_⟩, hv.2.1⟩
          have hmul : 2 ^ k * v < 2 ^ k * 2 ^ (hV + (K - k)) := by
            have heq : 2 ^ k * 2 ^ (hV + (K - k)) = 2 ^ (K + hV) := by rw [← pow_add]; congr 1; omega
            rw [heq]; exact lt_of_le_of_lt (Nat.mul_le_mul_right v hu'_ge) hv.2.2
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v : Nat => (1 : ℝ) / (v : ℝ)) hsub (fun (v : Nat) _ _ => by positivity)
        have h2 := sum_Ico_odd_inv_le hV (hV + (K - k)) (by omega)
        rw [Nat.add_sub_cancel_left] at h2
        exact h1.trans h2
      have hsum1 : (∑ u' ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)),
          ((1 : ℝ) / (u' : ℝ)) *
            ∑ v ∈ (Finset.Ico (2 ^ hV : Nat) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV)),
              (1 : ℝ) / (v : ℝ)) ≤
          (∑ u' ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)), (1 : ℝ) / (u' : ℝ)) * (fac * (((K - k : Nat) : ℝ) * (319 / 840 : ℝ))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun u' hu' => mul_le_mul_of_nonneg_left (hinner u' hu') (by positivity))
      have hu_bound : (∑ u' ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1)), (1 : ℝ) / (u' : ℝ)) ≤
          if k < 2 then (1 : ℝ) else (319 / 420 : ℝ) := by
        split_ifs with h2
        · exact sum_octave_inv_le_one k
        · exact sum_octave_inv_le k (by omega)
      exact hsum1.trans ((mul_le_mul_of_nonneg_right hu_bound (by positivity)).trans_eq (by ring))
    have htot := (Finset.sum_le_sum hper).trans_eq (Finset.mul_sum ..).symm
    have htri : (∑ k ∈ Finset.range K, ((K - k : Nat) : ℝ)) = ((K * (K + 1) : Nat) : ℝ) / 2 := by
      have hnat : ∀ N : Nat, 2 * ∑ k ∈ Finset.range N, (N - k) = N * (N + 1) := fun N => by
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          have h1 : 2 * (∑ k ∈ Finset.range n, (n - k) + (n + 1)) = 2 * (∑ k ∈ Finset.range n, (n - k)) + 2 * (n + 1) := by ring
          rw [h1, ih]; ring
      have hR : (2 : ℝ) * (∑ k ∈ Finset.range K, ((K - k : Nat) : ℝ)) = ((K * (K + 1) : Nat) : ℝ) := by
        exact_mod_cast hnat K
      linarith
    have hsplit_k : ∀ k ∈ Finset.range K,
        ((if k < 2 then (1 : ℝ) else (319 / 420 : ℝ)) * (((K - k : Nat) : ℝ) * (319 / 840 : ℝ))) ≤
          ((319 / 420 : ℝ) * (319 / 840 : ℝ)) * ((K - k : Nat) : ℝ) +
          (if k < 2 then (101 / 420 : ℝ) * (319 / 840 : ℝ) * (K : ℝ) else 0) := by
      intro k _
      split_ifs with h2
      · have hle : ((K - k : Nat) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K k
        nlinarith [show (0 : ℝ) ≤ (101 / 420 : ℝ) * (319 / 840 : ℝ) by norm_num]
      · linarith
    have h2 : (∑ k ∈ Finset.range K, (if k < 2 then (1 : ℝ) else (319 / 420 : ℝ)) * (((K - k : Nat) : ℝ) * (319 / 840 : ℝ))) ≤
        ((319 / 420 : ℝ) * (319 / 840 : ℝ) / 2) * (((K + 1) * (K + 2) : Nat) : ℝ) +
        (319 / 840 : ℝ) * ((K + 1 : Nat) : ℝ) := by
      have h2a := Finset.sum_le_sum hsplit_k
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htri] at h2a
      have hsmall : (∑ k ∈ Finset.range K, if k < 2 then (101 / 420 : ℝ) * (319 / 840 : ℝ) * (K : ℝ) else 0) ≤
          (319 / 840 : ℝ) * ((K + 1 : Nat) : ℝ) := by
        have hsub : (Finset.range K).filter (fun k => k < 2) ⊆ Finset.range 2 := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.range K).filter (fun k => k < 2)).card ≤ 2 := by
          exact (Finset.card_le_card hsub).trans (by simp)
        have hcR : (((Finset.range K).filter (fun k => k < 2)).card : ℝ) ≤ 2 := by exact_mod_cast hc
        have hKR : (K : ℝ) ≤ ((K + 1 : Nat) : ℝ) := by push_cast; linarith
        nlinarith [show (0 : ℝ) ≤ (101 / 420 : ℝ) * (319 / 840 : ℝ) * (K : ℝ) by positivity]
      have hKK : ((K * (K + 1) : Nat) : ℝ) ≤ (((K + 1) * (K + 2) : Nat) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul (Nat.le_succ K) (Nat.le_succ (K + 1))
      nlinarith [show (0 : ℝ) ≤ (319 / 420 : ℝ) * (319 / 840 : ℝ) / 2 by norm_num]
    exact htot.trans (mul_le_mul_of_nonneg_left h2 hfac_nn)
  · intro a _ b _ hab
    change Disjoint (Finset.Ico (2 ^ a : Nat) (2 ^ (a + 1))) (Finset.Ico (2 ^ b : Nat) (2 ^ (b + 1)))
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega); omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega); omega

/-! ## Section 2: Certified 8-Piece Upper Bound on `psiB4625_R9` over `[1/3, 2/3]` -/

namespace HPoly

def upB4625A (K : Nat) : FPoly :=
  [(K * 10000, [⟨[0, 1], 1, 0, 0, 1, 2⟩, ⟨[1, 0], 1, 0, 0, 1, 2⟩, ⟨[1, 20, 2], 1, 0, 0, 1, 1⟩] ++ dB6r)]

def upB4625B : FPoly :=
  [(1, [⟨pB4625R9n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 3⟩])]

theorem fEvR_upB4625A (K : Nat) (u v : ℝ) :
    fEvR (upB4625A K) u v = ((K * 10000 : Nat) : ℝ) * u ^ 2 * v ^ 2 * Q_B u v * DR_B6 u v := by
  simp only [upB4625A, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.length_cons, List.length_nil, evalH, Q_B, Int.ofNat_eq_natCast,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    zero_mul, add_zero, zero_add, one_mul, mul_one]
  push_cast; ring

theorem fEvR_upB4625B (u v : ℝ) :
    fEvR upB4625B u v = P_B4625_R9 u v * (u + v) ^ 3 := by
  simp only [upB4625B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    prodEvR, Fac.evR, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    evalH_pB4625R9n, evalH_g11, zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

end HPoly

/-- Generic cone upper bound: on `p1/q1 ≤ u/v ≤ p2/q2`, `psiB4625_R9 u v ≤ (r8*K / 10^7) * (u + v)^(-37/8)`. -/
private theorem psiB4625_cone_le (K B p1 q1 p2 q2 r8 : Nat)
    (hpiece : HPoly.pieceOKF (HPoly.upB4625A K) HPoly.upB4625B 38 B ((p1, q1), (p2, q2)) = true)
    (hr8 : ∀ u v : ℝ, 0 < u → 0 < v → (p1 : ℝ) * v ≤ (q1 : ℝ) * u → (q2 : ℝ) * u ≤ (p2 : ℝ) * v →
      u * v ≤ ((r8 : ℝ) / 10000) ^ 8 * (u + v) ^ 2)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlo : (p1 : ℝ) * v ≤ (q1 : ℝ) * u) (hhi : (q2 : ℝ) * u ≤ (p2 : ℝ) * v) :
    psiB4625_R9 u v ≤ ((r8 * K : Nat) : ℝ) / 10000000 * (u + v) ^ (-(37 / 8 : ℝ)) := by
  have hdet : p1 * q2 < p2 * q1 := by
    simp only [HPoly.pieceOKF, Bool.and_eq_true, decide_eq_true_eq] at hpiece
    exact hpiece.1.1.1.1.1
  have hdetR : (0 : ℝ) < (p2 : ℝ) * (q1 : ℝ) - (p1 : ℝ) * (q2 : ℝ) := by
    have : ((p1 * q2 : Nat) : ℝ) < ((p2 * q1 : Nat) : ℝ) := by exact_mod_cast hdet
    push_cast at this; linarith
  set dt := (p2 : ℝ) * (q1 : ℝ) - (p1 : ℝ) * (q2 : ℝ)
  set S := ((q1 : ℝ) * u - (p1 : ℝ) * v) / dt
  set T := ((p2 : ℝ) * v - (q2 : ℝ) * u) / dt
  have hS : 0 ≤ S := div_nonneg (by linarith) hdetR.le
  have hT : 0 ≤ T := div_nonneg (by linarith) hdetR.le
  have hu_eq : u = (p2 : ℝ) * S + (p1 : ℝ) * T := by simp only [S, T]; field_simp; ring
  have hv_eq : v = (q2 : ℝ) * S + (q1 : ℝ) * T := by simp only [S, T]; field_simp; ring
  have hpol := HPoly.pieceOKF_sound (HPoly.upB4625A K) HPoly.upB4625B 38 B p1 q1 p2 q2 hpiece S T hS hT
  rw [← hu_eq, ← hv_eq, HPoly.fEvR_upB4625A, HPoly.fEvR_upB4625B] at hpol
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR : 0 < DR_B6 u v := DR_B6_pos hu hv
  have hrat : P_B4625_R9 u v / (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * DR_B6 u v * Q_B u v) ≤
      ((K : ℝ) / 1000) / (u + v) ^ 5 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpol' : P_B4625_R9 u v * (u + v) ^ 3 ≤ ((K : ℝ) * 10000) * u ^ 2 * v ^ 2 * Q_B u v * DR_B6 u v := by
      simpa [Nat.cast_mul] using hpol
    nlinarith [sq_nonneg (u + v)]
  have hfrac8 : (u * v * (u + v)) ^ (1 / 8 : ℝ) ≤ ((r8 : ℝ) / 10000) * (u + v) ^ (3 / 8 : ℝ) := by
    have h1 := hr8 u v hu hv hlo hhi
    have h2 : u * v * (u + v) ≤ ((r8 : ℝ) / 10000) ^ 8 * (u + v) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u + v)
      linarith [show ((r8 : ℝ) / 10000) ^ 8 * (u + v) ^ 2 * (u + v) = ((r8 : ℝ) / 10000) ^ 8 * (u + v) ^ 3 by ring]
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    refine h3.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((r8 : ℝ) / 10000) 8, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (u + v) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpsi : psiB4625_R9 u v = (u * v * (u + v)) ^ (1 / 8 : ℝ) *
      (P_B4625_R9 u v / (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * DR_B6 u v * Q_B u v)) := by
    unfold psiB4625_R9; ring
  have hrat_nn : 0 ≤ P_B4625_R9 u v / (10000000 * u ^ 2 * v ^ 2 * (u + v) ^ 2 * DR_B6 u v * Q_B u v) := by
    have hpos_p := psiB4625_R9_pos hu hv
    rw [hpsi] at hpos_p
    exact ((mul_pos_iff_of_pos_left (by positivity)).mp hpos_p).le
  rw [hpsi]
  have hprod := mul_le_mul hfrac8 hrat hrat_nn (by positivity)
  refine hprod.trans_eq ?_
  have hpow : (u + v) ^ (3 / 8 : ℝ) / (u + v) ^ 5 = (u + v) ^ (-(37 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast (u + v) 5, ← Real.rpow_sub (by positivity)]; norm_num
  rw [Nat.cast_mul]; field_simp [show (u + v) ^ 5 ≠ 0 by positivity]
  rw [← hpow]; field_simp [show (u + v) ^ 5 ≠ 0 by positivity]; ring

-- Certified 8-piece constants for `psiB4625_R9` on `u / (u + v) ∈ [1/3, 2/3]` (`u / v ∈ [1/2, 2/1]`).
private theorem upB4625_p0 : HPoly.pieceOKF (HPoly.upB4625A 366870) HPoly.upB4625B 38 405 ((1, 2), (3, 5)) = true := by decide +kernel
private theorem upB4625_p1 : HPoly.pieceOKF (HPoly.upB4625A 342363) HPoly.upB4625B 38 438 ((3, 5), (5, 7)) = true := by decide +kernel
private theorem upB4625_p2 : HPoly.pieceOKF (HPoly.upB4625A 328534) HPoly.upB4625B 38 471 ((5, 7), (11, 13)) = true := by decide +kernel
private theorem upB4625_p3 : HPoly.pieceOKF (HPoly.upB4625A 325660) HPoly.upB4625B 38 454 ((11, 13), (1, 1)) = true := by decide +kernel
private theorem upB4625_p4 : HPoly.pieceOKF (HPoly.upB4625A 335756) HPoly.upB4625B 38 454 ((1, 1), (13, 11)) = true := by decide +kernel
private theorem upB4625_p5 : HPoly.pieceOKF (HPoly.upB4625A 354491) HPoly.upB4625B 38 471 ((13, 11), (7, 5)) = true := by decide +kernel
private theorem upB4625_p6 : HPoly.pieceOKF (HPoly.upB4625A 383935) HPoly.upB4625B 38 439 ((7, 5), (5, 3)) = true := by decide +kernel
private theorem upB4625_p7 : HPoly.pieceOKF (HPoly.upB4625A 427880) HPoly.upB4625B 38 405 ((5, 3), (2, 1)) = true := by decide +kernel

private theorem uv_le_quad_cone {p1 q1 p2 q2 : Nat} {c u v : ℝ} (hlo : (p1 : ℝ) * v ≤ (q1 : ℝ) * u)
    (hhi : (q2 : ℝ) * u ≤ (p2 : ℝ) * v) (h1 : (p1 : ℝ) * (q1 : ℝ) ≤ c * ((p1 : ℝ) + (q1 : ℝ)) ^ 2)
    (h2 : (p2 : ℝ) * (q2 : ℝ) ≤ c * ((p2 : ℝ) + (q2 : ℝ)) ^ 2)
    (h1pos : 0 < p1 + q1) (h2pos : 0 < p2 + q2)
    (hmid : (p1 : ℝ) ≤ (q1 : ℝ) ∧ (q2 : ℝ) ≤ (p2 : ℝ) → (1 / 4 : ℝ) ≤ c)
    (hu : 0 < u) (hv : 0 < v) : u * v ≤ c * (u + v) ^ 2 := by
  by_cases h14 : (1 / 4 : ℝ) ≤ c
  · nlinarith [sq_nonneg (u - v)]
  · push_neg at h14
    by_cases hle : u ≤ v
    · by_cases hpq2 : (p2 : ℝ) ≤ (q2 : ℝ)
      · have hprod : 0 ≤ ((p2 : ℝ) * v - (q2 : ℝ) * u) * ((q2 : ℝ) * v - (p2 : ℝ) * u) := by
          have hA : 0 ≤ (p2 : ℝ) * v - (q2 : ℝ) * u := by linarith
          have hB : 0 ≤ (q2 : ℝ) * v - (p2 : ℝ) * u := by nlinarith
          exact mul_nonneg hA hB
        have hid : (p2 : ℝ) * (q2 : ℝ) * (u + v) ^ 2 - u * v * ((p2 : ℝ) + (q2 : ℝ)) ^ 2 =
            ((p2 : ℝ) * v - (q2 : ℝ) * u) * ((q2 : ℝ) * v - (p2 : ℝ) * u) := by ring
        have hpos : 0 < ((p2 : ℝ) + (q2 : ℝ)) ^ 2 := by
          have : (0 : ℝ) < (p2 : ℝ) + (q2 : ℝ) := by exact_mod_cast h2pos
          positivity
        nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (u + v))]
      · push_neg at hpq2
        have hnot1 : ¬ ((p1 : ℝ) ≤ (q1 : ℝ)) := fun h => by linarith [hmid ⟨h, hpq2.le⟩]
        push_neg at hnot1
        nlinarith
    · push_neg at hle
      by_cases hpq1 : (q1 : ℝ) ≤ (p1 : ℝ)
      · have hprod : 0 ≤ ((q1 : ℝ) * u - (p1 : ℝ) * v) * ((p1 : ℝ) * u - (q1 : ℝ) * v) := by
          have hA : 0 ≤ (q1 : ℝ) * u - (p1 : ℝ) * v := by linarith
          have hB : 0 ≤ (p1 : ℝ) * u - (q1 : ℝ) * v := by nlinarith
          exact mul_nonneg hA hB
        have hid : (p1 : ℝ) * (q1 : ℝ) * (u + v) ^ 2 - u * v * ((p1 : ℝ) + (q1 : ℝ)) ^ 2 =
            ((q1 : ℝ) * u - (p1 : ℝ) * v) * ((p1 : ℝ) * u - (q1 : ℝ) * v) := by ring
        have hpos : 0 < ((p1 : ℝ) + (q1 : ℝ)) ^ 2 := by
          have : (0 : ℝ) < (p1 : ℝ) + (q1 : ℝ) := by exact_mod_cast h1pos
          positivity
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (u + v))]
      · push_neg at hpq1
        have hnot2 : ¬ ((q2 : ℝ) ≤ (p2 : ℝ)) := fun h => by linarith [hmid ⟨hpq1.le, h⟩]
        push_neg at hnot2
        nlinarith

/-- Concrete 8-piece rational bounds on `psiB4625_R9 u v` for each `1/24`-width subinterval of `y = u/(u+v) ∈ [1/3, 2/3]`. -/
private def pieceC (idx : Fin 8) : ℝ :=
  match idx with
  | ⟨0, _⟩ => (8342 * 366870 : Nat) / 10000000
  | ⟨1, _⟩ => (8380 * 342363 : Nat) / 10000000
  | ⟨2, _⟩ => (8402 * 328534 : Nat) / 10000000
  | ⟨3, _⟩ => (8409 * 325660 : Nat) / 10000000
  | ⟨4, _⟩ => (8409 * 335756 : Nat) / 10000000
  | ⟨5, _⟩ => (8402 * 354491 : Nat) / 10000000
  | ⟨6, _⟩ => (8380 * 383935 : Nat) / 10000000
  | ⟨7, _⟩ => (8342 * 427880 : Nat) / 10000000

private theorem psiB4625_piece_le (idx : Fin 8) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlo : (((8 + idx.val : Nat) : ℝ) / 24) * (u + v) ≤ u)
    (hhi : u ≤ (((9 + idx.val : Nat) : ℝ) / 24) * (u + v)) :
    psiB4625_R9 u v ≤ pieceC idx * (u + v) ^ (-(37 / 8 : ℝ)) := by
  fin_cases idx <;> dsimp only [pieceC] at hlo hhi ⊢ <;> norm_num at hlo hhi
  · exact psiB4625_cone_le 366870 405 1 2 3 5 8342 upB4625_p0
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun h => by norm_num at h) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)
  · exact psiB4625_cone_le 342363 438 3 5 5 7 8380 upB4625_p1
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun h => by norm_num at h) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)
  · exact psiB4625_cone_le 328534 471 5 7 11 13 8402 upB4625_p2
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun h => by norm_num at h) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)
  · exact psiB4625_cone_le 325660 454 11 13 1 1 8409 upB4625_p3
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun _ => by norm_num) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)
  · exact psiB4625_cone_le 335756 454 1 1 13 11 8409 upB4625_p4
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun _ => by norm_num) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)
  · exact psiB4625_cone_le 354491 471 13 11 7 5 8402 upB4625_p5
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun h => by norm_num at h) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)
  · exact psiB4625_cone_le 383935 439 7 5 5 3 8380 upB4625_p6
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun h => by norm_num at h) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)
  · exact psiB4625_cone_le 427880 405 5 3 2 1 8342 upB4625_p7
      (fun u v hu hv h1 h2 => uv_le_quad_cone h1 h2 (by norm_num) (by norm_num) (by decide) (by decide) (fun h => by norm_num at h) hu hv)
      hu hv (by push_cast; linarith) (by push_cast; linarith)

/-! ## Section 3: 3-State `{Bal, C1, C2}` Automaton & Multiplicative Decay -/

def inBal (u v : Nat) : Prop := v ≤ 2 * u ∧ u ≤ 2 * v
def inC1 (u v : Nat) : Prop := 2 * u < v
def inC2 (u v : Nat) : Prop := 2 * v < u

private theorem region_trichotomy (u v : Nat) : inBal u v ∨ inC1 u v ∨ inC2 u v := by
  unfold inBal inC1 inC2; omega

private theorem bal_sq_le_mul {u v : Nat} (h : inBal u v) : 2 * (u + v) ^ 2 ≤ 9 * (u * v) := by
  unfold inBal at h
  have h1 : 0 ≤ (2 * (u : Int) - (v : Int)) * (2 * (v : Int) - (u : Int)) := by
    have ha : 0 ≤ 2 * (u : Int) - (v : Int) := by omega
    have hb : 0 ≤ 2 * (v : Int) - (u : Int) := by omega
    exact mul_nonneg ha hb
  zify; nlinarith

/-- On every Skywalk step, `2 * u' * v' ≤ u * v`. -/
private theorem step_uv_mul_le (z : SkywalkNat.State) :
    2 * ((SkywalkNat.step z).u * (SkywalkNat.step z).v) ≤ z.u * z.v := by
  unfold SkywalkNat.step
  split_ifs with h0 h2 hge
  · simp [h0]
  · simp only
    have h1 : 2 * (z.u / 2) = z.u := by omega
    calc 2 * (z.u / 2 * z.v) = (2 * (z.u / 2)) * z.v := by ring
      _ ≤ z.u * z.v := le_of_eq (by rw [h1])
  · simp only
    have h1 : 2 * ((z.u - z.v) / 2) ≤ z.u - z.v := Nat.mul_div_le (z.u - z.v) 2
    calc 2 * ((z.u - z.v) / 2 * z.v) = (2 * ((z.u - z.v) / 2)) * z.v := by ring
      _ ≤ (z.u - z.v) * z.v := Nat.mul_le_mul_right z.v h1
      _ ≤ z.u * z.v := Nat.mul_le_mul_right z.v (Nat.sub_le z.u z.v)
  · simp only
    have h1 : 2 * ((z.v - z.u) / 2) ≤ z.v - z.u := Nat.mul_div_le (z.v - z.u) 2
    calc 2 * ((z.v - z.u) / 2 * z.u) = (2 * ((z.v - z.u) / 2)) * z.u := by ring
      _ ≤ (z.v - z.u) * z.u := Nat.mul_le_mul_right z.u h1
      _ ≤ z.v * z.u := Nat.mul_le_mul_right z.u (Nat.sub_le z.v z.u)
      _ = z.u * z.v := Nat.mul_comm z.v z.u

/-- Iterated multiplicative decay: `2^k * (u_k * v_k) ≤ u_0 * v_0`. -/
private theorem iter_uv_mul_pow_le (z : SkywalkNat.State) (k : Nat) :
    2 ^ k * ((SkywalkNat.step^[k] z).u * (SkywalkNat.step^[k] z).v) ≤ z.u * z.v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have h1 := step_uv_mul_le (SkywalkNat.step^[k] z)
    calc 2 ^ k * 2 * ((SkywalkNat.step (SkywalkNat.step^[k] z)).u * (SkywalkNat.step (SkywalkNat.step^[k] z)).v)
        = 2 ^ k * (2 * ((SkywalkNat.step (SkywalkNat.step^[k] z)).u * (SkywalkNat.step (SkywalkNat.step^[k] z)).v)) := by ring
      _ ≤ 2 ^ k * ((SkywalkNat.step^[k] z).u * (SkywalkNat.step^[k] z).v) := Nat.mul_le_mul_left _ h1
      _ ≤ z.u * z.v := ih

/-- `Bal` can never step directly to `C2`. -/
private theorem step_from_Bal_not_C2 (z : SkywalkNat.State) (hbal : inBal z.u z.v) :
    ¬ inC2 (SkywalkNat.step z).u (SkywalkNat.step z).v := by
  unfold inBal inC2 SkywalkNat.step at *
  split_ifs <;> first | omega | (dsimp only; omega)

/-- From `C1` (`2*u < v`, `u > 0`, `v` odd): `.O0` is impossible; `.E` stays in `C1`; `.O1` leaves `C1`. -/
private theorem step_from_C1 (z : SkywalkNat.State) (hu : 0 < z.u) (hvodd : z.v % 2 = 1) (hc1 : inC1 z.u z.v) :
    (z.u % 2 = 0 ∧ stepKind z = .E ∧ SkywalkNat.step z = ⟨z.u / 2, z.v⟩ ∧ inC1 (SkywalkNat.step z).u (SkywalkNat.step z).v) ∨
    (z.u % 2 = 1 ∧ stepKind z = .O1 ∧ SkywalkNat.step z = ⟨(z.v - z.u) / 2, z.u⟩ ∧ ¬ inC1 (SkywalkNat.step z).u (SkywalkNat.step z).v) := by
  have hne : z.u ≠ 0 := by omega
  have hlt : ¬ (z.v ≤ z.u) := by unfold inC1 at hc1; omega
  by_cases he : z.u % 2 = 0
  · left
    have hsk : stepKind z = .E := by unfold stepKind; simp [he]
    have hst : SkywalkNat.step z = ⟨z.u / 2, z.v⟩ := by unfold SkywalkNat.step; simp [hne, he]
    exact ⟨he, hsk, hst, by unfold inC1 at hc1 ⊢; simp only [hst]; omega⟩
  · right
    have hsk : stepKind z = .O1 := by unfold stepKind; simp [he, hlt]
    have hst : SkywalkNat.step z = ⟨(z.v - z.u) / 2, z.u⟩ := by unfold SkywalkNat.step; simp [hne, he, hlt]
    exact ⟨by omega, hsk, hst, by unfold inC1 at hc1 ⊢; simp only [hst]; omega⟩

/-- From `C2` (`2*v < u`, `u > 0`, `v` odd): `.O1` is impossible; `v` is fixed; `2*u' ≤ u`; never steps to `C1`. -/
private theorem step_from_C2 (z : SkywalkNat.State) (hu : 0 < z.u) (hvodd : z.v % 2 = 1) (hc2 : inC2 z.u z.v) :
    (stepKind z = .E ∨ stepKind z = .O0) ∧
    (SkywalkNat.step z).v = z.v ∧
    2 * (SkywalkNat.step z).u ≤ z.u ∧
    ¬ inC1 (SkywalkNat.step z).u (SkywalkNat.step z).v := by
  have hne : z.u ≠ 0 := by omega
  have hle : z.v ≤ z.u := by unfold inC2 at hc2; omega
  by_cases he : z.u % 2 = 0
  · have hsk : stepKind z = .E := by unfold stepKind; simp [he]
    have hst : SkywalkNat.step z = ⟨z.u / 2, z.v⟩ := by unfold SkywalkNat.step; simp [hne, he]
    exact ⟨Or.inl hsk, by rw [hst], by rw [hst]; dsimp only; omega, by rw [hst]; unfold inC1; dsimp only; unfold inC2 at hc2; omega⟩
  · have hsk : stepKind z = .O0 := by unfold stepKind; simp [he, hle]
    have hst : SkywalkNat.step z = ⟨(z.u - z.v) / 2, z.v⟩ := by unfold SkywalkNat.step; simp [hne, he, hle]
    exact ⟨Or.inr hsk, by rw [hst], by rw [hst]; dsimp only; omega, by rw [hst]; unfold inC1; dsimp only; unfold inC2 at hc2; omega⟩

/-- Iterated `C1` run: if `k` consecutive states `0..k` stay in `C1` (with `u_k > 0`), all `k` steps are `.E`,
    `2^k ∣ u_0`, `u_k = u_0 / 2^k`, and `v_k = v_0`. -/
private theorem iter_C1_allE (z : SkywalkNat.State) (k : Nat) (hv0 : 0 < z.v) (hvodd : z.v % 2 = 1)
    (halive : 0 < (SkywalkNat.step^[k] z).u)
    (hc1 : ∀ m ≤ k, inC1 (SkywalkNat.step^[m] z).u (SkywalkNat.step^[m] z).v) :
    traceKinds z k = List.replicate k .E ∧
    2 ^ k * (SkywalkNat.step^[k] z).u = z.u ∧
    (SkywalkNat.step^[k] z).v = z.v := by
  induction k generalizing z with
  | zero => simp [traceKinds]
  | succ k ih =>
    have hu0 : 0 < z.u := iter_alive_of_u_ne_zero z (Nat.zero_le (k + 1)) (Nat.ne_of_gt halive)
    have h0 := step_from_C1 z hu0 hvodd (hc1 0 (Nat.zero_le _))
    have hc1_1 : inC1 (SkywalkNat.step z).u (SkywalkNat.step z).v := by
      simpa only [Function.iterate_one] using hc1 1 (by omega)
    rcases h0 with ⟨he, hsk, hst, _⟩ | ⟨_, _, _, hnc1⟩
    · have hv1 := SkywalkNat.step_v_odd_pos z hv0 hvodd
      have halive' : 0 < (SkywalkNat.step^[k] (SkywalkNat.step z)).u := by
        simpa only [Function.iterate_succ_apply] using halive
      have hc1' : ∀ m ≤ k, inC1 (SkywalkNat.step^[m] (SkywalkNat.step z)).u (SkywalkNat.step^[m] (SkywalkNat.step z)).v := by
        intro m hm; simpa only [Function.iterate_succ_apply] using hc1 (m + 1) (by omega)
      obtain ⟨htr, hu_eq, hv_eq⟩ := ih (SkywalkNat.step z) hv1.1 hv1.2 halive' hc1'
      refine ⟨by rw [traceKinds, hsk, htr]; rfl, ?_, ?_⟩
      · rw [Function.iterate_succ_apply, pow_succ]
        have hst_u : (SkywalkNat.step z).u = z.u / 2 := by rw [hst]
        rw [hst_u] at hu_eq
        have : 2 ^ k * 2 * (SkywalkNat.step^[k] (SkywalkNat.step z)).u = 2 * (2 ^ k * (SkywalkNat.step^[k] (SkywalkNat.step z)).u) := by ring
        omega
      · rw [Function.iterate_succ_apply, hv_eq, hst]
    · exact absurd hc1_1 hnc1

/-- Iterated `C2` run: if `r` consecutive states `0..r` stay in `C2` (with `u_r > 0`), all steps are in `{.E, .O0}`,
    `2^r * u_r ≤ u_0`, and `v_r = v_0`. -/
private theorem iter_C2_halves (z : SkywalkNat.State) (r : Nat) (hv0 : 0 < z.v) (hvodd : z.v % 2 = 1)
    (halive : 0 < (SkywalkNat.step^[r] z).u)
    (hc2 : ∀ m < r, inC2 (SkywalkNat.step^[m] z).u (SkywalkNat.step^[m] z).v) :
    (∀ k ∈ traceKinds z r, k = .E ∨ k = .O0) ∧
    2 ^ r * (SkywalkNat.step^[r] z).u ≤ z.u ∧
    (SkywalkNat.step^[r] z).v = z.v := by
  induction r generalizing z with
  | zero => simp [traceKinds]
  | succ r ih =>
    have hu0 : 0 < z.u := iter_alive_of_u_ne_zero z (Nat.zero_le (r + 1)) (Nat.ne_of_gt halive)
    obtain ⟨hsk, hv1_eq, hu1_le, _⟩ := step_from_C2 z hu0 hvodd (hc2 0 (by omega))
    have hv1 := SkywalkNat.step_v_odd_pos z hv0 hvodd
    have halive' : 0 < (SkywalkNat.step^[r] (SkywalkNat.step z)).u := by
      simpa only [Function.iterate_succ_apply] using halive
    have hc2' : ∀ m < r, inC2 (SkywalkNat.step^[m] (SkywalkNat.step z)).u (SkywalkNat.step^[m] (SkywalkNat.step z)).v := by
      intro m hm; simpa only [Function.iterate_succ_apply] using hc2 (m + 1) (by omega)
    obtain ⟨htr, hu_le, hv_eq⟩ := ih (SkywalkNat.step z) hv1.1 hv1.2 halive' hc2'
    refine ⟨?_, ?_, ?_⟩
    · intro k hk; rw [traceKinds] at hk; rcases List.mem_cons.mp hk with rfl | hk'
      · exact hsk
      · exact htr k hk'
    · rw [Function.iterate_succ_apply, pow_succ]
      calc 2 ^ r * 2 * (SkywalkNat.step^[r] (SkywalkNat.step z)).u
          = 2 * (2 ^ r * (SkywalkNat.step^[r] (SkywalkNat.step z)).u) := by ring
        _ ≤ 2 * (SkywalkNat.step z).u := Nat.mul_le_mul_left 2 hu_le
        _ ≤ z.u := hu1_le
    · rw [Function.iterate_succ_apply, hv_eq, hv1_eq]

/-- Helper: count of integers `u` in `[a, b]` divisible by `M > 0` is `≤ (b - a) / M + 1`. -/
private theorem card_Icc_dvd_le (a b M : Nat) (hM : 0 < M) :
    (((Finset.Icc a b).filter (fun u => M ∣ u)).card : ℝ) ≤ ((b - a : Nat) : ℝ) / (M : ℝ) + 1 := by
  set S := (Finset.Icc a b).filter (fun u => M ∣ u)
  by_cases hne : S.Nonempty
  · set u0 := S.min' hne
    have hu0_mem : u0 ∈ S := Finset.min'_mem S hne
    have hu0_a : a ≤ u0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu0_mem).1).1
    have hu0_dvd : M ∣ u0 := (Finset.mem_filter.mp hu0_mem).2
    have hsub : S.image (fun u => (u - u0) / M) ⊆ Finset.range ((b - a) / M + 1) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      have hu_b : u ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
      have h1 : (u - u0) / M ≤ (b - a) / M := Nat.div_le_div_right (by omega)
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun u => (u - u0) / M) (S : Set Nat) := by
      intro u1 hu1 u2 hu2 heq; dsimp only at heq
      have hu1' : u1 ∈ S := Finset.mem_coe.mp hu1
      have hu2' : u2 ∈ S := Finset.mem_coe.mp hu2
      have h1 : u0 ≤ u1 := Finset.min'_le S u1 hu1'
      have h2 : u0 ≤ u2 := Finset.min'_le S u2 hu2'
      have hd1 : M ∣ (u1 - u0) := Nat.dvd_sub (Finset.mem_filter.mp hu1').2 hu0_dvd
      have hd2 : M ∣ (u2 - u0) := Nat.dvd_sub (Finset.mem_filter.mp hu2').2 hu0_dvd
      have hm1 : ((u1 - u0) / M) * M = u1 - u0 := Nat.div_mul_cancel hd1
      have hm2 : ((u2 - u0) / M) * M = u2 - u0 := Nat.div_mul_cancel hd2
      have hsub_eq : u1 - u0 = u2 - u0 := by rw [← hm1, ← hm2, heq]
      omega
    have hcard : S.card ≤ (b - a) / M + 1 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdiv : (((b - a) / M : Nat) : ℝ) ≤ ((b - a : Nat) : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hM)]
      exact_mod_cast Nat.div_mul_le_self (b - a) M
    have hcR : (S.card : ℝ) ≤ (((b - a) / M : Nat) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Helper: count of integers `u` in `[a, b]` congruent to `r` mod `M > 0` is `≤ (b - a) / M + 1`. -/
private theorem card_Icc_mod_le (a b M r : Nat) (hM : 0 < M) :
    (((Finset.Icc a b).filter (fun u => u % M = r)).card : ℝ) ≤ ((b - a : Nat) : ℝ) / (M : ℝ) + 1 := by
  set S := (Finset.Icc a b).filter (fun u => u % M = r)
  by_cases hne : S.Nonempty
  · set u0 := S.min' hne
    have hu0_mem : u0 ∈ S := Finset.min'_mem S hne
    have hu0_a : a ≤ u0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu0_mem).1).1
    have hu0_mod : u0 % M = r := (Finset.mem_filter.mp hu0_mem).2
    have hsub : S.image (fun u => (u - u0) / M) ⊆ Finset.range ((b - a) / M + 1) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      have hu_b : u ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
      have h1 : (u - u0) / M ≤ (b - a) / M := Nat.div_le_div_right (by omega)
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun u => (u - u0) / M) (S : Set Nat) := by
      intro u1 hu1 u2 hu2 heq; dsimp only at heq
      have hu1' : u1 ∈ S := Finset.mem_coe.mp hu1
      have hu2' : u2 ∈ S := Finset.mem_coe.mp hu2
      have h1 : u0 ≤ u1 := Finset.min'_le S u1 hu1'
      have h2 : u0 ≤ u2 := Finset.min'_le S u2 hu2'
      have hm1 : u1 % M = u0 % M := by rw [(Finset.mem_filter.mp hu1').2, hu0_mod]
      have hm2 : u2 % M = u0 % M := by rw [(Finset.mem_filter.mp hu2').2, hu0_mod]
      have hd1 : M ∣ (u1 - u0) := Nat.dvd_of_mod_eq_zero (by rw [Nat.sub_mod_eq_zero_of_mod_eq hm1])
      have hd2 : M ∣ (u2 - u0) := Nat.dvd_of_mod_eq_zero (by rw [Nat.sub_mod_eq_zero_of_mod_eq hm2])
      have hmul1 : ((u1 - u0) / M) * M = u1 - u0 := Nat.div_mul_cancel hd1
      have hmul2 : ((u2 - u0) / M) * M = u2 - u0 := Nat.div_mul_cancel hd2
      have hsub_eq : u1 - u0 = u2 - u0 := by rw [← hmul1, ← hmul2, heq]
      omega
    have hcard : S.card ≤ (b - a) / M + 1 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hdiv : (((b - a) / M : Nat) : ℝ) ≤ ((b - a : Nat) : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hM)]
      exact_mod_cast Nat.div_mul_le_self (b - a) M
    have hcR : (S.card : ℝ) ≤ (((b - a) / M : Nat) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ## Section 4: Balanced-Interior, Harmonic, Tick-`t`, and Pure-Forward Workhorse Theorems -/

/-- Convenience constants matching the 8 certified pieces on `[1/3, 2/3]`. -/
private def C4625_L : ℝ := (pieceC ⟨0, by decide⟩ + pieceC ⟨1, by decide⟩ + pieceC ⟨2, by decide⟩ + pieceC ⟨3, by decide⟩) / 4
private def C4625_ALL : ℝ := (∑ idx : Fin 8, pieceC idx) / 8
private def C4625_MAX : ℝ := pieceC ⟨7, by decide⟩

private theorem pieceC_le_MAX (idx : Fin 8) : pieceC idx ≤ C4625_MAX := by
  unfold C4625_MAX; fin_cases idx <;> (dsimp only [pieceC]; norm_num)

private theorem pieceC_nonneg (idx : Fin 8) : 0 ≤ pieceC idx := by
  fin_cases idx <;> (unfold pieceC; norm_num)

/-- Common `x ∉ S1_tilde_R10 m` consequences at tick `t = 1 + m`: `2 * p < 3 * C_t * D_t` and `8 * u_t * v_t ≤ 3 * p`. -/
private theorem not_S1_uv_le_quarter_p {m x : Nat}
    (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) (hxodd : x % 2 = 1)
    (halive : 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hnS1 : x ∉ S1_tilde_R10 m) :
    2 * ECDSAAdd.p < 3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).1 *
                          (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) (1 + m))).2) ∧
    8 * ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u *
         (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p := by
  set t := 1 + m
  have hCD := not_S1_tilde_3CD_gt_2p hx0 hxp hxodd halive hnS1
  have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd
    (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt halive))
  have hdot := runF_runB_dot (traceKinds (SkywalkNat.init x ECDSAAdd.p) t) 0 1
    (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
    (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
  rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
  set a := (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
    (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
  set b := (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 *
    (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
  have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by
    have hz : ((a : Int) - (b : Int)) ^ 2 ≥ 0 := sq_nonneg _; zify; nlinarith
  have hab : a + b = ECDSAAdd.p := hdot
  rw [hab, sq] at h4ab
  have hmul : 4 * (3 * ((runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2)) *
      ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
       (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) = 3 * (4 * a * b) := by
    dsimp only [a, b]; ring
  exact ⟨hCD, by nlinarith [p_pos]⟩

/-- Helper: for any `(u, v)` with `0 < u`, `0 < v`, and `8 * u * v ≤ 3 * p`, `p / (2*u*v) + 1 ≤ (7/8) * 2^256 / (u*v)`. -/
private theorem fiber_three_quarter_le {u v : Nat} (hu : 0 < u) (hv : 0 < v) (h8 : 8 * (u * v) ≤ 3 * ECDSAAdd.p) :
    ((ECDSAAdd.p / (2 * u * v) + 1 : Nat) : ℝ) ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) := by
  have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := by positivity
  have hdiv : ((ECDSAAdd.p / (2 * u * v) : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]
    have hm := Nat.div_mul_le_self ECDSAAdd.p (2 * u * v)
    have hmR : ((ECDSAAdd.p / (2 * u * v) : Nat) : ℝ) * ((2 * u * v : Nat) : ℝ) ≤ (ECDSAAdd.p : ℝ) := by exact_mod_cast hm
    push_cast at hmR; linarith
  have hp_le : (ECDSAAdd.p : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast p_lt_256.le
  have h8R : 8 * ((u : ℝ) * (v : ℝ)) ≤ 3 * (ECDSAAdd.p : ℝ) := by exact_mod_cast h8
  have h1 : (1 : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) := by
    rw [le_div_iff₀ huv_pos]; linarith
  have h2 : (ECDSAAdd.p : ℝ) / (2 * ((u : ℝ) * (v : ℝ))) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) := by
    rw [show (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) = (2 : ℝ) ^ 256 / (2 * ((u : ℝ) * (v : ℝ))) by ring]
    exact div_le_div_of_nonneg_right hp_le (by positivity)
  have hcast : ((ECDSAAdd.p / (2 * u * v) + 1 : Nat) : ℝ) = ((ECDSAAdd.p / (2 * u * v) : Nat) : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith [show (1 / 2 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) +
      (3 / 8 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) =
      (7 / 8 : ℝ) * (2 : ℝ) ^ 256 / ((u : ℝ) * (v : ℝ)) by ring]

/-- Trace prefix at tick `j ≥ 1` for odd `x ∈ (0, p)` always has `C_j > 0` and `C_j % 2 = 0`. -/
private theorem odd_trace_C_pos_even {x j : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) (hxodd : x % 2 = 1) (hj : 1 ≤ j) :
    traceKinds (SkywalkNat.init x ECDSAAdd.p) j =
      .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1) ∧
    0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) j)).1 ∧
    (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) j)).1 % 2 = 0 := by
  have hj1 : j = 1 + (j - 1) := by omega
  have hsk0 : stepKind (SkywalkNat.init x ECDSAAdd.p) = .O1 := by
    unfold stepKind SkywalkNat.init; dsimp only
    have h1 : x % 2 ≠ 0 := by omega
    have h2 : ¬ (ECDSAAdd.p ≤ x) := by omega
    simp [h1, h2]
  have htr : traceKinds (SkywalkNat.init x ECDSAAdd.p) j =
      .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1) := by
    conv_lhs => rw [hj1, traceKinds_add]
    simp [traceKinds, hsk0]
  rw [htr]
  have hpos := runF_pos (traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1))
    (by decide : 0 < 2) (by decide : 0 < 1)
  have hev := (runF_coprime_even_odd (traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1))
    (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).2.1
  exact ⟨rfl, hpos.1, hev⟩

/-- Workhorse 1: Shared-`T0` backward `psiB4625_R9` cardinality bound for ANY endpoint set `U` at tick `j = t + Lb`. -/
private theorem bal_S3_card_bound (m Lb : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (U : Finset (Nat × Nat)) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u,
       (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U ∧
      T0 < ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                       ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * rhoB4625_R9 ^ Lb *
      (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) := by
  set t := 1 + m
  set j := t + Lb
  let fU : Nat → Nat × Nat := fun x =>
    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
  have hcovU : S ⊆ U.biUnion (fun uv => S.filter (fun x => fU x = uv)) := by
    intro x hx; exact Finset.mem_biUnion.mpr ⟨fU x, (hS x hx).2.2.2.2.1, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hsumU : (S.card : ℝ) ≤ ∑ uv ∈ U, ((S.filter (fun x => fU x = uv)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcovU).trans Finset.card_biUnion_le
  have hper_uv : ∀ uv ∈ U,
      ((S.filter (fun x => fU x = uv)).card : ℝ) ≤
        ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * rhoB4625_R9 ^ Lb *
          (if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) := by
    intro uv _
    set Suv := S.filter (fun x => fU x = uv)
    by_cases hne_uv : Suv.Nonempty
    · obtain ⟨x0, hx0⟩ := hne_uv
      have hx0S := (Finset.mem_filter.mp hx0).1
      have hfx0 : fU x0 = uv := (Finset.mem_filter.mp hx0).2
      have hu_pos : 0 < uv.1 := by rw [← hfx0]; exact (hS x0 hx0S).2.2.2.1
      have hv_pos : 0 < uv.2 := by
        rw [← hfx0]; exact (SkywalkNat.iter_valid j (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd).1
      rw [if_pos ⟨hu_pos, hv_pos⟩]
      let fB : Nat → List StepKind := fun x => (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb).reverse
      have hfib := card_le_list_sum_fiber Suv (pathsOf allKinds Lb) fB
        (fun x _ => mem_pathsOf_all (by simp [fB, traceKinds_length]))
      have hper_γ : ∀ γ ∈ pathsOf allKinds Lb,
          ((Suv.filter (fun x => fB x = γ)).card : ℝ) ≤
            ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB4625_R9 ((runBL uv γ).1 : ℝ) ((runBL uv γ).2 : ℝ) := by
        intro γ _
        set F := Suv.filter (fun x => fB x = γ)
        have huv_pos := runBL_pos γ hu_pos hv_pos
        have huR : (0 : ℝ) < ((runBL uv γ).1 : ℝ) := by exact_mod_cast huv_pos.1
        have hvR : (0 : ℝ) < ((runBL uv γ).2 : ℝ) := by exact_mod_cast huv_pos.2
        by_cases hFne : F.Nonempty
        · obtain ⟨x1, hx1F⟩ := hFne
          have hx1Suv := (Finset.mem_filter.mp hx1F).1
          have hx1S := (Finset.mem_filter.mp hx1Suv).1
          set uv_t := runBL uv γ
          have hstate_all : ∀ x ∈ F, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨uv_t.1, uv_t.2⟩ := by
            intro x hxF
            have hxSuv := (Finset.mem_filter.mp hxF).1
            have hxS := (Finset.mem_filter.mp hxSuv).1
            have hfu_x : fU x = uv := (Finset.mem_filter.mp hxSuv).2
            have hfb_x : fB x = γ := (Finset.mem_filter.mp hxF).2
            have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
            have halive : ∀ k < Lb, 0 < (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
              intro k hk; rw [← Function.iterate_add_apply]
              exact iter_alive_of_u_ne_zero _ (show k + t ≤ j by omega) (Nat.ne_of_gt (hS x hxS).2.2.2.1)
            have hB := runB_traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb hval.1 hval.2.1 halive
            rw [← Function.iterate_add_apply, show Lb + t = j by omega] at hB
            have hpair : ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
                          (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) = uv := hfu_x
            rw [hpair] at hB
            have hrev : runB uv (traceKinds (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) Lb) = uv_t := by
              dsimp only [uv_t]; rw [← hfb_x]; exact (runBL_reverse uv _).symm
            rw [hrev] at hB
            exact SkywalkNat.State.ext (congrArg Prod.fst hB).symm (congrArg Prod.snd hB).symm
          have h1facts := hS x1 hx1S
          obtain ⟨hx1_0, hx1_p⟩ := Finset.mem_Ioo.mp h1facts.1
          have hval1 := SkywalkNat.iter_valid t (SkywalkNat.init x1 ECDSAAdd.p) p_pos p_odd
          have hcop_t : uv_t.1.Coprime uv_t.2 := by
            have hg := hval1.2.2.trans (canonical_coprime_p hx1_0 hx1_p); rw [hstate_all x1 hx1F] at hg; exact hg
          have hvodd_t : uv_t.2 % 2 = 1 := by
            have ho := hval1.2.1; rw [hstate_all x1 hx1F] at ho; exact ho
          have hcardR : (F.card : ℝ) ≤ (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) :=
            backward_state_fiber_card_3CD_gt_2p F
              (fun x hx => Finset.mem_Ioo.mp (hS x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
              ⟨1, fun x hx => (hS x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2.1⟩
              t uv_t.1 uv_t.2 huv_pos.1 huv_pos.2 hvodd_t hcop_t
              (fun x hx => by
                have hxf := hS x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
                obtain ⟨hx0', hxp'⟩ := Finset.mem_Ioo.mp hxf.1
                have hC := odd_trace_C_pos_even hx0' hxp' hxf.2.1 (by omega : 1 ≤ t)
                have halive_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u :=
                  iter_alive_of_u_ne_zero _ (show t ≤ j by omega) (Nat.ne_of_gt hxf.2.2.2.1)
                have hCD := (not_S1_uv_le_quarter_p hx0' hxp' hxf.2.1 halive_t hxf.2.2.1).1
                exact ⟨hstate_all x hx, hC.2.1, hC.2.2, hCD⟩)
          have hpsi1 := h1facts.2.2.2.2.2
          rw [hstate_all x1 hx1F] at hpsi1
          have hinv : (1 : ℝ) / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) ≤ psiB4625_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0 := by
            rw [div_le_div_iff₀ (mul_pos huR hvR) hT0, one_mul]
            linarith [show psiB4625_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) * ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) =
              (uv_t.1 : ℝ) * (uv_t.2 : ℝ) * psiB4625_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) by ring]
          calc (F.card : ℝ)
              ≤ (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) := hcardR
            _ = ((13 / 24 : ℝ) * (2 : ℝ) ^ 256) * ((1 : ℝ) / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) := by ring
            _ ≤ ((13 / 24 : ℝ) * (2 : ℝ) ^ 256) * (psiB4625_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0) :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB4625_R9 (uv_t.1 : ℝ) (uv_t.2 : ℝ) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
          have := psiB4625_R9_pos huR hvR; positivity
      have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
      rw [list_sum_mul_left] at h1
      have hsumB := sum_pathsAll_B psiB4625_R9 rhoB4625_R9 (by unfold rhoB4625_R9; norm_num)
        (fun _ _ hu hv => psiB4625_R9_contract hu hv) Lb uv.1 uv.2 hu_pos hv_pos
      calc (Suv.card : ℝ)
          ≤ ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) *
              ((pathsOf allKinds Lb).map (fun γ => psiB4625_R9 ((runBL uv γ).1 : ℝ) ((runBL uv γ).2 : ℝ))).sum := h1
        _ ≤ ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * (psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) * rhoB4625_R9 ^ Lb) :=
              mul_le_mul_of_nonneg_left hsumB (by positivity)
        _ = ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 / T0) * rhoB4625_R9 ^ Lb * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_uv, Finset.card_empty, Nat.cast_zero]
      split_ifs with hpos
      · have := psiB4625_R9_pos (Nat.cast_pos.mpr hpos.1) (Nat.cast_pos.mpr hpos.2)
        have hrb : 0 ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
        positivity
      · simp
  have htot := hsumU.trans (Finset.sum_le_sum hper_uv)
  rw [← Finset.mul_sum] at htot
  exact htot

/-- Workhorse 2: Direct harmonic bound for ANY balanced endpoint set `U` at tick `j ≥ 1` with `8 * u_j * v_j ≤ 3 * p`. -/
private theorem bal_harm_fiber_bound (j : Nat) (hj : 1 ≤ j) (U : Finset (Nat × Nat)) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p ∧
      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
       (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U) :
    (S.card : ℝ) ≤ (63 / 16 : ℝ) * (2 : ℝ) ^ 256 *
      ∑ uv ∈ U, if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0 := by
  let fU : Nat → Nat × Nat := fun x =>
    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
  have hcovU : S ⊆ U.biUnion (fun uv => S.filter (fun x => fU x = uv)) := by
    intro x hx; exact Finset.mem_biUnion.mpr ⟨fU x, (hS x hx).2.2.2.2.2, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hsumU : (S.card : ℝ) ≤ ∑ uv ∈ U, ((S.filter (fun x => fU x = uv)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcovU).trans Finset.card_biUnion_le
  have hper_uv : ∀ uv ∈ U,
      ((S.filter (fun x => fU x = uv)).card : ℝ) ≤
        (63 / 16 : ℝ) * (2 : ℝ) ^ 256 * (if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) := by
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
      have hbal : inBal uv.1 uv.2 := by rw [← hfx0]; exact hf0.2.2.2.1
      have h8 : 8 * (uv.1 * uv.2) ≤ 3 * ECDSAAdd.p := by rw [← hfx0]; exact hf0.2.2.2.2.1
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
          have hC := odd_trace_C_pos_even hx0' hxp' hxf.2.1 hj
          exact ⟨hst, hC.2.1, hC.2.2⟩)
      have h78 := (Nat.cast_le.mpr hcard).trans (fiber_three_quarter_le hu_pos hv_pos h8)
      have hsq : 2 * ((uv.1 + uv.2 : Nat) : ℝ) ^ 2 ≤ 9 * ((uv.1 : ℝ) * (uv.2 : ℝ)) := by
        have := bal_sq_le_mul hbal; exact_mod_cast this
      rw [if_pos (by omega : 0 < uv.1 + uv.2)]
      have huv_pos : (0 : ℝ) < (uv.1 : ℝ) * (uv.2 : ℝ) := by positivity
      have hs_pos : (0 : ℝ) < ((uv.1 + uv.2 : Nat) : ℝ) ^ 2 := by positivity
      have hinv : (1 : ℝ) / ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤ (9 / 2 : ℝ) * ((1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2)) := by
        rw [show (9 / 2 : ℝ) * ((1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2)) = 9 / (2 * (((uv.1 + uv.2 : Nat) : ℝ) ^ 2)) by ring]
        rw [div_le_div_iff₀ huv_pos (by positivity)]; linarith
      calc (F.card : ℝ)
          ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ)) := h78
        _ = ((7 / 8 : ℝ) * (2 : ℝ) ^ 256) * ((1 : ℝ) / ((uv.1 : ℝ) * (uv.2 : ℝ))) := by ring
        _ ≤ ((7 / 8 : ℝ) * (2 : ℝ) ^ 256) * ((9 / 2 : ℝ) * ((1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (63 / 16 : ℝ) * (2 : ℝ) ^ 256 * ((1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2)) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      split_ifs <;> positivity
  have htot := hsumU.trans (Finset.sum_le_sum hper_uv)
  rw [← Finset.mul_sum] at htot
  exact htot

private theorem finset_sum_biUnion_le_r10 {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

/-- Workhorse 3: Tick-`t` C1 double harmonic cardinality bound (`2^s_div ∣ u_t`, `v_t ≥ 2^hV`, `x ∉ S1_tilde_R10 m`). -/
private theorem tick_t_c1_card_bound (m s_div hV : Nat) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ s_div ∣ (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ hV ≤ (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v) :
    (S.card : ℝ) ≤
      if 255 < s_div + hV then 0
      else
        let K := 255 - s_div - hV
        (2 : ℝ) ^ 256 * ((if hV = 0 then (3 : ℝ) else 1) * (2 : ℝ) ^ (-(s_div : Int)) *
          (((13 * 319 * 319 : ℝ) / (24 * 420 * 840 * 2)) * (((K + 1) * (K + 2) : Nat) : ℝ) +
           ((13 * 319 : ℝ) / (24 * 840)) * ((K + 1 : Nat) : ℝ))) := by
  set t := 1 + m
  have h2p : ∀ x ∈ S,
      2 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) < 2 ^ 256 := by
    intro x hx
    have hf := hS x hx
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
    have h8 := (not_S1_uv_le_quarter_p hx0 hxp hf.2.1 hf.2.2.2.1 hf.2.2.1).2
    change 8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p at h8
    have hp := p_lt_256
    omega
  by_cases hgt : 255 < s_div + hV
  · rw [if_pos hgt]
    have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hf := hS x hx
      have hu_ge : 2 ^ s_div ≤ (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u :=
        Nat.le_of_dvd hf.2.2.2.1 hf.2.2.2.2.1
      have hmul : 2 ^ 256 ≤ 2 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
          (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) := by
        have h1 : 2 ^ 256 ≤ 2 ^ 1 * (2 ^ s_div * 2 ^ hV) := by
          rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ^ 256 ≤ 2 * (2 ^ s_div * 2 ^ hV) := h1
          _ ≤ 2 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                   (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul hu_ge hf.2.2.2.2.2)
      have := h2p x hx; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hgt]; dsimp only
    set K := 255 - s_div - hV
    have hK_eq : K + hV = 255 - s_div := by omega
    let U : Finset (Nat × Nat) :=
      (Finset.Ico 1 (2 ^ K)).biUnion (fun u' =>
        ((Finset.Ico (2 ^ hV) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV))).image
          (fun v => (2 ^ s_div * u', v)))
    let fU : Nat → Nat × Nat := fun x =>
      ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u,
       (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v)
    have hmemU : ∀ x ∈ S, fU x ∈ U := by
      intro x hx
      have hf := hS x hx
      set u := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u
      set v := (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
      set u' := u / 2 ^ s_div
      have hu_eq : 2 ^ s_div * u' = u := Nat.mul_div_cancel' hf.2.2.2.2.1
      have hu'_pos : 1 ≤ u' := by
        have hu0 : 0 < u := hf.2.2.2.1
        by_contra h0
        have hu'0 : u' = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
        rw [hu'0, mul_zero] at hu_eq
        exact (Nat.ne_of_gt hu0) hu_eq.symm
      have hprod_lt : u' * v < 2 ^ (K + hV) := by
        have h2 : 2 * (u * v) < 2 ^ 256 := h2p x hx
        have heq : 2 ^ 256 = 2 * (2 ^ s_div * 2 ^ (K + hV)) := by
          calc (2 : Nat) ^ 256 = 2 ^ (1 + (s_div + (K + hV))) := by congr 1; omega
            _ = 2 * (2 ^ s_div * 2 ^ (K + hV)) := by rw [pow_add, pow_add, pow_one]
        rw [heq, ← hu_eq] at h2
        have h2' : 2 * (2 ^ s_div * (u' * v)) < 2 * (2 ^ s_div * 2 ^ (K + hV)) := by
          simpa [mul_assoc] using h2
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h2')
      have hu'_lt : u' < 2 ^ K := by
        have : u' * 2 ^ hV < 2 ^ K * 2 ^ hV := by
          rw [← pow_add]; exact lt_of_le_of_lt (Nat.mul_le_mul_left u' hf.2.2.2.2.2) hprod_lt
        exact Nat.lt_of_mul_lt_mul_right this
      have hv_lt : v < 2 ^ (K + hV) := lt_of_le_of_lt (Nat.le_mul_of_pos_left v hu'_pos) hprod_lt
      have hv_odd : v % 2 = 1 := (SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
      refine Finset.mem_biUnion.mpr ⟨u', Finset.mem_Ico.mpr ⟨hu'_pos, hu'_lt⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hf.2.2.2.2.2, hv_lt⟩, hv_odd, hprod_lt⟩, ?_⟩⟩
      exact Prod.ext hu_eq rfl
    have hcovU : S ⊆ U.biUnion (fun uv => S.filter (fun x => fU x = uv)) := by
      intro x hx; exact Finset.mem_biUnion.mpr ⟨fU x, hmemU x hx, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hsumU : (S.card : ℝ) ≤ ∑ uv ∈ U, ((S.filter (fun x => fU x = uv)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcovU).trans Finset.card_biUnion_le
    have hper_uv : ∀ uv ∈ U, ((S.filter (fun x => fU x = uv)).card : ℝ) ≤
        (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ)) := by
      intro uv _
      set F := S.filter (fun x => fU x = uv)
      by_cases hne : F.Nonempty
      · obtain ⟨x0, hx0⟩ := hne
        have hx0S := (Finset.mem_filter.mp hx0).1
        have hfx0 : fU x0 = uv := (Finset.mem_filter.mp hx0).2
        have hf0 := hS x0 hx0S
        obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp hf0.1
        have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
        have hst0 : SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p) = ⟨uv.1, uv.2⟩ :=
          SkywalkNat.State.ext (congrArg Prod.fst hfx0) (congrArg Prod.snd hfx0)
        have hu_pos : 0 < uv.1 := by rw [← hfx0]; exact hf0.2.2.2.1
        have hv_pos : 0 < uv.2 := by rw [← hfx0]; exact hval0.1
        have hv_odd : uv.2 % 2 = 1 := by rw [← hfx0]; exact hval0.2.1
        have hcop : uv.1.Coprime uv.2 := by
          have hg := hval0.2.2.trans (canonical_coprime_p hx0_0 hx0_p); rw [hst0] at hg; exact hg
        exact backward_state_fiber_card_3CD_gt_2p F
          (fun x hx => Finset.mem_Ioo.mp (hS x (Finset.mem_filter.mp hx).1).1)
          ⟨1, fun x hx => (hS x (Finset.mem_filter.mp hx).1).2.1⟩
          t uv.1 uv.2 hu_pos hv_pos hv_odd hcop
          (fun x hx => by
            have hxf := hS x (Finset.mem_filter.mp hx).1
            obtain ⟨hx0', hxp'⟩ := Finset.mem_Ioo.mp hxf.1
            have hfx : fU x = uv := (Finset.mem_filter.mp hx).2
            have hst : SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨uv.1, uv.2⟩ :=
              SkywalkNat.State.ext (congrArg Prod.fst hfx) (congrArg Prod.snd hfx)
            have hC := odd_trace_C_pos_even hx0' hxp' hxf.2.1 (by omega : 1 ≤ t)
            have hCD := (not_S1_uv_le_quarter_p hx0' hxp' hxf.2.1 hxf.2.2.2.1 hxf.2.2.1).1
            exact ⟨hst, hC.2.1, hC.2.2, hCD⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum1 := hsumU.trans (Finset.sum_le_sum hper_uv)
    have hbi : (∑ uv ∈ U, (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ))) ≤
        ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 * (2 : ℝ) ^ (-(s_div : Int))) *
          ∑ u' ∈ Finset.Ico (1 : Nat) (2 ^ K), ((1 : ℝ) / (u' : ℝ)) *
            ∑ v ∈ (Finset.Ico (2 ^ hV) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV)),
              (1 : ℝ) / (v : ℝ) := by
      have hbu := finset_sum_biUnion_le_r10 (Finset.Ico (1 : Nat) (2 ^ K))
        (fun u' => ((Finset.Ico (2 ^ hV) (2 ^ (K + hV))).filter (fun v => v % 2 = 1 ∧ u' * v < 2 ^ (K + hV))).image
          (fun v => (2 ^ s_div * u', v)))
        (fun uv => (13 / 24 : ℝ) * (2 : ℝ) ^ 256 / ((uv.1 : ℝ) * (uv.2 : ℝ))) (fun _ => by positivity)
      refine hbu.trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u' hu'
      rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.snd hab)]
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v hv
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [zpow_neg, zpow_natCast]; field_simp
    have hdbl := sum_double_tick_t_harmonic_le K hV
    have htot := hsum1.trans (hbi.trans (mul_le_mul_of_nonneg_left hdbl (by positivity)))
    refine htot.trans_eq ?_; ring

/-! ## Section 4b: 8-Piece Balanced Sums, 4-Quarter-Octave `s^(-13/8)`, Global `S2`, and `R2_big` Bounds -/

/-- Interval covering of `inBal u (s - u)` by 8 pieces of width `≤ s / 24`. -/
private theorem bal_mem_piece {s u : Nat} (hu : 1 ≤ u) (hus : u ≤ s) (hbal : inBal u (s - u)) :
    ∃ idx : Fin 8, ((8 + idx.val) * s + 23) / 24 ≤ u ∧ u ≤ ((9 + idx.val) * s) / 24 := by
  unfold inBal at hbal
  have hlo : 8 * s ≤ 24 * u := by omega
  have hhi : 24 * u ≤ 16 * s := by omega
  by_cases h0 : 24 * u ≤ 9 * s
  · exact ⟨⟨0, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h1 : 24 * u ≤ 10 * s
  · exact ⟨⟨1, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h2 : 24 * u ≤ 11 * s
  · exact ⟨⟨2, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h3 : 24 * u ≤ 12 * s
  · exact ⟨⟨3, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h4 : 24 * u ≤ 13 * s
  · exact ⟨⟨4, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h5 : 24 * u ≤ 14 * s
  · exact ⟨⟨5, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h6 : 24 * u ≤ 15 * s
  · exact ⟨⟨6, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  exact ⟨⟨7, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩

private theorem bal_left_mem_piece {s u : Nat} (hu : 1 ≤ u) (hus : u ≤ s) (hbal : inBal u (s - u)) (hlt : u < s - u) :
    ∃ idx : Fin 4, ((8 + idx.val) * s + 23) / 24 ≤ u ∧ u ≤ ((9 + idx.val) * s) / 24 := by
  unfold inBal at hbal
  have hlo : 8 * s ≤ 24 * u := by omega
  have hhi : 24 * u ≤ 12 * s := by omega
  by_cases h0 : 24 * u ≤ 9 * s
  · exact ⟨⟨0, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h1 : 24 * u ≤ 10 * s
  · exact ⟨⟨1, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  by_cases h2 : 24 * u ≤ 11 * s
  · exact ⟨⟨2, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩
  exact ⟨⟨3, by decide⟩, by dsimp only; omega, by dsimp only; omega⟩

private theorem piece_width_le (s k : Nat) :
    (((((9 + k) * s) / 24 - ((8 + k) * s + 23) / 24 : Nat) : ℝ)) ≤ (s : ℝ) / 24 := by
  have hstep : (9 + k) * s = (8 + k) * s + s := by ring
  have hnat : 24 * (((9 + k) * s) / 24 - ((8 + k) * s + 23) / 24) ≤ s := by rw [hstep]; omega
  have hR : (24 : ℝ) * ((((9 + k) * s) / 24 - ((8 + k) * s + 23) / 24 : Nat) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnat
  linarith

private theorem psiB4625_of_piece_Icc (s : Nat) (hs : 3 ≤ s) (idx : Fin 8) (u : Nat)
    (ha : ((8 + idx.val) * s + 23) / 24 ≤ u) (hb : u ≤ ((9 + idx.val) * s) / 24) :
    0 < u ∧ 0 < s - u ∧ psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) ≤ pieceC idx * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
  have hloN : (8 + idx.val) * s ≤ 24 * u := by omega
  have hhiN : 24 * u ≤ (9 + idx.val) * s := by omega
  have h8s : 8 * s ≤ (8 + idx.val) * s := Nat.mul_le_mul_right s (by omega)
  have h16s : (9 + idx.val) * s ≤ 16 * s := Nat.mul_le_mul_right s (by have := idx.isLt; omega)
  have hu0 : 0 < u := by omega
  have hv0 : 0 < s - u := by omega
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu0
  have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast hv0
  have hsumR : (u : ℝ) + ((s - u : Nat) : ℝ) = (s : ℝ) := by exact_mod_cast (show u + (s - u) = s by omega)
  have hloR : (((8 + idx.val : Nat) : ℝ) / 24) * ((u : ℝ) + ((s - u : Nat) : ℝ)) ≤ (u : ℝ) := by
    rw [hsumR]; have h1 : ((8 + idx.val : Nat) : ℝ) * (s : ℝ) ≤ 24 * (u : ℝ) := by exact_mod_cast hloN
    linarith
  have hhiR : (u : ℝ) ≤ (((9 + idx.val : Nat) : ℝ) / 24) * ((u : ℝ) + ((s - u : Nat) : ℝ)) := by
    rw [hsumR]; have h1 : 24 * (u : ℝ) ≤ ((9 + idx.val : Nat) : ℝ) * (s : ℝ) := by exact_mod_cast hhiN
    linarith
  have hpsi := psiB4625_piece_le idx huR hvR hloR hhiR
  rw [hsumR] at hpsi
  exact ⟨hu0, hv0, hpsi⟩

/-- Fixed-`s` 8-piece bound for Case A (`inBal u (s-u)` and `s - u` odd). -/
private theorem sum_bal_psiB4625_fixed_s_A (s : Nat) (hs : 3 ≤ s) :
    (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1),
      psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
      ((s : ℝ) / 6 * C4625_ALL + 8 * C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
  let S := (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1)
  let P : Fin 8 → Finset Nat := fun idx =>
    (Finset.Icc (((8 + idx.val) * s + 23) / 24) (((9 + idx.val) * s) / 24)).filter (fun u => u % 2 = (s + 1) % 2)
  have hsub : S ⊆ Finset.univ.biUnion P := by
    intro u hu
    have hf := Finset.mem_filter.mp hu
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hf.1
    obtain ⟨idx, ha, hb⟩ := bal_mem_piece h1 h2 hf.2.1
    exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hb⟩, by omega⟩⟩
  have hpos : ∀ u ∈ Finset.univ.biUnion P, 0 ≤ psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
    intro u hu
    obtain ⟨idx, _, hmem⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
    have h0 := psiB4625_of_piece_Icc s hs idx u ha hb
    exact (psiB4625_R9_pos (by exact_mod_cast h0.1) (by exact_mod_cast h0.2.1)).le
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hpos u hu)
  have h2 : (∑ u ∈ Finset.univ.biUnion P, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
      ∑ idx : Fin 8, ∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
    -- Local induction over Finset.univ via `finset_sum_biUnion_le_r10` (extended with 0 outside P):
    have hnon : ∀ u, 0 ≤ if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0 := by
      intro u; split_ifs with h
      · exact (psiB4625_R9_pos (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast (show 0 < s - u by omega))).le
      · exact le_rfl
    have heq1 : (∑ u ∈ Finset.univ.biUnion P, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) =
        ∑ u ∈ Finset.univ.biUnion P, if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro u hu
      obtain ⟨idx, _, hmem⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1
      have h0 := psiB4625_of_piece_Icc s hs idx u ha hb
      rw [if_pos ⟨h0.1, by omega⟩]
    have heq2 : (∑ idx : Fin 8, ∑ u ∈ P idx, if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ∑ idx : Fin 8, ∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      apply Finset.sum_congr rfl; intro idx _
      apply Finset.sum_congr rfl; intro u hu
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      have h0 := psiB4625_of_piece_Icc s hs idx u ha hb
      rw [if_pos ⟨h0.1, by omega⟩]
    rw [heq1, ← heq2]
    exact finset_sum_biUnion_le_r10 Finset.univ P _ hnon
  have hper : ∀ idx : Fin 8,
      (∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
        (((s : ℝ) / 48) * pieceC idx + C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
    intro idx
    have hpt : ∀ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) ≤ pieceC idx * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
      intro u hu
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      exact (psiB4625_of_piece_Icc s hs idx u ha hb).2.2
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard := card_Icc_mod_le (((8 + idx.val) * s + 23) / 24) (((9 + idx.val) * s) / 24) 2 ((s + 1) % 2) (by decide)
    have hw := piece_width_le s idx.val
    have hcard' : ((P idx).card : ℝ) ≤ (s : ℝ) / 48 + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcard' (mul_nonneg (pieceC_nonneg idx) (Real.rpow_nonneg (Nat.cast_nonneg s) (-(37 / 8 : ℝ))))
    have hmax : pieceC idx ≤ C4625_MAX := pieceC_le_MAX idx
    calc (∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ))
        ≤ ((P idx).card : ℝ) * (pieceC idx * (s : ℝ) ^ (-(37 / 8 : ℝ))) := hsum
      _ ≤ ((s : ℝ) / 48 + 1) * (pieceC idx * (s : ℝ) ^ (-(37 / 8 : ℝ))) := hmul
      _ ≤ (((s : ℝ) / 48) * pieceC idx + C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
            have hpow : 0 ≤ (s : ℝ) ^ (-(37 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg s) _
            nlinarith
  have h3 := (h1.trans h2).trans (Finset.sum_le_sum (fun idx _ => hper idx))
  refine h3.trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold C4625_ALL; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Fixed-`s` 4-piece bound for Case E (`inBal u (s-u)`, `u < s - u`, `2^cong ∣ u`, `s` odd). -/
private theorem sum_bal_psiB4625_fixed_s_E (s cong : Nat) (hs : 3 ≤ s) :
    (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u),
      psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
      ((s : ℝ) / 6 / (2 : ℝ) ^ cong * C4625_L + 4 * C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
  let S := (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)
  let P : Fin 4 → Finset Nat := fun idx =>
    (Finset.Icc (((8 + idx.val) * s + 23) / 24) (((9 + idx.val) * s) / 24)).filter (fun u => 2 ^ cong ∣ u)
  have hsub : S ⊆ Finset.univ.biUnion P := by
    intro u hu
    have hf := Finset.mem_filter.mp hu
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hf.1
    obtain ⟨idx, ha, hb⟩ := bal_left_mem_piece h1 h2 hf.2.1 hf.2.2.1
    exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hb⟩, hf.2.2.2⟩⟩
  have hnon : ∀ u, 0 ≤ if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0 := by
    intro u; split_ifs with h
    · exact (psiB4625_R9_pos (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast (show 0 < s - u by omega))).le
    · exact le_rfl
  have h1 : (∑ u ∈ S, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
      ∑ idx : Fin 4, ∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
    have heqS : (∑ u ∈ S, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) =
        ∑ u ∈ S, if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro u hu
      have hf := Finset.mem_filter.mp hu; obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp hf.1
      have := hf.2.2.1; rw [if_pos ⟨h1', by omega⟩]
    have heqP : (∑ idx : Fin 4, ∑ u ∈ P idx, if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ∑ idx : Fin 4, ∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      apply Finset.sum_congr rfl; intro idx _
      apply Finset.sum_congr rfl; intro u hu
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      have h0 := psiB4625_of_piece_Icc s hs ⟨idx.val, by omega⟩ u ha hb
      rw [if_pos ⟨h0.1, by omega⟩]
    rw [heqS, ← heqP]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnon u)).trans
      (finset_sum_biUnion_le_r10 Finset.univ P _ hnon)
  have hper : ∀ idx : Fin 4,
      (∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
        (((s : ℝ) / 24 / (2 : ℝ) ^ cong) * pieceC ⟨idx.val, by omega⟩ + C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
    intro idx
    have hpt : ∀ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) ≤ pieceC ⟨idx.val, by omega⟩ * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
      intro u hu
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      exact (psiB4625_of_piece_Icc s hs ⟨idx.val, by omega⟩ u ha hb).2.2
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard := card_Icc_dvd_le (((8 + idx.val) * s + 23) / 24) (((9 + idx.val) * s) / 24) (2 ^ cong) (Nat.two_pow_pos cong)
    have hw := piece_width_le s idx.val
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ cong := by positivity
    have hcard' : ((P idx).card : ℝ) ≤ (s : ℝ) / 24 / (2 : ℝ) ^ cong + 1 := by
      have hdiv := div_le_div_of_nonneg_right hw h2pos.le
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hcard; linarith
    have hmul := mul_le_mul_of_nonneg_right hcard' (mul_nonneg (pieceC_nonneg ⟨idx.val, by omega⟩) (Real.rpow_nonneg (Nat.cast_nonneg s) (-(37 / 8 : ℝ))))
    have hmax := pieceC_le_MAX ⟨idx.val, by omega⟩
    have hpow : 0 ≤ (s : ℝ) ^ (-(37 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg s) _
    calc (∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ))
        ≤ ((P idx).card : ℝ) * (pieceC ⟨idx.val, by omega⟩ * (s : ℝ) ^ (-(37 / 8 : ℝ))) := hsum
      _ ≤ ((s : ℝ) / 24 / (2 : ℝ) ^ cong + 1) * (pieceC ⟨idx.val, by omega⟩ * (s : ℝ) ^ (-(37 / 8 : ℝ))) := hmul
      _ ≤ (((s : ℝ) / 24 / (2 : ℝ) ^ cong) * pieceC ⟨idx.val, by omega⟩ + C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by nlinarith
  have h2 := h1.trans (Finset.sum_le_sum (fun idx _ => hper idx))
  refine h2.trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : Nat) = 3 from rfl, nsmul_eq_mul, Nat.cast_ofNat]
  unfold C4625_L; ring

/-- Fixed-`s` 8-piece bound for Case O (`inBal u (s-u)`, `u, s-u` odd, `2^cong ∣ |2u - s|`, `cong ≥ 1`). -/
private theorem sum_bal_psiB4625_fixed_s_O (s cong : Nat) (hs : 3 ≤ s) (hc : 1 ≤ cong) :
    (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
        (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))),
      psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
      ((if cong = 1 then (s : ℝ) / 6 else (s : ℝ) / 3 / (2 : ℝ) ^ (cong - 1)) * C4625_ALL + 8 * C4625_MAX) *
        (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
  let M : Nat := if cong = 1 then 2 else 2 ^ (cong - 1)
  let r0 : Nat := if cong = 1 then 1 else (s / 2) % 2 ^ (cong - 1)
  have hM : 0 < M := by dsimp only [M]; split_ifs <;> positivity
  let S := (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
      (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))
  let P : Fin 8 → Finset Nat := fun idx =>
    (Finset.Icc (((8 + idx.val) * s + 23) / 24) (((9 + idx.val) * s) / 24)).filter (fun u => u % M = r0)
  have hsub : S ⊆ Finset.univ.biUnion P := by
    intro u hu
    have hf := Finset.mem_filter.mp hu
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hf.1
    obtain ⟨idx, ha, hb⟩ := bal_mem_piece h1 h2 hf.2.1
    refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hb⟩, ?_⟩⟩
    dsimp only [M, r0]
    split_ifs with hc1
    · exact hf.2.2.1
    · have hs_even : s % 2 = 0 := by omega
      obtain ⟨q, hq⟩ := hf.2.2.2.2
      have hpow : (2 ^ cong : Int) = 2 * (2 ^ (cong - 1) : Int) := by
        have : 2 ^ cong = 2 * 2 ^ (cong - 1) := by rw [← pow_succ']; congr 1; omega
        exact_mod_cast this
      have h2m : (u : Int) - ((s - u : Nat) : Int) = 2 * ((u : Int) - ((s / 2 : Nat) : Int)) := by omega
      have hdiv : ((2 ^ (cong - 1) : Nat) : Int) ∣ ((u : Int) - ((s / 2 : Nat) : Int)) := by
        refine ⟨q, ?_⟩
        rw [hpow] at hq
        have hcast : ((2 ^ (cong - 1) : Nat) : Int) = (2 ^ (cong - 1) : Int) := by push_cast; rfl
        rw [hcast]; linarith
      have hmodI : (u : Int) % ((2 ^ (cong - 1) : Nat) : Int) = ((s / 2 : Nat) : Int) % ((2 ^ (cong - 1) : Nat) : Int) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
      exact_mod_cast hmodI
  have hnon : ∀ u, 0 ≤ if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0 := by
    intro u; split_ifs with h
    · exact (psiB4625_R9_pos (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast (show 0 < s - u by omega))).le
    · exact le_rfl
  have h1 : (∑ u ∈ S, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
      ∑ idx : Fin 8, ∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
    have heqS : (∑ u ∈ S, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) =
        ∑ u ∈ S, if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro u hu
      have hf := Finset.mem_filter.mp hu; obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp hf.1
      have := hf.2.2.2.1; rw [if_pos ⟨h1', by omega⟩]
    have heqP : (∑ idx : Fin 8, ∑ u ∈ P idx, if 1 ≤ u ∧ u < s then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ∑ idx : Fin 8, ∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      apply Finset.sum_congr rfl; intro idx _
      apply Finset.sum_congr rfl; intro u hu
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      have h0 := psiB4625_of_piece_Icc s hs idx u ha hb
      rw [if_pos ⟨h0.1, by omega⟩]
    rw [heqS, ← heqP]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hnon u)).trans
      (finset_sum_biUnion_le_r10 Finset.univ P _ hnon)
  have hper : ∀ idx : Fin 8,
      (∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
        (((s : ℝ) / 24 / (M : ℝ)) * pieceC idx + C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
    intro idx
    have hpt : ∀ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) ≤ pieceC idx * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by
      intro u hu
      obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
      exact (psiB4625_of_piece_Icc s hs idx u ha hb).2.2
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard := card_Icc_mod_le (((8 + idx.val) * s + 23) / 24) (((9 + idx.val) * s) / 24) M r0 hM
    have hw := piece_width_le s idx.val
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hcard' : ((P idx).card : ℝ) ≤ (s : ℝ) / 24 / (M : ℝ) + 1 := by
      have hdiv := div_le_div_of_nonneg_right hw hMR.le; linarith
    have hpow : 0 ≤ (s : ℝ) ^ (-(37 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg s) _
    have hmul := mul_le_mul_of_nonneg_right hcard' (mul_nonneg (pieceC_nonneg idx) hpow)
    have hmax := pieceC_le_MAX idx
    calc (∑ u ∈ P idx, psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ))
        ≤ ((P idx).card : ℝ) * (pieceC idx * (s : ℝ) ^ (-(37 / 8 : ℝ))) := hsum
      _ ≤ ((s : ℝ) / 24 / (M : ℝ) + 1) * (pieceC idx * (s : ℝ) ^ (-(37 / 8 : ℝ))) := hmul
      _ ≤ (((s : ℝ) / 24 / (M : ℝ)) * pieceC idx + C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)) := by nlinarith
  have h2 := h1.trans (Finset.sum_le_sum (fun idx _ => hper idx))
  refine h2.trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold C4625_ALL; simp only [nsmul_eq_mul, Nat.cast_ofNat]
  dsimp only [M]; split_ifs <;> (push_cast; ring)

/-- 4-quarter-octave bound for fixed-parity `∑ s^(-13/8)` on `[2^k, 2^(k+1))` (`k ≥ 3`): `≤ (2617/8000) * 2^(-5k/8)`. -/
private theorem sum_octave_parity_rpow13_le (k b : Nat) (hk : 3 ≤ k) (hb : b < 2) :
    (∑ s ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun s => s % 2 = b), (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤
      (2617 / 8000 : ℝ) * (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
  set q := 2 ^ (k - 2)
  set hq2 := 2 ^ (k - 3)
  have hq_eq : q = 2 * hq2 := by
    have : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by rw [← pow_succ']; congr 1; omega
    exact this
  have hq : 0 < q := Nat.two_pow_pos (k - 2)
  have h2k : 2 ^ k = 4 * q := by
    have : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add]; congr 1; omega
    omega
  have h2k1 : 2 ^ (k + 1) = 8 * q := by rw [pow_succ]; omega
  rw [h2k, h2k1]
  have hsplit : ∀ a b1 c : Nat, a ≤ b1 → b1 ≤ c →
      (∑ s ∈ (Finset.Ico a c).filter (fun s => s % 2 = b), (s : ℝ) ^ (-(13 / 8 : ℝ))) =
        (∑ s ∈ (Finset.Ico a b1).filter (fun s => s % 2 = b), (s : ℝ) ^ (-(13 / 8 : ℝ))) +
        (∑ s ∈ (Finset.Ico b1 c).filter (fun s => s % 2 = b), (s : ℝ) ^ (-(13 / 8 : ℝ))) := by
    intro a b1 c h1 h2
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit (4 * q) (5 * q) (8 * q) (by omega) (by omega),
      hsplit (5 * q) (6 * q) (8 * q) (by omega) (by omega),
      hsplit (6 * q) (7 * q) (8 * q) (by omega) (by omega)]
  have hseg : ∀ (m : Nat) (c : ℝ), 0 < m → ((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) ≤ c →
      (∑ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun s => s % 2 = b), (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤
        (c / 8) * (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
    intro m c hm hc
    have hpos_mq : (0 : ℝ) < ((m * q : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hm hq
    have hle : ∀ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun s => s % 2 = b),
        (s : ℝ) ^ (-(13 / 8 : ℝ)) ≤ ((m * q : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) := by
      intro s hs
      have hge : ((m * q : Nat) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos_mq.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos_mq _) (Real.rpow_le_rpow hpos_mq.le hge (by norm_num))
    have hs := Finset.sum_le_sum hle
    have hcard : ((Finset.Ico (m * q) ((m + 1) * q)).filter (fun s => s % 2 = b)).card = hq2 := by
      rw [show (m + 1) * q = m * q + 2 * hq2 by rw [Nat.add_mul, one_mul, hq_eq]]
      exact card_Ico_parity (m * q) hq2 b hb
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hs
    have h2k_R : ((2 ^ k : Nat) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    have hmq_eq : ((m * q : Nat) : ℝ) = ((m : ℝ) / 4) * (2 : ℝ) ^ (k : ℝ) := by
      have : (4 : ℝ) * ((m * q : Nat) : ℝ) = (m : ℝ) * ((2 ^ k : Nat) : ℝ) := by
        exact_mod_cast (show 4 * (m * q) = m * 2 ^ k by rw [h2k]; ring)
      rw [h2k_R] at this; linarith
    have hhq2_eq : (hq2 : ℝ) = (1 / 8 : ℝ) * (2 : ℝ) ^ (k : ℝ) := by
      have : (8 : ℝ) * (hq2 : ℝ) = ((2 ^ k : Nat) : ℝ) := by exact_mod_cast (show 8 * hq2 = 2 ^ k by omega)
      rw [h2k_R] at this; linarith
    have hpow_mq : ((m * q : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) = ((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8)) := by
      rw [hmq_eq, Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have hprod_eq : (hq2 : ℝ) * ((m * q : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) =
        (((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) / 8) * (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
      rw [hhq2_eq, hpow_mq]
      have hcomb : (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8)) = (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc (1 / 8 : ℝ) * (2 : ℝ) ^ (k : ℝ) * (((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8)))
          = (((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) / 8) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8))) := by ring
        _ = _ := by rw [hcomb]
    rw [hprod_eq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num)) (by positivity))
  have h4 := hseg 4 1 (by decide) (by norm_num)
  have h5 := hseg 5 (696 / 1000) (by decide) (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
    push_cast; rw [← Real.rpow_natCast ((4 / 5 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
        show (13 / 8 : ℝ) * (8 : Nat) = ((13 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num))
  have h6 := hseg 6 (518 / 1000) (by decide) (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
    push_cast; rw [← Real.rpow_natCast ((4 / 6 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
        show (13 / 8 : ℝ) * (8 : Nat) = ((13 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num))
  have h7 := hseg 7 (403 / 1000) (by decide) (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
    push_cast; rw [← Real.rpow_natCast ((4 / 7 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
        show (13 / 8 : ℝ) * (8 : Nat) = ((13 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num))
  simp only [show 4 + 1 = 5 from rfl, show 5 + 1 = 6 from rfl, show 6 + 1 = 7 from rfl, show 7 + 1 = 8 from rfl] at h4 h5 h6 h7
  linarith

/-- Total fixed-parity tail sum `∑_{s ∈ S} s^(-13/8) ≤ (931/1000) * 2^(-5*h/8)` for any finite `S` with `2^h ≤ s` (`h ≥ 3`). -/
private theorem sum_set_parity_rpow13_le (S : Finset Nat) (h par : Nat) (hh : 3 ≤ h) (hpar : par < 2)
    (hS : ∀ s ∈ S, 2 ^ h ≤ s ∧ s % 2 = par) :
    (∑ s ∈ S, (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤ (931 / 1000 : ℝ) * (2 : ℝ) ^ (-(5 * (h : ℝ) / 8)) := by
  by_cases hne : S.Nonempty
  · set M := S.max' hne
    set D := Nat.log 2 M + 1 - h
    have hcov : S ⊆ (Finset.range D).biUnion (fun d => (Finset.Ico (2 ^ (h + d)) (2 ^ (h + d + 1))).filter (fun s => s % 2 = par)) := by
      intro s hs
      have hge := (hS s hs).1
      have hle : s ≤ M := Finset.le_max' S s hs
      have hlog_ge : h ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) hge
      have hlog_le : Nat.log 2 s ≤ Nat.log 2 M := Nat.log_mono_right hle
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 s - h, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, (hS s hs).2⟩⟩
      · rw [show h + (Nat.log 2 s - h) = Nat.log 2 s by omega]; exact Nat.pow_log_le_self 2 (by have := Nat.two_pow_pos h; omega)
      · rw [show h + (Nat.log 2 s - h) + 1 = Nat.log 2 s + 1 by omega]; exact Nat.lt_pow_succ_log_self (by decide) s
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun x _ _ => Real.rpow_nonneg (Nat.cast_nonneg x) _)).trans
      (finset_sum_biUnion_le_r10 (Finset.range D)
        (fun d => (Finset.Ico (2 ^ (h + d) : Nat) (2 ^ (h + d + 1))).filter (fun s => s % 2 = par))
        (fun s => (s : ℝ) ^ (-(13 / 8 : ℝ))) (fun x => Real.rpow_nonneg (Nat.cast_nonneg x) _))
    have h2 : (∑ d ∈ Finset.range D, ∑ s ∈ (Finset.Ico (2 ^ (h + d)) (2 ^ (h + d + 1))).filter (fun s => s % 2 = par),
        (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤
        ∑ d ∈ Finset.range D, (2617 / 8000 : ℝ) * (2 : ℝ) ^ (-(5 * (h : ℝ) / 8)) * ((2 : ℝ) ^ (-(5 / 8 : ℝ))) ^ d := by
      apply Finset.sum_le_sum; intro d _
      have ho := sum_octave_parity_rpow13_le (h + d) par (by omega) hpar
      refine ho.trans_eq ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(5 / 8 : ℝ))) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      push_cast; congr 2; ring
    rw [← Finset.mul_sum] at h2
    have hgeom := geom_sum_le_inv (r := (2 : ℝ) ^ (-(5 / 8 : ℝ))) (by positivity)
      (by rw [Real.rpow_neg (by norm_num)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))) D
    have hr_bound : (2 : ℝ) ^ (-(5 / 8 : ℝ)) ≤ 1845 / 2845 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(5 / 8 : ℝ))) 8, ← Real.rpow_mul (by norm_num),
            show -(5 / 8 : ℝ) * (8 : Nat) = -((5 : Nat) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num)
    have hinv : 1 / (1 - (2 : ℝ) ^ (-(5 / 8 : ℝ))) ≤ 2845 / 1000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 := (h1.trans h2).trans (mul_le_mul_of_nonneg_left (hgeom.trans hinv) (by positivity))
    have hconst : (2617 / 8000 : ℝ) * (2845 / 1000 : ℝ) ≤ 931 / 1000 := by norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(5 * (h : ℝ) / 8))]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity

/-- Workhorse 4: Global shared `S2` bound (valid for ANY set outside `S1_tilde_R10`). -/
private def S2_global (m : Nat) (s : ℝ) : Finset Nat :=
  (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
      x % 2 = 1 ∧ 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u)) \ S1_tilde_R10 m).filter
    (fun x =>
      ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
      ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
      psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                  ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ s ^ 7)

private theorem S2_global_card_le (m : Nat) (s : ℝ) (hs : 0 < s) :
    ((S2_global m s).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((1000 / 1831 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 10) := by
  set S2 := S2_global m s
  set t : Nat := 1 + m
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
      have hx0_sd := (Finset.mem_filter.mp hx0_S2).1
      have hpsi_le := (Finset.mem_filter.mp hx0_S2).2
      have hx0_in := (Finset.mem_sdiff.mp hx0_sd).1
      have hx0_nS1 := (Finset.mem_sdiff.mp hx0_sd).2
      have hx0_f := Finset.mem_filter.mp hx0_in
      obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp hx0_f.1
      have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
      have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = .O1 :: γ := by
        have h := (odd_trace_C_pos_even hx0_0 hx0_p hx0_f.2.1 (by omega : 1 ≤ t)).1
        simpa only [t, Nat.add_sub_cancel_left, f1, hfx0] using h
      have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
      have hcF : F.card ≤ 1 := not_S1_tilde_forward_fiber_le_one m γ F (fun x hx => by
        have hsd := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        have hxf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hsd).1
        obtain ⟨hx0', hxp'⟩ := Finset.mem_Ioo.mp hxf.1
        have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2
        exact ⟨hx0', hxp', hxf.2.1, hxf.2.2, (Finset.mem_sdiff.mp hsd).2, hfx⟩)
      have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
      have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
        (fun j hj => iter_alive_of_u_ne_zero _ hj.le (Nat.ne_of_gt hx0_f.2.2))
      rw [htr0] at hB0
      have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
        (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
      rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
      have hcoup := coupling_lower_375_4625_R9 hC_R hD_R (Nat.cast_pos.mpr hx0_f.2.2) (Nat.cast_pos.mpr hval0.1)
      have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
          ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
        exact_mod_cast hdot0.le.trans p_lt_256.le
      have hpow960 : (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
          ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (15 / 4 : ℝ) ≤ (2 : ℝ) ^ 960 := by
        refine (Real.rpow_le_rpow (by positivity) hlinR (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast (2 : ℝ) 256, ← Real.rpow_mul (by norm_num),
            show (256 : Nat) * (15 / 4 : ℝ) = ((960 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hpsi_pow : (((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) *
          ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) *
          psiB4625_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                      ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (10 / 7 : ℝ) ≤ s ^ 10 := by
        refine (Real.rpow_le_rpow (by
          have := psiB4625_R9_pos (Nat.cast_pos.mpr hx0_f.2.2) (Nat.cast_pos.mpr hval0.1); positivity)
          hpsi_le (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast s 7, ← Real.rpow_mul hs.le,
            show (7 : Nat) * (10 / 7 : ℝ) = ((10 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hphiF_pos := phiF375_R8_pos hC_R hD_R
      have h1 : (1831 / 1000 : ℝ) ≤ phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s ^ 10 * (2 : ℝ) ^ 960 :=
        hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_pow hphiF_pos.le) hpow960 (by positivity) (by positivity))
      have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
      have h2 : (1 : ℝ) ≤ (1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s ^ 10 * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1000 / 1831)
        generalize (2 : ℝ) ^ 960 = P960 at hm' ⊢; linarith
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

/-- Forward prefix fiber bound at tick `j < 1 + m` with restricted suffix list `sufList`: `F.card ≤ sufList.length`. -/
private theorem forward_suffix_fiber_card (m j : Nat) (hj1 : 1 ≤ j) (hjt : j ≤ 1 + m)
    (γj : List StepKind) (hγj : γj.length = j - 1) (sufList : List (List StepKind))
    (hsuf_len : ∀ suf ∈ sufList, suf.length = 1 + m - j)
    (F : Finset Nat)
    (hF : ∀ x ∈ F,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1) = γj ∧
      traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - j) ∈ sufList) :
    F.card ≤ sufList.length := by
  set t := 1 + m
  let fsuf : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j)
  have hfib := card_le_list_sum_fiber F sufList fsuf (fun x hx => (hF x hx).2.2.2.2.2)
  have hper : ∀ suf ∈ sufList, ((F.filter (fun x => fsuf x = suf)).card : ℝ) ≤ 1 := by
    intro suf hsuf
    set Fs := F.filter (fun x => fsuf x = suf)
    set γt := γj ++ suf
    have hc : Fs.card ≤ 1 := not_S1_tilde_forward_fiber_le_one m γt Fs (fun x hx => by
      have hxF := (Finset.mem_filter.mp hx).1
      have hfx : fsuf x = suf := (Finset.mem_filter.mp hx).2
      have hxf := hF x hxF
      obtain ⟨hx0', hxp'⟩ := Finset.mem_Ioo.mp hxf.1
      have hadd : traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m =
          traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1) ++
          traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j) := by
        have heq : m = (j - 1) + (t - j) := by omega
        rw [heq, traceKinds_add, ← Function.iterate_add_apply, show (j - 1) + 1 = j by omega]
      exact ⟨hx0', hxp', hxf.2.1, hxf.2.2.2.1, hxf.2.2.1, by rw [hadd, hxf.2.2.2.2.1, show traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j) = suf from hfx]⟩)
    exact_mod_cast hc
  have hR := hfib.trans (list_sum_map_le _ _ _ hper)
  have hlen : (sufList.map (fun _ => (1 : ℝ))).sum = (sufList.length : ℝ) := by simp
  rw [hlen] at hR
  exact_mod_cast hR

/-- Elementary lower bounds on `phiF375_R8` and `phiF2125_R9` in terms of `(C + D)^(-qF)` (3 lines each!). -/
private theorem phiF375_R8_lower_sum {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (13096 / 1000 : ℝ) * (C + D) ^ (-(15 / 4 : ℝ)) ≤ phiF375_R8 C D := by
  have hl := phiF375_R8_lowerQ hC hD
  refine le_trans ?_ hl
  set S := C + D
  have hS : 0 < S := by positivity
  set t := C * D / S ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < S ^ 2)]
    dsimp only [S]; nlinarith [sq_nonneg (C - D)]
  have hnum : (300 + 15170 * t) * S ^ 2 ≤ 1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2 := by
    have htS : t * S ^ 2 = C * D := by dsimp only [t]; field_simp
    have hsq : C ^ 2 + D ^ 2 = S ^ 2 - 2 * C * D := by dsimp only [S]; ring
    nlinarith [sq_nonneg C]
  have ht52 : t ^ (5 / 2 : ℝ) ≤ (1 / 32 : ℝ) := by
    have h1 := Real.rpow_le_rpow ht0.le ht1 (by norm_num : (0 : ℝ) ≤ 5 / 2)
    refine h1.trans_eq ?_
    have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : Nat) := by norm_num
    rw [h14, ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
        show (2 : Nat) * (5 / 2 : ℝ) = ((5 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have ht32 : t ^ (3 / 2 : ℝ) ≤ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow ht0.le ht1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    refine h1.trans_eq ?_
    have h14 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : Nat) := by norm_num
    rw [h14, ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
        show (2 : Nat) * (3 / 2 : ℝ) = ((3 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have h300 : (13096 / 1000 : ℝ) * (10000 * t ^ (5 / 2 : ℝ)) ≤ 300 + 15170 * t := by
    have hsplit : t ^ (5 / 2 : ℝ) = t * t ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add ht0, Real.rpow_one]
    have hA : (130960 : ℝ) * t ^ (5 / 2 : ℝ) = 9600 * t ^ (5 / 2 : ℝ) + 121360 * (t * t ^ (3 / 2 : ℝ)) := by
      rw [← hsplit]; ring
    rw [show (13096 / 1000 : ℝ) * (10000 * t ^ (5 / 2 : ℝ)) = 130960 * t ^ (5 / 2 : ℝ) by ring, hA]
    nlinarith [mul_le_mul_of_nonneg_left ht32 ht0.le]
  have hden_eq : C ^ 2 * D ^ 2 * Real.sqrt (C * D) * S ^ (3 / 4 : ℝ) = t ^ (5 / 2 : ℝ) * S ^ (23 / 4 : ℝ) := by
    have hcd : C * D = t * S ^ 2 := by dsimp only [t]; field_simp
    have hpow : C ^ 2 * D ^ 2 * Real.sqrt (C * D) = (C * D) ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show C ^ 2 * D ^ 2 = (C * D) ^ (2 : Nat) by ring,
          ← Real.rpow_natCast (C * D) 2, ← Real.rpow_add (mul_pos hC hD)]; norm_num
    rw [hpow, hcd, Real.mul_rpow ht0.le (sq_nonneg S),
        ← Real.rpow_natCast S 2, ← Real.rpow_mul hS.le, mul_assoc, ← Real.rpow_add hS]
    congr 2; norm_num
  have hden_pos : 0 < C ^ 2 * D ^ 2 * Real.sqrt (C * D) * S ^ (3 / 4 : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos, hden_eq]
  have hS_pow : S ^ (-(15 / 4 : ℝ)) * S ^ (23 / 4 : ℝ) = S ^ 2 := by
    rw [← Real.rpow_add hS, show -(15 / 4 : ℝ) + 23 / 4 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
  have hmul := mul_le_mul_of_nonneg_right h300 (sq_nonneg S)
  calc (13096 / 1000 : ℝ) * S ^ (-(15 / 4 : ℝ)) * (t ^ (5 / 2 : ℝ) * S ^ (23 / 4 : ℝ))
      = ((13096 / 1000 : ℝ) * (10000 * t ^ (5 / 2 : ℝ)) * S ^ 2) / 10000 := by
          rw [show (13096 / 1000 : ℝ) * S ^ (-(15 / 4 : ℝ)) * (t ^ (5 / 2 : ℝ) * S ^ (23 / 4 : ℝ)) =
            (13096 / 1000 : ℝ) * t ^ (5 / 2 : ℝ) * (S ^ (-(15 / 4 : ℝ)) * S ^ (23 / 4 : ℝ)) by ring, hS_pow]; ring
    _ ≤ ((300 + 15170 * t) * S ^ 2) / 10000 := div_le_div_of_nonneg_right hmul (by norm_num)
    _ ≤ (1683 * C ^ 2 + 15770 * C * D + 300 * D ^ 2) / 10000 := div_le_div_of_nonneg_right hnum (by norm_num)

private theorem phiF2125_R9_lower_sum {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    (21584 / 100000 : ℝ) * (C + D) ^ (-(17 / 8 : ℝ)) ≤ phiF2125_R9 C D := by
  have hl := phiF2125_R9_lowerQ hC hD
  refine le_trans ?_ hl
  set S := C + D
  have hS : 0 < S := by positivity
  set t := C * D / S ^ 2
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < S ^ 2)]
    dsimp only [S]; nlinarith [sq_nonneg (C - D)]
  have hnum : (168 + 4724 * t) * S ^ 2 ≤ 4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2 := by
    have htS : t * S ^ 2 = C * D := by dsimp only [t]; field_simp
    have hsq : C ^ 2 + D ^ 2 = S ^ 2 - 2 * C * D := by dsimp only [S]; ring
    nlinarith [sq_nonneg C]
  have h168 : (21584 : ℝ) * t ^ 2 ≤ 168 + 4724 * t := by nlinarith
  have hden_eq : C ^ 2 * D ^ 2 * S ^ (1 / 8 : ℝ) = t ^ 2 * S ^ (33 / 8 : ℝ) := by
    have hcd : C * D = t * S ^ 2 := by dsimp only [t]; field_simp
    rw [show C ^ 2 * D ^ 2 = (C * D) ^ 2 by ring, hcd, mul_pow,
        show (S ^ 2) ^ 2 = S ^ 4 by ring, ← Real.rpow_natCast S 4, mul_assoc, ← Real.rpow_add hS]
    congr 2; norm_num
  have hden_pos : 0 < C ^ 2 * D ^ 2 * S ^ (1 / 8 : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos, hden_eq]
  have hS_pow : S ^ (-(17 / 8 : ℝ)) * S ^ (33 / 8 : ℝ) = S ^ 2 := by
    rw [← Real.rpow_add hS, show -(17 / 8 : ℝ) + 33 / 8 = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
  have hmul := mul_le_mul_of_nonneg_right h168 (sq_nonneg S)
  calc (21584 / 100000 : ℝ) * S ^ (-(17 / 8 : ℝ)) * (t ^ 2 * S ^ (33 / 8 : ℝ))
      = (21584 * t ^ 2 * S ^ 2) / 100000 := by
          rw [show (21584 / 100000 : ℝ) * S ^ (-(17 / 8 : ℝ)) * (t ^ 2 * S ^ (33 / 8 : ℝ)) =
            (21584 / 100000 : ℝ) * t ^ 2 * (S ^ (-(17 / 8 : ℝ)) * S ^ (33 / 8 : ℝ)) by ring, hS_pow]; ring
    _ ≤ ((168 + 4724 * t) * S ^ 2) / 100000 := div_le_div_of_nonneg_right hmul (by norm_num)
    _ ≤ (4190 * C ^ 2 + 5060 * C * D + 168 * D ^ 2) / 100000 := div_le_div_of_nonneg_right hnum (by norm_num)

/-- Workhorse 5: Pure-forward `R2_big` cardinality bounds (`phiF375_R8` and `phiF2125_R9`). -/
private theorem r2_big_fwd_375_bound (m j : Nat) (hj1 : 1 ≤ j) (hjt : j ≤ 1 + m)
    (sufList : List (List StepKind)) (hsuf_len : ∀ suf ∈ sufList, suf.length = 1 + m - j)
    (S_big : ℝ) (hSbig : 0 < S_big) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      S_big ≤ ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
              ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
      traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - j) ∈ sufList) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((sufList.length : ℝ) * ((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
        (2 : ℝ) ^ 704 * rhoF375_R8 ^ (j - 1) * S_big ^ (-(15 / 4 : ℝ))) := by
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1)
  have hfib := card_le_list_sum_fiber S (pathsOf allKinds (j - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
  have h3pow : (3 : ℝ) ^ (15 / 4 : ℝ) ≤ 61552 / 1000 :=
    le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (15 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num),
          show (15 / 4 : ℝ) * (4 : Nat) = ((15 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  have hper : ∀ γ ∈ pathsOf allKinds (j - 1),
      ((S.filter (fun x => f1 x = γ)).card : ℝ) ≤
        ((sufList.length : ℝ) * (61552 / 1000 : ℝ) / (13096 / 1000 : ℝ) * (2 : ℝ) ^ 960 * S_big ^ (-(15 / 4 : ℝ))) *
          phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
    intro γ hγ
    set F := S.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by decide : 0 < 2) (by decide : 0 < 1)
    have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
    have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0S := (Finset.mem_filter.mp hx0).1
      have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
      have hf0 := hS x0 hx0S
      obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp hf0.1
      have hlen_γ : γ.length = j - 1 := by rw [← hfx0]; exact traceKinds_length _ _
      have hcF := forward_suffix_fiber_card m j hj1 hjt γ hlen_γ sufList hsuf_len F
        (fun x hx => by
          have hxf := hS x (Finset.mem_filter.mp hx).1
          exact ⟨hxf.1, hxf.2.1, hxf.2.2.1, hxf.2.2.2.1, (Finset.mem_filter.mp hx).2, hxf.2.2.2.2.2.2⟩)
      have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) j = .O1 :: γ := by
        have h := (odd_trace_C_pos_even hx0_0 hx0_p hf0.2.1 hj1).1
        simpa only [f1, hfx0] using h
      have halive_j : ∀ k < j, 0 < (SkywalkNat.step^[k] (SkywalkNat.init x0 ECDSAAdd.p)).u := fun k hk =>
        iter_alive_of_u_ne_zero _ (by omega : k ≤ 1 + m) (Nat.ne_of_gt hf0.2.2.2.1)
      have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) j p_pos p_odd halive_j
      rw [htr0] at hB0
      have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
        (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v
      rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
      have hbal0 := hf0.2.2.2.2.1
      set u0 := (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u
      set v0 := (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v
      have hmin_ge : S_big / 3 ≤ min (u0 : ℝ) (v0 : ℝ) := by
        have h1 : (u0 : ℝ) + (v0 : ℝ) ≤ 3 * (u0 : ℝ) := by unfold inBal at hbal0; exact_mod_cast (show u0 + v0 ≤ 3 * u0 by omega)
        have h2 : (u0 : ℝ) + (v0 : ℝ) ≤ 3 * (v0 : ℝ) := by unfold inBal at hbal0; exact_mod_cast (show u0 + v0 ≤ 3 * v0 by omega)
        exact le_min (by linarith [hf0.2.2.2.2.2.1]) (by linarith [hf0.2.2.2.2.2.1])
      have hCD_sum : ((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ) ≤ 3 * (2 : ℝ) ^ 256 / S_big := by
        have hdotR : ((runF (2, 1) γ).1 : ℝ) * (u0 : ℝ) + ((runF (2, 1) γ).2 : ℝ) * (v0 : ℝ) ≤ (2 : ℝ) ^ 256 := by
          have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
          rw [hF_eq] at hdot0; exact_mod_cast hdot0.le.trans p_lt_256.le
        have hmul : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) * (S_big / 3) ≤ (2 : ℝ) ^ 256 := by
          calc (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) * (S_big / 3)
              ≤ (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) * min (u0 : ℝ) (v0 : ℝ) :=
                mul_le_mul_of_nonneg_left hmin_ge (by positivity)
            _ ≤ ((runF (2, 1) γ).1 : ℝ) * (u0 : ℝ) + ((runF (2, 1) γ).2 : ℝ) * (v0 : ℝ) := by
                nlinarith [min_le_left (u0 : ℝ) (v0 : ℝ), min_le_right (u0 : ℝ) (v0 : ℝ)]
            _ ≤ (2 : ℝ) ^ 256 := hdotR
        rw [le_div_iff₀ hSbig]; linarith
      have hlow := phiF375_R8_lower_sum hC_R hD_R
      have hpow_le : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (15 / 4 : ℝ) ≤
          (61552 / 1000 : ℝ) * (2 : ℝ) ^ 960 * S_big ^ (-(15 / 4 : ℝ)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hCD_sum (by norm_num : (0 : ℝ) ≤ 15 / 4)
        rw [Real.div_rpow (by positivity) hSbig.le, Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) 256, ← Real.rpow_mul (by norm_num),
            show (256 : Nat) * (15 / 4 : ℝ) = ((960 : Nat) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have h1' : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (15 / 4 : ℝ) ≤
            (3 : ℝ) ^ (15 / 4 : ℝ) * (2 : ℝ) ^ 960 * S_big ^ (-(15 / 4 : ℝ)) := by
          refine h1.trans_eq ?_; rw [Real.rpow_neg hSbig.le, div_eq_mul_inv]
        exact h1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3pow (by positivity)) (by positivity))
      have h1_le : (1 : ℝ) ≤ ((61552 / 1000 : ℝ) / (13096 / 1000 : ℝ) * (2 : ℝ) ^ 960 * S_big ^ (-(15 / 4 : ℝ))) *
          phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        have hcancel : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (-(15 / 4 : ℝ)) *
            (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (15 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
        have hm := mul_le_mul hlow hpow_le (by positivity) (phiF375_R8_pos hC_R hD_R).le
        have hrew : (13096 / 1000 : ℝ) * (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (-(15 / 4 : ℝ)) *
            (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (15 / 4 : ℝ) = 13096 / 1000 := by
          rw [mul_assoc, hcancel, mul_one]
        rw [hrew] at hm
        have hdiv := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1000 / 13096)
        generalize phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 = P at hdiv ⊢
        generalize (2 : ℝ) ^ 960 = P960 at hdiv ⊢
        generalize S_big ^ (-(15 / 4 : ℝ)) = SB at hdiv ⊢
        linarith
      have hcR : (F.card : ℝ) ≤ (sufList.length : ℝ) := by exact_mod_cast hcF
      have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg sufList.length)
      linarith [show (sufList.length : ℝ) * ((61552 / 1000 : ℝ) / (13096 / 1000 : ℝ) * (2 : ℝ) ^ 960 * S_big ^ (-(15 / 4 : ℝ)) *
          phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2) =
        ((sufList.length : ℝ) * (61552 / 1000 : ℝ) / (13096 / 1000 : ℝ) * (2 : ℝ) ^ 960 * S_big ^ (-(15 / 4 : ℝ))) *
          phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 by ring]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := phiF375_R8_pos hC_R hD_R; positivity
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_mul_left] at h1
  have hsumF : ((pathsOf allKinds (j - 1)).map (fun γ => phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2)).sum ≤
      phiF375_R8 2 1 * rhoF375_R8 ^ (j - 1) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF375_R8 rhoF375_R8 (by unfold rhoF375_R8; norm_num)
      (fun _ _ hC hD => phiF375_R8_contract hC hD) (j - 1) 2 1 (by decide) (by decide)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hsumF.trans (mul_le_mul_of_nonneg_right phiF375_R8_21_le (by unfold rhoF375_R8; positivity))) (by positivity))
  refine h2.trans_eq ?_
  have hpow : (2 : ℝ) ^ 960 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 704 := by rw [show (960 : Nat) = 256 + 704 from rfl, pow_add]
  rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 704 = P704; ring

/-! ## Section 5: `phiF2125` Forward, `R2_big` Dual-Tree `+1`, and Summed `S3`/`Harmonic` Bounds -/

/-- Workhorse 5b: Pure-forward `R2_big` cardinality bound using `phiF2125_R9`. -/
private theorem r2_big_fwd_2125_bound (m j : Nat) (hj1 : 1 ≤ j) (hjt : j ≤ 1 + m)
    (sufList : List (List StepKind)) (hsuf_len : ∀ suf ∈ sufList, suf.length = 1 + m - j)
    (S_big : ℝ) (hSbig : 0 < S_big) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      S_big ≤ ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
              ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
      traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - j) ∈ sufList) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((sufList.length : ℝ) * ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
        (2 : ℝ) ^ 288 * rhoF2125_R8 ^ (j - 1) * S_big ^ (-(17 / 8 : ℝ))) := by
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1)
  have hfib := card_le_list_sum_fiber S (pathsOf allKinds (j - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
  have h3pow : (3 : ℝ) ^ (17 / 8 : ℝ) ≤ 10331 / 1000 :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ (17 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
          show (17 / 8 : ℝ) * (8 : Nat) = ((17 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  have hper : ∀ γ ∈ pathsOf allKinds (j - 1),
      ((S.filter (fun x => f1 x = γ)).card : ℝ) ≤
        ((sufList.length : ℝ) * (10331 / 1000 : ℝ) / (21584 / 100000 : ℝ) * (2 : ℝ) ^ 544 * S_big ^ (-(17 / 8 : ℝ))) *
          phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
    intro γ _
    set F := S.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by decide : 0 < 2) (by decide : 0 < 1)
    have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
    have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0S := (Finset.mem_filter.mp hx0).1
      have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
      have hf0 := hS x0 hx0S
      obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp hf0.1
      have hlen_γ : γ.length = j - 1 := by rw [← hfx0]; exact traceKinds_length _ _
      have hcF := forward_suffix_fiber_card m j hj1 hjt γ hlen_γ sufList hsuf_len F
        (fun x hx => by
          have hxf := hS x (Finset.mem_filter.mp hx).1
          exact ⟨hxf.1, hxf.2.1, hxf.2.2.1, hxf.2.2.2.1, (Finset.mem_filter.mp hx).2, hxf.2.2.2.2.2.2⟩)
      have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) j = .O1 :: γ := by
        have h := (odd_trace_C_pos_even hx0_0 hx0_p hf0.2.1 hj1).1
        simpa only [f1, hfx0] using h
      have halive_j : ∀ k < j, 0 < (SkywalkNat.step^[k] (SkywalkNat.init x0 ECDSAAdd.p)).u := fun k hk =>
        iter_alive_of_u_ne_zero _ (by omega : k ≤ 1 + m) (Nat.ne_of_gt hf0.2.2.2.1)
      have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) j p_pos p_odd halive_j
      rw [htr0] at hB0
      have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
        (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v
      rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
      have hbal0 := hf0.2.2.2.2.1
      set u0 := (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u
      set v0 := (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v
      have hmin_ge : S_big / 3 ≤ min (u0 : ℝ) (v0 : ℝ) := by
        have h1 : (u0 : ℝ) + (v0 : ℝ) ≤ 3 * (u0 : ℝ) := by unfold inBal at hbal0; exact_mod_cast (show u0 + v0 ≤ 3 * u0 by omega)
        have h2 : (u0 : ℝ) + (v0 : ℝ) ≤ 3 * (v0 : ℝ) := by unfold inBal at hbal0; exact_mod_cast (show u0 + v0 ≤ 3 * v0 by omega)
        exact le_min (by linarith [hf0.2.2.2.2.2.1]) (by linarith [hf0.2.2.2.2.2.1])
      have hCD_sum : ((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ) ≤ 3 * (2 : ℝ) ^ 256 / S_big := by
        have hdotR : ((runF (2, 1) γ).1 : ℝ) * (u0 : ℝ) + ((runF (2, 1) γ).2 : ℝ) * (v0 : ℝ) ≤ (2 : ℝ) ^ 256 := by
          have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
          rw [hF_eq] at hdot0; exact_mod_cast hdot0.le.trans p_lt_256.le
        have hmul : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) * (S_big / 3) ≤ (2 : ℝ) ^ 256 := by
          calc (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) * (S_big / 3)
              ≤ (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) * min (u0 : ℝ) (v0 : ℝ) :=
                mul_le_mul_of_nonneg_left hmin_ge (by positivity)
            _ ≤ ((runF (2, 1) γ).1 : ℝ) * (u0 : ℝ) + ((runF (2, 1) γ).2 : ℝ) * (v0 : ℝ) := by
                nlinarith [min_le_left (u0 : ℝ) (v0 : ℝ), min_le_right (u0 : ℝ) (v0 : ℝ)]
            _ ≤ (2 : ℝ) ^ 256 := hdotR
        rw [le_div_iff₀ hSbig]; linarith
      have hlow := phiF2125_R9_lower_sum hC_R hD_R
      have hpow_le : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (17 / 8 : ℝ) ≤
          (10331 / 1000 : ℝ) * (2 : ℝ) ^ 544 * S_big ^ (-(17 / 8 : ℝ)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hCD_sum (by norm_num : (0 : ℝ) ≤ 17 / 8)
        rw [Real.div_rpow (by positivity) hSbig.le, Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) 256, ← Real.rpow_mul (by norm_num),
            show (256 : Nat) * (17 / 8 : ℝ) = ((544 : Nat) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have h1' : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (17 / 8 : ℝ) ≤
            (3 : ℝ) ^ (17 / 8 : ℝ) * (2 : ℝ) ^ 544 * S_big ^ (-(17 / 8 : ℝ)) := by
          refine h1.trans_eq ?_; rw [Real.rpow_neg hSbig.le, div_eq_mul_inv]
        exact h1'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3pow (by positivity)) (by positivity))
      have h1_le : (1 : ℝ) ≤ ((10331 / 1000 : ℝ) / (21584 / 100000 : ℝ) * (2 : ℝ) ^ 544 * S_big ^ (-(17 / 8 : ℝ))) *
          phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        have hcancel : (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (-(17 / 8 : ℝ)) *
            (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (17 / 8 : ℝ) = 1 := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
        have hm := mul_le_mul hlow hpow_le (by positivity) (phiF2125_R9_pos hC_R hD_R).le
        have hrew : (21584 / 100000 : ℝ) * (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (-(17 / 8 : ℝ)) *
            (((runF (2, 1) γ).1 : ℝ) + ((runF (2, 1) γ).2 : ℝ)) ^ (17 / 8 : ℝ) = 21584 / 100000 := by
          rw [mul_assoc, hcancel, mul_one]
        rw [hrew] at hm
        have hdiv := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 100000 / 21584)
        generalize phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 = P at hdiv ⊢
        generalize (2 : ℝ) ^ 544 = P544 at hdiv ⊢
        generalize S_big ^ (-(17 / 8 : ℝ)) = SB at hdiv ⊢
        linarith
      have hcR : (F.card : ℝ) ≤ (sufList.length : ℝ) := by exact_mod_cast hcF
      have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg sufList.length)
      linarith [show (sufList.length : ℝ) * ((10331 / 1000 : ℝ) / (21584 / 100000 : ℝ) * (2 : ℝ) ^ 544 * S_big ^ (-(17 / 8 : ℝ)) *
          phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2) =
        ((sufList.length : ℝ) * (10331 / 1000 : ℝ) / (21584 / 100000 : ℝ) * (2 : ℝ) ^ 544 * S_big ^ (-(17 / 8 : ℝ))) *
          phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2 by ring]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := phiF2125_R9_pos hC_R hD_R; positivity
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_mul_left] at h1
  have hsumF : ((pathsOf allKinds (j - 1)).map (fun γ => phiF2125_R9 (runF (2, 1) γ).1 (runF (2, 1) γ).2)).sum ≤
      phiF2125_R9 2 1 * rhoF2125_R8 ^ (j - 1) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF2125_R9 rhoF2125_R8 (by unfold rhoF2125_R8; norm_num)
      (fun _ _ hC hD => phiF2125_contract_R8 hC hD) (j - 1) 2 1 (by decide) (by decide)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hsumF.trans (mul_le_mul_of_nonneg_right phiF2125_R9_21_le (by unfold rhoF2125_R8; positivity))) (by positivity))
  refine h2.trans_eq ?_
  have hpow : (2 : ℝ) ^ 544 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 288 := by rw [show (544 : Nat) = 256 + 288 from rfl, pow_add]
  rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 288 = P288; ring

/-- Workhorse 6: Dual-Tree `+1` bound on `R2_big` (`p < 4 * u_j * v_j`, `j < 1 + m`, `2^h_sb ≤ u_j + v_j`). -/
private theorem r2_big_dt_part1_bound (m j : Nat) (hj1 : 1 ≤ j) (hjt : j ≤ 1 + m)
    (sufList : List (List StepKind)) (hsuf_len : ∀ suf ∈ sufList, suf.length = 1 + m - j)
    (s_param : ℝ) (hs : 0 < s_param) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - j) ∈ sufList ∧
      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
      psiB4625_R9 ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                  ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ s_param ^ 7) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((sufList.length : ℝ) * (1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * (2 : ℝ) ^ 704 * rhoF375_R8 ^ (j - 1) * s_param ^ 10) := by
  let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) (j - 1)
  have hfib := card_le_list_sum_fiber S (pathsOf allKinds (j - 1)) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
  have hper : ∀ γ ∈ pathsOf allKinds (j - 1),
      ((S.filter (fun x => f1 x = γ)).card : ℝ) ≤
        ((sufList.length : ℝ) * (1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s_param ^ 10) *
          phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
    intro γ _
    set F := S.filter (fun x => f1 x = γ)
    have hpos := runF_pos γ (by decide : 0 < 2) (by decide : 0 < 1)
    have hC_R : (0 : ℝ) < ((runF (2, 1) γ).1 : ℝ) := by exact_mod_cast hpos.1
    have hD_R : (0 : ℝ) < ((runF (2, 1) γ).2 : ℝ) := by exact_mod_cast hpos.2
    by_cases hne : F.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0S := (Finset.mem_filter.mp hx0).1
      have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2
      have hf0 := hS x0 hx0S
      obtain ⟨hx0_0, hx0_p⟩ := Finset.mem_Ioo.mp hf0.1
      have hlen_γ : γ.length = j - 1 := by rw [← hfx0]; exact traceKinds_length _ _
      have hcF := forward_suffix_fiber_card m j hj1 hjt γ hlen_γ sufList hsuf_len F
        (fun x hx => by
          have hxf := hS x (Finset.mem_filter.mp hx).1
          exact ⟨hxf.1, hxf.2.1, hxf.2.2.1, hxf.2.2.2.1, (Finset.mem_filter.mp hx).2, hxf.2.2.2.2.1⟩)
      have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) j = .O1 :: γ := by
        have h := (odd_trace_C_pos_even hx0_0 hx0_p hf0.2.1 hj1).1
        simpa only [f1, hfx0] using h
      have halive_j : ∀ k ≤ j, 0 < (SkywalkNat.step^[k] (SkywalkNat.init x0 ECDSAAdd.p)).u := fun k hk =>
        iter_alive_of_u_ne_zero _ (by omega : k ≤ 1 + m) (Nat.ne_of_gt hf0.2.2.2.1)
      have hval0 := SkywalkNat.iter_valid j (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
      have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) j p_pos p_odd (fun k hk => halive_j k hk.le)
      rw [htr0] at hB0
      have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
        (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v
      rw [hB0] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
      have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
      rw [hF_eq] at hdot0
      have hu0_pos : (0 : ℝ) < ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) := by exact_mod_cast halive_j j le_rfl
      have hv0_pos : (0 : ℝ) < ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) := by exact_mod_cast hval0.1
      have hcoup := coupling_lower_375_4625_R9 hC_R hD_R hu0_pos hv0_pos
      have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
          ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
        exact_mod_cast hdot0.le.trans p_lt_256.le
      have hpow960 : (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
          ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (15 / 4 : ℝ) ≤ (2 : ℝ) ^ 960 := by
        refine (Real.rpow_le_rpow (by positivity) hlinR (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast (2 : ℝ) 256, ← Real.rpow_mul (by norm_num),
            show (256 : Nat) * (15 / 4 : ℝ) = ((960 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have hpsi_pow : (((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) *
          ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) *
          psiB4625_R9 ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                      ((SkywalkNat.step^[j] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) ^ (10 / 7 : ℝ) ≤ s_param ^ 10 := by
        refine (Real.rpow_le_rpow (by have := psiB4625_R9_pos hu0_pos hv0_pos; positivity) hf0.2.2.2.2.2 (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast s_param 7, ← Real.rpow_mul hs.le,
            show (7 : Nat) * (10 / 7 : ℝ) = ((10 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 : (1831 / 1000 : ℝ) ≤ phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * s_param ^ 10 * (2 : ℝ) ^ 960 :=
        hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_pow (phiF375_R8_pos hC_R hD_R).le) hpow960
          (by positivity) (mul_nonneg (phiF375_R8_pos hC_R hD_R).le (by positivity)))
      have h1_le : (1 : ℝ) ≤ ((1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s_param ^ 10) * phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
        have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1000 / 1831)
        generalize (2 : ℝ) ^ 960 = P960 at hm' ⊢; linarith
      have hcR : (F.card : ℝ) ≤ (sufList.length : ℝ) := by exact_mod_cast hcF
      have hmul := mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg sufList.length)
      linarith [show (sufList.length : ℝ) * (((1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s_param ^ 10) *
          phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2) =
        ((sufList.length : ℝ) * (1000 / 1831 : ℝ) * (2 : ℝ) ^ 960 * s_param ^ 10) *
          phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2 by ring]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have := phiF375_R8_pos hC_R hD_R; positivity
  have h1 := hfib.trans (list_sum_map_le _ _ _ hper)
  rw [list_sum_mul_left] at h1
  have hsumF : ((pathsOf allKinds (j - 1)).map (fun γ => phiF375_R8 (runF (2, 1) γ).1 (runF (2, 1) γ).2)).sum ≤
      phiF375_R8 2 1 * rhoF375_R8 ^ (j - 1) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF375_R8 rhoF375_R8 (by unfold rhoF375_R8; norm_num)
      (fun _ _ hC hD => phiF375_R8_contract hC hD) (j - 1) 2 1 (by decide) (by decide)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hsumF.trans (mul_le_mul_of_nonneg_right phiF375_R8_21_le (by unfold rhoF375_R8; positivity))) (by positivity))
  refine h2.trans_eq ?_
  have hpow : (2 : ℝ) ^ 960 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 704 := by rw [show (960 : Nat) = 256 + 704 from rfl, pow_add]
  rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 704 = P704; ring

/-- Dual-Tree `+1` Part 2: when `p < 4 * u_j * v_j` and `T < u_j * v_j * psiB4625_R9 u_j v_j`, fiber card `≤ 2`. -/
private theorem r2_big_dt_part2_fiber (j : Nat) (hj1 : 1 ≤ j) (T : ℝ) (hT : 0 < T)
    (U : Finset (Nat × Nat)) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
       (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U ∧
      T < ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
          ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
          psiB4625_R9 ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ (1 / (2 * T)) *
      ∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0 := by
  let fU : Nat → Nat × Nat := fun x =>
    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
  have hcovU : S ⊆ U.biUnion (fun uv => S.filter (fun x => fU x = uv)) := by
    intro x hx; exact Finset.mem_biUnion.mpr ⟨fU x, (hS x hx).2.2.2.2.1, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hsumU : (S.card : ℝ) ≤ ∑ uv ∈ U, ((S.filter (fun x => fU x = uv)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcovU).trans Finset.card_biUnion_le
  have hper : ∀ uv ∈ U,
      ((S.filter (fun x => fU x = uv)).card : ℝ) ≤
        (1 / (2 * T)) * (if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) := by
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
      have hF2 : (F.card : ℝ) ≤ 2 := by exact_mod_cast (hcard.trans (by omega : ECDSAAdd.p / (2 * uv.1 * uv.2) + 1 ≤ 2))
      have hTlt := hf0.2.2.2.2.2
      rw [hst0] at hTlt
      rw [if_pos ⟨hu_pos, hv_pos⟩]
      have h4uv : 4 * ((uv.1 : ℝ) * (uv.2 : ℝ)) ≤ (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) := by
        push_cast; nlinarith [sq_nonneg ((uv.1 : ℝ) - (uv.2 : ℝ))]
      have hpsi_pos : 0 < psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) := psiB4625_R9_pos (Nat.cast_pos.mpr hu_pos) (Nat.cast_pos.mpr hv_pos)
      have h2le : (2 : ℝ) ≤ (1 / (2 * T)) * ((((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ)) := by
        rw [show (1 / (2 * T)) * ((((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ)) =
          ((((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ)) / (2 * T) by ring]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h4uv hpsi_pos.le]
      exact hF2.trans h2le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      split_ifs with hpos
      · have := psiB4625_R9_pos (Nat.cast_pos.mpr hpos.1) (Nat.cast_pos.mpr hpos.2); positivity
      · simp
  have htot := hsumU.trans (Finset.sum_le_sum hper)
  rw [← Finset.mul_sum] at htot
  exact htot

/-! ## Section 5b: Combined Summed `S3`, Harmonic, and `R2_big` Dual-Tree `+1` Leaf Bounds -/

/-- Helper: `(N - δ)^(-p) ≤ (1004/1000) * N^(-p)` for `4096 ≤ N`, `δ ≤ 4`, `p = 29/8` (and `1003/1000` for `p = 21/8`). -/
private theorem sub_rpow_21_le {N δ : Nat} (hN : 4096 ≤ N) (hδ : δ ≤ 4) :
    ((N - δ : Nat) : ℝ) ^ (-(21 / 8 : ℝ)) ≤ (1003 / 1000 : ℝ) * (N : ℝ) ^ (-(21 / 8 : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNd0 : (0 : ℝ) < ((N - δ : Nat) : ℝ) := by exact_mod_cast (show 0 < N - δ by omega)
  have hrat : (N : ℝ) / ((N - δ : Nat) : ℝ) ≤ 1024 / 1023 := by
    rw [div_le_div_iff₀ hNd0 (by norm_num)]
    have hnat : N * 1023 ≤ 1024 * (N - δ) := by omega
    exact_mod_cast hnat
  have hpow1 := Real.rpow_le_rpow (by positivity) hrat (by norm_num : (0 : ℝ) ≤ 21 / 8)
  have hpow2 : (1024 / 1023 : ℝ) ^ (21 / 8 : ℝ) ≤ 1003 / 1000 :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast ((1024 / 1023 : ℝ) ^ (21 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
          show (21 / 8 : ℝ) * (8 : Nat) = ((21 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  have hle := hpow1.trans hpow2
  rw [Real.div_rpow hN0.le hNd0.le, div_le_iff₀ (Real.rpow_pos_of_pos hNd0 _)] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg hNd0.le (-(21 / 8 : ℝ))) (Real.rpow_nonneg hN0.le (-(21 / 8 : ℝ))))
  have hc1 : (N : ℝ) ^ (21 / 8 : ℝ) * (((N - δ : Nat) : ℝ) ^ (-(21 / 8 : ℝ)) * (N : ℝ) ^ (-(21 / 8 : ℝ))) =
      ((N - δ : Nat) : ℝ) ^ (-(21 / 8 : ℝ)) := by
    rw [mul_comm (((N - δ : Nat) : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero, one_mul]
  have hc2 : (1003 / 1000 : ℝ) * ((N - δ : Nat) : ℝ) ^ (21 / 8 : ℝ) *
      (((N - δ : Nat) : ℝ) ^ (-(21 / 8 : ℝ)) * (N : ℝ) ^ (-(21 / 8 : ℝ))) =
      (1003 / 1000 : ℝ) * (N : ℝ) ^ (-(21 / 8 : ℝ)) := by
    have h := Real.rpow_add hNd0 (21 / 8 : ℝ) (-(21 / 8 : ℝ))
    rw [add_neg_cancel, Real.rpow_zero] at h
    calc (1003 / 1000 : ℝ) * ((N - δ : Nat) : ℝ) ^ (21 / 8 : ℝ) *
            (((N - δ : Nat) : ℝ) ^ (-(21 / 8 : ℝ)) * (N : ℝ) ^ (-(21 / 8 : ℝ)))
        = (1003 / 1000 : ℝ) * (((N - δ : Nat) : ℝ) ^ (21 / 8 : ℝ) * ((N - δ : Nat) : ℝ) ^ (-(21 / 8 : ℝ))) *
            (N : ℝ) ^ (-(21 / 8 : ℝ)) := by ring
      _ = (1003 / 1000 : ℝ) * (N : ℝ) ^ (-(21 / 8 : ℝ)) := by rw [← h, mul_one]
  linarith

private theorem sub_rpow_29_le {N δ : Nat} (hN : 4096 ≤ N) (hδ : δ ≤ 4) :
    ((N - δ : Nat) : ℝ) ^ (-(29 / 8 : ℝ)) ≤ (1004 / 1000 : ℝ) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNd0 : (0 : ℝ) < ((N - δ : Nat) : ℝ) := by exact_mod_cast (show 0 < N - δ by omega)
  have hrat : (N : ℝ) / ((N - δ : Nat) : ℝ) ≤ 1024 / 1023 := by
    rw [div_le_div_iff₀ hNd0 (by norm_num)]
    have hnat : N * 1023 ≤ 1024 * (N - δ) := by omega
    exact_mod_cast hnat
  have hpow1 := Real.rpow_le_rpow (by positivity) hrat (by norm_num : (0 : ℝ) ≤ 29 / 8)
  have hpow2 : (1024 / 1023 : ℝ) ^ (29 / 8 : ℝ) ≤ 1004 / 1000 :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast ((1024 / 1023 : ℝ) ^ (29 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
          show (29 / 8 : ℝ) * (8 : Nat) = ((29 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  have hle := hpow1.trans hpow2
  rw [Real.div_rpow hN0.le hNd0.le, div_le_iff₀ (Real.rpow_pos_of_pos hNd0 _)] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg hNd0.le (-(29 / 8 : ℝ))) (Real.rpow_nonneg hN0.le (-(29 / 8 : ℝ))))
  have hc1 : (N : ℝ) ^ (29 / 8 : ℝ) * (((N - δ : Nat) : ℝ) ^ (-(29 / 8 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ))) =
      ((N - δ : Nat) : ℝ) ^ (-(29 / 8 : ℝ)) := by
    rw [mul_comm (((N - δ : Nat) : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero, one_mul]
  have hc2 : (1004 / 1000 : ℝ) * ((N - δ : Nat) : ℝ) ^ (29 / 8 : ℝ) *
      (((N - δ : Nat) : ℝ) ^ (-(29 / 8 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ))) =
      (1004 / 1000 : ℝ) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
    have h := Real.rpow_add hNd0 (29 / 8 : ℝ) (-(29 / 8 : ℝ))
    rw [add_neg_cancel, Real.rpow_zero] at h
    calc (1004 / 1000 : ℝ) * ((N - δ : Nat) : ℝ) ^ (29 / 8 : ℝ) *
            (((N - δ : Nat) : ℝ) ^ (-(29 / 8 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)))
        = (1004 / 1000 : ℝ) * (((N - δ : Nat) : ℝ) ^ (29 / 8 : ℝ) * ((N - δ : Nat) : ℝ) ^ (-(29 / 8 : ℝ))) *
            (N : ℝ) ^ (-(29 / 8 : ℝ)) := by ring
      _ = (1004 / 1000 : ℝ) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by rw [← h, mul_one]
  linarith

private theorem sub_rpow_13_le {N δ : Nat} (hN : 4096 ≤ N) (hδ : δ ≤ 4) :
    ((N - δ : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) ≤ (1004 / 1000 : ℝ) * (N : ℝ) ^ (-(13 / 8 : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNd0 : (0 : ℝ) < ((N - δ : Nat) : ℝ) := by exact_mod_cast (show 0 < N - δ by omega)
  have hrat : (N : ℝ) / ((N - δ : Nat) : ℝ) ≤ 1024 / 1023 := by
    rw [div_le_div_iff₀ hNd0 (by norm_num)]
    have hnat : N * 1023 ≤ 1024 * (N - δ) := by omega
    exact_mod_cast hnat
  have hpow1 := Real.rpow_le_rpow (by positivity) hrat (by norm_num : (0 : ℝ) ≤ 13 / 8)
  have hpow2 : (1024 / 1023 : ℝ) ^ (13 / 8 : ℝ) ≤ 1004 / 1000 :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast ((1024 / 1023 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
          show (13 / 8 : ℝ) * (8 : Nat) = ((13 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  have hle := hpow1.trans hpow2
  rw [Real.div_rpow hN0.le hNd0.le, div_le_iff₀ (Real.rpow_pos_of_pos hNd0 _)] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg (Real.rpow_nonneg hNd0.le (-(13 / 8 : ℝ))) (Real.rpow_nonneg hN0.le (-(13 / 8 : ℝ))))
  have hc1 : (N : ℝ) ^ (13 / 8 : ℝ) * (((N - δ : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) * (N : ℝ) ^ (-(13 / 8 : ℝ))) =
      ((N - δ : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) := by
    rw [mul_comm (((N - δ : Nat) : ℝ) ^ _), ← mul_assoc, ← Real.rpow_add hN0, add_neg_cancel, Real.rpow_zero, one_mul]
  have hc2 : (1004 / 1000 : ℝ) * ((N - δ : Nat) : ℝ) ^ (13 / 8 : ℝ) *
      (((N - δ : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) * (N : ℝ) ^ (-(13 / 8 : ℝ))) =
      (1004 / 1000 : ℝ) * (N : ℝ) ^ (-(13 / 8 : ℝ)) := by
    have h := Real.rpow_add hNd0 (13 / 8 : ℝ) (-(13 / 8 : ℝ))
    rw [add_neg_cancel, Real.rpow_zero] at h
    calc (1004 / 1000 : ℝ) * ((N - δ : Nat) : ℝ) ^ (13 / 8 : ℝ) *
            (((N - δ : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) * (N : ℝ) ^ (-(13 / 8 : ℝ)))
        = (1004 / 1000 : ℝ) * (((N - δ : Nat) : ℝ) ^ (13 / 8 : ℝ) * ((N - δ : Nat) : ℝ) ^ (-(13 / 8 : ℝ))) *
            (N : ℝ) ^ (-(13 / 8 : ℝ)) := by ring
      _ = (1004 / 1000 : ℝ) * (N : ℝ) ^ (-(13 / 8 : ℝ)) := by rw [← h, mul_one]
  linarith

/-- Sum of `psiB4625_R9` over balanced `(u, v)` with `s = u + v ≥ N` (`4096 ≤ N`): Case A (`v` odd). -/
private theorem sum_bal_S3_A_le (N M : Nat) (hN : 4096 ≤ N) :
    let U := (Finset.Icc N M).biUnion (fun s =>
      ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1)).image (fun u => (u, s - u)))
    (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
      ((1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) * (N : ℝ) ^ (-(21 / 8 : ℝ)) +
      (8 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
  intro U
  have hnon : ∀ uv : Nat × Nat, 0 ≤ if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0 := by
    intro uv; split_ifs with h
    · exact (psiB4625_R9_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2)).le
    · exact le_rfl
  have h1 := finset_sum_biUnion_le_r10 (Finset.Icc N M)
    (fun s => ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1)).image (fun u => (u, s - u)))
    (fun uv => if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) hnon
  have hper : ∀ s ∈ Finset.Icc N M,
      (∑ uv ∈ ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1)).image (fun u => (u, s - u)),
        if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
        ((1 / 6 : ℝ) * C4625_ALL) * (s : ℝ) ^ (-((21 / 8 : ℝ) + 1)) +
        (8 * C4625_MAX) * (s : ℝ) ^ (-((29 / 8 : ℝ) + 1)) := by
    intro s hs
    have hs3 : 3 ≤ s := by have := (Finset.mem_Icc.mp hs).1; omega
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    have heq : (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1),
        if 0 < u ∧ 0 < s - u then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1),
          psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      apply Finset.sum_congr rfl; intro u hu
      have hf := Finset.mem_filter.mp hu; obtain ⟨h1', _⟩ := Finset.mem_Icc.mp hf.1
      rw [if_pos ⟨by omega, by omega⟩]
    rw [heq]
    refine (sum_bal_psiB4625_fixed_s_A s hs3).trans_eq ?_
    have hsp1 : (s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((21 / 8 : ℝ) + 1)) := by
      rw [show (s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hs0]; congr 1; norm_num
    have hsp2 : (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((29 / 8 : ℝ) + 1)) := by congr 1; norm_num
    rw [add_mul, show (s : ℝ) / 6 * C4625_ALL * (s : ℝ) ^ (-(37 / 8 : ℝ)) =
      ((1 / 6 : ℝ) * C4625_ALL) * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) by ring, hsp1, hsp2]
  have h2 := h1.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have hs21 := sum_congr_set_rpow_le (p := 21 / 8) (by norm_num) (Finset.Icc N M) N 1 0 (by decide) (by omega)
    (fun s hs => ⟨(Finset.mem_Icc.mp hs).1, Nat.mod_one s⟩)
  have hs29 := sum_congr_set_rpow_le (p := 29 / 8) (by norm_num) (Finset.Icc N M) N 1 0 (by decide) (by omega)
    (fun s hs => ⟨(Finset.mem_Icc.mp hs).1, Nat.mod_one s⟩)
  have hsub21 := sub_rpow_21_le hN (by decide : 1 ≤ 4)
  have hsub29 := sub_rpow_29_le hN (by decide : 1 ≤ 4)
  have hCA : 0 ≤ (1 / 6 : ℝ) * C4625_ALL := by unfold C4625_ALL; exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num))
  have hCM : 0 ≤ 8 * C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  have hA1 : ((1 / 6 : ℝ) * C4625_ALL) * (∑ s ∈ Finset.Icc N M, (s : ℝ) ^ (-((21 / 8 : ℝ) + 1))) ≤
      ((1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) * (N : ℝ) ^ (-(21 / 8 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (hs21.trans (mul_le_mul_of_nonneg_left hsub21 (by norm_num))) hCA
    refine this.trans_eq ?_; norm_num; ring
  have hA2 : (8 * C4625_MAX) * (∑ s ∈ Finset.Icc N M, (s : ℝ) ^ (-((29 / 8 : ℝ) + 1))) ≤
      (8 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (hs29.trans (mul_le_mul_of_nonneg_left hsub29 (by norm_num))) hCM
    refine this.trans_eq ?_; norm_num; ring
  exact h2.trans (add_le_add hA1 hA2)

/-- Sum of `psiB4625_R9` over balanced `(u, v)` with odd `s = u + v ≥ N` (`4096 ≤ N`): Case E (`u < v`, `2^cong ∣ u`). -/
private theorem sum_bal_S3_E_le (N M cong : Nat) (hN : 4096 ≤ N) :
    let U := ((Finset.Icc N M).filter (fun s => s % 2 = 1)).biUnion (fun s =>
      ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
    (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
      ((1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (N : ℝ) ^ (-(21 / 8 : ℝ)) +
      (2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
  intro U
  have hnon : ∀ uv : Nat × Nat, 0 ≤ if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0 := by
    intro uv; split_ifs with h
    · exact (psiB4625_R9_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2)).le
    · exact le_rfl
  have h1 := finset_sum_biUnion_le_r10 ((Finset.Icc N M).filter (fun s => s % 2 = 1))
    (fun s => ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
    (fun uv => if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) hnon
  have hper : ∀ s ∈ (Finset.Icc N M).filter (fun s => s % 2 = 1),
      (∑ uv ∈ ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)),
        if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
        ((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * (s : ℝ) ^ (-((21 / 8 : ℝ) + 1)) +
        (4 * C4625_MAX) * (s : ℝ) ^ (-((29 / 8 : ℝ) + 1)) := by
    intro s hs
    have hs3 : 3 ≤ s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    have heq : (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u),
        if 0 < u ∧ 0 < s - u then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u),
          psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      apply Finset.sum_congr rfl; intro u hu
      have hf := Finset.mem_filter.mp hu; obtain ⟨h1', _⟩ := Finset.mem_Icc.mp hf.1
      have := hf.2.2.1; rw [if_pos ⟨by omega, by omega⟩]
    rw [heq]
    refine (sum_bal_psiB4625_fixed_s_E s cong hs3).trans_eq ?_
    have hsp1 : (s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((21 / 8 : ℝ) + 1)) := by
      rw [show (s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hs0]; congr 1; norm_num
    have hsp2 : (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((29 / 8 : ℝ) + 1)) := by congr 1; norm_num
    rw [add_mul, show (s : ℝ) / 6 / (2 : ℝ) ^ cong * C4625_L * (s : ℝ) ^ (-(37 / 8 : ℝ)) =
      ((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) by ring, hsp1, hsp2]
  have h2 := h1.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have hs21 := sum_congr_set_rpow_le (p := 21 / 8) (by norm_num) ((Finset.Icc N M).filter (fun s => s % 2 = 1)) N 2 1 (by decide) (by omega)
    (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩)
  have hs29 := sum_congr_set_rpow_le (p := 29 / 8) (by norm_num) ((Finset.Icc N M).filter (fun s => s % 2 = 1)) N 2 1 (by decide) (by omega)
    (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩)
  have hsub21 := sub_rpow_21_le hN (by decide : 2 ≤ 4)
  have hsub29 := sub_rpow_29_le hN (by decide : 2 ≤ 4)
  have hCL : 0 ≤ (1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L := by
    have : 0 ≤ C4625_L := by unfold C4625_L pieceC; norm_num
    positivity
  have hCM : 0 ≤ 4 * C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  have hE1 : ((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * (∑ s ∈ (Finset.Icc N M).filter (fun s => s % 2 = 1), (s : ℝ) ^ (-((21 / 8 : ℝ) + 1))) ≤
      ((1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (N : ℝ) ^ (-(21 / 8 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (hs21.trans (mul_le_mul_of_nonneg_left hsub21 (by norm_num))) hCL
    refine this.trans_eq ?_; rw [zpow_neg, zpow_natCast]; norm_num; ring
  have hE2 : (4 * C4625_MAX) * (∑ s ∈ (Finset.Icc N M).filter (fun s => s % 2 = 1), (s : ℝ) ^ (-((29 / 8 : ℝ) + 1))) ≤
      (2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (hs29.trans (mul_le_mul_of_nonneg_left hsub29 (by norm_num))) hCM
    refine this.trans_eq ?_; norm_num; ring
  exact h2.trans (add_le_add hE1 hE2)

/-- Sum of `psiB4625_R9` over balanced `(u, v)` with `u, v` odd, `2^cong ∣ (u - v)`, `s ≥ N` (`4096 ≤ N`, `1 ≤ cong`): Case O. -/
private theorem sum_bal_S3_O_le (N M cong : Nat) (hN : 4096 ≤ N) (hc : 1 ≤ cong) :
    let sPred : Nat → Prop := fun s => if cong = 1 then s % 2 = 0 else s % 4 = 2
    let U := ((Finset.Icc N M).filter sPred).biUnion (fun s =>
      ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
        (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
    (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
      ((1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (N : ℝ) ^ (-(21 / 8 : ℝ)) +
      (4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
  intro sPred U
  have hnon : ∀ uv : Nat × Nat, 0 ≤ if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0 := by
    intro uv; split_ifs with h
    · exact (psiB4625_R9_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2)).le
    · exact le_rfl
  have h1 := finset_sum_biUnion_le_r10 ((Finset.Icc N M).filter sPred)
    (fun s => ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
      (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
    (fun uv => if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) hnon
  let coeffMain : ℝ := if cong = 1 then (1 / 6 : ℝ) * C4625_ALL else (1 / 3 : ℝ) / (2 : ℝ) ^ (cong - 1) * C4625_ALL
  have hper : ∀ s ∈ (Finset.Icc N M).filter sPred,
      (∑ uv ∈ ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)),
        if 0 < uv.1 ∧ 0 < uv.2 then psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
        coeffMain * (s : ℝ) ^ (-((21 / 8 : ℝ) + 1)) +
        (8 * C4625_MAX) * (s : ℝ) ^ (-((29 / 8 : ℝ) + 1)) := by
    intro s hs
    have hs3 : 3 ≤ s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    have heq : (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))),
        if 0 < u ∧ 0 < s - u then psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))),
          psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      apply Finset.sum_congr rfl; intro u hu
      have hf := Finset.mem_filter.mp hu; obtain ⟨h1', _⟩ := Finset.mem_Icc.mp hf.1
      have := hf.2.2.2.1; rw [if_pos ⟨by omega, by omega⟩]
    rw [heq]
    refine (sum_bal_psiB4625_fixed_s_O s cong hs3 hc).trans_eq ?_
    have hsp1 : (s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((21 / 8 : ℝ) + 1)) := by
      rw [show (s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (1 : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hs0]; congr 1; norm_num
    have hsp2 : (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((29 / 8 : ℝ) + 1)) := by congr 1; norm_num
    dsimp only [coeffMain]; split_ifs
    · rw [add_mul, show (s : ℝ) / 6 * C4625_ALL * (s : ℝ) ^ (-(37 / 8 : ℝ)) =
        ((1 / 6 : ℝ) * C4625_ALL) * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) by ring, hsp1, hsp2]
    · rw [add_mul, show (s : ℝ) / 3 / (2 : ℝ) ^ (cong - 1) * C4625_ALL * (s : ℝ) ^ (-(37 / 8 : ℝ)) =
        ((1 / 3 : ℝ) / (2 : ℝ) ^ (cong - 1) * C4625_ALL) * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) by ring, hsp1, hsp2]
  have h2 := h1.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have hCA_nn : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
  have hCM : 0 ≤ 8 * C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  have hcoeff_nn : 0 ≤ coeffMain := by dsimp only [coeffMain]; split_ifs <;> positivity
  by_cases hc1 : cong = 1
  · subst hc1
    have hs21 := sum_congr_set_rpow_le (p := 21 / 8) (by norm_num) ((Finset.Icc N M).filter sPred) N 2 0 (by decide) (by omega)
      (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred] using (Finset.mem_filter.mp hs).2⟩)
    have hs29 := sum_congr_set_rpow_le (p := 29 / 8) (by norm_num) ((Finset.Icc N M).filter sPred) N 2 0 (by decide) (by omega)
      (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred] using (Finset.mem_filter.mp hs).2⟩)
    have hsub21 := sub_rpow_21_le hN (by decide : 2 ≤ 4)
    have hsub29 := sub_rpow_29_le hN (by decide : 2 ≤ 4)
    have hO1 : coeffMain * (∑ s ∈ (Finset.Icc N M).filter sPred, (s : ℝ) ^ (-((21 / 8 : ℝ) + 1))) ≤
        ((1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) * (2 : ℝ) ^ (-((1 : Nat) : Int)) * (N : ℝ) ^ (-(21 / 8 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (hs21.trans (mul_le_mul_of_nonneg_left hsub21 (by norm_num))) hcoeff_nn
      refine this.trans_eq ?_; dsimp only [coeffMain]; norm_num; ring
    have hO2 : (8 * C4625_MAX) * (∑ s ∈ (Finset.Icc N M).filter sPred, (s : ℝ) ^ (-((29 / 8 : ℝ) + 1))) ≤
        (4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (hs29.trans (mul_le_mul_of_nonneg_left hsub29 (by norm_num))) hCM
      refine this.trans_eq ?_; norm_num; ring
    exact h2.trans (add_le_add hO1 hO2)
  · have hs21 := sum_congr_set_rpow_le (p := 21 / 8) (by norm_num) ((Finset.Icc N M).filter sPred) N 4 2 (by decide) (by omega)
      (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred, hc1] using (Finset.mem_filter.mp hs).2⟩)
    have hs29 := sum_congr_set_rpow_le (p := 29 / 8) (by norm_num) ((Finset.Icc N M).filter sPred) N 4 2 (by decide) (by omega)
      (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred, hc1] using (Finset.mem_filter.mp hs).2⟩)
    have hsub21 := sub_rpow_21_le hN (by decide : 4 ≤ 4)
    have hsub29 := sub_rpow_29_le hN (by decide : 4 ≤ 4)
    have h2eq : (2 : ℝ) ^ cong = 2 * (2 : ℝ) ^ (cong - 1) := by
      have : (2 : ℝ) ^ cong = (2 : ℝ) ^ (1 + (cong - 1)) := by congr 1; omega
      rw [this, pow_add, pow_one]
    have hO1 : coeffMain * (∑ s ∈ (Finset.Icc N M).filter sPred, (s : ℝ) ^ (-((21 / 8 : ℝ) + 1))) ≤
        ((1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (N : ℝ) ^ (-(21 / 8 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (hs21.trans (mul_le_mul_of_nonneg_left hsub21 (by norm_num))) hcoeff_nn
      refine this.trans_eq ?_; dsimp only [coeffMain]; rw [if_neg hc1, zpow_neg, zpow_natCast, h2eq]; norm_num; ring
    have hO2 : (8 * C4625_MAX) * (∑ s ∈ (Finset.Icc N M).filter sPred, (s : ℝ) ^ (-((29 / 8 : ℝ) + 1))) ≤
        (4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
      have h1' := mul_le_mul_of_nonneg_left (hs29.trans (mul_le_mul_of_nonneg_left hsub29 (by norm_num))) hCM
      have h2' : (8 * C4625_MAX) * ((1 / ((4 : Nat) * (29 / 8 : ℝ))) * ((1004 / 1000 : ℝ) * (N : ℝ) ^ (-(29 / 8 : ℝ)))) =
          (2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by norm_num; ring
      rw [h2'] at h1'
      have hnn : 0 ≤ (2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) * (N : ℝ) ^ (-(29 / 8 : ℝ)) := by
        have : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
        positivity
      linarith
    exact h2.trans (add_le_add hO1 hO2)

/-! ## Section 5c: Mod-4 Octave Sums, Harmonic `E`/`O`, Dual-Tree `+1` Part 2, and Corner-Escape Lemmas -/

/-- Count of numbers in `[a, a + 4*n)` congruent to `b` mod `4` (`b < 4`) is `n`. -/
private theorem card_Ico_mod4 (a n b : Nat) (hb : b < 4) :
    ((Finset.Ico a (a + 4 * n)).filter (fun s => s % 4 = b)).card = n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Ico a (a + 4 * (n + 1)) =
        Finset.Ico a (a + 4) ∪ Finset.Ico (a + 4) ((a + 4) + 4 * n) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint ((Finset.Ico a (a + 4)).filter (fun s => s % 4 = b))
        ((Finset.Ico (a + 4) ((a + 4) + 4 * n)).filter (fun s => s % 4 = b)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
    have h1 : ((Finset.Ico a (a + 4)).filter (fun s => s % 4 = b)).card = 1 := by
      let y := a + (b + 4 - a % 4) % 4
      have hy : (Finset.Ico a (a + 4)).filter (fun s => s % 4 = b) = {y} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, y]; omega
      rw [hy, Finset.card_singleton]
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, h1, ih (a + 4)]
    omega

/-- 4-quarter-octave bound for `s % 4 = 2` on `[2^k, 2^(k+1))` (`k ≥ 3`): `≤ 319 / 1680`. -/
private theorem sum_octave_mod4_inv_le (k : Nat) (hk : 3 ≤ k) :
    (∑ s ∈ (Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1))).filter (fun (s : Nat) => s % 4 = 2), (1 : ℝ) / (s : ℝ)) ≤ (319 / 1680 : ℝ) := by
  by_cases hk3 : k = 3
  · subst hk3
    have hset : (Finset.Ico (2 ^ 3 : Nat) (2 ^ (3 + 1))).filter (fun (s : Nat) => s % 4 = 2) = {10, 14} := by decide
    rw [hset, Finset.sum_pair (by decide : (10 : Nat) ≠ 14)]; norm_num
  · set q := 2 ^ (k - 2)
    set hq4 := 2 ^ (k - 4)
    have hq_eq : q = 4 * hq4 := by
      have : 2 ^ (k - 2) = 2 ^ 2 * 2 ^ (k - 4) := by rw [← pow_add]; congr 1; omega
      omega
    have hq : 0 < q := Nat.two_pow_pos (k - 2)
    have h2k : 2 ^ k = 4 * q := by
      have : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add]; congr 1; omega
      omega
    have h2k1 : 2 ^ (k + 1) = 8 * q := by rw [pow_succ]; omega
    rw [h2k, h2k1]
    have hsplit : ∀ a b1 c : Nat, a ≤ b1 → b1 ≤ c →
        (∑ s ∈ (Finset.Ico a c).filter (fun (s : Nat) => s % 4 = 2), (1 : ℝ) / (s : ℝ)) =
          (∑ s ∈ (Finset.Ico a b1).filter (fun (s : Nat) => s % 4 = 2), (1 : ℝ) / (s : ℝ)) +
          (∑ s ∈ (Finset.Ico b1 c).filter (fun (s : Nat) => s % 4 = 2), (1 : ℝ) / (s : ℝ)) := by
      intro a b1 c h1 h2
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit (4 * q) (5 * q) (8 * q) (by omega) (by omega),
        hsplit (5 * q) (6 * q) (8 * q) (by omega) (by omega),
        hsplit (6 * q) (7 * q) (8 * q) (by omega) (by omega)]
    have hseg : ∀ m : Nat, 0 < m →
        (∑ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun (s : Nat) => s % 4 = 2), (1 : ℝ) / (s : ℝ)) ≤
          (1 : ℝ) / (4 * (m : ℝ)) := by
      intro m hm
      have hle : ∀ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun (s : Nat) => s % 4 = 2),
          (1 : ℝ) / (s : ℝ) ≤ (1 : ℝ) / ((m * q : Nat) : ℝ) := by
        intro s hs
        exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hm hq)
          (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1)
      have hs := Finset.sum_le_sum hle
      have hcard : ((Finset.Ico (m * q) ((m + 1) * q)).filter (fun (s : Nat) => s % 4 = 2)).card = hq4 := by
        rw [show (m + 1) * q = m * q + 4 * hq4 by rw [Nat.add_mul, one_mul, hq_eq]]
        exact card_Ico_mod4 (m * q) hq4 2 (by decide)
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at hs
      refine hs.trans_eq ?_
      have hq4R : (hq4 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos (k - 4)))
      rw [hq_eq]; push_cast; field_simp
    have h4 := hseg 4 (by decide)
    have h5 := hseg 5 (by decide)
    have h6 := hseg 6 (by decide)
    have h7 := hseg 7 (by decide)
    simp only [show 4 + 1 = 5 from rfl, show 5 + 1 = 6 from rfl, show 6 + 1 = 7 from rfl, show 7 + 1 = 8 from rfl] at h4 h5 h6 h7
    norm_num at h4 h5 h6 h7 ⊢
    linarith

private theorem sum_Ico_mod4_inv_le (a b : Nat) (ha : 3 ≤ a) (hab : a ≤ b) :
    (∑ s ∈ (Finset.Ico (2 ^ a : Nat) (2 ^ b)).filter (fun (s : Nat) => s % 4 = 2), (1 : ℝ) / (s : ℝ)) ≤
      ((b - a : Nat) : ℝ) * (319 / 1680 : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : (Finset.Ico (2 ^ a : Nat) (2 ^ (a + (d + 1)))).filter (fun (s : Nat) => s % 4 = 2) =
        (Finset.Ico (2 ^ a : Nat) (2 ^ (a + d))).filter (fun (s : Nat) => s % 4 = 2) ∪
        (Finset.Ico (2 ^ (a + d) : Nat) (2 ^ (a + d + 1))).filter (fun (s : Nat) => s % 4 = 2) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
      have hle : 2 ^ a ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show a + (d + 1) = a + d + 1 by omega]; omega
    rw [hsplit, Finset.sum_union]
    · have ho := sum_octave_mod4_inv_le (a + d) (by omega)
      push_cast; linarith
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega

/-- 4-quarter-octave bound for `s % 4 = 2` of `s^(-13/8)` on `[2^k, 2^(k+1))` (`k ≥ 4`): `≤ (2617/16000) * 2^(-5k/8)`. -/
private theorem sum_octave_mod4_rpow13_le (k : Nat) (hk : 4 ≤ k) :
    (∑ s ∈ (Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1))).filter (fun (s : Nat) => s % 4 = 2), (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤
      (2617 / 16000 : ℝ) * (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
  set q := 2 ^ (k - 2)
  set hq4 := 2 ^ (k - 4)
  have hq_eq : q = 4 * hq4 := by
    have : 2 ^ (k - 2) = 2 ^ 2 * 2 ^ (k - 4) := by rw [← pow_add]; congr 1; omega
    omega
  have hq : 0 < q := Nat.two_pow_pos (k - 2)
  have h2k : 2 ^ k = 4 * q := by
    have : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add]; congr 1; omega
    omega
  have h2k1 : 2 ^ (k + 1) = 8 * q := by rw [pow_succ]; omega
  rw [h2k, h2k1]
  have hsplit : ∀ a b1 c : Nat, a ≤ b1 → b1 ≤ c →
      (∑ s ∈ (Finset.Ico a c).filter (fun (s : Nat) => s % 4 = 2), (s : ℝ) ^ (-(13 / 8 : ℝ))) =
        (∑ s ∈ (Finset.Ico a b1).filter (fun (s : Nat) => s % 4 = 2), (s : ℝ) ^ (-(13 / 8 : ℝ))) +
        (∑ s ∈ (Finset.Ico b1 c).filter (fun (s : Nat) => s % 4 = 2), (s : ℝ) ^ (-(13 / 8 : ℝ))) := by
    intro a b1 c h1 h2
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit (4 * q) (5 * q) (8 * q) (by omega) (by omega),
      hsplit (5 * q) (6 * q) (8 * q) (by omega) (by omega),
      hsplit (6 * q) (7 * q) (8 * q) (by omega) (by omega)]
  have hseg : ∀ (m : Nat) (c : ℝ), 0 < m → ((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) ≤ c →
      (∑ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun (s : Nat) => s % 4 = 2), (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤
        (c / 16) * (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
    intro m c hm hc
    have hpos_mq : (0 : ℝ) < ((m * q : Nat) : ℝ) := by exact_mod_cast Nat.mul_pos hm hq
    have hle : ∀ s ∈ (Finset.Ico (m * q) ((m + 1) * q)).filter (fun (s : Nat) => s % 4 = 2),
        (s : ℝ) ^ (-(13 / 8 : ℝ)) ≤ ((m * q : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) := by
      intro s hs
      have hge : ((m * q : Nat) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hpos_mq.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos_mq _) (Real.rpow_le_rpow hpos_mq.le hge (by norm_num))
    have hs := Finset.sum_le_sum hle
    have hcard : ((Finset.Ico (m * q) ((m + 1) * q)).filter (fun (s : Nat) => s % 4 = 2)).card = hq4 := by
      rw [show (m + 1) * q = m * q + 4 * hq4 by rw [Nat.add_mul, one_mul, hq_eq]]
      exact card_Ico_mod4 (m * q) hq4 2 (by decide)
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hs
    have h2k_R : ((2 ^ k : Nat) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    have hmq_eq : ((m * q : Nat) : ℝ) = ((m : ℝ) / 4) * (2 : ℝ) ^ (k : ℝ) := by
      have : (4 : ℝ) * ((m * q : Nat) : ℝ) = (m : ℝ) * ((2 ^ k : Nat) : ℝ) := by
        exact_mod_cast (show 4 * (m * q) = m * 2 ^ k by rw [h2k]; ring)
      rw [h2k_R] at this; linarith
    have hhq4_eq : (hq4 : ℝ) = (1 / 16 : ℝ) * (2 : ℝ) ^ (k : ℝ) := by
      have : (16 : ℝ) * (hq4 : ℝ) = ((2 ^ k : Nat) : ℝ) := by exact_mod_cast (show 16 * hq4 = 2 ^ k by omega)
      rw [h2k_R] at this; linarith
    have hpow_mq : ((m * q : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) = ((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8)) := by
      rw [hmq_eq, Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have hprod_eq : (hq4 : ℝ) * ((m * q : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) =
        (((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) / 16) * (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
      rw [hhq4_eq, hpow_mq]
      have hcomb : (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8)) = (2 : ℝ) ^ (-(5 * (k : ℝ) / 8)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc (1 / 16 : ℝ) * (2 : ℝ) ^ (k : ℝ) * (((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8)))
          = (((4 : ℝ) / (m : ℝ)) ^ (13 / 8 : ℝ) / 16) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(13 * (k : ℝ) / 8))) := by ring
        _ = _ := by rw [hcomb]
    rw [hprod_eq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num)) (by positivity))
  have h4 := hseg 4 1 (by decide) (by norm_num)
  have h5 := hseg 5 (696 / 1000) (by decide) (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
    push_cast; rw [← Real.rpow_natCast ((4 / 5 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
        show (13 / 8 : ℝ) * (8 : Nat) = ((13 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num))
  have h6 := hseg 6 (518 / 1000) (by decide) (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
    push_cast; rw [← Real.rpow_natCast ((4 / 6 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
        show (13 / 8 : ℝ) * (8 : Nat) = ((13 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num))
  have h7 := hseg 7 (403 / 1000) (by decide) (le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
    push_cast; rw [← Real.rpow_natCast ((4 / 7 : ℝ) ^ (13 / 8 : ℝ)) 8, ← Real.rpow_mul (by norm_num),
        show (13 / 8 : ℝ) * (8 : Nat) = ((13 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num))
  simp only [show 4 + 1 = 5 from rfl, show 5 + 1 = 6 from rfl, show 6 + 1 = 7 from rfl, show 7 + 1 = 8 from rfl] at h4 h5 h6 h7
  linarith

/-- Total `s % 4 = 2` tail sum `∑_{s ∈ S} s^(-13/8) ≤ (931/2000) * 2^(-5*h/8)` for `h ≥ 4`. -/
private theorem sum_set_mod4_rpow13_le (S : Finset Nat) (h : Nat) (hh : 4 ≤ h)
    (hS : ∀ s ∈ S, 2 ^ h ≤ s ∧ s % 4 = 2) :
    (∑ s ∈ S, (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤ (931 / 2000 : ℝ) * (2 : ℝ) ^ (-(5 * (h : ℝ) / 8)) := by
  by_cases hne : S.Nonempty
  · set M := S.max' hne
    set D := Nat.log 2 M + 1 - h
    have hcov : S ⊆ (Finset.range D).biUnion (fun d => (Finset.Ico (2 ^ (h + d) : Nat) (2 ^ (h + d + 1))).filter (fun (s : Nat) => s % 4 = 2)) := by
      intro s hs
      have hge := (hS s hs).1
      have hle : s ≤ M := Finset.le_max' S s hs
      have hlog_ge : h ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) hge
      have hlog_le : Nat.log 2 s ≤ Nat.log 2 M := Nat.log_mono_right hle
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 s - h, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, (hS s hs).2⟩⟩
      · rw [show h + (Nat.log 2 s - h) = Nat.log 2 s by omega]; exact Nat.pow_log_le_self 2 (by have := Nat.two_pow_pos h; omega)
      · rw [show h + (Nat.log 2 s - h) + 1 = Nat.log 2 s + 1 by omega]; exact Nat.lt_pow_succ_log_self (by decide) s
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Real.rpow_nonneg (by positivity) _)).trans
      (finset_sum_biUnion_le_r10 (Finset.range D)
        (fun d => (Finset.Ico (2 ^ (h + d) : Nat) (2 ^ (h + d + 1))).filter (fun (s : Nat) => s % 4 = 2))
        (fun s => (s : ℝ) ^ (-(13 / 8 : ℝ))) (fun _ => Real.rpow_nonneg (by positivity) _))
    have h2 : (∑ d ∈ Finset.range D, ∑ s ∈ (Finset.Ico (2 ^ (h + d) : Nat) (2 ^ (h + d + 1))).filter (fun (s : Nat) => s % 4 = 2),
        (s : ℝ) ^ (-(13 / 8 : ℝ))) ≤
        ∑ d ∈ Finset.range D, (2617 / 16000 : ℝ) * (2 : ℝ) ^ (-(5 * (h : ℝ) / 8)) * ((2 : ℝ) ^ (-(5 / 8 : ℝ))) ^ d := by
      apply Finset.sum_le_sum; intro d _
      have ho := sum_octave_mod4_rpow13_le (h + d) (by omega)
      refine ho.trans_eq ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(5 / 8 : ℝ))) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      push_cast; congr 2; ring
    rw [← Finset.mul_sum] at h2
    have hgeom := geom_sum_le_inv (r := (2 : ℝ) ^ (-(5 / 8 : ℝ))) (by positivity)
      (by rw [Real.rpow_neg (by norm_num)]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))) D
    have hr_bound : (2 : ℝ) ^ (-(5 / 8 : ℝ)) ≤ 1845 / 2845 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(5 / 8 : ℝ))) 8, ← Real.rpow_mul (by norm_num),
            show -(5 / 8 : ℝ) * (8 : Nat) = -((5 : Nat) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        norm_num)
    have hinv : 1 / (1 - (2 : ℝ) ^ (-(5 / 8 : ℝ))) ≤ 2845 / 1000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 := (h1.trans h2).trans (mul_le_mul_of_nonneg_left (hgeom.trans hinv) (by positivity))
    have hconst : (2617 / 16000 : ℝ) * (2845 / 1000 : ℝ) ≤ 931 / 2000 := by norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(5 * (h : ℝ) / 8))]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity

/-- Summed harmonic bound for balanced Case E (`s` odd, `2^h ≤ s < 2^hi_oct`, `u < s - u`, `2^cong ∣ u`, `3 ≤ h ≤ hi_oct`). -/
private theorem sum_bal_harm_E_le (h hi_oct cong : Nat) (hh : 3 ≤ h) (hho : h ≤ hi_oct) :
    let U := ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter (fun s => s % 2 = 1)).biUnion (fun s =>
      ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
    (63 / 16 : ℝ) * (∑ uv ∈ U, if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) ≤
      (319 / 1280 : ℝ) * ((hi_oct - h : Nat) : ℝ) * (2 : ℝ) ^ (-(cong : Int)) +
      (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int)) := by
  intro U
  have hnon : ∀ uv : Nat × Nat, 0 ≤ if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0 := by
    intro uv; split_ifs <;> positivity
  have h1 := finset_sum_biUnion_le_r10 ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter (fun s => s % 2 = 1))
    (fun s => ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
    (fun uv => if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) hnon
  have hper : ∀ s ∈ (Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter (fun s => s % 2 = 1),
      (∑ uv ∈ ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)),
        if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) ≤
        ((1 / 6 : ℝ) * (2 : ℝ) ^ (-(cong : Int))) * ((1 : ℝ) / (s : ℝ)) + (1 : ℝ) / ((s : ℝ) ^ 2) := by
    intro s hs
    have hs_ge : 8 ≤ s := by
      have h2h : 8 ≤ 2 ^ h := (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_right (by decide) hh
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1; omega
    have hs_odd : s % 2 = 1 := (Finset.mem_filter.mp hs).2
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    have heq : (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u),
        if 0 < u + (s - u) then (1 : ℝ) / (((u + (s - u) : Nat) : ℝ) ^ 2) else 0) =
        (((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).card : ℝ) *
          ((1 : ℝ) / ((s : ℝ) ^ 2)) := by
      have hc : ∀ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u),
          (if 0 < u + (s - u) then (1 : ℝ) / (((u + (s - u) : Nat) : ℝ) ^ 2) else 0) = (1 : ℝ) / ((s : ℝ) ^ 2) := by
        intro u hu
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
        rw [show u + (s - u) = s by omega, if_pos (by omega)]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    have hsub : (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u) ⊆
        (Finset.Icc ((s + 2) / 3) ((s - 1) / 2)).filter (fun u => 2 ^ cong ∣ u) := by
      intro u hu
      have hf := Finset.mem_filter.mp hu; have hbal := hf.2.1; unfold inBal at hbal
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hf.2.2.2⟩
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_Icc_dvd_le ((s + 2) / 3) ((s - 1) / 2) (2 ^ cong) (Nat.two_pow_pos cong))
    have hw : ((((s - 1) / 2 - (s + 2) / 3 : Nat) : ℝ)) ≤ (s : ℝ) / 6 := by
      have : 6 * ((s - 1) / 2 - (s + 2) / 3) ≤ s := by omega
      have hR : (6 : ℝ) * ((((s - 1) / 2 - (s + 2) / 3 : Nat) : ℝ)) ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    have hcard' : (((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).card : ℝ) ≤
        ((1 / 6 : ℝ) * (2 : ℝ) ^ (-(cong : Int))) * (s : ℝ) + 1 := by
      have hdiv := div_le_div_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ ((2 ^ cong : Nat) : ℝ))
      have h2eq : ((s : ℝ) / 6) / ((2 ^ cong : Nat) : ℝ) = ((1 / 6 : ℝ) * (2 : ℝ) ^ (-(cong : Int))) * (s : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcard' (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((s : ℝ) ^ 2))
    refine hmul.trans_eq ?_; field_simp
  have h2 := h1.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have hinv1 := sum_Ico_parity_inv_le h hi_oct 1 hh hho (by decide)
  have h2h_ge : 8 ≤ 2 ^ h := (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_right (by decide) hh
  have hinv2 := sum_congr_set_inv_sq_le ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter (fun s => s % 2 = 1)) (2 ^ h) 2 1
    (by decide) (by omega) (fun s hs => ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩)
  have hinv2' : (1 / ((2 : Nat) : ℝ)) / (((2 ^ h - 2 : Nat) : ℝ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int)) := by
    have h2sub : (2 : ℝ) ^ h ≤ 2 * ((2 ^ h - 2 : Nat) : ℝ) := by exact_mod_cast (show 2 ^ h ≤ 2 * (2 ^ h - 2) by omega)
    have hpos : (0 : ℝ) < ((2 ^ h - 2 : Nat) : ℝ) := by exact_mod_cast (show 0 < 2 ^ h - 2 by omega)
    have hpow : (2 : ℝ) ^ ((1 : Int) - (h : Int)) = 2 / (2 : ℝ) ^ h := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
    rw [hpow, show (1 / ((2 : Nat) : ℝ)) / (((2 ^ h - 2 : Nat) : ℝ)) = 1 / (2 * (((2 ^ h - 2 : Nat) : ℝ))) by push_cast; ring,
        show (1 / 2 : ℝ) * (2 / (2 : ℝ) ^ h) = 1 / (2 : ℝ) ^ h by ring]
    exact one_div_le_one_div_of_le (by positivity) h2sub
  have hcomb := h2.trans (add_le_add (mul_le_mul_of_nonneg_left hinv1 (by positivity)) (hinv2.trans hinv2'))
  have hmul := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 63 / 16)
  refine hmul.trans_eq ?_; ring

/-- Summed harmonic bound for balanced Case O (`cong ≥ 1`, `3 ≤ h ≤ hi_oct`). -/
private theorem sum_bal_harm_O_le (h hi_oct cong : Nat) (hh : 3 ≤ h) (hho : h ≤ hi_oct) (hc : 1 ≤ cong) :
    let sPred : Nat → Prop := fun s => if cong = 1 then s % 2 = 0 else s % 4 = 2
    let U := ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred).biUnion (fun s =>
      ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
        (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
    (63 / 16 : ℝ) * (∑ uv ∈ U, if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) ≤
      (319 / 640 : ℝ) * ((hi_oct - h : Nat) : ℝ) * (2 : ℝ) ^ (-(cong : Int)) +
      (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int)) := by
  intro sPred U
  have hnon : ∀ uv : Nat × Nat, 0 ≤ if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0 := by
    intro uv; split_ifs <;> positivity
  have h1 := finset_sum_biUnion_le_r10 ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred)
    (fun s => ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
      (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
    (fun uv => if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) hnon
  let M : Nat := if cong = 1 then 2 else 2 ^ (cong - 1)
  have hM : 0 < M := by dsimp only [M]; split_ifs <;> positivity
  have hper : ∀ s ∈ (Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred,
      (∑ uv ∈ ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)),
        if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) ≤
        ((1 / 3 : ℝ) / (M : ℝ)) * ((1 : ℝ) / (s : ℝ)) + (1 : ℝ) / ((s : ℝ) ^ 2) := by
    intro s hs
    have hs_ge : 8 ≤ s := by
      have h2h : 8 ≤ 2 ^ h := (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_right (by decide) hh
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1; omega
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    have heq : (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))),
        if 0 < u + (s - u) then (1 : ℝ) / (((u + (s - u) : Nat) : ℝ) ^ 2) else 0) =
        (((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).card : ℝ) * ((1 : ℝ) / ((s : ℝ) ^ 2)) := by
      have hc' : ∀ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
            (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))),
          (if 0 < u + (s - u) then (1 : ℝ) / (((u + (s - u) : Nat) : ℝ) ^ 2) else 0) = (1 : ℝ) / ((s : ℝ) ^ 2) := by
        intro u hu
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
        rw [show u + (s - u) = s by omega, if_pos (by omega)]
      rw [Finset.sum_congr rfl hc', Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    let r0 : Nat := if cong = 1 then 1 else (s / 2) % 2 ^ (cong - 1)
    have hsub : (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))) ⊆
        (Finset.Icc ((s + 2) / 3) (2 * s / 3)).filter (fun u => u % M = r0) := by
      intro u hu
      have hf := Finset.mem_filter.mp hu; have hbal := hf.2.1; unfold inBal at hbal
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only [M, r0]; split_ifs with hc1
      · exact hf.2.2.1
      · have hs_even : s % 2 = 0 := by omega
        obtain ⟨q, hq⟩ := hf.2.2.2.2
        have hpow : (2 ^ cong : Int) = 2 * (2 ^ (cong - 1) : Int) := by
          have : 2 ^ cong = 2 * 2 ^ (cong - 1) := by rw [← pow_succ']; congr 1; omega
          exact_mod_cast this
        have h2m : (u : Int) - ((s - u : Nat) : Int) = 2 * ((u : Int) - ((s / 2 : Nat) : Int)) := by omega
        have hdiv : ((2 ^ (cong - 1) : Nat) : Int) ∣ ((u : Int) - ((s / 2 : Nat) : Int)) := by
          refine ⟨q, ?_⟩; rw [hpow] at hq
          have hcast : ((2 ^ (cong - 1) : Nat) : Int) = (2 ^ (cong - 1) : Int) := by push_cast; rfl
          rw [hcast]; linarith
        have hmodI : (u : Int) % ((2 ^ (cong - 1) : Nat) : Int) = ((s / 2 : Nat) : Int) % ((2 ^ (cong - 1) : Nat) : Int) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
        exact_mod_cast hmodI
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_Icc_mod_le ((s + 2) / 3) (2 * s / 3) M r0 hM)
    have hw : (((2 * s / 3 - (s + 2) / 3 : Nat) : ℝ)) ≤ (s : ℝ) / 3 := by
      have : 3 * (2 * s / 3 - (s + 2) / 3) ≤ s := by omega
      have hR : (3 : ℝ) * (((2 * s / 3 - (s + 2) / 3 : Nat) : ℝ)) ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    have hcard' : (((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).card : ℝ) ≤
        ((1 / 3 : ℝ) / (M : ℝ)) * (s : ℝ) + 1 := by
      have hdiv := div_le_div_of_nonneg_right hw (by exact_mod_cast hM.le : (0 : ℝ) ≤ (M : ℝ))
      linarith [show ((s : ℝ) / 3) / (M : ℝ) = ((1 / 3 : ℝ) / (M : ℝ)) * (s : ℝ) by ring]
    have hmul := mul_le_mul_of_nonneg_right hcard' (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((s : ℝ) ^ 2))
    refine hmul.trans_eq ?_; field_simp
  have h2 := h1.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h2h_ge : 8 ≤ 2 ^ h := (show 8 = 2 ^ 3 from rfl) ▸ Nat.pow_le_pow_right (by decide) hh
  have hpow1h : (2 : ℝ) ^ ((1 : Int) - (h : Int)) = 2 / (2 : ℝ) ^ h := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
  by_cases hc1 : cong = 1
  · subst hc1
    have hinv1 : (∑ s ∈ (Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred, (1 : ℝ) / (s : ℝ)) ≤
        ((hi_oct - h : Nat) : ℝ) * (319 / 840 : ℝ) := by
      simpa only [sPred, ↓reduceIte] using sum_Ico_parity_inv_le h hi_oct 0 hh hho (by decide)
    have hinv2 := sum_congr_set_inv_sq_le ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred) (2 ^ h) 2 0
      (by decide) (by omega) (fun s hs => ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred] using (Finset.mem_filter.mp hs).2⟩)
    have hinv2' : (1 / ((2 : Nat) : ℝ)) / (((2 ^ h - 2 : Nat) : ℝ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int)) := by
      have h2sub : (2 : ℝ) ^ h ≤ 2 * ((2 ^ h - 2 : Nat) : ℝ) := by exact_mod_cast (show 2 ^ h ≤ 2 * (2 ^ h - 2) by omega)
      rw [hpow1h, show (1 / ((2 : Nat) : ℝ)) / (((2 ^ h - 2 : Nat) : ℝ)) = 1 / (2 * (((2 ^ h - 2 : Nat) : ℝ))) by push_cast; ring,
          show (1 / 2 : ℝ) * (2 / (2 : ℝ) ^ h) = 1 / (2 : ℝ) ^ h by ring]
      exact one_div_le_one_div_of_le (by positivity) h2sub
    have hcomb := h2.trans (add_le_add (mul_le_mul_of_nonneg_left hinv1 (by positivity)) (hinv2.trans hinv2'))
    have hmul := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 63 / 16)
    refine hmul.trans_eq ?_; dsimp only [M]; norm_num; ring
  · have hinv1 : (∑ s ∈ (Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred, (1 : ℝ) / (s : ℝ)) ≤
        ((hi_oct - h : Nat) : ℝ) * (319 / 1680 : ℝ) := by
      simpa only [sPred, hc1, ↓reduceIte] using sum_Ico_mod4_inv_le h hi_oct hh hho
    have hinv2 := sum_congr_set_inv_sq_le ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred) (2 ^ h) 4 2
      (by decide) (by omega) (fun s hs => ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred, hc1] using (Finset.mem_filter.mp hs).2⟩)
    have hinv2' : (1 / ((4 : Nat) : ℝ)) / (((2 ^ h - 4 : Nat) : ℝ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int)) := by
      have h2sub : (2 : ℝ) ^ h ≤ 4 * ((2 ^ h - 4 : Nat) : ℝ) := by exact_mod_cast (show 2 ^ h ≤ 4 * (2 ^ h - 4) by omega)
      rw [hpow1h, show (1 / ((4 : Nat) : ℝ)) / (((2 ^ h - 4 : Nat) : ℝ)) = 1 / (4 * (((2 ^ h - 4 : Nat) : ℝ))) by push_cast; ring,
          show (1 / 2 : ℝ) * (2 / (2 : ℝ) ^ h) = 1 / (2 : ℝ) ^ h by ring]
      exact one_div_le_one_div_of_le (by positivity) h2sub
    have hcomb := h2.trans (add_le_add (mul_le_mul_of_nonneg_left hinv1 (by positivity)) (hinv2.trans hinv2'))
    have hmul := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 63 / 16)
    refine hmul.trans_eq ?_
    have h2eq : (2 : ℝ) ^ cong = 2 * (2 : ℝ) ^ (cong - 1) := by
      have : (2 : ℝ) ^ cong = (2 : ℝ) ^ (1 + (cong - 1)) := by congr 1; omega
      rw [this, pow_add, pow_one]
    dsimp only [M]; rw [if_neg hc1, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, h2eq]; ring

/-- Dual-Tree `+1` Part 2 sum over balanced Case E (`s` odd, `2^sb_h ≤ s ≤ M`, `12 ≤ sb_h`, `cong ≤ sb_h`). -/
private theorem sum_r2_dt_part2_E_le (sb_h M cong : Nat) (hsb : 12 ≤ sb_h) (hcs : cong ≤ sb_h) :
    let U := ((Finset.Icc (2 ^ sb_h) M).filter (fun s => s % 2 = 1)).biUnion (fun s =>
      ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
    (1 / 2 : ℝ) * (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
      ((if cong + 10 ≤ sb_h then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
        else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) *
        (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))) := by
  intro U
  have hN : 4096 ≤ 2 ^ sb_h := by exact (show 4096 = 2 ^ 12 by decide) ▸ Nat.pow_le_pow_right (by decide) hsb
  have hnon : ∀ uv : Nat × Nat, 0 ≤ if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0 := by
    intro uv; split_ifs with h
    · have := psiB4625_R9_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2); positivity
    · exact le_rfl
  have h1 := finset_sum_biUnion_le_r10 ((Finset.Icc (2 ^ sb_h) M).filter (fun s => s % 2 = 1))
    (fun s => ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
    (fun uv => if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) hnon
  have hper : ∀ s ∈ (Finset.Icc (2 ^ sb_h) M).filter (fun s => s % 2 = 1),
      (∑ uv ∈ ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)),
        if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
        ((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * (s : ℝ) ^ (-(13 / 8 : ℝ)) +
        (4 * C4625_MAX) * (s : ℝ) ^ (-((13 / 8 : ℝ) + 1)) := by
    intro s hs
    have hs3 : 3 ≤ s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    have heq : (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u),
        if 0 < u ∧ 0 < s - u then (((u + (s - u) : Nat) : ℝ) ^ 2) * psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ((s : ℝ) ^ 2) * ∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u),
          psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u hu
      have hf := Finset.mem_filter.mp hu; obtain ⟨h1', _⟩ := Finset.mem_Icc.mp hf.1
      have := hf.2.2.1; rw [if_pos ⟨by omega, by omega⟩, show u + (s - u) = s by omega]
    rw [heq]
    have hm := mul_le_mul_of_nonneg_left (sum_bal_psiB4625_fixed_s_E s cong hs3) (sq_nonneg (s : ℝ))
    refine hm.trans_eq ?_
    have hp1 : (s : ℝ) ^ 2 * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) = (s : ℝ) ^ (-(13 / 8 : ℝ)) := by
      rw [show (s : ℝ) ^ 2 * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) = (s : ℝ) ^ (3 : Nat) * (s : ℝ) ^ (-(37 / 8 : ℝ)) by ring,
          ← Real.rpow_natCast (s : ℝ) 3, ← Real.rpow_add hs0]; congr 1; norm_num
    have hp2 : (s : ℝ) ^ 2 * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((13 / 8 : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_add hs0]; congr 1; norm_num
    calc (s : ℝ) ^ 2 * (((s : ℝ) / 6 / (2 : ℝ) ^ cong * C4625_L + 4 * C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)))
        = ((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * ((s : ℝ) ^ 2 * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)))) +
          (4 * C4625_MAX) * ((s : ℝ) ^ 2 * (s : ℝ) ^ (-(37 / 8 : ℝ))) := by ring
      _ = _ := by rw [hp1, hp2]
  have h2 := h1.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have hs13 := sum_set_parity_rpow13_le ((Finset.Icc (2 ^ sb_h) M).filter (fun s => s % 2 = 1)) sb_h 1 (by omega) (by decide)
    (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩)
  have hs21 := sum_congr_set_rpow_le (p := 13 / 8) (by norm_num) ((Finset.Icc (2 ^ sb_h) M).filter (fun s => s % 2 = 1)) (2 ^ sb_h) 2 1
    (by decide) (by omega) (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩)
  have hsub13 := sub_rpow_13_le hN (by decide : 2 ≤ 4)
  have hCL : 0 ≤ (1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L := by
    have : 0 ≤ C4625_L := by unfold C4625_L pieceC; norm_num
    positivity
  have hCM : 0 ≤ 4 * C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  have hpow2 : ((2 ^ sb_h : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) = (2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) sb_h, ← Real.rpow_mul (by norm_num),
        zpow_neg, zpow_natCast, ← Real.rpow_natCast (2 : ℝ) sb_h, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hcomb := mul_le_mul_of_nonneg_left
    (h2.trans (add_le_add (mul_le_mul_of_nonneg_left hs13 hCL) (mul_le_mul_of_nonneg_left (hs21.trans (mul_le_mul_of_nonneg_left hsub13 (by norm_num))) hCM)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hpow2] at hcomb
  have hCMAX_nn : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  split_ifs with ht
  · have h2le : (2 : ℝ) ^ (-(sb_h : Int)) ≤ (1 / 1024 : ℝ) * (2 : ℝ) ^ (-(cong : Int)) := by
      have hsub : (2 : ℝ) ^ (cong + 10) ≤ (2 : ℝ) ^ sb_h := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht
      rw [pow_add] at hsub
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      have h10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
      rw [h10] at hsub
      calc ((2 : ℝ) ^ sb_h)⁻¹ ≤ ((2 : ℝ) ^ cong * 1024)⁻¹ := inv_anti₀ (by positivity) hsub
        _ = (1 / 1024 : ℝ) * ((2 : ℝ) ^ cong)⁻¹ := by ring
    have hmain_eq : (1 / 2 : ℝ) * (((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * ((931 / 1000 : ℝ) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))) =
        ((C4625_L / 12) * (931 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
      rw [zpow_neg, zpow_natCast]; ring
    have hrem_le : (1 / 2 : ℝ) * ((4 * C4625_MAX) * (1 / ((2 : Nat) * (13 / 8 : ℝ)) * ((1004 / 1000 : ℝ) * ((2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))))) ≤
        (C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024) * (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
      have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le (by positivity : 0 ≤ C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ))) (by positivity : 0 ≤ (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))
      refine (le_of_eq ?_).trans (hr.trans_eq ?_)
      · push_cast; ring
      · ring
    linarith [mul_add (1 / 2 : ℝ) (((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * ((931 / 1000 : ℝ) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))))
      ((4 * C4625_MAX) * (1 / ((2 : Nat) * (13 / 8 : ℝ)) * ((1004 / 1000 : ℝ) * ((2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))))))]
  · have h2le : (2 : ℝ) ^ (-(sb_h : Int)) ≤ (2 : ℝ) ^ (-(cong : Int)) := by
      have hsub : (2 : ℝ) ^ cong ≤ (2 : ℝ) ^ sb_h := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcs
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; exact inv_anti₀ (by positivity) hsub
    have hmain_eq : (1 / 2 : ℝ) * (((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * ((931 / 1000 : ℝ) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))) =
        ((C4625_L / 12) * (931 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
      rw [zpow_neg, zpow_natCast]; ring
    have hrem_le : (1 / 2 : ℝ) * ((4 * C4625_MAX) * (1 / ((2 : Nat) * (13 / 8 : ℝ)) * ((1004 / 1000 : ℝ) * ((2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))))) ≤
        (C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
      have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le (by positivity : 0 ≤ C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ))) (by positivity : 0 ≤ (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))
      refine (le_of_eq ?_).trans (hr.trans_eq ?_)
      · push_cast; ring
      · ring
    linarith [mul_add (1 / 2 : ℝ) (((1 / 6 : ℝ) / (2 : ℝ) ^ cong * C4625_L) * ((931 / 1000 : ℝ) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))))
      ((4 * C4625_MAX) * (1 / ((2 : Nat) * (13 / 8 : ℝ)) * ((1004 / 1000 : ℝ) * ((2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))))))]

/-- Dual-Tree `+1` Part 2 sum over balanced Case O (`1 ≤ cong ≤ sb_h`, `12 ≤ sb_h`). -/
private theorem sum_r2_dt_part2_O_le (sb_h M cong : Nat) (hsb : 12 ≤ sb_h) (hc : 1 ≤ cong) (hcs : cong ≤ sb_h) :
    let sPred : Nat → Prop := fun s => if cong = 1 then s % 2 = 0 else s % 4 = 2
    let U := ((Finset.Icc (2 ^ sb_h) M).filter sPred).biUnion (fun s =>
      ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
        (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
    (1 / 2 : ℝ) * (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
      ((if cong + 10 ≤ sb_h then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
        else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) *
        (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))) := by
  intro sPred U
  have hN : 4096 ≤ 2 ^ sb_h := by exact (show 4096 = 2 ^ 12 by decide) ▸ Nat.pow_le_pow_right (by decide) hsb
  have hnon : ∀ uv : Nat × Nat, 0 ≤ if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0 := by
    intro uv; split_ifs with h
    · have := psiB4625_R9_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2); positivity
    · exact le_rfl
  have h1 := finset_sum_biUnion_le_r10 ((Finset.Icc (2 ^ sb_h) M).filter sPred)
    (fun s => ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
      (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
    (fun uv => if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) hnon
  let coeffMain : ℝ := if cong = 1 then (1 / 6 : ℝ) * C4625_ALL else (1 / 3 : ℝ) / (2 : ℝ) ^ (cong - 1) * C4625_ALL
  have hper : ∀ s ∈ (Finset.Icc (2 ^ sb_h) M).filter sPred,
      (∑ uv ∈ ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)),
        if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) ≤
        coeffMain * (s : ℝ) ^ (-(13 / 8 : ℝ)) + (8 * C4625_MAX) * (s : ℝ) ^ (-((13 / 8 : ℝ) + 1)) := by
    intro s hs
    have hs3 : 3 ≤ s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.fst hab)]
    have heq : (∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))),
        if 0 < u ∧ 0 < s - u then (((u + (s - u) : Nat) : ℝ) ^ 2) * psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) else 0) =
        ((s : ℝ) ^ 2) * ∑ u ∈ (Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int))),
          psiB4625_R9 (u : ℝ) ((s - u : Nat) : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u hu
      have hf := Finset.mem_filter.mp hu; obtain ⟨h1', _⟩ := Finset.mem_Icc.mp hf.1
      have := hf.2.2.2.1; rw [if_pos ⟨by omega, by omega⟩, show u + (s - u) = s by omega]
    rw [heq]
    have hm := mul_le_mul_of_nonneg_left (sum_bal_psiB4625_fixed_s_O s cong hs3 hc) (sq_nonneg (s : ℝ))
    refine hm.trans_eq ?_
    have hp1 : (s : ℝ) ^ 2 * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) = (s : ℝ) ^ (-(13 / 8 : ℝ)) := by
      rw [show (s : ℝ) ^ 2 * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ))) = (s : ℝ) ^ (3 : Nat) * (s : ℝ) ^ (-(37 / 8 : ℝ)) by ring,
          ← Real.rpow_natCast (s : ℝ) 3, ← Real.rpow_add hs0]; congr 1; norm_num
    have hp2 : (s : ℝ) ^ 2 * (s : ℝ) ^ (-(37 / 8 : ℝ)) = (s : ℝ) ^ (-((13 / 8 : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_add hs0]; congr 1; norm_num
    dsimp only [coeffMain]; split_ifs
    · calc (s : ℝ) ^ 2 * (((s : ℝ) / 6 * C4625_ALL + 8 * C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)))
          = ((1 / 6 : ℝ) * C4625_ALL) * ((s : ℝ) ^ 2 * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)))) +
            (8 * C4625_MAX) * ((s : ℝ) ^ 2 * (s : ℝ) ^ (-(37 / 8 : ℝ))) := by ring
        _ = _ := by rw [hp1, hp2]
    · calc (s : ℝ) ^ 2 * (((s : ℝ) / 3 / (2 : ℝ) ^ (cong - 1) * C4625_ALL + 8 * C4625_MAX) * (s : ℝ) ^ (-(37 / 8 : ℝ)))
          = ((1 / 3 : ℝ) / (2 : ℝ) ^ (cong - 1) * C4625_ALL) * ((s : ℝ) ^ 2 * ((s : ℝ) * (s : ℝ) ^ (-(37 / 8 : ℝ)))) +
            (8 * C4625_MAX) * ((s : ℝ) ^ 2 * (s : ℝ) ^ (-(37 / 8 : ℝ))) := by ring
        _ = _ := by rw [hp1, hp2]
  have h2 := h1.trans (Finset.sum_le_sum hper)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have hCA_nn : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
  have hCMAX_nn : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  have hcoeff_nn : 0 ≤ coeffMain := by dsimp only [coeffMain]; split_ifs <;> positivity
  have hpow2 : ((2 ^ sb_h : Nat) : ℝ) ^ (-(13 / 8 : ℝ)) = (2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) sb_h, ← Real.rpow_mul (by norm_num),
        zpow_neg, zpow_natCast, ← Real.rpow_natCast (2 : ℝ) sb_h, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hbase : (1 / 2 : ℝ) * (coeffMain * (∑ s ∈ (Finset.Icc (2 ^ sb_h) M).filter sPred, (s : ℝ) ^ (-(13 / 8 : ℝ))) +
      (8 * C4625_MAX) * (∑ s ∈ (Finset.Icc (2 ^ sb_h) M).filter sPred, (s : ℝ) ^ (-((13 / 8 : ℝ) + 1)))) ≤
      ((C4625_ALL / 6) * (931 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) +
      (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) * (2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
    by_cases hc1 : cong = 1
    · subst hc1
      have hs13 := sum_set_parity_rpow13_le ((Finset.Icc (2 ^ sb_h) M).filter sPred) sb_h 0 (by omega) (by decide)
        (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred] using (Finset.mem_filter.mp hs).2⟩)
      have hs21 := sum_congr_set_rpow_le (p := 13 / 8) (by norm_num) ((Finset.Icc (2 ^ sb_h) M).filter sPred) (2 ^ sb_h) 2 0
        (by decide) (by omega) (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred] using (Finset.mem_filter.mp hs).2⟩)
      have hsub13 := sub_rpow_13_le hN (by decide : 2 ≤ 4)
      have hm1 := mul_le_mul_of_nonneg_left hs13 hcoeff_nn
      have hm2 := mul_le_mul_of_nonneg_left (hs21.trans (mul_le_mul_of_nonneg_left hsub13 (by norm_num))) (by positivity : 0 ≤ 8 * C4625_MAX)
      rw [hpow2] at hm2
      have hadd := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine hadd.trans_eq ?_; dsimp only [coeffMain]; norm_num; ring
    · have hs13 := sum_set_mod4_rpow13_le ((Finset.Icc (2 ^ sb_h) M).filter sPred) sb_h (by omega)
        (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred, hc1] using (Finset.mem_filter.mp hs).2⟩)
      have hs21 := sum_congr_set_rpow_le (p := 13 / 8) (by norm_num) ((Finset.Icc (2 ^ sb_h) M).filter sPred) (2 ^ sb_h) 4 2
        (by decide) (by omega) (fun s hs => ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1, by simpa [sPred, hc1] using (Finset.mem_filter.mp hs).2⟩)
      have hsub13 := sub_rpow_13_le hN (by decide : 4 ≤ 4)
      have hm1 := mul_le_mul_of_nonneg_left hs13 hcoeff_nn
      have hm2 := mul_le_mul_of_nonneg_left (hs21.trans (mul_le_mul_of_nonneg_left hsub13 (by norm_num))) (by positivity : 0 ≤ 8 * C4625_MAX)
      rw [hpow2] at hm2
      have h2eq : (2 : ℝ) ^ cong = 2 * (2 : ℝ) ^ (cong - 1) := by
        have : (2 : ℝ) ^ cong = (2 : ℝ) ^ (1 + (cong - 1)) := by congr 1; omega
        rw [this, pow_add, pow_one]
      have hm1' : (1 / 2 : ℝ) * (coeffMain * ((931 / 2000 : ℝ) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))) =
          ((C4625_ALL / 6) * (931 / 1000 : ℝ)) * (2 : ℝ) ^ (-(cong : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
        dsimp only [coeffMain]; rw [if_neg hc1, zpow_neg, zpow_natCast, h2eq]; ring
      have hm2' : (1 / 2 : ℝ) * ((8 * C4625_MAX) * (1 / ((4 : Nat) * (13 / 8 : ℝ)) * ((1004 / 1000 : ℝ) * ((2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))))) ≤
          (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) * (2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by
        have heq1 : (1 / 2 : ℝ) * ((8 * C4625_MAX) * (1 / ((4 : Nat) * (13 / 8 : ℝ)) * ((1004 / 1000 : ℝ) * ((2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))))) =
            (C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) * (2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by push_cast; ring
        rw [heq1]
        have hnn : 0 ≤ (C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) * (2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)) := by positivity
        linarith
      have hadd := mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [mul_add (1 / 2 : ℝ) (coeffMain * ((931 / 2000 : ℝ) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))))
        ((8 * C4625_MAX) * (1 / ((4 : Nat) * (13 / 8 : ℝ)) * ((1004 / 1000 : ℝ) * ((2 : ℝ) ^ (-(sb_h : Int)) * (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8))))))]
  have hstep := (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hbase
  split_ifs with ht
  · have h2le : (2 : ℝ) ^ (-(sb_h : Int)) ≤ (1 / 1024 : ℝ) * (2 : ℝ) ^ (-(cong : Int)) := by
      have hsub : (2 : ℝ) ^ (cong + 10) ≤ (2 : ℝ) ^ sb_h := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) ht
      rw [pow_add] at hsub
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      have h10 : (2 : ℝ) ^ 10 = 1024 := by norm_num
      rw [h10] at hsub
      calc ((2 : ℝ) ^ sb_h)⁻¹ ≤ ((2 : ℝ) ^ cong * 1024)⁻¹ := inv_anti₀ (by positivity) hsub
        _ = (1 / 1024 : ℝ) * ((2 : ℝ) ^ cong)⁻¹ := by ring
    have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le (by positivity : 0 ≤ 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ))) (by positivity : 0 ≤ (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))
    linarith
  · have h2le : (2 : ℝ) ^ (-(sb_h : Int)) ≤ (2 : ℝ) ^ (-(cong : Int)) := by
      have hsub : (2 : ℝ) ^ cong ≤ (2 : ℝ) ^ sb_h := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcs
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]; exact inv_anti₀ (by positivity) hsub
    have hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le (by positivity : 0 ≤ 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ))) (by positivity : 0 ≤ (2 : ℝ) ^ (-(5 * (sb_h : ℝ) / 8)))
    linarith

/-! ## Section 5d: Multiplicative Caps, Geometric Collapses, `j = 0`, and 3-State Automaton Classification -/

/-- Multiplicative balanced ceiling at tick `j ≥ t = 1 + m` for `x ∉ S1_tilde_R10 m`: `2^(j-t) * 16 * (u_j+v_j)^2 ≤ 27 * p`. -/
private theorem bal_upper_from_t {m j x : Nat} (hj : 1 + m ≤ j)
    (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) (hxodd : x % 2 = 1)
    (halive : 0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hnS1 : x ∉ S1_tilde_R10 m)
    (hbal : inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
                  (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) :
    2 ^ (j - (1 + m)) * 16 *
      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
       (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 ≤ 27 * ECDSAAdd.p ∧
    8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p := by
  set t := 1 + m
  have halive_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u :=
    iter_alive_of_u_ne_zero _ hj (Nat.ne_of_gt halive)
  have h8t := (not_S1_uv_le_quarter_p hx0 hxp hxodd halive_t hnS1).2
  have hdec := iter_uv_mul_pow_le (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)) (j - t)
  rw [← Function.iterate_add_apply, show j - t + t = j by omega] at hdec
  have hsq := bal_sq_le_mul hbal
  have h8j : 8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                  (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p := by
    have hpow : 1 ≤ 2 ^ (j - t) := Nat.two_pow_pos (j - t)
    have h1 : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
              (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ≤
              (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
              (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v :=
      (Nat.le_mul_of_pos_left _ hpow).trans hdec
    exact (Nat.mul_le_mul_left 8 h1).trans h8t
  refine ⟨?_, h8j⟩
  calc 2 ^ (j - t) * 16 *
        ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2
      = 8 * (2 ^ (j - t) * (2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2)) := by ring
    _ ≤ 8 * (2 ^ (j - t) * (9 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v))) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hsq)
    _ = 9 * (8 * (2 ^ (j - t) * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v))) := by ring
    _ ≤ 9 * (8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
         (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v)) :=
          Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left 8 hdec)
    _ ≤ 9 * (3 * ECDSAAdd.p) := Nat.mul_le_mul_left 9 h8t
    _ = 27 * ECDSAAdd.p := by ring

/-- Computable `BAL_CEIL(Lb)` emptiness check for `2^Lb * 16 * s^2 ≤ 27 * p`. -/
def isBalEmpty (Lb h bn bd : Nat) : Bool :=
  let sh := Lb + 2 * h
  if sh < 252 then false
  else decide (27 * bd * bd ≤ bn * bn * 2 ^ (min 20 (sh - 252)))

private theorem bal_not_empty_of_witness {Lb h bn bd s : Nat}
    (hs_up : 2 ^ Lb * 16 * s ^ 2 ≤ 27 * ECDSAAdd.p)
    (hs_lo : bn * 2 ^ h ≤ bd * s) (hbd : 0 < bd) :
    isBalEmpty Lb h bn bd = false := by
  by_contra htrue
  have h1 : isBalEmpty Lb h bn bd = true := by cases h' : isBalEmpty Lb h bn bd <;> simp_all
  unfold isBalEmpty at h1; dsimp only at h1
  split_ifs at h1 with hlt
  have hdec : 27 * bd * bd ≤ bn * bn * 2 ^ (min 20 (Lb + 2 * h - 252)) := by simpa using h1
  have hpow : 2 ^ (min 20 (Lb + 2 * h - 252)) ≤ 2 ^ (Lb + 2 * h - 252) :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have h2 : 27 * bd * bd ≤ bn * bn * 2 ^ (Lb + 2 * h - 252) :=
    hdec.trans (Nat.mul_le_mul_left _ hpow)
  have hmul_lo : bn * bn * 2 ^ (Lb + 2 * h + 4) ≤ bd * bd * (2 ^ Lb * 16 * s ^ 2) := by
    have hsq : (bn * 2 ^ h) ^ 2 ≤ (bd * s) ^ 2 := Nat.pow_le_pow_left hs_lo 2
    have h1' : bn * bn * 2 ^ (Lb + 2 * h + 4) = 2 ^ Lb * 16 * (bn * 2 ^ h) ^ 2 := by
      rw [mul_pow, ← pow_mul, show (16 : Nat) = 2 ^ 4 from rfl,
          show 2 ^ (Lb + 2 * h + 4) = 2 ^ Lb * 2 ^ (h * 2) * 2 ^ 4 by rw [← pow_add, ← pow_add]; congr 1; omega]
      ring
    have h2' : bd * bd * (2 ^ Lb * 16 * s ^ 2) = 2 ^ Lb * 16 * (bd * s) ^ 2 := by ring
    rw [h1', h2']; exact Nat.mul_le_mul_left _ hsq
  have h3 : 27 * bd * bd * 2 ^ 256 ≤ bn * bn * 2 ^ (Lb + 2 * h + 4) := by
    have hadd : (Lb + 2 * h - 252) + 256 = Lb + 2 * h + 4 := by omega
    calc 27 * bd * bd * 2 ^ 256 ≤ bn * bn * 2 ^ (Lb + 2 * h - 252) * 2 ^ 256 := Nat.mul_le_mul_right _ h2
      _ = bn * bn * 2 ^ (Lb + 2 * h + 4) := by rw [mul_assoc, ← pow_add, hadd]
  have h4 : bd * bd * (2 ^ Lb * 16 * s ^ 2) < 27 * bd * bd * 2 ^ 256 := by
    have hbd2 : 0 < bd * bd := Nat.mul_pos hbd hbd
    have hltp : 2 ^ Lb * 16 * s ^ 2 < 27 * 2 ^ 256 := lt_of_le_of_lt hs_up (Nat.mul_lt_mul_of_pos_left p_lt_256 (by decide))
    calc bd * bd * (2 ^ Lb * 16 * s ^ 2) < bd * bd * (27 * 2 ^ 256) := Nat.mul_lt_mul_of_pos_left hltp hbd2
      _ = 27 * bd * bd * 2 ^ 256 := by ring
  omega

/-- Upper octave bound from `2^Lb * 16 * s^2 ≤ 27 * p`: `s < 2 ^ (129 - Lb / 2)`. -/
private theorem bal_lt_hi_oct {Lb s : Nat} (hs : 2 ^ Lb * 16 * s ^ 2 ≤ 27 * ECDSAAdd.p) :
    s < 2 ^ (129 - Lb / 2) := by
  by_contra hge; push_neg at hge
  have hsq : (2 ^ (129 - Lb / 2)) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hge 2
  have hlt : 2 ^ Lb * 16 * s ^ 2 < 27 * 2 ^ 256 := lt_of_le_of_lt hs (Nat.mul_lt_mul_of_pos_left p_lt_256 (by decide))
  by_cases hLb : Lb ≤ 258
  · have hexp : 261 ≤ Lb + 4 + 2 * (129 - Lb / 2) := by omega
    have hpow : 32 * 2 ^ 256 ≤ 2 ^ Lb * 16 * (2 ^ (129 - Lb / 2)) ^ 2 := by
      rw [show (32 : Nat) * 2 ^ 256 = 2 ^ 261 by decide, show (16 : Nat) = 2 ^ 4 from rfl,
          ← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm (129 - Lb / 2) 2]
      exact Nat.pow_le_pow_right (by decide) hexp
    have hmul : 2 ^ Lb * 16 * (2 ^ (129 - Lb / 2)) ^ 2 ≤ 2 ^ Lb * 16 * s ^ 2 := Nat.mul_le_mul_left _ hsq
    omega
  · have hpow : 32 * 2 ^ 256 ≤ 2 ^ Lb * 16 * (2 ^ (129 - Lb / 2)) ^ 2 := by
      have h1 : 1 ≤ (2 ^ (129 - Lb / 2)) ^ 2 := Nat.one_le_pow 2 _ (Nat.two_pow_pos _)
      have h2 : 2 ^ 261 ≤ 2 ^ Lb * 2 ^ 4 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      calc 32 * 2 ^ 256 = 2 ^ 261 := by decide
        _ ≤ 2 ^ Lb * 16 := h2
        _ ≤ 2 ^ Lb * 16 * (2 ^ (129 - Lb / 2)) ^ 2 := Nat.le_mul_of_pos_right _ h1
    have hmul : 2 ^ Lb * 16 * (2 ^ (129 - Lb / 2)) ^ 2 ≤ 2 ^ Lb * 16 * s ^ 2 := Nat.mul_le_mul_left _ hsq
    omega

/-- In `R2_big` (`p < 4 * u * v`), `2 ^ 128 ≤ u + v`. -/
private theorem r2_big_sum_ge_128 {u v : Nat} (hbig : ECDSAAdd.p < 4 * (u * v)) :
    2 ^ 128 ≤ u + v := by
  have h4 : 4 * (u * v) ≤ (u + v) ^ 2 := by
    have : 0 ≤ ((u : Int) - (v : Int)) ^ 2 := sq_nonneg _; zify; nlinarith
  have hp : (2 ^ 128 - 1) ^ 2 < ECDSAAdd.p := by decide
  by_contra hlt; push_neg at hlt
  have hsq : (u + v) ^ 2 ≤ (2 ^ 128 - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Universal `R2_small` / `R2_big` upper bound at any tick `j ≥ 1`: `2^j * 2 * (u_j+v_j)^2 < 9 * p^2` (and `< 9 * p` if `4*u_j*v_j ≤ p`). -/
private theorem bal_upper_any {j x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p)
    (hbal : inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
                  (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) :
    2 ^ j * 2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                 (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 < 9 * ECDSAAdd.p ^ 2 ∧
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < 2 ^ 258 := by
  have hdec := iter_uv_mul_pow_le (SkywalkNat.init x ECDSAAdd.p) j
  simp only [SkywalkNat.init] at hdec
  have hsq := bal_sq_le_mul hbal
  have hxp2 : x * ECDSAAdd.p < ECDSAAdd.p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hxp p_pos
  have h1 : 2 ^ j * 2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 < 9 * ECDSAAdd.p ^ 2 := by
    calc 2 ^ j * 2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2
        = 2 ^ j * (2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2) := by ring
      _ ≤ 2 ^ j * (9 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)) := Nat.mul_le_mul_left _ hsq
      _ = 9 * (2 ^ j * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)) := by ring
      _ ≤ 9 * (x * ECDSAAdd.p) := Nat.mul_le_mul_left 9 hdec
      _ < 9 * ECDSAAdd.p ^ 2 := Nat.mul_lt_mul_of_pos_left hxp2 (by decide)
  refine ⟨h1, ?_⟩
  by_contra hge; push_neg at hge
  have h2j : 1 ≤ 2 ^ j := Nat.two_pow_pos j
  have h258 : (2 ^ 258) ^ 2 ≤ ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                               (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 :=
    Nat.pow_le_pow_left hge 2
  have hp2 : 9 * ECDSAAdd.p ^ 2 < 2 * (2 ^ 258) ^ 2 := by
    have hlt : ECDSAAdd.p ^ 2 < (2 ^ 256) ^ 2 := Nat.pow_lt_pow_left p_lt_256 (by decide)
    have hpow : 2 * (2 ^ 258) ^ 2 = 32 * (2 ^ 256) ^ 2 := by
      rw [show (258 : Nat) = 256 + 2 from rfl, pow_add]; ring
    omega
  have h3 : 2 * (2 ^ 258) ^ 2 ≤ 2 ^ j * 2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                                             (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 := by
    have := Nat.mul_le_mul_left 2 h258
    calc 2 * (2 ^ 258) ^ 2 ≤ 2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                                  (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 := this
      _ ≤ 2 ^ j * (2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2) := Nat.le_mul_of_pos_left _ h2j
      _ = _ := by ring
  omega

/-- Tight `.E` `cap_rpre0` bound when `1 ≤ j < t`, `stepKind z_j = .E`, and ticks `j+1 .. t` stay in `C1`. -/
private theorem r2_cap_rpre0_E {m j x hE : Nat} (hj1 : 1 ≤ j) (hjt : j < 1 + m)
    (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) (hxodd : x % 2 = 1)
    (halive : 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hnS1 : x ∉ S1_tilde_R10 m)
    (hbal : inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
                  (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
    (heven : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
    (hc1 : ∀ k ≤ 1 + m - (j + 1),
      inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
           (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v)
    (hS : 2 ^ hE ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                   (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
    (h2h : 258 ≤ 2 * hE) :
    j ≤ 1 + m + 256 - 2 * hE := by
  set t := 1 + m
  have hval := SkywalkNat.iter_valid (j + 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_j1 : 0 < (SkywalkNat.step^[t - (j + 1)] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply, show t - (j + 1) + (j + 1) = t by omega]; exact halive
  obtain ⟨_, hu_eq, hv_eq⟩ := iter_C1_allE _ (t - (j + 1)) hval.1 hval.2.1 halive_j1 hc1
  rw [← Function.iterate_add_apply, show t - (j + 1) + (j + 1) = t by omega] at hu_eq hv_eq
  have halive_j : 0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u :=
    iter_alive_of_u_ne_zero _ (by omega : j ≤ t) (Nat.ne_of_gt halive)
  have hstep_j : SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p) =
      ⟨(SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u / 2,
       (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v⟩ := by
    rw [Function.iterate_succ_apply']
    set zj := SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)
    unfold SkywalkNat.step
    rw [if_neg (Nat.ne_of_gt halive_j), if_pos heven]
  rw [hstep_j] at hu_eq hv_eq; dsimp only at hu_eq hv_eq
  have h8t := (not_S1_uv_le_quarter_p hx0 hxp hxodd halive hnS1).2
  have hsq := bal_sq_le_mul hbal
  have hu2 : 2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u / 2) =
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u := by omega
  have hcap : 8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                   (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 < 27 * 2 ^ (t - (j + 1) + 256) := by
    have hmul1 : 8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 ≤
        9 * (2 ^ (t - (j + 1)) * (8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                                       (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v))) := by
      have hprod : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                   (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v =
          2 * (2 ^ (t - (j + 1)) * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                                    (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v)) := by
        rw [← hu2, ← hu_eq, ← hv_eq]; ring
      calc 8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2
          = 4 * (2 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2) := by ring
        _ ≤ 4 * (9 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)) := Nat.mul_le_mul_left 4 hsq
        _ = 9 * (2 ^ (t - (j + 1)) * (8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                                           (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v))) := by
              rw [hprod]; ring
    have hlt2 : 2 ^ (t - (j + 1)) * (8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                                          (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v)) <
        3 * 2 ^ (t - (j + 1) + 256) := by
      have h8lt : 8 * ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u *
                       (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v) < 3 * 2 ^ 256 :=
        lt_of_le_of_lt h8t (Nat.mul_lt_mul_of_pos_left p_lt_256 (by decide))
      have h1 := Nat.mul_lt_mul_of_pos_left h8lt (Nat.two_pow_pos (t - (j + 1)))
      have hpow : 2 ^ (t - (j + 1)) * (3 * 2 ^ 256) = 3 * 2 ^ (t - (j + 1) + 256) := by
        rw [pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (t - (j + 1))) 3]
      exact lt_of_lt_of_eq h1 hpow
    have h3 := Nat.mul_lt_mul_of_pos_left hlt2 (by decide : 0 < 9)
    have h93 : 9 * (3 * 2 ^ (t - (j + 1) + 256)) = 27 * 2 ^ (t - (j + 1) + 256) := by
      rw [← Nat.mul_assoc]
    exact lt_of_le_of_lt hmul1 (lt_of_lt_of_eq h3 h93)
  by_contra hgt; push_neg at hgt
  have hS2 : 8 * (2 ^ hE) ^ 2 ≤ 8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                                     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 :=
    Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hS 2)
  have hexp : t - (j + 1) + 256 + 5 ≤ 2 * hE + 3 := by omega
  have h32 : 32 * 2 ^ (t - (j + 1) + 256) ≤ 8 * (2 ^ hE) ^ 2 := by
    have hL : 32 * 2 ^ (t - (j + 1) + 256) = 2 ^ (t - (j + 1) + 256 + 5) := by
      have h32eq : (32 : Nat) = 2 ^ 5 := by decide
      rw [pow_add 2 (t - (j + 1) + 256) 5, Nat.mul_comm, h32eq]
    have hR : 8 * (2 ^ hE) ^ 2 = 2 ^ (2 * hE + 3) := by
      have h8eq : (8 : Nat) = 2 ^ 3 := by decide
      rw [pow_add, ← pow_mul, Nat.mul_comm hE 2, Nat.mul_comm, h8eq]
    rw [hL, hR]
    exact Nat.pow_le_pow_right (by decide) hexp
  have hbad : 32 * 2 ^ (t - (j + 1) + 256) < 27 * 2 ^ (t - (j + 1) + 256) :=
    lt_of_le_of_lt (h32.trans hS2) hcap
  exact absurd (Nat.lt_of_mul_lt_mul_right hbad) (by decide : ¬ (32 < 27))

/-- Geometric series helper for `R2_big` Dual-Tree `+1` tail: `s_k = s0 * ((6/11)^(1/7))^k` gives `≤ 12 * (A0*s0^10 + B0/s0^7)`. -/
private theorem dt_geom_tail_le {A0 B0 s0 : ℝ} (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) (hs0 : 0 < s0) (n : Nat)
    (f : Nat → ℝ)
    (hf : ∀ k < n, ∀ s : ℝ, 0 < s →
      f k ≤ A0 * (1 / rhoF375_R8) ^ k * s ^ 10 + B0 * ((1 / 2 : ℝ) ^ k) / s ^ 7) :
    (∑ k ∈ Finset.range n, f k) ≤ 12 * A0 * s0 ^ 10 + 12 * B0 / s0 ^ 7 := by
  have h611 : (0 : ℝ) < 6 / 11 := by norm_num
  have hr : (0 : ℝ) < (6 / 11 : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos h611 _
  have hr1 : (1 / rhoF375_R8) * ((6 / 11 : ℝ) ^ (1 / 7 : ℝ)) ^ 10 ≤ 11 / 12 := by
    have hpow10 : ((6 / 11 : ℝ) ^ (1 / 7 : ℝ)) ^ 10 = (6 / 11 : ℝ) ^ (10 / 7 : ℝ) := by
      rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul h611.le]; congr 1; norm_num
    rw [hpow10]
    have h7 : ((1 / rhoF375_R8) * (6 / 11 : ℝ) ^ (10 / 7 : ℝ)) ^ 7 ≤ (11 / 12 : ℝ) ^ 7 := by
      rw [mul_pow, ← Real.rpow_natCast ((6 / 11 : ℝ) ^ (10 / 7 : ℝ)) 7, ← Real.rpow_mul h611.le,
          show (10 / 7 : ℝ) * (7 : Nat) = ((10 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
      unfold rhoF375_R8; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (by norm_num) h7
  have hper : ∀ k ∈ Finset.range n,
      f k ≤ (A0 * s0 ^ 10) * (11 / 12 : ℝ) ^ k + (B0 / s0 ^ 7) * (11 / 12 : ℝ) ^ k := by
    intro k hk
    set sk := s0 * ((6 / 11 : ℝ) ^ (1 / 7 : ℝ)) ^ k
    have hsk : 0 < sk := mul_pos hs0 (pow_pos hr k)
    have h1 := hf k (Finset.mem_range.mp hk) sk hsk
    have hsk10 : sk ^ 10 = s0 ^ 10 * (((6 / 11 : ℝ) ^ (1 / 7 : ℝ)) ^ 10) ^ k := by
      dsimp only [sk]; rw [mul_pow, ← pow_mul, mul_comm k 10, pow_mul]
    have hsk7 : sk ^ 7 = s0 ^ 7 * (6 / 11 : ℝ) ^ k := by
      dsimp only [sk]; rw [mul_pow, ← pow_mul, mul_comm k 7, pow_mul,
        ← Real.rpow_natCast ((6 / 11 : ℝ) ^ (1 / 7 : ℝ)) 7, ← Real.rpow_mul h611.le,
        show (1 / 7 : ℝ) * (7 : Nat) = 1 by norm_num, Real.rpow_one]
    have hA : A0 * (1 / rhoF375_R8) ^ k * sk ^ 10 ≤ (A0 * s0 ^ 10) * (11 / 12 : ℝ) ^ k := by
      rw [hsk10, show A0 * (1 / rhoF375_R8) ^ k * (s0 ^ 10 * (((6 / 11 : ℝ) ^ (1 / 7 : ℝ)) ^ 10) ^ k) =
        (A0 * s0 ^ 10) * ((1 / rhoF375_R8) * ((6 / 11 : ℝ) ^ (1 / 7 : ℝ)) ^ 10) ^ k by rw [mul_pow]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold rhoF375_R8; positivity) hr1 k) (by positivity)
    have hB : B0 * (1 / 2 : ℝ) ^ k / sk ^ 7 = (B0 / s0 ^ 7) * (11 / 12 : ℝ) ^ k := by
      rw [hsk7, div_eq_mul_inv, mul_inv]
      have h2 : (1 / 2 : ℝ) ^ k * ((6 / 11 : ℝ) ^ k)⁻¹ = (11 / 12 : ℝ) ^ k := by
        rw [← inv_pow, ← mul_pow]; norm_num
      calc B0 * (1 / 2 : ℝ) ^ k * ((s0 ^ 7)⁻¹ * ((6 / 11 : ℝ) ^ k)⁻¹)
          = (B0 * (s0 ^ 7)⁻¹) * ((1 / 2 : ℝ) ^ k * ((6 / 11 : ℝ) ^ k)⁻¹) := by ring
        _ = (B0 / s0 ^ 7) * (11 / 12 : ℝ) ^ k := by rw [h2, ← div_eq_mul_inv]
    linarith
  have hsum := (Finset.sum_le_sum hper).trans_eq (Finset.sum_add_distrib)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hgeom := geom_sum_le_inv (r := (11 / 12 : ℝ)) (by norm_num) (by norm_num) n
  have h12 : (1 : ℝ) / (1 - 11 / 12) = 12 := by norm_num
  rw [h12] at hgeom
  have hm1 := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ A0 * s0 ^ 10)
  have hm2 := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ B0 / s0 ^ 7)
  linarith [show (A0 * s0 ^ 10) * 12 = 12 * A0 * s0 ^ 10 by ring,
            show (B0 / s0 ^ 7) * 12 = 12 * B0 / s0 ^ 7 by ring]

/-- Geometric series helper for `j = 0` (`balTicks = ∅`). -/
private theorem j0_all_bound (i d : Nat) (hi2 : 2 ≤ i) (hd : d ≤ 256) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ (256 - d) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
                      (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (∀ j, 1 ≤ j → j ≤ i → ¬ inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
                                     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)) :
    let h := 256 - d
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((2 : ℝ) * (2 : ℝ) ^ (-(i : Int)) +
       (if d = 0 then 0
        else
          let r_max := min (i - 2) (d - 1)
          (2 : ℝ) * (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int)) + ((r_max + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(256 : Int))) +
       (if i + h < 257 then 1 else 0)) := by
  intro h
  -- Helper: count of `x ∈ Ioo 0 p` with `2^k ∣ (p - x)` is `≤ 2^(256 - k) + 1` (and `0` if `256 ≤ k`, so `≤ 2 * 2^(256 - k)` always? Wait: `≤ 2^256 * 2^(-k) + 1` always, and `≤ 2 * 2^256 * 2^(-k)` when `k ≤ 256`!).
  have hcnt_pow : ∀ k : Nat,
      (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k ∣ (ECDSAAdd.p - x))).card : ℝ) ≤
        if 256 ≤ k then 0 else (2 : ℝ) ^ 256 * (2 : ℝ) ^ (-(k : Int)) + 1 := by
    intro k
    split_ifs with hk
    · have hemp : (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k ∣ (ECDSAAdd.p - x)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        obtain ⟨hxI, hdvd⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
        have hle := Nat.le_of_dvd (by omega) hdvd
        have h2k : 2 ^ 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        have := p_lt_256; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    · have hinj : ((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k ∣ (ECDSAAdd.p - x))).card ≤
          ((Finset.Icc 1 ECDSAAdd.p).filter (fun y => 2 ^ k ∣ y)).card := by
        have hsub : ((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k ∣ (ECDSAAdd.p - x))).image (fun x => ECDSAAdd.p - x) ⊆
            (Finset.Icc 1 ECDSAAdd.p).filter (fun y => 2 ^ k ∣ y) := by
          intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hxI, hdvd⟩ := Finset.mem_filter.mp hx; obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hxI
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hdvd⟩
        have hinv : Set.InjOn (fun x => ECDSAAdd.p - x) (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ k ∣ (ECDSAAdd.p - x))) : Set Nat) := by
          intro a ha b hb hab; dsimp only at hab
          have ha' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).2
          have hb' := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).2
          omega
        rw [← Finset.card_image_of_injOn hinv]; exact Finset.card_le_card hsub
      have hc := (Nat.cast_le.mpr hinj).trans (card_Icc_dvd_le 1 ECDSAAdd.p (2 ^ k) (Nat.two_pow_pos k))
      have hp1 : ((ECDSAAdd.p - 1 : Nat) : ℝ) ≤ (2 : ℝ) ^ 256 := by exact_mod_cast (show ECDSAAdd.p - 1 ≤ 2 ^ 256 by have := p_lt_256; omega)
      have hdiv := div_le_div_of_nonneg_right hp1 (by positivity : (0 : ℝ) ≤ ((2 ^ k : Nat) : ℝ))
      simp only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, ← zpow_natCast (2 : ℝ) k, ← zpow_neg] at hdiv hc
      linarith
  have hcnt_allC1 : (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ i ∣ (ECDSAAdd.p - x))).card : ℝ) ≤
      (2 : ℝ) ^ 256 * ((2 : ℝ) * (2 : ℝ) ^ (-(i : Int))) := by
    have h1 := hcnt_pow i
    split_ifs at h1 with hi
    · exact h1.trans (by positivity)
    · have h2i : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ 256 := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 256 * (2 : ℝ) ^ (-(i : Int)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]; exact h2i
      linarith
  -- Partition `S` into `S_C1`, `S_C1C2` (union over `r ≤ min (i-2) (d-1)`), and `S_C2`!
  let S_C1 := (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ i ∣ (ECDSAAdd.p - x))
  let S_C2 := if i + h < 257 then Finset.Ioo 0 ECDSAAdd.p else ∅
  let S_mix := if d = 0 then ∅
    else (Finset.range (min (i - 2) (d - 1) + 1)).biUnion (fun r =>
      (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ (i - 1 - r) ∣ (ECDSAAdd.p - x)))
  have hcov : S ⊆ S_C1 ∪ (S_mix ∪ S_C2) := by
    intro x hx
    have hf := hS x hx
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
    have halive1 : 0 < (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)).u :=
      iter_alive_of_u_ne_zero _ (by omega : 1 ≤ i) (Nat.ne_of_gt hf.2.2.1)
    have hst1 : SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x) / 2, x⟩ := by
      rw [Function.iterate_one]; unfold SkywalkNat.step SkywalkNat.init; dsimp only
      have h1 : x ≠ 0 := by omega
      have h2 : x % 2 ≠ 0 := by omega
      have h3 : ¬ (ECDSAAdd.p ≤ x) := by omega
      simp [h1, h2, h3]
    have hval1 := SkywalkNat.iter_valid 1 (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    by_cases hallC1 : ∀ k ≤ i - 1,
        inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).u
             (SkywalkNat.step^[k] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).v
    · apply Finset.mem_union_left
      have halive' : 0 < (SkywalkNat.step^[i - 1] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).u := by
        rw [← Function.iterate_add_apply, show i - 1 + 1 = i by omega]; exact hf.2.2.1
      obtain ⟨_, hu_eq, _⟩ := iter_C1_allE _ (i - 1) hval1.1 hval1.2.1 halive' hallC1
      rw [hst1] at hu_eq; dsimp only at hu_eq
      have hpe : (ECDSAAdd.p - x) % 2 = 0 := by have := p_odd; omega
      have h2i : 2 ^ i ∣ (ECDSAAdd.p - x) := by
        refine ⟨(SkywalkNat.step^[i - 1] ⟨(ECDSAAdd.p - x) / 2, x⟩).u, ?_⟩
        have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
        have hmul2 : 2 * ((ECDSAAdd.p - x) / 2) = ECDSAAdd.p - x := by omega
        rw [hpow, mul_assoc, hu_eq, hmul2]
      exact Finset.mem_filter.mpr ⟨hf.1, h2i⟩
    · apply Finset.mem_union_right
      push_neg at hallC1
      have hnot_bal : ∀ k ≤ i - 1, ¬ inBal (SkywalkNat.step^[k] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).u
                                           (SkywalkNat.step^[k] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).v := by
        intro k hk; rw [← Function.iterate_add_apply]; exact hf.2.2.2.2 (k + 1) (by omega) (by omega)
      have hex : ∃ k, k ≤ i - 1 ∧ ¬ inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).u
                                         (SkywalkNat.step^[k] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).v := hallC1
      set k0 := Nat.find hex
      have hk0_spec := Nat.find_spec hex
      have hk0_min := fun k (hk : k < k0) => Nat.find_min hex hk
      -- Every tick `k ∈ [k0 .. i - 1]` stays in `C2`!
      have hallC2 : ∀ m ≤ i - 1 - k0,
          inC2 (SkywalkNat.step^[m] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))).u
               (SkywalkNat.step^[m] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))).v := by
        intro m hm; induction m with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          rw [show k0 + 1 = k0 + 1 from rfl, Function.iterate_add_apply]
          rcases region_trichotomy (SkywalkNat.step^[k0] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).u
                                   (SkywalkNat.step^[k0] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).v with hb | hc1 | hc2
          · exact absurd hb (hnot_bal k0 hk0_spec.1)
          · exact absurd hc1 hk0_spec.2
          · exact hc2
        | succ m ih =>
          have hm_c2 := ih (by omega)
          rw [Function.iterate_succ_apply']
          have halive_m : 0 < (SkywalkNat.step^[m] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
            rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (by omega : m + (k0 + 1) ≤ i) (Nat.ne_of_gt hf.2.2.1)
          have hval_m : (SkywalkNat.step^[m] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))).v % 2 = 1 := by
            rw [← Function.iterate_add_apply]; exact (SkywalkNat.iter_valid _ _ p_pos p_odd).2.1
          have hnc1 := (step_from_C2 _ halive_m hval_m hm_c2).2.2.2
          have hnb : ¬ inBal (SkywalkNat.step (SkywalkNat.step^[m] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)))).u
                             (SkywalkNat.step (SkywalkNat.step^[m] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)))).v := by
            rw [← Function.iterate_succ_apply' SkywalkNat.step, ← Function.iterate_add_apply]
            exact hf.2.2.2.2 (m + 1 + (k0 + 1)) (by omega) (by omega)
          rcases region_trichotomy _ _ with hb | hc1 | hc2
          · exact absurd hb hnb
          · exact absurd hc1 hnc1
          · exact hc2
      have hval_k0 := SkywalkNat.iter_valid (k0 + 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
      have halive_c2 : 0 < (SkywalkNat.step^[i - 1 - k0] (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
        rw [← Function.iterate_add_apply, show i - 1 - k0 + (k0 + 1) = i by omega]; exact hf.2.2.1
      obtain ⟨_, hu_c2, _⟩ := iter_C2_halves _ (i - 1 - k0) hval_k0.1 hval_k0.2.1 halive_c2 (fun m hm => hallC2 m hm.le)
      rw [← Function.iterate_add_apply, show i - 1 - k0 + (k0 + 1) = i by omega] at hu_c2
      have hi_c2 : inC2 (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
                        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v := by
        have := hallC2 (i - 1 - k0) le_rfl
        rwa [← Function.iterate_add_apply, show i - 1 - k0 + (k0 + 1) = i by omega] at this
      have h32 : 2 * 2 ^ h < 3 * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
        dsimp only [h]; unfold inC2 at hi_c2; have := hf.2.2.2.1; omega
      by_cases hk0z : k0 = 0
      · apply Finset.mem_union_right
        rw [hk0z, zero_add, hst1] at hu_c2; dsimp only at hu_c2
        have hlt257 : i + h < 257 := by
          have h1 : 2 ^ i * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u < 2 ^ 256 := by
            have hp : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
            calc 2 ^ i * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
                = 2 * (2 ^ (i - 1) * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := by rw [hp, mul_assoc]
              _ ≤ 2 * ((ECDSAAdd.p - x) / 2) := Nat.mul_le_mul_left 2 hu_c2
              _ ≤ ECDSAAdd.p - x := Nat.mul_div_le (ECDSAAdd.p - x) 2
              _ < 2 ^ 256 := by have := p_lt_256; omega
          by_contra hge; push_neg at hge
          have h2 : 2 * 2 ^ (i + h) < 3 * (2 ^ i * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := by
            calc 2 * 2 ^ (i + h) = 2 ^ i * (2 * 2 ^ h) := by rw [pow_add]; ring
              _ < 2 ^ i * (3 * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := Nat.mul_lt_mul_of_pos_left h32 (Nat.two_pow_pos i)
              _ = 3 * (2 ^ i * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := by ring
          have h3 : 2 ^ 257 = 2 * 2 ^ 256 := by rw [pow_succ']
          have h4 : 2 * 2 ^ 257 ≤ 2 * 2 ^ (i + h) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hge)
          omega
        dsimp only [S_C2]; rw [if_pos hlt257]; exact hf.1
      · apply Finset.mem_union_left
        set s := k0 - 1
        set r := i - 1 - k0
        have hc1_s : ∀ m ≤ s,
            inC1 (SkywalkNat.step^[m] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).u
                 (SkywalkNat.step^[m] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).v := by
          intro m hm; by_contra hnc1; exact hk0_min m (by omega) ⟨by omega, hnc1⟩
        have halive_s : 0 < (SkywalkNat.step^[s] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))).u := by
          rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (by omega : s + 1 ≤ i) (Nat.ne_of_gt hf.2.2.1)
        obtain ⟨_, hu_s, hv_s⟩ := iter_C1_allE _ s hval1.1 hval1.2.1 halive_s hc1_s
        rw [hst1] at hu_s hv_s; dsimp only at hu_s hv_s
        have hstep_o1 := step_from_C1 (SkywalkNat.step^[s] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)))
          halive_s (by rw [← Function.iterate_add_apply]; exact (SkywalkNat.iter_valid _ _ p_pos p_odd).2.1) (hc1_s s le_rfl)
        have hst_k0 : SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p) =
            SkywalkNat.step (SkywalkNat.step^[s] (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p))) := by
          rw [← Function.iterate_succ_apply' SkywalkNat.step, ← Function.iterate_add_apply]; congr 1; omega
        have hu_k0_lt : 2 * (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)).u < x := by
          rcases hstep_o1 with ⟨_, _, _, hc1_next⟩ | ⟨_, _, hst_next, _⟩
          · exfalso; rw [← Function.iterate_succ_apply' SkywalkNat.step, show s.succ = k0 by omega] at hc1_next
            exact hk0_spec.2 hc1_next
          · rw [hst_k0, hst_next]; dsimp only; rw [hst1] at halive_s ⊢; rw [hv_s]
            have := halive_s; omega
        have hr_le : r + h ≤ 255 := by
          have h1 : 2 ^ (r + 1) * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u < 2 ^ 256 := by
            calc 2 ^ (r + 1) * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
                = 2 * (2 ^ r * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := by rw [pow_succ', mul_assoc]
              _ ≤ 2 * (SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p)).u := Nat.mul_le_mul_left 2 hu_c2
              _ < x := hu_k0_lt
              _ < 2 ^ 256 := lt_trans hxp p_lt_256
          by_contra hge; push_neg at hge
          have hpow : 2 ^ 256 ≤ 2 ^ (r + h) := Nat.pow_le_pow_right (by decide) hge
          have h2 : 2 * 2 ^ (r + h) < 3 * (2 ^ r * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := by
            calc 2 * 2 ^ (r + h) = 2 ^ r * (2 * 2 ^ h) := by rw [pow_add]; ring
              _ < 2 ^ r * (3 * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := Nat.mul_lt_mul_of_pos_left h32 (Nat.two_pow_pos r)
              _ = 3 * (2 ^ r * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := by ring
          have h3 : 2 ^ (r + 1) * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u =
              2 * (2 ^ r * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := by rw [pow_succ', mul_assoc]
          omega
        have hd_pos : d ≠ 0 := by omega
        have hpe : (ECDSAAdd.p - x) % 2 = 0 := by have := p_odd; omega
        have h2s : 2 ^ (i - 1 - r) ∣ (ECDSAAdd.p - x) := by
          refine ⟨(SkywalkNat.step^[s] ⟨(ECDSAAdd.p - x) / 2, x⟩).u, ?_⟩
          have heq_e : i - 1 - r = s + 1 := by omega
          have hmul2 : 2 * ((ECDSAAdd.p - x) / 2) = ECDSAAdd.p - x := by omega
          rw [heq_e, pow_succ', mul_assoc, hu_s, hmul2]
        dsimp only [S_mix]; rw [if_neg hd_pos]
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hf.1, h2s⟩⟩
  -- Sum cardinalities of `S_C1`, `S_mix`, and `S_C2`!
  have hS_split : (S.card : ℝ) ≤ (S_C1.card : ℝ) + (S_mix.card : ℝ) + (S_C2.card : ℝ) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le S_mix S_C2
    have hnat : S.card ≤ S_C1.card + S_mix.card + S_C2.card := by omega
    exact_mod_cast hnat
  have hS_C2 : (S_C2.card : ℝ) ≤ (2 : ℝ) ^ 256 * (if i + h < 257 then 1 else 0) := by
    dsimp only [S_C2]; split_ifs
    · have hc : (Finset.Ioo 0 ECDSAAdd.p).card ≤ 2 ^ 256 := by
        rw [Nat.card_Ioo]; have := p_lt_256; omega
      rw [mul_one]; exact_mod_cast hc
    · simp
  have hS_mix : (S_mix.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (if d = 0 then 0
       else
         let r_max := min (i - 2) (d - 1)
         (2 : ℝ) * (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int)) + ((r_max + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(256 : Int))) := by
    dsimp only [S_mix]; split_ifs with hd0
    · simp
    · set r_max := min (i - 2) (d - 1)
      have hbi : (((Finset.range (r_max + 1)).biUnion (fun r =>
          (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ (i - 1 - r) ∣ (ECDSAAdd.p - x)))).card : ℝ) ≤
          ∑ r ∈ Finset.range (r_max + 1),
            (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ (i - 1 - r) ∣ (ECDSAAdd.p - x))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hper : ∀ r ∈ Finset.range (r_max + 1),
          (((Finset.Ioo 0 ECDSAAdd.p).filter (fun x => 2 ^ (i - 1 - r) ∣ (ECDSAAdd.p - x))).card : ℝ) ≤
            (2 : ℝ) ^ 256 * (2 : ℝ) ^ (-((i - 1 - r : Nat) : Int)) + 1 := by
        intro r _
        have hc := hcnt_pow (i - 1 - r); split_ifs at hc
        · exact hc.trans (by positivity)
        · exact hc
      have h1 := hbi.trans (Finset.sum_le_sum hper)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at h1
      have hgeom : (∑ r ∈ Finset.range (r_max + 1), (2 : ℝ) ^ (-((i - 1 - r : Nat) : Int))) ≤
          2 * (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int)) := by
        have hrm_le : r_max ≤ i - 2 := min_le_left _ _
        have hrew : ∀ r ∈ Finset.range (r_max + 1),
            (2 : ℝ) ^ (-((i - 1 - r : Nat) : Int)) =
              (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int)) * ((1 / 2 : ℝ) ^ (r_max - r)) := by
          intro r hr
          have hr_le : r ≤ r_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub : i - 1 - r = (i - 1 - r_max) + (r_max - r) := by omega
          rw [hsub, Nat.cast_add, neg_add, zpow_add₀ (by norm_num)]
          congr 1; rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        have hsum_rev : ∀ N : Nat, (∑ r ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (N - r)) =
            ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := fun N => by
          refine Finset.sum_bij (fun r _ => N - r)
            (fun r hr => Finset.mem_range.mpr (by dsimp only; have hr' := Finset.mem_range.mp hr; omega))
            (fun a ha b hb hab => by
              dsimp only at hab
              have ha' := Finset.mem_range.mp ha
              have hb' := Finset.mem_range.mp hb
              omega)
            (fun k hk => ⟨N - k,
              Finset.mem_range.mpr (by have hk' := Finset.mem_range.mp hk; omega),
              by dsimp only; have hk' := Finset.mem_range.mp hk; omega⟩)
            (fun _ _ => rfl)
        rw [hsum_rev r_max]
        have hg := geom_sum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (r_max + 1)
        have h2eq : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
        rw [h2eq] at hg
        have hm := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int)))
        linarith
      have h256 : ((r_max + 1 : Nat) : ℝ) = (2 : ℝ) ^ 256 * (((r_max + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(256 : Int))) := by
        rw [show (-(256 : Int)) = -((256 : Nat) : Int) from rfl, zpow_neg, zpow_natCast]; field_simp
      have hm := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
      linarith [mul_add ((2 : ℝ) ^ 256) ((2 : ℝ) * (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int))) (((r_max + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(256 : Int)))]
  linarith [mul_add ((2 : ℝ) ^ 256) ((2 : ℝ) * (2 : ℝ) ^ (-(i : Int)) + (if d = 0 then 0 else let r_max := min (i - 2) (d - 1); (2 : ℝ) * (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int)) + ((r_max + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(256 : Int)))) (if i + h < 257 then 1 else 0),
    mul_add ((2 : ℝ) ^ 256) ((2 : ℝ) * (2 : ℝ) ^ (-(i : Int))) (if d = 0 then 0 else let r_max := min (i - 2) (d - 1); (2 : ℝ) * (2 : ℝ) ^ (-((i - 1 - r_max : Nat) : Int)) + ((r_max + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(256 : Int)))]

/-! ## Section 5e: Unified Balanced `S3`/Harmonic Wrappers, `R2` Suffix Lists, and 3-State Automaton Classification -/

/-- Trivial cardinality cap `S.card ≤ 2^256` for any `S ⊆ Ioo 0 p`. -/
private theorem card_le_two_pow_256 (S : Finset Nat) (hS : ∀ x ∈ S, x ∈ Finset.Ioo 0 ECDSAAdd.p) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 := by
  have hsub : S ⊆ Finset.Ioo 0 ECDSAAdd.p := fun x hx => hS x hx
  have hc : S.card ≤ 2 ^ 256 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioo]; have := p_lt_256; omega)
  exact_mod_cast hc

/-- Lower bound helper for `N = (bn * 2^h + bd - 1) / bd` with `0 < bd ≤ bn`. -/
private theorem ceil_boost_pow_rpow_le {bn bd h : Nat} {p : ℝ} (hbd : 0 < bd) (hbn : bd ≤ bn) (hp : 0 ≤ p) :
    let N := (bn * 2 ^ h + bd - 1) / bd
    2 ^ h ≤ N ∧
    (N : ℝ) ^ (-p) ≤ ((bd : ℝ) / (bn : ℝ)) ^ p * (2 : ℝ) ^ (-p * (h : ℝ)) := by
  intro N
  have hge_mul : bn * 2 ^ h ≤ bd * N := by
    dsimp only [N]
    have hdiv := Nat.div_add_mod (bn * 2 ^ h + bd - 1) bd
    have hmod := Nat.mod_lt (bn * 2 ^ h + bd - 1) hbd
    omega
  have h2h_le : 2 ^ h ≤ N := by
    have h1 : bd * 2 ^ h ≤ bn * 2 ^ h := Nat.mul_le_mul_right _ hbn
    exact Nat.le_of_mul_le_mul_left (h1.trans hge_mul) hbd
  refine ⟨h2h_le, ?_⟩
  have hbnR : (0 : ℝ) < (bn : ℝ) := by exact_mod_cast (show 0 < bn by omega)
  have hbdR : (0 : ℝ) < (bd : ℝ) := by exact_mod_cast hbd
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by have := Nat.two_pow_pos h; omega)
  have hlo : ((bn : ℝ) / (bd : ℝ)) * (2 : ℝ) ^ h ≤ (N : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hbdR]
    have hR : (bn : ℝ) * (2 : ℝ) ^ h ≤ (bd : ℝ) * (N : ℝ) := by exact_mod_cast hge_mul
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hlo hp
  rw [Real.rpow_neg hNR.le]
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (((bn : ℝ) / (bd : ℝ)) * (2 : ℝ) ^ h) ^ p) hpow
  refine hinv.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), mul_inv,
      ← Real.inv_rpow (by positivity), inv_div, ← Real.rpow_natCast (2 : ℝ) h,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

/-- Unified `S3` balanced bound: Case A (`j = 1 + m + Lb`, `v_j` odd, `bn * 2^h ≤ bd * (u_j + v_j)`). -/
private theorem bal_S3_bound_A (m Lb h bn bd : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (hbd : 0 < bd) (hbn : bd ≤ bn) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      bn * 2 ^ h ≤ bd * ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u +
                         (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      T0 < ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                       ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (if isBalEmpty Lb h bn bd then 0
       else if h < 12 then 1
       else
         ((((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) +
           ((13 / 24 : ℝ) * 8 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8))) *
          rhoB4625_R9 ^ Lb / T0)) := by
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, mul_zero]
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hf := hS x hx; obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
      have hup := (bal_upper_from_t (by omega : 1 + m ≤ 1 + m + Lb) hx0 hxp hf.2.1 hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.1).1
      rw [Nat.add_sub_cancel_left] at hup
      have hne := bal_not_empty_of_witness hup hf.2.2.2.2.2.1 hbd
      rw [hemp] at hne; exact Bool.noConfusion hne
    rw [hS0, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hemp]
    split_ifs with hh12
    · simpa only [mul_one] using card_le_two_pow_256 S (fun x hx => (hS x hx).1)
    · set N := (bn * 2 ^ h + bd - 1) / bd
      set M := 2 ^ (129 - Lb / 2)
      let U : Finset (Nat × Nat) := (Finset.Icc N M).biUnion (fun s =>
        ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ (s - u) % 2 = 1)).image (fun u => (u, s - u)))
      have hmemU : ∀ x ∈ S, ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u,
                             (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U := by
        intro x hx
        have hf := hS x hx; obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        set u := (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u
        set v := (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v
        have hup := (bal_upper_from_t (by omega : 1 + m ≤ 1 + m + Lb) hx0 hxp hf.2.1 hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.1).1
        rw [Nat.add_sub_cancel_left] at hup
        have hltM : u + v < M := bal_lt_hi_oct hup
        have hgeN : N ≤ u + v := by
          dsimp only [N]
          have h1 : bn * 2 ^ h + bd - 1 < bd * (u + v + 1) := by
            have h0 := hf.2.2.2.2.2.1
            have h2 : bd * (u + v + 1) = bd * (u + v) + bd := by ring
            omega
          have hdiv := Nat.div_lt_of_lt_mul h1
          omega
        have hvodd : v % 2 = 1 := (SkywalkNat.iter_valid (1 + m + Lb) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
        refine Finset.mem_biUnion.mpr ⟨u + v, Finset.mem_Icc.mpr ⟨hgeN, hltM.le⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.2.2.1, Nat.le_add_right u v⟩, ?_⟩, ?_⟩⟩
        · rw [Nat.add_sub_cancel_left]; exact ⟨hf.2.2.2.2.1, hvodd⟩
        · exact Prod.ext rfl (Nat.add_sub_cancel_left u v)
      have hb1 := bal_S3_card_bound m Lb T0 hT0 U S (fun x hx => by
        have hf := hS x hx; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hmemU x hx, hf.2.2.2.2.2.2⟩)
      have hc21 := ceil_boost_pow_rpow_le (bn := bn) (bd := bd) (h := h) (p := 21 / 8) hbd hbn (by norm_num)
      have hc29 := ceil_boost_pow_rpow_le (bn := bn) (bd := bd) (h := h) (p := 29 / 8) hbd hbn (by norm_num)
      have hN4096 : 4096 ≤ N := ((show 4096 = 2 ^ 12 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ h)).trans hc21.1
      have hsum := sum_bal_S3_A_le N M hN4096
      have hCA_nn : 0 ≤ (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ) := by
        have hC : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
        positivity
      have hCM_nn : 0 ≤ 8 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ) := by unfold C4625_MAX pieceC; norm_num
      have hrb_nn : 0 ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
      have hsum' := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hc21.2 hCA_nn) (mul_le_mul_of_nonneg_left hc29.2 hCM_nn))
      have htot := hb1.trans (mul_le_mul_of_nonneg_left hsum' (by positivity))
      refine htot.trans_eq ?_
      have he1 : -(21 / 8 : ℝ) * (h : ℝ) = -(21 * (h : ℝ) / 8) := by ring
      have he2 : -(29 / 8 : ℝ) * (h : ℝ) = -(29 * (h : ℝ) / 8) := by ring
      rw [he1, he2]; ring

/-- Unified `S3` balanced bound: Case E (`u_j < v_j`, `2^cong ∣ u_j`, `u_j + v_j` odd). -/
private theorem bal_S3_bound_E (m Lb h bn bd cong : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (hbd : 0 < bd) (hbn : bd ≤ bn) (hc : 1 ≤ cong) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u <
        (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      2 ^ cong ∣ (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      bn * 2 ^ h ≤ bd * ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u +
                         (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      T0 < ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                       ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (if isBalEmpty Lb h bn bd then 0
       else if h < 12 then 1
       else
         ((((13 / 24 : ℝ) * (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
           ((13 / 24 : ℝ) * 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8))) *
          rhoB4625_R9 ^ Lb / T0)) := by
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, mul_zero]
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hf := hS x hx; obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
      have hup := (bal_upper_from_t (by omega : 1 + m ≤ 1 + m + Lb) hx0 hxp hf.2.1 hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.1).1
      rw [Nat.add_sub_cancel_left] at hup
      have hne := bal_not_empty_of_witness hup hf.2.2.2.2.2.2.2.1 hbd
      rw [hemp] at hne; exact Bool.noConfusion hne
    rw [hS0, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hemp]
    split_ifs with hh12
    · simpa only [mul_one] using card_le_two_pow_256 S (fun x hx => (hS x hx).1)
    · set N := (bn * 2 ^ h + bd - 1) / bd
      set M := 2 ^ (129 - Lb / 2)
      let U : Finset (Nat × Nat) := ((Finset.Icc N M).filter (fun s => s % 2 = 1)).biUnion (fun s =>
        ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
      have hmemU : ∀ x ∈ S, ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u,
                             (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U := by
        intro x hx
        have hf := hS x hx; obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        set u := (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u
        set v := (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v
        have hup := (bal_upper_from_t (by omega : 1 + m ≤ 1 + m + Lb) hx0 hxp hf.2.1 hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.1).1
        rw [Nat.add_sub_cancel_left] at hup
        have hltM : u + v < M := bal_lt_hi_oct hup
        have hgeN : N ≤ u + v := by
          dsimp only [N]
          have h1 : bn * 2 ^ h + bd - 1 < bd * (u + v + 1) := by
            have h0 := hf.2.2.2.2.2.2.2.1
            have h2 : bd * (u + v + 1) = bd * (u + v) + bd := by ring
            omega
          have hdiv := Nat.div_lt_of_lt_mul h1
          omega
        have hvodd : v % 2 = 1 := (SkywalkNat.iter_valid (1 + m + Lb) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
        have hueven : u % 2 = 0 := by
          have h2dvd : 2 ∣ 2 ^ cong := dvd_pow_self 2 (by omega)
          exact Nat.dvd_iff_mod_eq_zero.mp (h2dvd.trans hf.2.2.2.2.2.2.1)
        refine Finset.mem_biUnion.mpr ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgeN, hltM.le⟩, by omega⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.2.2.1, Nat.le_add_right u v⟩, ?_⟩, ?_⟩⟩
        · rw [Nat.add_sub_cancel_left]; exact ⟨hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩
        · exact Prod.ext rfl (Nat.add_sub_cancel_left u v)
      have hb1 := bal_S3_card_bound m Lb T0 hT0 U S (fun x hx => by
        have hf := hS x hx; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hmemU x hx, hf.2.2.2.2.2.2.2.2⟩)
      have hc21 := ceil_boost_pow_rpow_le (bn := bn) (bd := bd) (h := h) (p := 21 / 8) hbd hbn (by norm_num)
      have hc29 := ceil_boost_pow_rpow_le (bn := bn) (bd := bd) (h := h) (p := 29 / 8) hbd hbn (by norm_num)
      have hN4096 : 4096 ≤ N := ((show 4096 = 2 ^ 12 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ h)).trans hc21.1
      have hsum := sum_bal_S3_E_le N M cong hN4096
      have hCL_nn : 0 ≤ (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ) * (2 : ℝ) ^ (-(cong : Int)) := by
        have : 0 ≤ C4625_L := by unfold C4625_L pieceC; norm_num
        positivity
      have hCM_nn : 0 ≤ 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ) := by unfold C4625_MAX pieceC; norm_num
      have hrb_nn : 0 ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
      have hsum' := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hc21.2 hCL_nn) (mul_le_mul_of_nonneg_left hc29.2 hCM_nn))
      have htot := hb1.trans (mul_le_mul_of_nonneg_left hsum' (by positivity))
      refine htot.trans_eq ?_
      have he1 : -(21 / 8 : ℝ) * (h : ℝ) = -(21 * (h : ℝ) / 8) := by ring
      have he2 : -(29 / 8 : ℝ) * (h : ℝ) = -(29 * (h : ℝ) / 8) := by ring
      rw [he1, he2]; ring

/-- Unified `S3` balanced bound: Case O (`u_j, v_j` odd, `2^cong ∣ (u_j - v_j)`, `cong ≥ 1`). -/
private theorem bal_S3_bound_O (m Lb h bn bd cong : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (hbd : 0 < bd) (hbn : bd ≤ bn) (hc : 1 ≤ cong) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
      (2 ^ cong : Int) ∣ (((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                          ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) ∧
      bn * 2 ^ h ≤ bd * ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u +
                         (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      T0 < ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                       ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (if isBalEmpty Lb h bn bd then 0
       else if h < 12 then 1
       else
         ((((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
           ((13 / 24 : ℝ) * 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8))) *
          rhoB4625_R9 ^ Lb / T0)) := by
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, mul_zero]
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hf := hS x hx; obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
      have hup := (bal_upper_from_t (by omega : 1 + m ≤ 1 + m + Lb) hx0 hxp hf.2.1 hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.1).1
      rw [Nat.add_sub_cancel_left] at hup
      have hne := bal_not_empty_of_witness hup hf.2.2.2.2.2.2.2.1 hbd
      rw [hemp] at hne; exact Bool.noConfusion hne
    rw [hS0, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hemp]
    split_ifs with hh12
    · simpa only [mul_one] using card_le_two_pow_256 S (fun x hx => (hS x hx).1)
    · set N := (bn * 2 ^ h + bd - 1) / bd
      set M := 2 ^ (129 - Lb / 2)
      let sPred : Nat → Prop := fun s => if cong = 1 then s % 2 = 0 else s % 4 = 2
      let U : Finset (Nat × Nat) := ((Finset.Icc N M).filter sPred).biUnion (fun s =>
        ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
      have hmemU : ∀ x ∈ S, ((SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u,
                             (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U := by
        intro x hx
        have hf := hS x hx; obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        set u := (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).u
        set v := (SkywalkNat.step^[1 + m + Lb] (SkywalkNat.init x ECDSAAdd.p)).v
        have hup := (bal_upper_from_t (by omega : 1 + m ≤ 1 + m + Lb) hx0 hxp hf.2.1 hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.1).1
        rw [Nat.add_sub_cancel_left] at hup
        have hltM : u + v < M := bal_lt_hi_oct hup
        have hgeN : N ≤ u + v := by
          dsimp only [N]
          have h1 : bn * 2 ^ h + bd - 1 < bd * (u + v + 1) := by
            have h0 := hf.2.2.2.2.2.2.2.1
            have h2 : bd * (u + v + 1) = bd * (u + v) + bd := by ring
            omega
          have hdiv := Nat.div_lt_of_lt_mul h1
          omega
        have hvodd : v % 2 = 1 := (SkywalkNat.iter_valid (1 + m + Lb) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
        have huodd : u % 2 = 1 := hf.2.2.2.2.2.1
        have hsP : sPred (u + v) := by
          dsimp only [sPred]; split_ifs with hc1
          · omega
          · have h4 : (4 : Int) ∣ ((u : Int) - (v : Int)) := by
              have h4d : (4 : Int) ∣ (2 ^ cong : Int) := by
                have hnat : 2 ^ 2 ∣ 2 ^ cong := Nat.pow_dvd_pow 2 (by omega)
                exact_mod_cast hnat
              exact h4d.trans hf.2.2.2.2.2.2.1
            obtain ⟨q, hq⟩ := h4; omega
        refine Finset.mem_biUnion.mpr ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgeN, hltM.le⟩, hsP⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.2.2.1, Nat.le_add_right u v⟩, ?_⟩, ?_⟩⟩
        · rw [Nat.add_sub_cancel_left]; exact ⟨hf.2.2.2.2.1, huodd, hvodd, hf.2.2.2.2.2.2.1⟩
        · exact Prod.ext rfl (Nat.add_sub_cancel_left u v)
      have hb1 := bal_S3_card_bound m Lb T0 hT0 U S (fun x hx => by
        have hf := hS x hx; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hmemU x hx, hf.2.2.2.2.2.2.2.2⟩)
      have hc21 := ceil_boost_pow_rpow_le (bn := bn) (bd := bd) (h := h) (p := 21 / 8) hbd hbn (by norm_num)
      have hc29 := ceil_boost_pow_rpow_le (bn := bn) (bd := bd) (h := h) (p := 29 / 8) hbd hbn (by norm_num)
      have hN4096 : 4096 ≤ N := ((show 4096 = 2 ^ 12 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega : 12 ≤ h)).trans hc21.1
      have hsum := sum_bal_S3_O_le N M cong hN4096 hc
      have hCA_nn : 0 ≤ (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ) * (2 : ℝ) ^ (-(cong : Int)) := by
        have hC : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
        positivity
      have hCM_nn : 0 ≤ 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ) := by unfold C4625_MAX pieceC; norm_num
      have hrb_nn : 0 ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
      have hsum' := hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hc21.2 hCA_nn) (mul_le_mul_of_nonneg_left hc29.2 hCM_nn))
      have htot := hb1.trans (mul_le_mul_of_nonneg_left hsum' (by positivity))
      refine htot.trans_eq ?_
      have he1 : -(21 / 8 : ℝ) * (h : ℝ) = -(21 * (h : ℝ) / 8) := by ring
      have he2 : -(29 / 8 : ℝ) * (h : ℝ) = -(29 * (h : ℝ) / 8) := by ring
      rw [he1, he2]; ring

/-- Unified harmonic balanced bound: Case E (works for BOTH `ABC` with `Lb = j - t` and `R2_small` with `Lb = 0`!). -/
private theorem bal_harm_bound_E (j Lb h bn bd cong : Nat) (hj : 1 ≤ j) (hbd : 0 < bd) (hbn : bd ≤ bn) (hc : 1 ≤ cong) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p ∧
      2 ^ Lb * 16 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 ≤ 27 * ECDSAAdd.p ∧
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u <
        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      2 ^ cong ∣ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      bn * 2 ^ h ≤ bd * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)) :
    let hi_oct := 129 - Lb / 2
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (if isBalEmpty Lb h bn bd then 0
       else if h < 3 then 1
       else if hi_oct ≤ h then 0
       else (319 / 1280 : ℝ) * ((hi_oct - h : Nat) : ℝ) * (2 : ℝ) ^ (-(cong : Int)) +
            (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int))) := by
  intro hi_oct
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, mul_zero]
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hf := hS x hx
      have hne := bal_not_empty_of_witness hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2 hbd
      rw [hemp] at hne; exact Bool.noConfusion hne
    rw [hS0, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hemp]
    split_ifs with hh3 hhi
    · simpa only [mul_one] using card_le_two_pow_256 S (fun x hx => (hS x hx).1)
    · rw [mul_zero]
      have hS0 : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hf := hS x hx
        have hlt := bal_lt_hi_oct hf.2.2.2.2.2.1
        have hge : 2 ^ h ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
          have := Nat.mul_le_mul_right (2 ^ h) hbn
          exact Nat.le_of_mul_le_mul_left (this.trans hf.2.2.2.2.2.2.2.2) hbd
        have h2le : 2 ^ (129 - Lb / 2) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hhi
        omega
      rw [hS0, Finset.card_empty, Nat.cast_zero]
    · let U : Finset (Nat × Nat) := ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter (fun s => s % 2 = 1)).biUnion (fun s =>
        ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
      have hmemU : ∀ x ∈ S, ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
                             (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U := by
        intro x hx
        have hf := hS x hx
        set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
        set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
        have hlt := bal_lt_hi_oct hf.2.2.2.2.2.1
        have hge : 2 ^ h ≤ u + v := by
          have := Nat.mul_le_mul_right (2 ^ h) hbn
          exact Nat.le_of_mul_le_mul_left (this.trans hf.2.2.2.2.2.2.2.2) hbd
        have hvodd : v % 2 = 1 := (SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
        have hueven : u % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp ((dvd_pow_self 2 (by omega)).trans hf.2.2.2.2.2.2.2.1)
        refine Finset.mem_biUnion.mpr ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, by omega⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.2.1, Nat.le_add_right u v⟩, ?_⟩, ?_⟩⟩
        · rw [Nat.add_sub_cancel_left]; exact ⟨hf.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩
        · exact Prod.ext rfl (Nat.add_sub_cancel_left u v)
      have hb := bal_harm_fiber_bound j hj U S (fun x hx => by
        have hf := hS x hx; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hmemU x hx⟩)
      have hs := sum_bal_harm_E_le h hi_oct cong (by omega) (by omega)
      have hrew : (63 / 16 : ℝ) * (2 : ℝ) ^ 256 * (∑ uv ∈ U, if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) =
          (2 : ℝ) ^ 256 * ((63 / 16 : ℝ) * ∑ uv ∈ U, if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) := by ring
      rw [hrew] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- Unified harmonic balanced bound: Case O (`cong ≥ 1`). -/
private theorem bal_harm_bound_O (j Lb h bn bd cong : Nat) (hj : 1 ≤ j) (hbd : 0 < bd) (hbn : bd ≤ bn) (hc : 1 ≤ cong) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      8 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p ∧
      2 ^ Lb * 16 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ^ 2 ≤ 27 * ECDSAAdd.p ∧
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
      (2 ^ cong : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                          ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) ∧
      bn * 2 ^ h ≤ bd * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)) :
    let hi_oct := 129 - Lb / 2
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (if isBalEmpty Lb h bn bd then 0
       else if h < 3 then 1
       else if hi_oct ≤ h then 0
       else (319 / 640 : ℝ) * ((hi_oct - h : Nat) : ℝ) * (2 : ℝ) ^ (-(cong : Int)) +
            (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int))) := by
  intro hi_oct
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, mul_zero]
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hf := hS x hx
      have hne := bal_not_empty_of_witness hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2 hbd
      rw [hemp] at hne; exact Bool.noConfusion hne
    rw [hS0, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hemp]
    split_ifs with hh3 hhi
    · simpa only [mul_one] using card_le_two_pow_256 S (fun x hx => (hS x hx).1)
    · rw [mul_zero]
      have hS0 : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        have hf := hS x hx
        have hlt := bal_lt_hi_oct hf.2.2.2.2.2.1
        have hge : 2 ^ h ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
          have := Nat.mul_le_mul_right (2 ^ h) hbn
          exact Nat.le_of_mul_le_mul_left (this.trans hf.2.2.2.2.2.2.2.2) hbd
        have h2le : 2 ^ (129 - Lb / 2) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hhi
        omega
      rw [hS0, Finset.card_empty, Nat.cast_zero]
    · let sPred : Nat → Prop := fun s => if cong = 1 then s % 2 = 0 else s % 4 = 2
      let U : Finset (Nat × Nat) := ((Finset.Ico (2 ^ h) (2 ^ hi_oct)).filter sPred).biUnion (fun s =>
        ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
      have hmemU : ∀ x ∈ S, ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
                             (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U := by
        intro x hx
        have hf := hS x hx
        set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
        set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
        have hlt := bal_lt_hi_oct hf.2.2.2.2.2.1
        have hge : 2 ^ h ≤ u + v := by
          have := Nat.mul_le_mul_right (2 ^ h) hbn
          exact Nat.le_of_mul_le_mul_left (this.trans hf.2.2.2.2.2.2.2.2) hbd
        have hvodd : v % 2 = 1 := (SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
        have huodd : u % 2 = 1 := hf.2.2.2.2.2.2.1
        have hsP : sPred (u + v) := by
          dsimp only [sPred]; split_ifs with hc1
          · omega
          · have h4 : (4 : Int) ∣ ((u : Int) - (v : Int)) := by
              have hnat : 2 ^ 2 ∣ 2 ^ cong := Nat.pow_dvd_pow 2 (by omega)
              exact (show (4 : Int) ∣ (2 ^ cong : Int) by exact_mod_cast hnat).trans hf.2.2.2.2.2.2.2.1
            obtain ⟨q, hq⟩ := h4; omega
        refine Finset.mem_biUnion.mpr ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, hsP⟩,
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.2.1, Nat.le_add_right u v⟩, ?_⟩, ?_⟩⟩
        · rw [Nat.add_sub_cancel_left]; exact ⟨hf.2.2.2.1, huodd, hvodd, hf.2.2.2.2.2.2.2.1⟩
        · exact Prod.ext rfl (Nat.add_sub_cancel_left u v)
      have hb := bal_harm_fiber_bound j hj U S (fun x hx => by
        have hf := hS x hx; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hmemU x hx⟩)
      have hs := sum_bal_harm_O_le h hi_oct cong (by omega) (by omega) hc
      have hrew : (63 / 16 : ℝ) * (2 : ℝ) ^ 256 * (∑ uv ∈ U, if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) =
          (2 : ℝ) ^ 256 * ((63 / 16 : ℝ) * ∑ uv ∈ U, if 0 < uv.1 + uv.2 then (1 : ℝ) / (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) else 0) := by ring
      rw [hrew] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- All `{.E, .O0}` paths of length `n` (size `2^n`), used for `R2_big` `sufList`. -/
private def c2Paths : Nat → List (List StepKind)
  | 0 => [[]]
  | n + 1 => (c2Paths n).map (.E :: ·) ++ (c2Paths n).map (.O0 :: ·)

private theorem c2Paths_length (n : Nat) : (c2Paths n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [c2Paths, ih, pow_succ]; omega

private theorem c2Paths_mem_len (n : Nat) : ∀ γ ∈ c2Paths n, γ.length = n := by
  induction n with
  | zero => intro γ hγ; simp [c2Paths] at hγ; subst hγ; rfl
  | succ n ih =>
    intro γ hγ; simp only [c2Paths, List.mem_append, List.mem_map] at hγ
    rcases hγ with ⟨γ', h', rfl⟩ | ⟨γ', h', rfl⟩ <;> simp [ih γ' h']

private theorem mem_c2Paths {n : Nat} {γ : List StepKind} (hlen : γ.length = n)
    (hmem : ∀ k ∈ γ, k = .E ∨ k = .O0) : γ ∈ c2Paths n := by
  induction n generalizing γ with
  | zero => cases γ with | nil => simp [c2Paths] | cons _ _ => simp at hlen
  | succ n ih =>
    cases γ with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hks := ih hlen (fun a ha => hmem a (List.mem_cons_of_mem k ha))
      simp only [c2Paths, List.mem_append, List.mem_map]
      rcases hmem k (List.mem_cons_self ..) with rfl | rfl
      · exact Or.inl ⟨ks, hks, rfl⟩
      · exact Or.inr ⟨ks, hks, rfl⟩

/-- Explicit `R2_big` suffix list at tick `j < t`: length `(if is_O then 2 else 1) * 2^r_pre`. -/
private def r2SufList (is_O : Bool) (n_E : Nat) (has_O1 : Bool) (r_pre : Nat) : List (List StepKind) :=
  let tails :=
    if has_O1 then (c2Paths r_pre).map (fun γ => List.replicate n_E .E ++ [.O1] ++ γ)
    else [List.replicate n_E .E]
  if is_O then tails.map (.O0 :: ·) ++ tails.map (.O1 :: ·)
  else tails.map (.E :: ·)

private theorem r2SufList_length (is_O : Bool) (n_E : Nat) (has_O1 : Bool) (r_pre : Nat) :
    (r2SufList is_O n_E has_O1 r_pre).length =
      (if is_O then 2 else 1) * (if has_O1 then 2 ^ r_pre else 1) := by
  unfold r2SufList; cases is_O <;> cases has_O1 <;> simp [c2Paths_length]; omega

private theorem r2SufList_mem_len (is_O : Bool) (n_E : Nat) (has_O1 : Bool) (r_pre : Nat) :
    ∀ suf ∈ r2SufList is_O n_E has_O1 r_pre,
      suf.length = 1 + n_E + (if has_O1 then 1 + r_pre else 0) := by
  unfold r2SufList; intro suf hsuf
  cases is_O <;> cases has_O1 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton] at hsuf ⊢
  · obtain ⟨t, rfl, rfl⟩ := hsuf; simp; omega
  · obtain ⟨t, ⟨γ, hγ, rfl⟩, rfl⟩ := hsuf; simp [c2Paths_mem_len r_pre γ hγ]; omega
  · rcases hsuf with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ <;> (simp; omega)
  · rcases hsuf with ⟨t, ⟨γ, hγ, rfl⟩, rfl⟩ | ⟨t, ⟨γ, hγ, rfl⟩, rfl⟩ <;> (simp [c2Paths_mem_len r_pre γ hγ]; omega)

/-! ## Section 5f: Global `S1 ∪ S2` Split, Automaton Cover, and Collapsed Range Bounds -/

/-- At any tick `j ≥ 1` from odd `x ∈ (0, p)`, `u_j + v_j < p` (hence `< 2^256`). -/
private theorem iter_sum_lt_p {x j : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) (hxodd : x % 2 = 1) (hj : 1 ≤ j) :
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v < ECDSAAdd.p := by
  have hle := skywalkNat_iter_sum_le x 1 j hj
  have hst1 : SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x) / 2, x⟩ := by
    rw [Function.iterate_one]; unfold SkywalkNat.step SkywalkNat.init; dsimp only
    have h1 : x ≠ 0 := by omega
    have h2 : x % 2 ≠ 0 := by omega
    have h3 : ¬ (ECDSAAdd.p ≤ x) := by omega
    simp [h1, h2, h3]
  rw [hst1] at hle; dsimp only at hle; omega

/-- Global shared-`T0` split for `S1_tilde_R10 ∪ S2_global ∪ (BadS_k0 \ (S1_tilde_R10 ∪ S2_global))`. -/
private theorem badS_k0_union_S1_S2_global_R10 (S m : Nat) (s : ℝ)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (hs : 0 < s) :
    ((S1_tilde_R10 m).card : ℝ) + ((S2_global m s).card : ℝ) +
    ((BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s)).card : ℝ) ≤
      (2 : ℝ) ^ 256 * (
        (1 / 2 : ℝ) * (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m +
        (1000 / 1831 : ℝ) * (2 : ℝ) ^ 704 * phiF375_R8 2 1 * rhoF375_R8 ^ m * s ^ 10 +
        ((13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9)) * rhoB4625_R9 ^ (S - (1 + m)) / s ^ 7) := by
  have hS1 := S1_tilde_R10_card m
  have hS2 := S2_global_card_le m s hs
  set S3 := BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s)
  have hS3 : (S3.card : ℝ) ≤
      (2 : ℝ) ^ 256 * (((13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9)) * rhoB4625_R9 ^ (S - (1 + m)) / s ^ 7) := by
    let SL : Nat → Finset Nat := fun j =>
      S3.filter (fun x => SkywalkNat.step^[S + j] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩)
    have hcov : S3 ⊆ (Finset.range (512 - S)).biUnion SL := by
      intro x hx
      have hbad := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
      have hbf := Finset.mem_filter.mp hbad
      obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbf.1
      obtain ⟨L, hL1, hL2, hterm, _⟩ := exists_term_time S hS hx0 hxp hbf.2
      refine Finset.mem_biUnion.mpr ⟨L - (S + 1), Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
      rwa [show S + (L - (S + 1)) = L - 1 by omega]
    have hsum_j : (S3.card : ℝ) ≤ ∑ j ∈ Finset.range (512 - S), ((SL j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hper_j : ∀ j ∈ Finset.range (512 - S),
        ((SL j).card : ℝ) ≤ ((13 / 24 : ℝ) * (2 : ℝ) ^ 256 * psiB4625_R9 1 1 * rhoB4625_R9 ^ (S - (1 + m)) / s ^ 7) *
          rhoB4625_R9 ^ j := by
      intro j _
      have hb := bal_S3_card_bound m (S - (1 + m) + j) (s ^ 7) (pow_pos hs 7) {(1, 1)} (SL j) (fun x hx => by
        have hxS3 := (Finset.mem_filter.mp hx).1
        have hterm := (Finset.mem_filter.mp hx).2
        have hsd := Finset.mem_sdiff.mp hxS3
        have hbk := Finset.mem_filter.mp hsd.1
        have hbf := Finset.mem_filter.mp hbk.1
        have hxodd : x % 2 = 1 := by simpa only [pow_zero, Nat.div_one] using hbk.2.2
        have hnS1 : x ∉ S1_tilde_R10 m := fun h => hsd.2 (Finset.mem_union_left _ h)
        have hnS2 : x ∉ S2_global m s := fun h => hsd.2 (Finset.mem_union_right _ h)
        have heq_idx : 1 + m + (S - (1 + m) + j) = S + j := by omega
        have halive_Sj : 0 < (SkywalkNat.step^[1 + m + (S - (1 + m) + j)] (SkywalkNat.init x ECDSAAdd.p)).u := by
          rw [heq_idx, hterm]; decide
        have halive_t : 0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u :=
          iter_alive_of_u_ne_zero _ (by omega : 1 + m ≤ S + j) (by rw [hterm]; decide)
        have hmem11 : ((SkywalkNat.step^[1 + m + (S - (1 + m) + j)] (SkywalkNat.init x ECDSAAdd.p)).u,
                       (SkywalkNat.step^[1 + m + (S - (1 + m) + j)] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ ({(1, 1)} : Finset (Nat × Nat)) := by
          rw [heq_idx, hterm]; simp
        have hT0 : s ^ 7 < ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
            ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
            psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                        ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) := by
          by_contra hle; push_neg at hle
          exact hnS2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hbf.1, hxodd, halive_t⟩, hnS1⟩, hle⟩)
        exact ⟨hbf.1, hxodd, hnS1, halive_Sj, hmem11, hT0⟩)
      simp only [Finset.sum_singleton, Nat.zero_lt_one, and_self, ↓reduceIte, Nat.cast_one] at hb
      refine hb.trans_eq ?_; rw [pow_add]; ring
    have h1 := hsum_j.trans (Finset.sum_le_sum hper_j)
    rw [← Finset.mul_sum] at h1
    have hgeom := geom_sum_le_inv (r := rhoB4625_R9) (by unfold rhoB4625_R9; norm_num) (by unfold rhoB4625_R9; norm_num) (512 - S)
    have hpsi11_nn : 0 ≤ psiB4625_R9 1 1 := (psiB4625_R9_pos (by norm_num) (by norm_num)).le
    have hrb_nn : 0 ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    refine h2.trans_eq ?_; ring
  generalize (2 : ℝ) ^ 256 = P256 at hS1 hS2 hS3 ⊢
  generalize (2 : ℝ) ^ 704 = P704 at hS2 ⊢
  generalize (2 : ℝ) ^ 192 = P192 at hS1 ⊢
  linarith

/-- Boost rational table for Case `B_E` (`k ≥ 1`): `(bn, bd)` with `bd ≤ bn`. -/
def boostERat (k : Nat) : Nat × Nat :=
  if k ≤ 1 then (1, 1)
  else if k = 2 then (6, 5)
  else if k = 3 then (4, 3)
  else if k = 4 then (24, 17)
  else (16, 11)

private theorem boostERat_spec (k : Nat) : 0 < (boostERat k).2 ∧ (boostERat k).2 ≤ (boostERat k).1 := by
  unfold boostERat; split_ifs <;> decide

/-- Exact boost inequality for Case `B_E`: `inBal u v`, `u = 2^k * u'`, `v = v'`, `1 ≤ k` implies `bn * (u' + v') ≤ bd * (u + v)`. -/
private theorem boostE_of_bal_C1 {u v u' k : Nat} (hbal : inBal u v) (hu : 2 ^ k * u' = u) (hk : 1 ≤ k) :
    (boostERat k).1 * (u' + v) ≤ (boostERat k).2 * (u + v) := by
  have hv2u : v ≤ 2 * u := hbal.1
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hcore : 3 * (u + 2 ^ k * v) ≤ (2 * 2 ^ k + 1) * (u + v) := by
    have hm := Nat.mul_le_mul_left (2 ^ k - 1) hv2u
    have h1 : (2 ^ k - 1) * v + v = 2 ^ k * v := by
      calc (2 ^ k - 1) * v + v = (2 ^ k - 1 + 1) * v := by ring
        _ = 2 ^ k * v := by rw [Nat.sub_add_cancel h2k_pos]
    have h2 : (2 ^ k - 1) * (2 * u) + 2 * u = 2 * (2 ^ k * u) := by
      calc (2 ^ k - 1) * (2 * u) + 2 * u = (2 ^ k - 1 + 1) * (2 * u) := by ring
        _ = 2 ^ k * (2 * u) := by rw [Nat.sub_add_cancel h2k_pos]
        _ = 2 * (2 ^ k * u) := by ring
    have h3 : (2 * 2 ^ k + 1) * (u + v) = 2 * (2 ^ k * u) + u + 2 * (2 ^ k * v) + v := by ring
    have h4 : 3 * (u + 2 ^ k * v) = 3 * u + 3 * (2 ^ k * v) := by ring
    omega
  have hrat : (boostERat k).1 * (2 * 2 ^ k + 1) ≤ (boostERat k).2 * (3 * 2 ^ k) := by
    unfold boostERat
    split_ifs with h1 h2 h3 h4
    · have hk1 : k = 1 := by omega
      subst hk1; decide
    · subst h2; decide
    · subst h3; decide
    · subst h4; decide
    · have h32 : 32 ≤ 2 ^ k := (show 32 = 2 ^ 5 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only; omega
  have hmul : 3 * 2 ^ k * ((boostERat k).1 * (u' + v)) ≤ 3 * 2 ^ k * ((boostERat k).2 * (u + v)) := by
    calc 3 * 2 ^ k * ((boostERat k).1 * (u' + v))
        = (boostERat k).1 * (3 * (2 ^ k * u' + 2 ^ k * v)) := by ring
      _ = (boostERat k).1 * (3 * (u + 2 ^ k * v)) := by rw [hu]
      _ ≤ (boostERat k).1 * ((2 * 2 ^ k + 1) * (u + v)) := Nat.mul_le_mul_left _ hcore
      _ = ((boostERat k).1 * (2 * 2 ^ k + 1)) * (u + v) := by ring
      _ ≤ ((boostERat k).2 * (3 * 2 ^ k)) * (u + v) := Nat.mul_le_mul_right _ hrat
      _ = 3 * 2 ^ k * ((boostERat k).2 * (u + v)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Balanced congruence floor for `.E`: `inBal u v`, `0 < u`, `2^cong ∣ u` implies `3 * 2^cong ≤ 2 * (u + v)`. -/
private theorem bal_E_cong_floor {u v cong : Nat} (hbal : inBal u v) (hu : 0 < u) (hdvd : 2 ^ cong ∣ u) :
    3 * 2 ^ cong ≤ 2 * (u + v) := by
  have h1 : 2 ^ cong ≤ u := Nat.le_of_dvd hu hdvd
  have h2 : u ≤ 2 * v := hbal.2
  omega

/-- Balanced congruence floor for `.O`: `inBal u v`, `u ≠ v`, `2^cong ∣ (u - v)` implies `3 * 2^(cong + 1) ≤ 2 * (u + v)`. -/
private theorem bal_O_cong_floor {u v cong : Nat} (hbal : inBal u v) (hne : u ≠ v)
    (hdvd : (2 ^ cong : Int) ∣ ((u : Int) - (v : Int))) :
    3 * 2 ^ (cong + 1) ≤ 2 * (u + v) := by
  have h3diff : 3 * ((u : Int) - (v : Int)).natAbs ≤ u + v := by
    unfold inBal at hbal
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((u : Int) - (v : Int)).natAbs = v - u := by omega
      omega
    · have : ((u : Int) - (v : Int)).natAbs = u - v := by omega
      omega
  have habs_pos : 0 < ((u : Int) - (v : Int)).natAbs := by omega
  have hdvd_nat : 2 ^ cong ∣ ((u : Int) - (v : Int)).natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_pow] using h1
  have hle : 2 ^ cong ≤ ((u : Int) - (v : Int)).natAbs := Nat.le_of_dvd habs_pos hdvd_nat
  rw [pow_succ']; omega

/-- Monotonicity of `isBalEmpty` as `r` increases (`Lb ↦ Lb - k`, `h ↦ h + k`). -/
private theorem isBalEmpty_step_r {Lb h bn bd k : Nat} (hk : k ≤ Lb)
    (hemp : isBalEmpty Lb h bn bd = true) :
    isBalEmpty (Lb - k) (h + k) bn bd = true := by
  unfold isBalEmpty at hemp ⊢; dsimp only at hemp ⊢
  split_ifs at hemp with hlt1
  have hlt2 : ¬ (Lb - k + 2 * (h + k) < 252) := by omega
  rw [if_neg hlt2]
  have hdec : 27 * bd * bd ≤ bn * bn * 2 ^ (min 20 (Lb + 2 * h - 252)) := by simpa using hemp
  have hpow : 2 ^ (min 20 (Lb + 2 * h - 252)) ≤ 2 ^ (min 20 (Lb - k + 2 * (h + k) - 252)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact decide_eq_true (hdec.trans (Nat.mul_le_mul_left _ hpow))

/-- Case-C `r`-collapse ratios: `2^(-21/8) / rhoB4625_R9 ≤ 1/2` and `2^(-29/8) / rhoB4625_R9 ≤ 1/2`. -/
private theorem rpow_21_8_div_rhoB_le_half : (2 : ℝ) ^ (-(21 / 8 : ℝ)) / rhoB4625_R9 ≤ 1 / 2 := by
  have h8 : ((2 : ℝ) ^ (-(21 / 8 : ℝ)) / rhoB4625_R9) ^ 8 ≤ (1 / 2 : ℝ) ^ 8 := by
    rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(21 / 8 : ℝ))) 8, ← Real.rpow_mul (by norm_num),
        show -(21 / 8 : ℝ) * (8 : Nat) = -((21 : Nat) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    unfold rhoB4625_R9; norm_num
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) h8

private theorem rpow_29_8_div_rhoB_le_half : (2 : ℝ) ^ (-(29 / 8 : ℝ)) / rhoB4625_R9 ≤ 1 / 2 := by
  have hle : (2 : ℝ) ^ (-(29 / 8 : ℝ)) ≤ (2 : ℝ) ^ (-(21 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact (div_le_div_of_nonneg_right hle (by unfold rhoB4625_R9; norm_num)).trans rpow_21_8_div_rhoB_le_half

/-- Case-C `r ≥ 1` `S3` geometric collapse for `.E` (`∑_{k=0}^{Lb1} ≤ 2 * S3(Lb1, h1)`). -/
private theorem case_C_r_S3_geom_E (m Lb1 h1 bn bd cong : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (hbd : 0 < bd) (hbn : bd ≤ bn) (hc : 1 ≤ cong) (S_r : Nat → Finset Nat)
    (hSr : ∀ k < Lb1 + 1, ∀ x ∈ S_r k,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u <
        (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      2 ^ cong ∣ (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      bn * 2 ^ (h1 + k) ≤ bd * ((SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u +
                                (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      T0 < ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                       ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    ((((Finset.range (Lb1 + 1)).biUnion S_r).card : ℝ)) ≤ (2 : ℝ) ^ 256 *
      ((2 : ℝ) * (if isBalEmpty Lb1 h1 bn bd then 0
        else if h1 < 12 then 1
        else
          ((((13 / 24 : ℝ) * (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
             ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
            ((13 / 24 : ℝ) * 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
             ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8))) *
           rhoB4625_R9 ^ Lb1 / T0))) := by
  by_cases hemp : isBalEmpty Lb1 h1 bn bd = true
  · rw [if_pos hemp, mul_zero, mul_zero]
    have h0 : ∀ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) ≤ 0 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hb := bal_S3_bound_E m (Lb1 - k) (h1 + k) bn bd cong T0 hT0 hbd hbn hc (S_r k) (hSr k hk')
      rw [if_pos (isBalEmpty_step_r (by omega) hemp), mul_zero] at hb; exact hb
    have hbi : ((((Finset.range (Lb1 + 1)).biUnion S_r).card : ℝ)) ≤ ∑ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    exact hbi.trans ((Finset.sum_le_sum h0).trans_eq (by simp))
  · rw [if_neg hemp]
    by_cases hh12 : h1 < 12
    · rw [if_pos hh12]
      have hcap := card_le_two_pow_256 ((Finset.range (Lb1 + 1)).biUnion S_r) (fun x hx => by
        obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx; exact (hSr k (Finset.mem_range.mp hk) x hxk).1)
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 256 by positivity]
    · rw [if_neg hh12]
      set term0 := (((13 / 24 : ℝ) * (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
           ((13 / 24 : ℝ) * 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8))) *
          rhoB4625_R9 ^ Lb1 / T0
      have hrb_pos : (0 : ℝ) < rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
      have hCL_nn : 0 ≤ C4625_L := by unfold C4625_L pieceC; norm_num
      have hCM_nn : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
      have hterm0_nn : 0 ≤ term0 := by dsimp only [term0]; positivity
      have hbi : ((((Finset.range (Lb1 + 1)).biUnion S_r).card : ℝ)) ≤ ∑ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hper : ∀ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) ≤ ((2 : ℝ) ^ 256 * term0) * (1 / 2 : ℝ) ^ k := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hb := bal_S3_bound_E m (Lb1 - k) (h1 + k) bn bd cong T0 hT0 hbd hbn hc (S_r k) (hSr k hk')
        by_cases hempk : isBalEmpty (Lb1 - k) (h1 + k) bn bd = true
        · rw [if_pos hempk, mul_zero] at hb; exact hb.trans (by positivity)
        · rw [if_neg hempk, if_neg (by omega : ¬ (h1 + k < 12))] at hb
          have hrb_eq : rhoB4625_R9 ^ (Lb1 - k) = rhoB4625_R9 ^ Lb1 / rhoB4625_R9 ^ k := by
            rw [eq_div_iff (pow_pos hrb_pos k).ne', ← pow_add, Nat.sub_add_cancel (by omega)]
          have hp21 : (2 : ℝ) ^ (-(21 * ((h1 + k : Nat) : ℝ) / 8)) =
              (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k := by
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          have hp29 : (2 : ℝ) ^ (-(29 * ((h1 + k : Nat) : ℝ) / 8)) =
              (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k := by
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          have hr21 : ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k ≤ (1 / 2 : ℝ) ^ k := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) rpow_21_8_div_rhoB_le_half k
          have hr29 : ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k ≤ (1 / 2 : ℝ) ^ k := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) rpow_29_8_div_rhoB_le_half k
          rw [hp21, hp29, hrb_eq] at hb
          rw [mul_assoc]
          refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          set c1 := ((13 / 24 : ℝ) * (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int))
          set c2 := ((13 / 24 : ℝ) * 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8))
          have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
          have hc2 : 0 ≤ c2 := by dsimp only [c2]; positivity
          have hstep : (c1 * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k + c2 * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k) *
              (rhoB4625_R9 ^ Lb1 / rhoB4625_R9 ^ k) / T0 =
              (c1 * (((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k) +
               c2 * (((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k)) * (rhoB4625_R9 ^ Lb1 / T0) := by ring
          have htarget : term0 * (1 / 2 : ℝ) ^ k = (c1 * (1 / 2 : ℝ) ^ k + c2 * (1 / 2 : ℝ) ^ k) * (rhoB4625_R9 ^ Lb1 / T0) := by
            dsimp only [term0, c1, c2]; ring
          rw [show (c1 * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k) =
            ((13 / 24 : ℝ) * (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * ((2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k) *
            (2 : ℝ) ^ (-(cong : Int)) by dsimp only [c1]; ring] at hstep
          rw [show (c2 * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k) =
            ((13 / 24 : ℝ) * 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * ((2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k)
            by dsimp only [c2]; ring] at hstep
          rw [hstep, htarget]
          exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hr21 hc1) (mul_le_mul_of_nonneg_left hr29 hc2)) (by positivity)
      have hsum := hbi.trans (Finset.sum_le_sum hper)
      rw [← Finset.mul_sum] at hsum
      have hg := geom_sum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (Lb1 + 1)
      have h2eq : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
      rw [h2eq] at hg
      exact (hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq (by ring)

/-- Case-C `r ≥ 1` `S3` geometric collapse for `.O` (`∑_{k=0}^{Lb1} ≤ 2 * S3(Lb1, h1)`). -/
private theorem case_C_r_S3_geom_O (m Lb1 h1 bn bd cong : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (hbd : 0 < bd) (hbn : bd ≤ bn) (hc : 1 ≤ cong) (S_r : Nat → Finset Nat)
    (hSr : ∀ k < Lb1 + 1, ∀ x ∈ S_r k,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
      (2 ^ cong : Int) ∣ (((SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                          ((SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) ∧
      bn * 2 ^ (h1 + k) ≤ bd * ((SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).u +
                                (SkywalkNat.step^[1 + m + (Lb1 - k)] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      T0 < ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
           ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
           psiB4625_R9 ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                       ((SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) :
    ((((Finset.range (Lb1 + 1)).biUnion S_r).card : ℝ)) ≤ (2 : ℝ) ^ 256 *
      ((2 : ℝ) * (if isBalEmpty Lb1 h1 bn bd then 0
        else if h1 < 12 then 1
        else
          ((((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
             ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
            ((13 / 24 : ℝ) * 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
             ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8))) *
           rhoB4625_R9 ^ Lb1 / T0))) := by
  by_cases hemp : isBalEmpty Lb1 h1 bn bd = true
  · rw [if_pos hemp, mul_zero, mul_zero]
    have h0 : ∀ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) ≤ 0 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hb := bal_S3_bound_O m (Lb1 - k) (h1 + k) bn bd cong T0 hT0 hbd hbn hc (S_r k) (hSr k hk')
      rw [if_pos (isBalEmpty_step_r (by omega) hemp), mul_zero] at hb; exact hb
    have hbi : ((((Finset.range (Lb1 + 1)).biUnion S_r).card : ℝ)) ≤ ∑ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    exact hbi.trans ((Finset.sum_le_sum h0).trans_eq (by simp))
  · rw [if_neg hemp]
    by_cases hh12 : h1 < 12
    · rw [if_pos hh12]
      have hcap := card_le_two_pow_256 ((Finset.range (Lb1 + 1)).biUnion S_r) (fun x hx => by
        obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx; exact (hSr k (Finset.mem_range.mp hk) x hxk).1)
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 256 by positivity]
    · rw [if_neg hh12]
      set term0 := (((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
           ((13 / 24 : ℝ) * 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8))) *
          rhoB4625_R9 ^ Lb1 / T0
      have hrb_pos : (0 : ℝ) < rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
      have hCA_nn : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
      have hCM_nn : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
      have hterm0_nn : 0 ≤ term0 := by dsimp only [term0]; positivity
      have hbi : ((((Finset.range (Lb1 + 1)).biUnion S_r).card : ℝ)) ≤ ∑ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hper : ∀ k ∈ Finset.range (Lb1 + 1), ((S_r k).card : ℝ) ≤ ((2 : ℝ) ^ 256 * term0) * (1 / 2 : ℝ) ^ k := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hb := bal_S3_bound_O m (Lb1 - k) (h1 + k) bn bd cong T0 hT0 hbd hbn hc (S_r k) (hSr k hk')
        by_cases hempk : isBalEmpty (Lb1 - k) (h1 + k) bn bd = true
        · rw [if_pos hempk, mul_zero] at hb; exact hb.trans (by positivity)
        · rw [if_neg hempk, if_neg (by omega : ¬ (h1 + k < 12))] at hb
          have hrb_eq : rhoB4625_R9 ^ (Lb1 - k) = rhoB4625_R9 ^ Lb1 / rhoB4625_R9 ^ k := by
            rw [eq_div_iff (pow_pos hrb_pos k).ne', ← pow_add, Nat.sub_add_cancel (by omega)]
          have hp21 : (2 : ℝ) ^ (-(21 * ((h1 + k : Nat) : ℝ) / 8)) =
              (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k := by
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          have hp29 : (2 : ℝ) ^ (-(29 * ((h1 + k : Nat) : ℝ) / 8)) =
              (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k := by
            rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          have hr21 : ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k ≤ (1 / 2 : ℝ) ^ k := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) rpow_21_8_div_rhoB_le_half k
          have hr29 : ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k ≤ (1 / 2 : ℝ) ^ k := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) rpow_29_8_div_rhoB_le_half k
          rw [hp21, hp29, hrb_eq] at hb
          rw [mul_assoc]
          refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          set c1 := ((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int))
          set c2 := ((13 / 24 : ℝ) * 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8))
          have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
          have hc2 : 0 ≤ c2 := by dsimp only [c2]; positivity
          have hstep : (c1 * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k + c2 * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k) *
              (rhoB4625_R9 ^ Lb1 / rhoB4625_R9 ^ k) / T0 =
              (c1 * (((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k) +
               c2 * (((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k / rhoB4625_R9 ^ k)) * (rhoB4625_R9 ^ Lb1 / T0) := by ring
          have htarget : term0 * (1 / 2 : ℝ) ^ k = (c1 * (1 / 2 : ℝ) ^ k + c2 * (1 / 2 : ℝ) ^ k) * (rhoB4625_R9 ^ Lb1 / T0) := by
            dsimp only [term0, c1, c2]; ring
          rw [show (c1 * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k) =
            ((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * ((2 : ℝ) ^ (-(21 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(21 / 8 : ℝ))) ^ k) *
            (2 : ℝ) ^ (-(cong : Int)) by dsimp only [c1]; ring] at hstep
          rw [show (c2 * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k) =
            ((13 / 24 : ℝ) * 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
            ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * ((2 : ℝ) ^ (-(29 * (h1 : ℝ) / 8)) * ((2 : ℝ) ^ (-(29 / 8 : ℝ))) ^ k)
            by dsimp only [c2]; ring] at hstep
          rw [hstep, htarget]
          exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hr21 hc1) (mul_le_mul_of_nonneg_left hr29 hc2)) (by positivity)
      have hsum := hbi.trans (Finset.sum_le_sum hper)
      rw [← Finset.mul_sum] at hsum
      have hg := geom_sum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (Lb1 + 1)
      have h2eq : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
      rw [h2eq] at hg
      exact (hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))).trans_eq (by ring)

/-- Harmonic geometric sum over congruence index `cong = c0 + k` (`c0 = 49`) with `3 ≤ c0`, `Lb ≥ 0`, both E and O. -/
private theorem harm_cong_tail_49_bound (n : Nat) (jOf : Nat → Nat) (S_E S_O : Nat → Finset Nat)
    (hj : ∀ k < n, 1 ≤ jOf k)
    (hSE : ∀ k < n, ∀ x ∈ S_E k,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      8 * ((SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p ∧
      (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u <
        (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      2 ^ (49 + k) ∣ (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hSO : ∀ k < n, ∀ x ∈ S_O k,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      8 * ((SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ 3 * ECDSAAdd.p ∧
      (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
      (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u ≠
        (SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (2 ^ (49 + k) : Int) ∣ (((SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                              ((SkywalkNat.step^[jOf k] (SkywalkNat.init x ECDSAAdd.p)).v : Int))) :
    ((((Finset.range n).biUnion S_E ∪ (Finset.range n).biUnion S_O).card : ℝ)) ≤
      (2 : ℝ) ^ 256 *
        (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * (80 : ℝ) * (2 : ℝ) ^ (-(48 : Int)) +
         (63 / 32 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ (-(48 : Int))) := by
  have hcard : ((((Finset.range n).biUnion S_E ∪ (Finset.range n).biUnion S_O).card : ℝ)) ≤
      ∑ k ∈ Finset.range n, (((S_E k).card : ℝ) + ((S_O k).card : ℝ)) := by
    have h1 := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_biUnion_le (s := Finset.range n) (t := S_E))
                      (Finset.card_biUnion_le (s := Finset.range n) (t := S_O)))
    rw [← Finset.sum_add_distrib] at h1; exact_mod_cast h1
  have hper' : ∀ k ∈ Finset.range n,
      (((S_E k).card : ℝ) + ((S_O k).card : ℝ)) ≤
        (2 : ℝ) ^ 256 * ((((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * (80 : ℝ) + (63 / 32 : ℝ) * (3 : ℝ)) *
          (2 : ℝ) ^ (-(49 : Int))) * (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h16_of_8 : ∀ u v : Nat, inBal u v → 8 * (u * v) ≤ 3 * ECDSAAdd.p → 2 ^ 0 * 16 * (u + v) ^ 2 ≤ 27 * ECDSAAdd.p := by
      intro u v hb h8
      have hsq := bal_sq_le_mul hb
      calc 2 ^ 0 * 16 * (u + v) ^ 2 = 8 * (2 * (u + v) ^ 2) := by ring
        _ ≤ 8 * (9 * (u * v)) := Nat.mul_le_mul_left 8 hsq
        _ = 9 * (8 * (u * v)) := by ring
        _ ≤ 9 * (3 * ECDSAAdd.p) := Nat.mul_le_mul_left 9 h8
        _ = 27 * ECDSAAdd.p := by ring
    have hbE := bal_harm_bound_E (jOf k) 0 (49 + k) 3 2 (49 + k) (hj k hk') (by decide) (by decide) (by omega) (S_E k) (fun x hx => by
      have hf := hSE k hk' x hx
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, h16_of_8 _ _ hf.2.2.2.1 hf.2.2.2.2.1,
             hf.2.2.2.2.2.1, hf.2.2.2.2.2.2, bal_E_cong_floor hf.2.2.2.1 hf.2.2.1 hf.2.2.2.2.2.2⟩)
    have hbO := bal_harm_bound_O (jOf k) 0 (49 + k + 1) 3 2 (49 + k) (hj k hk') (by decide) (by decide) (by omega) (S_O k) (fun x hx => by
      have hf := hSO k hk' x hx
      exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, h16_of_8 _ _ hf.2.2.2.1 hf.2.2.2.2.1,
             hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2, bal_O_cong_floor hf.2.2.2.1 hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2⟩)
    have hpowE : (2 : ℝ) ^ (-((49 + k : Nat) : Int)) = (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k := by
      rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num)]
      congr 1; rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    have hpowR1 : (2 : ℝ) ^ ((1 : Int) - ((49 + k : Nat) : Int)) = (2 : ℝ) * (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k := by
      have h1 : (1 : Int) - ((49 + k : Nat) : Int) = 1 + (-(49 : Int) + -((k : Nat) : Int)) := by push_cast; omega
      rw [h1, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one]
      rw [show (2 : ℝ) ^ (-((k : Nat) : Int)) = (1 / 2 : ℝ) ^ k by rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]]; ring
    have hpowR2 : (2 : ℝ) ^ ((1 : Int) - ((49 + k + 1 : Nat) : Int)) = (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k := by
      have h1 : (1 : Int) - ((49 + k + 1 : Nat) : Int) = -(49 : Int) + -((k : Nat) : Int) := by push_cast; omega
      rw [h1, zpow_add₀ (by norm_num)]
      congr 1; rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    have hE_le : ((S_E k).card : ℝ) ≤ (2 : ℝ) ^ 256 * ((319 / 1280 : ℝ) * (80 : ℝ) + (63 / 32 : ℝ) * (2 : ℝ)) *
        (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k := by
      dsimp only at hbE; split_ifs at hbE
      · simp only [mul_zero] at hbE; exact hbE.trans (by positivity)
      · omega
      · simp only [mul_zero] at hbE; exact hbE.trans (by positivity)
      · have hno : ((129 - 0 / 2 - (49 + k) : Nat) : ℝ) ≤ 80 := by exact_mod_cast (show 129 - 0 / 2 - (49 + k) ≤ 80 by omega)
        rw [hpowE, hpowR1] at hbE
        refine hbE.trans ?_
        have h1 : (319 / 1280 : ℝ) * ((129 - 0 / 2 - (49 + k) : Nat) : ℝ) * ((2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k) ≤
            (319 / 1280 : ℝ) * 80 * ((2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hno (by norm_num)) (by positivity)
        have h2 := add_le_add h1 (le_refl ((63 / 32 : ℝ) * (2 * (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k)))
        exact (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)).trans_eq (by ring)
    have hO_le : ((S_O k).card : ℝ) ≤ (2 : ℝ) ^ 256 * ((319 / 640 : ℝ) * (80 : ℝ) + (63 / 32 : ℝ)) *
        (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k := by
      dsimp only at hbO; split_ifs at hbO
      · simp only [mul_zero] at hbO; exact hbO.trans (by positivity)
      · omega
      · simp only [mul_zero] at hbO; exact hbO.trans (by positivity)
      · have hno : ((129 - 0 / 2 - (49 + k + 1) : Nat) : ℝ) ≤ 80 := by exact_mod_cast (show 129 - 0 / 2 - (49 + k + 1) ≤ 80 by omega)
        rw [hpowE, hpowR2] at hbO
        refine hbO.trans ?_
        have h1 : (319 / 640 : ℝ) * ((129 - 0 / 2 - (49 + k + 1) : Nat) : ℝ) * ((2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k) ≤
            (319 / 640 : ℝ) * 80 * ((2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hno (by norm_num)) (by positivity)
        have h2 := add_le_add h1 (le_refl ((63 / 32 : ℝ) * ((2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k)))
        exact (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)).trans_eq (by ring)
    linarith [show (2 : ℝ) ^ 256 * ((319 / 1280 : ℝ) * (80 : ℝ) + (63 / 32 : ℝ) * (2 : ℝ)) * (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k +
        (2 : ℝ) ^ 256 * ((319 / 640 : ℝ) * (80 : ℝ) + (63 / 32 : ℝ)) * (2 : ℝ) ^ (-(49 : Int)) * (1 / 2 : ℝ) ^ k =
        (2 : ℝ) ^ 256 * ((((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * (80 : ℝ) + (63 / 32 : ℝ) * (3 : ℝ)) * (2 : ℝ) ^ (-(49 : Int))) * (1 / 2 : ℝ) ^ k by ring]
  have hsum := hcard.trans (Finset.sum_le_sum hper')
  rw [← Finset.mul_sum] at hsum
  have hg := geom_sum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) n
  have h2eq : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [h2eq] at hg
  have h2_49 : (2 : ℝ) * (2 : ℝ) ^ (-(49 : Int)) = (2 : ℝ) ^ (-(48 : Int)) := by
    rw [show (-(48 : Int)) = 1 + (-(49 : Int)) by decide, zpow_add₀ (by norm_num), zpow_one]
  have hm := hsum.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have h4ge3 : ((2 : ℝ) ^ 256 * ((((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * 80 + (63 / 32 : ℝ) * 3) * (2 : ℝ) ^ (-(49 : Int)))) * 2 ≤
      (2 : ℝ) ^ 256 * (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * 80 * (2 : ℝ) ^ (-(48 : Int)) +
        (63 / 32 : ℝ) * 4 * (2 : ℝ) ^ (-(48 : Int))) := by
    have heq1 : ((2 : ℝ) ^ 256 * ((((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * 80 + (63 / 32 : ℝ) * 3) * (2 : ℝ) ^ (-(49 : Int)))) * 2 =
        (2 : ℝ) ^ 256 * (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * 80 * ((2 : ℝ) * (2 : ℝ) ^ (-(49 : Int))) +
          (63 / 32 : ℝ) * 3 * ((2 : ℝ) * (2 : ℝ) ^ (-(49 : Int)))) := by ring
    rw [heq1, h2_49]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 256 * (2 : ℝ) ^ (-(48 : Int)) := by positivity
    nlinarith [show (63 / 32 : ℝ) * 3 ≤ (63 / 32 : ℝ) * 4 by norm_num]
  exact hm.trans h4ge3

/-- Unified `R2_small` range bound over `s ∈ [s_lo .. s_hi]` (both E and O, `Lb = 0`, `cong = s + 1`). -/
private theorem r2_small_range_bound (j0 hE s_lo s_hi : Nat) (hlo : s_lo ≤ s_hi) (hj0 : s_hi + 1 ≤ j0)
    (S_E S_O : Nat → Finset Nat)
    (hSE : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_E s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p ∧
      (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u <
        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      2 ^ (s + 1) ∣ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ hE ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
               (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v)
    (hSO : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_O s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧
      0 < (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p ∧
      (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
      (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                             ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) ∧
      2 ^ hE ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
               (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) :
    ((((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card : ℝ)) ≤
      (2 : ℝ) ^ 256 *
        (if 129 ≤ hE then 0
         else if hE < 3 then 1
         else
           ((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-(s_lo : Int)) +
           (63 / 32 : ℝ) * ((2 * (s_hi - s_lo + 1) : Nat) : ℝ) * (2 : ℝ) ^ ((1 : Int) - (hE : Int))) := by
  have h16_of_4 : ∀ u v : Nat, inBal u v → 4 * (u * v) ≤ ECDSAAdd.p → 2 ^ 0 * 16 * (u + v) ^ 2 ≤ 27 * ECDSAAdd.p := by
    intro u v hb h4
    have hsq := bal_sq_le_mul hb
    have h18 : 2 ^ 0 * 16 * (u + v) ^ 2 ≤ 18 * ECDSAAdd.p := by
      calc 2 ^ 0 * 16 * (u + v) ^ 2 = 8 * (2 * (u + v) ^ 2) := by ring
        _ ≤ 8 * (9 * (u * v)) := Nat.mul_le_mul_left 8 hsq
        _ = 18 * (4 * (u * v)) := by ring
        _ ≤ 18 * ECDSAAdd.p := Nat.mul_le_mul_left 18 h4
    omega
  split_ifs with h129 hh3
  · rw [mul_zero]
    have h0 : (Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      rcases Finset.mem_union.mp hx with hE' | hO'
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hE'
        have hf := hSE s hs x hxs
        have hlt := bal_lt_hi_oct (h16_of_4 _ _ hf.2.2.2.1 hf.2.2.2.2.1)
        have h2le : 2 ^ 129 ≤ 2 ^ hE := Nat.pow_le_pow_right (by decide) h129
        have := hf.2.2.2.2.2.2.2; omega
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hO'
        have hf := hSO s hs x hxs
        have hlt := bal_lt_hi_oct (h16_of_4 _ _ hf.2.2.2.1 hf.2.2.2.2.1)
        have h2le : 2 ^ 129 ≤ 2 ^ hE := Nat.pow_le_pow_right (by decide) h129
        have := hf.2.2.2.2.2.2.2; omega
    rw [h0, Finset.card_empty, Nat.cast_zero]
  · rw [mul_one]
    exact card_le_two_pow_256 _ (fun x hx => by
      rcases Finset.mem_union.mp hx with hE' | hO'
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hE'; exact (hSE s hs x hxs).1
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hO'; exact (hSO s hs x hxs).1)
  · set n := s_hi - s_lo + 1
    have hcov : (Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O ⊆
        (Finset.range n).biUnion (fun k => S_E (s_lo + k) ∪ S_O (s_lo + k)) := by
      intro x hx; rcases Finset.mem_union.mp hx with hE' | hO'
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hE'; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
        refine Finset.mem_biUnion.mpr ⟨s - s_lo, Finset.mem_range.mpr (by omega), Finset.mem_union_left _ ?_⟩
        rwa [show s_lo + (s - s_lo) = s by omega]
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hO'; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
        refine Finset.mem_biUnion.mpr ⟨s - s_lo, Finset.mem_range.mpr (by omega), Finset.mem_union_right _ ?_⟩
        rwa [show s_lo + (s - s_lo) = s by omega]
    have hcard : ((((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card : ℝ)) ≤
        ∑ k ∈ Finset.range n, (((S_E (s_lo + k)).card : ℝ) + ((S_O (s_lo + k)).card : ℝ)) := by
      have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have h2 := h1.trans (Finset.sum_le_sum (fun k _ => Finset.card_union_le (S_E (s_lo + k)) (S_O (s_lo + k))))
      exact_mod_cast h2
    have hper : ∀ k ∈ Finset.range n,
        (((S_E (s_lo + k)).card : ℝ) + ((S_O (s_lo + k)).card : ℝ)) ≤
          ((2 : ℝ) ^ 256 * (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-((s_lo + 1 : Nat) : Int)))) * (1 / 2 : ℝ) ^ k +
          (2 : ℝ) ^ 256 * (2 * (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (hE : Int))) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hmem : s_lo + k ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hbE := bal_harm_bound_E (j0 - (s_lo + k)) 0 hE 1 1 (s_lo + k + 1) (by omega) (by decide) (by decide) (by omega) (S_E (s_lo + k)) (fun x hx => by
        have hf := hSE (s_lo + k) hmem x hx
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by have := hf.2.2.2.2.1; omega, h16_of_4 _ _ hf.2.2.2.1 hf.2.2.2.2.1,
               hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, by simpa only [one_mul] using hf.2.2.2.2.2.2.2⟩)
      have hbO := bal_harm_bound_O (j0 - (s_lo + k)) 0 hE 1 1 (s_lo + k + 1) (by omega) (by decide) (by decide) (by omega) (S_O (s_lo + k)) (fun x hx => by
        have hf := hSO (s_lo + k) hmem x hx
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, by have := hf.2.2.2.2.1; omega, h16_of_4 _ _ hf.2.2.2.1 hf.2.2.2.2.1,
               hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, by simpa only [one_mul] using hf.2.2.2.2.2.2.2⟩)
      have hpow : (2 : ℝ) ^ (-((s_lo + k + 1 : Nat) : Int)) = (2 : ℝ) ^ (-((s_lo + 1 : Nat) : Int)) * (1 / 2 : ℝ) ^ k := by
        rw [show s_lo + k + 1 = (s_lo + 1) + k by omega, Nat.cast_add, neg_add, zpow_add₀ (by norm_num)]
        congr 1; rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
      have hE_le : ((S_E (s_lo + k)).card : ℝ) ≤ (2 : ℝ) ^ 256 *
          ((319 / 1280 : ℝ) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-((s_lo + 1 : Nat) : Int)) * (1 / 2 : ℝ) ^ k +
           (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (hE : Int))) := by
        dsimp only at hbE
        rw [if_neg hh3, if_neg (by omega : ¬ (129 - 0 / 2 ≤ hE))] at hbE
        split_ifs at hbE
        · simp only [mul_zero] at hbE; exact hbE.trans (by positivity)
        · rw [hpow] at hbE; exact hbE.trans_eq (by ring)
      have hO_le : ((S_O (s_lo + k)).card : ℝ) ≤ (2 : ℝ) ^ 256 *
          ((319 / 640 : ℝ) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-((s_lo + 1 : Nat) : Int)) * (1 / 2 : ℝ) ^ k +
           (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (hE : Int))) := by
        dsimp only at hbO
        rw [if_neg hh3, if_neg (by omega : ¬ (129 - 0 / 2 ≤ hE))] at hbO
        split_ifs at hbO
        · simp only [mul_zero] at hbO; exact hbO.trans (by positivity)
        · rw [hpow] at hbO; exact hbO.trans_eq (by ring)
      linarith
    have hsum := hcard.trans (Finset.sum_le_sum hper)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hg := geom_sum_le_inv (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) n
    have h2eq : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
    rw [h2eq] at hg
    have h2s : (2 : ℝ) * (2 : ℝ) ^ (-((s_lo + 1 : Nat) : Int)) = (2 : ℝ) ^ (-(s_lo : Int)) := by
      rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_one]; ring
    have hm1 := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256 * (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-((s_lo + 1 : Nat) : Int))))
    have hrew1 : ((2 : ℝ) ^ 256 * (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-((s_lo + 1 : Nat) : Int)))) * 2 =
        (2 : ℝ) ^ 256 * (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-(s_lo : Int))) := by
      rw [← h2s]; ring
    have hrew2 : (n : ℝ) * ((2 : ℝ) ^ 256 * (2 * (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (hE : Int)))) =
        (2 : ℝ) ^ 256 * ((63 / 32 : ℝ) * ((2 * (s_hi - s_lo + 1) : Nat) : ℝ) * (2 : ℝ) ^ ((1 : Int) - (hE : Int))) := by
      dsimp only [n]; push_cast; ring
    linarith [mul_add ((2 : ℝ) ^ 256) (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * ((129 - hE : Nat) : ℝ) * (2 : ℝ) ^ (-(s_lo : Int)))
      ((63 / 32 : ℝ) * ((2 * (s_hi - s_lo + 1) : Nat) : ℝ) * (2 : ℝ) ^ ((1 : Int) - (hE : Int)))]

/-- Pure-forward `R2_big` geometric sum over `s ∈ [s_lo .. s_hi]` with fixed `S_big` (`j = j0 - s`, `j_lo = j0 - s_hi`). -/
private theorem r2_big_fwd_geom_lo_375 (m j0 s_lo s_hi r_pre sb_h : Nat) (is_O use_43 : Bool)
    (hlo : s_lo ≤ s_hi) (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m)
    (sufOf : Nat → List (List StepKind))
    (hsuf_len : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ suf ∈ sufOf s, suf.length = 1 + m - (j0 - s))
    (hsuf_card : ∀ s ∈ Finset.Icc s_lo s_hi, (sufOf s).length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S_s : Nat → Finset Nat)
    (hSs : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_s s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (if use_43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ sb_h ≤
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s) :
    ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ (2 : ℝ) ^ 256 *
      (((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
        rhoF375_R8 ^ (j0 - s_hi - 1) * (2 : ℝ) ^ (-((30 * sb_h : Nat) : ℝ) / 8) *
        (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
        (if use_43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1) * (100000 / 53947 : ℝ)) := by
  set S_big : ℝ := (if use_43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ sb_h
  have hSbig_pos : 0 < S_big := by dsimp only [S_big]; split_ifs <;> positivity
  have hSbig_pow : S_big ^ (-(15 / 4 : ℝ)) = (if use_43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1) * (2 : ℝ) ^ (-((30 * sb_h : Nat) : ℝ) / 8) := by
    dsimp only [S_big]
    rw [Real.mul_rpow (by split_ifs <;> positivity) (by positivity)]
    congr 1
    · split_ifs
      · rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), show (4 / 3 : ℝ)⁻¹ = 3 / 4 by norm_num]; norm_num
      · rw [Real.one_rpow]
    · rw [← Real.rpow_natCast (2 : ℝ) sb_h, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hlen_pow : ∀ s ∈ Finset.Icc s_lo s_hi, ((sufOf s).length : ℝ) * (2 : ℝ) ^ 704 =
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) := by
    intro s hs; rw [hsuf_card s hs, zpow_natCast]
    cases is_O <;> (simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_zero, one_mul, pow_add]; ring)
  set n := s_hi - s_lo + 1
  have hcov : (Finset.Icc s_lo s_hi).biUnion S_s ⊆ (Finset.range n).biUnion (fun k => S_s (s_hi - k)) := by
    intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
    refine Finset.mem_biUnion.mpr ⟨s_hi - s, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show s_hi - (s_hi - s) = s by omega]
  have hcard : ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ ∑ k ∈ Finset.range n, ((S_s (s_hi - k)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  set base := (2 : ℝ) ^ 256 * (((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
      rhoF375_R8 ^ (j0 - s_hi - 1) * (2 : ℝ) ^ (-((30 * sb_h : Nat) : ℝ) / 8) *
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
      (if use_43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1))
  have hbase_nn : 0 ≤ base := by dsimp only [base]; unfold rhoF375_R8; split_ifs <;> positivity
  have hper : ∀ k ∈ Finset.range n, ((S_s (s_hi - k)).card : ℝ) ≤ base * rhoF375_R8 ^ k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hmem : s_hi - k ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb := r2_big_fwd_375_bound m (j0 - (s_hi - k)) (by omega) (by omega) (sufOf (s_hi - k))
      (hsuf_len _ hmem) S_big hSbig_pos (S_s (s_hi - k)) (hSs _ hmem)
    have hexp : j0 - (s_hi - k) - 1 = (j0 - s_hi - 1) + k := by omega
    rw [hexp, pow_add, hSbig_pow] at hb
    refine hb.trans_eq ?_
    have hlp := hlen_pow _ hmem
    dsimp only [base]
    calc (2 : ℝ) ^ 256 *
          (((sufOf (s_hi - k)).length : ℝ) * ((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
            (2 : ℝ) ^ 704 * (rhoF375_R8 ^ (j0 - s_hi - 1) * rhoF375_R8 ^ k) *
            ((if use_43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1) * (2 : ℝ) ^ (-((30 * sb_h : Nat) : ℝ) / 8)))
        = (2 : ℝ) ^ 256 * (((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
            rhoF375_R8 ^ (j0 - s_hi - 1) * (2 : ℝ) ^ (-((30 * sb_h : Nat) : ℝ) / 8) *
            (((sufOf (s_hi - k)).length : ℝ) * (2 : ℝ) ^ 704) *
            (if use_43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1)) * rhoF375_R8 ^ k := by ring
      _ = _ := by rw [hlp]
  have hsum := hcard.trans (Finset.sum_le_sum hper)
  rw [← Finset.mul_sum] at hsum
  have hg := geom_sum_le_inv (r := rhoF375_R8) (by unfold rhoF375_R8; norm_num) (by unfold rhoF375_R8; norm_num) n
  have h1r : (1 : ℝ) / (1 - rhoF375_R8) = 100000 / 53947 := by unfold rhoF375_R8; norm_num
  rw [h1r] at hg
  exact (hsum.trans (mul_le_mul_of_nonneg_left hg hbase_nn)).trans_eq (by dsimp only [base]; ring)

private theorem r2_big_fwd_geom_lo_2125 (m j0 s_lo s_hi r_pre sb_h : Nat) (is_O use_43 : Bool)
    (hlo : s_lo ≤ s_hi) (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m)
    (sufOf : Nat → List (List StepKind))
    (hsuf_len : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ suf ∈ sufOf s, suf.length = 1 + m - (j0 - s))
    (hsuf_card : ∀ s ∈ Finset.Icc s_lo s_hi, (sufOf s).length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S_s : Nat → Finset Nat)
    (hSs : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_s s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (if use_43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ sb_h ≤
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s) :
    ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ (2 : ℝ) ^ 256 *
      (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
        rhoF2125_R8 ^ (j0 - s_hi - 1) * (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) *
        (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
        (if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) * (100000 / 5597 : ℝ)) := by
  set S_big : ℝ := (if use_43 then (4 / 3 : ℝ) else 1) * (2 : ℝ) ^ sb_h
  have hSbig_pos : 0 < S_big := by dsimp only [S_big]; split_ifs <;> positivity
  have hSbig_pow : S_big ^ (-(17 / 8 : ℝ)) = (if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) * (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) := by
    dsimp only [S_big]
    rw [Real.mul_rpow (by split_ifs <;> positivity) (by positivity)]
    congr 1
    · split_ifs
      · rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), show (4 / 3 : ℝ)⁻¹ = 3 / 4 by norm_num]
      · rw [Real.one_rpow]
    · rw [← Real.rpow_natCast (2 : ℝ) sb_h, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hlen_pow : ∀ s ∈ Finset.Icc s_lo s_hi, ((sufOf s).length : ℝ) * (2 : ℝ) ^ 288 =
      (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) := by
    intro s hs; rw [hsuf_card s hs, zpow_natCast]
    cases is_O <;> (simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_zero, one_mul, pow_add]; ring)
  set n := s_hi - s_lo + 1
  have hcov : (Finset.Icc s_lo s_hi).biUnion S_s ⊆ (Finset.range n).biUnion (fun k => S_s (s_hi - k)) := by
    intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
    refine Finset.mem_biUnion.mpr ⟨s_hi - s, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show s_hi - (s_hi - s) = s by omega]
  have hcard : ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ ∑ k ∈ Finset.range n, ((S_s (s_hi - k)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  set base := (2 : ℝ) ^ 256 * (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
      rhoF2125_R8 ^ (j0 - s_hi - 1) * (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) *
      (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
      (if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1))
  have hbase_nn : 0 ≤ base := by dsimp only [base]; unfold rhoF2125_R8; split_ifs <;> positivity
  have hper : ∀ k ∈ Finset.range n, ((S_s (s_hi - k)).card : ℝ) ≤ base * rhoF2125_R8 ^ k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hmem : s_hi - k ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb := r2_big_fwd_2125_bound m (j0 - (s_hi - k)) (by omega) (by omega) (sufOf (s_hi - k))
      (hsuf_len _ hmem) S_big hSbig_pos (S_s (s_hi - k)) (hSs _ hmem)
    have hexp : j0 - (s_hi - k) - 1 = (j0 - s_hi - 1) + k := by omega
    rw [hexp, pow_add, hSbig_pow] at hb
    refine hb.trans_eq ?_
    have hlp := hlen_pow _ hmem
    dsimp only [base]
    calc (2 : ℝ) ^ 256 *
          (((sufOf (s_hi - k)).length : ℝ) * ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
            (2 : ℝ) ^ 288 * (rhoF2125_R8 ^ (j0 - s_hi - 1) * rhoF2125_R8 ^ k) *
            ((if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) * (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8)))
        = (2 : ℝ) ^ 256 * (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
            rhoF2125_R8 ^ (j0 - s_hi - 1) * (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) *
            (((sufOf (s_hi - k)).length : ℝ) * (2 : ℝ) ^ 288) *
            (if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1)) * rhoF2125_R8 ^ k := by ring
      _ = _ := by rw [hlp]
  have hsum := hcard.trans (Finset.sum_le_sum hper)
  rw [← Finset.mul_sum] at hsum
  have hg := geom_sum_le_inv (r := rhoF2125_R8) (by unfold rhoF2125_R8; norm_num) (by unfold rhoF2125_R8; norm_num) n
  have h1r : (1 : ℝ) / (1 - rhoF2125_R8) = 100000 / 5597 := by unfold rhoF2125_R8; norm_num
  rw [h1r] at hg
  exact (hsum.trans (mul_le_mul_of_nonneg_left hg hbase_nn)).trans_eq (by dsimp only [base]; ring)

/-- Pure-forward `R2_big` high-`s` geometric collapse (`S_big = 2^(s+1)`, `j = j0 - s`, ratio `< 1/4`, geom `4/3`). -/
private theorem r2_big_fwd_geom_hi_375 (m j0 s_lo s_hi r_pre : Nat) (is_O : Bool)
    (hlo : s_lo ≤ s_hi) (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m)
    (sufOf : Nat → List (List StepKind))
    (hsuf_len : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ suf ∈ sufOf s, suf.length = 1 + m - (j0 - s))
    (hsuf_card : ∀ s ∈ Finset.Icc s_lo s_hi, (sufOf s).length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S_s : Nat → Finset Nat)
    (hSs : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_s s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (2 : ℝ) ^ (s + 1) ≤
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s) :
    ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ (2 : ℝ) ^ 256 *
      (((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
        rhoF375_R8 ^ (j0 - s_lo - 1) * (2 : ℝ) ^ (-((30 * (s_lo + 1) : Nat) : ℝ) / 8) *
        (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) * (4 / 3 : ℝ)) := by
  have hrat : (2 : ℝ) ^ (-(15 / 4 : ℝ)) / rhoF375_R8 ≤ 1 / 4 := by
    have h4 : ((2 : ℝ) ^ (-(15 / 4 : ℝ)) / rhoF375_R8) ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by
      rw [div_pow, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num),
          show -(15 / 4 : ℝ) * (4 : Nat) = -((15 : Nat) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      unfold rhoF375_R8; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h4
  have hlen_pow : ∀ s ∈ Finset.Icc s_lo s_hi, ((sufOf s).length : ℝ) * (2 : ℝ) ^ 704 =
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) := by
    intro s hs; rw [hsuf_card s hs, zpow_natCast]
    cases is_O <;> (simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_zero, one_mul, pow_add]; ring)
  set n := s_hi - s_lo + 1
  have hcov : (Finset.Icc s_lo s_hi).biUnion S_s ⊆ (Finset.range n).biUnion (fun k => S_s (s_lo + k)) := by
    intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
    refine Finset.mem_biUnion.mpr ⟨s - s_lo, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show s_lo + (s - s_lo) = s by omega]
  have hcard : ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ ∑ k ∈ Finset.range n, ((S_s (s_lo + k)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  set base := (2 : ℝ) ^ 256 * (((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
      rhoF375_R8 ^ (j0 - s_lo - 1) * (2 : ℝ) ^ (-((30 * (s_lo + 1) : Nat) : ℝ) / 8) *
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int))
  have hbase_nn : 0 ≤ base := by dsimp only [base]; unfold rhoF375_R8; positivity
  have hrf_pos : (0 : ℝ) < rhoF375_R8 := by unfold rhoF375_R8; norm_num
  have hper : ∀ k ∈ Finset.range n, ((S_s (s_lo + k)).card : ℝ) ≤ base * (1 / 4 : ℝ) ^ k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hmem : s_lo + k ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb := r2_big_fwd_375_bound m (j0 - (s_lo + k)) (by omega) (by omega) (sufOf (s_lo + k))
      (hsuf_len _ hmem) ((2 : ℝ) ^ (s_lo + k + 1)) (by positivity) (S_s (s_lo + k)) (hSs _ hmem)
    have hrf_eq : rhoF375_R8 ^ (j0 - (s_lo + k) - 1) = rhoF375_R8 ^ (j0 - s_lo - 1) / rhoF375_R8 ^ k := by
      rw [eq_div_iff (pow_pos hrf_pos k).ne', ← pow_add, show j0 - (s_lo + k) - 1 + k = j0 - s_lo - 1 by omega]
    have hpow_eq : ((2 : ℝ) ^ (s_lo + k + 1)) ^ (-(15 / 4 : ℝ)) =
        (2 : ℝ) ^ (-((30 * (s_lo + 1) : Nat) : ℝ) / 8) * ((2 : ℝ) ^ (-(15 / 4 : ℝ))) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) (s_lo + k + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hlp := hlen_pow _ hmem
    have hpow4 : ((2 : ℝ) ^ (-(15 / 4 : ℝ))) ^ k / rhoF375_R8 ^ k ≤ (1 / 4 : ℝ) ^ k := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hrat k
    rw [hrf_eq, hpow_eq] at hb
    refine hb.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hpow4 hbase_nn))
    dsimp only [base]
    calc (2 : ℝ) ^ 256 *
          (((sufOf (s_lo + k)).length : ℝ) * ((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
            (2 : ℝ) ^ 704 * (rhoF375_R8 ^ (j0 - s_lo - 1) / rhoF375_R8 ^ k) *
            ((2 : ℝ) ^ (-((30 * (s_lo + 1) : Nat) : ℝ) / 8) * ((2 : ℝ) ^ (-(15 / 4 : ℝ))) ^ k))
        = (2 : ℝ) ^ 256 * (((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
            rhoF375_R8 ^ (j0 - s_lo - 1) * (2 : ℝ) ^ (-((30 * (s_lo + 1) : Nat) : ℝ) / 8) *
            (((sufOf (s_lo + k)).length : ℝ) * (2 : ℝ) ^ 704)) *
            (((2 : ℝ) ^ (-(15 / 4 : ℝ))) ^ k / rhoF375_R8 ^ k) := by ring
      _ = _ := by rw [hlp]
  have hsum := hcard.trans (Finset.sum_le_sum hper)
  rw [← Finset.mul_sum] at hsum
  have hg := geom_sum_le_inv (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) n
  have h43 : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  rw [h43] at hg
  exact (hsum.trans (mul_le_mul_of_nonneg_left hg hbase_nn)).trans_eq (by dsimp only [base]; ring)

private theorem r2_big_fwd_geom_hi_2125 (m j0 s_lo s_hi r_pre : Nat) (is_O : Bool)
    (hlo : s_lo ≤ s_hi) (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m)
    (sufOf : Nat → List (List StepKind))
    (hsuf_len : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ suf ∈ sufOf s, suf.length = 1 + m - (j0 - s))
    (hsuf_card : ∀ s ∈ Finset.Icc s_lo s_hi, (sufOf s).length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S_s : Nat → Finset Nat)
    (hSs : ∀ s ∈ Finset.Icc s_lo s_hi, ∀ x ∈ S_s s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      (2 : ℝ) ^ (s + 1) ≤
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) +
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s) :
    ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ (2 : ℝ) ^ 256 *
      (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
        rhoF2125_R8 ^ (j0 - s_lo - 1) * (2 : ℝ) ^ (-((17 * (s_lo + 1) : Nat) : ℝ) / 8) *
        (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) * (4 / 3 : ℝ)) := by
  have hrat : (2 : ℝ) ^ (-(17 / 8 : ℝ)) / rhoF2125_R8 ≤ 1 / 4 := by
    have h8 : ((2 : ℝ) ^ (-(17 / 8 : ℝ)) / rhoF2125_R8) ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := by
      rw [div_pow, ← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num),
          show -(17 / 8 : ℝ) * (8 : Nat) = -((17 : Nat) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      unfold rhoF2125_R8; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) h8
  have hlen_pow : ∀ s ∈ Finset.Icc s_lo s_hi, ((sufOf s).length : ℝ) * (2 : ℝ) ^ 288 =
      (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) := by
    intro s hs; rw [hsuf_card s hs, zpow_natCast]
    cases is_O <;> (simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_zero, one_mul, pow_add]; ring)
  set n := s_hi - s_lo + 1
  have hcov : (Finset.Icc s_lo s_hi).biUnion S_s ⊆ (Finset.range n).biUnion (fun k => S_s (s_lo + k)) := by
    intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
    refine Finset.mem_biUnion.mpr ⟨s - s_lo, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show s_lo + (s - s_lo) = s by omega]
  have hcard : ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ ∑ k ∈ Finset.range n, ((S_s (s_lo + k)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  set base := (2 : ℝ) ^ 256 * (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
      rhoF2125_R8 ^ (j0 - s_lo - 1) * (2 : ℝ) ^ (-((17 * (s_lo + 1) : Nat) : ℝ) / 8) *
      (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int))
  have hbase_nn : 0 ≤ base := by dsimp only [base]; unfold rhoF2125_R8; positivity
  have hrf_pos : (0 : ℝ) < rhoF2125_R8 := by unfold rhoF2125_R8; norm_num
  have hper : ∀ k ∈ Finset.range n, ((S_s (s_lo + k)).card : ℝ) ≤ base * (1 / 4 : ℝ) ^ k := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hmem : s_lo + k ∈ Finset.Icc s_lo s_hi := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hb := r2_big_fwd_2125_bound m (j0 - (s_lo + k)) (by omega) (by omega) (sufOf (s_lo + k))
      (hsuf_len _ hmem) ((2 : ℝ) ^ (s_lo + k + 1)) (by positivity) (S_s (s_lo + k)) (hSs _ hmem)
    have hrf_eq : rhoF2125_R8 ^ (j0 - (s_lo + k) - 1) = rhoF2125_R8 ^ (j0 - s_lo - 1) / rhoF2125_R8 ^ k := by
      rw [eq_div_iff (pow_pos hrf_pos k).ne', ← pow_add, show j0 - (s_lo + k) - 1 + k = j0 - s_lo - 1 by omega]
    have hpow_eq : ((2 : ℝ) ^ (s_lo + k + 1)) ^ (-(17 / 8 : ℝ)) =
        (2 : ℝ) ^ (-((17 * (s_lo + 1) : Nat) : ℝ) / 8) * ((2 : ℝ) ^ (-(17 / 8 : ℝ))) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) (s_lo + k + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hlp := hlen_pow _ hmem
    have hpow4 : ((2 : ℝ) ^ (-(17 / 8 : ℝ))) ^ k / rhoF2125_R8 ^ k ≤ (1 / 4 : ℝ) ^ k := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hrat k
    rw [hrf_eq, hpow_eq] at hb
    refine hb.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hpow4 hbase_nn))
    dsimp only [base]
    calc (2 : ℝ) ^ 256 *
          (((sufOf (s_lo + k)).length : ℝ) * ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
            (2 : ℝ) ^ 288 * (rhoF2125_R8 ^ (j0 - s_lo - 1) / rhoF2125_R8 ^ k) *
            ((2 : ℝ) ^ (-((17 * (s_lo + 1) : Nat) : ℝ) / 8) * ((2 : ℝ) ^ (-(17 / 8 : ℝ))) ^ k))
        = (2 : ℝ) ^ 256 * (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
            rhoF2125_R8 ^ (j0 - s_lo - 1) * (2 : ℝ) ^ (-((17 * (s_lo + 1) : Nat) : ℝ) / 8) *
            (((sufOf (s_lo + k)).length : ℝ) * (2 : ℝ) ^ 288)) *
            (((2 : ℝ) ^ (-(17 / 8 : ℝ))) ^ k / rhoF2125_R8 ^ k) := by ring
      _ = _ := by rw [hlp]
  have hsum := hcard.trans (Finset.sum_le_sum hper)
  rw [← Finset.mul_sum] at hsum
  have hg := geom_sum_le_inv (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) n
  have h43 : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  rw [h43] at hg
  exact (hsum.trans (mul_le_mul_of_nonneg_left hg hbase_nn)).trans_eq (by dsimp only [base]; ring)

/-- Single-`s` Dual-Tree `+1` bound on `R2_big` (`is_O = false` or `true`), valid for ANY `s_param > 0`. -/
private theorem r2_big_dt_single_bound (is_O : Bool) (m j r_pre sb_h cong : Nat)
    (hj1 : 1 ≤ j) (hjt : j ≤ 1 + m) (hsb : 12 ≤ sb_h) (hc : 1 ≤ cong) (hcs : cong ≤ sb_h)
    (sufList : List (List StepKind)) (hsuf_len : ∀ suf ∈ sufList, suf.length = 1 + m - j)
    (hsuf_card : sufList.length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      2 ^ sb_h ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                 (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - j) ∈ sufList ∧
      (if is_O then
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (2 ^ cong : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                             ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ cong ∣ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u))
    (s_param : ℝ) (hs : 0 < s_param) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j - 1) *
         (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)) * s_param ^ 10 +
       ((if is_O then
           if cong + 10 ≤ sb_h then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
           else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
         else
           if cong + 10 ≤ sb_h then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
           else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) *
         (2 : ℝ) ^ (-((5 * sb_h : Nat) : ℝ) / 8) * (2 : ℝ) ^ (-(256 : Int) - (cong : Int))) / s_param ^ 7) := by
  let S_le := S.filter (fun x =>
    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
    psiB4625_R9 ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ s_param ^ 7)
  let S_gt := S.filter (fun x =>
    s_param ^ 7 < ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
    ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
    psiB4625_R9 ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ))
  have hsplit : (S.card : ℝ) ≤ (S_le.card : ℝ) + (S_gt.card : ℝ) := by
    have hsub : S ⊆ S_le ∪ S_gt := by
      intro x hx
      by_cases h : ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
          ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
          psiB4625_R9 ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                      ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) ≤ s_param ^ 7
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, lt_of_not_ge h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := r2_big_dt_part1_bound m j hj1 hjt sufList hsuf_len s_param hs S_le (fun x hx => by
    have hf := hS x (Finset.mem_filter.mp hx).1
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2.2.2.1, (Finset.mem_filter.mp hx).2⟩)
  have h1' : (S_le.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j - 1) *
        (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)) * s_param ^ 10) := by
    refine h1.trans_eq ?_
    have hlp : (sufList.length : ℝ) * (2 : ℝ) ^ 704 = (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) := by
      rw [hsuf_card, zpow_natCast]
      cases is_O <;> (simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_zero, one_mul, pow_add]; ring)
    calc (2 : ℝ) ^ 256 * ((sufList.length : ℝ) * (1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * (2 : ℝ) ^ 704 * rhoF375_R8 ^ (j - 1) * s_param ^ 10)
        = (2 : ℝ) ^ 256 * ((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j - 1) * ((sufList.length : ℝ) * (2 : ℝ) ^ 704) * s_param ^ 10) := by ring
      _ = _ := by rw [hlp]
  have h256_pow : (2 : ℝ) ^ 256 * (2 : ℝ) ^ (-(256 : Int) - (cong : Int)) = (2 : ℝ) ^ (-(cong : Int)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), show (-(256 : Int)) = -((256 : Nat) : Int) from rfl,
        zpow_neg, zpow_natCast]; field_simp
  have h5_eq : -((5 * sb_h : Nat) : ℝ) / 8 = -(5 * (sb_h : ℝ) / 8) := by push_cast; ring
  have h2 : (S_gt.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      (((if is_O then
           if cong + 10 ≤ sb_h then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
           else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
         else
           if cong + 10 ≤ sb_h then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
           else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) *
        (2 : ℝ) ^ (-((5 * sb_h : Nat) : ℝ) / 8) * (2 : ℝ) ^ (-(256 : Int) - (cong : Int))) / s_param ^ 7) := by
    cases is_O
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let U := ((Finset.Icc (2 ^ sb_h) (2 ^ 256)).filter (fun s => s % 2 = 1)).biUnion (fun s =>
        ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u < s - u ∧ 2 ^ cong ∣ u)).image (fun u => (u, s - u)))
      have hfib := r2_big_dt_part2_fiber j hj1 (s_param ^ 7) (pow_pos hs 7) U S_gt (fun x hx => by
        have hf := hS x (Finset.mem_filter.mp hx).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j : 0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u :=
          iter_alive_of_u_ne_zero _ (by omega : j ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
        have hlt256 : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ≤ 2 ^ 256 :=
          (lt_trans (iter_sum_lt_p hx0 hxp hf.2.1 hj1) p_lt_256).le
        have hside := hf.2.2.2.2.2.2.2.2
        simp only [Bool.false_eq_true, ↓reduceIte] at hside
        have hvodd := (SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
        have hueven : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp ((dvd_pow_self 2 (by omega)).trans hside.2)
        have hmemU : ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U := by
          set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
          set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
          refine Finset.mem_biUnion.mpr ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.2.2.2.2.2.1, hlt256⟩, by omega⟩,
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨halive_j, Nat.le_add_right u v⟩, ?_⟩, ?_⟩⟩
          · rw [Nat.add_sub_cancel_left]; exact ⟨hf.2.2.2.2.1, hside.1, hside.2⟩
          · exact Prod.ext rfl (Nat.add_sub_cancel_left u v)
        exact ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.2.1, hmemU, (Finset.mem_filter.mp hx).2⟩)
      have hsum := sum_r2_dt_part2_E_le sb_h (2 ^ 256) cong hsb hcs
      have hrew : (1 / (2 * s_param ^ 7)) * (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) =
          (1 / s_param ^ 7) * ((1 / 2 : ℝ) * ∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) := by ring
      rw [hrew] at hfib
      refine (hfib.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq ?_
      rw [h5_eq, ← h256_pow]; ring
    · simp only [↓reduceIte]
      let sPred : Nat → Prop := fun s => if cong = 1 then s % 2 = 0 else s % 4 = 2
      let U := ((Finset.Icc (2 ^ sb_h) (2 ^ 256)).filter sPred).biUnion (fun s =>
        ((Finset.Icc 1 s).filter (fun u => inBal u (s - u) ∧ u % 2 = 1 ∧ (s - u) % 2 = 1 ∧
          (2 ^ cong : Int) ∣ ((u : Int) - ((s - u : Nat) : Int)))).image (fun u => (u, s - u)))
      have hfib := r2_big_dt_part2_fiber j hj1 (s_param ^ 7) (pow_pos hs 7) U S_gt (fun x hx => by
        have hf := hS x (Finset.mem_filter.mp hx).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j : 0 < (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u :=
          iter_alive_of_u_ne_zero _ (by omega : j ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
        have hlt256 : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ≤ 2 ^ 256 :=
          (lt_trans (iter_sum_lt_p hx0 hxp hf.2.1 hj1) p_lt_256).le
        have hside := hf.2.2.2.2.2.2.2.2
        simp only [↓reduceIte] at hside
        have hvodd := (SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
        have hmemU : ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u,
                      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∈ U := by
          set u := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
          set v := (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v
          have hsP : sPred (u + v) := by
            dsimp only [sPred]; split_ifs with hc1
            · omega
            · have h4 : (4 : Int) ∣ ((u : Int) - (v : Int)) := by
                have hnat : 2 ^ 2 ∣ 2 ^ cong := Nat.pow_dvd_pow 2 (by omega)
                exact (show (4 : Int) ∣ (2 ^ cong : Int) by exact_mod_cast hnat).trans hside.2
              obtain ⟨q, hq⟩ := h4; omega
          refine Finset.mem_biUnion.mpr ⟨u + v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hf.2.2.2.2.2.2.1, hlt256⟩, hsP⟩,
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨halive_j, Nat.le_add_right u v⟩, ?_⟩, ?_⟩⟩
          · rw [Nat.add_sub_cancel_left]; exact ⟨hf.2.2.2.2.1, hside.1, hvodd, hside.2⟩
          · exact Prod.ext rfl (Nat.add_sub_cancel_left u v)
        exact ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.2.1, hmemU, (Finset.mem_filter.mp hx).2⟩)
      have hsum := sum_r2_dt_part2_O_le sb_h (2 ^ 256) cong hsb hc hcs
      have hrew : (1 / (2 * s_param ^ 7)) * (∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) =
          (1 / s_param ^ 7) * ((1 / 2 : ℝ) * ∑ uv ∈ U, if 0 < uv.1 ∧ 0 < uv.2 then (((uv.1 + uv.2 : Nat) : ℝ) ^ 2) * psiB4625_R9 (uv.1 : ℝ) (uv.2 : ℝ) else 0) := by ring
      rw [hrew] at hfib
      refine (hfib.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq ?_
      rw [h5_eq, ← h256_pow]; ring
  linarith [mul_add ((2 : ℝ) ^ 256)
    (((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j - 1) *
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)) * s_param ^ 10)
    (((if is_O then
         if cong + 10 ≤ sb_h then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
         else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
       else
         if cong + 10 ≤ sb_h then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
         else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) *
       (2 : ℝ) ^ (-((5 * sb_h : Nat) : ℝ) / 8) * (2 : ℝ) ^ (-(256 : Int) - (cong : Int))) / s_param ^ 7)]

/-- Geometric Dual-Tree `+1` tail bound over `s ∈ [s_a .. s_b]` (`j = j0 - s`, `cong = s + 1`), for ANY `s0 > 0`. -/
private theorem r2_big_dt_tail_bound (is_O use_tight : Bool) (m j0 s_a s_b r_pre sb_base : Nat)
    (hlo : s_a ≤ s_b) (hj1 : s_b + 1 ≤ j0) (hjt : j0 - s_a ≤ 1 + m) (hsb12 : 12 ≤ sb_base)
    (htight : use_tight = true → s_b + 11 ≤ sb_base)
    (sufOf : Nat → List (List StepKind))
    (hsuf_len : ∀ s ∈ Finset.Icc s_a s_b, ∀ suf ∈ sufOf s, suf.length = 1 + m - (j0 - s))
    (hsuf_card : ∀ s ∈ Finset.Icc s_a s_b, (sufOf s).length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S_s : Nat → Finset Nat)
    (hSs : ∀ s ∈ Finset.Icc s_a s_b, ∀ x ∈ S_s s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      2 ^ max sb_base (s + 1) ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                                 (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s ∧
      (if is_O then
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                                ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ (s + 1) ∣ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u))
    (s0 : ℝ) (hs0 : 0 < s0) :
    let sb0 := if use_tight then sb_base else max sb_base (s_a + 1)
    let cB := if is_O then
      if use_tight then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
      else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
    else
      if use_tight then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
      else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
    ((((Finset.Icc s_a s_b).biUnion S_s).card : ℝ)) ≤ (2 : ℝ) ^ 256 *
      ((12 * ((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j0 - s_a - 1) *
         (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int))) * s0 ^ 10 +
       (12 * (cB * (2 : ℝ) ^ (-((5 * sb0 : Nat) : ℝ) / 8) * (2 : ℝ) ^ (-(256 : Int) - ((s_a + 1 : Nat) : Int)))) / s0 ^ 7) := by
  intro sb0 cB
  set n := s_b - s_a + 1
  have hcov : (Finset.Icc s_a s_b).biUnion S_s ⊆ (Finset.range n).biUnion (fun k => S_s (s_a + k)) := by
    intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
    refine Finset.mem_biUnion.mpr ⟨s - s_a, Finset.mem_range.mpr (by omega), ?_⟩
    rwa [show s_a + (s - s_a) = s by omega]
  have hcard : ((((Finset.Icc s_a s_b).biUnion S_s).card : ℝ)) ≤ ∑ k ∈ Finset.range n, ((S_s (s_a + k)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  set A0 := (2 : ℝ) ^ 256 * ((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j0 - s_a - 1) *
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int))
  set B0 := (2 : ℝ) ^ 256 * (cB * (2 : ℝ) ^ (-((5 * sb0 : Nat) : ℝ) / 8) * (2 : ℝ) ^ (-(256 : Int) - ((s_a + 1 : Nat) : Int)))
  have hCA_nn : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
  have hCL_nn : 0 ≤ C4625_L := by unfold C4625_L pieceC; norm_num
  have hCM_nn : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  have hcB_nn : 0 ≤ cB := by dsimp only [cB]; cases is_O <;> cases use_tight <;> positivity
  have hA0_nn : 0 ≤ A0 := by dsimp only [A0]; unfold rhoF375_R8; positivity
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hrf_pos : (0 : ℝ) < rhoF375_R8 := by unfold rhoF375_R8; norm_num
  have hf : ∀ k < n, ∀ sp : ℝ, 0 < sp →
      ((S_s (s_a + k)).card : ℝ) ≤ A0 * (1 / rhoF375_R8) ^ k * sp ^ 10 + B0 * (1 / 2 : ℝ) ^ k / sp ^ 7 := by
    intro k hk sp hsp
    have hmem : s_a + k ∈ Finset.Icc s_a s_b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    set sb_k := max sb_base (s_a + k + 1)
    have hsb_ge : sb0 ≤ sb_k := by
      dsimp only [sb0, sb_k]; cases use_tight <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    have hb := r2_big_dt_single_bound is_O m (j0 - (s_a + k)) r_pre sb_k (s_a + k + 1) (by omega) (by omega)
      (by dsimp only [sb_k]; omega) (by omega) (by dsimp only [sb_k]; omega)
      (sufOf (s_a + k)) (hsuf_len _ hmem) (hsuf_card _ hmem) (S_s (s_a + k)) (hSs _ hmem) sp hsp
    have hrf_eq : rhoF375_R8 ^ (j0 - (s_a + k) - 1) = rhoF375_R8 ^ (j0 - s_a - 1) * (1 / rhoF375_R8) ^ k := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_pos hrf_pos k).ne', ← pow_add,
          show j0 - (s_a + k) - 1 + k = j0 - s_a - 1 by omega]
    have h2cong : (2 : ℝ) ^ (-(256 : Int) - ((s_a + k + 1 : Nat) : Int)) =
        (2 : ℝ) ^ (-(256 : Int) - ((s_a + 1 : Nat) : Int)) * (1 / 2 : ℝ) ^ k := by
      have he : -(256 : Int) - ((s_a + k + 1 : Nat) : Int) = (-(256 : Int) - ((s_a + 1 : Nat) : Int)) + -((k : Nat) : Int) := by push_cast; omega
      rw [he, zpow_add₀ (by norm_num)]
      congr 1; rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    have hsb_pow : (2 : ℝ) ^ (-((5 * sb_k : Nat) : ℝ) / 8) ≤ (2 : ℝ) ^ (-((5 * sb0 : Nat) : ℝ) / 8) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hleR : (sb0 : ℝ) ≤ (sb_k : ℝ) := by exact_mod_cast hsb_ge
      push_cast; linarith
    have hcB_le : (if is_O then
          if s_a + k + 1 + 10 ≤ sb_k then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
          else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
        else
          if s_a + k + 1 + 10 ≤ sb_k then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
          else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) ≤ cB := by
      dsimp only [cB]
      cases use_tight
      · cases is_O <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> linarith)
      · have hcond : s_a + k + 1 + 10 ≤ sb_k := by have := htight rfl; dsimp only [sb_k]; omega
        cases is_O <;> simp only [Bool.false_eq_true, ↓reduceIte, hcond, le_refl]
    rw [hrf_eq, h2cong] at hb
    refine hb.trans ?_
    have hA_eq : (2 : ℝ) ^ 256 *
        (((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * (rhoF375_R8 ^ (j0 - s_a - 1) * (1 / rhoF375_R8) ^ k) *
          (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)) * sp ^ 10) =
        A0 * (1 / rhoF375_R8) ^ k * sp ^ 10 := by dsimp only [A0]; ring
    have hB_le : (2 : ℝ) ^ 256 *
        (((if is_O then
             if s_a + k + 1 + 10 ≤ sb_k then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
             else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
           else
             if s_a + k + 1 + 10 ≤ sb_k then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
             else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) *
          (2 : ℝ) ^ (-((5 * sb_k : Nat) : ℝ) / 8) *
          ((2 : ℝ) ^ (-(256 : Int) - ((s_a + 1 : Nat) : Int)) * (1 / 2 : ℝ) ^ k)) / sp ^ 7) ≤
        B0 * (1 / 2 : ℝ) ^ k / sp ^ 7 := by
      have hm := mul_le_mul hcB_le hsb_pow (by positivity) hcB_nn
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(256 : Int) - ((s_a + 1 : Nat) : Int)) * (1 / 2 : ℝ) ^ k)
      have hm3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm2 (pow_pos hsp 7).le) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
      exact hm3.trans_eq (by dsimp only [B0]; ring)
    rw [mul_add]
    exact add_le_add (le_of_eq hA_eq) hB_le
  exact (hcard.trans (dt_geom_tail_le hA0_nn hB0_nn hs0 n (fun k => ((S_s (s_a + k)).card : ℝ)) hf)).trans_eq (by dsimp only [A0, B0]; ring)

/-- Helper: trace of `j` to `t` for an orbit staying in `C1` from `j + 1` to `j + 1 + s` then `.O1` then `C2` for `r`. -/
private theorem traceKinds_append_r10 (z : SkywalkNat.State) (a b : Nat) :
    traceKinds z (a + b) = traceKinds z a ++ traceKinds (SkywalkNat.step^[a] z) b := by
  induction a generalizing z with
  | zero => simp [traceKinds]
  | succ a ih =>
    rw [Nat.succ_add, traceKinds, traceKinds, List.cons_append, ih (SkywalkNat.step z), Function.iterate_succ_apply]

/-- Master 3-State Automaton Classification for any late drop `x ∈ BadDrop_k0 i d g 0 \ (S1_tilde_R10 m ∪ S2_global m s)`. -/
private theorem classify_late_drop {m i d g x : Nat} {s_g : ℝ}
    (hm : 1 + m < i) (hd : d ≤ 255)
    (hx : x ∈ BadDrop_k0 i d g 0 \ (S1_tilde_R10 m ∪ S2_global m s_g)) :
    let t := 1 + m
    let L := i - t
    let h := 256 - d
    (x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
     0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ∧
     0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
     2 ^ h ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
             (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ∧
     s_g ^ 7 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
               ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
               psiB4625_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                           ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ)) ∧
    ((∀ j, 1 ≤ j → j ≤ i → ¬ inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
                                    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∨
     inBal (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
           (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ∨
     (∃ j, 1 ≤ j ∧ j < i ∧
        inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
              (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
        (∀ k ≤ i - 1 - j, inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                               (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v)) ∨
     (∃ j s r, 1 ≤ j ∧ j + s + 2 + r = i ∧
        inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
              (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
        (∀ k ≤ s, inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                       (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v) ∧
        stepKind (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)) = .O1 ∧
        (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
        2 * (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).u <
            (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
        (∀ k ≤ r, inC2 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).u
                       (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).v))) := by
  intro t L h
  have hsd := Finset.mem_sdiff.mp hx
  have hbk := Finset.mem_filter.mp hsd.1
  have hbd := Finset.mem_filter.mp hbk.1
  have hxI := hbd.1
  have hxodd : x % 2 = 1 := by simpa only [pow_zero, Nat.div_one] using hbk.2.2.1
  have hnS1 : x ∉ S1_tilde_R10 m := fun h1 => hsd.2 (Finset.mem_union_left _ h1)
  have hnS2 : x ∉ S2_global m s_g := fun h2 => hsd.2 (Finset.mem_union_right _ h2)
  have halive_i : 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := badDrop_alive i d hd hbk.1
  have halive_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u :=
    iter_alive_of_u_ne_zero _ (by omega : t ≤ i) (Nat.ne_of_gt halive_i)
  have hsum_i : 2 ^ h ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
                        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v := hbd.2
  have hT0 : s_g ^ 7 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
      ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
      psiB4625_R9 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
                  ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) := by
    by_contra hle; push_neg at hle
    exact hnS2 (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hxI, hxodd, halive_t⟩, hnS1⟩, hle⟩)
  refine ⟨⟨hxI, hxodd, hnS1, halive_i, halive_t, hsum_i, hT0⟩, ?_⟩
  let B := (Finset.Icc 1 i).filter (fun j =>
    inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
          (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
  by_cases hB : B.Nonempty
  · right
    set j := B.max' hB
    have hj_mem := Finset.mem_filter.mp (Finset.max'_mem B hB)
    obtain ⟨hj1, hji⟩ := Finset.mem_Icc.mp hj_mem.1
    have hj_bal := hj_mem.2
    have hnot_bal_after : ∀ j', j < j' → j' ≤ i →
        ¬ inBal (SkywalkNat.step^[j'] (SkywalkNat.init x ECDSAAdd.p)).u
                (SkywalkNat.step^[j'] (SkywalkNat.init x ECDSAAdd.p)).v := by
      intro j' hj'1 hj'2 hbal'
      have := Finset.le_max' B j' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj'2⟩, hbal'⟩)
      omega
    by_cases hjeq : j = i
    · left; rwa [← hjeq]
    · right
      have hjlt : j < i := by omega
      have hj1_c1 : inC1 (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u
                         (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).v := by
        have hnc2 : ¬ inC2 (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u
                           (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).v := by
          rw [Function.iterate_succ_apply']; exact step_from_Bal_not_C2 _ hj_bal
        have hnb := hnot_bal_after (j + 1) (by omega) (by omega)
        rcases region_trichotomy (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u
                                 (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).v with hb | hc1 | hc2
        · exact absurd hb hnb
        · exact hc1
        · exact absurd hc2 hnc2
      by_cases hallC1 : ∀ k ≤ i - 1 - j,
          inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
               (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v
      · left; exact ⟨j, hj1, hjlt, hj_bal, hallC1⟩
      · right
        push_neg at hallC1
        set k0 := Nat.find hallC1
        have hk0_spec := Nat.find_spec hallC1
        have hk0_min := fun k (hk : k < k0) => Nat.find_min hallC1 hk
        have hk0_pos : 1 ≤ k0 := by
          by_contra h0; have hk00 : k0 = 0 := by omega
          have hnc : ¬ inC1 (SkywalkNat.step^[k0] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                            (SkywalkNat.step^[k0] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v := hk0_spec.2
          rw [hk00, Function.iterate_zero, id_eq] at hnc; exact hnc hj1_c1
        set s := k0 - 1
        set r := i - 1 - j - k0
        have hc1_s : ∀ k ≤ s,
            inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v := by
          intro k hk; by_contra hnc1; exact hk0_min k (by omega) ⟨by omega, hnc1⟩
        have hstep_s := step_from_C1 (SkywalkNat.step^[s] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)))
          (by rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (by omega : s + (j + 1) ≤ i) (Nat.ne_of_gt halive_i))
          (by rw [← Function.iterate_add_apply]; exact (SkywalkNat.iter_valid _ _ p_pos p_odd).2.1)
          (hc1_s s le_rfl)
        have hidx1 : SkywalkNat.step^[s] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)) =
            SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        have hidx2 : SkywalkNat.step (SkywalkNat.step^[s] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))) =
            SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p) := by
          rw [← Function.iterate_succ_apply' SkywalkNat.step, ← Function.iterate_add_apply]; congr 1; omega
        have hO1 : stepKind (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)) = .O1 ∧
            (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
            2 * (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).u <
                (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).v := by
          rcases hstep_s with ⟨_, _, _, hc1_next⟩ | ⟨huodd, hsk, hst, _⟩
          · exfalso; rw [← Function.iterate_succ_apply' SkywalkNat.step, show s.succ = k0 by omega] at hc1_next
            exact hk0_spec.2 hc1_next
          · rw [hidx2, hidx1] at hst; rw [hidx1] at huodd hsk
            have halive_s : 0 < (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u :=
              iter_alive_of_u_ne_zero _ (by omega : j + 1 + s ≤ i) (Nat.ne_of_gt halive_i)
            have hc1_end : inC1 (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u
                                (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).v := by
              have := hc1_s s le_rfl; rwa [hidx1] at this
            unfold inC1 at hc1_end
            exact ⟨hsk, huodd, by rw [hst]; dsimp only; omega⟩
        have hallC2 : ∀ k ≤ r,
            inC2 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).u
                 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).v := by
          intro k hk; induction k with
          | zero =>
            simp only [Function.iterate_zero, id_eq]
            have hnb := hnot_bal_after (j + 2 + s) (by omega) (by omega)
            have hnc1 : ¬ inC1 (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).u
                               (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).v := by
              have := hk0_spec.2; rwa [← Function.iterate_add_apply, show k0 + (j + 1) = j + 2 + s by omega] at this
            rcases region_trichotomy (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).u
                                     (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).v with hb | hc1 | hc2
            · exact absurd hb hnb
            · exact absurd hc1 hnc1
            · exact hc2
          | succ k ih =>
            have hk_c2 := ih (by omega)
            rw [Function.iterate_succ_apply']
            have halive_k : 0 < (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).u := by
              rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (by omega : k + (j + 2 + s) ≤ i) (Nat.ne_of_gt halive_i)
            have hval_k : (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).v % 2 = 1 := by
              rw [← Function.iterate_add_apply]; exact (SkywalkNat.iter_valid _ _ p_pos p_odd).2.1
            have hnc1 := (step_from_C2 _ halive_k hval_k hk_c2).2.2.2
            have hnb : ¬ inBal (SkywalkNat.step (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)))).u
                               (SkywalkNat.step (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)))).v := by
              rw [← Function.iterate_succ_apply' SkywalkNat.step, ← Function.iterate_add_apply]
              exact hnot_bal_after (k + 1 + (j + 2 + s)) (by omega) (by omega)
            rcases region_trichotomy _ _ with hb | hc1 | hc2
            · exact absurd hb hnb
            · exact absurd hc1 hnc1
            · exact hc2
        exact ⟨j, s, r, hj1, by omega, hj_bal, hc1_s, hO1.1, hO1.2.1, hO1.2.2, hallC2⟩
  · left; intro j hj1 hji hbal
    exact hB ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hji⟩, hbal⟩⟩


/-! ## Section 6: Fast Literal `DyadicHi` Evaluator & Soundness (`evalGlobalR10`) -/

def dyLeFast (x y : DyadicHi) : Bool :=
  if x.m = 0 then true
  else if y.m = 0 then false
  else if x.e ≥ y.e then
    let d := (x.e - y.e).toNat
    d ≤ 64 && decide (x.m * 2 ^ d ≤ y.m)
  else
    let d := (y.e - x.e).toNat
    d > 64 || decide (x.m ≤ y.m * 2 ^ d)

def dyMinR10 (a b : DyadicHi) : DyadicHi := if dyLeFast a b then a else b

private theorem dyMinR10_sound {x : ℝ} {a b : DyadicHi}
    (ha : x ≤ a.toReal * (2 : ℝ) ^ 256) (hb : x ≤ b.toReal * (2 : ℝ) ^ 256) :
    x ≤ (dyMinR10 a b).toReal * (2 : ℝ) ^ 256 := by
  unfold dyMinR10; split_ifs <;> assumption

def d_EPS_BC : DyadicHi := ⟨1, -42⟩

def dyMinRightBC (a b : DyadicHi) : DyadicHi :=
  if b.m = 0 || dyLeFast b d_EPS_BC then b else dyMinR10 a b

private theorem dyMinRightBC_sound {x : ℝ} {a b : DyadicHi}
    (ha : x ≤ a.toReal * (2 : ℝ) ^ 256) (hb : x ≤ b.toReal * (2 : ℝ) ^ 256) :
    x ≤ (dyMinRightBC a b).toReal * (2 : ℝ) ^ 256 := by
  unfold dyMinRightBC; split_ifs
  · exact hb
  · exact dyMinR10_sound ha hb

def dyMinLeftBC (a b : DyadicHi) : DyadicHi :=
  if a.m = 0 || dyLeFast a d_EPS_BC then a else dyMinR10 a b

private theorem dyMinLeftBC_sound {x : ℝ} {a b : DyadicHi}
    (ha : x ≤ a.toReal * (2 : ℝ) ^ 256) (hb : x ≤ b.toReal * (2 : ℝ) ^ 256) :
    x ≤ (dyMinLeftBC a b).toReal * (2 : ℝ) ^ 256 := by
  unfold dyMinLeftBC; split_ifs
  · exact ha
  · exact dyMinR10_sound ha hb

def dyMinPick (pickLeft : Bool) (a b : DyadicHi) : DyadicHi :=
  if pickLeft then a else b

private theorem dyMinPick_sound {x : ℝ} {pickLeft : Bool} {a b : DyadicHi}
    (ha : x ≤ a.toReal * (2 : ℝ) ^ 256) (hb : x ≤ b.toReal * (2 : ℝ) ^ 256) :
    x ≤ (dyMinPick pickLeft a b).toReal * (2 : ℝ) ^ 256 := by
  unfold dyMinPick; split_ifs <;> assumption

def dyMinIfLeft (tryLeft : Bool) (a b : DyadicHi) : DyadicHi :=
  if !tryLeft || b.m = 0 || dyLeFast b d_EPS_BC then b else dyMinR10 a b

private theorem dyMinIfLeft_sound {x : ℝ} {tryLeft : Bool} {a b : DyadicHi}
    (ha : x ≤ a.toReal * (2 : ℝ) ^ 256) (hb : x ≤ b.toReal * (2 : ℝ) ^ 256) :
    x ≤ (dyMinIfLeft tryLeft a b).toReal * (2 : ℝ) ^ 256 := by
  unfold dyMinIfLeft; split_ifs
  · exact hb
  · exact dyMinR10_sound ha hb

def dyMinFloor (use1 use2 : Bool) (a b : DyadicHi) : DyadicHi :=
  if use1 then a else if use2 then b else dyMinLeftBC a b

private theorem dyMinFloor_sound {x : ℝ} {use1 use2 : Bool} {a b : DyadicHi}
    (ha : x ≤ a.toReal * (2 : ℝ) ^ 256) (hb : x ≤ b.toReal * (2 : ℝ) ^ 256) :
    x ≤ (dyMinFloor use1 use2 a b).toReal * (2 : ℝ) ^ 256 := by
  unfold dyMinFloor; split_ifs
  · exact ha
  · exact hb
  · exact dyMinLeftBC_sound ha hb

def dyMulFast (x y : DyadicHi) : DyadicHi :=
  let m := x.m * y.m
  if m = 0 then ⟨0, 0⟩
  else if m < 4294967296 then ⟨m, x.e + y.e⟩
  else if 4611686018427387904 ≤ m ∧ m < 9223372036854775808 then ⟨(m + 2147483647) / 2147483648, x.e + y.e + 31⟩
  else if 9223372036854775808 ≤ m ∧ m < 18446744073709551616 then ⟨(m + 4294967295) / 4294967296, x.e + y.e + 32⟩
  else DyadicHi.norm m (x.e + y.e)

private theorem dyMulFast_sound (x y : DyadicHi) : x.toReal * y.toReal ≤ (dyMulFast x y).toReal := by
  have hprod : x.toReal * y.toReal = ((x.m * y.m : Nat) : ℝ) * (2 : ℝ) ^ (x.e + y.e) := by
    simp only [DyadicHi.toReal, Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  rw [hprod]; unfold dyMulFast; dsimp only
  set m := x.m * y.m
  by_cases h0 : m = 0
  · rw [if_pos h0, h0]; simp [DyadicHi.toReal]
  · rw [if_neg h0]
    by_cases h32 : m < 4294967296
    · rw [if_pos h32]; rfl
    · rw [if_neg h32]
      by_cases h63 : 4611686018427387904 ≤ m ∧ m < 9223372036854775808
      · rw [if_pos h63]; simp only [DyadicHi.toReal, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hnat : m ≤ (m + 2147483647) / 2147483648 * 2147483648 := by omega
        have hR : (m : ℝ) ≤ (((m + 2147483647) / 2147483648 : Nat) : ℝ) * (2 : ℝ) ^ (31 : Int) := by
          have : (2 : ℝ) ^ (31 : Int) = (2147483648 : ℝ) := by norm_num
          rw [this]; exact_mod_cast hnat
        calc (m : ℝ) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ y.e)
            ≤ (((m + 2147483647) / 2147483648 : Nat) : ℝ) * (2 : ℝ) ^ (31 : Int) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ y.e) :=
              mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (((m + 2147483647) / 2147483648 : Nat) : ℝ) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ y.e * (2 : ℝ) ^ (31 : Int)) := by ring
      · rw [if_neg h63]
        by_cases h64 : 9223372036854775808 ≤ m ∧ m < 18446744073709551616
        · rw [if_pos h64]; simp only [DyadicHi.toReal, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have hnat : m ≤ (m + 4294967295) / 4294967296 * 4294967296 := by omega
          have hR : (m : ℝ) ≤ (((m + 4294967295) / 4294967296 : Nat) : ℝ) * (2 : ℝ) ^ (32 : Int) := by
            have : (2 : ℝ) ^ (32 : Int) = (4294967296 : ℝ) := by norm_num
            rw [this]; exact_mod_cast hnat
          calc (m : ℝ) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ y.e)
              ≤ (((m + 4294967295) / 4294967296 : Nat) : ℝ) * (2 : ℝ) ^ (32 : Int) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ y.e) :=
                mul_le_mul_of_nonneg_right hR (by positivity)
            _ = (((m + 4294967295) / 4294967296 : Nat) : ℝ) * ((2 : ℝ) ^ x.e * (2 : ℝ) ^ y.e * (2 : ℝ) ^ (32 : Int)) := by ring
        · rw [if_neg h64]; exact DyadicHi.norm_sound m (x.e + y.e)

def dyNorm33 (m : Nat) (e : Int) : DyadicHi :=
  if m < 4294967296 then ⟨m, e⟩
  else if m < 8589934592 then ⟨(m + 1) / 2, e + 1⟩
  else DyadicHi.norm m e

private theorem dyNorm33_sound (m : Nat) (e : Int) : (m : ℝ) * (2 : ℝ) ^ e ≤ (dyNorm33 m e).toReal := by
  unfold dyNorm33
  by_cases h32 : m < 4294967296
  · rw [if_pos h32]; rfl
  · rw [if_neg h32]
    by_cases h33 : m < 8589934592
    · rw [if_pos h33]; simp only [DyadicHi.toReal, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have hnat : m ≤ (m + 1) / 2 * 2 := by omega
      have hR : (m : ℝ) ≤ (((m + 1) / 2 : Nat) : ℝ) * 2 := by exact_mod_cast hnat
      calc (m : ℝ) * (2 : ℝ) ^ e ≤ (((m + 1) / 2 : Nat) : ℝ) * 2 * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = (((m + 1) / 2 : Nat) : ℝ) * ((2 : ℝ) ^ e * 2) := by ring
    · rw [if_neg h33]; exact DyadicHi.norm_sound m e

def dyAddFast (x y : DyadicHi) : DyadicHi :=
  if x.m = 0 then y
  else if y.m = 0 then x
  else if x.e ≥ y.e then
    if x.m < 2147483648 then DyadicHi.add x y
    else
      let d := (x.e - y.e).toNat
      if d = 0 then dyNorm33 (x.m + y.m) x.e
      else if d ≤ 32 then
        let p := 2 ^ d
        dyNorm33 (x.m + (y.m + p - 1) / p) x.e
      else if y.m ≤ 4294967296 then dyNorm33 (x.m + 1) x.e
      else DyadicHi.add x y
  else
    if y.m < 2147483648 then DyadicHi.add x y
    else
      let d := (y.e - x.e).toNat
      if d ≤ 32 then
        let p := 2 ^ d
        dyNorm33 (y.m + (x.m + p - 1) / p) y.e
      else if x.m ≤ 4294967296 then dyNorm33 (y.m + 1) y.e
      else DyadicHi.add x y

private theorem dyAddFast_ge_aux (x y : DyadicHi) (hge : y.e ≤ x.e) :
    let d := (x.e - y.e).toNat
    x.toReal + y.toReal ≤
      (if d = 0 then dyNorm33 (x.m + y.m) x.e
       else if d ≤ 32 then dyNorm33 (x.m + (y.m + 2 ^ d - 1) / 2 ^ d) x.e
       else if y.m ≤ 4294967296 then dyNorm33 (x.m + 1) x.e
       else DyadicHi.add x y).toReal := by
  intro d
  have hde : (d : Int) = x.e - y.e := Int.toNat_of_nonneg (by omega)
  have hye : y.e = x.e - (d : Int) := by omega
  by_cases hd0 : d = 0
  · rw [if_pos hd0]
    have hxy : y.e = x.e := by omega
    have hsum : x.toReal + y.toReal = ((x.m + y.m : Nat) : ℝ) * (2 : ℝ) ^ x.e := by
      simp only [DyadicHi.toReal, hxy, Nat.cast_add]; ring
    rw [hsum]; exact dyNorm33_sound _ _
  · rw [if_neg hd0]
    by_cases hd32 : d ≤ 32
    · rw [if_pos hd32]
      have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
      have hceil : y.m ≤ (y.m + 2 ^ d - 1) / 2 ^ d * 2 ^ d := by
        have hdm := Nat.div_add_mod (y.m + 2 ^ d - 1) (2 ^ d)
        have hlt := Nat.mod_lt (y.m + 2 ^ d - 1) hp
        rw [Nat.mul_comm] at hdm
        omega
      have hy_le : y.toReal ≤ (((y.m + 2 ^ d - 1) / 2 ^ d : Nat) : ℝ) * (2 : ℝ) ^ x.e := by
        simp only [DyadicHi.toReal, hye, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        have hpR : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
        have hR : (y.m : ℝ) ≤ (((y.m + 2 ^ d - 1) / 2 ^ d : Nat) : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hceil
        have hdiv : (y.m : ℝ) / (2 : ℝ) ^ d ≤ (((y.m + 2 ^ d - 1) / 2 ^ d : Nat) : ℝ) := (div_le_iff₀ hpR).mpr hR
        calc (y.m : ℝ) * ((2 : ℝ) ^ x.e / (2 : ℝ) ^ d)
            = ((y.m : ℝ) / (2 : ℝ) ^ d) * (2 : ℝ) ^ x.e := by ring
          _ ≤ (((y.m + 2 ^ d - 1) / 2 ^ d : Nat) : ℝ) * (2 : ℝ) ^ x.e := mul_le_mul_of_nonneg_right hdiv (by positivity)
      have hsum : x.toReal + y.toReal ≤ ((x.m + (y.m + 2 ^ d - 1) / 2 ^ d : Nat) : ℝ) * (2 : ℝ) ^ x.e := by
        have hx : x.toReal = (x.m : ℝ) * (2 : ℝ) ^ x.e := rfl
        rw [Nat.cast_add, add_mul, ← hx]; exact add_le_add le_rfl hy_le
      exact hsum.trans (dyNorm33_sound _ _)
    · rw [if_neg hd32]
      by_cases hym : y.m ≤ 4294967296
      · rw [if_pos hym]
        have hpow : 4294967296 ≤ 2 ^ d := by
          have : (4294967296 : Nat) = 2 ^ 32 := by decide
          rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hy_le : y.toReal ≤ (1 : ℝ) * (2 : ℝ) ^ x.e := by
          simp only [DyadicHi.toReal, hye, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
          have hpR : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
          have hR : (y.m : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (hym.trans hpow)
          have hdiv : (y.m : ℝ) / (2 : ℝ) ^ d ≤ 1 := (div_le_one hpR).mpr hR
          calc (y.m : ℝ) * ((2 : ℝ) ^ x.e / (2 : ℝ) ^ d)
              = ((y.m : ℝ) / (2 : ℝ) ^ d) * (2 : ℝ) ^ x.e := by ring
            _ ≤ 1 * (2 : ℝ) ^ x.e := mul_le_mul_of_nonneg_right hdiv (by positivity)
        have hsum : x.toReal + y.toReal ≤ ((x.m + 1 : Nat) : ℝ) * (2 : ℝ) ^ x.e := by
          have hx : x.toReal = (x.m : ℝ) * (2 : ℝ) ^ x.e := rfl
          rw [Nat.cast_add, Nat.cast_one, add_mul, ← hx]; exact add_le_add le_rfl hy_le
        exact hsum.trans (dyNorm33_sound _ _)
      · rw [if_neg hym]; exact DyadicHi.add_sound x y

private theorem dyAddFast_sound (x y : DyadicHi) : x.toReal + y.toReal ≤ (dyAddFast x y).toReal := by
  unfold dyAddFast
  by_cases hx0 : x.m = 0
  · rw [if_pos hx0]; simp [DyadicHi.toReal, hx0]
  · rw [if_neg hx0]
    by_cases hy0 : y.m = 0
    · rw [if_pos hy0]; simp [DyadicHi.toReal, hy0]
    · rw [if_neg hy0]
      by_cases hge : x.e ≥ y.e
      · rw [if_pos hge]
        by_cases hxm : x.m < 2147483648
        · rw [if_pos hxm]; exact DyadicHi.add_sound x y
        · rw [if_neg hxm]; exact dyAddFast_ge_aux x y hge
      · rw [if_neg hge]
        by_cases hym : y.m < 2147483648
        · rw [if_pos hym]; exact DyadicHi.add_sound x y
        · rw [if_neg hym]
          have hlt : x.e ≤ y.e := by omega
          have hdne : (y.e - x.e).toNat ≠ 0 := by omega
          have haux := dyAddFast_ge_aux y x hlt
          dsimp only at haux; rw [if_neg hdne] at haux
          rw [add_comm]
          by_cases hd32 : (y.e - x.e).toNat ≤ 32
          · rw [if_pos hd32] at haux ⊢; exact haux
          · rw [if_neg hd32] at haux ⊢
            by_cases hxm : x.m ≤ 4294967296
            · rw [if_pos hxm] at haux ⊢; exact haux
            · rw [if_neg hxm]; rw [add_comm]; exact DyadicHi.add_sound x y

private theorem add_dyadic_fast_bound {a b c : ℝ} {x y : DyadicHi}
    (hc : c ≤ a + b) (ha : a ≤ x.toReal * (2 : ℝ) ^ 256) (hb : b ≤ y.toReal * (2 : ℝ) ^ 256) :
    c ≤ (dyAddFast x y).toReal * (2 : ℝ) ^ 256 :=
  hc.trans ((add_le_add ha hb).trans ((le_of_eq (add_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (dyAddFast_sound x y) (by positivity))))

def d_natR10 (n : Nat) : DyadicHi :=
  if n = 0 then ⟨0, 0⟩
  else if n < 256 then
    if n < 16 then
      if n < 4 then
        if n < 2 then ⟨n * 2147483648, -31⟩ else ⟨n * 1073741824, -30⟩
      else
        if n < 8 then ⟨n * 536870912, -29⟩ else ⟨n * 268435456, -28⟩
    else
      if n < 64 then
        if n < 32 then ⟨n * 134217728, -27⟩ else ⟨n * 67108864, -26⟩
      else
        if n < 128 then ⟨n * 33554432, -25⟩ else ⟨n * 16777216, -24⟩
  else if n < 65536 then
    if n < 4096 then
      if n < 1024 then
        if n < 512 then ⟨n * 8388608, -23⟩ else ⟨n * 4194304, -22⟩
      else
        if n < 2048 then ⟨n * 2097152, -21⟩ else ⟨n * 1048576, -20⟩
    else
      if n < 16384 then
        if n < 8192 then ⟨n * 524288, -19⟩ else ⟨n * 262144, -18⟩
      else
        if n < 32768 then ⟨n * 131072, -17⟩ else ⟨n * 65536, -16⟩
  else DyadicHi.norm n 0

private theorem d_natLit_sound (n p k : Nat) (hp : p = 2 ^ k) :
    (n : ℝ) ≤ (DyadicHi.mk (n * p) (-(k : Int))).toReal := by
  subst hp
  simp only [DyadicHi.toReal, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private theorem d_natR10_sound (n : Nat) : (n : ℝ) ≤ (d_natR10 n).toReal := by
  unfold d_natR10
  split_ifs with h0
  · subst h0; simp [DyadicHi.toReal]
  · exact d_natLit_sound n 2147483648 31 (by decide)
  · exact d_natLit_sound n 1073741824 30 (by decide)
  · exact d_natLit_sound n 536870912 29 (by decide)
  · exact d_natLit_sound n 268435456 28 (by decide)
  · exact d_natLit_sound n 134217728 27 (by decide)
  · exact d_natLit_sound n 67108864 26 (by decide)
  · exact d_natLit_sound n 33554432 25 (by decide)
  · exact d_natLit_sound n 16777216 24 (by decide)
  · exact d_natLit_sound n 8388608 23 (by decide)
  · exact d_natLit_sound n 4194304 22 (by decide)
  · exact d_natLit_sound n 2097152 21 (by decide)
  · exact d_natLit_sound n 1048576 20 (by decide)
  · exact d_natLit_sound n 524288 19 (by decide)
  · exact d_natLit_sound n 262144 18 (by decide)
  · exact d_natLit_sound n 131072 17 (by decide)
  · exact d_natLit_sound n 65536 16 (by decide)
  · simpa only [zpow_zero, mul_one] using DyadicHi.norm_sound n 0

def d_EPS_TT : DyadicHi := ⟨1, -36⟩

def d_cA1_r10 : DyadicHi := ⟨2779825970, -28⟩
private theorem d_cA1_r10_eq : DyadicHi.ofRat 156577559767213 15120000000000 = d_cA1_r10 := by decide
private theorem d_cA1_r10_ge_rat : (156577559767213 : ℝ) / (15120000000000 : ℝ) ≤ d_cA1_r10.toReal := by
  rw [← d_cA1_r10_eq]; exact DyadicHi.ofRat_sound 156577559767213 15120000000000 (by decide)
def d_cA2_r10 : DyadicHi := ⟨3593601141, -23⟩
private theorem d_cA2_r10_eq : DyadicHi.ofRat 145585881181 339843750 = d_cA2_r10 := by decide
private theorem d_cA2_r10_ge_rat : (145585881181 : ℝ) / (339843750 : ℝ) ≤ d_cA2_r10.toReal := by
  rw [← d_cA2_r10_eq]; exact DyadicHi.ofRat_sound 145585881181 339843750 (by decide)
def d_cE1_r10 : DyadicHi := ⟨2645526221, -29⟩
private theorem d_cE1_r10_eq : DyadicHi.ofRat 291040898161 59062500000 = d_cE1_r10 := by decide
private theorem d_cE1_r10_ge_rat : (291040898161 : ℝ) / (59062500000 : ℝ) ≤ d_cE1_r10.toReal := by
  rw [← d_cE1_r10_eq]; exact DyadicHi.ofRat_sound 291040898161 59062500000 (by decide)
def d_cE2_r10 : DyadicHi := ⟨3593601141, -25⟩
private theorem d_cE2_r10_eq : DyadicHi.ofRat 145585881181 1359375000 = d_cE2_r10 := by decide
private theorem d_cE2_r10_ge_rat : (145585881181 : ℝ) / (1359375000 : ℝ) ≤ d_cE2_r10.toReal := by
  rw [← d_cE2_r10_eq]; exact DyadicHi.ofRat_sound 145585881181 1359375000 (by decide)
def d_cO1_r10 : DyadicHi := ⟨2779825970, -28⟩
private theorem d_cO1_r10_eq : DyadicHi.ofRat 156577559767213 15120000000000 = d_cO1_r10 := by decide
private theorem d_cO1_r10_ge_rat : (156577559767213 : ℝ) / (15120000000000 : ℝ) ≤ d_cO1_r10.toReal := by
  rw [← d_cO1_r10_eq]; exact DyadicHi.ofRat_sound 156577559767213 15120000000000 (by decide)
def d_cO2_r10 : DyadicHi := ⟨3593601141, -24⟩
private theorem d_cO2_r10_eq : DyadicHi.ofRat 145585881181 679687500 = d_cO2_r10 := by decide
private theorem d_cO2_r10_ge_rat : (145585881181 : ℝ) / (679687500 : ℝ) ≤ d_cO2_r10.toReal := by
  rw [← d_cO2_r10_eq]; exact DyadicHi.ofRat_sound 145585881181 679687500 (by decide)
def d_HARM_E_r10 : DyadicHi := ⟨4281545524, -34⟩
private theorem d_HARM_E_r10_eq : DyadicHi.ofRat 319 1280 = d_HARM_E_r10 := by decide
private theorem d_HARM_E_r10_ge_rat : (319 : ℝ) / (1280 : ℝ) ≤ d_HARM_E_r10.toReal := by
  rw [← d_HARM_E_r10_eq]; exact DyadicHi.ofRat_sound 319 1280 (by decide)
def d_HARM_O_r10 : DyadicHi := ⟨4281545524, -33⟩
private theorem d_HARM_O_r10_eq : DyadicHi.ofRat 319 640 = d_HARM_O_r10 := by decide
private theorem d_HARM_O_r10_ge_rat : (319 : ℝ) / (640 : ℝ) ≤ d_HARM_O_r10.toReal := by
  rw [← d_HARM_O_r10_eq]; exact DyadicHi.ofRat_sound 319 640 (by decide)
def d_HARM_REM_r10 : DyadicHi := ⟨4227858432, -31⟩
private theorem d_HARM_REM_r10_eq : DyadicHi.ofRat 63 32 = d_HARM_REM_r10 := by decide
private theorem d_HARM_REM_r10_ge_rat : (63 : ℝ) / (32 : ℝ) ≤ d_HARM_REM_r10.toReal := by
  rw [← d_HARM_REM_r10_eq]; exact DyadicHi.ofRat_sound 63 32 (by decide)
def d_TT_A_r10 : DyadicHi := ⟨2684137459, -35⟩
private theorem d_TT_A_r10_eq : DyadicHi.ofRat 1322893 16934400 = d_TT_A_r10 := by decide
private theorem d_TT_A_r10_ge_rat : (1322893 : ℝ) / (16934400 : ℝ) ≤ d_TT_A_r10.toReal := by
  rw [← d_TT_A_r10_eq]; exact DyadicHi.ofRat_sound 1322893 16934400 (by decide)
def d_TT_B_r10 : DyadicHi := ⟨3533974083, -34⟩
private theorem d_TT_B_r10_eq : DyadicHi.ofRat 4147 20160 = d_TT_B_r10 := by decide
private theorem d_TT_B_r10_ge_rat : (4147 : ℝ) / (20160 : ℝ) ≤ d_TT_B_r10.toReal := by
  rw [← d_TT_B_r10_eq]; exact DyadicHi.ofRat_sound 4147 20160 (by decide)
def d_P1_E_TIGHT_r10 : DyadicHi := ⟨3003981355, -27⟩
private theorem d_P1_E_TIGHT_r10_eq : DyadicHi.ofRat 17457496048063 780000000000 = d_P1_E_TIGHT_r10 := by decide
private theorem d_P1_E_TIGHT_r10_ge_rat : (17457496048063 : ℝ) / (780000000000 : ℝ) ≤ d_P1_E_TIGHT_r10.toReal := by
  rw [← d_P1_E_TIGHT_r10_eq]; exact DyadicHi.ofRat_sound 17457496048063 780000000000 (by decide)
def d_P1_O_TIGHT_r10 : DyadicHi := ⟨3155010635, -26⟩
private theorem d_P1_O_TIGHT_r10_eq : DyadicHi.ofRat 146681564730541 3120000000000 = d_P1_O_TIGHT_r10 := by decide
private theorem d_P1_O_TIGHT_r10_ge_rat : (146681564730541 : ℝ) / (3120000000000 : ℝ) ≤ d_P1_O_TIGHT_r10.toReal := by
  rw [← d_P1_O_TIGHT_r10_eq]; exact DyadicHi.ofRat_sound 146681564730541 3120000000000 (by decide)
def d_P1_E_FULL_r10 : DyadicHi := ⟨4071805167, -24⟩
private theorem d_P1_E_FULL_r10_eq : DyadicHi.ofRat 2957887975177 12187500000 = d_P1_E_FULL_r10 := by decide
private theorem d_P1_E_FULL_r10_ge_rat : (2957887975177 : ℝ) / (12187500000 : ℝ) ≤ d_P1_E_FULL_r10.toReal := by
  rw [← d_P1_E_FULL_r10_eq]; exact DyadicHi.ofRat_sound 2957887975177 12187500000 (by decide)
def d_P1_O_FULL_r10 : DyadicHi := ⟨4090683827, -23⟩
private theorem d_P1_O_FULL_r10_eq : DyadicHi.ofRat 1521460239636661 3120000000000 = d_P1_O_FULL_r10 := by decide
private theorem d_P1_O_FULL_r10_ge_rat : (1521460239636661 : ℝ) / (3120000000000 : ℝ) ≤ d_P1_O_FULL_r10.toReal := by
  rw [← d_P1_O_FULL_r10_eq]; exact DyadicHi.ofRat_sound 1521460239636661 3120000000000 (by decide)
def d_CFWD375_r10 : DyadicHi := ⟨3973340276, -30⟩
private theorem d_CFWD375_r10_eq : DyadicHi.ofRat 48461243744 13096000000 = d_CFWD375_r10 := by decide
private theorem d_CFWD375_r10_ge_rat : (48461243744 : ℝ) / (13096000000 : ℝ) ≤ d_CFWD375_r10.toReal := by
  rw [← d_CFWD375_r10_eq]; exact DyadicHi.ofRat_sound 48461243744 13096000000 (by decide)
def d_CFWD2125_r10 : DyadicHi := ⟨2865625506, -25⟩
private theorem d_CFWD2125_r10_eq : DyadicHi.ofRat 18433231384 215840000 = d_CFWD2125_r10 := by decide
private theorem d_CFWD2125_r10_ge_rat : (18433231384 : ℝ) / (215840000 : ℝ) ≤ d_CFWD2125_r10.toReal := by
  rw [← d_CFWD2125_r10_eq]; exact DyadicHi.ofRat_sound 18433231384 215840000 (by decide)
def d_GEOM_F375_r10 : DyadicHi := ⟨3980728582, -31⟩
private theorem d_GEOM_F375_r10_eq : DyadicHi.ofRat 100000 53947 = d_GEOM_F375_r10 := by decide
private theorem d_GEOM_F375_r10_ge_rat : (100000 : ℝ) / (53947 : ℝ) ≤ d_GEOM_F375_r10.toReal := by
  rw [← d_GEOM_F375_r10_eq]; exact DyadicHi.ofRat_sound 100000 53947 (by decide)
def d_GEOM_F2125_r10 : DyadicHi := ⟨2398029802, -27⟩
private theorem d_GEOM_F2125_r10_eq : DyadicHi.ofRat 100000 5597 = d_GEOM_F2125_r10 := by decide
private theorem d_GEOM_F2125_r10_ge_rat : (100000 : ℝ) / (5597 : ℝ) ≤ d_GEOM_F2125_r10.toReal := by
  rw [← d_GEOM_F2125_r10_eq]; exact DyadicHi.ofRat_sound 100000 5597 (by decide)
def d_FOUR_THIRDS_r10 : DyadicHi := ⟨2863311531, -31⟩
private theorem d_FOUR_THIRDS_r10_eq : DyadicHi.ofRat 4 3 = d_FOUR_THIRDS_r10 := by decide
private theorem d_FOUR_THIRDS_r10_ge_rat : (4 : ℝ) / (3 : ℝ) ≤ d_FOUR_THIRDS_r10.toReal := by
  rw [← d_FOUR_THIRDS_r10_eq]; exact DyadicHi.ofRat_sound 4 3 (by decide)
def d_rhoB_lit_r10 : DyadicHi := ⟨2802036664, -33⟩
private theorem d_rhoB_lit_r10_eq : DyadicHi.ofRat 32620 100000 = d_rhoB_lit_r10 := by decide
private theorem d_rhoB_lit_r10_ge_rat : (32620 : ℝ) / (100000 : ℝ) ≤ d_rhoB_lit_r10.toReal := by
  rw [← d_rhoB_lit_r10_eq]; exact DyadicHi.ofRat_sound 32620 100000 (by decide)
def d_rhoF375_lit_r10 : DyadicHi := ⟨3955922578, -33⟩
private theorem d_rhoF375_lit_r10_eq : DyadicHi.ofRat 46053 100000 = d_rhoF375_lit_r10 := by decide
private theorem d_rhoF375_lit_r10_ge_rat : (46053 : ℝ) / (100000 : ℝ) ≤ d_rhoF375_lit_r10.toReal := by
  rw [← d_rhoF375_lit_r10_eq]; exact DyadicHi.ofRat_sound 46053 100000 (by decide)
def d_rhoF2125_lit_r10 : DyadicHi := ⟨4054577977, -32⟩
private theorem d_rhoF2125_lit_r10_eq : DyadicHi.ofRat 94403 100000 = d_rhoF2125_lit_r10 := by decide
private theorem d_rhoF2125_lit_r10_ge_rat : (94403 : ℝ) / (100000 : ℝ) ≤ d_rhoF2125_lit_r10.toReal := by
  rw [← d_rhoF2125_lit_r10_eq]; exact DyadicHi.ofRat_sound 94403 100000 (by decide)
def d_S2_BASE_r10 : DyadicHi := ⟨3693634346, -33⟩
private theorem d_S2_BASE_r10_eq : (DyadicHi.ofRat 1000 1831).mul (DyadicHi.ofRat 787322 1000000) = d_S2_BASE_r10 := by decide
private theorem d_S2_BASE_r10_sound : (1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) ≤ d_S2_BASE_r10.toReal := by
  rw [← d_S2_BASE_r10_eq]
  exact (mul_le_mul (DyadicHi.ofRat_sound 1000 1831 (by decide)) (DyadicHi.ofRat_sound 787322 1000000 (by decide)) (by norm_num) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)

def d_pow2NegEighth : Nat → DyadicHi
  | 0 => ⟨2147483648, -31⟩
  | 1 => ⟨3938502380, -32⟩
  | 2 => ⟨3611622607, -32⟩
  | 3 => ⟨3311872531, -32⟩
  | 4 => ⟨3037000504, -32⟩
  | 5 => ⟨2784941741, -32⟩
  | 6 => ⟨2553802836, -32⟩
  | 7 => ⟨2341847527, -32⟩
  | _ => DyadicHi.one
def d_pow2NegEighths (n : Nat) : DyadicHi := (d_pow2NegEighth (n % 8)).shift (-((n / 8 : Nat) : Int))

private theorem d_pow2NegEighth_sound (r : Nat) (hr : r < 8) : (2 : ℝ) ^ (-((r : ℝ) / 8)) ≤ (d_pow2NegEighth r).toReal := by
  interval_cases r
  · have h1 : (2 : ℝ) ^ (-(((0 : Nat) : ℝ) / 8)) ≤ (1000000000 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((0 : Nat) : ℝ) / 8) * (8 : Nat) = -(((0 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 1000000000 1000000000 = d_pow2NegEighth 0)]; exact DyadicHi.ofRat_sound 1000000000 1000000000 (by decide))
  · have h1 : (2 : ℝ) ^ (-(((1 : Nat) : ℝ) / 8)) ≤ (917004044 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((1 : Nat) : ℝ) / 8) * (8 : Nat) = -(((1 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 917004044 1000000000 = d_pow2NegEighth 1)]; exact DyadicHi.ofRat_sound 917004044 1000000000 (by decide))
  · have h1 : (2 : ℝ) ^ (-(((2 : Nat) : ℝ) / 8)) ≤ (840896416 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((2 : Nat) : ℝ) / 8) * (8 : Nat) = -(((2 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 840896416 1000000000 = d_pow2NegEighth 2)]; exact DyadicHi.ofRat_sound 840896416 1000000000 (by decide))
  · have h1 : (2 : ℝ) ^ (-(((3 : Nat) : ℝ) / 8)) ≤ (771105413 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((3 : Nat) : ℝ) / 8) * (8 : Nat) = -(((3 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 771105413 1000000000 = d_pow2NegEighth 3)]; exact DyadicHi.ofRat_sound 771105413 1000000000 (by decide))
  · have h1 : (2 : ℝ) ^ (-(((4 : Nat) : ℝ) / 8)) ≤ (707106782 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((4 : Nat) : ℝ) / 8) * (8 : Nat) = -(((4 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 707106782 1000000000 = d_pow2NegEighth 4)]; exact DyadicHi.ofRat_sound 707106782 1000000000 (by decide))
  · have h1 : (2 : ℝ) ^ (-(((5 : Nat) : ℝ) / 8)) ≤ (648419778 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((5 : Nat) : ℝ) / 8) * (8 : Nat) = -(((5 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 648419778 1000000000 = d_pow2NegEighth 5)]; exact DyadicHi.ofRat_sound 648419778 1000000000 (by decide))
  · have h1 : (2 : ℝ) ^ (-(((6 : Nat) : ℝ) / 8)) ≤ (594603558 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((6 : Nat) : ℝ) / 8) * (8 : Nat) = -(((6 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 594603558 1000000000 = d_pow2NegEighth 6)]; exact DyadicHi.ofRat_sound 594603558 1000000000 (by decide))
  · have h1 : (2 : ℝ) ^ (-(((7 : Nat) : ℝ) / 8)) ≤ (545253867 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show -(((7 : Nat) : ℝ) / 8) * (8 : Nat) = -(((7 : Nat) : ℝ)) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 545253867 1000000000 = d_pow2NegEighth 7)]; exact DyadicHi.ofRat_sound 545253867 1000000000 (by decide))

private theorem d_pow2NegEighths_sound (n : Nat) : (2 : ℝ) ^ (-((n : ℝ) / 8)) ≤ (d_pow2NegEighths n).toReal := by
  unfold d_pow2NegEighths
  have h1 := d_pow2NegEighth_sound (n % 8) (Nat.mod_lt n (by decide))
  have hsplit : (2 : ℝ) ^ (-((n : ℝ) / 8)) = (2 : ℝ) ^ (-(((n % 8 : Nat) : ℝ) / 8)) * (2 : ℝ) ^ (-((n / 8 : Nat) : Int)) := by
    have hdiv : (n : ℝ) = 8 * ((n / 8 : Nat) : ℝ) + ((n % 8 : Nat) : ℝ) := by exact_mod_cast (Nat.div_add_mod n 8).symm
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast (2 : ℝ) (n / 8), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; linarith
  rw [hsplit]
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (DyadicHi.shift_sound _ _)

def d_boost21 (bn bd : Nat) : DyadicHi :=
  if bn = 1 ∧ bd = 1 then ⟨2147483648, -31⟩
  else if bn = 6 ∧ bd = 5 then ⟨2661393494, -32⟩
  else if bn = 4 ∧ bd = 3 then ⟨4036692556, -33⟩
  else if bn = 24 ∧ bd = 17 then ⟨3474271605, -33⟩
  else if bn = 16 ∧ bd = 11 then ⟨3212408025, -33⟩
  else if bn = 3 ∧ bd = 2 then ⟨2963127247, -33⟩
  else DyadicHi.one

def d_boost29 (bn bd : Nat) : DyadicHi :=
  if bn = 1 ∧ bd = 1 then ⟨2147483648, -31⟩
  else if bn = 6 ∧ bd = 5 then ⟨2217827911, -32⟩
  else if bn = 4 ∧ bd = 3 then ⟨3027519415, -33⟩
  else if bn = 24 ∧ bd = 17 then ⟨2460942388, -33⟩
  else if bn = 16 ∧ bd = 11 then ⟨2208530518, -33⟩
  else if bn = 3 ∧ bd = 2 then ⟨3950836340, -34⟩
  else DyadicHi.one

private theorem d_boost21_sound (bn bd : Nat) (hbd : 0 < bd) (hbn : bd ≤ bn) :
    ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) ≤ (d_boost21 bn bd).toReal := by
  unfold d_boost21; split_ifs with h0 h1 h2 h3 h4 h5
  · rcases h0 with ⟨rfl, rfl⟩
    have h1 : (((1 : Nat) : ℝ) / ((1 : Nat) : ℝ)) ^ (21 / 8 : ℝ) ≤ (1000000000 : ℝ) / 1000000000 := by
      rw [Nat.cast_one, div_one, Real.one_rpow]; norm_num
    refine h1.trans ?_
    rw [← (by decide : DyadicHi.ofRat 1000000000 1000000000 = ⟨2147483648, -31⟩)]
    exact DyadicHi.ofRat_sound 1000000000 1000000000 (by decide)
  · rcases h1 with ⟨rfl, rfl⟩
    have h1 : ((5 : ℝ) / (6 : ℝ)) ^ (21 / 8 : ℝ) ≤ (619653960 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (21 / 8 : ℝ) * (8 : Nat) = ((21 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 619653960 1000000000 = ⟨2661393494, -32⟩)]; exact DyadicHi.ofRat_sound 619653960 1000000000 (by decide))
  · rcases h2 with ⟨rfl, rfl⟩
    have h1 : ((3 : ℝ) / (4 : ℝ)) ^ (21 / 8 : ℝ) ≤ (469932863 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (21 / 8 : ℝ) * (8 : Nat) = ((21 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 469932863 1000000000 = ⟨4036692556, -33⟩)]; exact DyadicHi.ofRat_sound 469932863 1000000000 (by decide))
  · rcases h3 with ⟨rfl, rfl⟩
    have h1 : ((17 : ℝ) / (24 : ℝ)) ^ (21 / 8 : ℝ) ≤ (404458447 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (21 / 8 : ℝ) * (8 : Nat) = ((21 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 404458447 1000000000 = ⟨3474271605, -33⟩)]; exact DyadicHi.ofRat_sound 404458447 1000000000 (by decide))
  · rcases h4 with ⟨rfl, rfl⟩
    have h1 : ((11 : ℝ) / (16 : ℝ)) ^ (21 / 8 : ℝ) ≤ (373973514 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (21 / 8 : ℝ) * (8 : Nat) = ((21 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 373973514 1000000000 = ⟨3212408025, -33⟩)]; exact DyadicHi.ofRat_sound 373973514 1000000000 (by decide))
  · rcases h5 with ⟨rfl, rfl⟩
    have h1 : ((2 : ℝ) / (3 : ℝ)) ^ (21 / 8 : ℝ) ≤ (344953412 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (21 / 8 : ℝ) * (8 : Nat) = ((21 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 344953412 1000000000 = ⟨2963127247, -33⟩)]; exact DyadicHi.ofRat_sound 344953412 1000000000 (by decide))
  · rw [DyadicHi.toReal_one]
    have hle1 : (bd : ℝ) / (bn : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < bn by omega))]; exact_mod_cast hbn
    exact Real.rpow_le_one (by positivity) hle1 (by norm_num)

private theorem d_boost29_sound (bn bd : Nat) (hbd : 0 < bd) (hbn : bd ≤ bn) :
    ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) ≤ (d_boost29 bn bd).toReal := by
  unfold d_boost29; split_ifs with h0 h1 h2 h3 h4 h5
  · rcases h0 with ⟨rfl, rfl⟩
    have h1 : (((1 : Nat) : ℝ) / ((1 : Nat) : ℝ)) ^ (29 / 8 : ℝ) ≤ (1000000000 : ℝ) / 1000000000 := by
      rw [Nat.cast_one, div_one, Real.one_rpow]; norm_num
    refine h1.trans ?_
    rw [← (by decide : DyadicHi.ofRat 1000000000 1000000000 = ⟨2147483648, -31⟩)]
    exact DyadicHi.ofRat_sound 1000000000 1000000000 (by decide)
  · rcases h1 with ⟨rfl, rfl⟩
    have h1 : ((5 : ℝ) / (6 : ℝ)) ^ (29 / 8 : ℝ) ≤ (516378300 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (29 / 8 : ℝ) * (8 : Nat) = ((29 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 516378300 1000000000 = ⟨2217827911, -32⟩)]; exact DyadicHi.ofRat_sound 516378300 1000000000 (by decide))
  · rcases h2 with ⟨rfl, rfl⟩
    have h1 : ((3 : ℝ) / (4 : ℝ)) ^ (29 / 8 : ℝ) ≤ (352449647 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (29 / 8 : ℝ) * (8 : Nat) = ((29 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 352449647 1000000000 = ⟨3027519415, -33⟩)]; exact DyadicHi.ofRat_sound 352449647 1000000000 (by decide))
  · rcases h3 with ⟨rfl, rfl⟩
    have h1 : ((17 : ℝ) / (24 : ℝ)) ^ (29 / 8 : ℝ) ≤ (286491400 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (29 / 8 : ℝ) * (8 : Nat) = ((29 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 286491400 1000000000 = ⟨2460942388, -33⟩)]; exact DyadicHi.ofRat_sound 286491400 1000000000 (by decide))
  · rcases h4 with ⟨rfl, rfl⟩
    have h1 : ((11 : ℝ) / (16 : ℝ)) ^ (29 / 8 : ℝ) ≤ (257106791 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (29 / 8 : ℝ) * (8 : Nat) = ((29 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 257106791 1000000000 = ⟨2208530518, -33⟩)]; exact DyadicHi.ofRat_sound 257106791 1000000000 (by decide))
  · rcases h5 with ⟨rfl, rfl⟩
    have h1 : ((2 : ℝ) / (3 : ℝ)) ^ (29 / 8 : ℝ) ≤ (229968942 : ℝ) / 1000000000 :=
      le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (29 / 8 : ℝ) * (8 : Nat) = ((29 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
    exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 229968942 1000000000 = ⟨3950836340, -34⟩)]; exact DyadicHi.ofRat_sound 229968942 1000000000 (by decide))
  · rw [DyadicHi.toReal_one]
    have hle1 : (bd : ℝ) / (bn : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (show 0 < bn by omega))]; exact_mod_cast hbn
    exact Real.rpow_le_one (by positivity) hle1 (by norm_num)

def d_B375_43_r10 : DyadicHi := ⟨2920583285, -33⟩
private theorem d_B375_43_r10_sound : (3 / 4 : ℝ) ^ (30 / 8 : ℝ) ≤ d_B375_43_r10.toReal := by
  have h1 : (3 / 4 : ℝ) ^ (30 / 8 : ℝ) ≤ (340000643 : ℝ) / 1000000000 :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (30 / 8 : ℝ) * (8 : Nat) = ((30 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 340000643 1000000000 = d_B375_43_r10)]; exact DyadicHi.ofRat_sound 340000643 1000000000 (by decide))

def d_B2125_43_r10 : DyadicHi := ⟨2330585535, -32⟩
private theorem d_B2125_43_r10_sound : (3 / 4 : ℝ) ^ (17 / 8 : ℝ) ≤ d_B2125_43_r10.toReal := by
  have h1 : (3 / 4 : ℝ) ^ (17 / 8 : ℝ) ≤ (542631730 : ℝ) / 1000000000 :=
    le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) (by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num), show (17 / 8 : ℝ) * (8 : Nat) = ((17 : Nat) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  exact h1.trans (by rw [← (by decide : DyadicHi.ofRat 542631730 1000000000 = d_B2125_43_r10)]; exact DyadicHi.ofRat_sound 542631730 1000000000 (by decide))

def d_fineS10 : Nat → DyadicHi
  | 0 => ⟨2147483648, -31⟩
  | 1 => ⟨2500000000, -28⟩
  | 2 => ⟨3869835264, -26⟩
  | 3 => ⟨2259801992, -23⟩
  | _ => DyadicHi.one
def d_fineInvS7 : Nat → DyadicHi
  | 0 => ⟨2147483648, -31⟩
  | 1 => ⟨3602879707, -34⟩
  | 2 => ⟨4021990415, -36⟩
  | 3 => ⟨2734283239, -37⟩
  | _ => DyadicHi.one

private theorem d_fineS10_sound (f : Nat) (hf : f < 4) : (((4 + f : Nat) : ℝ) / 4) ^ 10 ≤ (d_fineS10 f).toReal := by
  interval_cases f
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 4 4 (by decide)) 10).trans (DyadicHi.pow_sound _ 10 (by decide))
    rw [(by decide : (DyadicHi.ofRat 4 4).pow 10 = d_fineS10 0)] at h1; simpa only [Nat.cast_ofNat] using h1
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 5 4 (by decide)) 10).trans (DyadicHi.pow_sound _ 10 (by decide))
    rw [(by decide : (DyadicHi.ofRat 5 4).pow 10 = d_fineS10 1)] at h1; simpa only [Nat.cast_ofNat] using h1
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 6 4 (by decide)) 10).trans (DyadicHi.pow_sound _ 10 (by decide))
    rw [(by decide : (DyadicHi.ofRat 6 4).pow 10 = d_fineS10 2)] at h1; simpa only [Nat.cast_ofNat] using h1
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 7 4 (by decide)) 10).trans (DyadicHi.pow_sound _ 10 (by decide))
    rw [(by decide : (DyadicHi.ofRat 7 4).pow 10 = d_fineS10 3)] at h1; simpa only [Nat.cast_ofNat] using h1

private theorem d_fineInvS7_sound (f : Nat) (hf : f < 4) : (4 / ((4 + f : Nat) : ℝ)) ^ 7 ≤ (d_fineInvS7 f).toReal := by
  interval_cases f
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 4 4 (by decide)) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    rw [(by decide : (DyadicHi.ofRat 4 4).pow 7 = d_fineInvS7 0)] at h1; simpa only [Nat.cast_ofNat] using h1
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 4 5 (by decide)) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    rw [(by decide : (DyadicHi.ofRat 4 5).pow 7 = d_fineInvS7 1)] at h1; simpa only [Nat.cast_ofNat] using h1
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 4 6 (by decide)) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    rw [(by decide : (DyadicHi.ofRat 4 6).pow 7 = d_fineInvS7 2)] at h1; simpa only [Nat.cast_ofNat] using h1
  · have h1 := (pow_le_pow_left₀ (by norm_num) (DyadicHi.ofRat_sound 4 7 (by decide)) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    rw [(by decide : (DyadicHi.ofRat 4 7).pow 7 = d_fineInvS7 3)] at h1; simpa only [Nat.cast_ofNat] using h1

def d_rhoB_lo : Nat → DyadicHi
  | 0 => ⟨1, 0⟩
  | 1 => ⟨2802036664, -33⟩
  | 2 => ⟨3656097440, -35⟩
  | 3 => ⟨2385237970, -36⟩
  | 4 => ⟨3112258504, -38⟩
  | 5 => ⟨4060874897, -40⟩
  | 6 => ⟨2649314783, -41⟩
  | 7 => ⟨3456825929, -43⟩
  | 8 => ⟨2255233237, -44⟩
  | 9 => ⟨2942628328, -46⟩
  | 10 => ⟨3839541443, -48⟩
  | 11 => ⟨2504916838, -49⟩
  | 12 => ⟨3268415491, -51⟩
  | 13 => ⟨4264628533, -53⟩
  | 14 => ⟨2782243656, -54⟩
  | 15 => ⟨3630271522, -56⟩
  | _ => DyadicHi.one
def d_rhoB_hi : Nat → DyadicHi
  | 0 => ⟨1, 0⟩
  | 1 => ⟨2368389142, -57⟩
  | 2 => ⟨2612018552, -83⟩
  | 3 => ⟨2880709422, -109⟩
  | 4 => ⟨3177039752, -135⟩
  | 5 => ⟨3503852735, -161⟩
  | 6 => ⟨3864284034, -187⟩
  | 7 => ⟨4261791868, -213⟩
  | 8 => ⟨2350095098, -238⟩
  | 9 => ⟨2591842652, -264⟩
  | 10 => ⟨2858458085, -290⟩
  | 11 => ⟨3152499484, -316⟩
  | 12 => ⟨3476788080, -342⟩
  | 13 => ⟨3834435315, -368⟩
  | 14 => ⟨4228872697, -394⟩
  | 15 => ⟨2331942362, -419⟩
  | 16 => ⟨2571822596, -445⟩
  | 17 => ⟨2836378623, -471⟩
  | 18 => ⟨3128148771, -497⟩
  | 19 => ⟨3449932479, -523⟩
  | 20 => ⟨3804817155, -549⟩
  | 21 => ⟨4196207802, -575⟩
  | 22 => ⟨2313929842, -600⟩
  | 23 => ⟨2551957180, -626⟩
  | 24 => ⟨2814469709, -652⟩
  | 25 => ⟨3103986149, -678⟩
  | 26 => ⟨3423284317, -704⟩
  | 27 => ⟨3775427774, -730⟩
  | _ => DyadicHi.one
def d_rhoB_pow (k : Nat) : DyadicHi :=
  if k < 448 then dyMulFast (d_rhoB_hi (k / 16)) (d_rhoB_lo (k % 16)) else DyadicHi.one
private theorem d_rhoB_lo_eq : ∀ r < 16, d_rhoB_lit_r10.pow r = d_rhoB_lo r := by decide
private theorem d_rhoB_hi_eq : ∀ q < 28, d_rhoB_lit_r10.pow (16 * q) = d_rhoB_hi q := by decide
private theorem d_rhoB_pow_sound (k : Nat) : rhoB4625_R9 ^ k ≤ (d_rhoB_pow k).toReal := by
  have hbase : rhoB4625_R9 ≤ d_rhoB_lit_r10.toReal := (le_of_eq (by unfold rhoB4625_R9; norm_num)).trans d_rhoB_lit_r10_ge_rat
  have hnn : 0 ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
  have hle1 : rhoB4625_R9 ≤ 1 := by unfold rhoB4625_R9; norm_num
  unfold d_rhoB_pow; split_ifs with hk
  · have hq : k / 16 < 28 := by omega
    have hr : k % 16 < 16 := Nat.mod_lt k (by decide)
    have h1 : rhoB4625_R9 ^ (16 * (k / 16)) ≤ (d_rhoB_hi (k / 16)).toReal := by
      rw [← d_rhoB_hi_eq (k / 16) hq]
      exact (pow_le_pow_left₀ hnn hbase (16 * (k / 16))).trans (DyadicHi.pow_sound _ _ (by omega))
    have h2 : rhoB4625_R9 ^ (k % 16) ≤ (d_rhoB_lo (k % 16)).toReal := by
      rw [← d_rhoB_lo_eq (k % 16) hr]
      exact (pow_le_pow_left₀ hnn hbase (k % 16)).trans (DyadicHi.pow_sound _ _ (by omega))
    have hsplit : rhoB4625_R9 ^ k = rhoB4625_R9 ^ (16 * (k / 16)) * rhoB4625_R9 ^ (k % 16) := by
      rw [← pow_add, Nat.div_add_mod]
    rw [hsplit]
    exact (mul_le_mul h1 h2 (pow_nonneg hnn _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  · rw [DyadicHi.toReal_one]; exact pow_le_one₀ hnn hle1

def d_rhoF375_lo : Nat → DyadicHi
  | 0 => ⟨1, 0⟩
  | 1 => ⟨3955922578, -33⟩
  | 2 => ⟨3643642051, -34⟩
  | 3 => ⟨3356012948, -35⟩
  | 4 => ⟨3091089287, -36⟩
  | 5 => ⟨2847078699, -37⟩
  | 6 => ⟨2622330308, -38⟩
  | 7 => ⟨2415323554, -39⟩
  | 8 => ⟨2224657913, -40⟩
  | 9 => ⟨4098086836, -42⟩
  | 10 => ⟨3774583862, -43⟩
  | 11 => ⟨3476618213, -44⟩
  | 12 => ⟨3202173972, -45⟩
  | 13 => ⟨2949394359, -46⟩
  | 14 => ⟨2716569170, -47⟩
  | 15 => ⟨2502123200, -48⟩
  | _ => DyadicHi.one
def d_rhoF375_hi : Nat → DyadicHi
  | 0 => ⟨1, 0⟩
  | 1 => ⟨2304605595, -49⟩
  | 2 => ⟨2473223465, -67⟩
  | 3 => ⟨2654178364, -85⟩
  | 4 => ⟨2848372939, -103⟩
  | 5 => ⟨3056775878, -121⟩
  | 6 => ⟨3280426744, -139⟩
  | 7 => ⟨3520441162, -157⟩
  | 8 => ⟨3778016381, -175⟩
  | 9 => ⟨4054437247, -193⟩
  | 10 => ⟨2175541307, -210⟩
  | 11 => ⟨2334716110, -228⟩
  | 12 => ⟨2505537035, -246⟩
  | 13 => ⟨2688856177, -264⟩
  | 14 => ⟨2885587974, -282⟩
  | 15 => ⟨3096713773, -300⟩
  | 16 => ⟨3323286720, -318⟩
  | 17 => ⟨3566437014, -336⟩
  | 18 => ⟨3827377547, -354⟩
  | 19 => ⟨4107409953, -372⟩
  | 20 => ⟨2203965551, -389⟩
  | 21 => ⟨2365220032, -407⟩
  | 22 => ⟨2538272794, -425⟩
  | 23 => ⟨2723987066, -443⟩
  | 24 => ⟨2923289237, -461⟩
  | 25 => ⟨3137173472, -479⟩
  | 26 => ⟨3366706677, -497⟩
  | 27 => ⟨3613033818, -515⟩
  | _ => DyadicHi.one
def d_rhoF375_pow (k : Nat) : DyadicHi :=
  if k < 448 then dyMulFast (d_rhoF375_hi (k / 16)) (d_rhoF375_lo (k % 16)) else DyadicHi.one
private theorem d_rhoF375_lo_eq : ∀ r < 16, d_rhoF375_lit_r10.pow r = d_rhoF375_lo r := by decide
private theorem d_rhoF375_hi_eq : ∀ q < 28, d_rhoF375_lit_r10.pow (16 * q) = d_rhoF375_hi q := by decide
private theorem d_rhoF375_pow_sound (k : Nat) : rhoF375_R8 ^ k ≤ (d_rhoF375_pow k).toReal := by
  have hbase : rhoF375_R8 ≤ d_rhoF375_lit_r10.toReal := (le_of_eq (by unfold rhoF375_R8; norm_num)).trans d_rhoF375_lit_r10_ge_rat
  have hnn : 0 ≤ rhoF375_R8 := by unfold rhoF375_R8; norm_num
  have hle1 : rhoF375_R8 ≤ 1 := by unfold rhoF375_R8; norm_num
  unfold d_rhoF375_pow; split_ifs with hk
  · have hq : k / 16 < 28 := by omega
    have hr : k % 16 < 16 := Nat.mod_lt k (by decide)
    have h1 : rhoF375_R8 ^ (16 * (k / 16)) ≤ (d_rhoF375_hi (k / 16)).toReal := by
      rw [← d_rhoF375_hi_eq (k / 16) hq]
      exact (pow_le_pow_left₀ hnn hbase (16 * (k / 16))).trans (DyadicHi.pow_sound _ _ (by omega))
    have h2 : rhoF375_R8 ^ (k % 16) ≤ (d_rhoF375_lo (k % 16)).toReal := by
      rw [← d_rhoF375_lo_eq (k % 16) hr]
      exact (pow_le_pow_left₀ hnn hbase (k % 16)).trans (DyadicHi.pow_sound _ _ (by omega))
    have hsplit : rhoF375_R8 ^ k = rhoF375_R8 ^ (16 * (k / 16)) * rhoF375_R8 ^ (k % 16) := by
      rw [← pow_add, Nat.div_add_mod]
    rw [hsplit]
    exact (mul_le_mul h1 h2 (pow_nonneg hnn _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  · rw [DyadicHi.toReal_one]; exact pow_le_one₀ hnn hle1

def d_rhoF2125_lo : Nat → DyadicHi
  | 0 => ⟨1, 0⟩
  | 1 => ⟨4054577977, -32⟩
  | 2 => ⟨3827643249, -32⟩
  | 3 => ⟨3613410057, -32⟩
  | 4 => ⟨3411167498, -32⟩
  | 5 => ⟨3220244454, -32⟩
  | 6 => ⟨3040007373, -32⟩
  | 7 => ⟨2869858161, -32⟩
  | 8 => ⟨2709232201, -32⟩
  | 9 => ⟨2557596476, -32⟩
  | 10 => ⟨2414447802, -32⟩
  | 11 => ⟨2279311159, -32⟩
  | 12 => ⟨2151738114, -32⟩
  | 13 => ⟨4062610665, -33⟩
  | 14 => ⟨3835226347, -33⟩
  | 15 => ⟨3620568730, -33⟩
  | _ => DyadicHi.one
def d_rhoF2125_hi : Nat → DyadicHi
  | 0 => ⟨1, 0⟩
  | 1 => ⟨3417925499, -33⟩
  | 2 => ⟨2719977572, -34⟩
  | 3 => ⟨2164552152, -35⟩
  | 4 => ⟨3445091654, -37⟩
  | 5 => ⟨2741596339, -38⟩
  | 6 => ⟨2181756318, -39⟩
  | 7 => ⟨3472473731, -41⟩
  | 8 => ⟨2763386934, -42⟩
  | 9 => ⟨2199097226, -43⟩
  | 10 => ⟨3500073442, -45⟩
  | 11 => ⟨2785350725, -46⟩
  | 12 => ⟨2216575962, -47⟩
  | 13 => ⟨3527892522, -49⟩
  | 14 => ⟨2807489086, -50⟩
  | 15 => ⟨2234193622, -51⟩
  | 16 => ⟨3555932710, -53⟩
  | 17 => ⟨2829803406, -54⟩
  | 18 => ⟨2251951308, -55⟩
  | 19 => ⟨3584195767, -57⟩
  | 20 => ⟨2852295084, -58⟩
  | 21 => ⟨2269850136, -59⟩
  | 22 => ⟨3612683461, -61⟩
  | 23 => ⟨2874965530, -62⟩
  | 24 => ⟨2287891226, -63⟩
  | 25 => ⟨3641397580, -65⟩
  | 26 => ⟨2897816161, -66⟩
  | 27 => ⟨2306075709, -67⟩
  | _ => DyadicHi.one
def d_rhoF2125_pow (k : Nat) : DyadicHi :=
  if k < 448 then dyMulFast (d_rhoF2125_hi (k / 16)) (d_rhoF2125_lo (k % 16)) else DyadicHi.one
private theorem d_rhoF2125_lo_eq : ∀ r < 16, d_rhoF2125_lit_r10.pow r = d_rhoF2125_lo r := by decide
private theorem d_rhoF2125_hi_eq : ∀ q < 28, d_rhoF2125_lit_r10.pow (16 * q) = d_rhoF2125_hi q := by decide
private theorem d_rhoF2125_pow_sound (k : Nat) : rhoF2125_R8 ^ k ≤ (d_rhoF2125_pow k).toReal := by
  have hbase : rhoF2125_R8 ≤ d_rhoF2125_lit_r10.toReal := (le_of_eq (by unfold rhoF2125_R8; norm_num)).trans d_rhoF2125_lit_r10_ge_rat
  have hnn : 0 ≤ rhoF2125_R8 := by unfold rhoF2125_R8; norm_num
  have hle1 : rhoF2125_R8 ≤ 1 := by unfold rhoF2125_R8; norm_num
  unfold d_rhoF2125_pow; split_ifs with hk
  · have hq : k / 16 < 28 := by omega
    have hr : k % 16 < 16 := Nat.mod_lt k (by decide)
    have h1 : rhoF2125_R8 ^ (16 * (k / 16)) ≤ (d_rhoF2125_hi (k / 16)).toReal := by
      rw [← d_rhoF2125_hi_eq (k / 16) hq]
      exact (pow_le_pow_left₀ hnn hbase (16 * (k / 16))).trans (DyadicHi.pow_sound _ _ (by omega))
    have h2 : rhoF2125_R8 ^ (k % 16) ≤ (d_rhoF2125_lo (k % 16)).toReal := by
      rw [← d_rhoF2125_lo_eq (k % 16) hr]
      exact (pow_le_pow_left₀ hnn hbase (k % 16)).trans (DyadicHi.pow_sound _ _ (by omega))
    have hsplit : rhoF2125_R8 ^ k = rhoF2125_R8 ^ (16 * (k / 16)) * rhoF2125_R8 ^ (k % 16) := by
      rw [← pow_add, Nat.div_add_mod]
    rw [hsplit]
    exact (mul_le_mul h1 h2 (pow_nonneg hnn _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  · rw [DyadicHi.toReal_one]; exact pow_le_one₀ hnn hle1

/-! ### Section 6b: Computable `DyadicHi` Evaluators & Soundness (`evalGlobalR10`) -/

private theorem add_dyadic_bound {a b c : ℝ} {x y : DyadicHi}
    (hc : c ≤ a + b) (ha : a ≤ x.toReal * (2 : ℝ) ^ 256) (hb : b ≤ y.toReal * (2 : ℝ) ^ 256) :
    c ≤ (x.add y).toReal * (2 : ℝ) ^ 256 :=
  hc.trans ((add_le_add ha hb).trans ((le_of_eq (add_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (DyadicHi.add_sound x y) (by positivity))))

private theorem cA1_eq_rat : (13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ) = (156577559767213 : ℝ) / 15120000000000 := by
  unfold C4625_ALL; simp only [Fin.sum_univ_eight]; unfold pieceC; norm_num
private theorem cA2_eq_rat : (13 / 24 : ℝ) * 8 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ) = (145585881181 : ℝ) / 339843750 := by
  unfold C4625_MAX pieceC; norm_num
private theorem cE1_eq_rat : (13 / 24 : ℝ) * (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ) = (291040898161 : ℝ) / 59062500000 := by
  unfold C4625_L pieceC; norm_num
private theorem cE2_eq_rat : (13 / 24 : ℝ) * 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ) = (145585881181 : ℝ) / 1359375000 := by
  unfold C4625_MAX pieceC; norm_num
private theorem cO1_eq_rat : (13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ) = (156577559767213 : ℝ) / 15120000000000 :=
  cA1_eq_rat
private theorem cO2_eq_rat : (13 / 24 : ℝ) * 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ) = (145585881181 : ℝ) / 679687500 := by
  unfold C4625_MAX pieceC; norm_num
private theorem p1ETight_eq_rat : (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024 = (17457496048063 : ℝ) / 780000000000 := by
  unfold C4625_L C4625_MAX pieceC; norm_num
private theorem p1OTight_eq_rat : (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024 = (146681564730541 : ℝ) / 3120000000000 := by
  unfold C4625_ALL C4625_MAX; simp only [Fin.sum_univ_eight]; unfold pieceC; norm_num
private theorem p1EFull_eq_rat : (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) = (2957887975177 : ℝ) / 12187500000 := by
  unfold C4625_L C4625_MAX pieceC; norm_num
private theorem p1OFull_eq_rat : (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) = (1521460239636661 : ℝ) / 3120000000000 := by
  unfold C4625_ALL C4625_MAX; simp only [Fin.sum_univ_eight]; unfold pieceC; norm_num
private theorem ttA_eq_rat : (13 * 319 * 319 : ℝ) / (24 * 420 * 840 * 2) = (1322893 : ℝ) / 16934400 := by norm_num
private theorem ttB_eq_rat : (13 * 319 : ℝ) / (24 * 840) = (4147 : ℝ) / 20160 := by norm_num
private theorem cfwd375_eq_rat : (61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ) = (48461243744 : ℝ) / 13096000000 := by norm_num
private theorem cfwd2125_eq_rat : (10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ) = (18433231384 : ℝ) / 215840000 := by norm_num

/-- Computable `S3` balanced evaluator (`kind`: `0 = A`, `1 = E`, `2 = O`). -/
def evalS3BalR10 (Lb h bn bd cong kind : Nat) (d_invT0 : DyadicHi) : DyadicHi :=
  if isBalEmpty Lb h bn bd then DyadicHi.zero
  else if h < 12 then DyadicHi.one
  else
    let p21 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (21 * h) else dyMulFast (d_pow2NegEighths (21 * h)) (d_boost21 bn bd)
    let p29 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (29 * h) else dyMulFast (d_pow2NegEighths (29 * h)) (d_boost29 bn bd)
    let sSum :=
      if kind = 0 then dyAddFast (dyMulFast d_cA1_r10 p21) (dyMulFast d_cA2_r10 p29)
      else if kind = 1 then dyAddFast ((dyMulFast d_cE1_r10 p21).shift (-(cong : Int))) (dyMulFast d_cE2_r10 p29)
      else dyAddFast ((dyMulFast d_cO1_r10 p21).shift (-(cong : Int))) (dyMulFast d_cO2_r10 p29)
    dyMulFast (dyMulFast sSum (d_rhoB_pow Lb)) d_invT0

private theorem evalS3BalR10_sound_A (Lb h bn bd : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (d_invT0 : DyadicHi) (hinv : 1 / T0 ≤ d_invT0.toReal) (hbd : 0 < bd) (hbn : bd ≤ bn) :
    (if isBalEmpty Lb h bn bd then 0
     else if h < 12 then 1
     else
       ((((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
          ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) +
         ((13 / 24 : ℝ) * 8 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
          ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8))) *
        rhoB4625_R9 ^ Lb / T0)) ≤ (evalS3BalR10 Lb h bn bd 0 0 d_invT0).toReal := by
  unfold evalS3BalR10; dsimp only
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, if_pos hemp, DyadicHi.toReal_zero]
  · rw [if_neg hemp, if_neg hemp]
    by_cases hh12 : h < 12
    · rw [if_pos hh12, if_pos hh12, DyadicHi.toReal_one]
    · rw [if_neg hh12, if_neg hh12, if_pos rfl]
      set p21 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (21 * h) else dyMulFast (d_pow2NegEighths (21 * h)) (d_boost21 bn bd)
      set p29 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (29 * h) else dyMulFast (d_pow2NegEighths (29 * h)) (d_boost29 bn bd)
      have h21 : (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) ≤ p21.toReal := by
        have h1 : (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) ≤ (d_pow2NegEighths (21 * h)).toReal := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using d_pow2NegEighths_sound (21 * h)
        dsimp only [p21]; split_ifs with h11
        · rcases h11 with ⟨rfl, rfl⟩; simp [h1]
        · exact (mul_le_mul h1 (d_boost21_sound bn bd hbd hbn) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have h29 : (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) ≤ p29.toReal := by
        have h1 : (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) ≤ (d_pow2NegEighths (29 * h)).toReal := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using d_pow2NegEighths_sound (29 * h)
        dsimp only [p29]; split_ifs with h11
        · rcases h11 with ⟨rfl, rfl⟩; simp [h1]
        · exact (mul_le_mul h1 (d_boost29_sound bn bd hbd hbn) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      rw [cA1_eq_rat, cA2_eq_rat]
      have ht1 : (156577559767213 : ℝ) / 15120000000000 * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) ≤
          (dyMulFast d_cA1_r10 p21).toReal := by
        rw [show (156577559767213 : ℝ) / 15120000000000 * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) =
            ((156577559767213 : ℝ) / 15120000000000) * ((2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ)) by ring]
        exact (mul_le_mul d_cA1_r10_ge_rat h21 (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have ht2 : (145585881181 : ℝ) / 339843750 * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) ≤
          (dyMulFast d_cA2_r10 p29).toReal := by
        rw [show (145585881181 : ℝ) / 339843750 * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) =
            ((145585881181 : ℝ) / 339843750) * ((2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ)) by ring]
        exact (mul_le_mul d_cA2_r10_ge_rat h29 (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have hsum := (add_le_add ht1 ht2).trans (dyAddFast_sound _ _)
      have hrb := d_rhoB_pow_sound Lb
      have hrb_nn : 0 ≤ rhoB4625_R9 ^ Lb := by unfold rhoB4625_R9; positivity
      have hmul1 := (mul_le_mul hsum hrb hrb_nn (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      rw [div_eq_mul_inv, ← one_div]
      exact (mul_le_mul hmul1 hinv (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)

private theorem evalS3BalR10_sound_E (Lb h bn bd cong : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (d_invT0 : DyadicHi) (hinv : 1 / T0 ≤ d_invT0.toReal) (hbd : 0 < bd) (hbn : bd ≤ bn) :
    (if isBalEmpty Lb h bn bd then 0
     else if h < 12 then 1
     else
       ((((13 / 24 : ℝ) * (1 / 12 : ℝ) * C4625_L * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
          ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
         ((13 / 24 : ℝ) * 2 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
          ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8))) *
        rhoB4625_R9 ^ Lb / T0)) ≤ (evalS3BalR10 Lb h bn bd cong 1 d_invT0).toReal := by
  unfold evalS3BalR10; dsimp only
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, if_pos hemp, DyadicHi.toReal_zero]
  · rw [if_neg hemp, if_neg hemp]
    by_cases hh12 : h < 12
    · rw [if_pos hh12, if_pos hh12, DyadicHi.toReal_one]
    · rw [if_neg hh12, if_neg hh12, if_neg Nat.one_ne_zero, if_pos rfl]
      set p21 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (21 * h) else dyMulFast (d_pow2NegEighths (21 * h)) (d_boost21 bn bd)
      set p29 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (29 * h) else dyMulFast (d_pow2NegEighths (29 * h)) (d_boost29 bn bd)
      have h21 : (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) ≤ p21.toReal := by
        have h1 : (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) ≤ (d_pow2NegEighths (21 * h)).toReal := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using d_pow2NegEighths_sound (21 * h)
        dsimp only [p21]; split_ifs with h11
        · rcases h11 with ⟨rfl, rfl⟩; simp [h1]
        · exact (mul_le_mul h1 (d_boost21_sound bn bd hbd hbn) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have h29 : (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) ≤ p29.toReal := by
        have h1 : (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) ≤ (d_pow2NegEighths (29 * h)).toReal := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using d_pow2NegEighths_sound (29 * h)
        dsimp only [p29]; split_ifs with h11
        · rcases h11 with ⟨rfl, rfl⟩; simp [h1]
        · exact (mul_le_mul h1 (d_boost29_sound bn bd hbd hbn) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      rw [cE1_eq_rat, cE2_eq_rat]
      have ht1a : (291040898161 : ℝ) / 59062500000 * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) ≤
          (dyMulFast d_cE1_r10 p21).toReal := by
        rw [show (291040898161 : ℝ) / 59062500000 * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) =
            ((291040898161 : ℝ) / 59062500000) * ((2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ)) by ring]
        exact (mul_le_mul d_cE1_r10_ge_rat h21 (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have ht1 := (mul_le_mul_of_nonneg_right ht1a (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(cong : Int)))).trans (DyadicHi.shift_sound _ _)
      have ht2 : (145585881181 : ℝ) / 1359375000 * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) ≤
          (dyMulFast d_cE2_r10 p29).toReal := by
        rw [show (145585881181 : ℝ) / 1359375000 * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) =
            ((145585881181 : ℝ) / 1359375000) * ((2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ)) by ring]
        exact (mul_le_mul d_cE2_r10_ge_rat h29 (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have hsum := (add_le_add ht1 ht2).trans (dyAddFast_sound _ _)
      have hrb := d_rhoB_pow_sound Lb
      have hrb_nn : 0 ≤ rhoB4625_R9 ^ Lb := by unfold rhoB4625_R9; positivity
      have hmul1 := (mul_le_mul hsum hrb hrb_nn (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      rw [div_eq_mul_inv, ← one_div]
      exact (mul_le_mul hmul1 hinv (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)

private theorem evalS3BalR10_sound_O (Lb h bn bd cong : Nat) (T0 : ℝ) (hT0 : 0 < T0)
    (d_invT0 : DyadicHi) (hinv : 1 / T0 ≤ d_invT0.toReal) (hbd : 0 < bd) (hbn : bd ≤ bn) :
    (if isBalEmpty Lb h bn bd then 0
     else if h < 12 then 1
     else
       ((((13 / 24 : ℝ) * (1 / 6 : ℝ) * C4625_ALL * (8 / 21 : ℝ) * (1003 / 1000 : ℝ)) *
          ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * (2 : ℝ) ^ (-(cong : Int)) +
         ((13 / 24 : ℝ) * 4 * C4625_MAX * (8 / 29 : ℝ) * (1004 / 1000 : ℝ)) *
          ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8))) *
        rhoB4625_R9 ^ Lb / T0)) ≤ (evalS3BalR10 Lb h bn bd cong 2 d_invT0).toReal := by
  unfold evalS3BalR10; dsimp only
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, if_pos hemp, DyadicHi.toReal_zero]
  · rw [if_neg hemp, if_neg hemp]
    by_cases hh12 : h < 12
    · rw [if_pos hh12, if_pos hh12, DyadicHi.toReal_one]
    · rw [if_neg hh12, if_neg hh12, if_neg (by decide : (2 : Nat) ≠ 0), if_neg (by decide : (2 : Nat) ≠ 1)]
      set p21 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (21 * h) else dyMulFast (d_pow2NegEighths (21 * h)) (d_boost21 bn bd)
      set p29 := if bn = 1 ∧ bd = 1 then d_pow2NegEighths (29 * h) else dyMulFast (d_pow2NegEighths (29 * h)) (d_boost29 bn bd)
      have h21 : (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) ≤ p21.toReal := by
        have h1 : (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) ≤ (d_pow2NegEighths (21 * h)).toReal := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using d_pow2NegEighths_sound (21 * h)
        dsimp only [p21]; split_ifs with h11
        · rcases h11 with ⟨rfl, rfl⟩; simp [h1]
        · exact (mul_le_mul h1 (d_boost21_sound bn bd hbd hbn) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have h29 : (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) ≤ p29.toReal := by
        have h1 : (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) ≤ (d_pow2NegEighths (29 * h)).toReal := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using d_pow2NegEighths_sound (29 * h)
        dsimp only [p29]; split_ifs with h11
        · rcases h11 with ⟨rfl, rfl⟩; simp [h1]
        · exact (mul_le_mul h1 (d_boost29_sound bn bd hbd hbn) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      rw [cO1_eq_rat, cO2_eq_rat]
      have ht1a : (156577559767213 : ℝ) / 15120000000000 * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) ≤
          (dyMulFast d_cO1_r10 p21).toReal := by
        rw [show (156577559767213 : ℝ) / 15120000000000 * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ) * (2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) =
            ((156577559767213 : ℝ) / 15120000000000) * ((2 : ℝ) ^ (-(21 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (21 / 8 : ℝ)) by ring]
        exact (mul_le_mul d_cO1_r10_ge_rat h21 (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have ht1 := (mul_le_mul_of_nonneg_right ht1a (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(cong : Int)))).trans (DyadicHi.shift_sound _ _)
      have ht2 : (145585881181 : ℝ) / 679687500 * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) ≤
          (dyMulFast d_cO2_r10 p29).toReal := by
        rw [show (145585881181 : ℝ) / 679687500 * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ) * (2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) =
            ((145585881181 : ℝ) / 679687500) * ((2 : ℝ) ^ (-(29 * (h : ℝ) / 8)) * ((bd : ℝ) / (bn : ℝ)) ^ (29 / 8 : ℝ)) by ring]
        exact (mul_le_mul d_cO2_r10_ge_rat h29 (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have hsum := (add_le_add ht1 ht2).trans (dyAddFast_sound _ _)
      have hrb := d_rhoB_pow_sound Lb
      have hrb_nn : 0 ≤ rhoB4625_R9 ^ Lb := by unfold rhoB4625_R9; positivity
      have hmul1 := (mul_le_mul hsum hrb hrb_nn (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      rw [div_eq_mul_inv, ← one_div]
      exact (mul_le_mul hmul1 hinv (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)

/-- Computable harmonic balanced evaluator (`is_O = false` for E, `true` for O). -/
def evalHarmBalR10 (Lb h bn bd cong : Nat) (is_O : Bool) : DyadicHi :=
  if isBalEmpty Lb h bn bd then DyadicHi.zero
  else if h < 3 then DyadicHi.one
  else
    let hi_oct := 129 - Lb / 2
    if hi_oct ≤ h then DyadicHi.zero
    else
      let base := if is_O then d_HARM_O_r10 else d_HARM_E_r10
      dyAddFast ((dyMulFast base (d_natR10 (hi_oct - h))).shift (-(cong : Int))) (d_HARM_REM_r10.shift (1 - (h : Int)))

private theorem evalHarmBalR10_sound (Lb h bn bd cong : Nat) (is_O : Bool) :
    let hi_oct := 129 - Lb / 2
    (if isBalEmpty Lb h bn bd then 0
     else if h < 3 then 1
     else if hi_oct ≤ h then 0
     else (if is_O then (319 / 640 : ℝ) else (319 / 1280 : ℝ)) * ((hi_oct - h : Nat) : ℝ) * (2 : ℝ) ^ (-(cong : Int)) +
          (63 / 32 : ℝ) * (2 : ℝ) ^ ((1 : Int) - (h : Int))) ≤ (evalHarmBalR10 Lb h bn bd cong is_O).toReal := by
  intro hi_oct; unfold evalHarmBalR10; dsimp only
  by_cases hemp : isBalEmpty Lb h bn bd = true
  · rw [if_pos hemp, if_pos hemp, DyadicHi.toReal_zero]
  · rw [if_neg hemp, if_neg hemp]
    by_cases hh3 : h < 3
    · rw [if_pos hh3, if_pos hh3, DyadicHi.toReal_one]
    · rw [if_neg hh3, if_neg hh3]
      by_cases hhi : hi_oct ≤ h
      · rw [if_pos hhi, if_pos hhi, DyadicHi.toReal_zero]
      · rw [if_neg hhi, if_neg hhi]
        have hbase : (if is_O then (319 / 640 : ℝ) else (319 / 1280 : ℝ)) ≤
            (if is_O then d_HARM_O_r10 else d_HARM_E_r10).toReal := by
          cases is_O
          · simpa using d_HARM_E_r10_ge_rat
          · simpa using d_HARM_O_r10_ge_rat
        have ht1a := (mul_le_mul hbase (d_natR10_sound (hi_oct - h)) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
        have ht1 := (mul_le_mul_of_nonneg_right ht1a (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(cong : Int)))).trans (DyadicHi.shift_sound _ _)
        have ht2 := (mul_le_mul_of_nonneg_right d_HARM_REM_r10_ge_rat (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : Int) - (h : Int)))).trans (DyadicHi.shift_sound _ _)
        exact (add_le_add ht1 ht2).trans (dyAddFast_sound _ _)

/-- Computable tick-`t` C1 double harmonic evaluator (handles ALL `hV`, including `hV = 0`). -/
def evalTightTickTR10 (s_div hV : Nat) : DyadicHi :=
  if 255 < s_div + hV then DyadicHi.zero
  else
    let K := 255 - s_div - hV
    let t1 := dyMulFast d_TT_A_r10 (d_natR10 ((K + 1) * (K + 2)))
    let t2 := dyMulFast d_TT_B_r10 (d_natR10 (K + 1))
    let core := (dyAddFast t1 t2).shift (-(s_div : Int))
    if hV = 0 then dyMulFast (d_natR10 3) core else core

private theorem evalTightTickTR10_sound (m s_div hV : Nat) (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ s_div ∣ (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      2 ^ hV ≤ (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).v) :
    (S.card : ℝ) ≤ (evalTightTickTR10 s_div hV).toReal * (2 : ℝ) ^ 256 := by
  have hb := tick_t_c1_card_bound m s_div hV S hS
  unfold evalTightTickTR10; dsimp only
  by_cases hgt : 255 < s_div + hV
  · rw [if_pos hgt] at hb; rw [if_pos hgt, DyadicHi.toReal_zero, zero_mul]; exact hb
  · rw [if_neg hgt] at hb; rw [if_neg hgt]
    set K := 255 - s_div - hV
    have ht1 : ((13 * 319 * 319 : ℝ) / (24 * 420 * 840 * 2)) * (((K + 1) * (K + 2) : Nat) : ℝ) ≤
        (dyMulFast d_TT_A_r10 (d_natR10 ((K + 1) * (K + 2)))).toReal := by
      rw [ttA_eq_rat]
      exact (mul_le_mul d_TT_A_r10_ge_rat (d_natR10_sound _) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    have ht2 : ((13 * 319 : ℝ) / (24 * 840)) * ((K + 1 : Nat) : ℝ) ≤
        (dyMulFast d_TT_B_r10 (d_natR10 (K + 1))).toReal := by
      rw [ttB_eq_rat]
      exact (mul_le_mul d_TT_B_r10_ge_rat (d_natR10_sound _) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    have hsum := (add_le_add ht1 ht2).trans (dyAddFast_sound _ _)
    have hcore : (2 : ℝ) ^ (-(s_div : Int)) *
        (((13 * 319 * 319 : ℝ) / (24 * 420 * 840 * 2)) * (((K + 1) * (K + 2) : Nat) : ℝ) +
         ((13 * 319 : ℝ) / (24 * 840)) * ((K + 1 : Nat) : ℝ)) ≤
        ((dyAddFast (dyMulFast d_TT_A_r10 (d_natR10 ((K + 1) * (K + 2)))) (dyMulFast d_TT_B_r10 (d_natR10 (K + 1)))).shift (-(s_div : Int))).toReal := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans (DyadicHi.shift_sound _ _)
    split_ifs with hh0
    · rw [if_pos hh0] at hb
      have h3 := (mul_le_mul (by simpa only [Nat.cast_ofNat] using d_natR10_sound 3) hcore (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
      refine hb.trans ((le_of_eq ?_).trans hmul); ring
    · rw [if_neg hh0, one_mul] at hb
      have hmul := mul_le_mul_of_nonneg_right hcore (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
      refine hb.trans ((le_of_eq ?_).trans hmul); ring

/-- Dual-Tree `+1` 1-candidate optimizer over `s = ((4 + f)/4) * 2^(-e_s)` (`f ∈ {0..3}`). -/
def optDtCand (A_d B_d : DyadicHi) (e_s : Int) (f : Nat) : DyadicHi :=
  dyAddFast (dyMulFast (A_d.shift (-10 * e_s)) (d_fineS10 f)) (dyMulFast (B_d.shift (7 * e_s)) (d_fineInvS7 f))

def bitLen32 (m : Nat) : Nat :=
  if 2147483648 ≤ m then 32
  else if 1073741824 ≤ m then 31
  else bitLen m

def log16Top (m b : Nat) : Int :=
  let top :=
    if b = 32 then m / 268435456
    else if b = 31 then m / 134217728
    else if 4 ≤ b then m / 2 ^ (b - 4)
    else m
  match top with
  | 8 => 1 | 9 => 3 | 10 => 6 | 11 => 8 | 12 => 10 | 13 => 12 | 14 => 13 | 15 => 15
  | _ => 0

def optDtAB (A_d B_d : DyadicHi) : DyadicHi :=
  let bA := bitLen32 A_d.m
  let bB := bitLen32 B_d.m
  let z : Int := 16 * (A_d.e - B_d.e + ((bA : Int) - (bB : Int))) + log16Top A_d.m bA - log16Top B_d.m bB
  let q : Int := Int.ediv z 272
  let r : Int := z - 272 * q
  if r < 17 then optDtCand A_d B_d q 0
  else if r < 73 then optDtCand A_d B_d (q + 1) 3
  else if r < 139 then optDtCand A_d B_d (q + 1) 2
  else if r < 218 then optDtCand A_d B_d (q + 1) 1
  else optDtCand A_d B_d (q + 1) 0

private theorem optDtCand_sound {x A B : ℝ} {A_d B_d : DyadicHi}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ A_d.toReal) (hB : B ≤ B_d.toReal)
    (h : ∀ s : ℝ, 0 < s → x ≤ (2 : ℝ) ^ 256 * (A * s ^ 10 + B / s ^ 7))
    (e_s : Int) (f : Nat) (hf : f < 4) :
    x ≤ (optDtCand A_d B_d e_s f).toReal * (2 : ℝ) ^ 256 := by
  set s : ℝ := (((4 + f : Nat) : ℝ) / 4) * (2 : ℝ) ^ (-e_s)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hx := h s hs
  have hs10 : A * s ^ 10 ≤ (dyMulFast (A_d.shift (-10 * e_s)) (d_fineS10 f)).toReal := by
    have hpow : s ^ 10 = (2 : ℝ) ^ (-10 * e_s) * (((4 + f : Nat) : ℝ) / 4) ^ 10 := by
      dsimp only [s]; rw [mul_pow, mul_comm, ← zpow_natCast ((2 : ℝ) ^ (-e_s)) 10, ← zpow_mul]
      congr 1; congr 1; push_cast; ring
    rw [hpow, ← mul_assoc]
    have h1 := (mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-10 * e_s))).trans (DyadicHi.shift_sound A_d (-10 * e_s))
    exact (mul_le_mul h1 (d_fineS10_sound f hf) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  have hs7 : B / s ^ 7 ≤ (dyMulFast (B_d.shift (7 * e_s)) (d_fineInvS7 f)).toReal := by
    have hpow : B / s ^ 7 = (B * (2 : ℝ) ^ (7 * e_s)) * (4 / ((4 + f : Nat) : ℝ)) ^ 7 := by
      dsimp only [s]
      rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-e_s)) 7, ← zpow_mul, div_pow, div_pow]
      have he : -e_s * (7 : Nat) = -(7 * e_s) := by push_cast; ring
      rw [he, zpow_neg]
      have hne : ((4 + f : Nat) : ℝ) ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ (7 * e_s) ≠ 0 := by positivity
      field_simp
    rw [hpow]
    have h1 := (mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (7 * e_s))).trans (DyadicHi.shift_sound B_d (7 * e_s))
    exact (mul_le_mul h1 (d_fineInvS7_sound f hf) (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  have hsum := (add_le_add hs10 hs7).trans (dyAddFast_sound _ _)
  exact hx.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

private theorem optDtAB_sound {x A B : ℝ} {A_d B_d : DyadicHi}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ A_d.toReal) (hB : B ≤ B_d.toReal)
    (h : ∀ s : ℝ, 0 < s → x ≤ (2 : ℝ) ^ 256 * (A * s ^ 10 + B / s ^ 7)) :
    x ≤ (optDtAB A_d B_d).toReal * (2 : ℝ) ^ 256 := by
  unfold optDtAB; dsimp only
  split_ifs <;> exact optDtCand_sound hA0 hB0 hA hB h _ _ (by decide)

/-- Computable `R2_big` Dual-Tree `+1` single-`s` and range evaluators. -/
def evalR2BigDtSingle (j r_pre sb_h cong : Nat) (is_O : Bool) : DyadicHi :=
  let A_d := (dyMulFast d_S2_BASE_r10 (d_rhoF375_pow (j - 1))).shift ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)
  let cB := if is_O then (if cong + 10 ≤ sb_h then d_P1_O_TIGHT_r10 else d_P1_O_FULL_r10)
            else (if cong + 10 ≤ sb_h then d_P1_E_TIGHT_r10 else d_P1_E_FULL_r10)
  let B_d := (dyMulFast cB (d_pow2NegEighths (5 * sb_h))).shift (-(256 : Int) - (cong : Int))
  optDtAB A_d B_d

def evalR2BigDtTail (j_a r_pre sb0 s_a : Nat) (is_O use_tight : Bool) : DyadicHi :=
  let A_d := (dyMulFast (dyMulFast d_S2_BASE_r10 (d_rhoF375_pow (j_a - 1))) (d_natR10 12)).shift ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)
  let cB := if is_O then (if use_tight then d_P1_O_TIGHT_r10 else d_P1_O_FULL_r10)
            else (if use_tight then d_P1_E_TIGHT_r10 else d_P1_E_FULL_r10)
  let B_d := (dyMulFast (dyMulFast cB (d_natR10 12)) (d_pow2NegEighths (5 * sb0))).shift (-(256 : Int) - ((s_a + 1 : Nat) : Int))
  optDtAB A_d B_d

def evalR2BigDtRange (j0 r_pre sb_base s_lo s_hi : Nat) (is_O : Bool) : DyadicHi :=
  if s_hi < s_lo then DyadicHi.zero
  else
    let s0 := evalR2BigDtSingle (j0 - s_lo) r_pre (max sb_base (s_lo + 1)) (s_lo + 1) is_O
    let s_tail := s_lo + 1
    let tA := if s_tail ≤ s_hi ∧ s_tail + 11 ≤ sb_base then
                evalR2BigDtTail (j0 - s_tail) r_pre sb_base s_tail is_O true
              else DyadicHi.zero
    let s_t2_lo := max s_tail (sb_base - 10)
    let tB := if s_t2_lo ≤ s_hi then
                evalR2BigDtTail (j0 - s_t2_lo) r_pre (max sb_base (s_t2_lo + 1)) s_t2_lo is_O false
              else DyadicHi.zero
    dyAddFast (dyAddFast s0 tA) tB

/-- Computable `R2_big` pure-forward helpers (`v375`, `v2125`) and O(1) side evaluator. -/
def evalR2BigV375 (j r_pre sb_h : Nat) (is_O use_43 : Bool) : DyadicHi :=
  let v := (dyMulFast (dyMulFast d_CFWD375_r10 (d_rhoF375_pow (j - 1))) (d_pow2NegEighths (30 * sb_h))).shift ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)
  if use_43 then dyMulFast v d_B375_43_r10 else v

def evalR2BigV2125 (j r_pre sb_h : Nat) (is_O use_43 : Bool) : DyadicHi :=
  let v := (dyMulFast (dyMulFast d_CFWD2125_r10 (d_rhoF2125_pow (j - 1))) (d_pow2NegEighths (17 * sb_h))).shift ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int)
  if use_43 then dyMulFast v d_B2125_43_r10 else v

def evalR2BigSideO1 (t j0 hE r_pre s_lo s_hi : Nat) (is_O use_43 use_cap_rpre0 : Bool) : DyadicHi :=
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
        let s_top := min s_cut (s_hi - 1)
        if s_lo' ≤ s_top ∧ 1 ≤ s_hi then
          let num_s := 1119 * j0 + 5750 * sb_base
          let s_star := if 960000 < num_s then (num_s - 960000) / 2119 else 0
          if s_lo' ≤ s_star then
            let s_mid := min s_top s_star
            let jm := j0 - s_mid
            let pl := dyMinPick (decide (thr_lo < 130 * sb_base + 83 * jm))
              (dyMulFast (evalR2BigV375 jm r_pre sb_base is_O use_43_base) d_GEOM_F375_r10)
              (dyMulFast (evalR2BigV2125 jm r_pre sb_base is_O use_43_base) d_GEOM_F2125_r10)
            let pr := evalR2BigDtRange j0 r_pre sb_base (s_mid + 1) s_hi is_O
            dyMinR10 pf_all (dyAddFast pl pr)
          else dyMinR10 pf_all (evalR2BigDtRange j0 r_pre sb_base s_lo' s_hi is_O)
        else dyMinR10 pf_all (evalR2BigDtRange j0 r_pre sb_base s_lo' s_hi is_O)

/-- Computable `R2_small` + `R2_big` combined evaluator for a fixed `(j0, hE_E, hE_O, r_pre, s_lo, s_hi)`. -/
def evalR2FixedR (t j0 hE_E hE_O r_pre s_lo s_hi : Nat) (use_43_O use_cap_rpre0 : Bool) : DyadicHi :=
  if s_hi < s_lo then DyadicHi.zero
  else
    let r2_small :=
      if 129 ≤ hE_E then DyadicHi.zero
      else if hE_E < 3 then DyadicHi.one
      else
        let n_s := s_hi - s_lo + 1
        let n_oct := 129 - hE_E
        let t_main := (dyMulFast (d_HARM_E_r10.add d_HARM_O_r10) (d_natR10 n_oct)).shift (-(s_lo : Int))
        let t_rem := (dyMulFast d_HARM_REM_r10 (d_natR10 (2 * n_s))).shift (1 - (hE_E : Int))
        dyAddFast t_main t_rem
    let r2_bigE := evalR2BigSideO1 t j0 hE_E r_pre s_lo s_hi false false use_cap_rpre0
    let r2_bigO := evalR2BigSideO1 t j0 hE_O r_pre s_lo s_hi true use_43_O use_cap_rpre0
    dyAddFast r2_small (dyAddFast r2_bigE r2_bigO)

/-- Computable Regime-2 `2b` loop over `r ∈ [0 .. n - 1]`. -/
def evalR2_2bLoop (t i h L : Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | r + 1 =>
    let prev := evalR2_2bLoop t i h L r
    let hE := h + r + 1
    if 257 ≤ hE then prev
    else
      let s_lo := if r + 1 ≤ L then L - 1 - r else 0
      let s_hi := i - 3 - r
      if s_hi < s_lo ∨ i < r + 3 then prev
      else
        let j0 := i - r - 2
        let term :=
          if r + 1 ≤ L then
            let v_tt := evalTightTickTR10 (L - 1 - r) (h + r)
            if dyLeFast v_tt d_EPS_TT then v_tt
            else dyMinR10 v_tt (evalR2FixedR t j0 hE hE 0 s_lo s_hi true true)
          else
            evalR2FixedR t j0 hE hE (r - L) s_lo s_hi true false
        dyAddFast prev term

/-- Computable `j = 0` + Regime-2 evaluator. -/
def evalR2J0R10 (m i d : Nat) : DyadicHi :=
  let t := 1 + m
  let L := i - t
  let h := 256 - d
  let c2a_t := evalTightTickTR10 L (h - 1)
  let c2a := if dyLeFast c2a_t d_EPS_TT then c2a_t
             else dyMinR10 c2a_t (evalR2FixedR t (i - 1) h (h + 1) 0 L (i - 2) false true)
  let c2b := evalR2_2bLoop t i h L (i - 2)
  let j0_a := (d_natR10 2).shift (-(i : Int))
  let j0_b := if d = 0 then DyadicHi.zero
              else
                let r_max := min (i - 2) (d - 1)
                ((d_natR10 2).shift (-((i - 1 - r_max : Nat) : Int))).add ((d_natR10 (r_max + 1)).shift (-(256 : Int)))
  let j0_c := if i + h < 257 then DyadicHi.one else DyadicHi.zero
  (c2a.add c2b).add ((j0_a.add j0_b).add j0_c)

/-- Computable Case-B loop over `k = 1 .. k_cap` (`acc` over `range k_cap`, `k = idx + 1`). -/
def evalCaseBLoop (L h : Nat) (d_invT0 : DyadicHi) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let k := n + 1
    let Lb := L - k
    let be := boostERat k
    let b1 := dyMinIfLeft (decide (2560 ≤ 21 * h + 13 * Lb)) (evalS3BalR10 Lb h be.1 be.2 k 1 d_invT0) (evalHarmBalR10 Lb h be.1 be.2 k false)
    let b2 := dyMinIfLeft (decide (2560 ≤ 21 * k + 13 * Lb)) (evalS3BalR10 Lb k 3 2 k 1 d_invT0) (evalHarmBalR10 Lb k 3 2 k false)
    let o1 := dyMinIfLeft (decide (2560 ≤ 21 * (h + 1) + 13 * Lb)) (evalS3BalR10 Lb (h + 1) 1 1 k 2 d_invT0) (evalHarmBalR10 Lb (h + 1) 1 1 k true)
    let o2 := dyMinIfLeft (decide (2560 ≤ 21 * (k + 1) + 13 * Lb)) (evalS3BalR10 Lb (k + 1) 3 2 k 2 d_invT0) (evalHarmBalR10 Lb (k + 1) 3 2 k true)
    dyAddFast (dyAddFast (evalCaseBLoop L h d_invT0 n) (dyMinFloor (decide (k + 1 ≤ h)) (decide (h + 2 ≤ k)) b1 b2))
              (dyMinFloor (decide (k + 1 ≤ h)) (decide (h + 2 ≤ k)) o1 o2)

/-- Computable Case-C loop over `s = 0 .. s_cap - 1`. -/
def evalCaseCLoop (L h : Nat) (d_invT0 : DyadicHi) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let s := n
    let cong := s + 1
    let Lb0 := L - s - 2
    let h0 := h + 1
    let c1 := dyMinIfLeft (decide (2560 ≤ 21 * h0 + 13 * Lb0)) (evalS3BalR10 Lb0 h0 1 1 cong 1 d_invT0) (evalHarmBalR10 Lb0 h0 1 1 cong false)
    let c2 := dyMinIfLeft (decide (2560 ≤ 21 * cong + 13 * Lb0)) (evalS3BalR10 Lb0 cong 3 2 cong 1 d_invT0) (evalHarmBalR10 Lb0 cong 3 2 cong false)
    let co1 := dyMinIfLeft (decide (2560 ≤ 21 * h0 + 13 * Lb0)) (evalS3BalR10 Lb0 h0 4 3 cong 2 d_invT0) (evalHarmBalR10 Lb0 h0 4 3 cong true)
    let co2 := dyMinIfLeft (decide (2560 ≤ 21 * (cong + 1) + 13 * Lb0)) (evalS3BalR10 Lb0 (cong + 1) 3 2 cong 2 d_invT0) (evalHarmBalR10 Lb0 (cong + 1) 3 2 cong true)
    let r0_term := dyAddFast (dyMinFloor (decide (cong + 1 ≤ h0)) (decide (h0 + 2 ≤ cong)) c1 c2)
                             (dyMinFloor (decide (cong + 1 ≤ h0)) (decide (h0 + 2 ≤ cong)) co1 co2)
    let rge1_term :=
      if 1 ≤ Lb0 ∧ h + 2 < 129 then
        let Lb1 := Lb0 - 1
        let h1 := h + 2
        let n_r := min Lb0 (129 - h1)
        let s3E_r := (evalS3BalR10 Lb1 h1 1 1 cong 1 d_invT0).shift 1
        let s3O_r := (evalS3BalR10 Lb1 h1 4 3 cong 2 d_invT0).shift 1
        let hmE_r := dyMulFast (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 1 1 cong false) (evalHarmBalR10 0 cong 3 2 cong false)) (d_natR10 n_r)
        let hmO_r := dyMulFast (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 4 3 cong true) (evalHarmBalR10 0 (cong + 1) 3 2 cong true)) (d_natR10 n_r)
        dyAddFast (dyMinIfLeft (decide (2560 ≤ 21 * h1 + 13 * Lb1)) s3E_r hmE_r)
                  (dyMinIfLeft (decide (2560 ≤ 21 * h1 + 13 * Lb1)) s3O_r hmO_r)
      else DyadicHi.zero
    dyAddFast (dyAddFast (evalCaseCLoop L h d_invT0 n) r0_term) rge1_term

/-- Computable late-drop evaluator (`i > 1 + m`, `d ≤ 255`). -/
def evalLateDropR10 (m i d : Nat) (d_invT0 : DyadicHi) : DyadicHi :=
  let t := 1 + m
  let L := i - t
  let h := 256 - d
  let totA := evalS3BalR10 L h 1 1 0 0 d_invT0
  let totB := evalCaseBLoop L h d_invT0 (min L 48)
  let tail49 := (((d_HARM_E_r10.add d_HARM_O_r10).mul (d_natR10 80)).shift (-(48 : Int))).add
                ((d_HARM_REM_r10.mul (d_natR10 4)).shift (-(48 : Int)))
  let totB_tail := if 48 < L then tail49 else DyadicHi.zero
  let s_max_C := L - 1
  let totC := evalCaseCLoop L h d_invT0 (min s_max_C 48)
  let totC_tail :=
    if 48 < s_max_C ∧ h + 1 < 129 then
      let n_r_tail := min (max 1 (L - 49)) (max 1 (129 - (h + 1)))
      tail49.mul (d_natR10 n_r_tail)
    else DyadicHi.zero
  let totABC := (((totA.add totB).add totB_tail).add totC).add totC_tail
  totABC.add (evalR2J0R10 m i d)

/-- Computable drop-range evaluator using `G4_R9` for early drops (`i ≤ 1 + m`) and `R10` for late drops (`i > 1 + m`). -/
def evalDropRangeR10 (S m : Nat) (pw : Nat → Nat) (d_invT0 : DyadicHi) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let prev := evalDropRangeR10 S m pw d_invT0 n
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      let d := 257 - pw n
      let step := if 1 + m < n then evalLateDropR10 m n d d_invT0 else evalBadDropStepK0ZeroG4_R9 S pw n d
      prev.add step
    else prev

/-- Global shared-`T0` evaluator (`S1 + S2_global + BadS_k0_S3 + all early/late drops`). -/
def evalGlobalR10 (S m e tNum tDen : Nat) (pw : Nat → Nat) : DyadicHi :=
  let d_invT0 := ((DyadicHi.ofRat tDen tNum).pow 7).shift (7 * (e : Int))
  (evalK0ZeroQ1_440_R9 S m e tNum tDen).add (evalDropRangeR10 S m pw d_invT0 S)

/-! ### Section 6c: Soundness of `evalR2*`, `evalLateDropR10`, `evalGlobalR10`, and Public Export -/

private theorem evalR2BigDtSingle_sound (is_O : Bool) (m j r_pre sb_h cong : Nat)
    (hj1 : 1 ≤ j) (hjt : j ≤ 1 + m) (hsb : 12 ≤ sb_h) (hc : 1 ≤ cong) (hcs : cong ≤ sb_h)
    (sufList : List (List StepKind)) (hsuf_len : ∀ suf ∈ sufList, suf.length = 1 + m - j)
    (hsuf_card : sufList.length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S : Finset Nat)
    (hS : ∀ x ∈ S,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      2 ^ sb_h ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                 (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - j) ∈ sufList ∧
      (if is_O then
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (2 ^ cong : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                             ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ cong ∣ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u)) :
    (S.card : ℝ) ≤ (evalR2BigDtSingle j r_pre sb_h cong is_O).toReal * (2 : ℝ) ^ 256 := by
  unfold evalR2BigDtSingle; dsimp only
  have hA : (1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j - 1) *
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) ≤
      ((dyMulFast d_S2_BASE_r10 (d_rhoF375_pow (j - 1))).shift ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)).toReal := by
    have h1 := (mul_le_mul d_S2_BASE_r10_sound (d_rhoF375_pow_sound (j - 1))
      (by unfold rhoF375_R8; positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hcB_le : (if is_O then
        if cong + 10 ≤ sb_h then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
        else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
      else
        if cong + 10 ≤ sb_h then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
        else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) ≤
      (if is_O then (if cong + 10 ≤ sb_h then d_P1_O_TIGHT_r10 else d_P1_O_FULL_r10)
       else (if cong + 10 ≤ sb_h then d_P1_E_TIGHT_r10 else d_P1_E_FULL_r10)).toReal := by
    cases is_O <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
    · rw [p1ETight_eq_rat]; exact d_P1_E_TIGHT_r10_ge_rat
    · rw [p1EFull_eq_rat]; exact d_P1_E_FULL_r10_ge_rat
    · rw [p1OTight_eq_rat]; exact d_P1_O_TIGHT_r10_ge_rat
    · rw [p1OFull_eq_rat]; exact d_P1_O_FULL_r10_ge_rat
  have hB : ((if is_O then
        if cong + 10 ≤ sb_h then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
        else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
      else
        if cong + 10 ≤ sb_h then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
        else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) *
      (2 : ℝ) ^ (-((5 * sb_h : Nat) : ℝ) / 8) * (2 : ℝ) ^ (-(256 : Int) - (cong : Int))) ≤
      (((dyMulFast (if is_O then (if cong + 10 ≤ sb_h then d_P1_O_TIGHT_r10 else d_P1_O_FULL_r10)
         else (if cong + 10 ≤ sb_h then d_P1_E_TIGHT_r10 else d_P1_E_FULL_r10)) (d_pow2NegEighths (5 * sb_h)))).shift (-(256 : Int) - (cong : Int))).toReal := by
    have hp := d_pow2NegEighths_sound (5 * sb_h); rw [← neg_div] at hp
    have h1 := (mul_le_mul hcB_le hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hCA_nn : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
  have hCL_nn : 0 ≤ C4625_L := by unfold C4625_L pieceC; norm_num
  have hCM_nn : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  exact optDtAB_sound (by unfold rhoF375_R8; positivity) (by cases is_O <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> positivity) hA hB
    (fun s hs => r2_big_dt_single_bound is_O m j r_pre sb_h cong hj1 hjt hsb hc hcs sufList hsuf_len hsuf_card S hS s hs)

private theorem evalR2BigDtTail_sound (is_O use_tight : Bool) (m j0 s_a s_b r_pre sb_base : Nat)
    (hlo : s_a ≤ s_b) (hj1 : s_b + 1 ≤ j0) (hjt : j0 - s_a ≤ 1 + m) (hsb12 : 12 ≤ sb_base)
    (htight : use_tight = true → s_b + 11 ≤ sb_base)
    (sufOf : Nat → List (List StepKind))
    (hsuf_len : ∀ s ∈ Finset.Icc s_a s_b, ∀ suf ∈ sufOf s, suf.length = 1 + m - (j0 - s))
    (hsuf_card : ∀ s ∈ Finset.Icc s_a s_b, (sufOf s).length = (if is_O then 2 else 1) * 2 ^ r_pre)
    (S_s : Nat → Finset Nat)
    (hSs : ∀ s ∈ Finset.Icc s_a s_b, ∀ x ∈ S_s s,
      x ∈ Finset.Ioo 0 ECDSAAdd.p ∧ x % 2 = 1 ∧ x ∉ S1_tilde_R10 m ∧
      0 < (SkywalkNat.step^[1 + m] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      inBal (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u
            (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      ECDSAAdd.p < 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                        (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      2 ^ max sb_base (s + 1) ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                                 (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s ∧
      (if is_O then
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                                ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ (s + 1) ∣ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u)) :
    let sb0 := if use_tight then sb_base else max sb_base (s_a + 1)
    ((((Finset.Icc s_a s_b).biUnion S_s).card : ℝ)) ≤
      (evalR2BigDtTail (j0 - s_a) r_pre sb0 s_a is_O use_tight).toReal * (2 : ℝ) ^ 256 := by
  intro sb0; unfold evalR2BigDtTail; dsimp only
  have h12 : (12 : ℝ) ≤ (d_natR10 12).toReal := by simpa only [Nat.cast_ofNat] using d_natR10_sound 12
  have hA : 12 * ((1000 / 1831 : ℝ) * (787322 / 1000000 : ℝ) * rhoF375_R8 ^ (j0 - s_a - 1) *
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)) ≤
      ((dyMulFast (dyMulFast d_S2_BASE_r10 (d_rhoF375_pow (j0 - s_a - 1))) (d_natR10 12)).shift ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int)).toReal := by
    have h1 := (mul_le_mul d_S2_BASE_r10_sound (d_rhoF375_pow_sound (j0 - s_a - 1))
      (by unfold rhoF375_R8; positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    have h2 := (mul_le_mul h1 h12 (by norm_num) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    have h3 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int))).trans (DyadicHi.shift_sound _ _)
    exact (le_of_eq (by ring)).trans h3
  set cB : ℝ := if is_O then
    if use_tight then (C4625_ALL / 6) * (931 / 1000 : ℝ) + (2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)) / 1024
    else (C4625_ALL / 6) * (931 / 1000 : ℝ) + 2 * C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
  else
    if use_tight then (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ) / 1024
    else (C4625_L / 12) * (931 / 1000 : ℝ) + C4625_MAX * (8 / 13 : ℝ) * (1004 / 1000 : ℝ)
  have hcB_le : cB ≤ (if is_O then (if use_tight then d_P1_O_TIGHT_r10 else d_P1_O_FULL_r10)
                      else (if use_tight then d_P1_E_TIGHT_r10 else d_P1_E_FULL_r10)).toReal := by
    dsimp only [cB]; cases is_O <;> cases use_tight <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [p1EFull_eq_rat]; exact d_P1_E_FULL_r10_ge_rat
    · rw [p1ETight_eq_rat]; exact d_P1_E_TIGHT_r10_ge_rat
    · rw [p1OFull_eq_rat]; exact d_P1_O_FULL_r10_ge_rat
    · rw [p1OTight_eq_rat]; exact d_P1_O_TIGHT_r10_ge_rat
  have hB : 12 * (cB * (2 : ℝ) ^ (-((5 * sb0 : Nat) : ℝ) / 8) * (2 : ℝ) ^ (-(256 : Int) - ((s_a + 1 : Nat) : Int))) ≤
      ((dyMulFast (dyMulFast (if is_O then (if use_tight then d_P1_O_TIGHT_r10 else d_P1_O_FULL_r10)
          else (if use_tight then d_P1_E_TIGHT_r10 else d_P1_E_FULL_r10)) (d_natR10 12)) (d_pow2NegEighths (5 * sb0))).shift (-(256 : Int) - ((s_a + 1 : Nat) : Int))).toReal := by
    have h1 := (mul_le_mul hcB_le h12 (by norm_num) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    have hp := d_pow2NegEighths_sound (5 * sb0); rw [← neg_div] at hp
    have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
    have h3 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(256 : Int) - ((s_a + 1 : Nat) : Int)))).trans (DyadicHi.shift_sound _ _)
    exact (le_of_eq (by ring)).trans h3
  have hCA_nn : 0 ≤ C4625_ALL := by unfold C4625_ALL; exact div_nonneg (Finset.sum_nonneg (fun i _ => pieceC_nonneg i)) (by norm_num)
  have hCL_nn : 0 ≤ C4625_L := by unfold C4625_L pieceC; norm_num
  have hCM_nn : 0 ≤ C4625_MAX := by unfold C4625_MAX pieceC; norm_num
  have hcB_nn : 0 ≤ cB := by dsimp only [cB]; cases is_O <;> cases use_tight <;> positivity
  exact optDtAB_sound (by unfold rhoF375_R8; positivity) (by positivity) hA hB
    (fun s0 hs0 => r2_big_dt_tail_bound is_O use_tight m j0 s_a s_b r_pre sb_base hlo hj1 hjt hsb12 htight sufOf hsuf_len hsuf_card S_s hSs s0 hs0)

private theorem evalR2BigDtRange_sound (is_O : Bool) (m j0 r_pre sb_base s_lo s_hi : Nat)
    (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m) (hsb12 : 12 ≤ sb_base)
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
      2 ^ max sb_base (s + 1) ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                                 (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufOf s ∧
      (if is_O then
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
         (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                                ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ (s + 1) ∣ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u)) :
    ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤
      (evalR2BigDtRange j0 r_pre sb_base s_lo s_hi is_O).toReal * (2 : ℝ) ^ 256 := by
  unfold evalR2BigDtRange
  by_cases hlt : s_hi < s_lo
  · rw [if_pos hlt, DyadicHi.toReal_zero, zero_mul, Finset.Icc_eq_empty (by omega), Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hlt]; dsimp only
    set s_tail := s_lo + 1
    set s_t2_lo := max s_tail (sb_base - 10)
    let P0 := S_s s_lo
    let PA := if s_tail ≤ s_hi ∧ s_tail + 11 ≤ sb_base then (Finset.Icc s_tail (min s_hi (sb_base - 11))).biUnion S_s else ∅
    let PB := if s_t2_lo ≤ s_hi then (Finset.Icc s_t2_lo s_hi).biUnion S_s else ∅
    have hcov : (Finset.Icc s_lo s_hi).biUnion S_s ⊆ (P0 ∪ PA) ∪ PB := by
      intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
      by_cases h0 : s = s_lo
      · subst h0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hxs)
      by_cases hA : s + 11 ≤ sb_base
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        dsimp only [PA]; rw [if_pos ⟨by omega, by omega⟩]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxs⟩
      · refine Finset.mem_union_right _ ?_
        dsimp only [PB]; rw [if_pos (by dsimp only [s_t2_lo]; omega)]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by dsimp only [s_t2_lo]; omega, hb⟩, hxs⟩
    have hcard : ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤
        ((P0.card : ℝ) + (PA.card : ℝ)) + (PB.card : ℝ) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le P0 PA
      have hnat : ((Finset.Icc s_lo s_hi).biUnion S_s).card ≤ (P0.card + PA.card) + PB.card := by omega
      exact_mod_cast hnat
    have hb0 : (P0.card : ℝ) ≤ (evalR2BigDtSingle (j0 - s_lo) r_pre (max sb_base (s_lo + 1)) (s_lo + 1) is_O).toReal * (2 : ℝ) ^ 256 :=
      evalR2BigDtSingle_sound is_O m (j0 - s_lo) r_pre (max sb_base (s_lo + 1)) (s_lo + 1) (by omega) (by omega)
        (by omega) (by omega) (by omega) (sufOf s_lo) (hsuf_len s_lo (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
        (hsuf_card s_lo (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) (S_s s_lo) (hSs s_lo (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hbA : (PA.card : ℝ) ≤ (if s_tail ≤ s_hi ∧ s_tail + 11 ≤ sb_base then evalR2BigDtTail (j0 - s_tail) r_pre sb_base s_tail is_O true else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
      dsimp only [PA]; split_ifs with hA
      · exact evalR2BigDtTail_sound is_O true m j0 s_tail (min s_hi (sb_base - 11)) r_pre sb_base (by omega) (by omega) (by omega) hsb12
          (fun _ => by omega) sufOf (fun s hs => hsuf_len s (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega, by have := (Finset.mem_Icc.mp hs).2; omega⟩))
          (fun s hs => hsuf_card s (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega, by have := (Finset.mem_Icc.mp hs).2; omega⟩))
          S_s (fun s hs => hSs s (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; omega, by have := (Finset.mem_Icc.mp hs).2; omega⟩))
      · simp [DyadicHi.toReal_zero]
    have hbB : (PB.card : ℝ) ≤ (if s_t2_lo ≤ s_hi then evalR2BigDtTail (j0 - s_t2_lo) r_pre (max sb_base (s_t2_lo + 1)) s_t2_lo is_O false else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
      dsimp only [PB]; split_ifs with hB
      · exact evalR2BigDtTail_sound is_O false m j0 s_t2_lo s_hi r_pre sb_base hB hj1 (by dsimp only [s_t2_lo]; omega) hsb12
          (fun h => Bool.noConfusion h) sufOf (fun s hs => hsuf_len s (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; dsimp only [s_t2_lo] at *; omega, (Finset.mem_Icc.mp hs).2⟩))
          (fun s hs => hsuf_card s (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; dsimp only [s_t2_lo] at *; omega, (Finset.mem_Icc.mp hs).2⟩))
          S_s (fun s hs => hSs s (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hs).1; dsimp only [s_t2_lo] at *; omega, (Finset.mem_Icc.mp hs).2⟩))
      · simp [DyadicHi.toReal_zero]
    exact add_dyadic_fast_bound hcard (add_dyadic_fast_bound le_rfl hb0 hbA) hbB

private theorem evalR2BigV375_sound (j r_pre sb_h : Nat) (is_O use_43 : Bool) :
    ((61552 / 1000 : ℝ) * (787322 / 1000000 : ℝ) / (13096 / 1000 : ℝ)) *
      rhoF375_R8 ^ (j - 1) * (2 : ℝ) ^ (-((30 * sb_h : Nat) : ℝ) / 8) *
      (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
      (if use_43 then (3 / 4 : ℝ) ^ (30 / 8 : ℝ) else 1) ≤
      (evalR2BigV375 j r_pre sb_h is_O use_43).toReal := by
  unfold evalR2BigV375; dsimp only; rw [cfwd375_eq_rat]
  have h1 := (mul_le_mul d_CFWD375_r10_ge_rat (d_rhoF375_pow_sound (j - 1)) (by unfold rhoF375_R8; positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  have hp := d_pow2NegEighths_sound (30 * sb_h); rw [← neg_div] at hp
  have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  have h3 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((704 + r_pre + if is_O then 1 else 0 : Nat) : Int))).trans (DyadicHi.shift_sound _ _)
  cases use_43
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; exact h3
  · simp only [↓reduceIte]; exact (mul_le_mul h3 d_B375_43_r10_sound (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)

private theorem evalR2BigV2125_sound (j r_pre sb_h : Nat) (is_O use_43 : Bool) :
    ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
      rhoF2125_R8 ^ (j - 1) * (2 : ℝ) ^ (-((17 * sb_h : Nat) : ℝ) / 8) *
      (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
      (if use_43 then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) ≤
      (evalR2BigV2125 j r_pre sb_h is_O use_43).toReal := by
  unfold evalR2BigV2125; dsimp only; rw [cfwd2125_eq_rat]
  have h1 := (mul_le_mul d_CFWD2125_r10_ge_rat (d_rhoF2125_pow_sound (j - 1)) (by unfold rhoF2125_R8; positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  have hp := d_pow2NegEighths_sound (17 * sb_h); rw [← neg_div] at hp
  have h2 := (mul_le_mul h1 hp (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
  have h3 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int))).trans (DyadicHi.shift_sound _ _)
  cases use_43
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]; exact h3
  · simp only [↓reduceIte]; exact (mul_le_mul h3 d_B2125_43_r10_sound (by positivity) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)

private theorem evalR2BigSideO1_sound (m j0 hE r_pre s_lo s_hi : Nat) (is_O use_43 use_cap_rpre0 : Bool)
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
         (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                                ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v : Int))
       else
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u <
           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
         2 ^ (s + 1) ∣ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u) ∧
      (use_cap_rpre0 = true → is_O = false → 258 ≤ 2 * hE → j0 - s ≤ 1 + m + 256 - 2 * hE)) :
    ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤
      (evalR2BigSideO1 (1 + m) j0 hE r_pre s_lo s_hi is_O use_43 use_cap_rpre0).toReal * (2 : ℝ) ^ 256 := by
  unfold evalR2BigSideO1; dsimp only
  set s_lo' := if use_cap_rpre0 && !is_O && decide (258 ≤ 2 * hE) then max s_lo (j0 - (1 + m + 256 - 2 * hE)) else s_lo
  have hsub_lo' : (Finset.Icc s_lo s_hi).biUnion S_s ⊆ (Finset.Icc s_lo' s_hi).biUnion S_s := by
    intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨?_, hb⟩, hxs⟩
    dsimp only [s_lo']; split_ifs with hcond
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      have hcap := (hSs s hs x hxs).2.2.2.2.2.2.2.2.2.2 hcond.1.1 hcond.1.2 hcond.2
      omega
    · exact ha
  have hcard_le : ((((Finset.Icc s_lo s_hi).biUnion S_s).card : ℝ)) ≤ ((((Finset.Icc s_lo' s_hi).biUnion S_s).card : ℝ)) := by
    exact_mod_cast Finset.card_le_card hsub_lo'
  have hs_lo_le : s_lo ≤ s_lo' := by dsimp only [s_lo']; split_ifs <;> omega
  by_cases hlt : s_hi < s_lo'
  · rw [if_pos hlt, DyadicHi.toReal_zero, zero_mul]
    have hemp : Finset.Icc s_lo' s_hi = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.biUnion_empty, Finset.card_empty, Nat.cast_zero] at hcard_le
    exact hcard_le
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
          have hsb_eq : sb_base = hE := max_eq_right h43.2
          rw [hsb_eq]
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
      let Q1 := if s_lo' ≤ s_cut then (Finset.Icc s_lo' s_cut).biUnion S_s else ∅
      let Q2 := if s2_lo ≤ s_hi then (Finset.Icc s2_lo s_hi).biUnion S_s else ∅
      have hcovQ : (Finset.Icc s_lo' s_hi).biUnion S_s ⊆ Q1 ∪ Q2 := by
        intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
        by_cases h1 : s ≤ s_cut
        · exact Finset.mem_union_left _ (by dsimp only [Q1]; rw [if_pos (by omega)]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨ha, h1⟩, hxs⟩)
        · exact Finset.mem_union_right _ (by dsimp only [Q2]; rw [if_pos (by dsimp only [s2_lo]; omega)]; exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by dsimp only [s2_lo]; omega, hb⟩, hxs⟩)
      have hexp_le : ∀ sb' : Nat, sb_base ≤ sb' →
          (2 : ℝ) ^ (-((17 * sb' : Nat) : ℝ) / 8) * (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) ≤ (2 : ℝ) ^ (-60 : Int) := by
        intro sb' hsb'
        have hdiv : ((17 * sb_base / 8 : Nat) : ℝ) ≤ ((17 * sb' : Nat) : ℝ) / 8 := by
          have h1 : 8 * (17 * sb_base / 8) ≤ 17 * sb' := (Nat.mul_div_le (17 * sb_base) 8).trans (by omega)
          have h1R : (8 : ℝ) * ((17 * sb_base / 8 : Nat) : ℝ) ≤ ((17 * sb' : Nat) : ℝ) := by exact_mod_cast h1
          linarith
        have hnat : (288 + r_pre + if is_O then 1 else 0 : Nat) + 60 ≤ 17 * sb_base / 8 := by cases is_O <;> simp <;> omega
        have hnatR : ((288 + r_pre + if is_O then 1 else 0 : Nat) : ℝ) + 60 ≤ ((17 * sb_base / 8 : Nat) : ℝ) := by exact_mod_cast hnat
        rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_intCast (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [Int.cast_natCast, Int.cast_neg, Int.cast_ofNat]
        linarith
      have hrho_le : ∀ k : Nat, rhoF2125_R8 ^ k ≤ 1 := fun k => pow_le_one₀ (by unfold rhoF2125_R8; norm_num) (by unfold rhoF2125_R8; norm_num)
      have h43_le : (if use_43_base then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) ≤ 1 := by
        cases use_43_base
        · simp
        · simp only [↓reduceIte]; exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      have hq1 : (Q1.card : ℝ) ≤ (2 : ℝ) ^ (-49 : Int) * (2 : ℝ) ^ 256 := by
        dsimp only [Q1]; split_ifs with h1
        · have hmemI : ∀ s ∈ Finset.Icc s_lo' s_cut, s ∈ Finset.Icc s_lo s_hi := fun s hs => by
            obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hb := r2_big_fwd_geom_lo_2125 m j0 s_lo' s_cut r_pre sb_base is_O use_43_base h1 (by omega) (by omega)
            sufOf (fun s hs => hsuf_len s (hmemI s hs)) (fun s hs => hsuf_card s (hmemI s hs)) S_s (fun s hs x hxs => by
              have hf := hSs s (hmemI s hs) x hxs
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (hsb_sum s (hmemI s hs) x hxs).1, hf.2.2.2.2.2.2.2.2.1⟩)
          have hcore : ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
              rhoF2125_R8 ^ (j0 - s_cut - 1) * (2 : ℝ) ^ (-((17 * sb_base : Nat) : ℝ) / 8) *
              (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) *
              (if use_43_base then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) * (100000 / 5597 : ℝ) ≤ (2 : ℝ) ^ (-49 : Int) := by
            have h1' : rhoF2125_R8 ^ (j0 - s_cut - 1) ≤ 1 := hrho_le _
            have h2' := hexp_le sb_base le_rfl
            have h3' : ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) * (100000 / 5597 : ℝ) ≤ (2 : ℝ) ^ (11 : Int) := by norm_num
            have hpos_r : 0 ≤ rhoF2125_R8 ^ (j0 - s_cut - 1) := by unfold rhoF2125_R8; positivity
            have hpos_43 : 0 ≤ (if use_43_base then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) := by
              cases use_43_base
              · norm_num
              · simp only [↓reduceIte]; positivity
            calc _ = (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) * (100000 / 5597 : ℝ)) *
                     rhoF2125_R8 ^ (j0 - s_cut - 1) * (if use_43_base then (3 / 4 : ℝ) ^ (17 / 8 : ℝ) else 1) *
                     ((2 : ℝ) ^ (-((17 * sb_base : Nat) : ℝ) / 8) * (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int)) := by ring
              _ ≤ (2 : ℝ) ^ (11 : Int) * 1 * 1 * (2 : ℝ) ^ (-60 : Int) :=
                  mul_le_mul (mul_le_mul (mul_le_mul h3' h1' hpos_r (by positivity)) h43_le hpos_43 (by positivity)) h2' (by positivity) (by positivity)
              _ = (2 : ℝ) ^ (-49 : Int) := by norm_num
          exact hb.trans ((mul_le_mul_of_nonneg_left hcore (by positivity)).trans_eq (mul_comm _ _))
        · simp only [Finset.card_empty, Nat.cast_zero]; positivity
      have hq2 : (Q2.card : ℝ) ≤ (2 : ℝ) ^ (-49 : Int) * (2 : ℝ) ^ 256 := by
        dsimp only [Q2]; split_ifs with h2
        · have hmemI : ∀ s ∈ Finset.Icc s2_lo s_hi, s ∈ Finset.Icc s_lo s_hi := fun s hs => by
            obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by dsimp only [s2_lo] at ha; omega, hb⟩
          have hb := r2_big_fwd_geom_hi_2125 m j0 s2_lo s_hi r_pre is_O h2 hj1 (by dsimp only [s2_lo]; omega)
            sufOf (fun s hs => hsuf_len s (hmemI s hs)) (fun s hs => hsuf_card s (hmemI s hs)) S_s (fun s hs x hxs => by
              have hf := hSs s (hmemI s hs) x hxs
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, by exact_mod_cast hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1⟩)
          have hsb2 : sb_base ≤ s2_lo + 1 := by dsimp only [s2_lo, s_cut, sb_base] at h2 ⊢; omega
          have hcore : ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) *
              rhoF2125_R8 ^ (j0 - s2_lo - 1) * (2 : ℝ) ^ (-((17 * (s2_lo + 1) : Nat) : ℝ) / 8) *
              (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int) * (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (-49 : Int) := by
            have h1' : rhoF2125_R8 ^ (j0 - s2_lo - 1) ≤ 1 := hrho_le _
            have h2' := hexp_le (s2_lo + 1) hsb2
            have h3' : ((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) * (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (11 : Int) := by norm_num
            have hpos_r : 0 ≤ rhoF2125_R8 ^ (j0 - s2_lo - 1) := by unfold rhoF2125_R8; positivity
            calc _ = (((10331 / 1000 : ℝ) * (1784264 / 1000000 : ℝ) / (21584 / 100000 : ℝ)) * (4 / 3 : ℝ)) *
                     rhoF2125_R8 ^ (j0 - s2_lo - 1) *
                     ((2 : ℝ) ^ (-((17 * (s2_lo + 1) : Nat) : ℝ) / 8) * (2 : ℝ) ^ ((288 + r_pre + if is_O then 1 else 0 : Nat) : Int)) := by ring
              _ ≤ (2 : ℝ) ^ (11 : Int) * 1 * (2 : ℝ) ^ (-60 : Int) :=
                  mul_le_mul (mul_le_mul h3' h1' hpos_r (by positivity)) h2' (by positivity) (by positivity)
              _ = (2 : ℝ) ^ (-49 : Int) := by norm_num
          exact hb.trans ((mul_le_mul_of_nonneg_left hcore (by positivity)).trans_eq (mul_comm _ _))
        · simp only [Finset.card_empty, Nat.cast_zero]; positivity
      have hcu : ((((Finset.Icc s_lo' s_hi).biUnion S_s).card : ℝ)) ≤ (Q1.card : ℝ) + (Q2.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcovQ).trans (Finset.card_union_le _ _)
      refine hcard_le.trans (hcu.trans ((add_le_add hq1 hq2).trans ?_))
      simp only [DyadicHi.toReal]
      have h2sum : (2 : ℝ) ^ (-49 : Int) + (2 : ℝ) ^ (-49 : Int) = ((2147483648 : Nat) : ℝ) * (2 : ℝ) ^ (-79 : Int) := by norm_num
      linarith [show (2 : ℝ) ^ (-49 : Int) * (2 : ℝ) ^ 256 + (2 : ℝ) ^ (-49 : Int) * (2 : ℝ) ^ 256 =
          ((2 : ℝ) ^ (-49 : Int) + (2 : ℝ) ^ (-49 : Int)) * (2 : ℝ) ^ 256 by ring]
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
      have hdt_range : ∀ a : Nat, s_lo' ≤ a → a ≤ s_hi →
          ((((Finset.Icc a s_hi).biUnion S_s).card : ℝ)) ≤
            (evalR2BigDtRange j0 r_pre sb_base a s_hi is_O).toReal * (2 : ℝ) ^ 256 := by
        intro a ha1 ha2
        have hmemI : ∀ s ∈ Finset.Icc a s_hi, s ∈ Finset.Icc s_lo s_hi := fun s hs => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        exact evalR2BigDtRange_sound is_O m j0 r_pre sb_base a s_hi hj1 (by omega) (by dsimp only [sb_base]; omega)
          sufOf (fun s hs => hsuf_len s (hmemI s hs)) (fun s hs => hsuf_card s (hmemI s hs)) S_s (fun s hs x hxs => by
            have hf := hSs s (hmemI s hs) x hxs
            exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
                   (hsb_sum s (hmemI s hs) x hxs).2, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩)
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
        by_cases hmid : s_lo' ≤ min s_cut (s_hi - 1) ∧ 1 ≤ s_hi
        · rw [if_pos hmid]
          set s_top := min s_cut (s_hi - 1)
          set num_s := 1119 * j0 + 5750 * sb_base
          set s_star := if 960000 < num_s then (num_s - 960000) / 2119 else 0
          by_cases hstar : s_lo' ≤ s_star
          · rw [if_pos hstar]
            refine dyMinR10_sound hpf_all ?_
            set s_mid := min s_top s_star
            have hmid_lo : s_lo' ≤ s_mid := by dsimp only [s_mid]; omega
            have hmid_cut : s_mid ≤ s_cut := by dsimp only [s_mid, s_top]; omega
            have hmid_hi : s_mid + 1 ≤ s_hi := by dsimp only [s_mid, s_top]; omega
            have hcovM : (Finset.Icc s_lo' s_hi).biUnion S_s ⊆
                (Finset.Icc s_lo' s_mid).biUnion S_s ∪ (Finset.Icc (s_mid + 1) s_hi).biUnion S_s := by
              intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
              by_cases h1 : s ≤ s_mid
              · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨ha, h1⟩, hxs⟩)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, hb⟩, hxs⟩)
            have hcu : ((((Finset.Icc s_lo' s_hi).biUnion S_s).card : ℝ)) ≤
                ((((Finset.Icc s_lo' s_mid).biUnion S_s).card : ℝ)) + ((((Finset.Icc (s_mid + 1) s_hi).biUnion S_s).card : ℝ)) := by
              exact_mod_cast (Finset.card_le_card hcovM).trans (Finset.card_union_le _ _)
            have hpl := hpf_lo_bound (decide (thr_lo < 130 * sb_base + 83 * (j0 - s_mid))) s_mid hmid_lo hmid_cut
            have hpr := hdt_range (s_mid + 1) (by omega) hmid_hi
            exact add_dyadic_fast_bound hcu hpl hpr
          · rw [if_neg hstar]
            exact dyMinR10_sound hpf_all (hdt_range s_lo' le_rfl (by omega))
        · rw [if_neg hmid]
          exact dyMinR10_sound hpf_all (hdt_range s_lo' le_rfl (by omega))

private theorem evalR2FixedR_sound (m j0 hE_E hE_O r_pre s_lo s_hi : Nat) (use_43_O use_cap_rpre0 : Bool)
    (hj1 : s_hi + 1 ≤ j0) (hjt : j0 - s_lo ≤ 1 + m) (hhEO : hE_E ≤ hE_O)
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
      2 ^ hE_E ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                 (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufE s ∧
      (use_cap_rpre0 = true → 258 ≤ 2 * hE_E → j0 - s ≤ 1 + m + 256 - 2 * hE_E))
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
      (if use_43_O then 4 else 1) * 2 ^ hE_O ≤ (if use_43_O then 3 else 1) *
        ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
         (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ∧
      traceKinds (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)) (1 + m - (j0 - s)) ∈ sufO s) :
    ((((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card : ℝ)) ≤
      (evalR2FixedR (1 + m) j0 hE_E hE_O r_pre s_lo s_hi use_43_O use_cap_rpre0).toReal * (2 : ℝ) ^ 256 := by
  unfold evalR2FixedR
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
      intro x hx; rcases Finset.mem_union.mp hx with hE | hO
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hE
        by_cases h4 : 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, h4⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, by omega⟩⟩))
      · obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hO
        by_cases h4 : 4 * ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u *
                           (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v) ≤ ECDSAAdd.p
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, h4⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, by omega⟩⟩))
    have hsm_le : ((((Finset.Icc s_lo s_hi).biUnion SmE ∪ (Finset.Icc s_lo s_hi).biUnion SmO).card : ℝ)) ≤
        (if 129 ≤ hE_E then DyadicHi.zero
         else if hE_E < 3 then DyadicHi.one
         else dyAddFast ((dyMulFast (d_HARM_E_r10.add d_HARM_O_r10) (d_natR10 (129 - hE_E))).shift (-(s_lo : Int)))
              ((dyMulFast d_HARM_REM_r10 (d_natR10 (2 * (s_hi - s_lo + 1)))).shift (1 - (hE_E : Int)))).toReal * (2 : ℝ) ^ 256 := by
      have hb := r2_small_range_bound j0 hE_E s_lo s_hi (by omega) hj1 SmE SmO
        (fun s hs x hx => by
          have hf := hSE s hs x (Finset.mem_filter.mp hx).1
          have halive_j := iter_alive_of_u_ne_zero _ (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
          exact ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩)
        (fun s hs x hx => by
          have hf := hSO s hs x (Finset.mem_filter.mp hx).1
          have halive_j := iter_alive_of_u_ne_zero _ (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
          have hge_E : 2 ^ hE_E ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                                  (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v := by
            have hpow : 2 ^ hE_E ≤ 2 ^ hE_O := Nat.pow_le_pow_right (by decide) hhEO
            have h := hf.2.2.2.2.2.2.2.2.1; cases use_43_O <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
          exact ⟨hf.1, hf.2.1, halive_j, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hge_E⟩)
      split_ifs with h129 hh3
      · rw [if_pos h129, mul_zero] at hb; simpa [DyadicHi.toReal_zero] using hb
      · rw [if_neg h129, if_pos hh3, mul_one] at hb; simpa [DyadicHi.toReal_one] using hb
      · rw [if_neg h129, if_neg hh3] at hb
        have h1 := (add_le_add d_HARM_E_r10_ge_rat d_HARM_O_r10_ge_rat).trans (DyadicHi.add_sound _ _)
        have h2 := (mul_le_mul h1 (d_natR10_sound (129 - hE_E)) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
        have h3 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(s_lo : Int)))).trans (DyadicHi.shift_sound _ _)
        have h4 := (mul_le_mul d_HARM_REM_r10_ge_rat (d_natR10_sound (2 * (s_hi - s_lo + 1))) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
        have h5 := (mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : Int) - (hE_E : Int)))).trans (DyadicHi.shift_sound _ _)
        have h6 := (add_le_add h3 h5).trans (dyAddFast_sound _ _)
        exact hb.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (mul_comm _ _))
    have hbgE_le : ((((Finset.Icc s_lo s_hi).biUnion BgE).card : ℝ)) ≤
        (evalR2BigSideO1 (1 + m) j0 hE_E r_pre s_lo s_hi false false use_cap_rpre0).toReal * (2 : ℝ) ^ 256 :=
      evalR2BigSideO1_sound m j0 hE_E r_pre s_lo s_hi false false use_cap_rpre0 hj1 hjt sufE hsufE_len hsufE_card BgE (fun s hs x hx => by
        have hf := hSE s hs x (Finset.mem_filter.mp hx).1
        have halive_j := iter_alive_of_u_ne_zero _ (by have := (Finset.mem_Icc.mp hs).1; omega : j0 - s ≤ 1 + m) (Nat.ne_of_gt hf.2.2.2.1)
        have hfloor := bal_E_cong_floor hf.2.2.2.2.1 halive_j hf.2.2.2.2.2.2.1
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2,
               by simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hf.2.2.2.2.2.2.2.1,
               by omega, hf.2.2.2.2.2.2.2.2.1, ⟨hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩, fun hc _ h2 => hf.2.2.2.2.2.2.2.2.2 hc h2⟩)
    have hbgO_le : ((((Finset.Icc s_lo s_hi).biUnion BgO).card : ℝ)) ≤
        (evalR2BigSideO1 (1 + m) j0 hE_O r_pre s_lo s_hi true use_43_O use_cap_rpre0).toReal * (2 : ℝ) ^ 256 :=
      evalR2BigSideO1_sound m j0 hE_O r_pre s_lo s_hi true use_43_O use_cap_rpre0 hj1 hjt sufO hsufO_len hsufO_card BgO (fun s hs x hx => by
        have hf := hSO s hs x (Finset.mem_filter.mp hx).1
        have hfloor := bal_O_cong_floor hf.2.2.2.2.1 hf.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.1
        have h2pow : 2 ^ (s + 1) ≤ (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u +
                                   (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).v := by
          rw [pow_succ'] at hfloor; omega
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, (Finset.mem_filter.mp hx).2,
               hf.2.2.2.2.2.2.2.2.1, h2pow, hf.2.2.2.2.2.2.2.2.2, ⟨hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1⟩, fun _ h => Bool.noConfusion h⟩)
    have hcard : ((((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card : ℝ)) ≤
        ((((Finset.Icc s_lo s_hi).biUnion SmE ∪ (Finset.Icc s_lo s_hi).biUnion SmO).card : ℝ)) +
        (((((Finset.Icc s_lo s_hi).biUnion BgE).card : ℝ)) + ((((Finset.Icc s_lo s_hi).biUnion BgO).card : ℝ))) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ((Finset.Icc s_lo s_hi).biUnion BgE) ((Finset.Icc s_lo s_hi).biUnion BgO)
      have hnat : ((Finset.Icc s_lo s_hi).biUnion S_E ∪ (Finset.Icc s_lo s_hi).biUnion S_O).card ≤
          ((Finset.Icc s_lo s_hi).biUnion SmE ∪ (Finset.Icc s_lo s_hi).biUnion SmO).card +
          (((Finset.Icc s_lo s_hi).biUnion BgE).card + ((Finset.Icc s_lo s_hi).biUnion BgO).card) := by omega
      exact_mod_cast hnat
    exact add_dyadic_fast_bound hcard hsm_le (add_dyadic_fast_bound le_rfl hbgE_le hbgO_le)

/-- Helper: concrete facts extracted when a balanced state `z_j` transitions to `z_{j+1}` in `C1`. -/
private theorem step_bal_to_c1_facts {j x : Nat}
    (halive_j1 : 0 < (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hbal : inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
                  (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v)
    (hc1 : inC1 (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u
                (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).v) :
    let zj := SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)
    let zj1 := SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)
    (zj.u % 2 = 0 ∧ stepKind zj = .E ∧ zj.u = 2 * zj1.u ∧ zj.v = zj1.v ∧ zj.u < zj.v) ∨
    (zj.u % 2 = 1 ∧ (stepKind zj = .O0 ∨ stepKind zj = .O1) ∧ zj.u ≠ zj.v ∧
     ((zj.u : Int) - (zj.v : Int) = 2 * (zj1.u : Int) ∨ (zj.u : Int) - (zj.v : Int) = -(2 * (zj1.u : Int))) ∧
     zj.u + zj.v = 2 * (zj1.u + zj1.v) ∧ 2 * zj1.v ≤ zj.u + zj.v) := by
  intro zj zj1
  have halive_j : 0 < zj.u := iter_alive_of_u_ne_zero _ (by omega : j ≤ j + 1) (Nat.ne_of_gt halive_j1)
  have hval_j : zj.v % 2 = 1 := (SkywalkNat.iter_valid j (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd).2.1
  have hst : zj1 = SkywalkNat.step zj := Function.iterate_succ_apply' SkywalkNat.step j _
  by_cases he : zj.u % 2 = 0
  · left
    have hsk : stepKind zj = .E := by unfold stepKind; simp [he]
    have hst' : zj1 = ⟨zj.u / 2, zj.v⟩ := by rw [hst]; unfold SkywalkNat.step; rw [if_neg (Nat.ne_of_gt halive_j), if_pos he]
    have hc1' : 2 * (zj.u / 2) < zj.v := by change 2 * zj1.u < zj1.v at hc1; rw [hst'] at hc1; exact hc1
    refine ⟨he, hsk, by rw [hst']; dsimp only; omega, by rw [hst'], by omega⟩
  · right
    have huodd : zj.u % 2 = 1 := by omega
    by_cases hge : zj.v ≤ zj.u
    · have hsk : stepKind zj = .O0 := by unfold stepKind; simp [he, hge]
      have hst' : zj1 = ⟨(zj.u - zj.v) / 2, zj.v⟩ := by
        rw [hst]; unfold SkywalkNat.step; rw [if_neg (Nat.ne_of_gt halive_j), if_neg he, if_pos hge]
      have hne : zj.u ≠ zj.v := by intro heq; change 0 < zj1.u at halive_j1; rw [hst', heq, Nat.sub_self, Nat.zero_div] at halive_j1; dsimp only at halive_j1; omega
      have h2u : 2 * zj1.u = zj.u - zj.v := by rw [hst']; dsimp only; omega
      refine ⟨huodd, Or.inl hsk, hne, Or.inl (by omega), by rw [hst']; dsimp only; omega, by rw [hst']; dsimp only; omega⟩
    · have hsk : stepKind zj = .O1 := by unfold stepKind; simp [he, hge]
      have hst' : zj1 = ⟨(zj.v - zj.u) / 2, zj.u⟩ := by
        rw [hst]; unfold SkywalkNat.step; rw [if_neg (Nat.ne_of_gt halive_j), if_neg he, if_neg hge]
      have hne : zj.u ≠ zj.v := by omega
      have h2u : 2 * zj1.u = zj.v - zj.u := by rw [hst']; dsimp only; omega
      refine ⟨huodd, Or.inr hsk, hne, Or.inr (by omega), by rw [hst']; dsimp only; omega, by rw [hst']; dsimp only; omega⟩

/-- Helper: `traceKinds z_j (t - j) ∈ r2SufList` for `2a` / `2b-I` (staying in `C1` from `j + 1` to `t`). -/
private theorem traceKinds_mem_r2SufList_rpre0 {x j t : Nat} (hjt : j < t)
    (halive_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hc1 : ∀ k ≤ t - (j + 1),
      inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
           (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v) :
    let is_O := decide ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
    traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j) ∈
      r2SufList is_O (t - j - 1) false 0 := by
  intro is_O
  have hval := SkywalkNat.iter_valid (j + 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_c1 : 0 < (SkywalkNat.step^[t - (j + 1)] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply, show t - (j + 1) + (j + 1) = t by omega]; exact halive_t
  obtain ⟨htr_c1, _, _⟩ := iter_C1_allE _ (t - (j + 1)) hval.1 hval.2.1 halive_c1 hc1
  have htr : traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j) =
      stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) :: List.replicate (t - j - 1) .E := by
    have heq : t - j = (t - (j + 1)) + 1 := by omega
    rw [heq, traceKinds, ← Function.iterate_succ_apply' SkywalkNat.step, htr_c1]
    congr 2
  rw [htr]; unfold r2SufList; simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  by_cases he : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
  · have his : is_O = false := by dsimp only [is_O]; simp [show (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 ≠ 1 by omega]
    rw [his, if_neg Bool.false_ne_true]; unfold stepKind; simp [he]
  · have his : is_O = true := by dsimp only [is_O]; simp [show (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 by omega]
    rw [his, if_pos rfl]; unfold stepKind; split_ifs <;> simp_all

/-- Helper: `traceKinds z_j (t - j) ∈ r2SufList` for `2b-II` (`j + s + 2 ≤ t ≤ i`, `r_pre = t - (j + s + 2)`). -/
private theorem traceKinds_mem_r2SufList_rpre {x j s r t : Nat} (ht1 : j + s + 2 ≤ t) (ht2 : t ≤ j + s + 2 + r)
    (halive_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hc1 : ∀ k ≤ s,
      inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
           (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v)
    (hO1 : stepKind (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)) = .O1)
    (hc2 : ∀ k ≤ r,
      inC2 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).u
           (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).v) :
    let is_O := decide ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
    traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j) ∈
      r2SufList is_O s true (t - (j + s + 2)) := by
  intro is_O
  set rp := t - (j + s + 2)
  have hval1 := SkywalkNat.iter_valid (j + 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_s : 0 < (SkywalkNat.step^[s] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (by omega : s + (j + 1) ≤ t) (Nat.ne_of_gt halive_t)
  obtain ⟨htr_c1, _, _⟩ := iter_C1_allE _ s hval1.1 hval1.2.1 halive_s hc1
  have hval2 := SkywalkNat.iter_valid (j + 2 + s) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_rp : 0 < (SkywalkNat.step^[rp] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply, show rp + (j + 2 + s) = t by omega]; exact halive_t
  obtain ⟨htr_c2, _, _⟩ := iter_C2_halves _ rp hval2.1 hval2.2.1 halive_rp (fun k hk => hc2 k (by omega))
  set γ := traceKinds (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)) rp
  have hγ_mem : γ ∈ c2Paths rp := mem_c2Paths (traceKinds_length _ _) htr_c2
  have htr_full : traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (t - j) =
      stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) :: (List.replicate s .E ++ [.O1] ++ γ) := by
    have he1 : t - j = 1 + (s + (1 + rp)) := by omega
    rw [he1, traceKinds_append_r10, traceKinds_append_r10, traceKinds_append_r10]
    simp only [traceKinds, Function.iterate_one, ← Function.iterate_succ_apply' SkywalkNat.step,
      ← Function.iterate_add_apply, List.singleton_append]
    rw [show 1 + j = j + 1 by omega, htr_c1, show s + (j + 1) = j + 1 + s by omega, hO1,
        show 1 + (j + 1 + s) = j + 2 + s by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl
  rw [htr_full]; unfold r2SufList
  by_cases he : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
  · have his : is_O = false := by dsimp only [is_O]; simp [show (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 ≠ 1 by omega]
    rw [his, if_neg Bool.false_ne_true]; simp only [↓reduceIte, List.mem_map]
    exact ⟨List.replicate s .E ++ [.O1] ++ γ, ⟨γ, hγ_mem, rfl⟩, by unfold stepKind; simp [he]⟩
  · have his : is_O = true := by dsimp only [is_O]; simp [show (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 by omega]
    rw [his, if_pos rfl]; simp only [↓reduceIte, List.mem_append, List.mem_map]
    unfold stepKind; rw [if_neg he]; split_ifs
    · exact Or.inl ⟨List.replicate s .E ++ [.O1] ++ γ, ⟨γ, hγ_mem, rfl⟩, rfl⟩
    · exact Or.inr ⟨List.replicate s .E ++ [.O1] ++ γ, ⟨γ, hγ_mem, rfl⟩, rfl⟩

/-! #### Modular Late-Drop Soundness Helpers (`evalLateDropR10_sound`) -/

private abbrev LateDropS (m i d g : Nat) (s_g : ℝ) : Finset Nat :=
  BadDrop_k0 i d g 0 \ (S1_tilde_R10 m ∪ S2_global m s_g)

private abbrev LateDrop_P_j0 (i x : Nat) : Prop :=
  ∀ j, 1 ≤ j → j ≤ i → ¬ inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
                                (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v

private abbrev LateDrop_P_A (i x : Nat) : Prop :=
  inBal (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
        (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v

private abbrev LateDrop_P_stay (i j x : Nat) : Prop :=
  inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
  (∀ k ≤ i - 1 - j, inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                         (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v)

private abbrev LateDrop_P_leave (j s r x : Nat) : Prop :=
  inBal (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u
        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ∧
  (∀ k ≤ s, inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).v) ∧
  stepKind (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)) = .O1 ∧
  (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 ∧
  2 * (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).u <
      (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
  (∀ k ≤ r, inC2 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).u
                 (SkywalkNat.step^[k] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).v)

private abbrev LateDrop_S_B_k (m i d g : Nat) (s_g : ℝ) (k : Nat) : Finset Nat :=
  (LateDropS m i d g s_g).filter (LateDrop_P_stay i (i - k))

private abbrev LateDrop_S_C_sr (m i d g : Nat) (s_g : ℝ) (s r : Nat) : Finset Nat :=
  (LateDropS m i d g s_g).filter (LateDrop_P_leave (i - r - 2 - s) s r)

private abbrev LateDrop_S_C_s (m i d g : Nat) (s_g : ℝ) (s : Nat) : Finset Nat :=
  (Finset.range (i - (1 + m) - 1 - s)).biUnion (fun r => LateDrop_S_C_sr m i d g s_g s r)

private abbrev LateDrop_S_2b_r (m i d g : Nat) (s_g : ℝ) (r : Nat) : Finset Nat :=
  (Finset.Icc (if r + 1 ≤ i - (1 + m) then i - (1 + m) - 1 - r else 0) (i - 3 - r)).biUnion
    (fun s => LateDrop_S_C_sr m i d g s_g s r)

private theorem tail49_sound :
    ((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * (80 : ℝ) * (2 : ℝ) ^ (-(48 : Int)) +
      (63 / 32 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ (-(48 : Int)) ≤
      ((((d_HARM_E_r10.add d_HARM_O_r10).mul (d_natR10 80)).shift (-(48 : Int))).add
       ((d_HARM_REM_r10.mul (d_natR10 4)).shift (-(48 : Int)))).toReal := by
  have h1 := (add_le_add d_HARM_E_r10_ge_rat d_HARM_O_r10_ge_rat).trans (DyadicHi.add_sound _ _)
  have h2 := (mul_le_mul h1 (by simpa only [Nat.cast_ofNat] using d_natR10_sound 80) (by norm_num) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h3 := (mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(48 : Int)))).trans (DyadicHi.shift_sound _ _)
  have h4 := (mul_le_mul d_HARM_REM_r10_ge_rat (by simpa only [Nat.cast_ofNat] using d_natR10_sound 4) (by norm_num) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
  have h5 := (mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(48 : Int)))).trans (DyadicHi.shift_sound _ _)
  exact (add_le_add h3 h5).trans (DyadicHi.add_sound _ _)

private theorem lateDrop_stay_facts {m i d g : Nat} {s_g : ℝ} (hm : 1 + m < i) (hd : d ≤ 255)
    (j : Nat) (hj1 : 1 ≤ j) (hji : j < i) (x : Nat) (hx : x ∈ LateDropS m i d g s_g) (hp : LateDrop_P_stay i j x) :
    let k := i - j
    let zj := SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)
    (zj.u % 2 = 0 ∧ zj.u < zj.v ∧ 2 ^ k ∣ zj.u ∧
     (boostERat k).1 * 2 ^ (256 - d) ≤ (boostERat k).2 * (zj.u + zj.v) ∧
     2 ^ (256 - d) ≤ zj.u + zj.v ∧ 3 * 2 ^ k ≤ 2 * (zj.u + zj.v)) ∨
    (zj.u % 2 = 1 ∧ zj.u ≠ zj.v ∧ (2 ^ k : Int) ∣ ((zj.u : Int) - (zj.v : Int)) ∧
     2 ^ ((256 - d) + 1) ≤ zj.u + zj.v ∧ 3 * 2 ^ (k + 1) ≤ 2 * (zj.u + zj.v)) := by
  rcases hp with ⟨hbal, hc1⟩
  set h := 256 - d
  obtain ⟨hf, _⟩ := classify_late_drop hm hd hx
  have hval1 := SkywalkNat.iter_valid (j + 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_j1 : 0 < (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u :=
    iter_alive_of_u_ne_zero _ (by omega : j + 1 ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
  have halive_c1 : 0 < (SkywalkNat.step^[i - 1 - j] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply, show i - 1 - j + (j + 1) = i by omega]; exact hf.2.2.2.1
  obtain ⟨_, hu_c1, hv_c1⟩ := iter_C1_allE _ (i - 1 - j) hval1.1 hval1.2.1 halive_c1 hc1
  rw [← Function.iterate_add_apply, show i - 1 - j + (j + 1) = i by omega] at hu_c1 hv_c1
  have hstep := step_bal_to_c1_facts halive_j1 hbal (by simpa using hc1 0 (Nat.zero_le _))
  have hpowk : 2 ^ (i - j) = 2 * 2 ^ (i - 1 - j) := by rw [← pow_succ']; congr 1; omega
  rcases hstep with ⟨he, _, hu2, hv2, hlt⟩ | ⟨huo, _, hne, hdiff, hsum2, _⟩
  · left
    have huk : 2 ^ (i - j) * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u =
        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u := by rw [hpowk, mul_assoc, hu_c1, hu2]
    have hvk : (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v =
        (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by rw [hv_c1, hv2]
    have hboost := boostE_of_bal_C1 hbal huk (by omega)
    have hboost_h : (boostERat (i - j)).1 * 2 ^ h ≤ (boostERat (i - j)).2 *
        ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) := by
      calc (boostERat (i - j)).1 * 2 ^ h
          ≤ (boostERat (i - j)).1 * ((SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v) :=
            Nat.mul_le_mul_left _ hf.2.2.2.2.2.1
        _ = (boostERat (i - j)).1 * ((SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) := by rw [hvk]
        _ ≤ _ := hboost
    have hdvd : 2 ^ (i - j) ∣ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u := ⟨_, huk.symm⟩
    have halive_j := iter_alive_of_u_ne_zero _ (by omega : j ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
    refine ⟨he, hlt, hdvd, hboost_h, ?_, bal_E_cong_floor hbal halive_j hdvd⟩
    have hspec := boostERat_spec (i - j); exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hspec.2).trans hboost_h) hspec.1
  · right
    have hdvd : (2 ^ (i - j) : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                                       ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) := by
      rcases hdiff with hd1 | hd2
      · refine ⟨((SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u : Int), ?_⟩
        have h2p : ((2 ^ (i - j) : Nat) : Int) = 2 * ((2 ^ (i - 1 - j) : Nat) : Int) := by exact_mod_cast hpowk
        have huR : ((2 ^ (i - 1 - j) : Nat) : Int) * ((SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u : Int) =
            ((SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u : Int) := by exact_mod_cast hu_c1
        push_cast at h2p huR ⊢; rw [hd1, h2p, mul_assoc, huR]
      · refine ⟨-((SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u : Int), ?_⟩
        have h2p : ((2 ^ (i - j) : Nat) : Int) = 2 * ((2 ^ (i - 1 - j) : Nat) : Int) := by exact_mod_cast hpowk
        have huR : ((2 ^ (i - 1 - j) : Nat) : Int) * ((SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u : Int) =
            ((SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u : Int) := by exact_mod_cast hu_c1
        push_cast at h2p huR ⊢; rw [hd2, h2p, mul_neg, mul_assoc, huR]
    have hsum_h1 : 2 ^ (h + 1) ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                                 (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
      have hui_le : (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u ≤
          (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u := by
        rw [← hu_c1]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      rw [pow_succ', hsum2, ← hv_c1]; have hge_i : 2 ^ h ≤ _ := hf.2.2.2.2.2.1; omega
    exact ⟨huo, hne, hdvd, hsum_h1, bal_O_cong_floor hbal hne hdvd⟩

private theorem lateDrop_leave_facts {m i d g : Nat} {s_g : ℝ} (hm : 1 + m < i) (hd : d ≤ 255)
    (j s r : Nat) (hj1 : 1 ≤ j) (hjeq : j + s + 2 + r = i) (x : Nat) (hx : x ∈ LateDropS m i d g s_g) (hp : LateDrop_P_leave j s r x) :
    let zj := SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)
    4 * 2 ^ ((256 - d) + r) ≤ 3 * (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).v ∧
    ((zj.u % 2 = 0 ∧ zj.u < zj.v ∧ 2 ^ (s + 1) ∣ zj.u ∧
      2 ^ ((256 - d) + r + 1) ≤ zj.u + zj.v ∧ 3 * 2 ^ (s + 1) ≤ 2 * (zj.u + zj.v)) ∨
     (zj.u % 2 = 1 ∧ zj.u ≠ zj.v ∧ (2 ^ (s + 1) : Int) ∣ ((zj.u : Int) - (zj.v : Int)) ∧
      4 * 2 ^ ((256 - d) + r + 1) ≤ 3 * (zj.u + zj.v) ∧ 3 * 2 ^ (s + 2) ≤ 2 * (zj.u + zj.v))) := by
  rcases hp with ⟨hbal, hc1, hO1, huo, hlt2, hc2⟩
  set h := 256 - d
  obtain ⟨hf, _⟩ := classify_late_drop hm hd hx
  have hval1 := SkywalkNat.iter_valid (j + 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_j1 : 0 < (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u :=
    iter_alive_of_u_ne_zero _ (by omega : j + 1 ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
  have halive_s : 0 < (SkywalkNat.step^[s] (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (by omega : s + (j + 1) ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
  obtain ⟨_, hu_s, hv_s⟩ := iter_C1_allE _ s hval1.1 hval1.2.1 halive_s hc1
  rw [← Function.iterate_add_apply, show s + (j + 1) = j + 1 + s by omega] at hu_s hv_s
  have hval2 := SkywalkNat.iter_valid (j + 2 + s) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have halive_r : 0 < (SkywalkNat.step^[r] (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p))).u := by
    rw [← Function.iterate_add_apply, show r + (j + 2 + s) = i by omega]; exact hf.2.2.2.1
  obtain ⟨_, hu_c2, _⟩ := iter_C2_halves _ r hval2.1 hval2.2.1 halive_r (fun k hk => hc2 k hk.le)
  rw [← Function.iterate_add_apply, show r + (j + 2 + s) = i by omega] at hu_c2
  have hi_c2 : inC2 (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u
                    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v := by
    have := hc2 r le_rfl; rwa [← Function.iterate_add_apply, show r + (j + 2 + s) = i by omega] at this
  have h3ui : 2 * 2 ^ h < 3 * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
    unfold inC2 at hi_c2; have hge_i : 2 ^ h ≤ _ := hf.2.2.2.2.2.1; omega
  have h3v : 4 * 2 ^ (h + r) ≤ 3 * (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).v := by
    calc 4 * 2 ^ (h + r) = 2 ^ (r + 1) * (2 * 2 ^ h) := by rw [pow_add, pow_succ']; ring
      _ ≤ 2 ^ (r + 1) * (3 * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u) := Nat.mul_le_mul_left _ h3ui.le
      _ = 3 * (2 * (2 ^ r * (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u)) := by rw [pow_succ']; ring
      _ ≤ 3 * (2 * (SkywalkNat.step^[j + 2 + s] (SkywalkNat.init x ECDSAAdd.p)).u) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left 2 hu_c2)
      _ ≤ 3 * (SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).v := Nat.mul_le_mul_left 3 hlt2.le
  refine ⟨h3v, ?_⟩
  have hstep := step_bal_to_c1_facts halive_j1 hbal (by simpa using hc1 0 (Nat.zero_le _))
  have hpows : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
  rcases hstep with ⟨he, _, hu2, hv2, hlt⟩ | ⟨huo', _, hne, hdiff, _, h2v⟩
  · left
    have hdvd : 2 ^ (s + 1) ∣ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u :=
      ⟨(SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u, by rw [hpows, mul_assoc, hu_s, hu2]⟩
    have hsum_hr : 2 ^ (h + r + 1) ≤ (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                                     (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
      have hv2u : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v ≤
          2 * (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u := hbal.1
      rw [hv_s, ← hv2] at h3v
      rw [pow_succ']; omega
    have halive_j := iter_alive_of_u_ne_zero _ (by omega : j ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
    exact ⟨he, hlt, hdvd, hsum_hr, bal_E_cong_floor hbal halive_j hdvd⟩
  · right
    have hdvd : (2 ^ (s + 1) : Int) ∣ (((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u : Int) -
                                       ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v : Int)) := by
      rcases hdiff with hd1 | hd2
      · refine ⟨((SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u : Int), ?_⟩
        have huR : ((2 ^ s : Nat) : Int) * ((SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) =
            ((SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u : Int) := by exact_mod_cast hu_s
        have hp : ((2 ^ (s + 1) : Nat) : Int) = 2 * ((2 ^ s : Nat) : Int) := by exact_mod_cast hpows
        push_cast at huR hp ⊢; rw [hd1, hp, mul_assoc, huR]
      · refine ⟨-((SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u : Int), ?_⟩
        have huR : ((2 ^ s : Nat) : Int) * ((SkywalkNat.step^[j + 1 + s] (SkywalkNat.init x ECDSAAdd.p)).u : Int) =
            ((SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)).u : Int) := by exact_mod_cast hu_s
        have hp : ((2 ^ (s + 1) : Nat) : Int) = 2 * ((2 ^ s : Nat) : Int) := by exact_mod_cast hpows
        push_cast at huR hp ⊢; rw [hd2, hp, mul_neg, mul_assoc, huR]
    have hsum_hr : 4 * 2 ^ (h + r + 1) ≤ 3 * ((SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
                                              (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v) := by
      rw [hv_s] at h3v; rw [pow_succ']; omega
    exact ⟨huo', hne, hdvd, hsum_hr, bal_O_cong_floor hbal hne hdvd⟩

private theorem lateDrop_A_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255)
    (s_g : ℝ) (hs : 0 < s_g) (d_invT0 : DyadicHi) (hinv : 1 / s_g ^ 7 ≤ d_invT0.toReal) :
    (((LateDropS m i d g s_g).filter (LateDrop_P_A i)).card : ℝ) ≤
      (evalS3BalR10 (i - (1 + m)) (256 - d) 1 1 0 0 d_invT0).toReal * (2 : ℝ) ^ 256 := by
  set S := LateDropS m i d g s_g
  set S_A := S.filter (LateDrop_P_A i)
  set L := i - (1 + m)
  set h := 256 - d
  set T0 : ℝ := s_g ^ 7
  have hT0 : 0 < T0 := pow_pos hs 7
  have h1 := bal_S3_bound_A m L h 1 1 T0 hT0 (by decide) (by decide) S_A (fun x hx => by
    obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hx).1
    have heq : 1 + m + L = i := by omega
    rw [heq]
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, (Finset.mem_filter.mp hx).2, by simpa only [one_mul] using hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩)
  have h2 := evalS3BalR10_sound_A L h 1 1 T0 hT0 d_invT0 hinv (by decide) (by decide)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))

private theorem lateDrop_B_head_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255)
    (s_g : ℝ) (hs : 0 < s_g) (d_invT0 : DyadicHi) (hinv : 1 / s_g ^ 7 ≤ d_invT0.toReal) :
    ∀ n ≤ min (i - (1 + m)) 48, ((((Finset.Icc 1 n).biUnion (LateDrop_S_B_k m i d g s_g)).card : ℝ)) ≤
      (evalCaseBLoop (i - (1 + m)) (256 - d) d_invT0 n).toReal * (2 : ℝ) ^ 256 := by
  set L := i - (1 + m)
  set h := 256 - d
  set T0 : ℝ := s_g ^ 7
  have hT0 : 0 < T0 := pow_pos hs 7
  let S_B_k := LateDrop_S_B_k m i d g s_g
  intro n hn; induction n with
  | zero => simp [evalCaseBLoop, DyadicHi.toReal_zero]
  | succ n ih =>
    set k := n + 1
    set Lb := L - k
    have hjk : 1 + m + Lb = i - k := by omega
    have hcovB : (Finset.Icc 1 k).biUnion S_B_k ⊆ ((Finset.Icc 1 n).biUnion S_B_k ∪
        ((S_B_k k).filter (fun x => (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0))) ∪
        ((S_B_k k).filter (fun x => (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)) := by
      intro x hx; obtain ⟨k', hk', hxk⟩ := Finset.mem_biUnion.mp hx; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk'
      by_cases hkn : k' ≤ n
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k', Finset.mem_Icc.mpr ⟨h1, hkn⟩, hxk⟩))
      · have hk'eq : k' = k := by omega
        subst hk'eq
        by_cases he : (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxk, he⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxk, by omega⟩)
    set SE := (S_B_k k).filter (fun x => (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
    set SO := (S_B_k k).filter (fun x => (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
    have hSE_le : ∀ (tryS3 : Bool) hb_h bn bd, 0 < bd → bd ≤ bn →
        (∀ x ∈ SE, bn * 2 ^ hb_h ≤ bd * ((SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u +
                                          (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).v)) →
        (SE.card : ℝ) ≤ (dyMinIfLeft tryS3 (evalS3BalR10 Lb hb_h bn bd k 1 d_invT0) (evalHarmBalR10 Lb hb_h bn bd k false)).toReal * (2 : ℝ) ^ 256 := by
      intro tryS3 hb_h bn bd hbd hbn hfloor
      refine dyMinIfLeft_sound ?_ ?_
      · have h1 := bal_S3_bound_E m Lb hb_h bn bd k T0 hT0 hbd hbn (by omega) SE (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
          obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
          have hst := (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2
          rcases hst with ⟨_, hlt, hdvd, _, _, _⟩ | ⟨huo, _⟩
          · rw [hjk]; rw [show i - (i - k) = k by omega] at hdvd
            exact ⟨hf.1, hf.2.1, hf.2.2.1, iter_alive_of_u_ne_zero _ (by omega : i - k ≤ i) (Nat.ne_of_gt hf.2.2.2.1),
                   (Finset.mem_filter.mp hxk).2.1, hlt, hdvd, hfloor x hx, hf.2.2.2.2.2.2⟩
          · omega)
        have h2 := evalS3BalR10_sound_E Lb hb_h bn bd k T0 hT0 d_invT0 hinv hbd hbn
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
      · have h1 := bal_harm_bound_E (i - k) Lb hb_h bn bd k (by omega) hbd hbn (by omega) SE (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
          obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
          obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
          have halive_jk := iter_alive_of_u_ne_zero _ (by omega : i - k ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
          have hup := bal_upper_from_t (by omega : 1 + m ≤ i - k) hx0 hxp hf.2.1 halive_jk hf.2.2.1 (Finset.mem_filter.mp hxk).2.1
          have hsubLb : i - k - (1 + m) = Lb := by omega
          rw [hsubLb] at hup
          have hst := (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2
          rcases hst with ⟨_, hlt, hdvd, _, _, _⟩ | ⟨huo, _⟩
          · rw [show i - (i - k) = k by omega] at hdvd
            exact ⟨hf.1, hf.2.1, halive_jk, (Finset.mem_filter.mp hxk).2.1, hup.2, hup.1, hlt, hdvd, hfloor x hx⟩
          · omega)
        have h2 := evalHarmBalR10_sound Lb hb_h bn bd k false
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
    have hSO_le : ∀ (tryS3 : Bool) hb_h bn bd, 0 < bd → bd ≤ bn →
        (∀ x ∈ SO, bn * 2 ^ hb_h ≤ bd * ((SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u +
                                          (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).v)) →
        (SO.card : ℝ) ≤ (dyMinIfLeft tryS3 (evalS3BalR10 Lb hb_h bn bd k 2 d_invT0) (evalHarmBalR10 Lb hb_h bn bd k true)).toReal * (2 : ℝ) ^ 256 := by
      intro tryS3 hb_h bn bd hbd hbn hfloor
      refine dyMinIfLeft_sound ?_ ?_
      · have h1 := bal_S3_bound_O m Lb hb_h bn bd k T0 hT0 hbd hbn (by omega) SO (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
          obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
          have hst := (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2
          rcases hst with ⟨he, _⟩ | ⟨huo, _, hdvd, _, _⟩
          · omega
          · rw [hjk]; rw [show i - (i - k) = k by omega] at hdvd
            exact ⟨hf.1, hf.2.1, hf.2.2.1, iter_alive_of_u_ne_zero _ (by omega : i - k ≤ i) (Nat.ne_of_gt hf.2.2.2.1),
                   (Finset.mem_filter.mp hxk).2.1, huo, hdvd, hfloor x hx, hf.2.2.2.2.2.2⟩)
        have h2 := evalS3BalR10_sound_O Lb hb_h bn bd k T0 hT0 d_invT0 hinv hbd hbn
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
      · have h1 := bal_harm_bound_O (i - k) Lb hb_h bn bd k (by omega) hbd hbn (by omega) SO (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
          obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
          obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
          have halive_jk := iter_alive_of_u_ne_zero _ (by omega : i - k ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
          have hup := bal_upper_from_t (by omega : 1 + m ≤ i - k) hx0 hxp hf.2.1 halive_jk hf.2.2.1 (Finset.mem_filter.mp hxk).2.1
          have hsubLb : i - k - (1 + m) = Lb := by omega
          rw [hsubLb] at hup
          have hst := (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2
          rcases hst with ⟨he, _⟩ | ⟨huo, _, hdvd, _, _⟩
          · omega
          · rw [show i - (i - k) = k by omega] at hdvd
            exact ⟨hf.1, hf.2.1, halive_jk, (Finset.mem_filter.mp hxk).2.1, hup.2, hup.1, huo, hdvd, hfloor x hx⟩)
        have h2 := evalHarmBalR10_sound Lb hb_h bn bd k true
        simp only [↓reduceIte] at h2
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
    have hbE_k : (SE.card : ℝ) ≤
        (dyMinFloor (decide (k + 1 ≤ h)) (decide (h + 2 ≤ k))
          (dyMinIfLeft (decide (2560 ≤ 21 * h + 13 * Lb)) (evalS3BalR10 Lb h (boostERat k).1 (boostERat k).2 k 1 d_invT0) (evalHarmBalR10 Lb h (boostERat k).1 (boostERat k).2 k false))
          (dyMinIfLeft (decide (2560 ≤ 21 * k + 13 * Lb)) (evalS3BalR10 Lb k 3 2 k 1 d_invT0) (evalHarmBalR10 Lb k 3 2 k false))).toReal * (2 : ℝ) ^ 256 := by
      refine dyMinFloor_sound
        (hSE_le _ h (boostERat k).1 (boostERat k).2 (boostERat_spec k).1 (boostERat_spec k).2 (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
          rcases (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2 with ⟨_, _, _, hb, _, _⟩ | ⟨huo, _⟩
          · simpa only [show i - (i - k) = k by omega] using hb
          · omega))
        (hSE_le _ k 3 2 (by decide) (by decide) (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
          rcases (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2 with ⟨_, _, _, _, _, hf⟩ | ⟨huo, _⟩
          · simpa only [show i - (i - k) = k by omega] using hf
          · omega))
    have hbO_k : (SO.card : ℝ) ≤
        (dyMinFloor (decide (k + 1 ≤ h)) (decide (h + 2 ≤ k))
          (dyMinIfLeft (decide (2560 ≤ 21 * (h + 1) + 13 * Lb)) (evalS3BalR10 Lb (h + 1) 1 1 k 2 d_invT0) (evalHarmBalR10 Lb (h + 1) 1 1 k true))
          (dyMinIfLeft (decide (2560 ≤ 21 * (k + 1) + 13 * Lb)) (evalS3BalR10 Lb (k + 1) 3 2 k 2 d_invT0) (evalHarmBalR10 Lb (k + 1) 3 2 k true))).toReal * (2 : ℝ) ^ 256 := by
      refine dyMinFloor_sound
        (hSO_le _ (h + 1) 1 1 (by decide) (by decide) (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
          rcases (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2 with ⟨he, _⟩ | ⟨_, _, _, hs1, _⟩
          · omega
          · simpa only [one_mul] using hs1))
        (hSO_le _ (k + 1) 3 2 (by decide) (by decide) (fun x hx => by
          have hxk := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
          rcases (lateDrop_stay_facts hm hd) (i - k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2 with ⟨he, _⟩ | ⟨_, _, _, _, hf⟩
          · omega
          · simpa only [show i - (i - k) = k by omega] using hf))
    have hih := ih (by omega)
    have hcu : ((((Finset.Icc 1 k).biUnion S_B_k).card : ℝ)) ≤
        ((((Finset.Icc 1 n).biUnion S_B_k).card : ℝ) + (SE.card : ℝ)) + (SO.card : ℝ) := by
      have h1 := (Finset.card_le_card hcovB).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ((Finset.Icc 1 n).biUnion S_B_k) SE
      have hnat : ((Finset.Icc 1 k).biUnion S_B_k).card ≤ (((Finset.Icc 1 n).biUnion S_B_k).card + SE.card) + SO.card := by omega
      exact_mod_cast hnat
    unfold evalCaseBLoop; dsimp only
    exact add_dyadic_fast_bound hcu (add_dyadic_fast_bound le_rfl hih hbE_k) hbO_k

private theorem lateDrop_B_tail_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255) (s_g : ℝ) :
    let L := i - (1 + m)
    ((((Finset.Icc 49 L).biUnion (LateDrop_S_B_k m i d g s_g)).card : ℝ)) ≤
      (if 48 < L then (((d_HARM_E_r10.add d_HARM_O_r10).mul (d_natR10 80)).shift (-(48 : Int))).add
                      ((d_HARM_REM_r10.mul (d_natR10 4)).shift (-(48 : Int)))
       else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
  intro L
  let S_B_k := LateDrop_S_B_k m i d g s_g
  let S_B_tail := (Finset.Icc 49 L).biUnion S_B_k
  change (S_B_tail.card : ℝ) ≤ _
  split_ifs with h48
  · let SE : Nat → Finset Nat := fun idx => (S_B_k (49 + idx)).filter (fun x => (SkywalkNat.step^[i - (49 + idx)] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
    let SO : Nat → Finset Nat := fun idx => (S_B_k (49 + idx)).filter (fun x => (SkywalkNat.step^[i - (49 + idx)] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
    have hcovT : S_B_tail ⊆ (Finset.range (L - 48)).biUnion SE ∪ (Finset.range (L - 48)).biUnion SO := by
      intro x hx; obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      by_cases he : (SkywalkNat.step^[i - k] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k - 49, Finset.mem_range.mpr (by omega),
          by dsimp only [SE]; rw [show 49 + (k - 49) = k by omega]; exact Finset.mem_filter.mpr ⟨hxk, he⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k - 49, Finset.mem_range.mpr (by omega),
          by dsimp only [SO]; rw [show 49 + (k - 49) = k by omega]; exact Finset.mem_filter.mpr ⟨hxk, by omega⟩⟩)
    have hbt := harm_cong_tail_49_bound (L - 48) (fun idx => i - (49 + idx)) SE SO (fun idx hidx => by dsimp only [L] at hidx; dsimp only; omega)
      (fun idx hidx x hx => by
        have hxk := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - (49 + idx) ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        have hup := bal_upper_from_t (by omega : 1 + m ≤ i - (49 + idx)) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk).2.1
        rcases (lateDrop_stay_facts hm hd) (i - (49 + idx)) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2 with ⟨_, hlt, hdvd, _, _, _⟩ | ⟨huo, _⟩
        · rw [show i - (i - (49 + idx)) = 49 + idx by omega] at hdvd
          exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxk).2.1, hup.2, hlt, hdvd⟩
        · omega)
      (fun idx hidx x hx => by
        have hxk := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - (49 + idx) ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        have hup := bal_upper_from_t (by omega : 1 + m ≤ i - (49 + idx)) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk).2.1
        rcases (lateDrop_stay_facts hm hd) (i - (49 + idx)) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2 with ⟨he, _⟩ | ⟨huo, hne, hdvd, _, _⟩
        · omega
        · rw [show i - (i - (49 + idx)) = 49 + idx by omega] at hdvd
          exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxk).2.1, hup.2, huo, hne, hdvd⟩)
    exact ((Nat.cast_le.mpr (Finset.card_le_card hcovT)).trans hbt).trans ((mul_le_mul_of_nonneg_left tail49_sound (by positivity)).trans_eq (mul_comm _ _))
  · rw [DyadicHi.toReal_zero, zero_mul]
    have hemp : S_B_tail = ∅ := by dsimp only [S_B_tail]; rw [Finset.Icc_eq_empty (by omega), Finset.biUnion_empty]
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private theorem lateDrop_C_r0_sound (m i d g s : Nat) (hm : 1 + m < i) (hd : d ≤ 255)
    (hs_L : s + 2 ≤ i - (1 + m)) (s_g : ℝ) (hs : 0 < s_g) (d_invT0 : DyadicHi) (hinv : 1 / s_g ^ 7 ≤ d_invT0.toReal) :
    let Lb0 := i - (1 + m) - s - 2
    let h0 := (256 - d) + 1
    let cong := s + 1
    ((LateDrop_S_C_sr m i d g s_g s 0).card : ℝ) ≤
      (dyAddFast
        (dyMinFloor (decide (cong + 1 ≤ h0)) (decide (h0 + 2 ≤ cong))
          (dyMinIfLeft (decide (2560 ≤ 21 * h0 + 13 * Lb0)) (evalS3BalR10 Lb0 h0 1 1 cong 1 d_invT0) (evalHarmBalR10 Lb0 h0 1 1 cong false))
          (dyMinIfLeft (decide (2560 ≤ 21 * cong + 13 * Lb0)) (evalS3BalR10 Lb0 cong 3 2 cong 1 d_invT0) (evalHarmBalR10 Lb0 cong 3 2 cong false)))
        (dyMinFloor (decide (cong + 1 ≤ h0)) (decide (h0 + 2 ≤ cong))
          (dyMinIfLeft (decide (2560 ≤ 21 * h0 + 13 * Lb0)) (evalS3BalR10 Lb0 h0 4 3 cong 2 d_invT0) (evalHarmBalR10 Lb0 h0 4 3 cong true))
          (dyMinIfLeft (decide (2560 ≤ 21 * (cong + 1) + 13 * Lb0)) (evalS3BalR10 Lb0 (cong + 1) 3 2 cong 2 d_invT0) (evalHarmBalR10 Lb0 (cong + 1) 3 2 cong true)))).toReal * (2 : ℝ) ^ 256 := by
  intro Lb0 h0 cong
  set h := 256 - d
  set T0 : ℝ := s_g ^ 7
  have hT0 : 0 < T0 := pow_pos hs 7
  let S_C_sr := LateDrop_S_C_sr m i d g s_g
  set j0 := i - 0 - 2 - s
  have hj0_eq : 1 + m + Lb0 = j0 := by omega
  set SE0 := (S_C_sr s 0).filter (fun x => (SkywalkNat.step^[j0] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
  set SO0 := (S_C_sr s 0).filter (fun x => (SkywalkNat.step^[j0] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
  have hsub0 : S_C_sr s 0 ⊆ SE0 ∪ SO0 := by
    intro x hx; by_cases he : (SkywalkNat.step^[j0] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  have hSE0_gen : ∀ (tryS3 : Bool) hb_h bn bd, 0 < bd → bd ≤ bn →
      (∀ x ∈ SE0, bn * 2 ^ hb_h ≤ bd * ((SkywalkNat.step^[j0] (SkywalkNat.init x ECDSAAdd.p)).u +
                                         (SkywalkNat.step^[j0] (SkywalkNat.init x ECDSAAdd.p)).v)) →
      (SE0.card : ℝ) ≤ (dyMinIfLeft tryS3 (evalS3BalR10 Lb0 hb_h bn bd cong 1 d_invT0) (evalHarmBalR10 Lb0 hb_h bn bd cong false)).toReal * (2 : ℝ) ^ 256 := by
    intro tryS3 hb_h bn bd hbd hbn hfl
    refine dyMinIfLeft_sound ?_ ?_
    · have h1 := bal_S3_bound_E m Lb0 hb_h bn bd cong T0 hT0 hbd hbn (by omega) SE0 (fun x hx => by
        have hxr := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
        rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨_, hlt, hdvd, _, _⟩ | ⟨huo, _⟩
        · rw [hj0_eq]
          exact ⟨hf.1, hf.2.1, hf.2.2.1, iter_alive_of_u_ne_zero _ (by omega : j0 ≤ i) (Nat.ne_of_gt hf.2.2.2.1),
                 (Finset.mem_filter.mp hxr).2.1, hlt, hdvd, hfl x hx, hf.2.2.2.2.2.2⟩
        · omega)
      exact h1.trans ((mul_le_mul_of_nonneg_left (evalS3BalR10_sound_E Lb0 hb_h bn bd cong T0 hT0 d_invT0 hinv hbd hbn) (by positivity)).trans_eq (mul_comm _ _))
    · have h1 := bal_harm_bound_E j0 Lb0 hb_h bn bd cong (by omega) hbd hbn (by omega) SE0 (fun x hx => by
        have hxr := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : j0 ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        have hup := bal_upper_from_t (by omega : 1 + m ≤ j0) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxr).2.1
        rw [show j0 - (1 + m) = Lb0 by omega] at hup
        rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨_, hlt, hdvd, _, _⟩ | ⟨huo, _⟩
        · exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxr).2.1, hup.2, hup.1, hlt, hdvd, hfl x hx⟩
        · omega)
      have h2 := evalHarmBalR10_sound Lb0 hb_h bn bd cong false; simp only [Bool.false_eq_true, ↓reduceIte] at h2
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
  have hSO0_gen : ∀ (tryS3 : Bool) hb_h bn bd, 0 < bd → bd ≤ bn →
      (∀ x ∈ SO0, bn * 2 ^ hb_h ≤ bd * ((SkywalkNat.step^[j0] (SkywalkNat.init x ECDSAAdd.p)).u +
                                         (SkywalkNat.step^[j0] (SkywalkNat.init x ECDSAAdd.p)).v)) →
      (SO0.card : ℝ) ≤ (dyMinIfLeft tryS3 (evalS3BalR10 Lb0 hb_h bn bd cong 2 d_invT0) (evalHarmBalR10 Lb0 hb_h bn bd cong true)).toReal * (2 : ℝ) ^ 256 := by
    intro tryS3 hb_h bn bd hbd hbn hfl
    refine dyMinIfLeft_sound ?_ ?_
    · have h1 := bal_S3_bound_O m Lb0 hb_h bn bd cong T0 hT0 hbd hbn (by omega) SO0 (fun x hx => by
        have hxr := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
        rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨he, _⟩ | ⟨huo, _, hdvd, _, _⟩
        · omega
        · rw [hj0_eq]
          exact ⟨hf.1, hf.2.1, hf.2.2.1, iter_alive_of_u_ne_zero _ (by omega : j0 ≤ i) (Nat.ne_of_gt hf.2.2.2.1),
                 (Finset.mem_filter.mp hxr).2.1, huo, hdvd, hfl x hx, hf.2.2.2.2.2.2⟩)
      exact h1.trans ((mul_le_mul_of_nonneg_left (evalS3BalR10_sound_O Lb0 hb_h bn bd cong T0 hT0 d_invT0 hinv hbd hbn) (by positivity)).trans_eq (mul_comm _ _))
    · have h1 := bal_harm_bound_O j0 Lb0 hb_h bn bd cong (by omega) hbd hbn (by omega) SO0 (fun x hx => by
        have hxr := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : j0 ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        have hup := bal_upper_from_t (by omega : 1 + m ≤ j0) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxr).2.1
        rw [show j0 - (1 + m) = Lb0 by omega] at hup
        rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨he, _⟩ | ⟨huo, _, hdvd, _, _⟩
        · omega
        · exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxr).2.1, hup.2, hup.1, huo, hdvd, hfl x hx⟩)
      have h2 := evalHarmBalR10_sound Lb0 hb_h bn bd cong true; simp only [↓reduceIte] at h2
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
  have hE0 := dyMinFloor_sound (use1 := decide (cong + 1 ≤ h0)) (use2 := decide (h0 + 2 ≤ cong))
    (hSE0_gen (decide (2560 ≤ 21 * h0 + 13 * Lb0)) h0 1 1 (by decide) (by decide) (fun x hx => by
      have hxr := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
      rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨_, _, _, hs0, _⟩ | ⟨huo, _⟩
      · simpa only [one_mul, add_zero] using hs0
      · omega))
    (hSE0_gen (decide (2560 ≤ 21 * cong + 13 * Lb0)) cong 3 2 (by decide) (by decide) (fun x hx => by
      have hxr := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
      rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨_, _, _, _, hfl⟩ | ⟨huo, _⟩
      · exact hfl
      · omega))
  have hO0 := dyMinFloor_sound (use1 := decide (cong + 1 ≤ h0)) (use2 := decide (h0 + 2 ≤ cong))
    (hSO0_gen (decide (2560 ≤ 21 * h0 + 13 * Lb0)) h0 4 3 (by decide) (by decide) (fun x hx => by
      have hxr := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
      rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨he, _⟩ | ⟨_, _, _, hs0, _⟩
      · omega
      · simpa only [add_zero] using hs0))
    (hSO0_gen (decide (2560 ≤ 21 * (cong + 1) + 13 * Lb0)) (cong + 1) 3 2 (by decide) (by decide) (fun x hx => by
      have hxr := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
      rcases ((lateDrop_leave_facts hm hd) j0 s 0 (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨he, _⟩ | ⟨_, _, _, _, hfl⟩
      · omega
      · exact hfl))
  have hcu0 : ((S_C_sr s 0).card : ℝ) ≤ (SE0.card : ℝ) + (SO0.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub0).trans (Finset.card_union_le _ _)
  exact add_dyadic_fast_bound hcu0 hE0 hO0

private theorem lateDrop_C_rge1_sound (m i d g s : Nat) (hm : 1 + m < i) (hd : d ≤ 255)
    (hs_L : s + 2 ≤ i - (1 + m)) (s_g : ℝ) (hs : 0 < s_g) (d_invT0 : DyadicHi) (hinv : 1 / s_g ^ 7 ≤ d_invT0.toReal) :
    let Lb0 := i - (1 + m) - s - 2
    let h := 256 - d
    let cong := s + 1
    ((((Finset.range Lb0).biUnion (fun k => LateDrop_S_C_sr m i d g s_g s (1 + k))).card : ℝ)) ≤
      (if 1 ≤ Lb0 ∧ h + 2 < 129 then
         let Lb1 := Lb0 - 1; let h1 := h + 2; let n_r := min Lb0 (129 - h1)
         let s3E_r := (evalS3BalR10 Lb1 h1 1 1 cong 1 d_invT0).shift 1
         let s3O_r := (evalS3BalR10 Lb1 h1 4 3 cong 2 d_invT0).shift 1
         let hmE_r := dyMulFast (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 1 1 cong false) (evalHarmBalR10 0 cong 3 2 cong false)) (d_natR10 n_r)
         let hmO_r := dyMulFast (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 4 3 cong true) (evalHarmBalR10 0 (cong + 1) 3 2 cong true)) (d_natR10 n_r)
         dyAddFast (dyMinIfLeft (decide (2560 ≤ 21 * h1 + 13 * Lb1)) s3E_r hmE_r)
                   (dyMinIfLeft (decide (2560 ≤ 21 * h1 + 13 * Lb1)) s3O_r hmO_r)
       else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
  intro Lb0 h cong
  set T0 : ℝ := s_g ^ 7
  have hT0 : 0 < T0 := pow_pos hs 7
  let S_C_sr := LateDrop_S_C_sr m i d g s_g
  split_ifs with hcond
  · dsimp only
    set Lb1 := Lb0 - 1
    set h1 := h + 2
    set n_r := min Lb0 (129 - h1)
    have hLb_eq : Lb1 + 1 = Lb0 := by omega
    let SEr : Nat → Finset Nat := fun k => (S_C_sr s (1 + k)).filter (fun x => (SkywalkNat.step^[i - (1 + k) - 2 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
    let SOr : Nat → Finset Nat := fun k => (S_C_sr s (1 + k)).filter (fun x => (SkywalkNat.step^[i - (1 + k) - 2 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
    have hcovR : (Finset.range Lb0).biUnion (fun k => S_C_sr s (1 + k)) ⊆
        (Finset.range (Lb1 + 1)).biUnion SEr ∪ (Finset.range (Lb1 + 1)).biUnion SOr := by
      intro x hx; obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx; have hk' := Finset.mem_range.mp hk
      by_cases he : (SkywalkNat.step^[i - (1 + k) - 2 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hxk, he⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hxk, by omega⟩⟩)
    have hs3E : ((((Finset.range (Lb1 + 1)).biUnion SEr).card : ℝ)) ≤
        ((evalS3BalR10 Lb1 h1 1 1 cong 1 d_invT0).shift 1).toReal * (2 : ℝ) ^ 256 := by
      have h1' := case_C_r_S3_geom_E m Lb1 h1 1 1 cong T0 hT0 (by decide) (by decide) (by omega) SEr (fun k hk x hx => by
        have hxk := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
        have hj_eq : 1 + m + (Lb1 - k) = i - (1 + k) - 2 - s := by omega
        rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2).2 with ⟨_, hlt, hdvd, hsh, _⟩ | ⟨huo, _⟩
        · rw [hj_eq]
          exact ⟨hf.1, hf.2.1, hf.2.2.1, iter_alive_of_u_ne_zero _ (by omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1),
                 (Finset.mem_filter.mp hxk).2.1, hlt, hdvd, by simpa only [one_mul, show h1 + k = h + (1 + k) + 1 by omega] using hsh, hf.2.2.2.2.2.2⟩
        · omega)
      have h2' := evalS3BalR10_sound_E Lb1 h1 1 1 cong T0 hT0 d_invT0 hinv (by decide) (by decide)
      have hsh := (mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 2)).trans
        (by simpa only [mul_comm, zpow_one] using DyadicHi.shift_sound (evalS3BalR10 Lb1 h1 1 1 cong 1 d_invT0) 1)
      exact h1'.trans ((mul_le_mul_of_nonneg_left hsh (by positivity)).trans_eq (mul_comm _ _))
    have hs3O : ((((Finset.range (Lb1 + 1)).biUnion SOr).card : ℝ)) ≤
        ((evalS3BalR10 Lb1 h1 4 3 cong 2 d_invT0).shift 1).toReal * (2 : ℝ) ^ 256 := by
      have h1' := case_C_r_S3_geom_O m Lb1 h1 4 3 cong T0 hT0 (by decide) (by decide) (by omega) SOr (fun k hk x hx => by
        have hxk := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
        have hj_eq : 1 + m + (Lb1 - k) = i - (1 + k) - 2 - s := by omega
        rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2).2 with ⟨he, _⟩ | ⟨huo, _, hdvd, hsh, _⟩
        · omega
        · rw [hj_eq]
          exact ⟨hf.1, hf.2.1, hf.2.2.1, iter_alive_of_u_ne_zero _ (by omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1),
                 (Finset.mem_filter.mp hxk).2.1, huo, hdvd, by simpa only [show h1 + k = h + (1 + k) + 1 by omega] using hsh, hf.2.2.2.2.2.2⟩)
      have h2' := evalS3BalR10_sound_O Lb1 h1 4 3 cong T0 hT0 d_invT0 hinv (by decide) (by decide)
      have hsh := (mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 2)).trans
        (by simpa only [mul_comm, zpow_one] using DyadicHi.shift_sound (evalS3BalR10 Lb1 h1 4 3 cong 2 d_invT0) 1)
      exact h1'.trans ((mul_le_mul_of_nonneg_left hsh (by positivity)).trans_eq (mul_comm _ _))
    have hhmE : ((((Finset.range (Lb1 + 1)).biUnion SEr).card : ℝ)) ≤
        (dyMulFast (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 1 1 cong false) (evalHarmBalR10 0 cong 3 2 cong false)) (d_natR10 n_r)).toReal * (2 : ℝ) ^ 256 := by
      have hsub_nr : (Finset.range (Lb1 + 1)).biUnion SEr ⊆ (Finset.range n_r).biUnion SEr := by
        intro x hx; obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx; have hk' := Finset.mem_range.mp hk
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_, hxk⟩
        by_contra hge; push_neg at hge
        have hxk1 := (Finset.mem_filter.mp hxk).1; have he := (Finset.mem_filter.mp hxk).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk1).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        have hup := (bal_upper_from_t (by omega : 1 + m ≤ i - (1 + k) - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk1).2.1).1
        have hlt := bal_lt_hi_oct hup
        rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by omega) (by omega) x (Finset.mem_filter.mp hxk1).1 (Finset.mem_filter.mp hxk1).2).2 with ⟨_, _, _, hsh, _⟩ | ⟨huo, _⟩
        · have hpow : 2 ^ (129 - (i - (1 + k) - 2 - s - (1 + m)) / 2) ≤ 2 ^ ((256 - d) + (1 + k) + 1) :=
            Nat.pow_le_pow_right (by decide) (by dsimp only [n_r, h1, h, Lb0] at hge ⊢; omega)
          omega
        · omega
      have hper : ∀ k ∈ Finset.range n_r, ((SEr k).card : ℝ) ≤
          (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 1 1 cong false) (evalHarmBalR10 0 cong 3 2 cong false)).toReal * (2 : ℝ) ^ 256 := by
        intro k hk; have hk' := Finset.mem_range.mp hk
        have h8_of_4 : ∀ u v : Nat, inBal u v → 8 * (u * v) ≤ 3 * ECDSAAdd.p → 2 ^ 0 * 16 * (u + v) ^ 2 ≤ 27 * ECDSAAdd.p := by
          intro u v hb h8; have hsq := bal_sq_le_mul hb
          calc 2 ^ 0 * 16 * (u + v) ^ 2 = 8 * (2 * (u + v) ^ 2) := by ring
            _ ≤ 8 * (9 * (u * v)) := Nat.mul_le_mul_left 8 hsq
            _ = 9 * (8 * (u * v)) := by ring
            _ ≤ 9 * (3 * ECDSAAdd.p) := Nat.mul_le_mul_left 9 h8
            _ = 27 * ECDSAAdd.p := by ring
        refine dyMinFloor_sound ?_ ?_
        · have hb := bal_harm_bound_E (i - (1 + k) - 2 - s) 0 h1 1 1 cong (by dsimp only [n_r] at hk'; omega) (by decide) (by decide) (by omega) (SEr k) (fun x hx => by
            have hxk1 := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
            obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk1).1
            obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
            have halive_j := iter_alive_of_u_ne_zero _ (by dsimp only [n_r] at hk'; omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
            have hup := (bal_upper_from_t (by dsimp only [n_r] at hk'; omega : 1 + m ≤ i - (1 + k) - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk1).2.1).2
            rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by dsimp only [n_r] at hk'; omega) (by dsimp only [n_r] at hk'; omega) x (Finset.mem_filter.mp hxk1).1 (Finset.mem_filter.mp hxk1).2).2 with ⟨_, hlt, hdvd, hsh, _⟩ | ⟨huo, _⟩
            · have hpow : 2 ^ h1 ≤ 2 ^ (h + (1 + k) + 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [h1]; omega)
              exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxk1).2.1, hup, h8_of_4 _ _ (Finset.mem_filter.mp hxk1).2.1 hup, hlt, hdvd, by simpa only [one_mul] using hpow.trans hsh⟩
            · omega)
          have h2 := evalHarmBalR10_sound 0 h1 1 1 cong false; simp only [Bool.false_eq_true, ↓reduceIte] at h2
          exact hb.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
        · have hb := bal_harm_bound_E (i - (1 + k) - 2 - s) 0 cong 3 2 cong (by dsimp only [n_r] at hk'; omega) (by decide) (by decide) (by omega) (SEr k) (fun x hx => by
            have hxk1 := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
            obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk1).1
            obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
            have halive_j := iter_alive_of_u_ne_zero _ (by dsimp only [n_r] at hk'; omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
            have hup := (bal_upper_from_t (by dsimp only [n_r] at hk'; omega : 1 + m ≤ i - (1 + k) - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk1).2.1).2
            rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by dsimp only [n_r] at hk'; omega) (by dsimp only [n_r] at hk'; omega) x (Finset.mem_filter.mp hxk1).1 (Finset.mem_filter.mp hxk1).2).2 with ⟨_, hlt, hdvd, _, hfl⟩ | ⟨huo, _⟩
            · exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxk1).2.1, hup, h8_of_4 _ _ (Finset.mem_filter.mp hxk1).2.1 hup, hlt, hdvd, hfl⟩
            · omega)
          have h2 := evalHarmBalR10_sound 0 cong 3 2 cong false; simp only [Bool.false_eq_true, ↓reduceIte] at h2
          exact hb.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
      have hsum : ((((Finset.range (Lb1 + 1)).biUnion SEr).card : ℝ)) ≤
          (n_r : ℝ) * ((dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 1 1 cong false) (evalHarmBalR10 0 cong 3 2 cong false)).toReal * (2 : ℝ) ^ 256) := by
        have h1' : ((((Finset.range (Lb1 + 1)).biUnion SEr).card : ℝ)) ≤ ∑ k ∈ Finset.range n_r, ((SEr k).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_nr).trans Finset.card_biUnion_le
        exact (h1'.trans (Finset.sum_le_sum hper)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hm := (mul_le_mul (le_refl (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 1 1 cong false) (evalHarmBalR10 0 cong 3 2 cong false)).toReal) (d_natR10_sound n_r) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      exact hsum.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hm (by positivity)))
    have hhmO : ((((Finset.range (Lb1 + 1)).biUnion SOr).card : ℝ)) ≤
        (dyMulFast (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 4 3 cong true) (evalHarmBalR10 0 (cong + 1) 3 2 cong true)) (d_natR10 n_r)).toReal * (2 : ℝ) ^ 256 := by
      have hsub_nr : (Finset.range (Lb1 + 1)).biUnion SOr ⊆ (Finset.range n_r).biUnion SOr := by
        intro x hx; obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx; have hk' := Finset.mem_range.mp hk
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr ?_, hxk⟩
        by_contra hge; push_neg at hge
        have hxk1 := (Finset.mem_filter.mp hxk).1; have ho := (Finset.mem_filter.mp hxk).2
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk1).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        have hup := (bal_upper_from_t (by omega : 1 + m ≤ i - (1 + k) - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk1).2.1).1
        have hlt := bal_lt_hi_oct hup
        rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by omega) (by omega) x (Finset.mem_filter.mp hxk1).1 (Finset.mem_filter.mp hxk1).2).2 with ⟨he, _⟩ | ⟨_, _, _, hsh, _⟩
        · omega
        · have hpow : 2 ^ (129 - (i - (1 + k) - 2 - s - (1 + m)) / 2) ≤ 2 ^ ((256 - d) + (1 + k) + 1) :=
            Nat.pow_le_pow_right (by decide) (by dsimp only [n_r, h1, h, Lb0] at hge ⊢; omega)
          omega
      have hper : ∀ k ∈ Finset.range n_r, ((SOr k).card : ℝ) ≤
          (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 4 3 cong true) (evalHarmBalR10 0 (cong + 1) 3 2 cong true)).toReal * (2 : ℝ) ^ 256 := by
        intro k hk; have hk' := Finset.mem_range.mp hk
        have h8_of_4 : ∀ u v : Nat, inBal u v → 8 * (u * v) ≤ 3 * ECDSAAdd.p → 2 ^ 0 * 16 * (u + v) ^ 2 ≤ 27 * ECDSAAdd.p := by
          intro u v hb h8; have hsq := bal_sq_le_mul hb
          calc 2 ^ 0 * 16 * (u + v) ^ 2 = 8 * (2 * (u + v) ^ 2) := by ring
            _ ≤ 8 * (9 * (u * v)) := Nat.mul_le_mul_left 8 hsq
            _ = 9 * (8 * (u * v)) := by ring
            _ ≤ 9 * (3 * ECDSAAdd.p) := Nat.mul_le_mul_left 9 h8
            _ = 27 * ECDSAAdd.p := by ring
        refine dyMinFloor_sound ?_ ?_
        · have hb := bal_harm_bound_O (i - (1 + k) - 2 - s) 0 h1 4 3 cong (by dsimp only [n_r] at hk'; omega) (by decide) (by decide) (by omega) (SOr k) (fun x hx => by
            have hxk1 := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
            obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk1).1
            obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
            have halive_j := iter_alive_of_u_ne_zero _ (by dsimp only [n_r] at hk'; omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
            have hup := (bal_upper_from_t (by dsimp only [n_r] at hk'; omega : 1 + m ≤ i - (1 + k) - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk1).2.1).2
            rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by dsimp only [n_r] at hk'; omega) (by dsimp only [n_r] at hk'; omega) x (Finset.mem_filter.mp hxk1).1 (Finset.mem_filter.mp hxk1).2).2 with ⟨he, _⟩ | ⟨huo, _, hdvd, hsh, _⟩
            · omega
            · have hpow : 4 * 2 ^ h1 ≤ 4 * 2 ^ (h + (1 + k) + 1) := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by dsimp only [h1]; omega))
              exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxk1).2.1, hup, h8_of_4 _ _ (Finset.mem_filter.mp hxk1).2.1 hup, huo, hdvd, hpow.trans hsh⟩)
          have h2 := evalHarmBalR10_sound 0 h1 4 3 cong true; simp only [↓reduceIte] at h2
          exact hb.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
        · have hb := bal_harm_bound_O (i - (1 + k) - 2 - s) 0 (cong + 1) 3 2 cong (by dsimp only [n_r] at hk'; omega) (by decide) (by decide) (by omega) (SOr k) (fun x hx => by
            have hxk1 := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
            obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk1).1
            obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
            have halive_j := iter_alive_of_u_ne_zero _ (by dsimp only [n_r] at hk'; omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
            have hup := (bal_upper_from_t (by dsimp only [n_r] at hk'; omega : 1 + m ≤ i - (1 + k) - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk1).2.1).2
            rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by dsimp only [n_r] at hk'; omega) (by dsimp only [n_r] at hk'; omega) x (Finset.mem_filter.mp hxk1).1 (Finset.mem_filter.mp hxk1).2).2 with ⟨he, _⟩ | ⟨huo, _, hdvd, _, hfl⟩
            · omega
            · exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxk1).2.1, hup, h8_of_4 _ _ (Finset.mem_filter.mp hxk1).2.1 hup, huo, hdvd, hfl⟩)
          have h2 := evalHarmBalR10_sound 0 (cong + 1) 3 2 cong true; simp only [↓reduceIte] at h2
          exact hb.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _))
      have hsum : ((((Finset.range (Lb1 + 1)).biUnion SOr).card : ℝ)) ≤
          (n_r : ℝ) * ((dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 4 3 cong true) (evalHarmBalR10 0 (cong + 1) 3 2 cong true)).toReal * (2 : ℝ) ^ 256) := by
        have h1' : ((((Finset.range (Lb1 + 1)).biUnion SOr).card : ℝ)) ≤ ∑ k ∈ Finset.range n_r, ((SOr k).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_nr).trans Finset.card_biUnion_le
        exact (h1'.trans (Finset.sum_le_sum hper)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hm := (mul_le_mul (le_refl (dyMinFloor (decide (cong + 1 ≤ h1)) false (evalHarmBalR10 0 h1 4 3 cong true) (evalHarmBalR10 0 (cong + 1) 3 2 cong true)).toReal) (d_natR10_sound n_r) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (dyMulFast_sound _ _)
      exact hsum.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hm (by positivity)))
    have hE_best := dyMinIfLeft_sound (tryLeft := decide (2560 ≤ 21 * h1 + 13 * Lb1)) hs3E hhmE
    have hO_best := dyMinIfLeft_sound (tryLeft := decide (2560 ≤ 21 * h1 + 13 * Lb1)) hs3O hhmO
    have hcuR : ((((Finset.range Lb0).biUnion (fun k => S_C_sr s (1 + k))).card : ℝ)) ≤
        ((((Finset.range (Lb1 + 1)).biUnion SEr).card : ℝ)) + ((((Finset.range (Lb1 + 1)).biUnion SOr).card : ℝ)) := by
      exact_mod_cast (Finset.card_le_card hcovR).trans (Finset.card_union_le _ _)
    exact add_dyadic_fast_bound hcuR hE_best hO_best
  · rw [DyadicHi.toReal_zero, zero_mul]
    have hemp : (Finset.range Lb0).biUnion (fun k => S_C_sr s (1 + k)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx; have hk' := Finset.mem_range.mp hk
      have h129 : 129 ≤ h + 2 := by omega
      obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxk).1
      obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
      have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - (1 + k) - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
      have hup := (bal_upper_from_t (by omega : 1 + m ≤ i - (1 + k) - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxk).2.1).1
      have hlt := bal_lt_hi_oct hup
      have hpow : 2 ^ (129 - (i - (1 + k) - 2 - s - (1 + m)) / 2) ≤ 2 ^ ((256 - d) + (1 + k) + 1) :=
        Nat.pow_le_pow_right (by decide) (by dsimp only [h] at h129; omega)
      rcases ((lateDrop_leave_facts hm hd) (i - (1 + k) - 2 - s) s (1 + k) (by omega) (by omega) x (Finset.mem_filter.mp hxk).1 (Finset.mem_filter.mp hxk).2).2 with ⟨_, _, _, hsh, _⟩ | ⟨_, _, _, hsh, _⟩ <;> omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private theorem lateDrop_C_head_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255)
    (s_g : ℝ) (hs : 0 < s_g) (d_invT0 : DyadicHi) (hinv : 1 / s_g ^ 7 ≤ d_invT0.toReal) :
    ∀ n ≤ min (i - (1 + m) - 1) 48, ((((Finset.range n).biUnion (LateDrop_S_C_s m i d g s_g)).card : ℝ)) ≤
      (evalCaseCLoop (i - (1 + m)) (256 - d) d_invT0 n).toReal * (2 : ℝ) ^ 256 := by
  set L := i - (1 + m)
  set h := 256 - d
  let S_C_sr := LateDrop_S_C_sr m i d g s_g
  let S_C_s := LateDrop_S_C_s m i d g s_g
  intro n hn; induction n with
  | zero => simp [evalCaseCLoop, DyadicHi.toReal_zero]
  | succ n ih =>
    set s := n
    set cong := s + 1
    set Lb0 := L - s - 2
    set h0 := h + 1
    have hcovS : (Finset.range (n + 1)).biUnion S_C_s ⊆
        ((Finset.range n).biUnion S_C_s ∪ S_C_sr s 0) ∪ (Finset.range Lb0).biUnion (fun k => S_C_sr s (1 + k)) := by
      intro x hx; obtain ⟨s', hs', hxs'⟩ := Finset.mem_biUnion.mp hx; have hs'lt := Finset.mem_range.mp hs'
      by_cases hsn : s' < n
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s', Finset.mem_range.mpr hsn, hxs'⟩))
      · have hs'eq : s' = s := by omega
        subst hs'eq
        obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxs'; have hrlt := Finset.mem_range.mp hr
        by_cases hr0 : r = 0
        · subst hr0; exact Finset.mem_union_left _ (Finset.mem_union_right _ hxr)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩)
          rwa [show 1 + (r - 1) = r by omega]
    have hb_r0 := lateDrop_C_r0_sound m i d g s hm hd (by omega) s_g hs d_invT0 hinv
    have hb_rge1 := lateDrop_C_rge1_sound m i d g s hm hd (by omega) s_g hs d_invT0 hinv
    have hih := ih (by omega)
    have hcu : ((((Finset.range (n + 1)).biUnion S_C_s).card : ℝ)) ≤
        ((((Finset.range n).biUnion S_C_s).card : ℝ) + ((S_C_sr s 0).card : ℝ)) +
        ((((Finset.range Lb0).biUnion (fun k => S_C_sr s (1 + k))).card : ℝ)) := by
      have h1 := (Finset.card_le_card hcovS).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ((Finset.range n).biUnion S_C_s) (S_C_sr s 0)
      have hnat : ((Finset.range (n + 1)).biUnion S_C_s).card ≤
          (((Finset.range n).biUnion S_C_s).card + (S_C_sr s 0).card) +
          ((Finset.range Lb0).biUnion (fun k => S_C_sr s (1 + k))).card := by omega
      exact_mod_cast hnat
    unfold evalCaseCLoop; dsimp only
    exact add_dyadic_fast_bound hcu (add_dyadic_fast_bound le_rfl hih hb_r0) hb_rge1

private theorem lateDrop_C_tail_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255) (s_g : ℝ) :
    let L := i - (1 + m)
    let h := 256 - d
    ((((Finset.Icc 48 (L - 2)).biUnion (LateDrop_S_C_s m i d g s_g)).card : ℝ)) ≤
      (if 48 < L - 1 ∧ h + 1 < 129 then
         ((((d_HARM_E_r10.add d_HARM_O_r10).mul (d_natR10 80)).shift (-(48 : Int))).add
          ((d_HARM_REM_r10.mul (d_natR10 4)).shift (-(48 : Int)))).mul (d_natR10 (min (max 1 (L - 49)) (max 1 (129 - (h + 1)))))
       else DyadicHi.zero).toReal * (2 : ℝ) ^ 256 := by
  intro L h
  let S_C_sr := LateDrop_S_C_sr m i d g s_g
  let S_C_s := LateDrop_S_C_s m i d g s_g
  let S_C_tail := (Finset.Icc 48 (L - 2)).biUnion S_C_s
  change (S_C_tail.card : ℝ) ≤ _
  split_ifs with hcond
  · set n_r_tail := min (max 1 (L - 49)) (max 1 (129 - (h + 1)))
    let S_r : Nat → Finset Nat := fun r =>
      (Finset.range (L - 49 - r)).biUnion (fun idx => (S_C_sr (48 + idx) r).filter (fun x => (SkywalkNat.step^[i - r - 2 - (48 + idx)] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)) ∪
      (Finset.range (L - 49 - r)).biUnion (fun idx => (S_C_sr (48 + idx) r).filter (fun x => (SkywalkNat.step^[i - r - 2 - (48 + idx)] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1))
    have hcovCT : S_C_tail ⊆ (Finset.range n_r_tail).biUnion S_r := by
      intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
      obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxs; have hr' := Finset.mem_range.mp hr
      have hr_lt : r < n_r_tail := by
        by_contra hge; push_neg at hge
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - r - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
        have hup := (bal_upper_from_t (by omega : 1 + m ≤ i - r - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxr).2.1).1
        have hlt := bal_lt_hi_oct hup
        have hpow : 2 ^ (129 - (i - r - 2 - s - (1 + m)) / 2) ≤ 2 ^ ((256 - d) + r + 1) :=
          Nat.pow_le_pow_right (by decide) (by dsimp only [n_r_tail, L, h] at hge hr' hs1 hs2 ⊢; omega)
        rcases ((lateDrop_leave_facts hm hd) (i - r - 2 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨_, _, _, hsh, _⟩ | ⟨_, _, _, hsh, _⟩ <;> omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
      by_cases he : (SkywalkNat.step^[i - r - 2 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s - 48, Finset.mem_range.mpr (by omega),
          by rw [show 48 + (s - 48) = s by omega]; exact Finset.mem_filter.mpr ⟨hxr, he⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s - 48, Finset.mem_range.mpr (by omega),
          by rw [show 48 + (s - 48) = s by omega]; exact Finset.mem_filter.mpr ⟨hxr, by omega⟩⟩)
    have hper_r : ∀ r ∈ Finset.range n_r_tail, ((S_r r).card : ℝ) ≤
        (2 : ℝ) ^ 256 * (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * (80 : ℝ) * (2 : ℝ) ^ (-(48 : Int)) +
                         (63 / 32 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ (-(48 : Int))) := by
      intro r _
      exact harm_cong_tail_49_bound (L - 49 - r) (fun idx => i - r - 2 - (48 + idx)) _ _ (fun idx hidx => by dsimp only [L] at hidx; dsimp only; omega)
        (fun idx hidx x hx => by
          have hxr := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
          obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
          obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
          have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - r - 2 - (48 + idx) ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
          have hup := (bal_upper_from_t (by omega : 1 + m ≤ i - r - 2 - (48 + idx)) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxr).2.1).2
          rcases ((lateDrop_leave_facts hm hd) (i - r - 2 - (48 + idx)) (48 + idx) r (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨_, hlt, hdvd, _, _⟩ | ⟨huo, _⟩
          · rw [show 48 + idx + 1 = 49 + idx by omega] at hdvd
            exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxr).2.1, hup, hlt, hdvd⟩
          · omega)
        (fun idx hidx x hx => by
          have hxr := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
          obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
          obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
          have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - r - 2 - (48 + idx) ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
          have hup := (bal_upper_from_t (by omega : 1 + m ≤ i - r - 2 - (48 + idx)) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxr).2.1).2
          rcases ((lateDrop_leave_facts hm hd) (i - r - 2 - (48 + idx)) (48 + idx) r (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨he, _⟩ | ⟨huo, hne, hdvd, _, _⟩
          · omega
          · rw [show 48 + idx + 1 = 49 + idx by omega] at hdvd
            exact ⟨hf.1, hf.2.1, halive_j, (Finset.mem_filter.mp hxr).2.1, hup, huo, hne, hdvd⟩)
    have hsum : (S_C_tail.card : ℝ) ≤ (n_r_tail : ℝ) * ((2 : ℝ) ^ 256 *
        (((319 / 1280 : ℝ) + (319 / 640 : ℝ)) * (80 : ℝ) * (2 : ℝ) ^ (-(48 : Int)) +
         (63 / 32 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ (-(48 : Int)))) := by
      have h1' : (S_C_tail.card : ℝ) ≤ ∑ r ∈ Finset.range n_r_tail, ((S_r r).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcovCT).trans Finset.card_biUnion_le
      exact (h1'.trans (Finset.sum_le_sum hper_r)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hm := (mul_le_mul tail49_sound (d_natR10_sound n_r_tail) (Nat.cast_nonneg _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    exact hsum.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hm (by positivity)))
  · rw [DyadicHi.toReal_zero, zero_mul]
    have hemp : S_C_tail = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
      obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxs; have hr' := Finset.mem_range.mp hr
      have h129 : 129 ≤ h + 1 := by omega
      obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxr).1
      obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
      have halive_j := iter_alive_of_u_ne_zero _ (by omega : i - r - 2 - s ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
      have hup := (bal_upper_from_t (by omega : 1 + m ≤ i - r - 2 - s) hx0 hxp hf.2.1 halive_j hf.2.2.1 (Finset.mem_filter.mp hxr).2.1).1
      have hlt := bal_lt_hi_oct hup
      have hpow : 2 ^ (129 - (i - r - 2 - s - (1 + m)) / 2) ≤ 2 ^ ((256 - d) + r + 1) :=
        Nat.pow_le_pow_right (by decide) (by dsimp only [L, h] at h129 hr' hs1 hs2 ⊢; omega)
      rcases ((lateDrop_leave_facts hm hd) (i - r - 2 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxr).1 (Finset.mem_filter.mp hxr).2).2 with ⟨_, _, _, hsh, _⟩ | ⟨_, _, _, hsh, _⟩ <;> omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private theorem lateDrop_2a_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255) (s_g : ℝ) :
    let t := 1 + m
    let L := i - t
    let h := 256 - d
    let S_2a := (Finset.Icc L (i - 2)).biUnion (fun s => (LateDropS m i d g s_g).filter (LateDrop_P_stay i (i - 1 - s)))
    (S_2a.card : ℝ) ≤
      (let c2a_t := evalTightTickTR10 L (h - 1)
       if dyLeFast c2a_t d_EPS_TT then c2a_t
       else dyMinR10 c2a_t (evalR2FixedR t (i - 1) h (h + 1) 0 L (i - 2) false true)).toReal * (2 : ℝ) ^ 256 := by
  intro t L h S_2a
  set S := LateDropS m i d g s_g
  let P_stay := LateDrop_P_stay i
  have htt : (S_2a.card : ℝ) ≤ (evalTightTickTR10 L (h - 1)).toReal * (2 : ℝ) ^ 256 := by
    refine evalTightTickTR10_sound m L (h - 1) S_2a (fun x hx => ?_)
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
    obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
    have hst := (Finset.mem_filter.mp hxs).2
    have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    have hc1_t : ∀ k ≤ L, inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u
                               (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).v := by
      intro k hk
      have h1 := hst.2 (k + (t - (i - 1 - s + 1))) (by omega)
      rw [← Function.iterate_add_apply, show k + (t - (i - 1 - s + 1)) + (i - 1 - s + 1) = k + t by omega] at h1
      rwa [← Function.iterate_add_apply]
    have halive_L : 0 < (SkywalkNat.step^[L] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
      rw [← Function.iterate_add_apply, show L + t = i by omega]; exact hf.2.2.2.1
    obtain ⟨_, huL, hvL⟩ := iter_C1_allE _ L hval_t.1 hval_t.2.1 halive_L hc1_t
    rw [← Function.iterate_add_apply, show L + t = i by omega] at huL hvL
    have hi_c1 : inC1 (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v := by
      have := hc1_t L le_rfl; rwa [← Function.iterate_add_apply, show L + t = i by omega] at this
    have hv_ge : 2 ^ (h - 1) ≤ (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v := by
      unfold inC1 at hi_c1; have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
      have hge_i : 2 ^ h ≤ _ := hf.2.2.2.2.2.1; omega
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, ⟨_, huL.symm⟩, hv_ge⟩
  have hr2 : (S_2a.card : ℝ) ≤ (evalR2FixedR t (i - 1) h (h + 1) 0 L (i - 2) false true).toReal * (2 : ℝ) ^ 256 := by
    let SE : Nat → Finset Nat := fun s => (S.filter (P_stay (i - 1 - s))).filter (fun x => (SkywalkNat.step^[i - 1 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
    let SO : Nat → Finset Nat := fun s => (S.filter (P_stay (i - 1 - s))).filter (fun x => (SkywalkNat.step^[i - 1 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
    have hcov2a : S_2a ⊆ (Finset.Icc L (i - 2)).biUnion SE ∪ (Finset.Icc L (i - 2)).biUnion SO := by
      intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
      by_cases he : (SkywalkNat.step^[i - 1 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, he⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, by omega⟩⟩)
    refine (Nat.cast_le.mpr (Finset.card_le_card hcov2a)).trans ?_
    exact evalR2FixedR_sound m (i - 1) h (h + 1) 0 L (i - 2) false true (by omega) (by omega) (by omega)
      (fun s => r2SufList false (t - (i - 1 - s) - 1) false 0)
      (fun s => r2SufList true (t - (i - 1 - s) - 1) false 0)
      (fun s hs suf hsuf => by have := r2SufList_mem_len false (t - (i - 1 - s) - 1) false 0 suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
      (fun s hs suf hsuf => by have := r2SufList_mem_len true (t - (i - 1 - s) - 1) false 0 suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
      (fun _ _ => by simp [r2SufList_length]) (fun _ _ => by simp [r2SufList_length]) SE SO
      (fun s hs x hx => by
        have hxs := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
        obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have htr := traceKinds_mem_r2SufList_rpre0 (by omega : i - 1 - s < t) hf.2.2.2.2.1 (fun k hk => (Finset.mem_filter.mp hxs).2.2 k (by omega))
        have his : decide ((SkywalkNat.step^[i - 1 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = false := by rw [he]; decide
        rw [his] at htr
        rcases (lateDrop_stay_facts hm hd) (i - 1 - s) (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 (Finset.mem_filter.mp hxs).2 with ⟨_, hlt, hdvd, _, hsh, _⟩ | ⟨huo, _⟩
        · rw [show i - (i - 1 - s) = s + 1 by omega] at hdvd
          refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, (Finset.mem_filter.mp hxs).2.1, hlt, hdvd, hsh, htr, fun _ h2h => ?_⟩
          exact r2_cap_rpre0_E (by omega) (by omega) hx0 hxp hf.2.1 hf.2.2.2.2.1 hf.2.2.1 (Finset.mem_filter.mp hxs).2.1 he
            (fun k hk => (Finset.mem_filter.mp hxs).2.2 k (by omega)) hsh h2h
        · omega)
      (fun s hs x hx => by
        have hxs := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
        obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
        have htr := traceKinds_mem_r2SufList_rpre0 (by omega : i - 1 - s < t) hf.2.2.2.2.1 (fun k hk => (Finset.mem_filter.mp hxs).2.2 k (by omega))
        have his : decide ((SkywalkNat.step^[i - 1 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = true := by simp [ho]
        rw [his] at htr
        rcases (lateDrop_stay_facts hm hd) (i - 1 - s) (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 (Finset.mem_filter.mp hxs).2 with ⟨he, _⟩ | ⟨huo, hne, hdvd, hsh, _⟩
        · omega
        · rw [show i - (i - 1 - s) = s + 1 by omega] at hdvd
          exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, (Finset.mem_filter.mp hxs).2.1, huo, hne, hdvd, by simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using hsh, htr⟩)
  dsimp only; split_ifs
  · exact htt
  · exact dyMinR10_sound htt hr2

private theorem lateDrop_2b_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255) (s_g : ℝ) :
    let t := 1 + m
    let L := i - t
    let h := 256 - d
    ∀ n ≤ i - 2, ((((Finset.range n).biUnion (LateDrop_S_2b_r m i d g s_g)).card : ℝ)) ≤
      (evalR2_2bLoop t i h L n).toReal * (2 : ℝ) ^ 256 := by
  intro t L h
  let S_C_sr := LateDrop_S_C_sr m i d g s_g
  let S_2b_r := LateDrop_S_2b_r m i d g s_g
  intro n hn; induction n with
  | zero => simp [evalR2_2bLoop, DyadicHi.toReal_zero]
  | succ r ih =>
    have hih := ih (by omega)
    unfold evalR2_2bLoop; dsimp only
    have hcovR : (Finset.range (r + 1)).biUnion S_2b_r ⊆ (Finset.range r).biUnion S_2b_r ∪ S_2b_r r := by
      intro x hx; obtain ⟨r', hr', hxr⟩ := Finset.mem_biUnion.mp hx; have hr'lt := Finset.mem_range.mp hr'
      by_cases hlt : r' < r
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r', Finset.mem_range.mpr hlt, hxr⟩)
      · have : r' = r := by omega
        subst this; exact Finset.mem_union_right _ hxr
    set hE := h + r + 1
    by_cases h257 : 257 ≤ hE
    · rw [if_pos h257]
      have hemp : S_2b_r r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
        obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
        obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
        have hltp := lt_trans (iter_sum_lt_p hx0 hxp hf.2.1 (by omega : 1 ≤ i - r - 2 - s)) p_lt_256
        have hpow : 2 ^ 256 ≤ 2 ^ ((256 - d) + r + 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [hE, h] at h257; omega)
        rcases ((lateDrop_leave_facts hm hd) (i - r - 2 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 (Finset.mem_filter.mp hxs).2).2 with ⟨_, _, _, hsh, _⟩ | ⟨_, _, _, hsh, _⟩ <;> omega
      rw [hemp, Finset.union_empty] at hcovR
      exact (Nat.cast_le.mpr (Finset.card_le_card hcovR)).trans hih
    · rw [if_neg h257]
      set s_lo := if r + 1 ≤ L then L - 1 - r else 0
      set s_hi := i - 3 - r
      by_cases hbad : s_hi < s_lo ∨ i < r + 3
      · rw [if_pos hbad]
        have hemp : S_2b_r r = ∅ := by
          dsimp only [S_2b_r]; unfold LateDrop_S_2b_r
          rw [Finset.Icc_eq_empty (by dsimp only [s_lo, s_hi, L] at hbad ⊢; split_ifs at hbad ⊢ <;> omega), Finset.biUnion_empty]
        rw [hemp, Finset.union_empty] at hcovR
        exact (Nat.cast_le.mpr (Finset.card_le_card hcovR)).trans hih
      · rw [if_neg hbad]
        set j0 := i - r - 2
        let SE : Nat → Finset Nat := fun s => (S_C_sr s r).filter (fun x => (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0)
        let SO : Nat → Finset Nat := fun s => (S_C_sr s r).filter (fun x => (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1)
        have hcov_r : S_2b_r r ⊆ (Finset.Icc s_lo s_hi).biUnion SE ∪ (Finset.Icc s_lo s_hi).biUnion SO := by
          intro x hx; obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx
          by_cases he : (SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 0
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, he⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hxs, by omega⟩⟩)
        have hr_term : ((S_2b_r r).card : ℝ) ≤
            (if r + 1 ≤ L then
               let v_tt := evalTightTickTR10 (L - 1 - r) (h + r)
               if dyLeFast v_tt d_EPS_TT then v_tt
               else dyMinR10 v_tt (evalR2FixedR t j0 hE hE 0 s_lo s_hi true true)
             else evalR2FixedR t j0 hE hE (r - L) s_lo s_hi true false).toReal * (2 : ℝ) ^ 256 := by
          by_cases hrL : r + 1 ≤ L
          · rw [if_pos hrL]; dsimp only
            have htt : ((S_2b_r r).card : ℝ) ≤ (evalTightTickTR10 (L - 1 - r) (h + r)).toReal * (2 : ℝ) ^ 256 := by
              refine evalTightTickTR10_sound m (L - 1 - r) (h + r) (S_2b_r r) (fun x hx => ?_)
              obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.mp hx; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
              have ha' : L - 1 - r ≤ s := by simpa only [show r + 1 ≤ i - (1 + m) from hrL, ↓reduceIte] using ha
              obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
              have hlv := (Finset.mem_filter.mp hxs).2
              have hval_t := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
              have hc1_t : ∀ k ≤ L - 1 - r, inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u
                                                 (SkywalkNat.step^[k] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).v := by
                intro k hk
                have h1 := hlv.2.1 (k + (t - (j0 - s + 1))) (by dsimp only [j0, L, t] at ha' hk ⊢; omega)
                rw [← Function.iterate_add_apply, show k + (t - (j0 - s + 1)) + (j0 - s + 1) = k + t by dsimp only [j0, L, t] at ha' hk ⊢; omega] at h1
                rwa [← Function.iterate_add_apply]
              have halive_post : 0 < (SkywalkNat.step^[L - 1 - r] (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p))).u := by
                rw [← Function.iterate_add_apply]; exact iter_alive_of_u_ne_zero _ (by omega : L - 1 - r + t ≤ i) (Nat.ne_of_gt hf.2.2.2.1)
              obtain ⟨_, hu_p, hv_p⟩ := iter_C1_allE _ (L - 1 - r) hval_t.1 hval_t.2.1 halive_post hc1_t
              rw [← Function.iterate_add_apply, show L - 1 - r + t = (j0 - s) + 1 + s by omega] at hu_p hv_p
              have h3v := ((lateDrop_leave_facts hm hd) (j0 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 hlv).1
              rw [hv_p] at h3v; dsimp only [t] at h3v; change 4 * 2 ^ (h + r) ≤ _ at h3v
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, ⟨_, hu_p.symm⟩, by omega⟩
            have hr2 : ((S_2b_r r).card : ℝ) ≤ (evalR2FixedR t j0 hE hE 0 s_lo s_hi true true).toReal * (2 : ℝ) ^ 256 := by
              refine (Nat.cast_le.mpr (Finset.card_le_card hcov_r)).trans ?_
              have hs_lo_eq : s_lo = L - 1 - r := if_pos hrL
              exact evalR2FixedR_sound m j0 hE hE 0 s_lo s_hi true true (by omega) (by omega) le_rfl
                (fun s => r2SufList false (t - (j0 - s) - 1) false 0)
                (fun s => r2SufList true (t - (j0 - s) - 1) false 0)
                (fun s hs suf hsuf => by have := r2SufList_mem_len false (t - (j0 - s) - 1) false 0 suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
                (fun s hs suf hsuf => by have := r2SufList_mem_len true (t - (j0 - s) - 1) false 0 suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
                (fun _ _ => by simp [r2SufList_length]) (fun _ _ => by simp [r2SufList_length]) SE SO
                (fun s hs x hx => by
                  have hxs := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
                  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
                  obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
                  obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hf.1
                  have hlv := (Finset.mem_filter.mp hxs).2
                  have hc1_t : ∀ k ≤ t - (j0 - s + 1), inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                                                            (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s + 1] (SkywalkNat.init x ECDSAAdd.p))).v :=
                    fun k hk => hlv.2.1 k (by omega)
                  have htr := traceKinds_mem_r2SufList_rpre0 (by omega : j0 - s < t) hf.2.2.2.2.1 hc1_t
                  have his : decide ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = false := by rw [he]; decide
                  rw [his] at htr
                  rcases ((lateDrop_leave_facts hm hd) (j0 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 hlv).2 with ⟨_, hlt, hdvd, hsh, _⟩ | ⟨huo, _⟩
                  · refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hlv.1, hlt, hdvd, hsh, htr, fun _ h2h => ?_⟩
                    exact r2_cap_rpre0_E (by omega) (by omega) hx0 hxp hf.2.1 hf.2.2.2.2.1 hf.2.2.1 hlv.1 he hc1_t hsh h2h
                  · omega)
                (fun s hs x hx => by
                  have hxs := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
                  obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
                  obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
                  have hlv := (Finset.mem_filter.mp hxs).2
                  have hc1_t : ∀ k ≤ t - (j0 - s + 1), inC1 (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s + 1] (SkywalkNat.init x ECDSAAdd.p))).u
                                                            (SkywalkNat.step^[k] (SkywalkNat.step^[j0 - s + 1] (SkywalkNat.init x ECDSAAdd.p))).v :=
                    fun k hk => hlv.2.1 k (by omega)
                  have htr := traceKinds_mem_r2SufList_rpre0 (by omega : j0 - s < t) hf.2.2.2.2.1 hc1_t
                  have his : decide ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = true := by simp [ho]
                  rw [his] at htr
                  rcases ((lateDrop_leave_facts hm hd) (j0 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 hlv).2 with ⟨he, _⟩ | ⟨huo, hne, hdvd, hsh, _⟩
                  · omega
                  · exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hlv.1, huo, hne, hdvd, by simpa only [↓reduceIte] using hsh, htr⟩)
            split_ifs
            · exact htt
            · exact dyMinR10_sound htt hr2
          · rw [if_neg hrL]
            refine (Nat.cast_le.mpr (Finset.card_le_card hcov_r)).trans ?_
            have hs_lo_eq : s_lo = 0 := if_neg hrL
            exact evalR2FixedR_sound m j0 hE hE (r - L) s_lo s_hi true false (by omega) (by omega) le_rfl
              (fun s => r2SufList false s true (r - L))
              (fun s => r2SufList true s true (r - L))
              (fun s hs suf hsuf => by have := r2SufList_mem_len false s true (r - L) suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
              (fun s hs suf hsuf => by have := r2SufList_mem_len true s true (r - L) suf hsuf; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs; simp at this; omega)
              (fun _ _ => by simp [r2SufList_length]) (fun _ _ => by simp [r2SufList_length]) SE SO
              (fun s hs x hx => by
                have hxs := (Finset.mem_filter.mp hx).1; have he := (Finset.mem_filter.mp hx).2
                obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
                obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
                have hlv := (Finset.mem_filter.mp hxs).2
                have htr := traceKinds_mem_r2SufList_rpre (by omega : j0 - s + s + 2 ≤ t) (by omega) hf.2.2.2.2.1 hlv.2.1 hlv.2.2.1 hlv.2.2.2.2.2
                have hrp_eq : t - (j0 - s + s + 2) = r - L := by omega
                have his : decide ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = false := by rw [he]; decide
                rw [hrp_eq, his] at htr
                rcases ((lateDrop_leave_facts hm hd) (j0 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 hlv).2 with ⟨_, hlt, hdvd, hsh, _⟩ | ⟨huo, _⟩
                · exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hlv.1, hlt, hdvd, hsh, htr, fun h => Bool.noConfusion h⟩
                · omega)
              (fun s hs x hx => by
                have hxs := (Finset.mem_filter.mp hx).1; have ho := (Finset.mem_filter.mp hx).2
                obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hs
                obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hxs).1
                have hlv := (Finset.mem_filter.mp hxs).2
                have htr := traceKinds_mem_r2SufList_rpre (by omega : j0 - s + s + 2 ≤ t) (by omega) hf.2.2.2.2.1 hlv.2.1 hlv.2.2.1 hlv.2.2.2.2.2
                have hrp_eq : t - (j0 - s + s + 2) = r - L := by omega
                have his : decide ((SkywalkNat.step^[j0 - s] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1) = true := by simp [ho]
                rw [hrp_eq, his] at htr
                rcases ((lateDrop_leave_facts hm hd) (j0 - s) s r (by omega) (by omega) x (Finset.mem_filter.mp hxs).1 hlv).2 with ⟨he, _⟩ | ⟨huo, hne, hdvd, hsh, _⟩
                · omega
                · exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.1, hlv.1, huo, hne, hdvd, by simpa only [↓reduceIte] using hsh, htr⟩)
        have hcu : ((((Finset.range (r + 1)).biUnion S_2b_r).card : ℝ)) ≤
            ((((Finset.range r).biUnion S_2b_r).card : ℝ)) + ((S_2b_r r).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcovR).trans (Finset.card_union_le _ _)
        exact add_dyadic_fast_bound hcu hih hr_term

private theorem lateDrop_j0_sound (m i d g : Nat) (hm : 1 + m < i) (hd : d ≤ 255) (s_g : ℝ) :
    let h := 256 - d
    let S_j0 := (LateDropS m i d g s_g).filter (LateDrop_P_j0 i)
    (S_j0.card : ℝ) ≤
      ((((d_natR10 2).shift (-(i : Int))).add
        (if d = 0 then DyadicHi.zero
         else ((d_natR10 2).shift (-((i - 1 - min (i - 2) (d - 1) : Nat) : Int))).add
              ((d_natR10 (min (i - 2) (d - 1) + 1)).shift (-(256 : Int))))).add
       (if i + h < 257 then DyadicHi.one else DyadicHi.zero)).toReal * (2 : ℝ) ^ 256 := by
  intro h S_j0
  have hb := j0_all_bound i d (by omega) (by omega) S_j0 (fun x hx => by
    obtain ⟨hf, _⟩ := classify_late_drop hm hd (Finset.mem_filter.mp hx).1
    exact ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2.1, (Finset.mem_filter.mp hx).2⟩)
  have ha : (2 : ℝ) * (2 : ℝ) ^ (-(i : Int)) ≤ ((d_natR10 2).shift (-(i : Int))).toReal :=
    (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using d_natR10_sound 2) (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hb' : (if d = 0 then (0 : ℝ)
      else (2 : ℝ) * (2 : ℝ) ^ (-((i - 1 - min (i - 2) (d - 1) : Nat) : Int)) +
           ((min (i - 2) (d - 1) + 1 : Nat) : ℝ) * (2 : ℝ) ^ (-(256 : Int))) ≤
      (if d = 0 then DyadicHi.zero
       else ((d_natR10 2).shift (-((i - 1 - min (i - 2) (d - 1) : Nat) : Int))).add
            ((d_natR10 (min (i - 2) (d - 1) + 1)).shift (-(256 : Int)))).toReal := by
    split_ifs
    · rw [DyadicHi.toReal_zero]
    · have h1 := (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using d_natR10_sound 2) (by positivity)).trans (DyadicHi.shift_sound _ (-((i - 1 - min (i - 2) (d - 1) : Nat) : Int)))
      have h2 := (mul_le_mul_of_nonneg_right (d_natR10_sound (min (i - 2) (d - 1) + 1)) (by positivity)).trans (DyadicHi.shift_sound _ (-(256 : Int)))
      exact (add_le_add h1 h2).trans (DyadicHi.add_sound _ _)
  have hc : (if i + h < 257 then (1 : ℝ) else 0) ≤ (if i + h < 257 then DyadicHi.one else DyadicHi.zero).toReal := by
    split_ifs <;> simp [DyadicHi.toReal_one, DyadicHi.toReal_zero]
  have hsum := (add_le_add ((add_le_add ha hb').trans (DyadicHi.add_sound _ _)) hc).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

/-- Master Late-Drop Soundness Theorem (`i > 1 + m`, `i ≤ 512`, `d ≤ 255`). -/
private theorem evalLateDropR10_sound (m i d g : Nat) (hm : 1 + m < i) (_hi : i ≤ 512) (hd : d ≤ 255)
    (s_g : ℝ) (hs : 0 < s_g) (d_invT0 : DyadicHi) (hinv : 1 / s_g ^ 7 ≤ d_invT0.toReal) :
    ((BadDrop_k0 i d g 0 \ (S1_tilde_R10 m ∪ S2_global m s_g)).card : ℝ) ≤
      (evalLateDropR10 m i d d_invT0).toReal * (2 : ℝ) ^ 256 := by
  set S := LateDropS m i d g s_g
  set t := 1 + m
  set L := i - t
  set h := 256 - d
  let S_j0 := S.filter (LateDrop_P_j0 i)
  let S_A := S.filter (LateDrop_P_A i)
  let S_B_k := LateDrop_S_B_k m i d g s_g
  let S_B_head := (Finset.Icc 1 (min L 48)).biUnion S_B_k
  let S_B_tail := (Finset.Icc 49 L).biUnion S_B_k
  let S_C_sr := LateDrop_S_C_sr m i d g s_g
  let S_C_s := LateDrop_S_C_s m i d g s_g
  let S_C_head := (Finset.range (min (L - 1) 48)).biUnion S_C_s
  let S_C_tail := (Finset.Icc 48 (L - 2)).biUnion S_C_s
  let S_2a := (Finset.Icc L (i - 2)).biUnion (fun s => S.filter (LateDrop_P_stay i (i - 1 - s)))
  let S_2b_r := LateDrop_S_2b_r m i d g s_g
  let S_2b := (Finset.range (i - 2)).biUnion S_2b_r
  have hcov : S ⊆ ((((S_A ∪ S_B_head) ∪ S_B_tail) ∪ S_C_head) ∪ S_C_tail) ∪ ((S_2a ∪ S_2b) ∪ S_j0) := by
    intro x hx
    obtain ⟨_, hcases⟩ := classify_late_drop hm hd hx
    rcases hcases with hj0 | hA | ⟨j, hj1, hji, hbal, hstay⟩ | ⟨j, s, r, hj1, hjeq, hbal, hc1, hO1, huo, hlt2, hc2⟩
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hj0⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hA⟩)))))
    · by_cases hjt : t ≤ j
      · set k := i - j
        have hkj : i - k = j := by omega
        by_cases hk48 : k ≤ 48
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
          simpa only [hkj] using And.intro hbal hstay
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))
          refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
          simpa only [hkj] using And.intro hbal hstay
      · set s := i - 1 - j
        have hsj : i - 1 - s = j := by omega
        refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
        simpa only [hsj] using And.intro hbal hstay
    · have hj_eq : i - r - 2 - s = j := by omega
      by_cases hjt : t ≤ j
      · by_cases hs48 : s < 48
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (by omega),
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, ?_⟩⟩⟩
          simpa only [hj_eq] using And.intro hbal (And.intro hc1 (And.intro hO1 (And.intro huo (And.intro hlt2 hc2))))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hx, ?_⟩⟩⟩
          simpa only [hj_eq] using And.intro hbal (And.intro hc1 (And.intro hO1 (And.intro huo (And.intro hlt2 hc2))))
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨by split_ifs <;> omega, by omega⟩, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩⟩
        simpa only [hj_eq] using And.intro hbal (And.intro hc1 (And.intro hO1 (And.intro huo (And.intro hlt2 hc2))))
  have hcard_tot : (S.card : ℝ) ≤
      ((((S_A.card : ℝ) + (S_B_head.card : ℝ)) + (S_B_tail.card : ℝ)) + (S_C_head.card : ℝ)) + (S_C_tail.card : ℝ) +
      (((S_2a.card : ℝ) + (S_2b.card : ℝ)) + (S_j0.card : ℝ)) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (((S_A ∪ S_B_head) ∪ S_B_tail) ∪ S_C_head) S_C_tail
    have h3 := Finset.card_union_le ((S_A ∪ S_B_head) ∪ S_B_tail) S_C_head
    have h4 := Finset.card_union_le (S_A ∪ S_B_head) S_B_tail
    have h5 := Finset.card_union_le S_A S_B_head
    have h6 := Finset.card_union_le (S_2a ∪ S_2b) S_j0
    have h7 := Finset.card_union_le S_2a S_2b
    have hnat : S.card ≤ ((((S_A.card + S_B_head.card) + S_B_tail.card) + S_C_head.card) + S_C_tail.card) +
        ((S_2a.card + S_2b.card) + S_j0.card) := by omega
    exact_mod_cast hnat
  have hbA := lateDrop_A_sound m i d g hm hd s_g hs d_invT0 hinv
  have hbB_h := lateDrop_B_head_sound m i d g hm hd s_g hs d_invT0 hinv (min L 48) le_rfl
  have hbB_tail := lateDrop_B_tail_sound m i d g hm hd s_g
  have hbC_h := lateDrop_C_head_sound m i d g hm hd s_g hs d_invT0 hinv (min (L - 1) 48) le_rfl
  have hbC_tail := lateDrop_C_tail_sound m i d g hm hd s_g
  have hb2a := lateDrop_2a_sound m i d g hm hd s_g
  have hb2b_h := lateDrop_2b_sound m i d g hm hd s_g (i - 2) le_rfl
  have hbj0 := lateDrop_j0_sound m i d g hm hd s_g
  have hR2J0_le : (((S_2a.card : ℝ) + (S_2b.card : ℝ)) + (S_j0.card : ℝ)) ≤ (evalR2J0R10 m i d).toReal * (2 : ℝ) ^ 256 := by
    unfold evalR2J0R10; dsimp only
    exact add_dyadic_bound le_rfl (add_dyadic_bound le_rfl hb2a hb2b_h) hbj0
  unfold evalLateDropR10; dsimp only
  exact add_dyadic_bound hcard_tot
    (add_dyadic_bound le_rfl (add_dyadic_bound le_rfl (add_dyadic_bound le_rfl (add_dyadic_bound le_rfl hbA hbB_h) hbB_tail) hbC_h) hbC_tail)
    hR2J0_le

/-- Global shared-`T0` `evalK0ZeroQ1_440_R9` soundness including `S2_global m s`! -/
private theorem evalK0ZeroQ1_440_R9_global_sound (S m e tNum tDen : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (htN : 0 < tNum) (htD : 0 < tDen) :
    let s : ℝ := ((tNum : ℝ) / (tDen : ℝ)) / (2 : ℝ) ^ e
    ((S1_tilde_R10 m).card : ℝ) + ((S2_global m s).card : ℝ) +
    ((BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s)).card : ℝ) ≤
      (evalK0ZeroQ1_440_R9 S m e tNum tDen).toReal * (2 : ℝ) ^ 256 := by
  intro s
  have hs : 0 < s := by dsimp only [s]; positivity
  have hb := badS_k0_union_S1_S2_global_R10 S m s hS hm hs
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
  have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ 192 * phiG4_R9 2 1 * muG4_R9 ^ m ≤ ((d_phiG4_R9_21.mul (d_muG4_R9.pow m)).shift 191).toReal := by
    have hmu_nn : (0 : ℝ) ≤ muG4_R9 := by unfold muG4_R9; norm_num
    have hp := (pow_le_pow_left₀ hmu_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg hmu_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h191 : (1 / 2 : ℝ) * (2 : ℝ) ^ 192 = (2 : ℝ) ^ 191 := by norm_num
    rw [h191, mul_assoc, mul_comm ((2 : ℝ) ^ 191)]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ 191)
  have hS2_le : (1000 / 1831 : ℝ) ≤ d_S2fac375_4625_R9.toReal := DyadicHi.ofRat_sound 1000 1831 (by decide)
  have hS3_le : (13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9) ≤ d_S3o1Q1_4625_R9.toReal := by
    have hp11 : psiB4625_R9 1 1 ≤ 11097953510 / 1000000000 := psiB4625_R9_11_le
    have hrb : rhoB4625_R9 = 32620 / 100000 := rfl
    rw [hrb]
    have hnum : (13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - 32620 / 100000) ≤ (14427339563 : ℝ) / 1617120000 := by
      calc (13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - 32620 / 100000)
          ≤ (13 / 24 : ℝ) * (11097953510 / 1000000000) / (1 - 32620 / 100000) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp11 (by norm_num)) (by norm_num)
        _ = (14427339563 : ℝ) / 1617120000 := by norm_num
    exact hnum.trans (DyadicHi.ofRat_sound 14427339563 1617120000 (by decide))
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
  have h3 : ((13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9)) * rhoB4625_R9 ^ (S - (1 + m)) / s ^ 7 ≤
      (((d_S3o1Q1_4625_R9.mul ((DyadicHi.ofRat tDen tNum).pow 7)).mul (d_rhoB4625_R9.pow (S - (1 + m)))).shift (7 * (e : Int))).toReal := by
    have hrb_nn : (0 : ℝ) ≤ rhoB4625_R9 := by unfold rhoB4625_R9; norm_num
    have hpsi_nn : (0 : ℝ) ≤ (13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9) := by
      have := psiB4625_R9_pos (u := 1) (v := 1) (by norm_num) (by norm_num); unfold rhoB4625_R9; positivity
    have hpb := (pow_le_pow_left₀ hrb_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have ht7 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tDen tNum htN) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    have hfac := (mul_le_mul hS3_le ht7 (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h3' := (mul_le_mul hfac hpb (pow_nonneg hrb_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : ((13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9)) * rhoB4625_R9 ^ (S - (1 + m)) / s ^ 7 =
        ((((13 / 24 : ℝ) * psiB4625_R9 1 1 / (1 - rhoB4625_R9)) * ((tDen : ℝ) / (tNum : ℝ)) ^ 7) * rhoB4625_R9 ^ (S - (1 + m))) *
          (2 : ℝ) ^ (7 * (e : Int)) := by
      dsimp only [s]
      rw [show (7 * (e : Int)) = (((7 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (7 * e) = ((2 : ℝ) ^ e) ^ 7 by rw [mul_comm, pow_mul]]
      have htn : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htN)
      have htd : (tDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htD)
      field_simp
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h3' (by positivity)).trans (DyadicHi.shift_sound _ _)
  unfold evalK0ZeroQ1_440_R9; dsimp only
  have hsum := (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

/-- Slice-range evaluator over `[lo, lo + len)` so `Schedule27Core` can discharge `[0, S)` via parallel `leanchecker` chunks. -/
def evalDropSliceR10 (S m : Nat) (pw : Nat → Nat) (d_invT0 : DyadicHi) (lo : Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | len + 1 =>
    let n := lo + len
    let prev := evalDropSliceR10 S m pw d_invT0 lo len
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      let d := 257 - pw n
      let step := if 1 + m < n then evalLateDropR10 m n d d_invT0 else evalBadDropStepK0ZeroG4_R9 S pw n d
      dyAddFast prev step
    else prev

def slicesCoverR10 (cur S : Nat) : List (Nat × Nat × DyadicHi) → Bool
  | [] => cur == S
  | (lo, hi, _) :: rest => (lo == cur) && decide (cur ≤ hi) && decide (hi ≤ S) && slicesCoverR10 hi S rest

def slicesSumR10 : List (Nat × Nat × DyadicHi) → DyadicHi
  | [] => DyadicHi.zero
  | (_, _, b) :: rest => b.add (slicesSumR10 rest)

/-- Parallel-slice master entrypoint for `Schedule27Core.lean`: discharges `[0, S)` via independent chunk theorems. -/
theorem card_le_of_evalGlobalSlicesR10 (S m e tNum tDen : Nat) (pw : Nat → Nat) (badSet : Finset Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (htN : 0 < tNum) (htD : 0 < tDen)
    (hdrops_ok : ∀ i, 1 ≤ i → i < S → pw i < (if i = 0 then 258 else pw (i - 1)) → pw i < S - i + 1 →
      1 ≤ i ∧ 2 ≤ pw i ∧ pw i ≤ 257)
    (hcov : badSet ⊆ BadS_k0 S 0 ∪
      ((Finset.range S).filter (fun i => 1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1)).biUnion
        (fun i => BadDrop_k0 i (257 - pw i) (dropGap S pw i (257 - pw i)) 0))
    (slices : List (Nat × Nat × DyadicHi))
    (hcover : slicesCoverR10 0 S slices = true)
    (hslices : ∀ s ∈ slices,
      evalDropSliceR10 S m pw (((DyadicHi.ofRat tDen tNum).pow 7).shift (7 * (e : Int))) s.1 (s.2.1 - s.1) = s.2.2)
    (num den : Nat) (hden : 0 < den)
    (hle : ((evalK0ZeroQ1_440_R9 S m e tNum tDen).add (slicesSumR10 slices)).leRat num den = true) :
    (badSet.card : ℝ) ≤ (num : ℝ) / (den : ℝ) * (2 : ℝ) ^ 256 := by
  set s : ℝ := ((tNum : ℝ) / (tDen : ℝ)) / (2 : ℝ) ^ e
  have hs : 0 < s := by dsimp only [s]; positivity
  set d_invT0 := ((DyadicHi.ofRat tDen tNum).pow 7).shift (7 * (e : Int))
  have hinv : 1 / s ^ 7 ≤ d_invT0.toReal := by
    have ht7 := (pow_le_pow_left₀ (by positivity) (DyadicHi.ofRat_sound tDen tNum htN) 7).trans (DyadicHi.pow_sound _ 7 (by decide))
    have hrew : 1 / s ^ 7 = ((tDen : ℝ) / (tNum : ℝ)) ^ 7 * (2 : ℝ) ^ (7 * (e : Int)) := by
      dsimp only [s]
      rw [show (7 * (e : Int)) = (((7 * e : Nat) : Int)) by push_cast; ring, zpow_natCast,
          show (2 : ℝ) ^ (7 * e) = ((2 : ℝ) ^ e) ^ 7 by rw [mul_comm, pow_mul]]
      have htn : (tNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htN)
      have htd : (tDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htD)
      field_simp
    rw [hrew]; exact (mul_le_mul_of_nonneg_right ht7 (by positivity)).trans (DyadicHi.shift_sound _ _)
  let dropPred : Nat → Prop := fun i => 1 ≤ i ∧ pw i < (if i = 0 then 258 else pw (i - 1)) ∧ pw i < S - i + 1
  let dropIdx := (Finset.range S).filter dropPred
  let dropSet : Nat → Finset Nat := fun i =>
    if 1 + m < i then BadDrop_k0 i (257 - pw i) (dropGap S pw i (257 - pw i)) 0 \ (S1_tilde_R10 m ∪ S2_global m s)
    else BadDrop_k0 i (257 - pw i) (dropGap S pw i (257 - pw i)) 0
  have hcov2 : badSet ⊆ ((S1_tilde_R10 m ∪ S2_global m s) ∪ (BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s))) ∪ dropIdx.biUnion dropSet := by
    intro x hx
    rcases Finset.mem_union.mp (hcov hx) with hB | hE
    · by_cases h12 : x ∈ S1_tilde_R10 m ∪ S2_global m s
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h12)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB, h12⟩))
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hE
      by_cases hgt : 1 + m < i
      · by_cases h12 : x ∈ S1_tilde_R10 m ∪ S2_global m s
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h12)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by dsimp only [dropSet]; rw [if_pos hgt]; exact Finset.mem_sdiff.mpr ⟨hxi, h12⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, by dsimp only [dropSet]; rw [if_neg hgt]; exact hxi⟩)
  have hcard_split : (badSet.card : ℝ) ≤
      (((S1_tilde_R10 m).card : ℝ) + ((S2_global m s).card : ℝ) + ((BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s)).card : ℝ)) +
      (∑ i ∈ dropIdx, ((dropSet i).card : ℝ)) := by
    have h1 := (Finset.card_le_card hcov2).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (S1_tilde_R10 m ∪ S2_global m s) (BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s))
    have h3 := Finset.card_union_le (S1_tilde_R10 m) (S2_global m s)
    have h4 := Finset.card_biUnion_le (s := dropIdx) (t := dropSet)
    have hnat : badSet.card ≤ (((S1_tilde_R10 m).card + (S2_global m s).card) + (BadS_k0 S 0 \ (S1_tilde_R10 m ∪ S2_global m s)).card) +
        ∑ i ∈ dropIdx, (dropSet i).card := by omega
    exact_mod_cast hnat
  have hk0_le := evalK0ZeroQ1_440_R9_global_sound S m e tNum tDen hS hm htN htD
  have hslice_bound : ∀ lo len, lo + len ≤ S →
      (∑ i ∈ (Finset.Ico lo (lo + len)).filter dropPred, ((dropSet i).card : ℝ)) ≤
      (evalDropSliceR10 S m pw d_invT0 lo len).toReal * (2 : ℝ) ^ 256 := by
    intro lo len; induction len with
    | zero => intro _; simp [evalDropSliceR10, DyadicHi.toReal_zero]
    | succ len ih =>
      intro hleS
      have hih := ih (by omega)
      have hico : Finset.Ico lo (lo + (len + 1)) = insert (lo + len) (Finset.Ico lo (lo + len)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.filter_insert, evalDropSliceR10]
      set n := lo + len
      by_cases h1 : dropPred n
      · have h2 : 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 :=
          ⟨h1.1, by omega, h1.2.1, h1.2.2⟩
        have hnotmem : n ∉ (Finset.Ico lo n).filter dropPred := by
          simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [if_pos h1, if_pos h2, Finset.sum_insert hnotmem]
        have hok := hdrops_ok n h1.1 (by omega) h1.2.1 h1.2.2
        have hstep : ((dropSet n).card : ℝ) ≤
            (if 1 + m < n then evalLateDropR10 m n (257 - pw n) d_invT0
             else evalBadDropStepK0ZeroG4_R9 S pw n (257 - pw n)).toReal * (2 : ℝ) ^ 256 := by
          dsimp only [dropSet]; split_ifs with hgt
          · exact evalLateDropR10_sound m n (257 - pw n) (dropGap S pw n (257 - pw n)) hgt (by omega) (by omega) s hs d_invT0 hinv
          · exact evalBadDropStepK0ZeroG4_R9_sound S pw n (257 - pw n) hok.1 (by omega) (by omega)
        exact add_dyadic_fast_bound (le_of_eq (add_comm _ _)) hih hstep
      · have h2 : ¬ (1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1) :=
          fun h => h1 ⟨h.1, h.2.2.1, h.2.2.2⟩
        rw [if_neg h1, if_neg h2]; exact hih
  have hlist_bound : ∀ (ls : List (Nat × Nat × DyadicHi)) (cur : Nat),
      slicesCoverR10 cur S ls = true →
      (∀ t ∈ ls, evalDropSliceR10 S m pw d_invT0 t.1 (t.2.1 - t.1) = t.2.2) →
      (∑ i ∈ (Finset.Ico cur S).filter dropPred, ((dropSet i).card : ℝ)) ≤
      (slicesSumR10 ls).toReal * (2 : ℝ) ^ 256 := by
    intro ls; induction ls with
    | nil =>
      intro cur hc _
      simp only [slicesCoverR10, beq_iff_eq] at hc
      subst hc; simp [slicesSumR10, DyadicHi.toReal_zero]
    | cons hd tl ih =>
      rcases hd with ⟨lo, hi, b⟩
      intro cur hc hsl
      simp only [slicesCoverR10, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hlo, hch⟩, hhiS⟩, hrest⟩ := hc
      rcases hlo with rfl
      have hhead_eq : evalDropSliceR10 S m pw d_invT0 lo (hi - lo) = b :=
        hsl (lo, hi, b) List.mem_cons_self
      have hhead_le : (∑ i ∈ (Finset.Ico lo hi).filter dropPred, ((dropSet i).card : ℝ)) ≤
          b.toReal * (2 : ℝ) ^ 256 := by
        have h := hslice_bound lo (hi - lo) (by omega)
        rw [show lo + (hi - lo) = hi by omega, hhead_eq] at h
        exact h
      have htl_le := ih hi hrest (fun t ht => hsl t (List.mem_cons_of_mem _ ht))
      have hunion : (Finset.Ico lo S).filter dropPred =
          (Finset.Ico lo hi).filter dropPred ∪ (Finset.Ico hi S).filter dropPred := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]; constructor
        · intro ⟨⟨h1, h2⟩, hp⟩; by_cases hlt : x < hi
          · exact Or.inl ⟨⟨h1, hlt⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint ((Finset.Ico lo hi).filter dropPred) ((Finset.Ico hi S).filter dropPred) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
      rw [hunion, Finset.sum_union hdisj, slicesSumR10]
      exact add_dyadic_bound le_rfl hhead_le htl_le
  have hSenv_le : (∑ i ∈ dropIdx, ((dropSet i).card : ℝ)) ≤ (slicesSumR10 slices).toReal * (2 : ℝ) ^ 256 := by
    have h := hlist_bound slices 0 hcover hslices
    have h0 : Finset.Ico 0 S = Finset.range S := by ext x; simp only [Finset.mem_Ico, Finset.mem_range]; omega
    rwa [h0] at h
  have htot := hcard_split.trans (add_le_add hk0_le hSenv_le)
  rw [← add_mul] at htot
  have hdy := mul_le_mul_of_nonneg_right
    (DyadicHi.add_sound (evalK0ZeroQ1_440_R9 S m e tNum tDen) (slicesSumR10 slices))
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  have hrat := mul_le_mul_of_nonneg_right
    (DyadicHi.leRat_sound ((evalK0ZeroQ1_440_R9 S m e tNum tDen).add (slicesSumR10 slices)) num den hden hle)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 256)
  exact htot.trans (hdy.trans hrat)

end
end ShorECDLP.Entrant.SkywalkTail485

namespace ShorECDLP.Entrant.SkywalkTail485

/-- Exact balanced-tree post-width schedule matching `Env460Walk.env460PostW` definitionally. -/
def pw440R10 (i : Nat) : Nat :=
  if 439 ≤ i then 2 else
  (if i < 266 then (if i < 125 then (if i < 75 then (if i < 50 then (if i < 38 then (if i < 30 then (if i < 28 then (if i < 1 then 258 else 257) else (if i < 29 then 256 else 255)) else (if i < 34 then (if i < 33 then 254 else 253) else (if i < 35 then 252 else 251))) else (if i < 44 then (if i < 40 then (if i < 39 then 250 else 249) else (if i < 43 then 248 else 247)) else (if i < 47 then (if i < 45 then 246 else 245) else (if i < 49 then 244 else 243)))) else (if i < 63 then (if i < 57 then (if i < 54 then (if i < 52 then 242 else 241) else (if i < 55 then 240 else 239)) else (if i < 60 then (if i < 58 then 238 else 237) else (if i < 61 then 236 else 235))) else (if i < 69 then (if i < 66 then (if i < 64 then 234 else 233) else (if i < 68 then 232 else 231)) else (if i < 72 then (if i < 71 then 230 else 229) else (if i < 74 then 228 else 227))))) else (if i < 100 then (if i < 88 then (if i < 82 then (if i < 78 then (if i < 77 then 226 else 225) else (if i < 80 then 224 else 223)) else (if i < 85 then (if i < 83 then 222 else 221) else (if i < 86 then 220 else 219))) else (if i < 94 then (if i < 91 then (if i < 89 then 218 else 217) else (if i < 92 then 216 else 215)) else (if i < 97 then (if i < 96 then 214 else 213) else (if i < 99 then 212 else 211)))) else (if i < 113 then (if i < 106 then (if i < 103 then (if i < 102 then 210 else 209) else (if i < 105 then 208 else 207)) else (if i < 109 then (if i < 108 then 206 else 205) else (if i < 111 then 204 else 203))) else (if i < 119 then (if i < 116 then (if i < 114 then 202 else 201) else (if i < 117 then 200 else 199)) else (if i < 122 then (if i < 120 then 198 else 197) else (if i < 123 then 196 else 195)))))) else (if i < 174 then (if i < 150 then (if i < 137 then (if i < 131 then (if i < 128 then (if i < 126 then 194 else 193) else (if i < 130 then 192 else 191)) else (if i < 134 then (if i < 133 then 190 else 189) else (if i < 136 then 188 else 187))) else (if i < 143 then (if i < 140 then (if i < 139 then 186 else 185) else (if i < 142 then 184 else 183)) else (if i < 146 then (if i < 145 then 182 else 181) else (if i < 148 then 180 else 179)))) else (if i < 162 then (if i < 156 then (if i < 153 then (if i < 151 then 178 else 177) else (if i < 154 then 176 else 175)) else (if i < 159 then (if i < 157 then 174 else 173) else (if i < 160 then 172 else 171))) else (if i < 168 then (if i < 165 then (if i < 163 then 170 else 169) else (if i < 167 then 168 else 167)) else (if i < 171 then (if i < 170 then 166 else 165) else (if i < 173 then 164 else 163))))) else (if i < 199 then (if i < 187 then (if i < 180 then (if i < 177 then (if i < 176 then 162 else 161) else (if i < 179 then 160 else 159)) else (if i < 183 then (if i < 182 then 158 else 157) else (if i < 185 then 156 else 155))) else (if i < 193 then (if i < 190 then (if i < 188 then 154 else 153) else (if i < 191 then 152 else 151)) else (if i < 196 then (if i < 194 then 150 else 149) else (if i < 197 then 148 else 147)))) else (if i < 258 then (if i < 205 then (if i < 202 then (if i < 200 then 146 else 145) else (if i < 204 then 144 else 143)) else (if i < 207 then (if i < 206 then 142 else 141) else (if i < 257 then 140 else 139))) else (if i < 262 then (if i < 260 then (if i < 259 then 138 else 137) else (if i < 261 then 136 else 135)) else (if i < 264 then (if i < 263 then 134 else 133) else (if i < 265 then 132 else 131))))))) else (if i < 354 then (if i < 302 then (if i < 282 then (if i < 274 then (if i < 270 then (if i < 268 then (if i < 267 then 130 else 129) else (if i < 269 then 128 else 127)) else (if i < 272 then (if i < 271 then 126 else 125) else (if i < 273 then 124 else 123))) else (if i < 278 then (if i < 276 then (if i < 275 then 122 else 121) else (if i < 277 then 120 else 119)) else (if i < 280 then (if i < 279 then 118 else 117) else (if i < 281 then 116 else 115)))) else (if i < 291 then (if i < 286 then (if i < 284 then (if i < 283 then 114 else 113) else (if i < 285 then 112 else 111)) else (if i < 289 then (if i < 287 then 110 else 109) else (if i < 290 then 108 else 107))) else (if i < 296 then (if i < 293 then (if i < 292 then 106 else 105) else (if i < 294 then 104 else 103)) else (if i < 299 then (if i < 297 then 102 else 101) else (if i < 300 then 100 else 99))))) else (if i < 328 then (if i < 315 then (if i < 308 then (if i < 305 then (if i < 303 then 98 else 97) else (if i < 306 then 96 else 95)) else (if i < 311 then (if i < 310 then 94 else 93) else (if i < 313 then 92 else 91))) else (if i < 321 then (if i < 318 then (if i < 316 then 90 else 89) else (if i < 320 then 88 else 87)) else (if i < 324 then (if i < 323 then 86 else 85) else (if i < 326 then 84 else 83)))) else (if i < 341 then (if i < 334 then (if i < 331 then (if i < 329 then 82 else 81) else (if i < 333 then 80 else 79)) else (if i < 338 then (if i < 336 then 78 else 77) else (if i < 339 then 76 else 75))) else (if i < 347 then (if i < 344 then (if i < 343 then 74 else 73) else (if i < 346 then 72 else 71)) else (if i < 351 then (if i < 349 then 70 else 69) else (if i < 352 then 68 else 67)))))) else (if i < 406 then (if i < 380 then (if i < 367 then (if i < 361 then (if i < 357 then (if i < 356 then 66 else 65) else (if i < 359 then 64 else 63)) else (if i < 364 then (if i < 362 then 62 else 61) else (if i < 365 then 60 else 59))) else (if i < 374 then (if i < 370 then (if i < 369 then 58 else 57) else (if i < 372 then 56 else 55)) else (if i < 377 then (if i < 375 then 54 else 53) else (if i < 379 then 52 else 51)))) else (if i < 394 then (if i < 387 then (if i < 383 then (if i < 382 then 50 else 49) else (if i < 385 then 48 else 47)) else (if i < 390 then (if i < 388 then 46 else 45) else (if i < 392 then 44 else 43))) else (if i < 402 then (if i < 397 then (if i < 395 then 42 else 41) else (if i < 401 then 40 else 39)) else (if i < 404 then (if i < 403 then 38 else 37) else (if i < 405 then 36 else 35))))) else (if i < 422 then (if i < 414 then (if i < 410 then (if i < 408 then (if i < 407 then 34 else 33) else (if i < 409 then 32 else 31)) else (if i < 412 then (if i < 411 then 30 else 29) else (if i < 413 then 28 else 27))) else (if i < 418 then (if i < 416 then (if i < 415 then 26 else 25) else (if i < 417 then 24 else 23)) else (if i < 420 then (if i < 419 then 22 else 21) else (if i < 421 then 20 else 19)))) else (if i < 430 then (if i < 426 then (if i < 424 then (if i < 423 then 18 else 17) else (if i < 425 then 16 else 15)) else (if i < 428 then (if i < 427 then 14 else 13) else (if i < 429 then 12 else 11))) else (if i < 434 then (if i < 432 then (if i < 431 then 10 else 9) else (if i < 433 then 8 else 7)) else (if i < 436 then (if i < 435 then 6 else 5) else (if i < 437 then 4 else (if i < 438 then 3 else 2)))))))))

def d_invT0_R10 : DyadicHi := ((DyadicHi.ofRat 1000 1715).pow 7).shift (7 * (49 : Int))

section Cert102R10
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem sliceR10_0_217 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 0 217 = ⟨3024795257, -51⟩ := by
  decide +kernel

private theorem sliceR10_217_257 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 217 40 = ⟨0, 0⟩ := by
  decide +kernel

private theorem sliceR10_257_258 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 257 1 = ⟨2236200023, -57⟩ := by
  decide +kernel

private theorem sliceR10_258_259 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 258 1 = ⟨2252499228, -57⟩ := by
  decide +kernel

private theorem sliceR10_259_260 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 259 1 = ⟨2260648830, -57⟩ := by
  decide +kernel

private theorem sliceR10_260_261 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 260 1 = ⟨2264723632, -57⟩ := by
  decide +kernel

private theorem sliceR10_261_262 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 261 1 = ⟨2266761032, -57⟩ := by
  decide +kernel

private theorem sliceR10_262_263 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 262 1 = ⟨2267779733, -57⟩ := by
  decide +kernel

private theorem sliceR10_263_264 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 263 1 = ⟨2268289083, -57⟩ := by
  decide +kernel

private theorem sliceR10_264_265 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 264 1 = ⟨2268543758, -57⟩ := by
  decide +kernel

private theorem sliceR10_265_266 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 265 1 = ⟨2268705752, -57⟩ := by
  decide +kernel

private theorem sliceR10_266_267 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 266 1 = ⟨2268769421, -57⟩ := by
  decide +kernel

private theorem sliceR10_267_268 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 267 1 = ⟨2268801255, -57⟩ := by
  decide +kernel

private theorem sliceR10_268_269 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 268 1 = ⟨2268851829, -57⟩ := by
  decide +kernel

private theorem sliceR10_269_270 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 269 1 = ⟨2268959646, -57⟩ := by
  decide +kernel

private theorem sliceR10_270_271 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 270 1 = ⟨2269062210, -57⟩ := by
  decide +kernel

private theorem sliceR10_271_272 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 271 1 = ⟨2269040159, -57⟩ := by
  decide +kernel

private theorem sliceR10_272_273 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 272 1 = ⟨2269131954, -57⟩ := by
  decide +kernel

private theorem sliceR10_273_274 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 273 1 = ⟨2269138780, -57⟩ := by
  decide +kernel

private theorem sliceR10_274_275 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 274 1 = ⟨2269148675, -57⟩ := by
  decide +kernel

private theorem sliceR10_275_276 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 275 1 = ⟨2269244780, -57⟩ := by
  decide +kernel

private theorem sliceR10_276_277 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 276 1 = ⟨2269392021, -57⟩ := by
  decide +kernel

private theorem sliceR10_277_278 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 277 1 = ⟨2269641031, -57⟩ := by
  decide +kernel

private theorem sliceR10_278_279 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 278 1 = ⟨2270079424, -57⟩ := by
  decide +kernel

private theorem sliceR10_279_280 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 279 1 = ⟨2270725794, -57⟩ := by
  decide +kernel

private theorem sliceR10_280_281 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 280 1 = ⟨2271747832, -57⟩ := by
  decide +kernel

private theorem sliceR10_281_282 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 281 1 = ⟨2273425336, -57⟩ := by
  decide +kernel

private theorem sliceR10_282_283 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 282 1 = ⟨2276247647, -57⟩ := by
  decide +kernel

private theorem sliceR10_283_284 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 283 1 = ⟨2280627328, -57⟩ := by
  decide +kernel

private theorem sliceR10_284_285 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 284 1 = ⟨2287934987, -57⟩ := by
  decide +kernel

private theorem sliceR10_285_286 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 285 1 = ⟨2299122059, -57⟩ := by
  decide +kernel

private theorem sliceR10_286_287 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 286 1 = ⟨2318043063, -57⟩ := by
  decide +kernel

private theorem sliceR10_287_288 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 287 1 = ⟨2346729029, -57⟩ := by
  decide +kernel

private theorem sliceR10_288_290 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 288 2 = ⟨2980091245, -58⟩ := by
  decide +kernel

private theorem sliceR10_290_291 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 290 1 = ⟨3053155632, -58⟩ := by
  decide +kernel

private theorem sliceR10_291_292 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 291 1 = ⟨3173315537, -58⟩ := by
  decide +kernel

private theorem sliceR10_292_293 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 292 1 = ⟨3359039445, -58⟩ := by
  decide +kernel

private theorem sliceR10_293_294 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 293 1 = ⟨3660929820, -58⟩ := by
  decide +kernel

private theorem sliceR10_294_295 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 294 1 = ⟨4129164601, -58⟩ := by
  decide +kernel

private theorem sliceR10_295_297 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 295 2 = ⟨2962851068, -58⟩ := by
  decide +kernel

private theorem sliceR10_297_298 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 297 1 = ⟨3559137474, -58⟩ := by
  decide +kernel

private theorem sliceR10_298_300 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 298 2 = ⟨2489816091, -58⟩ := by
  decide +kernel

private theorem sliceR10_300_301 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 300 1 = ⟨3235547491, -58⟩ := by
  decide +kernel

private theorem sliceR10_301_303 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 301 2 = ⟨2392572671, -58⟩ := by
  decide +kernel

private theorem sliceR10_303_304 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 303 1 = ⟨3312990044, -58⟩ := by
  decide +kernel

private theorem sliceR10_304_306 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 304 2 = ⟨2482319595, -58⟩ := by
  decide +kernel

private theorem sliceR10_306_307 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 306 1 = ⟨3620292951, -58⟩ := by
  decide +kernel

private theorem sliceR10_307_309 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 307 2 = ⟨2782504713, -58⟩ := by
  decide +kernel

private theorem sliceR10_309_311 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 309 2 = ⟨4261082172, -59⟩ := by
  decide +kernel

private theorem sliceR10_311_312 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 311 1 = ⟨3236817343, -58⟩ := by
  decide +kernel

private theorem sliceR10_312_314 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 312 2 = ⟨2493565161, -58⟩ := by
  decide +kernel

private theorem sliceR10_314_316 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 314 2 = ⟨3897108594, -59⟩ := by
  decide +kernel

private theorem sliceR10_316_317 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 316 1 = ⟨2986200399, -58⟩ := by
  decide +kernel

private theorem sliceR10_317_319 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 317 2 = ⟨2347642364, -58⟩ := by
  decide +kernel

private theorem sliceR10_319_321 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 319 2 = ⟨3665864709, -59⟩ := by
  decide +kernel

private theorem sliceR10_321_322 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 321 1 = ⟨2826913404, -58⟩ := by
  decide +kernel

private theorem sliceR10_322_324 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 322 2 = ⟨2222450853, -58⟩ := by
  decide +kernel

private theorem sliceR10_324_325 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 324 1 = ⟨3432787673, -58⟩ := by
  decide +kernel

private theorem sliceR10_325_327 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 325 2 = ⟨2704816541, -58⟩ := by
  decide +kernel

private theorem sliceR10_327_329 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 327 2 = ⟨4219451829, -59⟩ := by
  decide +kernel

private theorem sliceR10_329_330 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 329 1 = ⟨3293837507, -58⟩ := by
  decide +kernel

private theorem sliceR10_330_332 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 330 2 = ⟨2590353091, -58⟩ := by
  decide +kernel

private theorem sliceR10_332_334 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 332 2 = ⟨4006477906, -59⟩ := by
  decide +kernel

private theorem sliceR10_334_335 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 334 1 = ⟨3146166334, -58⟩ := by
  decide +kernel

private theorem sliceR10_335_337 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 335 2 = ⟨2446297752, -58⟩ := by
  decide +kernel

private theorem sliceR10_337_339 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 337 2 = ⟨3852356634, -59⟩ := by
  decide +kernel

private theorem sliceR10_339_340 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 339 1 = ⟨3012063188, -58⟩ := by
  decide +kernel

private theorem sliceR10_340_342 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 340 2 = ⟨2325246974, -58⟩ := by
  decide +kernel

private theorem sliceR10_342_344 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 342 2 = ⟨3654029634, -59⟩ := by
  decide +kernel

private theorem sliceR10_344_345 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 344 1 = ⟨2825865997, -58⟩ := by
  decide +kernel

private theorem sliceR10_345_347 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 345 2 = ⟨2225543739, -58⟩ := by
  decide +kernel

private theorem sliceR10_347_348 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 347 1 = ⟨3469811871, -58⟩ := by
  decide +kernel

private theorem sliceR10_348_350 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 348 2 = ⟨2683368892, -58⟩ := by
  decide +kernel

private theorem sliceR10_350_352 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 350 2 = ⟨4225846092, -59⟩ := by
  decide +kernel

private theorem sliceR10_352_353 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 352 1 = ⟨3259147989, -58⟩ := by
  decide +kernel

private theorem sliceR10_353_355 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 353 2 = ⟨2564291784, -58⟩ := by
  decide +kernel

private theorem sliceR10_355_357 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 355 2 = ⟨3999950068, -59⟩ := by
  decide +kernel

private theorem sliceR10_357_358 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 357 1 = ⟨3091017285, -58⟩ := by
  decide +kernel

private theorem sliceR10_358_360 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 358 2 = ⟨2428416171, -58⟩ := by
  decide +kernel

private theorem sliceR10_360_362 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 360 2 = ⟨3748328676, -59⟩ := by
  decide +kernel

private theorem sliceR10_362_363 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 362 1 = ⟨2938344947, -58⟩ := by
  decide +kernel

private theorem sliceR10_363_365 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 363 2 = ⟨2288498574, -58⟩ := by
  decide +kernel

private theorem sliceR10_365_366 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 365 1 = ⟨3539879342, -58⟩ := by
  decide +kernel

private theorem sliceR10_366_368 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 366 2 = ⟨2780134221, -58⟩ := by
  decide +kernel

private theorem sliceR10_368_370 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 368 2 = ⟨4284779210, -59⟩ := by
  decide +kernel

private theorem sliceR10_370_371 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 370 1 = ⟨3356307210, -58⟩ := by
  decide +kernel

private theorem sliceR10_371_373 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 371 2 = ⟨2611968246, -58⟩ := by
  decide +kernel

private theorem sliceR10_373_375 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 373 2 = ⟨4047183053, -59⟩ := by
  decide +kernel

private theorem sliceR10_375_376 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 375 1 = ⟨3170357277, -58⟩ := by
  decide +kernel

private theorem sliceR10_376_378 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 376 2 = ⟨2443673738, -58⟩ := by
  decide +kernel

private theorem sliceR10_378_380 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 378 2 = ⟨3839220662, -59⟩ := by
  decide +kernel

private theorem sliceR10_380_381 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 380 1 = ⟨2985935139, -58⟩ := by
  decide +kernel

private theorem sliceR10_381_383 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 381 2 = ⟨2317415927, -58⟩ := by
  decide +kernel

private theorem sliceR10_383_384 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 383 1 = ⟨3637491924, -58⟩ := by
  decide +kernel

private theorem sliceR10_384_386 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 384 2 = ⟨2860617999, -58⟩ := by
  decide +kernel

private theorem sliceR10_386_388 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 386 2 = ⟨2307199333, -58⟩ := by
  decide +kernel

private theorem sliceR10_388_389 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 388 1 = ⟨3677247951, -58⟩ := by
  decide +kernel

private theorem sliceR10_389_391 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 389 2 = ⟨3147584226, -58⟩ := by
  decide +kernel

private theorem sliceR10_391_393 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 391 2 = ⟨2859368964, -58⟩ := by
  decide +kernel

private theorem sliceR10_393_395 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 393 2 = ⟨2763715805, -58⟩ := by
  decide +kernel

private theorem sliceR10_395_396 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 395 1 = ⟨2271153464, -57⟩ := by
  decide +kernel

private theorem sliceR10_396_398 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 396 2 = ⟨2361927396, -57⟩ := by
  decide +kernel

private theorem sliceR10_398_439 :
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 398 41 = ⟨0, 0⟩ := by
  decide +kernel

def slices102R10 : List (Nat × Nat × DyadicHi) := [
  (0, 217, ⟨3024795257, -51⟩),
  (217, 257, ⟨0, 0⟩),
  (257, 258, ⟨2236200023, -57⟩),
  (258, 259, ⟨2252499228, -57⟩),
  (259, 260, ⟨2260648830, -57⟩),
  (260, 261, ⟨2264723632, -57⟩),
  (261, 262, ⟨2266761032, -57⟩),
  (262, 263, ⟨2267779733, -57⟩),
  (263, 264, ⟨2268289083, -57⟩),
  (264, 265, ⟨2268543758, -57⟩),
  (265, 266, ⟨2268705752, -57⟩),
  (266, 267, ⟨2268769421, -57⟩),
  (267, 268, ⟨2268801255, -57⟩),
  (268, 269, ⟨2268851829, -57⟩),
  (269, 270, ⟨2268959646, -57⟩),
  (270, 271, ⟨2269062210, -57⟩),
  (271, 272, ⟨2269040159, -57⟩),
  (272, 273, ⟨2269131954, -57⟩),
  (273, 274, ⟨2269138780, -57⟩),
  (274, 275, ⟨2269148675, -57⟩),
  (275, 276, ⟨2269244780, -57⟩),
  (276, 277, ⟨2269392021, -57⟩),
  (277, 278, ⟨2269641031, -57⟩),
  (278, 279, ⟨2270079424, -57⟩),
  (279, 280, ⟨2270725794, -57⟩),
  (280, 281, ⟨2271747832, -57⟩),
  (281, 282, ⟨2273425336, -57⟩),
  (282, 283, ⟨2276247647, -57⟩),
  (283, 284, ⟨2280627328, -57⟩),
  (284, 285, ⟨2287934987, -57⟩),
  (285, 286, ⟨2299122059, -57⟩),
  (286, 287, ⟨2318043063, -57⟩),
  (287, 288, ⟨2346729029, -57⟩),
  (288, 290, ⟨2980091245, -58⟩),
  (290, 291, ⟨3053155632, -58⟩),
  (291, 292, ⟨3173315537, -58⟩),
  (292, 293, ⟨3359039445, -58⟩),
  (293, 294, ⟨3660929820, -58⟩),
  (294, 295, ⟨4129164601, -58⟩),
  (295, 297, ⟨2962851068, -58⟩),
  (297, 298, ⟨3559137474, -58⟩),
  (298, 300, ⟨2489816091, -58⟩),
  (300, 301, ⟨3235547491, -58⟩),
  (301, 303, ⟨2392572671, -58⟩),
  (303, 304, ⟨3312990044, -58⟩),
  (304, 306, ⟨2482319595, -58⟩),
  (306, 307, ⟨3620292951, -58⟩),
  (307, 309, ⟨2782504713, -58⟩),
  (309, 311, ⟨4261082172, -59⟩),
  (311, 312, ⟨3236817343, -58⟩),
  (312, 314, ⟨2493565161, -58⟩),
  (314, 316, ⟨3897108594, -59⟩),
  (316, 317, ⟨2986200399, -58⟩),
  (317, 319, ⟨2347642364, -58⟩),
  (319, 321, ⟨3665864709, -59⟩),
  (321, 322, ⟨2826913404, -58⟩),
  (322, 324, ⟨2222450853, -58⟩),
  (324, 325, ⟨3432787673, -58⟩),
  (325, 327, ⟨2704816541, -58⟩),
  (327, 329, ⟨4219451829, -59⟩),
  (329, 330, ⟨3293837507, -58⟩),
  (330, 332, ⟨2590353091, -58⟩),
  (332, 334, ⟨4006477906, -59⟩),
  (334, 335, ⟨3146166334, -58⟩),
  (335, 337, ⟨2446297752, -58⟩),
  (337, 339, ⟨3852356634, -59⟩),
  (339, 340, ⟨3012063188, -58⟩),
  (340, 342, ⟨2325246974, -58⟩),
  (342, 344, ⟨3654029634, -59⟩),
  (344, 345, ⟨2825865997, -58⟩),
  (345, 347, ⟨2225543739, -58⟩),
  (347, 348, ⟨3469811871, -58⟩),
  (348, 350, ⟨2683368892, -58⟩),
  (350, 352, ⟨4225846092, -59⟩),
  (352, 353, ⟨3259147989, -58⟩),
  (353, 355, ⟨2564291784, -58⟩),
  (355, 357, ⟨3999950068, -59⟩),
  (357, 358, ⟨3091017285, -58⟩),
  (358, 360, ⟨2428416171, -58⟩),
  (360, 362, ⟨3748328676, -59⟩),
  (362, 363, ⟨2938344947, -58⟩),
  (363, 365, ⟨2288498574, -58⟩),
  (365, 366, ⟨3539879342, -58⟩),
  (366, 368, ⟨2780134221, -58⟩),
  (368, 370, ⟨4284779210, -59⟩),
  (370, 371, ⟨3356307210, -58⟩),
  (371, 373, ⟨2611968246, -58⟩),
  (373, 375, ⟨4047183053, -59⟩),
  (375, 376, ⟨3170357277, -58⟩),
  (376, 378, ⟨2443673738, -58⟩),
  (378, 380, ⟨3839220662, -59⟩),
  (380, 381, ⟨2985935139, -58⟩),
  (381, 383, ⟨2317415927, -58⟩),
  (383, 384, ⟨3637491924, -58⟩),
  (384, 386, ⟨2860617999, -58⟩),
  (386, 388, ⟨2307199333, -58⟩),
  (388, 389, ⟨3677247951, -58⟩),
  (389, 391, ⟨3147584226, -58⟩),
  (391, 393, ⟨2859368964, -58⟩),
  (393, 395, ⟨2763715805, -58⟩),
  (395, 396, ⟨2271153464, -57⟩),
  (396, 398, ⟨2361927396, -57⟩),
  (398, 439, ⟨0, 0⟩)
]

private theorem slices_cons {P : Nat × Nat × DyadicHi → Prop}
    {x : Nat × Nat × DyadicHi} {xs : List (Nat × Nat × DyadicHi)}
    (hx : P x) (hxs : ∀ s ∈ xs, P s) : ∀ s ∈ x :: xs, P s := by
  intro s hs; rcases List.mem_cons.mp hs with rfl | h; exact hx; exact hxs s h

theorem slices102R10_all : ∀ s ∈ slices102R10,
    evalDropSliceR10 439 215 pw440R10 d_invT0_R10 s.1 (s.2.1 - s.1) = s.2.2 :=
  slices_cons sliceR10_0_217 <|
  slices_cons sliceR10_217_257 <|
  slices_cons sliceR10_257_258 <|
  slices_cons sliceR10_258_259 <|
  slices_cons sliceR10_259_260 <|
  slices_cons sliceR10_260_261 <|
  slices_cons sliceR10_261_262 <|
  slices_cons sliceR10_262_263 <|
  slices_cons sliceR10_263_264 <|
  slices_cons sliceR10_264_265 <|
  slices_cons sliceR10_265_266 <|
  slices_cons sliceR10_266_267 <|
  slices_cons sliceR10_267_268 <|
  slices_cons sliceR10_268_269 <|
  slices_cons sliceR10_269_270 <|
  slices_cons sliceR10_270_271 <|
  slices_cons sliceR10_271_272 <|
  slices_cons sliceR10_272_273 <|
  slices_cons sliceR10_273_274 <|
  slices_cons sliceR10_274_275 <|
  slices_cons sliceR10_275_276 <|
  slices_cons sliceR10_276_277 <|
  slices_cons sliceR10_277_278 <|
  slices_cons sliceR10_278_279 <|
  slices_cons sliceR10_279_280 <|
  slices_cons sliceR10_280_281 <|
  slices_cons sliceR10_281_282 <|
  slices_cons sliceR10_282_283 <|
  slices_cons sliceR10_283_284 <|
  slices_cons sliceR10_284_285 <|
  slices_cons sliceR10_285_286 <|
  slices_cons sliceR10_286_287 <|
  slices_cons sliceR10_287_288 <|
  slices_cons sliceR10_288_290 <|
  slices_cons sliceR10_290_291 <|
  slices_cons sliceR10_291_292 <|
  slices_cons sliceR10_292_293 <|
  slices_cons sliceR10_293_294 <|
  slices_cons sliceR10_294_295 <|
  slices_cons sliceR10_295_297 <|
  slices_cons sliceR10_297_298 <|
  slices_cons sliceR10_298_300 <|
  slices_cons sliceR10_300_301 <|
  slices_cons sliceR10_301_303 <|
  slices_cons sliceR10_303_304 <|
  slices_cons sliceR10_304_306 <|
  slices_cons sliceR10_306_307 <|
  slices_cons sliceR10_307_309 <|
  slices_cons sliceR10_309_311 <|
  slices_cons sliceR10_311_312 <|
  slices_cons sliceR10_312_314 <|
  slices_cons sliceR10_314_316 <|
  slices_cons sliceR10_316_317 <|
  slices_cons sliceR10_317_319 <|
  slices_cons sliceR10_319_321 <|
  slices_cons sliceR10_321_322 <|
  slices_cons sliceR10_322_324 <|
  slices_cons sliceR10_324_325 <|
  slices_cons sliceR10_325_327 <|
  slices_cons sliceR10_327_329 <|
  slices_cons sliceR10_329_330 <|
  slices_cons sliceR10_330_332 <|
  slices_cons sliceR10_332_334 <|
  slices_cons sliceR10_334_335 <|
  slices_cons sliceR10_335_337 <|
  slices_cons sliceR10_337_339 <|
  slices_cons sliceR10_339_340 <|
  slices_cons sliceR10_340_342 <|
  slices_cons sliceR10_342_344 <|
  slices_cons sliceR10_344_345 <|
  slices_cons sliceR10_345_347 <|
  slices_cons sliceR10_347_348 <|
  slices_cons sliceR10_348_350 <|
  slices_cons sliceR10_350_352 <|
  slices_cons sliceR10_352_353 <|
  slices_cons sliceR10_353_355 <|
  slices_cons sliceR10_355_357 <|
  slices_cons sliceR10_357_358 <|
  slices_cons sliceR10_358_360 <|
  slices_cons sliceR10_360_362 <|
  slices_cons sliceR10_362_363 <|
  slices_cons sliceR10_363_365 <|
  slices_cons sliceR10_365_366 <|
  slices_cons sliceR10_366_368 <|
  slices_cons sliceR10_368_370 <|
  slices_cons sliceR10_370_371 <|
  slices_cons sliceR10_371_373 <|
  slices_cons sliceR10_373_375 <|
  slices_cons sliceR10_375_376 <|
  slices_cons sliceR10_376_378 <|
  slices_cons sliceR10_378_380 <|
  slices_cons sliceR10_380_381 <|
  slices_cons sliceR10_381_383 <|
  slices_cons sliceR10_383_384 <|
  slices_cons sliceR10_384_386 <|
  slices_cons sliceR10_386_388 <|
  slices_cons sliceR10_388_389 <|
  slices_cons sliceR10_389_391 <|
  slices_cons sliceR10_391_393 <|
  slices_cons sliceR10_393_395 <|
  slices_cons sliceR10_395_396 <|
  slices_cons sliceR10_396_398 <|
  slices_cons sliceR10_398_439 <|
  fun _ h => nomatch h

end Cert102R10
end ShorECDLP.Entrant.SkywalkTail485
