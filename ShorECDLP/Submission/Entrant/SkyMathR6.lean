import ShorECDLP.Submission.Entrant.SkyMath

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

/-! ### 16. Round 6: `a = 5/2` (`F25 / B45`) Midpoint-Split Tail-Drop Bound (`S1_k0_zero`) -/

def P_F25 (C D : ℝ) : ℝ :=
  15508660614165356461853750270168772599596711936 * D ^ 36 + 2162770118896089248428702991275896883429961466118144 * C * D ^ 35 + 94906587130390032566922858971309224277191726392110219264 * C ^ 2 * D ^ 34 + 2036108443714646945641363993378866930599041031782577981095936 * C ^ 3 * D ^ 33 +
  17585973418457268473016853486547614671263038107005058517965996032 * C ^ 4 * D ^ 32 + 97245678957149847954319330743731912202484237823555978265844424638464 * C ^ 5 * D ^ 31 + 205382999522465439252505248076842401487952637748481019816780800832045056 * C ^ 6 * D ^ 30 + 319067093898782665332432689668088856645363711048865219305713105041765695488 * C ^ 7 * D ^ 29 +
  183035633617390379097815126365339873829554554200308159578962347317582178025472 * C ^ 8 * D ^ 28 + 78099196243679511394543303286340800528572224699873421331477301112851165167484928 * C ^ 9 * D ^ 27 + 12794837420700317541005351330911234172938472975241651222919395430346837667770007552 * C ^ 10 * D ^ 26 + 1446974712253354006270053364003780920431073850953150297672799296157335436044674269184 * C ^ 11 * D ^ 25 +
  69663097534500400027231892957904171186253379538563264317784018904075825267961852067840 * C ^ 12 * D ^ 24 + 2162060656731914027726197441256787679519023129740064656151689303664157799627112103018496 * C ^ 13 * D ^ 23 + 32733774327533197497458379018329761777997590044108564307120508610094647984628237055557632 * C ^ 14 * D ^ 22 + 305500241560668235953665066729699599309310416167318357832527552460001366246212562992496640 * C ^ 15 * D ^ 21 +
  1515167790756592122304232550069426848487300415491391079544474137705640854362612990595825664 * C ^ 16 * D ^ 20 + 4169124517727554774055028412252492776949856752461199391167217853957024977266627752170094592 * C ^ 17 * D ^ 19 + 6043620898628606315830746783054669859297140946536531795189115854849872848530403144685846528 * C ^ 18 * D ^ 18 + 4382893117289100814849625284627696621555168659532151643828821029902284973936902890368008192 * C ^ 19 * D ^ 17 +
  1700040588382823695766622402549230466956313105929740681176394941314094829285381835468046336 * C ^ 20 * D ^ 16 + 342968278902426828488372232002838298336448627949554187267040183142678655605561775485878272 * C ^ 21 * D ^ 15 + 40200952803972135542953681981028795143408600685292221573518723641736378744812096987332608 * C ^ 22 * D ^ 14 + 2568342196444506968448445065596545056605983782248911721779389793007458448579434379214848 * C ^ 23 * D ^ 13 +
  94659560092572416021796848256378859923752417343664738895405634817386824572133628182528 * C ^ 24 * D ^ 12 + 1889695652503749783749451796695428398846026714141131865978668675063015187421549559808 * C ^ 25 * D ^ 11 + 20329835725787750069831100374114556343299654162203703374915375133795416586414194688 * C ^ 26 * D ^ 10 + 120189974329622752646214888473355939616722010788021214812681276675579176292450304 * C ^ 27 * D ^ 9 +
  364197511274907258017825182291119248106720971357498696181261945119088289251328 * C ^ 28 * D ^ 8 + 611207600073243986004359009433450517117195253805786917994520006999947608064 * C ^ 29 * D ^ 7 + 511836542817350407372228444193045194173749887108802039381467549319299072 * C ^ 30 * D ^ 6 + 230128765844018475437550392409757214084899714197478055070802426986496 * C ^ 31 * D ^ 5 +
  50630998451865986506155909929632481130184074194880866649668321280 * C ^ 32 * D ^ 4 + 5635279663303612217425266245074637775126889278093308238757888 * C ^ 33 * D ^ 3 + 291258250254811060914615871335527434316461282245736398848 * C ^ 34 * D ^ 2 + 6584585578790725394306909010794068168278409861922816 * C ^ 35 * D +
  49389149376325783223581970725834865712329392128 * C ^ 36

noncomputable def phiF25 (C D : ℝ) : ℝ :=
  P_F25 C D / (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * DR_B6 C D * Q_F C D)

def phiFr25 (C D : ℝ) : ℝ :=
  P_F25 C D / (10000000 * C ^ 2 * D ^ 2 * DR_B6 C D * Q_F C D)

def rhoF25 : ℝ := 7926 / 10000

namespace HPoly
def pF25n : List Nat := [15508660614165356461853750270168772599596711936, 2162770118896089248428702991275896883429961466118144, 94906587130390032566922858971309224277191726392110219264, 2036108443714646945641363993378866930599041031782577981095936, 17585973418457268473016853486547614671263038107005058517965996032, 97245678957149847954319330743731912202484237823555978265844424638464, 205382999522465439252505248076842401487952637748481019816780800832045056, 319067093898782665332432689668088856645363711048865219305713105041765695488, 183035633617390379097815126365339873829554554200308159578962347317582178025472, 78099196243679511394543303286340800528572224699873421331477301112851165167484928, 12794837420700317541005351330911234172938472975241651222919395430346837667770007552, 1446974712253354006270053364003780920431073850953150297672799296157335436044674269184, 69663097534500400027231892957904171186253379538563264317784018904075825267961852067840, 2162060656731914027726197441256787679519023129740064656151689303664157799627112103018496, 32733774327533197497458379018329761777997590044108564307120508610094647984628237055557632, 305500241560668235953665066729699599309310416167318357832527552460001366246212562992496640, 1515167790756592122304232550069426848487300415491391079544474137705640854362612990595825664, 4169124517727554774055028412252492776949856752461199391167217853957024977266627752170094592, 6043620898628606315830746783054669859297140946536531795189115854849872848530403144685846528, 4382893117289100814849625284627696621555168659532151643828821029902284973936902890368008192, 1700040588382823695766622402549230466956313105929740681176394941314094829285381835468046336, 342968278902426828488372232002838298336448627949554187267040183142678655605561775485878272, 40200952803972135542953681981028795143408600685292221573518723641736378744812096987332608, 2568342196444506968448445065596545056605983782248911721779389793007458448579434379214848, 94659560092572416021796848256378859923752417343664738895405634817386824572133628182528, 1889695652503749783749451796695428398846026714141131865978668675063015187421549559808, 20329835725787750069831100374114556343299654162203703374915375133795416586414194688, 120189974329622752646214888473355939616722010788021214812681276675579176292450304, 364197511274907258017825182291119248106720971357498696181261945119088289251328, 611207600073243986004359009433450517117195253805786917994520006999947608064, 511836542817350407372228444193045194173749887108802039381467549319299072, 230128765844018475437550392409757214084899714197478055070802426986496, 50630998451865986506155909929632481130184074194880866649668321280, 5635279663303612217425266245074637775126889278093308238757888, 291258250254811060914615871335527434316461282245736398848, 6584585578790725394306909010794068168278409861922816, 49389149376325783223581970725834865712329392128]
def bpF25 : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (1, 0)]
def bpF25l : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]

set_option maxRecDepth 100000 in
theorem evalH_pF25n (X Y : ℝ) : evalH (pF25n.map Int.ofNat) X Y = P_F25 X Y := by
  simp only [pF25n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_F25; push_cast; ring

theorem evalH_qF25 (X Y : ℝ) : evalH [17, 3464, 56] X Y = 56 * X ^ 2 + 3464 * X * Y + 17 * Y ^ 2 := by
  simp [evalH]; ring

def cF25A : FPoly := [(63408000, [⟨pF25n, 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++
  [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++
  [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩] ++
  [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩])]

def cF25B : FPoly := [
  (10000, [⟨pF25n, 2, 0, 0, 1, 1⟩, ⟨[2000000, 5828000, 3999396], 1, 0, 0, 1, 1⟩, ⟨[1, 1], 1, 0, 0, 1, 2⟩] ++
    dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++
    [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩] ++
    [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF25n, 2, 0, 1, 1, 1⟩, ⟨[2000000, 7464000, 5999824], 1, 0, 0, 1, 1⟩, ⟨[1, 0, 0], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++
    [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++
    [⟨[1732, 1000], 1, 0, 0, 1, 1⟩, ⟨[3, 1], 1, 0, 0, 1, 1⟩] ++ substFacs 0 2 1 1 dB6r ++ [⟨[1, 10, 1], 0, 2, 1, 1, 1⟩]),
  (10000, [⟨pF25n, 0, 2, 1, 1, 1⟩, ⟨[5999824, 7464000, 2000000], 1, 0, 0, 1, 1⟩, ⟨[0, 0, 1], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩] ++
    [⟨[1000, 1414], 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 0 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 0, 1, 1⟩] ++
    [⟨[1000, 1732], 1, 0, 0, 1, 1⟩, ⟨[1, 3], 1, 0, 0, 1, 1⟩] ++ substFacs 2 0 1 1 dB6r ++ [⟨[1, 10, 1], 2, 0, 1, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cF25_ident (C D : ℝ) : fEvR cF25A C D - fEvR cF25B C D =
    (63408000 : ℝ) * P_F25 C D * (C + D) ^ 2 *
      ((1414 * C + 1000 * D) * (2 * C + D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
      ((1732 * C + 1000 * D) * (3 * C + D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
      ((1000 * C + 1732 * D) * (C + 3 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
    - (10000 * P_F25 (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 2 *
        DR_B6 C D * Q_F C D *
        ((1732 * C + 1000 * D) * (3 * C + D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D)) *
        ((1000 * C + 1732 * D) * (C + 3 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 10000 * P_F25 (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 *
        DR_B6 C D * Q_F C D *
        ((1414 * C + 1000 * D) * (2 * C + D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((1000 * C + 1732 * D) * (C + 3 * D) * DR_B6 (2 * D) (C + D) * Q_F (2 * D) (C + D))
      + 10000 * P_F25 (2 * D) (C + D) * ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) * C ^ 2 *
        DR_B6 C D * Q_F C D *
        ((1414 * C + 1000 * D) * (2 * C + D) * DR_B6 (2 * C) D * Q_F (2 * C) D) *
        ((1732 * C + 1000 * D) * (3 * C + D) * DR_B6 (2 * C) (C + D) * Q_F (2 * C) (C + D))) := by
  simp only [cF25A, cF25B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF25n, evalH_qFn3, evalH_g21, evalH_g31, evalH_g13, evalH_g11, evalH_gdd, evalH_gcc,
    evalH_tE, evalH_tO0, evalH_tO1, evalH_nE, evalH_nO0, evalH_nO1]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 C D = d0; generalize DR_B6 (2 * C) D = dE
  generalize DR_B6 (2 * C) (C + D) = dO0; generalize DR_B6 (2 * D) (C + D) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cF25_cert : checkPiecesF cF25A cF25B 146 3179 ((0, 1) :: bpF25) = true := by decide +kernel

def loF25A : FPoly := [(1, [⟨pF25n, 1, 0, 0, 1, 1⟩])]
def loF25B : FPoly := [(10000, [⟨[17, 3464, 56], 1, 0, 0, 1, 1⟩] ++ dB6r ++ [⟨[1, 10, 1], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loF25_ident (C D : ℝ) : fEvR loF25A C D - fEvR loF25B C D =
    P_F25 C D - 10000 * (56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) * DR_B6 C D * Q_F C D := by
  simp only [loF25A, loF25B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pF25n, evalH_qFn3, evalH_qF25]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loF25_cert : checkPiecesF loF25A loF25B 36 749 ((0, 1) :: bpF25l) = true := by decide +kernel
end HPoly

theorem phiFr25_nonneg {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 ≤ phiFr25 C D := by
  have := DR_B6_pos hC hD; unfold phiFr25 P_F25 Q_F; positivity

theorem phiF25_eq {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : phiF25 C D = (1 / Real.sqrt (C + D)) * phiFr25 C D := by
  unfold phiF25 phiFr25
  have := DR_B6_pos hC hD; have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  field_simp

theorem phiF25_child {x y a b T : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hT : 0 < T) (hb : x + y = b) :
    phiF25 x y ≤ (1 / Real.sqrt a) * ((T ^ 2 + 1000000 * (a * b)) / (2000 * T * b) * phiFr25 x y) := by
  have hb0 : 0 < b := by rw [← hb]; positivity
  rw [phiF25_eq hx hy, hb]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hre : 1 / Real.sqrt b = (1 / Real.sqrt a) * Real.sqrt (a / b) := by rw [Real.sqrt_div ha.le]; field_simp
  rw [hre, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sqrt_ratio_amgm ha hb0 hT) (phiFr25_nonneg hx hy)) (by positivity)

theorem phiFr25_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * phiFr25 (2 * C) D +
    ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * phiFr25 (2 * C) (C + D) +
    ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * phiFr25 (2 * D) (C + D) ≤
    rhoF25 * phiFr25 C D := by
  have h := HPoly.le_of_piecesF HPoly.cF25A HPoly.cF25B 146 3179 HPoly.bpF25 1 HPoly.cF25_cert (by decide) C D hC hD
  have h2 : 0 ≤ HPoly.fEvR HPoly.cF25A C D - HPoly.fEvR HPoly.cF25B C D := by linarith
  rw [HPoly.cF25_ident] at h2
  unfold phiFr25 rhoF25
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
  have hTE : 0 < 1414 * C + 1000 * D := by positivity
  have hTO0 : 0 < 1732 * C + 1000 * D := by positivity
  have hTO1 : 0 < 1000 * C + 1732 * D := by positivity
  set M := (10000 * 10000000 * 2000 * 4 : ℝ) * C ^ 2 * D ^ 2 * (C + D) ^ 2 * d0 * q0 *
      ((1414 * C + 1000 * D) * (2 * C + D) * dE * qe) *
      ((1732 * C + 1000 * D) * (3 * C + D) * dO0 * qo0) *
      ((1000 * C + 1732 * D) * (C + 3 * D) * dO1 * qo1) with hMdef
  have hM : 0 < M := by rw [hMdef]; positivity
  suffices hsub : 0 ≤ M * ((7926 / 10000 : ℝ) * (P_F25 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_F25 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_F25 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
       ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * (P_F25 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) by
    have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
  have hclear : M * ((7926 / 10000 : ℝ) * (P_F25 C D / (10000000 * C ^ 2 * D ^ 2 * d0 * q0)) -
      (((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) / (2000 * (1414 * C + 1000 * D) * (2 * C + D)) * (P_F25 (2 * C) D / (10000000 * (2 * C) ^ 2 * D ^ 2 * dE * qe)) +
       ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) / (2000 * (1732 * C + 1000 * D) * (3 * C + D)) * (P_F25 (2 * C) (C + D) / (10000000 * (2 * C) ^ 2 * (C + D) ^ 2 * dO0 * qo0)) +
       ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) / (2000 * (1000 * C + 1732 * D) * (C + 3 * D)) * (P_F25 (2 * D) (C + D) / (10000000 * (2 * D) ^ 2 * (C + D) ^ 2 * dO1 * qo1)))) =
      (63408000 : ℝ) * P_F25 C D * (C + D) ^ 2 * ((1414 * C + 1000 * D) * (2 * C + D) * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) * dO1 * qo1)
      - (10000 * P_F25 (2 * C) D * ((1414 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (2 * C + D))) * (C + D) ^ 2 * d0 * q0 * ((1732 * C + 1000 * D) * (3 * C + D) * dO0 * qo0) * ((1000 * C + 1732 * D) * (C + 3 * D) * dO1 * qo1)
        + 10000 * P_F25 (2 * C) (C + D) * ((1732 * C + 1000 * D) ^ 2 + 1000000 * ((C + D) * (3 * C + D))) * D ^ 2 * d0 * q0 * ((1414 * C + 1000 * D) * (2 * C + D) * dE * qe) * ((1000 * C + 1732 * D) * (C + 3 * D) * dO1 * qo1)
        + 10000 * P_F25 (2 * D) (C + D) * ((1000 * C + 1732 * D) ^ 2 + 1000000 * ((C + D) * (C + 3 * D))) * C ^ 2 * d0 * q0 * ((1414 * C + 1000 * D) * (2 * C + D) * dE * qe) * ((1732 * C + 1000 * D) * (3 * C + D) * dO0 * qo0)) := by
    rw [hMdef]; field_simp; ring
  rw [hclear]; exact h2

theorem phiF25_contract {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    phiF25 (2 * C) D + phiF25 (2 * C) (C + D) + phiF25 (2 * D) (C + D) ≤ rhoF25 * phiF25 C D := by
  have hCD : 0 < C + D := by positivity
  have hE := phiF25_child (x := 2 * C) (y := D) (a := C + D) (b := 2 * C + D) (T := 1414 * C + 1000 * D) (by positivity) hD hCD (by positivity) rfl
  have hO0 := phiF25_child (x := 2 * C) (y := C + D) (a := C + D) (b := 3 * C + D) (T := 1732 * C + 1000 * D) (by positivity) hCD hCD (by positivity) (by ring)
  have hO1 := phiF25_child (x := 2 * D) (y := C + D) (a := C + D) (b := C + 3 * D) (T := 1000 * C + 1732 * D) (by positivity) hCD hCD (by positivity) (by ring)
  have hr := phiFr25_contract hC hD
  have hs : 0 ≤ 1 / Real.sqrt (C + D) := by positivity
  rw [phiF25_eq hC hD]
  have := mul_le_mul_of_nonneg_left hr hs; nlinarith

theorem phiF25_lowerQ {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) / 1000) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) ≤ phiF25 C D := by
  unfold phiF25
  have hQ : 0 < Q_F C D := by unfold Q_F; positivity
  have hR := DR_B6_pos hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * DR_B6 C D * Q_F C D := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_F25 C D - 10000 * (56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) * DR_B6 C D * Q_F C D := by
    have h := HPoly.le_of_piecesF HPoly.loF25A HPoly.loF25B 36 749 HPoly.bpF25l 1 HPoly.loF25_cert (by decide) C D hC hD
    have hid := HPoly.loF25_ident C D; linarith
  have hm : 0 ≤ C ^ 2 * D ^ 2 * Real.sqrt (C + D) := by positivity
  have hid : (56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) / 1000 * (10000000 * C ^ 2 * D ^ 2 * Real.sqrt (C + D) * DR_B6 C D * Q_F C D) =
      (10000 * (56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) * DR_B6 C D * Q_F C D) * (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem phiF25_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) : 0 < phiF25 C D := by
  have hl := phiF25_lowerQ hC hD
  have hs : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hpos : 0 < ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) / 1000) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) := by positivity
  exact lt_of_lt_of_le hpos hl

theorem phiF25_21_le : phiF25 2 1 ≤ (1107778 / 1000000 : ℝ) := by
  have hsq : (692820323 / 400000000 : ℝ) ≤ Real.sqrt (2 + 1) := by
    rw [show (692820323 / 400000000 : ℝ) = Real.sqrt ((692820323 / 400000000 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : phiF25 2 1 ≤ P_F25 2 1 / (10000000 * 2 ^ 2 * 1 ^ 2 * (692820323 / 400000000 : ℝ) * DR_B6 2 1 * Q_F 2 1) := by
    unfold phiF25
    have hQ : 0 < Q_F 2 1 := by unfold Q_F; positivity
    have hR := DR_B6_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    have hP : 0 ≤ P_F25 2 1 := by unfold P_F25; positivity
    apply div_le_div_of_nonneg_left hP (by positivity); gcongr
  refine h1.trans ?_
  unfold P_F25 Q_F
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  norm_num

def P_B45 (u v : ℝ) : ℝ :=
  628566796755695699518987626856665729079082745856 * v ^ 34 + 61436194837839403011772265331400141301226666421387264 * u * v ^ 33 + 3992992427959307243863236340677189775907514584853192376320 * u ^ 2 * v ^ 32 + 30289143742363865924295736664173830369056898506230321628839936 * u ^ 3 * v ^ 31 +
  770701769958565732610640064561136717570031465591772950072433573888 * u ^ 4 * v ^ 30 + 527545767470867135588346719765388539352482281563893040291328542375936 * u ^ 5 * v ^ 29 + 7245585406690063668571771842495758257414650741179591426891741076849164288 * u ^ 6 * v ^ 28 + 590282348524339521831892630450769135020611186466236358802038545274342735872 * u ^ 7 * v ^ 27 +
  3871235591573638975322640176788519067883925053738339567296276267555025556865024 * u ^ 8 * v ^ 26 + 62158448258172696430860969821459931425270159488272246689065791891668397902004224 * u ^ 9 * v ^ 25 + 133350710323367459616985571467934562862203274976958460027860962808465740329797025792 * u ^ 10 * v ^ 24 + 786357466303965300185009090443519597950696200460644806827427523738397192318267424768 * u ^ 11 * v ^ 23 +
  341668331467160961685074948938021475772328758590303824906236708917235912009510079692800 * u ^ 12 * v ^ 22 + 1410425183540554798945217637976054962900776674586754822839861389905357357299591553220608 * u ^ 13 * v ^ 21 + 75654395846591353256124342208269165246105262685630376235623327694258507499843528939274240 * u ^ 14 * v ^ 20 + 196891498703200641289847871877261753744586198089198442619625253482549355770363174585368576 * u ^ 15 * v ^ 19 +
  1440287404292327709860559802083299844013291026626757583519656699060538400559888893244080128 * u ^ 16 * v ^ 18 + 1461847493352211021212331228636379118836829181127564237915662961370355785558874419837796352 * u ^ 17 * v ^ 17 + 1696238048320931530609785905483543063155742848111609250397986920472822066430582458316488704 * u ^ 18 * v ^ 16 + 378346830271687208326942716883108826516672910099820839677841194354871004961438025207775232 * u ^ 19 * v ^ 15 +
  104596413689047252609161476277953777512852537719262929470642805968017000177837129829711872 * u ^ 20 * v ^ 14 + 6505397996290393167673790242744018154354192817666360340684630445380455660220844718686208 * u ^ 21 * v ^ 13 + 528132892436399788033043289631599093264878790903929542202709329724783243210067105808384 * u ^ 22 * v ^ 12 + 10259529109741086211244070731628163464136133220519147868483361912712037054626719072256 * u ^ 23 * v ^ 11 +
  221024510946706972435149123079461417357099151113934242849489331574057518706215354368 * u ^ 24 * v ^ 10 + 1239204221025500164550852783360043665840178638852445990742962405749906059502288896 * u ^ 25 * v ^ 9 + 6586313061009679267553705331034214546816466538655443825415808853706477771161600 * u ^ 26 * v ^ 8 + 9843496219682430784608940079813294124965291384313671026699109422292025737216 * u ^ 27 * v ^ 7 +
  12644048185143428944957382389013731074393974928618926093859020774116950016 * u ^ 28 * v ^ 6 + 4892887155279721933782287424260662485001878556861795024122597118836736 * u ^ 29 * v ^ 5 + 1461318431454707737066371985545999719701243512623335113790475730944 * u ^ 30 * v ^ 4 + 144046167538525892355753842609647413845514576848808605359538176 * u ^ 31 * v ^ 3 +
  8977483710008519667548522824978515489454798365922879864832 * u ^ 32 * v ^ 2 + 192744791274128000623093604067274878762956323423256576 * u ^ 33 * v + 1622065722237899841457756515413589244946801491968 * u ^ 34

noncomputable def psiB45 (u v : ℝ) : ℝ :=
  P_B45 u v / (10000000 * u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v)

def psiBr45 (u v : ℝ) : ℝ :=
  P_B45 u v / (10000000 * u * v * (u + v) * DR_B6 u v * Q_B u v)

def rhoB45 : ℝ := 3538 / 10000

namespace HPoly
def pB45n : List Nat := [628566796755695699518987626856665729079082745856, 61436194837839403011772265331400141301226666421387264, 3992992427959307243863236340677189775907514584853192376320, 30289143742363865924295736664173830369056898506230321628839936, 770701769958565732610640064561136717570031465591772950072433573888, 527545767470867135588346719765388539352482281563893040291328542375936, 7245585406690063668571771842495758257414650741179591426891741076849164288, 590282348524339521831892630450769135020611186466236358802038545274342735872, 3871235591573638975322640176788519067883925053738339567296276267555025556865024, 62158448258172696430860969821459931425270159488272246689065791891668397902004224, 133350710323367459616985571467934562862203274976958460027860962808465740329797025792, 786357466303965300185009090443519597950696200460644806827427523738397192318267424768, 341668331467160961685074948938021475772328758590303824906236708917235912009510079692800, 1410425183540554798945217637976054962900776674586754822839861389905357357299591553220608, 75654395846591353256124342208269165246105262685630376235623327694258507499843528939274240, 196891498703200641289847871877261753744586198089198442619625253482549355770363174585368576, 1440287404292327709860559802083299844013291026626757583519656699060538400559888893244080128, 1461847493352211021212331228636379118836829181127564237915662961370355785558874419837796352, 1696238048320931530609785905483543063155742848111609250397986920472822066430582458316488704, 378346830271687208326942716883108826516672910099820839677841194354871004961438025207775232, 104596413689047252609161476277953777512852537719262929470642805968017000177837129829711872, 6505397996290393167673790242744018154354192817666360340684630445380455660220844718686208, 528132892436399788033043289631599093264878790903929542202709329724783243210067105808384, 10259529109741086211244070731628163464136133220519147868483361912712037054626719072256, 221024510946706972435149123079461417357099151113934242849489331574057518706215354368, 1239204221025500164550852783360043665840178638852445990742962405749906059502288896, 6586313061009679267553705331034214546816466538655443825415808853706477771161600, 9843496219682430784608940079813294124965291384313671026699109422292025737216, 12644048185143428944957382389013731074393974928618926093859020774116950016, 4892887155279721933782287424260662485001878556861795024122597118836736, 1461318431454707737066371985545999719701243512623335113790475730944, 144046167538525892355753842609647413845514576848808605359538176, 8977483710008519667548522824978515489454798365922879864832, 192744791274128000623093604067274878762956323423256576, 1622065722237899841457756515413589244946801491968]
def bpB45 : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (1, 0)]
def bpB45l : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]
def bpB45h : List (Nat × Nat) := [(1, 65536), (1, 16384), (1, 4096), (1, 1024), (1, 256), (1, 64), (1, 32), (1, 16), (1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1), (16, 1), (32, 1), (64, 1), (256, 1), (1024, 1), (4096, 1), (16384, 1), (65536, 1), (1, 0)]

set_option maxRecDepth 100000 in
theorem evalH_pB45n (X Y : ℝ) : evalH (pB45n.map Int.ofNat) X Y = P_B45 X Y := by
  simp only [pB45n, List.map_cons, List.map_nil, evalH, List.length_cons, List.length_nil]; unfold P_B45; push_cast; ring

theorem evalH_tBE (X Y : ℝ) : evalH [707, 1000] X Y = 1000 * X + 707 * Y := by simp [evalH]; ring
theorem evalH_tBO (X Y : ℝ) : evalH [450, 1000] X Y = 1000 * X + 450 * Y := by simp [evalH]; ring
theorem evalH_nBE (X Y : ℝ) : evalH [999849, 2914000, 2000000] X Y =
    (1000 * X + 707 * Y) ^ 2 + 500000 * ((X + Y) * (2 * X + Y)) := by simp [evalH]; ring
theorem evalH_nBO (X Y : ℝ) : evalH [202500, 1400000, 2000000] X Y =
    (1000 * X + 450 * Y) ^ 2 + 500000 * (X * (2 * X + Y)) := by simp [evalH]; ring
theorem evalH_u1 (X Y : ℝ) : evalH [0, 1] X Y = X := by simp [evalH]

def cB45A : FPoly := [(14152000, [⟨pB45n, 1, 0, 0, 1, 1⟩, ⟨[1, 2], 1, 0, 0, 1, 2⟩,
  ⟨[707, 1000], 1, 0, 0, 1, 1⟩, ⟨[450, 1000], 1, 0, 0, 1, 1⟩] ++
  substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
  [⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩])]

def cB45B : FPoly := [
  (10000, [⟨pB45n, 2, 0, 0, 1, 1⟩, ⟨[999849, 2914000, 2000000], 1, 0, 0, 1, 1⟩,
    ⟨[1, 1], 1, 0, 0, 1, 1⟩, ⟨[450, 1000], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 1 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (10000, [⟨pB45n, 2, 1, 0, 1, 1⟩, ⟨[202500, 1400000, 2000000], 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[707, 1000], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 0 1 2 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 0, 1, 2, 1, 1⟩]),
  (10000, [⟨pB45n, 0, 1, 2, 1, 1⟩, ⟨[202500, 1400000, 2000000], 1, 0, 0, 1, 1⟩,
    ⟨[0, 1], 1, 0, 0, 1, 1⟩, ⟨[707, 1000], 1, 0, 0, 1, 1⟩] ++
    dB6r ++ substFacs 2 0 0 1 dB6r ++ substFacs 2 1 0 1 dB6r ++
    [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 0, 0, 1, 1⟩, ⟨[1, 20, 2], 2, 1, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem cB45_ident (u v : ℝ) : fEvR cB45A u v - fEvR cB45B u v =
    (14152000 : ℝ) * P_B45 u v * (2 * u + v) ^ 2 * (1000 * u + 707 * v) * (1000 * u + 450 * v) *
      DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B (2 * u) v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
    - (10000 * P_B45 (2 * u) v * ((1000 * u + 707 * v) ^ 2 + 500000 * ((u + v) * (2 * u + v))) * (u + v) * (1000 * u + 450 * v) *
        DR_B6 u v * DR_B6 (2 * u + v) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u + v) v * Q_B v (2 * u + v)
      + 10000 * P_B45 (2 * u + v) v * ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) * u * (1000 * u + 707 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 v (2 * u + v) * Q_B u v * Q_B (2 * u) v * Q_B v (2 * u + v)
      + 10000 * P_B45 v (2 * u + v) * ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) * u * (1000 * u + 707 * v) *
        DR_B6 u v * DR_B6 (2 * u) v * DR_B6 (2 * u + v) v * Q_B u v * Q_B (2 * u) v * Q_B (2 * u + v) v) := by
  simp only [cB45A, cB45B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append,
    prodEvR_substFacs, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB45n, evalH_b21, evalH_b11, evalH_u1, evalH_qBn, evalH_tBE, evalH_tBO, evalH_nBE, evalH_nBO]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  generalize DR_B6 u v = d0; generalize DR_B6 (2 * u) v = dE
  generalize DR_B6 (2 * u + v) v = dO0; generalize DR_B6 v (2 * u + v) = dO1
  ring

set_option maxRecDepth 100000 in
theorem cB45_cert : checkPiecesF cB45A cB45B 140 3191 ((0, 1) :: bpB45) = true := by decide +kernel

def loB45A : FPoly := [(1, [⟨pB45n, 1, 0, 0, 1, 1⟩])]
def loB45B : FPoly := [(4680000, dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem loB45_ident (u v : ℝ) : fEvR loB45A u v - fEvR loB45B u v =
    P_B45 u v - 4680000 * DR_B6 u v * Q_B u v := by
  simp only [loB45A, loB45B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB45n, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem loB45_cert : checkPiecesF loB45A loB45B 34 721 ((0, 1) :: bpB45l) = true := by decide +kernel

def hiB45A : FPoly := [(9400000, dB6r ++ [⟨[1, 20, 2], 1, 0, 0, 1, 1⟩])]
def hiB45B : FPoly := [(1, [⟨pB45n, 1, 0, 0, 1, 1⟩])]

set_option maxRecDepth 100000 in
theorem hiB45_ident (u v : ℝ) : fEvR hiB45A u v - fEvR hiB45B u v =
    9400000 * DR_B6 u v * Q_B u v - P_B45 u v := by
  simp only [hiB45A, hiB45B, fEvR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, prodEvR_append, prodEvR_dB6r]
  simp only [prodEvR, Fac.evR, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  simp only [evalH_pB45n, evalH_qBn]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one]
  ring

set_option maxRecDepth 100000 in
theorem hiB45_cert : checkPiecesF hiB45A hiB45B 34 721 ((0, 1) :: bpB45h) = true := by decide +kernel
end HPoly

theorem psiBr45_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 ≤ psiBr45 u v := by
  have := DR_B6_pos hu hv; unfold psiBr45 P_B45 Q_B; positivity

theorem psiB45_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB45 u v = (1 / (Real.sqrt (u * v) * Real.sqrt (u + v))) * psiBr45 u v := by
  unfold psiB45 psiBr45
  have := DR_B6_pos hu hv; have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hs1 : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem psiB45_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < psiB45 u v := by
  have hR := DR_B6_pos hu hv; unfold psiB45 P_B45 Q_B
  have hs1 : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem psiB45_lower {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (468 / 1000 : ℝ) / (u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)) ≤ psiB45 u v := by
  unfold psiB45
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hs1 : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hpol : 0 ≤ P_B45 u v - 4680000 * DR_B6 u v * Q_B u v := by
    have h := HPoly.le_of_piecesF HPoly.loB45A HPoly.loB45B 34 721 HPoly.bpB45l 1 HPoly.loB45_cert (by decide) u v hu hv
    have hid := HPoly.loB45_ident u v; linarith
  have hm : 0 ≤ u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v) := by positivity
  have hid : (468 / 1000 : ℝ) * (10000000 * u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v) =
      (4680000 * DR_B6 u v * Q_B u v) * (u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem psiB45_upper {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB45 u v ≤ (940 / 1000 : ℝ) / (u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)) := by
  unfold psiB45
  have hQ : 0 < Q_B u v := by unfold Q_B; positivity
  have hR := DR_B6_pos hu hv
  have hs1 : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < 10000000 * u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have hpol : 0 ≤ 9400000 * DR_B6 u v * Q_B u v - P_B45 u v := by
    have h := HPoly.le_of_piecesF HPoly.hiB45A HPoly.hiB45B 34 721 HPoly.bpB45h 1 HPoly.hiB45_cert (by decide) u v hu hv
    have hid := HPoly.hiB45_ident u v; linarith
  have hm : 0 ≤ u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v) := by positivity
  have hid : (940 / 1000 : ℝ) * (10000000 * u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v) * DR_B6 u v * Q_B u v) =
      (9400000 * DR_B6 u v * Q_B u v) * (u * v * Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)) := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (by linarith) hm

theorem sqrt_half_ratio_amgm {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    Real.sqrt (a / (2 * b)) ≤ (T ^ 2 + 500000 * (a * b)) / (2000 * T * b) := by
  have h3 := sqrt_ratio_amgm (a := a / 2) (b := b) (T := T) (by positivity) hb hT
  have h4 : a / 2 / b = a / (2 * b) := by ring
  have h5 : (T ^ 2 + 1000000 * (a / 2 * b)) / (2000 * T * b) = (T ^ 2 + 500000 * (a * b)) / (2000 * T * b) := by ring
  rwa [h4, h5] at h3

theorem psiB45_contract {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    psiB45 (2 * u) v + psiB45 (2 * u + v) v + psiB45 v (2 * u + v) ≤ rhoB45 * psiB45 u v := by
  set S0 := Real.sqrt (u * v) * Real.sqrt (u + v) with hS0def
  have hS0 : 0 < S0 := by rw [hS0def]; positivity
  have hE_child : psiB45 (2 * u) v ≤ (1 / S0) *
      (((1000 * u + 707 * v) ^ 2 + 500000 * ((u + v) * (2 * u + v))) / (2000 * (1000 * u + 707 * v) * (2 * u + v)) * psiBr45 (2 * u) v) := by
    rw [psiB45_eq (by positivity) hv]
    have hrat : 1 / (Real.sqrt (2 * u * v) * Real.sqrt (2 * u + v)) =
        (1 / S0) * Real.sqrt ((u + v) / (2 * (2 * u + v))) := by
      rw [hS0def, Real.sqrt_div (by positivity), ← Real.sqrt_mul (by positivity)]
      have h1 : Real.sqrt (2 * u * v * (2 * u + v)) = Real.sqrt (u * v) * Real.sqrt (2 * (2 * u + v)) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      rw [h1]; field_simp
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_half_ratio_amgm (a := u + v) (b := 2 * u + v) (T := 1000 * u + 707 * v) (by positivity) (by positivity) (by positivity))
      (psiBr45_nonneg (by positivity) hv)) (by positivity)
  have hO0_child : psiB45 (2 * u + v) v ≤ (1 / S0) *
      (((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * psiBr45 (2 * u + v) v) := by
    rw [psiB45_eq (by positivity) hv]
    have hrat : 1 / (Real.sqrt ((2 * u + v) * v) * Real.sqrt (2 * u + v + v)) =
        (1 / S0) * Real.sqrt (u / (2 * (2 * u + v))) := by
      rw [hS0def, Real.sqrt_div hu.le]
      have h1 : Real.sqrt ((2 * u + v) * v) * Real.sqrt (2 * u + v + v) =
          Real.sqrt (v * (u + v)) * Real.sqrt (2 * (2 * u + v)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
      have h2 : Real.sqrt (u * v) * Real.sqrt (u + v) = Real.sqrt u * Real.sqrt (v * (u + v)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
      rw [h1, h2]; field_simp
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_half_ratio_amgm (a := u) (b := 2 * u + v) (T := 1000 * u + 450 * v) hu (by positivity) (by positivity))
      (psiBr45_nonneg (by positivity) hv)) (by positivity)
  have hO1_child : psiB45 v (2 * u + v) ≤ (1 / S0) *
      (((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * psiBr45 v (2 * u + v)) := by
    rw [psiB45_eq hv (by positivity)]
    have hrat : 1 / (Real.sqrt (v * (2 * u + v)) * Real.sqrt (v + (2 * u + v))) =
        (1 / S0) * Real.sqrt (u / (2 * (2 * u + v))) := by
      rw [hS0def, Real.sqrt_div hu.le]
      have h1 : Real.sqrt (v * (2 * u + v)) * Real.sqrt (v + (2 * u + v)) =
          Real.sqrt (v * (u + v)) * Real.sqrt (2 * (2 * u + v)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
      have h2 : Real.sqrt (u * v) * Real.sqrt (u + v) = Real.sqrt u * Real.sqrt (v * (u + v)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
      rw [h1, h2]; field_simp
    rw [hrat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_half_ratio_amgm (a := u) (b := 2 * u + v) (T := 1000 * u + 450 * v) hu (by positivity) (by positivity))
      (psiBr45_nonneg hv (by positivity))) (by positivity)
  have hrat_con :
      ((1000 * u + 707 * v) ^ 2 + 500000 * ((u + v) * (2 * u + v))) / (2000 * (1000 * u + 707 * v) * (2 * u + v)) * psiBr45 (2 * u) v +
      ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * psiBr45 (2 * u + v) v +
      ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * psiBr45 v (2 * u + v) ≤
      rhoB45 * psiBr45 u v := by
    have h := HPoly.le_of_piecesF HPoly.cB45A HPoly.cB45B 140 3191 HPoly.bpB45 1 HPoly.cB45_cert (by decide) u v hu hv
    have h2 : 0 ≤ HPoly.fEvR HPoly.cB45A u v - HPoly.fEvR HPoly.cB45B u v := by linarith
    rw [HPoly.cB45_ident] at h2
    unfold psiBr45 rhoB45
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
    have hTBE : 0 < 1000 * u + 707 * v := by positivity
    have hTBO : 0 < 1000 * u + 450 * v := by positivity
    set M := (10000 * 10000000 * 4000 : ℝ) * u * v * (u + v) * (2 * u + v) ^ 2 *
        (1000 * u + 707 * v) * (1000 * u + 450 * v) *
        d0 * dE * dO0 * dO1 * q0 * qe * qo0 * qo1 with hMdef
    have hM : 0 < M := by rw [hMdef]; positivity
    suffices hsub : 0 ≤ M * ((3538 / 10000 : ℝ) * (P_B45 u v / (10000000 * u * v * (u + v) * d0 * q0)) -
        (((1000 * u + 707 * v) ^ 2 + 500000 * ((u + v) * (2 * u + v))) / (2000 * (1000 * u + 707 * v) * (2 * u + v)) * (P_B45 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) * dE * qe)) +
         ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * (P_B45 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) * dO0 * qo0)) +
         ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * (P_B45 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) * dO1 * qo1)))) by
      have hnn := nonneg_of_mul_nonneg_right hsub hM; linarith
    have hclear : M * ((3538 / 10000 : ℝ) * (P_B45 u v / (10000000 * u * v * (u + v) * d0 * q0)) -
        (((1000 * u + 707 * v) ^ 2 + 500000 * ((u + v) * (2 * u + v))) / (2000 * (1000 * u + 707 * v) * (2 * u + v)) * (P_B45 (2 * u) v / (10000000 * (2 * u) * v * (2 * u + v) * dE * qe)) +
         ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * (P_B45 (2 * u + v) v / (10000000 * (2 * u + v) * v * (2 * (u + v)) * dO0 * qo0)) +
         ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) / (2000 * (1000 * u + 450 * v) * (2 * u + v)) * (P_B45 v (2 * u + v) / (10000000 * v * (2 * u + v) * (2 * (u + v)) * dO1 * qo1)))) =
        (14152000 : ℝ) * P_B45 u v * (2 * u + v) ^ 2 * (1000 * u + 707 * v) * (1000 * u + 450 * v) *
          dE * dO0 * dO1 * qe * qo0 * qo1
        - (10000 * P_B45 (2 * u) v * ((1000 * u + 707 * v) ^ 2 + 500000 * ((u + v) * (2 * u + v))) * (u + v) * (1000 * u + 450 * v) *
            d0 * dO0 * dO1 * q0 * qo0 * qo1
          + 10000 * P_B45 (2 * u + v) v * ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) * u * (1000 * u + 707 * v) *
            d0 * dE * dO1 * q0 * qe * qo1
          + 10000 * P_B45 v (2 * u + v) * ((1000 * u + 450 * v) ^ 2 + 500000 * (u * (2 * u + v))) * u * (1000 * u + 707 * v) *
            d0 * dE * dO0 * q0 * qe * qo0) := by
      rw [hMdef]; field_simp; ring
    rw [hclear]; exact h2
  rw [psiB45_eq hu hv]
  have := mul_le_mul_of_nonneg_left hrat_con (by positivity : (0 : ℝ) ≤ 1 / S0)
  linarith

theorem coupling_lower_25b {C D u v : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v) :
    (2779 / 100000 : ℝ) ≤ phiF25 C D * ((u * v) * psiB45 u v) * powHalf (C * u + D * v) 5 := by
  have hpow5 : powHalf (C * u + D * v) 5 = (C * u + D * v) ^ 2 * Real.sqrt (C * u + D * v) := by
    unfold powHalf; simp
  rw [hpow5]
  have hf := phiF25_lowerQ hC hD
  have hb : (468 / 1000 : ℝ) / (Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)) ≤ (u * v) * psiB45 u v := by
    have h1 := mul_le_mul_of_nonneg_left (psiB45_lower hu hv) (by positivity : (0 : ℝ) ≤ u * v)
    refine le_trans (le_of_eq ?_) h1
    have hs1 : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
    field_simp
  have hfb := mul_le_mul hf hb (by positivity) (phiF25_pos hC hD).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfb (by positivity : 0 ≤ (C * u + D * v) ^ 2 * Real.sqrt (C * u + D * v)))
  have ham5 (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : (3125 : ℝ) * X ^ 4 * Y ≤ 256 * (X + Y) ^ 5 := by
    have hfac : 256 * (X + Y) ^ 5 - 3125 * X ^ 4 * Y =
        (X - 4 * Y) ^ 2 * (256 * X ^ 3 + 203 * X ^ 2 * Y + 88 * X * Y ^ 2 + 16 * Y ^ 3) := by ring
    have hnn : 0 ≤ (X - 4 * Y) ^ 2 * (256 * X ^ 3 + 203 * X ^ 2 * Y + 88 * X * Y ^ 2 + 16 * Y ^ 3) := by positivity
    linarith
  have hD4 := mul_le_mul_of_nonneg_left (ham5 (C * u) (D * v) (by positivity) (by positivity)) (by positivity : (0 : ℝ) ≤ 289 * D ^ 4)
  have hpoly_sq : (3125 * 289 : ℝ) * C ^ 4 * D ^ 4 * (C + D) * u * v * (u + v) ^ 3 ≤
      256 * (56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) ^ 2 * (C * u + D * v) ^ 5 := by
    have hrem : 0 ≤ (256 * (3136 * C ^ 4 + 387968 * C ^ 3 * D + 12001200 * C ^ 2 * D ^ 2 + 117776 * C * D ^ 3) * (C * u + D * v) ^ 5) -
        (3125 * 289 : ℝ) * (C ^ 5 * D ^ 4 * u ^ 4 * v + 3 * C ^ 5 * D ^ 4 * u ^ 3 * v ^ 2 + 3 * C ^ 5 * D ^ 4 * u ^ 2 * v ^ 3 +
          C ^ 5 * D ^ 4 * u * v ^ 4 + 3 * C ^ 4 * D ^ 5 * u ^ 3 * v ^ 2 + 3 * C ^ 4 * D ^ 5 * u ^ 2 * v ^ 3 + C ^ 4 * D ^ 5 * u * v ^ 4) := by
      have hb5 : (C * u + D * v) ^ 5 = (C * u) ^ 5 + 5 * (C * u) ^ 4 * (D * v) + 10 * (C * u) ^ 3 * (D * v) ^ 2 +
          10 * (C * u) ^ 2 * (D * v) ^ 3 + 5 * (C * u) * (D * v) ^ 4 + (D * v) ^ 5 := by ring
      rw [hb5]
      have t1 : (3125 * 289 : ℝ) * (C ^ 5 * D ^ 4 * u ^ 4 * v) ≤ 256 * (117776 * C * D ^ 3) * (5 * (C * u) ^ 4 * (D * v)) := by
        have : 256 * (117776 * C * D ^ 3) * (5 * (C * u) ^ 4 * (D * v)) - (3125 * 289 : ℝ) * (C ^ 5 * D ^ 4 * u ^ 4 * v) =
            149850155 * C ^ 5 * D ^ 4 * u ^ 4 * v := by ring
        have : 0 ≤ 149850155 * C ^ 5 * D ^ 4 * u ^ 4 * v := by positivity
        linarith
      have t2 : (3125 * 289 : ℝ) * (3 * C ^ 5 * D ^ 4 * u ^ 3 * v ^ 2) ≤ 256 * (12001200 * C ^ 2 * D ^ 2) * (10 * (C * u) ^ 3 * (D * v) ^ 2) := by
        have : 256 * (12001200 * C ^ 2 * D ^ 2) * (10 * (C * u) ^ 3 * (D * v) ^ 2) - (3125 * 289 : ℝ) * (3 * C ^ 5 * D ^ 4 * u ^ 3 * v ^ 2) =
            30720362625 * C ^ 5 * D ^ 4 * u ^ 3 * v ^ 2 := by ring
        have : 0 ≤ 30720362625 * C ^ 5 * D ^ 4 * u ^ 3 * v ^ 2 := by positivity
        linarith
      have t3 : (3125 * 289 : ℝ) * (3 * C ^ 5 * D ^ 4 * u ^ 2 * v ^ 3) ≤ 256 * (387968 * C ^ 3 * D) * (10 * (C * u) ^ 2 * (D * v) ^ 3) := by
        have : 256 * (387968 * C ^ 3 * D) * (10 * (C * u) ^ 2 * (D * v) ^ 3) - (3125 * 289 : ℝ) * (3 * C ^ 5 * D ^ 4 * u ^ 2 * v ^ 3) =
            990488705 * C ^ 5 * D ^ 4 * u ^ 2 * v ^ 3 := by ring
        have : 0 ≤ 990488705 * C ^ 5 * D ^ 4 * u ^ 2 * v ^ 3 := by positivity
        linarith
      have t4 : (3125 * 289 : ℝ) * (C ^ 5 * D ^ 4 * u * v ^ 4) ≤ 256 * (3136 * C ^ 4) * (5 * (C * u) * (D * v) ^ 4) := by
        have : 256 * (3136 * C ^ 4) * (5 * (C * u) * (D * v) ^ 4) - (3125 * 289 : ℝ) * (C ^ 5 * D ^ 4 * u * v ^ 4) =
            3110955 * C ^ 5 * D ^ 4 * u * v ^ 4 := by ring
        have : 0 ≤ 3110955 * C ^ 5 * D ^ 4 * u * v ^ 4 := by positivity
        linarith
      have t5 : (3125 * 289 : ℝ) * (3 * C ^ 4 * D ^ 5 * u ^ 3 * v ^ 2) ≤ 256 * (117776 * C * D ^ 3) * (10 * (C * u) ^ 3 * (D * v) ^ 2) := by
        have : 256 * (117776 * C * D ^ 3) * (10 * (C * u) ^ 3 * (D * v) ^ 2) - (3125 * 289 : ℝ) * (3 * C ^ 4 * D ^ 5 * u ^ 3 * v ^ 2) =
            298797185 * C ^ 4 * D ^ 5 * u ^ 3 * v ^ 2 := by ring
        have : 0 ≤ 298797185 * C ^ 4 * D ^ 5 * u ^ 3 * v ^ 2 := by positivity
        linarith
      have t6 : (3125 * 289 : ℝ) * (3 * C ^ 4 * D ^ 5 * u ^ 2 * v ^ 3) ≤ 256 * (12001200 * C ^ 2 * D ^ 2) * (10 * (C * u) ^ 2 * (D * v) ^ 3) := by
        have : 256 * (12001200 * C ^ 2 * D ^ 2) * (10 * (C * u) ^ 2 * (D * v) ^ 3) - (3125 * 289 : ℝ) * (3 * C ^ 4 * D ^ 5 * u ^ 2 * v ^ 3) =
            30720362625 * C ^ 4 * D ^ 5 * u ^ 2 * v ^ 3 := by ring
        have : 0 ≤ 30720362625 * C ^ 4 * D ^ 5 * u ^ 2 * v ^ 3 := by positivity
        linarith
      have t7 : (3125 * 289 : ℝ) * (C ^ 4 * D ^ 5 * u * v ^ 4) ≤ 256 * (387968 * C ^ 3 * D) * (5 * (C * u) * (D * v) ^ 4) := by
        have : 256 * (387968 * C ^ 3 * D) * (5 * (C * u) * (D * v) ^ 4) - (3125 * 289 : ℝ) * (C ^ 4 * D ^ 5 * u * v ^ 4) =
            495695915 * C ^ 4 * D ^ 5 * u * v ^ 4 := by ring
        have : 0 ≤ 495695915 * C ^ 4 * D ^ 5 * u * v ^ 4 := by positivity
        linarith
      have hpos_rest : 0 ≤ 256 * (3136 * C ^ 4 + 387968 * C ^ 3 * D + 12001200 * C ^ 2 * D ^ 2 + 117776 * C * D ^ 3) *
          ((C * u) ^ 5 + (D * v) ^ 5) +
          256 * (3136 * C ^ 4 + 387968 * C ^ 3 * D + 12001200 * C ^ 2 * D ^ 2) * (5 * (C * u) ^ 4 * (D * v)) +
          256 * (3136 * C ^ 4 + 387968 * C ^ 3 * D) * (10 * (C * u) ^ 3 * (D * v) ^ 2) +
          256 * (3136 * C ^ 4 + 117776 * C * D ^ 3) * (10 * (C * u) ^ 2 * (D * v) ^ 3) +
          256 * (12001200 * C ^ 2 * D ^ 2 + 117776 * C * D ^ 3) * (5 * (C * u) * (D * v) ^ 4) := by positivity
      linarith
    have hsq_eq : (56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) ^ 2 =
        (3136 * C ^ 4 + 387968 * C ^ 3 * D + 12001200 * C ^ 2 * D ^ 2 + 117776 * C * D ^ 3) + 289 * D ^ 4 := by ring
    have hlhs_eq : C ^ 4 * D ^ 4 * (C + D) * u * v * (u + v) ^ 3 =
        C ^ 4 * D ^ 5 * u ^ 4 * v +
        (C ^ 5 * D ^ 4 * u ^ 4 * v + 3 * C ^ 5 * D ^ 4 * u ^ 3 * v ^ 2 + 3 * C ^ 5 * D ^ 4 * u ^ 2 * v ^ 3 +
          C ^ 5 * D ^ 4 * u * v ^ 4 + 3 * C ^ 4 * D ^ 5 * u ^ 3 * v ^ 2 + 3 * C ^ 4 * D ^ 5 * u ^ 2 * v ^ 3 + C ^ 4 * D ^ 5 * u * v ^ 4) := by ring
    have hD4' : (3125 * 289 : ℝ) * (C ^ 4 * D ^ 5 * u ^ 4 * v) ≤ 256 * (289 * D ^ 4) * (C * u + D * v) ^ 5 := by
      linarith [show 289 * D ^ 4 * (3125 * (C * u) ^ 4 * (D * v)) = (3125 * 289 : ℝ) * (C ^ 4 * D ^ 5 * u ^ 4 * v) by ring,
                show 289 * D ^ 4 * (256 * (C * u + D * v) ^ 5) = 256 * (289 * D ^ 4) * (C * u + D * v) ^ 5 by ring]
    have hL2 : (3125 * 289 : ℝ) * C ^ 4 * D ^ 4 * (C + D) * u * v * (u + v) ^ 3 =
        (3125 * 289 : ℝ) * (C ^ 4 * D ^ 4 * (C + D) * u * v * (u + v) ^ 3) := by ring
    rw [hL2, hsq_eq, hlhs_eq]; linarith
  have hs_cd : 0 < Real.sqrt (C + D) := Real.sqrt_pos.mpr (by positivity)
  have hs_uv : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (by positivity)
  have hs_uPv : 0 < Real.sqrt (u + v) := Real.sqrt_pos.mpr (by positivity)
  have hs_dot : 0 < Real.sqrt (C * u + D * v) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) * (Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)) := by positivity
  have hrhs_eq : ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) / 1000) / (C ^ 2 * D ^ 2 * Real.sqrt (C + D)) *
      ((468 / 1000 : ℝ) / (Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v))) * ((C * u + D * v) ^ 2 * Real.sqrt (C * u + D * v)) =
      (468 / 1000000 : ℝ) * ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) * (C * u + D * v) ^ 2 * Real.sqrt (C * u + D * v)) /
        ((C ^ 2 * D ^ 2 * Real.sqrt (C + D)) * (Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v))) := by
    field_simp; ring
  rw [hrhs_eq, le_div_iff₀ hden]
  have hsq_le : ((2779 / 100000 : ℝ) * ((C ^ 2 * D ^ 2 * Real.sqrt (C + D)) * (Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)))) ^ 2 ≤
      ((468 / 1000000 : ℝ) * ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) * (C * u + D * v) ^ 2 * Real.sqrt (C * u + D * v))) ^ 2 := by
    have hL : ((2779 / 100000 : ℝ) * ((C ^ 2 * D ^ 2 * Real.sqrt (C + D)) * (Real.sqrt (u * v) * (u + v) * Real.sqrt (u + v)))) ^ 2 =
        (2779 / 100000 : ℝ) ^ 2 * (C ^ 4 * D ^ 4 * (C + D) * u * v * (u + v) ^ 3) := by
      have h1 : Real.sqrt (C + D) ^ 2 = C + D := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (u + v) ^ 2 = u + v := Real.sq_sqrt (by positivity)
      calc _ = (2779 / 100000 : ℝ) ^ 2 * C ^ 4 * D ^ 4 * Real.sqrt (C + D) ^ 2 * Real.sqrt (u * v) ^ 2 * (u + v) ^ 2 * Real.sqrt (u + v) ^ 2 := by ring
        _ = (2779 / 100000 : ℝ) ^ 2 * (C ^ 4 * D ^ 4 * (C + D) * u * v * (u + v) ^ 3) := by rw [h1, h2, h3]; ring
    have hR : ((468 / 1000000 : ℝ) * ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) * (C * u + D * v) ^ 2 * Real.sqrt (C * u + D * v))) ^ 2 =
        (468 / 1000000 : ℝ) ^ 2 * ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) ^ 2 * (C * u + D * v) ^ 5) := by
      have h4 : Real.sqrt (C * u + D * v) ^ 2 = C * u + D * v := Real.sq_sqrt (by positivity)
      calc _ = (468 / 1000000 : ℝ) ^ 2 * (56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) ^ 2 * (C * u + D * v) ^ 4 * Real.sqrt (C * u + D * v) ^ 2 := by ring
        _ = (468 / 1000000 : ℝ) ^ 2 * ((56 * C ^ 2 + 3464 * C * D + 17 * D ^ 2) ^ 2 * (C * u + D * v) ^ 5) := by rw [h4]; ring
    rw [hL, hR]
    have hc : (2779 / 100000 : ℝ) ^ 2 * 256 ≤ (468 / 1000000 : ℝ) ^ 2 * (3125 * 289) := by norm_num
    have h1 := mul_le_mul_of_nonneg_left hpoly_sq (by norm_num : (0 : ℝ) ≤ (468 / 1000000 : ℝ) ^ 2 / 256)
    have h2 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ C ^ 4 * D ^ 4 * (C + D) * u * v * (u + v) ^ 3 / 256)
    linarith
  exact le_of_sq_le_sq hsq_le (by positivity)

/-! #### Elementary finite-sum tail bound for `psiB45` (`C_sum = 288 / 100`) -/

private theorem finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le _ _ f hf).trans (add_le_add le_rfl ih)

private theorem inv_mul_sqrt_le_telescope (k : Nat) (hk : 2 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 / Real.sqrt ((k - 1 : Nat) : ℝ) - 2 / Real.sqrt (k : ℝ) := by
  have hk1 : (0 : ℝ) < ((k - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hs1 : 0 < Real.sqrt ((k - 1 : Nat) : ℝ) := Real.sqrt_pos.mpr hk1
  have hs0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
  have hsub : ((k : ℝ) - ((k - 1 : Nat) : ℝ)) = 1 := by
    have : (k - 1 : Nat) + 1 = k := by omega
    have hR : (((k - 1 : Nat) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
    linarith
  have hdiff : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : Nat) : ℝ) =
      1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : Nat) : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    have := Real.sq_sqrt hk0.le; have := Real.sq_sqrt hk1.le
    nlinarith
  have hle_s : Real.sqrt ((k - 1 : Nat) : ℝ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hrhs : 2 / Real.sqrt ((k - 1 : Nat) : ℝ) - 2 / Real.sqrt (k : ℝ) =
      2 / (Real.sqrt ((k - 1 : Nat) : ℝ) * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : Nat) : ℝ))) := by
    have h1 : 2 / Real.sqrt ((k - 1 : Nat) : ℝ) - 2 / Real.sqrt (k : ℝ) =
        2 * (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : Nat) : ℝ)) / (Real.sqrt ((k - 1 : Nat) : ℝ) * Real.sqrt (k : ℝ)) := by
      field_simp
    rw [h1, hdiff]; field_simp
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul : Real.sqrt ((k - 1 : Nat) : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : Nat) : ℝ)) ≤ 2 * (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk0.le
    nlinarith [mul_le_mul_of_nonneg_right hle_s (show 0 ≤ Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : Nat) : ℝ) by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hmul hs0.le]

private theorem sum_inv_pow32_le (M : Nat) :
    (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) ≤ 2672 / 1000 := by
  have htail : ∀ m : Nat, (∑ u ∈ Finset.Icc 5 m, (1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) ≤ 1 := by
    intro m
    by_cases h4 : m ≤ 4
    · have hemp : Finset.Icc 5 m = ∅ := by ext x; simp; omega
      rw [hemp]; norm_num
    · have hstrong : ∀ r : Nat, (∑ u ∈ Finset.Icc 5 (4 + r), (1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) ≤
          2 / Real.sqrt (4 : ℝ) - 2 / Real.sqrt ((4 + r : Nat) : ℝ) := by
        intro r
        induction r with
        | zero =>
          have hemp : Finset.Icc 5 4 = ∅ := by decide
          rw [hemp]; simp
        | succ r' ihr =>
          have hins : Finset.Icc 5 (4 + (r' + 1)) = insert (5 + r') (Finset.Icc 5 (4 + r')) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hins, Finset.sum_insert (by simp)]
          have ht := inv_mul_sqrt_le_telescope (5 + r') (by omega)
          have hsub : (5 + r' - 1 : Nat) = 4 + r' := by omega
          have hadd : 4 + (r' + 1) = 5 + r' := by omega
          rw [hsub] at ht; rw [hadd]; linarith
      have h := hstrong (m - 4)
      rw [show 4 + (m - 4) = m by omega] at h
      have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq4] at h
      have hnn : 0 ≤ 2 / Real.sqrt ((m : Nat) : ℝ) := by positivity
      linarith
  have hsub : Finset.Icc 1 M ⊆ ({1, 2, 3, 4} : Finset Nat) ∪ Finset.Icc 5 M := by
    intro x hx; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; omega
  have h1 : (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) ≤
      (∑ u ∈ ({1, 2, 3, 4} : Finset Nat), (1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) +
      (∑ u ∈ Finset.Icc 5 M, (1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    exact finset_sum_union_le _ _ _ (fun _ => by positivity)
  have h14 : (∑ u ∈ ({1, 2, 3, 4} : Finset Nat), (1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) ≤ 1672 / 1000 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    have hs1 : Real.sqrt 1 = 1 := Real.sqrt_one
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2 : (1414 / 1000 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1414 / 1000 : ℝ) = Real.sqrt ((1414 / 1000 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (1732 / 1000 : ℝ) = Real.sqrt ((1732 / 1000 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : (1 : ℝ) / (2 * Real.sqrt 2) ≤ 1 / (2 * (1414 / 1000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : (1 : ℝ) / (3 * Real.sqrt 3) ≤ 1 / (3 * (1732 / 1000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [hs1, hs4]; linarith
  linarith [htail M]

private theorem sum_inv_cube_le (X M : Nat) (hX : 2 ≤ X) :
    (∑ s ∈ Finset.Icc X M, (1 : ℝ) / ((s : ℝ) ^ 3)) ≤ (1 : ℝ) / (2 * (((X - 1 : Nat) : ℝ) * (X : ℝ))) := by
  have hstrong : ∀ r, (∑ s ∈ Finset.Icc X (X + r), (1 : ℝ) / ((s : ℝ) ^ 3)) ≤
      (1 : ℝ) / (2 * (((X - 1 : Nat) : ℝ) * (X : ℝ))) - (1 : ℝ) / (2 * ((X + r : Nat) : ℝ) * ((X + r + 1 : Nat) : ℝ)) := by
    intro r
    induction r with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hX1 : (0 : ℝ) < ((X - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
      have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hsub : ((X - 1 : Nat) : ℝ) = (X : ℝ) - 1 := by
        have : (X - 1 : Nat) + 1 = X := by omega
        have hR : (((X - 1 : Nat) : ℝ) + 1) = (X : ℝ) := by exact_mod_cast this
        linarith
      rw [hsub]; push_cast
      have hxm : (0 : ℝ) < (X : ℝ) - 1 := by linarith
      have hd : (1 : ℝ) / (2 * (((X : ℝ) - 1) * (X : ℝ))) - (1 : ℝ) / (2 * (X : ℝ) * ((X : ℝ) + 1)) =
          1 / (((X : ℝ) - 1) * (X : ℝ) * ((X : ℝ) + 1)) := by
        field_simp; ring
      rw [hd, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    | succ r' ihr =>
      have hins : Finset.Icc X (X + (r' + 1)) = insert (X + r' + 1) (Finset.Icc X (X + r')) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      set k : Nat := X + r' + 1
      have hk2 : 2 ≤ k := by omega
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hstep : (1 : ℝ) / ((k : ℝ) ^ 3) ≤
          (1 : ℝ) / (2 * ((X + r' : Nat) : ℝ) * (k : ℝ)) - (1 : ℝ) / (2 * (k : ℝ) * ((k + 1 : Nat) : ℝ)) := by
        have hkm : ((X + r' : Nat) : ℝ) = (k : ℝ) - 1 := by
          have : X + r' + 1 = k := rfl
          have hR : (((X + r' : Nat) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
          linarith
        have hkp : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        rw [hkm, hkp]
        have hd : (1 : ℝ) / (2 * ((k : ℝ) - 1) * (k : ℝ)) - (1 : ℝ) / (2 * (k : ℝ) * ((k : ℝ) + 1)) =
            1 / (((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp; ring
        rw [hd, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hkeq : X + (r' + 1) = k := by omega
      rw [hkeq]
      linarith
  by_cases hXM : X ≤ M
  · have h := hstrong (M - X)
    rw [show X + (M - X) = M by omega] at h
    have hnn : 0 ≤ (1 : ℝ) / (2 * (M : ℝ) * ((M + 1 : Nat) : ℝ)) := by positivity
    linarith
  · have hemp : Finset.Icc X M = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity

private theorem inner_uv_sum_le (s : Nat) (hs : 2 ^ 20 ≤ s) :
    (∑ u ∈ Finset.Icc 1 (s - 1), (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) * Real.sqrt ((u : ℝ) * ((s - u : Nat) : ℝ)))) ≤
      (6106 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hss : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs0
  let f : Nat → ℝ := fun u => (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) * Real.sqrt ((u : ℝ) * ((s - u : Nat) : ℝ)))
  have hf_nn : ∀ u, 0 ≤ f u := fun u => by dsimp only [f]; positivity
  have hpart : (∑ u ∈ Finset.Icc 1 (s - 1), f u) ≤ 2 * (∑ u ∈ Finset.Icc 1 (s / 2), f u) := by
    have hsub : Finset.Icc 1 (s - 1) ⊆ Finset.Icc 1 (s / 2) ∪ (Finset.Icc 1 (s / 2)).image (fun u => s - u) := by
      intro x hx
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image] at hx ⊢
      by_cases hle : x ≤ s / 2
      · exact Or.inl ⟨hx.1, hle⟩
      · exact Or.inr ⟨s - x, ⟨by omega, by omega⟩, by omega⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans
      (finset_sum_union_le _ _ f hf_nn)
    have h2 : (∑ x ∈ (Finset.Icc 1 (s / 2)).image (fun u => s - u), f x) ≤ ∑ u ∈ Finset.Icc 1 (s / 2), f u := by
      refine (Finset.sum_image_le_of_nonneg (fun _ _ => hf_nn _)).trans (le_of_eq (Finset.sum_congr rfl fun u hu => ?_))
      have hu' := Finset.mem_Icc.mp hu
      have hssu : s - (s - u) = u := by omega
      dsimp only [f]; rw [hssu, mul_comm ((s - u : Nat) : ℝ) (u : ℝ)]
    linarith
  have hsplit2 : (∑ u ∈ Finset.Icc 1 (s / 2), f u) ≤
      (∑ u ∈ Finset.Icc 1 (s / 32), f u) + (∑ u ∈ Finset.Icc (s / 32 + 1) (s / 2), f u) := by
    have hsub : Finset.Icc 1 (s / 2) ⊆ Finset.Icc 1 (s / 32) ∪ Finset.Icc (s / 32 + 1) (s / 2) := by
      intro x hx; simp only [Finset.mem_Icc, Finset.mem_union] at hx ⊢; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans (finset_sum_union_le _ _ f hf_nn)
  have hA : (∑ u ∈ Finset.Icc 1 (s / 32), f u) ≤ (1049 / 1000 : ℝ) * (2672 / 1000) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
    have hterm : ∀ u ∈ Finset.Icc 1 (s / 32),
        f u ≤ ((1049 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) * ((1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) := by
      intro u hu
      have hu' := Finset.mem_Icc.mp hu
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
      have hge : (31 : ℝ) * (s : ℝ) ≤ 32 * ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 31 * s ≤ 32 * (s - u))
      have h31 : (31 / 32 : ℝ) * (s : ℝ) ≤ ((s - u : Nat) : ℝ) := by linarith
      have h32_31 : (1 : ℝ) / (((s - u : Nat) : ℝ) * Real.sqrt ((s - u : Nat) : ℝ)) ≤
          (1049 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
        have hc : (1000 : ℝ) * ((s : ℝ) * Real.sqrt (s : ℝ)) ≤ 1049 * (((s - u : Nat) : ℝ) * Real.sqrt ((s - u : Nat) : ℝ)) := by
          have hsq2 : (1000 * ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2 ≤ (1049 * (((s - u : Nat) : ℝ) * Real.sqrt ((s - u : Nat) : ℝ))) ^ 2 := by
            have hL : (1000 * ((s : ℝ) * Real.sqrt (s : ℝ))) ^ 2 = 1000000 * (s : ℝ) ^ 3 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hs0.le]; ring
            have hR : (1049 * (((s - u : Nat) : ℝ) * Real.sqrt ((s - u : Nat) : ℝ))) ^ 2 = 1049 ^ 2 * ((s - u : Nat) : ℝ) ^ 3 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hvR.le]; ring
            rw [hL, hR]
            have hcube : ((31 / 32 : ℝ) * (s : ℝ)) ^ 3 ≤ ((s - u : Nat) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h31 3
            have hnum : (1000000 : ℝ) ≤ 1049 ^ 2 * (31 / 32) ^ 3 := by norm_num
            nlinarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 3),
                       mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 1049 ^ 2)]
          exact le_of_sq_le_sq hsq2 (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      dsimp only [f]
      rw [Real.sqrt_mul huR.le]
      have hid : (1 : ℝ) / ((u : ℝ) * ((s - u : Nat) : ℝ) * (Real.sqrt (u : ℝ) * Real.sqrt ((s - u : Nat) : ℝ))) =
          ((1 : ℝ) / (((s - u : Nat) : ℝ) * Real.sqrt ((s - u : Nat) : ℝ))) * ((1 : ℝ) / ((u : ℝ) * Real.sqrt (u : ℝ))) := by
        have := Real.sqrt_pos.mpr huR; have := Real.sqrt_pos.mpr hvR; field_simp
      rw [hid]
      exact mul_le_mul_of_nonneg_right h32_31 (by positivity)
    have h1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have h2 := mul_le_mul_of_nonneg_left (sum_inv_pow32_le (s / 32)) (by positivity : (0 : ℝ) ≤ (1049 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)))
    exact (h1.trans h2).trans_eq (by ring)
  have hB : (∑ u ∈ Finset.Icc (s / 32 + 1) (s / 2), f u) ≤ (1 / 4 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
    have hterm : ∀ u ∈ Finset.Icc (s / 32 + 1) (s / 2), f u ≤ (512 : ℝ) / ((s : ℝ) ^ 3) := by
      intro u hu
      have hu' := Finset.mem_Icc.mp hu
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
      have h32u : (s : ℝ) ≤ 32 * (u : ℝ) := by exact_mod_cast (by omega : s ≤ 32 * u)
      have h2v : (s : ℝ) ≤ 2 * ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * (s - u))
      have hprod : (s : ℝ) ^ 2 / 64 ≤ (u : ℝ) * ((s - u : Nat) : ℝ) := by nlinarith
      have hsq : (s : ℝ) / 8 ≤ Real.sqrt ((u : ℝ) * ((s - u : Nat) : ℝ)) := by
        rw [show (s : ℝ) / 8 = Real.sqrt (((s : ℝ) / 8) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
        exact Real.sqrt_le_sqrt (by linarith [show ((s : ℝ) / 8) ^ 2 = (s : ℝ) ^ 2 / 64 by ring])
      dsimp only [f]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul hprod hsq (by positivity) (by positivity)
      linarith [show (s : ℝ) ^ 2 / 64 * ((s : ℝ) / 8) = (s : ℝ) ^ 3 / 512 by ring]
    have h1 : (∑ u ∈ Finset.Icc (s / 32 + 1) (s / 2), f u) ≤ (s : ℝ) / 2 * (512 / (s : ℝ) ^ 3) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc (s / 32 + 1) (s / 2)).card : ℝ) ≤ (s : ℝ) / 2 := by
        have hc : (Finset.Icc (s / 32 + 1) (s / 2)).card ≤ s / 2 := by rw [Nat.card_Icc]; omega
        have hcR : ((Finset.Icc (s / 32 + 1) (s / 2)).card : ℝ) ≤ ((s / 2 : Nat) : ℝ) := by exact_mod_cast hc
        have hd : ((s / 2 : Nat) : ℝ) ≤ (s : ℝ) / 2 := by
          have : 2 * (s / 2) ≤ s := Nat.mul_div_le s 2
          have hR : (2 : ℝ) * ((s / 2 : Nat) : ℝ) ≤ (s : ℝ) := by exact_mod_cast this
          linarith
        exact hcR.trans hd
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hsq1024 : (1024 : ℝ) ≤ Real.sqrt (s : ℝ) := by
      rw [show (1024 : ℝ) = Real.sqrt ((1024 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1024 ^ 2 ≤ s))
    have h2 : (s : ℝ) / 2 * (512 / (s : ℝ) ^ 3) ≤ (1 / 4 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
      have hid : (s : ℝ) / 2 * (512 / (s : ℝ) ^ 3) = 256 / (s : ℝ) ^ 2 := by field_simp; ring
      rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left hsq1024 (mul_nonneg hs0.le hss.le)
      have hsq_s : (s : ℝ) * Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) ^ 2 := by
        rw [mul_assoc, Real.mul_self_sqrt hs0.le, sq]
      rw [hsq_s] at h3
      linarith
    exact h1.trans h2
  have hcomb : (∑ u ∈ Finset.Icc 1 (s - 1), f u) ≤
      (2 * ((1049 / 1000 : ℝ) * (2672 / 1000) + 1 / 4)) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by
    have : (1049 / 1000 : ℝ) * (2672 / 1000) / ((s : ℝ) * Real.sqrt (s : ℝ)) + (1 / 4 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ)) =
        ((1049 / 1000 : ℝ) * (2672 / 1000) + 1 / 4) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by ring
    have : 2 * (((1049 / 1000 : ℝ) * (2672 / 1000) + 1 / 4) / ((s : ℝ) * Real.sqrt (s : ℝ))) =
        (2 * ((1049 / 1000 : ℝ) * (2672 / 1000) + 1 / 4)) / ((s : ℝ) * Real.sqrt (s : ℝ)) := by ring
    linarith
  exact hcomb.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem psiB45_tail_sum_le (X N : Nat) (hX : 2 ^ 20 ≤ X) :
    (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => X ≤ p.1 + p.2),
      psiB45 (p.1 : ℝ) (p.2 : ℝ)) ≤ (288 / 100 : ℝ) / ((X : ℝ) ^ 2) := by
  let S := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => X ≤ p.1 + p.2)
  have hcov : S ⊆ (Finset.Icc X (2 * N)).biUnion (fun s => (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u))) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, Finset.mem_Icc.mpr ⟨hp.2, by omega⟩,
      Finset.mem_image.mpr ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1.1.1, by omega⟩, Prod.ext rfl (by omega)⟩⟩
  have h1 : (∑ p ∈ S, psiB45 (p.1 : ℝ) (p.2 : ℝ)) ≤
      ∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB45 (p.1 : ℝ) (p.2 : ℝ) := by
    have hnn_p : ∀ p : Nat × Nat, 0 ≤ (if 0 < p.1 ∧ 0 < p.2 then psiB45 (p.1 : ℝ) (p.2 : ℝ) else 0) := fun p => by
      split_ifs with hp
      · exact (psiB45_pos (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)).le
      · exact le_rfl
    have hS_eq : (∑ p ∈ S, psiB45 (p.1 : ℝ) (p.2 : ℝ)) =
        ∑ p ∈ S, (if 0 < p.1 ∧ 0 < p.2 then psiB45 (p.1 : ℝ) (p.2 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p hp => by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [if_pos ⟨by omega, by omega⟩]
    have hR_eq : (∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)),
          (if 0 < p.1 ∧ 0 < p.2 then psiB45 (p.1 : ℝ) (p.2 : ℝ) else 0)) =
        ∑ s ∈ Finset.Icc X (2 * N), ∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB45 (p.1 : ℝ) (p.2 : ℝ) :=
      Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have hs' := Finset.mem_Icc.mp hs; have hu' := Finset.mem_Icc.mp hu
        rw [if_pos ⟨by omega, by omega⟩]
    rw [hS_eq, ← hR_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => hnn_p p)).trans
      (finset_sum_biUnion_le _ _ _ hnn_p)
  have hper_s : ∀ s ∈ Finset.Icc X (2 * N),
      (∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB45 (p.1 : ℝ) (p.2 : ℝ)) ≤
        (575 / 100 : ℝ) / ((s : ℝ) ^ 3) := by
    intro s hs
    have hs' := Finset.mem_Icc.mp hs
    have hs20 : 2 ^ 20 ≤ s := le_trans hX hs'.1
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hss : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs0
    have himg : (∑ p ∈ (Finset.Icc 1 (s - 1)).image (fun u => (u, s - u)), psiB45 (p.1 : ℝ) (p.2 : ℝ)) ≤
        ∑ u ∈ Finset.Icc 1 (s - 1), psiB45 (u : ℝ) ((s - u : Nat) : ℝ) :=
      Finset.sum_image_le_of_nonneg (fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        have hu' := Finset.mem_Icc.mp hu
        exact (psiB45_pos (by exact_mod_cast (by omega : 0 < u)) (by exact_mod_cast (by omega : 0 < s - u))).le)
    have hup : (∑ u ∈ Finset.Icc 1 (s - 1), psiB45 (u : ℝ) ((s - u : Nat) : ℝ)) ≤
        ((940 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) *
          (∑ u ∈ Finset.Icc 1 (s - 1), (1 : ℝ) / (((u : ℝ) * ((s - u : Nat) : ℝ)) * Real.sqrt ((u : ℝ) * ((s - u : Nat) : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu' := Finset.mem_Icc.mp hu
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hvR : (0 : ℝ) < ((s - u : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < s - u)
      have hadd : (u : ℝ) + ((s - u : Nat) : ℝ) = (s : ℝ) := by exact_mod_cast (by omega : u + (s - u) = s)
      have hpu := psiB45_upper huR hvR
      rw [hadd] at hpu
      exact hpu.trans_eq (by
        have := Real.sqrt_pos.mpr (mul_pos huR hvR)
        field_simp)
    have hin := inner_uv_sum_le s hs20
    have h2 := (himg.trans hup).trans (mul_le_mul_of_nonneg_left hin (by positivity))
    have hsq : ((s : ℝ) * Real.sqrt (s : ℝ)) * ((s : ℝ) * Real.sqrt (s : ℝ)) = (s : ℝ) ^ 3 := by
      calc _ = (s : ℝ) ^ 2 * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) := by ring
        _ = (s : ℝ) ^ 2 * (s : ℝ) := by rw [Real.mul_self_sqrt hs0.le]
        _ = (s : ℝ) ^ 3 := by ring
    have h3 : ((940 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) * ((6106 / 1000 : ℝ) / ((s : ℝ) * Real.sqrt (s : ℝ))) =
        ((940 / 1000 : ℝ) * (6106 / 1000)) / ((s : ℝ) ^ 3) := by rw [div_mul_div_comm, hsq]
    rw [h3] at h2
    exact h2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have h2 := h1.trans (Finset.sum_le_sum hper_s)
  have h3 : (∑ s ∈ Finset.Icc X (2 * N), (575 / 100 : ℝ) / ((s : ℝ) ^ 3)) =
      (575 / 100 : ℝ) * (∑ s ∈ Finset.Icc X (2 * N), (1 : ℝ) / ((s : ℝ) ^ 3)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [h3] at h2
  have hcube := sum_inv_cube_le X (2 * N) (by omega)
  have h4 := h2.trans (mul_le_mul_of_nonneg_left hcube (by norm_num))
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1048575 / 1048576 : ℝ) * (X : ℝ) ≤ ((X - 1 : Nat) : ℝ) := by
    have : 1048575 * X ≤ 1048576 * (X - 1) := by omega
    have hR : (1048575 : ℝ) * (X : ℝ) ≤ 1048576 * ((X - 1 : Nat) : ℝ) := by exact_mod_cast this
    linarith
  have hXm1 : (0 : ℝ) < ((X - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
  have hfin : (575 / 100 : ℝ) * (1 / (2 * (((X - 1 : Nat) : ℝ) * (X : ℝ)))) ≤ (288 / 100 : ℝ) / ((X : ℝ) ^ 2) := by
    rw [show (575 / 100 : ℝ) * (1 / (2 * (((X - 1 : Nat) : ℝ) * (X : ℝ)))) = (575 / 200 : ℝ) / (((X - 1 : Nat) : ℝ) * (X : ℝ)) by ring]
    rw [div_le_div_iff₀ (mul_pos hXm1 hX0) (by positivity)]
    have : (575 / 200 : ℝ) ≤ (288 / 100 : ℝ) * (1048575 / 1048576) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right hX1 hX0.le, mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ 2)]
  exact h4.trans hfin

/-! #### Unified `S1_k0_zero` split and `F25 / B45` tail-drop bound -/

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

theorem badS_k0_zero_union_S1_qL1 (F1 : FwdSpec) (B2 : BackSpec) (S_step m : Nat) (T0 : ℝ)
    (hS_le : S_step ≤ 512) (hm : 1 + m ≤ S_step) (hT0 : 0 < T0) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S_step 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (2 : ℝ) ^ (64 * (F1.twoA - 4)) * F1.phi 2 1 * F1.rho ^ m +
      (1 / B2.K) * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) * B2.fwd.phi 2 1 * B2.fwd.rho ^ m * T0 +
      (3 / 4 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (1 + m)) / (1 - B2.rhoB) / T0) := by
  have hS1 := S1_k0_zero_card F1 m
  set S0 := BadS_k0 S_step 0 \ S1_k0_zero m
  set t : Nat := 1 + m
  let c3Pred : Nat → Prop := fun x =>
    T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
         ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
         B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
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
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) t = .O1 :: traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0 ∧
      x % 2 = 1 ∧
      ECDSAAdd.p < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 *
                   (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2 := by
    intro x hx
    obtain ⟨hxB, hxnS1⟩ := Finset.mem_sdiff.mp hx
    have hmem := Finset.mem_filter.mp hxB
    have hbad := Finset.mem_filter.mp hmem.1
    obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hbad.1
    obtain ⟨_, _, htr1, _⟩ := leading_E_steps x 0 (by simp) hmem.2.2 hxp
    have hu_t : 0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := iter_alive_of_u_ne_zero _ hm hbad.2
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
    exact ⟨hx0, hxp, hu_t, htr_t, hCpos, hCeven, hxodd, hCD_gt⟩
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((1 / B2.K) * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) * B2.fwd.phi 2 1 * B2.fwd.rho ^ m * T0) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S2 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper_γ : ∀ γ ∈ pathsOf allKinds m,
        ((S2.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * T0 * B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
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
            B2.psiB ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
                    ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ T0 := by
          dsimp only [c3Pred] at hnc3; linarith
        have hfx0 : f1 x0 = γ := (Finset.mem_filter.mp hx0).2; dsimp only [f1] at hfx0
        have hf0 := hx_facts x0 hx0_S0
        have htr0 : traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t = .O1 :: γ := by rw [hf0.2.2.2.1, hfx0]
        have hF_eq : runF (0, 1) (.O1 :: γ) = runF (2, 1) γ := rfl
        have hCD_gt : ECDSAAdd.p < (runF (2, 1) γ).1 * (runF (2, 1) γ).2 := by
          have := hf0.2.2.2.2.2.2.2; rwa [htr0, hF_eq] at this
        have hcop := (runF_coprime_even_odd γ (by decide : (2 : Nat).Coprime 1) (by decide) (by decide)).1
        have hcF := forward_prefix_fiber_card F
          (fun x hx => let hf := hx_facts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1; ⟨hf.1, hf.2.1⟩)
          t (.O1 :: γ)
          (fun x hx => by
            have hxS0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
            have hfx : f1 x = γ := (Finset.mem_filter.mp hx).2; dsimp only [f1] at hfx
            have hf := hx_facts x hxS0; exact ⟨by rw [hf.2.2.2.1, hfx], hf.2.2.1⟩)
          hpos.1 hpos.2 hcop
        rw [hF_eq, Nat.div_eq_of_lt hCD_gt] at hcF
        have hval0 := SkywalkNat.iter_valid t (SkywalkNat.init x0 ECDSAAdd.p) p_pos p_odd
        have hB0 := runB_traceKinds (SkywalkNat.init x0 ECDSAAdd.p) t p_pos p_odd
          (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf0.2.2.1))
        rw [htr0] at hB0
        have hdot0 := runF_runB_dot (.O1 :: γ) 0 1
          (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v
        rw [hB0, hF_eq] at hdot0; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot0
        have hcoup := B2.hcoup _ _ _ _ hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.1) (Nat.cast_pos.mpr hval0.1)
        have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
          exact_mod_cast hdot0.le.trans p_lt_256.le
        have hpowa : powHalf (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) B2.fwd.twoA ≤
            (2 : ℝ) ^ (128 * B2.fwd.twoA) := by
          rw [← powHalf_two_256 B2.fwd.twoA]
          exact powHalf_mono (by positivity) hlinR B2.fwd.twoA
        have hphiF_pos := B2.fwd.hpos _ _ hC_R hD_R
        have h1 : B2.K ≤ B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 * T0 * (2 : ℝ) ^ (128 * B2.fwd.twoA) :=
          hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le) hpowa (powHalf_nonneg (by positivity) _) (by positivity))
        have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
        have hKpos := B2.hK_pos
        have h2 : (1 : ℝ) ≤ (1 / B2.K) * (2 : ℝ) ^ (128 * B2.fwd.twoA) * T0 * B2.fwd.phi (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
          have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / B2.K)
          rw [one_div_mul_cancel hKpos.ne'] at hm; exact hm.trans_eq (by ring)
        exact hcard1.trans h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := B2.fwd.hpos _ _ hC_R hD_R; have := B2.hK_pos; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at h1
    have := B2.hK_pos
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F B2.fwd.phi B2.fwd.rho B2.fwd.hrho_nn B2.fwd.hcontract m 2 1 (by omega) (by omega))
      (by positivity))
    refine h2.trans_eq ?_
    have hpow : (2 : ℝ) ^ (128 * B2.fwd.twoA) = (2 : ℝ) ^ 256 * (2 : ℝ) ^ (128 * (B2.fwd.twoA - 2)) := by
      have ha := B2.fwd.htwoA; rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 *
      ((3 / 4 : ℝ) * B2.psiB 1 1 * B2.rhoB ^ (S_step - (1 + m)) / (1 - B2.rhoB) / T0) := by
    have hsub : S3 ⊆ BadS S_step := fun x hx => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1
    have h3 := case3_card_bound_qL1 B2 S_step hS_le S3 hsub t hm T0 (3 / 4) hT0 (by norm_num)
      ⟨1, fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.2.1⟩
      (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.1)
      (fun x hx => (hx_facts x (Finset.mem_filter.mp hx).1).2.2.2.2.2.1)
      (fun x hx => by
        have hxS0 := (Finset.mem_filter.mp hx).1
        have hf := hx_facts x hxS0
        have hCD_gt := hf.2.2.2.2.2.2.2
        have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
        have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd
          (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hf.2.2.1))
        have hdot := runF_runB_dot (traceKinds (SkywalkNat.init x ECDSAAdd.p) t) 0 1
          (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
        rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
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
          have := hf.2.2.1; have := hval.1; positivity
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
    exact h3.trans_eq (by dsimp only [t]; ring)
  linarith

theorem evalK0ZeroQ1_440_union_S1_sound (S m e tNum tDen : Nat)
    (hS : S ≤ 512) (hm : 1 + m ≤ S) (htN : 0 < tNum) (htD : 0 < tDen) :
    ((S1_k0_zero m).card : ℝ) + ((BadS_k0 S 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalK0ZeroQ1_440 S m e tNum tDen).toReal * (2 : ℝ) ^ 256 := by
  set T0 : ℝ := ((tNum : ℝ) / (tDen : ℝ)) / (2 : ℝ) ^ e
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  have hb := badS_k0_zero_union_S1_qL1 fwdSpecG4 backSpec34 S m T0 hS hm hT0
  have hm_lt : m < 4096 := by omega
  have hmb_lt : S - (1 + m) < 4096 := by omega
  have hf21_1 : fwdSpecG4.phi 2 1 ≤ d_phiG4_21.toReal :=
    phiG4_21_le.trans (DyadicHi.ofRat_sound 719503577 1000000000 (by decide))
  have hrF1 : fwdSpecG4.rho ≤ d_muG4.toReal :=
    (le_of_eq (by unfold fwdSpecG4 muG4; norm_num)).trans (DyadicHi.ofRat_sound 5093 10000 (by decide))
  have hf21_2 : backSpec34.fwd.phi 2 1 ≤ d_phiF34_21.toReal :=
    phiF34_21_le.trans (DyadicHi.ofRat_sound 5078021170 1000000000 (by decide))
  have hrF2 : backSpec34.fwd.rho ≤ d_rhoF34.toReal :=
    (le_of_eq (by unfold backSpec34 fwdSpec34 rhoF34; norm_num)).trans (DyadicHi.ofRat_sound 6312 10000 (by decide))
  have hrB : backSpec34.rhoB ≤ d_rhoB54.toReal :=
    (le_of_eq (by unfold backSpec34 rhoB54; norm_num)).trans (DyadicHi.ofRat_sound 2824 10000 (by decide))
  have h1 : (2 : ℝ) ^ (64 * (fwdSpecG4.twoA - 4)) * fwdSpecG4.phi 2 1 * fwdSpecG4.rho ^ m ≤
      ((d_phiG4_21.mul (d_muG4.pow m)).shift 192).toReal := by
    have h7 : 64 * (fwdSpecG4.twoA - 4) = 192 := by decide
    rw [h7]
    have hp := (pow_le_pow_left₀ fwdSpecG4.hrho_nn hrF1 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have hmul := (mul_le_mul hf21_1 hp (pow_nonneg fwdSpecG4.hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ 192)]
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans (by simpa only [zpow_natCast] using DyadicHi.shift_sound _ 192)
  have hS2_le : 1 / backSpec34.K ≤ d_S2facQ1_34.toReal := by
    have hK : backSpec34.K = 3105 / 200 := rfl
    rw [hK]
    exact (le_of_eq (by norm_num)).trans (DyadicHi.ofRat_sound 40 621 (by decide))
  have hS3_le : (3 / 4 : ℝ) * backSpec34.psiB 1 1 / (1 - backSpec34.rhoB) ≤ d_S3o1Q1_34.toReal := by
    have hp11 : backSpec34.psiB 1 1 ≤ 4403495812 / 1000000000 := psiB54_11_le
    have hrb : backSpec34.rhoB = 2824 / 10000 := rfl
    rw [hrb]
    have hnum : (3 / 4 : ℝ) * backSpec34.psiB 1 1 / (1 - 2824 / 10000) ≤ (1100873953 : ℝ) / 239200000 := by
      calc (3 / 4 : ℝ) * backSpec34.psiB 1 1 / (1 - 2824 / 10000)
          ≤ (3 / 4 : ℝ) * (4403495812 / 1000000000) / (1 - 2824 / 10000) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp11 (by norm_num)) (by norm_num)
        _ = (1100873953 : ℝ) / 239200000 := by norm_num
    exact hnum.trans (DyadicHi.ofRat_sound 1100873953 239200000 (by decide))
  have h2 : (1 / backSpec34.K) * (2 : ℝ) ^ (128 * (backSpec34.fwd.twoA - 2)) * backSpec34.fwd.phi 2 1 * backSpec34.fwd.rho ^ m * T0 ≤
      (((d_S2facQ1_34.mul (DyadicHi.ofRat tNum tDen)).mul (d_phiF34_21.mul (d_rhoF34.pow m))).shift (512 - (e : Int))).toReal := by
    have h512 : 128 * (backSpec34.fwd.twoA - 2) = 512 := by decide
    rw [h512]
    have hp := (pow_le_pow_left₀ backSpec34.fwd.hrho_nn hrF2 m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1' := (mul_le_mul hf21_2 hp (pow_nonneg backSpec34.fwd.hrho_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have ht_le := DyadicHi.ofRat_sound tNum tDen htD
    have hfac := (mul_le_mul hS2_le ht_le (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2' := (mul_le_mul hfac h1' (mul_nonneg (backSpec34.fwd.hpos 2 1 (by norm_num) (by norm_num)).le (pow_nonneg backSpec34.fwd.hrho_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (1 / backSpec34.K) * (2 : ℝ) ^ 512 * backSpec34.fwd.phi 2 1 * backSpec34.fwd.rho ^ m * T0 =
        (((1 / backSpec34.K) * ((tNum : ℝ) / (tDen : ℝ))) * (backSpec34.fwd.phi 2 1 * backSpec34.fwd.rho ^ m)) *
          (2 : ℝ) ^ ((512 : Int) - (e : Int)) := by
      dsimp only [T0]
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), show ((512 : Int) : Int) = ((512 : Nat) : Int) from rfl, zpow_natCast, zpow_natCast]
      generalize (2 : ℝ) ^ 512 = P512; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have h3 : (3 / 4 : ℝ) * backSpec34.psiB 1 1 * backSpec34.rhoB ^ (S - (1 + m)) / (1 - backSpec34.rhoB) / T0 ≤
      (((d_S3o1Q1_34.mul (DyadicHi.ofRat tDen tNum)).mul (d_rhoB54.pow (S - (1 + m)))).shift (e : Int)).toReal := by
    have hp := (pow_le_pow_left₀ backSpec34.hrhoB_nn hrB (S - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have ht_le := DyadicHi.ofRat_sound tDen tNum htN
    have hfac := (mul_le_mul hS3_le ht_le (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h1' := (mul_le_mul hfac hp (pow_nonneg backSpec34.hrhoB_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (3 / 4 : ℝ) * backSpec34.psiB 1 1 * backSpec34.rhoB ^ (S - (1 + m)) / (1 - backSpec34.rhoB) / T0 =
        ((((3 / 4 : ℝ) * backSpec34.psiB 1 1 / (1 - backSpec34.rhoB)) * ((tDen : ℝ) / (tNum : ℝ))) *
          backSpec34.rhoB ^ (S - (1 + m))) * (2 : ℝ) ^ (e : Int) := by
      dsimp only [T0]; rw [zpow_natCast]; field_simp
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans (DyadicHi.shift_sound _ _)
  have hsum : _ ≤ (evalK0ZeroQ1_440 S m e tNum tDen).toReal :=
    (add_le_add ((add_le_add h1 h2).trans (DyadicHi.add_sound _ _)) h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem badDrop_k0_zero_gtS1_card (m i d g : Nat) (T0 : ℝ)
    (hm : 1 + m < i) (hd : d ≤ 236) (hT0 : 0 < T0) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (2 : ℝ) ^ 256 * (
      (100000 / 2779 : ℝ) * (2 : ℝ) ^ 384 * phiF25 2 1 * rhoF25 ^ m * T0 +
      (54 / 25 : ℝ) * rhoB45 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ 2 * T0)) := by
  set S0 := BadDrop_k0 i d g 0 \ S1_k0_zero m
  set t : Nat := 1 + m
  let c3Pred : Nat → Prop := fun x =>
    T0 < ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ) *
         ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v : ℝ) *
         psiB45 ((SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u : ℝ)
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
  have hS2 : (S2.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((100000 / 2779 : ℝ) * (2 : ℝ) ^ 384 * phiF25 2 1 * rhoF25 ^ m * T0) := by
    let f1 : Nat → List StepKind := fun x => traceKinds (SkywalkNat.step^[1] (SkywalkNat.init x ECDSAAdd.p)) m
    have hfib := card_le_list_sum_fiber S2 (pathsOf allKinds m) f1 (fun x _ => mem_pathsOf_all (traceKinds_length _ _))
    have hper_γ : ∀ γ ∈ pathsOf allKinds m,
        ((S2.filter (fun x => f1 x = γ)).card : ℝ) ≤
          (100000 / 2779 : ℝ) * (2 : ℝ) ^ 640 * T0 * phiF25 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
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
            psiB45 ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ)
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
        have hcoup := coupling_lower_25b hC_R hD_R (Nat.cast_pos.mpr hf0.2.2.2.1) (Nat.cast_pos.mpr hval0.1)
        have hlinR : ((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ) ≤ (2 : ℝ) ^ 256 := by
          exact_mod_cast hdot0.le.trans p_lt_256.le
        have hpowa : powHalf (((runF (2, 1) γ).1 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).u : ℝ) +
            ((runF (2, 1) γ).2 : ℝ) * ((SkywalkNat.step^[t] (SkywalkNat.init x0 ECDSAAdd.p)).v : ℝ)) 5 ≤ (2 : ℝ) ^ 640 := by
          have h128 : 128 * 5 = 640 := by decide
          rw [← h128, ← powHalf_two_256 5]
          exact powHalf_mono (by positivity) hlinR 5
        have hphiF_pos := phiF25_pos hC_R hD_R
        have h1 : (2779 / 100000 : ℝ) ≤ phiF25 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * T0 * (2 : ℝ) ^ 640 :=
          hcoup.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpsi_le hphiF_pos.le) hpowa (powHalf_nonneg (by positivity) _) (by positivity))
        have hcard1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcF
        have h2 : (1 : ℝ) ≤ (100000 / 2779 : ℝ) * (2 : ℝ) ^ 640 * T0 * phiF25 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
          have hm' := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 100000 / 2779)
          have heq1 : (100000 / 2779 : ℝ) * (2779 / 100000 : ℝ) = 1 := by norm_num
          have heq2 : (100000 / 2779 : ℝ) * (phiF25 (runF (2, 1) γ).1 (runF (2, 1) γ).2 * T0 * (2 : ℝ) ^ 640) =
              (100000 / 2779 : ℝ) * (2 : ℝ) ^ 640 * T0 * phiF25 (runF (2, 1) γ).1 (runF (2, 1) γ).2 := by
            generalize (2 : ℝ) ^ 640 = P640; ring
          rwa [heq1, heq2] at hm'
        exact hcard1.trans h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        have := phiF25_pos hC_R hD_R; positivity
    have h1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
    rw [list_sum_mul_left] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat, Nat.cast_one] using sum_pathsAll_F phiF25 rhoF25 (by unfold rhoF25; norm_num) (fun _ _ hC hD => phiF25_contract hC hD) m 2 1 (by omega) (by omega))
      (by positivity))
    refine h2.trans_eq ?_
    have hpow : (2 : ℝ) ^ 640 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 384 := by
      rw [show (640 : Nat) = 256 + 384 from rfl, pow_add]
    rw [hpow]; generalize (2 : ℝ) ^ 256 = P256; generalize (2 : ℝ) ^ 384 = P384; ring
  have hS3 : (S3.card : ℝ) ≤ (2 : ℝ) ^ 256 * ((54 / 25 : ℝ) * rhoB45 ^ (i - t) / (((2 : ℝ) ^ (256 - d)) ^ 2 * T0)) := by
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
          ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * (rhoB45 ^ Lb * psiB45 (uv.1 : ℝ) (uv.2 : ℝ)) := by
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
            ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB45 ((runBL uv γ).1 : ℝ) ((runBL uv γ).2 : ℝ) := by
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
          have hpsi_gt : T0 < (uv_t.1 : ℝ) * (uv_t.2 : ℝ) * psiB45 (uv_t.1 : ℝ) (uv_t.2 : ℝ) := by
            have h1 : c3Pred x0 := (Finset.mem_filter.mp hx0S3).2
            dsimp only [c3Pred] at h1; rwa [hstate_all x0 hx0F] at h1
          have h1le : 1 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ)) ≤ psiB45 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0 := by
            rw [div_le_div_iff₀ (mul_pos huR hvR) hT0]; linarith
          have hfac_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ 256 := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)
          refine hcardF_real.trans ?_
          calc (3 / 4 : ℝ) * (2 : ℝ) ^ 256 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))
              = ((3 / 4 : ℝ) * (2 : ℝ) ^ 256) * (1 / ((uv_t.1 : ℝ) * (uv_t.2 : ℝ))) := by ring
            _ ≤ ((3 / 4 : ℝ) * (2 : ℝ) ^ 256) * (psiB45 (uv_t.1 : ℝ) (uv_t.2 : ℝ) / T0) :=
                mul_le_mul_of_nonneg_left h1le hfac_nn
            _ = ((3 / 4 : ℝ) * (2 : ℝ) ^ 256 / T0) * psiB45 (uv_t.1 : ℝ) (uv_t.2 : ℝ) := by ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)) hT0.le) (psiB45_pos huR hvR).le
      have hsum1 := hfib.trans (list_sum_map_le _ _ _ hper_γ)
      rw [list_sum_mul_left] at hsum1
      have htree := sum_pathsAll_B psiB45 rhoB45 (by unfold rhoB45; norm_num) (fun _ _ hu hv => psiB45_contract hu hv) Lb uv.1 uv.2 hu1 hv1
      rw [Prod.mk.eta, mul_comm (psiB45 (uv.1 : ℝ) (uv.2 : ℝ))] at htree
      exact hsum1.trans (mul_le_mul_of_nonneg_left htree (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 256)) hT0.le))
    have hsum_all := hcard_end.trans (Finset.sum_le_sum hper_uv)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    have hpow20 : 2 ^ 20 ≤ 2 ^ (256 - d) := Nat.pow_le_pow_right (by decide) (by omega)
    have htail := psiB45_tail_sum_le (2 ^ (256 - d)) Np hpow20
    have hcomb := hsum_all.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htail (pow_nonneg (by unfold rhoB45; norm_num : (0 : ℝ) ≤ rhoB45) Lb)) (by positivity))
    refine hcomb.trans_eq ?_
    push_cast; field_simp; ring
  exact hsplit.trans ((add_le_add hS2 hS3).trans_eq (by rw [mul_add]))

/-! #### Round 6 DyadicHi Evaluator (`evalBadDropTailStep25` & `evalBadDropRangeK0ZeroR6`) -/

def d_S2fac25 : DyadicHi := DyadicHi.ofRat 100000 2779
def d_phiF25_21 : DyadicHi := DyadicHi.ofRat 1107778 1000000
def d_rhoF25 : DyadicHi := DyadicHi.ofRat 7926 10000
def d_S3fac25 : DyadicHi := DyadicHi.ofRat 54 25
def d_rhoB45 : DyadicHi := DyadicHi.ofRat 3538 10000
def d_s2Base25_216 : DyadicHi := (d_S2fac25.mul (d_phiF25_21.mul (d_rhoF25.pow 216))).shift 384

def evalTailCand25 (s2 s3 : DyadicHi) (e : Int) (tNum tDen : Nat) : DyadicHi :=
  ((s2.mul (DyadicHi.ofRat tNum tDen)).shift (-e)).add ((s3.mul (DyadicHi.ofRat tDen tNum)).shift e)

def dyMin (a b : DyadicHi) : DyadicHi := if DyadicHi.le a b then a else b

def evalTailCandsE (s2 s3 : DyadicHi) (e : Int) : DyadicHi :=
  dyMin (dyMin (evalTailCand25 s2 s3 e 1000 1000) (evalTailCand25 s2 s3 e 1189 1000))
        (dyMin (evalTailCand25 s2 s3 e 1414 1000) (evalTailCand25 s2 s3 e 1682 1000))

def evalBadDropTailStep25 (m i d : Nat) : DyadicHi :=
  if 1 + m < i ∧ d ≤ 236 then
    let s2 := if m = 216 then d_s2Base25_216 else (d_S2fac25.mul (d_phiF25_21.mul (d_rhoF25.pow m))).shift 384
    let s3 := (d_S3fac25.mul (d_rhoB45.pow (i - (1 + m)))).shift (-2 * ((256 - d : Nat) : Int))
    let l2 : Int := (bitLen s2.m : Int) + s2.e
    let l3 : Int := (bitLen s3.m : Int) + s3.e
    let e0 : Int := (l2 - l3) / 2
    dyMin (dyMin (evalTailCandsE s2 s3 (e0 - 1)) (evalTailCandsE s2 s3 e0))
          (evalTailCandsE s2 s3 (e0 + 1))
  else DyadicHi.one

theorem evalTailCand25_sound (m i d g : Nat) (e : Int) (tNum tDen : Nat)
    (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) (htN : 0 < tNum) (htD : 0 < tDen) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalTailCand25
        (if m = 216 then d_s2Base25_216 else (d_S2fac25.mul (d_phiF25_21.mul (d_rhoF25.pow m))).shift 384)
        ((d_S3fac25.mul (d_rhoB45.pow (i - (1 + m)))).shift (-2 * ((256 - d : Nat) : Int)))
        e tNum tDen).toReal * (2 : ℝ) ^ 256 := by
  set T0 : ℝ := ((tNum : ℝ) / (tDen : ℝ)) * (2 : ℝ) ^ (-e)
  have hT0 : 0 < T0 := by dsimp [T0]; positivity
  have hb := badDrop_k0_zero_gtS1_card m i d g T0 hm hd hT0
  have hm_lt : m < 4096 := by omega
  have hmb_lt : i - (1 + m) < 4096 := by omega
  have hs2_eq : (if m = 216 then d_s2Base25_216 else (d_S2fac25.mul (d_phiF25_21.mul (d_rhoF25.pow m))).shift 384) =
      (d_S2fac25.mul (d_phiF25_21.mul (d_rhoF25.pow m))).shift 384 := by
    split_ifs with h; subst h; rfl; rfl
  rw [hs2_eq]
  set s2 := (d_S2fac25.mul (d_phiF25_21.mul (d_rhoF25.pow m))).shift 384
  set s3 := (d_S3fac25.mul (d_rhoB45.pow (i - (1 + m)))).shift (-2 * ((256 - d : Nat) : Int))
  have hs2_le : (100000 / 2779 : ℝ) * (2 : ℝ) ^ 384 * phiF25 2 1 * rhoF25 ^ m ≤ s2.toReal := by
    have hK : (100000 / 2779 : ℝ) ≤ d_S2fac25.toReal := DyadicHi.ofRat_sound 100000 2779 (by decide)
    have hf : phiF25 2 1 ≤ d_phiF25_21.toReal := phiF25_21_le.trans (DyadicHi.ofRat_sound 1107778 1000000 (by decide))
    have hr : rhoF25 ≤ d_rhoF25.toReal := (le_of_eq (by unfold rhoF25; norm_num)).trans (DyadicHi.ofRat_sound 7926 10000 (by decide))
    have hr_nn : (0 : ℝ) ≤ rhoF25 := by unfold rhoF25; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hr m).trans (DyadicHi.pow_sound _ m hm_lt)
    have h1 := (mul_le_mul hf hp (pow_nonneg hr_nn m) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have h2 := (mul_le_mul hK h1 (mul_nonneg (phiF25_pos (by norm_num) (by norm_num)).le (pow_nonneg hr_nn m)) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (100000 / 2779 : ℝ) * (2 : ℝ) ^ 384 * phiF25 2 1 * rhoF25 ^ m =
        ((100000 / 2779 : ℝ) * (phiF25 2 1 * rhoF25 ^ m)) * (2 : ℝ) ^ (384 : Int) := by
      rw [show (384 : Int) = ((384 : Nat) : Int) from rfl, zpow_natCast]
      generalize (2 : ℝ) ^ 384 = P384; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (DyadicHi.shift_sound _ 384)
  have hs3_le : (54 / 25 : ℝ) * rhoB45 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ 2 ≤ s3.toReal := by
    have hC : (54 / 25 : ℝ) ≤ d_S3fac25.toReal := DyadicHi.ofRat_sound 54 25 (by decide)
    have hr : rhoB45 ≤ d_rhoB45.toReal := (le_of_eq (by unfold rhoB45; norm_num)).trans (DyadicHi.ofRat_sound 3538 10000 (by decide))
    have hr_nn : (0 : ℝ) ≤ rhoB45 := by unfold rhoB45; norm_num
    have hp := (pow_le_pow_left₀ hr_nn hr (i - (1 + m))).trans (DyadicHi.pow_sound _ _ hmb_lt)
    have h1 := (mul_le_mul hC hp (pow_nonneg hr_nn _) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (54 / 25 : ℝ) * rhoB45 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ 2 =
        ((54 / 25 : ℝ) * rhoB45 ^ (i - (1 + m))) * (2 : ℝ) ^ (-2 * ((256 - d : Nat) : Int)) := by
      rw [show (-2 * ((256 - d : Nat) : Int)) = -(((256 - d) * 2 : Nat) : Int) by push_cast; ring,
          zpow_neg, zpow_natCast, pow_mul]
      ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (DyadicHi.shift_sound _ _)
  have h2 : (100000 / 2779 : ℝ) * (2 : ℝ) ^ 384 * phiF25 2 1 * rhoF25 ^ m * T0 ≤
      ((s2.mul (DyadicHi.ofRat tNum tDen)).shift (-e)).toReal := by
    have ht_le := DyadicHi.ofRat_sound tNum tDen htD
    have hm1 := (mul_le_mul hs2_le ht_le (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (100000 / 2779 : ℝ) * (2 : ℝ) ^ 384 * phiF25 2 1 * rhoF25 ^ m * T0 =
        ((100000 / 2779 : ℝ) * (2 : ℝ) ^ 384 * phiF25 2 1 * rhoF25 ^ m * ((tNum : ℝ) / (tDen : ℝ))) * (2 : ℝ) ^ (-e) := by
      dsimp only [T0]; generalize (2 : ℝ) ^ 384 = P384; ring
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ (-e))
  have h3 : (54 / 25 : ℝ) * rhoB45 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ 2 * T0) ≤
      ((s3.mul (DyadicHi.ofRat tDen tNum)).shift e).toReal := by
    have ht_le := DyadicHi.ofRat_sound tDen tNum htN
    have hm1 := (mul_le_mul hs3_le ht_le (by positivity) (DyadicHi.toReal_nonneg _)).trans (DyadicHi.mul_sound _ _)
    have hrew : (54 / 25 : ℝ) * rhoB45 ^ (i - (1 + m)) / (((2 : ℝ) ^ (256 - d)) ^ 2 * T0) =
        ((54 / 25 : ℝ) * rhoB45 ^ (i - (1 + m)) / ((2 : ℝ) ^ (256 - d)) ^ 2 * ((tDen : ℝ) / (tNum : ℝ))) * (2 : ℝ) ^ e := by
      dsimp only [T0]; rw [zpow_neg]; field_simp
    rw [hrew]
    exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans (DyadicHi.shift_sound _ e)
  have hsum : _ ≤ (evalTailCand25 s2 s3 e tNum tDen).toReal :=
    (add_le_add h2 h3).trans (DyadicHi.add_sound _ _)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _))

theorem evalBadDropTailStep25_sound (m i d g : Nat) (hm : 1 + m < i) (hi : i ≤ 512) (hd : d ≤ 236) :
    ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (evalBadDropTailStep25 m i d).toReal * (2 : ℝ) ^ 256 := by
  unfold evalBadDropTailStep25
  rw [if_pos ⟨hm, hd⟩]
  dsimp only
  have hdiv : ∀ a b : DyadicHi,
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ a.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ b.toReal * (2 : ℝ) ^ 256 →
      ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤ (dyMin a b).toReal * (2 : ℝ) ^ 256 := fun a b ha hb => by
    unfold dyMin; split_ifs <;> assumption
  have hE : ∀ e : Int, ((BadDrop_k0 i d g 0 \ S1_k0_zero m).card : ℝ) ≤
      (evalTailCandsE
        (if m = 216 then d_s2Base25_216 else (d_S2fac25.mul (d_phiF25_21.mul (d_rhoF25.pow m))).shift 384)
        ((d_S3fac25.mul (d_rhoB45.pow (i - (1 + m)))).shift (-2 * ((256 - d : Nat) : Int))) e).toReal * (2 : ℝ) ^ 256 := fun e =>
    hdiv _ _
      (hdiv _ _ (evalTailCand25_sound m i d g e 1000 1000 hm hi hd (by decide) (by decide))
                (evalTailCand25_sound m i d g e 1189 1000 hm hi hd (by decide) (by decide)))
      (hdiv _ _ (evalTailCand25_sound m i d g e 1414 1000 hm hi hd (by decide) (by decide))
                (evalTailCand25_sound m i d g e 1682 1000 hm hi hd (by decide) (by decide)))
  exact hdiv _ _ (hdiv _ _ (hE _) (hE _)) (hE _)

def evalBadDropStepK0ZeroR6 (S m : Nat) (pw : Nat → Nat) (i d : Nat) : DyadicHi :=
  let old := evalBadDropStepK0Zero S pw i d
  if 1 + m < i ∧ d ≤ 236 then
    dyMin old (evalBadDropTailStep25 m i d)
  else old

theorem evalBadDropStepK0ZeroR6_sound (S m : Nat) (pw : Nat → Nat) (i d : Nat)
    (hi : 2 ≤ i) (hiS : i ≤ 512) (hd : d ≤ 255) :
    (if 1 + m < i then ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ)
     else ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ)) ≤
      (evalBadDropStepK0ZeroR6 S m pw i d).toReal * (2 : ℝ) ^ 256 := by
  have hold := evalBadDropStepK0Zero_sound S pw i d hi (by omega) hd
  have hsdiff : ((BadDrop_k0 i d (dropGap S pw i d) 0 \ S1_k0_zero m).card : ℝ) ≤
      ((BadDrop_k0 i d (dropGap S pw i d) 0).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  unfold evalBadDropStepK0ZeroR6
  dsimp only
  by_cases h1 : 1 + m < i
  · rw [if_pos h1]
    by_cases h2 : d ≤ 236
    · rw [if_pos ⟨h1, h2⟩]
      have ht := evalBadDropTailStep25_sound m i d (dropGap S pw i d) h1 hiS h2
      unfold dyMin; split_ifs
      · exact hsdiff.trans hold
      · exact ht
    · rw [if_neg (fun h => h2 h.2)]
      exact hsdiff.trans hold
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]
    exact hold

def evalBadDropRangeK0ZeroR6 (S m : Nat) (pw : Nat → Nat) : Nat → DyadicHi
  | 0 => DyadicHi.zero
  | n + 1 =>
    let prev := evalBadDropRangeK0ZeroR6 S m pw n
    if 1 ≤ n ∧ n < S ∧ pw n < (if n = 0 then 258 else pw (n - 1)) ∧ pw n < S - n + 1 then
      prev.add (evalBadDropStepK0ZeroR6 S m pw n (257 - pw n))
    else prev

end
end ShorECDLP.Entrant.SkywalkTail485
