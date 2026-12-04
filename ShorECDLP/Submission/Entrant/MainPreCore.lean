import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-! Pure linear-arithmetic core of `SineBoundsTight.sine_pair_success_256_206_aux5`
(the resonance-class case split over the Fourier cross sums `S i j`), split out into
its own Mathlib-only module so it is elaborated in a small context and in parallel
with the rest of the build. -/

namespace ShorECDLP.Entrant.SineBoundsTight

set_option maxHeartbeats 16000000 in
theorem aux5_core (r : ℕ) (S : ℕ → ℕ → ℝ)
    (hSb : ∀ i j : ℕ, 0 < i → i < 1000 → 0 ≤ S i j ∧ S i j ≤ (r : ℝ) / 2)
    (hpair : ∀ (i j i' j' : ℕ), 0 < i → i ≤ 10 → 0 < j → j ≤ 10 → 0 < i' → i' ≤ 10 → 0 < j' → j' ≤ 10 →
      i * j' ≠ i' * j → S i j ≠ 0 → S i' j' ≠ 0 → False) :
    (r : ℝ) / 2 * (-5062412198689913460859 / 33554432000000000000000000 : ℝ) ≤ (4167080265760971198289 / 4194304000000000000000000 : ℝ) * S 1 1 + (-6002043107258488779107 / 41943040000000000000000000 : ℝ) * S 1 2 + (1102373461711102223717 / 20971520000000000000000000 : ℝ) * S 1 3 + (-54479122445019260879 / 2097152000000000000000000 : ℝ) * S 1 4 + (18165050157207118981 / 1048576000000000000000000 : ℝ) * S 1 5 + (-39332357113026345283 / 3355443200000000000000000 : ℝ) * S 1 6 + (7096330756107321181 / 838860800000000000000000 : ℝ) * S 1 7 + (-51953087914880552373 / 8388608000000000000000000 : ℝ) * S 1 8 + (19414453601642975161 / 4194304000000000000000000 : ℝ) * S 1 9 + (-36937117546999604139 / 16777216000000000000000000 : ℝ) * S 1 10 + (-2528194683557361820663 / 16777216000000000000000000 : ℝ) * S 2 1 + (154359595576849624807 / 8388608000000000000000000 : ℝ) * S 2 2 + (-95485672422745540233 / 16777216000000000000000000 : ℝ) * S 2 3 + (2523813602987504641 / 1048576000000000000000000 : ℝ) * S 2 4 + (-841518707133672299 / 524288000000000000000000 : ℝ) * S 2 5 + (1822120721926087757 / 1677721600000000000000000 : ℝ) * S 2 6 + (-328746413117006099 / 419430400000000000000000 : ℝ) * S 2 7 + (2406791888564439867 / 4194304000000000000000000 : ℝ) * S 2 8 + (-899398887047894519 / 2097152000000000000000000 : ℝ) * S 2 9 + (1711158248085710181 / 8388608000000000000000000 : ℝ) * S 2 10 + (59216573504793543939 / 1048576000000000000000000 : ℝ) * S 3 1 + (-48405075001373680581 / 8388608000000000000000000 : ℝ) * S 3 2 + (2842800201431083433 / 2097152000000000000000000 : ℝ) * S 3 3 + (-796052659985048961 / 2097152000000000000000000 : ℝ) * S 3 4 + (265428954201676779 / 1048576000000000000000000 : ℝ) * S 3 5 + (-574727089903208397 / 3355443200000000000000000 : ℝ) * S 3 6 + (103692069934386579 / 838860800000000000000000 : ℝ) * S 3 7 + (-759142070814667707 / 8388608000000000000000000 : ℝ) * S 3 8 + (283685322709473399 / 4194304000000000000000000 : ℝ) * S 3 9 + (-539727685686275301 / 16777216000000000000000000 : ℝ) * S 3 10 + (-23831618006244265767 / 838860800000000000000000 : ℝ) * S 4 1 + (26123990013166849221 / 10485760000000000000000000 : ℝ) * S 4 2 + (-8342204813904376129 / 20971520000000000000000000 : ℝ) * S 4 3 + (7946209795279208013 / 419430400000000000000000 : ℝ) * S 5 1 + (-8710558606638104919 / 5242880000000000000000000 : ℝ) * S 5 2 + (2781553043905938731 / 10485760000000000000000000 : ℝ) * S 5 3 + (-17205741721497308859 / 1342177280000000000000000 : ℝ) * S 6 1 + (18860768277829572417 / 16777216000000000000000000 : ℝ) * S 6 2 + (-6022831575189819533 / 33554432000000000000000000 : ℝ) * S 6 3 + (3104254184640848613 / 335544320000000000000000 : ℝ) * S 7 1 + (-3402853524114082719 / 4194304000000000000000000 : ℝ) * S 7 2 + (1086637264658590931 / 8388608000000000000000000 : ℝ) * S 7 3 + (-22726616910574962429 / 3355443200000000000000000 : ℝ) * S 8 1 + (24912698460061236327 / 41943040000000000000000000 : ℝ) * S 8 2 + (-7955401641025104123 / 83886080000000000000000000 : ℝ) * S 8 3 + (8492755045774581153 / 1677721600000000000000000 : ℝ) * S 9 1 + (-9309676243633790739 / 20971520000000000000000000 : ℝ) * S 9 2 + (2972869991773449911 / 41943040000000000000000000 : ℝ) * S 9 3 + (-16157956224794427747 / 6710886400000000000000000 : ℝ) * S 10 1 + (17712195912972299961 / 83886080000000000000000000 : ℝ) * S 10 2 + (-5656056595318804389 / 167772160000000000000000000 : ℝ) * S 10 3 := by
  have hr2R : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
  have b1_1 := hSb 1 1 (by norm_num) (by norm_num)
  have b1_2 := hSb 1 2 (by norm_num) (by norm_num)
  have b1_3 := hSb 1 3 (by norm_num) (by norm_num)
  have b1_4 := hSb 1 4 (by norm_num) (by norm_num)
  have b1_5 := hSb 1 5 (by norm_num) (by norm_num)
  have b1_6 := hSb 1 6 (by norm_num) (by norm_num)
  have b1_7 := hSb 1 7 (by norm_num) (by norm_num)
  have b1_8 := hSb 1 8 (by norm_num) (by norm_num)
  have b1_9 := hSb 1 9 (by norm_num) (by norm_num)
  have b1_10 := hSb 1 10 (by norm_num) (by norm_num)
  have b2_1 := hSb 2 1 (by norm_num) (by norm_num)
  have b2_2 := hSb 2 2 (by norm_num) (by norm_num)
  have b2_3 := hSb 2 3 (by norm_num) (by norm_num)
  have b2_4 := hSb 2 4 (by norm_num) (by norm_num)
  have b2_5 := hSb 2 5 (by norm_num) (by norm_num)
  have b2_6 := hSb 2 6 (by norm_num) (by norm_num)
  have b2_7 := hSb 2 7 (by norm_num) (by norm_num)
  have b2_8 := hSb 2 8 (by norm_num) (by norm_num)
  have b2_9 := hSb 2 9 (by norm_num) (by norm_num)
  have b2_10 := hSb 2 10 (by norm_num) (by norm_num)
  have b3_1 := hSb 3 1 (by norm_num) (by norm_num)
  have b3_2 := hSb 3 2 (by norm_num) (by norm_num)
  have b3_3 := hSb 3 3 (by norm_num) (by norm_num)
  have b3_4 := hSb 3 4 (by norm_num) (by norm_num)
  have b3_5 := hSb 3 5 (by norm_num) (by norm_num)
  have b3_6 := hSb 3 6 (by norm_num) (by norm_num)
  have b3_7 := hSb 3 7 (by norm_num) (by norm_num)
  have b3_8 := hSb 3 8 (by norm_num) (by norm_num)
  have b3_9 := hSb 3 9 (by norm_num) (by norm_num)
  have b3_10 := hSb 3 10 (by norm_num) (by norm_num)
  have b4_1 := hSb 4 1 (by norm_num) (by norm_num)
  have b4_2 := hSb 4 2 (by norm_num) (by norm_num)
  have b4_3 := hSb 4 3 (by norm_num) (by norm_num)
  have b5_1 := hSb 5 1 (by norm_num) (by norm_num)
  have b5_2 := hSb 5 2 (by norm_num) (by norm_num)
  have b5_3 := hSb 5 3 (by norm_num) (by norm_num)
  have b6_1 := hSb 6 1 (by norm_num) (by norm_num)
  have b6_2 := hSb 6 2 (by norm_num) (by norm_num)
  have b6_3 := hSb 6 3 (by norm_num) (by norm_num)
  have b7_1 := hSb 7 1 (by norm_num) (by norm_num)
  have b7_2 := hSb 7 2 (by norm_num) (by norm_num)
  have b7_3 := hSb 7 3 (by norm_num) (by norm_num)
  have b8_1 := hSb 8 1 (by norm_num) (by norm_num)
  have b8_2 := hSb 8 2 (by norm_num) (by norm_num)
  have b8_3 := hSb 8 3 (by norm_num) (by norm_num)
  have b9_1 := hSb 9 1 (by norm_num) (by norm_num)
  have b9_2 := hSb 9 2 (by norm_num) (by norm_num)
  have b9_3 := hSb 9 3 (by norm_num) (by norm_num)
  have b10_1 := hSb 10 1 (by norm_num) (by norm_num)
  have b10_2 := hSb 10 2 (by norm_num) (by norm_num)
  have b10_3 := hSb 10 3 (by norm_num) (by norm_num)
  rcases ne_or_eq (S 1 2) 0 with n1_2 | n1_2
  · have y1_4 : S 1 4 = 0 := by
      by_contra hq; exact hpair 1 2 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y1_6 : S 1 6 = 0 := by
      by_contra hq; exact hpair 1 2 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y1_8 : S 1 8 = 0 := by
      by_contra hq; exact hpair 1 2 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 2 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 2 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 2 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 2 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 2 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 2 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 2 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 2 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 2 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_2.2, b3_6.2, y1_4, y1_6, y1_8, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, hr2R]
  rcases ne_or_eq (S 1 4) 0 with n1_4 | n1_4
  · have y1_6 : S 1 6 = 0 := by
      by_contra hq; exact hpair 1 4 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y1_8 : S 1 8 = 0 := by
      by_contra hq; exact hpair 1 4 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 4 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 4 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 4 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 4 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 4 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 4 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 4 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 4 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 4 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 4 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 4 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 4 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 4 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 4 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 4 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 4 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 4 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 4 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 4 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 4 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 4 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 4 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_4 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_4.2, y1_6, y1_8, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, hr2R]
  rcases ne_or_eq (S 1 6) 0 with n1_6 | n1_6
  · have y1_8 : S 1 8 = 0 := by
      by_contra hq; exact hpair 1 6 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 6 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 6 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 6 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 6 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 6 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 6 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 6 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 6 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 6 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 6 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 6 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 6 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 6 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 6 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 6 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 6 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 6 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 6 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 6 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 6 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_6 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_6.2, y1_8, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, hr2R]
  rcases ne_or_eq (S 1 8) 0 with n1_8 | n1_8
  · have y1_10 : S 1 10 = 0 := by
      by_contra hq; exact hpair 1 8 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 8 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 8 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 8 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 8 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 8 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 8 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 8 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 8 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 8 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 8 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 8 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 8 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 8 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 8 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 8 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 8 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 8 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 8 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 8 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 8 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 8 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_8 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_8.2, y1_10, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, hr2R]
  rcases ne_or_eq (S 1 10) 0 with n1_10 | n1_10
  · have y2_1 : S 2 1 = 0 := by
      by_contra hq; exact hpair 1 10 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 1 10 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 1 10 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 1 10 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 1 10 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 1 10 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 1 10 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 1 10 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 1 10 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 1 10 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 1 10 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 1 10 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 1 10 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 1 10 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 1 10 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 1 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 1 10 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 1 10 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 1 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 1 10 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 1 10 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n1_10 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b1_10.2, y2_1, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, hr2R]
  rcases ne_or_eq (S 2 1) 0 with n2_1 | n2_1
  · have y2_3 : S 2 3 = 0 := by
      by_contra hq; exact hpair 2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 2 1 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 1 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 1 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 1 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 1 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 1 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 1 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 1 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_1.2, b6_3.2, y2_3, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, hr2R]
  rcases ne_or_eq (S 2 3) 0 with n2_3 | n2_3
  · have y2_5 : S 2 5 = 0 := by
      by_contra hq; exact hpair 2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 2 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 3 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 3 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 3 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 3 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 3 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 3 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 3 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 3 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 3 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 3 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_3.2, y2_5, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, hr2R]
  rcases ne_or_eq (S 2 5) 0 with n2_5 | n2_5
  · have y2_7 : S 2 7 = 0 := by
      by_contra hq; exact hpair 2 5 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 5 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 5 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 5 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 5 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 5 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 5 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 5 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 5 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 5 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 5 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 5 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 5 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 5 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 5 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 5 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 5 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 5 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_5 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_5.2, y2_7, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, hr2R]
  rcases ne_or_eq (S 2 7) 0 with n2_7 | n2_7
  · have y2_9 : S 2 9 = 0 := by
      by_contra hq; exact hpair 2 7 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 7 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 7 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 7 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 7 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 7 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 7 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 7 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 7 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 7 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 7 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 7 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 7 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 7 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 7 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 7 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 7 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_7 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_7.2, y2_9, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, hr2R]
  rcases ne_or_eq (S 2 9) 0 with n2_9 | n2_9
  · have y3_2 : S 3 2 = 0 := by
      by_contra hq; exact hpair 2 9 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 2 9 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 2 9 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 2 9 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 2 9 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 2 9 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 2 9 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 2 9 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 2 9 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 2 9 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 2 9 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 2 9 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 2 9 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 2 9 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 2 9 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 2 9 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n2_9 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b2_9.2, y3_2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, hr2R]
  rcases ne_or_eq (S 3 2) 0 with n3_2 | n3_2
  · have y3_4 : S 3 4 = 0 := by
      by_contra hq; exact hpair 3 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 3 2 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 3 2 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 2 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 2 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 2 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 2 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_2.2, y3_4, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, hr2R]
  rcases ne_or_eq (S 3 4) 0 with n3_4 | n3_4
  · have y3_6 : S 3 6 = 0 := by
      by_contra hq; exact hpair 3 4 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 3 4 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 4 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 4 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 4 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 4 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 4 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 4 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 4 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 4 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 4 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 4 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 4 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 4 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_4 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_4.2, y3_6, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, hr2R]
  rcases ne_or_eq (S 3 6) 0 with n3_6 | n3_6
  · have y3_8 : S 3 8 = 0 := by
      by_contra hq; exact hpair 3 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 6 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 6 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 6 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 6 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 6 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 6 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 6 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 6 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 6 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 6 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 6 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 6 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_6 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_6.2, y3_8, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, hr2R]
  rcases ne_or_eq (S 3 8) 0 with n3_8 | n3_8
  · have y3_10 : S 3 10 = 0 := by
      by_contra hq; exact hpair 3 8 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 8 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 8 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 8 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 8 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 8 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 8 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 8 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 8 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 8 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 8 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 8 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_8 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_8.2, y3_10, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, hr2R]
  rcases ne_or_eq (S 3 10) 0 with n3_10 | n3_10
  · have y4_1 : S 4 1 = 0 := by
      by_contra hq; exact hpair 3 10 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 3 10 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 3 10 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 3 10 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 3 10 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 3 10 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 3 10 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 3 10 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 3 10 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 3 10 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 3 10 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n3_10 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b3_10.2, y4_1, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, hr2R]
  rcases ne_or_eq (S 4 1) 0 with n4_1 | n4_1
  · have y4_3 : S 4 3 = 0 := by
      by_contra hq; exact hpair 4 1 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 4 1 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 4 1 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 4 1 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 4 1 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 4 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 4 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 4 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 4 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 4 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b4_1.2, y4_3, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, hr2R]
  rcases ne_or_eq (S 4 3) 0 with n4_3 | n4_3
  · have y5_2 : S 5 2 = 0 := by
      by_contra hq; exact hpair 4 3 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 4 3 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 4 3 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 4 3 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 4 3 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 4 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 4 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 4 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 4 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n4_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b4_3.2, y5_2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, hr2R]
  rcases ne_or_eq (S 5 2) 0 with n5_2 | n5_2
  · have y6_1 : S 6 1 = 0 := by
      by_contra hq; exact hpair 5 2 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 5 2 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 5 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 5 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 5 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 5 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 5 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 5 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n5_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b5_2.2, y6_1, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, hr2R]
  rcases ne_or_eq (S 6 1) 0 with n6_1 | n6_1
  · have y6_3 : S 6 3 = 0 := by
      by_contra hq; exact hpair 6 1 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 6 1 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 6 1 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 6 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 6 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 6 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 6 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b6_1.2, y6_3, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, hr2R]
  rcases ne_or_eq (S 6 3) 0 with n6_3 | n6_3
  · have y7_2 : S 7 2 = 0 := by
      by_contra hq; exact hpair 6 3 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 6 3 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 6 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 6 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 6 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 6 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n6_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b6_3.2, y7_2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, hr2R]
  rcases ne_or_eq (S 7 2) 0 with n7_2 | n7_2
  · have y8_1 : S 8 1 = 0 := by
      by_contra hq; exact hpair 7 2 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 7 2 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 7 2 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 7 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 7 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n7_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b7_2.2, y8_1, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, hr2R]
  rcases ne_or_eq (S 8 1) 0 with n8_1 | n8_1
  · have y8_3 : S 8 3 = 0 := by
      by_contra hq; exact hpair 8 1 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 8 1 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 8 1 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 8 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b8_1.2, y8_3, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, hr2R]
  rcases ne_or_eq (S 8 3) 0 with n8_3 | n8_3
  · have y9_2 : S 9 2 = 0 := by
      by_contra hq; exact hpair 8 3 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_3 hq
    have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 8 3 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_3 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 8 3 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n8_3 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b8_3.2, y9_2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, hr2R]
  rcases ne_or_eq (S 9 2) 0 with n9_2 | n9_2
  · have y10_1 : S 10 1 = 0 := by
      by_contra hq; exact hpair 9 2 10 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n9_2 hq
    have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 9 2 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n9_2 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b9_2.2, y10_1, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, hr2R]
  rcases ne_or_eq (S 10 1) 0 with n10_1 | n10_1
  · have y10_3 : S 10 3 = 0 := by
      by_contra hq; exact hpair 10 1 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n10_1 hq
    linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b10_1.2, y10_3, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, n9_2, hr2R]
  rcases ne_or_eq (S 10 3) 0 with n10_3 | n10_3
  · linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, b10_3.2, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, n9_2, n10_1, hr2R]
  have hMV : (-5062412198689913460859 / 33554432000000000000000000 : ℝ) ≤ 0 := by norm_num
  linarith only [b1_1.1, b1_3.1, b1_5.1, b1_7.1, b1_9.1, b2_2.1, b2_4.1, b2_6.1, b2_8.1, b2_10.1, b3_1.1, b3_3.1, b3_5.1, b3_7.1, b3_9.1, b4_2.1, b5_1.1, b5_3.1, b6_2.1, b7_1.1, b7_3.1, b8_2.1, b9_1.1, b9_3.1, b10_2.1, n1_2, n1_4, n1_6, n1_8, n1_10, n2_1, n2_3, n2_5, n2_7, n2_9, n3_2, n3_4, n3_6, n3_8, n3_10, n4_1, n4_3, n5_2, n6_1, n6_3, n7_2, n8_1, n8_3, n9_2, n10_1, n10_3, mul_nonneg hr2R (neg_nonneg.mpr hMV)]

end ShorECDLP.Entrant.SineBoundsTight
