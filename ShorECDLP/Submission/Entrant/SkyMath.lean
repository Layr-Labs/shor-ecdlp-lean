import ShorECDLP.Submission.Entrant.ECDSAAdd.Part1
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
inductive StepKind where
  | E | O0 | O1
  deriving DecidableEq

def allKinds : List StepKind := [.E, .O0, .O1]
def stepKind (z : SkywalkNat.State) : StepKind :=
  if z.u % 2 = 0 then .E
  else if z.v ≤ z.u then .O0
  else .O1

def stepF : StepKind → Nat × Nat → Nat × Nat
  | .E,  (C, D) => (2 * C, D)
  | .O0, (C, D) => (2 * C, C + D)
  | .O1, (C, D) => (2 * D, C + D)

def stepB : StepKind → Nat × Nat → Nat × Nat
  | .E,  (u, v) => (2 * u, v)
  | .O0, (u, v) => (2 * u + v, v)
  | .O1, (u, v) => (v, 2 * u + v)

def runF (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldl (fun q k => stepF k q) p

def runB (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldr stepB p

def runBL (p : Nat × Nat) (γ : List StepKind) : Nat × Nat :=
  γ.foldl (fun q k => stepB k q) p

theorem runF_cons (p : Nat × Nat) (k : StepKind) (γ : List StepKind) :
    runF p (k :: γ) = runF (stepF k p) γ := rfl
theorem runF_append (p : Nat × Nat) (γ₁ γ₂ : List StepKind) :
    runF p (γ₁ ++ γ₂) = runF (runF p γ₁) γ₂ := List.foldl_append

theorem runB_cons (p : Nat × Nat) (k : StepKind) (γ : List StepKind) :
    runB p (k :: γ) = stepB k (runB p γ) := rfl

theorem runBL_reverse (p : Nat × Nat) (γ : List StepKind) : runBL p γ.reverse = runB p γ := by
  induction γ generalizing p with
  | nil => rfl
  | cons k γ ih => simp [runBL, runB, List.foldl_append, ih]

theorem step_of_u_zero {z : SkywalkNat.State} (h : z.u = 0) : SkywalkNat.step z = z := by
  unfold SkywalkNat.step; rw [if_pos h]

theorem iter_of_u_zero {z : SkywalkNat.State} (h : z.u = 0) (k : Nat) :
    (SkywalkNat.step^[k] z).u = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', step_of_u_zero ih]; exact ih

theorem stepB_step (z : SkywalkNat.State) (hu : 0 < z.u) (hvodd : z.v % 2 = 1) :
    stepB (stepKind z) ((SkywalkNat.step z).u, (SkywalkNat.step z).v) = (z.u, z.v) := by
  unfold stepKind SkywalkNat.step
  have hne : z.u ≠ 0 := by omega
  rw [if_neg hne]
  split_ifs with he hle
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)
  · dsimp only [stepB]; apply Prod.ext <;> (dsimp; try omega)

theorem stepF_dot (k : StepKind) (C D u v : Nat) :
    (stepF k (C, D)).1 * u + (stepF k (C, D)).2 * v =
      C * (stepB k (u, v)).1 + D * (stepB k (u, v)).2 := by
  cases k <;> dsimp only [stepF, stepB] <;> ring

theorem runF_runB_dot (γ : List StepKind) (C D u v : Nat) :
    (runF (C, D) γ).1 * u + (runF (C, D) γ).2 * v =
      C * (runB (u, v) γ).1 + D * (runB (u, v) γ).2 := by
  induction γ generalizing C D with
  | nil => simp [runF, runB]
  | cons k γ ih =>
    rw [runF_cons, runB_cons]
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 := stepF_dot k C D (runB (u, v) γ).1 (runB (u, v) γ).2
    simpa only [Prod.mk.eta] using h1.trans h2

theorem stepF_pos (k : StepKind) {C D : Nat} (hC : 0 < C) (hD : 0 < D) :
    0 < (stepF k (C, D)).1 ∧ 0 < (stepF k (C, D)).2 := by
  cases k <;> dsimp only [stepF] <;> omega

theorem runF_pos (γ : List StepKind) {C D : Nat} (hC : 0 < C) (hD : 0 < D) :
    0 < (runF (C, D) γ).1 ∧ 0 < (runF (C, D) γ).2 := by
  induction γ generalizing C D with
  | nil => exact ⟨hC, hD⟩
  | cons k γ ih => have h1 := stepF_pos k hC hD; exact ih h1.1 h1.2

theorem runF_max_le (γ : List StepKind) (C D : Nat) :
    max (runF (C, D) γ).1 (runF (C, D) γ).2 ≤ 2 ^ γ.length * max C D := by
  induction γ generalizing C D with
  | nil => simp [runF]
  | cons k γ ih =>
    rw [runF_cons, List.length_cons, pow_succ']
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 : max (stepF k (C, D)).1 (stepF k (C, D)).2 ≤ 2 * max C D := by
      cases k <;> dsimp only [stepF] <;> omega
    exact h1.trans (by rw [show 2 * 2 ^ γ.length * max C D = 2 ^ γ.length * (2 * max C D) by ring]; exact Nat.mul_le_mul_left _ h2)

theorem stepB_pos (k : StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (stepB k (u, v)).1 ∧ 0 < (stepB k (u, v)).2 := by
  cases k <;> dsimp only [stepB] <;> omega

theorem runB_pos (γ : List StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (runB (u, v) γ).1 ∧ 0 < (runB (u, v) γ).2 := by
  induction γ with
  | nil => exact ⟨hu, hv⟩
  | cons k γ ih => exact stepB_pos k ih.1 ih.2

theorem runBL_pos (γ : List StepKind) {u v : Nat} (hu : 0 < u) (hv : 0 < v) :
    0 < (runBL (u, v) γ).1 ∧ 0 < (runBL (u, v) γ).2 := by
  have h := runB_pos γ.reverse hu hv
  rwa [← runBL_reverse, List.reverse_reverse] at h

theorem stepF_coprime_even_odd (k : StepKind) {C D : Nat}
    (hc : C.Coprime D) (hCe : C % 2 = 0) (hDo : D % 2 = 1) :
    (stepF k (C, D)).1.Coprime (stepF k (C, D)).2 ∧
      (stepF k (C, D)).1 % 2 = 0 ∧ (stepF k (C, D)).2 % 2 = 1 := by
  cases k
  · refine ⟨?_, by dsimp [stepF]; omega, hDo⟩
    dsimp only [stepF]
    exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hDo)).mul_left hc
  · refine ⟨?_, by dsimp [stepF]; omega, by dsimp [stepF]; omega⟩
    dsimp only [stepF]
    have h1 : C.Coprime (C + D) := by
      change C.gcd (C + D) = 1; rw [add_comm C D, Nat.gcd_add_self_right]; exact hc
    have h2 : (2 : Nat).Coprime (C + D) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    exact h2.mul_left h1
  · refine ⟨?_, by dsimp [stepF]; omega, by dsimp [stepF]; omega⟩
    dsimp only [stepF]
    have h1 : D.Coprime (C + D) := by
      change D.gcd (C + D) = 1; rw [Nat.gcd_add_self_right, Nat.gcd_comm]; exact hc
    have h2 : (2 : Nat).Coprime (C + D) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
    exact h2.mul_left h1

theorem runF_coprime_even_odd (γ : List StepKind) {C D : Nat}
    (hc : C.Coprime D) (hCe : C % 2 = 0) (hDo : D % 2 = 1) :
    (runF (C, D) γ).1.Coprime (runF (C, D) γ).2 ∧
      (runF (C, D) γ).1 % 2 = 0 ∧ (runF (C, D) γ).2 % 2 = 1 := by
  induction γ generalizing C D with
  | nil => exact ⟨hc, hCe, hDo⟩
  | cons k γ ih => have h1 := stepF_coprime_even_odd k hc hCe hDo; exact ih h1.1 h1.2.1 h1.2.2

theorem stepF_det (k : StepKind) (A B C D : Nat) :
    (((stepF k (A, B)).1 : ℤ) * (stepF k (C, D)).2 - ((stepF k (A, B)).2 : ℤ) * (stepF k (C, D)).1) =
      (if k = .O1 then -2 else 2) * ((A : ℤ) * D - (B : ℤ) * C) := by
  cases k <;> simp only [stepF, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, reduceCtorEq, ↓reduceIte] <;> ring

theorem runF_det_abs (γ : List StepKind) (A B C D : Nat) :
    ∃ sgn : Bool,
      (((runF (A, B) γ).1 : ℤ) * (runF (C, D) γ).2 - ((runF (A, B) γ).2 : ℤ) * (runF (C, D) γ).1) =
        (if sgn then (1 : ℤ) else -1) * (2 : ℤ) ^ γ.length * ((A : ℤ) * D - (B : ℤ) * C) := by
  induction γ generalizing A B C D with
  | nil => exact ⟨true, by simp [runF]⟩
  | cons k γ ih =>
    rw [runF_cons, runF_cons, List.length_cons, pow_succ']
    obtain ⟨sgn, hs⟩ := ih (stepF k (A, B)).1 (stepF k (A, B)).2 (stepF k (C, D)).1 (stepF k (C, D)).2
    have hd := stepF_det k A B C D
    simp only [Prod.mk.eta] at hs
    rw [hs, hd]
    cases k <;> cases sgn
    · exact ⟨false, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨false, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨true, by simp; ring⟩
    · exact ⟨false, by simp; ring⟩

def traceKinds (z : SkywalkNat.State) : Nat → List StepKind
  | 0 => []
  | n + 1 => stepKind z :: traceKinds (SkywalkNat.step z) n

theorem traceKinds_length (z : SkywalkNat.State) (n : Nat) : (traceKinds z n).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [traceKinds, ih]

theorem traceKinds_add (z : SkywalkNat.State) (a b : Nat) :
    traceKinds z (a + b) = traceKinds z a ++ traceKinds (SkywalkNat.step^[a] z) b := by
  induction a generalizing z with
  | zero => simp [traceKinds]
  | succ a ih =>
    rw [Nat.succ_add, traceKinds, traceKinds, List.cons_append, Function.iterate_succ_apply]
    exact congrArg (stepKind z :: ·) (ih (SkywalkNat.step z))

theorem runB_traceKinds (z : SkywalkNat.State) (n : Nat) (hv0 : 0 < z.v) (hvodd : z.v % 2 = 1)
    (halive : ∀ i < n, 0 < (SkywalkNat.step^[i] z).u) :
    runB ((SkywalkNat.step^[n] z).u, (SkywalkNat.step^[n] z).v) (traceKinds z n) = (z.u, z.v) := by
  induction n generalizing z with
  | zero => simp [traceKinds, runB]
  | succ n ih =>
    rw [traceKinds, runB_cons, Function.iterate_succ_apply]
    have hv1 := SkywalkNat.step_v_odd_pos z hv0 hvodd
    have hrec := ih (SkywalkNat.step z) hv1.1 hv1.2 (fun i hi => by
      simpa only [Function.iterate_succ_apply] using halive (i + 1) (by omega))
    rw [hrec]
    exact stepB_step z (halive 0 (by omega)) hvodd

theorem iter_alive_of_u_ne_zero (z : SkywalkNat.State) {n i : Nat} (hi : i ≤ n)
    (h : (SkywalkNat.step^[n] z).u ≠ 0) : 0 < (SkywalkNat.step^[i] z).u := by
  by_contra h0
  have hz : (SkywalkNat.step^[i] z).u = 0 := by omega
  have hrew : n = (n - i) + i := by omega
  rw [hrew, Function.iterate_add_apply] at h
  exact h (iter_of_u_zero hz (n - i))

theorem linear_diophantine_card (C D N : Nat) (hC : 0 < C) (hD : 0 < D) (hc : C.Coprime D) :
    ((Finset.Ioo 0 N).filter (fun v => ∃ u > 0, C * u + D * v = N)).card ≤ N / (C * D) + 1 := by
  set S := (Finset.Ioo 0 N).filter (fun v => ∃ u > 0, C * u + D * v = N)
  by_cases hne : S.Nonempty
  · let v0 := S.min' hne
    have hv0_mem : v0 ∈ S := Finset.min'_mem S hne
    obtain ⟨u0, _, heq0⟩ := (Finset.mem_filter.mp hv0_mem).2
    have hinj : Set.InjOn (fun v => (v - v0) / C) (S : Set Nat) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ S := Finset.mem_coe.mp hv₁
      have hv₂' : v₂ ∈ S := Finset.mem_coe.mp hv₂
      have hle₁ : v0 ≤ v₁ := Finset.min'_le S v₁ hv₁'
      have hle₂ : v0 ≤ v₂ := Finset.min'_le S v₂ hv₂'
      obtain ⟨u₁, _, heq₁⟩ := (Finset.mem_filter.mp hv₁').2
      obtain ⟨u₂, _, heq₂⟩ := (Finset.mem_filter.mp hv₂').2
      have hdvd₁ : C ∣ (v₁ - v0) := by
        have hm : (v₁ - v0) * D = (u0 - u₁) * C := by
          have : D * v0 ≤ D * v₁ := Nat.mul_le_mul_left D hle₁
          have : C * u₁ ≤ C * u0 := by omega
          have : u₁ ≤ u0 := Nat.le_of_mul_le_mul_left this hC
          zify [hle₁, this] at heq0 heq₁ ⊢; linarith
        exact hc.dvd_of_dvd_mul_right ⟨u0 - u₁, by linarith⟩
      have hdvd₂ : C ∣ (v₂ - v0) := by
        have hm : (v₂ - v0) * D = (u0 - u₂) * C := by
          have : D * v0 ≤ D * v₂ := Nat.mul_le_mul_left D hle₂
          have : C * u₂ ≤ C * u0 := by omega
          have : u₂ ≤ u0 := Nat.le_of_mul_le_mul_left this hC
          zify [hle₂, this] at heq0 heq₂ ⊢; linarith
        exact hc.dvd_of_dvd_mul_right ⟨u0 - u₂, by linarith⟩
      have h1 : C * ((v₁ - v0) / C) = v₁ - v0 := Nat.mul_div_cancel' hdvd₁
      have h2 : C * ((v₂ - v0) / C) = v₂ - v0 := Nat.mul_div_cancel' hdvd₂
      dsimp only at heq; rw [heq] at h1; omega
    have hmap : Set.MapsTo (fun v => (v - v0) / C) (S : Set Nat) (Finset.range (N / (C * D) + 1) : Set Nat) := by
      intro v hv
      have hv' : v ∈ S := Finset.mem_coe.mp hv
      rw [Finset.mem_coe, Finset.mem_range]
      obtain ⟨u, hu, heq⟩ := (Finset.mem_filter.mp hv').2
      have hmul : (v - v0) / C * (C * D) < N := by
        have h1 : (v - v0) / C * C ≤ v - v0 := Nat.div_mul_le_self (v - v0) C
        have h2 : (v - v0) / C * (C * D) = (v - v0) / C * C * D := by ring
        rw [h2]
        have h3 : (v - v0) / C * C * D ≤ (v - v0) * D := Nat.mul_le_mul_right D h1
        have h4 : (v - v0) * D ≤ v * D := Nat.mul_le_mul_right D (Nat.sub_le v v0)
        have h5 : C * u ≥ 1 := Nat.mul_pos hC hu
        nlinarith
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos hC hD)).mpr hmul.le)
    have hc_le := Finset.card_le_card_of_injOn (fun v => (v - v0) / C) hmap hinj
    simpa only [Finset.card_range] using hc_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _


def pathsOf (alphabet : List StepKind) : Nat → List (List StepKind)
  | 0 => [[]]
  | n + 1 => alphabet.flatMap (fun k => (pathsOf alphabet n).map (k :: ·))

theorem mem_pathsOf {alphabet : List StepKind} {n : Nat} {γ : List StepKind} :
    γ ∈ pathsOf alphabet n ↔ γ.length = n ∧ ∀ k ∈ γ, k ∈ alphabet := by
  induction n generalizing γ with
  | zero =>
    simp only [pathsOf, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by cases h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    simp only [pathsOf, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨k, hk, γ', hγ', rfl⟩
      obtain ⟨hl, hm⟩ := ih.mp hγ'
      refine ⟨by simp [hl], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk
      · exact hm x hx
    · rintro ⟨hl, hm⟩
      cases γ with
      | nil => simp at hl
      | cons k γ' =>
        refine ⟨k, hm k List.mem_cons_self, γ', ih.mpr ⟨by simpa using hl, fun x hx => hm x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

theorem mem_pathsOf_all {n : Nat} {γ : List StepKind} (hl : γ.length = n) :
    γ ∈ pathsOf allKinds n :=
  mem_pathsOf.mpr ⟨hl, fun k _ => by cases k <;> decide⟩

theorem list_sum_flatMap_real {α β : Type} (xs : List α) (g : α → List β) (f : β → ℝ) :
    ((xs.flatMap g).map f).sum = (xs.map (fun x => ((g x).map f).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem list_sum_mul_left {α : Type} (xs : List α) (c : ℝ) (f : α → ℝ) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem list_sum_add_real {α : Type} (xs : List α) (f g : α → ℝ) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih]; ring

theorem pathsOf_allKinds_succ (n : Nat) (f : List StepKind → ℝ) :
    ((pathsOf allKinds (n + 1)).map f).sum =
      ((pathsOf allKinds n).map (fun γ => f (.E :: γ))).sum +
      (((pathsOf allKinds n).map (fun γ => f (.O0 :: γ))).sum +
       ((pathsOf allKinds n).map (fun γ => f (.O1 :: γ))).sum) := by
  rw [pathsOf, list_sum_flatMap_real]
  simp only [List.map_map, Function.comp_def]
  change (([StepKind.E, StepKind.O0, StepKind.O1] : List StepKind).map (fun k => ((pathsOf allKinds n).map (fun γ => f (k :: γ))).sum)).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem sum_pathsAll_F (Φ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ C D : ℝ, 0 < C → 0 < D → Φ (2 * C) D + Φ (2 * C) (C + D) + Φ (2 * D) (C + D) ≤ ρ * Φ C D)
    (n C D : Nat) (hC : 0 < C) (hD : 0 < D) :
    ((pathsOf allKinds n).map (fun γ => Φ (runF (C, D) γ).1 (runF (C, D) γ).2)).sum ≤
      Φ C D * ρ ^ n := by
  induction n generalizing C D with
  | zero => simp [pathsOf, runF]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runF_cons, stepF]
    have hE := ih (2 * C) D (by omega) hD
    have hO0 := ih (2 * C) (C + D) (by omega) (by omega)
    have hO1 := ih (2 * D) (C + D) (by omega) (by omega)
    have hc := hcontract (C : ℝ) (D : ℝ) (by exact_mod_cast hC) (by exact_mod_cast hD)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
        (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n +
         Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n) =
        (Φ (2 * (C : ℝ)) (D : ℝ) + Φ (2 * (C : ℝ)) ((C : ℝ) + (D : ℝ)) +
         Φ (2 * (D : ℝ)) ((C : ℝ) + (D : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Φ ((2 * C : Nat) : ℝ) (D : ℝ) * ρ ^ n +
              (Φ ((2 * C : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n +
               Φ ((2 * D : Nat) : ℝ) ((C + D : Nat) : ℝ) * ρ ^ n) :=
            add_le_add hE (add_le_add hO0 hO1)
      _ = _ := hsum
      _ ≤ (ρ * Φ C D) * ρ ^ n := hmul
      _ = Φ C D * ρ ^ (n + 1) := by rw [pow_succ']; ring

theorem sum_pathsAll_B (Ψ : ℝ → ℝ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcontract : ∀ u v : ℝ, 0 < u → 0 < v → Ψ (2 * u) v + Ψ (2 * u + v) v + Ψ v (2 * u + v) ≤ ρ * Ψ u v)
    (n u v : Nat) (hu : 0 < u) (hv : 0 < v) :
    ((pathsOf allKinds n).map (fun γ => Ψ (runBL (u, v) γ).1 (runBL (u, v) γ).2)).sum ≤
      Ψ u v * ρ ^ n := by
  induction n generalizing u v with
  | zero => simp [pathsOf, runBL]
  | succ n ih =>
    rw [pathsOf, list_sum_flatMap_real]
    simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.map_map, Function.comp_def, runBL, List.foldl_cons, stepB]
    have hE := ih (2 * u) v (by omega) hv
    have hO0 := ih (2 * u + v) v (by omega) hv
    have hO1 := ih v (2 * u + v) hv (by omega)
    have hc := hcontract (u : ℝ) (v : ℝ) (by exact_mod_cast hu) (by exact_mod_cast hv)
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ n)
    have hsum : Ψ ((2 * u : Nat) : ℝ) (v : ℝ) * ρ ^ n +
        (Ψ ((2 * u + v : Nat) : ℝ) (v : ℝ) * ρ ^ n +
         Ψ (v : ℝ) ((2 * u + v : Nat) : ℝ) * ρ ^ n) =
        (Ψ (2 * (u : ℝ)) (v : ℝ) + Ψ (2 * (u : ℝ) + (v : ℝ)) (v : ℝ) +
         Ψ (v : ℝ) (2 * (u : ℝ) + (v : ℝ))) * ρ ^ n := by push_cast; ring
    calc _ ≤ Ψ ((2 * u : Nat) : ℝ) (v : ℝ) * ρ ^ n +
              (Ψ ((2 * u + v : Nat) : ℝ) (v : ℝ) * ρ ^ n +
               Ψ (v : ℝ) ((2 * u + v : Nat) : ℝ) * ρ ^ n) := add_le_add hE (add_le_add hO0 hO1)
      _ = _ := hsum
      _ ≤ (ρ * Ψ u v) * ρ ^ n := hmul
      _ = Ψ u v * ρ ^ (n + 1) := by rw [pow_succ']; ring


namespace HPoly
def evalH : List Int → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: r, X, Y => (c : ℝ) * Y ^ r.length + X * evalH r X Y

def smulH (c : Int) (p : List Int) : List Int := p.map (c * ·)

def addH : List Int → List Int → List Int
  | a :: p, b :: q => (a + b) :: addH p q
  | p, [] => p
  | [], q => q

def zerosH (n : Nat) : List Int := List.replicate n 0

def mulH : List Int → List Int → List Int
  | [], q => zerosH (q.length - 1)
  | c :: r, q => addH (smulH c q ++ zerosH r.length) (0 :: mulH r q)

/-- `(b Y + a X) · s` -/
def mulLin (b a : Int) (s : List Int) : List Int := addH (smulH b s ++ [0]) (0 :: smulH a s)

/-- `(p(aX+bY, cX+dY), (cX+dY)^len p)` -/
def substAux (a b c d : Int) : List Int → List Int × List Int
  | [] => ([], [1])
  | c0 :: r =>
    let sp := substAux a b c d r
    (addH (smulH c0 sp.2) (mulLin b a sp.1), mulLin d c sp.2)

def substH (a b c d : Int) (p : List Int) : List Int := (substAux a b c d p).1

def powH (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => mulH p (powH p k)

theorem smulH_length (c : Int) (p : List Int) : (smulH c p).length = p.length := by simp [smulH]

theorem addH_length : ∀ (p q : List Int), p.length = q.length → (addH p q).length = p.length
  | [], [], _ => rfl
  | a :: p, b :: q, h => by simp [addH, addH_length p q (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem mulH_length : ∀ (p q : List Int), q ≠ [] → (mulH p q).length = p.length + q.length - 1
  | [], q, _ => by simp [mulH, zerosH]
  | c :: r, q, hq => by
    have ih := mulH_length r q hq
    have hq1 : 1 ≤ q.length := List.length_pos_iff.mpr hq
    rw [mulH, addH_length _ _ (by simp [smulH_length, zerosH, ih]; omega)]
    simp [smulH_length, zerosH]; omega

theorem mulLin_length (b a : Int) (s : List Int) : (mulLin b a s).length = s.length + 1 := by
  unfold mulLin; rw [addH_length _ _ (by simp [smulH_length])]; simp [smulH_length]

theorem substAux_length (a b c d : Int) : ∀ p : List Int,
    (substAux a b c d p).1.length = p.length ∧ (substAux a b c d p).2.length = p.length + 1
  | [] => by simp [substAux]
  | c0 :: r => by
    obtain ⟨h1, h2⟩ := substAux_length a b c d r
    simp only [substAux, List.length_cons]
    refine ⟨?_, by rw [mulLin_length, h2]⟩
    rw [addH_length _ _ (by rw [smulH_length, mulLin_length, h1, h2]), smulH_length, h2]

theorem evalH_smulH (c : Int) (p : List Int) (X Y : ℝ) : evalH (smulH c p) X Y = c * evalH p X Y := by
  induction p with
  | nil => simp [smulH, evalH]
  | cons a r ih =>
    simp only [smulH, List.map_cons, evalH, List.length_map] at ih ⊢
    rw [ih]; push_cast; ring

theorem evalH_addH : ∀ (p q : List Int), p.length = q.length → ∀ X Y : ℝ,
    evalH (addH p q) X Y = evalH p X Y + evalH q X Y
  | [], [], _, X, Y => by simp [addH, evalH]
  | a :: p, b :: q, h, X, Y => by
    have hl : p.length = q.length := by simpa using h
    simp only [addH, evalH, addH_length p q hl, evalH_addH p q hl X Y]
    rw [hl]; push_cast; ring
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

theorem evalH_zeros (n : Nat) (X Y : ℝ) : evalH (zerosH n) X Y = 0 := by
  induction n with
  | zero => simp [zerosH, evalH]
  | succ n ih => simp only [zerosH, List.replicate_succ, evalH] at ih ⊢; rw [ih]; simp

theorem evalH_append_zeros (p : List Int) (n : Nat) (X Y : ℝ) :
    evalH (p ++ zerosH n) X Y = Y ^ n * evalH p X Y := by
  induction p with
  | nil => simp [evalH_zeros, evalH]
  | cons a r ih =>
    simp only [List.cons_append, evalH, List.length_append, ih]
    simp [zerosH]; ring

theorem evalH_mulH : ∀ (p q : List Int), q ≠ [] → ∀ X Y : ℝ,
    evalH (mulH p q) X Y = evalH p X Y * evalH q X Y
  | [], q, _, X, Y => by simp [mulH, evalH_zeros, evalH]
  | c :: r, q, hq, X, Y => by
    have ih := evalH_mulH r q hq X Y
    have hq1 : 1 ≤ q.length := List.length_pos_iff.mpr hq
    rw [mulH, evalH_addH _ _ (by simp [smulH_length, zerosH, mulH_length r q hq]; omega)]
    rw [evalH_append_zeros, evalH_smulH]
    simp only [evalH, ih]; push_cast; ring

theorem evalH_mulLin (b a : Int) (s : List Int) (X Y : ℝ) :
    evalH (mulLin b a s) X Y = (b * Y + a * X) * evalH s X Y := by
  unfold mulLin
  rw [evalH_addH _ _ (by simp [smulH_length])]
  have h1 : smulH b s ++ [0] = smulH b s ++ zerosH 1 := rfl
  rw [h1, evalH_append_zeros, evalH_smulH]
  simp only [evalH, evalH_smulH]; push_cast; ring

theorem evalH_substAux (a b c d : Int) (X Y : ℝ) : ∀ p : List Int,
    evalH (substAux a b c d p).1 X Y = evalH p (a * X + b * Y) (c * X + d * Y) ∧
    evalH (substAux a b c d p).2 X Y = (c * X + d * Y) ^ p.length
  | [] => by simp [substAux, evalH]
  | c0 :: r => by
    obtain ⟨h1, h2⟩ := evalH_substAux a b c d X Y r
    obtain ⟨l1, l2⟩ := substAux_length a b c d r
    simp only [substAux]
    refine ⟨?_, ?_⟩
    · rw [evalH_addH _ _ (by rw [smulH_length, mulLin_length, l1, l2]), evalH_smulH, evalH_mulLin, h1, h2]
      simp only [evalH]; ring
    · rw [evalH_mulLin, h2]; simp only [List.length_cons]; ring

theorem evalH_substH (a b c d : Int) (p : List Int) (X Y : ℝ) :
    evalH (substH a b c d p) X Y = evalH p (a * X + b * Y) (c * X + d * Y) :=
  (evalH_substAux a b c d X Y p).1


def lastIsInf : List (Nat × Nat) → Bool
  | [] => false
  | [(p, q)] => decide (0 < p) && decide (q = 0)
  | _ :: r => lastIsInf r





def pairsOf : List (Nat × Nat) → List ((Nat × Nat) × (Nat × Nat))
  | a :: b :: r => (a, b) :: pairsOf (b :: r)
  | _ => []




end HPoly

namespace HPoly
theorem powH_ne (p : List Int) (hp : p ≠ []) : ∀ k, powH p k ≠ []
  | 0 => by simp [powH]
  | k + 1 => by
    have ih := powH_ne p hp k
    rw [powH, ← List.length_pos_iff, mulH_length _ _ ih]
    have := List.length_pos_iff.mpr hp; have := List.length_pos_iff.mpr ih; omega

theorem powH_length (p : List Int) (hp : p ≠ []) : ∀ k, (powH p k).length = k * (p.length - 1) + 1
  | 0 => by simp [powH]
  | k + 1 => by
    rw [powH, mulH_length _ _ (powH_ne p hp k), powH_length p hp k]
    have := List.length_pos_iff.mpr hp
    rw [Nat.succ_mul]; omega

theorem evalH_powH (p : List Int) (hp : p ≠ []) (X Y : ℝ) : ∀ k, evalH (powH p k) X Y = (evalH p X Y) ^ k
  | 0 => by simp [powH, evalH]
  | k + 1 => by rw [powH, evalH_mulH _ _ (powH_ne p hp k), evalH_powH p hp X Y k, pow_succ']

theorem substH_length (a b c d : Int) (p : List Int) : (substH a b c d p).length = p.length :=
  (substAux_length a b c d p).1


end HPoly

namespace HPoly
def evalN : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | c :: r, X, Y => c * Y ^ r.length + X * evalN r X Y

def digitsN (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % 2 ^ B) :: digitsN B k (n / 2 ^ B)

def geList : List Nat → List Nat → Bool
  | a :: p, b :: q => decide (b ≤ a) && geList p q
  | [], [] => true
  | _, _ => false

theorem evalN_cast : ∀ (p : List Nat) (X Y : Nat), ((evalN p X Y : Nat) : ℝ) = evalH (p.map Int.ofNat) X Y
  | [], _, _ => by simp [evalN, evalH]
  | c :: r, X, Y => by
    have ih := evalN_cast r X Y
    simp only [evalN, evalH, List.map_cons, List.length_map, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ih]
    simp


theorem digitsN_eval (B : Nat) : ∀ g : List Nat, (∀ x ∈ g, x < 2 ^ B) → digitsN B g.length (evalN g (2 ^ B) 1) = g
  | [], _ => by simp [digitsN]
  | c :: r, h => by
    have hc : c < 2 ^ B := h c (by simp)
    have ih := digitsN_eval B r (fun x hx => h x (by simp [hx]))
    have hpos : 0 < 2 ^ B := Nat.two_pow_pos B
    simp only [List.length_cons, digitsN, evalN, one_pow, mul_one]
    have h1 : (c + 2 ^ B * evalN r (2 ^ B) 1) % 2 ^ B = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have h2 : (c + 2 ^ B * evalN r (2 ^ B) 1) / 2 ^ B = evalN r (2 ^ B) 1 := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc, zero_add]
    rw [h1, h2, ih]

theorem le_evalN_one : ∀ (g : List Nat), ∀ x ∈ g, x ≤ evalN g 1 1
  | [], x, hx => by simp at hx
  | c :: r, x, hx => by
    simp only [evalN, one_pow, mul_one, one_mul]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := le_evalN_one r x hx; omega

theorem geList_sound : ∀ (p q : List Nat), geList p q = true → p.length = q.length ∧ ∀ i, q.getD i 0 ≤ p.getD i 0
  | a :: p, b :: q, h => by
    simp only [geList, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := geList_sound p q h.2
    refine ⟨by simp [h1], fun i => ?_⟩
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using h2 i
  | [], [], _ => ⟨rfl, fun _ => by simp⟩
  | [], _ :: _, h => by simp [geList] at h
  | _ :: _, [], h => by simp [geList] at h

/-- `evalH` of Int lists is monotone in coefficients on the closed quadrant. -/
theorem evalH_mono : ∀ (p q : List Int), p.length = q.length → (∀ i, q.getD i 0 ≤ p.getD i 0) →
    ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → evalH q X Y ≤ evalH p X Y
  | [], [], _, _, _, _, _, _ => le_rfl
  | a :: p, b :: q, hl, h, X, Y, hX, hY => by
    have hl' : p.length = q.length := by simpa using hl
    have ih := evalH_mono p q hl' (fun i => by simpa using h (i + 1)) X Y hX hY
    have h0 : (b : ℝ) ≤ a := by exact_mod_cast (by simpa using h 0)
    simp only [evalH, hl']
    have := mul_le_mul_of_nonneg_right h0 (pow_nonneg hY q.length)
    have := mul_le_mul_of_nonneg_left ih hX
    linarith
  | [], _ :: _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _, _ => by simp at hl


theorem smulH_nonneg (c : Int) (hc : 0 ≤ c) (p : List Int) (hp : ∀ x ∈ p, 0 ≤ x) : ∀ x ∈ smulH c p, 0 ≤ x := by
  intro x hx; simp only [smulH, List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact mul_nonneg hc (hp y hy)

theorem addH_nonneg : ∀ (p q : List Int), (∀ x ∈ p, 0 ≤ x) → (∀ x ∈ q, 0 ≤ x) → ∀ x ∈ addH p q, 0 ≤ x
  | a :: p, b :: q, hp, hq => by
    intro x hx
    simp only [addH, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact add_nonneg (hp a (by simp)) (hq b (by simp))
    · exact addH_nonneg p q (fun y hy => hp y (by simp [hy])) (fun y hy => hq y (by simp [hy])) x hx
  | [], [], _, _ => by intro x hx; simp [addH] at hx
  | [], b :: q, _, hq => by intro x hx; simp only [addH] at hx; exact hq x hx
  | _ :: _, [], hp, _ => by intro x hx; simp only [addH] at hx; exact hp x hx

theorem mulLin_nonneg (b a : Int) (hb : 0 ≤ b) (ha : 0 ≤ a) (s : List Int) (hs : ∀ x ∈ s, 0 ≤ x) :
    ∀ x ∈ mulLin b a s, 0 ≤ x := by
  unfold mulLin
  apply addH_nonneg
  · intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact smulH_nonneg b hb s hs x hx
    · simp at hx; omega
  · intro x hx; rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact smulH_nonneg a ha s hs x hx

theorem substAux_nonneg (a b c d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∀ p : List Int, (∀ x ∈ p, 0 ≤ x) → (∀ x ∈ (substAux a b c d p).1, 0 ≤ x) ∧ (∀ x ∈ (substAux a b c d p).2, 0 ≤ x)
  | [], _ => by simp [substAux]
  | c0 :: r, hp => by
    obtain ⟨h1, h2⟩ := substAux_nonneg a b c d ha hb hc hd r (fun x hx => hp x (by simp [hx]))
    simp only [substAux]
    exact ⟨addH_nonneg _ _ (smulH_nonneg c0 (hp c0 (by simp)) _ h2) (mulLin_nonneg b a hb ha _ h1),
      mulLin_nonneg d c hd hc _ h2⟩

theorem evalH_toNat : ∀ (G : List Int), (∀ x ∈ G, 0 ≤ x) → ∀ X Y : Nat,
    ((evalN (G.map Int.toNat) X Y : Nat) : ℝ) = evalH G X Y
  | [], _, _, _ => by simp [evalN, evalH]
  | g :: r, h, X, Y => by
    have ih := evalH_toNat r (fun x hx => h x (by simp [hx])) X Y
    have hg : ((g.toNat : Nat) : ℝ) = (g : ℝ) := by
      have := Int.toNat_of_nonneg (h g (by simp)); exact_mod_cast this
    simp only [List.map_cons, evalN, evalH, List.length_map, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ih, hg]

theorem getD_toNat : ∀ (G : List Int), (∀ x ∈ G, 0 ≤ x) → ∀ i, (((G.map Int.toNat).getD i 0 : Nat) : Int) = G.getD i 0
  | [], _, _ => by simp
  | g :: r, h, 0 => by simpa using Int.toNat_of_nonneg (h g (by simp))
  | g :: r, h, i + 1 => by simpa using getD_toNat r (fun x hx => h x (by simp [hx])) i











theorem ne_nil_iff' (p : List Int) : p ≠ [] ↔ 0 < p.length := by
  rw [List.length_pos_iff]


structure Fac where
  p : List Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  k : Nat

def Fac.evN (f : Fac) (X Y : Nat) : Nat := evalN f.p (f.a * X + f.b * Y) (f.c * X + f.d * Y) ^ f.k
def Fac.evR (f : Fac) (x y : ℝ) : ℝ := evalH (f.p.map Int.ofNat) (f.a * x + f.b * y) (f.c * x + f.d * y) ^ f.k
def Fac.spec (f : Fac) : List Int := powH (substH f.a f.b f.c f.d (f.p.map Int.ofNat)) f.k
def Fac.deg (f : Fac) : Nat := f.k * (f.p.length - 1)

def prodEvN (fs : List Fac) (X Y : Nat) : Nat := (fs.map (fun f => f.evN X Y)).prod
def prodEvR (fs : List Fac) (x y : ℝ) : ℝ := (fs.map (fun f => f.evR x y)).prod
def prodSpec : List Fac → List Int
  | [] => [1]
  | f :: fs => mulH f.spec (prodSpec fs)
def prodDeg (fs : List Fac) : Nat := (fs.map Fac.deg).sum

/-- a factored polynomial: list of (scalar, factors), all terms of degree `N` -/
abbrev FPoly := List (Nat × List Fac)

def fEvN (F : FPoly) (X Y : Nat) : Nat := (F.map (fun t => t.1 * prodEvN t.2 X Y)).sum
def fEvR (F : FPoly) (x y : ℝ) : ℝ := (F.map (fun t => (t.1 : ℝ) * prodEvR t.2 x y)).sum
def fSpec (N : Nat) : FPoly → List Int
  | [] => zerosH (N + 1)
  | t :: ts => addH (smulH t.1 (prodSpec t.2)) (fSpec N ts)
def fDegOK (N : Nat) (F : FPoly) : Bool :=
  F.all (fun t => decide (prodDeg t.2 = N) && t.2.all (fun f => decide (f.p ≠ [])))


theorem Fac.spec_length (f : Fac) (h : f.p ≠ []) : f.spec.length = f.deg + 1 := by
  unfold Fac.spec Fac.deg
  rw [powH_length _ (by rw [ne_nil_iff', substH_length]; simp; exact List.length_pos_iff.mpr h), substH_length]
  simp

theorem Fac.spec_eval (f : Fac) (h : f.p ≠ []) (x y : ℝ) : evalH f.spec x y = f.evR x y := by
  unfold Fac.spec Fac.evR
  rw [evalH_powH _ (by rw [ne_nil_iff', substH_length]; simp; exact List.length_pos_iff.mpr h), evalH_substH]
  push_cast; ring_nf

theorem prodSpec_facts : ∀ (fs : List Fac), (∀ f ∈ fs, f.p ≠ []) →
    prodSpec fs ≠ [] ∧ (prodSpec fs).length = prodDeg fs + 1 ∧ ∀ x y : ℝ, evalH (prodSpec fs) x y = prodEvR fs x y
  | [], _ => by simp [prodSpec, prodDeg, prodEvR, evalH]
  | f :: fs, h => by
    obtain ⟨h1, h2, h3⟩ := prodSpec_facts fs (fun g hg => h g (by simp [hg]))
    have hf : f.p ≠ [] := h f (by simp)
    refine ⟨?_, ?_, fun x y => ?_⟩
    · rw [prodSpec, ne_nil_iff', mulH_length _ _ h1, Fac.spec_length f hf, h2]; omega
    · rw [prodSpec, mulH_length _ _ h1, Fac.spec_length f hf, h2]; simp [prodDeg]; omega
    · rw [prodSpec, evalH_mulH _ _ h1, Fac.spec_eval f hf, h3]; simp [prodEvR]

theorem fSpec_facts (N : Nat) : ∀ (F : FPoly), fDegOK N F = true →
    (fSpec N F).length = N + 1 ∧ ∀ x y : ℝ, evalH (fSpec N F) x y = fEvR F x y
  | [], _ => ⟨by simp [fSpec, zerosH], fun x y => by simp only [fSpec, fEvR, List.map_nil, List.sum_nil]; exact evalH_zeros _ x y⟩
  | t :: ts, h => by
    simp only [fDegOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hdeg, hne⟩, hrest⟩ := h
    have hne' : ∀ f ∈ t.2, f.p ≠ [] := fun f hf => by simpa using hne f hf
    obtain ⟨p1, p2, p3⟩ := prodSpec_facts t.2 hne'
    obtain ⟨r1, r2⟩ := fSpec_facts N ts (by simpa [fDegOK, List.all_eq_true] using hrest)
    have hl : (smulH t.1 (prodSpec t.2)).length = (fSpec N ts).length := by rw [smulH_length, p2, hdeg, r1]
    refine ⟨by rw [fSpec, addH_length _ _ hl, smulH_length, p2, hdeg], fun x y => ?_⟩
    rw [fSpec, evalH_addH _ _ hl, evalH_smulH, p3, r2]; simp [fEvR]


theorem zerosH_nonneg (n : Nat) : ∀ x ∈ zerosH n, 0 ≤ x := by
  intro x hx; simp [zerosH, List.mem_replicate] at hx; omega

theorem mulH_nonneg : ∀ (p q : List Int), (∀ x ∈ p, 0 ≤ x) → (∀ x ∈ q, 0 ≤ x) → ∀ x ∈ mulH p q, 0 ≤ x
  | [], q, _, _ => by rw [mulH]; exact zerosH_nonneg _
  | c :: r, q, hp, hq => by
    rw [mulH]
    apply addH_nonneg
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact smulH_nonneg c (hp c (by simp)) q hq x hx
      · exact zerosH_nonneg _ x hx
    · intro x hx; rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact mulH_nonneg r q (fun y hy => hp y (by simp [hy])) hq x hx

theorem powH_nonneg (p : List Int) (hp : ∀ x ∈ p, 0 ≤ x) : ∀ k, ∀ x ∈ powH p k, 0 ≤ x
  | 0 => by simp [powH]
  | k + 1 => by rw [powH]; exact mulH_nonneg _ _ hp (powH_nonneg p hp k)

theorem Fac.spec_nonneg (f : Fac) : ∀ x ∈ f.spec, 0 ≤ x := by
  unfold Fac.spec
  apply powH_nonneg
  exact (substAux_nonneg f.a f.b f.c f.d (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) _ (fun x hx => by
      simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; exact Int.natCast_nonneg y)).1

theorem prodSpec_nonneg : ∀ (fs : List Fac), ∀ x ∈ prodSpec fs, 0 ≤ x
  | [] => by simp [prodSpec]
  | f :: fs => by rw [prodSpec]; exact mulH_nonneg _ _ f.spec_nonneg (prodSpec_nonneg fs)

theorem fSpec_nonneg (N : Nat) : ∀ (F : FPoly), ∀ x ∈ fSpec N F, 0 ≤ x
  | [] => by rw [fSpec]; exact zerosH_nonneg _
  | t :: ts => by
    rw [fSpec]
    exact addH_nonneg _ _ (smulH_nonneg _ (Int.natCast_nonneg _) _ (prodSpec_nonneg _)) (fSpec_nonneg N ts)

theorem Fac.evN_cast (f : Fac) (X Y : Nat) : ((f.evN X Y : Nat) : ℝ) = f.evR X Y := by
  unfold Fac.evN Fac.evR
  push_cast [evalN_cast]
  rfl

theorem fEvN_cast (F : FPoly) (X Y : Nat) : ((fEvN F X Y : Nat) : ℝ) = fEvR F X Y := by
  unfold fEvN fEvR prodEvN prodEvR
  push_cast [List.map_map]
  congr 1; apply List.map_congr_left; intro t _
  simp only [Function.comp_def, Nat.cast_mul, Nat.cast_list_prod, List.map_map, Fac.evN_cast]

/-- substituted spec of a factored polynomial, with Nat evaluation identity -/
theorem fSpec_subst_facts (N : Nat) (F : FPoly) (hF : fDegOK N F = true) (a b c d : Nat) :
    let G := substH a b c d (fSpec N F)
    (∀ x ∈ G, 0 ≤ x) ∧ G.length = N + 1 ∧
    (∀ X Y : Nat, evalN (G.map Int.toNat) X Y = fEvN F (a * X + b * Y) (c * X + d * Y)) := by
  intro G
  obtain ⟨hl, hev⟩ := fSpec_facts N F hF
  have hnn : ∀ x ∈ G, 0 ≤ x := (substAux_nonneg a b c d (Int.natCast_nonneg a) (Int.natCast_nonneg b)
    (Int.natCast_nonneg c) (Int.natCast_nonneg d) _ (fSpec_nonneg N F)).1
  refine ⟨hnn, by simp [G, substH_length, hl], fun X Y => ?_⟩
  have h1 := evalH_toNat G hnn X Y
  have h3 := evalH_substH (a : Int) b c d (fSpec N F) (X : ℝ) Y
  have h4 := fEvN_cast F (a * X + b * Y) (c * X + d * Y)
  have : ((evalN (G.map Int.toNat) X Y : Nat) : ℝ) = ((fEvN F (a * X + b * Y) (c * X + d * Y) : Nat) : ℝ) := by
    rw [h1, h4]; simp only [G] at h3 ⊢; rw [h3, hev]; push_cast; ring_nf
  exact_mod_cast this

def pieceOKF (A Bf : FPoly) (N B : Nat) (pq : (Nat × Nat) × (Nat × Nat)) : Bool :=
  decide (pq.1.1 * pq.2.2 < pq.2.1 * pq.1.2) && fDegOK N A && fDegOK N Bf &&
  decide (fEvN A (pq.2.1 + pq.1.1) (pq.2.2 + pq.1.2) < 2 ^ B) &&
  decide (fEvN Bf (pq.2.1 + pq.1.1) (pq.2.2 + pq.1.2) < 2 ^ B) &&
  geList (digitsN B (N + 1) (fEvN A (pq.2.1 * 2 ^ B + pq.1.1) (pq.2.2 * 2 ^ B + pq.1.2)))
         (digitsN B (N + 1) (fEvN Bf (pq.2.1 * 2 ^ B + pq.1.1) (pq.2.2 * 2 ^ B + pq.1.2)))

theorem pieceOKF_sound (A Bf : FPoly) (N B p1 q1 p2 q2 : Nat)
    (h : pieceOKF A Bf N B ((p1, q1), (p2, q2)) = true) (S T : ℝ) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    fEvR Bf (p2 * S + p1 * T) (q2 * S + q1 * T) ≤ fEvR A (p2 * S + p1 * T) (q2 * S + q1 * T) := by
  simp only [pieceOKF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_hdet, hA⟩, hB⟩, hbP⟩, hbN⟩, hge⟩ := h
  obtain ⟨nP, lP, eP⟩ := fSpec_subst_facts N A hA p2 p1 q2 q1
  obtain ⟨nN, lN, eN⟩ := fSpec_subst_facts N Bf hB p2 p1 q2 q1
  set GP := substH p2 p1 q2 q1 (fSpec N A)
  set GN := substH p2 p1 q2 q1 (fSpec N Bf)
  have hsmall : ∀ (G : List Int) (F : FPoly), (∀ x ∈ G, 0 ≤ x) → G.length = N + 1 →
      (∀ X Y : Nat, evalN (G.map Int.toNat) X Y = fEvN F (p2 * X + p1 * Y) (q2 * X + q1 * Y)) →
      fEvN F (p2 + p1) (q2 + q1) < 2 ^ B →
      digitsN B (N + 1) (fEvN F (p2 * 2 ^ B + p1) (q2 * 2 ^ B + q1)) = G.map Int.toNat := by
    intro G F _ hl hev hb
    have h1 := hev (2 ^ B) 1; simp only [mul_one] at h1
    have h2 := hev 1 1; simp only [mul_one] at h2
    rw [← h1, ← hl, ← List.length_map (f := Int.toNat)]
    apply digitsN_eval
    intro x hx
    exact lt_of_le_of_lt (le_evalN_one _ x hx) (h2 ▸ hb)
  have dP := hsmall GP A nP lP eP hbP
  have dN := hsmall GN Bf nN lN eN hbN
  rw [dP, dN] at hge
  obtain ⟨hl2, hcmp⟩ := geList_sound _ _ hge
  have hmono := evalH_mono GP GN (by simpa using hl2) (fun i => by
      have this : (((GN.map Int.toNat).getD i 0 : Nat) : Int) ≤ (((GP.map Int.toNat).getD i 0 : Nat) : Int) := by
        exact_mod_cast hcmp i
      rw [getD_toNat GP nP i, getD_toNat GN nN i] at this
      exact this) S T hS hT
  have e1 := evalH_substH (p2 : Int) p1 q2 q1 (fSpec N A) S T
  have e2 := evalH_substH (p2 : Int) p1 q2 q1 (fSpec N Bf) S T
  rw [(fSpec_facts N A hA).2] at e1
  rw [(fSpec_facts N Bf hB).2] at e2
  push_cast at e1 e2
  rw [← e1, ← e2]; exact hmono

def checkPiecesF (A Bf : FPoly) (N B : Nat) (bp : List (Nat × Nat)) : Bool := (pairsOf bp).all (pieceOKF A Bf N B)

theorem checkPiecesF_sound (A Bf : FPoly) (N B : Nat) : ∀ (bp : List (Nat × Nat)) (p1 q1 : Nat),
    checkPiecesF A Bf N B ((p1, q1) :: bp) = true → lastIsInf ((p1, q1) :: bp) = true →
    ∀ X Y : ℝ, 0 < X → 0 < Y → (p1 : ℝ) * Y ≤ q1 * X → fEvR Bf X Y ≤ fEvR A X Y
  | [], p1, q1, _, hl, X, Y, hX, hY, hlo => by
    simp only [lastIsInf, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨hp, hq⟩ := hl
    subst hq
    have : (0 : ℝ) < p1 * Y := mul_pos (by exact_mod_cast hp) hY
    simp at hlo; linarith
  | (p2, q2) :: rest, p1, q1, hc, hl, X, Y, hX, hY, hlo => by
    simp only [checkPiecesF, pairsOf, List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨hpc, hrest⟩ := hc
    have hl' : lastIsInf ((p2, q2) :: rest) = true := by simpa [lastIsInf] using hl
    have hdet : p1 * q2 < p2 * q1 := by
      simp only [pieceOKF, Bool.and_eq_true, decide_eq_true_eq] at hpc; exact hpc.1.1.1.1.1
    by_cases hin : (q2 : ℝ) * X ≤ p2 * Y
    · have hdetR : (0 : ℝ) < (p2 : ℝ) * q1 - p1 * q2 := by
        have : ((p1 * q2 : Nat) : ℝ) < ((p2 * q1 : Nat) : ℝ) := by exact_mod_cast hdet
        push_cast at this; linarith
      set dt := (p2 : ℝ) * q1 - p1 * q2
      set S := ((q1 : ℝ) * X - p1 * Y) / dt
      set T := ((p2 : ℝ) * Y - q2 * X) / dt
      have hS : 0 ≤ S := div_nonneg (by linarith) hdetR.le
      have hT : 0 ≤ T := div_nonneg (by linarith) hdetR.le
      have hXe : X = (p2 : ℝ) * S + p1 * T := by simp only [S, T]; field_simp; ring
      have hYe : Y = (q2 : ℝ) * S + q1 * T := by simp only [S, T]; field_simp; ring
      rw [hXe, hYe]
      exact pieceOKF_sound A Bf N B p1 q1 p2 q2 hpc S T hS hT
    · exact checkPiecesF_sound A Bf N B rest p2 q2 (by simpa [checkPiecesF] using hrest) hl' X Y hX hY
        (by push_neg at hin; linarith)

theorem le_of_piecesF (A Bf : FPoly) (N B : Nat) (bp : List (Nat × Nat)) (q0 : Nat)
    (hc : checkPiecesF A Bf N B ((0, q0) :: bp) = true) (hli : lastIsInf ((0, q0) :: bp) = true)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : fEvR Bf X Y ≤ fEvR A X Y :=
  checkPiecesF_sound A Bf N B bp 0 q0 hc hli X Y hX hY (by simp; positivity)



end HPoly

namespace HPoly
/-- Composition of every factor of a factor list with the linear substitution `(x, y) ↦ (a x + b y, c x + d y)`. -/
def substFacs (a b c d : Nat) (fs : List Fac) : List Fac :=
  fs.map (fun f => ⟨f.p, f.a * a + f.b * c, f.a * b + f.b * d, f.c * a + f.d * c, f.c * b + f.d * d, f.k⟩)

theorem prodEvR_substFacs (a b c d : Nat) (fs : List Fac) (x y : ℝ) :
    prodEvR (substFacs a b c d fs) x y = prodEvR fs (a * x + b * y) (c * x + d * y) := by
  induction fs with
  | nil => simp [substFacs, prodEvR]
  | cons f fs ih =>
    simp only [substFacs, List.map_cons, prodEvR, List.prod_cons] at ih ⊢
    rw [ih]; congr 1; simp only [Fac.evR]; push_cast; ring_nf

theorem prodEvR_append (fs gs : List Fac) (x y : ℝ) : prodEvR (fs ++ gs) x y = prodEvR fs x y * prodEvR gs x y := by
  simp [prodEvR, List.map_append, List.prod_append]

/-- The 32 linear factors `(2^a u + v)`, `(u + 2^a v)`, `a = 1 … 16`, of the geometric-pole denominator. -/
def dB6r : List Fac := [⟨[1, 2], 1, 0, 0, 1, 1⟩, ⟨[1, 4], 1, 0, 0, 1, 1⟩, ⟨[1, 8], 1, 0, 0, 1, 1⟩, ⟨[1, 16], 1, 0, 0, 1, 1⟩, ⟨[1, 32], 1, 0, 0, 1, 1⟩, ⟨[1, 64], 1, 0, 0, 1, 1⟩, ⟨[1, 128], 1, 0, 0, 1, 1⟩, ⟨[1, 256], 1, 0, 0, 1, 1⟩, ⟨[1, 512], 1, 0, 0, 1, 1⟩, ⟨[1, 1024], 1, 0, 0, 1, 1⟩, ⟨[1, 2048], 1, 0, 0, 1, 1⟩, ⟨[1, 4096], 1, 0, 0, 1, 1⟩, ⟨[1, 8192], 1, 0, 0, 1, 1⟩, ⟨[1, 16384], 1, 0, 0, 1, 1⟩, ⟨[1, 32768], 1, 0, 0, 1, 1⟩, ⟨[1, 65536], 1, 0, 0, 1, 1⟩, ⟨[2, 1], 1, 0, 0, 1, 1⟩, ⟨[4, 1], 1, 0, 0, 1, 1⟩, ⟨[8, 1], 1, 0, 0, 1, 1⟩, ⟨[16, 1], 1, 0, 0, 1, 1⟩, ⟨[32, 1], 1, 0, 0, 1, 1⟩, ⟨[64, 1], 1, 0, 0, 1, 1⟩, ⟨[128, 1], 1, 0, 0, 1, 1⟩, ⟨[256, 1], 1, 0, 0, 1, 1⟩, ⟨[512, 1], 1, 0, 0, 1, 1⟩, ⟨[1024, 1], 1, 0, 0, 1, 1⟩, ⟨[2048, 1], 1, 0, 0, 1, 1⟩, ⟨[4096, 1], 1, 0, 0, 1, 1⟩, ⟨[8192, 1], 1, 0, 0, 1, 1⟩, ⟨[16384, 1], 1, 0, 0, 1, 1⟩, ⟨[32768, 1], 1, 0, 0, 1, 1⟩, ⟨[65536, 1], 1, 0, 0, 1, 1⟩]
end HPoly

/-- Geometric-pole denominator `∏_{a=1}^{16} (2^a u + v)(u + 2^a v)`. -/
def DR_B6 (u v : ℝ) : ℝ := HPoly.prodEvR HPoly.dB6r u v

theorem HPoly.prodEvR_dB6r (x y : ℝ) : HPoly.prodEvR HPoly.dB6r x y = DR_B6 x y := rfl

set_option maxRecDepth 100000 in
theorem DR_B6_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < DR_B6 u v := by
  simp only [DR_B6, HPoly.dB6r, HPoly.prodEvR, HPoly.Fac.evR, HPoly.evalH, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.length_cons, List.length_nil, Int.ofNat_eq_natCast, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_zero]
  positivity




def Q_F (C D : ℝ) : ℝ := D ^ 2 + 10 * C * D + C ^ 2
def Q_B (u v : ℝ) : ℝ := v ^ 2 + 20 * u * v + 2 * u ^ 2

namespace HPoly
theorem evalH_qFn3 (X Y : ℝ) : evalH [1, 10, 1] X Y = Q_F X Y := by simp [evalH]; unfold Q_F; ring
theorem evalH_g21 (X Y : ℝ) : evalH [1, 2] X Y = 2 * X + Y := by simp [evalH]; ring
theorem evalH_g31 (X Y : ℝ) : evalH [1, 3] X Y = 3 * X + Y := by simp [evalH]; ring
theorem evalH_g13 (X Y : ℝ) : evalH [3, 1] X Y = X + 3 * Y := by simp [evalH]; ring
theorem evalH_g11 (X Y : ℝ) : evalH [1, 1] X Y = X + Y := by simp [evalH]; ring
theorem evalH_gdd (X Y : ℝ) : evalH [1, 0, 0] X Y = Y ^ 2 := by simp [evalH]
theorem evalH_gcc (X Y : ℝ) : evalH [0, 0, 1] X Y = X ^ 2 := by simp [evalH]; ring

end HPoly

def powHalf (x : ℝ) (n : Nat) : ℝ :=
  if n % 2 = 0 then x ^ (n / 2) else x ^ (n / 2) * Real.sqrt x

def powHalfHi (n : Nat) : ℝ :=
  if n % 2 = 0 then (2 : ℝ) ^ (n / 2) else (14143 / 10000 : ℝ) * (2 : ℝ) ^ (n / 2)

namespace HPoly
theorem evalH_b21 (X Y : ℝ) : evalH [1, 2] X Y = 2 * X + Y := by simp [evalH]; ring
theorem evalH_b11 (X Y : ℝ) : evalH [1, 1] X Y = X + Y := by simp [evalH]; ring
theorem evalH_qBn (X Y : ℝ) : evalH [1, 20, 2] X Y = Q_B X Y := by simp [evalH]; unfold Q_B; ring


end HPoly

structure FwdSpec where
  twoA : Nat
  htwoA : 6 ≤ twoA
  phi : ℝ → ℝ → ℝ
  rho : ℝ
  rhoEO : ℝ
  hrho_nn : 0 ≤ rho
  hrhoEO_nn : 0 ≤ rhoEO
  hpos : ∀ C D : ℝ, 0 < C → 0 < D → 0 < phi C D
  hcontract : ∀ C D : ℝ, 0 < C → 0 < D → phi (2 * C) D + phi (2 * C) (C + D) + phi (2 * D) (C + D) ≤ rho * phi C D
  heo0 : ∀ C D : ℝ, 0 < D → D ≤ C → phi (2 * C) D + phi (2 * C) (C + D) ≤ rhoEO * phi C D
  hinv : ∀ C D M Mq : ℝ, 0 < C → 0 < D → 0 < M → 0 < Mq → C * D ≤ M → M ^ (twoA - 4) ≤ Mq ^ 4 →
    1 / (C * D) ≤ (Mq / 2) * phi C D

structure BackSpec where
  fwd : FwdSpec
  psiB : ℝ → ℝ → ℝ
  rhoB : ℝ
  qL : ℝ
  K : ℝ
  hrhoB_nn : 0 ≤ rhoB
  hqL_pos : 0 < qL
  hqL_lt1 : qL < 1
  hrhoB_lt_qL : rhoB < qL
  hK_pos : 0 < K
  hpsi_pos : ∀ u v : ℝ, 0 < u → 0 < v → 0 < psiB u v
  hpsi_contract : ∀ u v : ℝ, 0 < u → 0 < v → psiB (2 * u) v + psiB (2 * u + v) v + psiB v (2 * u + v) ≤ rhoB * psiB u v
  hcoup : ∀ C D u v : ℝ, 0 < C → 0 < D → 0 < u → 0 < v →
    K ≤ fwd.phi C D * ((u * v) * psiB u v) * powHalf (C * u + D * v) fwd.twoA

theorem p_pos : 0 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]
theorem p_odd : ECDSAAdd.p % 2 = 1 := by norm_num [ECDSAAdd.p]
theorem p_lt_256 : ECDSAAdd.p < 2 ^ 256 := by norm_num [ECDSAAdd.p]
theorem p_gt_255 : 2 ^ 255 < ECDSAAdd.p := by norm_num [ECDSAAdd.p]

attribute [local irreducible] Nat.iterate pathsOf
theorem canonical_coprime_p {x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) : x.Coprime ECDSAAdd.p :=
  (ECDSAAdd.Secp256k1.p_prime.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.not_le_of_lt hxp) (Nat.le_of_dvd hx0 hd))).symm

theorem exists_term_time (S : Nat) (hS : S ≤ 512) {x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p)
    (hbad : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0) :
    ∃ L : Nat, S + 1 ≤ L ∧ L ≤ 512 ∧
      SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨1, 1⟩ ∧
      (SkywalkNat.step^[L] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
  have h512 := (SkywalkNat.terminates_2n ECDSAAdd.p x 256 p_pos hx0 p_odd p_lt_256 (hxp.trans p_lt_256)
    (canonical_coprime_p hx0 hxp)).1
  let P : Nat → Prop := fun n => (SkywalkNat.step^[n] (SkywalkNat.init x ECDSAAdd.p)).u = 0
  have hex : ∃ n, P n := ⟨512, h512⟩
  let L := Nat.find hex
  have hPL : (SkywalkNat.step^[L] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := Nat.find_spec hex
  have hL_le : L ≤ 512 := Nat.find_min' hex h512
  have hL_gt : S < L := by
    by_contra hle
    have hSt : (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by
      have hrew : S = (S - L) + L := by omega
      rw [hrew, Function.iterate_add_apply]; exact iter_of_u_zero hPL (S - L)
    exact hbad hSt
  have hprev_ne : (SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0 := Nat.find_min hex (by omega)
  set z := SkywalkNat.step^[L - 1] (SkywalkNat.init x ECDSAAdd.p)
  have hvalid := SkywalkNat.iter_valid (L - 1) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have hg : z.u.gcd z.v = 1 := hvalid.2.2.trans (canonical_coprime_p hx0 hxp)
  have hstep_z : (SkywalkNat.step z).u = 0 := by
    rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply'] at hPL; exact hPL
  have huv : z.u = z.v := by
    change z.u ≠ 0 at hprev_ne
    have hvodd : z.v % 2 = 1 := hvalid.2.1
    unfold SkywalkNat.step at hstep_z; rw [if_neg hprev_ne] at hstep_z
    split_ifs at hstep_z with he hle <;> (dsimp at hstep_z; omega)
  have hv1 : z.v = 1 := by rw [huv, Nat.gcd_self] at hg; exact hg
  exact ⟨L, by omega, hL_le, SkywalkNat.State.ext (huv.trans hv1) hv1, hPL⟩

theorem finset_toFinset_sum_le_list_sum {β : Type} [DecidableEq β]
    (bs : List β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ bs.toFinset, g b ≤ (bs.map g).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases hm : b ∈ bs.toFinset
    · rw [Finset.insert_eq_of_mem hm]; linarith [hg b]
    · rw [Finset.sum_insert hm]; linarith

theorem card_le_list_sum_fiber {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (bs : List β) (f : α → β) (hf : ∀ a ∈ S, f a ∈ bs) :
    (S.card : ℝ) ≤ (bs.map (fun b => ((S.filter (fun a => f a = b)).card : ℝ))).sum := by
  have h1 : S.card = ∑ b ∈ bs.toFinset, (S.filter (fun a => f a = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
      exact ⟨fun ha => ⟨f a, hf a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro a ha1 ha2; exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  rw [h1, Nat.cast_sum]
  exact finset_toFinset_sum_le_list_sum bs _ (fun _ => Nat.cast_nonneg _)

theorem forward_prefix_fiber_card (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (t : Nat) (γ : List StepKind)
    (hγ_eq : ∀ x ∈ S, traceKinds (SkywalkNat.init x ECDSAAdd.p) t = γ ∧
      0 < (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u)
    (hC : 0 < (runF (0, 1) γ).1) (hD : 0 < (runF (0, 1) γ).2)
    (hcop : (runF (0, 1) γ).1.Coprime (runF (0, 1) γ).2) :
    S.card ≤ ECDSAAdd.p / ((runF (0, 1) γ).1 * (runF (0, 1) γ).2) + 1 := by
  set C := (runF (0, 1) γ).1
  set D := (runF (0, 1) γ).2
  let f : Nat → Nat := fun x => (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).v
  let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun v => ∃ u > 0, C * u + D * v = ECDSAAdd.p)
  have hmem : ∀ x ∈ S, f x ∈ T := by
    intro x hx
    obtain ⟨htr, hu_pos⟩ := hγ_eq x hx
    have hval := SkywalkNat.iter_valid t (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
      iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu_pos)
    have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
    rw [htr] at hB
    have hdot := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u (f x)
    rw [hB] at hdot
    simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
    have hv_lt : f x < ECDSAAdd.p := by
      have h1 : 1 ≤ C * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u := Nat.mul_pos hC hu_pos
      have h2 : f x ≤ D * f x := Nat.le_mul_of_pos_left _ hD
      change C * (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u + D * f x = ECDSAAdd.p at hdot; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hval.1, hv_lt⟩,
      (SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p)).u, hu_pos, hdot⟩
  have hinj : Set.InjOn f (S : Set Nat) := by
    intro x₁ hx₁ x₂ hx₂ hfeq
    obtain ⟨htr₁, hu₁⟩ := hγ_eq x₁ (Finset.mem_coe.mp hx₁)
    obtain ⟨htr₂, hu₂⟩ := hγ_eq x₂ (Finset.mem_coe.mp hx₂)
    have hB₁ := runB_traceKinds (SkywalkNat.init x₁ ECDSAAdd.p) t p_pos p_odd
      (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₁))
    have hB₂ := runB_traceKinds (SkywalkNat.init x₂ ECDSAAdd.p) t p_pos p_odd
      (fun i hi => iter_alive_of_u_ne_zero _ hi.le (Nat.ne_of_gt hu₂))
    rw [htr₁] at hB₁; rw [htr₂] at hB₂
    have hd₁ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u (f x₁)
    have hd₂ := runF_runB_dot γ 0 1 (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u (f x₂)
    rw [hB₁] at hd₁; rw [hB₂] at hd₂
    simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hd₁ hd₂
    have hueq : (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u =
        (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u := by
      have : C * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u =
          C * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u := by
        change C * (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u + D * f x₁ = ECDSAAdd.p at hd₁
        change C * (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u + D * f x₂ = ECDSAAdd.p at hd₂
        rw [hfeq] at hd₁; omega
      exact Nat.eq_of_mul_eq_mul_left hC this
    have h0 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, f x₁) γ).1 = (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, f x₂) γ).1 := by rw [hueq, hfeq]
    have h1 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, f x₁) γ).1 = x₁ := by
      change (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).u, (SkywalkNat.step^[t] (SkywalkNat.init x₁ ECDSAAdd.p)).v) γ).1 = x₁
      rw [hB₁]; rfl
    have h2 : (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, f x₂) γ).1 = x₂ := by
      change (runB ((SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).u, (SkywalkNat.step^[t] (SkywalkNat.init x₂ ECDSAAdd.p)).v) γ).1 = x₂
      rw [hB₂]; rfl
    rw [h1, h2] at h0; exact h0
  exact (Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj).trans
    (linear_diophantine_card C D ECDSAAdd.p hC hD hcop)

theorem backward_state_fiber_card_sharp (S : Finset Nat) (hS_sub : ∀ x ∈ S, 0 < x ∧ x < ECDSAAdd.p)
    (hpar : ∃ b, ∀ x ∈ S, x % 2 = b)
    (t u v : Nat) (hu : 0 < u) (hv : 0 < v) (hv_odd : v % 2 = 1) (hcop : u.Coprime v)
    (hreach : ∀ x ∈ S, SkywalkNat.step^[t] (SkywalkNat.init x ECDSAAdd.p) = ⟨u, v⟩ ∧
      0 < (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 ∧
      (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).1 % 2 = 0) :
    S.card ≤ ECDSAAdd.p / (2 * u * v) + 1 := by
  letI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  obtain ⟨b, hb⟩ := hpar
  let T := (Finset.Ioo 0 ECDSAAdd.p).filter (fun D => ∃ C' > 0, (2 * u) * C' + v * D = ECDSAAdd.p)
  let g : Nat → Nat := fun x => (runF (0, 1) (traceKinds (SkywalkNat.init x ECDSAAdd.p) t)).2
  have hD_pres : ∀ (l : List StepKind) (C0 D0 : Nat), 0 < D0 → 0 < (runF (C0, D0) l).2 := by
    intro l; induction l with
    | nil => intro _ _ h0; exact h0
    | cons k l ih => intro C0 D0 h0; rw [runF_cons]; apply ih; cases k <;> dsimp [stepF] <;> omega
  have hmem : ∀ x ∈ S, g x ∈ T := by
    intro x hx
    obtain ⟨hstate, hCpos, hCeven⟩ := hreach x hx
    set γ := traceKinds (SkywalkNat.init x ECDSAAdd.p) t
    have halive : ∀ i < t, 0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := fun i hi =>
      iter_alive_of_u_ne_zero _ hi.le (by rw [hstate]; exact Nat.ne_of_gt hu)
    have hB := runB_traceKinds (SkywalkNat.init x ECDSAAdd.p) t p_pos p_odd halive
    rw [hstate] at hB
    have hdot := runF_runB_dot γ 0 1 u v
    rw [hB] at hdot; simp only [SkywalkNat.init, zero_mul, one_mul, zero_add] at hdot
    have hDpos : 0 < (runF (0, 1) γ).2 := hD_pres γ 0 1 (by omega)
    have hDlt : (runF (0, 1) γ).2 < ECDSAAdd.p := by
      have h1 : 1 ≤ (runF (0, 1) γ).1 * u := Nat.mul_pos hCpos hu
      have h2 : (runF (0, 1) γ).2 ≤ (runF (0, 1) γ).2 * v := Nat.le_mul_of_pos_right _ hv
      linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hDpos, hDlt⟩,
      (runF (0, 1) γ).1 / 2, by omega, by
        have hC2 : 2 * ((runF (0, 1) γ).1 / 2) = (runF (0, 1) γ).1 := by omega
        calc (2 * u) * ((runF (0, 1) γ).1 / 2) + v * g x
            = (2 * ((runF (0, 1) γ).1 / 2)) * u + (runF (0, 1) γ).2 * v := by dsimp only [g]; ring
          _ = (runF (0, 1) γ).1 * u + (runF (0, 1) γ).2 * v := by rw [hC2]
          _ = ECDSAAdd.p := hdot⟩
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
      obtain ⟨hstate, _, _⟩ := hreach x hx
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
      obtain ⟨hDpos, hDlt⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp (hmem x hx)).1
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
        rw [mul_add, hc1, hc2]
        cases s1 <;> cases s2 <;> simp_all
      have h0 : ((x₁ + x₂ : Nat) : ECDSAAdd.Fp) = 0 := by
        push_cast; exact (mul_eq_zero.mp hsum_fp).resolve_left hne1
      have hdvd : ECDSAAdd.p ∣ (x₁ + x₂) := (ZMod.natCast_eq_zero_iff _ _).mp h0
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : q = 1 := by nlinarith [p_pos]
      have hsum_eq : x₁ + x₂ = ECDSAAdd.p := by rw [hq, hq1, mul_one]
      have hp1 := hb x₁ hx₁S; have hp2 := hb x₂ hx₂S; have hpo := p_odd
      omega
  have hc := Finset.card_le_card_of_injOn g (fun x hx => Finset.mem_coe.mpr (hmem x (Finset.mem_coe.mp hx))) hinj
  have h2cop : (2 : Nat).Coprime v := by
    rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr hv_odd
  have hcop2 : (2 * u).Coprime v := h2cop.mul_left hcop
  exact hc.trans (linear_diophantine_card (2 * u) v ECDSAAdd.p (by omega) hv hcop2)

theorem leading_E_steps (x k0 : Nat) (hdiv : 2 ^ k0 ∣ x) (hodd : (x / 2 ^ k0) % 2 = 1)
    (hxp : x < ECDSAAdd.p) :
    SkywalkNat.step^[k0] (SkywalkNat.init x ECDSAAdd.p) = ⟨x / 2 ^ k0, ECDSAAdd.p⟩ ∧
    SkywalkNat.step^[k0 + 1] (SkywalkNat.init x ECDSAAdd.p) = ⟨(ECDSAAdd.p - x / 2 ^ k0) / 2, x / 2 ^ k0⟩ ∧
    traceKinds (SkywalkNat.init x ECDSAAdd.p) (k0 + 1) = List.replicate k0 .E ++ [.O1] ∧
    runF (0, 1) (List.replicate k0 .E ++ [.O1]) = (2, 1) := by
  have hx_pos : 0 < x := by
    by_contra h0; have hx0 : x = 0 := by omega
    rw [hx0] at hodd; simp at hodd
  have hk0_step : ∀ j ≤ k0, SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p) = ⟨x / 2 ^ j, ECDSAAdd.p⟩ ∧
      traceKinds (SkywalkNat.init x ECDSAAdd.p) j = List.replicate j .E := by
    intro j hj
    induction j with
    | zero => simp [SkywalkNat.init, traceKinds]
    | succ j ih =>
      obtain ⟨hst, htr⟩ := ih (by omega)
      have h2j : 2 ^ (j + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow 2 hj) hdiv
      have hdivj : (x / 2 ^ j) % 2 = 0 := by
        obtain ⟨q, rfl⟩ := h2j; rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]; omega
      have hne : x / 2 ^ j ≠ 0 := by
        obtain ⟨q, hq⟩ := h2j
        have hq0 : 0 < q := by
          by_contra h
          have hqz : q = 0 := by omega
          rw [hqz] at hq; simp at hq; omega
        rw [hq, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]; omega
      have hstep : SkywalkNat.step ⟨x / 2 ^ j, ECDSAAdd.p⟩ = ⟨x / 2 ^ (j + 1), ECDSAAdd.p⟩ := by
        unfold SkywalkNat.step; rw [if_neg hne, if_pos hdivj, Nat.div_div_eq_div_mul, ← pow_succ]
      have hkd : stepKind ⟨x / 2 ^ j, ECDSAAdd.p⟩ = .E := by unfold stepKind; rw [if_pos hdivj]
      refine ⟨by rw [Function.iterate_succ_apply', hst, hstep], ?_⟩
      rw [traceKinds_add _ j 1, htr, hst]; simp only [traceKinds, hkd, List.replicate_succ']
  obtain ⟨hst_k, htr_k⟩ := hk0_step k0 (le_refl k0)
  have hlt_p : x / 2 ^ k0 < ECDSAAdd.p := (Nat.div_le_self x _).trans_lt hxp
  have hne_k : x / 2 ^ k0 ≠ 0 := by omega
  have hnot_even : (x / 2 ^ k0) % 2 ≠ 0 := by omega
  have hnot_le : ¬ ECDSAAdd.p ≤ x / 2 ^ k0 := by omega
  have hstep_o1 : SkywalkNat.step ⟨x / 2 ^ k0, ECDSAAdd.p⟩ = ⟨(ECDSAAdd.p - x / 2 ^ k0) / 2, x / 2 ^ k0⟩ := by
    unfold SkywalkNat.step; rw [if_neg hne_k, if_neg hnot_even, if_neg hnot_le]
  have hkd_o1 : stepKind ⟨x / 2 ^ k0, ECDSAAdd.p⟩ = .O1 := by
    unfold stepKind; rw [if_neg hnot_even, if_neg hnot_le]
  have hrunF_rep : ∀ n, runF (0, 1) (List.replicate n .E) = (0, 1) := by
    intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, runF_cons, stepF, ih]
  refine ⟨hst_k, by rw [Function.iterate_succ_apply', hst_k, hstep_o1],
    by rw [traceKinds_add _ k0 1, htr_k, hst_k]; simp [traceKinds, hkd_o1],
    by rw [runF_append, hrunF_rep k0]; rfl⟩

def BadS (S : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x => (SkywalkNat.step^[S] (SkywalkNat.init x ECDSAAdd.p)).u ≠ 0)

def BadS_k0 (S k0 : Nat) : Finset Nat :=
  (BadS S).filter (fun x => 2 ^ k0 ∣ x ∧ (x / 2 ^ k0) % 2 = 1)

theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : Nat) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 1 / (1 - r) := by
  have h1 : (1 - r) * ∑ j ∈ Finset.range N, r ^ j = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have h2 : (1 - r) * ∑ j ∈ Finset.range N, r ^ j ≤ 1 := by rw [h1]; linarith [pow_nonneg hr0 N]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem skywalkNat_step_sum_le (z : SkywalkNat.State) (hv : z.v % 2 = 1) :
    (SkywalkNat.step z).u + (SkywalkNat.step z).v ≤ z.u + z.v := by
  unfold SkywalkNat.step; split_ifs with h0 h2 hge <;> (try dsimp only) <;> omega

theorem skywalkNat_iter_sum_le (x j i : Nat) (hji : j ≤ i) :
    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v ≤
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u +
    (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji; clear hji
  induction d with
  | zero => simp
  | succ d ih =>
    have hval := SkywalkNat.iter_valid (j + d) (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
    rw [show j + (d + 1) = (j + d) + 1 by omega, Function.iterate_succ_apply']
    exact (skywalkNat_step_sum_le _ hval.2.1).trans ih

def BadDrop (i d : Nat) : Finset Nat :=
  (Finset.Ioo 0 ECDSAAdd.p).filter (fun x =>
    2 ^ (256 - d) ≤ (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u +
                    (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).v)

def BadDrop_k0 (i d g k0 : Nat) : Finset Nat :=
  (BadDrop i d).filter (fun x => 2 ^ k0 ∣ x ∧ (x / 2 ^ k0) % 2 = 1 ∧
    traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E)

theorem min_le_of_dot {C D u v S B : ℝ} (hC : 0 < C) (hD : 0 < D) (hu : 0 < u) (hv : 0 < v)
    (hS : 0 < S) (hsum : S ≤ u + v) (hdot : C * u + D * v ≤ B) : min C D ≤ B / S := by
  rw [le_div_iff₀ hS]
  have h1 : min C D * (u + v) ≤ C * u + D * v := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left C D) hu.le,
              mul_le_mul_of_nonneg_right (min_le_right C D) hv.le]
  exact (mul_le_mul_of_nonneg_left hsum (le_min hC.le hD.le)).trans (h1.trans hdot)

theorem badDrop_alive (i d : Nat) (hd : d ≤ 255) {x : Nat} (hx : x ∈ BadDrop i d) :
    0 < (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u := by
  have hmem := Finset.mem_filter.mp hx
  obtain ⟨hx0, hxp⟩ := Finset.mem_Ioo.mp hmem.1
  by_contra hu0
  have hzu : (SkywalkNat.step^[i] (SkywalkNat.init x ECDSAAdd.p)).u = 0 := by omega
  have hval := SkywalkNat.iter_valid i (SkywalkNat.init x ECDSAAdd.p) p_pos p_odd
  have hcop := hval.2.2.trans (canonical_coprime_p hx0 hxp)
  rw [hzu, Nat.gcd_zero_left] at hcop
  have hpow2 : 2 ≤ 2 ^ (256 - d) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 256 - d by omega)
  have hsum := hmem.2; omega


/-- `γ` ends with `g` copies of `E`. -/
def eSuf (g : Nat) (γ : List StepKind) : Prop := γ.drop (γ.length - g) = List.replicate g StepKind.E

theorem eSuf_cons {g : Nat} {k : StepKind} {γ : List StepKind} (hg : g ≤ γ.length) :
    eSuf g (k :: γ) ↔ eSuf g γ := by
  unfold eSuf
  rw [List.length_cons, show γ.length + 1 - g = (γ.length - g) + 1 by omega, List.drop_succ_cons]

theorem eSuf_cons_full {k : StepKind} {γ : List StepKind} :
    eSuf (γ.length + 1) (k :: γ) ↔ k = StepKind.E ∧ eSuf γ.length γ := by
  unfold eSuf
  simp [List.replicate_succ]

theorem eSuf_append {A R : List StepKind} (hR : R = List.replicate R.length StepKind.E) : eSuf R.length (A ++ R) := by
  unfold eSuf
  rw [List.length_append, Nat.add_sub_cancel, List.drop_left]; exact hR

/-- The `g` Skywalk steps ending at step `i` are all `E` steps. -/
def sufE (i g x : Nat) : Prop :=
  traceKinds (SkywalkNat.step^[i - g] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E

theorem eSuf_traceKinds (z : SkywalkNat.State) (n g : Nat) (hg : g ≤ n)
    (h : traceKinds (SkywalkNat.step^[n - g] z) g = List.replicate g StepKind.E) : eSuf g (traceKinds z n) := by
  have hsplit := traceKinds_add z (n - g) g
  rw [Nat.sub_add_cancel hg] at hsplit
  rw [hsplit]
  have := eSuf_append (A := traceKinds z (n - g)) (R := traceKinds (SkywalkNat.step^[n - g] z) g)
    (by rw [traceKinds_length, h])
  rwa [traceKinds_length] at this

theorem eSuf_of_sufE (x i g a : Nat) (ha : a + g ≤ i) (h : sufE i g x) :
    eSuf g (traceKinds (SkywalkNat.step^[a] (SkywalkNat.init x ECDSAAdd.p)) (i - a)) := by
  apply eSuf_traceKinds _ _ _ (by omega)
  rw [← Function.iterate_add_apply, show i - a - g + a = i - g by omega]; exact h

theorem skywalkNat_O_halves (z : SkywalkNat.State) (hu : z.u % 2 = 1) :
    2 * ((SkywalkNat.step z).u + (SkywalkNat.step z).v) ≤ z.u + z.v := by
  unfold SkywalkNat.step; split_ifs with h0 h2 hge <;> (try dsimp only) <;> omega

/-- Either the `g` steps after step `j` are all `E` steps, or the sum `u + v` at least halves over them. -/
theorem allE_or_halves (x j g : Nat) :
    traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) g = List.replicate g StepKind.E ∨
    2 * ((SkywalkNat.step^[j + g] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j + g] (SkywalkNat.init x ECDSAAdd.p)).v) ≤
      (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u + (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).v := by
  induction g generalizing j with
  | zero => left; rfl
  | succ g ih =>
    have htr : traceKinds (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) (g + 1) =
        stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) ::
          traceKinds (SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p)) g := by
      rw [traceKinds, Function.iterate_succ_apply']
    have hmono := skywalkNat_iter_sum_le x (j + 1) (j + 1 + g) (by omega)
    have hmono1 := skywalkNat_iter_sum_le x j (j + 1) (by omega)
    rw [htr, show j + (g + 1) = j + 1 + g by omega]
    by_cases hk : stepKind (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) = StepKind.E
    · rcases ih (j + 1) with h | h
      · left; rw [hk, h]; rfl
      · right; omega
    · right
      have hu : (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)).u % 2 = 1 := by
        by_contra hc; apply hk; unfold stepKind; rw [if_pos (by omega)]
      have hh := skywalkNat_O_halves _ hu
      have e : SkywalkNat.step^[j + 1] (SkywalkNat.init x ECDSAAdd.p) =
          SkywalkNat.step (SkywalkNat.step^[j] (SkywalkNat.init x ECDSAAdd.p)) := Function.iterate_succ_apply' _ _ _
      rw [← e] at hh
      omega


theorem sum_paths_suffix_le (f : Nat → Nat → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hf : ∀ C D : Nat, f (2 * C) D ≤ lam * f C D)
    (n g C D : Nat) (hgn : g ≤ n) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then f (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      lam ^ g * ((pathsOf allKinds (n - g)).map (fun γ => f (runF (C, D) γ).1 (runF (C, D) γ).2)).sum := by
  induction n generalizing C D g with
  | zero =>
    have hg0 : g = 0 := by omega
    subst hg0; simp [pathsOf, runF, eSuf]
  | succ n ih =>
    by_cases hgle : g ≤ n
    · rw [show n + 1 - g = (n - g) + 1 by omega, pathsOf, pathsOf, list_sum_flatMap_real, list_sum_flatMap_real]
      simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, runF_cons, stepF]
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, g ≤ γ.length := fun γ hγ => by
        rw [(mem_pathsOf.mp hγ).1]; exact hgle
      have hrw : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g (k :: γ) then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf g γ then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum := by
        intro k C' D'; congr 1; apply List.map_congr_left; intro γ hγ
        rw [if_congr (eSuf_cons (hlen γ hγ)) rfl rfl]
      rw [hrw, hrw, hrw]
      have h1 := ih g (2 * C) D hgle
      have h2 := ih g (2 * C) (C + D) hgle
      have h3 := ih g (2 * D) (C + D) hgle
      simp only [allKinds] at h1 h2 h3
      have := add_le_add h1 (add_le_add h2 h3)
      calc _ ≤ _ := this
        _ = _ := by ring
    · have hg : g = n + 1 := by omega
      subst hg
      rw [Nat.sub_self, show pathsOf allKinds (n + 1) = allKinds.flatMap (fun k => (pathsOf allKinds n).map (k :: ·)) from by rw [pathsOf],
        list_sum_flatMap_real]
      simp only [allKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.map_map, Function.comp_def, runF_cons, stepF]
      have hlen : ∀ γ ∈ pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n, γ.length = n := fun γ hγ => (mem_pathsOf.mp hγ).1
      have hrwE : ∀ (k : StepKind) (C' D' : Nat),
          ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf (n + 1) (k :: γ) then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum =
          if k = StepKind.E then ((pathsOf [StepKind.E, StepKind.O0, StepKind.O1] n).map (fun γ => if eSuf n γ then f (runF (C', D') γ).1 (runF (C', D') γ).2 else 0)).sum else 0 := by
        intro k C' D'
        split_ifs with hk
        · congr 1; apply List.map_congr_left; intro γ hγ
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_congr (h.trans (and_iff_right hk)) rfl rfl]
        · rw [List.sum_eq_zero]; intro y hy
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
          have h := @eSuf_cons_full k γ; rw [hlen γ hγ] at h
          rw [if_neg (fun hh => hk (h.mp hh).1)]
      rw [hrwE, hrwE, hrwE]
      simp only [↓reduceIte, reduceCtorEq, add_zero]
      have h1 := ih n (2 * C) D le_rfl
      rw [Nat.sub_self] at h1
      simp only [allKinds] at h1
      simp only [pathsOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, runF] at h1 ⊢
      calc _ ≤ lam ^ n * f (2 * C) D := h1
        _ ≤ lam ^ n * (lam * f C D) := mul_le_mul_of_nonneg_left (hf C D) (pow_nonneg hlam n)
        _ = lam ^ (n + 1) * f C D := by ring

theorem runF_min_ge (γ : List StepKind) (C D : Nat) :
    min C D ≤ min (runF (C, D) γ).1 (runF (C, D) γ).2 := by
  induction γ generalizing C D with
  | nil => simp [runF]
  | cons k γ ih =>
    rw [runF_cons]
    have h1 := ih (stepF k (C, D)).1 (stepF k (C, D)).2
    have h2 : min C D ≤ min (stepF k (C, D)).1 (stepF k (C, D)).2 := by
      cases k <;> simp only [stepF] <;> omega
    exact h2.trans h1

namespace HPoly
theorem evalH_tE (X Y : ℝ) : evalH [1000, 1414] X Y = 1414 * X + 1000 * Y := by simp [evalH]; ring
theorem evalH_tO0 (X Y : ℝ) : evalH [1000, 1732] X Y = 1732 * X + 1000 * Y := by simp [evalH]; ring
theorem evalH_tO1 (X Y : ℝ) : evalH [1732, 1000] X Y = 1000 * X + 1732 * Y := by simp [evalH]; ring
theorem evalH_nE (X Y : ℝ) : evalH [2000000, 5828000, 3999396] X Y = (1414 * X + 1000 * Y) ^ 2 + 1000000 * ((X + Y) * (2 * X + Y)) := by simp [evalH]; ring
theorem evalH_nO0 (X Y : ℝ) : evalH [2000000, 7464000, 5999824] X Y = (1732 * X + 1000 * Y) ^ 2 + 1000000 * ((X + Y) * (3 * X + Y)) := by simp [evalH]; ring
theorem evalH_nO1 (X Y : ℝ) : evalH [5999824, 7464000, 2000000] X Y = (1000 * X + 1732 * Y) ^ 2 + 1000000 * ((X + Y) * (X + 3 * Y)) := by simp [evalH]; ring

end HPoly

theorem sqrt_ratio_amgm {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    Real.sqrt (a / b) ≤ (T ^ 2 + 1000000 * (a * b)) / (2000 * T * b) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : Real.sqrt (a / b) * (2000 * T * b) = 2 * (1000 * Real.sqrt (a * b)) * T := by
    rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    field_simp [hsb]; rw [Real.sq_sqrt hb.le]; ring
  rw [h1]
  have hsq : 0 ≤ (1000 * Real.sqrt (a * b) - T) ^ 2 := sq_nonneg _
  have hr : (1000 * Real.sqrt (a * b)) ^ 2 = 1000000 * (a * b) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith

theorem kap_exE {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) (_hout : X < 2 * C) :
    (2 * C) ^ 2 * (2 * C + D) ≤ 15129 / 40000 * X * ((262 * (2 * C) + 164 * D) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, sq_nonneg (C - D), mul_le_mul_of_nonneg_right hCX (sq_nonneg (262 * (2 * C) + 164 * D)),
    mul_le_mul_of_nonneg_right hDX (sq_nonneg (262 * (2 * C) + 164 * D))]

theorem kap_exO0a {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hDC : D ≤ C) (hX : C + D ≤ X) :
    (2 * C) ^ 2 * (2 * C + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * C) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX (sq_nonneg (262 * (2 * C) + 164 * (C + D)))]

theorem kap_exO0b {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hCD : C ≤ D) (hX1 : D ≤ X) (hX2 : 2 * C ≤ X) :
    (C + D) ^ 2 * (2 * C + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * C) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX1 (sq_nonneg (262 * (2 * C) + 164 * (C + D))),
    mul_le_mul_of_nonneg_right hX2 (sq_nonneg (262 * (2 * C) + 164 * (C + D)))]

theorem kap_exO1a {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hCD : C ≤ D) (hX : C + D ≤ X) :
    (2 * D) ^ 2 * (2 * D + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * D) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX (sq_nonneg (262 * (2 * D) + 164 * (C + D)))]

theorem kap_exO1b {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (_hDC : D ≤ C) (hX1 : C ≤ X) (hX2 : 2 * D ≤ X) :
    (C + D) ^ 2 * (2 * D + (C + D)) ≤ 15129 / 40000 * X * ((262 * (2 * D) + 164 * (C + D)) / 100) ^ 2 := by
  nlinarith [mul_pos hC hD, mul_le_mul_of_nonneg_right hX1 (sq_nonneg (262 * (2 * D) + 164 * (C + D))),
    mul_le_mul_of_nonneg_right hX2 (sq_nonneg (262 * (2 * D) + 164 * (C + D)))]

theorem kap_exBase {C D X : ℝ} (hC : 0 < C) (hD : 0 < D) (hCX : C ≤ X) (hDX : D ≤ X) :
    C ^ 2 * D ^ 2 * (C + D) ≤ 15129 / 40000 * X ^ 3 * ((262 * C + 164 * D) / 100) ^ 2 := by
  have hS : 0 < C + D := by linarith
  have h1 : C * D ≤ X * X := mul_le_mul hCX hDX hD.le (by linarith)
  have h2 : C * D ≤ X * (C + D) := by nlinarith
  have h3 : (C + D) ^ 2 ≤ 15129 / 40000 * ((262 * C + 164 * D) / 100) ^ 2 := by nlinarith
  have hCD : 0 < C * D := mul_pos hC hD
  calc C ^ 2 * D ^ 2 * (C + D) = (C * D) * ((C * D) * (C + D)) := by ring
    _ ≤ (X * X) * ((X * (C + D)) * (C + D)) := by
        apply mul_le_mul h1 _ (by positivity) (by nlinarith)
        exact mul_le_mul_of_nonneg_right h2 hS.le
    _ = X ^ 3 * (C + D) ^ 2 := by ring
    _ ≤ X ^ 3 * (15129 / 40000 * ((262 * C + 164 * D) / 100) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) 3)
    _ = _ := by ring

theorem kap_sqrt_eq (X L : ℝ) (hX : 0 ≤ X) (hL : 0 ≤ L) :
    Real.sqrt (15129 / 40000 * X * L ^ 2) = (123 / 200) * Real.sqrt X * L := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hL]
  rw [show (15129 / 40000 : ℝ) = (123 / 200) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- `f_X(C, D) = [min(C, D) ≤ X] / (C D)`. -/
noncomputable def fMinInv (X : ℝ) (C D : Nat) : ℝ :=
  if min (C : ℝ) (D : ℝ) ≤ X then 1 / ((C : ℝ) * (D : ℝ)) else 0

/-- `Σ_{|γ| = n} [min(runF (C,D) γ) ≤ X] / (C_n D_n)`. -/
noncomputable def wMin (X : ℝ) (n C D : Nat) : ℝ :=
  ((pathsOf allKinds n).map (fun γ => fMinInv X (runF (C, D) γ).1 (runF (C, D) γ).2)).sum

theorem fMinInv_nonneg (X : ℝ) (C D : Nat) : 0 ≤ fMinInv X C D := by
  unfold fMinInv; split_ifs <;> positivity

theorem wMin_succ (X : ℝ) (n C D : Nat) :
    wMin X (n + 1) C D = wMin X n (2 * C) D + wMin X n (2 * C) (C + D) + wMin X n (2 * D) (C + D) := by
  unfold wMin
  rw [pathsOf_allKinds_succ]
  simp only [runF_cons, stepF]
  ring

theorem wMin_zero (X : ℝ) (C D : Nat) : wMin X 0 C D = fMinInv X C D := by
  simp [wMin, pathsOf, runF]

theorem wMin_dead (X : ℝ) (n C D : Nat) (h : X < (C : ℝ)) (h' : X < (D : ℝ)) :
    wMin X n C D = 0 := by
  unfold wMin
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hy
  have hm := runF_min_ge γ C D
  have hmR : (min (C : ℝ) (D : ℝ)) ≤ min ((runF (C, D) γ).1 : ℝ) ((runF (C, D) γ).2 : ℝ) := by
    have : ((min C D : Nat) : ℝ) ≤ ((min (runF (C, D) γ).1 (runF (C, D) γ).2 : Nat) : ℝ) := by exact_mod_cast hm
    simpa only [Nat.cast_min] using this
  unfold fMinInv
  rw [if_neg]
  intro hle
  have : X < min (C : ℝ) (D : ℝ) := lt_min h h'
  linarith

theorem wMin_B (X : ℝ) (n C D : Nat) (hC : 0 < C) (hD0 : 0 < D) (hD : X < (D : ℝ)) :
    wMin X n C D ≤ if (2 : ℝ) ^ n * (C : ℝ) ≤ X then 1 / ((C : ℝ) * (D : ℝ)) else 0 := by
  induction n generalizing C D with
  | zero =>
    rw [wMin_zero]; unfold fMinInv
    by_cases hCX : (C : ℝ) ≤ X
    · rw [if_pos (min_le_of_left_le hCX), if_pos (by rw [pow_zero, one_mul]; exact hCX)]
    · push_neg at hCX
      rw [if_neg (not_le.mpr (lt_min hCX hD))]
      split_ifs <;> positivity
  | succ n ih =>
    rw [wMin_succ]
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hD0R : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; linarith
    have h1 := ih (2 * C) D (by omega) hD0 hD
    have h2 := ih (2 * C) (C + D) (by omega) (by omega) hCD
    have h3 : wMin X n (2 * D) (C + D) = 0 := by
      apply wMin_dead X n _ _ _ hCD
      push_cast; linarith [hD0R]
    rw [h3, add_zero]
    have he : (2 : ℝ) ^ n * ((2 * C : Nat) : ℝ) = (2 : ℝ) ^ (n + 1) * (C : ℝ) := by push_cast; ring
    rw [he] at h1 h2
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
    split_ifs at h1 h2 ⊢ with hc
    · have e1 : 1 / (((2 * C : Nat) : ℝ) * (D : ℝ)) = 1 / (2 * ((C : ℝ) * (D : ℝ))) := by push_cast; ring
      have e2 : 1 / (((2 * C : Nat) : ℝ) * ((C + D : Nat) : ℝ)) ≤ 1 / (2 * ((C : ℝ) * (D : ℝ))) := by
        push_cast
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      rw [e1] at h1
      have : 1 / (2 * ((C : ℝ) * (D : ℝ))) + 1 / (2 * ((C : ℝ) * (D : ℝ))) = 1 / ((C : ℝ) * (D : ℝ)) := by
        field_simp; ring
      linarith
    · linarith

theorem wMin_A (X : ℝ) (hX : 0 ≤ X) (n C D : Nat) (hD : 0 < D) (hC : X < (C : ℝ)) :
    wMin X n C D ≤ min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / ((C : ℝ) * (D : ℝ)) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  induction n generalizing C with
  | zero =>
    have hCR : (0 : ℝ) < C := by linarith
    rw [wMin_zero]; unfold fMinInv
    split_ifs with h
    · have hDX : (D : ℝ) ≤ X := by
        rcases min_le_iff.mp h with h1 | h1
        · linarith
        · exact h1
      have : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ 0)) = 1 := by
        apply min_eq_left; rw [pow_zero, mul_one, le_div_iff₀ hDR]; linarith
      rw [this]
    · positivity
  | succ n ih =>
    have hCR : (0 : ℝ) < C := by linarith
    rw [wMin_succ]
    have hC2 : X < ((2 * C : Nat) : ℝ) := by push_cast; linarith
    have h1 := ih (2 * C) hC2
    have h2 : wMin X n (2 * C) (C + D) = 0 := by
      apply wMin_dead X n _ _ hC2
      push_cast; linarith
    have hCD : X < ((C + D : Nat) : ℝ) := by push_cast; linarith
    have h3 := wMin_B X n (2 * D) (C + D) (by omega) (by omega) hCD
    rw [h2, add_zero]
    have he : (2 : ℝ) ^ n * ((2 * D : Nat) : ℝ) = (2 : ℝ) ^ (n + 1) * (D : ℝ) := by push_cast; ring
    rw [he] at h3
    have e1 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / (((2 * C : Nat) : ℝ) * (D : ℝ)) =
        (min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / 2) / ((C : ℝ) * (D : ℝ)) := by
      push_cast; field_simp
    rw [e1] at h1
    have hm1 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) ≤ 1 := min_le_left _ _
    have hm2 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) ≤ X / ((D : ℝ) * (2 : ℝ) ^ n) := min_le_right _ _
    have hpos : (0 : ℝ) < (C : ℝ) * (D : ℝ) := by positivity
    split_ifs at h3 with hc
    · -- 2^(n+1) D ≤ X : target min = 1
      have hmin1 : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ (n + 1))) = 1 := by
        apply min_eq_left; rw [le_div_iff₀ (by positivity)]; linarith
      rw [hmin1]
      have e2 : 1 / (((2 * D : Nat) : ℝ) * ((C + D : Nat) : ℝ)) ≤ (1 / 2) / ((C : ℝ) * (D : ℝ)) := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) hpos]
        nlinarith
      have : (min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / 2) / ((C : ℝ) * (D : ℝ)) ≤ (1 / 2) / ((C : ℝ) * (D : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) hpos.le
      have h12 : (1 / 2 : ℝ) / ((C : ℝ) * (D : ℝ)) + (1 / 2) / ((C : ℝ) * (D : ℝ)) = 1 / ((C : ℝ) * (D : ℝ)) := by ring
      linarith
    · have key : min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / 2 / ((C : ℝ) * (D : ℝ)) ≤
          min 1 (X / ((D : ℝ) * (2 : ℝ) ^ (n + 1))) / ((C : ℝ) * (D : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hpos.le
        apply le_min
        · linarith
        · have : X / ((D : ℝ) * (2 : ℝ) ^ (n + 1)) = X / ((D : ℝ) * (2 : ℝ) ^ n) / 2 := by
            rw [pow_succ]; field_simp
          rw [this]; linarith
      linarith

/-- Outside the box (`X < max`): `wMin ≤ X / (2^n C D min(C,D))`. -/
theorem wMin_out (X : ℝ) (hX : 0 ≤ X) (n C D : Nat) (hC : 0 < C) (hD : 0 < D)
    (hout : X < (C : ℝ) ∨ X < (D : ℝ)) :
    wMin X n C D ≤ X / ((2 : ℝ) ^ n * ((C : ℝ) * (D : ℝ)) * min (C : ℝ) (D : ℝ)) := by
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hpos : 0 ≤ X / ((2 : ℝ) ^ n * ((C : ℝ) * (D : ℝ)) * min (C : ℝ) (D : ℝ)) := by positivity
  by_cases hboth : X < (C : ℝ) ∧ X < (D : ℝ)
  · rw [wMin_dead X n C D hboth.1 hboth.2]; exact hpos
  · rcases hout with h | h
    · have hDX : (D : ℝ) ≤ X := by by_contra hh; push_neg at hh; exact hboth ⟨h, hh⟩
      have hmin : min (C : ℝ) (D : ℝ) = D := min_eq_right (by linarith)
      rw [hmin]
      refine (wMin_A X hX n C D hD h).trans ?_
      have := min_le_right 1 (X / ((D : ℝ) * (2 : ℝ) ^ n))
      calc min 1 (X / ((D : ℝ) * (2 : ℝ) ^ n)) / ((C : ℝ) * (D : ℝ))
          ≤ (X / ((D : ℝ) * (2 : ℝ) ^ n)) / ((C : ℝ) * (D : ℝ)) := div_le_div_of_nonneg_right this (by positivity)
        _ = X / ((2 : ℝ) ^ n * ((C : ℝ) * (D : ℝ)) * (D : ℝ)) := by field_simp
    · have hCX : (C : ℝ) ≤ X := by by_contra hh; push_neg at hh; exact hboth ⟨hh, h⟩
      have hmin : min (C : ℝ) (D : ℝ) = C := min_eq_left (by linarith)
      rw [hmin]
      refine (wMin_B X n C D hC hD h).trans ?_
      split_ifs with hc
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 : ℝ) ^ n * C * (C * D) ≤ X * (C * D) := mul_le_mul_of_nonneg_right hc (by positivity)
        nlinarith
      · positivity

/-- Box-phase-limited decay factor `μ^min(n,m) · (1/2)^(n - min(n,m))`.  Inside the box
`C, D ≤ X` the product `C·D` at least doubles per step, so a path can stay in the box for at most
`m` steps once `X² < 2^m·C·D`; afterwards the weight halves exactly. -/
noncomputable def phM (μ : ℝ) (m n : Nat) : ℝ := μ ^ min n m * (1 / 2 : ℝ) ^ (n - min n m)

theorem phM_zero_n (μ : ℝ) (m : Nat) : phM μ m 0 = 1 := by simp [phM]

theorem phM_succ (μ : ℝ) (m n : Nat) : phM μ (m + 1) (n + 1) = μ * phM μ m n := by
  unfold phM
  rw [show min (n + 1) (m + 1) = min n m + 1 by omega, show n + 1 - (min n m + 1) = n - min n m by omega, pow_succ]
  ring

theorem phM_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (m n : Nat) : 0 ≤ phM μ m n := by unfold phM; positivity

theorem phM_ratio_aux (μ : ℝ) (a k r : Nat) :
    μ ^ (a + k) * (1 / 2 : ℝ) ^ r = μ ^ a * (1 / 2 : ℝ) ^ (r + k) * (2 * μ) ^ k := by
  rw [pow_add, pow_add, mul_pow]
  have h : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(μ ^ a * μ ^ k * (1 / 2 : ℝ) ^ r)) * h

theorem phM_ratio (μ : ℝ) {m m' : Nat} (h : m ≤ m') (n : Nat) :
    phM μ m' n = phM μ m n * (2 * μ) ^ (min n m' - min n m) := by
  unfold phM
  have h1 : min n m ≤ min n m' := min_le_min_left n h
  have h2 : min n m' ≤ n := min_le_left _ _
  have e := phM_ratio_aux μ (min n m) (min n m' - min n m) (n - min n m')
  rw [show min n m + (min n m' - min n m) = min n m' by omega,
    show n - min n m' + (min n m' - min n m) = n - min n m by omega] at e
  exact e

theorem phM_mono {μ : ℝ} (hμ : 1 / 2 ≤ μ) {m m' : Nat} (h : m ≤ m') (n : Nat) :
    phM μ m n ≤ phM μ m' n := by
  rw [phM_ratio μ h n]
  exact le_mul_of_one_le_right (phM_nonneg (by linarith) m n) (one_le_pow₀ (by linarith))

theorem half_pow_le_phM {μ : ℝ} (hμ : 1 / 2 ≤ μ) (m n : Nat) : (1 / 2 : ℝ) ^ n ≤ phM μ m n := by
  have h0 : phM μ 0 n = (1 / 2 : ℝ) ^ n := by simp [phM]
  rw [← h0]; exact phM_mono hμ (Nat.zero_le m) n

section Box
variable (Ψ : ℝ → ℝ → ℝ) (μ : ℝ)
end Box
/-- Box bound with abstract base/exit hypotheses (used with the κ-scaled `psiG`). -/
theorem wMin_boxK (Ψ : ℝ → ℝ → ℝ) (μ : ℝ) (hμ : 1 / 2 ≤ μ)
    (hcon : ∀ C D : ℝ, 0 < C → 0 < D → Ψ (2 * C) D + Ψ (2 * C) (C + D) + Ψ (2 * D) (C + D) ≤ μ * Ψ C D)
    (hPsi0 : ∀ C D : ℝ, 0 < C → 0 < D → 0 ≤ Ψ C D)
    (hbase : ∀ X C D : ℝ, 0 < C → 0 < D → C ≤ X → D ≤ X → 1 / (C * D) ≤ X * Real.sqrt X * Ψ C D)
    (hexit : ∀ X C D a b : ℝ, 0 < C → 0 < D → C ≤ X → D ≤ X →
      ((a = 2 * C ∧ b = D) ∨ (a = 2 * C ∧ b = C + D) ∨ (a = 2 * D ∧ b = C + D)) →
      (X < a ∨ X < b) → min a b ≤ X → X / (a * b * min a b) ≤ X * Real.sqrt X * Ψ a b)
    (X : ℝ) (n m C D : Nat) (hC : 0 < C) (hD : 0 < D) (hCX : (C : ℝ) ≤ X) (hDX : (D : ℝ) ≤ X)
    (hm : X ^ 2 < (2 : ℝ) ^ m * ((C : ℝ) * (D : ℝ))) :
    wMin X n C D ≤ X * Real.sqrt X * phM μ m n * Ψ C D := by
  have hμ0 : 0 < μ := by linarith
  induction n generalizing m C D with
  | zero =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hX0 : 0 < X := by linarith
    rw [wMin_zero]; unfold fMinInv
    rw [phM_zero_n, mul_one]
    split_ifs
    · exact hbase X C D hCR hDR hCX hDX
    · exact mul_nonneg (mul_nonneg hX0.le (Real.sqrt_nonneg _)) (hPsi0 _ _ hCR hDR)
  | succ n ih =>
    have hCR : (0 : ℝ) < C := by exact_mod_cast hC
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hX0 : 0 < X := by linarith
    have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hm
      have hCD : (C : ℝ) * D ≤ X * X := mul_le_mul hCX hDX hDR.le (by linarith)
      nlinarith
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hchild : ∀ C' D' : Nat, 0 < C' → 0 < D' → (C' : ℝ) ≤ 2 * X → (D' : ℝ) ≤ 2 * X →
        2 * ((C : ℝ) * D) ≤ (C' : ℝ) * D' →
        (((C' : ℝ) = 2 * C ∧ (D' : ℝ) = D) ∨ ((C' : ℝ) = 2 * C ∧ (D' : ℝ) = C + D) ∨
          ((C' : ℝ) = 2 * D ∧ (D' : ℝ) = C + D)) →
        wMin X n C' D' ≤ X * Real.sqrt X * phM μ m' n * Ψ C' D' := by
      intro C' D' hC' hD' _hC'2 _hD'2 hprod hform
      have hC'R : (0 : ℝ) < C' := by exact_mod_cast hC'
      have hD'R : (0 : ℝ) < D' := by exact_mod_cast hD'
      have hm' : X ^ 2 < (2 : ℝ) ^ m' * ((C' : ℝ) * D') := by
        have h2m : (0 : ℝ) < 2 ^ m' := by positivity
        calc X ^ 2 < (2 : ℝ) ^ (m' + 1) * ((C : ℝ) * D) := hm
          _ = (2 : ℝ) ^ m' * (2 * ((C : ℝ) * D)) := by rw [pow_succ]; ring
          _ ≤ (2 : ℝ) ^ m' * ((C' : ℝ) * D') := mul_le_mul_of_nonneg_left hprod h2m.le
      by_cases hin : (C' : ℝ) ≤ X ∧ (D' : ℝ) ≤ X
      · exact ih m' C' D' hC' hD' hin.1 hin.2 hm'
      · have hout : X < (C' : ℝ) ∨ X < (D' : ℝ) := by
          by_contra hh; push_neg at hh; exact hin hh
        have hRHS0 : 0 ≤ X * Real.sqrt X * phM μ m' n * Ψ C' D' :=
          mul_nonneg (mul_nonneg (by positivity) (phM_nonneg hμ0.le _ _)) (hPsi0 _ _ hC'R hD'R)
        by_cases hboth : X < (C' : ℝ) ∧ X < (D' : ℝ)
        · rw [wMin_dead X n C' D' hboth.1 hboth.2]; exact hRHS0
        refine (wMin_out X hX0.le n C' D' hC' hD' hout).trans ?_
        have hminX : min (C' : ℝ) (D' : ℝ) ≤ X := by
          rw [min_le_iff]; by_contra hh; push_neg at hh; exact hboth hh
        have hminpos : 0 < min (C' : ℝ) (D' : ℝ) := lt_min hC'R hD'R
        have hpow : (1 / 2 : ℝ) ^ n ≤ phM μ m' n := half_pow_le_phM hμ m' n
        have h2n : X / ((2 : ℝ) ^ n * ((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ)) =
            (1 / 2 : ℝ) ^ n * (X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ))) := by
          rw [one_div_pow]; field_simp
        rw [h2n]
        have hb := hexit X C D C' D' hCR hDR hCX hDX hform hout hminX
        calc (1 / 2 : ℝ) ^ n * (X / (((C' : ℝ) * D') * min (C' : ℝ) (D' : ℝ)))
            ≤ phM μ m' n * (X * Real.sqrt X * Ψ C' D') :=
              mul_le_mul hpow hb (by positivity) (phM_nonneg hμ0.le _ _)
          _ = X * Real.sqrt X * phM μ m' n * Ψ C' D' := by ring
    rw [wMin_succ]
    have h1 := hchild (2 * C) D (by omega) hD (by push_cast; linarith) (by linarith) (by push_cast; nlinarith)
      (Or.inl ⟨by push_cast; ring, rfl⟩)
    have h2 := hchild (2 * C) (C + D) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; nlinarith)
      (Or.inr (Or.inl ⟨by push_cast; ring, by push_cast; ring⟩))
    have h3 := hchild (2 * D) (C + D) (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; nlinarith)
      (Or.inr (Or.inr ⟨by push_cast; ring, by push_cast; ring⟩))
    have hc := hcon C D hCR hDR
    push_cast at h1 h2 h3
    have hK : 0 ≤ X * Real.sqrt X * phM μ m' n := mul_nonneg (by positivity) (phM_nonneg hμ0.le _ _)
    calc _ ≤ X * Real.sqrt X * phM μ m' n * Ψ (2 * C) D + X * Real.sqrt X * phM μ m' n * Ψ (2 * C) (C + D) +
          X * Real.sqrt X * phM μ m' n * Ψ (2 * D) (C + D) := by linarith
      _ = X * Real.sqrt X * phM μ m' n * (Ψ (2 * C) D + Ψ (2 * C) (C + D) + Ψ (2 * D) (C + D)) := by ring
      _ ≤ X * Real.sqrt X * phM μ m' n * (μ * Ψ C D) := mul_le_mul_of_nonneg_left hc hK
      _ = X * Real.sqrt X * phM μ (m' + 1) (n + 1) * Ψ C D := by rw [phM_succ]; ring

/-- E-suffix version: the last `g` steps are `E`, which halves `1/(C D)` each time. -/
theorem wMin_suffix (X : ℝ) (n g C D : Nat) (hgn : g ≤ n) :
    ((pathsOf allKinds n).map (fun γ => if eSuf g γ then fMinInv X (runF (C, D) γ).1 (runF (C, D) γ).2 else 0)).sum ≤
      (1 / 2 : ℝ) ^ g * wMin X (n - g) C D := by
  have h := sum_paths_suffix_le (fMinInv X) (1 / 2) (by norm_num)
    (fun C D => by
      unfold fMinInv
      by_cases h1 : min ((2 * C : Nat) : ℝ) (D : ℝ) ≤ X
      · have h2 : min (C : ℝ) (D : ℝ) ≤ X := by
          refine le_trans ?_ h1
          push_cast
          apply min_le_min_right
          rcases Nat.eq_zero_or_pos C with hc | hc
          · subst hc; simp
          · have : (0 : ℝ) ≤ C := Nat.cast_nonneg _; linarith
        rw [if_pos h1, if_pos h2]
        push_cast
        rcases Nat.eq_zero_or_pos C with hc | hc
        · subst hc; simp
        · rcases Nat.eq_zero_or_pos D with hd | hd
          · subst hd; simp
          · have : (0 : ℝ) < C := by exact_mod_cast hc
            have : (0 : ℝ) < D := by exact_mod_cast hd
            rw [div_le_iff₀ (by positivity)]; field_simp; ring_nf; exact le_refl _
      · rw [if_neg h1]; split_ifs <;> positivity)
    n g C D hgn
  exact h



theorem sqrt_two_pow_eq (n : Nat) : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
  have h : (Real.sqrt 2 ^ n) ^ 2 = (2 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [← h, Real.sqrt_sq (by positivity)]

theorem sqrt_two_pow_le_powHalfHi (n : Nat) : Real.sqrt 2 ^ n ≤ powHalfHi n := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsle : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hn : Real.sqrt 2 ^ n = (2 : ℝ) ^ (n / 2) * Real.sqrt 2 ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hs]
  unfold powHalfHi; rw [hn]
  split_ifs with h
  · rw [h, pow_zero, mul_one]
  · have h1 : n % 2 = 1 := by omega
    rw [h1, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right hsle (by positivity)


structure DyadicHi where
  m : Nat
  e : Int
  deriving Repr, DecidableEq

def DyadicHi.toReal (x : DyadicHi) : ℝ := (x.m : ℝ) * (2 : ℝ) ^ x.e

def DyadicHi.zero : DyadicHi := ⟨0, 0⟩
def DyadicHi.one : DyadicHi := ⟨1, 0⟩

def bitLen (n : Nat) : Nat :=
  let (n, a) := if n ≥ 18446744073709551616 then (n / 18446744073709551616, 64) else (n, 0)
  let (n, b) := if n ≥ 4294967296 then (n / 4294967296, a + 32) else (n, a)
  let (n, c) := if n ≥ 65536 then (n / 65536, b + 16) else (n, b)
  let (n, d) := if n ≥ 256 then (n / 256, c + 8) else (n, c)
  let (n, e) := if n ≥ 16 then (n / 16, d + 4) else (n, d)
  let (n, f) := if n ≥ 4 then (n / 4, e + 2) else (n, e)
  let (n, g) := if n ≥ 2 then (n / 2, f + 1) else (n, f)
  if n > 0 then g + 1 else g

def DyadicHi.norm (m : Nat) (e : Int) : DyadicHi :=
  if m = 0 then ⟨0, 0⟩
  else if m < 4294967296 then ⟨m, e⟩
  else
    let s := bitLen m - 32
    let p := 2 ^ s
    ⟨(m + p - 1) / p, e + (s : Int)⟩


def DyadicHi.shift (x : DyadicHi) (k : Int) : DyadicHi :=
  if x.m = 0 then ⟨0, 0⟩ else ⟨x.m, x.e + k⟩

def DyadicHi.mul (x y : DyadicHi) : DyadicHi := DyadicHi.norm (x.m * y.m) (x.e + y.e)

def DyadicHi.add (x y : DyadicHi) : DyadicHi :=
  if x.m = 0 then y
  else if y.m = 0 then x
  else if x.e ≥ y.e then
    let d := (x.e - y.e).toNat
    if d > 40 ∧ y.m ≤ 1099511627776 then DyadicHi.norm (x.m + 1) x.e
    else DyadicHi.norm (x.m * 2 ^ d + y.m) y.e
  else
    let d := (y.e - x.e).toNat
    if d > 40 ∧ x.m ≤ 1099511627776 then DyadicHi.norm (y.m + 1) y.e
    else DyadicHi.norm (y.m * 2 ^ d + x.m) x.e

def DyadicHi.ofRat (num den : Nat) : DyadicHi :=
  if num = 0 ∨ den = 0 then ⟨0, 0⟩
  else
    let bn := bitLen num
    let bd := bitLen den
    let s := if 32 + bd > bn then 32 + bd - bn else 0
    let m := (num * 2 ^ s + den - 1) / den
    DyadicHi.norm m (-(s : Int))

def DyadicHi.powAux : Nat → DyadicHi → DyadicHi → Nat → DyadicHi
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, n =>
    if n = 0 then acc
    else
      let acc' := if n % 2 = 1 then acc.mul base else acc
      DyadicHi.powAux fuel acc' (base.mul base) (n / 2)

def DyadicHi.pow (x : DyadicHi) (n : Nat) : DyadicHi := DyadicHi.powAux 12 DyadicHi.one x n

def DyadicHi.leRat (x : DyadicHi) (num den : Nat) : Bool :=
  if x.e ≥ 0 then x.m * 2 ^ x.e.toNat * den ≤ num
  else x.m * den ≤ num * 2 ^ (-x.e).toNat


-- Soundness proofs for `DyadicHi` (each 3-8 lines!)
theorem DyadicHi.toReal_nonneg (x : DyadicHi) : 0 ≤ x.toReal := by
  unfold DyadicHi.toReal; positivity

theorem DyadicHi.toReal_zero : DyadicHi.zero.toReal = 0 := by simp [DyadicHi.zero, DyadicHi.toReal]
theorem DyadicHi.toReal_one : DyadicHi.one.toReal = 1 := by simp [DyadicHi.one, DyadicHi.toReal]

theorem DyadicHi.norm_sound (m : Nat) (e : Int) : (m : ℝ) * (2 : ℝ) ^ e ≤ (DyadicHi.norm m e).toReal := by
  unfold DyadicHi.norm DyadicHi.toReal
  by_cases h0 : m = 0
  · rw [if_pos h0]; subst h0; simp
  · rw [if_neg h0]
    by_cases hlt : m < 4294967296
    · rw [if_pos hlt]
    · rw [if_neg hlt]; dsimp only
      set s := bitLen m - 32
      have h1 : m ≤ ((m + 2 ^ s - 1) / 2 ^ s) * 2 ^ s := by
        have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
        have h := Nat.div_add_mod (m + 2 ^ s - 1) (2 ^ s)
        rw [Nat.mul_comm] at h
        have hmod := Nat.mod_lt (m + 2 ^ s - 1) hpos
        omega
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have h1R : (m : ℝ) ≤ (((m + 2 ^ s - 1) / 2 ^ s : Nat) : ℝ) * (2 : ℝ) ^ s := by exact_mod_cast h1
      have hmul := mul_le_mul_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e)
      linarith


theorem DyadicHi.shift_sound (x : DyadicHi) (k : Int) : x.toReal * (2 : ℝ) ^ k ≤ (x.shift k).toReal := by
  unfold DyadicHi.shift DyadicHi.toReal
  split_ifs with h0
  · rw [h0]; simp
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf; exact le_rfl

theorem DyadicHi.mul_sound (x y : DyadicHi) : x.toReal * y.toReal ≤ (x.mul y).toReal := by
  unfold DyadicHi.mul
  have h := DyadicHi.norm_sound (x.m * y.m) (x.e + y.e)
  refine le_trans ?_ h
  unfold DyadicHi.toReal
  rw [Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf; exact le_rfl

theorem dyadic_add_aux (x y : DyadicHi) (hge : x.e ≥ y.e) :
    x.toReal + y.toReal ≤
      (if (x.e - y.e).toNat > 40 ∧ y.m ≤ 1099511627776 then DyadicHi.norm (x.m + 1) x.e
       else DyadicHi.norm (x.m * 2 ^ (x.e - y.e).toNat + y.m) y.e).toReal := by
  set d := (x.e - y.e).toNat
  have hd_eq : x.e = y.e + (d : Int) := by dsimp [d]; omega
  split_ifs with hbig
  · refine le_trans ?_ (DyadicHi.norm_sound (x.m + 1) x.e)
    unfold DyadicHi.toReal; rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 : (y.m : ℝ) ≤ (2 : ℝ) ^ d := by
      have : y.m ≤ 2 ^ d := hbig.2.trans ((by decide : 1099511627776 ≤ 2 ^ 40).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      exact_mod_cast this
    rw [hd_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    have hm := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ y.e)
    linarith
  · refine le_trans ?_ (DyadicHi.norm_sound (x.m * 2 ^ d + y.m) y.e)
    unfold DyadicHi.toReal
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hd_eq,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    ring_nf; exact le_rfl

theorem DyadicHi.add_sound (x y : DyadicHi) : x.toReal + y.toReal ≤ (x.add y).toReal := by
  unfold DyadicHi.add
  split_ifs with hx0 hy0 hge
  · simp [DyadicHi.toReal, hx0]
  · simp [DyadicHi.toReal, hy0]
  · exact dyadic_add_aux x y hge
  · rw [add_comm]; exact dyadic_add_aux y x (by omega)

theorem DyadicHi.ofRat_sound (num den : Nat) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (DyadicHi.ofRat num den).toReal := by
  unfold DyadicHi.ofRat
  by_cases hn0 : num = 0
  · subst hn0; simp [DyadicHi.toReal]
  · have hcond : ¬ (num = 0 ∨ den = 0) := by omega
    rw [if_neg hcond]; dsimp only
    set s := if 32 + bitLen den > bitLen num then 32 + bitLen den - bitLen num else 0
    refine le_trans ?_ (DyadicHi.norm_sound ((num * 2 ^ s + den - 1) / den) (-(s : Int)))
    have h1 : num * 2 ^ s ≤ ((num * 2 ^ s + den - 1) / den) * den := by
      have h := Nat.div_add_mod (num * 2 ^ s + den - 1) den
      rw [Nat.mul_comm] at h
      have hmod := Nat.mod_lt (num * 2 ^ s + den - 1) hden
      omega
    have h1R : (num : ℝ) * (2 : ℝ) ^ s ≤ (((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * (den : ℝ) := by exact_mod_cast h1
    rw [zpow_neg, zpow_natCast]
    rw [div_le_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)]
    have h2 := mul_le_mul_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹)
    have h2ne : (2 : ℝ) ^ s ≠ 0 := by positivity
    calc (num : ℝ) = ((num : ℝ) * (2 : ℝ) ^ s) * ((2 : ℝ) ^ s)⁻¹ := by field_simp [h2ne]
      _ ≤ ((((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * (den : ℝ)) * ((2 : ℝ) ^ s)⁻¹ := h2
      _ = (((num * 2 ^ s + den - 1) / den : Nat) : ℝ) * ((2 : ℝ) ^ s)⁻¹ * (den : ℝ) := by ring

theorem DyadicHi.powAux_sound : ∀ (fuel : Nat) (acc base : DyadicHi) (n : Nat),
    n < 2 ^ fuel → acc.toReal * base.toReal ^ n ≤ (DyadicHi.powAux fuel acc base n).toReal
  | 0, acc, base, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [DyadicHi.powAux]
  | fuel + 1, acc, base, n, hn => by
    dsimp only [DyadicHi.powAux]
    by_cases h0 : n = 0
    · rw [if_pos h0]; subst h0; simp
    · rw [if_neg h0]
      have hn2 : n / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
      have hih := DyadicHi.powAux_sound fuel (if n % 2 = 1 then acc.mul base else acc) (base.mul base) (n / 2) hn2
      refine le_trans ?_ hih
      have hb2 : (base.toReal ^ 2) ^ (n / 2) ≤ (base.mul base).toReal ^ (n / 2) := by
        apply pow_le_pow_left₀ (by positivity)
        simpa only [sq] using DyadicHi.mul_sound base base
      split_ifs with hmod
      · have hne : n = 2 * (n / 2) + 1 := by omega
        have h1 : acc.toReal * base.toReal ^ n = (acc.toReal * base.toReal) * (base.toReal ^ 2) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_succ, pow_mul]; ring
        rw [h1]
        exact mul_le_mul (DyadicHi.mul_sound acc base) hb2 (by positivity) (DyadicHi.toReal_nonneg _)
      · have hne : n = 2 * (n / 2) := by omega
        have h1 : acc.toReal * base.toReal ^ n = acc.toReal * (base.toReal ^ 2) ^ (n / 2) := by
          conv_lhs => rw [hne]
          rw [pow_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left hb2 (DyadicHi.toReal_nonneg _)

theorem DyadicHi.pow_sound (x : DyadicHi) (n : Nat) (hn : n < 4096) :
    x.toReal ^ n ≤ (x.pow n).toReal := by
  simpa only [DyadicHi.toReal_one, one_mul] using DyadicHi.powAux_sound 12 DyadicHi.one x n (by omega)

theorem DyadicHi.leRat_sound (x : DyadicHi) (num den : Nat) (hden : 0 < den)
    (h : x.leRat num den = true) : x.toReal ≤ (num : ℝ) / (den : ℝ) := by
  unfold DyadicHi.leRat at h
  unfold DyadicHi.toReal
  rw [le_div_iff₀ (by exact_mod_cast hden : (0 : ℝ) < den)]
  split_ifs at h with hge
  · have hnat : x.m * 2 ^ x.e.toNat * den ≤ num := by simpa only [decide_eq_true_eq] using h
    have hR : (x.m : ℝ) * (2 : ℝ) ^ x.e.toNat * (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnat
    have he : (x.e.toNat : Int) = x.e := Int.toNat_of_nonneg hge
    rwa [← zpow_natCast, he] at hR
  · have hnat : x.m * den ≤ num * 2 ^ (-x.e).toNat := by simpa only [decide_eq_true_eq] using h
    have hR : (x.m : ℝ) * (den : ℝ) ≤ (num : ℝ) * (2 : ℝ) ^ (-x.e).toNat := by exact_mod_cast hnat
    have he : ((-x.e).toNat : Int) = -x.e := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, he, zpow_neg] at hR
    have h2 : (2 : ℝ) ^ x.e ≠ 0 := by positivity
    have hm := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ x.e)
    calc (x.m : ℝ) * (2 : ℝ) ^ x.e * (den : ℝ) = ((x.m : ℝ) * (den : ℝ)) * (2 : ℝ) ^ x.e := by ring
      _ ≤ ((num : ℝ) * ((2 : ℝ) ^ x.e)⁻¹) * (2 : ℝ) ^ x.e := hm
      _ = (num : ℝ) := by field_simp [h2]

-- Wave 3 computable `DyadicHi` helpers & constants (unified `twoA`, half-powers, unsplit `BadDrop`)
def DyadicHi.le (x y : DyadicHi) : Bool :=
  if x.e ≥ y.e then x.m * 2 ^ (x.e - y.e).toNat ≤ y.m
  else x.m ≤ y.m * 2 ^ (y.e - x.e).toNat

def d_sqrt2Hi : DyadicHi := DyadicHi.ofRat 14143 10000
def d_powHalfHi (n : Nat) : DyadicHi :=
  if n % 2 = 0 then DyadicHi.one.shift ((n / 2 : Nat) : Int)
  else d_sqrt2Hi.shift ((n / 2 : Nat) : Int)

theorem d_powHalfHi_sound (n : Nat) : powHalfHi n ≤ (d_powHalfHi n).toReal := by
  unfold powHalfHi d_powHalfHi; split_ifs with h
  · simpa only [DyadicHi.toReal_one, one_mul, zpow_natCast] using DyadicHi.shift_sound DyadicHi.one ((n / 2 : Nat) : Int)
  · have h1 : (14143 / 10000 : ℝ) ≤ d_sqrt2Hi.toReal := by
      simpa only [Nat.cast_ofNat] using DyadicHi.ofRat_sound 14143 10000 (by decide)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2))).trans
      (by simpa only [zpow_natCast] using DyadicHi.shift_sound d_sqrt2Hi ((n / 2 : Nat) : Int))

inductive BadSEntry where
  | k0 (a1 a2 m e : Nat)
  | k1Red (a1 a2 m e : Nat)
  | opt1 (a1 a2 m e : Nat) (wb : Bool)
  | opt2 (a1 a2 m e : Nat)
  | triv
  deriving Repr, DecidableEq

/-- `j` is a drop index checked by `GoodStack`. -/
def dropChecked (S : Nat) (pw : Nat → Nat) (j : Nat) : Prop :=
  1 ≤ j ∧ j < S ∧ pw j < (if j = 0 then 258 else pw (j - 1)) ∧ pw j < S - j + 1

/-- The previous checked drop `i - g` has width `pw i + 1`, so a first violation at `i` forces `g` `E` steps. -/
def gapOK (S : Nat) (pw : Nat → Nat) (i d g : Nat) : Prop :=
  g + 2 ≤ i ∧ 1 ≤ d ∧ 2 * min d (i / 2) + g ≤ i ∧ pw (i - g) = pw i + 1 ∧ dropChecked S pw (i - g)

def gapOKb (S : Nat) (pw : Nat → Nat) (i d g : Nat) : Bool :=
  decide (g + 2 ≤ i ∧ 1 ≤ d ∧ 2 * min d (i / 2) + g ≤ i ∧ pw (i - g) = pw i + 1 ∧
    (1 ≤ i - g ∧ i - g < S ∧ pw (i - g) < (if i - g = 0 then 258 else pw (i - g - 1)) ∧ pw (i - g) < S - (i - g) + 1))

theorem gapOKb_spec {S : Nat} {pw : Nat → Nat} {i d g : Nat} (h : gapOKb S pw i d g = true) : gapOK S pw i d g := by
  unfold gapOKb at h; unfold gapOK dropChecked; simpa using h

def dropGap (S : Nat) (pw : Nat → Nat) (i d : Nat) : Nat :=
  if gapOKb S pw i d 1 then 1 else if gapOKb S pw i d 2 then 2 else if gapOKb S pw i d 3 then 3 else 0

theorem dropGap_spec (S : Nat) (pw : Nat → Nat) (i d : Nat) :
    dropGap S pw i d = 0 ∨ (1 ≤ dropGap S pw i d ∧ gapOK S pw i d (dropGap S pw i d)) := by
  unfold dropGap
  split_ifs with h1 h2 h3
  · exact Or.inr ⟨le_rfl, gapOKb_spec h1⟩
  · exact Or.inr ⟨by norm_num, gapOKb_spec h2⟩
  · exact Or.inr ⟨by norm_num, gapOKb_spec h3⟩
  · exact Or.inl rfl

theorem badDrop_k0_zero_mono {i d d' g : Nat} (h : d ≤ d') : BadDrop_k0 i d g 0 ⊆ BadDrop_k0 i d' g 0 := by
  intro x hx
  unfold BadDrop_k0 BadDrop at *
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨⟨hx.1.1, (Nat.pow_le_pow_right (by decide) (by omega)).trans hx.1.2⟩, hx.2⟩

namespace HPoly
def bpInv4 : List (Nat × Nat) := [(1, 4), (2, 7), (1, 3), (1, 2), (1, 1), (2, 1), (4, 1), (1, 0)]

theorem evalH_qG4 (X Y : ℝ) : evalH [164, 514, 262] X Y = 262 * X ^ 2 + 514 * X * Y + 164 * Y ^ 2 := by
  simp [evalH]; ring

theorem evalH_xy4 (X Y : ℝ) : evalH [0, 1, 0] X Y = X * Y := by
  simp [evalH]

end HPoly

end
end ShorECDLP.Entrant.SkywalkTail485
