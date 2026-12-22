import ShorECDLP.Submission.Entrant.CornerWire

set_option Elab.async false

section MergePart_YBlinding
namespace ShorECDLP.Entrant.YBlinding
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. Secp256k1 `p = 2^256 - c` Uniformity & Windowed-Add Cardinality Bounds -/

/-- Secp256k1 Solinas complement `c = 2^32 + 977 = 2^256 - p`. -/
def cNat : Nat := 2 ^ 32 + 977

theorem p_add_cNat : ECDSAAdd.p + cNat = 2 ^ 256 := by
  unfold ECDSAAdd.p cNat
  decide

theorem cNat_lt_p : cNat < ECDSAAdd.p := by
  unfold ECDSAAdd.p cNat
  decide

theorem p_lt_two256 : ECDSAAdd.p < 2 ^ 256 := by
  have h := p_add_cNat
  unfold cNat at h
  omega

theorem p_pos : 0 < ECDSAAdd.p := by
  unfold ECDSAAdd.p
  decide

/-- Uniformity of `k ↦ Y + k * X` on `Fp` when `k` is drawn uniformly from `Fin (2^256)`.
    Events with `k ≥ p` contribute at most `cNat = 2^32 + 977` outcomes, and for `k < p`
    multiplication by `X ≠ 0` plus `Y` is a bijection on `Fp`. -/
theorem uniform_blind_bad_card (X Y : ECDSAAdd.Fp) (hX : X ≠ 0)
    (Bad : ECDSAAdd.Fp → Prop) [DecidablePred Bad] :
    (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
      ECDSAAdd.p ≤ k.val ∨ Bad (Y + (k.val : ECDSAAdd.Fp) * X))).card ≤
    cNat + (Finset.univ.filter Bad).card := by
  classical
  have hsub : Finset.univ.filter (fun k : Fin (2 ^ 256) =>
        ECDSAAdd.p ≤ k.val ∨ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) ⊆
      Finset.univ.filter (fun k : Fin (2 ^ 256) => ECDSAAdd.p ≤ k.val) ∪
      Finset.univ.filter (fun k : Fin (2 ^ 256) =>
        k.val < ECDSAAdd.p ∧ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hk ⊢
    by_cases hge : ECDSAAdd.p ≤ k.val
    · exact Or.inl hge
    · exact Or.inr ⟨Nat.lt_of_not_ge hge, hk.resolve_left hge⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · -- Count `{k : Fin (2^256) | p ≤ k.val}` via injection into `Fin cNat`
    let f : Fin (2 ^ 256) → Fin cNat := fun k =>
      if h : ECDSAAdd.p ≤ k.val then ⟨k.val - ECDSAAdd.p, by have := k.isLt; have := p_add_cNat; omega⟩
      else ⟨0, by unfold cNat; decide⟩
    have hinj : Set.InjOn f (Finset.univ.filter (fun k : Fin (2 ^ 256) => ECDSAAdd.p ≤ k.val) : Set (Fin (2 ^ 256))) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · -- Count `{k : Fin (2^256) | k.val < p ∧ Bad (Y + k * X)}` via injection `k ↦ Y + k * X` into `Bad`
    let g : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k => Y + (k.val : ECDSAAdd.Fp) * X
    have hmaps : Set.MapsTo g
        (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) : Set (Fin (2 ^ 256)))
        (Finset.univ.filter Bad : Set ECDSAAdd.Fp) := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.2
    have hinj : Set.InjOn g
        (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
          k.val < ECDSAAdd.p ∧ Bad (Y + (k.val : ECDSAAdd.Fp) * X)) : Set (Fin (2 ^ 256))) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hmul : (a.val : ECDSAAdd.Fp) * X = (b.val : ECDSAAdd.Fp) * X := add_left_cancel heq
      have hcast : (a.val : ECDSAAdd.Fp) = (b.val : ECDSAAdd.Fp) := mul_right_cancel₀ hX hmul
      have hval := congrArg ZMod.val hcast
      haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hval
      exact Fin.ext hval
    exact Finset.card_le_card_of_injOn g hmaps hinj

/-- Uniformity of `k ↦ Y + k + Δ` on `Fp` when `k` is drawn uniformly from `Fin (2^256)`. -/
theorem uniform_shift_bad_card (Y Δ : ECDSAAdd.Fp)
    (Bad : ECDSAAdd.Fp → Prop) [DecidablePred Bad] :
    (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
      ECDSAAdd.p ≤ k.val ∨ Bad (Y + (k.val : ECDSAAdd.Fp) + Δ))).card ≤
    cNat + (Finset.univ.filter Bad).card := by
  have h := uniform_blind_bad_card (1 : ECDSAAdd.Fp) (Y + Δ) one_ne_zero Bad
  refine le_trans (le_of_eq ?_) h
  apply congrArg Finset.card; ext k
  simp [Finset.mem_filter, mul_one, add_assoc, add_comm, add_left_comm]

/-- Sufficient condition for `(fk, fw)` windowed modular addition `(Y + Tmp) mod p` to match
    exact modular addition and exact carry-out uncomputation via `fk`-bit top compare. -/
def GoodWindowedAdd (fk fw : Nat) (Tmp Y : Nat) : Prop :=
  (Y + Tmp < ECDSAAdd.p ∨ 2 ^ 256 ≤ Y + Tmp) ∧
  cNat ≤ ((Y + Tmp) % ECDSAAdd.p) % 2 ^ fw ∧
  Y + 2 ^ (256 - fk) ≤ ECDSAAdd.p

instance (fk fw Tmp Y : Nat) : Decidable (GoodWindowedAdd fk fw Tmp Y) := by
  unfold GoodWindowedAdd; infer_instance

/-- Pure arithmetic soundness of `windowedModAdd` under `GoodWindowedAdd`. -/
theorem windowedModAdd_arith_exact {fk fw Tmp Y : Nat}
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : fw ≤ 256)
    (hTmp : Tmp < ECDSAAdd.p) (hY : Y < ECDSAAdd.p)
    (hgood : GoodWindowedAdd fk fw Tmp Y) :
    let sum257 := Y + Tmp
    let cout : Bool := decide (2 ^ 256 ≤ sum257)
    let r := sum257 % 2 ^ 256
    let lo_new := (r % 2 ^ fw + if cout then cNat else 0) % 2 ^ fw
    let y_out := (r / 2 ^ fw) * 2 ^ fw + lo_new
    y_out = (Y + Tmp) % ECDSAAdd.p ∧
    decide (y_out / 2 ^ (256 - fk) < Tmp / 2 ^ (256 - fk)) = cout := by
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  obtain ⟨hgap, hlo, htop⟩ := hgood
  have hcfw : cNat < 2 ^ fw := by
    have h1 : cNat < 2 ^ 34 := by unfold cNat; decide
    have h2 : 2 ^ 34 ≤ 2 ^ fw := Nat.pow_le_pow_right (by decide) hfw_lo
    omega
  have hpow_pos : 0 < 2 ^ fw := Nat.two_pow_pos fw
  have hshift_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos (256 - fk)
  dsimp only
  by_cases hc : 2 ^ 256 ≤ Y + Tmp
  · -- Carry-out = true: `Y + Tmp = 2^256 + r` with `r = (Y + Tmp) - 2^256 < p - cNat`
    have hcout : decide (2 ^ 256 ≤ Y + Tmp) = true := decide_eq_true hc
    simp only [hcout, ↓reduceIte]
    have hr_eq : (Y + Tmp) % 2 ^ 256 = Y + Tmp - 2 ^ 256 := by
      have hlt2 : Y + Tmp < 2 * 2 ^ 256 := by omega
      have hsub : Y + Tmp = (Y + Tmp - 2 ^ 256) + 2 ^ 256 := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hmodp : (Y + Tmp) % ECDSAAdd.p = (Y + Tmp - 2 ^ 256) + cNat := by
      have hsub : Y + Tmp = ((Y + Tmp - 2 ^ 256) + cNat) + ECDSAAdd.p := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    -- Prove `r % 2^fw + cNat < 2^fw` from `cNat ≤ (r + cNat) % 2^fw`
    have hr_lo_lt : ((Y + Tmp) % 2 ^ 256) % 2 ^ fw + cNat < 2 ^ fw := by
      rw [hr_eq]
      rw [hmodp] at hlo
      by_contra hge
      push_neg at hge
      have hlt2 : (Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat < 2 ^ fw + cNat :=
        Nat.add_lt_add_right (Nat.mod_lt _ hpow_pos) cNat
      have hmod_step : ((Y + Tmp - 2 ^ 256) + cNat) % 2 ^ fw =
          (Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat - 2 ^ fw := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt hcfw]
        have heq : (Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat =
            ((Y + Tmp - 2 ^ 256) % 2 ^ fw + cNat - 2 ^ fw) + 2 ^ fw := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hy_out : ((Y + Tmp) % 2 ^ 256) / 2 ^ fw * 2 ^ fw +
        (((Y + Tmp) % 2 ^ 256) % 2 ^ fw + cNat) % 2 ^ fw = (Y + Tmp) % ECDSAAdd.p := by
      rw [Nat.mod_eq_of_lt hr_lo_lt, hmodp, ← hr_eq, Nat.mul_comm _ (2 ^ fw)]
      have hdiv := Nat.div_add_mod ((Y + Tmp) % 2 ^ 256) (2 ^ fw)
      omega
    refine ⟨hy_out, ?_⟩
    rw [hy_out, decide_eq_true_iff]
    -- Show `y_out / 2^(256-fk) < Tmp / 2^(256-fk)` since `y_out + 2^(256-fk) ≤ Tmp`
    have hdiff : (Y + Tmp) % ECDSAAdd.p + 2 ^ (256 - fk) ≤ Tmp := by
      rw [hmodp]; omega
    have hdiv_le : ((Y + Tmp) % ECDSAAdd.p + 2 ^ (256 - fk)) / 2 ^ (256 - fk) ≤ Tmp / 2 ^ (256 - fk) :=
      Nat.div_le_div_right hdiff
    rw [Nat.add_div_right _ hshift_pos] at hdiv_le
    omega
  · -- Carry-out = false: `Y + Tmp < p`
    have hcout : decide (2 ^ 256 ≤ Y + Tmp) = false := decide_eq_false hc
    simp only [hcout, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hltp : Y + Tmp < ECDSAAdd.p := hgap.resolve_right hc
    have hr_eq : (Y + Tmp) % 2 ^ 256 = Y + Tmp := Nat.mod_eq_of_lt (by omega)
    have hmodp : (Y + Tmp) % ECDSAAdd.p = Y + Tmp := Nat.mod_eq_of_lt hltp
    have hy_out : ((Y + Tmp) % 2 ^ 256) / 2 ^ fw * 2 ^ fw +
        ((Y + Tmp) % 2 ^ 256) % 2 ^ fw % 2 ^ fw = (Y + Tmp) % ECDSAAdd.p := by
      rw [hr_eq, hmodp, Nat.mod_mod, Nat.mul_comm _ (2 ^ fw)]
      have hdiv := Nat.div_add_mod (Y + Tmp) (2 ^ fw)
      omega
    refine ⟨hy_out, ?_⟩
    rw [hy_out, hmodp, decide_eq_false_iff_not, Nat.not_lt]
    exact Nat.div_le_div_right (Nat.le_add_left Tmp Y)

/-- Cardinality of bad `Y : Fp` violating `GoodWindowedAdd fk fw Tmp Y.val`. -/
theorem windowedModAdd_bad_card {fk fw Tmp : Nat}
    (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256) (hTmp : Tmp < ECDSAAdd.p) :
    (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw Tmp z.val)).card ≤
    cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk) := by
  classical
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  let S1 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ECDSAAdd.p ≤ z.val + Tmp ∧ z.val + Tmp < 2 ^ 256)
  let S2 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ((z.val + Tmp) % ECDSAAdd.p) % 2 ^ fw < cNat)
  let S3 := Finset.univ.filter (fun z : ECDSAAdd.Fp => ECDSAAdd.p < z.val + 2 ^ (256 - fk))
  have hsub : Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw Tmp z.val) ⊆
      (S1 ∪ S2) ∪ S3 := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWindowedAdd, not_and_or,
      not_or, not_le, not_lt, Finset.mem_union, S1, S2, S3] at hz ⊢
    rcases hz with ⟨h1, h2⟩ | h2 | h3
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_
  · -- `|S1| ≤ cNat`: map `z ↦ z.val + Tmp - p ∈ Fin cNat`
    let f1 : ECDSAAdd.Fp → Fin cNat := fun z =>
      if h : ECDSAAdd.p ≤ z.val + Tmp ∧ z.val + Tmp < 2 ^ 256 then
        ⟨z.val + Tmp - ECDSAAdd.p, by omega⟩
      else ⟨0, by unfold cNat; decide⟩
    have hinj1 : Set.InjOn f1 (S1 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f1, ha, hb, and_self, ↓reduceDIte, Fin.mk.injEq] at heq
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f1 (fun _ _ => Finset.mem_univ _) hinj1
  · -- `|S2| ≤ cNat * 2^(256 - fw)`: inject `z ↦ (y / 2^fw) * cNat + (y % 2^fw) ∈ Fin (cNat * 2^(256 - fw))`
    let f2 : ECDSAAdd.Fp → Fin (cNat * 2 ^ (256 - fw)) := fun z =>
      let y := (z.val + Tmp) % ECDSAAdd.p
      if h : y % 2 ^ fw < cNat then
        ⟨(y / 2 ^ fw) * cNat + y % 2 ^ fw, by
          have hy_lt : y < 2 ^ 256 := (Nat.mod_lt _ p_pos).trans hplt
          have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by
            rw [← pow_add, Nat.add_sub_of_le hfw_hi]
          have hq : y / 2 ^ fw < 2 ^ (256 - fw) := Nat.div_lt_of_lt_mul (by linarith)
          have hmul : (y / 2 ^ fw + 1) * cNat ≤ 2 ^ (256 - fw) * cNat := Nat.mul_le_mul_right cNat hq
          have hcomm : 2 ^ (256 - fw) * cNat = cNat * 2 ^ (256 - fw) := Nat.mul_comm _ _
          have hadd : (y / 2 ^ fw) * cNat + cNat = (y / 2 ^ fw + 1) * cNat := by ring
          omega⟩
      else ⟨0, Nat.mul_pos (by unfold cNat; decide) (Nat.two_pow_pos _)⟩
    have hinj2 : Set.InjOn f2 (S2 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f2, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      have hcpos : 0 < cNat := by unfold cNat; decide
      have hdiv_eq : ((a.val + Tmp) % ECDSAAdd.p) / 2 ^ fw = ((b.val + Tmp) % ECDSAAdd.p) / 2 ^ fw := by
        have h1 := congrArg (· / cNat) heq
        dsimp only at h1
        rw [Nat.mul_comm _ cNat, Nat.mul_comm _ cNat, Nat.mul_add_div hcpos, Nat.mul_add_div hcpos,
          Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.add_zero, Nat.add_zero] at h1
        exact h1
      have hmod_eq : ((a.val + Tmp) % ECDSAAdd.p) % 2 ^ fw = ((b.val + Tmp) % ECDSAAdd.p) % 2 ^ fw := by
        rw [hdiv_eq] at heq; omega
      have hy_eq : (a.val + Tmp) % ECDSAAdd.p = (b.val + Tmp) % ECDSAAdd.p := by
        have hda := Nat.div_add_mod ((a.val + Tmp) % ECDSAAdd.p) (2 ^ fw)
        have hdb := Nat.div_add_mod ((b.val + Tmp) % ECDSAAdd.p) (2 ^ fw)
        rw [hdiv_eq, hmod_eq] at hda
        omega
      have hfp : a + (Tmp : ECDSAAdd.Fp) = b + (Tmp : ECDSAAdd.Fp) := by
        apply ZMod.val_injective ECDSAAdd.p
        rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hTmp]
        exact hy_eq
      exact add_right_cancel hfp
    have hcard := Finset.card_le_card_of_injOn f2 (fun _ _ => Finset.mem_univ _) hinj2
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  · -- `|S3| ≤ 2^(256 - fk)`: map `z ↦ p - 1 - z.val ∈ Fin (2^(256 - fk))`
    let f3 : ECDSAAdd.Fp → Fin (2 ^ (256 - fk)) := fun z =>
      if h : ECDSAAdd.p < z.val + 2 ^ (256 - fk) then
        ⟨ECDSAAdd.p - 1 - z.val, by have := z.val_lt; omega⟩
      else ⟨0, Nat.two_pow_pos _⟩
    have hinj3 : Set.InjOn f3 (S3 : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S3, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [f3, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      have ha' := a.val_lt; have hb' := b.val_lt
      exact (ZMod.val_injective ECDSAAdd.p) (by omega)
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn f3 (fun _ _ => Finset.mem_univ _) hinj3

/-! ## Section 2. Free Coin Sampling & Zero-T Classical Computation in `Straight` -/

/-- Sample `m` independent uniform classical bits into `history` by calling `Straight.measure w`
    `m` times on a clean `|0⟩` wire `w`. Uses `0` T-model gates, `0` gateSlots, and leaves `w = false`. -/
def sampleUniformBits {n : Nat} (w : Wire) : (m : Nat) → (start : Nat) → Straight n start (start + m)
  | 0, _ => .done
  | m + 1, start =>
      .measure w (castFinish (by omega) (sampleUniformBits w m (start + 1)))

theorem sampleUniformBits_wellFormed {n : Nat} (w : Wire) (m start : Nat) :
    (sampleUniformBits (n := n) w m start).WellFormed := by
  induction m generalizing start with
  | zero => trivial
  | succ m ih =>
    simpa only [sampleUniformBits, Straight.WellFormed, castFinish_wellFormed] using ih (start + 1)

theorem sampleUniformBits_tCount {n : Nat} (w : Wire) (m start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((sampleUniformBits (n := n) w m start).instantiate read h).tCount = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [sampleUniformBits, Straight.instantiate, AdaptiveCircuit.tCount,
      castFinish_instantiate, ih, max_self]

theorem sampleUniformBits_slots {n : Nat} (w : Wire) (m start : Nat) :
    (sampleUniformBits (n := n) w m start).gateSlots = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simpa only [sampleUniformBits, Straight.gateSlots, castFinish_gateSlots] using ih (start + 1)

private def preBranch (outcome : Option Bool) (before : State →ₗ[ℂ] State) (b : InstrumentBranch) :
    InstrumentBranch :=
  ⟨outcome.toList ++ b.history, b.kraus.comp before⟩

theorem castFinish_removed_eq {n s e f : Nat} (cutoff : Nat) (h : e = f) (p : Straight n s e) :
    removed cutoff (castFinish h p) = removed cutoff p := by
  subst h; rfl

theorem castFinish_wires_eq {n s e f : Nat} (h : e = f) (p : Straight n s e) :
    ChallengeMigration.straightWires (castFinish h p) = ChallengeMigration.straightWires p := by
  subst h; rfl

private theorem forall₂_append_mk {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

theorem applyGate_H_sq (w : Wire) (ψ : State) :
    applyGate (.H w) (applyGate (.H w) ψ) = ψ := by
  classical
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [hsingle, map_smul, map_smul]
    congr 1
    rw [applyGate_H_ket, map_add, map_smul, map_smul, applyGate_H_ket, applyGate_H_ket]
    have hupd_ov (a b : Bool) : s[w ↦ a][w ↦ b] = s[w ↦ b] := by
      funext u; by_cases h : u = w
      · subst h; simp
      · simp [upd, h]
    have hinv : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    rw [hupd_ov, hupd_ov, hupd_ov, hupd_ov, upd_same, upd_same]
    have hs_eq (b : Bool) (hb : s w = b) : s[w ↦ b] = s := by
      funext u; by_cases h : u = w
      · subst h; simp [hb]
      · simp [upd, h]
    cases hsw : s w with
    | false =>
      rw [hs_eq false hsw]
      ext u
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, one_mul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linear_combination (ket s u) * hinv + (ket s u) * hinv
    | true =>
      rw [hs_eq true hsw]
      ext u
      simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, one_mul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linear_combination (ket s u) * hinv + (ket s u) * hinv

theorem applyGate_X_sq (w : Wire) (ψ : State) :
    applyGate (.X w) (applyGate (.X w) ψ) = ψ := by
  classical
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp [iha, ihb]
  | single s c =>
    have hsingle : Finsupp.single s c = c • ket s := by ext u; simp [ket]
    rw [hsingle, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket]
    have hu : (s[w ↦ !s w])[w ↦ !s[w ↦ !s w] w] = s := by
      funext u; by_cases h : u = w
      · subst h; simp
      · simp [upd, h]
    rw [hu]

theorem sampleUniformBits_removed {n : Nat} (cutoff : Nat) (w : Wire) (m start : Nat) :
    removed cutoff (sampleUniformBits (n := n) w m start) = 0 := by
  induction m generalizing start with
  | zero => rfl
  | succ m ih =>
    simpa only [sampleUniformBits, removed, castFinish_removed_eq] using ih (start + 1)

theorem sampleUniformBits_wires {n : Nat} (w : Wire) (m start : Nat) :
    ChallengeMigration.straightWires (sampleUniformBits (n := n) w m start) ⊆ [w] := by
  induction m generalizing start with
  | zero => intro u hu; cases hu
  | succ m ih =>
    intro u hu
    simp only [sampleUniformBits, ChallengeMigration.straightWires, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact List.mem_singleton_self u
    · rw [castFinish_wires_eq] at hu
      exact ih (start + 1) hu

/-- Exact `xResetKraus` on any state supported on `s w = false`. -/
theorem xResetKraus_on_clean (w : Wire) (out : Bool) (ψ : State)
    (hψ : SupportedOn (fun s => s w = false) ψ) :
    xResetKraus w out ψ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]
      exact hc
    have htw : t w = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]
      exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    have hupd : t[w ↦ false] = t := by
      funext u; by_cases hu : u = w
      · subst hu; simp [htw]
      · simp [upd, hu]
    rw [map_add, smul_add, ih hg_supp, hsingle, map_smul, xResetKraus_ket, htw, hupd]
    simp [xResetCoeff, smul_smul, mul_comm]

/-- Exact branch list of `sampleUniformBits w m`: `2^m` branches corresponding to `fourierOutcomes m`,
    each acting as `(1 / √2)^m • Id` on every state supported on `s w = false`. -/
theorem sampleUniformBits_run {n : Nat} (w : Wire) (m start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    List.Forall₂
      (fun b bits =>
        b.history = bits ∧
        ∀ ψ : State, SupportedOn (fun s => s w = false) ψ →
          b.kraus ψ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) • ψ)
      ((sampleUniformBits (n := n) w m start).instantiate read h).run
      (fourierOutcomes m) := by
  induction m generalizing start with
  | zero =>
    simp only [sampleUniformBits, Straight.instantiate, AdaptiveCircuit.run, fourierOutcomes,
      List.forall₂_cons, List.forall₂_nil_left_iff, pow_zero, one_smul, and_true, true_and]
    exact fun _ _ => rfl
  | succ m ih =>
    have h0 := ih (start + 1) (Fin.lastCases false h)
    have h1 := ih (start + 1) (Fin.lastCases true h)
    have hstep (out : Bool) {l : List InstrumentBranch} {os : List (List Bool)}
        (hl : List.Forall₂
          (fun b bits =>
            b.history = bits ∧
            ∀ ψ : State, SupportedOn (fun s => s w = false) ψ →
              b.kraus ψ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m) • ψ) l os) :
        List.Forall₂
          (fun b bits =>
            b.history = bits ∧
            ∀ ψ : State, SupportedOn (fun s => s w = false) ψ →
              b.kraus ψ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1)) • ψ)
          (l.map (preBranch (some out) (xResetKraus w out)))
          (os.map (out :: ·)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hl.imp (fun b bits ⟨hhist, hkr⟩ => ⟨?_, ?_⟩)
      · simp [preBranch, hhist]
      · intro ψ hψ
        simp only [preBranch, LinearMap.comp_apply]
        rw [xResetKraus_on_clean w out ψ hψ, map_smul, hkr ψ hψ, smul_smul, pow_succ']
    change List.Forall₂ _
      (((castFinish _ (sampleUniformBits w m (start + 1))).instantiate read (Fin.lastCases false h)).run.map
          (preBranch (some false) (xResetKraus w false)) ++
       ((castFinish _ (sampleUniformBits w m (start + 1))).instantiate read (Fin.lastCases true h)).run.map
          (preBranch (some true) (xResetKraus w true)))
      ((fourierOutcomes m).map (false :: ·) ++ (fourierOutcomes m).map (true :: ·))
    simp only [castFinish_instantiate]
    exact forall₂_append_mk (hstep false h0) (hstep true h1)

/-- Z-basis computational measurement & reset to `|0⟩` via `H w; Straight.measure w`.
    Costs `0` T-model gates, `1` gateSlot, `1` measurement. -/
def zMeasureBit {n : Nat} (w : Wire) (start : Nat) : Straight n start (start + 1) :=
  .gate (.literal (.H w)) (.measure w .done)

theorem zMeasureBit_wellFormed {n : Nat} (w : Wire) (start : Nat) :
    (zMeasureBit (n := n) w start).WellFormed := ⟨trivial, trivial⟩

theorem zMeasureBit_tCount {n : Nat} (w : Wire) (start : Nat)
    (read : ConstantBit n → Bool) (h : Fin start → Bool) :
    ((zMeasureBit (n := n) w start).instantiate read h).tCount = 0 := rfl

theorem zMeasureBit_slots {n : Nat} (w : Wire) (start : Nat) :
    (zMeasureBit (n := n) w start).gateSlots = 1 := rfl

theorem zMeasureBit_removed {n : Nat} (cutoff : Nat) (w : Wire) (start : Nat) :
    removed cutoff (zMeasureBit (n := n) w start) = 0 := rfl

theorem zMeasureBit_wires {n : Nat} (w : Wire) (start : Nat) :
    ChallengeMigration.straightWires (zMeasureBit (n := n) w start) ⊆ [w] := by
  intro u hu
  simp only [zMeasureBit, ChallengeMigration.straightWires, templateGateWires, gateWires,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> exact List.mem_singleton_self u

/-- Exact action of `H w` followed by `xResetKraus w out` on a ket:
    amplitude `1` when `s w = out`, amplitude `0` otherwise, resetting `w` to `false`. -/
theorem xResetKraus_H_ket (w : Wire) (out : Bool) (s : BasisState) :
    xResetKraus w out (applyGate (.H w) (ket s)) =
      if s w = out then ket (s[w ↦ false]) else 0 := by
  unfold xResetKraus
  simp only [LinearMap.comp_apply]
  rw [applyGate_H_sq w (ket s), projectZ_ket]
  split_ifs with heq
  · cases out with
    | false =>
      have hsf : s w = false := heq
      have hupd : s[w ↦ false] = s := by
        funext u; by_cases hu : u = w
        · subst hu; simp [hsf]
        · simp [upd, hu]
      simp [resetCircuit, hupd]
    | true =>
      have hst : s w = true := heq
      have hupd : s[w ↦ !s w] = s[w ↦ false] := by
        funext u; by_cases hu : u = w
        · subst hu; simp [hst]
        · simp [upd, hu]
      simp [resetCircuit, onKet, hupd]
  · simp

theorem xResetKraus_H_on_supported (w : Wire) (v out : Bool) (ψ : State)
    (hψ : SupportedOn (fun s => s w = v) ψ) :
    xResetKraus w out (applyGate (.H w) ψ) =
      (if v = out then (1 : ℂ) else 0) • Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]
      exact hc
    have htw : t w = v := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = v) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]
      exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, map_add, map_add, smul_add, ih hg_supp, hsingle, map_smul, map_smul,
      xResetKraus_H_ket, htw, map_smul]
    have hlket : Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (ket t) = ket (t[w ↦ false]) := by
      simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hlket]
    split_ifs <;> simp

/-- Soundness predicate for a zero-T classical history-extension program `p : Straight n s e`
    using scratch wires `(cl0, cl1)` and extending history deterministically via `eval`. -/
structure ClSound {n s e : Nat} (cl0 cl1 : Wire) (p : Straight n s e)
    (eval : (Fin s → Bool) → (Fin e → Bool)) : Prop where
  wf : p.WellFormed
  t0 : ∀ read h, (p.instantiate read h).tCount = 0
  rem0 : removed 21 p = 0
  wires : ChallengeMigration.straightWires p ⊆ [cl0, cl1]
  run_ok : ∀ read (h : Fin s → Bool),
    ∃ cs : List ℂ,
      List.Forall₂
        (fun b c =>
          (c ≠ 0 → ChallengeMigration.historyAfter e h b.history = eval h) ∧
          ∀ ψ : State, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
            b.kraus ψ = c • ψ)
        (p.instantiate read h).run cs ∧
      (cs.map Complex.normSq).sum = 1

/-- Bundle a zero-T classical history-extension program from cursor `s` to `e` (`s ≤ e`)
    with its deterministic evaluator, prefix preservation, and soundness proof. -/
structure ClOp (n : Nat) (cl0 cl1 : Wire) (s e : Nat) where
  hle : s ≤ e
  prog : Straight n s e
  eval : (Fin s → Bool) → (Fin e → Bool)
  pres : ∀ (h : Fin s → Bool) (i : Fin s), eval h (Fin.castLE hle i) = h i
  sound : ClSound cl0 cl1 prog eval

/-- Cast the endpoint of a `ClOp` along an arithmetic equality `e₁ = e₂`. -/
def ClOp.castEnd {n s e₁ e₂ : Nat} {cl0 cl1 : Wire} (heq : e₁ = e₂)
    (a : ClOp n cl0 cl1 s e₁) : ClOp n cl0 cl1 s e₂ := by
  subst heq; exact a

@[simp] theorem ClOp.castEnd_eval {n s e₁ e₂ : Nat} {cl0 cl1 : Wire} (heq : e₁ = e₂)
    (a : ClOp n cl0 cl1 s e₁) (h : Fin s → Bool) (i : Fin e₂) :
    (a.castEnd heq).eval h i = a.eval h (Fin.cast heq.symm i) := by
  subst heq; rfl

@[simp] theorem lastCases_castLE_succ {k : Nat} (b : Bool) (g : Fin k → Bool) (i : Fin k) :
    Fin.lastCases b g (Fin.castLE (Nat.le_succ k) i) = g i := by
  change Fin.lastCases b g (Fin.castSucc i) = g i
  exact Fin.lastCases_castSucc i

@[simp] theorem lastCases_mk_lt {k : Nat} (b : Bool) (g : Fin k → Bool) (j : Nat) (hj : j < k) :
    Fin.lastCases b g ⟨j, Nat.lt_succ_of_lt hj⟩ = g ⟨j, hj⟩ := by
  change Fin.lastCases b g (Fin.castSucc ⟨j, hj⟩) = g ⟨j, hj⟩
  exact Fin.lastCases_castSucc ⟨j, hj⟩

@[simp] theorem lastCases_mk_eq {k : Nat} (b : Bool) (g : Fin k → Bool) :
    Fin.lastCases b g ⟨k, Nat.lt_succ_self k⟩ = b := by
  change Fin.lastCases b g (Fin.last k) = b
  exact Fin.lastCases_last

theorem lastCases_mk {k : Nat} (b : Bool) (g : Fin k → Bool) (j : Nat) (hjk : j < k + 1) :
    Fin.lastCases b g ⟨j, hjk⟩ = if hj : j < k then g ⟨j, hj⟩ else b := by
  by_cases hj : j < k
  · simp only [hj, ↓reduceDIte]
    exact lastCases_mk_lt b g j hj
  · have heq : j = k := by omega
    subst heq
    simp only [lt_irrefl, ↓reduceDIte]
    exact lastCases_mk_eq b g

theorem historyAfter_append_eq {s m e : Nat} (h : Fin s → Bool) (b1 b2 : List Bool)
    (hb1 : s + b1.length = m) :
    ChallengeMigration.historyAfter e (ChallengeMigration.historyAfter m h b1) b2 =
      ChallengeMigration.historyAfter e h (b1 ++ b2) := by
  funext i
  simp only [ChallengeMigration.historyAfter]
  have hof : List.ofFn (ChallengeMigration.historyAfter m h b1) = List.ofFn h ++ b1 := by
    apply List.ext_getElem
    · simp [hb1]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, ChallengeMigration.historyAfter, List.getD_eq_getElem?_getD]
      have hlt : k < (List.ofFn h ++ b1).length := by
        simp only [List.length_ofFn] at hk1
        simp [hb1]; exact hk1
      simp [List.getElem?_eq_getElem hlt]
  rw [hof, List.append_assoc]

theorem straight_append_tCount_le {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (B : Nat)
    (hq : ∀ h', (q.instantiate read h').tCount ≤ B) :
    ((p.append q).instantiate read h).tCount ≤ (p.instantiate read h).tCount + B := by
  induction p with
  | done => simpa [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] using hq h
  | gate g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    have := ih q h hq; omega
  | recordGate i v g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    have := ih q h hq; omega
  | measure w p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount]
    exact max_le
      ((ih q (Fin.lastCases false h) hq).trans (Nat.add_le_add_right (le_max_left _ _) B))
      ((ih q (Fin.lastCases true h) hq).trans (Nat.add_le_add_right (le_max_right _ _) B))

theorem straight_append_wf {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (hp : p.WellFormed) (hq : q.WellFormed) : (p.append q).WellFormed := by
  induction p with
  | done => exact hq
  | gate g p ih => exact ⟨hp.1, ih q hp.2 hq⟩
  | recordGate i v g p ih => exact ⟨hp.1, ih q hp.2 hq⟩
  | measure w p ih => exact ih q hp hq

theorem straight_append_removed {n s m e : Nat} (cutoff : Nat) (p : Straight n s m) (q : Straight n m e) :
    removed cutoff (p.append q) = removed cutoff p + removed cutoff q := by
  induction p with
  | done => simp [Straight.append, removed]
  | gate g p ih => cases g <;> simp [Straight.append, removed, ih q, Nat.add_assoc]
  | recordGate i v g p ih => simp [Straight.append, removed, ih q, Nat.add_assoc]
  | measure w p ih => exact ih q

theorem straight_append_wires {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    ChallengeMigration.straightWires (p.append q) =
      ChallengeMigration.straightWires p ++ ChallengeMigration.straightWires q := by
  induction p with
  | done => rfl
  | gate g p ih => simp [Straight.append, ChallengeMigration.straightWires, ih q, List.append_assoc]
  | recordGate i v g p ih => simp [Straight.append, ChallengeMigration.straightWires, ih q, List.append_assoc]
  | measure w p ih => simp [Straight.append, ChallengeMigration.straightWires, ih q]

theorem straight_run_hist_len {n s e : Nat} (p : Straight n s e) (read : ConstantBit n → Bool)
    (h : Fin s → Bool) (b : InstrumentBranch) (hb : b ∈ (p.instantiate read h).run) :
    s + b.history.length = e := by
  induction p generalizing b with
  | done =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_singleton] at hb
    subst hb; simp
  | gate g p ih =>
    change b ∈ (p.instantiate read h).run.map (preBranch none (Quantum.run (g.instantiate read))) at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    simpa [preBranch] using ih h b' hb'
  | recordGate i v g p ih =>
    change b ∈ (p.instantiate read h).run.map (preBranch none (Quantum.run (if h i = v then [g] else []))) at hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    simpa [preBranch] using ih h b' hb'
  | measure w p ih =>
    change b ∈ (p.instantiate read (Fin.lastCases false h)).run.map (preBranch (some false) (xResetKraus w false)) ++
               (p.instantiate read (Fin.lastCases true h)).run.map (preBranch (some true) (xResetKraus w true)) at hb
    rw [List.mem_append, List.mem_map, List.mem_map] at hb
    rcases hb with ⟨b', hb', rfl⟩ | ⟨b', hb', rfl⟩
    · have := ih (Fin.lastCases false h) b' hb'
      simp [preBranch] at this ⊢; omega
    · have := ih (Fin.lastCases true h) b' hb'
      simp [preBranch] at this ⊢; omega

/-- Composing two `List.Forall₂` branch-amplitude witnesses via `flatMap`/`map` with membership. -/
theorem forall2_flatMap_seq {α β : Type} {P : α → ℂ → Prop} {Q : α → β → ℂ → Prop}
    {R : α → β → ℂ → Prop}
    (xs : List α) (cs1 : List ℂ) (f : α → List β) (g : α → β → β)
    (h1 : List.Forall₂ P xs cs1)
    (h2 : ∀ x ∈ xs, ∀ c1, P x c1 → ∃ cs2 : List ℂ, List.Forall₂ (Q x) (f x) cs2 ∧
      (cs2.map Complex.normSq).sum = 1 ∧ ∀ y c2, Q x y c2 → R x y (c1 * c2)) :
    ∃ cs : List ℂ,
      List.Forall₂ (fun z c => ∃ x y, z = g x y ∧ R x y c)
        (xs.flatMap (fun x => (f x).map (g x))) cs ∧
      (cs.map Complex.normSq).sum = (cs1.map Complex.normSq).sum := by
  induction h1 with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | @cons x c1 xs' cs1' hx _ ih =>
    obtain ⟨cs2, hq2, hsum2, hR⟩ := h2 x List.mem_cons_self c1 hx
    obtain ⟨cs_rest, hrest, hsum_rest⟩ := ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
    refine ⟨cs2.map (c1 * ·) ++ cs_rest, ?_, ?_⟩
    · simp only [List.flatMap_cons]
      apply forall₂_append_mk _ hrest
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hq2.imp (fun y c2 hy => ⟨x, y, rfl, hR y c2 hy⟩)
    · rw [List.map_append, List.sum_append, hsum_rest, List.map_cons, List.sum_cons]
      congr 1
      have hmul : (cs2.map (c1 * ·)).map Complex.normSq = cs2.map (fun c2 => Complex.normSq c1 * Complex.normSq c2) := by
        simp [List.map_map, Function.comp_def, map_mul]
      rw [hmul]
      have hpull : ∀ l : List ℂ, (l.map (fun c2 => Complex.normSq c1 * Complex.normSq c2)).sum =
          Complex.normSq c1 * (l.map Complex.normSq).sum := by
        intro l; induction l with
        | nil => simp
        | cons u us ihu => simp [ihu, mul_add]
      rw [hpull, hsum2, mul_one]

/-- Sequential composition of two `ClOp` classical history extensions. -/
def ClOp.seq {n s m e : Nat} {cl0 cl1 : Wire}
    (a : ClOp n cl0 cl1 s m) (b : ClOp n cl0 cl1 m e) : ClOp n cl0 cl1 s e where
  hle := a.hle.trans b.hle
  prog := a.prog.append b.prog
  eval := fun h => b.eval (a.eval h)
  pres := fun h i => by
    have h1 := b.pres (a.eval h) (Fin.castLE a.hle i)
    have h2 := a.pres h i
    simpa only [Fin.castLE_castLE] using h1.trans h2
  sound := by
    refine ⟨straight_append_wf a.prog b.prog a.sound.wf b.sound.wf, ?_, ?_, ?_, ?_⟩
    · intro read h
      have hle := straight_append_tCount_le a.prog b.prog read h 0 (fun h' => le_of_eq (b.sound.t0 read h'))
      rw [a.sound.t0 read h] at hle
      omega
    · rw [straight_append_removed, a.sound.rem0, b.sound.rem0]
    · intro u hu
      rw [straight_append_wires, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact a.sound.wires h1
      · exact b.sound.wires h2
    · intro read h
      rw [ChallengeMigration.straight_append_run_history]
      obtain ⟨cs1, hal1, hsum1⟩ := a.sound.run_ok read h
      obtain ⟨cs, hal, hsum⟩ := forall2_flatMap_seq
        (a.prog.instantiate read h).run cs1
        (fun br => (b.prog.instantiate read (ChallengeMigration.historyAfter m h br.history)).run)
        (fun br d => br.seq d)
        hal1
        (R := fun br d c =>
          (c ≠ 0 → ChallengeMigration.historyAfter e h (br.history ++ d.history) = b.eval (a.eval h)) ∧
          ∀ ψ : State, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
            (br.seq d).kraus ψ = c • ψ)
        (fun br hbr c1 ⟨ha_ev, ha_kr⟩ => by
          obtain ⟨cs2, hal2, hsum2⟩ := b.sound.run_ok read (ChallengeMigration.historyAfter m h br.history)
          have hlen := straight_run_hist_len a.prog read h br hbr
          refine ⟨cs2, hal2, hsum2, fun d c2 ⟨hb_ev, hb_kr⟩ => ⟨?_, ?_⟩⟩
          · intro hne
            have hc1 : c1 ≠ 0 := left_ne_zero_of_mul hne
            have hc2 : c2 ≠ 0 := right_ne_zero_of_mul hne
            rw [← historyAfter_append_eq h br.history d.history hlen, hb_ev hc2, ha_ev hc1]
          · intro ψ hψ
            simp only [InstrumentBranch.seq, LinearMap.comp_apply]
            rw [ha_kr ψ hψ, map_smul, hb_kr ψ hψ, smul_smul, mul_comm c1 c2])
      refine ⟨cs, hal.imp (fun z c ⟨br, d, hz, hR⟩ => ?_), hsum.trans hsum1⟩
      subst hz
      exact hR

@[simp] theorem ClOp.seq_eval {n s m e : Nat} {cl0 cl1 : Wire}
    (a : ClOp n cl0 cl1 s m) (b : ClOp n cl0 cl1 m e) (h : Fin s → Bool) :
    (a.seq b).eval h = b.eval (a.eval h) := rfl

/-- Empty no-op `ClOp`. -/
def clNop {n : Nat} (cl0 cl1 : Wire) (s : Nat) : ClOp n cl0 cl1 s s where
  hle := le_rfl
  prog := .done
  eval := id
  pres := fun _ _ => rfl
  sound := by
    refine ⟨trivial, fun _ _ => rfl, rfl, (fun _ h => by cases h), fun _ h => ?_⟩
    refine ⟨[1], ?_, by simp⟩
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.forall₂_cons, List.forall₂_nil_left_iff,
      and_true]
    exact ⟨fun _ => ChallengeMigration.historyAfter_nil h, fun ψ _ => by simp⟩

/-- Helper: applying a literal single-qubit `X w` flips `w` on supported states. -/
theorem applyGate_X_supported (w : Wire) (v : Bool) (ψ : State)
    (hψ : SupportedOn (fun s => s w = v) ψ) :
    SupportedOn (fun s => s w = !v) (applyGate (.X w) ψ) := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have htw : t w = v := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = v) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    intro u hu
    rw [map_add, Finsupp.add_apply] at hu
    by_cases hg0 : (applyGate (.X w) g) u = 0
    · rw [hg0, add_zero, hsingle, map_smul, applyGate_X_ket, Finsupp.smul_apply] at hu
      have hket : ket (t[w ↦ !t w]) u ≠ 0 := fun e => hu (by simp [e])
      have hueq : u = t[w ↦ !t w] := by
        by_contra hne; exact hket (ket_ne (Ne.symm hne))
      rw [hueq, upd_same, htw]
    · exact ih hg_supp u hg0

theorem lmapDomain_upd_X_cancel (w : Wire) (ψ : State)
    (hψ : SupportedOn (fun s => s w = false) ψ) :
    Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (applyGate (.X w) ψ) = ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have htw : t w = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, map_add, ih hg_supp, hsingle, map_smul, applyGate_X_ket, map_smul]
    have hlket : Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (ket (t[w ↦ !t w])) = ket t := by
      have hupd : (t[w ↦ !t w])[w ↦ false] = t := by
        funext u; by_cases hu : u = w
        · subst hu; simp [htw]
        · simp [upd, hu]
      simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hupd]
    rw [hlket]

theorem lmapDomain_upd_id (w : Wire) (ψ : State)
    (hψ : SupportedOn (fun s => s w = false) ψ) :
    Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) ψ = ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have htw : t w = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun s => s w = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, ih hg_supp, hsingle, map_smul]
    have hlket : Finsupp.lmapDomain ℂ ℂ (fun s => s[w ↦ false]) (ket t) = ket t := by
      have hupd : t[w ↦ false] = t := by
        funext u; by_cases hu : u = w
        · subst hu; simp [htw]
        · simp [upd, hu]
      simp [ket, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hupd]
    rw [hlket]

/-- Emit a single deterministic classical bit `b : Bool` computed by a `ClSound` prefix on `cl0`?
    Even simpler: direct `clEmitBit` helper for 1-bit `zMeasureBit` preceded by `X cl0` iff `v = true`. -/
private theorem zMeasureBit_after_val {n s : Nat} (cl0 cl1 w : Wire) (hw : w = cl0 ∨ w = cl1)
    (v : Bool) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (U : State →ₗ[ℂ] State)
    (hU_supp : ∀ ψ, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
      SupportedOn (fun st => st w = v) (U ψ))
    (hU_reset : ∀ ψ, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
      Finsupp.lmapDomain ℂ ℂ (fun st => st[w ↦ false]) (U ψ) = ψ) :
    ∃ cs : List ℂ,
      List.Forall₂
        (fun b c =>
          (c ≠ 0 → ChallengeMigration.historyAfter (s + 1) h b.history = Fin.lastCases v h) ∧
          ∀ ψ : State, SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) ψ →
            b.kraus (U ψ) = c • ψ)
        ((zMeasureBit (n := n) w s).instantiate read h).run cs ∧
      (cs.map Complex.normSq).sum = 1 := by
  refine ⟨[if v then 0 else 1, if v then 1 else 0], ?_, ?_⟩
  · let b0 := preBranch none (Quantum.run [.H w]) (preBranch (some false) (xResetKraus w false) ⟨[], LinearMap.id⟩)
    let b1 := preBranch none (Quantum.run [.H w]) (preBranch (some true) (xResetKraus w true) ⟨[], LinearMap.id⟩)
    have hrun : ((zMeasureBit (n := n) w s).instantiate read h).run = [b0, b1] := rfl
    rw [hrun]
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, b0, b1, preBranch, Option.toList_none,
      Option.toList_some, List.nil_append, List.singleton_append, and_true]
    constructor
    · refine ⟨fun hne => ?_, fun ψ hψ => ?_⟩
      · cases v with
        | false =>
          rw [← ChallengeMigration.historyAfter_cons, ChallengeMigration.historyAfter_nil]
        | true => simp at hne
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, Quantum.run_singleton]
        rw [xResetKraus_H_on_supported w v false (U ψ) (hU_supp ψ hψ), hU_reset ψ hψ]
        cases v <;> simp
    · refine ⟨fun hne => ?_, fun ψ hψ => ?_⟩
      · cases v with
        | false => simp at hne
        | true =>
          rw [← ChallengeMigration.historyAfter_cons, ChallengeMigration.historyAfter_nil]
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, Quantum.run_singleton]
        rw [xResetKraus_H_on_supported w v true (U ψ) (hU_supp ψ hψ), hU_reset ψ hψ]
  · cases v <;> simp

/-- Emit classical constant bit `b : Bool` into history slot `s` (`0` T-model). -/
def clConst {n : Nat} (cl0 cl1 : Wire) (s : Nat) (b : Bool) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog := if b then .gate (.literal (.X cl0)) (zMeasureBit cl0 s) else zMeasureBit cl0 s
  eval := fun h => Fin.lastCases b h
  pres := fun h i => lastCases_castLE_succ b h i
  sound := by
    cases b with
    | false =>
      refine ⟨zMeasureBit_wellFormed cl0 s, fun _ _ => rfl, rfl,
        (zMeasureBit_wires cl0 s).trans (by simp), fun read h => ?_⟩
      simpa using zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h LinearMap.id
        (fun ψ hψ u hu => (hψ u hu).1)
        (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
    | true =>
      refine ⟨⟨trivial, zMeasureBit_wellFormed cl0 s⟩, fun _ _ => rfl, rfl, ?_, fun read h => ?_⟩
      · intro u hu
        simp only [↓reduceIte, ChallengeMigration.straightWires, templateGateWires, gateWires,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at hu
        rcases hu with rfl | hu
        · simp
        · have h' := zMeasureBit_wires cl0 s hu; simp at h'; subst h'; simp
      · change ∃ cs, List.Forall₂ _ (((zMeasureBit (n := n) cl0 s).instantiate read h).run.map
            (preBranch none (Quantum.run [.X cl0]))) cs ∧ _
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨?_, ?_⟩)), hsum⟩
        · simpa [preBranch] using hev
        · intro ψ hψ
          simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton] using hkr ψ hψ

/-- Emit classical negation `!h i` into history slot `s` (`0` T-model). -/
def clNot {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i : Fin s) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog := .gate (.literal (.X cl0)) (.recordGate i true (.X cl0) (zMeasureBit cl0 s))
  eval := fun h => Fin.lastCases (!h i) h
  pres := fun h k => lastCases_castLE_succ (!h i) h k
  sound := by
    refine ⟨⟨trivial, ⟨trivial, zMeasureBit_wellFormed cl0 s⟩⟩, ?_, rfl, ?_, fun read h => ?_⟩
    · intro read h
      simp only [Straight.instantiate, TemplateGate.instantiate, AdaptiveCircuit.tCount, zMeasureBit_tCount]
      split_ifs <;> rfl
    · intro u hu
      simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | hu
      · simp
      · simp
      · have h' := zMeasureBit_wires cl0 s hu; simp at h'; subst h'; simp
    · change ∃ cs, List.Forall₂ _ ((((zMeasureBit (n := n) cl0 s).instantiate read h).run.map
          (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))).map
            (preBranch none (Quantum.run [.X cl0]))) cs ∧ _
      rw [List.map_map]
      cases hi : h i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨?_, ?_⟩)), hsum⟩
        · simpa [preBranch] using hev
        · intro ψ hψ
          simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton] using hkr ψ hψ
      | true =>
        simp only [↓reduceIte, Bool.not_true]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h
          LinearMap.id
          (fun ψ hψ u hu => (hψ u hu).1)
          (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨?_, ?_⟩)), hsum⟩
        · simpa [preBranch] using hev
        · intro ψ hψ
          simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton, applyGate_X_sq] using hkr ψ hψ

/-- Emit classical XOR `h i ^^ h j` into history slot `s` (`0` T-model). -/
def clXor {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog := .recordGate i true (.X cl0) (.recordGate j true (.X cl0) (zMeasureBit cl0 s))
  eval := fun h => Fin.lastCases (h i ^^ h j) h
  pres := fun h k => lastCases_castLE_succ (h i ^^ h j) h k
  sound := by
    refine ⟨⟨trivial, ⟨trivial, zMeasureBit_wellFormed cl0 s⟩⟩, ?_, rfl, ?_, fun read h => ?_⟩
    · intro read h
      simp only [Straight.instantiate, AdaptiveCircuit.tCount, zMeasureBit_tCount]
      split_ifs <;> rfl
    · intro u hu
      simp only [ChallengeMigration.straightWires, gateWires, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | hu
      · simp
      · simp
      · have h' := zMeasureBit_wires cl0 s hu; simp at h'; subst h'; simp
    · change ∃ cs, List.Forall₂ _ ((((zMeasureBit (n := n) cl0 s).instantiate read h).run.map
          (preBranch none (Quantum.run (if h j = true then [.X cl0] else [])))).map
            (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))) cs ∧ _
      rw [List.map_map]
      cases hi : h i <;> cases hj : h j
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).1) (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil] using hkr ψ hψ⟩)), hsum⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton] using hkr ψ hψ⟩)), hsum⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_xor, Bool.not_false]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) true read h
          (applyGate (.X cl0))
          (fun ψ hψ => by simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl0 ψ (fun u hu => (hψ u hu).1))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton] using hkr ψ hψ⟩)), hsum⟩
      · simp only [↓reduceIte, Bool.xor_self]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl0 (Or.inl rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).1) (fun ψ hψ => lmapDomain_upd_id cl0 ψ (fun u hu => (hψ u hu).1))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton, applyGate_X_sq] using hkr ψ hψ

/-- Helper: `CX cl0 cl1` on a state with `cl0 = true` acts identically to `X cl1`. -/
theorem applyGate_CX_of_true (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (ψ : State)
    (hψ : SupportedOn (fun st => st cl0 = true) ψ) :
    applyGate (.CX cl0 cl1) ψ = applyGate (.X cl1) ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have ht0 : t cl0 = true := hψ t ht_supp
    have hg_supp : SupportedOn (fun st => st cl0 = true) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, map_add, ih hg_supp, hsingle, map_smul, map_smul, applyGate_CX_ket, applyGate_X_ket, ht0]
    simp

/-- Helper: `CX cl0 cl1` on a state with `cl0 = false` acts as the identity. -/
theorem applyGate_CX_of_false (cl0 cl1 : Wire) (ψ : State)
    (hψ : SupportedOn (fun st => st cl0 = false) ψ) :
    applyGate (.CX cl0 cl1) ψ = ψ := by
  classical
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add t c g htg hc ih =>
    have ht_supp : (Finsupp.single t c + g) t ≠ 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp htg, add_zero]; exact hc
    have ht0 : t cl0 = false := hψ t ht_supp
    have hg_supp : SupportedOn (fun st => st cl0 = false) g := by
      intro u hu
      have hut : u ≠ t := fun e => htg (e ▸ Finsupp.mem_support_iff.mpr hu)
      apply hψ u; rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hut, zero_add]; exact hu
    have hsingle : Finsupp.single t c = c • ket t := by ext u; simp [ket]
    rw [map_add, ih hg_supp, hsingle, map_smul, applyGate_CX_ket, ht0]
    have hupd : t[cl1 ↦ t cl1] = t := by
      funext u; by_cases hu : u = cl1
      · subst hu; simp
      · simp [upd, hu]
    simp [hupd]

/-- Emit classical AND `h i && h j` into history slot `s` (`0` T-model, 4 gateSlots, 1 measurement). -/
def clAnd {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (i j : Fin s) : ClOp n cl0 cl1 s (s + 1) where
  hle := Nat.le_succ s
  prog :=
    .recordGate i true (.X cl0)
      (.recordGate j true (.CX cl0 cl1)
        (.recordGate i true (.X cl0) (zMeasureBit cl1 s)))
  eval := fun h => Fin.lastCases (h i && h j) h
  pres := fun h k => lastCases_castLE_succ (h i && h j) h k
  sound := by
    refine ⟨⟨trivial, ⟨hne, ⟨trivial, zMeasureBit_wellFormed cl1 s⟩⟩⟩, ?_, rfl, ?_, fun read h => ?_⟩
    · intro read h
      simp only [Straight.instantiate, AdaptiveCircuit.tCount, zMeasureBit_tCount]
      split_ifs <;> rfl
    · intro u hu
      simp only [ChallengeMigration.straightWires, gateWires, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | (rfl | rfl) | rfl | hu
      · simp
      · simp
      · simp
      · simp
      · have h' := zMeasureBit_wires cl1 s hu; simp at h'; subst h'; simp
    · change ∃ cs, List.Forall₂ _ (((((zMeasureBit (n := n) cl1 s).instantiate read h).run.map
          (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))).map
            (preBranch none (Quantum.run (if h j = true then [.CX cl0 cl1] else [])))).map
              (preBranch none (Quantum.run (if h i = true then [.X cl0] else [])))) cs ∧ _
      rw [List.map_map, List.map_map]
      cases hi : h i <;> cases hj : h j
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).2) (fun ψ hψ => lmapDomain_upd_id cl1 ψ (fun u hu => (hψ u hu).2))
        exact ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => by simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil] using hkr ψ hψ⟩)), hsum⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).2) (fun ψ hψ => lmapDomain_upd_id cl1 ψ (fun u hu => (hψ u hu).2))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        have hcx : applyGate (.CX cl0 cl1) ψ = ψ :=
          applyGate_CX_of_false cl0 cl1 ψ (fun u hu => (hψ u hu).1)
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton, hcx] using hkr ψ hψ
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) false read h
          LinearMap.id (fun ψ hψ u hu => (hψ u hu).2) (fun ψ hψ => lmapDomain_upd_id cl1 ψ (fun u hu => (hψ u hu).2))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_nil, Quantum.run_singleton, applyGate_X_sq] using hkr ψ hψ
      · simp only [↓reduceIte, Bool.and_self]
        obtain ⟨cs, hal, hsum⟩ := zMeasureBit_after_val cl0 cl1 cl1 (Or.inr rfl) true read h
          (applyGate (.X cl1))
          (fun ψ hψ => by simpa using applyGate_X_supported cl1 false ψ (fun u hu => (hψ u hu).2))
          (fun ψ hψ => lmapDomain_upd_X_cancel cl1 ψ (fun u hu => (hψ u hu).2))
        refine ⟨cs, List.forall₂_map_left_iff.mpr (hal.imp (fun br c ⟨hev, hkr⟩ => ⟨by simpa [preBranch] using hev,
          fun ψ hψ => ?_⟩)), hsum⟩
        have hstep1 : SupportedOn (fun st => st cl0 = true) (applyGate (.X cl0) ψ) := by
          simpa using applyGate_X_supported cl0 false ψ (fun u hu => (hψ u hu).1)
        have hstep2 : applyGate (.CX cl0 cl1) (applyGate (.X cl0) ψ) = applyGate (.X cl1) (applyGate (.X cl0) ψ) :=
          applyGate_CX_of_true cl0 cl1 hne _ hstep1
        have hcomm : applyGate (.X cl0) (applyGate (.X cl1) (applyGate (.X cl0) ψ)) = applyGate (.X cl1) ψ := by
          have hc : applyGate (.X cl0) (applyGate (.X cl1) (applyGate (.X cl0) ψ)) =
              applyGate (.X cl1) (applyGate (.X cl0) (applyGate (.X cl0) ψ)) := by
            have hsw (φ : State) : applyGate (.X cl0) (applyGate (.X cl1) φ) = applyGate (.X cl1) (applyGate (.X cl0) φ) := by
              classical
              induction φ using Finsupp.induction_linear with
              | zero => simp
              | add a b iha ihb => simp [iha, ihb]
              | single t c =>
                have hs : Finsupp.single t c = c • ket t := by ext u; simp [ket]
                rw [hs, map_smul, map_smul, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket,
                  applyGate_X_ket, applyGate_X_ket]
                congr 2; funext u
                by_cases h0 : u = cl0 <;> by_cases h1 : u = cl1
                · exact absurd (h0.symm.trans h1) hne
                · subst h0; simp [upd, hne]
                · subst h1; simp [upd, Ne.symm hne]
                · simp [upd, h0, h1]
            exact hsw _
          rw [hc, applyGate_X_sq]
        simpa [preBranch, LinearMap.comp_apply, Quantum.run_singleton, hstep2, hcomm] using hkr ψ hψ

/-! ## Section 3. `windowedModAdd`: `363`-Toffoli Windowed Modular Addition (`ECDSAAdd.Program`) -/

/-- `windowedModAdd fk fw tmp y carry cout cin zero`:
    Performs `(y, cout) ← y + tmp` (`256` Tof), adds `cout * cNat` into `y.take fw` (`fw - 1` Tof),
    and uncomputes `cout` via `compareLt none (y.drop (256 - fk)) (tmp.drop (256 - fk))` (`fk` Tof).
    Total Toffolis = `256 + (fw - 1) + fk` (`363` at `fk = 38, fw = 70`), reusing `carry` across all 3 stages. -/
def windowedModAdd (fk fw : Nat) (tmp y carry : List Wire) (cout cin zpad : Wire) : ECDSAAdd.Program :=
  addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin ++
  maskedAddConst cout ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin cNat ++
  compareLt none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout

theorem maskedAddConst_counts (c cin : Wire) (T y carry : List Wire) (K : Nat)
    (hT : T.length = y.length) (hc : carry.length + 1 = y.length) :
    ECDSAAdd.toffoliCount (maskedAddConst c T y carry cin K) = y.length - 1 ∧
    ECDSAAdd.measurementCount (maskedAddConst c T y carry cin K) = carry.length := by
  have h1 := maskedConstant_counts c T K
  have h2 := addInPlace_counts T y carry cin hT hc
  simp only [maskedAddConst, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    h1.1, h1.2, h2.1, h2.2]
  omega

theorem windowedModAdd_counts {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.toffoliCount (windowedModAdd fk fw tmp y carry cout cin zpad) = 256 + (fw - 1) + fk ∧
    ECDSAAdd.measurementCount (windowedModAdd fk fw tmp y carry cout cin zpad) = 256 + (fw - 1) + fk := by
  have h1 := addInPlace_counts (tmp ++ [zpad]) (y ++ [cout]) carry cin
    (by simp [htmp, hy]) (by simp [hy, hcar])
  have h2 := maskedAddConst_counts cout cin ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cNat
    (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
  have h3 := compareLt_counts none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
    (by simp [hy, htmp]) (by simp [hcar, hy]; omega)
  simp only [windowedModAdd, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2.1, List.length_append, List.length_singleton,
    List.length_take, List.length_drop, hy, hcar, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  omega

theorem compareChain_physical (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hnd : (target :: cin :: (x ++ y ++ carry)).Nodup)
    (hctl : ∀ c ∈ control, c ∉ target :: cin :: (x ++ y ++ carry)) :
    ECDSAAdd.Arithmetic.GatePhysical (compareChain control x y carry cin target) := by
  induction y generalizing x carry cin with
  | nil =>
    cases x with
    | cons _ _ => simp [compareChain, GatePhysical]
    | nil =>
      cases carry with
      | cons _ _ => simp [compareChain, GatePhysical]
      | nil =>
        have hnt : cin ≠ target := by
          have h := (List.nodup_cons.mp hnd).1; exact fun e => h (by simp [e])
        cases control with
        | none =>
          simp [compareChain, flipBelow, GatePhysical, ECDSAAdd.RecordedQuantum.PhysicalInstr,
            ECDSAAdd.ProperGate, hnt]
        | some c =>
          have hc1 : c ≠ target := fun e => hctl c (by simp) (by simp [e])
          have hc2 : c ≠ cin := fun e => hctl c (by simp) (by simp [e])
          simp [compareChain, flipBelow, GatePhysical, ECDSAAdd.RecordedQuantum.PhysicalInstr,
            ECDSAAdd.ProperGate, hnt, hc1, hc2]
  | cons b bs ih =>
    cases x with
    | nil => simp [compareChain, GatePhysical]
    | cons a as =>
    cases carry with
    | nil => simp [compareChain, GatePhysical]
    | cons k ks =>
      have hcnt := List.nodup_iff_count.mp hnd
      have h4 : [a, b, cin, k].Nodup := by
        apply List.nodup_iff_count.mpr; intro q; have := hcnt q
        simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
      have hnd' : (target :: k :: (as ++ bs ++ ks)).Nodup := by
        apply List.nodup_iff_count.mpr; intro q; have := hcnt q
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hctl' : ∀ c ∈ control, c ∉ target :: k :: (as ++ bs ++ ks) := fun c hc hm =>
        hctl c hc (by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto)
      simp only [compareChain, gatePhysical_append]
      exact ⟨⟨majority_physical a b cin k h4, ih as ks k hnd' hctl'⟩, eraseCarry_physical a b cin k⟩

theorem compareLt_physical (control : Option Wire) (x y carry : List Wire) (cin target : Wire)
    (hnd : (target :: cin :: (x ++ y ++ carry)).Nodup)
    (hctl : ∀ c ∈ control, c ∉ target :: cin :: (x ++ y ++ carry)) :
    ECDSAAdd.Arithmetic.GatePhysical (compareLt control x y carry cin target) := by
  simp only [compareLt, gatePhysical_append]
  exact ⟨⟨notRegister_physical _, compareChain_physical control x y carry cin target hnd hctl⟩,
    notRegister_physical _⟩

theorem windowedModAdd_physical {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hnd : (cout :: cin :: zpad :: (tmp ++ y ++ carry)).Nodup)
    (hfw_hi : 2 * fw ≤ 256) (hcar : carry.length = 256) :
    ECDSAAdd.Arithmetic.GatePhysical (windowedModAdd fk fw tmp y carry cout cin zpad) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have h1 : (cin :: (tmp ++ [zpad]) ++ (y ++ [cout]) ++ carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have := hcnt q
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hct_nd : (carry.drop fw).take fw ⊆ carry := fun q hq =>
    List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hcout_not : cout ∉ (carry.drop fw).take fw := fun hm => by
    have h1 := List.count_pos_iff.mpr (hct_nd hm); have h2 := hcnt cout
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have h2_nd : (cin :: ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1))).Nodup := by
    have hdisj : List.Disjoint ((carry.drop fw).take fw) (carry.take (fw - 1)) := by
      intro q hq1 hq2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hq2
      simp only [List.length_take, List.length_drop, hcar] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hcar_nd : carry.Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have := hcnt u
        simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hidx := (List.Nodup.getElem_inj_iff hcar_nd).mp heq
      omega
    have hc_nd : carry.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hy_nd : y.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hsub1 : (carry.drop fw).take fw ⊆ carry := hct_nd
    have hsub2 : carry.take (fw - 1) ⊆ carry := fun q hq => List.mem_of_mem_take hq
    have hsuby : y.take fw ⊆ y := fun q hq => List.mem_of_mem_take hq
    have hnd_a : ((carry.drop fw).take fw).Nodup := hc_nd.drop.take
    have hnd_b : (y.take fw).Nodup := hy_nd.take
    have hnd_c : (carry.take (fw - 1)).Nodup := hc_nd.take
    have hyc : List.Disjoint y carry := fun q hqy hqc => by
      have h1 := List.count_pos_iff.mpr hqy; have h2 := List.count_pos_iff.mpr hqc; have h3 := hcnt q
      simp only [List.count_cons, List.count_append] at h3; omega
    have hcin_not : ∀ q ∈ ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)), cin ≠ q := by
      intro q hq e; subst e
      have h2 := hcnt cin
      simp only [List.mem_append] at hq
      have hpos : 0 < y.count cin + carry.count cin := by
        rcases hq with (h | h) | h
        · have := List.count_pos_iff.mpr (hsub1 h); omega
        · have := List.count_pos_iff.mpr (hsuby h); omega
        · have := List.count_pos_iff.mpr (hsub2 h); omega
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    refine List.nodup_cons.mpr ⟨fun hm => hcin_not cin hm rfl, ?_⟩
    change (((carry.drop fw).take fw ++ y.take fw) ++ carry.take (fw - 1)).Nodup
    rw [List.nodup_append', List.nodup_append']
    refine ⟨⟨hnd_a, hnd_b, fun q hqa hqy => hyc (hsuby hqy) (hsub1 hqa)⟩, hnd_c, fun q hab hqc => ?_⟩
    rcases List.mem_append.mp hab with hqa | hqy
    · exact hdisj hqa hqc
    · exact hyc (hsuby hqy) (hsub2 hqc)
  have h3_nd : (cout :: cin :: ((y.drop (256 - fk)) ++ (tmp.drop (256 - fk)) ++ (carry.take fk))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q
    have hq := hcnt q
    have hle1 : (y.drop (256 - fk)).count q ≤ y.count q := (List.drop_sublist _ y).count_le q
    have hle2 : (tmp.drop (256 - fk)).count q ≤ tmp.count q := (List.drop_sublist _ tmp).count_le q
    have hle3 : (carry.take fk).count q ≤ carry.count q := (List.take_sublist _ carry).count_le q
    simp only [List.count_cons, List.count_append] at hq ⊢; omega
  simp only [windowedModAdd, maskedAddConst, gatePhysical_append]
  exact ⟨⟨addInPlace_physical _ _ _ _ h1,
    ⟨⟨maskedConstant_physical cout _ cNat hcout_not, addInPlace_physical _ _ _ _ h2_nd⟩,
      maskedConstant_physical cout _ cNat hcout_not⟩⟩,
    ShorECDLP.Entrant.YBlinding.compareLt_physical none _ _ _ cin cout h3_nd (by simp)⟩

theorem windowedModAdd_wires {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.wires (windowedModAdd fk fw tmp y carry cout cin zpad) ⊆
      (cout :: cin :: zpad :: (tmp ++ y ++ carry)).toFinset := by
  intro w hw
  simp only [windowedModAdd, maskedAddConst, ECDSAAdd.wires_append, Finset.mem_union] at hw
  have h1 := addInPlace_wires (tmp ++ [zpad]) (y ++ [cout]) carry cin
    (by simp [htmp, hy]) (by simp [hy, hcar])
  have h2 := addInPlace_wires ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
    (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
  have h3 := (compareLt_wires none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
    (by simp [hy, htmp]) (by simp [hcar, hy]; omega)).1
  rcases hw with (ha | ((hm1 | ha2) | hm2)) | hc
  · rw [h1] at ha
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at ha ⊢; tauto
  · have hm := maskedConstant_wires_subset cout ((carry.drop fw).take fw) cNat hm1
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hmem
    · left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  · rw [h2] at ha2
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at ha2 ⊢
    rcases ha2 with rfl | ((h | h) | h)
    · right; left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    · right; right; right; left; right; exact List.mem_of_mem_take h
    · right; right; right; right; exact List.mem_of_mem_take h
  · have hm := maskedConstant_wires_subset cout ((carry.drop fw).take fw) cNat hm2
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hmem
    · left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  · rw [h3] at hc
    simp only [Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at hc ⊢
    rcases hc with rfl | rfl | ((h | h) | h)
    · left; rfl
    · right; left; rfl
    · right; right; right; left; right; exact List.mem_of_mem_drop h
    · right; right; right; left; left; exact List.mem_of_mem_drop h
    · right; right; right; right; exact List.mem_of_mem_take h

/-- Helper: `regValue (r.take k) b = regValue r b % 2^k` and `regValue (r.drop k) b = regValue r b / 2^k`. -/
theorem regValue_take_drop (r : List Wire) (k : Nat) (b : BasisState) (hk : k ≤ r.length) :
    ECDSAAdd.regValue (r.take k) b = ECDSAAdd.regValue r b % 2 ^ k ∧
    ECDSAAdd.regValue (r.drop k) b = ECDSAAdd.regValue r b / 2 ^ k := by
  have hsp : r = r.take k ++ r.drop k := (List.take_append_drop k r).symm
  have hval : ECDSAAdd.regValue r b =
      ECDSAAdd.regValue (r.take k) b + 2 ^ k * ECDSAAdd.regValue (r.drop k) b := by
    conv_lhs => rw [hsp]
    rw [ECDSAAdd.Arithmetic.regValue_append, List.length_take, Nat.min_eq_left hk]
  have hlt : ECDSAAdd.regValue (r.take k) b < 2 ^ k := by
    have h := ECDSAAdd.Arithmetic.regValue_lt (r.take k) b
    rwa [List.length_take, Nat.min_eq_left hk] at h
  rw [hval]
  constructor
  · rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- Exact correctness of `windowedModAdd` under `GoodWindowedAdd fk fw Tmp Y`:
    updates `y` to `(Y + Tmp) % p`, preserves `tmp`, resets `cout, cin, zero, carry` to `false`,
    and preserves all wires outside `y` and phase. -/
theorem windowedModAdd_correct {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256)
    (hnd : (cout :: cin :: zpad :: (tmp ++ y ++ carry)).Nodup)
    (s : ECDSAAdd.State) (m : List Bool)
    (hTmp_lt : ECDSAAdd.regValue tmp s.basis < ECDSAAdd.p)
    (hY_lt : ECDSAAdd.regValue y s.basis < ECDSAAdd.p)
    (hcout0 : s.basis cout = false) (hcin0 : s.basis cin = false) (hzpad0 : s.basis zpad = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodWindowedAdd fk fw (ECDSAAdd.regValue tmp s.basis) (ECDSAAdd.regValue y s.basis)) :
    let res := ECDSAAdd.run (windowedModAdd fk fw tmp y carry cout cin zpad) m s
    res.phase = s.phase ∧
    ECDSAAdd.regValue y res.basis = (ECDSAAdd.regValue y s.basis + ECDSAAdd.regValue tmp s.basis) % ECDSAAdd.p ∧
    (∀ w, w ∉ y → res.basis w = s.basis w) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  set Tmp := ECDSAAdd.regValue tmp s.basis
  set Y := ECDSAAdd.regValue y s.basis
  -- Step 1: `addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin`
  have h1_nd : (cin :: (tmp ++ [zpad]) ++ (y ++ [cout]) ++ carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have := hcnt q
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  let P1 := addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin
  let P2 := maskedAddConst cout ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin cNat
  let P3 := compareLt none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
  let m1 := m.take (ECDSAAdd.measurementCount P1)
  let m23 := m.drop (ECDSAAdd.measurementCount P1)
  let m2 := m23.take (ECDSAAdd.measurementCount P2)
  let m3 := m23.drop (ECDSAAdd.measurementCount P2)
  let s1 := ECDSAAdd.run P1 m1 s
  let s2 := ECDSAAdd.run P2 m2 s1
  let s3 := ECDSAAdd.run P3 m3 s2
  have hrun_eq : ECDSAAdd.run (windowedModAdd fk fw tmp y carry cout cin zpad) m s = s3 := by
    simp only [windowedModAdd, P1, P2, P3, s1, s2, s3, m1, m23, m2, m3,
      ECDSAAdd.run_append, List.append_assoc]
  obtain ⟨hp1, hfr1, hsum1⟩ := addInPlace_correct (tmp ++ [zpad]) (y ++ [cout]) carry cin
    h1_nd (by simp [htmp, hy]) (by simp [hy, hcar]) s m1 hcar0
  have htmp_ext : ECDSAAdd.regValue (tmp ++ [zpad]) s.basis = Tmp := by
    rw [ECDSAAdd.Arithmetic.regValue_append]; simp [ECDSAAdd.regValue, hzpad0, Tmp]
  have hy_ext : ECDSAAdd.regValue (y ++ [cout]) s.basis = Y := by
    rw [ECDSAAdd.Arithmetic.regValue_append]; simp [ECDSAAdd.regValue, hcout0, Y]
  rw [htmp_ext, hy_ext, hcin0, List.length_append, List.length_singleton, hy] at hsum1
  have hsum1_lt : Tmp + Y < 2 ^ (256 + 1) := by
    have h1 : Tmp < ECDSAAdd.p := hTmp_lt
    have h2 : Y < ECDSAAdd.p := hY_lt
    rw [pow_succ]; omega
  rw [Bool.toNat_false, Nat.add_zero, Nat.mod_eq_of_lt hsum1_lt] at hsum1
  have hs1_yc : ECDSAAdd.regValue y s1.basis + 2 ^ 256 * (s1.basis cout).toNat = Y + Tmp := by
    change ECDSAAdd.regValue (y ++ [cout]) s1.basis = Tmp + Y at hsum1
    rw [ECDSAAdd.Arithmetic.regValue_append, hy] at hsum1
    have hlast : ECDSAAdd.regValue [cout] s1.basis = (s1.basis cout).toNat := by
      cases hc : s1.basis cout <;> simp [ECDSAAdd.regValue, hc]
    rw [hlast] at hsum1; omega
  have hs1_y_lt : ECDSAAdd.regValue y s1.basis < 2 ^ 256 := by
    have h := ECDSAAdd.Arithmetic.regValue_lt y s1.basis; rwa [hy] at h
  have hs1_cout : s1.basis cout = decide (2 ^ 256 ≤ Y + Tmp) := by
    cases hc : s1.basis cout
    · simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs1_yc
      exact (decide_eq_false (by omega)).symm
    · simp only [hc, Bool.toNat_true, Nat.mul_one] at hs1_yc
      exact (decide_eq_true (by omega)).symm
  have hs1_y : ECDSAAdd.regValue y s1.basis = (Y + Tmp) % 2 ^ 256 := by
    cases hc : s1.basis cout
    · simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs1_yc
      rw [← hs1_yc, Nat.mod_eq_of_lt hs1_y_lt]
    · simp only [hc, Bool.toNat_true, Nat.mul_one] at hs1_yc
      have : Y + Tmp = ECDSAAdd.regValue y s1.basis + 2 ^ 256 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs1_y_lt]
  have hs1_car0 : ∀ w ∈ carry, s1.basis w = false := fun w hw => by
    have hnot : w ∉ y ++ [cout] := fun hm => by
      have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt w
      simp only [List.count_cons, List.count_append, List.count_nil] at h2 h3; omega
    exact (hfr1 w hnot).trans (hcar0 w hw)
  have hs1_cin0 : s1.basis cin = false := by
    have hnot : cin ∉ y ++ [cout] := fun hm => by
      have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cin
      simp only [List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h1 h2; omega
    exact (hfr1 cin hnot).trans hcin0
  -- Step 2: `maskedAddConst` on `y.take fw`
  have h2_nd : (cout :: cin :: (((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)))).Nodup := by
    have hcar_nd : carry.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hy_nd : y.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj : List.Disjoint ((carry.drop fw).take fw) (carry.take (fw - 1)) := by
      intro q hq1 hq2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hq2
      simp only [List.length_take, List.length_drop, hcar] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hidx := (List.Nodup.getElem_inj_iff hcar_nd).mp heq; omega
    have hyc : List.Disjoint y carry := fun q hqy hqc => by
      have h1 := List.count_pos_iff.mpr hqy; have h2 := List.count_pos_iff.mpr hqc; have h3 := hcnt q
      simp only [List.count_cons, List.count_append] at h3; omega
    have hsub1 : (carry.drop fw).take fw ⊆ carry := fun q hq => List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have hsub2 : carry.take (fw - 1) ⊆ carry := fun q hq => List.mem_of_mem_take hq
    have hsuby : y.take fw ⊆ y := fun q hq => List.mem_of_mem_take hq
    have hrest_nd : (((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1))).Nodup := by
      rw [List.nodup_append', List.nodup_append']
      refine ⟨⟨hcar_nd.drop.take, hy_nd.take, fun q hqa hqy => hyc (hsuby hqy) (hsub1 hqa)⟩, hcar_nd.take,
        fun q hab hqc => ?_⟩
      rcases List.mem_append.mp hab with hqa | hqy
      · exact hdisj hqa hqc
      · exact hyc (hsuby hqy) (hsub2 hqc)
    have hcc : cout ≠ cin := fun e => by
      subst e; have := hcnt cout
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
    have hnot_mem (z : Wire) (hz : z = cout ∨ z = cin) :
        z ∉ ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)) := by
      intro hm; simp only [List.mem_append] at hm
      have hpos : 0 < y.count z + carry.count z := by
        rcases hm with (h | h) | h
        · have := List.count_pos_iff.mpr (hsub1 h); omega
        · have := List.count_pos_iff.mpr (hsuby h); omega
        · have := List.count_pos_iff.mpr (hsub2 h); omega
      have h2 := hcnt z
      rcases hz with rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hnot_mem cin (Or.inr rfl), hrest_nd⟩⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hcc rfl
    · exact hnot_mem cout (Or.inl rfl) hm'
  have hc_lt_fw : cNat < 2 ^ ((carry.drop fw).take fw).length := by
    have hlen : ((carry.drop fw).take fw).length = fw := by simp [hcar]; omega
    rw [hlen]
    have h1 : cNat < 2 ^ 34 := by unfold cNat; decide
    have h2 : 2 ^ 34 ≤ 2 ^ fw := Nat.pow_le_pow_right (by decide) hfw_lo
    omega
  have h2_spec := maskedAddConst_spec cout cin ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1))
    h2_nd (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega) cNat hc_lt_fw
    (s1.basis cout) (ECDSAAdd.regValue (y.take fw) s1.basis) s1 m2
    ⟨⟨⟨⟨rfl, (regValue_zero _ _).mpr (fun w hw => hs1_car0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))⟩,
      rfl⟩, hs1_cin0⟩, (regValue_zero _ _).mpr (fun w hw => hs1_car0 w (List.mem_of_mem_take hw))⟩
  obtain ⟨hp2, hpost2⟩ := h2_spec
  simp only [ECDSAAdd.Holds.holds] at hpost2
  have h2_wires_sub : ECDSAAdd.wires P2 ⊆
      (cout :: cin :: ((carry.drop fw).take fw ++ y.take fw ++ carry.take (fw - 1))).toFinset := by
    intro w hw
    simp only [P2, maskedAddConst, ECDSAAdd.wires_append, Finset.mem_union] at hw
    have ha := addInPlace_wires ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
      (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
    rcases hw with (h | h) | h
    · have hm := maskedConstant_wires_subset cout _ cNat h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · rw [ha] at h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢; tauto
    · have hm := maskedConstant_wires_subset cout _ cNat h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
  have hs2_y_hi : ECDSAAdd.regValue (y.drop fw) s2.basis = ECDSAAdd.regValue (y.drop fw) s1.basis := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    apply ECDSAAdd.run_preserves_outside P2 m2 s1 w
    intro hmem
    have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
    simp only [List.mem_cons, List.mem_append] at hsub
    have hy_nd : y.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj_y : w ∉ y.take fw := by
      intro htake
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htake
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hw
      simp only [List.length_take, List.length_drop, hy] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hidx := (List.Nodup.getElem_inj_iff hy_nd).mp heq; omega
    have hwy : w ∈ y := List.mem_of_mem_drop hw
    have h1 := List.count_pos_iff.mpr hwy; have h3 := hcnt w
    rcases hsub with rfl | rfl | ((h | h) | h)
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
    · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
    · have := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h))
      simp only [List.count_cons, List.count_append] at h3; omega
    · exact hdisj_y h
    · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
      simp only [List.count_cons, List.count_append] at h3; omega
  have htd1 := regValue_take_drop y fw s1.basis (by omega)
  have htd2 := regValue_take_drop y fw s2.basis (by omega)
  have hs2_y : ECDSAAdd.regValue y s2.basis = (Y + Tmp) % ECDSAAdd.p ∧
      decide (ECDSAAdd.regValue y s2.basis / 2 ^ (256 - fk) < Tmp / 2 ^ (256 - fk)) = s1.basis cout := by
    have harith := windowedModAdd_arith_exact hfk hfw_lo (by omega) hTmp_lt hY_lt hgood
    have hy2_split : ECDSAAdd.regValue y s2.basis =
        ECDSAAdd.regValue (y.drop fw) s2.basis * 2 ^ fw + ECDSAAdd.regValue (y.take fw) s2.basis := by
      have h := Nat.div_add_mod (ECDSAAdd.regValue y s2.basis) (2 ^ fw)
      rw [← htd2.1, ← htd2.2, Nat.mul_comm] at h; omega
    rw [hy2_split, hs2_y_hi, htd1.2, hpost2.1.1.2, htd1.1, List.length_take, hy,
      Nat.min_eq_left (by omega), hs1_y, hs1_cout]
    exact harith
  have hs2_car0 : ∀ w ∈ carry, s2.basis w = false := fun w hw => by
    by_cases h1 : w ∈ (carry.drop fw).take fw
    · exact (regValue_zero _ _).mp hpost2.1.1.1.2 w h1
    · by_cases h2 : w ∈ carry.take (fw - 1)
      · exact (regValue_zero _ _).mp hpost2.2 w h2
      · apply (ECDSAAdd.run_preserves_outside P2 m2 s1 w ?_).trans (hs1_car0 w hw)
        intro hmem; have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
        simp only [List.mem_cons, List.mem_append] at hsub
        have hwc := List.count_pos_iff.mpr hw; have h3 := hcnt w
        rcases hsub with rfl | rfl | ((h | h) | h)
        · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
        · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
        · exact h1 h
        · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
          simp only [List.count_cons, List.count_append] at h3; omega
        · exact h2 h
  -- Step 3: `compareLt none` uncomputes `cout`
  have h3_nd : (cout :: cin :: ((y.drop (256 - fk)) ++ (tmp.drop (256 - fk)) ++ (carry.take fk))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have hq := hcnt q
    have hle1 : (y.drop (256 - fk)).count q ≤ y.count q := (List.drop_sublist _ y).count_le q
    have hle2 : (tmp.drop (256 - fk)).count q ≤ tmp.count q := (List.drop_sublist _ tmp).count_le q
    have hle3 : (carry.take fk).count q ≤ carry.count q := (List.take_sublist _ carry).count_le q
    simp only [List.count_cons, List.count_append] at hq ⊢; omega
  obtain ⟨hp3, hfr3, hval3⟩ := compareLt_correct none (y.drop (256 - fk)) (tmp.drop (256 - fk))
    (carry.take fk) cin cout h3_nd (by simp) (by simp [hy, htmp]) (by simp [hcar, hy]; omega)
    s2 m3 hpost2.1.2 (fun w hw => hs2_car0 w (List.mem_of_mem_take hw))
  have hs2_tmp : ECDSAAdd.regValue tmp s2.basis = Tmp := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    have hw_not_p2 : w ∉ ECDSAAdd.wires P2 := fun hmem => by
      have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
      simp only [List.mem_cons, List.mem_append] at hsub
      have h1 := List.count_pos_iff.mpr hw; have h3 := hcnt w
      rcases hsub with rfl | rfl | ((h | h) | h)
      · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
      · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
      · have := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h))
        simp only [List.count_cons, List.count_append] at h3; omega
      · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
        simp only [List.count_cons, List.count_append] at h3; omega
      · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
        simp only [List.count_cons, List.count_append] at h3; omega
    have hw_not_yc : w ∉ y ++ [cout] := fun hm => by
      have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hm; have h3 := hcnt w
      simp only [List.count_cons, List.count_append, List.count_nil] at h2 h3; omega
    exact (ECDSAAdd.run_preserves_outside P2 m2 s1 w hw_not_p2).trans (hfr1 w hw_not_yc)
  rw [hrun_eq]
  refine ⟨hp3.trans (hp2.trans hp1), ?_, ?_⟩
  · have hy3 : ECDSAAdd.regValue y s3.basis = ECDSAAdd.regValue y s2.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
      have hne : w ≠ cout := fun e => by
        subst e; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt w
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
      exact hfr3 w hne
    rw [hy3, hs2_y.1]
  · intro w hwy
    by_cases hwc : w = cout
    · subst hwc
      rw [hval3, (regValue_take_drop y (256 - fk) s2.basis (by omega)).2,
        (regValue_take_drop tmp (256 - fk) s2.basis (by omega)).2, hs2_tmp, hs2_y.2,
        hpost2.1.1.1.1]
      simp [controlValue, hcout0]
    · rw [hfr3 w hwc]
      by_cases hwcin : w = cin
      · subst hwcin; exact hpost2.1.2.trans hcin0.symm
      · by_cases hcar_mem : w ∈ carry
        · exact (hs2_car0 w hcar_mem).trans (hcar0 w hcar_mem).symm
        · have hw_not_p2 : w ∉ ECDSAAdd.wires P2 := fun hmem => by
            have hsub := List.mem_toFinset.mp (h2_wires_sub hmem)
            simp only [List.mem_cons, List.mem_append] at hsub
            rcases hsub with rfl | rfl | ((h | h) | h)
            · exact hwc rfl
            · exact hwcin rfl
            · exact hcar_mem (List.mem_of_mem_drop (List.mem_of_mem_take h))
            · exact hwy (List.mem_of_mem_take h)
            · exact hcar_mem (List.mem_of_mem_take h)
          have hw_not_yc : w ∉ y ++ [cout] := fun hm => by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with h | h
            · exact hwy h
            · exact hwc h
          exact (ECDSAAdd.run_preserves_outside P2 m2 s1 w hw_not_p2).trans (hfr1 w hw_not_yc)

/-! ## Section 4A. Zero-T Classical 256-bit Mod-`p` Arithmetic (`ClVec`, `clAddModP`, `clChunkTable`, `clDotParity`) -/

/-- An `m`-bit LSB-first classical integer stored in history slots `Fin s`. -/
abbrev ClVec (m s : Nat) := Fin m → Fin s

/-- Lift a `ClVec m s` across a monotonic history extension `s ≤ e`. -/
def castVec {m s e : Nat} (hle : s ≤ e) (v : ClVec m s) : ClVec m e :=
  fun i => Fin.castLE hle (v i)

/-- Unsigned integer value of an `m`-bit `ClVec` under history `h`. -/
def clVecVal : {m s : Nat} → ClVec m s → (Fin s → Bool) → Nat
  | 0, _, _, _ => 0
  | _ + 1, _, v, h => (h (v 0)).toNat + 2 * clVecVal (fun i => v i.succ) h

theorem clVecVal_congr {m s : Nat} (u v : ClVec m s) (h1 h2 : Fin s → Bool)
    (heq : ∀ i : Fin m, h1 (u i) = h2 (v i)) :
    clVecVal u h1 = clVecVal v h2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [clVecVal]
    rw [heq 0, ih (fun i => u i.succ) (fun i => v i.succ) (fun i => heq i.succ)]

theorem clVecVal_congr_end {m s₁ s₂ : Nat} (u : ClVec m s₁) (v : ClVec m s₂)
    (h1 : Fin s₁ → Bool) (h2 : Fin s₂ → Bool)
    (heq : ∀ i : Fin m, h1 (u i) = h2 (v i)) :
    clVecVal u h1 = clVecVal v h2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [clVecVal]
    rw [heq 0, ih (fun i => u i.succ) (fun i => v i.succ) (fun i => heq i.succ)]

theorem clVecVal_castVec {m s e : Nat} (hle : s ≤ e) (v : ClVec m s)
    (h1 : Fin s → Bool) (h2 : Fin e → Bool)
    (hpres : ∀ i : Fin s, h2 (Fin.castLE hle i) = h1 i) :
    clVecVal (castVec hle v) h2 = clVecVal v h1 :=
  clVecVal_congr_end (castVec hle v) v h2 h1 (fun i => hpres (v i))

theorem clVecVal_lt {m s : Nat} (v : ClVec m s) (h : Fin s → Bool) :
    clVecVal v h < 2 ^ m := by
  induction m with
  | zero => simp [clVecVal]
  | succ m ih =>
    have h1 := ih (fun i => v i.succ)
    simp only [clVecVal, pow_succ']
    cases h (v 0) <;> simp <;> omega

theorem straight_append_gateSlots {n s m e : Nat} (p : Straight n s m) (q : Straight n m e) :
    (p.append q).gateSlots = p.gateSlots + q.gateSlots := by
  induction p with
  | done => simp [Straight.append, Straight.gateSlots]
  | gate g p ih => simp [Straight.append, Straight.gateSlots, ih q]; omega
  | recordGate i v g p ih => simp [Straight.append, Straight.gateSlots, ih q]; omega
  | measure w p ih => exact ih q

/-- Cast endpoint of a `Straight` program along an arithmetic equality `e₁ = e₂`. -/
def castStraight {n s e₁ e₂ : Nat} (heq : e₁ = e₂) (p : Straight n s e₁) : Straight n s e₂ := by
  subst heq; exact p

/-- Existential `Prop`-level specification for a zero-T classical history-extension program.
    Keeping `eval` inside `Prop` prevents the kernel and elaborator from ever unfolding
    `256`-bit compositions when checking specs. -/
structure ClSpec {n s e : Nat} (cl0 cl1 : Wire) (p : Straight n s e)
    (P : (Fin s → Bool) → (Fin e → Bool) → Prop) : Prop where
  hle : s ≤ e
  slots : p.gateSlots ≤ 6 * (e - s)
  exists_eval : ∃ eval : (Fin s → Bool) → (Fin e → Bool),
    ClSound cl0 cl1 p eval ∧ (∀ h i, eval h (Fin.castLE hle i) = h i) ∧ ∀ h, P h (eval h)

theorem ClOp.toSpec {n s e : Nat} {cl0 cl1 : Wire} (a : ClOp n cl0 cl1 s e)
    (hslots : a.prog.gateSlots ≤ 6 * (e - s)) :
    ClSpec cl0 cl1 a.prog (fun h h' => h' = a.eval h) :=
  ⟨a.hle, hslots, a.eval, a.sound, a.pres, fun _ => rfl⟩

theorem ClSpec.weaken {n s e : Nat} {cl0 cl1 : Wire} {p : Straight n s e}
    {P Q : (Fin s → Bool) → (Fin e → Bool) → Prop}
    (hs : ClSpec cl0 cl1 p P)
    (himp : ∀ h h', (∀ i : Fin s, h' (Fin.castLE hs.hle i) = h i) → P h h' → Q h h') :
    ClSpec cl0 cl1 p Q := by
  obtain ⟨ev, hsd, hpr, hP⟩ := hs.exists_eval
  exact ⟨hs.hle, hs.slots, ev, hsd, hpr, fun h => himp h (ev h) (hpr h) (hP h)⟩

theorem ClSpec.seq {n s m e : Nat} {cl0 cl1 : Wire}
    {p : Straight n s m} {q : Straight n m e}
    {P : (Fin s → Bool) → (Fin m → Bool) → Prop}
    {Q : (Fin m → Bool) → (Fin e → Bool) → Prop}
    (hp : ClSpec cl0 cl1 p P) (hq : ClSpec cl0 cl1 q Q) :
    ClSpec cl0 cl1 (p.append q) (fun h h2 => ∃ h1 : Fin m → Bool,
      (∀ i : Fin s, h1 (Fin.castLE hp.hle i) = h i) ∧
      (∀ j : Fin m, h2 (Fin.castLE hq.hle j) = h1 j) ∧
      P h h1 ∧ Q h1 h2) := by
  obtain ⟨ev1, hsd1, hpr1, hP1⟩ := hp.exists_eval
  obtain ⟨ev2, hsd2, hpr2, hQ2⟩ := hq.exists_eval
  let a : ClOp n cl0 cl1 s m := ⟨hp.hle, p, ev1, hpr1, hsd1⟩
  let b : ClOp n cl0 cl1 m e := ⟨hq.hle, q, ev2, hpr2, hsd2⟩
  let ab := a.seq b
  have hslots : (p.append q).gateSlots ≤ 6 * (e - s) := by
    rw [straight_append_gateSlots]; have := hp.hle; have := hq.hle; have := hp.slots; have := hq.slots; omega
  exact ⟨ab.hle, hslots, ab.eval, ab.sound, ab.pres,
    fun h => ⟨ev1 h, hpr1 h, hpr2 (ev1 h), hP1 h, hQ2 (ev1 h)⟩⟩

theorem ClSpec.castEnd {n s e₁ e₂ : Nat} {cl0 cl1 : Wire} {p : Straight n s e₁}
    {P : (Fin s → Bool) → (Fin e₁ → Bool) → Prop} (heq : e₁ = e₂)
    (hs : ClSpec cl0 cl1 p P) :
    ClSpec cl0 cl1 (castStraight heq p) (fun h h' => P h (fun i => h' (Fin.cast heq i))) := by
  subst heq; exact hs

theorem ClSpec.seqCast {n s m e e' : Nat} {cl0 cl1 : Wire}
    {p : Straight n s m} {q : Straight n m e}
    {P : (Fin s → Bool) → (Fin m → Bool) → Prop}
    {Q : (Fin m → Bool) → (Fin e → Bool) → Prop}
    (heq : e = e') (hp : ClSpec cl0 cl1 p P) (hq : ClSpec cl0 cl1 q Q) :
    ClSpec cl0 cl1 (castStraight heq (p.append q)) (fun h h2 => ∃ h1 : Fin m → Bool,
      (∀ i : Fin s, h1 (Fin.castLE hp.hle i) = h i) ∧
      (∀ j : Fin m, h2 (Fin.cast heq (Fin.castLE hq.hle j)) = h1 j) ∧
      P h h1 ∧ Q h1 (fun j => h2 (Fin.cast heq j))) :=
  (hp.seq hq).castEnd heq

/-! ### Pure `Straight` classical primitive wrappers + `ClSpec` theorems -/

def clNopP {n : Nat} (s : Nat) : Straight n s s := .done

def clConstP {n : Nat} (cl0 : Wire) (s : Nat) (b : Bool) : Straight n s (s + 1) :=
  if b then .gate (.literal (.X cl0)) (zMeasureBit cl0 s) else zMeasureBit cl0 s

def clNotP {n : Nat} (cl0 : Wire) (s : Nat) (i : Fin s) : Straight n s (s + 1) :=
  .gate (.literal (.X cl0)) (.recordGate i true (.X cl0) (zMeasureBit cl0 s))

def clXorP {n : Nat} (cl0 : Wire) (s : Nat) (i j : Fin s) : Straight n s (s + 1) :=
  .recordGate i true (.X cl0) (.recordGate j true (.X cl0) (zMeasureBit cl0 s))

def clAndP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) : Straight n s (s + 1) :=
  .recordGate i true (.X cl0)
    (.recordGate j true (.CX cl0 cl1)
      (.recordGate i true (.X cl0) (zMeasureBit cl1 s)))

theorem clNopP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) :
    ClSpec cl0 cl1 (clNopP (n := n) s) (fun h h' => h' = h) :=
  (clNop (n := n) cl0 cl1 s).toSpec (by simp [clNop, Straight.gateSlots])

theorem clConstP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) (b : Bool) :
    ClSpec cl0 cl1 (clConstP (n := n) cl0 s b) (fun _ h' => h' ⟨s, by omega⟩ = b) := by
  have hs : (clConst (n := n) cl0 cl1 s b).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    cases b <;> simp [clConst, zMeasureBit, Straight.gateSlots]
  exact ((clConst (n := n) cl0 cl1 s b).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq b h)

theorem clNotP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i : Fin s) :
    ClSpec cl0 cl1 (clNotP (n := n) cl0 s i) (fun h h' => h' ⟨s, by omega⟩ = !h i) := by
  have hs : (clNot (n := n) cl0 cl1 s i).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    simp [clNot, zMeasureBit, Straight.gateSlots]
  exact ((clNot (n := n) cl0 cl1 s i).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq (!h i) h)

theorem clXorP_spec {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) :
    ClSpec cl0 cl1 (clXorP (n := n) cl0 s i j) (fun h h' => h' ⟨s, by omega⟩ = (h i ^^ h j)) := by
  have hs : (clXor (n := n) cl0 cl1 s i j).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    simp [clXor, zMeasureBit, Straight.gateSlots]
  exact ((clXor (n := n) cl0 cl1 s i j).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq (h i ^^ h j) h)

theorem clAndP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (i j : Fin s) :
    ClSpec cl0 cl1 (clAndP (n := n) cl0 cl1 s i j) (fun h h' => h' ⟨s, by omega⟩ = (h i && h j)) := by
  have hs : (clAnd (n := n) cl0 cl1 hne s i j).prog.gateSlots ≤ 6 * (s + 1 - s) := by
    simp [clAnd, zMeasureBit, Straight.gateSlots]
  exact ((clAnd (n := n) cl0 cl1 hne s i j).toSpec hs).weaken (fun h h' _ heq => by
    rw [heq]; exact lastCases_mk_eq (h i && h j) h)

/-- Classical OR `h i || h j` (`e = s + 3`, result at `s + 2`, `0` T-model). -/
def clOrP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (i j : Fin s) : Straight n s (s + 3) :=
  ((clXorP cl0 s i j).append
    (clAndP cl0 cl1 (s + 1) (Fin.castLE (by omega) i) (Fin.castLE (by omega) j))).append
    (clXorP cl0 (s + 2) ⟨s, by omega⟩ ⟨s + 1, by omega⟩)

theorem clOrP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (i j : Fin s) :
    ClSpec cl0 cl1 (clOrP (n := n) cl0 cl1 s i j) (fun h h' => h' ⟨s + 2, by omega⟩ = (h i || h j)) := by
  refine (((clXorP_spec cl0 cl1 s i j).seq
    (clAndP_spec cl0 cl1 hne (s + 1) (Fin.castLE (by omega) i) (Fin.castLE (by omega) j))).seq
    (clXorP_spec cl0 cl1 (s + 2) ⟨s, by omega⟩ ⟨s + 1, by omega⟩)).weaken ?_
  intro h h3 _ ⟨h2, _, hp23, ⟨h1, hp01, hp12, hx1, ha2⟩, hx3⟩
  have h2s : h2 ⟨s, by omega⟩ = (h i ^^ h j) := (hp12 ⟨s, by omega⟩).trans hx1
  have h1i : h1 (Fin.castLE (by omega) i) = h i := hp01 i
  have h1j : h1 (Fin.castLE (by omega) j) = h j := hp01 j
  rw [hx3, h2s, ha2, h1i, h1j]
  cases h i <;> cases h j <;> rfl

/-- Classical 2:1 mux `if h sel then h a else h b` (`e = s + 3`, result at `s + 2`, `0` T-model). -/
def clMuxP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (sel a b : Fin s) : Straight n s (s + 3) :=
  ((clXorP cl0 s a b).append
    (clAndP cl0 cl1 (s + 1) (Fin.castLE (by omega) sel) ⟨s, by omega⟩)).append
    (clXorP cl0 (s + 2) (Fin.castLE (by omega) b) ⟨s + 1, by omega⟩)

theorem clMuxP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (sel a b : Fin s) :
    ClSpec cl0 cl1 (clMuxP (n := n) cl0 cl1 s sel a b)
      (fun h h' => h' ⟨s + 2, by omega⟩ = (if h sel then h a else h b)) := by
  refine (((clXorP_spec cl0 cl1 s a b).seq
    (clAndP_spec cl0 cl1 hne (s + 1) (Fin.castLE (by omega) sel) ⟨s, by omega⟩)).seq
    (clXorP_spec cl0 cl1 (s + 2) (Fin.castLE (by omega) b) ⟨s + 1, by omega⟩)).weaken ?_
  intro h h3 _ ⟨h2, _, _, ⟨h1, hp01, hp12, hx1, ha2⟩, hx3⟩
  have h2b : h2 (Fin.castLE (by omega) b) = h b :=
    (hp12 (Fin.castLE (by omega) b)).trans (hp01 b)
  rw [hx3, h2b, ha2, hp01 sel, hx1]
  cases h sel <;> cases h a <;> cases h b <;> rfl

/-- Classical 1-bit full adder (`e = s + 5`, sum at `s + 1`, cout at `s + 4`, `0` T-model). -/
def clFullAdderP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b cin : Fin s) : Straight n s (s + 5) :=
  ((((clXorP cl0 s a b).append
    (clXorP cl0 (s + 1) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).append
    (clAndP cl0 cl1 (s + 2) (Fin.castLE (by omega) a) (Fin.castLE (by omega) b))).append
    (clAndP cl0 cl1 (s + 3) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).append
    (clXorP cl0 (s + 4) ⟨s + 2, by omega⟩ ⟨s + 3, by omega⟩)

theorem clFullAdderP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b cin : Fin s) :
    ClSpec cl0 cl1 (clFullAdderP (n := n) cl0 cl1 s a b cin) (fun h h' =>
      (h' ⟨s + 1, by omega⟩).toNat + 2 * (h' ⟨s + 4, by omega⟩).toNat =
        (h a).toNat + (h b).toNat + (h cin).toNat) := by
  refine (((((clXorP_spec cl0 cl1 s a b).seq
    (clXorP_spec cl0 cl1 (s + 1) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).seq
    (clAndP_spec cl0 cl1 hne (s + 2) (Fin.castLE (by omega) a) (Fin.castLE (by omega) b))).seq
    (clAndP_spec cl0 cl1 hne (s + 3) ⟨s, by omega⟩ (Fin.castLE (by omega) cin))).seq
    (clXorP_spec cl0 cl1 (s + 4) ⟨s + 2, by omega⟩ ⟨s + 3, by omega⟩)).weaken ?_
  intro h h5 _ ⟨h4, _, hp45, ⟨h3, _, hp34, ⟨h2, _, hp23, ⟨h1, hp01, hp12, hx1, hx2⟩, ha3⟩, ha4⟩, hx5⟩
  have h5_1 : h5 ⟨s + 1, by omega⟩ = (h a ^^ h b ^^ h cin) := by
    have p : h5 ⟨s + 1, by omega⟩ = h2 ⟨s + 1, by omega⟩ :=
      (hp45 ⟨s + 1, by omega⟩).trans ((hp34 ⟨s + 1, by omega⟩).trans (hp23 ⟨s + 1, by omega⟩))
    rw [p, hx2, hx1, hp01 cin]
  have h3_s : h3 ⟨s, by omega⟩ = (h a ^^ h b) :=
    ((hp23 ⟨s, by omega⟩).trans (hp12 ⟨s, by omega⟩)).trans hx1
  have h2_a : h2 (Fin.castLE (by omega) a) = h a := (hp12 (Fin.castLE (by omega) a)).trans (hp01 a)
  have h2_b : h2 (Fin.castLE (by omega) b) = h b := (hp12 (Fin.castLE (by omega) b)).trans (hp01 b)
  have h3_c : h3 (Fin.castLE (by omega) cin) = h cin :=
    (hp23 (Fin.castLE (by omega) cin)).trans ((hp12 (Fin.castLE (by omega) cin)).trans (hp01 cin))
  have h4_2 : h4 ⟨s + 2, by omega⟩ = (h a && h b) := by
    have p34 : h4 ⟨s + 2, by omega⟩ = h3 ⟨s + 2, by omega⟩ := hp34 ⟨s + 2, by omega⟩
    rw [p34, ha3, h2_a, h2_b]
  have h4_3 : h4 ⟨s + 3, by omega⟩ = ((h a ^^ h b) && h cin) := by
    rw [ha4, h3_s, h3_c]
  rw [h5_1, hx5, h4_2, h4_3]
  cases h a <;> cases h b <;> cases h cin <;> rfl

/-- History slot vector `s + off + i * stride`. -/
def slotVec (m s off stride e : Nat) (hbound : ∀ i : Fin m, s + off + i.val * stride < e) : ClVec m e :=
  fun i => ⟨s + off + i.val * stride, hbound i⟩

/-- Emit an `m`-bit constant integer `K` into history slots `s .. s + m - 1` (`0` T-model). -/
def clConstVecP {n : Nat} (cl0 : Wire) : (m s : Nat) → (K : Nat) → Straight n s (s + m)
  | 0, s, _ => clNopP s
  | m + 1, s, K =>
    castStraight (by omega) ((clConstP cl0 s (K % 2 == 1)).append (clConstVecP cl0 m (s + 1) (K / 2)))

theorem clConstVecP_spec {n : Nat} (cl0 cl1 : Wire) (m : Nat) :
    ∀ (s K : Nat),
      ClSpec cl0 cl1 (clConstVecP (n := n) cl0 m s K) (fun _ h' =>
        clVecVal (slotVec m s 0 1 (s + m) (fun i => by omega)) h' = K % 2 ^ m) := by
  induction m with
  | zero =>
    intro s K
    exact (clNopP_spec cl0 cl1 s).weaken (fun _ _ _ _ => by simp [clVecVal, Nat.mod_one])
  | succ m ih =>
    intro s K
    refine (ClSpec.seqCast (by omega) (clConstP_spec cl0 cl1 s (K % 2 == 1))
      (ih (s + 1) (K / 2))).weaken ?_
    intro h h' _ ⟨h1, _, hp1, hb0, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 0 1 (s + (m + 1)) (fun i => by omega)) h' =
        (h' ⟨s, by omega⟩).toNat +
          2 * clVecVal (slotVec m (s + 1) 0 1 (s + 1 + m) (fun i => by omega)) (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      congr 1
      apply clVecVal_congr_end; intro i
      exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have hbit0 : h' ⟨s, by omega⟩ = (K % 2 == 1) := by
      have p : h' ⟨s, by omega⟩ = h1 ⟨s, by omega⟩ := hp1 ⟨s, by omega⟩
      exact p.trans hb0
    rw [hv, hbit0, hrest]
    have hmod : ((K % 2 == 1) : Bool).toNat = K % 2 := by
      rcases Nat.mod_two_eq_zero_or_one K with h0' | h1'
      · simp [h0']
      · simp [h1']
    rw [hmod, pow_succ']
    have hmod2 : K % (2 * 2 ^ m) = K % 2 + 2 * ((K / 2) % 2 ^ m) := by
      have h1' := Nat.div_add_mod (K % (2 * 2 ^ m)) 2
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1'
      omega
    omega

/-- Classical `m`-bit ripple adder (`e = s + 5 * m`, sum at `slotVec m s 1 5`, cout at `clAddCoutIdx`). -/
def clAddVecP {n : Nat} (cl0 cl1 : Wire) :
    (m s : Nat) → ClVec m s → ClVec m s → Fin s → Straight n s (s + 5 * m)
  | 0, s, _, _, _ => castStraight (by omega) (clNopP s)
  | m + 1, s, a, b, cin =>
    castStraight (by omega)
      ((clFullAdderP cl0 cl1 s (a 0) (b 0) cin).append
        (clAddVecP cl0 cl1 m (s + 5)
          (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ))
          ⟨s + 4, by omega⟩))

def clAddCoutIdx (m s : Nat) (cin : Fin s) : Fin (s + 5 * m) :=
  if h : m = 0 then Fin.castLE (by omega) cin else ⟨s + 5 * m - 1, by omega⟩

theorem clAddVecP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (a b : ClVec m s) (cin : Fin s),
      ClSpec cl0 cl1 (clAddVecP (n := n) cl0 cl1 m s a b cin) (fun h h' =>
        clVecVal (slotVec m s 1 5 (s + 5 * m) (fun i => by omega)) h' +
          2 ^ m * (h' (clAddCoutIdx m s cin)).toNat =
        clVecVal a h + clVecVal b h + (h cin).toNat) := by
  induction m with
  | zero =>
    intro s a b cin
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun h h' _ heq => by
      have h1 : h' (clAddCoutIdx 0 s cin) = h cin := by
        have := congrFun heq cin; simpa [clAddCoutIdx] using this
      simp [clVecVal, h1])
  | succ m ih =>
    intro s a b cin
    refine (ClSpec.seqCast (by omega)
      (clFullAdderP_spec cl0 cl1 hne s (a 0) (b 0) cin)
      (ih (s + 5) (fun i => Fin.castLE (by omega) (a i.succ))
        (fun i => Fin.castLE (by omega) (b i.succ)) ⟨s + 4, by omega⟩)).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hfa, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 1 5 (s + 5 * (m + 1)) (fun i => by omega)) h' =
        (h1 ⟨s + 1, by omega⟩).toNat +
          2 * clVecVal (slotVec m (s + 5) 1 5 (s + 5 + 5 * m) (fun i => by omega))
            (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      · congr 1
        have p : h' ⟨s + 1, by omega⟩ = h1 ⟨s + 1, by omega⟩ := hp12 ⟨s + 1, by omega⟩
        have h0 : slotVec (m + 1) s 1 5 (s + 5 * (m + 1)) (fun i => by omega) 0 = ⟨s + 1, by omega⟩ :=
          Fin.ext (by simp [slotVec])
        rw [h0]; exact p
      · congr 1
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have hcout : h' (clAddCoutIdx (m + 1) s cin) =
        (fun j => h' (Fin.cast (show s + 5 + 5 * m = s + 5 * (m + 1) by omega) j))
          (clAddCoutIdx m (s + 5) ⟨s + 4, by omega⟩) := by
      apply congrArg h'; apply Fin.ext
      cases m with
      | zero => simp [clAddCoutIdx]
      | succ m' => simp [clAddCoutIdx]; omega
    have ha' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 5 by omega) (a i.succ)) h1 =
        clVecVal (fun i => a i.succ) h :=
      clVecVal_castVec (show s ≤ s + 5 by omega) (fun i => a i.succ) h h1 hp01
    have hb' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 5 by omega) (b i.succ)) h1 =
        clVecVal (fun i => b i.succ) h :=
      clVecVal_castVec (show s ≤ s + 5 by omega) (fun i => b i.succ) h h1 hp01
    rw [hv, hcout]
    rw [ha', hb'] at hrest
    simp only [clVecVal, pow_succ', Nat.mul_assoc]
    have hmul : (h1 ⟨s + 1, by omega⟩).toNat +
        2 * clVecVal (slotVec m (s + 5) 1 5 (s + 5 + 5 * m) (fun i => by omega))
          (fun j => h' (Fin.cast (by omega) j)) +
        2 * (2 ^ m * (h' (Fin.cast (show s + 5 + 5 * m = s + 5 * (m + 1) by omega)
          (clAddCoutIdx m (s + 5) ⟨s + 4, by omega⟩))).toNat) =
        (h1 ⟨s + 1, by omega⟩).toNat +
        2 * (clVecVal (fun i => a i.succ) h + clVecVal (fun i => b i.succ) h + (h1 ⟨s + 4, by omega⟩).toNat) := by
      have h' := congrArg (fun x => (h1 ⟨s + 1, by omega⟩).toNat + 2 * x) hrest
      simpa [Nat.mul_add, Nat.add_assoc] using h'
    omega

/-- Classical bitwise `not` on an `m`-bit `ClVec` (`e = s + m`, `0` T-model). -/
def clNotVecP {n : Nat} (cl0 : Wire) : (m s : Nat) → ClVec m s → Straight n s (s + m)
  | 0, s, _ => clNopP s
  | m + 1, s, v =>
    castStraight (by omega)
      ((clNotP cl0 s (v 0)).append (clNotVecP cl0 m (s + 1) (fun i => Fin.castLE (by omega) (v i.succ))))

theorem clNotVecP_spec {n : Nat} (cl0 cl1 : Wire) (m : Nat) :
    ∀ (s : Nat) (v : ClVec m s),
      ClSpec cl0 cl1 (clNotVecP (n := n) cl0 m s v) (fun h h' =>
        clVecVal (slotVec m s 0 1 (s + m) (fun i => by omega)) h' + clVecVal v h = 2 ^ m - 1) := by
  induction m with
  | zero =>
    intro s v
    exact (clNopP_spec cl0 cl1 s).weaken (fun _ _ _ _ => by simp [clVecVal])
  | succ m ih =>
    intro s v
    refine (ClSpec.seqCast (by omega) (clNotP_spec cl0 cl1 s (v 0))
      (ih (s + 1) (fun i => Fin.castLE (by omega) (v i.succ)))).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hnot0, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 0 1 (s + (m + 1)) (fun i => by omega)) h' =
        (!h (v 0)).toNat +
          2 * clVecVal (slotVec m (s + 1) 0 1 (s + 1 + m) (fun i => by omega))
            (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      · congr 1
        have p : h' ⟨s, by omega⟩ = h1 ⟨s, by omega⟩ := hp12 ⟨s, by omega⟩
        have h0 : slotVec (m + 1) s 0 1 (s + (m + 1)) (fun i => by omega) 0 = ⟨s, by omega⟩ :=
          Fin.ext (by simp [slotVec])
        rw [h0]; exact p.trans hnot0
      · congr 1
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have hv' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 1 by omega) (v i.succ)) h1 =
        clVecVal (fun i => v i.succ) h :=
      clVecVal_castVec (show s ≤ s + 1 by omega) (fun i => v i.succ) h h1 hp01
    rw [hv'] at hrest
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [hv]
    simp only [clVecVal, pow_succ']
    cases hb0 : h (v 0) <;> simp only [hb0, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] <;> omega

/-- Classical bitwise mux `if h sel then a else b` (`e = s + 3 * m`, result at `slotVec m s 2 3`). -/
def clMuxVecP {n : Nat} (cl0 cl1 : Wire) :
    (m s : Nat) → Fin s → ClVec m s → ClVec m s → Straight n s (s + 3 * m)
  | 0, s, _, _, _ => castStraight (by omega) (clNopP s)
  | m + 1, s, sel, a, b =>
    castStraight (by omega)
      ((clMuxP cl0 cl1 s sel (a 0) (b 0)).append
        (clMuxVecP cl0 cl1 m (s + 3)
          (Fin.castLE (by omega) sel)
          (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ))))

theorem clMuxVecP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (sel : Fin s) (a b : ClVec m s),
      ClSpec cl0 cl1 (clMuxVecP (n := n) cl0 cl1 m s sel a b) (fun h h' =>
        clVecVal (slotVec m s 2 3 (s + 3 * m) (fun i => by omega)) h' =
          if h sel then clVecVal a h else clVecVal b h) := by
  induction m with
  | zero =>
    intro s sel a b
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun _ _ _ _ => by simp [clVecVal])
  | succ m ih =>
    intro s sel a b
    refine (ClSpec.seqCast (by omega) (clMuxP_spec cl0 cl1 hne s sel (a 0) (b 0))
      (ih (s + 3) (Fin.castLE (by omega) sel)
        (fun i => Fin.castLE (by omega) (a i.succ))
        (fun i => Fin.castLE (by omega) (b i.succ)))).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hmux0, hrest⟩
    have hv : clVecVal (slotVec (m + 1) s 2 3 (s + 3 * (m + 1)) (fun i => by omega)) h' =
        (if h sel then h (a 0) else h (b 0)).toNat +
          2 * clVecVal (slotVec m (s + 3) 2 3 (s + 3 + 3 * m) (fun i => by omega))
            (fun j => h' (Fin.cast (by omega) j)) := by
      simp only [clVecVal]
      congr 1
      · congr 1
        have p : h' ⟨s + 2, by omega⟩ = h1 ⟨s + 2, by omega⟩ := hp12 ⟨s + 2, by omega⟩
        have h0 : slotVec (m + 1) s 2 3 (s + 3 * (m + 1)) (fun i => by omega) 0 = ⟨s + 2, by omega⟩ :=
          Fin.ext (by simp [slotVec])
        rw [h0]; exact p.trans hmux0
      · congr 1
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (by simp [slotVec]; omega))
    have ha' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 3 by omega) (a i.succ)) h1 =
        clVecVal (fun i => a i.succ) h :=
      clVecVal_castVec (show s ≤ s + 3 by omega) (fun i => a i.succ) h h1 hp01
    have hb' : clVecVal (fun i : Fin m => Fin.castLE (show s ≤ s + 3 by omega) (b i.succ)) h1 =
        clVecVal (fun i => b i.succ) h :=
      clVecVal_castVec (show s ≤ s + 3 by omega) (fun i => b i.succ) h h1 hp01
    rw [hv, hrest, hp01 sel, ha', hb']
    simp only [clVecVal]
    cases h sel <;> rfl

/-- Generic `m`-bit modular addition `(a + b) % pMod` for `pMod + cMod = 2 ^ m` (`e = s + 5 + 14 * m`). -/
def clAddModPGen {n : Nat} (cl0 cl1 : Wire) (m cMod s : Nat) (a b : ClVec m s) :
    Straight n s (s + 5 + 14 * m) :=
  let p1 : Straight n s (s + 1 + 5 * m) :=
    (clConstP cl0 s false).append
      (clAddVecP cl0 cl1 m (s + 1) (castVec (by omega) a) (castVec (by omega) b) ⟨s, by omega⟩)
  let p2 : Straight n s (s + 1 + 6 * m) :=
    castStraight (by omega) (p1.append (clConstVecP cl0 m (s + 1 + 5 * m) cMod))
  let p3 : Straight n s (s + 2 + 6 * m) :=
    castStraight (by omega) (p2.append (clConstP cl0 (s + 1 + 6 * m) false))
  let sum1 : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1) 1 5 (s + 2 + 6 * m) (fun i => by omega)
  let cVec : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1 + 5 * m) 0 1 (s + 2 + 6 * m) (fun i => by omega)
  let p4 : Straight n s (s + 2 + 11 * m) :=
    castStraight (by omega) (p3.append (clAddVecP cl0 cl1 m (s + 2 + 6 * m) sum1 cVec ⟨s + 1 + 6 * m, by omega⟩))
  let p5 : Straight n s (s + 5 + 11 * m) :=
    castStraight (by omega) (p4.append (clOrP cl0 cl1 (s + 2 + 11 * m) ⟨s + 5 * m, by omega⟩ ⟨s + 1 + 11 * m, by omega⟩))
  let diff2 : ClVec m (s + 5 + 11 * m) := slotVec m (s + 2 + 6 * m) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  let sum1' : ClVec m (s + 5 + 11 * m) := slotVec m (s + 1) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  castStraight (by omega) (p5.append (clMuxVecP cl0 cl1 m (s + 5 + 11 * m) ⟨s + 4 + 11 * m, by omega⟩ diff2 sum1'))

def clAddModOut (m s : Nat) : ClVec m (s + 5 + 14 * m) :=
  slotVec m (s + 5 + 11 * m) 2 3 (s + 5 + 14 * m) (fun i => by omega)

theorem clAddModPGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m)
    (s : Nat) (a b : ClVec m s) :
    ClSpec cl0 cl1 (clAddModPGen (n := n) cl0 cl1 m cMod s a b) (fun h h' =>
      clVecVal a h < pMod → clVecVal b h < pMod →
      clVecVal (clAddModOut m s) h' = (clVecVal a h + clVecVal b h) % pMod) := by
  have hc_lt : cMod < 2 ^ m := by omega
  let sum1 : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1) 1 5 (s + 2 + 6 * m) (fun i => by omega)
  let cVec : ClVec m (s + 2 + 6 * m) := slotVec m (s + 1 + 5 * m) 0 1 (s + 2 + 6 * m) (fun i => by omega)
  let diff2 : ClVec m (s + 5 + 11 * m) := slotVec m (s + 2 + 6 * m) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  let sum1' : ClVec m (s + 5 + 11 * m) := slotVec m (s + 1) 1 5 (s + 5 + 11 * m) (fun i => by omega)
  have sp1 := (clConstP_spec (n := n) cl0 cl1 s false).seq
    (clAddVecP_spec (n := n) cl0 cl1 hne m (s + 1) (castVec (by omega) a) (castVec (by omega) b) ⟨s, by omega⟩)
  have sp2 := ClSpec.seqCast (show s + 1 + 5 * m + m = s + 1 + 6 * m by omega) sp1
    (clConstVecP_spec (n := n) cl0 cl1 m (s + 1 + 5 * m) cMod)
  have sp3 := ClSpec.seqCast (show s + 1 + 6 * m + 1 = s + 2 + 6 * m by omega) sp2
    (clConstP_spec (n := n) cl0 cl1 (s + 1 + 6 * m) false)
  have sp4 := ClSpec.seqCast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) sp3
    (clAddVecP_spec (n := n) cl0 cl1 hne m (s + 2 + 6 * m) sum1 cVec ⟨s + 1 + 6 * m, by omega⟩)
  have sp5 := ClSpec.seqCast (show s + 2 + 11 * m + 3 = s + 5 + 11 * m by omega) sp4
    (clOrP_spec (n := n) cl0 cl1 hne (s + 2 + 11 * m) ⟨s + 5 * m, by omega⟩ ⟨s + 1 + 11 * m, by omega⟩)
  have sp6 := ClSpec.seqCast (show s + 5 + 11 * m + 3 * m = s + 5 + 14 * m by omega) sp5
    (clMuxVecP_spec (n := n) cl0 cl1 hne m (s + 5 + 11 * m) ⟨s + 4 + 11 * m, by omega⟩ diff2 sum1')
  refine sp6.weaken ?_
  intro h h6 _ ⟨h5, _, hp56, ⟨h4, _, hp45, ⟨h3, _, hp34, ⟨h2, _, hp23, ⟨h1, _, hp12, ⟨h0, hp0, hp01, hz0, hadd1⟩, hcW⟩, hz1⟩, hadd2⟩, hov⟩, hmux⟩ ha_lt hb_lt
  have hpres23 (k : Nat) (hk : k < s + 1 + 6 * m) : h3 ⟨k, by omega⟩ = h2 ⟨k, hk⟩ := hp23 ⟨k, hk⟩
  have hpres12 (k : Nat) (hk : k < s + 1 + 5 * m) : h2 ⟨k, by omega⟩ = h1 ⟨k, hk⟩ := hp12 ⟨k, hk⟩
  have hpres34 (k : Nat) (hk : k < s + 2 + 6 * m) : h4 ⟨k, by omega⟩ = h3 ⟨k, hk⟩ := hp34 ⟨k, hk⟩
  have hpres45 (k : Nat) (hk : k < s + 2 + 11 * m) : h5 ⟨k, by omega⟩ = h4 ⟨k, hk⟩ := hp45 ⟨k, hk⟩
  have ha0 : clVecVal (castVec (show s ≤ s + 1 by omega) a) h0 = clVecVal a h := clVecVal_castVec _ a h h0 hp0
  have hb0 : clVecVal (castVec (show s ≤ s + 1 by omega) b) h0 = clVecVal b h := clVecVal_castVec _ b h h0 hp0
  rw [ha0, hb0, hz0] at hadd1; simp only [Bool.toNat_false, Nat.add_zero] at hadd1
  have hsum1_lt : clVecVal (slotVec m (s + 1) 1 5 (s + 1 + 5 * m) (fun i => by omega)) h1 < 2 ^ m := clVecVal_lt _ h1
  have hsum1_eq : clVecVal sum1 h3 = clVecVal (slotVec m (s + 1) 1 5 (s + 1 + 5 * m) (fun i => by omega)) h1 := by
    apply clVecVal_congr_end; intro i
    exact (hpres23 (s + 1 + 1 + i.val * 5) (by omega)).trans (hpres12 _ (by omega))
  have hcVec_eq : clVecVal cVec h3 = cMod := by
    have hv : clVecVal cVec h3 =
        clVecVal (slotVec m (s + 1 + 5 * m) 0 1 (s + 1 + 5 * m + m) (fun i => by omega))
          (fun j => h2 (Fin.cast (by omega) j)) := by
      apply clVecVal_congr_end; intro i
      exact hpres23 (s + 1 + 5 * m + 0 + i.val * 1) (by omega)
    rw [hv, hcW, Nat.mod_eq_of_lt hc_lt]
  have hz1' : h3 ⟨s + 1 + 6 * m, by omega⟩ = false := hz1
  rw [hsum1_eq, hcVec_eq, hz1'] at hadd2; simp only [Bool.toNat_false, Nat.add_zero] at hadd2
  have hdiff_lt : clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
      (fun j => h4 (Fin.cast (by omega) j)) < 2 ^ m := clVecVal_lt _ _
  have hc1_idx : (⟨s + 5 * m, by omega⟩ : Fin (s + 1 + 5 * m)) = clAddCoutIdx m (s + 1) ⟨s, by omega⟩ := by
    apply Fin.ext; unfold clAddCoutIdx; rw [dif_neg (by omega)]; dsimp; omega
  have hc2_idx : (⟨s + 1 + 11 * m, by omega⟩ : Fin (s + 2 + 6 * m + 5 * m)) =
      clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩ := by
    apply Fin.ext; unfold clAddCoutIdx; rw [dif_neg (by omega)]; dsimp; omega
  have hc1_pres : h4 ⟨s + 5 * m, by omega⟩ = h1 (clAddCoutIdx m (s + 1) ⟨s, by omega⟩) :=
    ((hpres34 _ (by omega)).trans ((hpres23 _ (by omega)).trans (hpres12 _ (by omega)))).trans (congrArg h1 hc1_idx)
  have hc2_pres : h4 ⟨s + 1 + 11 * m, by omega⟩ =
      (fun j => h4 (Fin.cast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) j))
        (clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩) := by
    rw [← hc2_idx]; rfl
  have hov' : h5 ⟨s + 4 + 11 * m, by omega⟩ =
      (h1 (clAddCoutIdx m (s + 1) ⟨s, by omega⟩) ||
        (fun j => h4 (Fin.cast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) j))
          (clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩)) := by
    have h5e : h5 ⟨s + 4 + 11 * m, by omega⟩ = h5 (Fin.cast (show s + 2 + 11 * m + 3 = s + 5 + 11 * m by omega)
        ⟨(s + 2 + 11 * m) + 2, by omega⟩) := congrArg h5 (Fin.ext (by dsimp; omega))
    have hov'' : h5 (Fin.cast (show s + 2 + 11 * m + 3 = s + 5 + 11 * m by omega)
        ⟨(s + 2 + 11 * m) + 2, by omega⟩) = (h4 ⟨s + 5 * m, by omega⟩ || h4 ⟨s + 1 + 11 * m, by omega⟩) := hov
    rw [h5e, hov'', hc1_pres, hc2_pres]
  have hdiff_pres : clVecVal diff2 h5 =
      clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
        (fun j => h4 (Fin.cast (by omega) j)) := by
    apply clVecVal_congr_end; intro i
    exact hpres45 (s + 2 + 6 * m + 1 + i.val * 5) (by omega)
  have hsum1_pres : clVecVal sum1' h5 =
      clVecVal (slotVec m (s + 1) 1 5 (s + 1 + 5 * m) (fun i => by omega)) h1 := by
    apply clVecVal_congr_end; intro i
    exact (hpres45 _ (by omega)).trans ((hpres34 _ (by omega)).trans ((hpres23 _ (by omega)).trans (hpres12 _ (by omega))))
  have hout_eq : clVecVal (clAddModOut m s) h6 =
      clVecVal (slotVec m (s + 5 + 11 * m) 2 3 (s + 5 + 11 * m + 3 * m) (fun i => by omega))
        (fun j => h6 (Fin.cast (by omega) j)) :=
    clVecVal_congr_end _ _ h6 _ (fun i => congrArg h6 (Fin.ext (by simp [clAddModOut, slotVec])))
  rw [hout_eq, hmux, hov', hdiff_pres, hsum1_pres]
  cases hc1 : h1 (clAddCoutIdx m (s + 1) ⟨s, by omega⟩) <;>
  cases hc2 : (fun j => h4 (Fin.cast (show s + 2 + 6 * m + 5 * m = s + 2 + 11 * m by omega) j))
      (clAddCoutIdx m (s + 2 + 6 * m) ⟨s + 1 + 6 * m, by omega⟩)
  · simp only [hc1, hc2, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at hadd1 hadd2 ⊢
    rw [hadd1, Nat.mod_eq_of_lt (by omega)]
  · simp only [hc1, hc2, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
      Bool.false_or, ↓reduceIte] at hadd1 hadd2 ⊢
    have hsub : clVecVal a h + clVecVal b h =
        clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
          (fun j => h4 (Fin.cast (by omega) j)) + pMod := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hc1, hc2, Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
      Bool.true_or, ↓reduceIte] at hadd1 hadd2 ⊢
    have hsub : clVecVal a h + clVecVal b h =
        clVecVal (slotVec m (s + 2 + 6 * m) 1 5 (s + 2 + 6 * m + 5 * m) (fun i => by omega))
          (fun j => h4 (Fin.cast (by omega) j)) + pMod := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [hc1, hc2, Bool.toNat_true, Nat.mul_one] at hadd1 hadd2
    omega

/-- Classical 256-bit modular addition `(a + b) % p` (`e = s + 3589`, `0` T-model). -/
def clAddModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a b : ClVec 256 s) : Straight n s (s + 3589) :=
  castStraight (by omega) (clAddModPGen cl0 cl1 256 cNat s a b)

def clAddModPOut (s : Nat) : ClVec 256 (s + 3589) :=
  slotVec 256 (s + 2821) 2 3 (s + 3589) (fun i => by omega)

theorem clAddModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a b : ClVec 256 s) :
    ClSpec cl0 cl1 (clAddModP (n := n) cl0 cl1 s a b) (fun h h' =>
      clVecVal a h < ECDSAAdd.p → clVecVal b h < ECDSAAdd.p →
      clVecVal (clAddModPOut s) h' = (clVecVal a h + clVecVal b h) % ECDSAAdd.p) := by
  refine (ClSpec.castEnd (show s + 5 + 14 * 256 = s + 3589 by omega)
    (clAddModPGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p cNat p_pos p_add_cNat s a b)).weaken ?_
  intro h h' _ hp ha hb
  rw [← hp ha hb]
  apply clVecVal_congr_end; intro i
  exact congrArg h' (Fin.ext (by simp [clAddModPOut, clAddModOut, slotVec]))

attribute [local irreducible] clConstVecP clAddVecP clNotVecP clMuxVecP clAddModPGen clAddModP

/-- Classical OR-fold of an `m`-bit `ClVec` (`e = s + 3 * m + 1`, result at `s + 3 * m`). -/
def clAnyBitP {n : Nat} (cl0 cl1 : Wire) : (m s : Nat) → ClVec m s → Straight n s (s + 3 * m + 1)
  | 0, s, _ => castStraight (by omega) (clConstP cl0 s false)
  | m + 1, s, v =>
    castStraight (by omega)
      ((clAnyBitP cl0 cl1 m s (fun i => v i.succ)).append
        (clOrP cl0 cl1 (s + 3 * m + 1) (Fin.castLE (by omega) (v 0)) ⟨s + 3 * m, by omega⟩))

theorem clAnyBitP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (v : ClVec m s),
      ClSpec cl0 cl1 (clAnyBitP (n := n) cl0 cl1 m s v)
        (fun h h' => h' ⟨s + 3 * m, by omega⟩ = decide (clVecVal v h ≠ 0)) := by
  induction m with
  | zero =>
    intro s v
    refine (ClSpec.castEnd (by omega) (clConstP_spec cl0 cl1 s false)).weaken ?_
    intro h h' _ h0
    have he : h' ⟨s + 3 * 0, by omega⟩ = h' (Fin.cast (show s + 1 = s + 3 * 0 + 1 by omega) ⟨s, by omega⟩) :=
      congrArg h' (Fin.ext (by dsimp))
    have h0' : h' (Fin.cast (show s + 1 = s + 3 * 0 + 1 by omega) ⟨s, by omega⟩) = false := h0
    rw [he, h0']; simp [clVecVal]
  | succ m ih =>
    intro s v
    refine (ClSpec.seqCast (by omega) (ih s (fun i => v i.succ))
      (clOrP_spec cl0 cl1 hne (s + 3 * m + 1) (Fin.castLE (by omega) (v 0)) ⟨s + 3 * m, by omega⟩)).weaken ?_
    intro h h' _ ⟨h1, hp01, _, hrest, hor⟩
    have he : h' ⟨s + 3 * (m + 1), by omega⟩ =
        h' (Fin.cast (show s + 3 * m + 1 + 3 = s + 3 * (m + 1) + 1 by omega) ⟨(s + 3 * m + 1) + 2, by omega⟩) :=
      congrArg h' (Fin.ext (by dsimp; omega))
    have hor' : h' (Fin.cast (show s + 3 * m + 1 + 3 = s + 3 * (m + 1) + 1 by omega) ⟨(s + 3 * m + 1) + 2, by omega⟩) =
        (h1 (Fin.castLE (by omega) (v 0)) || h1 ⟨s + 3 * m, by omega⟩) := hor
    rw [he, hor', hp01 (v 0), hrest]
    simp only [clVecVal]
    rcases Bool.eq_false_or_eq_true (h (v 0)) with hb0 | hb0 <;>
      by_cases hz : clVecVal (fun i => v i.succ) h = 0 <;> simp [hb0, hz]

theorem clVecVal_const_false {m s : Nat} (idx : Fin s) (h : Fin s → Bool) (hf : h idx = false) :
    clVecVal (fun _ : Fin m => idx) h = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [clVecVal, hf, ih]

/-- Generic `m`-bit modular negation `(-a) % pMod` (`e = s + 2 + 13 * m`). -/
def clNegModPGen {n : Nat} (cl0 cl1 : Wire) (m pMod s : Nat) (a : ClVec m s) :
    Straight n s (s + 2 + 13 * m) :=
  let p1 : Straight n s (s + 4 * m + 1) :=
    castStraight (by omega)
      ((clAnyBitP cl0 cl1 m s a).append (clNotVecP cl0 m (s + 3 * m + 1) (castVec (by omega) a)))
  let p2 : Straight n s (s + 5 * m + 1) :=
    castStraight (by omega) (p1.append (clConstVecP cl0 m (s + 4 * m + 1) (pMod + 1)))
  let p3 : Straight n s (s + 5 * m + 2) :=
    castStraight (by omega) (p2.append (clConstP cl0 (s + 5 * m + 1) false))
  let na' : ClVec m (s + 5 * m + 2) := slotVec m (s + 3 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let p1' : ClVec m (s + 5 * m + 2) := slotVec m (s + 4 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let p4 : Straight n s (s + 10 * m + 2) :=
    castStraight (by omega) (p3.append (clAddVecP cl0 cl1 m (s + 5 * m + 2) na' p1' ⟨s + 5 * m + 1, by omega⟩))
  let diffW : ClVec m (s + 10 * m + 2) := slotVec m (s + 5 * m + 2) 1 5 (s + 10 * m + 2) (fun i => by omega)
  let zeroW : ClVec m (s + 10 * m + 2) := fun _ => ⟨s + 5 * m + 1, by omega⟩
  castStraight (by omega) (p4.append (clMuxVecP cl0 cl1 m (s + 10 * m + 2) ⟨s + 3 * m, by omega⟩ diffW zeroW))

def clNegModOut (m s : Nat) : ClVec m (s + 2 + 13 * m) :=
  slotVec m (s + 10 * m + 2) 2 3 (s + 2 + 13 * m) (fun i => by omega)

theorem clNegModPGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod : Nat) (hp1_lt : pMod + 1 < 2 ^ m) (s : Nat) (a : ClVec m s) :
    ClSpec cl0 cl1 (clNegModPGen (n := n) cl0 cl1 m pMod s a) (fun h h' =>
      clVecVal a h < pMod →
      clVecVal (clNegModOut m s) h' = if clVecVal a h = 0 then 0 else pMod - clVecVal a h) := by
  let na' : ClVec m (s + 5 * m + 2) := slotVec m (s + 3 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let p1' : ClVec m (s + 5 * m + 2) := slotVec m (s + 4 * m + 1) 0 1 (s + 5 * m + 2) (fun i => by omega)
  let diffW : ClVec m (s + 10 * m + 2) := slotVec m (s + 5 * m + 2) 1 5 (s + 10 * m + 2) (fun i => by omega)
  let zeroW : ClVec m (s + 10 * m + 2) := fun _ => ⟨s + 5 * m + 1, by omega⟩
  have sp1 := ClSpec.seqCast (show s + 3 * m + 1 + m = s + 4 * m + 1 by omega)
    (clAnyBitP_spec (n := n) cl0 cl1 hne m s a)
    (clNotVecP_spec (n := n) cl0 cl1 m (s + 3 * m + 1) (castVec (by omega) a))
  have sp2 := ClSpec.seqCast (show s + 4 * m + 1 + m = s + 5 * m + 1 by omega) sp1
    (clConstVecP_spec (n := n) cl0 cl1 m (s + 4 * m + 1) (pMod + 1))
  have sp3 := ClSpec.seqCast (show s + 5 * m + 1 + 1 = s + 5 * m + 2 by omega) sp2
    (clConstP_spec (n := n) cl0 cl1 (s + 5 * m + 1) false)
  have sp4 := ClSpec.seqCast (show s + 5 * m + 2 + 5 * m = s + 10 * m + 2 by omega) sp3
    (clAddVecP_spec (n := n) cl0 cl1 hne m (s + 5 * m + 2) na' p1' ⟨s + 5 * m + 1, by omega⟩)
  have sp5 := ClSpec.seqCast (show s + 10 * m + 2 + 3 * m = s + 2 + 13 * m by omega) sp4
    (clMuxVecP_spec (n := n) cl0 cl1 hne m (s + 10 * m + 2) ⟨s + 3 * m, by omega⟩ diffW zeroW)
  refine sp5.weaken ?_
  intro h h5 _ ⟨h4, _, hp45, ⟨h3, _, hp34, ⟨h2, _, hp23, ⟨h1, _, hp12, ⟨h0, hp0, hp01, hnz, hna⟩, hp1W⟩, hz0⟩, hadd⟩, hmux⟩ ha_lt
  have hpres01 (k : Nat) (hk : k < s + 3 * m + 1) : h1 ⟨k, by omega⟩ = h0 ⟨k, hk⟩ := hp01 ⟨k, hk⟩
  have hpres12 (k : Nat) (hk : k < s + 4 * m + 1) : h2 ⟨k, by omega⟩ = h1 ⟨k, hk⟩ := hp12 ⟨k, hk⟩
  have hpres23 (k : Nat) (hk : k < s + 5 * m + 1) : h3 ⟨k, by omega⟩ = h2 ⟨k, hk⟩ := hp23 ⟨k, hk⟩
  have hpres34 (k : Nat) (hk : k < s + 5 * m + 2) : h4 ⟨k, by omega⟩ = h3 ⟨k, hk⟩ := hp34 ⟨k, hk⟩
  have ha0 : clVecVal (castVec (show s ≤ s + 3 * m + 1 by omega) a) h0 = clVecVal a h := clVecVal_castVec _ a h h0 hp0
  rw [ha0] at hna
  have hna_pres : clVecVal na' h3 =
      clVecVal (slotVec m (s + 3 * m + 1) 0 1 (s + 3 * m + 1 + m) (fun i => by omega))
        (fun j => h1 (Fin.cast (by omega) j)) := by
    apply clVecVal_congr_end; intro i
    exact (hpres23 (s + 3 * m + 1 + 0 + i.val * 1) (by omega)).trans (hpres12 _ (by omega))
  have hp1_pres : clVecVal p1' h3 = pMod + 1 := by
    have hv : clVecVal p1' h3 =
        clVecVal (slotVec m (s + 4 * m + 1) 0 1 (s + 4 * m + 1 + m) (fun i => by omega))
          (fun j => h2 (Fin.cast (by omega) j)) := by
      apply clVecVal_congr_end; intro i
      exact hpres23 (s + 4 * m + 1 + 0 + i.val * 1) (by omega)
    rw [hv, hp1W, Nat.mod_eq_of_lt hp1_lt]
  have hz0' : h3 ⟨s + 5 * m + 1, by omega⟩ = false := hz0
  rw [hna_pres, hp1_pres, hz0'] at hadd; simp only [Bool.toNat_false, Nat.add_zero] at hadd
  have hdiff_lt : clVecVal diffW h4 < 2 ^ m := clVecVal_lt diffW h4
  have hnz_pres : h4 ⟨s + 3 * m, by omega⟩ = decide (clVecVal a h ≠ 0) :=
    ((hpres34 _ (by omega)).trans ((hpres23 _ (by omega)).trans ((hpres12 _ (by omega)).trans (hpres01 _ (by omega))))).trans hnz
  have hzw0 : clVecVal zeroW h4 = 0 :=
    clVecVal_const_false ⟨s + 5 * m + 1, by omega⟩ h4 ((hpres34 _ (by omega)).trans hz0')
  have hout_eq : clVecVal (clNegModOut m s) h5 =
      clVecVal (slotVec m (s + 10 * m + 2) 2 3 (s + 10 * m + 2 + 3 * m) (fun i => by omega))
        (fun j => h5 (Fin.cast (by omega) j)) :=
    clVecVal_congr_end _ _ h5 _ (fun i => congrArg h5 (Fin.ext (by simp [clNegModOut, slotVec])))
  rw [hout_eq, hmux, hnz_pres, hzw0]
  by_cases ha0' : clVecVal a h = 0
  · simp [ha0']
  · simp only [ha0', ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hdiff_eq : clVecVal diffW h4 =
        clVecVal (slotVec m (s + 5 * m + 2) 1 5 (s + 5 * m + 2 + 5 * m) (fun i => by omega))
          (fun j => h4 (Fin.cast (by omega) j)) :=
      clVecVal_congr_end _ _ h4 _ (fun i => congrArg h4 (Fin.ext (by simp [diffW, slotVec])))
    rw [hdiff_eq]
    cases hc : (fun j => h4 (Fin.cast (show s + 5 * m + 2 + 5 * m = s + 10 * m + 2 by omega) j))
        (clAddCoutIdx m (s + 5 * m + 2) ⟨s + 5 * m + 1, by omega⟩) <;>
      simp only [hc, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hadd <;>
      omega

/-- Classical 256-bit modular negation `(-a) % p` (`e = s + 3330`, `0` T-model). -/
def clNegModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a : ClVec 256 s) : Straight n s (s + 3330) :=
  castStraight (by omega) (clNegModPGen cl0 cl1 256 ECDSAAdd.p s a)

def clNegModPOut (s : Nat) : ClVec 256 (s + 3330) :=
  slotVec 256 (s + 2562) 2 3 (s + 3330) (fun i => by omega)

theorem clNegModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a : ClVec 256 s) :
    ClSpec cl0 cl1 (clNegModP (n := n) cl0 cl1 s a) (fun h h' =>
      clVecVal a h < ECDSAAdd.p →
      clVecVal (clNegModPOut s) h' = if clVecVal a h = 0 then 0 else ECDSAAdd.p - clVecVal a h) := by
  have hp256 := p_add_cNat
  have hp1_lt : ECDSAAdd.p + 1 < 2 ^ 256 := by unfold cNat at hp256; omega
  refine (ClSpec.castEnd (show s + 2 + 13 * 256 = s + 3330 by omega)
    (clNegModPGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p hp1_lt s a)).weaken ?_
  intro h h' _ hp ha
  rw [← hp ha]
  apply clVecVal_congr_end; intro i
  exact congrArg h' (Fin.ext (by simp [clNegModPOut, clNegModOut, slotVec]))

attribute [local irreducible] clVecVal clAnyBitP clNegModPGen clNegModP

/-- Generic `m`-bit iterated classical doubling `(2^k * a) % pMod` (`e = s + (5 + 14 * m) * k`). -/
def clMul2PowModGen {n : Nat} (cl0 cl1 : Wire) (m cMod : Nat) :
    (k s : Nat) → ClVec m s → Straight n s (s + (5 + 14 * m) * k)
  | 0, s, _ => castStraight (by omega) (clNopP s)
  | k + 1, s, a =>
    castStraight (by rw [Nat.mul_succ]; omega)
      ((castStraight (by omega) (clAddModPGen cl0 cl1 m cMod s a a)).append
        (clMul2PowModGen cl0 cl1 m cMod k (s + (5 + 14 * m))
          (fun i => Fin.cast (by omega) (clAddModOut m s i))))

def clMul2PowModGenOut (m k s : Nat) (a : ClVec m s) : ClVec m (s + (5 + 14 * m) * k) :=
  match k with
  | 0 => fun i => Fin.cast (by omega) (a i)
  | k + 1 => fun i => Fin.cast (by rw [Nat.mul_succ]; omega) (clAddModOut m (s + (5 + 14 * m) * k) i)

theorem clMul2PowModGenOut_succ_val (m k s : Nat) (a : ClVec m s) (i : Fin m) :
    (clMul2PowModGenOut m (k + 1) s a i).val =
      (clMul2PowModGenOut m k (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)) i).val := by
  cases k with
  | zero => simp [clMul2PowModGenOut, clAddModOut, slotVec]
  | succ k' => simp [clMul2PowModGenOut, clAddModOut, slotVec]; rw [Nat.mul_succ]; omega

theorem clMul2PowModGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m) (k : Nat) :
    ∀ (s : Nat) (a : ClVec m s),
      ClSpec cl0 cl1 (clMul2PowModGen (n := n) cl0 cl1 m cMod k s a) (fun h h' =>
        clVecVal a h < pMod →
        clVecVal (clMul2PowModGenOut m k s a) h' = (2 ^ k * clVecVal a h) % pMod) := by
  induction k with
  | zero =>
    intro s a
    refine (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken ?_
    intro h h' _ heq ha
    have hv : clVecVal (clMul2PowModGenOut m 0 s a) h' = clVecVal a h := by
      apply clVecVal_congr_end; intro i; exact congrFun heq (a i)
    rw [hv, pow_zero, Nat.one_mul, Nat.mod_eq_of_lt ha]
  | succ k ih =>
    intro s a
    have hstep := ClSpec.castEnd (show s + 5 + 14 * m = s + (5 + 14 * m) by omega)
      (clAddModPGen_spec (n := n) cl0 cl1 hne m hm pMod cMod hp_pos hpc s a a)
    refine (ClSpec.seqCast (by rw [Nat.mul_succ]; omega) hstep
      (ih (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)))).weaken ?_
    intro h h' _ ⟨h1, _, _, hd, hr⟩ ha
    have hd_raw := hd ha ha
    have hd' : clVecVal (fun j => Fin.cast (show s + 5 + 14 * m = s + (5 + 14 * m) by omega) (clAddModOut m s j)) h1 =
        (clVecVal a h + clVecVal a h) % pMod := by
      rw [← hd_raw]
      apply clVecVal_congr_end; intro i; rfl
    have hr' := hr (by rw [hd']; exact Nat.mod_lt _ hp_pos)
    have hout : clVecVal (clMul2PowModGenOut m (k + 1) s a) h' =
        clVecVal (clMul2PowModGenOut m k (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)))
          (fun j => h' (Fin.cast (by rw [Nat.mul_succ]; omega) j)) := by
      apply clVecVal_congr_end; intro i
      exact congrArg h' (Fin.ext (clMul2PowModGenOut_succ_val m k s a i))
    rw [hout, hr', hd', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
    have hmul : 2 ^ k * (clVecVal a h + clVecVal a h) = 2 ^ k * 2 * clVecVal a h := by
      rw [← Nat.two_mul, ← Nat.mul_assoc]
    rw [hmul]

/-- Generic `m`-bit classical table `T[0..rem-1]` with `T[v] = (cur + v * base) % pMod`. -/
def clTableAuxGen {n : Nat} (cl0 cl1 : Wire) (m cMod : Nat) :
    (rem s : Nat) → ClVec m s → ClVec m s → Straight n s (s + (5 + 14 * m) * rem)
  | 0, s, _, _ => castStraight (by omega) (clNopP s)
  | rem + 1, s, base, cur =>
    castStraight (by rw [Nat.mul_succ]; omega)
      ((castStraight (by omega) (clAddModPGen cl0 cl1 m cMod s cur base)).append
        (clTableAuxGen cl0 cl1 m cMod rem (s + (5 + 14 * m))
          (castVec (by omega) base)
          (fun j => Fin.cast (by omega) (clAddModOut m s j))))

def clTableAuxGenEntry (m rem s : Nat) (cur0 : ClVec m s) (v : Nat) (hv : v < rem) :
    ClVec m (s + (5 + 14 * m) * rem) :=
  match v with
  | 0 => castVec (by omega) cur0
  | v' + 1 =>
    castVec (show s + (5 + 14 * m) * v' + 5 + 14 * m ≤ s + (5 + 14 * m) * rem by
      have hm := Nat.mul_le_mul_left (5 + 14 * m) (Nat.le_of_lt hv)
      rw [Nat.mul_succ] at hm; omega)
      (clAddModOut m (s + (5 + 14 * m) * v'))

theorem clTableAuxGenEntry_succ_val (m rem s : Nat) (cur0 : ClVec m s) (v' : Nat) (hv : v' + 1 < rem + 1)
    (i : Fin m) :
    (clTableAuxGenEntry m (rem + 1) s cur0 (v' + 1) hv i).val =
      (clTableAuxGenEntry m rem (s + (5 + 14 * m)) (fun j => Fin.cast (by omega) (clAddModOut m s j)) v' (by omega) i).val := by
  cases v' with
  | zero => simp [clTableAuxGenEntry, castVec, clAddModOut, slotVec]
  | succ v'' => simp [clTableAuxGenEntry, castVec, clAddModOut, slotVec]; rw [Nat.mul_succ]; omega

theorem clTableAuxGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m) (rem : Nat) :
    ∀ (s : Nat) (base cur : ClVec m s),
      ClSpec cl0 cl1 (clTableAuxGen (n := n) cl0 cl1 m cMod rem s base cur) (fun h h' =>
        clVecVal base h < pMod → clVecVal cur h < pMod →
        ∀ v (hv : v < rem),
          clVecVal (clTableAuxGenEntry m rem s cur v hv) h' = (clVecVal cur h + v * clVecVal base h) % pMod) := by
  induction rem with
  | zero =>
    intro s base cur
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun _ _ _ _ _ _ v hv => by omega)
  | succ rem ih =>
    intro s base cur
    have hstep := ClSpec.castEnd (show s + 5 + 14 * m = s + (5 + 14 * m) by omega)
      (clAddModPGen_spec (n := n) cl0 cl1 hne m hm pMod cMod hp_pos hpc s cur base)
    refine (ClSpec.seqCast (by rw [Nat.mul_succ]; omega) hstep
      (ih (s + (5 + 14 * m)) (castVec (by omega) base)
        (fun j => Fin.cast (by omega) (clAddModOut m s j)))).weaken ?_
    intro h h' hpres ⟨h1, hp01, _, hnxt, hrest⟩ hb_lt hc_lt v hv
    cases v with
    | zero =>
      simp only [clTableAuxGenEntry, Nat.zero_mul, Nat.add_zero]
      rw [clVecVal_castVec _ cur h h' hpres, Nat.mod_eq_of_lt hc_lt]
    | succ v' =>
      have hnxt_raw := hnxt hc_lt hb_lt
      have hnxt' : clVecVal (fun j => Fin.cast (show s + 5 + 14 * m = s + (5 + 14 * m) by omega) (clAddModOut m s j)) h1 =
          (clVecVal cur h + clVecVal base h) % pMod := by
        rw [← hnxt_raw]; apply clVecVal_congr_end; intro i; rfl
      have hb1 : clVecVal (castVec (show s ≤ s + (5 + 14 * m) by omega) base) h1 = clVecVal base h :=
        clVecVal_castVec _ base h h1 hp01
      have hrv := hrest (by rw [hb1]; exact hb_lt) (by rw [hnxt']; exact Nat.mod_lt _ hp_pos) v' (by omega)
      have hentry : clVecVal (clTableAuxGenEntry m (rem + 1) s cur (v' + 1) hv) h' =
          clVecVal (clTableAuxGenEntry m rem (s + (5 + 14 * m))
            (fun j => Fin.cast (by omega) (clAddModOut m s j)) v' (by omega))
            (fun j => h' (Fin.cast (by rw [Nat.mul_succ]; omega) j)) := by
        apply clVecVal_congr_end; intro i
        exact congrArg h' (Fin.ext (clTableAuxGenEntry_succ_val m rem s cur v' hv i))
      rw [hentry, hrv, hnxt', hb1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hlin : clVecVal cur h + clVecVal base h + v' * clVecVal base h =
          clVecVal cur h + (v' + 1) * clVecVal base h := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hlin]

/-- Generic `m`-bit chunk table `T[0..cnt-1]` with `T[v] = (v * base) % pMod`. -/
def clChunkTableGen {n : Nat} (cl0 cl1 : Wire) (m cMod cnt s : Nat) (base : ClVec m s) :
    Straight n s (s + m + (5 + 14 * m) * cnt) :=
  (clConstVecP cl0 m s 0).append
    (clTableAuxGen cl0 cl1 m cMod cnt (s + m) (castVec (by omega) base)
      (slotVec m s 0 1 (s + m) (fun i => by omega)))

def clChunkTableGenEntry (m cnt s : Nat) (v : Nat) (hv : v < cnt) :
    ClVec m (s + m + (5 + 14 * m) * cnt) :=
  clTableAuxGenEntry m cnt (s + m) (slotVec m s 0 1 (s + m) (fun i => by omega)) v hv

theorem clChunkTableGen_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) (hm : 1 ≤ m)
    (pMod cMod : Nat) (hp_pos : 0 < pMod) (hpc : pMod + cMod = 2 ^ m) (cnt s : Nat) (base : ClVec m s) :
    ClSpec cl0 cl1 (clChunkTableGen (n := n) cl0 cl1 m cMod cnt s base) (fun h h' =>
      clVecVal base h < pMod →
      ∀ v (hv : v < cnt), clVecVal (clChunkTableGenEntry m cnt s v hv) h' = (v * clVecVal base h) % pMod) := by
  refine ((clConstVecP_spec (n := n) cl0 cl1 m s 0).seq
    (clTableAuxGen_spec (n := n) cl0 cl1 hne m hm pMod cMod hp_pos hpc cnt (s + m) (castVec (by omega) base)
      (slotVec m s 0 1 (s + m) (fun i => by omega)))).weaken ?_
  intro h h' _ ⟨h1, hp01, _, hzw, htbl⟩ hb_lt v hv
  have hb1 : clVecVal (castVec (show s ≤ s + m by omega) base) h1 = clVecVal base h :=
    clVecVal_castVec _ base h h1 hp01
  have hres := htbl (by rw [hb1]; exact hb_lt) (by rw [hzw, Nat.zero_mod]; exact hp_pos) v hv
  rw [clChunkTableGenEntry, hres, hzw, Nat.zero_mod, Nat.zero_add, hb1]

/-- secp256k1 256-bit specializations (1-line non-recursive instantiations, zero kernel unfolding). -/
def clMul2PowModP {n : Nat} (cl0 cl1 : Wire) (k s : Nat) (a : ClVec 256 s) : Straight n s (s + 3589 * k) :=
  castStraight (by omega) (clMul2PowModGen cl0 cl1 256 cNat k s a)

def clMul2PowModPOut (k s : Nat) (a : ClVec 256 s) : ClVec 256 (s + 3589 * k) :=
  fun i => Fin.cast (by omega) (clMul2PowModGenOut 256 k s a i)

theorem clMul2PowModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (k s : Nat) (a : ClVec 256 s) :
    ClSpec cl0 cl1 (clMul2PowModP (n := n) cl0 cl1 k s a) (fun h h' =>
      clVecVal a h < ECDSAAdd.p →
      clVecVal (clMul2PowModPOut k s a) h' = (2 ^ k * clVecVal a h) % ECDSAAdd.p) := by
  refine (ClSpec.castEnd (show s + (5 + 14 * 256) * k = s + 3589 * k by omega)
    (clMul2PowModGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p cNat p_pos p_add_cNat k s a)).weaken ?_
  intro h h' _ hp ha
  rw [← hp ha]; apply clVecVal_congr_end; intro i; rfl

def clChunkTableP {n : Nat} (cl0 cl1 : Wire) (cnt s : Nat) (base : ClVec 256 s) :
    Straight n s (s + 256 + 3589 * cnt) :=
  castStraight (by omega) (clChunkTableGen cl0 cl1 256 cNat cnt s base)

def clChunkTableEntry (cnt s : Nat) (v : Nat) (hv : v < cnt) : ClVec 256 (s + 256 + 3589 * cnt) :=
  fun i => Fin.cast (by omega) (clChunkTableGenEntry 256 cnt s v hv i)

theorem clChunkTableP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (cnt s : Nat) (base : ClVec 256 s) :
    ClSpec cl0 cl1 (clChunkTableP (n := n) cl0 cl1 cnt s base) (fun h h' =>
      clVecVal base h < ECDSAAdd.p →
      ∀ v (hv : v < cnt), clVecVal (clChunkTableEntry cnt s v hv) h' = (v * clVecVal base h) % ECDSAAdd.p) := by
  refine (ClSpec.castEnd (show s + 256 + (5 + 14 * 256) * cnt = s + 256 + 3589 * cnt by omega)
    (clChunkTableGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p cNat p_pos p_add_cNat cnt s base)).weaken ?_
  intro h h' _ hp hb v hv
  rw [← hp hb v hv]; apply clVecVal_congr_end; intro i; rfl

attribute [local irreducible] clMul2PowModGen clTableAuxGen clChunkTableGen clMul2PowModP clChunkTableP

/-- Classical GF(2) inner product `⨁_i (a[i] && b[i])` on `m`-bit `ClVec` (`e = s + 2 * m + 1`). -/
def clVecDot {m s : Nat} (a b : ClVec m s) (h : Fin s → Bool) : Bool :=
  match m with
  | 0 => false
  | _ + 1 => (h (a 0) && h (b 0)) ^^ clVecDot (fun i => a i.succ) (fun i => b i.succ) h

theorem clVecDot_castVec {m s e : Nat} (hle : s ≤ e) (a b : ClVec m s)
    (h1 : Fin s → Bool) (h2 : Fin e → Bool)
    (hpres : ∀ i : Fin s, h2 (Fin.castLE hle i) = h1 i) :
    clVecDot (castVec hle a) (castVec hle b) h2 = clVecDot a b h1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [clVecDot]
    exact congrArg₂ (· ^^ ·) (by simp only [castVec]; rw [hpres (a 0), hpres (b 0)])
      (ih (fun i => a i.succ) (fun i => b i.succ))

def clDotParityP {n : Nat} (cl0 cl1 : Wire) :
    (m s : Nat) → ClVec m s → ClVec m s → Straight n s (s + 2 * m + 1)
  | 0, s, _, _ => castStraight (by omega) (clConstP cl0 s false)
  | m + 1, s, a, b =>
    castStraight (by omega)
      (((clAndP cl0 cl1 s (a 0) (b 0)).append
        (clDotParityP cl0 cl1 m (s + 1)
          (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ)))).append
        (clXorP cl0 (s + 1 + 2 * m + 1) ⟨s, by omega⟩ ⟨s + 1 + 2 * m, by omega⟩))

theorem clDotParityP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (m : Nat) :
    ∀ (s : Nat) (a b : ClVec m s),
      ClSpec cl0 cl1 (clDotParityP (n := n) cl0 cl1 m s a b)
        (fun h h' => h' ⟨s + 2 * m, by omega⟩ = clVecDot a b h) := by
  induction m with
  | zero =>
    intro s a b
    refine (ClSpec.castEnd (by omega) (clConstP_spec cl0 cl1 s false)).weaken ?_
    intro h h' _ h0
    have he : h' ⟨s + 2 * 0, by omega⟩ = h' (Fin.cast (show s + 1 = s + 2 * 0 + 1 by omega) ⟨s, by omega⟩) :=
      congrArg h' (Fin.ext (by dsimp))
    have h0' : h' (Fin.cast (show s + 1 = s + 2 * 0 + 1 by omega) ⟨s, by omega⟩) = false := h0
    rw [he, h0']; rfl
  | succ m ih =>
    intro s a b
    refine (ClSpec.seqCast (by omega)
      ((clAndP_spec cl0 cl1 hne s (a 0) (b 0)).seq
        (ih (s + 1) (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ))))
      (clXorP_spec cl0 cl1 (s + 1 + 2 * m + 1) ⟨s, by omega⟩ ⟨s + 1 + 2 * m, by omega⟩)).weaken ?_
    intro h h' _ ⟨h2, _, _, ⟨h1, hp01, hp12, hand, hrest⟩, hxor⟩
    have he : h' ⟨s + 2 * (m + 1), by omega⟩ =
        h' (Fin.cast (show s + 1 + 2 * m + 1 + 1 = s + 2 * (m + 1) + 1 by omega)
          ⟨s + 1 + 2 * m + 1, by omega⟩) := congrArg h' (Fin.ext (by dsimp; omega))
    have hxor' : h' (Fin.cast (show s + 1 + 2 * m + 1 + 1 = s + 2 * (m + 1) + 1 by omega)
        ⟨s + 1 + 2 * m + 1, by omega⟩) = (h2 ⟨s, by omega⟩ ^^ h2 ⟨s + 1 + 2 * m, by omega⟩) := hxor
    have h2s : h2 ⟨s, by omega⟩ = (h (a 0) && h (b 0)) := (hp12 ⟨s, by omega⟩).trans hand
    have hdot : clVecDot (fun i : Fin m => Fin.castLE (show s ≤ s + 1 by omega) (a i.succ))
        (fun i : Fin m => Fin.castLE (show s ≤ s + 1 by omega) (b i.succ)) h1 =
        clVecDot (fun i => a i.succ) (fun i => b i.succ) h :=
      clVecDot_castVec (show s ≤ s + 1 by omega) (fun i => a i.succ) (fun i => b i.succ) h h1 hp01
    rw [he, hxor', h2s, hrest, hdot]; rfl

end
end ShorECDLP.Entrant.YBlinding
end MergePart_YBlinding

section MergePart_YBlindingQrom
/-!
# `YBlindingQrom.lean`: History-Tracked Catalyst Simulation & Classical-Table QROM

Stage 1B-ii of the `Y`-blinding modular-payload architecture for `ShorECDLP`:
1. `CatHistSim`: history-tracked catalyst simulation with `c1 = 0` short-circuiting so
   subsequent steps `q` receive classical `H1 h1` directly in Lean context.
2. `clLoadWord`, `clCXWord`, `msbVal`, and Babbush/Gidney `unaryIterSome` / `unaryIterRoot`
   (`2^w - 2` Toffolis, `w - 1` clean ancillas, parametric over arbitrary `List Wire`).
3. `xMeasureReg`, `clDotTableP`, `clQromLoad` (`2^w - 2` Tof), and `clQromClear`
   (`2^w - 2` Tof, exact phase cancellation `+1`).
-/

namespace ShorECDLP.Entrant.YBlindingQrom

open ShorECDLP Classical Quantum Challenge Secp256k1
open AndGadget ConditionalCatalyst ApproximatePhase34 WEXCredit
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.LocalFour
open ShorECDLP.Entrant.YBlinding

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. History-Tracked Catalyst Simulation (`CatHistSim`) -/

theorem straight_le {n s e : Nat} (p : Straight n s e) : s ≤ e := by
  induction p with
  | done => exact le_rfl
  | gate _ _ ih => exact ih
  | recordGate _ _ _ _ ih => exact ih
  | measure _ _ ih => exact Nat.le_of_succ_le ih

private def preBranchQ (outcome : Option Bool) (before : State →ₗ[ℂ] State) (b : InstrumentBranch) :
    InstrumentBranch :=
  ⟨outcome.toList ++ b.history, b.kraus.comp before⟩

theorem forall₂_append_q {α β : Type*} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h1 : List.Forall₂ R a₁ b₁) (h2 : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h1 with
  | nil => exact h2
  | cons hd _ ih => exact .cons hd ih

/-- History-tracked catalyst simulation on `Straight n s e`.
    On every nonzero branch `b`, `HPred (historyAfter e h b.history)` holds; on every branch
    (zero or nonzero), `b.kraus (Prep y (ket t)) = c • (-1)^(Phase h' t) • Prep y (ket (F h' t))`
    whenever `V h' t` holds. -/
def CatHistSim {n s e : Nat} (y : Wire) (read : ConstantBit n → Bool)
    (p : Straight n s e) (h : Fin s → Bool)
    (HPred : (Fin e → Bool) → Prop)
    (V : (Fin e → Bool) → BasisState → Prop)
    (F : (Fin e → Bool) → BasisState → BasisState)
    (Phase : (Fin e → Bool) → BasisState → Bool) : Prop :=
  ∃ cs : List ℂ,
    List.Forall₂
      (fun b c =>
        let h' := ChallengeMigration.historyAfter e h b.history
        b.history.length = e - s ∧
        (c ≠ 0 → HPred h') ∧
        ∀ t : BasisState, V h' t →
          b.kraus (Prep y (ket t)) =
            c • ((if Phase h' t then (-1 : ℂ) else 1) • Prep y (ket (F h' t))))
      (p.instantiate read h).run cs ∧
    (cs.map Complex.normSq).sum = 1

theorem straight_run_nonempty {n s e : Nat} (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    (p.instantiate read h).run ≠ [] := by
  induction p with
  | done => simp [Straight.instantiate, AdaptiveCircuit.run]
  | gate g p ih =>
    intro hem
    exact ih h (by simpa [Straight.instantiate, AdaptiveCircuit.run] using hem)
  | recordGate i v g p ih =>
    intro hem
    exact ih h (by simpa [Straight.instantiate, AdaptiveCircuit.run] using hem)
  | measure w p ih =>
    intro hem
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.append_eq_nil_iff,
      List.map_eq_nil_iff] at hem
    exact ih (Fin.lastCases false h) hem.1

theorem historyAfter_castLE {s e : Nat} (hle : s ≤ e) (h : Fin s → Bool) (bits : List Bool)
    (i : Fin s) :
    ChallengeMigration.historyAfter e h bits (Fin.castLE hle i) = h i := by
  simp only [ChallengeMigration.historyAfter, Fin.val_castLE]
  have hlt : i.val < (List.ofFn h).length := by simpa using i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_eq_getElem hlt, List.getElem_ofFn, Option.getD_some]

theorem historyAfter_new {s e : Nat} (h : Fin s → Bool) (bits : List Bool)
    (j : Nat) (hj : j < bits.length) (hje : s + j < e) :
    ChallengeMigration.historyAfter e h bits ⟨s + j, hje⟩ = bits[j] := by
  simp only [ChallengeMigration.historyAfter]
  have hlen : (List.ofFn h).length = s := List.length_ofFn
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
    show s + j - s = j by omega, List.getElem?_eq_getElem hj, Option.getD_some]

theorem historyAfter_append {s m e : Nat} (h : Fin s → Bool) (b1 b2 : List Bool)
    (hm : s + b1.length = m) :
    ChallengeMigration.historyAfter e (ChallengeMigration.historyAfter m h b1) b2 =
      ChallengeMigration.historyAfter e h (b1 ++ b2) := by
  funext i
  simp only [ChallengeMigration.historyAfter]
  have hof : List.ofFn (ChallengeMigration.historyAfter m h b1) = List.ofFn h ++ b1 := by
    apply List.ext_getElem
    · simp [hm]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn, ChallengeMigration.historyAfter, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk2, Option.getD_some]
  rw [hof, List.append_assoc]

theorem straight_branch_history_len {n s e : Nat} (p : Straight n s e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (b : InstrumentBranch) (hb : b ∈ (p.instantiate read h).run) :
    b.history.length = e - s := by
  induction p generalizing b with
  | done =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_singleton] at hb
    subst hb; simp
  | gate g p ih =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ih h b0 hb0
  | recordGate i v g p ih =>
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ih h b0 hb0
  | measure w p ih =>
    have hle := straight_le p
    simp only [Straight.instantiate, AdaptiveCircuit.run, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨b0, hb0, rfl⟩ | ⟨b0, hb0, rfl⟩
    · have hl := ih (Fin.lastCases false h) b0 hb0
      change (false :: b0.history).length = _; simp only [List.length_cons]; omega
    · have hl := ih (Fin.lastCases true h) b0 hb0
      change (true :: b0.history).length = _; simp only [List.length_cons]; omega

theorem forall₂_flatMap_norm {α β : Type*}
    {l : List α} {cs : List ℂ} {P : α → ℂ → Prop}
    (hal : List.Forall₂ P l cs)
    (f : α → List β) (Q : β → ℂ → Prop)
    (hstep : ∀ a c, P a c → ∃ cs₂ : List ℂ,
      List.Forall₂ (fun b d => Q b (c * d)) (f a) cs₂ ∧ (cs₂.map Complex.normSq).sum = 1) :
    ∃ cs' : List ℂ,
      List.Forall₂ Q (l.flatMap f) cs' ∧
      (cs'.map Complex.normSq).sum = (cs.map Complex.normSq).sum := by
  induction hal with
  | nil => exact ⟨[], .nil, rfl⟩
  | @cons a c as cs_tl hhead htail ih =>
    obtain ⟨cs2, al2, hm2⟩ := hstep a c hhead
    obtain ⟨cs_rest, al_rest, hm_rest⟩ := ih
    refine ⟨cs2.map (c * ·) ++ cs_rest, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact forall₂_append_q (List.forall₂_map_right_iff.mpr al2) al_rest
    · simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
        List.map_cons, List.sum_cons]
      have hmul : ∀ l : List ℂ, (l.map (fun x => Complex.normSq (c * x))).sum =
          Complex.normSq c * (l.map Complex.normSq).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons]
          rw [map_mul, ihx, mul_add]
      rw [hmul cs2, hm2, mul_one, hm_rest]

theorem zero_unit_weights {α : Type*} (l : List α) (hne : l ≠ []) :
    ∃ cs : List ℂ, cs.length = l.length ∧ (cs.map Complex.normSq).sum = 1 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a tl =>
    refine ⟨(1 : ℂ) :: List.replicate tl.length 0, by simp, ?_⟩
    have hz : ∀ k, ((List.replicate k (0 : ℂ)).map Complex.normSq).sum = 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih]
    simp [hz]

theorem CatHistSim.weaken {n s e : Nat} {y : Wire} {read : ConstantBit n → Bool}
    {p : Straight n s e} {h : Fin s → Bool}
    {H1 H2 : (Fin e → Bool) → Prop}
    {V1 V2 : (Fin e → Bool) → BasisState → Prop}
    {F1 F2 : (Fin e → Bool) → BasisState → BasisState}
    {P1 P2 : (Fin e → Bool) → BasisState → Bool}
    (hs : CatHistSim y read p h H1 V1 F1 P1)
    (hH : ∀ h', (∀ i : Fin s, h' (Fin.castLE (straight_le p) i) = h i) → H1 h' → H2 h')
    (hV : ∀ h' t, (∀ i : Fin s, h' (Fin.castLE (straight_le p) i) = h i) → V2 h' t → V1 h' t)
    (hF : ∀ h' t, (∀ i : Fin s, h' (Fin.castLE (straight_le p) i) = h i) → H1 h' → V2 h' t →
      F1 h' t = F2 h' t ∧ P1 h' t = P2 h' t) :
    CatHistSim y read p h H2 V2 F2 P2 := by
  obtain ⟨cs, hal, hm⟩ := hs
  refine ⟨cs, hal.imp (fun b c ⟨hlen, hH1, hkr⟩ => ?_), hm⟩
  have hpr := historyAfter_castLE (straight_le p) h b.history
  refine ⟨hlen, fun hc => hH _ hpr (hH1 hc), fun t ht => ?_⟩
  rw [hkr t (hV _ t hpr ht)]
  by_cases hc : c = 0
  · subst hc; simp
  · obtain ⟨hf, hp⟩ := hF _ t hpr (hH1 hc) ht
    rw [hf, hp]

theorem CatHistSim.castEnd {n s e1 e2 : Nat} {y : Wire} {read : ConstantBit n → Bool}
    {p : Straight n s e1} {h : Fin s → Bool} (heq : e1 = e2)
    {H : (Fin e1 → Bool) → Prop} {V : (Fin e1 → Bool) → BasisState → Prop}
    {F : (Fin e1 → Bool) → BasisState → BasisState} {P : (Fin e1 → Bool) → BasisState → Bool}
    (hs : CatHistSim y read p h H V F P) :
    CatHistSim y read (castStraight heq p) h
      (fun h' => H (fun i => h' (Fin.cast heq i)))
      (fun h' t => V (fun i => h' (Fin.cast heq i)) t)
      (fun h' t => F (fun i => h' (Fin.cast heq i)) t)
      (fun h' t => P (fun i => h' (Fin.cast heq i)) t) := by
  subst heq; exact hs

theorem CatHistSim.seq {n s m e : Nat} {y : Wire} {read : ConstantBit n → Bool}
    {p : Straight n s m} {q : Straight n m e} {h : Fin s → Bool}
    {H1 : (Fin m → Bool) → Prop} {V1 : (Fin m → Bool) → BasisState → Prop}
    {F1 : (Fin m → Bool) → BasisState → BasisState} {P1 : (Fin m → Bool) → BasisState → Bool}
    {H2 : (Fin m → Bool) → (Fin e → Bool) → Prop}
    {V2 : (Fin m → Bool) → (Fin e → Bool) → BasisState → Prop}
    {F2 : (Fin m → Bool) → (Fin e → Bool) → BasisState → BasisState}
    {P2 : (Fin m → Bool) → (Fin e → Bool) → BasisState → Bool}
    (hp : CatHistSim y read p h H1 V1 F1 P1)
    (hq : ∀ h1 : Fin m → Bool,
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      H1 h1 →
      CatHistSim y read q h1 (H2 h1) (V2 h1) (F2 h1) (P2 h1))
    {Hout : (Fin e → Bool) → Prop} {Vout : (Fin e → Bool) → BasisState → Prop}
    {Fout : (Fin e → Bool) → BasisState → BasisState} {Pout : (Fin e → Bool) → BasisState → Bool}
    (hHout : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      H1 h1 → H2 h1 h2 → Hout h2)
    (hV1 : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool) (t : BasisState),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      Vout h2 t → V1 h1 t)
    (hV2 : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool) (t : BasisState),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      H1 h1 → Vout h2 t → V2 h1 h2 (F1 h1 t))
    (hFout : ∀ (h1 : Fin m → Bool) (h2 : Fin e → Bool) (t : BasisState),
      (∀ i : Fin s, h1 (Fin.castLE (straight_le p) i) = h i) →
      (∀ j : Fin m, h2 (Fin.castLE (straight_le q) j) = h1 j) →
      H1 h1 → H2 h1 h2 → Vout h2 t →
      F2 h1 h2 (F1 h1 t) = Fout h2 t ∧ (P1 h1 t ^^ P2 h1 h2 (F1 h1 t)) = Pout h2 t) :
    CatHistSim y read (p.append q) h Hout Vout Fout Pout := by
  have hsm := straight_le p
  have hme := straight_le q
  obtain ⟨cs1, al1, hm1⟩ := hp
  rw [CatHistSim, ChallengeMigration.straight_append_run_history]
  obtain ⟨cs, al, hm⟩ := forall₂_flatMap_norm al1
    (fun a => ((q.instantiate read (ChallengeMigration.historyAfter m h a.history)).run).map a.seq)
    (fun b c =>
      let h' := ChallengeMigration.historyAfter e h b.history
      b.history.length = e - s ∧
      (c ≠ 0 → Hout h') ∧
      ∀ t : BasisState, Vout h' t →
        b.kraus (Prep y (ket t)) =
          c • ((if Pout h' t then (-1 : ℂ) else 1) • Prep y (ket (Fout h' t))))
    (fun a c1 ⟨hlen1, hH1, hkr1⟩ => by
      let h1 := ChallengeMigration.historyAfter m h a.history
      have hpr1 := historyAfter_castLE hsm h a.history
      have hm_eq : s + a.history.length = m := by omega
      by_cases hc1 : c1 = 0
      · subst hc1
        obtain ⟨cs2, hlen_cs2, hsum2⟩ := zero_unit_weights _ (straight_run_nonempty q read h1)
        refine ⟨cs2, List.forall₂_map_left_iff.mpr ?_, hsum2⟩
        refine List.forall₂_iff_get.mpr ⟨hlen_cs2.symm, fun idx hi1 hi2 => ?_⟩
        set b2 := (q.instantiate read h1).run[idx]
        have hb2_mem : b2 ∈ (q.instantiate read h1).run := List.getElem_mem hi1
        have hlen2 := straight_branch_history_len q read h1 b2 hb2_mem
        have hha : ChallengeMigration.historyAfter e h (a.seq b2).history =
            ChallengeMigration.historyAfter e h1 b2.history :=
          (historyAfter_append h a.history b2.history hm_eq).symm
        have hpr2 := historyAfter_castLE hme h1 b2.history
        have hlen_tot : (a.seq b2).history.length = e - s := by
          simp only [InstrumentBranch.seq, List.length_append, hlen1, hlen2]; omega
        change (let h' := ChallengeMigration.historyAfter e h (a.seq b2).history
          (a.seq b2).history.length = e - s ∧ (0 * cs2[idx] ≠ 0 → Hout h') ∧
          ∀ t : BasisState, Vout h' t → (a.seq b2).kraus (Prep y (ket t)) =
            (0 * cs2[idx]) • ((if Pout h' t then (-1 : ℂ) else 1) • Prep y (ket (Fout h' t))))
        refine ⟨hlen_tot, fun hc => absurd (zero_mul _) hc, fun t ht => ?_⟩
        rw [hha] at ht
        have hv1 := hV1 h1 _ t hpr1 hpr2 ht
        simp only [InstrumentBranch.seq, LinearMap.comp_apply, zero_mul, zero_smul]
        rw [hkr1 t hv1, zero_smul, map_zero]
      · obtain ⟨cs2, al2, hsum2⟩ := hq h1 hpr1 (hH1 hc1)
        refine ⟨cs2, List.forall₂_map_left_iff.mpr (al2.imp (fun b2 c2 ⟨hlen2, hH2, hkr2⟩ => ?_)), hsum2⟩
        have hha : ChallengeMigration.historyAfter e h (a.seq b2).history =
            ChallengeMigration.historyAfter e h1 b2.history :=
          (historyAfter_append h a.history b2.history hm_eq).symm
        have hpr2 := historyAfter_castLE hme h1 b2.history
        refine ⟨by simp [InstrumentBranch.seq, hlen1, hlen2]; omega, fun hcm => ?_, fun t ht => ?_⟩
        · have hc2 : c2 ≠ 0 := right_ne_zero_of_mul hcm
          rw [hha]
          exact hHout h1 _ hpr1 hpr2 (hH1 hc1) (hH2 hc2)
        · rw [hha] at ht ⊢
          have hv1 := hV1 h1 _ t hpr1 hpr2 ht
          have hv2 := hV2 h1 _ t hpr1 hpr2 (hH1 hc1) ht
          simp only [InstrumentBranch.seq, LinearMap.comp_apply]
          rw [hkr1 t hv1, map_smul, map_smul, hkr2 (F1 h1 t) hv2]
          by_cases hc2 : c2 = 0
          · subst hc2; simp
          · obtain ⟨hf, hph⟩ := hFout h1 _ t hpr1 hpr2 (hH1 hc1) (hH2 hc2) ht
            rw [hf, ← hph]
            cases P1 h1 t <;> cases P2 h1 (ChallengeMigration.historyAfter e h1 b2.history) (F1 h1 t) <;>
              simp [smul_smul, mul_comm, mul_left_comm, mul_assoc])
  exact ⟨cs, al, hm.trans hm1⟩

/-! ### Lifting Core Primitives into `CatHistSim` -/

theorem CatHistSim.ofDone {n s : Nat} (y : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (.done : Straight n s s) h (fun h' => h' = h) (fun _ _ => True)
      (fun _ t => t) (fun _ _ => false) := by
  refine ⟨[1], .cons ?_ .nil, by simp⟩
  refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => by simp⟩

theorem prep_supportedOn_false (y w : Wire) (hwy : w ≠ y) (t : BasisState) (htw : t w = false) :
    SupportedOn (fun st => st w = false) (Prep y (ket t)) :=
  LocalFour.circuit_frame w (Catalyst.prepare y)
    (by simp [Catalyst.prepare, circuitWires, gateWires, hwy]) (ket t)
    (fun u hu => by
      have heq : t = u := by
        by_contra hne
        exact hu (by simp [ket, Finsupp.single_apply, hne])
      exact heq ▸ htw)

/-- Zero-T Pauli-Z via Clifford identity `H ; X ; H` (`0` T-cost, `3` gateSlots). -/
def clZGate {n s : Nat} (i : Fin s) (ctrl : Wire) : Straight n s s :=
  .recordGate i true (.H ctrl) (.recordGate i true (.X ctrl) (.recordGate i true (.H ctrl) .done))

theorem run_HXH_ket (w : Wire) (t : BasisState) :
    Quantum.run ([Gate.H w, Gate.X w, Gate.H w] : Circuit) (ket t) =
      (if t w then (-1 : ℂ) else 1) • ket t := by
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : s2 * s2 = (2 : ℂ)⁻¹ := by
    simp only [s2, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have h01 : (t[w ↦ false])[w ↦ true] = t[w ↦ true] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h10 : (t[w ↦ true])[w ↦ false] = t[w ↦ false] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h00 : (t[w ↦ false])[w ↦ false] = t[w ↦ false] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h11 : (t[w ↦ true])[w ↦ true] = t[w ↦ true] := by funext u; by_cases hu : u = w <;> simp [upd, hu]
  have h0w : (t[w ↦ false]) w = false := by simp [upd]
  have h1w : (t[w ↦ true]) w = true := by simp [upd]
  have hf_eq (hf : t w = false) : t[w ↦ false] = t := by funext u; by_cases hu : u = w <;> simp [upd, hu, hf]
  have ht_eq (ht : t w = true) : t[w ↦ true] = t := by funext u; by_cases hu : u = w <;> simp [upd, hu, ht]
  have hstep1 : applyGate (.H w) (ket t) =
      s2 • ket (t[w ↦ false]) + (s2 * (if t w then -1 else 1)) • ket (t[w ↦ true]) := applyGate_H_ket w t
  have hstep2 : applyGate (.X w) (applyGate (.H w) (ket t)) =
      s2 • ket (t[w ↦ true]) + (s2 * (if t w then -1 else 1)) • ket (t[w ↦ false]) := by
    rw [hstep1, map_add, map_smul, map_smul, applyGate_X_ket, applyGate_X_ket, h0w, h1w,
      Bool.not_false, Bool.not_true, h01, h10]
  have hstep3 : applyGate (.H w) (applyGate (.X w) (applyGate (.H w) (ket t))) =
      (if t w then (-1 : ℂ) else 1) • ket t := by
    rw [hstep2, map_add, map_smul, map_smul, applyGate_H_ket, applyGate_H_ket, h0w, h1w,
      h00, h01, h10, h11]
    change s2 • (s2 • ket t[w ↦ false] + (s2 * (if true = true then -1 else 1)) • ket t[w ↦ true]) +
      (s2 * (if t w = true then -1 else 1)) •
        (s2 • ket t[w ↦ false] + (s2 * (if false = true then -1 else 1)) • ket t[w ↦ true]) = _
    ext u
    cases htw : t w <;>
      simp only [htw, Bool.false_eq_true, ↓reduceIte, hf_eq, ht_eq,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · linear_combination (2 * ket t u) * hs2
    · linear_combination (-2 * ket t u) * hs2
  simpa only [Quantum.run_cons, Quantum.run_nil, LinearMap.comp_apply, LinearMap.id_apply] using hstep3

theorem clZGate_tCount {n s : Nat} (i : Fin s) (ctrl : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clZGate (n := n) i ctrl).instantiate read h).tCount = 0 := by
  simp only [clZGate, Straight.instantiate, AdaptiveCircuit.tCount]
  cases h i <;> simp [ShorECDLP.tCount, tCost]

theorem clZGate_sim {n s : Nat} (y : Wire) (i : Fin s) (ctrl : Wire) (hcy : y ≠ ctrl)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clZGate (n := n) i ctrl) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun _ st => st) (fun h' st => if h' i then st ctrl else false) := by
  unfold CatHistSim clZGate
  simp only [Straight.instantiate]
  cases hi : h i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, AdaptiveCircuit.run, List.map]
    refine ⟨[1], .cons ?_ .nil, by simp⟩
    change (let h' := ChallengeMigration.historyAfter s h ([] : List Bool)
      ([] : List Bool).length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
      ∀ t : BasisState, True →
        (((LinearMap.id.comp (Quantum.run ([] : Circuit))).comp
          (Quantum.run ([] : Circuit))).comp (Quantum.run ([] : Circuit))) (Prep y (ket t)) =
        (1 : ℂ) • ((if (if h' i then t ctrl else false) then (-1 : ℂ) else 1) • Prep y (ket t)))
    refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => ?_⟩
    rw [ChallengeMigration.historyAfter_nil]
    simp [hi, Quantum.run_nil]
  | true =>
    simp only [↓reduceIte, AdaptiveCircuit.run, List.map]
    refine ⟨[1], .cons ?_ .nil, by simp⟩
    change (let h' := ChallengeMigration.historyAfter s h ([] : List Bool)
      ([] : List Bool).length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
      ∀ t : BasisState, True →
        (((LinearMap.id.comp (Quantum.run ([Gate.H ctrl] : Circuit))).comp
          (Quantum.run ([Gate.X ctrl] : Circuit))).comp (Quantum.run ([Gate.H ctrl] : Circuit))) (Prep y (ket t)) =
        (1 : ℂ) • ((if (if h' i then t ctrl else false) then (-1 : ℂ) else 1) • Prep y (ket t)))
    refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => ?_⟩
    rw [ChallengeMigration.historyAfter_nil]
    have hnw : y ∉ circuitWires ([Gate.H ctrl, Gate.X ctrl, Gate.H ctrl] : Circuit) := by
      simp [circuitWires, gateWires, hcy]
    have hcomp : ∀ ψ : State,
        (((LinearMap.id.comp (Quantum.run ([Gate.H ctrl] : Circuit))).comp
          (Quantum.run ([Gate.X ctrl] : Circuit))).comp
          (Quantum.run ([Gate.H ctrl] : Circuit))) ψ =
        Quantum.run ([Gate.H ctrl, Gate.X ctrl, Gate.H ctrl] : Circuit) ψ := by
      intro ψ; simp [Quantum.run_cons, Quantum.run_nil]
    simp only [hi, ↓reduceIte, one_smul]
    rw [hcomp, prep_circuit y ([Gate.H ctrl, Gate.X ctrl, Gate.H ctrl] : Circuit) hnw (ket t),
      run_HXH_ket ctrl t, map_smul]

theorem CatHistSim.ofClSpec {n s e : Nat} {cl0 cl1 y : Wire}
    (hcl0y : cl0 ≠ y) (hcl1y : cl1 ≠ y)
    {p : Straight n s e} {P : (Fin s → Bool) → (Fin e → Bool) → Prop}
    (hspec : ClSpec cl0 cl1 p P) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read p h (fun h' => P h h')
      (fun _ t => t cl0 = false ∧ t cl1 = false)
      (fun _ t => t) (fun _ _ => false) := by
  obtain ⟨ev, hsd, hpr, hP⟩ := hspec.exists_eval
  obtain ⟨cs, hal, hsum⟩ := hsd.run_ok read h
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  obtain ⟨hev, hkr⟩ := hmem.2 idx h1 h2
  have hlen := straight_branch_history_len p read h _ (List.getElem_mem h1)
  refine ⟨hlen, fun hc => by rw [hev hc]; exact hP h, fun t ⟨ht0, ht1⟩ => ?_⟩
  have hsup : SupportedOn (fun st => st cl0 = false ∧ st cl1 = false) (Prep y (ket t)) :=
    fun u hu => ⟨prep_supportedOn_false y cl0 hcl0y t ht0 u hu,
      prep_supportedOn_false y cl1 hcl1y t ht1 u hu⟩
  simpa using hkr (Prep y (ket t)) hsup

theorem CatHistSim.ofLitGate {n s : Nat} (y : Wire) (g : Gate) (hg : y ∉ gateWires g)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (f : BasisState → BasisState) (ph : BasisState → Bool) (V : BasisState → Prop)
    (hact : ∀ t, V t → applyGate g (ket t) = (if ph t then (-1 : ℂ) else 1) • ket (f t)) :
    CatHistSim y read (.gate (.literal g) .done : Straight n s s) h
      (fun h' => h' = h) (fun _ t => V t) (fun _ t => f t) (fun _ t => ph t) := by
  refine ⟨[1], .cons ?_ .nil, by simp⟩
  let emp : List Bool := []
  change (let h' := ChallengeMigration.historyAfter s h emp
    emp.length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
    ∀ t : BasisState, V t → (LinearMap.id.comp (Quantum.run ([g] : Circuit))) (Prep y (ket t)) =
      (1 : ℂ) • ((if ph t then (-1 : ℂ) else 1) • Prep y (ket (f t))))
  refine ⟨by simp [emp], fun _ => ChallengeMigration.historyAfter_nil h, fun t ht => ?_⟩
  have hprep := prep_circuit y ([g] : Circuit) (by simpa [circuitWires] using hg) (ket t)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, one_smul]
  rw [hprep, Quantum.run_singleton, hact t ht, map_smul]

theorem CatHistSim.ofRecordGate {n s : Nat} (y : Wire) (i : Fin s) (g : Gate) (hg : y ∉ gateWires g)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (f : BasisState → BasisState) (ph : BasisState → Bool) (V : BasisState → Prop)
    (hact : ∀ t, V t → applyGate g (ket t) = (if ph t then (-1 : ℂ) else 1) • ket (f t)) :
    CatHistSim y read (.recordGate i true g .done : Straight n s s) h
      (fun h' => h' = h) (fun _ t => V t)
      (fun h' t => if h' i then f t else t)
      (fun h' t => if h' i then ph t else false) := by
  refine ⟨[1], .cons ?_ .nil, by simp⟩
  let emp : List Bool := []
  change (let h' := ChallengeMigration.historyAfter s h emp
    emp.length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
    ∀ t : BasisState, V t →
      (LinearMap.id.comp (Quantum.run (if h i = true then [g] else []))) (Prep y (ket t)) =
      (1 : ℂ) • ((if (if h' i then ph t else false) then (-1 : ℂ) else 1) •
        Prep y (ket (if h' i then f t else t))))
  refine ⟨by simp [emp], fun _ => ChallengeMigration.historyAfter_nil h, fun t ht => ?_⟩
  rw [ChallengeMigration.historyAfter_nil]
  cases hi : h i with
  | false =>
    simp [Quantum.run_nil]
  | true =>
    have hprep := prep_circuit y ([g] : Circuit) (by simpa [circuitWires] using hg) (ket t)
    simp only [↓reduceIte, LinearMap.comp_apply, LinearMap.id_apply, one_smul]
    rw [hprep, Quantum.run_singleton, hact t ht, map_smul]

theorem CatHistSim.ofCompileProg {n s : Nat} (q y : Wire) (P : ECDSAAdd.Program)
    (hq : q ∉ ECDSAAdd.wires P) (hy : y ∉ ECDSAAdd.wires P) (hqy : q ≠ y)
    (hphys : ECDSAAdd.Arithmetic.GatePhysical P)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (V : BasisState → Prop) (f : BasisState → BasisState) (ph : BasisState → Bool)
    (hspec : ∀ (t : BasisState) (m : List Bool), V t →
      (ECDSAAdd.run P m ⟨false, t⟩).phase = ph t ∧
      (ECDSAAdd.run P m ⟨false, t⟩).basis = f t) :
    CatHistSim y read (CatProg.compileProg (n := n) (start := s) q y P).prog h
      (fun _ => True)
      (fun _ t => t q = false ∧ t y = false ∧ V t)
      (fun _ t => f t) (fun _ t => ph t) := by
  obtain ⟨cs, hal, hsum⟩ := CatProg.compileProg_catLitSim (n := n) (start := s) q y P hq hy hqy hphys read h
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  obtain ⟨m, _, hkr⟩ := hmem.2 idx h1 h2
  have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
  refine ⟨hlen, fun _ => trivial, fun t ⟨htq, hty, hvt⟩ => ?_⟩
  have hst := hkr ⟨false, t⟩ ⟨htq, hty⟩
  have h0 : Bridge.signedKet ⟨false, t⟩ = ket t := Bridge.signedKet_false t
  obtain ⟨hph, hbs⟩ := hspec t m hvt
  have h1s : Bridge.signedKet (ECDSAAdd.run P m ⟨false, t⟩) =
      (if ph t then (-1 : ℂ) else 1) • ket (f t) := by
    have hst_eq : ECDSAAdd.run P m ⟨false, t⟩ = ⟨ph t, f t⟩ := by
      cases hr : ECDSAAdd.run P m ⟨false, t⟩
      simp only [hr] at hph hbs; congr
    rw [hst_eq]
    cases ph t <;> simp [Bridge.signedKet, Bridge.signedKet_false]
  rw [h0, h1s, map_smul] at hst
  exact hst

theorem CatHistSim.ofNoT {n s : Nat} (y : Wire) (P : ECDSAAdd.Program)
    (hy : y ∉ ECDSAAdd.wires P) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (V : BasisState → Prop) (f : BasisState → BasisState) (ph : BasisState → Bool)
    (hspec : ∀ (t : BasisState) (m : List Bool), V t →
      (ECDSAAdd.run P m ⟨false, t⟩).phase = ph t ∧
      (ECDSAAdd.run P m ⟨false, t⟩).basis = f t) :
    CatHistSim y read (CatProg.noT (n := n) (start := s) P).prog h
      (fun _ => True) (fun _ t => V t) (fun _ t => f t) (fun _ t => ph t) := by
  obtain ⟨cs, hal, hsum⟩ := CatProg.noT_catLitSim (n := n) (start := s) y P hy read h
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hal
  refine List.forall₂_iff_get.mpr ⟨hmem.1, fun idx h1 h2 => ?_⟩
  obtain ⟨m, _, hkr⟩ := hmem.2 idx h1 h2
  have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
  refine ⟨hlen, fun _ => trivial, fun t hvt => ?_⟩
  have hst := hkr ⟨false, t⟩ trivial
  have h0 : Bridge.signedKet ⟨false, t⟩ = ket t := Bridge.signedKet_false t
  obtain ⟨hph, hbs⟩ := hspec t m hvt
  have h1s : Bridge.signedKet (ECDSAAdd.run P m ⟨false, t⟩) =
      (if ph t then (-1 : ℂ) else 1) • ket (f t) := by
    have hst_eq : ECDSAAdd.run P m ⟨false, t⟩ = ⟨ph t, f t⟩ := by
      cases hr : ECDSAAdd.run P m ⟨false, t⟩
      simp only [hr] at hph hbs; congr
    rw [hst_eq]
    cases ph t <;> simp [Bridge.signedKet, Bridge.signedKet_false]
  rw [h0, h1s, map_smul] at hst
  exact hst

theorem CatHistSim.ofSampleUniformBits {n : Nat} (y w : Wire) (hwy : w ≠ y) (m s : Nat)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (sampleUniformBits (n := n) w m s) h
      (fun _ => True) (fun _ t => t w = false) (fun _ t => t) (fun _ _ => false) := by
  have hrun := sampleUniformBits_run (n := n) w m s read h
  let α : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m
  let cs : List ℂ := (fourierOutcomes m).map (fun _ => α)
  have hsum : (cs.map Complex.normSq).sum = 1 := by
    have hnsq : Complex.normSq α = (1 / 2 : ℝ) ^ m := by
      simp only [α, map_pow, Complex.normSq_ofReal]
      congr 1
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hlen : (fourierOutcomes m).length = 2 ^ m := fourierOutcomes_length m
    have hconst : ∀ (l : List (List Bool)) (r : ℝ), (l.map (fun _ => r)).sum = (l.length : ℝ) * r := by
      intro l r; induction l with
      | nil => simp
      | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
    simp only [cs, List.map_map, Function.comp_def, hnsq, hconst, hlen]
    push_cast; rw [one_div, inv_pow]; exact mul_inv_cancel₀ (by positivity)
  refine ⟨cs, ?_, hsum⟩
  have hmem := List.forall₂_iff_get.mp hrun
  refine List.forall₂_iff_get.mpr ⟨by simp [cs, hmem.1], fun idx h1 h2 => ?_⟩
  have h1' : idx < (fourierOutcomes m).length := by simpa [cs] using h2
  obtain ⟨_, hkr⟩ := hmem.2 idx h1 h1'
  have hlen := straight_branch_history_len _ read h _ (List.getElem_mem h1)
  have hcs_idx : cs.get ⟨idx, h2⟩ = α := by simp [cs]
  dsimp only
  rw [hcs_idx]
  refine ⟨hlen, fun _ => trivial, fun t htw => ?_⟩
  have h1 := hkr (Prep y (ket t)) (prep_supportedOn_false y w hwy t htw)
  simpa [α] using h1

/-! ### `xMeasureReg`: X-basis Register Measurement & Reset into History -/

/-- Measure every wire of `ws` in the X-basis, resetting it to `|0⟩` and recording its
    outcomes into history slots `[s, s + ws.length)`. `0` T-model, `0` gateSlots. -/
def xMeasureReg {n : Nat} : (ws : List Wire) → (s : Nat) → Straight n s (s + ws.length)
  | [], s => .done
  | w :: ws, s =>
    castStraight (by simp only [List.length_cons]; omega) (.measure w (xMeasureReg ws (s + 1)))

theorem xMeasureReg_wf {n : Nat} (ws : List Wire) : ∀ s, (xMeasureReg (n := n) ws s).WellFormed := by
  induction ws with
  | nil => intro s; trivial
  | cons w ws ih =>
    intro s
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]; exact ih (s + 1)

theorem xMeasureReg_tCount {n : Nat} (ws : List Wire) :
    ∀ s read h, ((xMeasureReg (n := n) ws s).instantiate read h).tCount = 0 := by
  induction ws with
  | nil => intro s read h; rfl
  | cons w ws ih =>
    intro s read h
    have h0 := ih (s + 1) read (Fin.lastCases false h)
    have h1 := ih (s + 1) read (Fin.lastCases true h)
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]
    simp only [Straight.instantiate, AdaptiveCircuit.tCount, h0, h1, max_self]

theorem xMeasureReg_slots {n : Nat} (ws : List Wire) :
    ∀ s, (xMeasureReg (n := n) ws s).gateSlots = 0 := by
  induction ws with
  | nil => intro s; rfl
  | cons w ws ih =>
    intro s
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        (castStraight heq p).gateSlots = p.gateSlots := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]; exact ih (s + 1)

theorem xMeasureReg_removed {n : Nat} (cutoff : Nat) (ws : List Wire) :
    ∀ s, removed cutoff (xMeasureReg (n := n) ws s) = 0 := by
  induction ws with
  | nil => intro s; rfl
  | cons w ws ih =>
    intro s
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        removed cutoff (castStraight heq p) = removed cutoff p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast]; exact ih (s + 1)

theorem xMeasureReg_wires {n : Nat} (ws : List Wire) :
    ∀ s, ChallengeMigration.straightWires (xMeasureReg (n := n) ws s) ⊆ ws := by
  induction ws with
  | nil => intro s u hu; cases hu
  | cons w ws ih =>
    intro s u hu
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [xMeasureReg, hcast] at hu
    simp only [ChallengeMigration.straightWires, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (ih (s + 1) hu)

/-- Zero out all wires in `ws` on a basis state `t`. -/
def zeroWires : List Wire → BasisState → BasisState
  | [], t => t
  | w :: ws, t => zeroWires ws (t[w ↦ false])

theorem zeroWires_outside (ws : List Wire) (t : BasisState) (u : Wire) (hu : u ∉ ws) :
    zeroWires ws t u = t u := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    have hne : u ≠ w := fun e => hu (e ▸ List.mem_cons_self)
    rw [zeroWires, ih _ (fun hm => hu (List.mem_cons_of_mem _ hm))]
    simp [upd, hne]

theorem zeroWires_mem (ws : List Wire) (t : BasisState) (u : Wire) (hu : u ∈ ws) :
    zeroWires ws t u = false := by
  induction ws generalizing t with
  | nil => cases hu
  | cons w ws ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · by_cases hm : u ∈ ws
      · exact ih _ hm
      · rw [zeroWires, zeroWires_outside ws _ u hm]; simp
    · exact ih _ hu

/-- Parity of `⨁_i (t ws[i] && h' (slot i))` for `xMeasureReg ws s`. -/
def xMeasDot : (ws : List Wire) → (s e : Nat) → (s + ws.length ≤ e) → (Fin e → Bool) → BasisState → Bool
  | [], _, _, _, _, _ => false
  | w :: ws, s, e, hle, h', t =>
    (t w && h' ⟨s, by simp only [List.length_cons] at hle; omega⟩) ^^
      xMeasDot ws (s + 1) e (by simp only [List.length_cons] at hle; omega) h' (t[w ↦ false])

theorem xMeasDot_eq_clVecDot (ws : List Wire) (hnd : ws.Nodup) (s e : Nat) (hle : s + ws.length ≤ e)
    (v : ClVec ws.length e) (h' : Fin e → Bool) (t : BasisState)
    (hmatch : ∀ i : Fin ws.length, t (ws[i.val]) = h' (v i)) :
    xMeasDot ws s e hle h' t =
      clVecDot v (slotVec ws.length s 0 1 e (fun i => by omega)) h' := by
  induction ws generalizing s t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [xMeasDot, clVecDot]
    have h0 : t w = h' (v 0) := hmatch ⟨0, by simp⟩
    have hrest : xMeasDot ws (s + 1) e (by simp only [List.length_cons] at hle; omega) h' (t[w ↦ false]) =
        clVecDot (fun i => v i.succ)
          (slotVec ws.length (s + 1) 0 1 e (fun i => by simp only [List.length_cons] at hle; omega)) h' := by
      apply ih hnd' (s + 1) (by simp only [List.length_cons] at hle; omega) (fun i => v i.succ) (t[w ↦ false])
      intro i
      have hne : ws[i.val] ≠ w := fun e => hw_not (e ▸ List.getElem_mem i.isLt)
      simpa [upd, hne] using hmatch i.succ
    have hslot_eq : clVecDot (fun i => v i.succ)
        (fun i => slotVec (w :: ws).length s 0 1 e (fun j => by omega) i.succ) h' =
        clVecDot (fun i => v i.succ)
          (slotVec ws.length (s + 1) 0 1 e (fun j => by simp only [List.length_cons] at hle; omega)) h' := by
      have hcongr : ∀ {m : Nat} (a b1 b2 : ClVec m e), (∀ i, b1 i = b2 i) → clVecDot a b1 h' = clVecDot a b2 h' := by
        intro m; induction m with
        | zero => intro _ _ _ _; rfl
        | succ m ihm =>
          intro a b1 b2 hb; simp only [clVecDot, hb 0]; exact congrArg _ (ihm _ _ _ (fun i => hb i.succ))
      exact hcongr _ _ _ (fun i => Fin.ext (by simp [slotVec]; omega))
    have hslot0 : h' ⟨s, by simp only [List.length_cons] at hle; omega⟩ =
        h' (slotVec (w :: ws).length s 0 1 e (fun j => by omega) 0) :=
      congrArg h' (Fin.ext (by simp [slotVec]))
    rw [h0, hrest, ← hslot_eq, hslot0]

theorem xResetKraus_prep_ket (y w : Wire) (hwy : w ≠ y) (out : Bool) (t : BasisState) :
    xResetKraus w out (Prep y (ket t)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        ((if t w && out then (-1 : ℂ) else 1) • Prep y (ket (t[w ↦ false]))) := by
  have h1 : xResetKraus w out (Prep y (ket t)) = Prep y (xResetKraus w out (ket t)) :=
    Catalyst.prepare_reset y w hwy.symm out (ket t)
  rw [h1, xResetKraus_ket]
  cases tw : t w <;> cases out <;> simp [xResetCoeff, map_smul, smul_smul]

theorem xMeasureReg_sim {n : Nat} (y : Wire) (ws : List Wire) (hy : y ∉ ws)
    (read : ConstantBit n → Bool) :
    ∀ (s : Nat) (h : Fin s → Bool),
      CatHistSim y read (xMeasureReg (n := n) ws s) h
        (fun _ => True) (fun _ _ => True)
        (fun _ t => zeroWires ws t)
        (fun h' t => xMeasDot ws s (s + ws.length) le_rfl h' t) := by
  induction ws with
  | nil =>
    intro s h
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | cons w ws ih =>
    intro s h
    have hwy : w ≠ y := fun e => hy (e ▸ List.mem_cons_self)
    have hy' : y ∉ ws := fun hm => hy (List.mem_cons_of_mem _ hm)
    let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hscale : Complex.normSq s2 = 1 / 2 := by
      simp only [s2, Complex.normSq_ofReal]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    obtain ⟨cs0, al0, hm0⟩ := ih hy' (s + 1) (Fin.lastCases false h)
    obtain ⟨cs1, al1, hm1⟩ := ih hy' (s + 1) (Fin.lastCases true h)
    have hinner : CatHistSim y read (.measure w (xMeasureReg (n := n) ws (s + 1))) h
        (fun _ => True) (fun _ _ => True)
        (fun _ t => zeroWires (w :: ws) t)
        (fun h' t => xMeasDot (w :: ws) s (s + 1 + ws.length) (by simp; omega) h' t) := by
      refine ⟨cs0.map (s2 * ·) ++ cs1.map (s2 * ·), ?_, ?_⟩
      · have hstep (out : Bool) {cs : List ℂ}
            (hal : List.Forall₂
              (fun b c =>
                let h' := ChallengeMigration.historyAfter (s + 1 + ws.length) (Fin.lastCases out h) b.history
                b.history.length = s + 1 + ws.length - (s + 1) ∧
                (c ≠ 0 → True) ∧
                ∀ t : BasisState, True →
                  b.kraus (Prep y (ket t)) =
                    c • ((if xMeasDot ws (s + 1) (s + 1 + ws.length) le_rfl h' t then (-1 : ℂ) else 1) •
                      Prep y (ket (zeroWires ws t))))
              ((xMeasureReg (n := n) ws (s + 1)).instantiate read (Fin.lastCases out h)).run cs) :
            List.Forall₂
              (fun b c =>
                let h' := ChallengeMigration.historyAfter (s + 1 + ws.length) h b.history
                b.history.length = s + 1 + ws.length - s ∧
                (c ≠ 0 → True) ∧
                ∀ t : BasisState, True →
                  b.kraus (Prep y (ket t)) =
                    c • ((if xMeasDot (w :: ws) s (s + 1 + ws.length) (by simp; omega) h' t then (-1 : ℂ) else 1) •
                      Prep y (ket (zeroWires (w :: ws) t))))
              (((xMeasureReg (n := n) ws (s + 1)).instantiate read (Fin.lastCases out h)).run.map
                (preBranchQ (some out) (xResetKraus w out)))
              (cs.map (s2 * ·)) := by
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          refine hal.imp (fun b c ⟨hlen, _, hkr⟩ => ?_)
          have hha : ChallengeMigration.historyAfter (s + 1 + ws.length) h (out :: b.history) =
              ChallengeMigration.historyAfter (s + 1 + ws.length) (Fin.lastCases out h) b.history :=
            (ChallengeMigration.historyAfter_cons h out b.history).symm
          have hout : ChallengeMigration.historyAfter (s + 1 + ws.length) h (out :: b.history) ⟨s, by omega⟩ = out := by
            have hn := historyAfter_new (e := s + 1 + ws.length) h (out :: b.history) 0 (by simp) (by omega)
            simpa using hn
          dsimp only
          refine ⟨by simp [preBranchQ, hlen]; omega, fun _ => trivial, fun t _ => ?_⟩
          simp only [preBranchQ, Option.toList_some, List.singleton_append,
            LinearMap.comp_apply, zeroWires, xMeasDot]
          rw [xResetKraus_prep_ket y w hwy out t, map_smul, map_smul, hkr (t[w ↦ false]) trivial, ← hha]
          simp only [hout]
          cases hd : xMeasDot ws (s + 1) (s + 1 + ws.length) le_rfl
              (ChallengeMigration.historyAfter (s + 1 + ws.length) h (out :: b.history)) (t[w ↦ false]) <;>
            cases tw : t w <;> cases out <;>
            simp [tw, hd, s2, smul_smul, mul_comm, mul_left_comm, mul_assoc]
        exact forall₂_append_q (hstep false al0) (hstep true al1)
      · have hmul (l : List ℂ) : (l.map (fun x => Complex.normSq (s2 * x))).sum =
            Complex.normSq s2 * (l.map Complex.normSq).sum := by
          induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons]
            rw [map_mul, ihx, mul_add]
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, hmul, hscale, hm0, hm1]
        ring
    refine (CatHistSim.castEnd (show s + 1 + ws.length = s + (w :: ws).length by simp; omega) hinner).weaken
      (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun h' t _ _ _ => ?_)
    have hcast_dot : ∀ (l : List Wire) (s0 e1 e2 : Nat) (h1 : s0 + l.length ≤ e1) (heq : e1 = e2)
        (h' : Fin e2 → Bool) (t0 : BasisState),
        xMeasDot l s0 e1 h1 (fun i => h' (Fin.cast heq i)) t0 =
          xMeasDot l s0 e2 (heq ▸ h1) h' t0 := by
      intro l s0 e1 e2 h1 heq h' t0; subst heq; rfl
    have hne1 : s + 1 + ws.length = s + (w :: ws).length := by simp; omega
    exact ⟨rfl, hcast_dot (w :: ws) s (s + 1 + ws.length) (s + (w :: ws).length) (by simp; omega) hne1 h' t⟩

/-! ## Section 2. Classical-Controlled Word Ops & Babbush/Gidney `unaryIter` -/

/-- Classical-controlled `X` on register `ws` conditioned on `ClVec ws.length s`.
    `0` T-model gates, `ws.length` gateSlots, `0` measurements. -/
def clLoadWord {n s : Nat} : (ws : List Wire) → ClVec ws.length s → Straight n s s
  | [], _ => .done
  | w :: ws, v => .recordGate (v 0) true (.X w) (clLoadWord ws (fun i => v i.succ))

/-- Classical-controlled `CX ctrl w` on register `ws` conditioned on `ClVec ws.length s`.
    `0` T-model gates, `ws.length` gateSlots, `0` measurements. -/
def clCXWord {n s : Nat} (ctrl : Wire) : (ws : List Wire) → ClVec ws.length s → Straight n s s
  | [], _ => .done
  | w :: ws, v => .recordGate (v 0) true (.CX ctrl w) (clCXWord ctrl ws (fun i => v i.succ))

theorem clLoadWord_wf {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    (clLoadWord (n := n) ws v).WellFormed := by
  induction ws with
  | nil => trivial
  | cons w ws ih => exact ⟨trivial, ih _⟩

theorem clLoadWord_tCount {n s : Nat} (ws : List Wire) (v : ClVec ws.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clLoadWord (n := n) ws v).instantiate read h).tCount = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [clLoadWord, Straight.instantiate, AdaptiveCircuit.tCount, ih]
    split_ifs <;> rfl

theorem clLoadWord_slots {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    (clLoadWord (n := n) ws v).gateSlots = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [clLoadWord, Straight.gateSlots, ih]; omega

theorem clLoadWord_removed {n s : Nat} (cutoff : Nat) (ws : List Wire) (v : ClVec ws.length s) :
    removed cutoff (clLoadWord (n := n) ws v) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [clLoadWord, removed, largePhase] using ih (fun i => v i.succ)

theorem clLoadWord_wires {n s : Nat} (ws : List Wire) (v : ClVec ws.length s) :
    ChallengeMigration.straightWires (clLoadWord (n := n) ws v) ⊆ ws := by
  induction ws with
  | nil => intro u hu; cases hu
  | cons w ws ih =>
    intro u hu
    simp only [clLoadWord, ChallengeMigration.straightWires, gateWires, List.singleton_append,
      List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (ih _ hu)

theorem clCXWord_wf {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (hc : ctrl ∉ ws) :
    (clCXWord (n := n) ctrl ws v).WellFormed := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    have hne : ctrl ≠ w := fun e => hc (e ▸ List.mem_cons_self)
    exact ⟨hne, ih _ (fun hm => hc (List.mem_cons_of_mem _ hm))⟩

theorem clCXWord_tCount {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clCXWord (n := n) ctrl ws v).instantiate read h).tCount = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [clCXWord, Straight.instantiate, AdaptiveCircuit.tCount, ih]
    split_ifs <;> rfl

theorem clCXWord_slots {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    (clCXWord (n := n) ctrl ws v).gateSlots = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [clCXWord, Straight.gateSlots, ih]; omega

theorem clCXWord_removed {n s : Nat} (cutoff : Nat) (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    removed cutoff (clCXWord (n := n) ctrl ws v) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [clCXWord, removed, largePhase] using ih (fun i => v i.succ)

theorem clCXWord_wires {n s : Nat} (ctrl : Wire) (ws : List Wire) (v : ClVec ws.length s) :
    ChallengeMigration.straightWires (clCXWord (n := n) ctrl ws v) ⊆ ctrl :: ws := by
  induction ws with
  | nil => intro u hu; cases hu
  | cons w ws ih =>
    intro u hu
    simp only [clCXWord, ChallengeMigration.straightWires, gateWires, List.cons_append,
      List.nil_append, List.mem_cons] at hu ⊢
    rcases hu with rfl | rfl | hu
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_cons.mp (ih _ hu) with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hm)

/-- Bitwise XOR of `ws` with `v` under history `h` (gated by `cond : Bool`). -/
def xorWordBasis (cond : Bool) : {s : Nat} → (ws : List Wire) → ClVec ws.length s → (Fin s → Bool) → BasisState → BasisState
  | _, [], _, _, t => t
  | _, w :: ws, v, h, t =>
    xorWordBasis cond ws (fun i => v i.succ) h (if cond && h (v 0) then t[w ↦ !t w] else t)

theorem xorWordBasis_false {s : Nat} (ws : List Wire) (v : ClVec ws.length s) (h : Fin s → Bool) (t : BasisState) :
    xorWordBasis false ws v h t = t := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih => simpa [xorWordBasis] using ih (fun i => v i.succ) t

theorem xorWordBasis_outside {s : Nat} (cond : Bool) (ws : List Wire) (v : ClVec ws.length s)
    (h : Fin s → Bool) (t : BasisState) (u : Wire) (hu : u ∉ ws) :
    xorWordBasis cond ws v h t u = t u := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    have hne : u ≠ w := fun e => hu (e ▸ List.mem_cons_self)
    have hu' : u ∉ ws := fun hm => hu (List.mem_cons_of_mem _ hm)
    simp only [xorWordBasis]
    rw [ih (fun i => v i.succ) _ hu']
    split_ifs <;> simp [upd, hne]

theorem xorWordBasis_mem_zero {s : Nat} (ws : List Wire) (hnd : ws.Nodup)
    (v : ClVec ws.length s) (h : Fin s → Bool) (t : BasisState)
    (h0 : ∀ w ∈ ws, t w = false) (i : Fin ws.length) :
    xorWordBasis true ws v h t (ws[i.val]) = h (v i) := by
  induction ws generalizing t with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    cases i using Fin.cases with
    | zero =>
      simp only [xorWordBasis, Bool.true_and, Fin.val_zero, List.getElem_cons_zero]
      rw [xorWordBasis_outside true ws (fun j => v j.succ) h _ w hw_not]
      have htw : t w = false := h0 w List.mem_cons_self
      cases h (v 0) <;> simp [htw]
    | succ j =>
      simp only [xorWordBasis, Bool.true_and, Fin.val_succ, List.getElem_cons_succ]
      apply ih hnd' (fun k => v k.succ)
      intro u hu
      have hne : u ≠ w := fun e => hw_not (e ▸ hu)
      split_ifs <;> simp [upd, hne, h0 u (List.mem_cons_of_mem _ hu)]

theorem ecdsa_regValue_cons (w : Wire) (ws : List Wire) (st : BasisState) :
    ECDSAAdd.regValue (w :: ws) st = (if st w then 1 else 0) + 2 * ECDSAAdd.regValue ws st := rfl

theorem xorWordBasis_regValue_zero {s : Nat} (ws : List Wire) (hnd : ws.Nodup)
    (v : ClVec ws.length s) (h : Fin s → Bool) (t : BasisState)
    (h0 : ∀ w ∈ ws, t w = false) :
    ECDSAAdd.regValue ws (xorWordBasis true ws v h t) = clVecVal v h := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    have htw : t w = false := h0 w List.mem_cons_self
    simp only [xorWordBasis, Bool.true_and, ecdsa_regValue_cons, clVecVal]
    have hhead : xorWordBasis true ws (fun i => v i.succ) h (if h (v 0) then t[w ↦ !t w] else t) w = h (v 0) := by
      rw [xorWordBasis_outside true ws (fun i => v i.succ) h _ w hw_not]
      cases h (v 0) <;> simp [htw]
    have htail : ECDSAAdd.regValue ws (xorWordBasis true ws (fun i => v i.succ) h (if h (v 0) then t[w ↦ !t w] else t)) =
        clVecVal (fun i => v i.succ) h := by
      apply ih hnd' (fun i => v i.succ)
      intro u hu
      have hne : u ≠ w := fun e => hw_not (e ▸ hu)
      split_ifs <;> simp [upd, hne, h0 u (List.mem_cons_of_mem _ hu)]
    rw [hhead, htail]
    cases h (v 0) <;> simp

theorem clLoadWord_sim {n s : Nat} (y : Wire) (ws : List Wire) (hy : y ∉ ws)
    (v : ClVec ws.length s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clLoadWord (n := n) ws v) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun h' t => xorWordBasis true ws v h' t) (fun _ _ => false) := by
  induction ws with
  | nil => exact CatHistSim.ofDone y read h
  | cons w ws ih =>
    have hwy : y ≠ w := fun e => hy (e ▸ List.mem_cons_self)
    have hy' : y ∉ ws := fun hm => hy (List.mem_cons_of_mem _ hm)
    have hstep : clLoadWord (n := n) (w :: ws) v =
        (Straight.recordGate (v 0) true (.X w) .done).append (clLoadWord ws (fun i => v i.succ)) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofRecordGate y (v 0) (.X w) (by simp [gateWires, hwy]) read h
        (fun t => t[w ↦ !t w]) (fun _ => false) (fun _ => True)
        (fun t _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
      (fun h1 _ heq => heq ▸ ih hy' (fun i => v i.succ))
      (fun _ h2 _ _ h1eq h2eq => h2eq.trans h1eq)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun h1 h2 t _ _ h1eq h2eq _ => by
        subst h1eq; subst h2eq
        simp [xorWordBasis])

theorem clCXWord_sim {n s : Nat} (y ctrl : Wire) (hcy : y ≠ ctrl) (ws : List Wire)
    (hy : y ∉ ws) (hc : ctrl ∉ ws)
    (v : ClVec ws.length s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clCXWord (n := n) ctrl ws v) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun h' t => xorWordBasis (t ctrl) ws v h' t) (fun _ _ => false) := by
  induction ws with
  | nil => exact CatHistSim.ofDone y read h
  | cons w ws ih =>
    have hwy : y ≠ w := fun e => hy (e ▸ List.mem_cons_self)
    have hcw : ctrl ≠ w := fun e => hc (e ▸ List.mem_cons_self)
    have hy' : y ∉ ws := fun hm => hy (List.mem_cons_of_mem _ hm)
    have hc' : ctrl ∉ ws := fun hm => hc (List.mem_cons_of_mem _ hm)
    have hstep : clCXWord (n := n) ctrl (w :: ws) v =
        (Straight.recordGate (v 0) true (.CX ctrl w) .done).append (clCXWord ctrl ws (fun i => v i.succ)) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofRecordGate y (v 0) (.CX ctrl w) (by simp [gateWires, hcy, hwy]) read h
        (fun t => if t ctrl then t[w ↦ !t w] else t) (fun _ => false) (fun _ => True)
        (fun t _ => by
          simp only [applyGate_CX_ket, Bool.false_eq_true, ↓reduceIte, one_smul]
          cases hc0 : t ctrl
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
            have : t[w ↦ t w] = t := by funext u; by_cases hu : u = w <;> simp [upd, hu]
            rw [this]
          · simp))
      (fun h1 _ heq => heq ▸ ih hy' hc' (fun i => v i.succ))
      (fun _ h2 _ _ h1eq h2eq => h2eq.trans h1eq)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun h1 h2 t _ _ h1eq h2eq _ => by
        rw [h2eq, h1eq]
        have hctrl : (if h (v 0) then if t ctrl then t[w ↦ !t w] else t else t) ctrl = t ctrl := by
          cases hv0 : h (v 0) <;> cases tc0 : t ctrl <;> simp [upd, hcw, tc0]
        rw [hctrl]
        cases tc : t ctrl <;> cases hv : h (v 0) <;> simp [xorWordBasis, tc, hv])

/-! ### Babbush / Gidney Unary QROM Iterator (`unaryIterSome`, `unaryIterRoot`) -/

/-- MSB-first unsigned value of a wire list `addrs`. -/
def msbVal : List Wire → BasisState → Nat
  | [], _ => 0
  | a :: rest, t => (if t a then 2 ^ rest.length else 0) + msbVal rest t

theorem msbVal_lt (addrs : List Wire) (t : BasisState) : msbVal addrs t < 2 ^ addrs.length := by
  induction addrs with
  | nil => simp [msbVal]
  | cons a rest ih =>
    simp only [msbVal, List.length_cons, pow_succ']
    cases t a <;> simp <;> omega

theorem msbVal_congr (addrs : List Wire) (t1 t2 : BasisState)
    (heq : ∀ w ∈ addrs, t1 w = t2 w) : msbVal addrs t1 = msbVal addrs t2 := by
  induction addrs with
  | nil => rfl
  | cons a rest ih =>
    simp only [msbVal, heq a List.mem_cons_self, ih (fun w hw => heq w (List.mem_cons_of_mem _ hw))]

theorem msbVal_reverse (ws : List Wire) (t : BasisState) :
    msbVal ws.reverse t = ECDSAAdd.regValue ws t := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have happ : ∀ (l : List Wire) (x : Wire),
        msbVal (l ++ [x]) t = 2 * msbVal l t + (if t x then 1 else 0) := by
      intro l x; induction l with
      | nil => simp [msbVal]
      | cons a l ihl =>
        simp only [List.cons_append, msbVal, List.length_append, List.length_singleton, pow_succ', ihl]
        by_cases hta : t a <;> (simp [hta]; try omega)
    simp only [List.reverse_cons, happ, ih, ecdsa_regValue_cons]
    by_cases htw : t w <;> (simp [htw]; try omega)

private theorem funcUpdate_eq_upd (st : BasisState) (w : Wire) (v : Bool) :
    Function.update st w v = st[w ↦ v] := by
  funext u; by_cases hu : u = w <;> simp [upd, Function.update, hu]

def mkAndFwdProg (c a t : Wire) : ECDSAAdd.Program :=
  List.cons (ECDSAAdd.Instr.CCX c a t) List.nil

def mkAndUncompProg (c a t : Wire) : ECDSAAdd.Program :=
  let c0 : List ECDSAAdd.Correction := List.nil
  let c1 : List ECDSAAdd.Correction := List.cons (ECDSAAdd.Correction.CZ c a) List.nil
  List.cons (ECDSAAdd.Instr.measureX t c0 c1) List.nil

/-- Forward Gidney AND `t ← c ∧ a` (`1` Toffoli = `4` T-gates, `1` measurement). -/
def andFwd {n s : Nat} (q y c a t : Wire) : Straight n s (s + 1) :=
  if hca : c = a then
    .measure t .done
  else
    castStraight (by
      have hf := CatProg.compileProg_finish (n := n) (start := s) q y (mkAndFwdProg c a t)
      have hm : ECDSAAdd.measurementCount (mkAndFwdProg c a t) = 0 := rfl
      have ht : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t)) = 1 := by
        simp [mkAndFwdProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr,
          ECDSAAdd.toffoliCount, hca]
      omega)
      (CatProg.compileProg (n := n) (start := s) q y (mkAndFwdProg c a t)).prog

/-- Measurement-based Gidney AND uncompute (`0` Toffolis, `1` measurement). -/
def andUncomp {n s : Nat} (c a t : Wire) : Straight n s (s + 1) :=
  castStraight (by
    have hf := CatProg.noT_finish (n := n) (start := s) (mkAndUncompProg c a t)
    have hm : ECDSAAdd.measurementCount (mkAndUncompProg c a t) = 1 := rfl
    omega)
    (CatProg.noT (n := n) (start := s) (mkAndUncompProg c a t)).prog

theorem andFwd_wf {n s : Nat} (q y c a t : Wire)
    (hnd : ([q, y, c, a, t] : List Wire).Nodup) : (andFwd (n := n) (s := s) q y c a t).WellFormed := by
  have hmem := List.nodup_cons.mp hnd
  have hmem2 := List.nodup_cons.mp hmem.2
  have hmem3 := List.nodup_cons.mp hmem2.2
  have hmem4 := List.nodup_cons.mp hmem3.2
  have hca : c ≠ a := fun e => hmem3.1 (by simp [e])
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andFwd, dif_neg hca, hcast]
  apply CatProg.compileProg_wellFormed
  · intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem; tauto
  · intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem2; tauto
  · intro he; exact hmem.1 (by simp [he])
  · intro i hi; simp [mkAndFwdProg] at hi; subst hi
    simp only [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate]
    simp at hmem3 hmem4; tauto

theorem andFwd_tCount {n s : Nat} (q y c a t : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((andFwd (n := n) (s := s) q y c a t).instantiate read h).tCount ≤ 4 := by
  rw [andFwd]; split_ifs with hca
  · simp [Straight.instantiate, AdaptiveCircuit.tCount]
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]
    refine (CatProg.compileProg_tCount q y (mkAndFwdProg c a t) read h).trans ?_
    have ht : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (mkAndFwdProg c a t)) = 1 := by
      simp [mkAndFwdProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr,
        ECDSAAdd.toffoliCount, hca]
    omega

theorem andFwd_slots {n s : Nat} (q y c a t : Wire) :
    (andFwd (n := n) (s := s) q y c a t).gateSlots ≤ 84 := by
  rw [andFwd]; split_ifs with hca
  · simp [Straight.gateSlots]
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        (castStraight heq p).gateSlots = p.gateSlots := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]
    refine (CatProg.compileProg_slots q y (mkAndFwdProg c a t)).trans ?_
    simp [mkAndFwdProg, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots, ECDSAAdd.toffoliCount]

theorem andFwd_removed {n s : Nat} (q y c a t : Wire) :
    removed 21 (andFwd (n := n) (s := s) q y c a t) = 0 := by
  rw [andFwd]; split_ifs with hca
  · rfl
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        removed 21 (castStraight heq p) = removed 21 p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]; exact CatProg.compileProg_removed18 q y (mkAndFwdProg c a t)

theorem andFwd_wires {n s : Nat} (q y c a t : Wire) :
    ChallengeMigration.straightWires (andFwd (n := n) (s := s) q y c a t) ⊆ [q, y, c, a, t] := by
  rw [andFwd]; split_ifs with hca
  · intro w hw; simp [ChallengeMigration.straightWires] at hw; simp [hw]
  · have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [hcast]
    exact CatProg.compileProg_wires q y (mkAndFwdProg c a t) ([q, y, c, a, t] : List Wire)
      (by intro w hw; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hw ⊢; tauto)
      (by simp) (by simp)

theorem andFwd_sim {n s : Nat} (q y c a t : Wire)
    (hnd : ([q, y, c, a, t] : List Wire).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (andFwd (n := n) (s := s) q y c a t) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ st t = false)
      (fun _ st => st[t ↦ (st c && st a)]) (fun _ _ => false) := by
  have hmem := List.nodup_cons.mp hnd
  have hmem2 := List.nodup_cons.mp hmem.2
  have hmem3 := List.nodup_cons.mp hmem2.2
  have hmem4 := List.nodup_cons.mp hmem3.2
  have hca : c ≠ a := fun e => hmem3.1 (by simp [e])
  have hphys : ECDSAAdd.Arithmetic.GatePhysical (mkAndFwdProg c a t) := by
    intro i hi; simp [mkAndFwdProg] at hi; subst hi
    simp only [ECDSAAdd.RecordedQuantum.PhysicalInstr, ECDSAAdd.ProperGate]; simp at hmem3 hmem4; tauto
  have hsim := CatHistSim.ofCompileProg (n := n) (s := s) q y (mkAndFwdProg c a t)
    (by intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem; tauto)
    (by intro hm; simp [mkAndFwdProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires] at hm; simp at hmem2; tauto)
    (by intro he; exact hmem.1 (by simp [he]))
    hphys read h (fun st => st t = false) (fun st => st[t ↦ (st c && st a)]) (fun _ => false)
    (fun st m hst => by
      simp only [mkAndFwdProg, ECDSAAdd.run, ECDSAAdd.writeBit, hst, Bool.false_xor, funcUpdate_eq_upd]
      exact ⟨trivial, trivial⟩)
  rw [andFwd, dif_neg hca]
  exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

theorem andUncomp_wf {n s : Nat} (c a t : Wire) (hnd : ([c, a, t] : List Wire).Nodup) :
    (andUncomp (n := n) (s := s) c a t).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  apply CatProg.noT_wellFormed
  intro i hi
  simp only [mkAndUncompProg, List.mem_singleton] at hi
  subst hi; trivial

theorem andUncomp_tCount {n s : Nat} (c a t : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((andUncomp (n := n) (s := s) c a t).instantiate read h).tCount = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  refine (CatProg.noT_tCount (mkAndUncompProg c a t) read h).trans ?_
  have ht : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (mkAndUncompProg c a t)) = 0 := by
    simp [mkAndUncompProg, ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount]
  omega

theorem andUncomp_slots {n s : Nat} (c a t : Wire) :
    (andUncomp (n := n) (s := s) c a t).gateSlots ≤ 12 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  refine (CatProg.noT_slots (mkAndUncompProg c a t)).trans ?_
  have hs : ECDSAAdd.Challenge.gateSlots (mkAndUncompProg c a t) ≤ 4 := by
    simp [mkAndUncompProg, ECDSAAdd.Challenge.gateSlots, ECDSAAdd.Challenge.instructionSlots]
  omega

theorem andUncomp_removed {n s : Nat} (c a t : Wire) :
    removed 21 (andUncomp (n := n) (s := s) c a t) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]; exact CatProg.noT_removed18 (mkAndUncompProg c a t)

theorem andUncomp_wires {n s : Nat} (c a t : Wire) :
    ChallengeMigration.straightWires (andUncomp (n := n) (s := s) c a t) ⊆ [c, a, t] := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [andUncomp, hcast]
  exact CatProg.noT_wires (mkAndUncompProg c a t) ([c, a, t] : List Wire)
    (by intro w hw; simp [mkAndUncompProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires, ECDSAAdd.correctionWires] at hw ⊢; tauto)

theorem andUncomp_sim {n s : Nat} (y c a t : Wire)
    (hnd : ([y, c, a, t] : List Wire).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (andUncomp (n := n) (s := s) c a t) h
      (fun _ => True)
      (fun _ st => st t = (st c && st a))
      (fun _ st => st[t ↦ false]) (fun _ _ => false) := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  have hct : c ≠ t := fun e => h2.1 (by simp [e])
  have hat : a ≠ t := fun e => h3.1 (by simp [e])
  have hsim := CatHistSim.ofNoT (n := n) (s := s) y (mkAndUncompProg c a t)
    (by intro hm; simp [mkAndUncompProg, ECDSAAdd.wires, ECDSAAdd.Instr.wires, ECDSAAdd.correctionWires] at hm; simp at h1; tauto)
    read h (fun st => st t = (st c && st a)) (fun st => st[t ↦ false]) (fun _ => false)
    (fun st m hst => by
      cases m with
      | nil =>
        simp only [mkAndUncompProg, ECDSAAdd.run, List.headD, ECDSAAdd.measureAndCorrect,
          Bool.false_eq_true, ↓reduceIte, ECDSAAdd.correct, Bool.false_and, Bool.xor_false,
          ECDSAAdd.writeBit, funcUpdate_eq_upd]
        exact ⟨trivial, trivial⟩
      | cons b bs =>
        cases b with
        | false =>
          simp only [mkAndUncompProg, ECDSAAdd.run, List.headD, ECDSAAdd.measureAndCorrect,
            Bool.false_eq_true, ↓reduceIte, ECDSAAdd.correct, Bool.false_and, Bool.xor_false,
            ECDSAAdd.writeBit, funcUpdate_eq_upd]
          exact ⟨trivial, trivial⟩
        | true =>
          simp only [mkAndUncompProg, ECDSAAdd.run, List.headD, ECDSAAdd.measureAndCorrect,
            ↓reduceIte, ECDSAAdd.correct, Bool.true_and, ECDSAAdd.writeBit,
            funcUpdate_eq_upd, upd, Function.update_of_ne hct, Function.update_of_ne hat,
            hct, hat, hst]
          exact ⟨by cases st c <;> cases st a <;> rfl, trivial⟩)
  exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Unary QROM iterator with active control wire `c` (`2^addrs.length - 1` Toffolis,
    `addrs.length` clean ancillas `ancs`). Endpoint is `s + 2 * (2 ^ addrs.length - 1)`. -/
def unaryIterSome {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) :
    (c : Wire) → (addrs ancs : List Wire) → (base s : Nat) → (s0 ≤ s) →
    Straight n s (s + 2 * (2 ^ addrs.length - 1))
  | c, [], _, base, s, hle => castStraight (by simp) (leaf s hle c base)
  | c, a :: rest, t :: ancs, base, s, hle =>
    let d := 2 * (2 ^ rest.length - 1)
    let p1 : Straight n s (s + 1) := .gate (.literal (.X a)) (andFwd q y c a t)
    let p2 : Straight n (s + 1) (s + 1 + d) :=
      unaryIterSome q y leaf t rest ancs base (s + 1) (by omega)
    let p3 : Straight n (s + 1 + d) (s + 1 + d + d) :=
      .gate (.literal (.X a)) (.gate (.literal (.CX c t))
        (unaryIterSome q y leaf t rest ancs (base + 2 ^ rest.length) (s + 1 + d) (by omega)))
    let p4 : Straight n (s + 1 + d + d) (s + 1 + d + d + 1) := andUncomp c a t
    castStraight (by
      have hp : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ', d]; omega)
      (((p1.append p2).append p3).append p4)
  | c, _ :: rest, [], base, s, hle =>
    -- Unused degenerate branch (length mismatch); never reached when `ancs.length = addrs.length`.
    sampleUniformBits c (2 * (2 ^ (rest.length + 1) - 1)) s

/-- Root unary QROM iterator (`w = 1 + rest.length ≥ 1` address bits, `2^w - 2` Toffolis,
    `w - 1` clean ancillas `ancs`). -/
def unaryIterRoot {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (a : Wire) (rest ancs : List Wire) (s : Nat) (hle : s0 ≤ s) :
    Straight n s (s + 4 * (2 ^ rest.length - 1)) :=
  let d := 2 * (2 ^ rest.length - 1)
  let pL : Straight n s (s + d) :=
    .gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)
  let pR : Straight n (s + d) (s + d + d) :=
    .gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + d) (by omega))
  castStraight (by simp only [d]; omega) (pL.append pR)

/-! ### `unaryIterSome` & `unaryIterRoot` Resource & Simulation Theorems -/

theorem straight_append_wf {n s m e : Nat} {p : Straight n s m} {q : Straight n m e}
    (hp : p.WellFormed) (hq : q.WellFormed) : (p.append q).WellFormed := by
  induction p with
  | done => exact hq
  | gate g p ih => exact ⟨hp.1, ih hp.2 hq⟩
  | recordGate i v g p ih => exact ⟨hp.1, ih hp.2 hq⟩
  | measure w p ih => exact ih hp hq

theorem straight_append_removed {n s m e : Nat} (cutoff : Nat) (p : Straight n s m) (q : Straight n m e) :
    removed cutoff (p.append q) = removed cutoff p + removed cutoff q := by
  induction p with
  | done => simp [Straight.append, removed]
  | gate g p ih =>
    cases g with
    | literal g => simp [Straight.append, removed, ih q]; omega
    | whenBit r v g => simp [Straight.append, removed, ih q]; omega
  | recordGate i v g p ih => simp [Straight.append, removed, ih q]; omega
  | measure w p ih => exact ih q

theorem straight_append_tCount_le {n s m e : Nat} (p : Straight n s m) (q : Straight n m e)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (tp tq : Nat)
    (hp : (p.instantiate read h).tCount ≤ tp)
    (hq : ∀ h' : Fin m → Bool, (q.instantiate read h').tCount ≤ tq) :
    ((p.append q).instantiate read h).tCount ≤ tp + tq := by
  induction p generalizing tp with
  | done =>
    simp only [Straight.append]; exact (hq h).trans (Nat.le_add_left _ _)
  | gate g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] at hp ⊢
    have hstep := ih q h (tp - ShorECDLP.tCount (g.instantiate read)) (by omega) hq
    omega
  | recordGate i v g p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] at hp ⊢
    have hstep := ih q h (tp - ShorECDLP.tCount (if h i = v then [g] else [])) (by omega) hq
    omega
  | measure w p ih =>
    simp only [Straight.append, Straight.instantiate, AdaptiveCircuit.tCount] at hp ⊢
    exact max_le (ih q (Fin.lastCases false h) tp (le_trans (le_max_left _ _) hp) hq)
      (ih q (Fin.lastCases true h) tp (le_trans (le_max_right _ _) hp) hq)

theorem unaryIterSome_tCount {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_t : ∀ cur hle c idx read h, ((leaf cur hle c idx).instantiate read h).tCount = 0)
    (read : ConstantBit n → Bool) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (base s : Nat) (hle : s0 ≤ s) (h : Fin s → Bool),
      ((unaryIterSome q y leaf c addrs ancs base s hle).instantiate read h).tCount ≤
        4 * (2 ^ addrs.length - 1) := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c base s hle h
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast, hleaf_t]; simp
  | cons a rest ih =>
    intro ancs hlen c base s hle h
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
          ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast]
      have hp1 : ((Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).instantiate read h).tCount ≤ 4 := by
        simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
          andFwd_tCount q y c a t read h
      have hp2 : ∀ h1, ((unaryIterSome q y leaf t rest ancs' base (s + 1) (by omega)).instantiate read h1).tCount ≤
          4 * (2 ^ rest.length - 1) := fun h1 => ih ancs' hlen' t base (s + 1) (by omega) h1
      have hp3 : ∀ h2, ((Straight.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))).instantiate read h2).tCount ≤
          4 * (2 ^ rest.length - 1) := fun h2 => by
        simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
          ih ancs' hlen' t (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega) h2
      have hp4 : ∀ h3 : Fin (s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) → Bool,
          ((andUncomp (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t).instantiate read h3).tCount ≤ 0 :=
        fun h3 => by rw [andUncomp_tCount c a t read h3]
      have h12 := straight_append_tCount_le _ _ read h _ _ hp1 hp2
      have h123 := straight_append_tCount_le _ _ read h _ _ h12 hp3
      have h1234 := straight_append_tCount_le _ _ read h _ _ h123 hp4
      have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      refine h1234.trans ?_
      have hsub : 2 ^ (a :: rest).length = 2 * 2 ^ rest.length := by simp [pow_succ']
      omega

theorem unaryIterRoot_tCount {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_t : ∀ cur hle c idx read h, ((leaf cur hle c idx).instantiate read h).tCount = 0)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (s : Nat) (hle : s0 ≤ s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((unaryIterRoot q y leaf a rest ancs s hle).instantiate read h).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast]
  have hL : ((Straight.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)).instantiate read h).tCount ≤
      4 * (2 ^ rest.length - 1) := by
    simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
      unaryIterSome_tCount q y leaf hleaf_t read rest ancs hlen a 0 s hle h
  have hR : ∀ h1, ((Straight.gate (.literal (.X a))
      (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega))).instantiate read h1).tCount ≤
      4 * (2 ^ rest.length - 1) := fun h1 => by
    simpa [Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost] using
      unaryIterSome_tCount q y leaf hleaf_t read rest ancs hlen a (2 ^ rest.length) _ (by omega) h1
  have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
  exact (straight_append_tCount_le _ _ read h _ _ hL hR).trans (by rw [pow_succ']; omega)

theorem unaryIterSome_slots {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) (B : Nat)
    (hleaf_s : ∀ cur hle c idx, (leaf cur hle c idx).gateSlots ≤ B) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (base s : Nat) (hle : s0 ≤ s),
      (unaryIterSome q y leaf c addrs ancs base s hle).gateSlots ≤
        2 ^ addrs.length * B + 100 * (2 ^ addrs.length - 1) := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; simpa using hleaf_s s hle c base
  | cons a rest ih =>
    intro ancs hlen c base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
      have hs1 : (Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).gateSlots ≤ 85 := by
        have := andFwd_slots (n := n) (s := s) q y c a t; simp only [Straight.gateSlots]; omega
      have hs2 := ih ancs' hlen' t base (s + 1) (by omega)
      have hs3 : (Straight.gate (.literal (.X a)) (.gate (.literal (.CX c t))
          (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)))).gateSlots ≤
          2 + (2 ^ rest.length * B + 100 * (2 ^ rest.length - 1)) := by
        have := ih ancs' hlen' t (base + 2 ^ rest.length) (s + 1 + 2 * (2 ^ rest.length - 1)) (by omega)
        simp only [Straight.gateSlots]; omega
      have hs4 := andUncomp_slots (n := n) (s := s + 1 + 2 * (2 ^ rest.length - 1) + 2 * (2 ^ rest.length - 1)) c a t
      have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, pow_succ', Nat.mul_assoc]
      have hmul : 2 * 2 ^ rest.length * B = 2 ^ rest.length * B + 2 ^ rest.length * B := by ring
      omega

theorem unaryIterRoot_slots {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur) (B : Nat)
    (hleaf_s : ∀ cur hle c idx, (leaf cur hle c idx).gateSlots ≤ B)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (s : Nat) (hle : s0 ≤ s) :
    (unaryIterRoot q y leaf a rest ancs s hle).gateSlots ≤
      2 ^ (rest.length + 1) * B + 100 * (2 ^ (rest.length + 1) - 1) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast, straight_append_gateSlots]
  have h1 := unaryIterSome_slots q y leaf B hleaf_s rest ancs hlen a 0 s hle
  have h2 := unaryIterSome_slots q y leaf B hleaf_s rest ancs hlen a (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)
  have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
  simp only [Straight.gateSlots, pow_succ']
  have hmul : 2 * 2 ^ rest.length * B = 2 ^ rest.length * B + 2 ^ rest.length * B := by ring
  omega

theorem unaryIterSome_removed {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_r : ∀ cur hle c idx, removed 21 (leaf cur hle c idx) = 0) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (base s : Nat) (hle : s0 ≤ s),
      removed 21 (unaryIterSome q y leaf c addrs ancs base s hle) = 0 := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; exact hleaf_r s hle c base
  | cons a rest ih =>
    intro ancs hlen c base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast, straight_append_removed, straight_append_removed, straight_append_removed]
      simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add,
        andFwd_removed, andUncomp_removed, ih ancs' hlen']

theorem unaryIterRoot_removed {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_r : ∀ cur hle c idx, removed 21 (leaf cur hle c idx) = 0)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (s : Nat) (hle : s0 ≤ s) :
    removed 21 (unaryIterRoot q y leaf a rest ancs s hle) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast, straight_append_removed]
  simp only [removed, largePhase, Bool.toNat_false, Nat.zero_add,
    unaryIterSome_removed q y leaf hleaf_r rest ancs hlen]

theorem unaryIterSome_wf {n s0 : Nat} (q y : Wire) (Cset : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_wf : ∀ cur hle c idx, c ∈ Cset → (leaf cur hle c idx).WellFormed) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (hc : c ∈ Cset) (hancC : ancs ⊆ Cset)
      (hnd : (q :: y :: c :: (addrs ++ ancs)).Nodup)
      (base s : Nat) (hle : s0 ≤ s),
      (unaryIterSome q y leaf c addrs ancs base s hle).WellFormed := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c hc _ _ base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; exact hleaf_wf s hle c base hc
  | cons a rest ih =>
    intro ancs hlen c hc hancC hnd base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast]
      have hcnt := List.nodup_iff_count.mp hnd
      have h5 : ([q, y, c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have h3 : ([c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hsub : (q :: y :: t :: (rest ++ ancs')).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hct : c ≠ t := by
        intro he; subst he; have hu := hcnt c
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have htC : t ∈ Cset := hancC List.mem_cons_self
      have hancC' : ancs' ⊆ Cset := fun u hu => hancC (List.mem_cons_of_mem _ hu)
      exact straight_append_wf (straight_append_wf (straight_append_wf
        ⟨trivial, andFwd_wf q y c a t h5⟩
        (ih ancs' hlen' t htC hancC' hsub base (s + 1) (by omega)))
        ⟨trivial, ⟨hct, ih ancs' hlen' t htC hancC' hsub (base + 2 ^ rest.length) _ (by omega)⟩⟩)
        (andUncomp_wf c a t h3)

theorem unaryIterRoot_wf {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (hleaf_wf : ∀ cur hle c idx, c ∈ a :: ancs → (leaf cur hle c idx).WellFormed)
    (hnd : (q :: y :: a :: (rest ++ ancs)).Nodup) (s : Nat) (hle : s0 ≤ s) :
    (unaryIterRoot q y leaf a rest ancs s hle).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast]
  have hancC : ancs ⊆ a :: ancs := fun u hu => List.mem_cons_of_mem _ hu
  exact straight_append_wf
    ⟨trivial, unaryIterSome_wf q y (a :: ancs) leaf hleaf_wf rest ancs hlen a List.mem_cons_self hancC hnd 0 s hle⟩
    ⟨trivial, unaryIterSome_wf q y (a :: ancs) leaf hleaf_wf rest ancs hlen a List.mem_cons_self hancC hnd (2 ^ rest.length) _ (by omega)⟩

theorem unaryIterSome_wires {n s0 : Nat} (q y : Wire) (S : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_w : ∀ cur hle c idx, c ∈ S → ChallengeMigration.straightWires (leaf cur hle c idx) ⊆ S)
    (hq : q ∈ S) (hy : y ∈ S) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (hc : c ∈ S) (ha : addrs ⊆ S) (hanc : ancs ⊆ S)
      (base s : Nat) (hle : s0 ≤ s),
      ChallengeMigration.straightWires (unaryIterSome q y leaf c addrs ancs base s hle) ⊆ S := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c hc _ _ base s hle
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      intro e1 e2 heq p; subst heq; rfl
    rw [unaryIterSome, hcast]; exact hleaf_w s hle c base hc
  | cons a rest ih =>
    intro ancs hlen c hc ha hanc base s hle
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have ha0 : a ∈ S := ha List.mem_cons_self
      have hrest : rest ⊆ S := fun u hu => ha (List.mem_cons_of_mem _ hu)
      have ht0 : t ∈ S := hanc List.mem_cons_self
      have hanc' : ancs' ⊆ S := fun u hu => hanc (List.mem_cons_of_mem _ hu)
      have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
          ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
        intro e1 e2 heq p; subst heq; rfl
      rw [unaryIterSome, hcast]
      intro u hu
      rw [straightWires_append, List.mem_append] at hu
      rcases hu with hu | hu
      · rw [straightWires_append, List.mem_append] at hu
        rcases hu with hu | hu
        · rw [straightWires_append, List.mem_append] at hu
          rcases hu with hu | hu
          · simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.singleton_append,
              List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ha0
            · have hm := andFwd_wires q y c a t hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption
          · exact ih ancs' hlen' t ht0 hrest hanc' base (s + 1) (by omega) hu
        · simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.singleton_append,
            List.cons_append, List.nil_append, List.mem_cons] at hu
          rcases hu with rfl | rfl | rfl | hu
          · exact ha0
          · exact hc
          · exact ht0
          · exact ih ancs' hlen' t ht0 hrest hanc' (base + 2 ^ rest.length) _ (by omega) hu
      · have hm := andUncomp_wires c a t hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> assumption

theorem unaryIterRoot_wires {n s0 : Nat} (q y : Wire) (S : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (hleaf_w : ∀ cur hle c idx, c ∈ S → ChallengeMigration.straightWires (leaf cur hle c idx) ⊆ S)
    (hq : q ∈ S) (hy : y ∈ S)
    (a : Wire) (ha : a ∈ S) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (hrest : rest ⊆ S) (hanc : ancs ⊆ S) (s : Nat) (hle : s0 ≤ s) :
    ChallengeMigration.straightWires (unaryIterRoot q y leaf a rest ancs s hle) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [unaryIterRoot, hcast]
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu <;>
  · simp only [ChallengeMigration.straightWires, templateGateWires, gateWires, List.singleton_append,
      List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact ha
    · exact unaryIterSome_wires q y S leaf hleaf_w hq hy rest ancs hlen a ha hrest hanc _ _ _ hu

/-- Exact simulation of `unaryIterSome`: whenever `leaf` acts as `Id` on `st ctrl = false`
    and applies `(leafF idx, leafPh idx)` (preserving `q, y, addrs, ancs` and `c`) when `st ctrl = true`,
    `unaryIterSome` applies `(leafF (base + msbVal addrs st), leafPh (base + msbVal addrs st))` iff `st c = true`! -/
theorem unaryIterSome_sim {n s0 : Nat} (q y : Wire) (Cset : List Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (read : ConstantBit n → Bool) (h0 : Fin s0 → Bool)
    (leafF : Nat → BasisState → BasisState)
    (leafPh : Nat → BasisState → Bool)
    (hleaf_sim : ∀ (cur : Nat) (hle : s0 ≤ cur) (c : Wire) (hc : c ∈ Cset) (idx : Nat) (h : Fin cur → Bool),
      (∀ i : Fin s0, h (Fin.castLE hle i) = h0 i) →
      CatHistSim y read (leaf cur hle c idx) h
        (fun h' => h' = h) (fun _ _ => True)
        (fun _ st => if st c then leafF idx st else st)
        (fun _ st => if st c then leafPh idx st else false))
    (hleaf_pres : ∀ (idx : Nat) (st : BasisState) (u : Wire),
      u ∈ [q, y] → leafF idx st u = st u) :
    ∀ (addrs ancs : List Wire) (hlen : ancs.length = addrs.length)
      (c : Wire) (hc : c ∈ Cset) (hancC : ancs ⊆ Cset)
      (hnd : (q :: y :: c :: (addrs ++ ancs)).Nodup)
      (hleaf_away : ∀ idx st u, u ∈ c :: (addrs ++ ancs) → leafF idx st u = st u)
      (hleaf_comm : ∀ idx st w v, w ∈ c :: (addrs ++ ancs) →
        leafF idx (st[w ↦ v]) = (leafF idx st)[w ↦ v] ∧ leafPh idx (st[w ↦ v]) = leafPh idx st)
      (base s : Nat) (hle : s0 ≤ s) (h : Fin s → Bool)
      (hh0 : ∀ i : Fin s0, h (Fin.castLE hle i) = h0 i),
      CatHistSim y read (unaryIterSome q y leaf c addrs ancs base s hle) h
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
        (fun _ st => if st c then leafF (base + msbVal addrs st) st else st)
        (fun _ st => if st c then leafPh (base + msbVal addrs st) st else false) := by
  intro addrs
  induction addrs with
  | nil =>
    intro ancs _ c hc _ _ _ _ base s hle h hh0
    refine (CatHistSim.castEnd (by simp) (hleaf_sim s hle c hc base h hh0)).weaken
      (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun h' st _ _ _ => by simp [msbVal])
  | cons a rest ih =>
    intro ancs hlen c hc hancC hnd haway hcomm base s hle h hh0
    cases ancs with
    | nil => simp at hlen
    | cons t ancs' =>
      have hlen' : ancs'.length = rest.length := by simpa using hlen
      have htC : t ∈ Cset := hancC List.mem_cons_self
      have hancC' : ancs' ⊆ Cset := fun u hu => hancC (List.mem_cons_of_mem _ hu)
      have hcnt := List.nodup_iff_count.mp hnd
      have h5 : ([q, y, c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have h4 : ([y, c, a, t] : List Wire).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hsub : (q :: y :: t :: (rest ++ ancs')).Nodup := by
        apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
        simp only [List.count_cons, List.count_append, List.count_nil] at hu ⊢; omega
      have hne_pair : ∀ u v : Wire, u ∈ [q, y, c, a, t] → v ∈ [q, y, c, a, t] → u ≠ v → u ≠ v :=
        fun _ _ _ _ h => h
      have hay : y ≠ a := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hcy : y ≠ c := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hty : y ≠ t := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hca : c ≠ a := by intro e; subst e; have hu := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hct : c ≠ t := by intro e; subst e; have hu := hcnt c; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hat : a ≠ t := by intro e; subst e; have hu := hcnt a; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hqa : q ≠ a := by intro e; subst e; have hu := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hqt : q ≠ t := by intro e; subst e; have hu := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hmem_sub : ∀ u ∈ t :: (rest ++ ancs'), u ∈ c :: ((a :: rest) ++ (t :: ancs')) := by
        intro u hu; simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto
      have haway' : ∀ idx st u, u ∈ t :: (rest ++ ancs') → leafF idx st u = st u :=
        fun idx st u hu => haway idx st u (hmem_sub u hu)
      have hcomm' : ∀ idx st w v, w ∈ t :: (rest ++ ancs') →
          leafF idx (st[w ↦ v]) = (leafF idx st)[w ↦ v] ∧ leafPh idx (st[w ↦ v]) = leafPh idx st :=
        fun idx st w v hw => hcomm idx st w v (hmem_sub w hw)
      have hrest_not_a : a ∉ rest := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hrest_not_t : t ∉ rest := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt t
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hanc_not_a : a ∉ ancs' := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      have hanc_not_t : t ∉ ancs' := by
        intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt t
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
      -- Step 1: `X a ; andFwd q y c a t`
      have hp1 : CatHistSim y read
          (.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)) h
          (fun _ => True)
          (fun _ st => st q = false ∧ st y = false ∧ st t = false)
          (fun _ st => (st[a ↦ !st a])[t ↦ (st c && !st a)]) (fun _ _ => false) := by
        have hstep : Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t) =
            (Straight.gate (.literal (.X a)) .done).append (andFwd q y c a t) := rfl
        rw [hstep]
        refine CatHistSim.seq
          (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h
            (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
            (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
          (fun h1 _ _ => andFwd_sim q y c a t h5 read h1)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ st _ _ _ ⟨hq0, hy0, ht0⟩ => ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], by simp [upd, hat.symm, ht0]⟩)
          (fun _ _ st _ _ _ _ _ => by simp [upd, hca])
      -- Step 2: first recursive `unaryIterSome` on `(t, rest, ancs', base)`
      let d := 2 * (2 ^ rest.length - 1)
      let f1 (st : BasisState) : BasisState := (st[a ↦ !st a])[t ↦ (st c && !st a)]
      let f2 (st : BasisState) : BasisState :=
        if st c && !st a then leafF (base + msbVal rest st) (f1 st) else f1 st
      let ph2 (st : BasisState) : Bool :=
        if st c && !st a then leafPh (base + msbVal rest st) (f1 st) else false
      have hp12 : CatHistSim y read
          ((Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).append
            (unaryIterSome q y leaf t rest ancs' base (s + 1) (by omega))) h
          (fun _ => True)
          (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ t :: ancs', st w = false)
          (fun _ st => f2 st) (fun _ st => ph2 st) := by
        refine CatHistSim.seq hp1
          (fun h1 hpr1 _ => ih ancs' hlen' t htC hancC' hsub haway' hcomm' base (s + 1) (by omega) h1
            (fun i => by
              have hcast := hpr1 (Fin.castLE hle i)
              rw [← hh0 i, ← hcast]; exact congrArg h1 (Fin.ext rfl)))
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ st _ _ ⟨hq0, hy0, hanc0⟩ => ⟨hq0, hy0, hanc0 t List.mem_cons_self⟩)
          (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ => by
            refine ⟨by simp [upd, hqt, hqa, hq0], by simp [upd, hty, hay, hy0], fun w hw => ?_⟩
            have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
            have hwt : w ≠ t := fun e => hanc_not_t (e ▸ hw)
            simp [upd, hwa, hwt, hanc0 w (List.mem_cons_of_mem _ hw)])
          (fun _ _ st _ _ _ _ _ => by
            have hft : f1 st t = (st c && !st a) := by simp [f1]
            have hmv : msbVal rest (f1 st) = msbVal rest st := by
              apply msbVal_congr; intro w hw
              have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw)
              have hwt : w ≠ t := fun e => hrest_not_t (e ▸ hw)
              simp [f1, upd, hwa, hwt]
            change (if (f1 st) t = true then leafF (base + msbVal rest (f1 st)) (f1 st) else f1 st) = f2 st ∧
              (false ^^ (if (f1 st) t = true then leafPh (base + msbVal rest (f1 st)) (f1 st) else false)) = ph2 st
            rw [hft, hmv]; exact ⟨rfl, Bool.false_xor _⟩)
      -- Step 3: `X a ; CX c t ; unaryIterSome ... (base + 2^rest.length)`
      have hp3_fn : ∀ (h2 : Fin (s + 1 + d) → Bool),
          (∀ i : Fin s0, h2 (Fin.castLE (by omega) i) = h0 i) →
          CatHistSim y read
            (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega)))) h2
            (fun _ => True)
            (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs', st w = false)
            (fun _ st =>
              let st' := (st[a ↦ !st a])[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafF (base + 2 ^ rest.length + msbVal rest st) st' else st')
            (fun _ st =>
              let st' := (st[a ↦ !st a])[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafPh (base + 2 ^ rest.length + msbVal rest st) st' else false) := by
        intro h2 hh2
        have hstep1 : Straight.gate (.literal (.X a)) (.gate (.literal (.CX c t))
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))) =
            (Straight.gate (.literal (.X a)) .done).append
              ((Straight.gate (.literal (.CX c t)) .done).append
                (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))) := rfl
        rw [hstep1]
        have hp3b : CatHistSim y read
            ((Straight.gate (.literal (.CX c t)) .done).append
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))) h2
            (fun _ => True)
            (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs', st w = false)
            (fun _ st =>
              let st' := st[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafF (base + 2 ^ rest.length + msbVal rest st) st' else st')
            (fun _ st =>
              let st' := st[t ↦ (if st c then !st t else st t)]
              if (if st c then !st t else st t) then leafPh (base + 2 ^ rest.length + msbVal rest st) st' else false) := by
          refine CatHistSim.seq
            (CatHistSim.ofLitGate y (.CX c t) (by simp [gateWires, hcy, hty]) read h2
              (fun st => st[t ↦ (if st c then !st t else st t)]) (fun _ => false) (fun _ => True)
              (fun st _ => by
                simp only [applyGate_CX_ket, Bool.false_eq_true, ↓reduceIte, one_smul]
                cases hc : st c <;> simp [hc]))
            (fun h3 hpr3 _ => ih ancs' hlen' t htC hancC' hsub haway' hcomm' (base + 2 ^ rest.length) (s + 1 + d) (by omega) h3
              (fun i => by
                have hcast := hpr3 (Fin.castLE (show s0 ≤ s + 1 + d by omega) i)
                rw [← hh2 i, ← hcast]; exact congrArg h3 (Fin.ext rfl)))
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ => trivial)
            (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
              ⟨by simp [upd, hqt, hq0], by simp [upd, hty, hy0], fun w hw => by
                have hwt : w ≠ t := fun e => hanc_not_t (e ▸ hw)
                simp [upd, hwt, hanc0 w hw]⟩)
            (fun _ _ st _ _ _ _ _ => by
              have hmv : msbVal rest (st[t ↦ (if st c then !st t else st t)]) = msbVal rest st := by
                apply msbVal_congr; intro w hw
                have hwt : w ≠ t := fun e => hrest_not_t (e ▸ hw)
                simp [upd, hwt]
              simp only [upd, Function.update_self, hmv, Bool.false_xor]
              exact ⟨rfl, rfl⟩)
        refine CatHistSim.seq
          (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h2
            (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
            (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
          (fun h3 hpr3 h3eq => h3eq ▸ hp3b)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
            ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
              have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
              simp [upd, hwa, hanc0 w hw]⟩)
          (fun _ _ st _ _ _ _ _ => by
            have hmv : msbVal rest (st[a ↦ !st a]) = msbVal rest st := by
              apply msbVal_congr; intro w hw
              have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw)
              simp [upd, hwa]
            have hc' : (st[a ↦ !st a]) c = st c := by simp [upd, hca]
            have ht' : (st[a ↦ !st a]) t = st t := by simp [upd, hat.symm]
            dsimp only
            rw [hc', ht', hmv, Bool.false_xor]
            exact ⟨rfl, rfl⟩)
      -- Combine Steps 1-2 with Step 3 and Step 4 (`andUncomp c a t`)!
      have hp123 : CatHistSim y read
          (((Straight.gate (.literal (.X a)) (andFwd (n := n) (s := s) q y c a t)).append
            (unaryIterSome q y leaf t rest ancs' base (s + 1) (by omega))).append
            (.gate (.literal (.X a)) (.gate (.literal (.CX c t))
              (unaryIterSome q y leaf t rest ancs' (base + 2 ^ rest.length) (s + 1 + d) (by omega))))) h
          (fun _ => True)
          (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ t :: ancs', st w = false)
          (fun _ st => (if st c then leafF (base + msbVal (a :: rest) st) st else st)[t ↦ (st c && st a)])
          (fun _ st => if st c then leafPh (base + msbVal (a :: rest) st) st else false) := by
        refine CatHistSim.seq hp12
          (fun h2 hpr2 _ => hp3_fn h2 (fun i => by
            have hcast := hpr2 (Fin.castLE hle i)
            rw [← hh0 i, ← hcast]; exact congrArg h2 (Fin.ext rfl)))
          (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ hv => hv)
          (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ => by
            have hf1q : f1 st q = false := by simp [f1, upd, hqt, hqa, hq0]
            have hf1y : f1 st y = false := by simp [f1, upd, hty, hay, hy0]
            have hf1a : ∀ w ∈ ancs', f1 st w = false := fun w hw => by
              have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
              have hwt : w ≠ t := fun e => hanc_not_t (e ▸ hw)
              simp [f1, upd, hwa, hwt, hanc0 w (List.mem_cons_of_mem _ hw)]
            dsimp only [f2]
            split_ifs
            · refine ⟨(hleaf_pres _ _ q (by simp)).trans hf1q, (hleaf_pres _ _ y (by simp)).trans hf1y,
                fun w hw => (haway' _ _ w (by simp [hw])).trans (hf1a w hw)⟩
            · exact ⟨hf1q, hf1y, hf1a⟩)
          (fun _ _ st _ _ _ _ ⟨_, _, hanc0⟩ => by
            have hcomm_a := fun idx s0 v => hcomm idx s0 a v (by simp)
            have hcomm_t := fun idx s0 v => hcomm idx s0 t v (by simp)
            have h_st_t : st t = false := hanc0 t List.mem_cons_self
            cases hc : st c with
            | false =>
              have h1 : f2 st = st[a ↦ !st a][t ↦ false] := by simp [f2, f1, hc]
              have h2 : (f2 st) c = false := by simp [h1, upd, hca, hct, hc]
              have h3 : (f2 st) t = false := by simp [h1]
              have hrest_eq : (f2 st)[a ↦ !(f2 st) a][t ↦ false] = st[t ↦ false] := by
                funext u; by_cases hut : u = t
                · rw [hut]; simp
                · by_cases hua : u = a
                  · rw [hua]; simp [h1, upd, hat]
                  · simp [h1, upd, hut, hua]
              dsimp only
              simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, ph2, hc, Bool.false_and, Bool.false_xor]
              exact ⟨hrest_eq, trivial⟩
            | true =>
              cases ha : st a with
              | false =>
                have hmv1 : msbVal (a :: rest) st = msbVal rest st := by simp [msbVal, ha]
                have hf1_simp : f1 st = (st[a ↦ true])[t ↦ true] := by simp [f1, hc, ha]
                have hf2_eq : f2 st = leafF (base + msbVal rest st) ((st[a ↦ true])[t ↦ true]) := by
                  simp [f2, hc, ha, hf1_simp]
                have hph2_eq : ph2 st = leafPh (base + msbVal rest st) ((st[a ↦ true])[t ↦ true]) := by
                  simp [ph2, hc, ha, hf1_simp]
                have hf2_comm : f2 st = ((leafF (base + msbVal rest st) st)[a ↦ true])[t ↦ true] := by
                  rw [hf2_eq, (hcomm_t _ _ true).1, (hcomm_a _ _ true).1]
                have hph2_comm : ph2 st = leafPh (base + msbVal rest st) st := by
                  rw [hph2_eq, (hcomm_t _ _ true).2, (hcomm_a _ _ true).2]
                have hf2c : (f2 st) c = true := by
                  rw [hf2_comm]; simp [upd, hct, hca, haway _ st c (by simp), hc]
                have hf2t : (f2 st) t = true := by rw [hf2_comm]; simp
                dsimp only
                simp only [hf2c, hf2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hc, ha, Bool.and_false, hmv1, hph2_comm, Bool.xor_false]
                refine ⟨?_, trivial⟩
                funext u; by_cases hut : u = t
                · rw [hut]; simp
                · by_cases hua : u = a
                  · rw [hua]; simp [hf2_comm, upd, hat, haway _ st a (by simp), ha]
                  · simp [hf2_comm, upd, hut, hua]
              | true =>
                have hmv1 : msbVal (a :: rest) st = 2 ^ rest.length + msbVal rest st := by simp [msbVal, ha]
                have hf2_eq : f2 st = (st[a ↦ false])[t ↦ false] := by simp [f2, f1, hc, ha]
                have hph2_eq : ph2 st = false := by simp [ph2, hc, ha]
                have hf2c : (f2 st) c = true := by rw [hf2_eq]; simp [upd, hct, hca, hc]
                have hf2t : (f2 st) t = false := by rw [hf2_eq]; simp
                have hmv2 : msbVal rest (f2 st) = msbVal rest st := by
                  apply msbVal_congr; intro w hw
                  have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw)
                  have hwt : w ≠ t := fun e => hrest_not_t (e ▸ hw)
                  rw [hf2_eq]; simp [upd, hwa, hwt]
                have hst' : (f2 st)[a ↦ !(f2 st) a][t ↦ true] = st[t ↦ true] := by
                  funext u; by_cases hut : u = t
                  · rw [hut]; simp
                  · by_cases hua : u = a
                    · rw [hua]; simp [hf2_eq, upd, hat, ha]
                    · simp [hf2_eq, upd, hut, hua]
                dsimp only
                simp only [hf2c, hf2t, Bool.not_false, ↓reduceIte, hst', hmv2, hph2_eq,
                  Bool.false_xor, hc, ha, Bool.and_self, hmv1, Nat.add_assoc]
                exact ⟨(hcomm_t _ st true).1, (hcomm_t _ st true).2⟩)
      -- Step 4: `andUncomp c a t` erases `t = st c && st a` back to `false`!
      rw [unaryIterSome]
      refine (CatHistSim.castEnd _ (CatHistSim.seq hp123
        (fun h3 _ _ => andUncomp_sim y c a t h4 read h3)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ _ => by
          have hc' : (if st c then leafF (base + msbVal (a :: rest) st) st else st) c = st c := by
            split_ifs <;> simp [haway _ st c (by simp)]
          have ha' : (if st c then leafF (base + msbVal (a :: rest) st) st else st) a = st a := by
            split_ifs <;> simp [haway _ st a (by simp)]
          simp [upd, hct, hat, hc', ha'])
        (fun _ _ st _ _ _ _ ⟨_, _, hanc0⟩ => by
          have hst_t : st t = false := hanc0 t List.mem_cons_self
          have hupd : ((if st c then leafF (base + msbVal (a :: rest) st) st else st)[t ↦ (st c && st a)])[t ↦ false] =
              (if st c then leafF (base + msbVal (a :: rest) st) st else st) := by
            funext u; by_cases hut : u = t
            · rw [hut]
              simp only [upd, Function.update_self]
              split_ifs
              · exact ((haway _ st t (by simp)).trans hst_t).symm
              · exact hst_t.symm
            · simp [upd, hut]
          exact ⟨hupd, Bool.xor_false _⟩))).weaken
        (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Exact simulation of `unaryIterRoot`: applies `(leafF (msbVal (a :: rest) st), leafPh (msbVal (a :: rest) st))`! -/
theorem unaryIterRoot_sim {n s0 : Nat} (q y : Wire)
    (leaf : (cur : Nat) → (s0 ≤ cur) → Wire → Nat → Straight n cur cur)
    (read : ConstantBit n → Bool) (h0 : Fin s0 → Bool)
    (leafF : Nat → BasisState → BasisState)
    (leafPh : Nat → BasisState → Bool)
    (a : Wire) (rest ancs : List Wire) (hlen : ancs.length = rest.length)
    (hleaf_sim : ∀ (cur : Nat) (hle : s0 ≤ cur) (c : Wire) (hc : c ∈ a :: ancs) (idx : Nat) (h : Fin cur → Bool),
      (∀ i : Fin s0, h (Fin.castLE hle i) = h0 i) →
      CatHistSim y read (leaf cur hle c idx) h
        (fun h' => h' = h) (fun _ _ => True)
        (fun _ st => if st c then leafF idx st else st)
        (fun _ st => if st c then leafPh idx st else false))
    (hleaf_pres : ∀ (idx : Nat) (st : BasisState) (u : Wire), u ∈ [q, y] → leafF idx st u = st u)
    (hnd : (q :: y :: a :: (rest ++ ancs)).Nodup)
    (hleaf_away : ∀ idx st u, u ∈ a :: (rest ++ ancs) → leafF idx st u = st u)
    (hleaf_comm : ∀ idx st w v, w ∈ a :: (rest ++ ancs) →
      leafF idx (st[w ↦ v]) = (leafF idx st)[w ↦ v] ∧ leafPh idx (st[w ↦ v]) = leafPh idx st)
    (s : Nat) (hle : s0 ≤ s) (h : Fin s → Bool)
    (hh0 : ∀ i : Fin s0, h (Fin.castLE hle i) = h0 i) :
    CatHistSim y read (unaryIterRoot q y leaf a rest ancs s hle) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => leafF (msbVal (a :: rest) st) st)
      (fun _ st => leafPh (msbVal (a :: rest) st) st) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hay : y ≠ a := by intro e; subst e; have hu := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hqa : q ≠ a := by intro e; subst e; have hu := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hrest_not_a : a ∉ rest := by
    intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hanc_not_a : a ∉ ancs := by
    intro hm; have h1 := List.count_pos_iff.mpr hm; have hu := hcnt a
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at hu; omega
  have hancC : ancs ⊆ a :: ancs := fun u hu => List.mem_cons_of_mem _ hu
  have hL : CatHistSim y read
      (.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => if !st a then (leafF (msbVal rest st) st)[a ↦ true] else st[a ↦ false])
      (fun _ st => if !st a then leafPh (msbVal rest st) st else false) := by
    have hstep : Straight.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle) =
        (Straight.gate (.literal (.X a)) .done).append (unaryIterSome q y leaf a rest ancs 0 s hle) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h
        (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
        (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
      (fun h1 _ h1eq => h1eq ▸ unaryIterSome_sim q y (a :: ancs) leaf read h0 leafF leafPh hleaf_sim hleaf_pres
        rest ancs hlen a List.mem_cons_self hancC hnd hleaf_away hleaf_comm 0 s hle h hh0)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
        ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
          have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
          simp [upd, hwa, hanc0 w hw]⟩)
      (fun _ _ st _ _ _ _ _ => by
        have hmv : msbVal rest (st[a ↦ !st a]) = msbVal rest st := by
          apply msbVal_congr; intro w hw; have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw); simp [upd, hwa]
        simp only [upd, Function.update_self, Nat.zero_add, hmv, Bool.false_xor]
        cases ha : st a
        · simp only [Bool.not_false, ↓reduceIte]
          exact hleaf_comm (msbVal rest st) st a true (by simp)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, trivial⟩)
  have hR_fn : ∀ (h1 : Fin (s + 2 * (2 ^ rest.length - 1)) → Bool),
      (∀ i : Fin s0, h1 (Fin.castLE (by omega) i) = h0 i) →
      CatHistSim y read
        (.gate (.literal (.X a))
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega))) h1
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
        (fun _ st => if !st a then leafF (2 ^ rest.length + msbVal rest st) (st[a ↦ true]) else st[a ↦ false])
        (fun _ st => if !st a then leafPh (2 ^ rest.length + msbVal rest st) (st[a ↦ true]) else false) := by
    intro h1 hh1
    have hstep : Straight.gate (.literal (.X a))
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)) =
        (Straight.gate (.literal (.X a)) .done).append
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)) := rfl
    rw [hstep]
    refine CatHistSim.seq
      (CatHistSim.ofLitGate y (.X a) (by simp [gateWires, hay]) read h1
        (fun st => st[a ↦ !st a]) (fun _ => false) (fun _ => True)
        (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul]))
      (fun h2 _ h2eq => h2eq ▸ unaryIterSome_sim q y (a :: ancs) leaf read h0 leafF leafPh hleaf_sim hleaf_pres
        rest ancs hlen a List.mem_cons_self hancC hnd hleaf_away hleaf_comm (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega) h1 hh1)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ =>
        ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
          have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
          simp [upd, hwa, hanc0 w hw]⟩)
      (fun _ _ st _ _ _ _ _ => by
        have hmv : msbVal rest (st[a ↦ !st a]) = msbVal rest st := by
          apply msbVal_congr; intro w hw; have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw); simp [upd, hwa]
        simp only [upd, Function.update_self, hmv, Bool.false_xor]
        cases ha : st a
        · simp only [Bool.not_false, ↓reduceIte]; exact ⟨trivial, trivial⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, trivial⟩)
  rw [unaryIterRoot]
  have hroot : CatHistSim y read
      ((Straight.gate (.literal (.X a)) (unaryIterSome q y leaf a rest ancs 0 s hle)).append
        (Straight.gate (.literal (.X a))
          (unaryIterSome q y leaf a rest ancs (2 ^ rest.length) (s + 2 * (2 ^ rest.length - 1)) (by omega)))) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => leafF (msbVal (a :: rest) st) st)
      (fun _ st => leafPh (msbVal (a :: rest) st) st) := CatHistSim.seq hL
    (fun h1 hpr1 _ => hR_fn h1 (fun i => by
      have hcast := hpr1 (Fin.castLE hle i)
      rw [← hh0 i, ← hcast]; exact congrArg h1 (Fin.ext rfl)))
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hv => hv)
    (fun _ _ st _ _ _ ⟨hq0, hy0, hanc0⟩ => by
      cases ha : st a <;> simp only [ha, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      · exact ⟨by simp [upd, hqa, hleaf_pres _ _ q (by simp), hq0],
          by simp [upd, hay, hleaf_pres _ _ y (by simp), hy0],
          fun w hw => by
            have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
            simp [upd, hwa, hleaf_away _ _ w (by simp [hw]), hanc0 w hw]⟩
      · exact ⟨by simp [upd, hqa, hq0], by simp [upd, hay, hy0], fun w hw => by
          have hwa : w ≠ a := fun e => hanc_not_a (e ▸ hw)
          simp [upd, hwa, hanc0 w hw]⟩)
    (fun _ _ st _ _ _ _ _ => by
      cases ha : st a with
      | false =>
        have hmv : msbVal (a :: rest) st = msbVal rest st := by simp [msbVal, ha]
        have hupd : ((leafF (msbVal rest st) st)[a ↦ true])[a ↦ false] = leafF (msbVal rest st) st := by
          funext u; by_cases hua : u = a
          · rw [hua]; simp [hleaf_away _ st a (by simp), ha]
          · simp [upd, hua]
        simp only [ha, Bool.not_false, ↓reduceIte, upd, Function.update_self, Bool.not_true,
          Bool.false_eq_true, Bool.xor_false, hmv]
        exact ⟨hupd, trivial⟩
      | true =>
        have hmv : msbVal (a :: rest) st = 2 ^ rest.length + msbVal rest st := by simp [msbVal, ha]
        have hmv_upd : msbVal rest (st[a ↦ false]) = msbVal rest st := by
          apply msbVal_congr; intro w hw; have hwa : w ≠ a := fun e => hrest_not_a (e ▸ hw); simp [upd, hwa]
        have hupd : (st[a ↦ false])[a ↦ true] = st := by
          funext u; by_cases hua : u = a
          · rw [hua]; simp [ha]
          · simp [upd, hua]
        simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, upd, Function.update_self,
          Bool.not_false, hupd, hmv_upd, Bool.false_xor, hmv]
        exact ⟨trivial, trivial⟩)
  exact (CatHistSim.castEnd _ hroot).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-! ## Section 3. Classical-Table QROM Load & Measured-X Clear (`clQromLoad`, `clQromClear`) -/

/-- Compute `cnt` classical dot-product parities `par[v] = clVecDot (tbl v) mask` for `v < cnt`.
    Uses `cnt * (2 * m + 1)` classical measurements (`0` T-model). -/
def clDotTableP {n m : Nat} (cl0 cl1 : Wire) :
    (cnt s : Nat) → (∀ v, v < cnt → ClVec m s) → ClVec m s → Straight n s (s + cnt * (2 * m + 1))
  | 0, s, _, _ => castStraight (by omega) (.done : Straight n s s)
  | cnt + 1, s, tbl, mask =>
    castStraight (by ring)
      ((clDotParityP cl0 cl1 m s (tbl 0 (Nat.zero_lt_succ cnt)) mask).append
        (clDotTableP cl0 cl1 cnt (s + 2 * m + 1)
          (fun v hv => castVec (by omega) (tbl (v + 1) (Nat.succ_lt_succ hv)))
          (castVec (by omega) mask)))

def clDotTableSlot (m cnt s : Nat) (v : Nat) (hv : v < cnt) : Fin (s + cnt * (2 * m + 1)) :=
  ⟨s + v * (2 * m + 1) + 2 * m, by
    have h1 : (v + 1) * (2 * m + 1) ≤ cnt * (2 * m + 1) := Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

theorem clDotTableP_spec {n m : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (cnt : Nat) :
    ∀ (s : Nat) (tbl : ∀ v, v < cnt → ClVec m s) (mask : ClVec m s),
      ClSpec cl0 cl1 (clDotTableP (n := n) (m := m) cl0 cl1 cnt s tbl mask)
        (fun h h' => ∀ v (hv : v < cnt), h' (clDotTableSlot m cnt s v hv) = clVecDot (tbl v hv) mask h) := by
  induction cnt with
  | zero =>
    intro s tbl mask
    exact (ClSpec.castEnd (by omega) (clNopP_spec cl0 cl1 s)).weaken (fun _ _ _ _ v hv => by omega)
  | succ cnt ih =>
    intro s tbl mask
    refine (ClSpec.seqCast (by ring)
      (clDotParityP_spec (n := n) cl0 cl1 hne m s (tbl 0 (Nat.zero_lt_succ cnt)) mask)
      (ih (s + 2 * m + 1)
        (fun v hv => castVec (by omega) (tbl (v + 1) (Nat.succ_lt_succ hv)))
        (castVec (by omega) mask))).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hd0, hrest⟩ v hv
    cases v with
    | zero =>
      have hcast_eq : h' (clDotTableSlot m (cnt + 1) s 0 hv) =
          h1 ⟨s + 2 * m, by omega⟩ := by
        have hp := hp12 ⟨s + 2 * m, by omega⟩
        rw [← hp]; apply congrArg h'; apply Fin.ext; simp [clDotTableSlot]
      rw [hcast_eq, hd0]
    | succ v' =>
      have hrv := hrest v' (Nat.lt_of_succ_lt_succ hv)
      dsimp only at hrv
      have hcast_eq : h' (clDotTableSlot m (cnt + 1) s (v' + 1) hv) =
          h' (Fin.cast (show s + 2 * m + 1 + cnt * (2 * m + 1) = s + (cnt + 1) * (2 * m + 1) by ring)
            (clDotTableSlot m cnt (s + 2 * m + 1) v' (Nat.lt_of_succ_lt_succ hv))) := by
        apply congrArg h'; apply Fin.ext; simp only [clDotTableSlot, Fin.val_cast]; ring
      rw [hcast_eq, hrv, clVecDot_castVec (show s ≤ s + 2 * m + 1 by omega) _ mask h h1 hp01]

/-- Classical-table QROM Load: given address bits `a :: rest` (MSB-first, `w = 1 + rest.length`)
    and classical table `tbl : ∀ v < 2^w, ClVec tmp.length s`, XORs `tbl[msbVal (a :: rest) st]`
    into `tmp`. Costs `2^w - 2` Toffolis and `w - 1` clean ancillas `ancs`. -/
def clQromLoad {n s : Nat} (q y : Wire) (a : Wire) (rest ancs tmp : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    Straight n s (s + 4 * (2 ^ rest.length - 1)) :=
  unaryIterRoot q y
    (fun cur hle ctrl idx =>
      if hidx : idx < 2 ^ (rest.length + 1) then
        clCXWord ctrl tmp (castVec hle (tbl idx hidx))
      else .done)
    a rest ancs s le_rfl

/-- Classical-table QROM Measured-X Clear: uncomputes `tmp = tbl[msbVal (a :: rest) st]` back
    to `|0⟩` with exact `+1` phase using `xMeasureReg tmp` + `clDotTableP` + `unaryIterRoot` (`Z`).
    Costs `2^w - 2` Toffolis and `w - 1` clean ancillas `ancs`. -/
def clQromClear {n s : Nat} (q y cl0 cl1 : Wire) (a : Wire) (rest ancs tmp : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    Straight n s (s + tmp.length + 2 ^ (rest.length + 1) * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)) :=
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ (rest.length + 1) * (2 * tmp.length + 1)
  let p1 : Straight n s s1 := xMeasureReg tmp s
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let p2 : Straight n s1 s2 :=
    clDotTableP cl0 cl1 (2 ^ (rest.length + 1)) s1
      (fun v hv => castVec (by omega) (tbl v hv)) mVec
  let p3 : Straight n s2 (s2 + 4 * (2 ^ rest.length - 1)) :=
    unaryIterRoot q y
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx)) ctrl
        else .done)
      a rest ancs s2 le_rfl
  (p1.append p2).append p3

theorem clQromLoad_tCount {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clQromLoad (n := n) q y a rest ancs tmp tbl).instantiate read h).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := by
  unfold clQromLoad
  apply unaryIterRoot_tCount q y _ (fun cur hle ctrl idx r hh => by
    split_ifs with hidx
    · exact clCXWord_tCount ctrl tmp _ r hh
    · rfl) a rest ancs hlen s le_rfl read h

theorem clQromClear_tCount {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl).instantiate read h).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := by
  unfold clQromClear
  have h1 : ((xMeasureReg (n := n) tmp s).instantiate read h).tCount ≤ 0 := by rw [xMeasureReg_tCount]
  have h2 : ∀ h1, ((clDotTableP (n := n) cl0 cl1 (2 ^ (rest.length + 1)) (s + tmp.length)
      (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).instantiate read h1).tCount ≤ 0 := by
    intro h1
    obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
      (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
      (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
    rw [hsd.t0]
  have h3 : ∀ h2, ((unaryIterRoot (n := n) q y
      (fun cur hle ctrl idx =>
        if hidx : idx < 2 ^ (rest.length + 1) then
          clZGate (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) (s + tmp.length) idx hidx)) ctrl
        else .done)
      a rest ancs _ le_rfl).instantiate read h2).tCount ≤ 4 * (2 ^ (rest.length + 1) - 2) := fun h2 =>
    unaryIterRoot_tCount q y _ (fun cur hle ctrl idx r hh => by
      split_ifs with hidx
      · exact clZGate_tCount _ ctrl r hh
      · rfl) a rest ancs hlen _ le_rfl read h2
  have h12 := straight_append_tCount_le _ _ read h 0 0 h1 h2
  exact (straight_append_tCount_le _ _ read h 0 _ h12 h3).trans (by omega)

theorem clQromLoad_sim {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clQromLoad (n := n) q y a rest ancs tmp tbl) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => xorWordBasis true tmp (tbl (msbVal (a :: rest) st) (by simpa using msbVal_lt (a :: rest) st)) h st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (q :: y :: a :: (rest ++ ancs)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: a :: (rest ++ ancs), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  let hleafF : Nat → BasisState → BasisState := fun idx st =>
    if hidx : idx < 2 ^ (rest.length + 1) then xorWordBasis true tmp (tbl idx hidx) h st else st
  have hcast_xor : ∀ (cur : Nat) (hle : s ≤ cur) (hcur : Fin cur → Bool)
      (hh0 : ∀ i : Fin s, hcur (Fin.castLE hle i) = h i)
      (cond : Bool) (ws : List Wire) (v : ClVec ws.length s) (st : BasisState),
      xorWordBasis cond ws (castVec hle v) hcur st = xorWordBasis cond ws v h st := by
    intro cur hle hcur hh0 cond ws
    induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro v st
      simp only [xorWordBasis, castVec, hh0 (v 0)]
      exact ih (fun i => v i.succ) _
  unfold clQromLoad
  refine (unaryIterRoot_sim q y _ read h hleafF (fun _ _ => false) a rest ancs hlen
    (fun cur hle ctrl hctrl idx hcur hh0 => by
      dsimp only; split_ifs with hidx
      · have hcy : y ≠ ctrl := by
          intro e; subst e; have h1 := List.count_pos_iff.mpr hctrl; have h3 := hcnt y
          simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h3; omega
        have hct : ctrl ∉ tmp := hnot_tmp ctrl (by simp only [List.mem_cons, List.mem_append] at hctrl ⊢; tauto)
        refine (clCXWord_sim y ctrl hcy tmp hy_not_tmp hct (castVec hle (tbl idx hidx)) read hcur).weaken
          (fun _ _ h => h) (fun _ _ _ _ => trivial) (fun h' st _ h'eq _ => ?_)
        rw [h'eq]
        refine ⟨?_, by simp⟩
        cases hc : st ctrl
        · simp [hc, xorWordBasis_false]
        · simp [hc, hleafF, hidx, hcast_xor cur hle hcur hh0 true tmp (tbl idx hidx) st]
      · exact (CatHistSim.ofDone y read hcur).weaken (fun _ _ h => h) (fun _ _ _ _ => trivial)
          (fun _ st _ _ _ => by simp [hleafF, hidx]))
    (fun idx st u hu => by
      dsimp only [hleafF]; split_ifs
      · exact xorWordBasis_outside true tmp _ h st u (hnot_tmp u (by simp at hu; rcases hu with rfl | rfl <;> simp))
      · rfl)
    hnd_sub
    (fun idx st u hu => by
      dsimp only [hleafF]; split_ifs
      · exact xorWordBasis_outside true tmp _ h st u (hnot_tmp u (by simp [hu]))
      · rfl)
    (fun idx st w v hw => by
      have hw_not : w ∉ tmp := hnot_tmp w (by simp [hw])
      refine ⟨?_, rfl⟩
      dsimp only [hleafF]; split_ifs with hidx
      · have hcomm_x : ∀ (ws : List Wire) (hw' : w ∉ ws) (vec : ClVec ws.length s) (s0 : BasisState),
            xorWordBasis true ws vec h (s0[w ↦ v]) = (xorWordBasis true ws vec h s0)[w ↦ v] := by
          intro ws; induction ws with
          | nil => intro _ _ _; rfl
          | cons x xs ihx =>
            intro hw' vec s0
            have hwx : w ≠ x := fun e => hw' (e ▸ List.mem_cons_self)
            have hwxs : w ∉ xs := fun hm => hw' (List.mem_cons_of_mem _ hm)
            simp only [xorWordBasis, Bool.true_and]
            cases h (vec 0) with
            | false => exact ihx hwxs _ s0
            | true =>
              have hsw : (s0[w ↦ v])[x ↦ !(s0[w ↦ v]) x] = (s0[x ↦ !s0 x])[w ↦ v] := by
                funext u; by_cases hux : u = x
                · rw [hux]; simp [upd, hwx.symm]
                · by_cases huw : u = w
                  · rw [huw]; simp [upd, hwx]
                  · simp [upd, hux, huw]
              rw [hsw]; exact ihx hwxs _ _
        exact hcomm_x tmp hw_not (tbl idx hidx) st
      · rfl)
    s le_rfl h (fun _ => rfl)).weaken
    (fun _ _ _ => trivial) (fun _ _ _ hv => hv)
    (fun _ st _ _ _ => by
      have hlt : msbVal (a :: rest) st < 2 ^ (rest.length + 1) := by simpa using msbVal_lt (a :: rest) st
      simp [hleafF, hlt])

theorem clQromLoad_wf {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromLoad (n := n) q y a rest ancs tmp tbl).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (q :: y :: a :: (rest ++ ancs)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  unfold clQromLoad
  refine unaryIterRoot_wf q y _ a rest ancs hlen (fun cur hle ctrl idx hctrl => ?_) hnd_sub s le_rfl
  dsimp only; split_ifs
  · apply clCXWord_wf
    intro hmt
    have h1 := List.count_pos_iff.mpr hctrl; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt ctrl
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  · trivial

theorem clQromLoad_slots {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromLoad (n := n) q y a rest ancs tmp tbl).gateSlots ≤
      2 ^ (rest.length + 1) * tmp.length + 100 * (2 ^ (rest.length + 1) - 1) := by
  unfold clQromLoad
  exact unaryIterRoot_slots q y _ tmp.length (fun cur hle ctrl idx => by
    split_ifs
    · exact le_of_eq (clCXWord_slots ctrl tmp _)
    · simp [Straight.gateSlots]) a rest ancs hlen s le_rfl

theorem clQromLoad_removed {n s : Nat} (q y a : Wire) (rest ancs tmp : List Wire)
    (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    removed 21 (clQromLoad (n := n) q y a rest ancs tmp tbl) = 0 := by
  unfold clQromLoad
  exact unaryIterRoot_removed q y _ (fun cur hle ctrl idx => by
    split_ifs
    · exact clCXWord_removed 21 ctrl tmp _
    · rfl) a rest ancs hlen s le_rfl

theorem clQromLoad_wires {n s : Nat} (q y a : Wire) (rest ancs tmp S : List Wire)
    (hlen : ancs.length = rest.length)
    (hq : q ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hrest : rest ⊆ S) (hanc : ancs ⊆ S) (htmp : tmp ⊆ S)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    ChallengeMigration.straightWires (clQromLoad (n := n) q y a rest ancs tmp tbl) ⊆ S := by
  unfold clQromLoad
  exact unaryIterRoot_wires q y S _ (fun cur hle ctrl idx hc => by
    split_ifs
    · exact (clCXWord_wires ctrl tmp _).trans (List.cons_subset.mpr ⟨hc, htmp⟩)
    · intro u hu; cases hu) hq hy a ha rest ancs hlen hrest hanc s le_rfl

theorem clQromClear_wf {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs)).Nodup)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl).WellFormed := by
  unfold clQromClear
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
  exact straight_append_wf (straight_append_wf (xMeasureReg_wf tmp s) hsd.wf)
    (unaryIterRoot_wf q y _ a rest ancs hlen (fun cur hle ctrl idx _ => by
      split_ifs <;> trivial) hnd _ le_rfl)

theorem clQromClear_slots {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl).gateSlots ≤
      6 * (2 ^ (rest.length + 1) * (2 * tmp.length + 1)) +
        3 * 2 ^ (rest.length + 1) + 100 * (2 ^ (rest.length + 1) - 1) := by
  unfold clQromClear
  rw [straight_append_gateSlots, straight_append_gateSlots, xMeasureReg_slots]
  have h2 := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).slots
  have h3 := unaryIterRoot_slots (n := n) q y
    (fun cur hle ctrl idx =>
      if hidx : idx < 2 ^ (rest.length + 1) then
        clZGate (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) (s + tmp.length) idx hidx)) ctrl
      else (.done : Straight n cur cur))
    3 (fun cur hle ctrl idx => by dsimp only; split_ifs <;> simp [clZGate, Straight.gateSlots])
    a rest ancs hlen _ le_rfl
  omega

theorem clQromClear_removed {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    removed 21 (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl) = 0 := by
  unfold clQromClear
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
  rw [straight_append_removed, straight_append_removed, xMeasureReg_removed, hsd.rem0,
    unaryIterRoot_removed q y _ (fun cur hle ctrl idx => by
      split_ifs
      · rfl
      · rfl) a rest ancs hlen _ le_rfl]

theorem clQromClear_wires {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp S : List Wire) (hlen : ancs.length = rest.length)
    (hq : q ∈ S) (hy : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S)
    (ha : a ∈ S) (hrest : rest ⊆ S) (hanc : ancs ⊆ S) (htmp : tmp ⊆ S)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    ChallengeMigration.straightWires (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl) ⊆ S := by
  unfold clQromClear
  obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1))
    (s + tmp.length) (fun v hv => castVec (by omega) (tbl v hv))
    (slotVec tmp.length s 0 1 (s + tmp.length) (fun i => by omega))).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact htmp (xMeasureReg_wires tmp s hu)
    · have hm := hsd.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> assumption
  · exact unaryIterRoot_wires q y S _ (fun cur hle ctrl idx hc => by
      split_ifs
      · intro w hw; simp [clZGate, ChallengeMigration.straightWires, gateWires] at hw; subst hw; exact hc
      · intro w hw; cases hw) hq hy a ha rest ancs hlen hrest hanc _ le_rfl hu

/-- Exact simulation of `clQromClear`: if `tmp` holds `tbl[msbVal (a :: rest) st]` under `h`,
    uncomputes `tmp` back to `|0⟩` with exact `+1` phase (`Phase = false`)! -/
theorem clQromClear_sim {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (hcl0y : cl0 ≠ y) (hcl1y : cl1 ≠ y)
    (rest ancs tmp : List Wire) (hlen : ancs.length = rest.length)
    (hnd : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup)
    (hcl0_not_tmp : cl0 ∉ tmp) (hcl1_not_tmp : cl1 ∉ tmp)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        (∀ w ∈ ancs, st w = false) ∧
        ∀ i : Fin tmp.length,
          st (tmp[i.val]) = h (tbl (msbVal (a :: rest) st) (by simpa using msbVal_lt (a :: rest) st) i))
      (fun _ st => zeroWires tmp st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_sub : (q :: y :: a :: (rest ++ ancs)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: a :: (rest ++ ancs), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ (rest.length + 1) * (2 * tmp.length + 1)
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  have hp12 : CatHistSim y read
      ((xMeasureReg (n := n) tmp s).append (clDotTableP cl0 cl1 (2 ^ (rest.length + 1)) s1 tbl1 mVec)) h
      (fun h2 =>
        ∀ v (hv : v < 2 ^ (rest.length + 1)),
          h2 (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 v hv) =
            clVecDot (castVec (by omega) (tbl v hv)) (castVec (by omega) mVec) h2)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => zeroWires tmp st)
      (fun h2 st => xMeasDot tmp s s2 (by omega) h2 st) := by
    refine CatHistSim.seq (xMeasureReg_sim y tmp hy_not_tmp read s h)
      (fun h1 _ _ => CatHistSim.ofClSpec hcl0y hcl1y
        (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s1 tbl1 mVec) read h1)
      (fun h1 h2 _ hpr2 _ hdot v hv => by
        rw [hdot v hv]
        exact (clVecDot_castVec (show s1 ≤ s2 by omega) (tbl1 v hv) mVec h1 h2 hpr2).symm)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hc0, hc1⟩ =>
        ⟨(zeroWires_outside tmp st cl0 hcl0_not_tmp).trans hc0,
         (zeroWires_outside tmp st cl1 hcl1_not_tmp).trans hc1⟩)
      (fun h1 h2 st _ hpr2 _ _ _ => by
        refine ⟨rfl, ?_⟩
        rw [Bool.xor_false]
        have heq_dot : ∀ (l : List Wire) (s0 e1 e2 : Nat) (h1e : s0 + l.length ≤ e1) (hle : e1 ≤ e2)
            (f1 : Fin e1 → Bool) (f2 : Fin e2 → Bool)
            (hpr : ∀ i : Fin e1, f2 (Fin.castLE hle i) = f1 i) (st0 : BasisState),
            xMeasDot l s0 e1 h1e f1 st0 = xMeasDot l s0 e2 (le_trans h1e hle) f2 st0 := by
          intro l; induction l with
          | nil => intro _ _ _ _ _ _ _ _ _; rfl
          | cons w ws ihw =>
            intro s0 e1 e2 h1e hle f1 f2 hpr st0
            simp only [xMeasDot]
            have h0 : f1 ⟨s0, by simp at h1e; omega⟩ = f2 ⟨s0, by simp at h1e; omega⟩ :=
              (hpr ⟨s0, by simp at h1e; omega⟩).symm
            rw [h0, ihw (s0 + 1) e1 e2 (by simp at h1e; omega) hle f1 f2 hpr (st0[w ↦ false])]
        exact heq_dot tmp s s1 s2 le_rfl (by omega) h1 h2 hpr2 st)
  unfold clQromClear
  refine CatHistSim.seq hp12
    (fun h2 hpr2 hdot =>
      unaryIterRoot_sim q y _ read h2 (fun _ st => st)
        (fun idx _ => if hidx : idx < 2 ^ (rest.length + 1) then
          h2 (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx) else false)
        a rest ancs hlen
        (fun cur hle ctrl hctrl idx hcur hh0 => by
          dsimp only; split_ifs with hidx
          · have hcy : y ≠ ctrl := by
              intro e; subst e; have h1 := List.count_pos_iff.mpr hctrl; have h3 := hcnt y
              simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h3; omega
            refine (clZGate_sim y (Fin.castLE hle (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx))
              ctrl hcy read hcur).weaken
              (fun _ _ h => h) (fun _ _ _ _ => trivial) (fun h' st _ h'eq _ => ?_)
            rw [h'eq]
            refine ⟨by split_ifs <;> rfl, ?_⟩
            rw [hh0]; cases st ctrl <;> cases h2 (clDotTableSlot tmp.length (2 ^ (rest.length + 1)) s1 idx hidx) <;> rfl
          · exact (CatHistSim.ofDone y read hcur).weaken (fun _ _ h => h) (fun _ _ _ _ => trivial)
              (fun _ st _ _ _ => by simp))
        (fun _ _ _ _ => rfl) hnd_sub (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
        s2 le_rfl h2 (fun _ => rfl))
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ st _ _ ⟨_, _, hc0, hc1, _, _⟩ => ⟨hc0, hc1⟩)
    (fun _ _ st _ _ _ ⟨hq0, hy0, _, _, hanc0, _⟩ =>
      ⟨(zeroWires_outside tmp st q (hnot_tmp q (by simp))).trans hq0,
       (zeroWires_outside tmp st y hy_not_tmp).trans hy0,
       fun w hw => (zeroWires_outside tmp st w (hnot_tmp w (by simp [hw]))).trans (hanc0 w hw)⟩)
    (fun h2 h3 st hpr12 _ hdot _ ⟨_, _, _, _, _, hmatch⟩ => by
      refine ⟨rfl, ?_⟩
      have hmv_eq : msbVal (a :: rest) (zeroWires tmp st) = msbVal (a :: rest) st :=
        msbVal_congr (a :: rest) _ st (fun w hw => zeroWires_outside tmp st w (hnot_tmp w (by
          simp only [List.mem_cons, List.mem_append] at hw ⊢; tauto)))
      have hlt : msbVal (a :: rest) st < 2 ^ (rest.length + 1) := by simpa using msbVal_lt (a :: rest) st
      dsimp only
      rw [hmv_eq, dif_pos hlt, hdot (msbVal (a :: rest) st) hlt]
      have hmatch2 : ∀ i : Fin tmp.length,
          st (tmp[i.val]) = h2 (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt) i) := fun i => by
        rw [hmatch i]; simp only [castVec]; exact (hpr12 (tbl (msbVal (a :: rest) st) hlt i)).symm
      have hxdot := xMeasDot_eq_clVecDot tmp htmp_nd s s2 (by omega)
        (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt)) h2 st hmatch2
      have hvec_eq : clVecDot (castVec (show s1 ≤ s2 by omega) (tbl1 (msbVal (a :: rest) st) hlt))
          (castVec (show s1 ≤ s2 by omega) mVec) h2 =
          clVecDot (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt))
            (slotVec tmp.length s 0 1 s2 (fun i => by omega)) h2 := by
        have hc : ∀ (m : Nat) (a1 a2 b1 b2 : ClVec m s2),
            (∀ i, a1 i = a2 i) → (∀ i, b1 i = b2 i) → clVecDot a1 b1 h2 = clVecDot a2 b2 h2 := by
          intro m; induction m with
          | zero => intro _ _ _ _ _ _; rfl
          | succ m ihm =>
            intro a1 a2 b1 b2 ha hb
            simp only [clVecDot, ha 0, hb 0]
            exact congrArg _ (ihm _ _ _ _ (fun i => ha i.succ) (fun i => hb i.succ))
        exact hc tmp.length _ _ _ _ (fun i => Fin.ext rfl) (fun i => Fin.ext rfl)
      have hvec_eq' : clVecDot (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt))
          (castVec (show s1 ≤ s2 by omega) mVec) h2 =
          clVecDot (castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt))
            (slotVec tmp.length s 0 1 s2 (fun i => by omega)) h2 := by
        exact (by
          have : castVec (show s1 ≤ s2 by omega) (tbl1 (msbVal (a :: rest) st) hlt) =
              castVec (show s ≤ s2 by omega) (tbl (msbVal (a :: rest) st) hlt) := rfl
          rw [← this]; exact hvec_eq)
      rw [hxdot, ← hvec_eq', Bool.xor_self])

attribute [local irreducible] clDotTableP clQromLoad clQromClear

end
end ShorECDLP.Entrant.YBlindingQrom
end MergePart_YBlindingQrom

section MergePart_YBlindingMulAdd
namespace ShorECDLP.Entrant.YBlindingMulAdd
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. `windowedModAdd` Normalization, Gate Slots, and Chunk Partition Helpers -/

theorem toffoliCount_normalizeProgram_le (P : ECDSAAdd.Program) :
    ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P) ≤ ECDSAAdd.toffoliCount P := by
  induction P with
  | nil => simp [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.toffoliCount]
  | cons i is ih =>
    cases i with
    | X t => simpa [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount] using ih
    | CX c t => simpa [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount] using ih
    | CCX a b t =>
      have hih : ECDSAAdd.toffoliCount (List.map ECDSAAdd.Baselines.normalizeInstr is) ≤ ECDSAAdd.toffoliCount is := ih
      simp only [ECDSAAdd.Baselines.normalizeProgram, List.map_cons, ECDSAAdd.Baselines.normalizeInstr]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte, ECDSAAdd.toffoliCount, List.countP_cons]; simp; omega
      · simp only [hab, ↓reduceIte, ECDSAAdd.toffoliCount, List.countP_cons]; simp; omega
    | measureX t c0 c1 =>
      simpa [ECDSAAdd.Baselines.normalizeProgram, ECDSAAdd.Baselines.normalizeInstr, ECDSAAdd.toffoliCount] using ih

theorem windowedModAdd_slots {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.Challenge.gateSlots (windowedModAdd fk fw tmp y carry cout cin zpad) ≤
      12 * 257 + 14 * fw + 12 * fk + 4 := by
  have h1 := ECDSAAdd.Baselines.addInPlace_gateSlots_le (tmp ++ [zpad]) (y ++ [cout]) carry cin
  have hm := ECDSAAdd.Baselines.maskedConstant_gateSlots_le cout ((carry.drop fw).take fw) cNat
  have h2 := ECDSAAdd.Baselines.addInPlace_gateSlots_le ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
  have h3 := ECDSAAdd.Baselines.compareLt_gateSlots_le none (y.drop (256 - fk)) (tmp.drop (256 - fk)) (carry.take fk) cin cout
  simp only [windowedModAdd, maskedAddConst, ECDSAAdd.Challenge.gateSlots_append]
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, htmp, hy, hcar] at h1 hm h2 h3
  omega

/-- Endpoint increment of compiling `windowedModAdd` with `CatProg.compileProg`. -/
def winAddMeas (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  ECDSAAdd.measurementCount (windowedModAdd fk fw tmp yReg carry cout cin zpad) +
    ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram (windowedModAdd fk fw tmp yReg carry cout cin zpad))

theorem winAddMeas_le {fk fw : Nat} (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    winAddMeas fk fw tmp yReg carry cout cin zpad ≤ 2 * (256 + (fw - 1) + fk) := by
  have hc := windowedModAdd_counts (fk := fk) (fw := fw) tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  have hle := toffoliCount_normalizeProgram_le (windowedModAdd fk fw tmp yReg carry cout cin zpad)
  unfold winAddMeas; omega

attribute [local irreducible] winAddMeas

/-- Compiled `windowedModAdd` wrapped as a `Straight n s (s + winAddMeas ...)`. -/
def winAddProg {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) : Straight n s (s + winAddMeas fk fw tmp yReg carry cout cin zpad) :=
  castStraight (by
    have hf := CatProg.compileProg_finish (n := n) (start := s) q y
      (windowedModAdd fk fw tmp yReg carry cout cin zpad)
    unfold winAddMeas; omega)
    (CatProg.compileProg (n := n) (start := s) q y
      (windowedModAdd fk fw tmp yReg carry cout cin zpad)).prog

theorem winAddProg_wf {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have hw := windowedModAdd_wires tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  refine CatProg.compileProg_wellFormed q y _ ?_ ?_ (fun e => h1.1 (by simp [e]))
    (windowedModAdd_physical tmp yReg carry cout cin zpad h2.2 hfw_hi hcar)
  · intro hm; have hmem := List.mem_toFinset.mp (hw hm); exact h1.1 (List.mem_cons_of_mem _ hmem)
  · intro hm; have hmem := List.mem_toFinset.mp (hw hm); exact h2.1 hmem

theorem winAddProg_tCount {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have h1 := CatProg.compileProg_tCount q y (windowedModAdd fk fw tmp yReg carry cout cin zpad) read h
  have h2 := toffoliCount_normalizeProgram_le (windowedModAdd fk fw tmp yReg carry cout cin zpad)
  have h3 := (windowedModAdd_counts tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar).1
  omega

theorem winAddProg_slots {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).gateSlots ≤
      12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have h1 := CatProg.compileProg_slots (n := n) (start := s) q y (windowedModAdd fk fw tmp yReg carry cout cin zpad)
  have h2 := windowedModAdd_slots tmp yReg carry cout cin zpad hfk hfw_hi htmp hy hcar
  have h3 := (windowedModAdd_counts (fk := fk) (fw := fw) tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar).1
  omega

theorem winAddProg_removed {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) :
    removed 21 (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]; exact CatProg.compileProg_removed18 q y _

theorem winAddProg_wires {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry S : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [winAddProg, hcast]
  have hw := windowedModAdd_wires tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  exact CatProg.compileProg_wires q y _ S (fun w hm => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp (hw hm)))) hq hyS

/-- Write an unsigned `Nat` value `val` into register `ws` on a basis state `st`. -/
def setRegVal (ws : List Wire) (val : Nat) (st : BasisState) : BasisState :=
  match ws with
  | [] => st
  | w :: ws => setRegVal ws (val / 2) (st[w ↦ decide (val % 2 = 1)])

theorem setRegVal_outside (ws : List Wire) (val : Nat) (st : BasisState) (u : Wire) (hu : u ∉ ws) :
    setRegVal ws val st u = st u := by
  induction ws generalizing val st with
  | nil => rfl
  | cons w ws ih =>
    have hne : u ≠ w := fun e => hu (e ▸ List.mem_cons_self)
    rw [setRegVal, ih _ _ (fun hm => hu (List.mem_cons_of_mem _ hm))]
    simp [upd, hne]

theorem setRegVal_regValue (ws : List Wire) (hnd : ws.Nodup) (val : Nat) (st : BasisState) :
    ECDSAAdd.regValue ws (setRegVal ws val st) = val % 2 ^ ws.length := by
  induction ws generalizing val st with
  | nil => simp [ECDSAAdd.regValue, Nat.mod_one]
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    rw [setRegVal, ecdsa_regValue_cons, setRegVal_outside ws _ _ w hw_not, ih hnd']
    simp only [upd, Function.update_self, List.length_cons, pow_succ']
    have hmod : val % (2 * 2 ^ ws.length) = val % 2 + 2 * ((val / 2) % 2 ^ ws.length) := by
      have h1 := Nat.div_add_mod val 2
      have h2 := Nat.div_add_mod (val / 2) (2 ^ ws.length)
      have hlt : val % 2 + 2 * ((val / 2) % 2 ^ ws.length) < 2 * 2 ^ ws.length := by
        have := Nat.mod_lt (val / 2) (Nat.two_pow_pos ws.length); omega
      have hdiv : val = (val % 2 + 2 * ((val / 2) % 2 ^ ws.length)) +
          2 * 2 ^ ws.length * ((val / 2) / 2 ^ ws.length) := by
        calc val = 2 * (val / 2) + val % 2 := h1.symm
          _ = 2 * (2 ^ ws.length * ((val / 2) / 2 ^ ws.length) + (val / 2) % 2 ^ ws.length) + val % 2 := by rw [h2]
          _ = (val % 2 + 2 * ((val / 2) % 2 ^ ws.length)) + 2 * 2 ^ ws.length * ((val / 2) / 2 ^ ws.length) := by ring
      conv_lhs => rw [hdiv]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    cases hpar : decide (val % 2 = 1) with
    | false => have : val % 2 = 0 := by simp at hpar; omega
               simp [this]
    | true => have : val % 2 = 1 := by simp at hpar; omega
              simp [this]

theorem setRegVal_eq_of_regValue (ws : List Wire) (hnd : ws.Nodup) (st1 st2 : BasisState)
    (hval : ECDSAAdd.regValue ws st1 = ECDSAAdd.regValue ws st2)
    (hout : ∀ u, u ∉ ws → st1 u = st2 u) : st1 = st2 := by
  induction ws generalizing st1 st2 with
  | nil => funext u; exact hout u (by simp)
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [ecdsa_regValue_cons] at hval
    have hw_eq : st1 w = st2 w := by
      cases h1 : st1 w <;> cases h2 : st2 w <;> simp [h1, h2] at hval <;> try rfl
      · omega
      · omega
    have htail : ECDSAAdd.regValue ws st1 = ECDSAAdd.regValue ws st2 := by
      rw [hw_eq] at hval; omega
    exact ih hnd' st1 st2 htail (fun u hu => by
      by_cases huw : u = w
      · rw [huw]; exact hw_eq
      · exact hout u (by simp [huw, hu]))

theorem setRegVal_of_basis (ws : List Wire) (hnd : ws.Nodup) (val : Nat) (hval_lt : val < 2 ^ ws.length)
    (st1 st2 : BasisState) (hrv : ECDSAAdd.regValue ws st2 = val)
    (hout : ∀ u, u ∉ ws → st2 u = st1 u) : st2 = setRegVal ws val st1 := by
  apply setRegVal_eq_of_regValue ws hnd
  · rw [hrv, setRegVal_regValue ws hnd, Nat.mod_eq_of_lt hval_lt]
  · intro u hu; rw [hout u hu, setRegVal_outside ws val st1 u hu]

theorem setRegVal_setRegVal (ws : List Wire) (hnd : ws.Nodup) (v1 v2 : Nat) (st : BasisState) :
    setRegVal ws v2 (setRegVal ws v1 st) = setRegVal ws v2 st := by
  apply setRegVal_eq_of_regValue ws hnd
  · rw [setRegVal_regValue ws hnd, setRegVal_regValue ws hnd]
  · intro u hu; rw [setRegVal_outside ws v2 _ u hu, setRegVal_outside ws v1 _ u hu, setRegVal_outside ws v2 _ u hu]

theorem winAddProg_sim {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_cons.mp h1.2
  have hw := windowedModAdd_wires tmp yReg carry cout cin zpad hfk (by omega) hfw_hi htmp hy hcar
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hsim := CatHistSim.ofCompileProg (n := n) (s := s) q y
    (windowedModAdd fk fw tmp yReg carry cout cin zpad)
    (fun hm => h1.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hw hm))))
    (fun hm => h2.1 (List.mem_toFinset.mp (hw hm)))
    (fun e => h1.1 (by simp [e]))
    (windowedModAdd_physical tmp yReg carry cout cin zpad h2.2 hfw_hi hcar)
    read h
    (fun st =>
      st cout = false ∧ st cin = false ∧ st zpad = false ∧
      (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
      ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
      GoodWindowedAdd fk fw (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
    (fun st => setRegVal yReg ((ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) st)
    (fun _ => false)
    (fun st m ⟨hco, hci, hzp, hca, hltT, hltY, hgood⟩ => by
      obtain ⟨hph, hval, hout⟩ := windowedModAdd_correct tmp yReg carry cout cin zpad
        hfk hfw_lo hfw_hi htmp hy hcar h2.2 ⟨false, st⟩ m hltT hltY hco hci hzp hca hgood
      refine ⟨hph, setRegVal_of_basis yReg hy_nd _ ?_ st _ hval hout⟩
      rw [hy]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256)
  rw [winAddProg]
  exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial)
    (fun _ _ _ ⟨hq0, hy0, hrest⟩ => ⟨hq0, hy0, hrest⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Helper: `xorWordBasis true tmp v h st` loads `clVecVal v h` into clean `tmp`. -/
theorem xorWordBasis_clean_regValue (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState)
    (hclean : ∀ w ∈ tmp, st w = false) :
    ECDSAAdd.regValue tmp (xorWordBasis true tmp v h st) = clVecVal v h := by
  induction tmp generalizing st with
  | nil => simp [xorWordBasis, ECDSAAdd.regValue, clVecVal]
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hw0 : st w = false := hclean w List.mem_cons_self
    have hws0 : ∀ u ∈ ws, st u = false := fun u hu => hclean u (List.mem_cons_of_mem _ hu)
    simp only [xorWordBasis, Bool.true_and, clVecVal]
    cases hv0 : h (v 0) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ecdsa_regValue_cons, Bool.toNat_false,
        xorWordBasis_outside true ws _ h st w hw_not, hw0, Nat.zero_add,
        ih hnd' (fun i => v i.succ) st hws0]
    | true =>
      have hws0' : ∀ u ∈ ws, (st[w ↦ !st w]) u = false := fun u hu => by
        have hne : u ≠ w := fun e => hw_not (e ▸ hu)
        simp [upd, hne, hws0 u hu]
      have hih := ih hnd' (fun i => v i.succ) (st[w ↦ !st w]) hws0'
      rw [hw0, Bool.not_false] at hih
      simp only [↓reduceIte, ecdsa_regValue_cons, Bool.toNat_true,
        xorWordBasis_outside true ws _ h _ w hw_not, upd, Function.update_self, hw0, Bool.not_false, hih]

theorem xorWordBasis_bit_eq (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState)
    (hclean : ∀ w ∈ tmp, st w = false) :
    ∀ i : Fin tmp.length, (xorWordBasis true tmp v h st) (tmp[i.val]) = h (v i) := by
  induction tmp generalizing st with
  | nil => intro i; exact Fin.elim0 i
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hw0 : st w = false := hclean w List.mem_cons_self
    have hws0 : ∀ u ∈ ws, st u = false := fun u hu => hclean u (List.mem_cons_of_mem _ hu)
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, List.getElem_cons_zero, xorWordBasis, Bool.true_and]
      cases hv0 : h (v 0) with
      | false => simp [xorWordBasis_outside true ws _ h st w hw_not, hw0]
      | true => simp [xorWordBasis_outside true ws _ h _ w hw_not, upd, hw0]
    · intro j
      simp only [Fin.val_succ, List.getElem_cons_succ, xorWordBasis, Bool.true_and]
      cases hv0 : h (v 0) with
      | false => exact ih hnd' (fun k => v k.succ) st hws0 j
      | true =>
        have hws0' : ∀ u ∈ ws, (st[w ↦ !st w]) u = false := fun u hu => by
          have hne : u ≠ w := fun e => hw_not (e ▸ hu)
          simp [upd, hne, hws0 u hu]
        exact ih hnd' (fun k => v k.succ) _ hws0' j

theorem xorWordBasis_involution (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState) :
    xorWordBasis true tmp v h (xorWordBasis true tmp v h st) = st := by
  induction tmp generalizing st with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw_not, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [xorWordBasis, Bool.true_and]
    cases hv0 : h (v 0) with
    | false => exact ih hnd' (fun i => v i.succ) st
    | true =>
      have hcomm : ∀ (l : List Wire) (hwl : w ∉ l) (u : ClVec l.length s) (s0 : BasisState),
          xorWordBasis true l u h (s0[w ↦ !s0 w]) = (xorWordBasis true l u h s0)[w ↦ !(xorWordBasis true l u h s0) w] := by
        intro l; induction l with
        | nil => intro _ _ _; rfl
        | cons x xs ihx =>
          intro hwl u s0
          have hwx : w ≠ x := fun e => hwl (e ▸ List.mem_cons_self)
          have hwxs : w ∉ xs := fun hm => hwl (List.mem_cons_of_mem _ hm)
          simp only [xorWordBasis, Bool.true_and]
          cases h (u 0) with
          | false => exact ihx hwxs _ s0
          | true =>
            have hsw : (s0[w ↦ !s0 w])[x ↦ !(s0[w ↦ !s0 w]) x] = (s0[x ↦ !s0 x])[w ↦ !(s0[x ↦ !s0 x]) w] := by
              funext z; by_cases hzx : z = x
              · rw [hzx]; simp [upd, hwx.symm]
              · by_cases hzw : z = w
                · rw [hzw]; simp [upd, hwx]
                · simp [upd, hzx, hzw]
            rw [hsw]; exact ihx hwxs _ _
      have hflip : ∀ (s0 : BasisState), (s0[w ↦ !s0 w])[w ↦ !(s0[w ↦ !s0 w]) w] = s0 := by
        intro s0; funext z; by_cases hzw : z = w
        · rw [hzw]; simp [upd]
        · simp [upd, hzw]
      have h1 : (xorWordBasis true ws (fun i => v i.succ) h (st[w ↦ !st w]))[w ↦
          !(xorWordBasis true ws (fun i => v i.succ) h (st[w ↦ !st w])) w] =
          xorWordBasis true ws (fun i => v i.succ) h st := by
        rw [hcomm ws hw_not _ st, hflip]
      simp only [↓reduceIte, h1, ih hnd' (fun i => v i.succ) st]

theorem setRegVal_mem_indep (ws : List Wire) (val : Nat) (s1 s2 : BasisState) (u : Wire) (hu : u ∈ ws) :
    setRegVal ws val s1 u = setRegVal ws val s2 u := by
  induction ws generalizing val s1 s2 with
  | nil => cases hu
  | cons w ws ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu
    · by_cases hm : u ∈ ws
      · exact ih (val / 2) _ _ hm
      · rw [setRegVal, setRegVal, setRegVal_outside ws _ _ u hm, setRegVal_outside ws _ _ u hm]; simp
    · exact ih (val / 2) _ _ hu

theorem setRegVal_xorWordBasis_comm (tmp yReg : List Wire) (hdisj : ∀ u ∈ yReg, u ∉ tmp)
    (s : Nat) (v : ClVec tmp.length s) (h : Fin s → Bool) (val : Nat) (st : BasisState) :
    xorWordBasis true tmp v h (setRegVal yReg val st) =
    setRegVal yReg val (xorWordBasis true tmp v h st) := by
  funext u
  by_cases huy : u ∈ yReg
  · rw [xorWordBasis_outside true tmp v h _ u (hdisj u huy)]
    exact setRegVal_mem_indep yReg val st (xorWordBasis true tmp v h st) u huy
  · rw [setRegVal_outside yReg val _ u huy]
    have haux : ∀ (ws : List Wire) (hd : ∀ z ∈ ws, z ∉ yReg) (vec : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws vec h (setRegVal yReg val s0) u = xorWordBasis true ws vec h s0 u := by
      intro ws; induction ws with
      | nil => intro _ _ s0; exact setRegVal_outside yReg val s0 u huy
      | cons w ws ih =>
        intro hd vec s0
        simp only [xorWordBasis, Bool.true_and]
        cases h (vec 0) with
        | false => exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _ s0
        | true =>
          have hwy : w ∉ yReg := hd w List.mem_cons_self
          have hsw : (setRegVal yReg val s0)[w ↦ !(setRegVal yReg val s0) w] = setRegVal yReg val (s0[w ↦ !s0 w]) := by
            funext z; by_cases hzw : z = w
            · rw [hzw, setRegVal_outside yReg val (s0[w ↦ !s0 w]) w hwy]
              simp [upd, setRegVal_outside yReg val s0 w hwy]
            · by_cases hzy : z ∈ yReg
              · rw [show ((setRegVal yReg val s0)[w ↦ !(setRegVal yReg val s0) w]) z = setRegVal yReg val s0 z by simp [upd, hzw]]
                exact setRegVal_mem_indep yReg val s0 (s0[w ↦ !s0 w]) z hzy
              · simp [upd, hzw, setRegVal_outside yReg val _ z hzy]
          rw [hsw]; exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _ _
    exact haux tmp (fun z hz hzy => hdisj z hzy hz) v st

theorem zeroWires_xorWordBasis_clean (tmp : List Wire) (hnd : tmp.Nodup) (s : Nat)
    (v : ClVec tmp.length s) (h : Fin s → Bool) (st : BasisState)
    (hclean : ∀ w ∈ tmp, st w = false) :
    zeroWires tmp (xorWordBasis true tmp v h st) = st := by
  funext u
  by_cases hu : u ∈ tmp
  · rw [zeroWires_mem tmp _ u hu, hclean u hu]
  · rw [zeroWires_outside tmp _ u hu, xorWordBasis_outside true tmp v h st u hu]

/-! ## Section 2. Exact `rsub` Interface, `yBlindRSubConst`, and `yBlindAddConst` -/

/-- Interface for an exact (`0`-failure) modular reverse-subtract program `y ← (tmp - y) mod p`.
    Instantiated with `CornerWire.rsubProgram` (`766` Toffolis) during integration. -/
structure ExactRSubProg (tmp yReg anc : List Wire) where
  prog : ECDSAAdd.Program
  tMax : Nat
  slotsMax : Nat
  htof : ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram prog) ≤ tMax
  hslots : ECDSAAdd.Challenge.gateSlots prog ≤ slotsMax
  hphys : ECDSAAdd.Arithmetic.GatePhysical prog
  hwires : ECDSAAdd.wires prog ⊆ (tmp ++ yReg ++ anc).toFinset
  hcorr : ∀ (st : ECDSAAdd.State) (m : List Bool),
    ECDSAAdd.regValue tmp st.basis < ECDSAAdd.p →
    ECDSAAdd.regValue yReg st.basis < ECDSAAdd.p →
    (∀ w ∈ anc, st.basis w = false) →
    let res := ECDSAAdd.run prog m st
    res.phase = st.phase ∧
    ECDSAAdd.regValue yReg res.basis =
      (ECDSAAdd.regValue tmp st.basis + ECDSAAdd.p - ECDSAAdd.regValue yReg st.basis) % ECDSAAdd.p ∧
    (∀ w, w ∉ yReg → res.basis w = st.basis w)

def rsubMeas {tmp yReg anc : List Wire} (R : ExactRSubProg tmp yReg anc) : Nat :=
  ECDSAAdd.measurementCount R.prog + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram R.prog)

/-- Exact (`0`-failure) classical-constant reverse subtract: `yReg ← (k - yReg) mod p`.
    Costs `≤ 4 * R.tMax` T-gates (`3,064` T for `rsubProgram`), `0` failure! -/
def yBlindRSubConst {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s) :
    Straight n s (s + rsubMeas R) :=
  let p1 : Straight n s s := clLoadWord tmp kVec
  let p2 : Straight n s (s + rsubMeas R) :=
    castStraight (by
      have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog
      unfold rsubMeas; omega)
      (CatProg.compileProg (n := n) (start := s) q y R.prog).prog
  let p3 : Straight n (s + rsubMeas R) (s + rsubMeas R) :=
    clLoadWord tmp (castVec (by omega) kVec)
  (p1.append p2).append p3

theorem yBlindRSubConst_wf {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (hq : q ∉ tmp ++ yReg ++ anc) (hy : y ∉ tmp ++ yReg ++ anc) (hqy : q ≠ y) :
    (yBlindRSubConst (n := n) q y tmp yReg anc R kVec).WellFormed := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  refine straight_append_wf (straight_append_wf (clLoadWord_wf tmp kVec) ?_) (clLoadWord_wf tmp _)
  rw [hcast]
  exact CatProg.compileProg_wellFormed q y R.prog
    (fun hm => hq (List.mem_toFinset.mp (R.hwires hm)))
    (fun hm => hy (List.mem_toFinset.mp (R.hwires hm))) hqy R.hphys

theorem yBlindRSubConst_tCount {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindRSubConst (n := n) q y tmp yReg anc R kVec).instantiate read h).tCount ≤ 4 * R.tMax := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1) (h0 : Fin s → Bool),
      ((castStraight heq p).instantiate read h0).tCount = (p.instantiate read h0).tCount := by
    intro e1 e2 heq p h0; subst heq; rfl
  have h1 : ((clLoadWord (n := n) tmp kVec).instantiate read h).tCount ≤ 0 := by rw [clLoadWord_tCount]
  have h2 : ∀ h1, ((castStraight (show (CatProg.compileProg (n := n) (start := s) q y R.prog).finish = s + rsubMeas R by
        have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog; unfold rsubMeas; omega)
      (CatProg.compileProg (n := n) (start := s) q y R.prog).prog).instantiate read h1).tCount ≤ 4 * R.tMax := fun h1 => by
    rw [hcast]
    have ht := CatProg.compileProg_tCount q y R.prog read h1
    have hr := R.htof; omega
  have h3 : ∀ h2, ((clLoadWord (n := n) tmp (castVec (show s ≤ s + rsubMeas R by omega) kVec)).instantiate read h2).tCount ≤ 0 :=
    fun h2 => by rw [clLoadWord_tCount]
  have h12 := straight_append_tCount_le _ _ read h _ _ h1 h2
  exact (straight_append_tCount_le _ _ read h _ _ h12 h3).trans (by omega)

theorem yBlindRSubConst_slots {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s) :
    (yBlindRSubConst (n := n) q y tmp yReg anc R kVec).gateSlots ≤
      2 * tmp.length + 12 * R.slotsMax + 72 * ECDSAAdd.toffoliCount R.prog := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [straight_append_gateSlots, straight_append_gateSlots, clLoadWord_slots, clLoadWord_slots, hcast]
  have h2 := CatProg.compileProg_slots (n := n) (start := s) q y R.prog
  have hs := R.hslots; omega

theorem yBlindRSubConst_removed {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s) :
    removed 21 (yBlindRSubConst (n := n) q y tmp yReg anc R kVec) = 0 := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, clLoadWord_removed, clLoadWord_removed, hcast,
    CatProg.compileProg_removed18]

theorem yBlindRSubConst_wires {n s : Nat} (q y : Wire) (tmp yReg anc S : List Wire)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (tmp ++ yReg ++ anc) ⊆ S) :
    ChallengeMigration.straightWires (yBlindRSubConst (n := n) q y tmp yReg anc R kVec) ⊆ S := by
  unfold yBlindRSubConst
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub (List.mem_append_left _ (List.mem_append_left _ (clLoadWord_wires tmp kVec hu)))
    · rw [hcast] at hu
      exact CatProg.compileProg_wires q y R.prog S (fun w hw => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp (R.hwires hw)))) hq hyS hu
  · exact hsub (List.mem_append_left _ (List.mem_append_left _ (clLoadWord_wires tmp _ hu)))

theorem yBlindRSubConst_sim {n s : Nat} (q y : Wire) (tmp yReg anc : List Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256)
    (hnd : (q :: y :: (tmp ++ yReg ++ anc)).Nodup)
    (R : ExactRSubProg tmp yReg anc) (kVec : ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindRSubConst (n := n) q y tmp yReg anc R kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ anc, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd1 := List.nodup_cons.mp hnd
  have hnd2 := List.nodup_cons.mp hnd1.2
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hq_not_tmp : q ∉ tmp := fun hm => hnd1.1 (by simp [hm])
  have hy_not_tmp : y ∉ tmp := fun hm => hnd2.1 (by simp [hm])
  have hdisj_yt : ∀ u ∈ yReg, u ∉ tmp := fun u huy hut => by
    have ha := List.count_pos_iff.mpr huy; have hb := List.count_pos_iff.mpr hut; have hc := hcnt u
    simp only [List.count_cons, List.count_append] at hc; omega
  have hdisj_at : ∀ u ∈ anc, u ∉ tmp := fun u hua hut => by
    have ha := List.count_pos_iff.mpr hua; have hb := List.count_pos_iff.mpr hut; have hc := hcnt u
    simp only [List.count_cons, List.count_append] at hc; omega
  have hcast_xor : ∀ (e : Nat) (hle : s ≤ e) (h' : Fin e → Bool)
      (hpr : ∀ i : Fin s, h' (Fin.castLE hle i) = h i) (st : BasisState),
      xorWordBasis true tmp (castVec hle kVec) h' st = xorWordBasis true tmp kVec h st := by
    intro e hle h' hpr st
    have hg : ∀ (ws : List Wire) (v : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws (castVec hle v) h' s0 = xorWordBasis true ws v h s0 := by
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih => intro v s0; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
    exact hg tmp kVec st
  unfold yBlindRSubConst
  have hp2 : ∀ h1 : Fin s → Bool, h1 = h →
      CatHistSim y read
        (castStraight (show (CatProg.compileProg (n := n) (start := s) q y R.prog).finish = s + rsubMeas R by
            have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog; unfold rsubMeas; omega)
          (CatProg.compileProg (n := n) (start := s) q y R.prog).prog) h1
        (fun _ => True)
        (fun _ st =>
          st q = false ∧ st y = false ∧
          ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          (∀ w ∈ anc, st w = false))
        (fun _ st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
        (fun _ _ => false) := by
    intro h1 h1eq; subst h1eq
    have hsim := CatHistSim.ofCompileProg (n := n) (s := s) q y R.prog
      (fun hm => hnd1.1 (List.mem_cons_of_mem _ (List.mem_toFinset.mp (R.hwires hm))))
      (fun hm => hnd2.1 (List.mem_toFinset.mp (R.hwires hm)))
      (fun e => hnd1.1 (by simp [e])) R.hphys read h1
      (fun st => ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧ ∀ w ∈ anc, st w = false)
      (fun st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ => false)
      (fun st m ⟨htl, hyl, han⟩ => by
        obtain ⟨hph, hval, hout⟩ := R.hcorr ⟨false, st⟩ m htl hyl han
        refine ⟨hph, setRegVal_of_basis yReg hy_nd _ ?_ st _ hval hout⟩
        rw [hy]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256)
    exact (CatHistSim.castEnd _ hsim).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  have hp12 : CatHistSim y read
      ((clLoadWord (n := n) tmp kVec).append
        (castStraight (show (CatProg.compileProg (n := n) (start := s) q y R.prog).finish = s + rsubMeas R by
            have hf := CatProg.compileProg_finish (n := n) (start := s) q y R.prog; unfold rsubMeas; omega)
          (CatProg.compileProg (n := n) (start := s) q y R.prog).prog)) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ anc, st w = false) ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) (xorWordBasis true tmp kVec h st))
      (fun _ _ => false) :=
    CatHistSim.seq (clLoadWord_sim y tmp hy_not_tmp kVec read h) (fun h1 _ h1eq => hp2 h1 h1eq)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun h1 _ st _ _ h1eq ⟨hq0, hy0, htmp0, hanc0, hylt⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        refine ⟨(xorWordBasis_outside true tmp kVec h st q hq_not_tmp).trans hq0,
          (xorWordBasis_outside true tmp kVec h st y hy_not_tmp).trans hy0,
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0]; exact hk_lt,
          hy_same.symm ▸ hylt,
          fun w hw => (xorWordBasis_outside true tmp kVec h st w (hdisj_at w hw)).trans (hanc0 w hw)⟩)
      (fun h1 _ st _ _ h1eq _ ⟨_, _, htmp0, _, _⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0, hy_same]
        exact ⟨rfl, rfl⟩)
  exact CatHistSim.seq hp12 (fun h2 _ _ => clLoadWord_sim y tmp hy_not_tmp (castVec (by omega) kVec) read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h1 h2 st hpr1 hpr2 _ h2eq _ => by
      rw [h2eq, hcast_xor _ (by omega) h1 hpr1,
        setRegVal_xorWordBasis_comm tmp yReg hdisj_yt s kVec h _ (xorWordBasis true tmp kVec h st),
        xorWordBasis_involution tmp htmp_nd s kVec h st]
      exact ⟨rfl, rfl⟩)

/-- Classical-constant windowed modular add: `yReg ← (yReg + k) mod p`.
    Costs `≤ 4 * (256 + (fw - 1) + fk)` T-gates (`1,452` T for `fk=38, fw=70`). -/
def yBlindAddConst {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s) :
    Straight n s (s + winAddMeas fk fw tmp yReg carry cout cin zpad) :=
  let m := winAddMeas fk fw tmp yReg carry cout cin zpad
  ((clLoadWord tmp kVec).append (winAddProg q y fk fw tmp yReg carry cout cin zpad)).append
    (clLoadWord tmp (castVec (by omega) kVec))

theorem yBlindAddConst_wf {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec).WellFormed := by
  unfold yBlindAddConst
  exact straight_append_wf (straight_append_wf (clLoadWord_wf tmp kVec)
    (winAddProg_wf q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd))
    (clLoadWord_wf tmp _)

theorem yBlindAddConst_tCount {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) := by
  unfold yBlindAddConst
  have h1 : ((clLoadWord (n := n) tmp kVec).instantiate read h).tCount ≤ 0 := by rw [clLoadWord_tCount]
  have h2 : ∀ h1, ((winAddProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).instantiate read h1).tCount ≤
      4 * (256 + (fw - 1) + fk) := fun h1 => winAddProg_tCount q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h1
  have h3 : ∀ h2 : Fin (s + winAddMeas fk fw tmp yReg carry cout cin zpad) → Bool,
      ((clLoadWord (n := n) tmp (castVec (show s ≤ s + winAddMeas fk fw tmp yReg carry cout cin zpad by omega) kVec)).instantiate read h2).tCount ≤ 0 :=
    fun h2 => by rw [clLoadWord_tCount]
  have h12 := straight_append_tCount_le _ _ read h _ _ h1 h2
  exact (straight_append_tCount_le _ _ read h _ _ h12 h3).trans (by omega)

theorem yBlindAddConst_slots {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec).gateSlots ≤
      2 * 256 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk) := by
  unfold yBlindAddConst
  rw [straight_append_gateSlots, straight_append_gateSlots, clLoadWord_slots, clLoadWord_slots, htmp]
  have h2 := winAddProg_slots (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  omega

theorem yBlindAddConst_removed {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s) :
    removed 21 (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec) = 0 := by
  unfold yBlindAddConst
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, clLoadWord_removed, clLoadWord_removed, winAddProg_removed]

theorem yBlindAddConst_wires {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry S : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec) ⊆ S := by
  unfold yBlindAddConst
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub (by have := clLoadWord_wires tmp kVec hu; simp [this])
    · exact winAddProg_wires q y fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
  · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])

theorem yBlindAddConst_sim {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (kVec : ClVec tmp.length s)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindAddConst (n := n) q y fk fw tmp yReg carry cout cin zpad kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (clVecVal kVec h) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + clVecVal kVec h) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cout :: cin :: zpad :: (yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  have hdisj_yt : ∀ u ∈ yReg, u ∉ tmp := fun u hu => hnot_tmp u (by simp [hu])
  have hcast_xor : ∀ (e : Nat) (hle : s ≤ e) (h' : Fin e → Bool)
      (hpr : ∀ i : Fin s, h' (Fin.castLE hle i) = h i) (st : BasisState),
      xorWordBasis true tmp (castVec hle kVec) h' st = xorWordBasis true tmp kVec h st := by
    intro e hle h' hpr st
    have hg : ∀ (ws : List Wire) (v : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws (castVec hle v) h' s0 = xorWordBasis true ws v h s0 := by
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih => intro v s0; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
    exact hg tmp kVec st
  unfold yBlindAddConst
  have hp12 : CatHistSim y read
      ((clLoadWord (n := n) tmp kVec).append (winAddProg q y fk fw tmp yReg carry cout cin zpad)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (clVecVal kVec h) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + clVecVal kVec h) % ECDSAAdd.p) (xorWordBasis true tmp kVec h st))
      (fun _ _ => false) :=
    CatHistSim.seq (clLoadWord_sim y tmp hy_not_tmp kVec read h)
      (fun h1 _ h1eq => h1eq ▸ winAddProg_sim q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd read h)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun h1 _ st _ _ h1eq ⟨hq0, hy0, hco, hci, hzp, htmp0, hca, hylt, hgood⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        refine ⟨(xorWordBasis_outside true tmp kVec h st q (hnot_tmp q (by simp))).trans hq0,
          (xorWordBasis_outside true tmp kVec h st y hy_not_tmp).trans hy0,
          (xorWordBasis_outside true tmp kVec h st cout (hnot_tmp cout (by simp))).trans hco,
          (xorWordBasis_outside true tmp kVec h st cin (hnot_tmp cin (by simp))).trans hci,
          (xorWordBasis_outside true tmp kVec h st zpad (hnot_tmp zpad (by simp))).trans hzp,
          fun w hw => (xorWordBasis_outside true tmp kVec h st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0]; exact hk_lt,
          hy_same.symm ▸ hylt,
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0, hy_same]; exact hgood⟩)
      (fun h1 _ st _ _ h1eq _ ⟨_, _, _, _, _, htmp0, _, _, _⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kVec h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kVec h st u (hdisj_yt u hu))
        rw [xorWordBasis_clean_regValue tmp htmp_nd s kVec h st htmp0, hy_same]
        exact ⟨rfl, rfl⟩)
  exact CatHistSim.seq hp12 (fun h2 _ _ => clLoadWord_sim y tmp hy_not_tmp (castVec (by omega) kVec) read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h1 h2 st hpr1 hpr2 _ h2eq _ => by
      rw [h2eq, hcast_xor _ (by omega) h1 hpr1,
        setRegVal_xorWordBasis_comm tmp yReg hdisj_yt s kVec h _ (xorWordBasis true tmp kVec h st),
        xorWordBasis_involution tmp htmp_nd s kVec h st]
      exact ⟨rfl, rfl⟩)

/-! ## Section 3. Chunked Classical-Multiplier Modular Add (`yBlindOneChunk`, `yBlindChunksLoop`) -/

/-- Endpoint increment of one chunk of width `w = rest.length + 1` in `yBlindOneChunk`. -/
def chunkStepLen (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) (restLen : Nat) : Nat :=
  let cnt := 2 ^ (restLen + 1)
  (256 + 3589 * cnt) +
  4 * (2 ^ restLen - 1) +
  winAddMeas fk fw tmp yReg carry cout cin zpad +
  (tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ restLen - 1)) +
  3589 * (restLen + 1)

/-- Single chunk step: computes `tbl[v] = (v * base) % p`, QROM-loads `tbl[msbVal (a :: rest)]` into `tmp`,
    runs `windowedModAdd` (`yReg ← (yReg + tmp) % p`), QROM-clears `tmp`, and advances `base' = (2^w * base) % p`.
    Borrows `ancs = carry.take rest.length` (0 extra qubits beyond `carry`!). -/
def yBlindOneChunk {n s : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s) :
    Straight n s (s + chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length) :=
  let cnt := 2 ^ (rest.length + 1)
  let ancs := carry.take rest.length
  let s1 := s + 256 + 3589 * cnt
  let p1 : Straight n s s1 := clChunkTableP cl0 cl1 cnt s base
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let p2 : Straight n s1 s2 := clQromLoad q y a rest ancs tmp tbl
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let p3 : Straight n s2 s3 := winAddProg q y fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let p4 : Straight n s3 s4 := clQromClear q y cl0 cl1 a rest ancs tmp tbl3
  let p5 : Straight n s4 (s4 + 3589 * (rest.length + 1)) :=
    clMul2PowModP cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base)
  castStraight (by unfold chunkStepLen; ring) ((((p1.append p2).append p3).append p4).append p5)

/-- Output `ClVec 256` carrying `(2^(rest.length+1) * base) % p` after `yBlindOneChunk`. -/
def yBlindOneChunkBaseOut (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (restLen s : Nat) (base : ClVec 256 s) :
    ClVec 256 (s + chunkStepLen fk fw tmp yReg carry cout cin zpad restLen) :=
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 256 + 3589 * cnt
  let s2 := s1 + 4 * (2 ^ restLen - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ restLen - 1)
  fun i => Fin.cast (by unfold chunkStepLen; ring)
    (clMul2PowModPOut (restLen + 1) s4 (castVec (by omega) base) i)

/-- Total endpoint increment of `yBlindChunksLoop` across a list of chunks `(a, rest)`. -/
def chunksTotalLen (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    List (Wire × List Wire) → Nat
  | [] => 0
  | (_, rest) :: cs =>
    chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length +
      chunksTotalLen fk fw tmp yReg carry cout cin zpad cs

/-- Recursive chunked classical-multiplier modular add across arbitrary MSB-first chunk list `chunks`.
    Never instantiates `256` inside the recursion (Kernel Performance Law 2!). -/
def yBlindChunksLoop {n : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    (chunks : List (Wire × List Wire)) → (s : Nat) → ClVec 256 s →
    Straight n s (s + chunksTotalLen fk fw tmp yReg carry cout cin zpad chunks)
  | [], s, _ => castStraight (by simp [chunksTotalLen]) (.done : Straight n s s)
  | (a, rest) :: cs, s, base =>
    let step := yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base
    let base' := yBlindOneChunkBaseOut fk fw tmp yReg carry cout cin zpad rest.length s base
    let restProg := yBlindChunksLoop q y cl0 cl1 fk fw tmp yReg carry cout cin zpad cs _ base'
    castStraight (by simp only [chunksTotalLen]; omega) (step.append restProg)

/-- Sum of chunk values `∑_j msbVal(chunk_j) * 2^{shift_j}` for a list of MSB-first chunks. -/
def chunksVal : List (Wire × List Wire) → BasisState → Nat
  | [], _ => 0
  | (a, rest) :: cs, st => msbVal (a :: rest) st + 2 ^ (rest.length + 1) * chunksVal cs st

/-- Recursive goodness predicate across all chunks in `yBlindChunksLoop`. -/
def GoodChunks (fk fw : Nat) : List (Wire × List Wire) → Nat → Nat → BasisState → Prop
  | [], _, _, _ => True
  | (a, rest) :: cs, baseVal, yVal, st =>
    let tmpVal := (msbVal (a :: rest) st * baseVal) % ECDSAAdd.p
    GoodWindowedAdd fk fw tmpVal yVal ∧
    GoodChunks fk fw cs ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p) ((yVal + tmpVal) % ECDSAAdd.p) st

/-- Cardinality of `k0 : Fp` violating `GoodChunks` for ANY fixed `chunks`, `baseVal`, `yOff`, `st`!
    Linear in `chunks.length`, ZERO dependence on `X` or `baseVal`! -/
theorem goodChunks_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (chunks : List (Wire × List Wire)) (st : BasisState) :
    ∀ (baseVal : Nat) (yOff : ECDSAAdd.Fp),
      (Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
        ¬ GoodChunks fk fw chunks baseVal (yOff + k0).val st)).card ≤
      chunks.length * (cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  induction chunks with
  | nil =>
    intro baseVal yOff
    simp [GoodChunks]
  | cons ch cs ih =>
    rcases ch with ⟨a, rest⟩
    intro baseVal yOff
    let tmpVal := (msbVal (a :: rest) st * baseVal) % ECDSAAdd.p
    have hTmp_lt : tmpVal < ECDSAAdd.p := Nat.mod_lt _ p_pos
    let S1 := Finset.univ.filter (fun k0 : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw tmpVal (yOff + k0).val)
    let S2 := Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
      ¬ GoodChunks fk fw cs ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p)
          (((yOff + k0).val + tmpVal) % ECDSAAdd.p) st)
    have hsub : Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
          ¬ GoodChunks fk fw ((a, rest) :: cs) baseVal (yOff + k0).val st) ⊆ S1 ∪ S2 := by
      intro k0 hk0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodChunks, not_and_or,
        Finset.mem_union, S1, S2] at hk0 ⊢
      exact hk0
    have hcard1 : S1.card ≤ cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk) := by
      let e := Equiv.addLeft yOff
      have hbij : S1.card = (Finset.univ.filter (fun z : ECDSAAdd.Fp => ¬ GoodWindowedAdd fk fw tmpVal z.val)).card := by
        refine Finset.card_bij (fun k0 _ => yOff + k0) ?_ ?_ ?_
        · intro k0 hk0; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hk0 ⊢; exact hk0
        · intro a1 _ a2 _ heq; exact add_left_cancel heq
        · intro z hz; refine ⟨z - yOff, ?_, by ring⟩
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; simpa using hz
      rw [hbij]
      exact windowedModAdd_bad_card hfk hfw_hi hTmp_lt
    have hval_add : ∀ k0 : ECDSAAdd.Fp,
        (((yOff + k0).val + tmpVal) % ECDSAAdd.p) = ((yOff + (tmpVal : ECDSAAdd.Fp)) + k0).val := by
      intro k0
      have h1 : ((yOff + k0 + (tmpVal : ECDSAAdd.Fp)) : ECDSAAdd.Fp).val = ((yOff + k0).val + tmpVal) % ECDSAAdd.p := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      have h2 : (yOff + (tmpVal : ECDSAAdd.Fp)) + k0 = yOff + k0 + (tmpVal : ECDSAAdd.Fp) := by ring
      rw [h2, h1]
    have hS2_eq : S2 = Finset.univ.filter (fun k0 : ECDSAAdd.Fp =>
        ¬ GoodChunks fk fw cs ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p)
            (((yOff + (tmpVal : ECDSAAdd.Fp)) + k0).val) st) := by
      ext k0; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, hval_add]
    have hcard2 := ih ((2 ^ (rest.length + 1) * baseVal) % ECDSAAdd.p) (yOff + (tmpVal : ECDSAAdd.Fp))
    rw [← hS2_eq] at hcard2
    have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (Nat.add_le_add hcard1 hcard2))
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- Exact T-count bound for `yBlindOneChunk`: `8 * (2^w - 2) + 4 * (256 + (fw - 1) + fk)`. -/
theorem yBlindOneChunk_tCount {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).instantiate read h).tCount ≤
      8 * (2 ^ (rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  let cnt := 2 ^ (rest.length + 1)
  let ancs := carry.take rest.length
  let s1 := s + 256 + 3589 * cnt
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  have hp1 : ((clChunkTableP (n := n) cl0 cl1 cnt s base).instantiate read h).tCount ≤ 0 := by
    obtain ⟨_, hsd, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne cnt s base).exists_eval
    rw [hsd.t0]
  have hp2 : ∀ h1 : Fin s1 → Bool, ((clQromLoad (n := n) q y a rest ancs tmp tbl).instantiate read h1).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := fun h1 => clQromLoad_tCount q y a rest ancs tmp hanc_len tbl read h1
  have hp3 : ∀ h2 : Fin s2 → Bool, ((winAddProg (n := n) (s := s2) q y fk fw tmp yReg carry cout cin zpad).instantiate read h2).tCount ≤
      4 * (256 + (fw - 1) + fk) := fun h2 => winAddProg_tCount q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h2
  have hp4 : ∀ h3 : Fin s3 → Bool, ((clQromClear (n := n) q y cl0 cl1 a rest ancs tmp tbl3).instantiate read h3).tCount ≤
      4 * (2 ^ (rest.length + 1) - 2) := fun h3 => clQromClear_tCount q y cl0 cl1 a hne rest ancs tmp hanc_len tbl3 read h3
  have hp5 : ∀ h4 : Fin s4 → Bool, ((clMul2PowModP (n := n) cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base)).instantiate read h4).tCount ≤ 0 := fun h4 => by
    obtain ⟨_, hsd, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) s4 (castVec (by omega) base)).exists_eval
    rw [hsd.t0]
  have h12 := straight_append_tCount_le _ _ read h _ _ hp1 hp2
  have h123 := straight_append_tCount_le _ _ read h _ _ h12 hp3
  have h1234 := straight_append_tCount_le _ _ read h _ _ h123 hp4
  have h12345 := straight_append_tCount_le _ _ read h _ _ h1234 hp5
  have hpow : 2 ≤ 2 ^ (rest.length + 1) := by
    rw [pow_succ]; have := Nat.one_le_pow rest.length 2 (by decide); omega
  exact h12345.trans (by omega)

theorem yBlindOneChunk_wf {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup) :
    (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hcnt := List.nodup_iff_count.mp hnd
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  have hnd_qrom : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_clear : (q :: y :: a :: (rest ++ carry.take rest.length)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s base).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) _ _).exists_eval
  exact straight_append_wf (straight_append_wf (straight_append_wf (straight_append_wf hsd1.wf
    (clQromLoad_wf q y a rest _ tmp hanc_len hnd_qrom _))
    (winAddProg_wf q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win))
    (clQromClear_wf q y cl0 cl1 a hne rest _ tmp hanc_len hnd_clear _)) hsd5.wf

theorem yBlindOneChunk_removed {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s) (hcar : carry.length = 256) (hrlen : rest.length ≤ 256) :
    removed 21 (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s base).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) _ _).exists_eval
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    hsd1.rem0, clQromLoad_removed q y a rest _ tmp hanc_len _, winAddProg_removed,
    clQromClear_removed q y cl0 cl1 a hne rest _ tmp hanc_len _, hsd5.rem0]

theorem yBlindOneChunk_wires {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (ha : a ∈ S) (hrest : rest ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires
      (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  have hanc_sub : carry.take rest.length ⊆ S := fun u hu => hsub (by simp [List.mem_of_mem_take hu])
  have htmp_sub : tmp ⊆ S := fun u hu => hsub (by simp [hu])
  obtain ⟨_, hsd1, _, _⟩ := (clChunkTableP_spec (n := n) cl0 cl1 hne (2 ^ (rest.length + 1)) s base).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) _ _).exists_eval
  intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · rw [straightWires_append, List.mem_append] at hu
      rcases hu with hu | hu
      · rw [straightWires_append, List.mem_append] at hu
        rcases hu with hu | hu
        · have hm := hsd1.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> assumption
        · exact clQromLoad_wires q y a rest _ tmp S hanc_len hq hyS ha hrest hanc_sub htmp_sub _ hu
      · exact winAddProg_wires q y fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
    · exact clQromClear_wires q y cl0 cl1 a hne rest _ tmp S hanc_len hq hyS hcl0 hcl1 ha hrest hanc_sub htmp_sub _ hu
  · have hm := hsd5.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> assumption

theorem yBlindOneChunk_slots {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256) :
    (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).gateSlots ≤
      6 * (256 + 3589 * 2 ^ (rest.length + 1)) +
      (2 ^ (rest.length + 1) * 256 + 100 * (2 ^ (rest.length + 1) - 1)) +
      (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      (6 * (2 ^ (rest.length + 1) * 513) + 3 * 2 ^ (rest.length + 1) + 100 * (2 ^ (rest.length + 1) - 1)) +
      6 * (3589 * (rest.length + 1)) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  unfold yBlindOneChunk
  rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  let cnt := 2 ^ (rest.length + 1)
  let ancs := carry.take rest.length
  let s1 := s + 256 + 3589 * cnt
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  have h1 := (clChunkTableP_spec (n := n) cl0 cl1 hne cnt s base).slots
  have h2 := clQromLoad_slots (n := n) q y a rest ancs tmp hanc_len tbl
  have h3 := winAddProg_slots (n := n) (s := s2) q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  have h4 := clQromClear_slots (n := n) q y cl0 cl1 a hne rest ancs tmp hanc_len tbl3
  have h5 := (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) s4 (castVec (by omega) base)).slots
  simp only [htmp] at h2 h4
  have hpow2 : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by rw [pow_succ']
  have h1le : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
  have hpow : 1 ≤ 2 ^ (rest.length + 1) := Nat.one_le_pow _ _ (by decide)
  have h5' : (clMul2PowModP (n := n) cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base)).gateSlots ≤
      6 * (3589 * (rest.length + 1)) := h5.trans (by omega)
  have h1' : (clChunkTableP (n := n) cl0 cl1 cnt s base).gateSlots ≤ 6 * (256 + 3589 * cnt) :=
    h1.trans (by omega)
  dsimp only [cnt, ancs, s1, s2, s3, s4, tbl, tbl3] at h1' h2 h3 h4 h5' ⊢
  omega

private theorem yBlindStage23_sim {n s s1 : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p1 : Straight n s s1)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s1)
    (tableVal : Nat → Nat) (htval_lt : ∀ v, v < 2 ^ (rest.length + 1) → tableVal v < ECDSAAdd.p)
    (hs1 : CatHistSim y read p1 h
      (fun h1 => ∀ v (hv : v < 2 ^ (rest.length + 1)), clVecVal (tbl v hv) h1 = tableVal v)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => st) (fun _ _ => false)) :
    let ancs := carry.take rest.length
    let s2 := s1 + 4 * (2 ^ rest.length - 1)
    let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
    let tbl3 : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
    CatHistSim y read
      ((p1.append (clQromLoad q y a rest ancs tmp tbl)).append
        (winAddProg q y fk fw tmp yReg carry cout cin zpad)) h
      (fun h3 => ∀ v (hv : v < 2 ^ (rest.length + 1)), clVecVal (tbl3 v hv) h3 = tableVal v)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (tableVal (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun h3 st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal (msbVal (a :: rest) st)) % ECDSAAdd.p)
          (xorWordBasis true tmp (tbl3 (msbVal (a :: rest) st) (msbVal_lt (a :: rest) st)) h3 st))
      (fun _ _ => false) := by
  intro ancs s2 s3 tbl3
  have hcnt := List.nodup_iff_count.mp hnd
  have hanc_len : ancs.length = rest.length := by simp [ancs, hcar, hrlen]
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_qrom : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [ancs, List.count_cons, List.count_append] at hu ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ yReg ++ carry), u ∉ tmp :=
    fun u hu hmt => by
      have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
      simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hcast_xor_s12 : ∀ (h1 : Fin s1 → Bool) (h2 : Fin s2 → Bool)
      (hpr : ∀ i : Fin s1, h2 (Fin.castLE (show s1 ≤ s2 by omega) i) = h1 i)
      (ws : List Wire) (v : ClVec ws.length s1) (st : BasisState),
      xorWordBasis true ws (castVec (show s1 ≤ s2 by omega) v) h2 st = xorWordBasis true ws v h1 st := by
    intro h1 h2 hpr ws; induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih => intro v st; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
  have hs12 : CatHistSim y read
      (p1.append (clQromLoad q y a rest ancs tmp tbl)) h
      (fun h2 => ∀ v (hv : v < 2 ^ (rest.length + 1)), clVecVal (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 = tableVal v)
      (fun _ st => st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧ ∀ w ∈ ancs, st w = false)
      (fun h2 st => xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (msbVal (a :: rest) st) (msbVal_lt (a :: rest) st))) h2 st)
      (fun _ _ => false) :=
    CatHistSim.seq hs1
      (fun h1 _ _ => clQromLoad_sim q y a rest ancs tmp hanc_len hnd_qrom tbl read h1)
      (fun h1 h2 _ hpr2 htbl1 _ v hv => by
        rw [clVecVal_castVec (show s1 ≤ s2 by omega) _ h1 h2 hpr2]; exact htbl1 v hv)
      (fun _ _ st _ _ ⟨_, _, hc0, hc1, _⟩ => ⟨hc0, hc1⟩)
      (fun _ _ st _ _ _ ⟨hq0, hy0, _, _, hanc0⟩ => ⟨hq0, hy0, hanc0⟩)
      (fun h1 h2 st _ hpr2 _ _ _ => ⟨(hcast_xor_s12 h1 h2 hpr2 tmp _ st).symm, rfl⟩)
  have hcast_xor_s23 : ∀ (h2 : Fin s2 → Bool) (h3 : Fin s3 → Bool)
      (hpr : ∀ i : Fin s2, h3 (Fin.castLE (show s2 ≤ s3 by omega) i) = h2 i)
      (ws : List Wire) (v : ClVec ws.length s1) (st : BasisState),
      xorWordBasis true ws (castVec (show s1 ≤ s3 by omega) v) h3 st =
      xorWordBasis true ws (castVec (show s1 ≤ s2 by omega) v) h2 st := by
    intro h2 h3 hpr ws; induction ws with
    | nil => intro _ _; rfl
    | cons w ws ih =>
      intro v st
      have h0 : h3 (castVec (show s1 ≤ s3 by omega) v 0) = h2 (castVec (show s1 ≤ s2 by omega) v 0) :=
        hpr (castVec (show s1 ≤ s2 by omega) v 0)
      simp only [xorWordBasis, h0]; exact ih (fun i => v i.succ) _
  refine CatHistSim.seq hs12
    (fun h2 _ _ => winAddProg_sim q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h2)
    (fun h2 h3 _ hpr3 htbl2 _ v hv => by
      have heq : clVecVal (tbl3 v hv) h3 = clVecVal (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 :=
        clVecVal_castVec (show s2 ≤ s3 by omega) (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 h3 hpr3
      rw [heq]; exact htbl2 v hv)
    (fun _ _ st _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, _, hca, _, _⟩ =>
      ⟨hq0, hy0, hc0, hc1, fun w hw => hca w (List.mem_of_mem_take hw)⟩)
    (fun h2 _ st _ _ htbl2 ⟨hq0, hy0, _, _, hco, hci, hzp, htmp0, hca, hylt, hgood⟩ => by
      let idx := msbVal (a :: rest) st
      have hidx : idx < 2 ^ (rest.length + 1) := msbVal_lt (a :: rest) st
      have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          tableVal idx := by
        rw [xorWordBasis_clean_regValue tmp htmp_nd s2 _ h2 st htmp0, htbl2 idx hidx]
      have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          ECDSAAdd.regValue yReg st :=
        ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp _ h2 st u (hnot_tmp u (by simp [hu])))
      refine ⟨(xorWordBasis_outside true tmp _ h2 st q (hnot_tmp q (by simp))).trans hq0,
        (xorWordBasis_outside true tmp _ h2 st y (hnot_tmp y (by simp))).trans hy0,
        (xorWordBasis_outside true tmp _ h2 st cout (hnot_tmp cout (by simp))).trans hco,
        (xorWordBasis_outside true tmp _ h2 st cin (hnot_tmp cin (by simp))).trans hci,
        (xorWordBasis_outside true tmp _ h2 st zpad (hnot_tmp zpad (by simp))).trans hzp,
        fun w hw => (xorWordBasis_outside true tmp _ h2 st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
        by rw [htmp_val]; exact htval_lt idx hidx,
        hy_same.symm ▸ hylt,
        by rw [htmp_val, hy_same]; exact hgood⟩)
    (fun h2 h3 st _ hpr3 htbl2 _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
      let idx := msbVal (a :: rest) st
      have hidx : idx < 2 ^ (rest.length + 1) := msbVal_lt (a :: rest) st
      have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          tableVal idx := by
        rw [xorWordBasis_clean_regValue tmp htmp_nd s2 _ h2 st htmp0, htbl2 idx hidx]
      have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl idx hidx)) h2 st) =
          ECDSAAdd.regValue yReg st :=
        ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp _ h2 st u (hnot_tmp u (by simp [hu])))
      rw [htmp_val, hy_same, hcast_xor_s23 h2 h3 hpr3 tmp (tbl idx hidx) st]
      exact ⟨rfl, rfl⟩)

private theorem yBlindStage4_sim {n s s3 : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hcar : carry.length = 256) (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (p123 : Straight n s s3)
    (tbl3 : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s3)
    (tableVal : Nat → Nat)
    (H3 : (Fin s3 → Bool) → Prop)
    (hs123 : CatHistSim y read p123 h H3
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (tableVal (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun h3 st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal (msbVal (a :: rest) st)) % ECDSAAdd.p)
          (xorWordBasis true tmp (tbl3 (msbVal (a :: rest) st) (msbVal_lt (a :: rest) st)) h3 st))
      (fun _ _ => false)) :
    CatHistSim y read
      (p123.append (clQromClear q y cl0 cl1 a rest (carry.take rest.length) tmp tbl3)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (tableVal (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal (msbVal (a :: rest) st)) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hanc_len : (carry.take rest.length).length = rest.length := by simp [hcar, hrlen]
  have hcl0y : cl0 ≠ y := by intro e; subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := by intro e; subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_qrom : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have hu := hcnt u
    have hle := (List.take_sublist rest.length carry).count_le u
    simp only [List.count_cons, List.count_append] at hu ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ yReg ++ carry), u ∉ tmp :=
    fun u hu hmt => by
      have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
      simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ carry), u ∉ yReg :=
    fun u hu hmy => by
      have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
      simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hcl0_not_tmp : cl0 ∉ tmp := hnot_tmp cl0 (by simp)
  have hcl1_not_tmp : cl1 ∉ tmp := hnot_tmp cl1 (by simp)
  have htmp_not_y : ∀ w ∈ tmp, w ∉ yReg := fun w hw => hnot_y w (by simp [hw])
  have hq_not_y : q ∉ yReg := hnot_y q (by simp)
  have hy_not_y : y ∉ yReg := hnot_y y (by simp)
  have hcl0_not_y : cl0 ∉ yReg := hnot_y cl0 (by simp)
  have hcl1_not_y : cl1 ∉ yReg := hnot_y cl1 (by simp)
  have hcar_not_y : ∀ w ∈ carry, w ∉ yReg := fun w hw => hnot_y w (by simp [hw])
  have hcar_not_tmp : ∀ w ∈ carry, w ∉ tmp := fun w hw => hnot_tmp w (by simp [hw])
  have hq_not_tmp : q ∉ tmp := hnot_tmp q (by simp)
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  have haddr_not_y : ∀ w ∈ a :: rest, w ∉ yReg := fun w hw =>
    hnot_y w (by rcases List.mem_cons.mp hw with rfl | hr; { simp }; { simp [hr] })
  have haddr_not_tmp : ∀ w ∈ a :: rest, w ∉ tmp := fun w hw =>
    hnot_tmp w (by rcases List.mem_cons.mp hw with rfl | hr; { simp }; { simp [hr] })
  refine CatHistSim.seq hs123
    (fun h3 _ _ => clQromClear_sim q y cl0 cl1 a hne hcl0y hcl1y rest (carry.take rest.length) tmp hanc_len hnd_qrom hcl0_not_tmp hcl1_not_tmp tbl3 read h3)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hv => hv)
    (fun h3 _ st _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, htmp0, hca, _, _⟩ => by
      let idx := msbVal (a :: rest) st
      have hidx : idx < 2 ^ (rest.length + 1) := msbVal_lt (a :: rest) st
      have hmv_eq : msbVal (a :: rest)
          (setRegVal yReg ((ECDSAAdd.regValue yReg st + tableVal idx) % ECDSAAdd.p)
            (xorWordBasis true tmp (tbl3 idx hidx) h3 st)) = idx := by
        apply msbVal_congr; intro w hw
        rw [setRegVal_outside yReg _ _ w (haddr_not_y w hw),
          xorWordBasis_outside true tmp _ h3 st w (haddr_not_tmp w hw)]
      refine ⟨by rw [setRegVal_outside yReg _ _ q hq_not_y, xorWordBasis_outside true tmp _ h3 st q hq_not_tmp]; exact hq0,
        by rw [setRegVal_outside yReg _ _ y hy_not_y, xorWordBasis_outside true tmp _ h3 st y hy_not_tmp]; exact hy0,
        by rw [setRegVal_outside yReg _ _ cl0 hcl0_not_y, xorWordBasis_outside true tmp _ h3 st cl0 hcl0_not_tmp]; exact hc0,
        by rw [setRegVal_outside yReg _ _ cl1 hcl1_not_y, xorWordBasis_outside true tmp _ h3 st cl1 hcl1_not_tmp]; exact hc1,
        fun w hw => by
          have hwc : w ∈ carry := List.mem_of_mem_take hw
          rw [setRegVal_outside yReg _ _ w (hcar_not_y w hwc), xorWordBasis_outside true tmp _ h3 st w (hcar_not_tmp w hwc)]
          exact hca w hwc,
        fun i => by
          have hti : tmp[i.val] ∉ yReg := htmp_not_y tmp[i.val] (List.getElem_mem i.isLt)
          have htbl3_congr : ∀ (v1 v2 : Nat) (hv1 : v1 < 2 ^ (rest.length + 1)) (hv2 : v2 < 2 ^ (rest.length + 1)),
              v1 = v2 → h3 (tbl3 v1 hv1 i) = h3 (tbl3 v2 hv2 i) := by
            intro v1 v2 hv1 hv2 heq; subst heq; rfl
          rw [setRegVal_outside yReg _ _ _ hti, htbl3_congr _ idx _ hidx hmv_eq]
          exact xorWordBasis_bit_eq tmp htmp_nd s3 (tbl3 idx hidx) h3 st htmp0 i⟩)
    (fun h3 _ st _ _ _ _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
      refine ⟨?_, rfl⟩
      funext u
      by_cases hut : u ∈ tmp
      · rw [zeroWires_mem tmp _ u hut, setRegVal_outside yReg _ st u (htmp_not_y u hut), htmp0 u hut]
      · rw [zeroWires_outside tmp _ u hut]
        by_cases huy : u ∈ yReg
        · exact setRegVal_mem_indep yReg _ _ st u huy
        · rw [setRegVal_outside yReg _ _ u huy, setRegVal_outside yReg _ _ u huy,
            xorWordBasis_outside true tmp _ h3 st u hut])

/-- Exact simulation of `yBlindOneChunk`: updates `yReg` to `(Y + msbVal(a::rest) * base) % p`,
    preserves `tmp = 0`, `carry = 0`, and records `base' = (2^w * base) % p` in `yBlindOneChunkBaseOut`! -/
theorem yBlindOneChunk_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hrlen : rest.length ≤ 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hbase_lt : clVecVal base h < ECDSAAdd.p) :
    CatHistSim y read
      (yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base) h
      (fun h' => clVecVal (yBlindOneChunkBaseOut fk fw tmp yReg carry cout cin zpad rest.length s base) h' =
        (2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw ((msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hcl0y : cl0 ≠ y := by intro e; subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := by intro e; subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl0_not_y : cl0 ∉ yReg := fun hmy => by
    have h1 := List.count_pos_iff.mpr hmy; have h3 := hcnt cl0
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
  have hcl1_not_y : cl1 ∉ yReg := fun hmy => by
    have h1 := List.count_pos_iff.mpr hmy; have h3 := hcnt cl1
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
  let cnt := 2 ^ (rest.length + 1)
  let s1 := s + 256 + 3589 * cnt
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clChunkTableEntry cnt s v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + tmp.length + cnt * (2 * tmp.length + 1) + 4 * (2 ^ rest.length - 1)
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let tableVal : Nat → Nat := fun v => (v * clVecVal base h) % ECDSAAdd.p
  have hs1 : CatHistSim y read (clChunkTableP (n := n) cl0 cl1 cnt s base) h
      (fun h1 => ∀ v (hv : v < cnt), clVecVal (tbl v hv) h1 = tableVal v)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => st) (fun _ _ => false) :=
    (CatHistSim.ofClSpec hcl0y hcl1y (clChunkTableP_spec (n := n) cl0 cl1 hne cnt s base) read h).weaken
      (fun h1 _ htbl1 v hv => by
        dsimp only [tableVal]
        rw [← htbl1 hbase_lt v hv]
        have hcongr : ∀ (m : Nat) (hm : m = 256) (u : ClVec m s1) (w : ClVec 256 s1),
            (∀ i : Fin m, u i = w ⟨i.val, by omega⟩) → clVecVal u h1 = clVecVal w h1 := by
          intro m hm; subst hm; intro u w hu
          apply clVecVal_congr; intro i; exact congrArg h1 (hu i)
        exact hcongr tmp.length htmp (tbl v hv) (clChunkTableEntry cnt s v hv) (fun i => by
          simp only [tbl, Nat.mod_eq_of_lt (show i.val < 256 by omega)]))
      (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  have hs123 := yBlindStage23_sim q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad
    hfk hfw_lo hfw_hi htmp hy hcar hrlen hnd read h
    (clChunkTableP (n := n) cl0 cl1 cnt s base) tbl tableVal (fun _ _ => Nat.mod_lt _ p_pos) hs1
  have hs1234 := yBlindStage4_sim q y cl0 cl1 hne fk fw a rest tmp yReg carry cout cin zpad
    hcar hrlen hnd read h _ tbl3 tableVal _ hs123
  have hs12345 : CatHistSim y read
      (((((clChunkTableP (n := n) cl0 cl1 cnt s base).append (clQromLoad q y a rest (carry.take rest.length) tmp tbl)).append
        (winAddProg q y fk fw tmp yReg carry cout cin zpad)).append
        (clQromClear q y cl0 cl1 a rest (carry.take rest.length) tmp tbl3)).append
        (clMul2PowModP cl0 cl1 (rest.length + 1) s4 (castVec (by omega) base))) h
      (fun h5 => clVecVal (clMul2PowModPOut (rest.length + 1) s4 (castVec (by omega) base)) h5 =
        (2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw ((msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq (V2 := fun _ _ st => st cl0 = false ∧ st cl1 = false) hs1234
      (fun h4 _ _ => CatHistSim.ofClSpec hcl0y hcl1y
        (clMul2PowModP_spec (n := n) cl0 cl1 hne (rest.length + 1) s4 (castVec (by omega) base)) read h4)
      (fun h4 h5 hpr4 _ _ hmul => by
        have hb4 : clVecVal (castVec (show s ≤ s4 by omega) base) h4 = clVecVal base h :=
          clVecVal_castVec (show s ≤ s4 by omega) base h h4 hpr4
        rw [← hb4]; exact hmul (hb4.symm ▸ hbase_lt))
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _, _, _⟩ =>
        And.intro
          (by rw [setRegVal_outside yReg _ st cl0 hcl0_not_y]; exact hc0)
          (by rw [setRegVal_outside yReg _ st cl1 hcl1_not_y]; exact hc1))
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  unfold yBlindOneChunk
  refine (CatHistSim.castEnd (show s4 + 3589 * (rest.length + 1) = s + chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length by
      unfold chunkStepLen; ring) hs12345).weaken
    (fun h' _ hbase => by
      rw [← hbase]; apply clVecVal_congr_end; intro i; rfl)
    (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Exact simulation of `yBlindChunksLoop`: updates `yReg` to
    `(Y + chunksVal chunks st * base) % p` under `GoodChunks fk fw chunks base Y st`! -/
theorem yBlindChunksLoop_sim {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hy_nd : yReg.Nodup)
    (chunks : List (Wire × List Wire))
    (hchunks_len : ∀ ch ∈ chunks, ch.2.length ≤ 256)
    (hchunks_nd : ∀ ch ∈ chunks,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.1 :: (ch.2 ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) :
    ∀ (s : Nat) (base : ClVec 256 s) (h : Fin s → Bool),
      clVecVal base h < ECDSAAdd.p →
      CatHistSim y read
        (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad chunks s base) h
        (fun _ => True)
        (fun _ st =>
          st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
          st cout = false ∧ st cin = false ∧ st zpad = false ∧
          (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
          ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          GoodChunks fk fw chunks (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
        (fun _ st =>
          setRegVal yReg ((ECDSAAdd.regValue yReg st + chunksVal chunks st * clVecVal base h) % ECDSAAdd.p) st)
        (fun _ _ => false) := by
  induction chunks with
  | nil =>
    intro s base h _
    unfold yBlindChunksLoop
    refine (CatHistSim.castEnd _ (CatHistSim.ofDone y read h)).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ st _ _ ⟨_, _, _, _, _, _, _, _, _, hylt, _⟩ => ?_)
    refine ⟨?_, rfl⟩
    simp only [chunksVal, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hylt]
    exact setRegVal_of_basis yReg hy_nd (ECDSAAdd.regValue yReg st) (hy ▸ hylt.trans p_lt_two256) st st rfl (fun _ _ => rfl)
  | cons ch cs ih =>
    rcases ch with ⟨a, rest⟩
    intro s base h hbase_lt
    have hnd_ch := hchunks_nd (a, rest) List.mem_cons_self
    have hrlen := hchunks_len (a, rest) List.mem_cons_self
    have hcnt := List.nodup_iff_count.mp hnd_ch
    have hy_nd : yReg.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ carry), u ∉ yReg :=
      fun u hu hmy => by
        have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
        simp only [List.count_cons, List.count_append] at h1 h3; omega
    have hnot_y_cs : ∀ ch' ∈ cs, ∀ w ∈ ch'.1 :: ch'.2, w ∉ yReg := fun ch' hch' w hw hmy => by
      have hnd' := hchunks_nd ch' (List.mem_cons_of_mem _ hch')
      have hc' := List.nodup_iff_count.mp hnd' w
      have h1 := List.count_pos_iff.mpr hw; have h2 := List.count_pos_iff.mpr hmy
      simp only [List.count_cons, List.count_append] at h1 hc'; omega
    have hstep := yBlindOneChunk_sim (n := n) q y cl0 cl1 hne fk fw a rest tmp yReg carry cout cin zpad base
      hfk hfw_lo hfw_hi htmp hy hcar hrlen hnd_ch read h hbase_lt
    let base' := yBlindOneChunkBaseOut fk fw tmp yReg carry cout cin zpad rest.length s base
    have hrec := fun (h1 : Fin _ → Bool) (hb1 : clVecVal base' h1 = (2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p) =>
      ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
         (fun c hc => hchunks_nd c (List.mem_cons_of_mem _ hc))
         _ base' h1 (hb1.symm ▸ Nat.mod_lt _ p_pos)
    have hgood_cs_congr : ∀ (l : List (Wire × List Wire)) (hdisj : ∀ ch' ∈ l, ∀ w ∈ ch'.1 :: ch'.2, w ∉ yReg)
        (bVal yVal newY : Nat) (st : BasisState),
        GoodChunks fk fw l bVal yVal (setRegVal yReg newY st) ↔ GoodChunks fk fw l bVal yVal st := by
      intro l; induction l with
      | nil => intro _ _ _ _ _; rfl
      | cons c1 l1 ihl =>
        intro hdisj bVal yVal newY st
        have hm1 : msbVal (c1.1 :: c1.2) (setRegVal yReg newY st) = msbVal (c1.1 :: c1.2) st :=
          msbVal_congr (c1.1 :: c1.2) _ st (fun w hw => setRegVal_outside yReg newY st w (hdisj c1 List.mem_cons_self w hw))
        simp only [GoodChunks, hm1]
        exact and_congr_right (fun _ => ihl (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) _ _ newY st)
    have hval_cs_congr : ∀ (l : List (Wire × List Wire)) (hdisj : ∀ ch' ∈ l, ∀ w ∈ ch'.1 :: ch'.2, w ∉ yReg)
        (newY : Nat) (st : BasisState),
        chunksVal l (setRegVal yReg newY st) = chunksVal l st := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons c1 l1 ihl =>
        intro hdisj newY st
        have hm1 : msbVal (c1.1 :: c1.2) (setRegVal yReg newY st) = msbVal (c1.1 :: c1.2) st :=
          msbVal_congr (c1.1 :: c1.2) _ st (fun w hw => setRegVal_outside yReg newY st w (hdisj c1 List.mem_cons_self w hw))
        simp only [chunksVal, hm1, ihl (fun c hc => hdisj c (List.mem_cons_of_mem _ hc)) newY st]
    have hcomb : CatHistSim y read
        ((yBlindOneChunk (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad base).append
          (yBlindChunksLoop (n := n) q y cl0 cl1 fk fw tmp yReg carry cout cin zpad cs
            (s + chunkStepLen fk fw tmp yReg carry cout cin zpad rest.length) base')) h
        (fun _ => True)
        (fun _ st =>
          st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
          st cout = false ∧ st cin = false ∧ st zpad = false ∧
          (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
          ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          GoodChunks fk fw ((a, rest) :: cs) (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
        (fun _ st =>
          setRegVal yReg ((ECDSAAdd.regValue yReg st + chunksVal ((a, rest) :: cs) st * clVecVal base h) % ECDSAAdd.p) st)
        (fun _ _ => false) :=
      CatHistSim.seq hstep (fun h1 _ hb1 => hrec h1 hb1)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc⟩ =>
        ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc.1⟩)
      (fun h1 _ st _ _ hb1 ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc⟩ => by
        let newY := (ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p
        have hnewY_lt : newY < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg newY st) = newY := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hnewY_lt.trans p_lt_two256)]
        refine ⟨by rw [setRegVal_outside yReg _ st q (hnot_y q (by simp))]; exact hq0,
          by rw [setRegVal_outside yReg _ st y (hnot_y y (by simp))]; exact hy0,
          by rw [setRegVal_outside yReg _ st cl0 (hnot_y cl0 (by simp))]; exact hc0,
          by rw [setRegVal_outside yReg _ st cl1 (hnot_y cl1 (by simp))]; exact hc1,
          by rw [setRegVal_outside yReg _ st cout (hnot_y cout (by simp))]; exact hco,
          by rw [setRegVal_outside yReg _ st cin (hnot_y cin (by simp))]; exact hci,
          by rw [setRegVal_outside yReg _ st zpad (hnot_y zpad (by simp))]; exact hzp,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact htmp0 w hw,
          fun w hw => by rw [setRegVal_outside yReg _ st w (hnot_y w (by simp [hw]))]; exact hca w hw,
          hry.symm ▸ hnewY_lt,
          by rw [hb1, hry, hgood_cs_congr cs hnot_y_cs]; exact hgc.2⟩)
      (fun h1 _ st _ _ hb1 _ _ => by
        let newY := (ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st * clVecVal base h) % ECDSAAdd.p) % ECDSAAdd.p
        have hnewY_lt : newY < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg newY st) = newY := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hnewY_lt.trans p_lt_two256)]
        have hmod_arith : (newY + chunksVal cs st * ((2 ^ (rest.length + 1) * clVecVal base h) % ECDSAAdd.p)) % ECDSAAdd.p =
            (ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st + 2 ^ (rest.length + 1) * chunksVal cs st) * clVecVal base h) % ECDSAAdd.p := by
          dsimp only [newY]
          have hcast : (((ECDSAAdd.regValue yReg st + msbVal (a :: rest) st * clVecVal base h % ECDSAAdd.p) % ECDSAAdd.p +
              chunksVal cs st * (2 ^ (rest.length + 1) * clVecVal base h % ECDSAAdd.p) : Nat) : ECDSAAdd.Fp) =
              ((ECDSAAdd.regValue yReg st + (msbVal (a :: rest) st + 2 ^ (rest.length + 1) * chunksVal cs st) * clVecVal base h : Nat) : ECDSAAdd.Fp) := by
            simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]; ring
          have hv := congrArg ZMod.val hcast
          simpa only [ZMod.val_natCast] using hv
        refine ⟨?_, rfl⟩
        rw [setRegVal_setRegVal yReg hy_nd, hry, hval_cs_congr cs hnot_y_cs, hb1, hmod_arith]
        rfl)
    unfold yBlindChunksLoop
    exact (CatHistSim.castEnd _ hcomb).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-! ## Section 4. Coin-Averaged Minkowski `ℓ^2` Bridge (`coin_avg_sqrt_upper`) -/

/-- Minkowski triangle inequality on finite lists of nonneg reals. -/
theorem list_sqrt_sum_sq_add_y {α : Type*} (xs : List α) (f g : α → ℝ)
    (hf : ∀ x ∈ xs, 0 ≤ f x) (hg : ∀ x ∈ xs, 0 ≤ g x) :
    Real.sqrt ((xs.map (fun x => (f x + g x) ^ 2)).sum) ≤
      Real.sqrt ((xs.map (fun x => (f x) ^ 2)).sum) +
      Real.sqrt ((xs.map (fun x => (g x) ^ 2)).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hfx := hf x List.mem_cons_self
    have hgx := hg x List.mem_cons_self
    have hih := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    have hsf : 0 ≤ (xs.map (fun z => (f z) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hsg : 0 ≤ (xs.map (fun z => (g z) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hss : 0 ≤ (xs.map (fun z => (f z + g z) ^ 2)).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have hsq_tail : (xs.map (fun z => (f z + g z) ^ 2)).sum ≤
        (Real.sqrt ((xs.map (fun z => (f z) ^ 2)).sum) + Real.sqrt ((xs.map (fun z => (g z) ^ 2)).sum)) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hih 2
      rwa [Real.sq_sqrt hss] at this
    have h1 : Real.sqrt ((f x + g x) ^ 2 + (xs.map (fun z => (f z + g z) ^ 2)).sum) ≤
        Real.sqrt ((f x + g x) ^ 2 + (Real.sqrt ((xs.map (fun z => (f z) ^ 2)).sum) +
          Real.sqrt ((xs.map (fun z => (g z) ^ 2)).sum)) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add le_rfl hsq_tail)
    have h2 : ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
        Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + Real.sqrt (c ^ 2 + d ^ 2) := by
      intro a b c d ha hb hc hd
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      apply Real.sqrt_le_sqrt
      have hcs : a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ a * c + b * d)]
        apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (a * d - b * c)]
      have hsq1 := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
      have hsq2 := Real.sq_sqrt (show 0 ≤ c ^ 2 + d ^ 2 by positivity)
      nlinarith
    have h3 := h2 (f x) (Real.sqrt ((xs.map (fun z => (f z) ^ 2)).sum))
      (g x) (Real.sqrt ((xs.map (fun z => (g z) ^ 2)).sum))
      hfx (Real.sqrt_nonneg _) hgx (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hsf, Real.sq_sqrt hsg] at h3
    exact h1.trans h3

/-- Coin-averaged `ℓ^2` Minkowski bound: if `M(coin) ≤ (A + B(coin))^2` for each `coin ∈ coins`
    (with `A ≥ 0`, `B(coin) ≥ 0`, `coins.length = 2^m`), then
    `√((1 / 2^m) * ∑_{coin} M(coin)) ≤ A + √((1 / 2^m) * ∑_{coin} B(coin)^2)`. -/
theorem coin_avg_sqrt_le {α : Type*} (coins : List α) (m : Nat) (hlen : coins.length = 2 ^ m)
    (M B : α → ℝ) (A : ℝ) (hA : 0 ≤ A) (hB : ∀ c ∈ coins, 0 ≤ B c)
    (hM : ∀ c ∈ coins, M c ≤ (A + B c) ^ 2) :
    Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map M).sum) ≤
      A + Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map (fun c => (B c) ^ 2)).sum) := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ (2 ^ m : ℝ)⁻¹ := inv_nonneg.mpr hpos.le
  have hsum_le : (coins.map M).sum ≤ (coins.map (fun c => (A + B c) ^ 2)).sum := by
    have haux : ∀ (l : List α), (∀ c ∈ l, M c ≤ (A + B c) ^ 2) →
        (l.map M).sum ≤ (l.map (fun c => (A + B c) ^ 2)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hl; simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hl x List.mem_cons_self) (ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)))
    exact haux coins hM
  have h1 : Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map M).sum) ≤
      Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((coins.map (fun c => (A + B c) ^ 2)).sum) := by
    rw [← Real.sqrt_mul hinv_nn]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le hinv_nn)
  have hmink := list_sqrt_sum_sq_add_y coins (fun _ => A) B (fun _ _ => hA) hB
  have hA_sum : (coins.map (fun _ => A ^ 2)).sum = (2 ^ m : ℝ) * A ^ 2 := by
    have hc : ∀ (l : List α) (r : ℝ), (l.map (fun _ => r)).sum = (l.length : ℝ) * r := by
      intro l r; induction l with
      | nil => simp
      | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
    rw [hc, hlen]; push_cast; rfl
  have h2 : Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((coins.map (fun c => (A + B c) ^ 2)).sum) ≤
      Real.sqrt ((2 ^ m : ℝ)⁻¹) * (Real.sqrt ((2 ^ m : ℝ) * A ^ 2) +
        Real.sqrt ((coins.map (fun c => (B c) ^ 2)).sum)) := by
    rw [← hA_sum]; exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
  have hA_term : Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((2 ^ m : ℝ) * A ^ 2) = A := by
    rw [← Real.sqrt_mul hinv_nn, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Real.sqrt_sq hA]
  have hB_term : Real.sqrt ((2 ^ m : ℝ)⁻¹) * Real.sqrt ((coins.map (fun c => (B c) ^ 2)).sum) =
      Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map (fun c => (B c) ^ 2)).sum) :=
    (Real.sqrt_mul hinv_nn _).symm
  calc Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map M).sum)
      ≤ Real.sqrt ((2 ^ m : ℝ)⁻¹) * (Real.sqrt ((2 ^ m : ℝ) * A ^ 2) +
          Real.sqrt ((coins.map (fun c => (B c) ^ 2)).sum)) := h1.trans h2
    _ = A + Real.sqrt ((2 ^ m : ℝ)⁻¹ * (coins.map (fun c => (B c) ^ 2)).sum) := by
        rw [mul_add, hA_term, hB_term]

/-- Fubini swap on `normSq (restrictState ...)`: if for every `goodX s`, at most `eps * 2^m`
    coins violate `goodC c s`, then the coin-averaged bad mass of `χ` is
    `≤ normSq (restrictState (¬ goodX) χ) + eps * normSq χ`!
    Parameterized by any `restr` matching `Main.restrictState_apply`. -/
theorem coin_avg_bad_normSq_le {α : Type*} (coins : List α) (m : Nat) (hlen : coins.length = 2 ^ m)
    (restr : (BasisState → Prop) → State → State)
    (hrestr : ∀ (P : BasisState → Prop) [DecidablePred P] (φ : State) (s : BasisState),
      restr P φ s = if P s then φ s else 0)
    (goodX : BasisState → Prop) (goodC : α → BasisState → Prop)
    [DecidablePred goodX] [∀ c, DecidablePred (goodC c)]
    (eps : ℝ) (heps : 0 ≤ eps) (χ : State)
    (havg : ∀ s : BasisState, goodX s →
      (coins.map (fun c => if goodC c s then (0 : ℝ) else 1)).sum ≤ (2 ^ m : ℝ) * eps) :
    (2 ^ m : ℝ)⁻¹ * (coins.map (fun c =>
      normSq (restr (fun s => ¬ (goodX s ∧ goodC c s)) χ))).sum ≤
      normSq (restr (fun s => ¬ goodX s) χ) + eps * normSq χ := by
  have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ (2 ^ m : ℝ)⁻¹ := inv_nonneg.mpr hpos.le
  have hnormSq_sum : ∀ (φ : State) (S : Finset BasisState), φ.support ⊆ S →
      normSq φ = ∑ s ∈ S, Complex.normSq (φ s) := by
    intro φ S hsub
    unfold normSq Quantum.inner
    rw [Finsupp.sum_of_support_subset φ hsub _ (fun _ _ => by simp)]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro s _
    have hre : ((starRingEnd ℂ) (φ s) * φ s).re = Complex.normSq (φ s) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hre
  have hrestr_sub : ∀ (P : BasisState → Prop) [DecidablePred P], (restr P χ).support ⊆ χ.support := by
    intro P _ s hs
    simp only [Finsupp.mem_support_iff, hrestr P χ s] at hs ⊢
    intro hz; apply hs; split_ifs <;> simp [hz]
  have hrestr_nsq : ∀ (P : BasisState → Prop) [DecidablePred P],
      normSq (restr P χ) = ∑ s ∈ χ.support, if P s then Complex.normSq (χ s) else 0 := by
    intro P _
    rw [hnormSq_sum _ χ.support (hrestr_sub P)]
    apply Finset.sum_congr rfl; intro s _
    rw [hrestr P χ s]; split_ifs <;> simp
  have hlist_finset : ∀ (l : List α) (f : α → BasisState → ℝ),
      (l.map (fun c => ∑ s ∈ χ.support, f c s)).sum =
        ∑ s ∈ χ.support, (l.map (fun c => f c s)).sum := by
    intro l f; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have hconst_sum : ∀ (l : List α) (r : ℝ), (l.map (fun _ => r)).sum = (l.length : ℝ) * r := by
    intro l r; induction l with
    | nil => simp
    | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
  have hterm_le : ∀ s ∈ χ.support,
      (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum ≤
        (2 ^ m : ℝ) * ((if ¬ goodX s then Complex.normSq (χ s) else 0) + eps * Complex.normSq (χ s)) := by
    intro s _
    have hnn : 0 ≤ Complex.normSq (χ s) := Complex.normSq_nonneg _
    by_cases hgx : goodX s
    · have hmap : (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum =
          (coins.map (fun c => if goodC c s then (0 : ℝ) else 1)).sum * Complex.normSq (χ s) := by
        have hm : ∀ (l : List α), (l.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum =
            (l.map (fun c => if goodC c s then (0 : ℝ) else 1)).sum * Complex.normSq (χ s) := by
          intro l; induction l with
          | nil => simp
          | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, ih, add_mul]
            simp only [hgx, true_and]
            by_cases hgc : goodC c s <;> simp [hgc]
        exact hm coins
      rw [hmap]
      simp only [hgx, not_true_eq_false, ↓reduceIte, zero_add]
      have h1 := mul_le_mul_of_nonneg_right (havg s hgx) hnn
      linarith
    · have hmap : (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum =
          (2 ^ m : ℝ) * Complex.normSq (χ s) := by
        have heq : coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0) =
            coins.map (fun _ => Complex.normSq (χ s)) := by
          apply List.map_congr_left; intro c _; simp [hgx]
        rw [heq, hconst_sum, hlen]; push_cast; rfl
      rw [hmap]
      simp only [hgx, not_false_eq_true, ↓reduceIte]
      have hnonneg : 0 ≤ (2 ^ m : ℝ) * (eps * Complex.normSq (χ s)) := by positivity
      linarith
  have hsum_lhs : (coins.map (fun c => normSq (restr (fun s => ¬ (goodX s ∧ goodC c s)) χ))).sum =
      ∑ s ∈ χ.support, (coins.map (fun c => if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0)).sum := by
    have hcongr : coins.map (fun c => normSq (restr (fun s => ¬ (goodX s ∧ goodC c s)) χ)) =
        coins.map (fun c => ∑ s ∈ χ.support, if ¬ (goodX s ∧ goodC c s) then Complex.normSq (χ s) else 0) := by
      apply List.map_congr_left; intro c _; exact hrestr_nsq _
    rw [hcongr, hlist_finset]
  rw [hsum_lhs, hrestr_nsq (fun s => ¬ goodX s), hnormSq_sum χ χ.support (Finset.Subset.refl _)]
  have hfin_le := Finset.sum_le_sum hterm_le
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hfin_le
  have hmul := mul_le_mul_of_nonneg_left hfin_le hinv_nn
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  exact hmul

end
end ShorECDLP.Entrant.YBlindingMulAdd
end MergePart_YBlindingMulAdd

section MergePart_YBlindingEndToEnd
namespace ShorECDLP.Entrant.YBlindingEndToEnd
open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic ECDSAAdd.Baselines
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

/-! ## Section 1. 42×6b + 1×4b Chunk Splitting (`splitW`, `split6_4`) -/

/-- `msbVal` of a reversed LSB-first register equals `ECDSAAdd.regValue`! -/
theorem msbVal_reverse_eq_regValue (xs : List Wire) (st : BasisState) :
    msbVal xs.reverse st = ECDSAAdd.regValue xs st := by
  have haux : ∀ (l : List Wire), msbVal l.reverse st = ECDSAAdd.regValue l st := by
    intro l; induction l with
    | nil => simp [msbVal, ECDSAAdd.regValue]
    | cons w ws ih =>
      have hmsb_snoc : ∀ (ys : List Wire) (u : Wire),
          msbVal (ys ++ [u]) st = 2 * msbVal ys st + (st u).toNat := by
        intro ys u; induction ys with
        | nil => simp [msbVal]; cases st u <;> rfl
        | cons z zs ihz =>
          simp only [List.cons_append, msbVal, List.length_append, List.length_singleton, ihz, pow_succ']
          cases st z with
          | false => simp
          | true => simp; ring
      rw [List.reverse_cons, hmsb_snoc, ih, ecdsa_regValue_cons]
      cases st w with
      | false => simp
      | true => simp; ring
  exact haux xs

/-- Generic recursive splitter of an LSB-first register into MSB-first chunks of width `≤ w`. -/
def splitW (w : Nat) : Nat → List Wire → List (Wire × List Wire)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, xs =>
    match (xs.take w).reverse with
    | [] => []
    | a :: rest => (a, rest) :: splitW w fuel (xs.drop w)

/-- Optimal `w = 6` split of a 256-bit register into 42 × 6-bit + 1 × 4-bit chunks. -/
def split6_4 (x : List Wire) : List (Wire × List Wire) := splitW 6 43 x

theorem splitW_chunksVal (w : Nat) (hw : 0 < w) :
    ∀ (fuel : Nat) (xs : List Wire) (st : BasisState),
      xs.length ≤ fuel * w →
      chunksVal (splitW w fuel xs) st = ECDSAAdd.regValue xs st := by
  intro fuel; induction fuel with
  | zero =>
    intro xs st hle
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [splitW, chunksVal, ECDSAAdd.regValue]
  | succ f ih =>
    intro xs st hle
    cases xs with
    | nil => simp [splitW, chunksVal, ECDSAAdd.regValue]
    | cons x0 xs' =>
      have htk_ne : (x0 :: xs').take w ≠ [] := by
        cases w with
        | zero => omega
        | succ w' => simp
      have hrev_ne : ((x0 :: xs').take w).reverse ≠ [] := by
        intro h; exact htk_ne (List.reverse_eq_nil_iff.mp h)
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => exact absurd hrev hrev_ne
      | cons a rest =>
        simp only [splitW, hrev, chunksVal]
        have hlen_a : rest.length + 1 = ((x0 :: xs').take w).length := by
          have := congrArg List.length hrev
          simp only [List.length_reverse, List.length_cons] at this
          omega
        have hmsb : msbVal (a :: rest) st = ECDSAAdd.regValue ((x0 :: xs').take w) st := by
          rw [← hrev, msbVal_reverse_eq_regValue]
        by_cases hfull : w ≤ (x0 :: xs').length
        · have htk_len : ((x0 :: xs').take w).length = w := by simp only [List.length_take]; omega
          have hdrop_len : ((x0 :: xs').drop w).length ≤ f * w := by
            simp only [List.length_drop, Nat.succ_mul] at hle ⊢; omega
          rw [ih ((x0 :: xs').drop w) st hdrop_len, hmsb, hlen_a, htk_len]
          have htd := regValue_take_drop (x0 :: xs') w st hfull
          rw [htd.1, htd.2]
          have hd := Nat.div_add_mod (ECDSAAdd.regValue (x0 :: xs') st) (2 ^ w)
          omega
        · have hdrop_nil : (x0 :: xs').drop w = [] := List.drop_eq_nil_of_le (by omega)
          have htk_all : (x0 :: xs').take w = x0 :: xs' := List.take_of_length_le (by omega)
          rw [hdrop_nil, hmsb, htk_all]
          cases f <;> simp [splitW, chunksVal]

theorem splitW_length_le (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire), (splitW w fuel xs).length ≤ fuel := by
  intro fuel; induction fuel with
  | zero => intro _; simp [splitW]
  | succ f ih =>
    intro xs; cases xs with
    | nil => simp [splitW]
    | cons x0 xs' =>
      simp only [splitW]
      cases ((x0 :: xs').take w).reverse with
      | nil => simp
      | cons a rest => simp only [List.length_cons]; have := ih ((x0 :: xs').drop w); omega

theorem splitW_mem_sub (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire) (ch : Wire × List Wire),
      ch ∈ splitW w fuel xs →
      ch.2.length + 1 ≤ w ∧
      (∀ u, (ch.1 :: ch.2).count u ≤ xs.count u) ∧
      (ch.1 :: ch.2).Nodup → True := fun _ _ _ _ _ => trivial

theorem splitW_chunk_props (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire) (ch : Wire × List Wire),
      ch ∈ splitW w fuel xs →
      ch.2.length + 1 ≤ w ∧ ∀ u, (ch.1 :: ch.2).count u ≤ xs.count u := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; simp [splitW] at h
  | succ f ih =>
    intro xs ch hch
    cases xs with
    | nil => simp [splitW] at hch
    | cons x0 xs' =>
      simp only [splitW] at hch
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => rw [hrev] at hch; simp at hch
      | cons a rest =>
        rw [hrev] at hch
        rcases List.mem_cons.mp hch with rfl | htl
        · constructor
          · have hlen := congrArg List.length hrev
            simp only [List.length_reverse, List.length_take, List.length_cons] at hlen
            change rest.length + 1 ≤ w
            omega
          · intro u
            have hc1 : (a :: rest).count u = ((x0 :: xs').take w).count u := by
              rw [← hrev, List.count_reverse]
            rw [hc1]
            exact (List.take_sublist w (x0 :: xs')).count_le u
        · obtain ⟨hl, hcnt⟩ := ih ((x0 :: xs').drop w) ch htl
          exact ⟨hl, fun u => (hcnt u).trans ((List.drop_sublist w (x0 :: xs')).count_le u)⟩

theorem split6_4_chunksVal (x : List Wire) (hx : x.length = 256) (st : BasisState) :
    chunksVal (split6_4 x) st = ECDSAAdd.regValue x st :=
  splitW_chunksVal 6 (by decide) 43 x st (by omega)

theorem split6_4_length_le (x : List Wire) : (split6_4 x).length ≤ 43 :=
  splitW_length_le 6 43 x

theorem split6_4_chunk_props (x : List Wire) (ch : Wire × List Wire) (hch : ch ∈ split6_4 x) :
    ch.2.length ≤ 5 ∧ ∀ u, (ch.1 :: ch.2).count u ≤ x.count u := by
  obtain ⟨h1, h2⟩ := splitW_chunk_props 6 43 x ch hch
  exact ⟨by omega, h2⟩

theorem splitW_tSum_le (w fk fw : Nat) :
    ∀ (fuel : Nat) (xs : List Wire),
      ((splitW w fuel xs).map (fun ch => 8 * (2 ^ (ch.2.length + 1) - 2) + 4 * (256 + (fw - 1) + fk))).sum ≤
        fuel * (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) := by
  intro fuel; induction fuel with
  | zero => intro _; simp [splitW]
  | succ f ih =>
    intro xs; cases xs with
    | nil => simp [splitW]
    | cons x0 xs' =>
      simp only [splitW]
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => simp
      | cons a rest =>
        simp only [List.map_cons, List.sum_cons]
        have hlen := congrArg List.length hrev
        simp only [List.length_reverse, List.length_take, List.length_cons] at hlen
        have hpow : 2 ^ (rest.length + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
        have h8 : 8 * (2 ^ (rest.length + 1) - 2) ≤ 8 * (2 ^ w - 2) :=
          Nat.mul_le_mul_left 8 (Nat.sub_le_sub_right hpow 2)
        have hrec := ih ((x0 :: xs').drop w)
        have hm : (f + 1) * (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) =
            f * (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) + (8 * (2 ^ w - 2) + 4 * (256 + (fw - 1) + fk)) := by ring
        rw [hm]; omega

theorem split6_4_tSum_le (fk fw : Nat) (x : List Wire) :
    ((split6_4 x).map (fun ch => 8 * (2 ^ (ch.2.length + 1) - 2) + 4 * (256 + (fw - 1) + fk))).sum ≤
      43 * (8 * 62 + 4 * (256 + (fw - 1) + fk)) :=
  splitW_tSum_le 6 fk fw 43 x

theorem split6_4_slots_le (fk fw : Nat) (x : List Wire) :
    ((split6_4 x).map (fun ch =>
      6 * (256 + 3589 * 2 ^ (ch.2.length + 1)) +
      (2 ^ (ch.2.length + 1) * 256 + 100 * (2 ^ (ch.2.length + 1) - 1)) +
      (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      (6 * (2 ^ (ch.2.length + 1) * 513) + 3 * 2 ^ (ch.2.length + 1) + 100 * (2 ^ (ch.2.length + 1) - 1)) +
      6 * (3589 * (ch.2.length + 1)))).sum ≤
      43 * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) := by
  have haux : ∀ (cs : List (Wire × List Wire)),
      (∀ ch ∈ cs, ch.2.length ≤ 5) →
      (cs.map (fun ch =>
        6 * (256 + 3589 * 2 ^ (ch.2.length + 1)) +
        (2 ^ (ch.2.length + 1) * 256 + 100 * (2 ^ (ch.2.length + 1) - 1)) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (2 ^ (ch.2.length + 1) * 513) + 3 * 2 ^ (ch.2.length + 1) + 100 * (2 ^ (ch.2.length + 1) - 1)) +
        6 * (3589 * (ch.2.length + 1)))).sum ≤
      cs.length * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) := by
    intro cs; induction cs with
    | nil => intro _; simp
    | cons ch tl ih =>
      intro hle
      have h1 := hle ch List.mem_cons_self
      have hp : 2 ^ (ch.2.length + 1) ≤ 64 :=
        show 2 ^ (ch.2.length + 1) ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide) (by omega)
      have hrec := ih (fun c hc => hle c (List.mem_cons_of_mem _ hc))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [show (tl.length + 1) * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) =
        tl.length * (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) +
        (6 * (256 + 3589 * 64) + (64 * 256 + 100 * 63) +
        (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 3 * 64 + 100 * 63) + 6 * (3589 * 6)) by ring]
      set p2 := 2 ^ (ch.2.length + 1)
      have hp1 : p2 - 1 ≤ 63 := by omega
      omega
  have h1 := haux (split6_4 x) (fun ch hch => (split6_4_chunk_props x ch hch).1)
  exact h1.trans (Nat.mul_le_mul_right _ (split6_4_length_le x))

/-! ## Section 2. Exact Modular Reverse-Subtract (`exactRSub`, `yBlindRSubConst`) -/

/-- Exact canonical modular reverse-subtractor `out ← (src - out) mod p` (`3n - 2 = 766` Tof, `0` failure). -/
def exactRSub (L : MeasuredCanonicalModLayout) (c : Nat) : ECDSAAdd.Program :=
  ECDSAAdd.Arithmetic.notRegister L.out ++
  [ECDSAAdd.Instr.X L.cin] ++
  L.sum ++
  [ECDSAAdd.Instr.X L.cin, ECDSAAdd.Instr.X L.high] ++
  ECDSAAdd.Arithmetic.notRegister L.out ++
  mappedConstAdd (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c ++
  ECDSAAdd.Arithmetic.notRegister L.out ++
  eraseLtChain L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high

private theorem exactRSub_not_physical (r : List Wire) : GatePhysical (ECDSAAdd.Arithmetic.notRegister r) := by
  intro i hi; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hi; trivial

private theorem exactRSub_not_slots (r : List Wire) :
    ECDSAAdd.Challenge.gateSlots (ECDSAAdd.Arithmetic.notRegister r) = r.length := by
  induction r with
  | nil => simp [ECDSAAdd.Arithmetic.notRegister, ECDSAAdd.Challenge.gateSlots]
  | cons w ws ih =>
    simp only [ECDSAAdd.Arithmetic.notRegister, List.map_cons, ECDSAAdd.Challenge.gateSlots,
      List.sum_cons, ECDSAAdd.Challenge.instructionSlots, List.length_cons] at ih ⊢; omega

theorem exactRSub_counts (L : MeasuredCanonicalModLayout) (m c : Nat)
    (hw : L.Widths m) (hm : 0 < m) :
    ECDSAAdd.toffoliCount (exactRSub L c) = 3 * m - 2 ∧
    ECDSAAdd.measurementCount (exactRSub L c) = 3 * m - 1 := by
  have hExt : L.extended.length = m + 1 := by simp [MeasuredCanonicalModLayout.extended, hw.out]
  have hSrc : (mappedRead L.src false ++ [({ wire := none, flip := false } : MappedBit)]).length = m + 1 := by
    simp [mappedRead, hw.src]
  have hSum := mappedAdd_counts (mappedRead L.src false ++ [{ wire := none, flip := false }])
    L.extended L.carry L.cin (hSrc.trans hExt.symm) (by rw [hw.carry, hExt])
  have hcTake : (L.carry.take (L.out.length - 1)).length + 1 = L.out.length := by
    simp [hw.carry, hw.out]; omega
  have hCorr := mappedConstAdd_counts (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c hcTake
  have hEr := eraseLtChain_counts L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high (hw.src.trans hw.out.symm) hcTake
  have hNot := notRegister_counts L.out
  simp only [exactRSub, MeasuredCanonicalModLayout.sum, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount, hNot.1, hNot.2, hSum.1, hSum.2, hCorr.1, hCorr.2, hEr.1, hEr.2]
  rw [hExt, hw.out]; omega

theorem exactRSub_slots (L : MeasuredCanonicalModLayout) (m c : Nat) (hw : L.Widths m) :
    ECDSAAdd.Challenge.gateSlots (exactRSub L c) ≤ 66 * m + 37 := by
  have hs := mappedAdd_gateSlots_le (mappedRead L.src false ++ [{ wire := none, flip := false }]) L.extended L.carry L.cin
  simp only [List.length_append, List.length_cons, List.length_nil, mappedRead_length, hw.src] at hs
  have hm := mappedConst_gateSlots_le (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c
  have hb := eraseLt_gateSlots_le L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high
  have hn := exactRSub_not_slots L.out
  have hx1 : ECDSAAdd.Challenge.gateSlots [ECDSAAdd.Instr.X L.cin] = 1 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [ECDSAAdd.Instr.X L.cin, ECDSAAdd.Instr.X L.high] = 2 := rfl
  simp only [exactRSub, MeasuredCanonicalModLayout.sum, ECDSAAdd.Challenge.gateSlots_append, hn, hx1, hx2]
  rw [hw.out] at hm hb ⊢; rw [hw.src] at hb
  omega

theorem exactRSub_physical (L : MeasuredCanonicalModLayout) (c : Nat) (hn : L.wires.Nodup) :
    GatePhysical (exactRSub L c) := by
  have hcnt := List.nodup_iff_count.mp hn
  have hndSum : (L.cin :: L.extended ++ L.carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended,
      List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
  have hSrcAway : ∀ b ∈ mappedRead L.src false ++ [({ wire := none, flip := false } : MappedBit)],
      ∀ q ∈ b.wire, q ∉ L.cin :: L.extended ++ L.carry := by
    intro b hb q hq bad
    have hqSrc : q ∈ L.src := by
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb; simp at hq; exact hq ▸ hw
      · simp at hb; subst hb; simp at hq
    have h := hcnt q; have a := List.count_pos_iff.mpr hqSrc; have b' := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended,
      List.count_append, List.count_cons, List.count_nil] at h b'; omega
  have hndCorr : (L.cin :: L.out ++ L.carry.take (L.out.length - 1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le u
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
  have hHiAway : ∀ q ∈ (some L.high : Option Wire), q ∉ L.cin :: L.out ++ L.carry.take (L.out.length - 1) := by
    intro q hq bad; have he : q = L.high := by simpa [eq_comm] using hq
    subst he; have h := hcnt L.high; have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le L.high
    have bp := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil,
      beq_self_eq_true, if_true] at h bp; omega
  have hndErase : (L.cin :: L.src ++ L.out ++ L.carry.take (L.out.length - 1)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le u
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at this ⊢; omega
  rw [exactRSub]; simp only [gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨exactRSub_not_physical L.out,
    fun i hi => by simp at hi; subst hi; trivial⟩,
    mappedAdd_physical _ _ _ _ hndSum hSrcAway⟩,
    fun i hi => by simp at hi; rcases hi with rfl | rfl <;> trivial⟩,
    exactRSub_not_physical L.out⟩,
    mappedConstAdd_physical (some L.high) L.out _ L.cin c hndCorr hHiAway⟩,
    exactRSub_not_physical L.out⟩,
    eraseLtChain_physical L.src L.out _ L.cin L.high hndErase⟩

theorem exactRSub_wires (L : MeasuredCanonicalModLayout) (c : Nat) :
    ECDSAAdd.wires (exactRSub L c) ⊆ L.wires.toFinset := by
  have hnot : ECDSAAdd.wires (ECDSAAdd.Arithmetic.notRegister L.out) ⊆ L.wires.toFinset := by
    rw [notRegister_wires]; intro u hu; simp [MeasuredCanonicalModLayout.wires] at hu ⊢; tauto
  have hsum := mappedAdd_wires_subset (mappedRead L.src false ++ [{ wire := none, flip := false }]) L.extended L.carry L.cin
  have hread : mappedWires (mappedRead L.src false ++ [{ wire := none, flip := false }]) = L.src := by
    simp only [mappedWires, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Option.toList_none, List.nil_append, List.append_nil]
    exact mappedRead_wires L.src false
  rw [hread] at hsum
  have hcorr := mappedConstAdd_wires_subset (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c
  have herase := eraseLtChain_wires_subset L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high
  intro u hu
  simp only [exactRSub, MeasuredCanonicalModLayout.sum, ECDSAAdd.wires_append, Finset.mem_union] at hu
  rcases hu with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact hnot h
  · simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires, MeasuredCanonicalModLayout.wires] at h ⊢; tauto
  · have := hsum h; simp [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended] at this ⊢; tauto
  · simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires, MeasuredCanonicalModLayout.wires] at h ⊢; tauto
  · exact hnot h
  · have := hcorr h; have ht : u ∈ L.carry.take (L.out.length - 1) → u ∈ L.carry := List.mem_of_mem_take
    simp [MeasuredCanonicalModLayout.wires] at this ⊢; tauto
  · exact hnot h
  · have := herase h; have ht : u ∈ L.carry.take (L.out.length - 1) → u ∈ L.carry := List.mem_of_mem_take
    simp [MeasuredCanonicalModLayout.wires] at this ⊢; tauto

theorem exactRSub_correct (L : MeasuredCanonicalModLayout) (m c pMod : Nat)
    (hw : L.Widths m) (hn : L.wires.Nodup) (hm : 0 < m)
    (hpc : pMod + c = 2 ^ m) (hcp : 0 < c)
    (A X : Nat) (hA : A < pMod) (hX : X < pMod) (s : ECDSAAdd.State) (ms : List Bool)
    (ha : ECDSAAdd.regValue L.src s.basis = A) (hx : ECDSAAdd.regValue L.out s.basis = X)
    (hh : s.basis L.high = false) (hc : ∀ q ∈ L.carry, s.basis q = false)
    (hi : s.basis L.cin = false) :
    (ECDSAAdd.run (exactRSub L c) ms s).phase = s.phase ∧
    ECDSAAdd.regValue L.out (ECDSAAdd.run (exactRSub L c) ms s).basis = (A + pMod - X) % pMod ∧
    ∀ q, q ∉ L.out → (ECDSAAdd.run (exactRSub L c) ms s).basis q = s.basis q := by
  have hcnt := List.nodup_iff_count.mp hn
  have hndOut : L.out.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [MeasuredCanonicalModLayout.wires, List.count_append] at this; omega
  have hcin_not_out : L.cin ∉ L.out := fun bad => by
    have h := hcnt L.cin; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hhi_not_out : L.high ∉ L.out := fun bad => by
    have h := hcnt L.high; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hcin_ne_hi : L.cin ≠ L.high := fun bad => by
    have h := hcnt L.high
    simp only [MeasuredCanonicalModLayout.wires, bad, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hsrc_not_ext : ∀ q ∈ L.src, q ∉ L.extended := fun q hq bad => by
    have h := hcnt q; have a := List.count_pos_iff.mpr hq; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h b; omega
  have hcarry_not_ext : ∀ q ∈ L.carry, q ∉ L.extended := fun q hq bad => by
    have h := hcnt q; have a := List.count_pos_iff.mpr hq; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h b; omega
  have hcin_not_ext : L.cin ∉ L.extended := fun bad => by
    have h := hcnt L.cin; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h b; omega
  have hsrc_not_out : ∀ q ∈ L.src, q ∉ L.out := fun q hq bad => hsrc_not_ext q hq (by simp [MeasuredCanonicalModLayout.extended, bad])
  have hcarry_not_out : ∀ q ∈ L.carry, q ∉ L.out := fun q hq bad => hcarry_not_ext q hq (by simp [MeasuredCanonicalModLayout.extended, bad])
  have hsrc_ne_cin : ∀ q ∈ L.src, q ≠ L.cin := fun q hq he => by
    subst he; have h := hcnt L.cin; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hsrc_ne_hi : ∀ q ∈ L.src, q ≠ L.high := fun q hq he => by
    subst he; have h := hcnt L.high; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hcarry_ne_cin : ∀ q ∈ L.carry, q ≠ L.cin := fun q hq he => by
    subst he; have h := hcnt L.cin; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  have hcarry_ne_hi : ∀ q ∈ L.carry, q ≠ L.high := fun q hq he => by
    subst he; have h := hcnt L.high; have a := List.count_pos_iff.mpr hq
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h; omega
  rw [exactRSub]
  have hsplit (p q : ECDSAAdd.Program) (r : List Bool) (st : ECDSAAdd.State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) := ⟨_, _, ECDSAAdd.run_append p q r st⟩
  obtain ⟨m17, m8, hr⟩ := hsplit _ _ ms s; rw [hr]; clear hr
  obtain ⟨m16, m7, hr⟩ := hsplit _ _ m17 s; rw [hr]; clear hr
  obtain ⟨m15, m6, hr⟩ := hsplit _ _ m16 s; rw [hr]; clear hr
  obtain ⟨m14, m5, hr⟩ := hsplit _ _ m15 s; rw [hr]; clear hr
  obtain ⟨m13, m4, hr⟩ := hsplit _ _ m14 s; rw [hr]; clear hr
  obtain ⟨m12, m3, hr⟩ := hsplit _ _ m13 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := hsplit _ _ m12 s; rw [hr]; clear hr
  set s1 := ECDSAAdd.run (notRegister L.out) m1 s
  have hs1_eq : s1 = ⟨s.phase, fun w => if w ∈ L.out then !s.basis w else s.basis w⟩ := notRegister_correct L.out hndOut s m1
  have hs1_out : ECDSAAdd.regValue L.out s1.basis = 2 ^ m - 1 - X := by
    rw [hs1_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr L.out _ (fun w => !s.basis w) (fun w hw => by simp [hw]), regValue_complement, hw.out, hx]
  have hs1_off : ∀ q, q ∉ L.out → s1.basis q = s.basis q := fun q hq => by rw [hs1_eq]; simp [hq]
  set s2 := ECDSAAdd.run [.X L.cin] m2 s1
  have hs2_ph : s2.phase = s.phase := by simp [s2, ECDSAAdd.run, hs1_eq]
  have hs2_cin : s2.basis L.cin = true := by simp [s2, ECDSAAdd.run, ECDSAAdd.writeBit, hs1_off L.cin hcin_not_out, hi]
  have hs2_off : ∀ q, q ≠ L.cin → s2.basis q = s1.basis q := fun q hq => by simp [s2, ECDSAAdd.run, ECDSAAdd.writeBit, hq]
  have hs2_out : ECDSAAdd.regValue L.out s2.basis = 2 ^ m - 1 - X := by
    rw [← hs1_out]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq; exact hs2_off q (fun e => hcin_not_out (e ▸ hq))
  have hs2_hi : s2.basis L.high = false := (hs2_off L.high hcin_ne_hi.symm).trans ((hs1_off L.high hhi_not_out).trans hh)
  have hs2_src : ECDSAAdd.regValue L.src s2.basis = A := by
    rw [← ha]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact (hs2_off q (hsrc_ne_cin q hq)).trans (hs1_off q (hsrc_not_out q hq))
  have hs2_carry : ∀ q ∈ L.carry, s2.basis q = false := fun q hq =>
    (hs2_off q (hcarry_ne_cin q hq)).trans ((hs1_off q (hcarry_not_out q hq)).trans (hc q hq))
  set s3 := ECDSAAdd.run L.sum m3 s2
  have hndSum : (L.cin :: (L.extended ++ L.carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have h := hcnt q
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h ⊢; omega
  let bits := mappedRead L.src false ++ [({ wire := none, flip := false } : MappedBit)]
  have hbw : mappedWires bits = L.src := by
    simp only [bits, mappedWires, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Option.toList_none, List.nil_append, List.append_nil]
    exact mappedRead_wires L.src false
  have hSrcAway : ∀ q ∈ mappedWires bits, q ∉ L.cin :: (L.extended ++ L.carry) := by
    rw [hbw]; intro q hq bad; have h := hcnt q; have a := List.count_pos_iff.mpr hq; have b := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, MeasuredCanonicalModLayout.extended, List.count_append, List.count_cons, List.count_nil] at h b; omega
  have hSum := mappedAdd_correct bits L.extended L.carry L.cin hndSum hSrcAway
    (by simp [bits, mappedRead, MeasuredCanonicalModLayout.extended, hw.src, hw.out])
    (by simp [hw.carry, MeasuredCanonicalModLayout.extended, hw.out]) s2 m3 hs2_carry
  have hbitsVal : mappedValue bits s2.basis = A := by
    rw [show bits = mappedRead L.src false ++ [{ wire := none, flip := false }] from rfl, mappedValue_append, mappedRead_value, hs2_src]
    simp [mappedValue, MappedBit.value]
  have hExt2 : ECDSAAdd.regValue L.extended s2.basis = 2 ^ m - 1 - X := by
    rw [L.extended_value m hw, hs2_out, hs2_hi]; simp
  have hSumTotal : ECDSAAdd.regValue L.extended s3.basis = 2 ^ m + A - X := by
    have hv := hSum.2.2; rw [hbitsVal, hExt2, hs2_cin, Bool.toNat_true] at hv
    have hlen : L.extended.length = m + 1 := by simp [MeasuredCanonicalModLayout.extended, hw.out]
    rw [hlen] at hv
    have hlt2 : A + (2 ^ m - 1 - X) + 1 < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have heq : A + (2 ^ m - 1 - X) + 1 = 2 ^ m + A - X := by omega
    rw [heq] at hv hlt2; rw [Nat.mod_eq_of_lt hlt2] at hv; exact hv
  have hDec3 := L.extended_decode m hw s3.basis (2 ^ m + A - X) hSumTotal
  have hs3_ph : s3.phase = s.phase := hSum.1.trans hs2_ph
  have hs3_off : ∀ q, q ∉ L.extended → s3.basis q = s2.basis q := hSum.2.1
  set s4 := ECDSAAdd.run [.X L.cin, .X L.high] m4 s3
  have hs4_ph : s4.phase = s.phase := by simp [s4, ECDSAAdd.run, hs3_ph]
  have hs4_cin : s4.basis L.cin = false := by simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, hcin_ne_hi, hs3_off L.cin hcin_not_ext, hs2_cin]
  have hs4_hi : s4.basis L.high = decide (A < X) := by
    have h3hi : s3.basis L.high = decide (2 ^ m ≤ 2 ^ m + A - X) := hDec3.2
    have hfl : (!decide (2 ^ m ≤ 2 ^ m + A - X)) = decide (A < X) := by
      by_cases hax : A < X
      · rw [decide_eq_false (by omega), decide_eq_true hax]; rfl
      · rw [decide_eq_true (by omega), decide_eq_false hax]; rfl
    simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, hcin_ne_hi.symm, h3hi, hfl]
  have hs4_off : ∀ q, q ≠ L.cin → q ≠ L.high → s4.basis q = s3.basis q := fun q h1 h2 => by simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, h1, h2]
  have hs4_out : ECDSAAdd.regValue L.out s4.basis = (2 ^ m + A - X) % 2 ^ m := by
    rw [← hDec3.1]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs4_off q (fun e => hcin_not_out (e ▸ hq)) (fun e => hhi_not_out (e ▸ hq))
  set s5 := ECDSAAdd.run (notRegister L.out) m5 s4
  have hs5_eq : s5 = ⟨s4.phase, fun w => if w ∈ L.out then !s4.basis w else s4.basis w⟩ := notRegister_correct L.out hndOut s4 m5
  have hs5_out : ECDSAAdd.regValue L.out s5.basis = 2 ^ m - 1 - (2 ^ m + A - X) % 2 ^ m := by
    rw [hs5_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr L.out _ (fun w => !s4.basis w) (fun w hw => by simp [hw]), regValue_complement, hw.out, hs4_out]
  have hs5_off : ∀ q, q ∉ L.out → s5.basis q = s4.basis q := fun q hq => by rw [hs5_eq]; simp [hq]
  have hs5_hi : s5.basis L.high = decide (A < X) := (hs5_off L.high hhi_not_out).trans hs4_hi
  have hs5_cin : s5.basis L.cin = false := (hs5_off L.cin hcin_not_out).trans hs4_cin
  have hs5_carry : ∀ q ∈ L.carry, s5.basis q = false := fun q hq =>
    (hs5_off q (hcarry_not_out q hq)).trans ((hs4_off q (hcarry_ne_cin q hq) (hcarry_ne_hi q hq)).trans
      ((hs3_off q (hcarry_not_ext q hq)).trans (hs2_carry q hq)))
  set s6 := ECDSAAdd.run (mappedConstAdd (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c) m6 s5
  have hndCorr : (L.cin :: (L.out ++ L.carry.take (L.out.length - 1))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have h := hcnt q
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le q
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at h ⊢; omega
  have hHiAway : ∀ q ∈ (some L.high : Option Wire), q ∉ L.cin :: (L.out ++ L.carry.take (L.out.length - 1)) := by
    intro q hq bad; have he : q = L.high := by simpa [eq_comm] using hq
    subst he; have h := hcnt L.high; have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le L.high
    have bp := List.count_pos_iff.mpr bad
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, if_true] at h bp; omega
  have hcTake : (L.carry.take (L.out.length - 1)).length + 1 = L.out.length := by simp [hw.carry, hw.out]; omega
  have hCorr := mappedConstAdd_correct (some L.high) L.out (L.carry.take (L.out.length - 1)) L.cin c
    hndCorr hHiAway hcTake (by rw [hw.out]; omega) s5 m6 (fun q hq => hs5_carry q (List.mem_of_mem_take hq))
  have hs6_ph : s6.phase = s.phase := hCorr.1.trans (by rw [hs5_eq]; exact hs4_ph)
  have hs6_off : ∀ q, q ∉ L.out → s6.basis q = s5.basis q := hCorr.2.1
  have hs6_out : ECDSAAdd.regValue L.out s6.basis = 2 ^ m - 1 - (A + pMod - X) % pMod := by
    have hv : ECDSAAdd.regValue L.out s6.basis = _ := hCorr.2.2
    simp only [mappedEnabled, Option.map_some, Option.getD_some, hs5_hi, hs5_out, hs5_cin, Bool.toNat_false, Nat.add_zero, hw.out] at hv
    by_cases hax : A < X
    · have hmod1 : (2 ^ m + A - X) % 2 ^ m = 2 ^ m + A - X := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (A + pMod - X) % pMod = A + pMod - X := Nat.mod_eq_of_lt (by omega)
      rw [decide_eq_true hax, hmod1] at hv; rw [hmod2]; simp only [↓reduceIte] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hmod1 : (2 ^ m + A - X) % 2 ^ m = A - X := by
        rw [Nat.mod_eq_sub_mod (by omega), show 2 ^ m + A - X - 2 ^ m = A - X by omega, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (A + pMod - X) % pMod = A - X := by
        rw [Nat.mod_eq_sub_mod (by omega), show A + pMod - X - pMod = A - X by omega, Nat.mod_eq_of_lt (by omega)]
      rw [decide_eq_false hax, hmod1] at hv; rw [hmod2]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hv
  set s7 := ECDSAAdd.run (notRegister L.out) m7 s6
  have hs7_eq : s7 = ⟨s6.phase, fun w => if w ∈ L.out then !s6.basis w else s6.basis w⟩ := notRegister_correct L.out hndOut s6 m7
  have hs7_out : ECDSAAdd.regValue L.out s7.basis = (A + pMod - X) % pMod := by
    rw [hs7_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr L.out _ (fun w => !s6.basis w) (fun w hw => by simp [hw]), regValue_complement, hw.out, hs6_out]
    have hlt : (A + pMod - X) % pMod < pMod := Nat.mod_lt _ (by omega); omega
  have hs7_off : ∀ q, q ∉ L.out → s7.basis q = s6.basis q := fun q hq => by rw [hs7_eq]; simp [hq]
  have hs7_hi : s7.basis L.high = decide (A < X) := (hs7_off L.high hhi_not_out).trans ((hs6_off L.high hhi_not_out).trans hs5_hi)
  have hs7_cin : s7.basis L.cin = false := (hs7_off L.cin hcin_not_out).trans ((hs6_off L.cin hcin_not_out).trans hs5_cin)
  have hs7_carry : ∀ q ∈ L.carry, s7.basis q = false := fun q hq =>
    (hs7_off q (hcarry_not_out q hq)).trans ((hs6_off q (hcarry_not_out q hq)).trans (hs5_carry q hq))
  have hs7_src : ECDSAAdd.regValue L.src s7.basis = A := by
    rw [← hs2_src]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact (hs7_off q (hsrc_not_out q hq)).trans ((hs6_off q (hsrc_not_out q hq)).trans
      ((hs5_off q (hsrc_not_out q hq)).trans ((hs4_off q (hsrc_ne_cin q hq) (hsrc_ne_hi q hq)).trans (hs3_off q (hsrc_not_ext q hq)))))
  have hndErase : (L.high :: L.cin :: (L.src ++ L.out ++ L.carry.take (L.out.length - 1))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have h := hcnt q
    have ht := (List.take_sublist (L.out.length - 1) L.carry).count_le q
    simp only [MeasuredCanonicalModLayout.wires, List.count_append, List.count_cons, List.count_nil] at h ⊢; omega
  have hpred : s7.basis L.high = decide (ECDSAAdd.regValue L.src s7.basis < ECDSAAdd.regValue L.out s7.basis + (s7.basis L.cin).toNat) := by
    rw [hs7_hi, hs7_src, hs7_out, hs7_cin, Bool.toNat_false, Nat.add_zero]
    by_cases hax : A < X
    · have hmod : (A + pMod - X) % pMod = A + pMod - X := Nat.mod_eq_of_lt (by omega)
      rw [hmod, decide_eq_true hax, decide_eq_true (by omega)]
    · have hmod : (A + pMod - X) % pMod = A - X := by
        rw [Nat.mod_eq_sub_mod (by omega), show A + pMod - X - pMod = A - X by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, decide_eq_false hax, decide_eq_false (by omega)]
  have hEr := eraseLtChain_correct L.src L.out (L.carry.take (L.out.length - 1)) L.cin L.high
    hndErase (hw.src.trans hw.out.symm) hcTake s7 m8 (fun q hq => hs7_carry q (List.mem_of_mem_take hq)) hpred
  rw [hEr]
  refine ⟨by rw [hs7_eq]; exact hs6_ph, ?_, ?_⟩
  · rw [← hs7_out]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    simp [ECDSAAdd.writeBit, show q ≠ L.high by intro e; exact hhi_not_out (e ▸ hq)]
  · intro q hq
    by_cases hqh : q = L.high
    · rw [hqh]; simp [ECDSAAdd.writeBit, hh]
    · simp only [ECDSAAdd.writeBit, Function.update_of_ne hqh]
      by_cases hqc : q = L.cin
      · rw [hqc, hs7_cin, hi]
      · exact (hs7_off q hq).trans ((hs6_off q hq).trans
          ((hs5_off q hq).trans ((hs4_off q hqc hqh).trans
            ((hs3_off q (by simp [MeasuredCanonicalModLayout.extended, hq, hqh])).trans
              ((hs2_off q hqc).trans (hs1_off q hq))))))

/-- Compiled `exactRSub` via `CatFn.compileProg`, keeping `rsubMeas` irreducible for fast elaboration. -/
def rsubLayout (tmp yReg carry : List Wire) (cout cin zpad : Wire) : MeasuredCanonicalModLayout :=
  { src := tmp, out := yReg, carry := carry, high := cout, cin := cin, flag := zpad }

def exactRSubMeas (tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  let P := exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat
  ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P)

def exactRSubProg {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    Straight n s (s + exactRSubMeas tmp yReg carry cout cin zpad) :=
  castStraight (by
    have hf := CatProg.compileProg_finish (n := n) (start := s) q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
    unfold exactRSubMeas; dsimp only; omega)
    (CatProg.compileProg (n := n) (start := s) q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)).prog

attribute [local irreducible] exactRSubMeas exactRSubProg

/-- Reindex a `ClVec 256 s` to `ClVec tmp.length s` when `tmp.length = 256`. -/
def vec256ToTmp {m s : Nat} (hm : m = 256) (v : ClVec 256 s) : ClVec m s :=
  fun i => v ⟨i.val, hm ▸ i.isLt⟩

theorem clVecVal_vec256ToTmp {m s : Nat} (hm : m = 256) (v : ClVec 256 s) (h : Fin s → Bool) :
    clVecVal (vec256ToTmp hm v) h = clVecVal v h := by
  subst hm; rfl

/-- Exact classical-constant modular reverse-subtract: `yReg ← (k - Y) % p` (`766` Tof, `0` failure!). -/
def yBlindExactRSub {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s) :
    Straight n s (s + exactRSubMeas tmp yReg carry cout cin zpad) :=
  let kv := vec256ToTmp htmp kVec
  ((clLoadWord tmp kv).append (exactRSubProg q y tmp yReg carry cout cin zpad)).append
    (clLoadWord tmp (castVec (by omega) kv))

theorem exactRSubProg_wf {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hLnd : (rsubLayout tmp yReg carry cout cin zpad).wires.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hqy : q ≠ y := by intro e; subst e; have := hcnt q; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hq_not : q ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt q
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  have hy_not : y ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt y
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    intro e1 e2 heq p hp; subst heq; exact hp
  exact hcast _ _ (CatProg.compileProg_wellFormed q y _ hq_not hy_not hqy (exactRSub_physical _ cNat hLnd))

theorem exactRSubProg_tCount {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).instantiate read h).tCount ≤ 4 * 766 := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  have h1 := CatProg.compileProg_tCount q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) read h
  have h2 := toffoliCount_normalizeProgram_le (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
  have hc := (exactRSub_counts (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ⟨htmp, hy, hcar⟩ (by decide)).1
  omega

theorem exactRSubProg_slots {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).gateSlots ≤ 12 * (66 * 256 + 37) + 72 * 766 := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  have hle := CatProg.compileProg_slots (n := n) (start := s) q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
  have hsl := exactRSub_slots (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ⟨htmp, hy, hcar⟩
  have htc := (exactRSub_counts (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ⟨htmp, hy, hcar⟩ (by decide)).1
  omega

theorem exactRSubProg_removed {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    removed 21 (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad) = 0 := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]; exact CatProg.compileProg_removed18 q y _

theorem exactRSubProg_wires {n s : Nat} (q y : Wire) (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad) ⊆ S := by
  rw [exactRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  refine CatProg.compileProg_wires q y _ S ?_ hq hyS
  intro u hu
  have hm := List.mem_toFinset.mp (exactRSub_wires _ cNat hu)
  apply List.mem_toFinset.mpr; apply hsub
  simp [rsubLayout, MeasuredCanonicalModLayout.wires] at hm ⊢; tauto

theorem exactRSubProg_sim {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧
        (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hLnd : (rsubLayout tmp yReg carry cout cin zpad).wires.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hqy : q ≠ y := by intro e; subst e; have := hcnt q; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hq_not : q ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt q
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  have hy_not : y ∉ ECDSAAdd.wires (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat) := fun hm => by
    have h1 := List.mem_toFinset.mp (exactRSub_wires _ cNat hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt y
    simp only [rsubLayout, MeasuredCanonicalModLayout.wires, List.count_cons, List.count_append, List.count_nil, beq_self_eq_true, if_true] at h2 h3; omega
  have hcomp := CatHistSim.ofCompileProg q y (exactRSub (rsubLayout tmp yReg carry cout cin zpad) cNat)
    hq_not hy_not hqy (exactRSub_physical _ cNat hLnd) read h
    (fun st => st cout = false ∧ st cin = false ∧ (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p)
    (fun st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
    (fun _ => false)
    (fun st ms ⟨hco, hci, hca, htm, hyl⟩ => by
      have hc := exactRSub_correct (rsubLayout tmp yReg carry cout cin zpad) 256 cNat ECDSAAdd.p
        ⟨htmp, hy, hcar⟩ hLnd (by decide) p_add_cNat (by unfold cNat; decide)
        (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st) htm hyl ⟨false, st⟩ ms rfl rfl hco hca hci
      refine ⟨hc.1, ?_⟩
      exact setRegVal_of_basis yReg hy_nd _ (hy ▸ (Nat.mod_lt _ p_pos).trans p_lt_two256)
        st (ECDSAAdd.run _ ms ⟨false, st⟩).basis hc.2.1 hc.2.2)
  rw [exactRSubProg]
  exact (CatHistSim.castEnd _ hcomp).weaken (fun _ _ _ => trivial)
    (fun _ _ _ ⟨hq0, hy0, hco, hci, hca, htm, hyl⟩ => ⟨hq0, hy0, hco, hci, hca, htm, hyl⟩)
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

theorem yBlindExactRSub_wf {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec).WellFormed :=
  straight_append_wf
    (straight_append_wf (clLoadWord_wf tmp _) (exactRSubProg_wf q y tmp yReg carry cout cin zpad hnd))
    (clLoadWord_wf tmp _)

theorem yBlindExactRSub_tCount {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec).instantiate read h).tCount ≤ 4 * 766 := by
  unfold yBlindExactRSub
  have h1 : ((clLoadWord (n := n) tmp (vec256ToTmp htmp kVec)).instantiate read h).tCount ≤ 0 := by rw [clLoadWord_tCount]
  have h2 : ∀ h1, ((exactRSubProg (n := n) (s := s) q y tmp yReg carry cout cin zpad).instantiate read h1).tCount ≤ 4 * 766 :=
    fun h1 => exactRSubProg_tCount q y tmp yReg carry cout cin zpad htmp hy hcar read h1
  have h3 : ∀ h2 : Fin (s + exactRSubMeas tmp yReg carry cout cin zpad) → Bool,
      ((clLoadWord (n := n) tmp (castVec (by omega) (vec256ToTmp htmp kVec))).instantiate read h2).tCount ≤ 0 :=
    fun h2 => by rw [clLoadWord_tCount]
  exact (straight_append_tCount_le _ _ read h _ _ (straight_append_tCount_le _ _ read h _ _ h1 h2) h3).trans (by omega)

theorem yBlindExactRSub_slots {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s) :
    (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec).gateSlots ≤
      2 * 256 + 12 * (66 * 256 + 37) + 72 * 766 := by
  unfold yBlindExactRSub
  rw [straight_append_gateSlots, straight_append_gateSlots, clLoadWord_slots, clLoadWord_slots, htmp]
  have h2 := exactRSubProg_slots (n := n) (s := s) q y tmp yReg carry cout cin zpad htmp hy hcar; omega

theorem yBlindExactRSub_removed {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s) :
    removed 21 (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec) = 0 := by
  unfold yBlindExactRSub
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    clLoadWord_removed, clLoadWord_removed, exactRSubProg_removed]

theorem yBlindExactRSub_wires {n s : Nat} (q y : Wire) (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec) ⊆ S := by
  unfold yBlindExactRSub; intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])
    · exact exactRSubProg_wires q y tmp yReg carry S cout cin zpad hq hyS hsub hu
  · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])

theorem yBlindExactRSub_sim {n s : Nat} (q y : Wire) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindExactRSub (n := n) q y tmp yReg carry cout cin zpad htmp kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cout :: cin :: zpad :: (yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hdisj_yt : ∀ u ∈ yReg, u ∉ tmp := fun u hu => hnot_tmp u (by simp [hu])
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  let kv := vec256ToTmp htmp kVec
  have hkv_val : clVecVal kv h = clVecVal kVec h := clVecVal_vec256ToTmp htmp kVec h
  have hcast_xor : ∀ (e : Nat) (hle : s ≤ e) (h' : Fin e → Bool)
      (hpr : ∀ i : Fin s, h' (Fin.castLE hle i) = h i) (st : BasisState),
      xorWordBasis true tmp (castVec hle kv) h' st = xorWordBasis true tmp kv h st := by
    intro e hle h' hpr st
    have hg : ∀ (ws : List Wire) (v : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws (castVec hle v) h' s0 = xorWordBasis true ws v h s0 := by
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih => intro v s0; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
    exact hg tmp kv st
  unfold yBlindExactRSub
  have hp12 : CatHistSim y read ((clLoadWord (n := n) tmp kv).append (exactRSubProg q y tmp yReg carry cout cin zpad)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) (xorWordBasis true tmp kv h st))
      (fun _ _ => false) := by
    refine CatHistSim.seq (clLoadWord_sim y tmp hy_not_tmp kv read h)
      (fun h1 _ h1eq => h1eq ▸ exactRSubProg_sim q y tmp yReg carry cout cin zpad htmp hy hcar hnd read h)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun h1 _ st _ _ h1eq ⟨hq0, hy0, hco, hci, htmp0, hca, hylt⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kv h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kv h st u (hdisj_yt u hu))
        refine ⟨(xorWordBasis_outside true tmp kv h st q (hnot_tmp q (by simp))).trans hq0,
          (xorWordBasis_outside true tmp kv h st y hy_not_tmp).trans hy0,
          (xorWordBasis_outside true tmp kv h st cout (hnot_tmp cout (by simp))).trans hco,
          (xorWordBasis_outside true tmp kv h st cin (hnot_tmp cin (by simp))).trans hci,
          fun w hw => (xorWordBasis_outside true tmp kv h st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kv h st htmp0, hkv_val]; exact hk_lt,
          hy_same.symm ▸ hylt⟩)
      (fun h1 _ st _ _ h1eq _ ⟨_, _, _, _, htmp0, _, _⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kv h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kv h st u (hdisj_yt u hu))
        rw [xorWordBasis_clean_regValue tmp htmp_nd s kv h st htmp0, hkv_val, hy_same]
        exact ⟨rfl, rfl⟩)
  exact CatHistSim.seq hp12 (fun h2 _ _ => clLoadWord_sim y tmp hy_not_tmp (castVec (by omega) kv) read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h1 h2 st hpr1 _ _ h2eq _ => by
      rw [h2eq, hcast_xor _ (by omega) h1 hpr1,
        setRegVal_xorWordBasis_comm tmp yReg hdisj_yt s kv h _ (xorWordBasis true tmp kv h st),
        xorWordBasis_involution tmp htmp_nd s kv h st]
      exact ⟨rfl, rfl⟩)


/-! ## Windowed Modular Reverse-Subtraction `windowedModRSub` (`256 + (fw - 1) + fk` Tof) -/

/-- Sufficient condition for `(fk, fw)` windowed modular reverse-subtraction `y ← (Tmp - Y) mod p`:
    1. Bottom-`fw` fold safety on `D = (Tmp - Y) mod p`: `D % 2^fw + cNat < 2^fw`,
    2. Top-`fk` borrow-uncomputation safety on `Y`: `Y + 2^(256 - fk) ≤ p`.
    Note: NO `cNat` gap condition and ONLY one-sided `fk` condition! -/
def GoodWindowedRSub (fk fw : Nat) (Tmp Y : Nat) : Prop :=
  ((Tmp + ECDSAAdd.p - Y) % ECDSAAdd.p) % 2 ^ fw + cNat < 2 ^ fw ∧
  Y + 2 ^ (256 - fk) ≤ ECDSAAdd.p

instance (fk fw Tmp Y : Nat) : Decidable (GoodWindowedRSub fk fw Tmp Y) := by
  unfold GoodWindowedRSub; infer_instance

/-- Pure arithmetic soundness of `windowedModRSub` under `GoodWindowedRSub`. -/
theorem windowedModRSub_arith_exact {fk fw Tmp Y : Nat}
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : fw ≤ 256)
    (hTmp : Tmp < ECDSAAdd.p) (hY : Y < ECDSAAdd.p)
    (hgood : GoodWindowedRSub fk fw Tmp Y) :
    let sum257 := Tmp + (2 ^ 256 - 1 - Y) + 1
    let cout : Bool := !(decide (2 ^ 256 ≤ sum257))
    let r := sum257 % 2 ^ 256
    let lo_new := 2 ^ fw - 1 - ((2 ^ fw - 1 - r % 2 ^ fw + if cout then cNat else 0) % 2 ^ fw)
    let y_out := (r / 2 ^ fw) * 2 ^ fw + lo_new
    y_out = (Tmp + ECDSAAdd.p - Y) % ECDSAAdd.p ∧
    decide (Tmp / 2 ^ (256 - fk) < y_out / 2 ^ (256 - fk)) = cout := by
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  obtain ⟨hlo, htop⟩ := hgood
  have hcfw : cNat < 2 ^ fw := by
    have h1 : cNat < 2 ^ 34 := by unfold cNat; decide
    have h2 : 2 ^ 34 ≤ 2 ^ fw := Nat.pow_le_pow_right (by decide) hfw_lo
    omega
  have hpow_pos : 0 < 2 ^ fw := Nat.two_pow_pos fw
  have hshift_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos (256 - fk)
  dsimp only
  by_cases hc : Y ≤ Tmp
  · -- `Y ≤ Tmp`: `sum257 = 2^256 + (Tmp - Y) ≥ 2^256`, `cout = false`, `r = Tmp - Y = D`
    have hge : 2 ^ 256 ≤ Tmp + (2 ^ 256 - 1 - Y) + 1 := by omega
    have hcout : (!decide (2 ^ 256 ≤ Tmp + (2 ^ 256 - 1 - Y) + 1)) = false := by
      rw [decide_eq_true hge]; rfl
    rw [hcout]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hD : (Tmp + ECDSAAdd.p - Y) % ECDSAAdd.p = Tmp - Y := by
      have hsub : Tmp + ECDSAAdd.p - Y = (Tmp - Y) + ECDSAAdd.p := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hr : (Tmp + (2 ^ 256 - 1 - Y) + 1) % 2 ^ 256 = Tmp - Y := by
      have hsub : Tmp + (2 ^ 256 - 1 - Y) + 1 = (Tmp - Y) + 2 ^ 256 := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hr, hD]
    have hlt_fw : (Tmp - Y) % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ hpow_pos
    have hmod_inv : (2 ^ fw - 1 - (Tmp - Y) % 2 ^ fw) % 2 ^ fw = 2 ^ fw - 1 - (Tmp - Y) % 2 ^ fw :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod_inv]
    have hdiv := Nat.div_add_mod (Tmp - Y) (2 ^ fw)
    have hy_out : (Tmp - Y) / 2 ^ fw * 2 ^ fw + (2 ^ fw - 1 - (2 ^ fw - 1 - (Tmp - Y) % 2 ^ fw)) = Tmp - Y := by
      rw [Nat.mul_comm]; omega
    refine ⟨hy_out, ?_⟩
    rw [hy_out, decide_eq_false_iff_not, Nat.not_lt]
    exact Nat.div_le_div_right (by omega)
  · -- `Tmp < Y`: `sum257 = 2^256 - (Y - Tmp) < 2^256`, `cout = true`, `r = D + cNat`
    have hltY : Tmp < Y := by omega
    have hlt256 : Tmp + (2 ^ 256 - 1 - Y) + 1 < 2 ^ 256 := by omega
    have hcout : (!decide (2 ^ 256 ≤ Tmp + (2 ^ 256 - 1 - Y) + 1)) = true := by
      rw [decide_eq_false (by omega : ¬ (2 ^ 256 ≤ Tmp + (2 ^ 256 - 1 - Y) + 1))]; rfl
    rw [hcout]; simp only [↓reduceIte]
    have hD : (Tmp + ECDSAAdd.p - Y) % ECDSAAdd.p = Tmp + ECDSAAdd.p - Y :=
      Nat.mod_eq_of_lt (by omega)
    set D := Tmp + ECDSAAdd.p - Y
    rw [hD] at hlo ⊢
    have hr : (Tmp + (2 ^ 256 - 1 - Y) + 1) % 2 ^ 256 = D + cNat := by
      rw [Nat.mod_eq_of_lt hlt256]; omega
    rw [hr]
    have hD_split : D = 2 ^ fw * (D / 2 ^ fw) + D % 2 ^ fw := (Nat.div_add_mod D (2 ^ fw)).symm
    have hr_div : (D + cNat) / 2 ^ fw = D / 2 ^ fw := by
      have h1 : D + cNat = (D % 2 ^ fw + cNat) + 2 ^ fw * (D / 2 ^ fw) := by omega
      rw [h1, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo, Nat.zero_add]
    have hr_mod : (D + cNat) % 2 ^ fw = D % 2 ^ fw + cNat := by
      have h1 : D + cNat = (D % 2 ^ fw + cNat) + 2 ^ fw * (D / 2 ^ fw) := by omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
    rw [hr_div, hr_mod]
    have hsub_add : 2 ^ fw - 1 - (D % 2 ^ fw + cNat) + cNat = 2 ^ fw - 1 - D % 2 ^ fw := by omega
    rw [hsub_add, Nat.mod_eq_of_lt (by omega)]
    have hD_mod_lt : D % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ hpow_pos
    have hy_out : D / 2 ^ fw * 2 ^ fw + (2 ^ fw - 1 - (2 ^ fw - 1 - D % 2 ^ fw)) = D := by
      rw [Nat.mul_comm]; omega
    refine ⟨hy_out, ?_⟩
    rw [hy_out, decide_eq_true_iff]
    have hdiff : Tmp + 2 ^ (256 - fk) ≤ D := by omega
    have hdiv_le : (Tmp + 2 ^ (256 - fk)) / 2 ^ (256 - fk) ≤ D / 2 ^ (256 - fk) :=
      Nat.div_le_div_right hdiff
    rw [Nat.add_div_right _ hshift_pos] at hdiv_le
    omega

/-- Windowed modular reverse-subtraction circuit: computes `y ← (tmp - y) mod p` using
    `256 + (fw - 1) + fk` Toffolis (vs `766` for `exactRSub`), reusing the exact same wires! -/
def windowedModRSub (fk fw : Nat) (tmp y carry : List Wire) (cout cin zpad : Wire) : ECDSAAdd.Program :=
  ECDSAAdd.Arithmetic.notRegister y ++
  [ECDSAAdd.Instr.X cin] ++
  addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin ++
  [ECDSAAdd.Instr.X cin, ECDSAAdd.Instr.X cout] ++
  ECDSAAdd.Arithmetic.notRegister (y.take fw) ++
  maskedAddConst cout ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin cNat ++
  ECDSAAdd.Arithmetic.notRegister (y.take fw) ++
  compareLt none (tmp.drop (256 - fk)) (y.drop (256 - fk)) (carry.take fk) cin cout

theorem windowedModRSub_counts {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.toffoliCount (windowedModRSub fk fw tmp y carry cout cin zpad) = 256 + (fw - 1) + fk ∧
    ECDSAAdd.measurementCount (windowedModRSub fk fw tmp y carry cout cin zpad) = 256 + (fw - 1) + fk := by
  have h1 := addInPlace_counts (tmp ++ [zpad]) (y ++ [cout]) carry cin
    (by simp [htmp, hy]) (by simp [hy, hcar])
  have h2 := maskedAddConst_counts cout cin ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cNat
    (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
  have h3 := compareLt_counts none (tmp.drop (256 - fk)) (y.drop (256 - fk)) (carry.take fk) cin cout
    (by simp [htmp, hy]) (by simp [hcar, hy]; omega)
  have hn1 := notRegister_counts y
  have hn2 := notRegister_counts (y.take fw)
  simp only [windowedModRSub, ECDSAAdd.toffoliCount_append, ECDSAAdd.measurementCount_append,
    ECDSAAdd.toffoliCount, ECDSAAdd.measurementCount, hn1.1, hn1.2, hn2.1, hn2.2,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2.1, List.length_append, List.length_singleton,
    List.length_take, List.length_drop, htmp, hy, hcar, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  omega

theorem windowedModRSub_slots {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.Challenge.gateSlots (windowedModRSub fk fw tmp y carry cout cin zpad) ≤
      12 * 257 + 16 * fw + 12 * fk + 263 := by
  have h1 := ECDSAAdd.Baselines.addInPlace_gateSlots_le (tmp ++ [zpad]) (y ++ [cout]) carry cin
  have hm := ECDSAAdd.Baselines.maskedConstant_gateSlots_le cout ((carry.drop fw).take fw) cNat
  have h2 := ECDSAAdd.Baselines.addInPlace_gateSlots_le ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
  have h3 := ECDSAAdd.Baselines.compareLt_gateSlots_le none (tmp.drop (256 - fk)) (y.drop (256 - fk)) (carry.take fk) cin cout
  have hn1 := exactRSub_not_slots y
  have hn2 := exactRSub_not_slots (y.take fw)
  have hx1 : ECDSAAdd.Challenge.gateSlots [ECDSAAdd.Instr.X cin] = 1 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [ECDSAAdd.Instr.X cin, ECDSAAdd.Instr.X cout] = 2 := rfl
  simp only [windowedModRSub, maskedAddConst, ECDSAAdd.Challenge.gateSlots_append, hn1, hn2, hx1, hx2]
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, htmp, hy, hcar] at h1 hm h2 h3 ⊢
  omega

theorem windowedModRSub_physical {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hnd : (cout :: cin :: zpad :: (tmp ++ y ++ carry)).Nodup)
    (hfw_hi : 2 * fw ≤ 256) (hcar : carry.length = 256) :
    ECDSAAdd.Arithmetic.GatePhysical (windowedModRSub fk fw tmp y carry cout cin zpad) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have h1 : (cin :: (tmp ++ [zpad]) ++ (y ++ [cout]) ++ carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have := hcnt q
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hct_nd : (carry.drop fw).take fw ⊆ carry := fun q hq =>
    List.mem_of_mem_drop (List.mem_of_mem_take hq)
  have hcout_not : cout ∉ (carry.drop fw).take fw := fun hm => by
    have h1 := List.count_pos_iff.mpr (hct_nd hm); have h2 := hcnt cout
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have h2_nd : (cin :: ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1))).Nodup := by
    have hc_nd : carry.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hy_nd : y.Nodup := by
      apply List.nodup_iff_count.mpr; intro u; have := hcnt u
      simp only [List.count_cons, List.count_append] at this ⊢; omega
    have hdisj : List.Disjoint ((carry.drop fw).take fw) (carry.take (fw - 1)) := by
      intro q hq1 hq2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hq2
      simp only [List.length_take, List.length_drop, hcar] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hidx := (List.Nodup.getElem_inj_iff hc_nd).mp heq; omega
    have hyc : List.Disjoint y carry := fun q hqy hqc => by
      have h1 := List.count_pos_iff.mpr hqy; have h2 := List.count_pos_iff.mpr hqc; have h3 := hcnt q
      simp only [List.count_cons, List.count_append] at h3; omega
    have hsub2 : carry.take (fw - 1) ⊆ carry := fun q hq => List.mem_of_mem_take hq
    have hsuby : y.take fw ⊆ y := fun q hq => List.mem_of_mem_take hq
    have hcin_not : ∀ q ∈ ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)), cin ≠ q := by
      intro q hq e; subst e; have h2 := hcnt cin; simp only [List.mem_append] at hq
      have hpos : 0 < y.count cin + carry.count cin := by
        rcases hq with (h | h) | h
        · have := List.count_pos_iff.mpr (hct_nd h); omega
        · have := List.count_pos_iff.mpr (hsuby h); omega
        · have := List.count_pos_iff.mpr (hsub2 h); omega
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    refine List.nodup_cons.mpr ⟨fun hm => hcin_not cin hm rfl, ?_⟩
    change (((carry.drop fw).take fw ++ y.take fw) ++ carry.take (fw - 1)).Nodup
    rw [List.nodup_append', List.nodup_append']
    refine ⟨⟨hc_nd.drop.take, hy_nd.take, fun q hqa hqy => hyc (hsuby hqy) (hct_nd hqa)⟩, hc_nd.take, fun q hab hqc => ?_⟩
    rcases List.mem_append.mp hab with hqa | hqy
    · exact hdisj hqa hqc
    · exact hyc (hsuby hqy) (hsub2 hqc)
  have h3_nd : (cout :: cin :: ((tmp.drop (256 - fk)) ++ (y.drop (256 - fk)) ++ (carry.take fk))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have hq := hcnt q
    have hle1 : (tmp.drop (256 - fk)).count q ≤ tmp.count q := (List.drop_sublist _ tmp).count_le q
    have hle2 : (y.drop (256 - fk)).count q ≤ y.count q := (List.drop_sublist _ y).count_le q
    have hle3 : (carry.take fk).count q ≤ carry.count q := (List.take_sublist _ carry).count_le q
    simp only [List.count_cons, List.count_append] at hq ⊢; omega
  simp only [windowedModRSub, maskedAddConst, gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨exactRSub_not_physical y,
    fun i hi => by simp at hi; subst hi; trivial⟩,
    addInPlace_physical _ _ _ _ h1⟩,
    fun i hi => by simp at hi; rcases hi with rfl | rfl <;> trivial⟩,
    exactRSub_not_physical (y.take fw)⟩,
    ⟨⟨maskedConstant_physical cout _ cNat hcout_not, addInPlace_physical _ _ _ _ h2_nd⟩,
      maskedConstant_physical cout _ cNat hcout_not⟩⟩,
    exactRSub_not_physical (y.take fw)⟩,
    ShorECDLP.Entrant.YBlinding.compareLt_physical none _ _ _ cin cout h3_nd (by simp)⟩

theorem windowedModRSub_wires {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256) :
    ECDSAAdd.wires (windowedModRSub fk fw tmp y carry cout cin zpad) ⊆
      (cout :: cin :: zpad :: (tmp ++ y ++ carry)).toFinset := by
  intro w hw
  simp only [windowedModRSub, maskedAddConst, ECDSAAdd.wires_append, Finset.mem_union] at hw
  have h1 := addInPlace_wires (tmp ++ [zpad]) (y ++ [cout]) carry cin
    (by simp [htmp, hy]) (by simp [hy, hcar])
  have h2 := addInPlace_wires ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
    (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
  have h3 := (compareLt_wires none (tmp.drop (256 - fk)) (y.drop (256 - fk)) (carry.take fk) cin cout
    (by simp [htmp, hy]) (by simp [hcar, hy]; omega)).1
  rcases hw with (((((((h | h) | h) | h) | h) | ((h | h) | h)) | h) | h)
  · rw [notRegister_wires] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢; tauto
  · simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires] at h ⊢; tauto
  · rw [h1] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton] at h ⊢; tauto
  · simp [ECDSAAdd.wires, ECDSAAdd.Instr.wires] at h ⊢; tauto
  · rw [notRegister_wires] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢
    right; right; right; left; right; exact List.mem_of_mem_take h
  · have hm := maskedConstant_wires_subset cout ((carry.drop fw).take fw) cNat h
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hmem
    · left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  · rw [h2] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | ((h | h) | h)
    · right; left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    · right; right; right; left; right; exact List.mem_of_mem_take h
    · right; right; right; right; exact List.mem_of_mem_take h
  · have hm := maskedConstant_wires_subset cout ((carry.drop fw).take fw) cNat h
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hmem
    · left; rfl
    · right; right; right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hmem)
  · rw [notRegister_wires] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢
    right; right; right; left; right; exact List.mem_of_mem_take h
  · rw [h3] at h; simp only [Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | rfl | ((h | h) | h)
    · left; rfl
    · right; left; rfl
    · right; right; right; left; left; exact List.mem_of_mem_drop h
    · right; right; right; left; right; exact List.mem_of_mem_drop h
    · right; right; right; right; exact List.mem_of_mem_take h

/-- Exact correctness of `windowedModRSub` under `GoodWindowedRSub fk fw Tmp Y`:
    updates `y` to `(Tmp + p - Y) % p`, preserves `tmp`, resets `cout, cin, zpad, carry` to `false`,
    and preserves all wires outside `y` and phase. -/
theorem windowedModRSub_correct {fk fw : Nat} (tmp y carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : y.length = 256) (hcar : carry.length = 256)
    (hnd : (cout :: cin :: zpad :: (tmp ++ y ++ carry)).Nodup)
    (s : ECDSAAdd.State) (m : List Bool)
    (hTmp_lt : ECDSAAdd.regValue tmp s.basis < ECDSAAdd.p)
    (hY_lt : ECDSAAdd.regValue y s.basis < ECDSAAdd.p)
    (hcout0 : s.basis cout = false) (hcin0 : s.basis cin = false) (hzpad0 : s.basis zpad = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodWindowedRSub fk fw (ECDSAAdd.regValue tmp s.basis) (ECDSAAdd.regValue y s.basis)) :
    let res := ECDSAAdd.run (windowedModRSub fk fw tmp y carry cout cin zpad) m s
    res.phase = s.phase ∧
    ECDSAAdd.regValue y res.basis = (ECDSAAdd.regValue tmp s.basis + ECDSAAdd.p - ECDSAAdd.regValue y s.basis) % ECDSAAdd.p ∧
    (∀ w, w ∉ y → res.basis w = s.basis w) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hp256 := p_add_cNat
  have hplt := p_lt_two256
  set Tmp := ECDSAAdd.regValue tmp s.basis
  set Y := ECDSAAdd.regValue y s.basis
  have hy_nd : y.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcar_nd : carry.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_y : ∀ u ∈ [cout, cin, zpad] ++ tmp ++ carry, u ∉ y := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at h1 h3; omega
  have hcin_ne_cout : cin ≠ cout := fun e => by
    subst e; have := hcnt cin; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcin_ne_zpad : cin ≠ zpad := fun e => by
    subst e; have := hcnt cin; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcout_ne_zpad : cout ≠ zpad := fun e => by
    subst e; have := hcnt cout; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hsplit (p q : ECDSAAdd.Program) (r : List Bool) (st : ECDSAAdd.State) :
      ∃ r1 r2, ECDSAAdd.run (p ++ q) r st = ECDSAAdd.run q r2 (ECDSAAdd.run p r1 st) := ⟨_, _, ECDSAAdd.run_append p q r st⟩
  dsimp only; rw [windowedModRSub]
  obtain ⟨m17, m8, hr⟩ := hsplit _ _ m s; rw [hr]; clear hr
  obtain ⟨m16, m7, hr⟩ := hsplit _ _ m17 s; rw [hr]; clear hr
  obtain ⟨m15, m6, hr⟩ := hsplit _ _ m16 s; rw [hr]; clear hr
  obtain ⟨m14, m5, hr⟩ := hsplit _ _ m15 s; rw [hr]; clear hr
  obtain ⟨m13, m4, hr⟩ := hsplit _ _ m14 s; rw [hr]; clear hr
  obtain ⟨m12, m3, hr⟩ := hsplit _ _ m13 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := hsplit _ _ m12 s; rw [hr]; clear hr
  -- Step 1: `notRegister y`
  set s1 := ECDSAAdd.run (ECDSAAdd.Arithmetic.notRegister y) m1 s
  have hs1_eq : s1 = ⟨s.phase, fun w => if w ∈ y then !s.basis w else s.basis w⟩ := notRegister_correct y hy_nd s m1
  have hs1_y : ECDSAAdd.regValue y s1.basis = 2 ^ 256 - 1 - Y := by
    rw [hs1_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr y _ (fun w => !s.basis w) (fun w hw => by simp [hw]), regValue_complement, hy]
  have hs1_off : ∀ w, w ∉ y → s1.basis w = s.basis w := fun w hw => by rw [hs1_eq]; simp [hw]
  -- Step 2: `[X cin]`
  set s2 := ECDSAAdd.run [ECDSAAdd.Instr.X cin] m2 s1
  have hs2_ph : s2.phase = s.phase := by simp [s2, ECDSAAdd.run, hs1_eq]
  have hs2_cin : s2.basis cin = true := by simp [s2, ECDSAAdd.run, ECDSAAdd.writeBit, hs1_off cin (hnot_y cin (by simp)), hcin0]
  have hs2_off : ∀ w, w ≠ cin → s2.basis w = s1.basis w := fun w hw => by simp [s2, ECDSAAdd.run, ECDSAAdd.writeBit, hw]
  have hs2_y : ECDSAAdd.regValue y s2.basis = 2 ^ 256 - 1 - Y := by
    rw [← hs1_y]; apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    exact hs2_off w (fun e => hnot_y cin (by simp) (e ▸ hw))
  have hs2_tmp : ECDSAAdd.regValue tmp s2.basis = Tmp := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    have hne : w ≠ cin := fun e => by
      rw [e] at hw; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt cin
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    exact (hs2_off w hne).trans (hs1_off w (hnot_y w (by simp [hw])))
  have hs2_cout : s2.basis cout = false := (hs2_off cout hcin_ne_cout.symm).trans ((hs1_off cout (hnot_y cout (by simp))).trans hcout0)
  have hs2_zpad : s2.basis zpad = false := (hs2_off zpad hcin_ne_zpad.symm).trans ((hs1_off zpad (hnot_y zpad (by simp))).trans hzpad0)
  have hs2_car0 : ∀ w ∈ carry, s2.basis w = false := fun w hw => by
    have hne : w ≠ cin := fun e => by
      rw [e] at hw; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt cin
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    exact (hs2_off w hne).trans ((hs1_off w (hnot_y w (by simp [hw]))).trans (hcar0 w hw))
  -- Step 3: `addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin`
  have h1_nd : (cin :: (tmp ++ [zpad]) ++ (y ++ [cout]) ++ carry).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have := hcnt q
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  set s3 := ECDSAAdd.run (addInPlace (tmp ++ [zpad]) (y ++ [cout]) carry cin) m3 s2
  obtain ⟨hp3, hfr3, hsum3⟩ := addInPlace_correct (tmp ++ [zpad]) (y ++ [cout]) carry cin
    h1_nd (by simp [htmp, hy]) (by simp [hy, hcar]) s2 m3 hs2_car0
  have htmp_ext : ECDSAAdd.regValue (tmp ++ [zpad]) s2.basis = Tmp := by
    rw [ECDSAAdd.Arithmetic.regValue_append, hs2_tmp]; simp [ECDSAAdd.regValue, hs2_zpad]
  have hy_ext : ECDSAAdd.regValue (y ++ [cout]) s2.basis = 2 ^ 256 - 1 - Y := by
    rw [ECDSAAdd.Arithmetic.regValue_append, hs2_y]; simp [ECDSAAdd.regValue, hs2_cout]
  rw [htmp_ext, hy_ext, hs2_cin, List.length_append, List.length_singleton, hy, Bool.toNat_true] at hsum3
  set sum257 := Tmp + (2 ^ 256 - 1 - Y) + 1
  have hsum_lt : sum257 < 2 ^ (256 + 1) := by rw [pow_succ]; omega
  rw [Nat.mod_eq_of_lt hsum_lt] at hsum3
  have hs3_yc : ECDSAAdd.regValue y s3.basis + 2 ^ 256 * (s3.basis cout).toNat = sum257 := by
    change ECDSAAdd.regValue (y ++ [cout]) s3.basis = sum257 at hsum3
    rw [ECDSAAdd.Arithmetic.regValue_append, hy] at hsum3
    have hlast : ECDSAAdd.regValue [cout] s3.basis = (s3.basis cout).toNat := by
      cases hc : s3.basis cout <;> simp [ECDSAAdd.regValue, hc]
    rw [hlast] at hsum3; omega
  have hs3_y_lt : ECDSAAdd.regValue y s3.basis < 2 ^ 256 := by
    have h := ECDSAAdd.Arithmetic.regValue_lt y s3.basis; rwa [hy] at h
  have hs3_cout : s3.basis cout = decide (2 ^ 256 ≤ sum257) := by
    cases hc : s3.basis cout
    · simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs3_yc
      exact (decide_eq_false (by omega)).symm
    · simp only [hc, Bool.toNat_true, Nat.mul_one] at hs3_yc
      exact (decide_eq_true (by omega)).symm
  have hs3_y : ECDSAAdd.regValue y s3.basis = sum257 % 2 ^ 256 := by
    cases hc : s3.basis cout
    · simp only [hc, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hs3_yc
      rw [← hs3_yc, Nat.mod_eq_of_lt hs3_y_lt]
    · simp only [hc, Bool.toNat_true, Nat.mul_one] at hs3_yc
      have : sum257 = ECDSAAdd.regValue y s3.basis + 2 ^ 256 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs3_y_lt]
  have hs3_off_yc : ∀ w, w ∉ y ++ [cout] → s3.basis w = s2.basis w := hfr3
  -- Step 4: `[X cin, X cout]`
  set s4 := ECDSAAdd.run [ECDSAAdd.Instr.X cin, ECDSAAdd.Instr.X cout] m4 s3
  have hs4_ph : s4.phase = s3.phase := by simp [s4, ECDSAAdd.run]
  have hs4_cin : s4.basis cin = false := by
    have hcin_not : cin ∉ y ++ [cout] := fun hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | h
      · exact hnot_y cin (by simp) h
      · exact hcin_ne_cout h
    simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, hcin_ne_cout, hs3_off_yc cin hcin_not, hs2_cin]
  have hs4_cout : s4.basis cout = !(decide (2 ^ 256 ≤ sum257)) := by
    simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, hcin_ne_cout.symm, hs3_cout]
  have hs4_off : ∀ w, w ≠ cin → w ≠ cout → s4.basis w = s3.basis w := fun w h1 h2 => by
    simp [s4, ECDSAAdd.run, ECDSAAdd.writeBit, h1, h2]
  have hs4_y : ECDSAAdd.regValue y s4.basis = sum257 % 2 ^ 256 := by
    rw [← hs3_y]; apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    exact hs4_off w (fun e => hnot_y cin (by simp) (e ▸ hw)) (fun e => hnot_y cout (by simp) (e ▸ hw))
  have hs4_car0 : ∀ w ∈ carry, s4.basis w = false := fun w hw => by
    have hne1 : w ≠ cin := fun e => by
      rw [e] at hw; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt cin
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hne2 : w ≠ cout := fun e => by
      rw [e] at hw; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt cout
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hnot : w ∉ y ++ [cout] := fun hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | h
      · exact hnot_y w (by simp [hw]) h
      · exact hne2 h
    exact (hs4_off w hne1 hne2).trans ((hs3_off_yc w hnot).trans (hs2_car0 w hw))
  -- Step 5: `notRegister (y.take fw)`
  set s5 := ECDSAAdd.run (ECDSAAdd.Arithmetic.notRegister (y.take fw)) m5 s4
  have hs5_eq : s5 = ⟨s4.phase, fun w => if w ∈ y.take fw then !s4.basis w else s4.basis w⟩ :=
    notRegister_correct (y.take fw) hy_nd.take s4 m5
  have hs5_off : ∀ w, w ∉ y.take fw → s5.basis w = s4.basis w := fun w hw => by rw [hs5_eq]; simp [hw]
  have htd4 := regValue_take_drop y fw s4.basis (by omega)
  have hs5_ytake : ECDSAAdd.regValue (y.take fw) s5.basis = 2 ^ fw - 1 - (sum257 % 2 ^ 256) % 2 ^ fw := by
    rw [hs5_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr (y.take fw) _ (fun w => !s4.basis w) (fun w hw => by simp [hw]),
      regValue_complement, List.length_take, hy, Nat.min_eq_left (by omega), htd4.1, hs4_y]
  have hnot_ytake : ∀ w, w ∉ y → w ∉ y.take fw := fun w hw hm => hw (List.mem_of_mem_take hm)
  have hs5_cout : s5.basis cout = s4.basis cout := hs5_off cout (hnot_ytake cout (hnot_y cout (by simp)))
  have hs5_cin : s5.basis cin = false := (hs5_off cin (hnot_ytake cin (hnot_y cin (by simp)))).trans hs4_cin
  have hs5_car0 : ∀ w ∈ carry, s5.basis w = false := fun w hw =>
    (hs5_off w (hnot_ytake w (hnot_y w (by simp [hw])))).trans (hs4_car0 w hw)
  -- Step 6: `maskedAddConst`
  let P6 := maskedAddConst cout ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin cNat
  set s6 := ECDSAAdd.run P6 m6 s5
  have h2_nd : (cout :: cin :: (((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)))).Nodup := by
    have hdisj : List.Disjoint ((carry.drop fw).take fw) (carry.take (fw - 1)) := by
      intro q hq1 hq2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hq2
      simp only [List.length_take, List.length_drop, hcar] at hi hj
      simp only [List.getElem_take, List.getElem_drop] at heq
      have hidx := (List.Nodup.getElem_inj_iff hcar_nd).mp heq; omega
    have hyc : List.Disjoint y carry := fun q hqy hqc => hnot_y q (by simp [hqc]) hqy
    have hsub1 : (carry.drop fw).take fw ⊆ carry := fun q hq => List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have hsub2 : carry.take (fw - 1) ⊆ carry := fun q hq => List.mem_of_mem_take hq
    have hsuby : y.take fw ⊆ y := fun q hq => List.mem_of_mem_take hq
    have hrest_nd : (((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1))).Nodup := by
      rw [List.nodup_append', List.nodup_append']
      refine ⟨⟨hcar_nd.drop.take, hy_nd.take, fun q hqa hqy => hyc (hsuby hqy) (hsub1 hqa)⟩, hcar_nd.take, fun q hab hqc => ?_⟩
      rcases List.mem_append.mp hab with hqa | hqy
      · exact hdisj hqa hqc
      · exact hyc (hsuby hqy) (hsub2 hqc)
    have hnot_mem (z : Wire) (hz : z = cout ∨ z = cin) :
        z ∉ ((carry.drop fw).take fw) ++ (y.take fw) ++ (carry.take (fw - 1)) := by
      intro hm; simp only [List.mem_append] at hm
      have hpos : 0 < y.count z + carry.count z := by
        rcases hm with (h | h) | h
        · have := List.count_pos_iff.mpr (hsub1 h); omega
        · have := List.count_pos_iff.mpr (hsuby h); omega
        · have := List.count_pos_iff.mpr (hsub2 h); omega
      have h2 := hcnt z
      rcases hz with rfl | rfl <;> (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hnot_mem cin (Or.inr rfl), hrest_nd⟩⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hcin_ne_cout.symm rfl
    · exact hnot_mem cout (Or.inl rfl) hm'
  have hc_lt_fw : cNat < 2 ^ ((carry.drop fw).take fw).length := by
    have hlen : ((carry.drop fw).take fw).length = fw := by simp [hcar]; omega
    rw [hlen]
    have h1 : cNat < 2 ^ 34 := by unfold cNat; decide
    have h2 : 2 ^ 34 ≤ 2 ^ fw := Nat.pow_le_pow_right (by decide) hfw_lo
    omega
  obtain ⟨hp6, hpost6⟩ := maskedAddConst_spec cout cin ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1))
    h2_nd (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega) cNat hc_lt_fw
    (s5.basis cout) (ECDSAAdd.regValue (y.take fw) s5.basis) s5 m6
    ⟨⟨⟨⟨rfl, (regValue_zero _ _).mpr (fun w hw => hs5_car0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))⟩,
      rfl⟩, hs5_cin⟩, (regValue_zero _ _).mpr (fun w hw => hs5_car0 w (List.mem_of_mem_take hw))⟩
  simp only [ECDSAAdd.Holds.holds] at hpost6
  have h6_wires_sub : ECDSAAdd.wires P6 ⊆
      (cout :: cin :: ((carry.drop fw).take fw ++ y.take fw ++ carry.take (fw - 1))).toFinset := by
    intro w hw
    simp only [P6, maskedAddConst, ECDSAAdd.wires_append, Finset.mem_union] at hw
    have ha := addInPlace_wires ((carry.drop fw).take fw) (y.take fw) (carry.take (fw - 1)) cin
      (by simp [hcar, hy]; omega) (by simp [hcar, hy]; omega)
    rcases hw with (h | h) | h
    · have hm := maskedConstant_wires_subset cout _ cNat h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · rw [ha] at h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢; tauto
    · have hm := maskedConstant_wires_subset cout _ cNat h
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
  have hdisj_ydrop_ytake : ∀ w ∈ y.drop fw, w ∉ y.take fw := fun w hw htake => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htake
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hw
    simp only [List.length_take, List.length_drop, hy] at hi hj
    simp only [List.getElem_take, List.getElem_drop] at heq
    have hidx := (List.Nodup.getElem_inj_iff hy_nd).mp heq; omega
  have hs6_y_hi : ECDSAAdd.regValue (y.drop fw) s6.basis = ECDSAAdd.regValue (y.drop fw) s4.basis := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    have hnot_p6 : w ∉ ECDSAAdd.wires P6 := fun hmem => by
      have hsub := List.mem_toFinset.mp (h6_wires_sub hmem)
      simp only [List.mem_cons, List.mem_append] at hsub
      have hwy : w ∈ y := List.mem_of_mem_drop hw
      have h1 := List.count_pos_iff.mpr hwy; have h3 := hcnt w
      rcases hsub with rfl | rfl | ((h | h) | h)
      · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
      · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
      · have := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h))
        simp only [List.count_cons, List.count_append] at h3; omega
      · exact hdisj_ydrop_ytake w hw h
      · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
        simp only [List.count_cons, List.count_append] at h3; omega
    exact (ECDSAAdd.run_preserves_outside P6 m6 s5 w hnot_p6).trans (hs5_off w (hdisj_ydrop_ytake w hw))
  have hs6_car0 : ∀ w ∈ carry, s6.basis w = false := fun w hw => by
    by_cases h1 : w ∈ (carry.drop fw).take fw
    · exact (regValue_zero _ _).mp hpost6.1.1.1.2 w h1
    · by_cases h2 : w ∈ carry.take (fw - 1)
      · exact (regValue_zero _ _).mp hpost6.2 w h2
      · apply (ECDSAAdd.run_preserves_outside P6 m6 s5 w ?_).trans (hs5_car0 w hw)
        intro hmem; have hsub := List.mem_toFinset.mp (h6_wires_sub hmem)
        simp only [List.mem_cons, List.mem_append] at hsub
        have hwc := List.count_pos_iff.mpr hw; have h3 := hcnt w
        rcases hsub with rfl | rfl | ((h | h) | h)
        · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
        · simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h3; omega
        · exact h1 h
        · exact hnot_y w (by simp [hw]) (List.mem_of_mem_take h)
        · exact h2 h
  -- Step 7: `notRegister (y.take fw)`
  set s7 := ECDSAAdd.run (ECDSAAdd.Arithmetic.notRegister (y.take fw)) m7 s6
  have hs7_eq : s7 = ⟨s6.phase, fun w => if w ∈ y.take fw then !s6.basis w else s6.basis w⟩ :=
    notRegister_correct (y.take fw) hy_nd.take s6 m7
  have hs7_off : ∀ w, w ∉ y.take fw → s7.basis w = s6.basis w := fun w hw => by rw [hs7_eq]; simp [hw]
  have hs7_ytake : ECDSAAdd.regValue (y.take fw) s7.basis =
      2 ^ fw - 1 - ((2 ^ fw - 1 - (sum257 % 2 ^ 256) % 2 ^ fw + if s4.basis cout then cNat else 0) % 2 ^ fw) := by
    rw [hs7_eq]; dsimp only
    rw [ECDSAAdd.Arithmetic.regValue_congr (y.take fw) _ (fun w => !s6.basis w) (fun w hw => by simp [hw]),
      regValue_complement, List.length_take, hy, Nat.min_eq_left (by omega), hpost6.1.1.2,
      List.length_take, hy, Nat.min_eq_left (by omega), hs5_ytake, hs5_cout]
  have hs7_yhi : ECDSAAdd.regValue (y.drop fw) s7.basis = (sum257 % 2 ^ 256) / 2 ^ fw := by
    rw [← hs4_y, ← htd4.2, ← hs6_y_hi]
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw; exact hs7_off w (hdisj_ydrop_ytake w hw)
  have htd7 := regValue_take_drop y fw s7.basis (by omega)
  have hs7_y : ECDSAAdd.regValue y s7.basis = (Tmp + ECDSAAdd.p - Y) % ECDSAAdd.p ∧
      decide (Tmp / 2 ^ (256 - fk) < ECDSAAdd.regValue y s7.basis / 2 ^ (256 - fk)) = s4.basis cout := by
    have harith := windowedModRSub_arith_exact hfk hfw_lo (by omega) hTmp_lt hY_lt hgood
    have hy7_split : ECDSAAdd.regValue y s7.basis =
        ECDSAAdd.regValue (y.drop fw) s7.basis * 2 ^ fw + ECDSAAdd.regValue (y.take fw) s7.basis := by
      have h := Nat.div_add_mod (ECDSAAdd.regValue y s7.basis) (2 ^ fw)
      rw [← htd7.1, ← htd7.2, Nat.mul_comm] at h; omega
    rw [hy7_split, hs7_yhi, hs7_ytake, hs4_cout]
    exact harith
  have hs7_cout : s7.basis cout = s4.basis cout :=
    (hs7_off cout (hnot_ytake cout (hnot_y cout (by simp)))).trans (hpost6.1.1.1.1.trans hs5_cout)
  have hs7_cin : s7.basis cin = false :=
    (hs7_off cin (hnot_ytake cin (hnot_y cin (by simp)))).trans hpost6.1.2
  have hs7_car0 : ∀ w ∈ carry, s7.basis w = false := fun w hw =>
    (hs7_off w (hnot_ytake w (hnot_y w (by simp [hw])))).trans (hs6_car0 w hw)
  have hs7_tmp : ECDSAAdd.regValue tmp s7.basis = Tmp := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
    have hw_not_y : w ∉ y := hnot_y w (by simp [hw])
    have hw_ne_cin : w ≠ cin := fun e => by
      rw [e] at hw; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt cin
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hw_ne_cout : w ≠ cout := fun e => by
      rw [e] at hw; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt cout
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
    have hw_not_p6 : w ∉ ECDSAAdd.wires P6 := fun hmem => by
      have hsub := List.mem_toFinset.mp (h6_wires_sub hmem)
      simp only [List.mem_cons, List.mem_append] at hsub
      have h1 := List.count_pos_iff.mpr hw; have h3 := hcnt w
      rcases hsub with rfl | rfl | ((h | h) | h)
      · exact hw_ne_cout rfl
      · exact hw_ne_cin rfl
      · have := List.count_pos_iff.mpr (List.mem_of_mem_drop (List.mem_of_mem_take h))
        simp only [List.count_cons, List.count_append] at h3; omega
      · exact hw_not_y (List.mem_of_mem_take h)
      · have := List.count_pos_iff.mpr (List.mem_of_mem_take h)
        simp only [List.count_cons, List.count_append] at h3; omega
    have hw_not_yc : w ∉ y ++ [cout] := fun hm => by
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with h | h
      · exact hw_not_y h
      · exact hw_ne_cout h
    exact (hs7_off w (hnot_ytake w hw_not_y)).trans
      ((ECDSAAdd.run_preserves_outside P6 m6 s5 w hw_not_p6).trans
        ((hs5_off w (hnot_ytake w hw_not_y)).trans
          ((hs4_off w hw_ne_cin hw_ne_cout).trans
            ((hs3_off_yc w hw_not_yc).trans
              ((hs2_off w hw_ne_cin).trans (hs1_off w hw_not_y))))))
  -- Step 8: `compareLt none (tmp.drop (256 - fk)) (y.drop (256 - fk)) (carry.take fk) cin cout`
  have h3_nd : (cout :: cin :: ((tmp.drop (256 - fk)) ++ (y.drop (256 - fk)) ++ (carry.take fk))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q; have hq := hcnt q
    have hle1 : (tmp.drop (256 - fk)).count q ≤ tmp.count q := (List.drop_sublist _ tmp).count_le q
    have hle2 : (y.drop (256 - fk)).count q ≤ y.count q := (List.drop_sublist _ y).count_le q
    have hle3 : (carry.take fk).count q ≤ carry.count q := (List.take_sublist _ carry).count_le q
    simp only [List.count_cons, List.count_append] at hq ⊢; omega
  set s8 := ECDSAAdd.run (compareLt none (tmp.drop (256 - fk)) (y.drop (256 - fk)) (carry.take fk) cin cout) m8 s7
  obtain ⟨hp8, hfr8, hval8⟩ := compareLt_correct none (tmp.drop (256 - fk)) (y.drop (256 - fk))
    (carry.take fk) cin cout h3_nd (by simp) (by simp [htmp, hy]) (by simp [hcar, hy]; omega)
    s7 m8 hs7_cin (fun w hw => hs7_car0 w (List.mem_of_mem_take hw))
  refine ⟨hp8.trans (by rw [hs7_eq]; exact hp6.trans (by rw [hs5_eq]; exact hs4_ph.trans (hp3.trans hs2_ph))), ?_, ?_⟩
  · have hy8 : ECDSAAdd.regValue y s8.basis = ECDSAAdd.regValue y s7.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
      exact hfr8 w (fun e => hnot_y cout (by simp) (e ▸ hw))
    rw [hy8, hs7_y.1]
  · intro w hwy
    by_cases hwc : w = cout
    · subst hwc
      rw [hval8, (regValue_take_drop tmp (256 - fk) s7.basis (by omega)).2,
        (regValue_take_drop y (256 - fk) s7.basis (by omega)).2, hs7_tmp, hs7_y.2, hs7_cout]
      simp [controlValue, hcout0]
    · rw [hfr8 w hwc]
      by_cases hwci : w = cin
      · subst hwci; exact hs7_cin.trans hcin0.symm
      · by_cases hwca : w ∈ carry
        · exact (hs7_car0 w hwca).trans (hcar0 w hwca).symm
        · have hw_not_p6 : w ∉ ECDSAAdd.wires P6 := fun hmem => by
            have hsub := List.mem_toFinset.mp (h6_wires_sub hmem)
            simp only [List.mem_cons, List.mem_append] at hsub
            rcases hsub with rfl | rfl | ((h | h) | h)
            · exact hwc rfl
            · exact hwci rfl
            · exact hwca (List.mem_of_mem_drop (List.mem_of_mem_take h))
            · exact hwy (List.mem_of_mem_take h)
            · exact hwca (List.mem_of_mem_take h)
          have hw_not_yc : w ∉ y ++ [cout] := fun hm => by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with h | h
            · exact hwy h
            · exact hwc h
          exact (hs7_off w (hnot_ytake w hwy)).trans
            ((ECDSAAdd.run_preserves_outside P6 m6 s5 w hw_not_p6).trans
              ((hs5_off w (hnot_ytake w hwy)).trans
                ((hs4_off w hwci hwc).trans
                  ((hs3_off_yc w hw_not_yc).trans
                    ((hs2_off w hwci).trans (hs1_off w hwy))))))

/-- Endpoint increment of compiling `windowedModRSub` with `CatProg.compileProg`. -/
def winRSubMeas (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  let P := windowedModRSub fk fw tmp yReg carry cout cin zpad
  ECDSAAdd.measurementCount P + ECDSAAdd.toffoliCount (ECDSAAdd.Baselines.normalizeProgram P)

theorem winRSubMeas_le {fk fw : Nat} (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    winRSubMeas fk fw tmp yReg carry cout cin zpad ≤ 2 * (256 + (fw - 1) + fk) := by
  have hc := windowedModRSub_counts (fk := fk) (fw := fw) tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  have hle := toffoliCount_normalizeProgram_le (windowedModRSub fk fw tmp yReg carry cout cin zpad)
  unfold winRSubMeas; dsimp only; omega

def winRSubProg {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    Straight n s (s + winRSubMeas fk fw tmp yReg carry cout cin zpad) :=
  castStraight (by
    have hf := CatProg.compileProg_finish (n := n) (start := s) q y (windowedModRSub fk fw tmp yReg carry cout cin zpad)
    unfold winRSubMeas; dsimp only; omega)
    (CatProg.compileProg (n := n) (start := s) q y (windowedModRSub fk fw tmp yReg carry cout cin zpad)).prog

attribute [local irreducible] winRSubMeas winRSubProg

/-- Windowed classical-constant modular reverse-subtract: `yReg ← (k - Y) % p` (`256 + (fw - 1) + fk` Tof!). -/
def yBlindWinRSub {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s) :
    Straight n s (s + winRSubMeas fk fw tmp yReg carry cout cin zpad) :=
  let kv := vec256ToTmp htmp kVec
  ((clLoadWord tmp kv).append (winRSubProg q y fk fw tmp yReg carry cout cin zpad)).append
    (clLoadWord tmp (castVec (by omega) kv))

theorem winRSubProg_wf {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (winRSubProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hLnd : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hqy : q ≠ y := by intro e; subst e; have := hcnt q; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hq_not : q ∉ ECDSAAdd.wires (windowedModRSub fk fw tmp yReg carry cout cin zpad) := fun hm => by
    have h1 := List.mem_toFinset.mp (windowedModRSub_wires tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2 h3; omega
  have hy_not : y ∉ ECDSAAdd.wires (windowedModRSub fk fw tmp yReg carry cout cin zpad) := fun hm => by
    have h1 := List.mem_toFinset.mp (windowedModRSub_wires tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt y
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2 h3; omega
  rw [winRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    intro e1 e2 heq p hp; subst heq; exact hp
  exact hcast _ _ (CatProg.compileProg_wellFormed q y _ hq_not hy_not hqy (windowedModRSub_physical tmp yReg carry cout cin zpad hLnd hfw_hi hcar))

theorem winRSubProg_tCount {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((winRSubProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) := by
  rw [winRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  have h1 := CatProg.compileProg_tCount q y (windowedModRSub fk fw tmp yReg carry cout cin zpad) read h
  have h2 := toffoliCount_normalizeProgram_le (windowedModRSub fk fw tmp yReg carry cout cin zpad)
  have hc := (windowedModRSub_counts tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar).1
  omega

theorem winRSubProg_slots {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (winRSubProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).gateSlots ≤
      12 * (12 * 257 + 16 * fw + 12 * fk + 263) + 72 * (256 + (fw - 1) + fk) := by
  rw [winRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  have hle := CatProg.compileProg_slots (n := n) (start := s) q y (windowedModRSub fk fw tmp yReg carry cout cin zpad)
  have hsl := windowedModRSub_slots tmp yReg carry cout cin zpad hfk hfw_hi htmp hy hcar
  have htc := (windowedModRSub_counts tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar).1
  omega

theorem winRSubProg_removed {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    removed 21 (winRSubProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) = 0 := by
  rw [winRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]; exact CatProg.compileProg_removed18 q y _

theorem winRSubProg_wires {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (winRSubProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) ⊆ S := by
  rw [winRSubProg]
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    intro e1 e2 heq p; subst heq; rfl
  rw [hcast]
  refine CatProg.compileProg_wires q y _ S ?_ hq hyS
  intro u hu
  have hm := List.mem_toFinset.mp (windowedModRSub_wires tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hu)
  exact List.mem_toFinset.mpr (hsub hm)

theorem winRSubProg_sim {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (winRSubProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedRSub fk fw (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hLnd : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hqy : q ≠ y := by intro e; subst e; have := hcnt q; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hq_not : q ∉ ECDSAAdd.wires (windowedModRSub fk fw tmp yReg carry cout cin zpad) := fun hm => by
    have h1 := List.mem_toFinset.mp (windowedModRSub_wires tmp yReg carry cout cin zpad hfk (by omega) hfw_hi htmp hy hcar hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2 h3; omega
  have hy_not : y ∉ ECDSAAdd.wires (windowedModRSub fk fw tmp yReg carry cout cin zpad) := fun hm => by
    have h1 := List.mem_toFinset.mp (windowedModRSub_wires tmp yReg carry cout cin zpad hfk (by omega) hfw_hi htmp hy hcar hm)
    have h2 := List.count_pos_iff.mpr h1; have h3 := hcnt y
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2 h3; omega
  have hcomp := CatHistSim.ofCompileProg q y (windowedModRSub fk fw tmp yReg carry cout cin zpad)
    hq_not hy_not hqy (windowedModRSub_physical tmp yReg carry cout cin zpad hLnd hfw_hi hcar) read h
    (fun st => st cout = false ∧ st cin = false ∧ st zpad = false ∧ (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧ ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
      GoodWindowedRSub fk fw (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
    (fun st => setRegVal yReg ((ECDSAAdd.regValue tmp st + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
    (fun _ => false)
    (fun st ms ⟨hco, hci, hzp, hca, htm, hyl, hgd⟩ => by
      have hc := windowedModRSub_correct tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hLnd
        ⟨false, st⟩ ms htm hyl hco hci hzp hca hgd
      refine ⟨hc.1, ?_⟩
      exact setRegVal_of_basis yReg hy_nd _ (hy ▸ (Nat.mod_lt _ p_pos).trans p_lt_two256)
        st (ECDSAAdd.run _ ms ⟨false, st⟩).basis hc.2.1 hc.2.2)
  rw [winRSubProg]
  exact (CatHistSim.castEnd _ hcomp).weaken (fun _ _ _ => trivial)
    (fun _ _ _ ⟨hq0, hy0, hco, hci, hzp, hca, htm, hyl, hgd⟩ => ⟨hq0, hy0, hco, hci, hzp, hca, htm, hyl, hgd⟩)
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

theorem yBlindWinRSub_wf {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (yBlindWinRSub (n := n) q y fk fw tmp yReg carry cout cin zpad htmp kVec).WellFormed :=
  straight_append_wf
    (straight_append_wf (clLoadWord_wf tmp _) (winRSubProg_wf q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd))
    (clLoadWord_wf tmp _)

theorem yBlindWinRSub_tCount {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindWinRSub (n := n) q y fk fw tmp yReg carry cout cin zpad htmp kVec).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) := by
  unfold yBlindWinRSub
  have h1 : ((clLoadWord (n := n) tmp (vec256ToTmp htmp kVec)).instantiate read h).tCount ≤ 0 := by rw [clLoadWord_tCount]
  have h2 : ∀ h1, ((winRSubProg (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad).instantiate read h1).tCount ≤
      4 * (256 + (fw - 1) + fk) :=
    fun h1 => winRSubProg_tCount q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h1
  have h3 : ∀ h2 : Fin (s + winRSubMeas fk fw tmp yReg carry cout cin zpad) → Bool,
      ((clLoadWord (n := n) tmp (castVec (by omega) (vec256ToTmp htmp kVec))).instantiate read h2).tCount ≤ 0 :=
    fun h2 => by rw [clLoadWord_tCount]
  exact (straight_append_tCount_le _ _ read h _ _ (straight_append_tCount_le _ _ read h _ _ h1 h2) h3).trans (by omega)

theorem yBlindWinRSub_slots {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s) :
    (yBlindWinRSub (n := n) q y fk fw tmp yReg carry cout cin zpad htmp kVec).gateSlots ≤
      2 * 256 + 12 * (12 * 257 + 16 * fw + 12 * fk + 263) + 72 * (256 + (fw - 1) + fk) := by
  unfold yBlindWinRSub
  rw [straight_append_gateSlots, straight_append_gateSlots, clLoadWord_slots, clLoadWord_slots, htmp]
  have h2 := winRSubProg_slots (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar; omega

theorem yBlindWinRSub_removed {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s) :
    removed 21 (yBlindWinRSub (n := n) q y fk fw tmp yReg carry cout cin zpad htmp kVec) = 0 := by
  unfold yBlindWinRSub
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    clLoadWord_removed, clLoadWord_removed, winRSubProg_removed]

theorem yBlindWinRSub_wires {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (hq : q ∈ S) (hyS : y ∈ S) (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (yBlindWinRSub (n := n) q y fk fw tmp yReg carry cout cin zpad htmp kVec) ⊆ S := by
  unfold yBlindWinRSub; intro u hu
  rw [straightWires_append, List.mem_append] at hu
  rcases hu with hu | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])
    · exact winRSubProg_wires q y fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
  · exact hsub (by have := clLoadWord_wires tmp _ hu; simp [this])

theorem yBlindWinRSub_sim {n s : Nat} (q y : Wire) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s)
    (hnd : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindWinRSub (n := n) q y fk fw tmp yReg carry cout cin zpad htmp kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedRSub fk fw (clVecVal kVec h) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cout :: cin :: zpad :: (yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hdisj_yt : ∀ u ∈ yReg, u ∉ tmp := fun u hu => hnot_tmp u (by simp [hu])
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  let kv := vec256ToTmp htmp kVec
  have hkv_val : clVecVal kv h = clVecVal kVec h := clVecVal_vec256ToTmp htmp kVec h
  have hcast_xor : ∀ (e : Nat) (hle : s ≤ e) (h' : Fin e → Bool)
      (hpr : ∀ i : Fin s, h' (Fin.castLE hle i) = h i) (st : BasisState),
      xorWordBasis true tmp (castVec hle kv) h' st = xorWordBasis true tmp kv h st := by
    intro e hle h' hpr st
    have hg : ∀ (ws : List Wire) (v : ClVec ws.length s) (s0 : BasisState),
        xorWordBasis true ws (castVec hle v) h' s0 = xorWordBasis true ws v h s0 := by
      intro ws; induction ws with
      | nil => intro _ _; rfl
      | cons w ws ih => intro v s0; simp only [xorWordBasis, castVec, hpr (v 0)]; exact ih _ _
    exact hg tmp kv st
  unfold yBlindWinRSub
  have hp12 : CatHistSim y read ((clLoadWord (n := n) tmp kv).append (winRSubProg q y fk fw tmp yReg carry cout cin zpad)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedRSub fk fw (clVecVal kVec h) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) (xorWordBasis true tmp kv h st))
      (fun _ _ => false) := by
    refine CatHistSim.seq (clLoadWord_sim y tmp hy_not_tmp kv read h)
      (fun h1 _ h1eq => h1eq ▸ winRSubProg_sim q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd read h)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun h1 _ st _ _ h1eq ⟨hq0, hy0, hco, hci, hzp, htmp0, hca, hylt, hgd⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kv h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kv h st u (hdisj_yt u hu))
        refine ⟨(xorWordBasis_outside true tmp kv h st q (hnot_tmp q (by simp))).trans hq0,
          (xorWordBasis_outside true tmp kv h st y hy_not_tmp).trans hy0,
          (xorWordBasis_outside true tmp kv h st cout (hnot_tmp cout (by simp))).trans hco,
          (xorWordBasis_outside true tmp kv h st cin (hnot_tmp cin (by simp))).trans hci,
          (xorWordBasis_outside true tmp kv h st zpad (hnot_tmp zpad (by simp))).trans hzp,
          fun w hw => (xorWordBasis_outside true tmp kv h st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kv h st htmp0, hkv_val]; exact hk_lt,
          hy_same.symm ▸ hylt,
          by rw [xorWordBasis_clean_regValue tmp htmp_nd s kv h st htmp0, hkv_val, hy_same]; exact hgd⟩)
      (fun h1 _ st _ _ h1eq _ ⟨_, _, _, _, _, htmp0, _, _, _⟩ => by
        rw [h1eq]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp kv h st) = ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => xorWordBasis_outside true tmp kv h st u (hdisj_yt u hu))
        rw [xorWordBasis_clean_regValue tmp htmp_nd s kv h st htmp0, hkv_val, hy_same]
        exact ⟨rfl, rfl⟩)
  exact CatHistSim.seq hp12 (fun h2 _ _ => clLoadWord_sim y tmp hy_not_tmp (castVec (by omega) kv) read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun h1 h2 st hpr1 _ _ h2eq _ => by
      rw [h2eq, hcast_xor _ (by omega) h1 hpr1,
        setRegVal_xorWordBasis_comm tmp yReg hdisj_yt s kv h _ (xorWordBasis true tmp kv h st),
        xorWordBasis_involution tmp htmp_nd s kv h st]
      exact ⟨rfl, rfl⟩)


end
end ShorECDLP.Entrant.YBlindingEndToEnd
end MergePart_YBlindingEndToEnd

section MergePart_AnfQromAndBooth7
/-!
# `AnfQromAndBooth7`: 8-Toffoli 3+3 ANF QROM Phase Fixup & Zero-`K0` Signed Booth-7 Y-Blinding

Drop-in extension for `ShorECDLP/Submission/Entrant/YBlinding.lean`:
- **Part A (`clQromClearAnf`)**: Replaces the 62-Toffoli `unaryIterRoot` in `clQromClear` with
  an exact `(2^{k1}-1-k1) + (2^{k2}-1-k2)`-Toffoli ANF split phase fixup (`8` Toffolis = `32` T-gates
  for `w = 6`, `5` Toffolis for `w = 5`, `2` for `w = 4`, `1` for `w = 3`, `0` for `w ≤ 2`),
  matching `clQromClear`'s exact `CatHistSim` interface.
- **Part B (`yBlindDivPreV3`, `yBlindMulPostV3`)**: Zero-`K0` signed Booth-7 Y-blinding using
  the Parity Uniformity Theorems (`zero_k0_parity_uniformity_div` / `zero_k0_parity_uniformity_mul`),
  with `36 × 7 + 4` signed chunks for `DivPreV3` (`16,428` Tof at `fk=34, fw=66`) and
  fused `6 + 35 × 7 + 5(exact)` chunks for `MulPostV3` (`16,101` Tof, zero `X = C_1` edge case,
  zero failure at `Y = 0`), totaling `32,529` Tof vs `43,436` baseline (`10,907` Tof/win saved).
-/


namespace ShorECDLP.Entrant.AnfQromAndBooth7

open Quantum Challenge AndGadget ConditionalCatalyst ApproximatePhase34 LocalFour
open Paper2607_13816 Paper2607_13816.ChallengeMigration
open ECDSAAdd.Arithmetic
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.YBlindingQrom
open ShorECDLP.Entrant.YBlindingMulAdd
open ShorECDLP.Entrant.YBlindingEndToEnd

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Section 1. Zero-T Clifford Phase Gates (`clCZGate`, `clGlobalFlipGate`, `ctrlNotReg`) -/

/-- Zero-T controlled-Z via Clifford identity `H c2 ; CX c1 c2 ; H c2` (`0` T-cost, `3` gateSlots). -/
def clCZGate {n s : Nat} (i : Fin s) (c1 c2 : Wire) : Straight n s s :=
  .recordGate i true (.H c2) (.recordGate i true (.CX c1 c2) (.recordGate i true (.H c2) .done))

theorem run_HCXH_ket (c1 c2 : Wire) (hne : c1 ≠ c2) (t : BasisState) :
    Quantum.run ([Gate.H c2, Gate.CX c1 c2, Gate.H c2] : Circuit) (ket t) =
      (if (t c1 && t c2) then (-1 : ℂ) else 1) • ket t := by
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2 : s2 * s2 = (2 : ℂ)⁻¹ := by
    simp only [s2, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have h01 : (t[c2 ↦ false])[c2 ↦ true] = t[c2 ↦ true] := by funext u; by_cases hu : u = c2 <;> simp [upd, hu]
  have h10 : (t[c2 ↦ true])[c2 ↦ false] = t[c2 ↦ false] := by funext u; by_cases hu : u = c2 <;> simp [upd, hu]
  have h00 : (t[c2 ↦ false])[c2 ↦ false] = t[c2 ↦ false] := by funext u; by_cases hu : u = c2 <;> simp [upd, hu]
  have h11 : (t[c2 ↦ true])[c2 ↦ true] = t[c2 ↦ true] := by funext u; by_cases hu : u = c2 <;> simp [upd, hu]
  have h0w : (t[c2 ↦ false]) c2 = false := by simp [upd]
  have h1w : (t[c2 ↦ true]) c2 = true := by simp [upd]
  have h0c1 : (t[c2 ↦ false]) c1 = t c1 := by simp [upd, hne]
  have h1c1 : (t[c2 ↦ true]) c1 = t c1 := by simp [upd, hne]
  have hf_eq (hf : t c2 = false) : t[c2 ↦ false] = t := by funext u; by_cases hu : u = c2 <;> simp [upd, hu, hf]
  have ht_eq (ht : t c2 = true) : t[c2 ↦ true] = t := by funext u; by_cases hu : u = c2 <;> simp [upd, hu, ht]
  have hstep1 : applyGate (.H c2) (ket t) =
      s2 • ket (t[c2 ↦ false]) + (s2 * (if t c2 then -1 else 1)) • ket (t[c2 ↦ true]) := applyGate_H_ket c2 t
  cases hc1 : t c1 with
  | false =>
    have hstep2 : applyGate (.CX c1 c2) (applyGate (.H c2) (ket t)) = applyGate (.H c2) (ket t) := by
      rw [hstep1, map_add, map_smul, map_smul, applyGate_CX_ket, applyGate_CX_ket, h0c1, h1c1, hc1]
      simp [Bool.false_xor, h0w, h1w, h00, h11]
    have hstep3 : applyGate (.H c2) (applyGate (.CX c1 c2) (applyGate (.H c2) (ket t))) = ket t := by
      rw [hstep2, hstep1, map_add, map_smul, map_smul, applyGate_H_ket, applyGate_H_ket, h0w, h1w,
        h00, h01, h10, h11]
      change s2 • (s2 • ket t[c2 ↦ false] + (s2 * (if false = true then -1 else 1)) • ket t[c2 ↦ true]) +
        (s2 * (if t c2 = true then -1 else 1)) •
          (s2 • ket t[c2 ↦ false] + (s2 * (if true = true then -1 else 1)) • ket t[c2 ↦ true]) = _
      ext u
      cases htw : t c2 <;>
        simp only [htw, Bool.false_eq_true, ↓reduceIte, hf_eq, ht_eq,
          Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · linear_combination (2 * ket t u) * hs2
      · linear_combination (2 * ket t u) * hs2
    simpa only [Quantum.run_cons, Quantum.run_nil, LinearMap.comp_apply, LinearMap.id_apply,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul] using hstep3
  | true =>
    have hstep2 : applyGate (.CX c1 c2) (applyGate (.H c2) (ket t)) =
        applyGate (.X c2) (applyGate (.H c2) (ket t)) := by
      rw [hstep1, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
        applyGate_CX_ket, applyGate_CX_ket, applyGate_X_ket, applyGate_X_ket, h0c1, h1c1, hc1]
      simp [Bool.true_xor]
    have hstep3 : applyGate (.H c2) (applyGate (.CX c1 c2) (applyGate (.H c2) (ket t))) =
        Quantum.run ([Gate.H c2, Gate.X c2, Gate.H c2] : Circuit) (ket t) := by
      rw [hstep2]; simp [Quantum.run_cons, Quantum.run_nil]
    rw [show Quantum.run ([Gate.H c2, Gate.CX c1 c2, Gate.H c2] : Circuit) (ket t) =
        applyGate (.H c2) (applyGate (.CX c1 c2) (applyGate (.H c2) (ket t))) by
      simp [Quantum.run_cons, Quantum.run_nil]]
    rw [hstep3, run_HXH_ket c2 t, Bool.true_and]

theorem clCZGate_wf {n s : Nat} (i : Fin s) (c1 c2 : Wire) (hne : c1 ≠ c2) :
    (clCZGate (n := n) i c1 c2).WellFormed :=
  ⟨trivial, hne, trivial, trivial⟩

theorem clCZGate_tCount {n s : Nat} (i : Fin s) (c1 c2 : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clCZGate (n := n) i c1 c2).instantiate read h).tCount = 0 := by
  simp only [clCZGate, Straight.instantiate, AdaptiveCircuit.tCount]
  cases h i <;> simp [ShorECDLP.tCount, tCost]

theorem clCZGate_slots {n s : Nat} (i : Fin s) (c1 c2 : Wire) :
    (clCZGate (n := n) i c1 c2).gateSlots = 3 := rfl

theorem clCZGate_removed {n s : Nat} (i : Fin s) (c1 c2 : Wire) :
    removed 21 (clCZGate (n := n) i c1 c2) = 0 := rfl

theorem clCZGate_wires {n s : Nat} (i : Fin s) (c1 c2 : Wire) :
    ChallengeMigration.straightWires (clCZGate (n := n) i c1 c2) ⊆ [c1, c2] := by
  intro w hw
  simp [clCZGate, ChallengeMigration.straightWires, gateWires] at hw ⊢
  tauto

theorem clCZGate_sim {n s : Nat} (y : Wire) (i : Fin s) (c1 c2 : Wire)
    (hy1 : y ≠ c1) (hy2 : y ≠ c2) (hne : c1 ≠ c2)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clCZGate (n := n) i c1 c2) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun _ st => st) (fun h' st => if h' i then (st c1 && st c2) else false) := by
  unfold CatHistSim clCZGate
  simp only [Straight.instantiate]
  cases hi : h i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, AdaptiveCircuit.run, List.map]
    refine ⟨[1], .cons ?_ .nil, by simp⟩
    change (let h' := ChallengeMigration.historyAfter s h ([] : List Bool)
      ([] : List Bool).length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
      ∀ t : BasisState, True →
        (((LinearMap.id.comp (Quantum.run ([] : Circuit))).comp
          (Quantum.run ([] : Circuit))).comp (Quantum.run ([] : Circuit))) (Prep y (ket t)) =
        (1 : ℂ) • ((if (if h' i then (t c1 && t c2) else false) then (-1 : ℂ) else 1) • Prep y (ket t)))
    refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => ?_⟩
    rw [ChallengeMigration.historyAfter_nil]
    simp [hi, Quantum.run_nil]
  | true =>
    simp only [↓reduceIte, AdaptiveCircuit.run, List.map]
    refine ⟨[1], .cons ?_ .nil, by simp⟩
    change (let h' := ChallengeMigration.historyAfter s h ([] : List Bool)
      ([] : List Bool).length = s - s ∧ ((1 : ℂ) ≠ 0 → h' = h) ∧
      ∀ t : BasisState, True →
        (((LinearMap.id.comp (Quantum.run ([Gate.H c2] : Circuit))).comp
          (Quantum.run ([Gate.CX c1 c2] : Circuit))).comp (Quantum.run ([Gate.H c2] : Circuit))) (Prep y (ket t)) =
        (1 : ℂ) • ((if (if h' i then (t c1 && t c2) else false) then (-1 : ℂ) else 1) • Prep y (ket t)))
    refine ⟨by simp, fun _ => ChallengeMigration.historyAfter_nil h, fun t _ => ?_⟩
    rw [ChallengeMigration.historyAfter_nil]
    have hnw : y ∉ circuitWires ([Gate.H c2, Gate.CX c1 c2, Gate.H c2] : Circuit) := by
      simp [circuitWires, gateWires, hy1, hy2]
    have hcomp : ∀ ψ : State,
        (((LinearMap.id.comp (Quantum.run ([Gate.H c2] : Circuit))).comp
          (Quantum.run ([Gate.CX c1 c2] : Circuit))).comp
          (Quantum.run ([Gate.H c2] : Circuit))) ψ =
        Quantum.run ([Gate.H c2, Gate.CX c1 c2, Gate.H c2] : Circuit) ψ := by
      intro ψ; simp [Quantum.run_cons, Quantum.run_nil]
    simp only [hi, ↓reduceIte, one_smul]
    rw [hcomp, prep_circuit y ([Gate.H c2, Gate.CX c1 c2, Gate.H c2] : Circuit) hnw (ket t),
      run_HCXH_ket c1 c2 hne t, map_smul]

/-- Zero-T classically controlled global `-1` phase flip on a clean `|0⟩` wire `w`:
    `X w ; H w ; X w ; H w ; X w` (`0` T-cost, `5` gateSlots). -/
def clGlobalFlipGate {n s : Nat} (i : Fin s) (w : Wire) : Straight n s s :=
  .recordGate i true (.X w)
    (.recordGate i true (.H w)
      (.recordGate i true (.X w)
        (.recordGate i true (.H w)
          (.recordGate i true (.X w) .done))))

theorem clGlobalFlipGate_wf {n s : Nat} (i : Fin s) (w : Wire) :
    (clGlobalFlipGate (n := n) i w).WellFormed :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem clGlobalFlipGate_tCount {n s : Nat} (i : Fin s) (w : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clGlobalFlipGate (n := n) i w).instantiate read h).tCount = 0 := by
  simp only [clGlobalFlipGate, Straight.instantiate, AdaptiveCircuit.tCount]
  cases h i <;> simp [ShorECDLP.tCount, tCost]

theorem clGlobalFlipGate_slots {n s : Nat} (i : Fin s) (w : Wire) :
    (clGlobalFlipGate (n := n) i w).gateSlots = 5 := rfl

theorem clGlobalFlipGate_removed {n s : Nat} (i : Fin s) (w : Wire) :
    removed 21 (clGlobalFlipGate (n := n) i w) = 0 := rfl

theorem clGlobalFlipGate_wires {n s : Nat} (i : Fin s) (w : Wire) :
    ChallengeMigration.straightWires (clGlobalFlipGate (n := n) i w) ⊆ [w] := by
  intro u hu
  simp [clGlobalFlipGate, ChallengeMigration.straightWires, gateWires] at hu ⊢
  exact hu

theorem clGlobalFlipGate_sim {n s : Nat} (y : Wire) (i : Fin s) (w : Wire) (hwy : y ≠ w)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clGlobalFlipGate (n := n) i w) h
      (fun h' => h' = h) (fun _ st => st w = false)
      (fun _ st => st) (fun h' _ => h' i) := by
  have h1 : clGlobalFlipGate (n := n) i w =
      ((.recordGate i true (.X w) .done : Straight n s s).append (clZGate i w)).append
        (.recordGate i true (.X w) .done) := rfl
  rw [h1]
  have hx := fun (h0 : Fin s → Bool) => CatHistSim.ofRecordGate (n := n) y i (.X w)
    (by simp [gateWires, hwy]) read h0 (fun t => t[w ↦ !t w]) (fun _ => false) (fun _ => True)
    (fun t _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul])
  have h12 : CatHistSim y read
      ((.recordGate i true (.X w) .done : Straight n s s).append (clZGate i w)) h
      (fun h' => h' = h) (fun _ st => st w = false)
      (fun h' st => if h' i then st[w ↦ !st w] else st) (fun h' _ => h' i) :=
    CatHistSim.seq (hx h)
      (fun h1 _ _ => clZGate_sim y i w hwy read h1)
      (fun _ _ _ _ h1eq h2eq => h2eq.trans h1eq)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun h1 h2 st _ _ h1eq h2eq hst0 => by
        subst h2eq; subst h1eq
        refine ⟨rfl, ?_⟩
        cases h2 i with
        | false => simp
        | true => simp [upd, hst0])
  refine CatHistSim.seq h12
    (fun h2 _ _ => hx h2)
    (fun _ _ _ _ h2eq h3eq => h3eq.trans h2eq)
    (fun _ _ _ _ _ hv => hv)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun h2 h3 st _ _ h2eq h3eq hst0 => by
      subst h3eq; subst h2eq
      refine ⟨?_, ?_⟩
      · cases h3 i with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          funext u; by_cases hu : u = w <;> simp [upd, hu]
      · cases h3 i <;> simp)

/-- Controlled bitwise NOT across a register `ws` (`CX ctrl w` for each `w ∈ ws`, `0` T-cost). -/
def ctrlNotReg {n s : Nat} (ctrl : Wire) : List Wire → Straight n s s
  | [] => .done
  | w :: ws => .gate (.literal (.CX ctrl w)) (ctrlNotReg ctrl ws)

/-- Pure state action of `ctrlNotReg`: flips every wire in `ws` when `cond = true`. -/
def flipWires (cond : Bool) : List Wire → BasisState → BasisState
  | [], st => st
  | w :: ws, st => flipWires cond ws (if cond then st[w ↦ !st w] else st)

theorem flipWires_false (ws : List Wire) (st : BasisState) : flipWires false ws st = st := by
  induction ws generalizing st with
  | nil => rfl
  | cons w ws ih => simp [flipWires, ih]

theorem flipWires_outside (cond : Bool) (ws : List Wire) (st : BasisState) (u : Wire) (hu : u ∉ ws) :
    flipWires cond ws st u = st u := by
  induction ws generalizing st with
  | nil => rfl
  | cons w ws ih =>
    have hne : u ≠ w := fun e => hu (e ▸ List.mem_cons_self)
    have hns : u ∉ ws := fun hm => hu (List.mem_cons_of_mem _ hm)
    simp only [flipWires, ih _ hns]
    cases cond <;> simp [upd, hne]

theorem flipWires_mem (ws : List Wire) (hnd : ws.Nodup) (st : BasisState) (u : Wire) (hu : u ∈ ws) :
    flipWires true ws st u = !st u := by
  induction ws generalizing st with
  | nil => simp at hu
  | cons w ws ih =>
    obtain ⟨hw, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [flipWires, ↓reduceIte]
    rcases List.mem_cons.mp hu with rfl | hm
    · rw [flipWires_outside true ws _ u hw]; simp [upd]
    · have hne : u ≠ w := fun e => hw (e ▸ hm)
      rw [ih hnd' _ hm]; simp [upd, hne]

theorem flipWires_invol (cond : Bool) (ws : List Wire) (hnd : ws.Nodup) (st : BasisState) :
    flipWires cond ws (flipWires cond ws st) = st := by
  cases cond with
  | false => simp [flipWires_false]
  | true =>
    funext u
    by_cases hu : u ∈ ws
    · rw [flipWires_mem ws hnd _ u hu, flipWires_mem ws hnd st u hu, Bool.not_not]
    · rw [flipWires_outside true ws _ u hu, flipWires_outside true ws st u hu]

theorem regValue_flipWires_true (ws : List Wire) (hnd : ws.Nodup) (st : BasisState) :
    ECDSAAdd.regValue ws (flipWires true ws st) = 2 ^ ws.length - 1 - ECDSAAdd.regValue ws st := by
  induction ws generalizing st with
  | nil => simp [ECDSAAdd.regValue, flipWires]
  | cons w ws ih =>
    obtain ⟨hw, hnd'⟩ := List.nodup_cons.mp hnd
    have hlt := ECDSAAdd.Arithmetic.regValue_lt ws st
    have hbit : flipWires true (w :: ws) st w = !st w := flipWires_mem (w :: ws) hnd st w List.mem_cons_self
    have hrest : ECDSAAdd.regValue ws (flipWires true (w :: ws) st) = 2 ^ ws.length - 1 - ECDSAAdd.regValue ws st := by
      have hcongr : ECDSAAdd.regValue ws (flipWires true (w :: ws) st) = ECDSAAdd.regValue ws (flipWires true ws st) := by
        apply ECDSAAdd.Arithmetic.regValue_congr
        intro u hu
        have hne : u ≠ w := fun e => hw (e ▸ hu)
        rw [flipWires_mem (w :: ws) hnd st u (List.mem_cons_of_mem _ hu), flipWires_mem ws hnd' st u hu]
      rw [hcongr, ih hnd' st]
    have hcons : ∀ (a : Wire) (l : List Wire) (t : BasisState),
        ECDSAAdd.regValue (a :: l) t = (if t a then 1 else 0) + 2 * ECDSAAdd.regValue l t := fun _ _ _ => rfl
    rw [hcons, hcons, hbit, hrest]
    simp only [List.length_cons, pow_succ']
    have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
    cases st w <;> simp <;> omega

theorem msbVal_flipWires_true (ws : List Wire) (hnd : ws.Nodup) (st : BasisState) :
    msbVal ws (flipWires true ws st) = 2 ^ ws.length - 1 - msbVal ws st := by
  induction ws generalizing st with
  | nil => simp [msbVal, flipWires]
  | cons w ws ih =>
    obtain ⟨hw, hnd'⟩ := List.nodup_cons.mp hnd
    have hlt := msbVal_lt ws st
    have hbit : flipWires true (w :: ws) st w = !st w := flipWires_mem (w :: ws) hnd st w List.mem_cons_self
    have hrest : msbVal ws (flipWires true (w :: ws) st) = 2 ^ ws.length - 1 - msbVal ws st := by
      have hcongr : msbVal ws (flipWires true (w :: ws) st) = msbVal ws (flipWires true ws st) := by
        apply msbVal_congr
        intro u hu
        rw [flipWires_mem (w :: ws) hnd st u (List.mem_cons_of_mem _ hu), flipWires_mem ws hnd' st u hu]
      rw [hcongr, ih hnd' st]
    simp only [msbVal, List.length_cons, pow_succ', hbit, hrest]
    have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
    cases st w <;> simp <;> omega

theorem setRegVal_flipWires_true (ws : List Wire) (hnd : ws.Nodup) (v : Nat) (hv : v < 2 ^ ws.length) (st : BasisState) :
    flipWires true ws (setRegVal ws v st) = setRegVal ws (2 ^ ws.length - 1 - v) st := by
  apply setRegVal_eq_of_regValue ws hnd
  · rw [regValue_flipWires_true ws hnd, setRegVal_regValue ws hnd, Nat.mod_eq_of_lt hv,
      setRegVal_regValue ws hnd, Nat.mod_eq_of_lt (by omega)]
  · intro u hu
    rw [flipWires_outside true ws _ u hu, setRegVal_outside ws v st u hu, setRegVal_outside ws _ st u hu]

theorem ctrlNotReg_wf {n s : Nat} (ctrl : Wire) (ws : List Wire) (hc : ctrl ∉ ws) :
    (ctrlNotReg (n := n) (s := s) ctrl ws).WellFormed := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨fun e => hc (e ▸ List.mem_cons_self), ih (fun hm => hc (List.mem_cons_of_mem _ hm))⟩

theorem ctrlNotReg_tCount {n s : Nat} (ctrl : Wire) (ws : List Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((ctrlNotReg (n := n) (s := s) ctrl ws).instantiate read h).tCount = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [ctrlNotReg, Straight.instantiate, AdaptiveCircuit.tCount, TemplateGate.instantiate, ShorECDLP.tCount, tCost, ih]

theorem ctrlNotReg_slots {n s : Nat} (ctrl : Wire) (ws : List Wire) :
    (ctrlNotReg (n := n) (s := s) ctrl ws).gateSlots = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ctrlNotReg, Straight.gateSlots, ih]; omega

theorem ctrlNotReg_removed {n s : Nat} (ctrl : Wire) (ws : List Wire) :
    removed 21 (ctrlNotReg (n := n) (s := s) ctrl ws) = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ctrlNotReg, removed, largePhase, ih]

theorem ctrlNotReg_wires {n s : Nat} (ctrl : Wire) (ws : List Wire) :
    ChallengeMigration.straightWires (ctrlNotReg (n := n) (s := s) ctrl ws) ⊆ ctrl :: ws := by
  induction ws with
  | nil => intro u hu; cases hu
  | cons w ws ih =>
    intro u hu
    simp only [ctrlNotReg, ChallengeMigration.straightWires, gateWires, List.mem_append] at hu
    rcases hu with hhd | htl
    · rcases List.mem_cons.mp hhd with rfl | hhd'
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hhd' with rfl | hnil
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · cases hnil
    · have hm := ih htl
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')

theorem ctrlNotReg_sim {n s : Nat} (y ctrl : Wire) (ws : List Wire)
    (hyc : y ≠ ctrl) (hyw : y ∉ ws) (hcw : ctrl ∉ ws)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (ctrlNotReg (n := n) (s := s) ctrl ws) h
      (fun h' => h' = h) (fun _ _ => True)
      (fun _ st => flipWires (st ctrl) ws st) (fun _ _ => false) := by
  induction ws generalizing h with
  | nil =>
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ e => e) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | cons w ws ih =>
    have hyw0 : y ≠ w := fun e => hyw (e ▸ List.mem_cons_self)
    have hcw0 : ctrl ≠ w := fun e => hcw (e ▸ List.mem_cons_self)
    have hstep1 := CatHistSim.ofLitGate (n := n) (s := s) y (.CX ctrl w)
      (by simp [gateWires, hyc, hyw0]) read h
      (fun t => if t ctrl then t[w ↦ !t w] else t) (fun _ => false) (fun _ => True)
      (fun t _ => by
        simp only [applyGate_CX_ket, Bool.false_eq_true, ↓reduceIte, one_smul]
        cases hc : t ctrl with
        | false =>
          have heq : t[w ↦ t w] = t := by funext u; by_cases hu : u = w <;> simp [upd, hu]
          simp [heq]
        | true =>
          have heq : t[w ↦ !t w] = t[w ↦ !t w] := rfl
          simp)
    have hsplit : ctrlNotReg (n := n) (s := s) ctrl (w :: ws) =
        (.gate (.literal (.CX ctrl w)) .done : Straight n s s).append (ctrlNotReg ctrl ws) := rfl
    rw [hsplit]
    refine CatHistSim.seq hstep1
      (fun h1 _ _ => ih (fun hm => hyw (List.mem_cons_of_mem _ hm)) (fun hm => hcw (List.mem_cons_of_mem _ hm)) h1)
      (fun _ _ _ _ h1 h2 => h2.trans h1)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ _ _ => by
        have hct : (if st ctrl then st[w ↦ !st w] else st) ctrl = st ctrl := by
          cases hc : st ctrl <;> simp [upd, hcw0, hc]
        simp [flipWires, hct])

/-! ## Section 2. Pure Boolean Möbius Transform & Classical `ClSpec` Butterfly (`0` T-gates!) -/

/-- Recursive Boolean Möbius transform on `2^d` truth-table entries. -/
def mobius : Nat → (Nat → Bool) → Nat → Bool
  | 0, f, m => f m
  | d + 1, f, m =>
    if m < 2 ^ d then mobius d f m
    else xor (mobius d f (m - 2 ^ d)) (mobius d (fun j => f (j + 2 ^ d)) (m - 2 ^ d))

/-- Evaluate an ANF table `g` at input `x < 2^d` (MSB-first binary tree). -/
def evalAnf : Nat → (Nat → Bool) → Nat → Bool
  | 0, g, _ => g 0
  | d + 1, g, x =>
    if x < 2 ^ d then evalAnf d g x
    else xor (evalAnf d g (x - 2 ^ d)) (evalAnf d (fun m => g (m + 2 ^ d)) (x - 2 ^ d))

/-- Monomial inclusion predicate: every 1-bit of `m` (in the low `d` bits) is also 1 in `x`. -/
def subMask : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | d + 1, m, x =>
    let mHi := decide (2 ^ d ≤ m)
    let xHi := decide (2 ^ d ≤ x)
    (!mHi || xHi) && subMask d (if mHi then m - 2 ^ d else m) (if xHi then x - 2 ^ d else x)

/-- XOR fold over `0 .. cnt - 1`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, f => xor (xorRange k f) (f k)

theorem xorRange_add (a b : Nat) (f : Nat → Bool) :
    xorRange (a + b) f = xor (xorRange a f) (xorRange b (fun i => f (a + i))) := by
  induction b with
  | zero => simp [xorRange]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, xorRange, xorRange, ih, Bool.xor_assoc]

theorem xorRange_congr (k : Nat) (f g : Nat → Bool) (h : ∀ i < k, f i = g i) :
    xorRange k f = xorRange k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem xorRange_xor (k : Nat) (f g : Nat → Bool) :
    xorRange k (fun i => xor (f i) (g i)) = xor (xorRange k f) (xorRange k g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih]
    cases xorRange k f <;> cases xorRange k g <;> cases f k <;> cases g k <;> rfl

theorem xorRange_false (k : Nat) : xorRange k (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [xorRange, ih]

theorem evalAnf_congr (d : Nat) :
    ∀ (f g : Nat → Bool), (∀ m < 2 ^ d, f m = g m) → ∀ x < 2 ^ d, evalAnf d f x = evalAnf d g x := by
  induction d with
  | zero => intro f g h x hx; exact h 0 (by omega)
  | succ d ih =>
    intro f g h x hx
    simp only [evalAnf]
    split_ifs with hlt
    · exact ih f g (fun m hm => h m (by rw [pow_succ']; omega)) x hlt
    · rw [ih f g (fun m hm => h m (by rw [pow_succ']; omega)) (x - 2 ^ d) (by rw [pow_succ'] at hx; omega),
        ih (fun m => f (m + 2 ^ d)) (fun m => g (m + 2 ^ d))
          (fun m hm => h (m + 2 ^ d) (by rw [pow_succ']; omega)) (x - 2 ^ d) (by rw [pow_succ'] at hx; omega)]

theorem evalAnf_xor (d : Nat) :
    ∀ (f g : Nat → Bool) (x : Nat), evalAnf d (fun m => xor (f m) (g m)) x = xor (evalAnf d f x) (evalAnf d g x) := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro f g x
    simp only [evalAnf]
    split_ifs
    · exact ih f g x
    · rw [ih f g (x - 2 ^ d), ih (fun m => f (m + 2 ^ d)) (fun m => g (m + 2 ^ d)) (x - 2 ^ d)]
      cases evalAnf d f (x - 2 ^ d) <;> cases evalAnf d g (x - 2 ^ d) <;>
        cases evalAnf d (fun m => f (m + 2 ^ d)) (x - 2 ^ d) <;>
        cases evalAnf d (fun m => g (m + 2 ^ d)) (x - 2 ^ d) <;> rfl

/-- Exact Boolean Möbius inversion theorem: `evalAnf d (mobius d f) x = f x` for all `x < 2^d`! -/
theorem evalAnf_mobius (d : Nat) :
    ∀ (f : Nat → Bool) (x : Nat), x < 2 ^ d → evalAnf d (mobius d f) x = f x := by
  induction d with
  | zero =>
    intro f x hx
    have hx0 : x = 0 := by omega
    subst hx0; rfl
  | succ d ih =>
    intro f x hx
    have hlo : ∀ m < 2 ^ d, mobius (d + 1) f m = mobius d f m := fun m hm => by simp [mobius, hm]
    have hhi : ∀ m < 2 ^ d, mobius (d + 1) f (m + 2 ^ d) =
        xor (mobius d f m) (mobius d (fun j => f (j + 2 ^ d)) m) := fun m hm => by
      have hge : ¬ (m + 2 ^ d < 2 ^ d) := by omega
      simp [mobius, hge]
    simp only [evalAnf]
    split_ifs with hlt
    · rw [evalAnf_congr d _ _ hlo x hlt, ih f x hlt]
    · have hx' : x - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hx; omega
      rw [evalAnf_congr d _ _ hlo (x - 2 ^ d) hx',
        evalAnf_congr d _ (fun m => xor (mobius d f m) (mobius d (fun j => f (j + 2 ^ d)) m)) hhi (x - 2 ^ d) hx',
        evalAnf_xor d, ih f (x - 2 ^ d) hx', ih (fun j => f (j + 2 ^ d)) (x - 2 ^ d) hx']
      have hre : x - 2 ^ d + 2 ^ d = x := by omega
      rw [hre]
      cases f (x - 2 ^ d) <;> cases f x <;> rfl

/-- Exact sum form of `evalAnf`: XOR over all `m < 2^d` of `g m && subMask d m x`. -/
theorem evalAnf_eq_xorRange (d : Nat) :
    ∀ (g : Nat → Bool) (x : Nat), x < 2 ^ d →
      evalAnf d g x = xorRange (2 ^ d) (fun m => g m && subMask d m x) := by
  induction d with
  | zero =>
    intro g x hx
    simp [evalAnf, xorRange, subMask]
  | succ d ih =>
    intro g x hx
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    rw [h2, xorRange_add]
    simp only [evalAnf]
    split_ifs with hlt
    · have hleft : xorRange (2 ^ d) (fun m => g m && subMask (d + 1) m x) =
          xorRange (2 ^ d) (fun m => g m && subMask d m x) := by
        apply xorRange_congr; intro m hm
        have h1 : ¬ (2 ^ d ≤ m) := by omega
        have h2' : ¬ (2 ^ d ≤ x) := by omega
        simp [subMask, h1, h2']
      have hright : xorRange (2 ^ d) (fun i => g (2 ^ d + i) && subMask (d + 1) (2 ^ d + i) x) = false := by
        rw [← xorRange_false (2 ^ d)]
        apply xorRange_congr; intro i _
        have h1 : 2 ^ d ≤ 2 ^ d + i := by omega
        have h2' : ¬ (2 ^ d ≤ x) := by omega
        simp [subMask, h1, h2']
      rw [hleft, hright, Bool.xor_false, ih g x hlt]
    · have hx' : x - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hx; omega
      have hge : 2 ^ d ≤ x := by omega
      have hleft : xorRange (2 ^ d) (fun m => g m && subMask (d + 1) m x) =
          xorRange (2 ^ d) (fun m => g m && subMask d m (x - 2 ^ d)) := by
        apply xorRange_congr; intro m hm
        have h1 : ¬ (2 ^ d ≤ m) := by omega
        simp [subMask, h1, hge]
      have hright : xorRange (2 ^ d) (fun i => g (2 ^ d + i) && subMask (d + 1) (2 ^ d + i) x) =
          xorRange (2 ^ d) (fun i => g (i + 2 ^ d) && subMask d i (x - 2 ^ d)) := by
        apply xorRange_congr; intro i _
        have h1 : 2 ^ d ≤ 2 ^ d + i := by omega
        simp [subMask, h1, hge, Nat.add_comm]
      rw [hleft, hright, ih g (x - 2 ^ d) hx', ih (fun m => g (m + 2 ^ d)) (x - 2 ^ d) hx']

/-- Split form of `evalAnf` across `k1 + k2` bits (`x = xLo * 2^k2 + xHi`). -/
theorem evalAnf_split (k1 k2 : Nat) (g : Nat → Bool) (xLo xHi : Nat)
    (hLo : xLo < 2 ^ k1) (hHi : xHi < 2 ^ k2) :
    evalAnf (k1 + k2) g (xLo * 2 ^ k2 + xHi) =
      xorRange (2 ^ k1) (fun mLo =>
        xorRange (2 ^ k2) (fun mHi =>
          g (mLo * 2 ^ k2 + mHi) && (subMask k1 mLo xLo && subMask k2 mHi xHi))) := by
  induction k1 generalizing g xLo with
  | zero =>
    have hx0 : xLo = 0 := by omega
    subst hx0
    simp only [Nat.zero_add, Nat.zero_mul, pow_zero, xorRange, Bool.false_xor, subMask, Bool.true_and]
    exact evalAnf_eq_xorRange k2 g xHi hHi
  | succ k1 ih =>
    have hpow : 2 ^ (k1 + 1) = 2 ^ k1 + 2 ^ k1 := by rw [pow_succ']; omega
    have hpow_tot : 2 ^ (k1 + 1 + k2) = 2 ^ (k1 + k2) + 2 ^ (k1 + k2) := by
      rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega, pow_succ']; omega
    have hstep_pow : 2 ^ k1 * 2 ^ k2 = 2 ^ (k1 + k2) := (pow_add 2 k1 k2).symm
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega, evalAnf, hpow, xorRange_add]
    by_cases hlt : xLo < 2 ^ k1
    · have hlt2 : xLo * 2 ^ k2 + xHi < 2 ^ (k1 + k2) := by
        have h1 : (xLo + 1) * 2 ^ k2 ≤ 2 ^ k1 * 2 ^ k2 := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul, hstep_pow] at h1; omega
      rw [if_pos hlt2, ih g xLo hlt]
      have hL : xorRange (2 ^ k1) (fun mLo => xorRange (2 ^ k2) (fun mHi =>
            g (mLo * 2 ^ k2 + mHi) && (subMask (k1 + 1) mLo xLo && subMask k2 mHi xHi))) =
          xorRange (2 ^ k1) (fun mLo => xorRange (2 ^ k2) (fun mHi =>
            g (mLo * 2 ^ k2 + mHi) && (subMask k1 mLo xLo && subMask k2 mHi xHi))) := by
        apply xorRange_congr; intro mLo hmLo
        apply xorRange_congr; intro mHi _
        have h1 : ¬ (2 ^ k1 ≤ mLo) := by omega
        have h2 : ¬ (2 ^ k1 ≤ xLo) := by omega
        simp [subMask, h1, h2]
      have hR : xorRange (2 ^ k1) (fun i => xorRange (2 ^ k2) (fun mHi =>
            g ((2 ^ k1 + i) * 2 ^ k2 + mHi) && (subMask (k1 + 1) (2 ^ k1 + i) xLo && subMask k2 mHi xHi))) = false := by
        rw [← xorRange_false (2 ^ k1)]
        apply xorRange_congr; intro i _
        rw [← xorRange_false (2 ^ k2)]
        apply xorRange_congr; intro mHi _
        have h1 : 2 ^ k1 ≤ 2 ^ k1 + i := by omega
        have h2 : ¬ (2 ^ k1 ≤ xLo) := by omega
        simp [subMask, h1, h2]
      rw [hL, hR, Bool.xor_false]
    · have hge : 2 ^ k1 ≤ xLo := by omega
      have hge2 : ¬ (xLo * 2 ^ k2 + xHi < 2 ^ (k1 + k2)) := by
        have h1 : 2 ^ k1 * 2 ^ k2 ≤ xLo * 2 ^ k2 := Nat.mul_le_mul_right _ hge
        rw [hstep_pow] at h1; omega
      have hx' : xLo - 2 ^ k1 < 2 ^ k1 := by rw [pow_succ'] at hLo; omega
      have hsub : xLo * 2 ^ k2 + xHi - 2 ^ (k1 + k2) = (xLo - 2 ^ k1) * 2 ^ k2 + xHi := by
        rw [← hstep_pow, Nat.sub_mul]
        have h1 : 2 ^ k1 * 2 ^ k2 ≤ xLo * 2 ^ k2 := Nat.mul_le_mul_right _ hge
        omega
      rw [if_neg hge2, hsub, ih g (xLo - 2 ^ k1) hx', ih (fun m => g (m + 2 ^ (k1 + k2))) (xLo - 2 ^ k1) hx']
      have hL : xorRange (2 ^ k1) (fun mLo => xorRange (2 ^ k2) (fun mHi =>
            g (mLo * 2 ^ k2 + mHi) && (subMask (k1 + 1) mLo xLo && subMask k2 mHi xHi))) =
          xorRange (2 ^ k1) (fun mLo => xorRange (2 ^ k2) (fun mHi =>
            g (mLo * 2 ^ k2 + mHi) && (subMask k1 mLo (xLo - 2 ^ k1) && subMask k2 mHi xHi))) := by
        apply xorRange_congr; intro mLo hmLo
        apply xorRange_congr; intro mHi _
        have h1 : ¬ (2 ^ k1 ≤ mLo) := by omega
        simp [subMask, h1, hge]
      have hR : xorRange (2 ^ k1) (fun i => xorRange (2 ^ k2) (fun mHi =>
            g ((2 ^ k1 + i) * 2 ^ k2 + mHi) && (subMask (k1 + 1) (2 ^ k1 + i) xLo && subMask k2 mHi xHi))) =
          xorRange (2 ^ k1) (fun i => xorRange (2 ^ k2) (fun mHi =>
            g (i * 2 ^ k2 + mHi + 2 ^ (k1 + k2)) && (subMask k1 i (xLo - 2 ^ k1) && subMask k2 mHi xHi))) := by
        apply xorRange_congr; intro i _
        apply xorRange_congr; intro mHi _
        have h1 : 2 ^ k1 ≤ 2 ^ k1 + i := by omega
        have hidx : (2 ^ k1 + i) * 2 ^ k2 + mHi = i * 2 ^ k2 + mHi + 2 ^ (k1 + k2) := by
          rw [Nat.add_mul, hstep_pow]; omega
        simp [subMask, h1, hge, hidx]
      rw [hL, hR]

/-- Classical `ClSpec` pointwise XOR of two `cnt`-slot arrays (`cnt` `clXorP` gates, `0` T-cost). -/
def clXorArrP {n : Nat} (cl0 : Wire) :
    (cnt s : Nat) → (Fin cnt → Fin s) → (Fin cnt → Fin s) → Straight n s (s + cnt)
  | 0, s, _, _ => .done
  | cnt + 1, s, a, b =>
    castStraight (by omega)
      ((clXorP cl0 s (a 0) (b 0)).append
        (clXorArrP cl0 cnt (s + 1)
          (fun i => Fin.castLE (by omega) (a i.succ))
          (fun i => Fin.castLE (by omega) (b i.succ))))

def clXorArrOut (cnt s : Nat) (i : Fin cnt) : Fin (s + cnt) :=
  ⟨s + i.val, by omega⟩

theorem clXorArrP_spec {n : Nat} (cl0 cl1 : Wire) (cnt : Nat) :
    ∀ (s : Nat) (a b : Fin cnt → Fin s),
      ClSpec cl0 cl1 (clXorArrP (n := n) cl0 cnt s a b) (fun h h' =>
        ∀ i : Fin cnt, h' (clXorArrOut cnt s i) = xor (h (a i)) (h (b i))) := by
  induction cnt with
  | zero =>
    intro s _ _
    exact (clNopP_spec cl0 cl1 s).weaken (fun _ _ _ _ i => Fin.elim0 i)
  | succ cnt ih =>
    intro s a b
    refine (ClSpec.seqCast (by omega) (clXorP_spec cl0 cl1 s (a 0) (b 0))
      (ih (s + 1)
        (fun i => Fin.castLE (by omega) (a i.succ))
        (fun i => Fin.castLE (by omega) (b i.succ)))).weaken ?_
    intro h h' _ ⟨h1, hp01, hp12, hx0, hrest⟩ i
    cases i using Fin.cases with
    | zero =>
      have hcast : clXorArrOut (cnt + 1) s 0 =
          Fin.cast (by omega) (Fin.castLE (show s + 1 ≤ s + 1 + cnt by omega) ⟨s, by omega⟩) := by
        ext; simp [clXorArrOut]
      rw [hcast, hp12 ⟨s, by omega⟩, hx0]
    | succ j =>
      have hcast : clXorArrOut (cnt + 1) s j.succ = Fin.cast (by omega) (clXorArrOut cnt (s + 1) j) := by
        ext; simp [clXorArrOut]; omega
      have hrj := hrest j
      dsimp only at hrj
      rw [hcast, hrj, hp01 (a j.succ), hp01 (b j.succ)]

/-- Record count of `clMobiusP d`: `d * 2^(d - 1)` (at `d = 6`: `192` classical XORs!). -/
def mobiusLen : Nat → Nat
  | 0 => 0
  | d + 1 => mobiusLen d + mobiusLen d + 2 ^ d

/-- Output slot map of `clMobiusP d` (standalone structural recursion). -/
def clMobiusOut : (d s : Nat) → (Fin (2 ^ d) → Fin s) → Fin (2 ^ d) → Fin (s + mobiusLen d)
  | 0, s, f, i => Fin.cast (by simp [mobiusLen]) (f i)
  | d + 1, s, f, i =>
    if hi : i.val < 2 ^ d then
      Fin.cast (by simp only [mobiusLen]; omega)
        (Fin.castLE (show s + mobiusLen d ≤ s + mobiusLen d + mobiusLen d + 2 ^ d by omega)
          (clMobiusOut d s (fun j => f ⟨j.val, by rw [pow_succ']; omega⟩) ⟨i.val, hi⟩))
    else
      Fin.cast (by simp only [mobiusLen]; omega)
        (clXorArrOut (2 ^ d) (s + mobiusLen d + mobiusLen d) ⟨i.val - 2 ^ d, by
          have hlt : i.val < 2 ^ (d + 1) := i.isLt
          have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
          omega⟩)

/-- Recursive classical Möbius transform in `ClSpec` (`0` T-cost, `d * 2^(d-1)` records). -/
def clMobiusP {n : Nat} (cl0 : Wire) :
    (d s : Nat) → (Fin (2 ^ d) → Fin s) → Straight n s (s + mobiusLen d)
  | 0, s, _ => castStraight (by simp [mobiusLen]) (.done : Straight n s s)
  | d + 1, s, f =>
    let s1 := s + mobiusLen d
    let p1 := clMobiusP cl0 d s (fun i => f ⟨i.val, by rw [pow_succ']; omega⟩)
    let s2 := s1 + mobiusLen d
    let p2 := clMobiusP cl0 d s1 (fun i => Fin.castLE (by omega) (f ⟨i.val + 2 ^ d, by rw [pow_succ']; omega⟩))
    let loOut : Fin (2 ^ d) → Fin s2 := fun i => Fin.castLE (by omega) (clMobiusOut d s (fun j => f ⟨j.val, by rw [pow_succ']; omega⟩) i)
    let hiOut : Fin (2 ^ d) → Fin s2 := clMobiusOut d s1 (fun j => Fin.castLE (by omega) (f ⟨j.val + 2 ^ d, by rw [pow_succ']; omega⟩))
    let p3 := clXorArrP cl0 (2 ^ d) s2 loOut hiOut
    castStraight (by simp only [mobiusLen]; omega) ((p1.append p2).append p3)

theorem clMobiusP_spec {n : Nat} (cl0 cl1 : Wire) (d : Nat) :
    ∀ (s : Nat) (f : Fin (2 ^ d) → Fin s),
      ClSpec cl0 cl1 (clMobiusP (n := n) cl0 d s f) (fun h h' =>
        ∀ i : Fin (2 ^ d),
          h' (clMobiusOut d s f i) =
            mobius d (fun j => if hj : j < 2 ^ d then h (f ⟨j, hj⟩) else false) i.val) := by
  induction d with
  | zero =>
    intro s f
    refine (ClSpec.castEnd (by simp [mobiusLen]) (clNopP_spec cl0 cl1 s)).weaken ?_
    intro h h' hpres _ i
    have hi0 : i.val = 0 := by omega
    have hi_eq : i = ⟨0, by decide⟩ := Fin.ext hi0
    subst hi_eq
    simpa [clMobiusOut, mobius] using hpres (f ⟨0, by decide⟩)
  | succ d ih =>
    intro s f
    let fLo : Fin (2 ^ d) → Fin s := fun i => f ⟨i.val, by rw [pow_succ']; omega⟩
    let s1 := s + mobiusLen d
    let fHi : Fin (2 ^ d) → Fin s1 := fun i => Fin.castLE (by omega) (f ⟨i.val + 2 ^ d, by rw [pow_succ']; omega⟩)
    let s2 := s1 + mobiusLen d
    let loOut : Fin (2 ^ d) → Fin s2 := fun i => Fin.castLE (by omega) (clMobiusOut d s fLo i)
    let hiOut : Fin (2 ^ d) → Fin s2 := clMobiusOut d s1 fHi
    have hp12 := ClSpec.seq (ih s fLo) (ih s1 fHi)
    have hlen_m : s2 + 2 ^ d = s + mobiusLen (d + 1) := by simp only [s2, s1, mobiusLen]; omega
    have hp123 := ClSpec.seqCast hlen_m hp12 (clXorArrP_spec (n := n) cl0 cl1 (2 ^ d) s2 loOut hiOut)
    refine hp123.weaken ?_
    intro h h' _ ⟨h2, hp02, hp23, ⟨h1, hp01, hp12', hlo, hhi⟩, hxor⟩ i
    have hmob_congr : ∀ (a b : Nat → Bool), (∀ j < 2 ^ d, a j = b j) → ∀ m < 2 ^ d, mobius d a m = mobius d b m := by
      have aux : ∀ k (a b : Nat → Bool), (∀ j < 2 ^ k, a j = b j) → ∀ m < 2 ^ k, mobius k a m = mobius k b m := by
        intro k; induction k with
        | zero => intro a b hab m hm; exact hab m hm
        | succ k ihk =>
          intro a b hab m hm
          simp only [mobius]
          split_ifs with hlt
          · exact ihk a b (fun j hj => hab j (by rw [pow_succ']; omega)) m hlt
          · rw [ihk a b (fun j hj => hab j (by rw [pow_succ']; omega)) (m - 2 ^ k) (by rw [pow_succ'] at hm; omega),
              ihk (fun j => a (j + 2 ^ k)) (fun j => b (j + 2 ^ k))
                (fun j hj => hab (j + 2 ^ k) (by rw [pow_succ']; omega)) (m - 2 ^ k) (by rw [pow_succ'] at hm; omega)]
      exact aux d
    have hlo_eq : ∀ (m : Nat) (hm : m < 2 ^ d),
        h2 (loOut ⟨m, hm⟩) = mobius d (fun j => if hj : j < 2 ^ (d + 1) then h (f ⟨j, hj⟩) else false) m := by
      intro m hm
      have h1' : h2 (loOut ⟨m, hm⟩) = h1 (clMobiusOut d s fLo ⟨m, hm⟩) := hp12' _
      rw [h1', hlo ⟨m, hm⟩]
      exact hmob_congr _ _ (fun j hj => by
        have hj2 : j < 2 ^ (d + 1) := by rw [pow_succ']; omega
        simp [fLo, hj, hj2]) m hm
    have hhi_eq : ∀ (m : Nat) (hm : m < 2 ^ d),
        h2 (hiOut ⟨m, hm⟩) = mobius d (fun j => if hj : j + 2 ^ d < 2 ^ (d + 1) then h (f ⟨j + 2 ^ d, hj⟩) else false) m := by
      intro m hm
      rw [hhi ⟨m, hm⟩]
      exact hmob_congr _ _ (fun j hj => by
        have hj2 : j + 2 ^ d < 2 ^ (d + 1) := by rw [pow_succ']; omega
        simp only [hj, hj2, ↓reduceDIte, fHi, hp01]) m hm
    simp only [clMobiusOut, mobius]
    split_ifs with hlt
    · have hc : h' (Fin.cast hlen_m
          (Fin.castLE (show s + mobiusLen d ≤ s2 + 2 ^ d by simp only [s2, s1]; omega)
            (clMobiusOut d s fLo ⟨i.val, hlt⟩))) =
          h2 (loOut ⟨i.val, hlt⟩) := by
        simpa [loOut] using hp23 (loOut ⟨i.val, hlt⟩)
      rw [hc, hlo_eq i.val hlt]
    · have hi' : i.val - 2 ^ d < 2 ^ d := by
        have hlt2 : i.val < 2 ^ (d + 1) := i.isLt
        have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
        omega
      have hx := hxor ⟨i.val - 2 ^ d, hi'⟩
      dsimp only at hx
      simpa only [hlo_eq _ hi', hhi_eq _ hi'] using hx

attribute [local irreducible] clXorArrP clMobiusP

/-! ## Section 3. 3-Bit Monomial Gadgets (`≤ 4` Toffolis each) & `clQromClearAnf` (`≤ 8` Toffolis!) -/

/-- Number of nonlinear monomial ancillas (and `andFwd` Toffolis) for a half of length `k ≤ 3`. -/
def anfHalfAnc : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 4
  | _ => 0

/-- Total ANF monomial ancillas (and Toffolis) for address width `w ∈ [1, 6]`:
    `w = 1 → 0, w = 2 → 0, w = 3 → 1, w = 4 → 2, w = 5 → 5, w = 6 → 8`! -/
def anfTotalAnc (w : Nat) : Nat :=
  anfHalfAnc (w / 2) + anfHalfAnc (w - w / 2)

/-- Compute all nonlinear monomials of a half-register `xs` (`xs.length ≤ 3`) into `ancs`
    (`ancs.length = anfHalfAnc xs.length`), using `anfHalfAnc xs.length` Toffolis. -/
def buildMon3 {n s : Nat} (q y : Wire) :
    (xs ancs : List Wire) → Straight n s (s + anfHalfAnc xs.length)
  | [], _ => .done
  | [_], _ => .done
  | [b0, b1], [t0] => andFwd q y b0 b1 t0
  | [b0, b1, b2], [t0, t1, t2, t3] =>
    castStraight (by simp [anfHalfAnc])
      ((((andFwd q y b1 b2 t0).append (andFwd q y b0 b2 t1)).append
        (andFwd q y b0 b1 t2)).append (andFwd q y t2 b2 t3))
  | xs, _ => sampleUniformBits q (anfHalfAnc xs.length) s

/-- Gidney-uncompute all nonlinear monomials of `xs` in reverse order (`0` Toffolis!). -/
def uncompMon3 {n s : Nat} (q : Wire) :
    (xs ancs : List Wire) → Straight n s (s + anfHalfAnc xs.length)
  | [], _ => .done
  | [_], _ => .done
  | [b0, b1], [t0] => andUncomp b0 b1 t0
  | [b0, b1, b2], [t0, t1, t2, t3] =>
    castStraight (by simp [anfHalfAnc])
      ((((andUncomp t2 b2 t3).append (andUncomp b0 b1 t2)).append
        (andUncomp b0 b2 t1)).append (andUncomp b1 b2 t0))
  | xs, _ => sampleUniformBits q (anfHalfAnc xs.length) s

/-- Wire holding nonzero monomial `m ∈ [1, 2^xs.length)` (MSB-first convention matching `subMask`). -/
def monWire3 : List Wire → List Wire → Nat → Wire
  | [b0], _, _ => b0
  | [b0, b1], [t0], m => if m = 1 then b1 else if m = 2 then b0 else t0
  | [b0, b1, b2], [t0, t1, t2, t3], m =>
    match m with
    | 1 => b2
    | 2 => b1
    | 3 => t0
    | 4 => b0
    | 5 => t1
    | 6 => t2
    | _ => t3
  | _, _, _ => 0

/-- State after `buildMon3 xs ancs`: sets each ancilla to its nonlinear monomial. -/
def monState3 : List Wire → List Wire → BasisState → BasisState
  | [b0, b1], [t0], st => st[t0 ↦ (st b0 && st b1)]
  | [b0, b1, b2], [t0, t1, t2, t3], st =>
    (((st[t0 ↦ (st b1 && st b2)])[t1 ↦ (st b0 && st b2)])[t2 ↦ (st b0 && st b1)])[t3 ↦ ((st b0 && st b1) && st b2)]
  | _, _, st => st

theorem monState3_outside (xs ancs : List Wire) (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (st : BasisState) (u : Wire) (hu : u ∉ ancs) : monState3 xs ancs st u = st u := by
  match xs, ancs, hx, ha with
  | [], [], _, _ => rfl
  | [_], [], _, _ => rfl
  | [b0, b1], [t0], _, _ =>
    have hne : u ≠ t0 := fun e => hu (by simp [e])
    simp [monState3, upd, hne]
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    simp [monState3, upd, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

theorem monWire3_mem (xs ancs : List Wire) (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (m : Nat) (hm0 : 1 ≤ m) (hm : m < 2 ^ xs.length) :
    monWire3 xs ancs m ∈ xs ++ ancs := by
  match xs, ancs, hx, ha with
  | [], [], _, _ => simp at hm; omega
  | [b0], [], _, _ => simp [monWire3]
  | [b0, b1], [t0], _, _ =>
    simp only [monWire3]; split_ifs <;> simp
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    simp only [monWire3]
    match m with
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
    | 0 => omega
    | m + 8 => simp at hm

theorem monState3_eval (xs ancs : List Wire) (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (hnd : (xs ++ ancs).Nodup) (st : BasisState) (m : Nat) (hm0 : 1 ≤ m) (hm : m < 2 ^ xs.length) :
    monState3 xs ancs st (monWire3 xs ancs m) = subMask xs.length m (msbVal xs st) := by
  match xs, ancs, hx, ha with
  | [], [], _, _ => simp at hm; omega
  | [b0], [], _, _ =>
    have hm1 : m = 1 := by simp at hm; omega
    subst hm1
    simp only [monState3, monWire3, List.length_singleton, msbVal, pow_zero, Nat.add_zero, subMask]
    cases st b0 <;> decide
  | [b0, b1], [t0], _, _ =>
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd
    obtain ⟨⟨h01, h0t⟩, ⟨h1t, _⟩⟩ := hnd
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by simp at hm; omega
    rcases hcases with rfl | rfl | rfl <;>
      (simp only [monState3, monWire3, List.length_cons, List.length_nil, msbVal, subMask, upd,
        h0t, h1t, Ne.symm h0t, Ne.symm h1t, ↓reduceIte, show (2 = 1) = False by decide,
        show (3 = 1) = False by decide, show (3 = 2) = False by decide];
       cases st b0 <;> cases st b1 <;> decide)
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd
    obtain ⟨⟨h01, h02, h0t0, h0t1, h0t2, h0t3⟩, ⟨h12, h1t0, h1t1, h1t2, h1t3⟩, ⟨h2t0, h2t1, h2t2, h2t3⟩,
            ⟨ht01, ht02, ht03⟩, ⟨ht12, ht13⟩, ⟨ht23, _⟩⟩ := hnd
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by simp at hm; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [monState3, monWire3, List.length_cons, List.length_nil, msbVal, subMask, upd,
        h0t0, h0t1, h0t2, h0t3, h1t0, h1t1, h1t2, h1t3, h2t0, h2t1, h2t2, h2t3,
        ht01, ht02, ht03, ht12, ht13, ht23,
        Ne.symm h0t0, Ne.symm h0t1, Ne.symm h0t2, Ne.symm h0t3,
        Ne.symm h1t0, Ne.symm h1t1, Ne.symm h1t2, Ne.symm h1t3,
        Ne.symm h2t0, Ne.symm h2t1, Ne.symm h2t2, Ne.symm h2t3,
        Ne.symm ht01, Ne.symm ht02, Ne.symm ht03, Ne.symm ht12, Ne.symm ht13, Ne.symm ht23, ↓reduceIte];
       cases st b0 <;> cases st b1 <;> cases st b2 <;> decide)

theorem buildMon3_wf {n s : Nat} (q y : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (hnd : (q :: y :: (xs ++ ancs)).Nodup) :
    (buildMon3 (n := n) (s := s) q y xs ancs).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ hp; exact hp
  match xs, ancs, hx, ha with
  | [], [], _, _ => trivial
  | [_], [], _, _ => trivial
  | [b0, b1], [t0], _, _ =>
    exact andFwd_wf q y b0 b1 t0 hnd
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    have hcnt := List.nodup_iff_count.mp hnd
    have mknd (a b c : Wire) (ha' : ∀ u, ([q, y, a, b, c] : List Wire).count u ≤ (q :: y :: ([b0, b1, b2] ++ [t0, t1, t2, t3])).count u) :
        ([q, y, a, b, c] : List Wire).Nodup :=
      List.nodup_iff_count.mpr (fun u => le_trans (ha' u) (hcnt u))
    unfold buildMon3
    refine hcast _ _ (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf ?_ ?_) ?_) ?_)
    · exact andFwd_wf q y b1 b2 t0 (mknd b1 b2 t0 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))
    · exact andFwd_wf q y b0 b2 t1 (mknd b0 b2 t1 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))
    · exact andFwd_wf q y b0 b1 t2 (mknd b0 b1 t2 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))
    · exact andFwd_wf q y t2 b2 t3 (mknd t2 b2 t3 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))

theorem buildMon3_tCount {n s : Nat} (q y : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((buildMon3 (n := n) (s := s) q y xs ancs).instantiate read h).tCount ≤ 4 * anfHalfAnc xs.length := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => simp [buildMon3, anfHalfAnc, Straight.instantiate, AdaptiveCircuit.tCount]
  | [_], [], _, _ => simp [buildMon3, anfHalfAnc, Straight.instantiate, AdaptiveCircuit.tCount]
  | [b0, b1], [t0], _, _ => exact andFwd_tCount q y b0 b1 t0 read h
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold buildMon3; rw [hcast]
    have h12 := straight_append_tCount_le _ _ read h 4 4 (andFwd_tCount q y b1 b2 t0 read h) (fun h' => andFwd_tCount q y b0 b2 t1 read h')
    have h123 := straight_append_tCount_le _ _ read h _ 4 h12 (fun h' => andFwd_tCount q y b0 b1 t2 read h')
    exact (straight_append_tCount_le _ _ read h _ 4 h123 (fun h' => andFwd_tCount q y t2 b2 t3 read h')).trans (by simp [anfHalfAnc])

theorem buildMon3_slots {n s : Nat} (q y : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length) :
    (buildMon3 (n := n) (s := s) q y xs ancs).gateSlots ≤ 84 * anfHalfAnc xs.length := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => simp [buildMon3, Straight.gateSlots]
  | [_], [], _, _ => simp [buildMon3, Straight.gateSlots]
  | [b0, b1], [t0], _, _ => exact (andFwd_slots q y b0 b1 t0).trans (by simp [anfHalfAnc])
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold buildMon3; rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
    have s1 := andFwd_slots (n := n) (s := s) q y b1 b2 t0
    have s2 := andFwd_slots (n := n) (s := s + 1) q y b0 b2 t1
    have s3 := andFwd_slots (n := n) (s := s + 1 + 1) q y b0 b1 t2
    have s4 := andFwd_slots (n := n) (s := s + 1 + 1 + 1) q y t2 b2 t3
    simp only [List.length_cons, List.length_nil, anfHalfAnc]; omega

theorem buildMon3_removed {n s : Nat} (q y : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length) :
    removed 21 (buildMon3 (n := n) (s := s) q y xs ancs) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => rfl
  | [_], [], _, _ => rfl
  | [b0, b1], [t0], _, _ => exact andFwd_removed q y b0 b1 t0
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold buildMon3
    rw [hcast, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      andFwd_removed, andFwd_removed, andFwd_removed, andFwd_removed]

theorem buildMon3_wires {n s : Nat} (q y : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length) :
    ChallengeMigration.straightWires (buildMon3 (n := n) (s := s) q y xs ancs) ⊆ q :: y :: (xs ++ ancs) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => intro u hu; cases hu
  | [_], [], _, _ => intro u hu; cases hu
  | [b0, b1], [t0], _, _ => exact andFwd_wires q y b0 b1 t0
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold buildMon3; rw [hcast, straightWires_append, straightWires_append, straightWires_append]
    intro u hu
    simp only [List.mem_append] at hu
    rcases hu with ((hu | hu) | hu) | hu
    · have := andFwd_wires q y b1 b2 t0 hu; simp at this ⊢; tauto
    · have := andFwd_wires q y b0 b2 t1 hu; simp at this ⊢; tauto
    · have := andFwd_wires q y b0 b1 t2 hu; simp at this ⊢; tauto
    · have := andFwd_wires q y t2 b2 t3 hu; simp at this ⊢; tauto

theorem buildMon3_sim {n s : Nat} (q y : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (hnd : (q :: y :: (xs ++ ancs)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (buildMon3 (n := n) (s := s) q y xs ancs) h
      (fun _ => True)
      (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ancs, st w = false)
      (fun _ st => monState3 xs ancs st) (fun _ _ => false) := by
  match xs, ancs, hx, ha with
  | [], [], _, _ =>
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | [_], [], _, _ =>
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | [b0, b1], [t0], _, _ =>
    exact (andFwd_sim q y b0 b1 t0 hnd read h).weaken (fun _ _ _ => trivial)
      (fun _ _ _ hv => ⟨hv.1, hv.2.1, hv.2.2 t0 (by simp)⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    have hcnt := List.nodup_iff_count.mp hnd
    have mknd (a b c : Wire) (ha' : ∀ u, ([q, y, a, b, c] : List Wire).count u ≤ (q :: y :: ([b0, b1, b2] ++ [t0, t1, t2, t3])).count u) :
        ([q, y, a, b, c] : List Wire).Nodup :=
      List.nodup_iff_count.mpr (fun u => le_trans (ha' u) (hcnt u))
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd
    obtain ⟨⟨hqy, hq0, hq1, hq2, hqt0, hqt1, hqt2, hqt3⟩,
            ⟨hy0, hy1, hy2, hyt0, hyt1, hyt2, hyt3⟩,
            ⟨h01, h02, h0t0, h0t1, h0t2, h0t3⟩,
            ⟨h12, h1t0, h1t1, h1t2, h1t3⟩,
            ⟨h2t0, h2t1, h2t2, h2t3⟩,
            ⟨ht01, ht02, ht03⟩, ⟨ht12, ht13⟩, ⟨ht23, _⟩⟩ := hnd
    have hs1 := andFwd_sim (n := n) (s := s) q y b1 b2 t0
      (mknd b1 b2 t0 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h
    have hs12 : CatHistSim y read
        ((andFwd (n := n) (s := s) q y b1 b2 t0).append (andFwd q y b0 b2 t1)) h
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ([t0, t1, t2, t3] : List Wire), st w = false)
        (fun _ st => (st[t0 ↦ (st b1 && st b2)])[t1 ↦ (st b0 && st b2)]) (fun _ _ => false) :=
      CatHistSim.seq hs1
        (fun h1 _ _ => andFwd_sim (n := n) (s := s + 1) q y b0 b2 t1
          (mknd b0 b2 t1 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h1)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => ⟨hv.1, hv.2.1, hv.2.2 t0 (by simp)⟩)
        (fun _ _ st _ _ _ hv => ⟨by simp [upd, hqt0, hv.1], by simp [upd, hyt0, hv.2.1], by simp [upd, Ne.symm ht01, hv.2.2 t1 (by simp)]⟩)
        (fun _ _ st _ _ _ _ _ => ⟨by simp [upd, h0t0, h2t0], rfl⟩)
    have hs123 : CatHistSim y read
        (((andFwd (n := n) (s := s) q y b1 b2 t0).append (andFwd q y b0 b2 t1)).append (andFwd q y b0 b1 t2)) h
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ([t0, t1, t2, t3] : List Wire), st w = false)
        (fun _ st => ((st[t0 ↦ (st b1 && st b2)])[t1 ↦ (st b0 && st b2)])[t2 ↦ (st b0 && st b1)]) (fun _ _ => false) :=
      CatHistSim.seq hs12
        (fun h2 _ _ => andFwd_sim (n := n) (s := s + 1 + 1) q y b0 b1 t2
          (mknd b0 b1 t2 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h2)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ hv => ⟨by simp [upd, hqt0, hqt1, hv.1], by simp [upd, hyt0, hyt1, hv.2.1],
          by simp [upd, Ne.symm ht02, Ne.symm ht12, hv.2.2 t2 (by simp)]⟩)
        (fun _ _ st _ _ _ _ _ => ⟨by simp [upd, h0t0, h0t1, h1t0, h1t1], rfl⟩)
    have hs1234 : CatHistSim y read
        ((((andFwd (n := n) (s := s) q y b1 b2 t0).append (andFwd q y b0 b2 t1)).append (andFwd q y b0 b1 t2)).append (andFwd q y t2 b2 t3)) h
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ w ∈ ([t0, t1, t2, t3] : List Wire), st w = false)
        (fun _ st => monState3 ([b0, b1, b2]) ([t0, t1, t2, t3]) st) (fun _ _ => false) :=
      CatHistSim.seq hs123
        (fun h3 _ _ => andFwd_sim (n := n) (s := s + 1 + 1 + 1) q y t2 b2 t3
          (mknd t2 b2 t3 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h3)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ hv => ⟨by simp [upd, hqt0, hqt1, hqt2, hv.1], by simp [upd, hyt0, hyt1, hyt2, hv.2.1],
          by simp [upd, Ne.symm ht03, Ne.symm ht13, Ne.symm ht23, hv.2.2 t3 (by simp)]⟩)
        (fun _ _ st _ _ _ _ _ => ⟨by simp [monState3, upd, h2t0, h2t1, h2t2], rfl⟩)
    unfold buildMon3
    exact (CatHistSim.castEnd _ hs1234).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

theorem uncompMon3_wf {n s : Nat} (q : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (hnd : (xs ++ ancs).Nodup) :
    (uncompMon3 (n := n) (s := s) q xs ancs).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ hp; exact hp
  match xs, ancs, hx, ha with
  | [], [], _, _ => trivial
  | [_], [], _, _ => trivial
  | [b0, b1], [t0], _, _ => exact andUncomp_wf b0 b1 t0 hnd
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    have hcnt := List.nodup_iff_count.mp hnd
    have mknd (a b c : Wire) (ha' : ∀ u, ([a, b, c] : List Wire).count u ≤ ([b0, b1, b2] ++ [t0, t1, t2, t3]).count u) :
        ([a, b, c] : List Wire).Nodup :=
      List.nodup_iff_count.mpr (fun u => le_trans (ha' u) (hcnt u))
    unfold uncompMon3
    refine hcast _ _ (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf ?_ ?_) ?_) ?_)
    · exact andUncomp_wf t2 b2 t3 (mknd t2 b2 t3 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))
    · exact andUncomp_wf b0 b1 t2 (mknd b0 b1 t2 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))
    · exact andUncomp_wf b0 b2 t1 (mknd b0 b2 t1 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))
    · exact andUncomp_wf b1 b2 t0 (mknd b1 b2 t0 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega))

theorem uncompMon3_tCount {n s : Nat} (q : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((uncompMon3 (n := n) (s := s) q xs ancs).instantiate read h).tCount = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => rfl
  | [_], [], _, _ => rfl
  | [b0, b1], [t0], _, _ => exact andUncomp_tCount b0 b1 t0 read h
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold uncompMon3; rw [hcast]
    have h12 := straight_append_tCount_le _ _ read h 0 0 (le_of_eq (andUncomp_tCount t2 b2 t3 read h)) (fun h' => le_of_eq (andUncomp_tCount b0 b1 t2 read h'))
    have h123 := straight_append_tCount_le _ _ read h 0 0 h12 (fun h' => le_of_eq (andUncomp_tCount b0 b2 t1 read h'))
    have h1234 := straight_append_tCount_le _ _ read h 0 0 h123 (fun h' => le_of_eq (andUncomp_tCount b1 b2 t0 read h'))
    omega

theorem uncompMon3_slots {n s : Nat} (q : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length) :
    (uncompMon3 (n := n) (s := s) q xs ancs).gateSlots ≤ 12 * anfHalfAnc xs.length := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => simp [uncompMon3, Straight.gateSlots]
  | [_], [], _, _ => simp [uncompMon3, Straight.gateSlots]
  | [b0, b1], [t0], _, _ => exact (andUncomp_slots b0 b1 t0).trans (by simp [anfHalfAnc])
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold uncompMon3; rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
    have s1 := andUncomp_slots (n := n) (s := s) t2 b2 t3
    have s2 := andUncomp_slots (n := n) (s := s + 1) b0 b1 t2
    have s3 := andUncomp_slots (n := n) (s := s + 1 + 1) b0 b2 t1
    have s4 := andUncomp_slots (n := n) (s := s + 1 + 1 + 1) b1 b2 t0
    simp only [List.length_cons, List.length_nil, anfHalfAnc]; omega

theorem uncompMon3_removed {n s : Nat} (q : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length) :
    removed 21 (uncompMon3 (n := n) (s := s) q xs ancs) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => rfl
  | [_], [], _, _ => rfl
  | [b0, b1], [t0], _, _ => exact andUncomp_removed b0 b1 t0
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold uncompMon3
    rw [hcast, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      andUncomp_removed, andUncomp_removed, andUncomp_removed, andUncomp_removed]

theorem uncompMon3_wires {n s : Nat} (q : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length) :
    ChallengeMigration.straightWires (uncompMon3 (n := n) (s := s) q xs ancs) ⊆ xs ++ ancs := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  match xs, ancs, hx, ha with
  | [], [], _, _ => intro u hu; cases hu
  | [_], [], _, _ => intro u hu; cases hu
  | [b0, b1], [t0], _, _ => exact andUncomp_wires b0 b1 t0
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    unfold uncompMon3; rw [hcast, straightWires_append, straightWires_append, straightWires_append]
    intro u hu
    simp only [List.mem_append] at hu
    rcases hu with ((hu | hu) | hu) | hu
    · have := andUncomp_wires t2 b2 t3 hu; simp at this ⊢; tauto
    · have := andUncomp_wires b0 b1 t2 hu; simp at this ⊢; tauto
    · have := andUncomp_wires b0 b2 t1 hu; simp at this ⊢; tauto
    · have := andUncomp_wires b1 b2 t0 hu; simp at this ⊢; tauto

theorem uncompMon3_sim {n s : Nat} (q y : Wire) (xs ancs : List Wire)
    (hx : xs.length ≤ 3) (ha : ancs.length = anfHalfAnc xs.length)
    (hnd : (y :: (xs ++ ancs)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (uncompMon3 (n := n) (s := s) q xs ancs) h
      (fun _ => True)
      (fun _ st => ∃ base : BasisState, (∀ w ∈ ancs, base w = false) ∧ st = monState3 xs ancs base)
      (fun _ st => zeroWires ancs st) (fun _ _ => false) := by
  match xs, ancs, hx, ha with
  | [], [], _, _ =>
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | [_], [], _, _ =>
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | [b0, b1], [t0], _, _ =>
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd
    obtain ⟨⟨hy0, hy1, hyt0⟩, ⟨h01, h0t0⟩, ⟨h1t0, _⟩⟩ := hnd
    have hnd4 : ([y, b0, b1, t0] : List Wire).Nodup := by simp [hy0, hy1, hyt0, h01, h0t0, h1t0]
    refine (andUncomp_sim y b0 b1 t0 hnd4 read h).weaken (fun _ _ _ => trivial) ?_ (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
    intro _ st _ ⟨base, _, hst⟩
    rw [hst]; simp [monState3, upd, h0t0, h1t0]
  | [b0, b1, b2], [t0, t1, t2, t3], _, _ =>
    have hcnt := List.nodup_iff_count.mp hnd
    have mknd (a b c : Wire) (ha' : ∀ u, ([y, a, b, c] : List Wire).count u ≤ (y :: ([b0, b1, b2] ++ [t0, t1, t2, t3])).count u) :
        ([y, a, b, c] : List Wire).Nodup :=
      List.nodup_iff_count.mpr (fun u => le_trans (ha' u) (hcnt u))
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at hnd
    obtain ⟨⟨hy0, hy1, hy2, hyt0, hyt1, hyt2, hyt3⟩,
            ⟨h01, h02, h0t0, h0t1, h0t2, h0t3⟩,
            ⟨h12, h1t0, h1t1, h1t2, h1t3⟩,
            ⟨h2t0, h2t1, h2t2, h2t3⟩,
            ⟨ht01, ht02, ht03⟩, ⟨ht12, ht13⟩, ⟨ht23, _⟩⟩ := hnd
    have hs1 := andUncomp_sim (n := n) (s := s) y t2 b2 t3
      (mknd t2 b2 t3 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h
    have hs12 : CatHistSim y read
        ((andUncomp (n := n) (s := s) t2 b2 t3).append (andUncomp b0 b1 t2)) h
        (fun _ => True)
        (fun _ st => ∃ base : BasisState, (∀ w ∈ ([t0, t1, t2, t3] : List Wire), base w = false) ∧ st = monState3 ([b0, b1, b2]) ([t0, t1, t2, t3]) base)
        (fun _ st => (st[t3 ↦ false])[t2 ↦ false]) (fun _ _ => false) :=
      CatHistSim.seq hs1
        (fun h1 _ _ => andUncomp_sim (n := n) (s := s + 1) y b0 b1 t2
          (mknd b0 b1 t2 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h1)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ st _ _ ⟨base, _, hst⟩ => by
          rw [hst]; simp [monState3, upd, h2t0, h2t1, h2t2, h2t3, ht23])
        (fun _ _ st _ _ _ ⟨base, _, hst⟩ => by
          rw [hst]; simp [monState3, upd, h0t0, h0t1, h0t2, h0t3, h1t0, h1t1, h1t2, h1t3, ht23])
        (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
    have hs123 : CatHistSim y read
        (((andUncomp (n := n) (s := s) t2 b2 t3).append (andUncomp b0 b1 t2)).append (andUncomp b0 b2 t1)) h
        (fun _ => True)
        (fun _ st => ∃ base : BasisState, (∀ w ∈ ([t0, t1, t2, t3] : List Wire), base w = false) ∧ st = monState3 ([b0, b1, b2]) ([t0, t1, t2, t3]) base)
        (fun _ st => ((st[t3 ↦ false])[t2 ↦ false])[t1 ↦ false]) (fun _ _ => false) :=
      CatHistSim.seq hs12
        (fun h2 _ _ => andUncomp_sim (n := n) (s := s + 1 + 1) y b0 b2 t1
          (mknd b0 b2 t1 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h2)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ ⟨base, _, hst⟩ => by
          rw [hst]; simp [monState3, upd, h0t0, h0t1, h0t2, h0t3, h2t0, h2t1, h2t2, h2t3, ht12, ht13])
        (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
    have hs1234 : CatHistSim y read
        ((((andUncomp (n := n) (s := s) t2 b2 t3).append (andUncomp b0 b1 t2)).append (andUncomp b0 b2 t1)).append (andUncomp b1 b2 t0)) h
        (fun _ => True)
        (fun _ st => ∃ base : BasisState, (∀ w ∈ ([t0, t1, t2, t3] : List Wire), base w = false) ∧ st = monState3 ([b0, b1, b2]) ([t0, t1, t2, t3]) base)
        (fun _ st => zeroWires [t0, t1, t2, t3] st) (fun _ _ => false) :=
      CatHistSim.seq hs123
        (fun h3 _ _ => andUncomp_sim (n := n) (s := s + 1 + 1 + 1) y b1 b2 t0
          (mknd b1 b2 t0 (fun u => by simp only [List.count_cons, List.count_nil, List.cons_append, List.nil_append]; omega)) read h3)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ ⟨base, _, hst⟩ => by
          rw [hst]; simp [monState3, upd, h1t0, h1t1, h1t2, h1t3, h2t0, h2t1, h2t2, h2t3, ht01, ht02, ht03])
        (fun _ _ st _ _ _ _ _ => ⟨by
          funext u; simp only [zeroWires, upd]
          by_cases hu0 : u = t0
          · subst hu0; simp [ht01, ht02, ht03]
          · by_cases hu1 : u = t1
            · subst hu1; simp [Ne.symm ht01, ht12, ht13]
            · by_cases hu2 : u = t2
              · subst hu2; simp [Ne.symm ht02, Ne.symm ht12, ht23]
              · by_cases hu3 : u = t3
                · subst hu3; simp [Ne.symm ht03, Ne.symm ht13, Ne.symm ht23]
                · simp [hu0, hu1, hu2, hu3], rfl⟩)
    unfold uncompMon3
    exact (CatHistSim.castEnd _ hs1234).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

/-- Apply one ANF phase gate for `(mLo, mHi)` (`0` T-cost, `≤ 5` gateSlots). -/
def anfGate {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (slot : Fin s) (mLo mHi : Nat) : Straight n s s :=
  if mLo = 0 then
    if mHi = 0 then clGlobalFlipGate slot q
    else clZGate slot (monWire3 hi ancHi mHi)
  else
    if mHi = 0 then clZGate slot (monWire3 lo ancLo mLo)
    else clCZGate slot (monWire3 lo ancLo mLo) (monWire3 hi ancHi mHi)

/-- Apply all ANF phase gates for fixed `mLo` and `mHi ∈ [0, cntHi)` (`0` T-cost). -/
def anfRowGates {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (k2 : Nat) (anfSlot : Fin (2 ^ (lo.length + k2)) → Fin s) (mLo : Nat) (hmLo : mLo < 2 ^ lo.length) :
    (cntHi : Nat) → (cntHi ≤ 2 ^ k2) → Straight n s s
  | 0, _ => .done
  | cntHi + 1, hle =>
    let g := anfGate q lo ancLo hi ancHi
      (anfSlot ⟨mLo * 2 ^ k2 + cntHi, by
        have h1 : (mLo + 1) * 2 ^ k2 ≤ 2 ^ lo.length * 2 ^ k2 := Nat.mul_le_mul_right _ hmLo
        rw [Nat.add_mul, Nat.one_mul, ← pow_add] at h1; omega⟩)
      mLo cntHi
    (anfRowGates q lo ancLo hi ancHi k2 anfSlot mLo hmLo cntHi (by omega)).append g

/-- Apply all `2^(k1+k2)` ANF phase gates for `(mLo, mHi) ∈ [0, cntLo) × [0, 2^k2)` (`0` T-cost). -/
def anfGridGates {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (k2 : Nat) (anfSlot : Fin (2 ^ (lo.length + k2)) → Fin s) :
    (cntLo : Nat) → (cntLo ≤ 2 ^ lo.length) → Straight n s s
  | 0, _ => .done
  | cntLo + 1, hle =>
    (anfGridGates q lo ancLo hi ancHi k2 anfSlot cntLo (by omega)).append
      (anfRowGates q lo ancLo hi ancHi k2 anfSlot cntLo (by omega) (2 ^ k2) le_rfl)

theorem anfGate_wf {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (hlo : lo.length ≤ 3) (hhi : hi.length ≤ 3)
    (halo : ancLo.length = anfHalfAnc lo.length) (hahi : ancHi.length = anfHalfAnc hi.length)
    (hdisj : (lo ++ ancLo).Disjoint (hi ++ ancHi))
    (slot : Fin s) (mLo mHi : Nat) (hmLo : mLo < 2 ^ lo.length) (hmHi : mHi < 2 ^ hi.length) :
    (anfGate (n := n) q lo ancLo hi ancHi slot mLo mHi).WellFormed := by
  unfold anfGate
  split_ifs with h0 h1 h2
  · exact clGlobalFlipGate_wf slot q
  · trivial
  · trivial
  · apply clCZGate_wf
    have hml := monWire3_mem lo ancLo hlo halo mLo (by omega) hmLo
    have hmh := monWire3_mem hi ancHi hhi hahi mHi (by omega) hmHi
    exact fun e => List.disjoint_left.mp hdisj hml (e ▸ hmh)

theorem anfGate_tCount {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (slot : Fin s) (mLo mHi : Nat) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((anfGate (n := n) q lo ancLo hi ancHi slot mLo mHi).instantiate read h).tCount = 0 := by
  unfold anfGate; split_ifs
  · exact clGlobalFlipGate_tCount slot q read h
  · exact clZGate_tCount slot _ read h
  · exact clZGate_tCount slot _ read h
  · exact clCZGate_tCount slot _ _ read h

theorem anfGate_slots {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (slot : Fin s) (mLo mHi : Nat) :
    (anfGate (n := n) q lo ancLo hi ancHi slot mLo mHi).gateSlots ≤ 5 := by
  unfold anfGate; split_ifs <;> simp [clGlobalFlipGate, clZGate, clCZGate, Straight.gateSlots]

theorem anfGate_removed {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (slot : Fin s) (mLo mHi : Nat) :
    removed 21 (anfGate (n := n) q lo ancLo hi ancHi slot mLo mHi) = 0 := by
  unfold anfGate; split_ifs <;> rfl

theorem anfGate_wires {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (hlo : lo.length ≤ 3) (hhi : hi.length ≤ 3)
    (halo : ancLo.length = anfHalfAnc lo.length) (hahi : ancHi.length = anfHalfAnc hi.length)
    (slot : Fin s) (mLo mHi : Nat) (hmLo : mLo < 2 ^ lo.length) (hmHi : mHi < 2 ^ hi.length) :
    ChallengeMigration.straightWires (anfGate (n := n) q lo ancLo hi ancHi slot mLo mHi) ⊆
      q :: (lo ++ ancLo ++ hi ++ ancHi) := by
  unfold anfGate; split_ifs with h0 h1 h2
  · exact (clGlobalFlipGate_wires slot q).trans (by intro u hu; simp at hu ⊢; tauto)
  · have hmh := monWire3_mem hi ancHi hhi hahi mHi (by omega) hmHi
    intro u hu; simp [clZGate, ChallengeMigration.straightWires, gateWires] at hu; subst hu
    simp at hmh ⊢; tauto
  · have hml := monWire3_mem lo ancLo hlo halo mLo (by omega) hmLo
    intro u hu; simp [clZGate, ChallengeMigration.straightWires, gateWires] at hu; subst hu
    simp at hml ⊢; tauto
  · have hml := monWire3_mem lo ancLo hlo halo mLo (by omega) hmLo
    have hmh := monWire3_mem hi ancHi hhi hahi mHi (by omega) hmHi
    intro u hu; have hm := clCZGate_wires slot _ _ hu
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm hml hmh ⊢
    rcases hm with rfl | rfl
    · rcases hml with h | h <;> tauto
    · rcases hmh with h | h <;> tauto

theorem anfRowGates_props {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (hlo : lo.length ≤ 3) (hhi : hi.length ≤ 3)
    (halo : ancLo.length = anfHalfAnc lo.length) (hahi : ancHi.length = anfHalfAnc hi.length)
    (hdisj : (lo ++ ancLo).Disjoint (hi ++ ancHi))
    (anfSlot : Fin (2 ^ (lo.length + hi.length)) → Fin s) (mLo : Nat) (hmLo : mLo < 2 ^ lo.length) :
    ∀ (cntHi : Nat) (hle : cntHi ≤ 2 ^ hi.length),
      (anfRowGates (n := n) q lo ancLo hi ancHi hi.length anfSlot mLo hmLo cntHi hle).WellFormed ∧
      (∀ read h, ((anfRowGates (n := n) q lo ancLo hi ancHi hi.length anfSlot mLo hmLo cntHi hle).instantiate read h).tCount = 0) ∧
      (anfRowGates (n := n) q lo ancLo hi ancHi hi.length anfSlot mLo hmLo cntHi hle).gateSlots ≤ 5 * cntHi ∧
      removed 21 (anfRowGates (n := n) q lo ancLo hi ancHi hi.length anfSlot mLo hmLo cntHi hle) = 0 ∧
      ChallengeMigration.straightWires (anfRowGates (n := n) q lo ancLo hi ancHi hi.length anfSlot mLo hmLo cntHi hle) ⊆
        q :: (lo ++ ancLo ++ hi ++ ancHi) := by
  intro cntHi; induction cntHi with
  | zero =>
    intro _; exact ⟨trivial, fun _ _ => rfl, by simp [anfRowGates, Straight.gateSlots], rfl, fun u hu => by cases hu⟩
  | succ cntHi ih =>
    intro hle
    obtain ⟨hwf, ht, hsl, hrem, hw⟩ := ih (by omega)
    have hidx : mLo * 2 ^ hi.length + cntHi < 2 ^ (lo.length + hi.length) := by
      have h1 : (mLo + 1) * 2 ^ hi.length ≤ 2 ^ lo.length * 2 ^ hi.length := Nat.mul_le_mul_right _ hmLo
      rw [Nat.add_mul, Nat.one_mul, ← pow_add] at h1; omega
    let sl := anfSlot ⟨mLo * 2 ^ hi.length + cntHi, hidx⟩
    refine ⟨YBlindingQrom.straight_append_wf hwf (anfGate_wf q lo ancLo hi ancHi hlo hhi halo hahi hdisj sl mLo cntHi hmLo (by omega)),
      fun read h => by
        rw [anfRowGates]
        have h0 := YBlindingQrom.straight_append_tCount_le
          (anfRowGates (n := n) q lo ancLo hi ancHi hi.length anfSlot mLo hmLo cntHi (by omega))
          (anfGate (n := n) q lo ancLo hi ancHi (anfSlot ⟨mLo * 2 ^ hi.length + cntHi, hidx⟩) mLo cntHi)
          read h 0 0 (le_of_eq (ht read h)) (fun h' => le_of_eq (anfGate_tCount q lo ancLo hi ancHi _ mLo cntHi read h'))
        omega,
      by rw [anfRowGates, straight_append_gateSlots]
         have hgs := anfGate_slots (n := n) q lo ancLo hi ancHi (anfSlot ⟨mLo * 2 ^ hi.length + cntHi, hidx⟩) mLo cntHi
         omega,
      by rw [anfRowGates, YBlindingQrom.straight_append_removed, hrem, anfGate_removed],
      by rw [anfRowGates, straightWires_append]; exact List.append_subset.mpr ⟨hw, anfGate_wires q lo ancLo hi ancHi hlo hhi halo hahi sl mLo cntHi hmLo (by omega)⟩⟩

theorem anfGridGates_props {n s : Nat} (q : Wire) (lo ancLo hi ancHi : List Wire)
    (hlo : lo.length ≤ 3) (hhi : hi.length ≤ 3)
    (halo : ancLo.length = anfHalfAnc lo.length) (hahi : ancHi.length = anfHalfAnc hi.length)
    (hdisj : (lo ++ ancLo).Disjoint (hi ++ ancHi))
    (anfSlot : Fin (2 ^ (lo.length + hi.length)) → Fin s) :
    ∀ (cntLo : Nat) (hle : cntLo ≤ 2 ^ lo.length),
      (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot cntLo hle).WellFormed ∧
      (∀ read h, ((anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot cntLo hle).instantiate read h).tCount = 0) ∧
      (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot cntLo hle).gateSlots ≤ 5 * cntLo * 2 ^ hi.length ∧
      removed 21 (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot cntLo hle) = 0 ∧
      ChallengeMigration.straightWires (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot cntLo hle) ⊆
        q :: (lo ++ ancLo ++ hi ++ ancHi) := by
  intro cntLo; induction cntLo with
  | zero =>
    intro _; exact ⟨trivial, fun _ _ => rfl, by simp [anfGridGates, Straight.gateSlots], rfl, fun u hu => by cases hu⟩
  | succ cntLo ih =>
    intro hle
    obtain ⟨hwf, ht, hsl, hrem, hw⟩ := ih (by omega)
    obtain ⟨rwf, rt, rsl, rrem, rw'⟩ := anfRowGates_props (n := n) q lo ancLo hi ancHi hlo hhi halo hahi hdisj anfSlot cntLo (by omega) (2 ^ hi.length) le_rfl
    refine ⟨YBlindingQrom.straight_append_wf hwf rwf,
      fun read h => by
        rw [anfGridGates]
        have h0 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 0 (le_of_eq (ht read h)) (fun h' => le_of_eq (rt read h'))
        omega,
      by rw [anfGridGates, straight_append_gateSlots]; have hmul : 5 * (cntLo + 1) * 2 ^ hi.length = 5 * cntLo * 2 ^ hi.length + 5 * 2 ^ hi.length := by ring
         omega,
      by rw [anfGridGates, YBlindingQrom.straight_append_removed, hrem, rrem],
      by rw [anfGridGates, straightWires_append]; exact List.append_subset.mpr ⟨hw, rw'⟩⟩

theorem anfGate_sim {n s : Nat} (q y : Wire) (lo ancLo hi ancHi : List Wire)
    (hlo : lo.length ≤ 3) (hhi : hi.length ≤ 3)
    (halo : ancLo.length = anfHalfAnc lo.length) (hahi : ancHi.length = anfHalfAnc hi.length)
    (hnd : (q :: y :: (lo ++ ancLo ++ hi ++ ancHi)).Nodup)
    (slot : Fin s) (mLo mHi : Nat) (hmLo : mLo < 2 ^ lo.length) (hmHi : mHi < 2 ^ hi.length)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (anfGate (n := n) q lo ancLo hi ancHi slot mLo mHi) h
      (fun h' => h' = h)
      (fun _ st => st q = false ∧
        (∀ m, 1 ≤ m → m < 2 ^ lo.length → st (monWire3 lo ancLo m) = subMask lo.length m (msbVal lo st)) ∧
        (∀ m, 1 ≤ m → m < 2 ^ hi.length → st (monWire3 hi ancHi m) = subMask hi.length m (msbVal hi st)))
      (fun _ st => st)
      (fun h' st => h' slot && (subMask lo.length mLo (msbVal lo st) && subMask hi.length mHi (msbVal hi st))) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hyq : y ≠ q := by intro e; subst e; have := hcnt y; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hynot : ∀ u ∈ lo ++ ancLo ++ hi ++ ancHi, y ≠ u := fun u hu e => by
    subst e; have h1 := List.count_pos_iff.mpr hu; have h2 := hcnt y
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hdisj : (lo ++ ancLo).Disjoint (hi ++ ancHi) := by
    rw [List.disjoint_left]; intro u h1 h2
    have c1 := List.count_pos_iff.mpr h1; have c2 := List.count_pos_iff.mpr h2; have c3 := hcnt u
    simp only [List.count_cons, List.count_append] at c1 c2 c3; omega
  have hsub0 : ∀ d x, subMask d 0 x = true := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro x; have h0 : ¬ (2 ^ d ≤ 0) := by have := Nat.two_pow_pos d; omega
      simp [subMask, h0, ihd]
  unfold anfGate
  split_ifs with h0 h1 h2
  · subst h0; subst h1
    exact (clGlobalFlipGate_sim y slot q hyq read h).weaken (fun _ _ e => e) (fun _ _ _ hv => hv.1)
      (fun h' st _ _ _ => ⟨rfl, by simp [hsub0]⟩)
  · subst h0
    have hmh := monWire3_mem hi ancHi hhi hahi mHi (by omega) hmHi
    have hyh : y ≠ monWire3 hi ancHi mHi := hynot _ (by simp at hmh ⊢; tauto)
    exact (clZGate_sim y slot (monWire3 hi ancHi mHi) hyh read h).weaken (fun _ _ e => e) (fun _ _ _ _ => trivial)
      (fun h' st _ _ hv => ⟨rfl, by
        rw [hsub0, Bool.true_and, hv.2.2 mHi (by omega) hmHi]
        cases h' slot <;> simp⟩)
  · subst h2
    have hml := monWire3_mem lo ancLo hlo halo mLo (by omega) hmLo
    have hyl : y ≠ monWire3 lo ancLo mLo := hynot _ (by simp at hml ⊢; tauto)
    exact (clZGate_sim y slot (monWire3 lo ancLo mLo) hyl read h).weaken (fun _ _ e => e) (fun _ _ _ _ => trivial)
      (fun h' st _ _ hv => ⟨rfl, by
        rw [hsub0, Bool.and_true, hv.2.1 mLo (by omega) hmLo]
        cases h' slot <;> simp⟩)
  · have hml := monWire3_mem lo ancLo hlo halo mLo (by omega) hmLo
    have hmh := monWire3_mem hi ancHi hhi hahi mHi (by omega) hmHi
    have hyl : y ≠ monWire3 lo ancLo mLo := hynot _ (by simp at hml ⊢; tauto)
    have hyh : y ≠ monWire3 hi ancHi mHi := hynot _ (by simp at hmh ⊢; tauto)
    have hne : monWire3 lo ancLo mLo ≠ monWire3 hi ancHi mHi := fun e => List.disjoint_left.mp hdisj hml (e ▸ hmh)
    exact (clCZGate_sim y slot (monWire3 lo ancLo mLo) (monWire3 hi ancHi mHi) hyl hyh hne read h).weaken
      (fun _ _ e => e) (fun _ _ _ _ => trivial)
      (fun h' st _ _ hv => ⟨rfl, by
        rw [hv.2.1 mLo (by omega) hmLo, hv.2.2 mHi (by omega) hmHi]
        cases h' slot <;> simp⟩)

theorem anfRowGates_sim {n s : Nat} (q y : Wire) (lo ancLo hi ancHi : List Wire)
    (hlo : lo.length ≤ 3) (hhi : hi.length ≤ 3)
    (halo : ancLo.length = anfHalfAnc lo.length) (hahi : ancHi.length = anfHalfAnc hi.length)
    (hnd : (q :: y :: (lo ++ ancLo ++ hi ++ ancHi)).Nodup)
    (anfSlot : Fin (2 ^ (lo.length + hi.length)) → Fin s) (mLo : Nat) (hmLo : mLo < 2 ^ lo.length)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ∀ (cntHi : Nat) (hle : cntHi ≤ 2 ^ hi.length),
      CatHistSim y read (anfRowGates (n := n) q lo ancLo hi ancHi hi.length anfSlot mLo hmLo cntHi hle) h
        (fun h' => h' = h)
        (fun _ st => st q = false ∧
          (∀ m, 1 ≤ m → m < 2 ^ lo.length → st (monWire3 lo ancLo m) = subMask lo.length m (msbVal lo st)) ∧
          (∀ m, 1 ≤ m → m < 2 ^ hi.length → st (monWire3 hi ancHi m) = subMask hi.length m (msbVal hi st)))
        (fun _ st => st)
        (fun h' st => xorRange cntHi (fun mHi =>
          (if hlt : mLo * 2 ^ hi.length + mHi < 2 ^ (lo.length + hi.length) then h' (anfSlot ⟨_, hlt⟩) else false) &&
            (subMask lo.length mLo (msbVal lo st) && subMask hi.length mHi (msbVal hi st)))) := by
  intro cntHi; induction cntHi with
  | zero =>
    intro _
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ e => e) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | succ cntHi ih =>
    intro hle
    have hidx : mLo * 2 ^ hi.length + cntHi < 2 ^ (lo.length + hi.length) := by
      have h1 : (mLo + 1) * 2 ^ hi.length ≤ 2 ^ lo.length * 2 ^ hi.length := Nat.mul_le_mul_right _ hmLo
      rw [Nat.add_mul, Nat.one_mul, ← pow_add] at h1; omega
    refine CatHistSim.seq (ih (by omega))
      (fun h1 _ _ => anfGate_sim q y lo ancLo hi ancHi hlo hhi halo hahi hnd (anfSlot ⟨_, hidx⟩) mLo cntHi hmLo (by omega) read h1)
      (fun _ _ _ _ h1 h2 => h2.trans h1)
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ _ _ _ _ hv => hv)
      (fun h1 h2 st _ _ h1eq h2eq _ => by
        subst h2eq; subst h1eq
        exact ⟨rfl, by simp [xorRange, hidx]⟩)

theorem anfGridGates_sim {n s : Nat} (q y : Wire) (lo ancLo hi ancHi : List Wire)
    (hlo : lo.length ≤ 3) (hhi : hi.length ≤ 3)
    (halo : ancLo.length = anfHalfAnc lo.length) (hahi : ancHi.length = anfHalfAnc hi.length)
    (hnd : (q :: y :: (lo ++ ancLo ++ hi ++ ancHi)).Nodup)
    (anfSlot : Fin (2 ^ (lo.length + hi.length)) → Fin s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ∀ (cntLo : Nat) (hle : cntLo ≤ 2 ^ lo.length),
      CatHistSim y read (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot cntLo hle) h
        (fun h' => h' = h)
        (fun _ st => st q = false ∧
          (∀ m, 1 ≤ m → m < 2 ^ lo.length → st (monWire3 lo ancLo m) = subMask lo.length m (msbVal lo st)) ∧
          (∀ m, 1 ≤ m → m < 2 ^ hi.length → st (monWire3 hi ancHi m) = subMask hi.length m (msbVal hi st)))
        (fun _ st => st)
        (fun h' st => xorRange cntLo (fun mLo => xorRange (2 ^ hi.length) (fun mHi =>
          (if hlt : mLo * 2 ^ hi.length + mHi < 2 ^ (lo.length + hi.length) then h' (anfSlot ⟨_, hlt⟩) else false) &&
            (subMask lo.length mLo (msbVal lo st) && subMask hi.length mHi (msbVal hi st))))) := by
  intro cntLo; induction cntLo with
  | zero =>
    intro _
    exact (CatHistSim.ofDone y read h).weaken (fun _ _ e => e) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  | succ cntLo ih =>
    intro hle
    refine CatHistSim.seq (ih (by omega))
      (fun h1 _ _ => anfRowGates_sim q y lo ancLo hi ancHi hlo hhi halo hahi hnd anfSlot cntLo (by omega) read h1 (2 ^ hi.length) le_rfl)
      (fun _ _ _ _ h1 h2 => h2.trans h1)
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ _ _ _ _ hv => hv)
      (fun h1 h2 st _ _ h1eq h2eq _ => by
        subst h2eq; subst h1eq
        exact ⟨rfl, by simp [xorRange]⟩)

/-- Helper: `msbVal (lo ++ hi) st = msbVal lo st * 2 ^ hi.length + msbVal hi st`. -/
theorem msbVal_append (lo hi : List Wire) (st : BasisState) :
    msbVal (lo ++ hi) st = msbVal lo st * 2 ^ hi.length + msbVal hi st := by
  induction lo with
  | nil => simp [msbVal]
  | cons a rest ih =>
    simp only [List.cons_append, msbVal, List.length_append, pow_add, ih, Nat.add_mul]
    cases st a
    · simp
    · simp; ring

theorem straight_append_assoc {n s m₁ m₂ e : Nat}
    (p : Straight n s m₁) (q : Straight n m₁ m₂) (r : Straight n m₂ e) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | done => rfl
  | gate g p ih => simp only [Straight.append, ih]
  | recordGate i v g p ih => simp only [Straight.append, ih]
  | measure w p ih => simp only [Straight.append, ih]

/-- Endpoint increment of `clQromClearAnf` for address width `w = rest.length + 1 ≤ 6`. -/
def clQromClearAnfLen (w tmpLen : Nat) : Nat :=
  tmpLen + 2 ^ w * (2 * tmpLen + 1) + mobiusLen w + 2 * anfTotalAnc w

/-- Optimal 3+3 ANF Split Measured-X Clear (`≤ 8` Toffolis = `32` T-gates for `w = 6`, vs `62` Toffolis!).
    Replaces `unaryIterRoot` in `clQromClear` with:
      1. `xMeasureReg tmp` (`0` T)
      2. `clDotTableP` (`0` T)
      3. `clMobiusP` (`0` T, computes all `2^w` ANF coefficients)
      4. `buildMon3 lo ancLo` + `buildMon3 hi ancHi` (`anfTotalAnc w ≤ 8` Toffolis!)
      5. `anfGridGates` (`clGlobalFlipGate`, `clZGate`, `clCZGate` — `0` T!)
      6. `uncompMon3 hi ancHi` + `uncompMon3 lo ancLo` (`0` T!). -/
def clQromClearAnf {n s : Nat} (q y cl0 cl1 : Wire) (a : Wire) (rest ancs tmp : List Wire)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    Straight n s (s + clQromClearAnfLen (rest.length + 1) tmp.length) :=
  let w := rest.length + 1
  let addrs := a :: rest
  let k1 := w / 2
  let k2 := w - k1
  let lo := addrs.take k1
  let hi := addrs.drop k1
  let ancLo := ancs.take (anfHalfAnc k1)
  let ancHi := (ancs.drop (anfHalfAnc k1)).take (anfHalfAnc k2)
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ w * (2 * tmp.length + 1)
  let s3 := s2 + mobiusLen w
  let p1 : Straight n s s1 := xMeasureReg tmp s
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let p2 : Straight n s1 s2 :=
    clDotTableP cl0 cl1 (2 ^ w) s1 (fun v hv => castVec (by omega) (tbl v hv)) mVec
  let fSlots : Fin (2 ^ w) → Fin s2 := fun i => clDotTableSlot tmp.length (2 ^ w) s1 i.val i.isLt
  let p3 : Straight n s2 s3 := clMobiusP cl0 w s2 fSlots
  let anfSlot3 : Fin (2 ^ w) → Fin s3 := clMobiusOut w s2 fSlots
  let s4 := s3 + anfHalfAnc lo.length
  let p4 : Straight n s3 s4 := buildMon3 q y lo ancLo
  let s5 := s4 + anfHalfAnc hi.length
  let p5 : Straight n s4 s5 := buildMon3 q y hi ancHi
  let hlo_len : lo.length + hi.length = w := by simp only [lo, hi, addrs, w, List.length_take, List.length_drop, List.length_cons]; omega
  let anfSlot5 : Fin (2 ^ (lo.length + hi.length)) → Fin s5 :=
    fun i => Fin.castLE (by omega) (anfSlot3 ⟨i.val, hlo_len ▸ i.isLt⟩)
  let p6 : Straight n s5 s5 := anfGridGates q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl
  let s7 := s5 + anfHalfAnc hi.length
  let p7 : Straight n s5 s7 := uncompMon3 q hi ancHi
  let s8 := s7 + anfHalfAnc lo.length
  let p8 : Straight n s7 s8 := uncompMon3 q lo ancLo
  have hlen_eq : s8 = s + clQromClearAnfLen w tmp.length := by
    have hl1 : lo.length = k1 := by simp only [lo, addrs, w, k1, List.length_take, List.length_cons]; omega
    have hl2 : hi.length = k2 := by simp only [hi, addrs, w, k1, k2, List.length_drop, List.length_cons]
    simp only [s8, s7, s5, s4, s3, s2, s1, clQromClearAnfLen, anfTotalAnc, hl1, hl2, k1, k2]
    omega
  castStraight hlen_eq (((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8)

theorem clQromClearAnf_wf {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hw : rest.length ≤ 5)
    (hlen : ancs.length = anfTotalAnc (rest.length + 1))
    (hnd : (q :: y :: a :: (rest ++ ancs)).Nodup)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromClearAnf (n := n) q y cl0 cl1 a rest ancs tmp tbl).WellFormed := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), p.WellFormed → (castStraight heq p).WellFormed := by
    rintro _ _ rfl _ hp; exact hp
  let w := rest.length + 1
  let addrs := a :: rest
  let k1 := w / 2
  let k2 := w - k1
  let lo := addrs.take k1
  let hi := addrs.drop k1
  let ancLo := ancs.take (anfHalfAnc k1)
  let ancHi := (ancs.drop (anfHalfAnc k1)).take (anfHalfAnc k2)
  have hl1 : lo.length = k1 := by simp only [lo, addrs, w, k1, List.length_take, List.length_cons]; omega
  have hl2 : hi.length = k2 := by simp only [hi, addrs, w, k1, k2, List.length_drop, List.length_cons]
  have hlo3 : lo.length ≤ 3 := by omega
  have hhi3 : hi.length ≤ 3 := by omega
  have halo : ancLo.length = anfHalfAnc lo.length := by
    rw [hl1]; simp only [ancLo, List.length_take, hlen, anfTotalAnc, w, k1]; omega
  have hahi : ancHi.length = anfHalfAnc hi.length := by
    rw [hl2]; simp only [ancHi, List.length_take, List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
  have haddrs_eq : lo ++ hi = addrs := List.take_append_drop k1 addrs
  have hancs_eq : ancLo ++ ancHi = ancs := by
    have h2 : ancHi = ancs.drop (anfHalfAnc k1) := by
      apply List.take_of_length_le; simp only [List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
    rw [h2]; exact List.take_append_drop _ ancs
  have hcnt := List.nodup_iff_count.mp hnd
  have hcnt_split : ∀ u, (q :: y :: (lo ++ ancLo ++ hi ++ ancHi)).count u = (q :: y :: a :: (rest ++ ancs)).count u := by
    intro u
    have ha1 := congrArg (List.count u) haddrs_eq
    have ha2 := congrArg (List.count u) hancs_eq
    simp only [List.count_cons, List.count_append, addrs] at ha1 ha2 ⊢; omega
  have hnd_all : (q :: y :: (lo ++ ancLo ++ hi ++ ancHi)).Nodup :=
    List.nodup_iff_count.mpr (fun u => by rw [hcnt_split u]; exact hcnt u)
  have hnd_lo : (q :: y :: (lo ++ ancLo)).Nodup :=
    List.nodup_iff_count.mpr (fun u => by
      have := List.nodup_iff_count.mp hnd_all u; simp only [List.count_cons, List.count_append] at this ⊢; omega)
  have hnd_hi : (q :: y :: (hi ++ ancHi)).Nodup :=
    List.nodup_iff_count.mpr (fun u => by
      have := List.nodup_iff_count.mp hnd_all u; simp only [List.count_cons, List.count_append] at this ⊢; omega)
  have hdisj : (lo ++ ancLo).Disjoint (hi ++ ancHi) := by
    rw [List.disjoint_left]; intro u h1 h2
    have c1 := List.count_pos_iff.mpr h1; have c2 := List.count_pos_iff.mpr h2
    have c3 := List.nodup_iff_count.mp hnd_all u
    simp only [List.count_cons, List.count_append] at c1 c2 c3; omega
  unfold clQromClearAnf
  dsimp only
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ w * (2 * tmp.length + 1)
  let s3 := s2 + mobiusLen w
  let s4 := s3 + anfHalfAnc lo.length
  let s5 := s4 + anfHalfAnc hi.length
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ w → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  let fSlots : Fin (2 ^ w) → Fin s2 := fun i => clDotTableSlot tmp.length (2 ^ w) s1 i.val i.isLt
  have hlo_len : lo.length + hi.length = w := by simp only [lo, hi, addrs, w, List.length_take, List.length_drop, List.length_cons]; omega
  let anfSlot5 : Fin (2 ^ (lo.length + hi.length)) → Fin s5 :=
    fun i => Fin.castLE (by omega) (clMobiusOut w s2 fSlots ⟨i.val, hlo_len ▸ i.isLt⟩)
  obtain ⟨_, hsd2, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ w) s1 tbl1 mVec).exists_eval
  obtain ⟨_, hsd3, _, _⟩ := (clMobiusP_spec (n := n) cl0 cl1 w s2 fSlots).exists_eval
  have hgrid := (anfGridGates_props (n := n) (s := s5) q lo ancLo hi ancHi hlo3 hhi3 halo hahi hdisj anfSlot5 (2 ^ lo.length) le_rfl).1
  refine hcast _ _ (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf
    (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf
      (xMeasureReg_wf tmp s) hsd2.wf) hsd3.wf)
      (buildMon3_wf q y lo ancLo hlo3 halo hnd_lo))
      (buildMon3_wf q y hi ancHi hhi3 hahi hnd_hi))
      hgrid)
      (uncompMon3_wf q hi ancHi hhi3 hahi (List.nodup_cons.mp (List.nodup_cons.mp hnd_hi).2).2))
      (uncompMon3_wf q lo ancLo hlo3 halo (List.nodup_cons.mp (List.nodup_cons.mp hnd_lo).2).2))

theorem clQromClearAnf_tCount {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hw : rest.length ≤ 5)
    (hlen : ancs.length = anfTotalAnc (rest.length + 1))
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((clQromClearAnf (n := n) q y cl0 cl1 a rest ancs tmp tbl).instantiate read h).tCount ≤
      4 * anfTotalAnc (rest.length + 1) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  let w := rest.length + 1
  let addrs := a :: rest
  let k1 := w / 2
  let k2 := w - k1
  let lo := addrs.take k1
  let hi := addrs.drop k1
  let ancLo := ancs.take (anfHalfAnc k1)
  let ancHi := (ancs.drop (anfHalfAnc k1)).take (anfHalfAnc k2)
  have hl1 : lo.length = k1 := by simp only [lo, addrs, w, k1, List.length_take, List.length_cons]; omega
  have hl2 : hi.length = k2 := by simp only [hi, addrs, w, k1, k2, List.length_drop, List.length_cons]
  have hlo3 : lo.length ≤ 3 := by omega
  have hhi3 : hi.length ≤ 3 := by omega
  have halo : ancLo.length = anfHalfAnc lo.length := by
    rw [hl1]; simp only [ancLo, List.length_take, hlen, anfTotalAnc, w, k1]; omega
  have hahi : ancHi.length = anfHalfAnc hi.length := by
    rw [hl2]; simp only [ancHi, List.length_take, List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
  unfold clQromClearAnf; dsimp only; rw [hcast]
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ w * (2 * tmp.length + 1)
  let s3 := s2 + mobiusLen w
  let s4 := s3 + anfHalfAnc lo.length
  let s5 := s4 + anfHalfAnc hi.length
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ w → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  let fSlots : Fin (2 ^ w) → Fin s2 := fun i => clDotTableSlot tmp.length (2 ^ w) s1 i.val i.isLt
  have hlo_len : lo.length + hi.length = w := by simp only [lo, hi, addrs, w, List.length_take, List.length_drop, List.length_cons]; omega
  let anfSlot5 : Fin (2 ^ (lo.length + hi.length)) → Fin s5 :=
    fun i => Fin.castLE (by omega) (clMobiusOut w s2 fSlots ⟨i.val, hlo_len ▸ i.isLt⟩)
  have h1 : ((xMeasureReg (n := n) tmp s).instantiate read h).tCount ≤ 0 := by rw [xMeasureReg_tCount]
  have h2 : ∀ h', ((clDotTableP (n := n) cl0 cl1 (2 ^ w) s1 tbl1 mVec).instantiate read h').tCount ≤ 0 := fun h' => by
    obtain ⟨_, hsd, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ w) s1 tbl1 mVec).exists_eval; rw [hsd.t0]
  have h3 : ∀ h', ((clMobiusP (n := n) cl0 w s2 fSlots).instantiate read h').tCount ≤ 0 := fun h' => by
    obtain ⟨_, hsd, _, _⟩ := (clMobiusP_spec (n := n) cl0 cl1 w s2 fSlots).exists_eval; rw [hsd.t0]
  have h4 : ∀ h', ((buildMon3 (n := n) (s := s3) q y lo ancLo).instantiate read h').tCount ≤ 4 * anfHalfAnc lo.length :=
    fun h' => buildMon3_tCount q y lo ancLo hlo3 halo read h'
  have h5 : ∀ h', ((buildMon3 (n := n) (s := s4) q y hi ancHi).instantiate read h').tCount ≤ 4 * anfHalfAnc hi.length :=
    fun h' => buildMon3_tCount q y hi ancHi hhi3 hahi read h'
  have h6 : ∀ h', ((anfGridGates (n := n) (s := s5) q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl).instantiate read h').tCount ≤ 0 := by
    intro h'
    have aux : ∀ (cntLo : Nat) (hle : cntLo ≤ 2 ^ lo.length),
        ((anfGridGates (n := n) (s := s5) q lo ancLo hi ancHi hi.length anfSlot5 cntLo hle).instantiate read h').tCount = 0 := by
      intro cntLo; induction cntLo with
      | zero => intro _; rfl
      | succ cntLo ih =>
        intro hle
        have hrow : ∀ (cntHi : Nat) (hle' : cntHi ≤ 2 ^ hi.length) (hh : Fin s5 → Bool),
            ((anfRowGates (n := n) (s := s5) q lo ancLo hi ancHi hi.length anfSlot5 cntLo (by omega) cntHi hle').instantiate read hh).tCount = 0 := by
          intro cntHi; induction cntHi with
          | zero => intro _ _; rfl
          | succ cntHi ihr =>
            intro hle' hh
            rw [anfRowGates]
            refine Nat.le_zero.mp (YBlindingQrom.straight_append_tCount_le _ _ read hh 0 0
              (le_of_eq (ihr (by omega) hh))
              (fun h'' => le_of_eq (anfGate_tCount q lo ancLo hi ancHi _ cntLo cntHi read h'')))
        rw [anfGridGates]
        refine Nat.le_zero.mp (YBlindingQrom.straight_append_tCount_le _ _ read h' 0 0
          (le_of_eq (ih (by omega)))
          (fun h'' => le_of_eq (hrow (2 ^ hi.length) le_rfl h'')))
    exact le_of_eq (aux (2 ^ lo.length) le_rfl)
  have h7 : ∀ h', ((uncompMon3 (n := n) (s := s5) q hi ancHi).instantiate read h').tCount ≤ 0 :=
    fun h' => le_of_eq (uncompMon3_tCount q hi ancHi hhi3 hahi read h')
  have h8 : ∀ h', ((uncompMon3 (n := n) (s := s5 + anfHalfAnc hi.length) q lo ancLo).instantiate read h').tCount ≤ 0 :=
    fun h' => le_of_eq (uncompMon3_tCount q lo ancLo hlo3 halo read h')
  have t12 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 0 h1 h2
  have t123 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 0 t12 h3
  have t1234 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 _ t123 h4
  have t12345 := YBlindingQrom.straight_append_tCount_le _ _ read h _ _ t1234 h5
  have t123456 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t12345 h6
  have t1234567 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t123456 h7
  have t12345678 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 t1234567 h8
  exact t12345678.trans (by simp only [anfTotalAnc, hl1, hl2, w, k1, k2]; omega)

theorem clQromClearAnf_removed {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hw : rest.length ≤ 5)
    (hlen : ancs.length = anfTotalAnc (rest.length + 1))
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    removed 21 (clQromClearAnf (n := n) q y cl0 cl1 a rest ancs tmp tbl) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  let w := rest.length + 1
  let addrs := a :: rest
  let k1 := w / 2
  let k2 := w - k1
  let lo := addrs.take k1
  let hi := addrs.drop k1
  let ancLo := ancs.take (anfHalfAnc k1)
  let ancHi := (ancs.drop (anfHalfAnc k1)).take (anfHalfAnc k2)
  have hl1 : lo.length = k1 := by simp only [lo, addrs, w, k1, List.length_take, List.length_cons]; omega
  have hl2 : hi.length = k2 := by simp only [hi, addrs, w, k1, k2, List.length_drop, List.length_cons]
  have hlo3 : lo.length ≤ 3 := by omega
  have hhi3 : hi.length ≤ 3 := by omega
  have halo : ancLo.length = anfHalfAnc lo.length := by
    rw [hl1]; simp only [ancLo, List.length_take, hlen, anfTotalAnc, w, k1]; omega
  have hahi : ancHi.length = anfHalfAnc hi.length := by
    rw [hl2]; simp only [ancHi, List.length_take, List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
  have hgrid_rem : ∀ (s' cntLo : Nat) (hle : cntLo ≤ 2 ^ lo.length) (sf : Fin (2 ^ (lo.length + hi.length)) → Fin s'),
      removed 21 (anfGridGates (n := n) (s := s') q lo ancLo hi ancHi hi.length sf cntLo hle) = 0 := by
    intro s' cntLo; induction cntLo with
    | zero => intro _ _; rfl
    | succ cntLo ih =>
      intro hle sf
      have hrow_rem : ∀ (cntHi : Nat) (hle' : cntHi ≤ 2 ^ hi.length),
          removed 21 (anfRowGates (n := n) (s := s') q lo ancLo hi ancHi hi.length sf cntLo (by omega) cntHi hle') = 0 := by
        intro cntHi; induction cntHi with
        | zero => intro _; rfl
        | succ cntHi ihr =>
          intro hle'; rw [anfRowGates, YBlindingQrom.straight_append_removed, ihr (by omega), anfGate_removed]
      rw [anfGridGates, YBlindingQrom.straight_append_removed, ih (by omega) sf, hrow_rem (2 ^ hi.length) le_rfl]
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ w * (2 * tmp.length + 1)
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ w → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  let fSlots : Fin (2 ^ w) → Fin s2 := fun i => clDotTableSlot tmp.length (2 ^ w) s1 i.val i.isLt
  unfold clQromClearAnf; dsimp only
  obtain ⟨_, hsd2, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ w) s1 tbl1 mVec).exists_eval
  obtain ⟨_, hsd3, _, _⟩ := (clMobiusP_spec (n := n) cl0 cl1 w s2 fSlots).exists_eval
  rw [hcast, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    xMeasureReg_removed, hsd2.rem0, hsd3.rem0,
    buildMon3_removed q y lo ancLo hlo3 halo, buildMon3_removed q y hi ancHi hhi3 hahi,
    hgrid_rem _ (2 ^ lo.length) le_rfl,
    uncompMon3_removed q hi ancHi hhi3 hahi, uncompMon3_removed q lo ancLo hlo3 halo]

theorem clQromClearAnf_slots {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp : List Wire) (hw : rest.length ≤ 5)
    (hlen : ancs.length = anfTotalAnc (rest.length + 1))
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    (clQromClearAnf (n := n) q y cl0 cl1 a rest ancs tmp tbl).gateSlots ≤
      6 * (2 ^ (rest.length + 1) * (2 * tmp.length + 1)) +
        6 * mobiusLen (rest.length + 1) + 5 * 2 ^ (rest.length + 1) + 96 * anfTotalAnc (rest.length + 1) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  let w := rest.length + 1
  let addrs := a :: rest
  let k1 := w / 2
  let k2 := w - k1
  let lo := addrs.take k1
  let hi := addrs.drop k1
  let ancLo := ancs.take (anfHalfAnc k1)
  let ancHi := (ancs.drop (anfHalfAnc k1)).take (anfHalfAnc k2)
  have hl1 : lo.length = k1 := by simp only [lo, addrs, w, k1, List.length_take, List.length_cons]; omega
  have hl2 : hi.length = k2 := by simp only [hi, addrs, w, k1, k2, List.length_drop, List.length_cons]
  have hlo3 : lo.length ≤ 3 := by omega
  have hhi3 : hi.length ≤ 3 := by omega
  have halo : ancLo.length = anfHalfAnc lo.length := by
    rw [hl1]; simp only [ancLo, List.length_take, hlen, anfTotalAnc, w, k1]; omega
  have hahi : ancHi.length = anfHalfAnc hi.length := by
    rw [hl2]; simp only [ancHi, List.length_take, List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
  have hgrid_sl : ∀ (s' cntLo : Nat) (hle : cntLo ≤ 2 ^ lo.length) (sf : Fin (2 ^ (lo.length + hi.length)) → Fin s'),
      (anfGridGates (n := n) (s := s') q lo ancLo hi ancHi hi.length sf cntLo hle).gateSlots ≤ 5 * cntLo * 2 ^ hi.length := by
    intro s' cntLo; induction cntLo with
    | zero => intro _ _; simp [anfGridGates, Straight.gateSlots]
    | succ cntLo ih =>
      intro hle sf
      have hrow_sl : ∀ (cntHi : Nat) (hle' : cntHi ≤ 2 ^ hi.length),
          (anfRowGates (n := n) (s := s') q lo ancLo hi ancHi hi.length sf cntLo (by omega) cntHi hle').gateSlots ≤ 5 * cntHi := by
        intro cntHi; induction cntHi with
        | zero => intro _; simp [anfRowGates, Straight.gateSlots]
        | succ cntHi ihr =>
          intro hle'; rw [anfRowGates, straight_append_gateSlots]
          have h1 := ihr (by omega)
          have h2 : (anfGate (n := n) q lo ancLo hi ancHi
              (sf ⟨cntLo * 2 ^ hi.length + cntHi, by
                have hm : (cntLo + 1) * 2 ^ hi.length ≤ 2 ^ lo.length * 2 ^ hi.length := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul, ← pow_add] at hm; omega⟩) cntLo cntHi).gateSlots ≤ 5 :=
            anfGate_slots q lo ancLo hi ancHi _ cntLo cntHi
          omega
      rw [anfGridGates, straight_append_gateSlots]
      have h1 := ih (by omega) sf
      have h2 := hrow_sl (2 ^ hi.length) le_rfl
      have hmul : 5 * (cntLo + 1) * 2 ^ hi.length = 5 * cntLo * 2 ^ hi.length + 5 * 2 ^ hi.length := by ring
      omega
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ w * (2 * tmp.length + 1)
  let s3 := s2 + mobiusLen w
  let s4 := s3 + anfHalfAnc lo.length
  let s5 := s4 + anfHalfAnc hi.length
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ w → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  let fSlots : Fin (2 ^ w) → Fin s2 := fun i => clDotTableSlot tmp.length (2 ^ w) s1 i.val i.isLt
  have hlo_len : lo.length + hi.length = w := by rw [hl1, hl2]; omega
  let anfSlot5 : Fin (2 ^ (lo.length + hi.length)) → Fin s5 := fun i =>
    Fin.castLE (by omega) (clMobiusOut w s2 fSlots ⟨i.val, by rw [← hlo_len]; exact i.isLt⟩)
  unfold clQromClearAnf; dsimp only
  rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
    straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
    xMeasureReg_slots]
  have h2 := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ w) s1 tbl1 mVec).slots
  have h3 := (clMobiusP_spec (n := n) cl0 cl1 w s2 fSlots).slots
  have h4 := buildMon3_slots (n := n) (s := s3) q y lo ancLo hlo3 halo
  have h5 := buildMon3_slots (n := n) (s := s4) q y hi ancHi hhi3 hahi
  have h6 := hgrid_sl s5 (2 ^ lo.length) le_rfl anfSlot5
  have h7 := uncompMon3_slots (n := n) (s := s5) q hi ancHi hhi3 hahi
  have h8 := uncompMon3_slots (n := n) (s := s5 + anfHalfAnc hi.length) q lo ancLo hlo3 halo
  have hpow : 2 ^ lo.length * 2 ^ hi.length = 2 ^ w := by rw [← pow_add, hl1, hl2]; congr 1; omega
  have h5pow : 5 * 2 ^ lo.length * 2 ^ hi.length = 5 * 2 ^ w := by rw [Nat.mul_assoc, hpow]
  rw [h5pow] at h6
  have htot_anc : anfHalfAnc lo.length + anfHalfAnc hi.length = anfTotalAnc w := by
    simp only [anfTotalAnc, hl1, hl2, k1, k2]
  dsimp only [s1, s2, s3, s4, s5, mVec, tbl1, fSlots, anfSlot5, lo, hi, ancLo, ancHi, addrs, k1, k2, w] at h2 h3 h4 h5 h6 h7 h8 htot_anc ⊢
  omega

theorem clQromClearAnf_wires {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (rest ancs tmp S : List Wire) (hw : rest.length ≤ 5)
    (hlen : ancs.length = anfTotalAnc (rest.length + 1))
    (hq : q ∈ S) (hy : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S)
    (ha : a ∈ S) (hrest : rest ⊆ S) (hanc : ancs ⊆ S) (htmp : tmp ⊆ S)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s) :
    ChallengeMigration.straightWires (clQromClearAnf (n := n) q y cl0 cl1 a rest ancs tmp tbl) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  let w := rest.length + 1
  let addrs := a :: rest
  let k1 := w / 2
  let k2 := w - k1
  let lo := addrs.take k1
  let hi := addrs.drop k1
  let ancLo := ancs.take (anfHalfAnc k1)
  let ancHi := (ancs.drop (anfHalfAnc k1)).take (anfHalfAnc k2)
  have hl1 : lo.length = k1 := by simp only [lo, addrs, w, k1, List.length_take, List.length_cons]; omega
  have hl2 : hi.length = k2 := by simp only [hi, addrs, w, k1, k2, List.length_drop, List.length_cons]
  have hlo3 : lo.length ≤ 3 := by omega
  have hhi3 : hi.length ≤ 3 := by omega
  have halo : ancLo.length = anfHalfAnc lo.length := by
    rw [hl1]; simp only [ancLo, List.length_take, hlen, anfTotalAnc, w, k1]; omega
  have hahi : ancHi.length = anfHalfAnc hi.length := by
    rw [hl2]; simp only [ancHi, List.length_take, List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
  have hloS : lo ⊆ S := fun u hu => by
    have hm := List.mem_of_mem_take hu; simp only [addrs, List.mem_cons] at hm; rcases hm with rfl | hm; exact ha; exact hrest hm
  have hhiS : hi ⊆ S := fun u hu => by
    have hm := List.mem_of_mem_drop hu; simp only [addrs, List.mem_cons] at hm; rcases hm with rfl | hm; exact ha; exact hrest hm
  have haloS : ancLo ⊆ S := fun u hu => hanc (List.mem_of_mem_take hu)
  have hahiS : ancHi ⊆ S := fun u hu => hanc (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hgrid_w : ∀ (s' cntLo : Nat) (hle : cntLo ≤ 2 ^ lo.length) (sf : Fin (2 ^ (lo.length + hi.length)) → Fin s'),
      ChallengeMigration.straightWires (anfGridGates (n := n) (s := s') q lo ancLo hi ancHi hi.length sf cntLo hle) ⊆ S := by
    intro s' cntLo; induction cntLo with
    | zero => intro _ _ u hu; cases hu
    | succ cntLo ih =>
      intro hle sf
      have hrow_w : ∀ (cntHi : Nat) (hle' : cntHi ≤ 2 ^ hi.length),
          ChallengeMigration.straightWires (anfRowGates (n := n) (s := s') q lo ancLo hi ancHi hi.length sf cntLo (by omega) cntHi hle') ⊆ S := by
        intro cntHi; induction cntHi with
        | zero => intro _ u hu; cases hu
        | succ cntHi ihr =>
          intro hle' u hu
          rw [anfRowGates, straightWires_append, List.mem_append] at hu
          rcases hu with hu | hu
          · exact ihr (by omega) hu
          · have hm := anfGate_wires q lo ancLo hi ancHi hlo3 hhi3 halo hahi _ cntLo cntHi (by omega) (by omega) hu
            simp only [List.mem_cons, List.mem_append] at hm
            rcases hm with rfl | ((h | h) | h) | h
            · exact hq
            · exact hloS h
            · exact haloS h
            · exact hhiS h
            · exact hahiS h
      intro u hu
      rw [anfGridGates, straightWires_append, List.mem_append] at hu
      rcases hu with hu | hu
      · exact ih (by omega) sf hu
      · exact hrow_w (2 ^ hi.length) le_rfl hu
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ w * (2 * tmp.length + 1)
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ w → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  let fSlots : Fin (2 ^ w) → Fin s2 := fun i => clDotTableSlot tmp.length (2 ^ w) s1 i.val i.isLt
  unfold clQromClearAnf; dsimp only
  obtain ⟨_, hsd2, _, _⟩ := (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ w) s1 tbl1 mVec).exists_eval
  obtain ⟨_, hsd3, _, _⟩ := (clMobiusP_spec (n := n) cl0 cl1 w s2 fSlots).exists_eval
  intro u hu
  rw [hcast, straightWires_append, straightWires_append, straightWires_append, straightWires_append,
    straightWires_append, straightWires_append, straightWires_append] at hu
  simp only [List.mem_append] at hu
  rcases hu with ((((((hu | hu) | hu) | hu) | hu) | hu) | hu) | hu
  · exact htmp (xMeasureReg_wires tmp s hu)
  · have hm := hsd2.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
  · have hm := hsd3.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
  · have hm := buildMon3_wires q y lo ancLo hlo3 halo hu; simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | h | h; exact hq; exact hy; exact hloS h; exact haloS h
  · have hm := buildMon3_wires q y hi ancHi hhi3 hahi hu; simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | h | h; exact hq; exact hy; exact hhiS h; exact hahiS h
  · exact hgrid_w _ (2 ^ lo.length) le_rfl _ hu
  · have hm := uncompMon3_wires q hi ancHi hhi3 hahi hu; simp only [List.mem_append] at hm
    rcases hm with h | h; exact hhiS h; exact hahiS h
  · have hm := uncompMon3_wires q lo ancLo hlo3 halo hu; simp only [List.mem_append] at hm
    rcases hm with h | h; exact hloS h; exact haloS h

/-- Exact `CatHistSim` for `clQromClearAnf`: drop-in replacement for `clQromClear_sim` (`≤ 8` Toffolis for `w = 6`!). -/
theorem clQromClearAnf_sim {n s : Nat} (q y cl0 cl1 a : Wire) (hne : cl0 ≠ cl1)
    (hcl0y : cl0 ≠ y) (hcl1y : cl1 ≠ y)
    (rest ancs tmp : List Wire) (hw : rest.length ≤ 5)
    (hlen : ancs.length = anfTotalAnc (rest.length + 1))
    (hnd : (q :: y :: a :: (rest ++ ancs ++ tmp)).Nodup)
    (hcl0_not_tmp : cl0 ∉ tmp) (hcl1_not_tmp : cl1 ∉ tmp)
    (tbl : ∀ v, v < 2 ^ (rest.length + 1) → ClVec tmp.length s)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (clQromClearAnf (n := n) q y cl0 cl1 a rest ancs tmp tbl) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        (∀ w ∈ ancs, st w = false) ∧
        ∀ i : Fin tmp.length,
          st (tmp[i.val]) = h (tbl (msbVal (a :: rest) st) (by simpa using msbVal_lt (a :: rest) st) i))
      (fun _ st => zeroWires tmp st)
      (fun _ _ => false) := by
  let w := rest.length + 1
  let addrs := a :: rest
  let k1 := w / 2
  let k2 := w - k1
  let lo := addrs.take k1
  let hi := addrs.drop k1
  let ancLo := ancs.take (anfHalfAnc k1)
  let ancHi := (ancs.drop (anfHalfAnc k1)).take (anfHalfAnc k2)
  have hl1 : lo.length = k1 := by simp only [lo, addrs, w, k1, List.length_take, List.length_cons]; omega
  have hl2 : hi.length = k2 := by simp only [hi, addrs, w, k1, k2, List.length_drop, List.length_cons]
  have hlo3 : lo.length ≤ 3 := by omega
  have hhi3 : hi.length ≤ 3 := by omega
  have halo : ancLo.length = anfHalfAnc lo.length := by
    rw [hl1]; simp only [ancLo, List.length_take, hlen, anfTotalAnc, w, k1]; omega
  have hahi : ancHi.length = anfHalfAnc hi.length := by
    rw [hl2]; simp only [ancHi, List.length_take, List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
  have haddrs_eq : lo ++ hi = addrs := List.take_append_drop k1 addrs
  have hancs_eq : ancLo ++ ancHi = ancs := by
    have h2 : ancHi = ancs.drop (anfHalfAnc k1) := by
      apply List.take_of_length_le; simp only [List.length_drop, hlen, anfTotalAnc, w, k1, k2]; omega
    rw [h2]; exact List.take_append_drop _ ancs
  have hcnt := List.nodup_iff_count.mp hnd
  have htmp_nd : tmp.Nodup :=
    List.nodup_iff_count.mpr (fun u => by have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega)
  have hnot_tmp : ∀ u ∈ q :: y :: a :: (rest ++ ancs), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_not_tmp : y ∉ tmp := hnot_tmp y (by simp)
  have hcnt_split : ∀ u, (q :: y :: (lo ++ ancLo ++ hi ++ ancHi)).count u = (q :: y :: a :: (rest ++ ancs)).count u := by
    intro u
    have ha1 := congrArg (List.count u) haddrs_eq
    have ha2 := congrArg (List.count u) hancs_eq
    simp only [List.count_cons, List.count_append, addrs] at ha1 ha2 ⊢; omega
  have hnd_all : (q :: y :: (lo ++ ancLo ++ hi ++ ancHi)).Nodup :=
    List.nodup_iff_count.mpr (fun u => by
      rw [hcnt_split u]; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega)
  have hcnt_all := List.nodup_iff_count.mp hnd_all
  have hnd_lo : (q :: y :: (lo ++ ancLo)).Nodup :=
    List.nodup_iff_count.mpr (fun u => by have := hcnt_all u; simp only [List.count_cons, List.count_append] at this ⊢; omega)
  have hnd_hi : (q :: y :: (hi ++ ancHi)).Nodup :=
    List.nodup_iff_count.mpr (fun u => by have := hcnt_all u; simp only [List.count_cons, List.count_append] at this ⊢; omega)
  have hnd_lo2 : (lo ++ ancLo).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_lo).2).2
  have hnd_hi2 : (hi ++ ancHi).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_hi).2).2
  have hnot_ancLo : ∀ u ∈ q :: y :: (lo ++ hi ++ ancHi), u ∉ ancLo := fun u hu hm => by
    have c1 := List.count_pos_iff.mpr hu; have c2 := List.count_pos_iff.mpr hm; have c3 := hcnt_all u
    simp only [List.count_cons, List.count_append] at c1 c3; omega
  have hnot_ancHi : ∀ u ∈ q :: y :: (lo ++ ancLo ++ hi), u ∉ ancHi := fun u hu hm => by
    have c1 := List.count_pos_iff.mpr hu; have c2 := List.count_pos_iff.mpr hm; have c3 := hcnt_all u
    simp only [List.count_cons, List.count_append] at c1 c3; omega
  have hancLo_sub : ∀ u ∈ ancLo, u ∈ ancs := fun u hu => hancs_eq ▸ List.mem_append_left _ hu
  have hancHi_sub : ∀ u ∈ ancHi, u ∈ ancs := fun u hu => hancs_eq ▸ List.mem_append_right _ hu
  let s1 := s + tmp.length
  let s2 := s1 + 2 ^ w * (2 * tmp.length + 1)
  let s3 := s2 + mobiusLen w
  let mVec : ClVec tmp.length s1 := slotVec tmp.length s 0 1 s1 (fun i => by omega)
  let tbl1 : ∀ v, v < 2 ^ w → ClVec tmp.length s1 := fun v hv => castVec (by omega) (tbl v hv)
  let fSlots : Fin (2 ^ w) → Fin s2 := fun i => clDotTableSlot tmp.length (2 ^ w) s1 i.val i.isLt
  let anfSlot3 : Fin (2 ^ w) → Fin s3 := clMobiusOut w s2 fSlots
  -- Stage 1+2: xMeasureReg tmp ++ clDotTableP
  have hp12 : CatHistSim y read
      ((xMeasureReg (n := n) tmp s).append (clDotTableP cl0 cl1 (2 ^ w) s1 tbl1 mVec)) h
      (fun h2 =>
        ∀ v (hv : v < 2 ^ w),
          h2 (clDotTableSlot tmp.length (2 ^ w) s1 v hv) =
            clVecDot (castVec (by omega) (tbl v hv)) (castVec (by omega) mVec) h2)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => zeroWires tmp st)
      (fun h2 st => xMeasDot tmp s s2 (by omega) h2 st) := by
    refine CatHistSim.seq (xMeasureReg_sim y tmp hy_not_tmp read s h)
      (fun h1 _ _ => CatHistSim.ofClSpec hcl0y hcl1y
        (clDotTableP_spec (n := n) cl0 cl1 hne (2 ^ w) s1 tbl1 mVec) read h1)
      (fun h1 h2 _ hpr2 _ hdot v hv => by
        rw [hdot v hv]
        exact (clVecDot_castVec (show s1 ≤ s2 by omega) (tbl1 v hv) mVec h1 h2 hpr2).symm)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hc0, hc1⟩ =>
        ⟨(zeroWires_outside tmp st cl0 hcl0_not_tmp).trans hc0,
         (zeroWires_outside tmp st cl1 hcl1_not_tmp).trans hc1⟩)
      (fun h1 h2 st _ hpr2 _ _ _ => by
        refine ⟨rfl, ?_⟩
        rw [Bool.xor_false]
        have heq_dot : ∀ (l : List Wire) (s0 e1 e2 : Nat) (h1e : s0 + l.length ≤ e1) (hle : e1 ≤ e2)
            (f1 : Fin e1 → Bool) (f2 : Fin e2 → Bool)
            (hpr : ∀ i : Fin e1, f2 (Fin.castLE hle i) = f1 i) (st0 : BasisState),
            xMeasDot l s0 e1 h1e f1 st0 = xMeasDot l s0 e2 (le_trans h1e hle) f2 st0 := by
          intro l; induction l with
          | nil => intro _ _ _ _ _ _ _ _ _; rfl
          | cons u us ihw =>
            intro s0 e1 e2 h1e hle f1 f2 hpr st0
            simp only [xMeasDot]
            have h0 : f1 ⟨s0, by simp at h1e; omega⟩ = f2 ⟨s0, by simp at h1e; omega⟩ :=
              (hpr ⟨s0, by simp at h1e; omega⟩).symm
            rw [h0, ihw (s0 + 1) e1 e2 (by simp at h1e; omega) hle f1 f2 hpr (st0[u ↦ false])]
        exact heq_dot tmp s s1 s2 le_rfl (by omega) h1 h2 hpr2 st)
  -- Stage 3: clMobiusP
  have hp123 : CatHistSim y read
      (((xMeasureReg (n := n) tmp s).append (clDotTableP cl0 cl1 (2 ^ w) s1 tbl1 mVec)).append
        (clMobiusP cl0 w s2 fSlots)) h
      (fun h3 =>
        (∀ v (hv : v < 2 ^ w),
          h3 (Fin.castLE (by omega) (fSlots ⟨v, hv⟩)) =
            clVecDot (castVec (by omega) (tbl v hv)) (castVec (by omega) mVec) h3) ∧
        ∀ i : Fin (2 ^ w),
          h3 (anfSlot3 i) = mobius w (fun j => if hj : j < 2 ^ w then h3 (Fin.castLE (by omega) (fSlots ⟨j, hj⟩)) else false) i.val)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => zeroWires tmp st)
      (fun h3 st => xMeasDot tmp s s3 (by omega) h3 st) := by
    refine CatHistSim.seq hp12
      (fun h2 _ _ => CatHistSim.ofClSpec hcl0y hcl1y (clMobiusP_spec (n := n) cl0 cl1 w s2 fSlots) read h2)
      (fun h2 h3 _ hpr3 hdot hmob => by
        refine ⟨fun v hv => ?_, fun i => ?_⟩
        · rw [hpr3 (fSlots ⟨v, hv⟩), hdot v hv]
          exact (clVecDot_castVec (show s2 ≤ s3 by omega) _ _ h2 h3 hpr3).symm
        · rw [hmob i]
          have hcongr : ∀ k (a b : Nat → Bool), (∀ j < 2 ^ k, a j = b j) → ∀ m < 2 ^ k, mobius k a m = mobius k b m := by
            intro k; induction k with
            | zero => intro a b hab m hm; exact hab m hm
            | succ k ihk =>
              intro a b hab m hm; simp only [mobius]; split_ifs with hlt
              · exact ihk a b (fun j hj => hab j (by rw [pow_succ']; omega)) m hlt
              · rw [ihk a b (fun j hj => hab j (by rw [pow_succ']; omega)) (m - 2 ^ k) (by rw [pow_succ'] at hm; omega),
                  ihk (fun j => a (j + 2 ^ k)) (fun j => b (j + 2 ^ k))
                    (fun j hj => hab (j + 2 ^ k) (by rw [pow_succ']; omega)) (m - 2 ^ k) (by rw [pow_succ'] at hm; omega)]
          exact hcongr w _ _ (fun j hj => by simp [hj, hpr3 (fSlots ⟨j, hj⟩)]) i.val i.isLt)
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ ⟨hc0, hc1⟩ =>
        ⟨(zeroWires_outside tmp st cl0 hcl0_not_tmp).trans hc0,
         (zeroWires_outside tmp st cl1 hcl1_not_tmp).trans hc1⟩)
      (fun h2 h3 st _ hpr3 _ _ _ => by
        refine ⟨rfl, ?_⟩; rw [Bool.xor_false]
        have heq_dot : ∀ (l : List Wire) (s0 e1 e2 : Nat) (h1e : s0 + l.length ≤ e1) (hle : e1 ≤ e2)
            (f1 : Fin e1 → Bool) (f2 : Fin e2 → Bool)
            (hpr : ∀ i : Fin e1, f2 (Fin.castLE hle i) = f1 i) (st0 : BasisState),
            xMeasDot l s0 e1 h1e f1 st0 = xMeasDot l s0 e2 (le_trans h1e hle) f2 st0 := by
          intro l; induction l with
          | nil => intro _ _ _ _ _ _ _ _ _; rfl
          | cons u us ihw =>
            intro s0 e1 e2 h1e hle f1 f2 hpr st0
            simp only [xMeasDot]
            have h0 : f1 ⟨s0, by simp at h1e; omega⟩ = f2 ⟨s0, by simp at h1e; omega⟩ :=
              (hpr ⟨s0, by simp at h1e; omega⟩).symm
            rw [h0, ihw (s0 + 1) e1 e2 (by simp at h1e; omega) hle f1 f2 hpr (st0[u ↦ false])]
        exact heq_dot tmp s s2 s3 (by omega) (by omega) h2 h3 hpr3 st)
  -- Stage 4..8: buildMon3 lo ++ buildMon3 hi ++ anfGridGates ++ uncompMon3 hi ++ uncompMon3 lo
  let s4 := s3 + anfHalfAnc lo.length
  let s5 := s4 + anfHalfAnc hi.length
  let hlo_len : lo.length + hi.length = w := by simp only [lo, hi, addrs, w, List.length_take, List.length_drop, List.length_cons]; omega
  let anfSlot5 : Fin (2 ^ (lo.length + hi.length)) → Fin s5 :=
    fun i => Fin.castLE (by omega) (anfSlot3 ⟨i.val, hlo_len ▸ i.isLt⟩)
  have hphase_step (h3 : Fin s3 → Bool) :
      CatHistSim y read
        (((((buildMon3 (n := n) (s := s3) q y lo ancLo).append
          (buildMon3 (n := n) (s := s4) q y hi ancHi)).append
          (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl)).append
          (uncompMon3 (n := n) (s := s5) q hi ancHi)).append
          (uncompMon3 (n := n) (s := s5 + anfHalfAnc hi.length) q lo ancLo)) h3
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ u ∈ ancs, st u = false)
        (fun _ st => st)
        (fun _ st =>
          evalAnf (lo.length + hi.length)
            (fun m => if hm : m < 2 ^ (lo.length + hi.length) then h3 (anfSlot3 ⟨m, hlo_len ▸ hm⟩) else false)
            (msbVal (a :: rest) st)) := by
    have hb1 := buildMon3_sim (n := n) (s := s3) q y lo ancLo hlo3 halo hnd_lo read h3
    have hb12' : CatHistSim y read
        ((buildMon3 (n := n) (s := s3) q y lo ancLo).append (buildMon3 (n := n) (s := s4) q y hi ancHi)) h3
        (fun h5 => ∀ i : Fin s3, h5 (Fin.castLE (by omega) i) = h3 i)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ u ∈ ancs, st u = false)
        (fun _ st => monState3 hi ancHi (monState3 lo ancLo st)) (fun _ _ => false) := by
      refine CatHistSim.seq hb1
        (fun h4 _ _ => buildMon3_sim (n := n) (s := s4) q y hi ancHi hhi3 hahi hnd_hi read h4)
        (fun h4 h5 hpr34 hpr45 _ _ i => by
          have h1 := hpr45 (Fin.castLE (show s3 ≤ s4 by omega) i)
          have h2 := hpr34 i
          exact h1.trans h2)
        (fun _ _ _ _ _ hv => ⟨hv.1, hv.2.1, fun u hu => hv.2.2 u (hancLo_sub u hu)⟩)
        (fun _ _ st _ _ _ hv => ⟨
          (monState3_outside lo ancLo hlo3 halo st q (hnot_ancLo q (by simp))).trans hv.1,
          (monState3_outside lo ancLo hlo3 halo st y (hnot_ancLo y (by simp))).trans hv.2.1,
          fun u hu => (monState3_outside lo ancLo hlo3 halo st u (hnot_ancLo u (by simp [hu]))).trans (hv.2.2 u (hancHi_sub u hu))⟩)
        (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
    have hb123 : CatHistSim y read
        (((buildMon3 (n := n) (s := s3) q y lo ancLo).append (buildMon3 (n := n) (s := s4) q y hi ancHi)).append
          (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl)) h3
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ u ∈ ancs, st u = false)
        (fun _ st => monState3 hi ancHi (monState3 lo ancLo st))
        (fun _ st =>
          evalAnf (lo.length + hi.length)
            (fun m => if hm : m < 2 ^ (lo.length + hi.length) then h3 (anfSlot3 ⟨m, hlo_len ▸ hm⟩) else false)
            (msbVal (a :: rest) st)) := by
      refine CatHistSim.seq hb12'
        (fun h5 _ _ => anfGridGates_sim q y lo ancLo hi ancHi hlo3 hhi3 halo hahi hnd_all anfSlot5 read h5 (2 ^ lo.length) le_rfl)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ hv => by
          have hq1 : monState3 hi ancHi (monState3 lo ancLo st) q = false :=
            (monState3_outside hi ancHi hhi3 hahi _ q (hnot_ancHi q (by simp))).trans
              ((monState3_outside lo ancLo hlo3 halo st q (hnot_ancLo q (by simp))).trans hv.1)
          have hlo_msb : msbVal lo (monState3 hi ancHi (monState3 lo ancLo st)) = msbVal lo st :=
            msbVal_congr lo _ st (fun u hu =>
              (monState3_outside hi ancHi hhi3 hahi _ u (hnot_ancHi u (by simp [hu]))).trans
                (monState3_outside lo ancLo hlo3 halo st u (hnot_ancLo u (by simp [hu]))))
          have hhi_msb : msbVal hi (monState3 hi ancHi (monState3 lo ancLo st)) = msbVal hi (monState3 lo ancLo st) :=
            msbVal_congr hi _ _ (fun u hu => monState3_outside hi ancHi hhi3 hahi _ u (hnot_ancHi u (by simp [hu])))
          refine ⟨hq1, fun m hm0 hm => ?_, fun m hm0 hm => ?_⟩
          · have hml := monWire3_mem lo ancLo hlo3 halo m hm0 hm
            rw [monState3_outside hi ancHi hhi3 hahi _ _ (hnot_ancHi _ (by simp at hml ⊢; tauto)),
              monState3_eval lo ancLo hlo3 halo hnd_lo2 st m hm0 hm, hlo_msb]
          · rw [monState3_eval hi ancHi hhi3 hahi hnd_hi2 (monState3 lo ancLo st) m hm0 hm, hhi_msb])
        (fun h5 h6 st _ _ hpr35 h56 _ => by
          subst h56
          refine ⟨rfl, ?_⟩
          rw [Bool.false_xor]
          have hlo_msb : msbVal lo (monState3 hi ancHi (monState3 lo ancLo st)) = msbVal lo st :=
            msbVal_congr lo _ st (fun u hu =>
              (monState3_outside hi ancHi hhi3 hahi _ u (hnot_ancHi u (by simp [hu]))).trans
                (monState3_outside lo ancLo hlo3 halo st u (hnot_ancLo u (by simp [hu]))))
          have hhi_msb : msbVal hi (monState3 hi ancHi (monState3 lo ancLo st)) = msbVal hi st :=
            msbVal_congr hi _ st (fun u hu =>
              (monState3_outside hi ancHi hhi3 hahi _ u (hnot_ancHi u (by simp [hu]))).trans
                (monState3_outside lo ancLo hlo3 halo st u (hnot_ancLo u (by simp [hu]))))
          have hmv_split : msbVal (a :: rest) st = msbVal lo st * 2 ^ hi.length + msbVal hi st := by
            have h1 : a :: rest = lo ++ hi := haddrs_eq.symm
            rw [h1, msbVal_append]
          rw [hmv_split, evalAnf_split lo.length hi.length _ (msbVal lo st) (msbVal hi st) (msbVal_lt lo st) (msbVal_lt hi st)]
          rw [hlo_msb, hhi_msb]
          apply xorRange_congr; intro mLo _
          apply xorRange_congr; intro mHi _
          congr 1; split_ifs with hlt
          · exact hpr35 (anfSlot3 ⟨_, hlo_len ▸ hlt⟩)
          · rfl)
    have hnd_hi_y : (y :: (hi ++ ancHi)).Nodup := (List.nodup_cons.mp hnd_hi).2
    have hnd_lo_y : (y :: (lo ++ ancLo)).Nodup := (List.nodup_cons.mp hnd_lo).2
    have hb1234 : CatHistSim y read
        ((((buildMon3 (n := n) (s := s3) q y lo ancLo).append (buildMon3 (n := n) (s := s4) q y hi ancHi)).append
          (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl)).append
          (uncompMon3 (n := n) (s := s5) q hi ancHi)) h3
        (fun _ => True)
        (fun _ st => st q = false ∧ st y = false ∧ ∀ u ∈ ancs, st u = false)
        (fun _ st => monState3 lo ancLo st)
        (fun _ st =>
          evalAnf (lo.length + hi.length)
            (fun m => if hm : m < 2 ^ (lo.length + hi.length) then h3 (anfSlot3 ⟨m, hlo_len ▸ hm⟩) else false)
            (msbVal (a :: rest) st)) :=
      CatHistSim.seq hb123
        (fun h5 _ _ => uncompMon3_sim (n := n) (s := s5) q y hi ancHi hhi3 hahi hnd_hi_y read h5)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hv => hv)
        (fun _ _ st _ _ _ hv => ⟨monState3 lo ancLo st,
          fun u hu => (monState3_outside lo ancLo hlo3 halo st u (hnot_ancLo u (by simp [hu]))).trans (hv.2.2 u (hancHi_sub u hu)),
          rfl⟩)
        (fun _ _ st _ _ _ _ hv => by
          refine ⟨?_, by simp⟩
          funext u
          by_cases hu : u ∈ ancHi
          · rw [zeroWires_mem ancHi _ u hu, monState3_outside lo ancLo hlo3 halo st u (hnot_ancLo u (by simp [hu])),
              hv.2.2 u (hancHi_sub u hu)]
          · rw [zeroWires_outside ancHi _ u hu, monState3_outside hi ancHi hhi3 hahi _ u hu])
    refine CatHistSim.seq hb1234
      (fun h7 _ _ => uncompMon3_sim (n := n) (s := s5 + anfHalfAnc hi.length) q y lo ancLo hlo3 halo hnd_lo_y read h7)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ hv => ⟨st, fun u hu => hv.2.2 u (hancLo_sub u hu), rfl⟩)
      (fun _ _ st _ _ _ _ hv => by
        refine ⟨?_, by simp⟩
        funext u
        by_cases hu : u ∈ ancLo
        · rw [zeroWires_mem ancLo _ u hu, hv.2.2 u (hancLo_sub u hu)]
        · rw [zeroWires_outside ancLo _ u hu, monState3_outside lo ancLo hlo3 halo st u hu])
  -- Combine Stage 1..3 with Stage 4..8!
  have hall : CatHistSim y read
      ((((xMeasureReg (n := n) tmp s).append (clDotTableP cl0 cl1 (2 ^ w) s1 tbl1 mVec)).append
        (clMobiusP cl0 w s2 fSlots)).append
        (((((buildMon3 (n := n) (s := s3) q y lo ancLo).append
          (buildMon3 (n := n) (s := s4) q y hi ancHi)).append
          (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl)).append
          (uncompMon3 (n := n) (s := s5) q hi ancHi)).append
          (uncompMon3 (n := n) (s := s5 + anfHalfAnc hi.length) q lo ancLo))) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        (∀ w ∈ ancs, st w = false) ∧
        ∀ i : Fin tmp.length,
          st (tmp[i.val]) = h (tbl (msbVal (a :: rest) st) (by simpa using msbVal_lt (a :: rest) st) i))
      (fun _ st => zeroWires tmp st)
      (fun _ _ => false) := CatHistSim.seq hp123
    (fun h3 _ _ => hphase_step h3)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ ⟨_, _, hc0, hc1, _, _⟩ => ⟨hc0, hc1⟩)
    (fun _ _ st _ _ _ ⟨hq0, hy0, _, _, hanc0, _⟩ =>
      ⟨(zeroWires_outside tmp st q (hnot_tmp q (by simp))).trans hq0,
       (zeroWires_outside tmp st y hy_not_tmp).trans hy0,
       fun u hu => (zeroWires_outside tmp st u (hnot_tmp u (by simp [hu]))).trans (hanc0 u hu)⟩)
    (fun h3 _ st hpr03 _ ⟨hdot, hmob⟩ _ ⟨_, _, _, _, _, hmatch⟩ => by
      refine ⟨rfl, ?_⟩
      have hmv_eq : msbVal (a :: rest) (zeroWires tmp st) = msbVal (a :: rest) st :=
        msbVal_congr (a :: rest) _ st (fun u hu => zeroWires_outside tmp st u (hnot_tmp u (by
          simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto)))
      have hlt : msbVal (a :: rest) st < 2 ^ w := by simpa [w] using msbVal_lt (a :: rest) st
      have hlt' : msbVal (a :: rest) st < 2 ^ (lo.length + hi.length) := hlo_len.symm ▸ hlt
      rw [hmv_eq]
      have heval_eq :
          evalAnf (lo.length + hi.length)
            (fun m => if hm : m < 2 ^ (lo.length + hi.length) then h3 (anfSlot3 ⟨m, hlo_len ▸ hm⟩) else false)
            (msbVal (a :: rest) st) =
          evalAnf w (mobius w (fun j => if hj : j < 2 ^ w then h3 (Fin.castLE (by omega) (fSlots ⟨j, hj⟩)) else false))
            (msbVal (a :: rest) st) := by
        have h1 : ∀ d1 d2 (heq : d1 = d2) (g1 g2 : Nat → Bool) (x : Nat),
            x < 2 ^ d1 → (∀ m < 2 ^ d1, g1 m = g2 m) → evalAnf d1 g1 x = evalAnf d2 g2 x := by
          intro d1 d2 heq; subst heq; exact fun g1 g2 x hx hfg => evalAnf_congr d1 g1 g2 hfg x hx
        exact h1 _ _ hlo_len _ _ _ hlt' (fun m hm => by
          have hm' : m < 2 ^ w := hlo_len ▸ hm
          simp only [hm, ↓reduceDIte, hmob ⟨m, hm'⟩])
      rw [heval_eq, evalAnf_mobius w _ _ hlt, dif_pos hlt, hdot _ hlt]
      have hmatch3 : ∀ i : Fin tmp.length,
          st (tmp[i.val]) = h3 (castVec (show s ≤ s3 by omega) (tbl (msbVal (a :: rest) st) hlt) i) := fun i => by
        rw [hmatch i]; simp only [castVec]; exact (hpr03 (tbl (msbVal (a :: rest) st) hlt i)).symm
      have hxdot := xMeasDot_eq_clVecDot tmp htmp_nd s s3 (by omega)
        (castVec (show s ≤ s3 by omega) (tbl (msbVal (a :: rest) st) hlt)) h3 st hmatch3
      have hvec_eq : clVecDot (castVec (show s ≤ s3 by omega) (tbl (msbVal (a :: rest) st) hlt))
          (castVec (show s1 ≤ s3 by omega) mVec) h3 =
          clVecDot (castVec (show s ≤ s3 by omega) (tbl (msbVal (a :: rest) st) hlt))
            (slotVec tmp.length s 0 1 s3 (fun i => by omega)) h3 := by
        have hc : ∀ (m : Nat) (a1 a2 b1 b2 : ClVec m s3),
            (∀ i, a1 i = a2 i) → (∀ i, b1 i = b2 i) → clVecDot a1 b1 h3 = clVecDot a2 b2 h3 := by
          intro m; induction m with
          | zero => intro _ _ _ _ _ _; rfl
          | succ m ihm =>
            intro a1 a2 b1 b2 ha' hb'
            simp only [clVecDot, ha' 0, hb' 0]
            exact congrArg _ (ihm _ _ _ _ (fun i => ha' i.succ) (fun i => hb' i.succ))
        exact hc tmp.length _ _ _ _ (fun _ => rfl) (fun _ => Fin.ext rfl)
      rw [hxdot, ← hvec_eq, Bool.xor_self])
  unfold clQromClearAnf
  dsimp only
  have hassoc :
      (((((((xMeasureReg (n := n) tmp s).append (clDotTableP cl0 cl1 (2 ^ w) s1 tbl1 mVec)).append
        (clMobiusP cl0 w s2 fSlots)).append
        (buildMon3 (n := n) (s := s3) q y lo ancLo)).append
        (buildMon3 (n := n) (s := s4) q y hi ancHi)).append
        (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl)).append
        (uncompMon3 (n := n) (s := s5) q hi ancHi)).append
        (uncompMon3 (n := n) (s := s5 + anfHalfAnc hi.length) q lo ancLo) =
      (((xMeasureReg (n := n) tmp s).append (clDotTableP cl0 cl1 (2 ^ w) s1 tbl1 mVec)).append
        (clMobiusP cl0 w s2 fSlots)).append
        (((((buildMon3 (n := n) (s := s3) q y lo ancLo).append
          (buildMon3 (n := n) (s := s4) q y hi ancHi)).append
          (anfGridGates (n := n) q lo ancLo hi ancHi hi.length anfSlot5 (2 ^ lo.length) le_rfl)).append
          (uncompMon3 (n := n) (s := s5) q hi ancHi)).append
          (uncompMon3 (n := n) (s := s5 + anfHalfAnc hi.length) q lo ancLo)) := by
    simp only [straight_append_assoc]
  rw [hassoc]
  exact (CatHistSim.castEnd _ hall).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] clQromClearAnf
attribute [local irreducible] clConstVecP clAddVecP clNotVecP clMuxVecP clAddModPGen clAddModP
  clAnyBitP clNegModPGen clNegModP clNegModPOut clMul2PowModGen clMul2PowModP
  clDotTableP clQromLoad clQromClear winAddMeas winAddProg exactRSubMeas exactRSubProg yBlindExactRSub

/-! ============================================================================
    PART B: ZERO-`K0` PARITY UNIFORMITY & SIGNED BOOTH-7 Y-BLINDING (V3)
    ============================================================================ -/

/-! ## Section B.1. Parametric Zero-`K0` Parity Uniformity & Bijection -/

/-- Helper: An even integer strictly between `0` and `2 * p` cannot be divisible by odd `p`. -/
theorem even_in_open_2p_not_dvd_odd {p a : Nat}
    (hodd : p % 2 = 1) (hpos : 0 < a) (hlt : a < 2 * p) (heven : a % 2 = 0) :
    a % p ≠ 0 := by
  intro hdvd
  have hdiv : p ∣ a := Nat.dvd_of_mod_eq_zero hdvd
  rcases hdiv with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0; subst h0; omega
  have hq2 : q < 2 := by
    cases Nat.lt_or_ge q 2 with
    | inl h => exact h
    | inr h2 =>
      have : 2 * p ≤ p * q := by
        calc 2 * p = p * 2 := Nat.mul_comm 2 p
          _ ≤ p * q := Nat.mul_le_mul_left p h2
      omega
  have hq1 : q = 1 := by omega
  subst hq1
  omega

/-- Zero-`K0` Parity Uniformity Theorem (Div-Pre):
    At every chunk boundary `1 ≤ s < n` with `2 * c + 2^s ≤ 2^n`, the doubled partial
    multiplier `M2 = 2^n + 2 * (X % 2^s) - 2^s` lies strictly in `(0, 2*p)` and is EVEN,
    hence `M2 % p ≠ 0` for EVERY `X : Nat`. -/
theorem zero_k0_parity_uniformity_div {n c p s : Nat}
    (hp : p + c = 2 ^ n) (hodd : p % 2 = 1)
    (hs_pos : 1 ≤ s) (hs_lt : s < n) (hsmall : 2 * c + 2 ^ s ≤ 2 ^ n) (X : Nat) :
    let M2 := 2 ^ n + 2 * (X % 2 ^ s) - 2 ^ s
    0 < M2 ∧ M2 < 2 * p ∧ M2 % 2 = 0 ∧ M2 % p ≠ 0 := by
  dsimp only
  have hpow_pos : 0 < 2 ^ s := Nat.pow_pos (by omega : 0 < 2)
  have hrem_lt : X % 2 ^ s < 2 ^ s := Nat.mod_lt X hpow_pos
  have h2s_dvd : 2 ∣ 2 ^ s := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact ⟨2 ^ s', by rw [Nat.pow_succ]; omega⟩
  have h2n_dvd : 2 ∣ 2 ^ n := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨2 ^ n', by rw [Nat.pow_succ]; omega⟩
  have h2s_le_2n : 2 ^ s < 2 ^ n := Nat.pow_lt_pow_right (by omega) hs_lt
  have hpos : 0 < 2 ^ n + 2 * (X % 2 ^ s) - 2 ^ s := by omega
  have hlt : 2 ^ n + 2 * (X % 2 ^ s) - 2 ^ s < 2 * p := by omega
  have heven : (2 ^ n + 2 * (X % 2 ^ s) - 2 ^ s) % 2 = 0 := by
    rcases h2s_dvd with ⟨a, ha⟩
    rcases h2n_dvd with ⟨b, hb⟩
    omega
  exact ⟨hpos, hlt, heven, even_in_open_2p_not_dvd_odd hodd hpos hlt heven⟩

/-- Helper: An odd multiple of `2^s` (`s < n`) cannot equal `2^n`. -/
theorem odd_mul_pow2_ne_pow2 {s n k : Nat} (hsn : s < n) :
    (2 * k + 1) * 2 ^ s ≠ 2 ^ n := by
  intro h
  obtain ⟨d, hd⟩ : ∃ d, n = s + (d + 1) := ⟨n - s - 1, by omega⟩
  rw [hd, Nat.pow_add] at h
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hmul : (2 * k + 1) * 2 ^ s = 2 ^ (d + 1) * 2 ^ s := by
    rw [Nat.mul_comm (2 ^ (d + 1)) (2 ^ s)]; exact h
  have hcancel : 2 * k + 1 = 2 ^ (d + 1) := Nat.eq_of_mul_eq_mul_right hpos hmul
  rw [Nat.pow_succ] at hcancel
  omega

/-- Zero-`K0` Parity Uniformity Theorem (Mul-Post):
    At every boundary `1 ≤ s < n` (for `X < p`, `p = 2^n - c` odd, `2 * c < 2^n`),
    the doubled remaining multiplier `D2 = 2 * (X - X % 2^s) + 2^s - 2^n` (in `Int`)
    is EVEN, NONZERO, and satisfies `|D2| < 2*p`, hence `D2 % p ≠ 0` for ALL `X < p`. -/
theorem zero_k0_parity_uniformity_mul {n c p s : Nat}
    (hp : p + c = 2 ^ n) (hodd : p % 2 = 1)
    (hs_pos : 1 ≤ s) (hs_lt : s < n) (hc_small : 2 * c < 2 ^ n) {X : Nat} (hX : X < p) :
    let D2 : Int := (2 * (X - X % 2 ^ s) + 2 ^ s : Nat) - (2 ^ n : Nat)
    D2 ≠ 0 ∧ D2.natAbs < 2 * p ∧ D2.natAbs % 2 = 0 ∧ D2 % (p : Int) ≠ 0 := by
  dsimp only
  have hdiv_eq : X - X % 2 ^ s = (X / 2 ^ s) * 2 ^ s := by
    have hdm := Nat.div_add_mod X (2 ^ s)
    rw [Nat.mul_comm] at hdm
    omega
  have hlhs_eq : 2 * (X - X % 2 ^ s) + 2 ^ s = (2 * (X / 2 ^ s) + 1) * 2 ^ s := by
    rw [hdiv_eq]
    calc 2 * ((X / 2 ^ s) * 2 ^ s) + 2 ^ s
        = (2 * (X / 2 ^ s)) * 2 ^ s + 1 * 2 ^ s := by rw [Nat.mul_assoc, Nat.one_mul]
      _ = (2 * (X / 2 ^ s) + 1) * 2 ^ s := by rw [Nat.add_mul]
  have hne_nat : 2 * (X - X % 2 ^ s) + 2 ^ s ≠ 2 ^ n := by
    rw [hlhs_eq]; exact odd_mul_pow2_ne_pow2 hs_lt
  have hne : ((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat) ≠ 0 := by omega
  have h2s_dvd : 2 ∣ 2 ^ s := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    exact ⟨2 ^ s', by rw [Nat.pow_succ]; omega⟩
  have h2n_dvd : 2 ∣ 2 ^ n := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨2 ^ n', by rw [Nat.pow_succ]; omega⟩
  have habs_lt : (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat)).natAbs < 2 * p := by
    have hle : X - X % 2 ^ s ≤ X := Nat.sub_le X (X % 2 ^ s)
    have h2s_le_half : 2 * 2 ^ s ≤ 2 ^ n := by
      obtain ⟨d, hd⟩ : ∃ d, n = s + (d + 1) := ⟨n - s - 1, by omega⟩
      rw [hd, Nat.pow_add, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
      have h2 : 2 ^ s * 2 ≤ 2 ^ s * (2 ^ d * 2) := Nat.mul_le_mul_left (2 ^ s) (by omega)
      omega
    omega
  have habs_pos : 0 < (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat)).natAbs := by omega
  have habs_even : (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat)).natAbs % 2 = 0 := by
    rcases h2s_dvd with ⟨a, ha⟩
    rcases h2n_dvd with ⟨b, hb⟩
    omega
  have hmod_ne_nat : (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat)).natAbs % p ≠ 0 :=
    even_in_open_2p_not_dvd_odd hodd habs_pos habs_lt habs_even
  have hmod_ne : (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat)) % (p : Int) ≠ 0 := by
    intro h0
    have hdvd : (p : Int) ∣ (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat)) :=
      Int.dvd_of_emod_eq_zero h0
    have hdvd_nat : p ∣ (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ n : Nat)).natAbs :=
      Int.ofNat_dvd_left.mp hdvd
    exact hmod_ne_nat (Nat.mod_eq_zero_of_dvd hdvd_nat)
  exact ⟨hne, habs_lt, habs_even, hmod_ne⟩

/-- Affine blinding map `k ↦ (y + k * M) % p` is injective on `[0, p)` whenever `gcd(M, p) = 1`. -/
theorem mod_mul_bijective_inj {p M y : Nat}
    (hcop : Nat.gcd M p = 1) :
    ∀ a b, a < p → b < p → (y + a * M) % p = (y + b * M) % p → a = b := by
  intro a b ha hb heq
  have aux : ∀ u v, v ≤ u → u < p → (y + u * M) % p = (y + v * M) % p → u = v := by
    intro u v hvu hu hEq
    have hsub : (y + u * M) - (y + v * M) = (u - v) * M := by
      rw [Nat.sub_mul]; omega
    have hle_y : y + v * M ≤ y + u * M := Nat.add_le_add_left (Nat.mul_le_mul_right M hvu) y
    have hmod0 : ((y + u * M) - (y + v * M)) % p = 0 := by
      have hda := Nat.div_add_mod (y + u * M) p
      have hdb := Nat.div_add_mod (y + v * M) p
      have hqle : (y + v * M) / p ≤ (y + u * M) / p := Nat.div_le_div_right hle_y
      have hdiff : (y + u * M) - (y + v * M) = p * ((y + u * M) / p - (y + v * M) / p) := by
        rw [Nat.mul_sub]; omega
      rw [hdiff, Nat.mul_mod_right]
    rw [hsub] at hmod0
    have hdvd_prod : p ∣ (u - v) * M := Nat.dvd_of_mod_eq_zero hmod0
    have hcop' : Nat.Coprime p M := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
    have hdvd_diff : p ∣ (u - v) := hcop'.dvd_of_dvd_mul_right hdvd_prod
    have hz : u - v = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
    omega
  by_cases hle : b ≤ a
  · exact aux a b hle ha heq
  · exact (aux b a (by omega) hb heq.symm).symm

/-- secp256k1 specializations of Zero-`K0` Parity Uniformity. -/
theorem secp256k1_p_odd : ECDSAAdd.p % 2 = 1 := by
  have hp := p_add_cNat
  have hc : cNat % 2 = 1 := by unfold cNat; decide
  have h2 : (2 ^ 256 : Nat) % 2 = 0 := by decide
  omega

def secp256k1_inv2 : Nat := (ECDSAAdd.p + 1) / 2

theorem secp256k1_inv2_lt : secp256k1_inv2 < ECDSAAdd.p := by
  unfold secp256k1_inv2
  have hp := p_add_cNat
  have hc : cNat < 2 ^ 34 := by unfold cNat; decide
  omega

theorem secp256k1_two_mul_inv2_fp : ((2 : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp)) = 1 := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hodd := secp256k1_p_odd
  have heq : 2 * secp256k1_inv2 = ECDSAAdd.p + 1 := by unfold secp256k1_inv2; omega
  calc ((2 : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp))
      = ((2 * secp256k1_inv2 : Nat) : ECDSAAdd.Fp) := by rw [Nat.cast_mul]; rfl
    _ = ((ECDSAAdd.p + 1 : Nat) : ECDSAAdd.Fp) := by rw [heq]
    _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

theorem fp_two_ne_zero : (2 : ECDSAAdd.Fp) ≠ 0 := by
  intro h
  have h1 : (2 : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp) = 0 * (secp256k1_inv2 : ECDSAAdd.Fp) :=
    congrArg (· * (secp256k1_inv2 : ECDSAAdd.Fp)) h
  rw [zero_mul, secp256k1_two_mul_inv2_fp] at h1
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  exact one_ne_zero h1

theorem fp_inv2_ne_zero : (secp256k1_inv2 : ECDSAAdd.Fp) ≠ 0 := by
  intro h
  have h1 : (2 : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp) = (2 : ECDSAAdd.Fp) * 0 :=
    congrArg ((2 : ECDSAAdd.Fp) * ·) h
  rw [mul_zero, secp256k1_two_mul_inv2_fp] at h1
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  exact one_ne_zero h1

theorem fp_ne_zero_of_nat_mod_ne {M : Nat} (h : M % ECDSAAdd.p ≠ 0) : (M : ECDSAAdd.Fp) ≠ 0 := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  intro hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_zero] at hv
  exact h hv

theorem fp_ne_zero_of_int_mod_ne {M : Int} (h : M % (ECDSAAdd.p : Int) ≠ 0) : (M : ECDSAAdd.Fp) ≠ 0 := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  intro hz
  have hdvd : (ECDSAAdd.p : Int) ∣ M := (ZMod.intCast_zmod_eq_zero_iff_dvd M ECDSAAdd.p).mp hz
  exact h (Int.emod_eq_zero_of_dvd hdvd)

theorem secp256k1_zero_k0_div_ok {s : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ 252) (X : Nat) :
    (2 ^ 256 + 2 * (X % 2 ^ s) - 2 ^ s) % ECDSAAdd.p ≠ 0 := by
  have hsmall : 2 * cNat + 2 ^ s ≤ 2 ^ 256 := by
    have hpow : 2 ^ s ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) hs2
    have hc : 2 * cNat + 2 ^ 252 ≤ 2 ^ 256 := by unfold cNat; decide
    omega
  exact (zero_k0_parity_uniformity_div p_add_cNat secp256k1_p_odd hs1 (by omega) hsmall X).2.2.2

theorem secp256k1_zero_k0_mul_ok {s : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ 255) {X : Nat} (hX : X < ECDSAAdd.p) :
    (((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ 256 : Nat)) % (ECDSAAdd.p : Int) ≠ 0 := by
  have hc_small : 2 * cNat < 2 ^ 256 := by unfold cNat; decide
  exact (zero_k0_parity_uniformity_mul p_add_cNat secp256k1_p_odd hs1 (by omega) hc_small hX).2.2.2

/-! ## Section B.2. Classical Mod-`p` Primitives (`clAffineTableP`, `clDiv2ModP`, `clMulConstModP`) & `winAddSignedProg` -/

/-- secp256k1 affine classical table `T[0..cnt-1]` with `T[v] = (cur0 + v * step) % p` (`0` T-gates). -/
def clAffineTableP {n : Nat} (cl0 cl1 : Wire) (cnt s : Nat) (step cur0 : ClVec 256 s) :
    Straight n s (s + 3589 * cnt) :=
  castStraight (by omega) (clTableAuxGen cl0 cl1 256 cNat cnt s step cur0)

def clAffineTablePEntry (cnt s : Nat) (cur0 : ClVec 256 s) (v : Nat) (hv : v < cnt) :
    ClVec 256 (s + 3589 * cnt) :=
  fun i => Fin.cast (by omega) (clTableAuxGenEntry 256 cnt s cur0 v hv i)

theorem clAffineTableP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (cnt s : Nat)
    (step cur0 : ClVec 256 s) :
    ClSpec cl0 cl1 (clAffineTableP (n := n) cl0 cl1 cnt s step cur0) (fun h h' =>
      clVecVal step h < ECDSAAdd.p → clVecVal cur0 h < ECDSAAdd.p →
      ∀ v (hv : v < cnt),
        clVecVal (clAffineTablePEntry cnt s cur0 v hv) h' =
          (clVecVal cur0 h + v * clVecVal step h) % ECDSAAdd.p) := by
  refine (ClSpec.castEnd (show s + (5 + 14 * 256) * cnt = s + 3589 * cnt by omega)
    (clTableAuxGen_spec (n := n) cl0 cl1 hne 256 (by decide) ECDSAAdd.p cNat p_pos p_add_cNat cnt s step cur0)).weaken ?_
  intro h h' _ hp hs hc v hv
  have h1 := hp hs hc v hv
  rw [← h1]; apply clVecVal_congr_end; intro i; rfl

attribute [local irreducible] clAffineTableP

/-- Classical division by 2 mod `p`: `div2ModP(a) = (a / 2 + if a % 2 = 1 then (p+1)/2 else 0) % p` (`0` T-gates).
    Length: `1 + 256 + 256 + 768 + 3589 = 4870`. -/
def clDiv2ModP {n : Nat} (cl0 cl1 : Wire) (s : Nat) (a : ClVec 256 s) :
    Straight n s (s + 4870) :=
  let s1 := s + 1
  let p1 : Straight n s s1 := clConstP cl0 s false
  let halfA : ClVec 256 s1 := fun i =>
    if h : i.val + 1 < 256 then Fin.castLE (by omega) (a ⟨i.val + 1, h⟩) else ⟨s, by omega⟩
  let s2 := s1 + 256
  let p2 : Straight n s1 s2 := clConstVecP cl0 256 s1 secp256k1_inv2
  let inv2Vec : ClVec 256 s2 := slotVec 256 s1 0 1 s2 (fun i => by omega)
  let s3 := s2 + 256
  let p3 : Straight n s2 s3 := clConstVecP cl0 256 s2 0
  let zeroVec : ClVec 256 s3 := slotVec 256 s2 0 1 s3 (fun i => by omega)
  let s4 := s3 + 768
  let p4 : Straight n s3 s4 :=
    castStraight (by omega) (clMuxVecP cl0 cl1 256 s3 (Fin.castLE (by omega) (a 0))
      (castVec (by omega) inv2Vec) zeroVec)
  let muxOut : ClVec 256 s4 := fun i => Fin.cast (by omega) (slotVec 256 s3 2 3 (s3 + 3 * 256) (fun j => by omega) i)
  let p5 : Straight n s4 (s4 + 3589) := clAddModP cl0 cl1 s4 (castVec (by omega) halfA) muxOut
  castStraight (by omega) ((((p1.append p2).append p3).append p4).append p5)

def clDiv2ModPOut (s : Nat) : ClVec 256 (s + 4870) :=
  fun i => Fin.cast (by omega) (clAddModPOut (s + 1 + 256 + 256 + 768) i)

private theorem clVecVal_half_shift {s : Nat} (a : ClVec 256 s) (z : Fin s) (h : Fin s → Bool)
    (hz : h z = false) :
    clVecVal (fun i : Fin 256 => if hi : i.val + 1 < 256 then a ⟨i.val + 1, hi⟩ else z) h =
      clVecVal a h / 2 := by
  have haux : ∀ (m : Nat) (v : ClVec (m + 1) s),
      clVecVal (fun i : Fin (m + 1) => if hi : i.val + 1 < m + 1 then v ⟨i.val + 1, hi⟩ else z) h =
        clVecVal v h / 2 := by
    intro m; induction m with
    | zero =>
      intro v
      simp only [clVecVal, Fin.val_zero, Nat.zero_add, lt_self_iff_false, ↓reduceDIte, hz,
        Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
      cases h (v 0) <;> rfl
    | succ m ih =>
      intro v
      have hrec := ih (fun i => v i.succ)
      have htail : clVecVal (fun i : Fin (m + 1) =>
            if hi : i.succ.val + 1 < m + 2 then v ⟨i.succ.val + 1, hi⟩ else z) h =
          clVecVal (fun i : Fin (m + 1) =>
            if hi : i.val + 1 < m + 1 then v (Fin.succ ⟨i.val + 1, hi⟩) else z) h := by
        apply clVecVal_congr_end; intro i
        simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
        split_ifs with h1 <;> rfl
      conv_lhs => rw [clVecVal]
      simp only [Fin.val_zero, Nat.zero_add, Nat.one_lt_succ_succ, ↓reduceDIte]
      rw [htail, hrec]
      conv_rhs => rw [clVecVal]
      have hpar : ((h (v 0)).toNat + 2 * clVecVal (fun i => v i.succ) h) / 2 =
          clVecVal (fun i => v i.succ) h := by
        cases h (v 0)
        · simp
        · simp; omega
      rw [hpar]
      have hsucc0 : (⟨1, by omega⟩ : Fin (m + 2)) = Fin.succ (0 : Fin (m + 1)) := Fin.ext rfl
      rw [hsucc0]
      set tailVal := clVecVal (fun i => v i.succ) h with htailVal
      have htail_unfold : tailVal = (h (v (Fin.succ 0))).toNat + 2 * clVecVal (fun i => v i.succ.succ) h := rfl
      have hdiv2 : tailVal / 2 = clVecVal (fun i => v i.succ.succ) h := by
        rw [htail_unfold]
        cases h (v (Fin.succ 0))
        · simp
        · simp; omega
      rw [hdiv2, htail_unfold]
  exact haux 255 a

theorem clDiv2ModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (s : Nat) (a : ClVec 256 s) :
    ClSpec cl0 cl1 (clDiv2ModP (n := n) cl0 cl1 s a) (fun h h' =>
      clVecVal a h < ECDSAAdd.p →
      clVecVal (clDiv2ModPOut s) h' < ECDSAAdd.p ∧
      (clVecVal (clDiv2ModPOut s) h' : ECDSAAdd.Fp) = (secp256k1_inv2 : ECDSAAdd.Fp) * (clVecVal a h : ECDSAAdd.Fp)) := by
  let s1 := s + 1
  let halfA : ClVec 256 s1 := fun i =>
    if h : i.val + 1 < 256 then Fin.castLE (by omega) (a ⟨i.val + 1, h⟩) else ⟨s, by omega⟩
  let s2 := s1 + 256
  let inv2Vec : ClVec 256 s2 := slotVec 256 s1 0 1 s2 (fun i => by omega)
  let s3 := s2 + 256
  let zeroVec : ClVec 256 s3 := slotVec 256 s2 0 1 s3 (fun i => by omega)
  let s4 := s3 + 768
  let muxOut : ClVec 256 s4 := fun i => Fin.cast (by omega) (slotVec 256 s3 2 3 (s3 + 3 * 256) (fun j => by omega) i)
  have hsp1 := clConstP_spec (n := n) cl0 cl1 s false
  have hsp2 := clConstVecP_spec (n := n) cl0 cl1 256 s1 secp256k1_inv2
  have hsp3 := clConstVecP_spec (n := n) cl0 cl1 256 s2 0
  have hsp4 := ClSpec.castEnd (show s3 + 3 * 256 = s4 by omega)
    (clMuxVecP_spec (n := n) cl0 cl1 hne 256 s3 (Fin.castLE (by omega) (a 0)) (castVec (by omega) inv2Vec) zeroVec)
  have hsp5 := clAddModP_spec (n := n) cl0 cl1 hne s4 (castVec (by omega) halfA) muxOut
  unfold clDiv2ModP
  refine (ClSpec.castEnd (by omega) ((((hsp1.seq hsp2).seq hsp3).seq hsp4).seq hsp5)).weaken ?_
  intro h h5 _ ⟨h4, hp04, _, ⟨h3, hp03, hp34, ⟨h2, hp02, hp23, ⟨h1, hp01, hp12, hz1, hinv2⟩, hzero3⟩, hmux4⟩, hadd5⟩ ha_lt
  have h1s : h1 ⟨s, by omega⟩ = false := hz1
  have ha1 : clVecVal (castVec (show s ≤ s1 by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hp01
  have hhalf1 : clVecVal halfA h1 = clVecVal a h / 2 := by
    have hshift := clVecVal_half_shift (castVec (show s ≤ s1 by omega) a) ⟨s, by omega⟩ h1 h1s
    rw [ha1] at hshift; exact hshift
  have hp14 : ∀ i : Fin s1, h4 (Fin.castLE (show s1 ≤ s4 by omega) i) = h1 i := fun i => by
    have p34 : h4 (Fin.castLE (show s1 ≤ s4 by omega) i) = h3 (Fin.castLE (show s1 ≤ s3 by omega) i) :=
      hp34 (Fin.castLE (show s1 ≤ s3 by omega) i)
    have p23 : h3 (Fin.castLE (show s1 ≤ s3 by omega) i) = h2 (Fin.castLE (show s1 ≤ s2 by omega) i) :=
      hp23 (Fin.castLE (show s1 ≤ s2 by omega) i)
    exact p34.trans (p23.trans (hp12 i))
  have hhalf4 : clVecVal (castVec (show s1 ≤ s4 by omega) halfA) h4 = clVecVal a h / 2 :=
    (clVecVal_castVec (show s1 ≤ s4 by omega) halfA h1 h4 hp14).trans hhalf1
  have hinv3 : clVecVal (castVec (show s2 ≤ s3 by omega) inv2Vec) h3 = secp256k1_inv2 := by
    rw [clVecVal_castVec _ inv2Vec h2 h3 hp23, hinv2, Nat.mod_eq_of_lt (secp256k1_inv2_lt.trans p_lt_two256)]
  have hzero3' : clVecVal zeroVec h3 = 0 := by rw [hzero3, Nat.zero_mod]
  have hsel3 : h3 (Fin.castLE (show s ≤ s3 by omega) (a 0)) = h (a 0) := hp03 (a 0)
  have hmux4_val : clVecVal muxOut h4 = if h (a 0) then secp256k1_inv2 else 0 := by
    have hcongr : clVecVal muxOut h4 =
        clVecVal (slotVec 256 s3 2 3 (s3 + 3 * 256) (fun j => by omega)) (fun j => h4 (Fin.cast (show s3 + 3 * 256 = s4 by omega) j)) := by
      apply clVecVal_congr_end; intro i; rfl
    rw [hcongr, hmux4, hsel3, hinv3, hzero3']
  have hhalf_lt : clVecVal (castVec (show s1 ≤ s4 by omega) halfA) h4 < ECDSAAdd.p := by
    rw [hhalf4]; omega
  have hmux_lt : clVecVal muxOut h4 < ECDSAAdd.p := by
    rw [hmux4_val]; split_ifs; exact secp256k1_inv2_lt; exact p_pos
  have hadd5_val : clVecVal (clDiv2ModPOut s) h5 =
      (clVecVal a h / 2 + if h (a 0) then secp256k1_inv2 else 0) % ECDSAAdd.p := by
    have hcongr : clVecVal (clDiv2ModPOut s) h5 =
        clVecVal (clAddModPOut s4) (fun j => h5 (Fin.cast (show s4 + 3589 = s + 4870 by omega) j)) := by
      apply clVecVal_congr_end; intro i; rfl
    rw [hcongr, hadd5 hhalf_lt hmux_lt, hhalf4, hmux4_val]
  refine ⟨by rw [hadd5_val]; exact Nat.mod_lt _ p_pos, ?_⟩
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hpar : clVecVal a h = 2 * (clVecVal a h / 2) + (h (a 0)).toNat := by
    have hmod2 : clVecVal a h % 2 = (h (a 0)).toNat := by
      rw [clVecVal]
      cases h (a 0) <;> simp
    have hdm := Nat.div_add_mod (clVecVal a h) 2
    omega
  have haux : ∀ (pMod inv2 aval : Nat) [NeZero pMod] (b0 : Bool),
      ((2 : ZMod pMod) * (inv2 : ZMod pMod) = 1) →
      aval = 2 * (aval / 2) + b0.toNat →
      (((aval / 2 + if b0 then inv2 else 0) % pMod : Nat) : ZMod pMod) = (inv2 : ZMod pMod) * (aval : ZMod pMod) := by
    intro pMod inv2 aval _ b0 hinv hp
    have h2m : (2 : ZMod pMod) * (((aval / 2 + if b0 then inv2 else 0) % pMod : Nat) : ZMod pMod) = (aval : ZMod pMod) := by
      rw [ZMod.natCast_mod, Nat.cast_add]
      cases b0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero]
        conv_rhs => rw [hp]
        rw [Bool.toNat_false, Nat.add_zero, Nat.cast_mul, Nat.cast_two]
      | true =>
        simp only [↓reduceIte, mul_add, hinv]
        conv_rhs => rw [hp]
        rw [Bool.toNat_true, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
    calc (((aval / 2 + if b0 then inv2 else 0) % pMod : Nat) : ZMod pMod)
        = 1 * (((aval / 2 + if b0 then inv2 else 0) % pMod : Nat) : ZMod pMod) := (one_mul _).symm
      _ = ((2 : ZMod pMod) * (inv2 : ZMod pMod)) * (((aval / 2 + if b0 then inv2 else 0) % pMod : Nat) : ZMod pMod) := by rw [hinv]
      _ = (inv2 : ZMod pMod) * ((2 : ZMod pMod) * (((aval / 2 + if b0 then inv2 else 0) % pMod : Nat) : ZMod pMod)) := by ring
      _ = (inv2 : ZMod pMod) * (aval : ZMod pMod) := by rw [h2m]
  rw [hadd5_val]
  exact haux ECDSAAdd.p secp256k1_inv2 (clVecVal a h) (h (a 0)) secp256k1_two_mul_inv2_fp hpar

attribute [local irreducible] clDiv2ModP

/-- MSB-first binary expansion of length `len` for `x % 2^len`. -/
def natToBitsMSB : Nat → Nat → List Bool
  | 0, _ => []
  | len + 1, x => natToBitsMSB len (x / 2) ++ [decide (x % 2 = 1)]

def bitsMSBVal : List Bool → Nat
  | [] => 0
  | b :: bs => bitsMSBVal bs + if b then 2 ^ bs.length else 0

theorem bitsMSBVal_append_singleton (bs : List Bool) (b : Bool) :
    bitsMSBVal (bs ++ [b]) = 2 * bitsMSBVal bs + b.toNat := by
  induction bs with
  | nil => cases b <;> rfl
  | cons a bs ih =>
    simp only [List.cons_append, bitsMSBVal, List.length_append, List.length_singleton, ih, pow_succ']
    cases a
    · simp
    · simp; omega

theorem bitsMSBVal_natToBitsMSB (len : Nat) :
    ∀ x : Nat, bitsMSBVal (natToBitsMSB len x) = x % 2 ^ len := by
  induction len with
  | zero => intro _; simp [natToBitsMSB, bitsMSBVal, Nat.mod_one]
  | succ len ih =>
    intro x
    rw [natToBitsMSB, bitsMSBVal_append_singleton, ih (x / 2), pow_succ']
    have hmod2 : (decide (x % 2 = 1)).toNat = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hmod2]
    have h1 := Nat.div_add_mod x 2
    have h2 := Nat.div_add_mod (x / 2) (2 ^ len)
    have hlt : 2 * ((x / 2) % 2 ^ len) + x % 2 < 2 * 2 ^ len := by
      have := Nat.mod_lt (x / 2) (Nat.two_pow_pos len)
      have := Nat.mod_lt x (by decide : 0 < 2); omega
    have hdiv : x = (2 * ((x / 2) % 2 ^ len) + x % 2) + (2 * 2 ^ len) * ((x / 2) / 2 ^ len) := by
      calc x = 2 * (x / 2) + x % 2 := h1.symm
        _ = 2 * (2 ^ len * ((x / 2) / 2 ^ len) + (x / 2) % 2 ^ len) + x % 2 := by rw [h2]
        _ = (2 * ((x / 2) % 2 ^ len) + x % 2) + (2 * 2 ^ len) * ((x / 2) / 2 ^ len) := by ring
    conv_rhs => rw [hdiv]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem natToBitsMSB_length (len x : Nat) : (natToBitsMSB len x).length = len := by
  induction len generalizing x with
  | zero => rfl
  | succ len ih => simp [natToBitsMSB, ih]

/-- Endpoint increment of `clMulBitsLoop`. -/
def mulBitsLen : List Bool → Nat
  | [] => 0
  | false :: bs => 3589 + mulBitsLen bs
  | true :: bs => 3589 + 3589 + mulBitsLen bs

theorem mulBitsLen_le (bs : List Bool) : mulBitsLen bs ≤ 7178 * bs.length := by
  induction bs with
  | nil => simp [mulBitsLen]
  | cons b bs ih => cases b <;> simp [mulBitsLen] <;> omega

/-- Classical double-and-add loop computing `(2^bs.length * acc + bitsMSBVal bs * a) % p` (`0` T-gates). -/
def clMulBitsLoop {n : Nat} (cl0 cl1 : Wire) :
    (bs : List Bool) → (s : Nat) → ClVec 256 s → ClVec 256 s → Straight n s (s + mulBitsLen bs)
  | [], s, _, _ => castStraight (by simp [mulBitsLen]) (clNopP s)
  | false :: bs, s, a, acc =>
    let p1 : Straight n s (s + 3589) := clAddModP cl0 cl1 s acc acc
    let p2 := clMulBitsLoop cl0 cl1 bs (s + 3589) (castVec (by omega) a) (clAddModPOut s)
    castStraight (by simp only [mulBitsLen]; omega) (p1.append p2)
  | true :: bs, s, a, acc =>
    let p1 : Straight n s (s + 3589) := clAddModP cl0 cl1 s acc acc
    let p2 : Straight n (s + 3589) (s + 3589 + 3589) := clAddModP cl0 cl1 (s + 3589) (clAddModPOut s) (castVec (by omega) a)
    let p3 := clMulBitsLoop cl0 cl1 bs (s + 3589 + 3589) (castVec (by omega) a) (clAddModPOut (s + 3589))
    castStraight (by simp only [mulBitsLen]; omega) ((p1.append p2).append p3)

def clMulBitsLoopOut : (bs : List Bool) → (s : Nat) → ClVec 256 s → ClVec 256 (s + mulBitsLen bs)
  | [], s, acc => fun i => Fin.cast (by simp [mulBitsLen]) (acc i)
  | false :: bs, s, _ => fun i => Fin.cast (by simp only [mulBitsLen]; omega) (clMulBitsLoopOut bs (s + 3589) (clAddModPOut s) i)
  | true :: bs, s, _ => fun i => Fin.cast (by simp only [mulBitsLen]; omega) (clMulBitsLoopOut bs (s + 3589 + 3589) (clAddModPOut (s + 3589)) i)

private theorem mod_mulBits_false (pMod : Nat) [NeZero pMod] (pw acc v a : Nat) :
    (pw * ((acc + acc) % pMod) + v * a) % pMod = (2 * pw * acc + v * a) % pMod := by
  have hfp : ((pw * ((acc + acc) % pMod) + v * a : Nat) : ZMod pMod) =
      ((2 * pw * acc + v * a : Nat) : ZMod pMod) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]; ring
  have hv := congrArg ZMod.val hfp
  simpa only [ZMod.val_natCast] using hv

private theorem mod_mulBits_true (pMod : Nat) [NeZero pMod] (pw acc v a : Nat) :
    (pw * (((acc + acc) % pMod + a) % pMod) + v * a) % pMod =
      (2 * pw * acc + (v + pw) * a) % pMod := by
  have hfp : ((pw * (((acc + acc) % pMod + a) % pMod) + v * a : Nat) : ZMod pMod) =
      ((2 * pw * acc + (v + pw) * a : Nat) : ZMod pMod) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]; ring
  have hv := congrArg ZMod.val hfp
  simpa only [ZMod.val_natCast] using hv

theorem clMulBitsLoop_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (bs : List Bool) :
    ∀ (s : Nat) (a acc : ClVec 256 s),
      ClSpec cl0 cl1 (clMulBitsLoop (n := n) cl0 cl1 bs s a acc) (fun h h' =>
        clVecVal a h < ECDSAAdd.p → clVecVal acc h < ECDSAAdd.p →
        clVecVal (clMulBitsLoopOut bs s acc) h' =
          (2 ^ bs.length * clVecVal acc h + bitsMSBVal bs * clVecVal a h) % ECDSAAdd.p) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  induction bs with
  | nil =>
    intro s a acc
    refine (ClSpec.castEnd (by simp [mulBitsLen]) (clNopP_spec cl0 cl1 s)).weaken ?_
    intro h h' hpres _ _ hacc
    have hcongr : clVecVal (clMulBitsLoopOut [] s acc) h' = clVecVal acc h := by
      have hc : clVecVal (clMulBitsLoopOut [] s acc) h' = clVecVal (castVec (show s ≤ s + mulBitsLen [] by simp [mulBitsLen]) acc) h' := by
        apply clVecVal_congr_end; intro i; rfl
      rw [hc, clVecVal_castVec _ acc h h' hpres]
    rw [hcongr]; simp [bitsMSBVal, Nat.mod_eq_of_lt hacc]
  | cons b bs ih =>
    cases b with
    | false =>
      intro s a acc
      refine (ClSpec.seqCast (by simp only [mulBitsLen]; omega)
        (clAddModP_spec (n := n) cl0 cl1 hne s acc acc)
        (ih (s + 3589) (castVec (by omega) a) (clAddModPOut s))).weaken ?_
      intro h h' _ ⟨h1, hp01, _, hadd1, hrest⟩ ha hacc
      have ha1 : clVecVal (castVec (show s ≤ s + 3589 by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hp01
      have hacc1 : clVecVal (clAddModPOut s) h1 = (clVecVal acc h + clVecVal acc h) % ECDSAAdd.p := hadd1 hacc hacc
      have hcongr : clVecVal (clMulBitsLoopOut (false :: bs) s acc) h' =
          clVecVal (clMulBitsLoopOut bs (s + 3589) (clAddModPOut s)) (fun j => h' (Fin.cast (by simp only [mulBitsLen]; omega) j)) := by
        apply clVecVal_congr_end; intro i; rfl
      rw [hcongr, hrest (by rw [ha1]; exact ha) (by rw [hacc1]; exact Nat.mod_lt _ p_pos), ha1, hacc1]
      simp only [List.length_cons, pow_succ', bitsMSBVal, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact mod_mulBits_false ECDSAAdd.p (2 ^ bs.length) (clVecVal acc h) (bitsMSBVal bs) (clVecVal a h)
    | true =>
      intro s a acc
      have hp12 := (clAddModP_spec (n := n) cl0 cl1 hne s acc acc).seq
        (clAddModP_spec (n := n) cl0 cl1 hne (s + 3589) (clAddModPOut s) (castVec (by omega) a))
      refine (ClSpec.seqCast (by simp only [mulBitsLen]; omega) hp12
        (ih (s + 3589 + 3589) (castVec (by omega) a) (clAddModPOut (s + 3589)))).weaken ?_
      intro h h' _ ⟨h2, hp02, _, ⟨h1, hp01, _, hadd1, hadd2⟩, hrest⟩ ha hacc
      have ha1 : clVecVal (castVec (show s ≤ s + 3589 by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hp01
      have ha2 : clVecVal (castVec (show s ≤ s + 3589 + 3589 by omega) a) h2 = clVecVal a h := clVecVal_castVec _ a h h2 hp02
      have hd1 : clVecVal (clAddModPOut s) h1 = (clVecVal acc h + clVecVal acc h) % ECDSAAdd.p := hadd1 hacc hacc
      have hd2 : clVecVal (clAddModPOut (s + 3589)) h2 = ((clVecVal acc h + clVecVal acc h) % ECDSAAdd.p + clVecVal a h) % ECDSAAdd.p := by
        rw [hadd2 (by rw [hd1]; exact Nat.mod_lt _ p_pos) (by rw [ha1]; exact ha), hd1, ha1]
      have hcongr : clVecVal (clMulBitsLoopOut (true :: bs) s acc) h' =
          clVecVal (clMulBitsLoopOut bs (s + 3589 + 3589) (clAddModPOut (s + 3589)))
            (fun j => h' (Fin.cast (by simp only [mulBitsLen]; omega) j)) := by
        apply clVecVal_congr_end; intro i; rfl
      rw [hcongr, hrest (by rw [ha2]; exact ha) (by rw [hd2]; exact Nat.mod_lt _ p_pos), ha2, hd2]
      simp only [List.length_cons, pow_succ', bitsMSBVal, ↓reduceIte]
      exact mod_mulBits_true ECDSAAdd.p (2 ^ bs.length) (clVecVal acc h) (bitsMSBVal bs) (clVecVal a h)

/-- Classical multiplication by a constant `K < 2^len` mod `p`: `(K * a) % p` (`0` T-gates). -/
def clMulConstModP {n : Nat} (cl0 cl1 : Wire) (len K s : Nat) (a : ClVec 256 s) :
    Straight n s (s + 256 + mulBitsLen (natToBitsMSB len K)) :=
  (clConstVecP cl0 256 s 0).append
    (clMulBitsLoop cl0 cl1 (natToBitsMSB len K) (s + 256) (castVec (by omega) a)
      (slotVec 256 s 0 1 (s + 256) (fun i => by omega)))

def clMulConstModPOut (len K s : Nat) : ClVec 256 (s + 256 + mulBitsLen (natToBitsMSB len K)) :=
  clMulBitsLoopOut (natToBitsMSB len K) (s + 256) (slotVec 256 s 0 1 (s + 256) (fun i => by omega))

theorem clMulConstModP_spec {n : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (len K s : Nat)
    (hK : K < 2 ^ len) (a : ClVec 256 s) :
    ClSpec cl0 cl1 (clMulConstModP (n := n) cl0 cl1 len K s a) (fun h h' =>
      clVecVal a h < ECDSAAdd.p →
      clVecVal (clMulConstModPOut len K s) h' = (K * clVecVal a h) % ECDSAAdd.p) := by
  refine ((clConstVecP_spec (n := n) cl0 cl1 256 s 0).seq
    (clMulBitsLoop_spec (n := n) cl0 cl1 hne (natToBitsMSB len K) (s + 256)
      (castVec (by omega) a) (slotVec 256 s 0 1 (s + 256) (fun i => by omega)))).weaken ?_
  intro h h' _ ⟨h1, hp01, _, hz1, hloop⟩ ha
  have ha1 : clVecVal (castVec (show s ≤ s + 256 by omega) a) h1 = clVecVal a h := clVecVal_castVec _ a h h1 hp01
  have hz1' : clVecVal (slotVec 256 s 0 1 (s + 256) (fun i => by omega)) h1 = 0 := by rw [hz1, Nat.zero_mod]
  rw [clMulConstModPOut, hloop (by rw [ha1]; exact ha) (by rw [hz1']; exact p_pos),
    hz1', Nat.mul_zero, Nat.zero_add, ha1, bitsMSBVal_natToBitsMSB, Nat.mod_eq_of_lt hK]

attribute [local irreducible] clMulBitsLoop clMulConstModP clMulConstModPOut
  clDiv2ModPOut clAddModPOut clAffineTablePEntry clMul2PowModPOut

private theorem clVecVal_fin_cast {m s1 s2 : Nat} (h1 h2 : s1 = s2) (v : ClVec m s1) (h : Fin s2 → Bool) :
    clVecVal (fun i => Fin.cast h1 (v i)) h = clVecVal v (fun j => h (Fin.cast h2 j)) := by
  cases h1; rfl

/-- Signed windowed modular addition/subtraction goodness predicate. -/
def GoodWindowedSigned (fk fw : Nat) (neg : Bool) (Tmp Y : Nat) : Prop :=
  if neg then cNat ≤ Y ∧ GoodWindowedAdd fk fw Tmp (2 ^ 256 - 1 - Y)
  else GoodWindowedAdd fk fw Tmp Y

instance (fk fw : Nat) (neg : Bool) (Tmp Y : Nat) : Decidable (GoodWindowedSigned fk fw neg Tmp Y) := by
  unfold GoodWindowedSigned; infer_instance

/-- Pure arithmetic soundness of `ctrlNotReg neg yReg ; winAddProg ; ctrlNotReg neg yReg` when `neg = true`. -/
theorem signed_sub_complement_exact {Tmp Y : Nat}
    (hTmp : Tmp < ECDSAAdd.p) (hY : Y < ECDSAAdd.p) (hYc : cNat ≤ Y)
    (hgap : (2 ^ 256 - 1 - Y) + Tmp < ECDSAAdd.p ∨ 2 ^ 256 ≤ (2 ^ 256 - 1 - Y) + Tmp) :
    2 ^ 256 - 1 - ((2 ^ 256 - 1 - Y) + Tmp) % ECDSAAdd.p = (Y + ECDSAAdd.p - Tmp) % ECDSAAdd.p := by
  have hp := p_add_cNat
  have hplt := p_lt_two256
  have hY'_lt : 2 ^ 256 - 1 - Y < ECDSAAdd.p := by omega
  rcases hgap with hlt | hge
  · have hm : ((2 ^ 256 - 1 - Y) + Tmp) % ECDSAAdd.p = (2 ^ 256 - 1 - Y) + Tmp := Nat.mod_eq_of_lt hlt
    rw [hm]
    have hsub_lt : Y - Tmp < ECDSAAdd.p := by omega
    have hmod_r : (Y + ECDSAAdd.p - Tmp) % ECDSAAdd.p = Y - Tmp := by
      have heq : Y + ECDSAAdd.p - Tmp = (Y - Tmp) + ECDSAAdd.p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    rw [hmod_r]; omega
  · have hsum_lt : (2 ^ 256 - 1 - Y) + Tmp < 2 * ECDSAAdd.p := by omega
    have hm : ((2 ^ 256 - 1 - Y) + Tmp) % ECDSAAdd.p = (2 ^ 256 - 1 - Y) + Tmp - ECDSAAdd.p := by
      have heq : (2 ^ 256 - 1 - Y) + Tmp = ((2 ^ 256 - 1 - Y) + Tmp - ECDSAAdd.p) + ECDSAAdd.p := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have hmod_r : (Y + ECDSAAdd.p - Tmp) % ECDSAAdd.p = Y + ECDSAAdd.p - Tmp := Nat.mod_eq_of_lt (by omega)
    rw [hmod_r]; omega

/-- Signed windowed modular add/sub (`0` extra Toffolis over `winAddProg`!):
    when `st neg = false`, maps `Y ↦ (Y + Tmp) % p`;
    when `st neg = true`, maps `Y ↦ (Y + p - Tmp) % p`! -/
def winAddSignedProg {n s : Nat} (q y : Wire) (fk fw : Nat) (neg : Wire)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    Straight n s (s + winAddMeas fk fw tmp yReg carry cout cin zpad) :=
  ((ctrlNotReg neg yReg).append (winAddProg q y fk fw tmp yReg carry cout cin zpad)).append
    (ctrlNotReg neg yReg)

theorem winAddSignedProg_wf {n s : Nat} (q y : Wire) (fk fw : Nat) (neg : Wire)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: neg :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup) :
    (winAddSignedProg (n := n) (s := s) q y fk fw neg tmp yReg carry cout cin zpad).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hneg_ny : neg ∉ yReg := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt neg
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  exact YBlindingQrom.straight_append_wf
    (YBlindingQrom.straight_append_wf (ctrlNotReg_wf neg yReg hneg_ny)
      (winAddProg_wf q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win))
    (ctrlNotReg_wf neg yReg hneg_ny)

theorem winAddSignedProg_tCount {n s : Nat} (q y : Wire) (fk fw : Nat) (neg : Wire)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((winAddSignedProg (n := n) (s := s) q y fk fw neg tmp yReg carry cout cin zpad).instantiate read h).tCount ≤
      4 * (256 + (fw - 1) + fk) := by
  unfold winAddSignedProg
  have h1 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 (4 * (256 + (fw - 1) + fk))
    (le_of_eq (ctrlNotReg_tCount neg yReg read h))
    (fun h1 => winAddProg_tCount q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h1)
  exact (YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 h1
    (fun h2 => le_of_eq (ctrlNotReg_tCount neg yReg read h2))).trans (by omega)

theorem winAddSignedProg_slots {n s : Nat} (q y : Wire) (fk fw : Nat) (neg : Wire)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) :
    (winAddSignedProg (n := n) (s := s) q y fk fw neg tmp yReg carry cout cin zpad).gateSlots ≤
      512 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk) := by
  unfold winAddSignedProg
  rw [straight_append_gateSlots, straight_append_gateSlots, ctrlNotReg_slots, ctrlNotReg_slots, hy]
  have hw := winAddProg_slots (n := n) (s := s) q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
  omega

theorem winAddSignedProg_removed {n s : Nat} (q y : Wire) (fk fw : Nat) (neg : Wire)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    removed 21 (winAddSignedProg (n := n) (s := s) q y fk fw neg tmp yReg carry cout cin zpad) = 0 := by
  unfold winAddSignedProg
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    ctrlNotReg_removed, winAddProg_removed, ctrlNotReg_removed]

theorem winAddSignedProg_wires {n s : Nat} (q y : Wire) (fk fw : Nat) (neg : Wire)
    (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S) (hneg : neg ∈ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires (winAddSignedProg (n := n) (s := s) q y fk fw neg tmp yReg carry cout cin zpad) ⊆ S := by
  have hyRegS : yReg ⊆ S := fun u hu => hsub (by simp [hu])
  intro u hu
  unfold winAddSignedProg at hu
  rw [straightWires_append, straightWires_append, List.mem_append, List.mem_append] at hu
  rcases hu with (hu | hu) | hu
  · have hm := ctrlNotReg_wires neg yReg hu; rcases List.mem_cons.mp hm with rfl | hm; exact hneg; exact hyRegS hm
  · exact winAddProg_wires q y fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
  · have hm := ctrlNotReg_wires neg yReg hu; rcases List.mem_cons.mp hm with rfl | hm; exact hneg; exact hyRegS hm

theorem winAddSignedProg_sim {n s : Nat} (q y : Wire) (fk fw : Nat) (neg : Wire)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: neg :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (winAddSignedProg (n := n) (s := s) q y fk fw neg tmp yReg carry cout cin zpad) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedSigned fk fw (st neg) (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        let newY := if st neg then (ECDSAAdd.regValue yReg st + ECDSAAdd.p - ECDSAAdd.regValue tmp st) % ECDSAAdd.p
                    else (ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p
        setRegVal yReg newY st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_y : ∀ u ∈ q :: y :: neg :: cout :: cin :: zpad :: (tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hy_ne_neg : y ≠ neg := fun e => by
    subst e; have := hcnt y; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hy_not_y : y ∉ yReg := hnot_y y (by simp)
  have hneg_ny : neg ∉ yReg := hnot_y neg (by simp)
  have htmp_same : ∀ (b : Bool) (st : BasisState), ECDSAAdd.regValue tmp (flipWires b yReg st) = ECDSAAdd.regValue tmp st :=
    fun b st => ECDSAAdd.Arithmetic.regValue_congr tmp _ _ (fun u hu => flipWires_outside b yReg st u (hnot_y u (by simp [hu])))
  have h12 : CatHistSim y read
      ((ctrlNotReg (n := n) (s := s) neg yReg).append (winAddProg q y fk fw tmp yReg carry cout cin zpad)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedSigned fk fw (st neg) (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        let y' := if st neg then 2 ^ 256 - 1 - ECDSAAdd.regValue yReg st else ECDSAAdd.regValue yReg st
        setRegVal yReg ((y' + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) (flipWires (st neg) yReg st))
      (fun _ _ => false) := by
    refine CatHistSim.seq (ctrlNotReg_sim y neg yReg hy_ne_neg hy_not_y hneg_ny read h)
      (fun h1 _ _ => winAddProg_sim q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h1)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ ⟨hq0, hy0, hco, hci, hzp, hca, htlt, hylt, hgs⟩ => by
        refine ⟨(flipWires_outside _ yReg st q (hnot_y q (by simp))).trans hq0,
          (flipWires_outside _ yReg st y hy_not_y).trans hy0,
          (flipWires_outside _ yReg st cout (hnot_y cout (by simp))).trans hco,
          (flipWires_outside _ yReg st cin (hnot_y cin (by simp))).trans hci,
          (flipWires_outside _ yReg st zpad (hnot_y zpad (by simp))).trans hzp,
          fun w hw => (flipWires_outside _ yReg st w (hnot_y w (by simp [hw]))).trans (hca w hw),
          by rw [htmp_same]; exact htlt, ?_, ?_⟩
        · cases hn : st neg with
          | false => rw [flipWires_false]; exact hylt
          | true =>
            rw [regValue_flipWires_true yReg hy_nd, hy]
            simp only [GoodWindowedSigned, hn, ↓reduceIte] at hgs
            have hp := p_add_cNat; omega
        · cases hn : st neg with
          | false =>
            rw [flipWires_false]
            simpa only [GoodWindowedSigned, hn, Bool.false_eq_true, ↓reduceIte] using hgs
          | true =>
            rw [regValue_flipWires_true yReg hy_nd, hy, htmp_same]
            simp only [GoodWindowedSigned, hn, ↓reduceIte] at hgs
            exact hgs.2)
      (fun _ _ st _ _ _ _ _ => by
        rw [htmp_same]
        refine ⟨?_, rfl⟩
        cases hn : st neg with
        | false => simp [flipWires_false]
        | true => simp [regValue_flipWires_true yReg hy_nd, hy])
  unfold winAddSignedProg
  refine CatHistSim.seq h12 (fun h2 _ _ => ctrlNotReg_sim y neg yReg hy_ne_neg hy_not_y hneg_ny read h2)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ st _ _ _ _ ⟨_, _, _, _, _, _, htlt, hylt, hgs⟩ => by
      let y' := if st neg then 2 ^ 256 - 1 - ECDSAAdd.regValue yReg st else ECDSAAdd.regValue yReg st
      have hneg_same : (setRegVal yReg ((y' + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) (flipWires (st neg) yReg st)) neg = st neg := by
        rw [setRegVal_outside yReg _ _ neg hneg_ny, flipWires_outside _ yReg st neg hneg_ny]
      change flipWires ((setRegVal yReg ((y' + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) (flipWires (st neg) yReg st)) neg) yReg
          (setRegVal yReg ((y' + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) (flipWires (st neg) yReg st)) = _ ∧ _
      rw [hneg_same]
      refine ⟨?_, rfl⟩
      dsimp only [y']
      cases hn : st neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, flipWires_false]
      | true =>
        simp only [↓reduceIte]
        have hlt256 : ((2 ^ 256 - 1 - ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p) < 2 ^ yReg.length := by
          rw [hy]; exact (Nat.mod_lt _ p_pos).trans p_lt_two256
        rw [setRegVal_flipWires_true yReg hy_nd _ hlt256, hy]
        simp only [GoodWindowedSigned, hn, ↓reduceIte] at hgs
        rw [signed_sub_complement_exact htlt hylt hgs.1 hgs.2.1]
        apply setRegVal_eq_of_regValue yReg hy_nd
        · rw [setRegVal_regValue yReg hy_nd, setRegVal_regValue yReg hy_nd]
        · intro u hu
          rw [setRegVal_outside yReg _ _ u hu, flipWires_outside true yReg st u hu, setRegVal_outside yReg _ st u hu])

attribute [local irreducible] winAddSignedProg

/-- Universal linear-coupled bad-cardinality bound for `GoodWindowedSigned` over a SINGLE coin `k : Fp`
    (ZERO `k0` coin!): even though `Tmp(k)` and `Y_in(k)` BOTH depend linearly on `k`, as long as
    `M_in ≠ 0` and `M_out ≠ 0` in `Fp`, at most `2 * cNat + cNat * 2^(256 - fw) + 2^(256 - fk)` values
    of `k : Fp` fail! -/
private theorem zmod_lin_add_val (pMod : Nat) [NeZero pMod] (M_in M_out Y_off k : ZMod pMod) :
    ((M_in * k + Y_off).val + ((M_out - M_in) * k).val) % pMod = (M_out * k + Y_off).val := by
  have hfp : (((M_in * k + Y_off).val + ((M_out - M_in) * k).val : Nat) : ZMod pMod) = M_out * k + Y_off := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  have hv := congrArg ZMod.val hfp
  simpa only [ZMod.val_natCast] using hv

private theorem zmod_lin_sub_val (pMod : Nat) [NeZero pMod] (M_in M_out Y_off k : ZMod pMod) :
    ((M_in * k + Y_off).val + pMod - ((M_in - M_out) * k).val) % pMod = (M_out * k + Y_off).val := by
  have hlt := ZMod.val_lt ((M_in - M_out) * k)
  have hfp : (((M_in * k + Y_off).val + pMod - ((M_in - M_out) * k).val : Nat) : ZMod pMod) = M_out * k + Y_off := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_self]; ring
  have hv := congrArg ZMod.val hfp
  simpa only [ZMod.val_natCast] using hv

theorem windowedSigned_linear_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (neg : Bool) (M_in M_out Y_off : ECDSAAdd.Fp)
    (hMin : M_in ≠ 0) (hMout : M_out ≠ 0) :
    (Finset.univ.filter (fun k : ECDSAAdd.Fp =>
      let yIn := (M_in * k + Y_off).val
      let tmp := (if neg then (M_in - M_out) * k else (M_out - M_in) * k).val
      ¬ GoodWindowedSigned fk fw neg tmp yIn)).card ≤
      2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk) := by
  classical
  have hp := p_add_cNat
  have hplt := p_lt_two256
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  have haff_inj : ∀ (M : ECDSAAdd.Fp), M ≠ 0 → Function.Injective (fun k : ECDSAAdd.Fp => M * k + Y_off) := by
    intro M hM a b heq
    exact mul_left_cancel₀ hM (add_right_cancel heq)
  have hcard_lt : ∀ (M : ECDSAAdd.Fp) (hM : M ≠ 0) (B : Nat),
      (Finset.univ.filter (fun k : ECDSAAdd.Fp => (M * k + Y_off).val < B)).card ≤ B := by
    intro M hM B
    by_cases hB : B = 0
    · subst hB
      have hempty : Finset.univ.filter (fun k : ECDSAAdd.Fp => (M * k + Y_off).val < 0) = ∅ := by ext k; simp
      rw [hempty, Finset.card_empty]
    · let g : ECDSAAdd.Fp → Fin B := fun k =>
        if h : (M * k + Y_off).val < B then ⟨(M * k + Y_off).val, h⟩ else ⟨0, by omega⟩
      have hinj : Set.InjOn g (Finset.univ.filter (fun k : ECDSAAdd.Fp => (M * k + Y_off).val < B) : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [g, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
        exact haff_inj M hM ((ZMod.val_injective ECDSAAdd.p) heq)
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  have hcard_top : ∀ (M : ECDSAAdd.Fp) (hM : M ≠ 0) (B : Nat),
      (Finset.univ.filter (fun k : ECDSAAdd.Fp => ECDSAAdd.p < (M * k + Y_off).val + B)).card ≤ B := by
    intro M hM B
    by_cases hB : B = 0
    · subst hB
      have hempty : Finset.univ.filter (fun k : ECDSAAdd.Fp => ECDSAAdd.p < (M * k + Y_off).val + 0) = ∅ := by
        ext k; simp; have := ZMod.val_lt (M * k + Y_off); omega
      rw [hempty, Finset.card_empty]
    · let g : ECDSAAdd.Fp → Fin B := fun k =>
        if h : ECDSAAdd.p < (M * k + Y_off).val + B then ⟨(M * k + Y_off).val + B - ECDSAAdd.p - 1, by
          have := ZMod.val_lt (M * k + Y_off); omega⟩
        else ⟨0, by omega⟩
      have hinj : Set.InjOn g (Finset.univ.filter (fun k : ECDSAAdd.Fp => ECDSAAdd.p < (M * k + Y_off).val + B) : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        dsimp only [g] at heq
        rw [dif_pos ha, dif_pos hb] at heq
        simp only [Fin.mk.injEq] at heq
        have ha_lt := ZMod.val_lt (M * a + Y_off)
        have hb_lt := ZMod.val_lt (M * b + Y_off)
        have hveq : (M * a + Y_off).val = (M * b + Y_off).val := by omega
        exact haff_inj M hM (ZMod.val_injective ECDSAAdd.p hveq)
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  have hcard_mod_lo : ∀ (M : ECDSAAdd.Fp) (hM : M ≠ 0),
      (Finset.univ.filter (fun k : ECDSAAdd.Fp => (M * k + Y_off).val % 2 ^ fw < cNat)).card ≤ cNat * 2 ^ (256 - fw) := by
    intro M hM
    have hpow_mul : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < cNat * 2 ^ (256 - fw) := Nat.mul_pos (by unfold cNat; decide) (Nat.two_pow_pos _)
    let g : ECDSAAdd.Fp → Fin (cNat * 2 ^ (256 - fw)) := fun k =>
      if h : (M * k + Y_off).val % 2 ^ fw < cNat then
        ⟨((M * k + Y_off).val / 2 ^ fw) * cNat + (M * k + Y_off).val % 2 ^ fw, by
          have hq : (M * k + Y_off).val / 2 ^ fw < 2 ^ (256 - fw) := by
            have hlt256 : (M * k + Y_off).val < 2 ^ fw * 2 ^ (256 - fw) := hpow_mul.symm ▸ (ZMod.val_lt _).trans hplt
            exact Nat.div_lt_of_lt_mul hlt256
          have hmul : ((M * k + Y_off).val / 2 ^ fw + 1) * cNat ≤ 2 ^ (256 - fw) * cNat :=
            Nat.mul_le_mul_right cNat hq
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (256 - fw)) cNat] at hmul; omega⟩
      else ⟨0, hpos⟩
    have hinj : Set.InjOn g (Finset.univ.filter (fun k : ECDSAAdd.Fp => (M * k + Y_off).val % 2 ^ fw < cNat) : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [g, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      have hrem : (M * a + Y_off).val % 2 ^ fw = (M * b + Y_off).val % 2 ^ fw := by
        have h1 := congrArg (· % cNat) heq
        dsimp only at h1
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
        exact h1
      have hquot : (M * a + Y_off).val / 2 ^ fw = (M * b + Y_off).val / 2 ^ fw := by
        have hcpos : 0 < cNat := by unfold cNat; decide
        have hmul : ((M * a + Y_off).val / 2 ^ fw) * cNat = ((M * b + Y_off).val / 2 ^ fw) * cNat := by omega
        exact Nat.eq_of_mul_eq_mul_right hcpos hmul
      have hda := Nat.div_add_mod (M * a + Y_off).val (2 ^ fw)
      have hdb := Nat.div_add_mod (M * b + Y_off).val (2 ^ fw)
      exact haff_inj M hM ((ZMod.val_injective ECDSAAdd.p) (by rw [← hda, ← hdb, hquot, hrem]))
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  have hcard_mod_hi : ∀ (M : ECDSAAdd.Fp) (hM : M ≠ 0),
      (Finset.univ.filter (fun k : ECDSAAdd.Fp => 2 ^ fw ≤ (M * k + Y_off).val % 2 ^ fw + cNat)).card ≤ cNat * 2 ^ (256 - fw) := by
    intro M hM
    have hpow_mul : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < cNat * 2 ^ (256 - fw) := Nat.mul_pos (by unfold cNat; decide) (Nat.two_pow_pos _)
    let g : ECDSAAdd.Fp → Fin (cNat * 2 ^ (256 - fw)) := fun k =>
      if h : 2 ^ fw ≤ (M * k + Y_off).val % 2 ^ fw + cNat then
        ⟨((M * k + Y_off).val / 2 ^ fw) * cNat + (2 ^ fw - 1 - (M * k + Y_off).val % 2 ^ fw), by
          have hr_lt : (M * k + Y_off).val % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
          have hr_inv : 2 ^ fw - 1 - (M * k + Y_off).val % 2 ^ fw < cNat := by omega
          have hq : (M * k + Y_off).val / 2 ^ fw < 2 ^ (256 - fw) := by
            have hlt256 : (M * k + Y_off).val < 2 ^ fw * 2 ^ (256 - fw) := hpow_mul.symm ▸ (ZMod.val_lt _).trans hplt
            exact Nat.div_lt_of_lt_mul hlt256
          have hmul : ((M * k + Y_off).val / 2 ^ fw + 1) * cNat ≤ 2 ^ (256 - fw) * cNat :=
            Nat.mul_le_mul_right cNat hq
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (256 - fw)) cNat] at hmul; omega⟩
      else ⟨0, hpos⟩
    have hinj : Set.InjOn g (Finset.univ.filter (fun k : ECDSAAdd.Fp => 2 ^ fw ≤ (M * k + Y_off).val % 2 ^ fw + cNat) : Set ECDSAAdd.Fp) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      simp only [g, ha, hb, ↓reduceDIte, Fin.mk.injEq] at heq
      have hra : (M * a + Y_off).val % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
      have hrb : (M * b + Y_off).val % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
      have hrem_inv : 2 ^ fw - 1 - (M * a + Y_off).val % 2 ^ fw = 2 ^ fw - 1 - (M * b + Y_off).val % 2 ^ fw := by
        have h1 := congrArg (· % cNat) heq
        dsimp only at h1
        have h1a : 2 ^ fw - 1 - (M * a + Y_off).val % 2 ^ fw < cNat := by omega
        have h1b : 2 ^ fw - 1 - (M * b + Y_off).val % 2 ^ fw < cNat := by omega
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1b] at h1
        exact h1
      have hrem : (M * a + Y_off).val % 2 ^ fw = (M * b + Y_off).val % 2 ^ fw := by omega
      have hquot : (M * a + Y_off).val / 2 ^ fw = (M * b + Y_off).val / 2 ^ fw := by
        have hcpos : 0 < cNat := by unfold cNat; decide
        have hmul : ((M * a + Y_off).val / 2 ^ fw) * cNat = ((M * b + Y_off).val / 2 ^ fw) * cNat := by omega
        exact Nat.eq_of_mul_eq_mul_right hcpos hmul
      have hda := Nat.div_add_mod (M * a + Y_off).val (2 ^ fw)
      have hdb := Nat.div_add_mod (M * b + Y_off).val (2 ^ fw)
      exact haff_inj M hM ((ZMod.val_injective ECDSAAdd.p) (by rw [← hda, ← hdb, hquot, hrem]))
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
  cases neg with
  | false =>
    let S1 := Finset.univ.filter (fun k : ECDSAAdd.Fp => (M_out * k + Y_off).val < cNat)
    let S2 := Finset.univ.filter (fun k : ECDSAAdd.Fp => (M_out * k + Y_off).val % 2 ^ fw < cNat)
    let S3 := Finset.univ.filter (fun k : ECDSAAdd.Fp => ECDSAAdd.p < (M_in * k + Y_off).val + 2 ^ (256 - fk))
    have hsub : Finset.univ.filter (fun k : ECDSAAdd.Fp =>
        ¬ GoodWindowedSigned fk fw false (((M_out - M_in) * k).val) ((M_in * k + Y_off).val)) ⊆ (S1 ∪ S2) ∪ S3 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWindowedSigned, Bool.false_eq_true, ↓reduceIte,
        GoodWindowedAdd, Finset.mem_union, S1, S2, S3] at hk ⊢
      have hsum_mod : ((M_in * k + Y_off).val + ((M_out - M_in) * k).val) % ECDSAAdd.p = (M_out * k + Y_off).val :=
        zmod_lin_add_val ECDSAAdd.p M_in M_out Y_off k
      by_contra hnot
      push_neg at hnot
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
      apply hk
      refine ⟨?_, by rw [hsum_mod]; exact h2, h3⟩
      by_contra hgap
      push_neg at hgap
      have hmod_sub : ((M_in * k + Y_off).val + ((M_out - M_in) * k).val) % ECDSAAdd.p =
          ((M_in * k + Y_off).val + ((M_out - M_in) * k).val) - ECDSAAdd.p := by
        have h1lt := ZMod.val_lt (M_in * k + Y_off)
        have h2lt := ZMod.val_lt ((M_out - M_in) * k)
        have heq : (M_in * k + Y_off).val + ((M_out - M_in) * k).val =
            ((M_in * k + Y_off).val + ((M_out - M_in) * k).val - ECDSAAdd.p) + ECDSAAdd.p := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_sub] at hsum_mod; omega
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (hcard_lt M_out hMout cNat) (hcard_mod_lo M_out hMout)))
        (hcard_top M_in hMin (2 ^ (256 - fk)))))
    exact hcard.trans (by omega)
  | true =>
    let S1 := Finset.univ.filter (fun k : ECDSAAdd.Fp => (M_in * k + Y_off).val < cNat + 2 ^ (256 - fk))
    let S2 := Finset.univ.filter (fun k : ECDSAAdd.Fp => (M_out * k + Y_off).val < cNat)
    let S3 := Finset.univ.filter (fun k : ECDSAAdd.Fp => 2 ^ fw ≤ (M_out * k + Y_off).val % 2 ^ fw + cNat)
    have hsub : Finset.univ.filter (fun k : ECDSAAdd.Fp =>
        ¬ GoodWindowedSigned fk fw true (((M_in - M_out) * k).val) ((M_in * k + Y_off).val)) ⊆ (S1 ∪ S2) ∪ S3 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWindowedSigned, ↓reduceIte,
        GoodWindowedAdd, Finset.mem_union, S1, S2, S3] at hk ⊢
      have hyIn_lt : (M_in * k + Y_off).val < ECDSAAdd.p := ZMod.val_lt _
      have htmp_lt : ((M_in - M_out) * k).val < ECDSAAdd.p := ZMod.val_lt _
      have hyOut_lt : (M_out * k + Y_off).val < ECDSAAdd.p := ZMod.val_lt _
      have hsub_mod : ((M_in * k + Y_off).val + ECDSAAdd.p - ((M_in - M_out) * k).val) % ECDSAAdd.p =
          (M_out * k + Y_off).val :=
        zmod_lin_sub_val ECDSAAdd.p M_in M_out Y_off k
      by_contra hnot
      push_neg at hnot
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
      have hpow_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos _
      have hYc : cNat ≤ (M_in * k + Y_off).val := by omega
      have hgap : 2 ^ 256 - 1 - (M_in * k + Y_off).val + ((M_in - M_out) * k).val < ECDSAAdd.p ∨
          2 ^ 256 ≤ 2 ^ 256 - 1 - (M_in * k + Y_off).val + ((M_in - M_out) * k).val := by
        by_contra hbad
        push_neg at hbad
        have hdiff_lt : (M_in * k + Y_off).val - ((M_in - M_out) * k).val < cNat := by omega
        have hge_tmp : ((M_in - M_out) * k).val ≤ (M_in * k + Y_off).val := by omega
        have heq_sub : ((M_in * k + Y_off).val + ECDSAAdd.p - ((M_in - M_out) * k).val) % ECDSAAdd.p =
            (M_in * k + Y_off).val - ((M_in - M_out) * k).val := by
          have heq : (M_in * k + Y_off).val + ECDSAAdd.p - ((M_in - M_out) * k).val =
              ((M_in * k + Y_off).val - ((M_in - M_out) * k).val) + ECDSAAdd.p := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [heq_sub] at hsub_mod; omega
      have hcompl := signed_sub_complement_exact htmp_lt hyIn_lt hYc hgap
      rw [hsub_mod] at hcompl
      have hmod_val : ((2 ^ 256 - 1 - (M_in * k + Y_off).val + ((M_in - M_out) * k).val) % ECDSAAdd.p) =
          2 ^ 256 - 1 - (M_out * k + Y_off).val := by
        have hlt256 : ((2 ^ 256 - 1 - (M_in * k + Y_off).val + ((M_in - M_out) * k).val) % ECDSAAdd.p) < 2 ^ 256 :=
          (Nat.mod_lt _ p_pos).trans hplt
        omega
      have hmod_fw : (2 ^ 256 - 1 - (M_out * k + Y_off).val) % 2 ^ fw =
          2 ^ fw - 1 - (M_out * k + Y_off).val % 2 ^ fw := by
        have hpow_mul : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
        have hq : (M_out * k + Y_off).val / 2 ^ fw < 2 ^ (256 - fw) := by
          have hlt256 : (M_out * k + Y_off).val < 2 ^ fw * 2 ^ (256 - fw) := hpow_mul.symm ▸ hyOut_lt.trans hplt
          exact Nat.div_lt_of_lt_mul hlt256
        have hr : (M_out * k + Y_off).val % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
        have hdm := Nat.div_add_mod (M_out * k + Y_off).val (2 ^ fw)
        have hdecomp : 2 ^ 256 - 1 - (M_out * k + Y_off).val =
            (2 ^ fw - 1 - (M_out * k + Y_off).val % 2 ^ fw) +
              2 ^ fw * (2 ^ (256 - fw) - 1 - (M_out * k + Y_off).val / 2 ^ fw) := by
          have hmul1 : 2 ^ fw * (2 ^ (256 - fw) - 1 - (M_out * k + Y_off).val / 2 ^ fw) +
              2 ^ fw * ((M_out * k + Y_off).val / 2 ^ fw) + 2 ^ fw = 2 ^ fw * 2 ^ (256 - fw) := by
            have h1 : 2 ^ (256 - fw) - 1 - (M_out * k + Y_off).val / 2 ^ fw + ((M_out * k + Y_off).val / 2 ^ fw) + 1 =
                2 ^ (256 - fw) := by omega
            calc 2 ^ fw * (2 ^ (256 - fw) - 1 - (M_out * k + Y_off).val / 2 ^ fw) +
                  2 ^ fw * ((M_out * k + Y_off).val / 2 ^ fw) + 2 ^ fw
                = 2 ^ fw * (2 ^ (256 - fw) - 1 - (M_out * k + Y_off).val / 2 ^ fw +
                  ((M_out * k + Y_off).val / 2 ^ fw) + 1) := by ring
              _ = 2 ^ fw * 2 ^ (256 - fw) := by rw [h1]
          omega
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      apply hk
      refine ⟨hYc, hgap, ?_, by omega⟩
      rw [hmod_val, hmod_fw]; omega
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (hcard_lt M_in hMin (cNat + 2 ^ (256 - fk))) (hcard_lt M_out hMout cNat)))
        (hcard_mod_hi M_out hMout)))
    exact hcard.trans (by omega)

/-! ## Section B.3. Zero-`K0` Signed Booth-7 Y-Blinding (`yBlindDivPreV3` & `yBlindMulPostV3`) -/

/-- A signed Booth chunk with sign wire `neg` (MSB) and `w = rest.length + 1` MSB-first address wires `a :: rest`. -/
structure SignedChunk where
  neg : Wire
  a : Wire
  rest : List Wire

/-- Unsigned integer value of a `(ch.rest.length + 2)`-bit signed chunk on basis state `st`. -/
def SignedChunk.uVal (ch : SignedChunk) (st : BasisState) : Nat :=
  msbVal (ch.neg :: ch.a :: ch.rest) st

theorem SignedChunk.uVal_eq (ch : SignedChunk) (st : BasisState) :
    ch.uVal st = (if st ch.neg then 2 ^ (ch.rest.length + 1) else 0) + msbVal (ch.a :: ch.rest) st := rfl

theorem SignedChunk.uVal_lt (ch : SignedChunk) (st : BasisState) :
    ch.uVal st < 2 ^ (ch.rest.length + 2) := by
  simpa [SignedChunk.uVal] using msbVal_lt (ch.neg :: ch.a :: ch.rest) st

/-- Split an LSB-first wire register `xs` into up to `fuel` signed chunks of width `w` (`w ≥ 2`). -/
def splitSignedW (w : Nat) : Nat → List Wire → List SignedChunk
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, xs =>
    match (xs.take w).reverse with
    | neg :: a :: rest => ⟨neg, a, rest⟩ :: splitSignedW w fuel (xs.drop w)
    | _ => []

/-- `36 × 7 + 1 × 4 = 37` signed chunks covering a 256-bit register `xReg`. -/
def splitSigned7_4 (x : List Wire) : List SignedChunk := splitSignedW 7 37 x

/-- `35 × 7 = 245` signed chunks covering `xReg[6..250]` (for `yBlindMulPostV3`). -/
def splitSigned7_35 (x : List Wire) : List SignedChunk := splitSignedW 7 35 x

/-- Unsigned value reconstructed from a list of `SignedChunk`s (LSB-first). -/
def signedChunksVal : List SignedChunk → BasisState → Nat
  | [], _ => 0
  | ch :: cs, st => ch.uVal st + 2 ^ (ch.rest.length + 2) * signedChunksVal cs st

/-- Total bit width covered by a list of `SignedChunk`s. -/
def signedChunksBits : List SignedChunk → Nat
  | [] => 0
  | ch :: cs => (ch.rest.length + 2) + signedChunksBits cs

theorem splitSignedW_props (w : Nat) (hw : 2 ≤ w) :
    ∀ (fuel : Nat) (xs : List Wire),
      xs.length ≤ fuel * w →
      (∀ k, k < xs.length → xs.length - k = 1 → False) → True := fun _ _ _ _ => trivial

theorem splitSignedW_chunksVal (w : Nat) (hw : 2 ≤ w) :
    ∀ (fuel : Nat) (xs : List Wire) (st : BasisState),
      xs.length ≤ fuel * w →
      (xs.length = 0 ∨ 2 ≤ xs.length % w ∨ xs.length % w = 0) →
      signedChunksVal (splitSignedW w fuel xs) st = ECDSAAdd.regValue xs st ∧
      signedChunksBits (splitSignedW w fuel xs) = xs.length := by
  intro fuel; induction fuel with
  | zero =>
    intro xs st hle _
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp [splitSignedW, signedChunksVal, signedChunksBits, ECDSAAdd.regValue]
  | succ f ih =>
    intro xs st hle hrem
    cases xs with
    | nil => simp [splitSignedW, signedChunksVal, signedChunksBits, ECDSAAdd.regValue]
    | cons x0 xs' =>
      have hlen_ge2 : 2 ≤ ((x0 :: xs').take w).length := by
        simp only [List.length_take, List.length_cons]
        by_cases hfull : w ≤ xs'.length + 1
        · omega
        · have hmod : (xs'.length + 1) % w = xs'.length + 1 := Nat.mod_eq_of_lt (by omega)
          rcases hrem with h0 | h2 | h0
          · simp at h0
          · simp only [List.length_cons, hmod] at h2; omega
          · simp only [List.length_cons, hmod] at h0; omega
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil =>
        have := congrArg List.length hrev; rw [List.length_reverse] at this; simp only [List.length_nil] at this; omega
      | cons neg tl =>
        cases tl with
        | nil =>
          have := congrArg List.length hrev; rw [List.length_reverse] at this; simp only [List.length_cons, List.length_nil] at this; omega
        | cons a rest =>
          simp only [splitSignedW, hrev, signedChunksVal, signedChunksBits]
          have hlen_ch : rest.length + 2 = ((x0 :: xs').take w).length := by
            have := congrArg List.length hrev
            simp only [List.length_reverse, List.length_cons] at this; omega
          have hmsb : SignedChunk.uVal ⟨neg, a, rest⟩ st = ECDSAAdd.regValue ((x0 :: xs').take w) st := by
            rw [SignedChunk.uVal, ← hrev, msbVal_reverse_eq_regValue]
          by_cases hfull : w ≤ (x0 :: xs').length
          · have htk_len : ((x0 :: xs').take w).length = w := by simp only [List.length_take]; omega
            have hdrop_len : ((x0 :: xs').drop w).length ≤ f * w := by
              simp only [List.length_drop, Nat.succ_mul] at hle ⊢; omega
            have hdrop_rem : ((x0 :: xs').drop w).length = 0 ∨ 2 ≤ ((x0 :: xs').drop w).length % w ∨ ((x0 :: xs').drop w).length % w = 0 := by
              simp only [List.length_drop]
              have hmod_sub : ((x0 :: xs').length - w) % w = (x0 :: xs').length % w := by
                have heq : (x0 :: xs').length = ((x0 :: xs').length - w) + w := by omega
                conv_rhs => rw [heq, Nat.add_mod_right]
              rw [hmod_sub]
              rcases hrem with h0 | h2 | h0
              · omega
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr h0)
            obtain ⟨hv_rec, hb_rec⟩ := ih ((x0 :: xs').drop w) st hdrop_len hdrop_rem
            rw [hv_rec, hb_rec, hmsb, hlen_ch, htk_len]
            have htd := regValue_take_drop (x0 :: xs') w st hfull
            rw [htd.1, htd.2]
            have hd := Nat.div_add_mod (ECDSAAdd.regValue (x0 :: xs') st) (2 ^ w)
            refine ⟨by omega, by simp only [List.length_drop]; omega⟩
          · have hdrop_nil : (x0 :: xs').drop w = [] := List.drop_eq_nil_of_le (by omega)
            have htk_all : (x0 :: xs').take w = x0 :: xs' := List.take_of_length_le (by omega)
            rw [hdrop_nil, hmsb, hlen_ch, htk_all]
            cases f <;> simp [splitSignedW, signedChunksVal, signedChunksBits]

theorem splitSignedW_length_le (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire), (splitSignedW w fuel xs).length ≤ fuel := by
  intro fuel; induction fuel with
  | zero => intro _; simp [splitSignedW]
  | succ f ih =>
    intro xs; cases xs with
    | nil => simp [splitSignedW]
    | cons x0 xs' =>
      simp only [splitSignedW]
      cases ((x0 :: xs').take w).reverse with
      | nil => simp
      | cons neg tl =>
        cases tl with
        | nil => simp
        | cons a rest => simp only [List.length_cons]; have := ih ((x0 :: xs').drop w); omega

theorem splitSignedW_chunk_props (w : Nat) :
    ∀ (fuel : Nat) (xs : List Wire) (ch : SignedChunk),
      ch ∈ splitSignedW w fuel xs →
      ch.rest.length + 2 ≤ w ∧ ∀ u, (ch.neg :: ch.a :: ch.rest).count u ≤ xs.count u := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; simp [splitSignedW] at h
  | succ f ih =>
    intro xs ch hch
    cases xs with
    | nil => simp [splitSignedW] at hch
    | cons x0 xs' =>
      simp only [splitSignedW] at hch
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => rw [hrev] at hch; simp at hch
      | cons neg tl =>
        cases tl with
        | nil => rw [hrev] at hch; simp at hch
        | cons a rest =>
          rw [hrev] at hch
          rcases List.mem_cons.mp hch with rfl | htl
          · constructor
            · have hlen := congrArg List.length hrev
              rw [List.length_reverse, List.length_take] at hlen
              simp only [List.length_cons] at hlen
              have hmin := Nat.min_le_left w (xs'.length + 1)
              dsimp only; omega
            · intro u
              have hc1 : (neg :: a :: rest).count u = ((x0 :: xs').take w).count u := by
                rw [← hrev, List.count_reverse]
              rw [hc1]; exact (List.take_sublist w (x0 :: xs')).count_le u
          · obtain ⟨hl, hcnt⟩ := ih ((x0 :: xs').drop w) ch htl
            exact ⟨hl, fun u => (hcnt u).trans ((List.drop_sublist w (x0 :: xs')).count_le u)⟩

theorem splitSignedW_exact_widths (w : Nat) (hw : 2 ≤ w) :
    ∀ (fuel : Nat) (xs : List Wire),
      xs.length = fuel * w →
      (splitSignedW w fuel xs).length = fuel ∧
      ∀ ch ∈ splitSignedW w fuel xs, ch.rest.length + 2 = w := by
  intro fuel; induction fuel with
  | zero => intro xs hx; have : xs = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [splitSignedW]
  | succ f ih =>
    intro xs hx
    cases xs with
    | nil => simp at hx; omega
    | cons x0 xs' =>
      have hfull : w ≤ (x0 :: xs').length := by rw [hx, Nat.succ_mul]; omega
      have htk_len : ((x0 :: xs').take w).length = w := by simp only [List.length_take]; omega
      cases hrev : ((x0 :: xs').take w).reverse with
      | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk_len] at this; simp at this; omega
      | cons neg tl =>
        cases tl with
        | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk_len] at this; simp at this; omega
        | cons a rest =>
          have hlen_ch : rest.length + 2 = w := by
            have := congrArg List.length hrev
            rw [List.length_reverse, htk_len] at this; simp only [List.length_cons] at this; omega
          have hdrop_len : ((x0 :: xs').drop w).length = f * w := by
            simp only [List.length_drop, hx, Nat.succ_mul]; omega
          obtain ⟨hlen_rec, hw_rec⟩ := ih ((x0 :: xs').drop w) hdrop_len
          dsimp only [splitSignedW]; rw [hrev]; dsimp only
          simp only [List.length_cons, hlen_rec]
          refine ⟨trivial, fun ch hch => ?_⟩
          rcases List.mem_cons.mp hch with rfl | htl
          · exact hlen_ch
          · exact hw_rec ch htl

/-- Exact width decomposition of `splitSigned7_4` on a 256-bit register: 36 chunks of 7 bits + 1 chunk of 4 bits! -/
theorem splitSigned7_4_tSum (fk fw : Nat) (x : List Wire) (hx : x.length = 256) :
    ((splitSigned7_4 x).map (fun ch =>
      4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1))).sum =
      36 * (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) + (4 * 6 + 4 * (256 + (fw - 1) + fk) + 4 * 1) := by
  have hsplit : splitSigned7_4 x = splitSignedW 7 36 (x.take 252) ++ splitSignedW 7 1 (x.drop 252) := by
    have haux : ∀ (f : Nat) (xs : List Wire), xs.length = f * 7 + 4 →
        splitSignedW 7 (f + 1) xs = splitSignedW 7 f (xs.take (f * 7)) ++ splitSignedW 7 1 (xs.drop (f * 7)) := by
      intro f; induction f with
      | zero => intro xs _; simp [splitSignedW]
      | succ f ih =>
        intro xs hxl
        cases xs with
        | nil => simp at hxl
        | cons x0 xs' =>
          have htk_eq : ((x0 :: xs').take ((f + 1) * 7)).take 7 = (x0 :: xs').take 7 := by
            rw [List.take_take]; congr 1; omega
          have htk_len : ((x0 :: xs').take 7).length = 7 := by rw [List.length_take, hxl, Nat.min_eq_left (by omega)]
          cases hrev : ((x0 :: xs').take 7).reverse with
          | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk_len] at this; simp at this
          | cons neg tl =>
            cases tl with
            | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk_len] at this; simp at this
            | cons a rest =>
              have hdrop_tk : ((x0 :: xs').take ((f + 1) * 7)).drop 7 = ((x0 :: xs').drop 7).take (f * 7) := by
                rw [List.drop_take]; congr 1; omega
              have hdrop_dr : ((x0 :: xs').drop 7).drop (f * 7) = (x0 :: xs').drop ((f + 1) * 7) := by
                rw [List.drop_drop]; congr 1; omega
              have hdl : ((x0 :: xs').drop 7).length = f * 7 + 4 := by
                simp only [List.length_drop, hxl, Nat.succ_mul]; omega
              have hrec := ih ((x0 :: xs').drop 7) hdl
              have hnonnil : (x0 :: xs').take ((f + 1) * 7) ≠ [] := by
                intro h; have := congrArg List.length h; rw [List.length_take, hxl, Nat.min_eq_left (by omega)] at this; simp at this
              cases htk_cons : (x0 :: xs').take ((f + 1) * 7) with
              | nil => exact absurd htk_cons hnonnil
              | cons y0 ys' =>
                have hrev2 : ((y0 :: ys').take 7).reverse = neg :: a :: rest := by
                  rw [← htk_cons, htk_eq, hrev]
                have hdrop2 : (y0 :: ys').drop 7 = ((x0 :: xs').drop 7).take (f * 7) := by
                  rw [← htk_cons, hdrop_tk]
                simp only [splitSignedW, hrev, hrev2, hdrop2, List.cons_append]
                rw [hrec, hdrop_dr]
    exact haux 36 x hx
  rw [hsplit, List.map_append, List.sum_append]
  have h36 := splitSignedW_exact_widths 7 (by decide) 36 (x.take 252) (by simp [hx])
  have hsum36 : ((splitSignedW 7 36 (x.take 252)).map (fun ch =>
      4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1))).sum =
      36 * (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) := by
    have hconst : ∀ ch ∈ splitSignedW 7 36 (x.take 252),
        4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1) =
          4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8 := fun ch hch => by
      have hw := h36.2 ch hch
      have hr5 : ch.rest.length = 5 := by omega
      rw [hr5]; simp [anfTotalAnc, anfHalfAnc]
    have hmap : (splitSignedW 7 36 (x.take 252)).map (fun ch =>
        4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1)) =
        List.replicate (splitSignedW 7 36 (x.take 252)).length (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp only [List.getElem_map, List.getElem_replicate]; exact hconst _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, smul_eq_mul, h36.1]
  have htail4 : ((splitSignedW 7 1 (x.drop 252)).map (fun ch =>
      4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1))).sum =
      4 * 6 + 4 * (256 + (fw - 1) + fk) + 4 * 1 := by
    have hdl : (x.drop 252).length = 4 := by simp [hx]
    cases hd : x.drop 252 with
    | nil => rw [hd] at hdl; simp at hdl
    | cons d0 ds =>
      have htk4 : ((d0 :: ds).take 7).length = 4 := by rw [← hd, List.length_take, hdl]; decide
      cases hrev : ((d0 :: ds).take 7).reverse with
      | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk4] at this; simp at this
      | cons neg tl =>
        cases tl with
        | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk4] at this; simp at this
        | cons a rest =>
          have hr2 : rest.length = 2 := by
            have := congrArg List.length hrev; rw [List.length_reverse, htk4] at this; simp only [List.length_cons] at this; omega
          simp only [splitSignedW, hrev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, hr2, anfTotalAnc, anfHalfAnc]
          norm_num
  rw [hsum36, htail4]

theorem splitSigned7_35_tSum (fk fw : Nat) (x : List Wire) (hx : x.length = 245) :
    ((splitSigned7_35 x).map (fun ch =>
      4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1))).sum =
      35 * (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) := by
  have h35 := splitSignedW_exact_widths 7 (by decide) 35 x (by omega)
  have hmap : (splitSigned7_35 x).map (fun ch =>
      4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1)) =
      List.replicate (splitSigned7_35 x).length (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_replicate]
      have hw := h35.2 ((splitSigned7_35 x)[i]'(by simpa using h1)) (List.getElem_mem _)
      have hr5 : ((splitSigned7_35 x)[i]'(by simpa using h1)).rest.length = 5 := by omega
      rw [hr5]; simp [anfTotalAnc, anfHalfAnc]
  rw [hmap, List.sum_replicate, smul_eq_mul, splitSigned7_35, h35.1]

/-- Endpoint increment of one signed Booth chunk step (`yBlindSignedChunk`). -/
def signedChunkStepLen (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) (restLen : Nat) : Nat :=
  3589 + 3589 * 2 ^ (restLen + 1) +
  4 * (2 ^ restLen - 1) +
  winAddMeas fk fw tmp yReg carry cout cin zpad +
  clQromClearAnfLen (restLen + 1) tmp.length +
  3589 * (restLen + 2)

/-- Single signed Booth chunk step (`subMode = false` adds `(2*u - (2^(w+1)-1)) * base`,
    `subMode = true` subtracts it). Uses `clQromLoad` + `winAddSignedProg` + **`clQromClearAnf`** (`8` Tof!). -/
def yBlindSignedChunk {n s : Nat} (q y cl0 cl1 : Wire) (subMode : Bool) (fk fw : Nat)
    (ch : SignedChunk) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (base : ClVec 256 s) :
    Straight n s (s + signedChunkStepLen fk fw tmp yReg carry cout cin zpad ch.rest.length) :=
  let w := ch.rest.length + 1
  let cnt := 2 ^ w
  let ancLoad := carry.take ch.rest.length
  let ancClear := carry.take (anfTotalAnc w)
  let pPre : Straight n s s :=
    (Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))
  let s1a := s + 3589
  let p1a : Straight n s s1a := clAddModP cl0 cl1 s base base
  let s1 := s1a + 3589 * cnt
  let p1b : Straight n s1a s1 := clAffineTableP cl0 cl1 cnt s1a (clAddModPOut s) (castVec (by omega) base)
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clAffineTablePEntry cnt s1a (castVec (by omega) base) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let s2 := s1 + 4 * (2 ^ ch.rest.length - 1)
  let p2 : Straight n s1 s2 := clQromLoad q y ch.a ch.rest ancLoad tmp tbl
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let pWin : Straight n s2 s3 := winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad
  let p3 : Straight n s2 s3 :=
    if subMode then
      ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append pWin).append (.gate (.literal (.X ch.neg)) .done)
    else pWin
  let s4 := s3 + clQromClearAnfLen w tmp.length
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let p4 : Straight n s3 s4 := clQromClearAnf q y cl0 cl1 ch.a ch.rest ancClear tmp tbl3
  let pPost : Straight n s4 s4 :=
    (ctrlNotReg ch.neg (ch.a :: ch.rest)).append (.gate (.literal (.X ch.neg)) .done)
  let p5 : Straight n s4 (s4 + 3589 * (w + 1)) :=
    clMul2PowModP cl0 cl1 (w + 1) s4 (castVec (by omega) base)
  castStraight (by unfold signedChunkStepLen; dsimp only [s1a, s1, s2, s3, s4, w, cnt]; omega)
    (((((((pPre.append p1a).append p1b).append p2).append p3).append p4).append pPost).append p5)

/-- Output `ClVec 256` carrying `(2^(ch.rest.length + 2) * base) % p` after `yBlindSignedChunk`. -/
def yBlindSignedChunkBaseOut (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (restLen s : Nat) (base : ClVec 256 s) :
    ClVec 256 (s + signedChunkStepLen fk fw tmp yReg carry cout cin zpad restLen) :=
  let w := restLen + 1
  let cnt := 2 ^ w
  let s4 := s + 3589 + 3589 * cnt + 4 * (2 ^ restLen - 1) +
    winAddMeas fk fw tmp yReg carry cout cin zpad + clQromClearAnfLen w tmp.length
  fun i => Fin.cast (by unfold signedChunkStepLen; dsimp only [s4, w, cnt]; omega)
    (clMul2PowModPOut (w + 1) s4 (castVec (by omega) base) i)

/-- Single Pauli `X` gate lemmas (used for `pPre`/`pPost`/`subMode` sign flips). -/
private theorem singleX_wf {n s : Nat} (w : Wire) : (Straight.gate (n := n) (start := s) (.literal (.X w)) .done).WellFormed :=
  ⟨trivial, trivial⟩

private theorem singleX_tCount {n s : Nat} (w : Wire) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((Straight.gate (n := n) (start := s) (.literal (.X w)) .done).instantiate read h).tCount = 0 := rfl

private theorem singleX_removed {n s : Nat} (w : Wire) :
    removed 21 (Straight.gate (n := n) (start := s) (.literal (.X w)) .done) = 0 := rfl

private theorem singleX_slots {n s : Nat} (w : Wire) :
    (Straight.gate (n := n) (start := s) (.literal (.X w)) .done).gateSlots = 1 := rfl

private theorem singleX_wires {n s : Nat} (w : Wire) :
    ChallengeMigration.straightWires (Straight.gate (n := n) (start := s) (.literal (.X w)) .done) ⊆ [w] := by
  intro u hu; simp [ChallengeMigration.straightWires, templateGateWires, gateWires] at hu ⊢; exact hu

private theorem singleX_sim {n s : Nat} (y w : Wire) (hwy : y ≠ w) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    CatHistSim y read (.gate (.literal (.X w)) .done : Straight n s s) h
      (fun h' => h' = h) (fun _ _ => True) (fun _ st => st[w ↦ !st w]) (fun _ _ => false) :=
  CatHistSim.ofLitGate y (.X w) (by simp [gateWires, hwy]) read h
    (fun st => st[w ↦ !st w]) (fun _ => false) (fun _ => True)
    (fun st _ => by simp only [applyGate_X_ket, Bool.false_eq_true, ↓reduceIte, one_smul])

theorem yBlindSignedChunk_wf {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (ch : SignedChunk) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hw : ch.rest.length ≤ 5)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup) :
    (yBlindSignedChunk (n := n) q y cl0 cl1 subMode fk fw ch tmp yReg carry cout cin zpad base).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    rintro _ _ rfl _; rfl
  have hneg_naddr : ch.neg ∉ ch.a :: ch.rest := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt ch.neg
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hanc_le : anfTotalAnc (ch.rest.length + 1) ≤ 8 := by
    have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
        ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [h, anfTotalAnc, anfHalfAnc]
  have hlen_ld : (carry.take ch.rest.length).length = ch.rest.length := by simp [hcar]; omega
  have hlen_cl : (carry.take (anfTotalAnc (ch.rest.length + 1))).length = anfTotalAnc (ch.rest.length + 1) := by
    simp [hcar]; omega
  have hnd_ld : (q :: y :: ch.a :: (ch.rest ++ carry.take ch.rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have h1 := (List.take_sublist ch.rest.length carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_cl : (q :: y :: ch.a :: (ch.rest ++ carry.take (anfTotalAnc (ch.rest.length + 1)))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have h1 := (List.take_sublist (anfTotalAnc (ch.rest.length + 1)) carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_win : (q :: y :: ch.neg :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  unfold yBlindSignedChunk
  rw [hcast]
  obtain ⟨_, hsd1a, _, _⟩ := (clAddModP_spec (n := n) cl0 cl1 hne s base base).exists_eval
  obtain ⟨_, hsd1b, _, _⟩ := (clAffineTableP_spec (n := n) cl0 cl1 hne (2 ^ (ch.rest.length + 1)) (s + 3589) (clAddModPOut s) (castVec (by omega) base)).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (ch.rest.length + 1 + 1) _ _).exists_eval
  have hwin := winAddSignedProg_wf (n := n) (s := s + 3589 + 3589 * 2 ^ (ch.rest.length + 1) + 4 * (2 ^ ch.rest.length - 1))
    q y fk fw ch.neg tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win
  have hp3_wf : (if subMode then
      ((Straight.gate (n := n) (start := s + 3589 + 3589 * 2 ^ (ch.rest.length + 1) + 4 * (2 ^ ch.rest.length - 1)) (.literal (.X ch.neg)) .done).append
        (winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
        (.gate (.literal (.X ch.neg)) .done)
    else winAddSignedProg (n := n) (s := s + 3589 + 3589 * 2 ^ (ch.rest.length + 1) + 4 * (2 ^ ch.rest.length - 1)) q y fk fw ch.neg tmp yReg carry cout cin zpad).WellFormed := by
    cases subMode
    · exact hwin
    · exact YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf (singleX_wf ch.neg) hwin) (singleX_wf ch.neg)
  apply YBlindingQrom.straight_append_wf
  · apply YBlindingQrom.straight_append_wf
    · apply YBlindingQrom.straight_append_wf
      · apply YBlindingQrom.straight_append_wf
        · apply YBlindingQrom.straight_append_wf
          · apply YBlindingQrom.straight_append_wf
            · apply YBlindingQrom.straight_append_wf
              · exact YBlindingQrom.straight_append_wf (singleX_wf ch.neg) (ctrlNotReg_wf ch.neg (ch.a :: ch.rest) hneg_naddr)
              · exact hsd1a.wf
            · exact hsd1b.wf
          · exact clQromLoad_wf q y ch.a ch.rest _ tmp hlen_ld hnd_ld _
        · exact hp3_wf
      · exact clQromClearAnf_wf q y cl0 cl1 ch.a hne ch.rest _ tmp hw hlen_cl hnd_cl _
    · exact YBlindingQrom.straight_append_wf (ctrlNotReg_wf ch.neg (ch.a :: ch.rest) hneg_naddr) (singleX_wf ch.neg)
  · exact hsd5.wf

theorem yBlindSignedChunk_tCount {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (ch : SignedChunk) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hw : ch.rest.length ≤ 5) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindSignedChunk (n := n) q y cl0 cl1 subMode fk fw ch tmp yReg carry cout cin zpad base).instantiate read h).tCount ≤
      4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1) := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
    rintro _ _ rfl _; rfl
  have hanc_le : anfTotalAnc (ch.rest.length + 1) ≤ 8 := by
    have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
        ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [h, anfTotalAnc, anfHalfAnc]
  have hlen_ld : (carry.take ch.rest.length).length = ch.rest.length := by simp [hcar]; omega
  have hlen_cl : (carry.take (anfTotalAnc (ch.rest.length + 1))).length = anfTotalAnc (ch.rest.length + 1) := by
    simp [hcar]; omega
  unfold yBlindSignedChunk; rw [hcast]
  let w := ch.rest.length + 1
  let cnt := 2 ^ w
  let s1a := s + 3589
  let s1 := s1a + 3589 * cnt
  let s2 := s1 + 4 * (2 ^ ch.rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + clQromClearAnfLen w tmp.length
  have tPre : (((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))).instantiate read h).tCount ≤ 0 :=
    YBlindingQrom.straight_append_tCount_le _ _ read h 0 0 (le_of_eq (singleX_tCount ch.neg read h))
      (fun h' => le_of_eq (ctrlNotReg_tCount ch.neg (ch.a :: ch.rest) read h'))
  have t1a : ∀ h', ((clAddModP (n := n) cl0 cl1 s base base).instantiate read h').tCount ≤ 0 := fun h' => by
    obtain ⟨_, hsd, _, _⟩ := (clAddModP_spec (n := n) cl0 cl1 hne s base base).exists_eval; rw [hsd.t0]
  have t1b : ∀ h', ((clAffineTableP (n := n) cl0 cl1 cnt s1a (clAddModPOut s) (castVec (by omega) base)).instantiate read h').tCount ≤ 0 := fun h' => by
    obtain ⟨_, hsd, _, _⟩ := (clAffineTableP_spec (n := n) cl0 cl1 hne cnt s1a (clAddModPOut s) (castVec (by omega) base)).exists_eval; rw [hsd.t0]
  have t2 : ∀ h', ((clQromLoad (n := n) (s := s1) q y ch.a ch.rest (carry.take ch.rest.length) tmp
      (fun v hv i => clAffineTablePEntry cnt s1a (castVec (by omega) base) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)).instantiate read h').tCount ≤
      4 * (2 ^ w - 2) := fun h' => clQromLoad_tCount q y ch.a ch.rest _ tmp hlen_ld _ read h'
  have t3 : ∀ h', ((if subMode then
        ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append
          (winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
          (.gate (.literal (.X ch.neg)) .done)
      else winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad).instantiate read h').tCount ≤
      4 * (256 + (fw - 1) + fk) := fun h' => by
    cases subMode
    · exact winAddSignedProg_tCount q y fk fw ch.neg tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h'
    · have ha := YBlindingQrom.straight_append_tCount_le _ _ read h' 0 (4 * (256 + (fw - 1) + fk))
        (le_of_eq (singleX_tCount ch.neg read h'))
        (fun h'' => winAddSignedProg_tCount q y fk fw ch.neg tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h'')
      exact (YBlindingQrom.straight_append_tCount_le _ _ read h' _ 0 ha
        (fun h'' => le_of_eq (singleX_tCount ch.neg read h''))).trans (by omega)
  have t4 : ∀ h', ((clQromClearAnf (n := n) (s := s3) q y cl0 cl1 ch.a ch.rest (carry.take (anfTotalAnc w)) tmp
      (fun v hv => castVec (show s1 ≤ s3 by omega) (fun i => clAffineTablePEntry cnt s1a (castVec (by omega) base) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))).instantiate read h').tCount ≤
      4 * anfTotalAnc w := fun h' => clQromClearAnf_tCount q y cl0 cl1 ch.a hne ch.rest _ tmp hw hlen_cl _ read h'
  have tPost : ∀ h', (((ctrlNotReg (n := n) (s := s4) ch.neg (ch.a :: ch.rest)).append (.gate (.literal (.X ch.neg)) .done)).instantiate read h').tCount ≤ 0 := fun h' =>
    YBlindingQrom.straight_append_tCount_le _ _ read h' 0 0 (le_of_eq (ctrlNotReg_tCount ch.neg (ch.a :: ch.rest) read h'))
      (fun h'' => le_of_eq (singleX_tCount ch.neg read h''))
  have t5 : ∀ h', ((clMul2PowModP (n := n) cl0 cl1 (w + 1) s4 (castVec (by omega) base)).instantiate read h').tCount ≤ 0 := fun h' => by
    obtain ⟨_, hsd, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (w + 1) s4 (castVec (by omega) base)).exists_eval; rw [hsd.t0]
  have c1 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 0 tPre t1a
  have c2 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 0 c1 t1b
  have c3 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 _ c2 t2
  have c4 := YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c3 t3
  have c5 := YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c4 t4
  have c6 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 c5 tPost
  exact (YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 c6 t5).trans (by dsimp only [w]; omega)

theorem yBlindSignedChunk_removed {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (ch : SignedChunk) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (base : ClVec 256 s) (hcar : carry.length = 256) (hw : ch.rest.length ≤ 5) :
    removed 21 (yBlindSignedChunk (n := n) q y cl0 cl1 subMode fk fw ch tmp yReg carry cout cin zpad base) = 0 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ rfl _; rfl
  have hanc_le : anfTotalAnc (ch.rest.length + 1) ≤ 8 := by
    have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
        ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [h, anfTotalAnc, anfHalfAnc]
  have hlen_ld : (carry.take ch.rest.length).length = ch.rest.length := by simp [hcar]; omega
  have hlen_cl : (carry.take (anfTotalAnc (ch.rest.length + 1))).length = anfTotalAnc (ch.rest.length + 1) := by
    simp [hcar]; omega
  let w := ch.rest.length + 1
  let cnt := 2 ^ w
  let s1a := s + 3589
  let s1 := s1a + 3589 * cnt
  let s2 := s1 + 4 * (2 ^ ch.rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + clQromClearAnfLen w tmp.length
  unfold yBlindSignedChunk; rw [hcast]
  obtain ⟨_, hsd1a, _, _⟩ := (clAddModP_spec (n := n) cl0 cl1 hne s base base).exists_eval
  obtain ⟨_, hsd1b, _, _⟩ := (clAffineTableP_spec (n := n) cl0 cl1 hne cnt s1a (clAddModPOut s) (castVec (by omega) base)).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (w + 1) s4 (castVec (by omega) base)).exists_eval
  have hr3 : removed 21 (if subMode then
      ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append (winAddSignedProg (s := s2) q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
        (.gate (.literal (.X ch.neg)) .done)
    else winAddSignedProg (s := s2) q y fk fw ch.neg tmp yReg carry cout cin zpad) = 0 := by
    cases subMode
    · exact winAddSignedProg_removed q y fk fw ch.neg tmp yReg carry cout cin zpad
    · simp only [↓reduceIte]
      rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
        singleX_removed, winAddSignedProg_removed, singleX_removed]
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    YBlindingQrom.straight_append_removed, singleX_removed, ctrlNotReg_removed, hsd1a.rem0, hsd1b.rem0,
    clQromLoad_removed q y ch.a ch.rest _ tmp hlen_ld _, hr3,
    clQromClearAnf_removed q y cl0 cl1 ch.a hne ch.rest _ tmp hw hlen_cl _,
    ctrlNotReg_removed, singleX_removed, hsd5.rem0]

theorem yBlindSignedChunk_slots {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (ch : SignedChunk) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hw : ch.rest.length ≤ 5) :
    (yBlindSignedChunk (n := n) q y cl0 cl1 subMode fk fw ch tmp yReg carry cout cin zpad base).gateSlots ≤
      6 * (3589 + 3589 * 2 ^ (ch.rest.length + 1) + 3589 * (ch.rest.length + 2)) +
      (2 ^ (ch.rest.length + 1) * 256 + 100 * (2 ^ (ch.rest.length + 1) - 1)) +
      (514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      (6 * (2 ^ (ch.rest.length + 1) * 513) + 6 * mobiusLen (ch.rest.length + 1) +
        5 * 2 ^ (ch.rest.length + 1) + 96 * anfTotalAnc (ch.rest.length + 1)) + 20 := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ rfl _; rfl
  have hanc_le : anfTotalAnc (ch.rest.length + 1) ≤ 8 := by
    have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
        ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [h, anfTotalAnc, anfHalfAnc]
  have hlen_ld : (carry.take ch.rest.length).length = ch.rest.length := by simp [hcar]; omega
  have hlen_cl : (carry.take (anfTotalAnc (ch.rest.length + 1))).length = anfTotalAnc (ch.rest.length + 1) := by
    simp [hcar]; omega
  let w := ch.rest.length + 1
  let cnt := 2 ^ w
  let s1a := s + 3589
  let s1 := s1a + 3589 * cnt
  let s2 := s1 + 4 * (2 ^ ch.rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + clQromClearAnfLen w tmp.length
  unfold yBlindSignedChunk; rw [hcast]
  rw [straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
    straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
    straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots,
    singleX_slots, ctrlNotReg_slots, ctrlNotReg_slots, singleX_slots]
  have h1a := (clAddModP_spec (n := n) cl0 cl1 hne s base base).slots
  have h1b := (clAffineTableP_spec (n := n) cl0 cl1 hne cnt s1a (clAddModPOut s) (castVec (by omega) base)).slots
  have h2 := (clQromLoad_slots (n := n) (s := s1) q y ch.a ch.rest (carry.take ch.rest.length) tmp hlen_ld
    (fun v hv i => clAffineTablePEntry cnt s1a (castVec (by omega) base) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)).trans
    (le_of_eq (by rw [htmp]))
  have h3 : (if subMode then
      ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append (winAddSignedProg (s := s2) q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
        (.gate (.literal (.X ch.neg)) .done)
    else winAddSignedProg (s := s2) q y fk fw ch.neg tmp yReg carry cout cin zpad).gateSlots ≤
      514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk) := by
    have hw3 := winAddSignedProg_slots (n := n) (s := s2)
      q y fk fw ch.neg tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
    cases subMode
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, straight_append_gateSlots, singleX_slots]; omega
  have h4 := (clQromClearAnf_slots (n := n) (s := s3) q y cl0 cl1 ch.a hne ch.rest (carry.take (anfTotalAnc w)) tmp hw hlen_cl
    (fun v hv => castVec (show s1 ≤ s3 by omega) (fun i => clAffineTablePEntry cnt s1a (castVec (by omega) base) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩))).trans
    (le_of_eq (by rw [htmp]))
  have h5 := (clMul2PowModP_spec (n := n) cl0 cl1 hne (w + 1) s4 (castVec (by omega) base)).slots
  simp only [List.length_cons] at *
  dsimp only [s1a, s1, s2, s3, s4, w, cnt] at h1a h1b h2 h3 h4 h5 ⊢
  omega

theorem yBlindSignedChunk_wires {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (ch : SignedChunk) (tmp yReg carry S : List Wire)
    (cout cin zpad : Wire) (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hw : ch.rest.length ≤ 5)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S)
    (hneg : ch.neg ∈ S) (ha : ch.a ∈ S) (hrest : ch.rest ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires
      (yBlindSignedChunk (n := n) q y cl0 cl1 subMode fk fw ch tmp yReg carry cout cin zpad base) ⊆ S := by
  have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ rfl _; rfl
  have hanc_le : anfTotalAnc (ch.rest.length + 1) ≤ 8 := by
    have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
        ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [h, anfTotalAnc, anfHalfAnc]
  have hlen_ld : (carry.take ch.rest.length).length = ch.rest.length := by simp [hcar]; omega
  have hlen_cl : (carry.take (anfTotalAnc (ch.rest.length + 1))).length = anfTotalAnc (ch.rest.length + 1) := by
    simp [hcar]; omega
  have htmpS : tmp ⊆ S := fun u hu => hsub (by simp [hu])
  have hcarS : carry ⊆ S := fun u hu => hsub (by simp [hu])
  have haddrS : (ch.neg :: ch.a :: ch.rest) ⊆ S := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hneg
    · rcases List.mem_cons.mp hu with rfl | hu; exact ha; exact hrest hu
  unfold yBlindSignedChunk
  obtain ⟨_, hsd1a, _, _⟩ := (clAddModP_spec (n := n) cl0 cl1 hne s base base).exists_eval
  obtain ⟨_, hsd1b, _, _⟩ := (clAffineTableP_spec (n := n) cl0 cl1 hne (2 ^ (ch.rest.length + 1)) (s + 3589) (clAddModPOut s) (castVec (by omega) base)).exists_eval
  obtain ⟨_, hsd5, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne (ch.rest.length + 1 + 1)
    (s + 3589 + 3589 * 2 ^ (ch.rest.length + 1) + 4 * (2 ^ ch.rest.length - 1) +
      winAddMeas fk fw tmp yReg carry cout cin zpad + clQromClearAnfLen (ch.rest.length + 1) tmp.length)
    (castVec (by omega) base)).exists_eval
  intro u hu
  rw [hcast, straightWires_append, straightWires_append, straightWires_append, straightWires_append,
    straightWires_append, straightWires_append, straightWires_append] at hu
  simp only [List.mem_append] at hu
  rcases hu with ((((((hu | hu) | hu) | hu) | hu) | hu) | hu) | hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · have hm := singleX_wires ch.neg hu; simp at hm; exact hm ▸ hneg
    · exact haddrS (ctrlNotReg_wires ch.neg (ch.a :: ch.rest) hu)
  · have hm := hsd1a.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
  · have hm := hsd1b.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
  · exact clQromLoad_wires q y ch.a ch.rest _ tmp S hlen_ld hq hyS ha hrest (fun v hv => hcarS (List.mem_of_mem_take hv)) htmpS _ hu
  · cases subMode
    · exact winAddSignedProg_wires q y fk fw ch.neg tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hneg hsub hu
    · simp only [↓reduceIte, straightWires_append, List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · have hm := singleX_wires ch.neg hu; simp at hm; exact hm ▸ hneg
      · exact winAddSignedProg_wires q y fk fw ch.neg tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hneg hsub hu
      · have hm := singleX_wires ch.neg hu; simp at hm; exact hm ▸ hneg
  · exact clQromClearAnf_wires q y cl0 cl1 ch.a hne ch.rest _ tmp S hw hlen_cl hq hyS hcl0 hcl1 ha hrest
      (fun v hv => hcarS (List.mem_of_mem_take hv)) htmpS _ hu
  · rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · exact haddrS (ctrlNotReg_wires ch.neg (ch.a :: ch.rest) hu)
    · have hm := singleX_wires ch.neg hu; simp at hm; exact hm ▸ hneg
  · have hm := hsd5.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption

/-- Pure signed chunk transition values (for `yBlindSignedChunk_sim` and `GoodSignedChunks`). -/
def signedChunkEffNeg (subMode : Bool) (ch : SignedChunk) (st : BasisState) : Bool :=
  if subMode then st ch.neg else !st ch.neg

def signedChunkAddrVal (ch : SignedChunk) (st : BasisState) : Nat :=
  if st ch.neg then msbVal (ch.a :: ch.rest) st else 2 ^ (ch.rest.length + 1) - 1 - msbVal (ch.a :: ch.rest) st

def signedChunkTmpVal (ch : SignedChunk) (baseVal : Nat) (st : BasisState) : Nat :=
  ((2 * signedChunkAddrVal ch st + 1) * baseVal) % ECDSAAdd.p

def signedChunkNextY (subMode : Bool) (ch : SignedChunk) (baseVal yVal : Nat) (st : BasisState) : Nat :=
  let tmpVal := signedChunkTmpVal ch baseVal st
  if signedChunkEffNeg subMode ch st then (yVal + ECDSAAdd.p - tmpVal) % ECDSAAdd.p
  else (yVal + tmpVal) % ECDSAAdd.p

private theorem zmod_odd_mul (pMod : Nat) [NeZero pMod] (base v : Nat) :
    (base + v * ((base + base) % pMod)) % pMod = ((2 * v + 1) * base) % pMod := by
  have hfp : ((base + v * ((base + base) % pMod) : Nat) : ZMod pMod) = (((2 * v + 1) * base : Nat) : ZMod pMod) := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]; ring
  have hv := congrArg ZMod.val hfp
  simpa only [ZMod.val_natCast] using hv

/-- Exact `CatHistSim` for `yBlindSignedChunk`! -/
theorem yBlindSignedChunk_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (ch : SignedChunk) (tmp yReg carry : List Wire)
    (cout cin zpad : Wire) (base : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hw : ch.rest.length ≤ 5)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (hbase_lt : clVecVal base h < ECDSAAdd.p) :
    CatHistSim y read (yBlindSignedChunk (n := n) q y cl0 cl1 subMode fk fw ch tmp yReg carry cout cin zpad base) h
      (fun h' => clVecVal (yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base) h' =
        (2 ^ (ch.rest.length + 2) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedSigned fk fw (signedChunkEffNeg subMode ch st)
          (signedChunkTmpVal ch (clVecVal base h) st) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hcl0y : cl0 ≠ y := fun e => by subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := fun e => by subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hy_ne_neg : y ≠ ch.neg := fun e => by subst e; have := hcnt ch.neg; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hy_naddr : y ∉ ch.a :: ch.rest := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt y; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have hneg_naddr : ch.neg ∉ ch.a :: ch.rest := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt ch.neg; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h1 h2; omega
  have haddr_nd : (ch.a :: ch.rest).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcl0_ntmp : cl0 ∉ tmp := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cl0; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hcl1_ntmp : cl1 ∉ tmp := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cl1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hanc_le : anfTotalAnc (ch.rest.length + 1) ≤ 8 := by
    have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
        ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [h, anfTotalAnc, anfHalfAnc]
  have hlen_ld : (carry.take ch.rest.length).length = ch.rest.length := by simp [hcar]; omega
  have hlen_cl : (carry.take (anfTotalAnc (ch.rest.length + 1))).length = anfTotalAnc (ch.rest.length + 1) := by
    simp [hcar]; omega
  have hnd_ld : (q :: y :: ch.a :: (ch.rest ++ carry.take ch.rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have h1 := (List.take_sublist ch.rest.length carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_cl : (q :: y :: ch.a :: (ch.rest ++ carry.take (anfTotalAnc (ch.rest.length + 1)) ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u
    have h1 := (List.take_sublist (anfTotalAnc (ch.rest.length + 1)) carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_win : (q :: y :: ch.neg :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnot_pre : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry), u ≠ ch.neg ∧ u ∉ ch.a :: ch.rest := fun u hu => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2
    refine ⟨fun e => by subst e; simp only [beq_self_eq_true, if_true] at h2; omega,
            fun hm => by have h3 := List.count_pos_iff.mpr hm; simp only [List.count_cons] at h3; omega⟩
  have hnot_tmp : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  let w := ch.rest.length + 1
  let cnt := 2 ^ w
  let s1a := s + 3589
  let s1 := s1a + 3589 * cnt
  let s2 := s1 + 4 * (2 ^ ch.rest.length - 1)
  let s3 := s2 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s4 := s3 + clQromClearAnfLen w tmp.length
  let tbl : ∀ v, v < cnt → ClVec tmp.length s1 :=
    fun v hv i => clAffineTablePEntry cnt s1a (castVec (by omega) base) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  let tbl3 : ∀ v, v < cnt → ClVec tmp.length s3 := fun v hv => castVec (by omega) (tbl v hv)
  let preSt (st : BasisState) : BasisState := flipWires (!st ch.neg) (ch.a :: ch.rest) (st[ch.neg ↦ !st ch.neg])
  have hpre_out : ∀ st u, u ≠ ch.neg → u ∉ ch.a :: ch.rest → preSt st u = st u := fun st u hne' hna => by
    dsimp only [preSt]; rw [flipWires_outside _ _ _ u hna]; simp [upd, hne']
  have hpre_neg : ∀ st, preSt st ch.neg = !st ch.neg := fun st => by
    dsimp only [preSt]; rw [flipWires_outside _ _ _ ch.neg hneg_naddr]; simp [upd]
  have hpre_addr : ∀ st, msbVal (ch.a :: ch.rest) (preSt st) = signedChunkAddrVal ch st := fun st => by
    dsimp only [preSt, signedChunkAddrVal]
    have hbase_eq : ∀ b : Bool, msbVal (ch.a :: ch.rest) (st[ch.neg ↦ b]) = msbVal (ch.a :: ch.rest) st := fun b =>
      msbVal_congr _ _ _ (fun u hu => by have : u ≠ ch.neg := fun e => hneg_naddr (e ▸ hu); simp [upd, this])
    cases hn : st ch.neg with
    | true => simp only [Bool.not_true, ↓reduceIte, flipWires_false, hbase_eq]
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [msbVal_flipWires_true (ch.a :: ch.rest) haddr_nd, hbase_eq]; rfl
  have hpre_y : ∀ st, ECDSAAdd.regValue yReg (preSt st) = ECDSAAdd.regValue yReg st := fun st =>
    ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => hpre_out st u (hnot_pre u (by simp [hu])).1 (hnot_pre u (by simp [hu])).2)
  have hpre_invol : ∀ st, (flipWires ((preSt st) ch.neg) (ch.a :: ch.rest) (preSt st))[ch.neg ↦ !(flipWires ((preSt st) ch.neg) (ch.a :: ch.rest) (preSt st)) ch.neg] = st := fun st => by
    rw [hpre_neg]; dsimp only [preSt]
    rw [flipWires_invol (!st ch.neg) (ch.a :: ch.rest) haddr_nd]
    funext u; by_cases hu : u = ch.neg <;> simp [upd, hu]
  -- Stage 0: `pPre`
  have hpPre : CatHistSim y read
      ((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))) h
      (fun h' => h' = h) (fun _ _ => True) (fun _ st => preSt st) (fun _ _ => false) :=
    CatHistSim.seq (singleX_sim y ch.neg hy_ne_neg read h)
      (fun h1 _ _ => ctrlNotReg_sim y ch.neg (ch.a :: ch.rest) hy_ne_neg hy_naddr hneg_naddr read h1)
      (fun _ _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ _ _ => ⟨by simp [preSt, upd], rfl⟩)
  -- Stage 1: `pPre ; p1a ; p1b` (computes `tbl[v] = ((2*v + 1) * base) % p`)
  have h1a := CatHistSim.ofClSpec hcl0y hcl1y (clAddModP_spec (n := n) cl0 cl1 hne s base base) read h
  have hp01 : CatHistSim y read
      ((((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))).append
        (clAddModP cl0 cl1 s base base)).append
        (clAffineTableP cl0 cl1 cnt s1a (clAddModPOut s) (castVec (by omega) base))) h
      (fun h1 => ∀ v (hv : v < cnt), clVecVal (tbl v hv) h1 = ((2 * v + 1) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st => st cl0 = false ∧ st cl1 = false)
      (fun _ st => preSt st) (fun _ _ => false) := by
    have h0a : CatHistSim y read
        (((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))).append
          (clAddModP cl0 cl1 s base base)) h
        (fun h1a => clVecVal (clAddModPOut s) h1a = (clVecVal base h + clVecVal base h) % ECDSAAdd.p)
        (fun _ st => st cl0 = false ∧ st cl1 = false) (fun _ st => preSt st) (fun _ _ => false) :=
      CatHistSim.seq hpPre
        (fun h' _ _ => CatHistSim.ofClSpec hcl0y hcl1y (clAddModP_spec (n := n) cl0 cl1 hne s base base) read h')
        (fun _ _ _ _ h1 h2 => by subst h1; exact h2 hbase_lt hbase_lt)
        (fun _ _ _ _ _ _ => trivial)
        (fun _ _ st _ _ _ ⟨hc0, hc1⟩ =>
          ⟨(hpre_out st cl0 (hnot_pre cl0 (by simp)).1 (hnot_pre cl0 (by simp)).2).trans hc0,
           (hpre_out st cl1 (hnot_pre cl1 (by simp)).1 (hnot_pre cl1 (by simp)).2).trans hc1⟩)
        (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
    have hsp1b := clAffineTableP_spec (n := n) cl0 cl1 hne cnt s1a (clAddModPOut s) (castVec (by omega) base)
    refine CatHistSim.seq h0a
      (fun h1a _ _ => CatHistSim.ofClSpec hcl0y hcl1y hsp1b read h1a)
      (fun h1a h1 hpr1 _ hstep htbl => by
        have hb1a : clVecVal (castVec (show s ≤ s1a by omega) base) h1a = clVecVal base h :=
          clVecVal_castVec _ base h h1a hpr1
        have hstep_lt : clVecVal (clAddModPOut s) h1a < ECDSAAdd.p := by rw [hstep]; exact Nat.mod_lt _ p_pos
        intro v hv
        have he := htbl hstep_lt (by rw [hb1a]; exact hbase_lt) v hv
        have hcongr : clVecVal (tbl v hv) h1 = clVecVal (clAffineTablePEntry cnt s1a (castVec (by omega) base) v hv) h1 := by
          have aux : ∀ (m : Nat) (hm : m = 256) (u : ClVec 256 s1),
              clVecVal (fun i : Fin m => u ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩) h1 = clVecVal u h1 := by
            rintro _ rfl u; apply clVecVal_congr_end; intro i
            exact congrArg h1 (congrArg u (Fin.ext (Nat.mod_eq_of_lt i.isLt)))
          exact aux tmp.length htmp _
        rw [hcongr, he, hb1a, hstep]
        haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
        exact zmod_odd_mul ECDSAAdd.p (clVecVal base h) v)
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ ⟨hc0, hc1⟩ =>
        ⟨(hpre_out st cl0 (hnot_pre cl0 (by simp)).1 (hnot_pre cl0 (by simp)).2).trans hc0,
         (hpre_out st cl1 (hnot_pre cl1 (by simp)).1 (hnot_pre cl1 (by simp)).2).trans hc1⟩)
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  -- Helper: `p3` (`winAddSignedProg` with optional `X ch.neg` wrapper for `subMode`)
  have hp3_sim : ∀ (h2 : Fin s2 → Bool),
      CatHistSim y read
        (if subMode then
            ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append
              (winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
              (.gate (.literal (.X ch.neg)) .done)
          else winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad) h2
        (fun _ => True)
        (fun _ st =>
          st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
          (∀ w ∈ carry, st w = false) ∧
          ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
          ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          GoodWindowedSigned fk fw (if subMode then !st ch.neg else st ch.neg) (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
        (fun _ st =>
          let newY := if (if subMode then !st ch.neg else st ch.neg)
                      then (ECDSAAdd.regValue yReg st + ECDSAAdd.p - ECDSAAdd.regValue tmp st) % ECDSAAdd.p
                      else (ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p
          setRegVal yReg newY st)
        (fun _ _ => false) := fun h2 => by
    cases subMode with
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        winAddSignedProg_sim (n := n) (s := s2) q y fk fw ch.neg tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h2
    | true =>
      simp only [↓reduceIte]
      have hneg_ne : ∀ u ∈ q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry), u ≠ ch.neg :=
        fun u hu => (hnot_pre u (by
          simp only [List.mem_cons, List.mem_append] at hu ⊢
          rcases hu with rfl | rfl | rfl | rfl | rfl | (h | h) | h
          · left; rfl
          · right; left; rfl
          · right; right; right; right; left; rfl
          · right; right; right; right; right; left; rfl
          · right; right; right; right; right; right; left; rfl
          · right; right; right; right; right; right; right; left; left; exact h
          · right; right; right; right; right; right; right; left; right; exact h
          · right; right; right; right; right; right; right; right; exact h)).1
      have htmp_x : ∀ st, ECDSAAdd.regValue tmp (st[ch.neg ↦ !st ch.neg]) = ECDSAAdd.regValue tmp st := fun st =>
        ECDSAAdd.Arithmetic.regValue_congr tmp _ _ (fun u hu => by simp [upd, hneg_ne u (by simp [hu])])
      have hy_x : ∀ st, ECDSAAdd.regValue yReg (st[ch.neg ↦ !st ch.neg]) = ECDSAAdd.regValue yReg st := fun st =>
        ECDSAAdd.Arithmetic.regValue_congr yReg _ _ (fun u hu => by simp [upd, hneg_ne u (by simp [hu])])
      have h3a : CatHistSim y read
          ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append
            (winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)) h2
          (fun _ => True)
          (fun _ st =>
            st q = false ∧ st y = false ∧ st cout = false ∧ st cin = false ∧ st zpad = false ∧
            (∀ w ∈ carry, st w = false) ∧
            ECDSAAdd.regValue tmp st < ECDSAAdd.p ∧
            ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
            GoodWindowedSigned fk fw (!st ch.neg) (ECDSAAdd.regValue tmp st) (ECDSAAdd.regValue yReg st))
          (fun _ st =>
            let newY := if !st ch.neg
                        then (ECDSAAdd.regValue yReg st + ECDSAAdd.p - ECDSAAdd.regValue tmp st) % ECDSAAdd.p
                        else (ECDSAAdd.regValue yReg st + ECDSAAdd.regValue tmp st) % ECDSAAdd.p
            setRegVal yReg newY (st[ch.neg ↦ !st ch.neg]))
          (fun _ _ => false) :=
        CatHistSim.seq (singleX_sim y ch.neg hy_ne_neg read h2)
          (fun h2' _ _ => winAddSignedProg_sim q y fk fw ch.neg tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h2')
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
          (fun _ _ st _ _ _ ⟨hq0, hy0, hco, hci, hzp, hca, htlt, hylt, hgs⟩ =>
            ⟨by simp [upd, hneg_ne q (by simp), hq0],
             by simp [upd, hneg_ne y (by simp), hy0],
             by simp [upd, hneg_ne cout (by simp), hco],
             by simp [upd, hneg_ne cin (by simp), hci],
             by simp [upd, hneg_ne zpad (by simp), hzp],
             fun w hw => by simp [upd, hneg_ne w (by simp [hw]), hca w hw],
             by rw [htmp_x]; exact htlt, by rw [hy_x]; exact hylt,
             by simp [upd, htmp_x, hy_x]; exact hgs⟩)
          (fun _ _ st _ _ _ _ _ => ⟨by simp [upd, htmp_x, hy_x], rfl⟩)
      exact CatHistSim.seq h3a (fun h3 _ _ => singleX_sim y ch.neg hy_ne_neg read h3)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
        (fun _ _ st _ _ _ _ _ => ⟨by
          funext u
          by_cases hu : u = ch.neg
          · subst hu; simp only [upd, ↓reduceIte]
            rw [setRegVal_outside yReg _ _ ch.neg (hnot_y ch.neg (by simp)),
              setRegVal_outside yReg _ _ ch.neg (hnot_y ch.neg (by simp))]; simp [upd]
          · simp only [upd, if_neg hu]
            by_cases huy : u ∈ yReg
            · exact setRegVal_mem_indep yReg _ _ _ u huy
            · rw [setRegVal_outside yReg _ _ u huy, setRegVal_outside yReg _ _ u huy]; simp [upd, hu], rfl⟩)
  -- Compose `hp01 ; clQromLoad ; p3 ; clQromClearAnf ; pPost ; clMul2PowModP`
  have hp02 : CatHistSim y read
      (((((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))).append
        (clAddModP cl0 cl1 s base base)).append
        (clAffineTableP cl0 cl1 cnt s1a (clAddModPOut s) (castVec (by omega) base))).append
        (clQromLoad q y ch.a ch.rest (carry.take ch.rest.length) tmp tbl)) h
      (fun h2 => ∀ v (hv : v < cnt), clVecVal (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 = ((2 * v + 1) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st => st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧ (∀ w ∈ carry, st w = false))
      (fun h2 st => xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) (by
        have := msbVal_lt (ch.a :: ch.rest) (preSt st); rw [hpre_addr] at this; exact this))) h2 (preSt st))
      (fun _ _ => false) := by
    refine CatHistSim.seq hp01
      (fun h1 _ _ => clQromLoad_sim q y ch.a ch.rest (carry.take ch.rest.length) tmp hlen_ld hnd_ld tbl read h1)
      (fun h1 h2 _ hpr2 htbl _ v hv => (clVecVal_castVec (show s1 ≤ s2 by omega) (tbl v hv) h1 h2 hpr2).trans (htbl v hv))
      (fun _ _ _ _ _ ⟨_, _, hc0, hc1, _⟩ => ⟨hc0, hc1⟩)
      (fun _ _ st _ _ _ ⟨hq0, hy0, _, _, hca⟩ =>
        ⟨(hpre_out st q (hnot_pre q (by simp)).1 (hnot_pre q (by simp)).2).trans hq0,
         (hpre_out st y (hnot_pre y (by simp)).1 (hnot_pre y (by simp)).2).trans hy0,
         fun w hw => (hpre_out st w (hnot_pre w (by simp [List.mem_of_mem_take hw])).1 (hnot_pre w (by simp [List.mem_of_mem_take hw])).2).trans (hca w (List.mem_of_mem_take hw))⟩)
      (fun h1 h2 st _ hpr2 _ _ _ => by
        refine ⟨?_, rfl⟩
        have hcast_x : ∀ (ws : List Wire) (v : ClVec ws.length s1) (s0 : BasisState),
            xorWordBasis true ws (castVec (show s1 ≤ s2 by omega) v) h2 s0 = xorWordBasis true ws v h1 s0 := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ih => intro v s0; simp only [xorWordBasis, castVec, hpr2 (v 0)]; exact ih _ _
        rw [hcast_x]
        have htbl_eq : ∀ {v1 v2} (h1 : v1 < cnt) (h2 : v2 < cnt), v1 = v2 → tbl v1 h1 = tbl v2 h2 := by
          rintro _ _ _ _ rfl; rfl
        exact congrArg (fun v => xorWordBasis true tmp v h1 (preSt st)) (htbl_eq _ _ (hpre_addr st)))
  have hp03 : CatHistSim y read
      ((((((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))).append
        (clAddModP cl0 cl1 s base base)).append
        (clAffineTableP cl0 cl1 cnt s1a (clAddModPOut s) (castVec (by omega) base))).append
        (clQromLoad q y ch.a ch.rest (carry.take ch.rest.length) tmp tbl)).append
        (if subMode then
            ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append
              (winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
              (.gate (.literal (.X ch.neg)) .done)
          else winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)) h
      (fun h3 => ∀ v (hv : v < cnt), clVecVal (tbl3 v hv) h3 = ((2 * v + 1) * clVecVal base h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedSigned fk fw (signedChunkEffNeg subMode ch st)
          (signedChunkTmpVal ch (clVecVal base h) st) (ECDSAAdd.regValue yReg st))
      (fun h3 st =>
        setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
          (xorWordBasis true tmp (tbl3 (signedChunkAddrVal ch st) (by
            have := msbVal_lt (ch.a :: ch.rest) (preSt st); rw [hpre_addr] at this; exact this)) h3 (preSt st)))
      (fun _ _ => false) := by
    refine CatHistSim.seq hp02 (fun h2 _ _ => hp3_sim h2)
      (fun h2 h3 _ hpr3 htbl _ v hv => by
        have hcv : clVecVal (tbl3 v hv) h3 = clVecVal (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 :=
          clVecVal_castVec (show s2 ≤ s3 by omega) (castVec (show s1 ≤ s2 by omega) (tbl v hv)) h2 h3 hpr3
        exact hcv.trans (htbl v hv))
      (fun _ _ _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, _, hca, _, _⟩ => ⟨hq0, hy0, hc0, hc1, hca⟩)
      (fun h2 _ st _ _ htbl ⟨hq0, hy0, _, _, hco, hci, hzp, htmp0, hca, hylt, hgs⟩ => by
        have haddr_lt : signedChunkAddrVal ch st < cnt := by
          have := msbVal_lt (ch.a :: ch.rest) (preSt st); rw [hpre_addr] at this; exact this
        have htmp_clean : ∀ w ∈ tmp, preSt st w = false := fun w hw =>
          (hpre_out st w (hnot_pre w (by simp [hw])).1 (hnot_pre w (by simp [hw])).2).trans (htmp0 w hw)
        have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) h2 (preSt st)) =
            signedChunkTmpVal ch (clVecVal base h) st := by
          rw [xorWordBasis_clean_regValue tmp htmp_nd s2 _ h2 (preSt st) htmp_clean, htbl _ haddr_lt]; rfl
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) h2 (preSt st)) =
            ECDSAAdd.regValue yReg st := by
          rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ (preSt st) (fun u hu => xorWordBasis_outside true tmp _ h2 (preSt st) u (hnot_tmp u (by simp [hu]))), hpre_y]
        have hneg_val : (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) h2 (preSt st)) ch.neg = !st ch.neg := by
          rw [xorWordBasis_outside true tmp _ h2 (preSt st) ch.neg (hnot_tmp ch.neg (by simp)), hpre_neg]
        have heff : (if subMode then !(!st ch.neg) else !st ch.neg) = signedChunkEffNeg subMode ch st := by
          cases subMode <;> simp [signedChunkEffNeg]
        refine ⟨(xorWordBasis_outside true tmp _ h2 (preSt st) q (hnot_tmp q (by simp))).trans ((hpre_out st q (hnot_pre q (by simp)).1 (hnot_pre q (by simp)).2).trans hq0),
          (xorWordBasis_outside true tmp _ h2 (preSt st) y (hnot_tmp y (by simp))).trans ((hpre_out st y (hnot_pre y (by simp)).1 (hnot_pre y (by simp)).2).trans hy0),
          (xorWordBasis_outside true tmp _ h2 (preSt st) cout (hnot_tmp cout (by simp))).trans ((hpre_out st cout (hnot_pre cout (by simp)).1 (hnot_pre cout (by simp)).2).trans hco),
          (xorWordBasis_outside true tmp _ h2 (preSt st) cin (hnot_tmp cin (by simp))).trans ((hpre_out st cin (hnot_pre cin (by simp)).1 (hnot_pre cin (by simp)).2).trans hci),
          (xorWordBasis_outside true tmp _ h2 (preSt st) zpad (hnot_tmp zpad (by simp))).trans ((hpre_out st zpad (hnot_pre zpad (by simp)).1 (hnot_pre zpad (by simp)).2).trans hzp),
          fun w hw => (xorWordBasis_outside true tmp _ h2 (preSt st) w (hnot_tmp w (by simp [hw]))).trans ((hpre_out st w (hnot_pre w (by simp [hw])).1 (hnot_pre w (by simp [hw])).2).trans (hca w hw)),
          by rw [htmp_val]; exact Nat.mod_lt _ p_pos,
          by rw [hy_same]; exact hylt,
          by rw [htmp_val, hy_same, hneg_val, heff]; exact hgs⟩)
      (fun h2 h3 st _ hpr3 htbl _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
        have haddr_lt : signedChunkAddrVal ch st < cnt := by
          have := msbVal_lt (ch.a :: ch.rest) (preSt st); rw [hpre_addr] at this; exact this
        have htmp_clean : ∀ w ∈ tmp, preSt st w = false := fun w hw =>
          (hpre_out st w (hnot_pre w (by simp [hw])).1 (hnot_pre w (by simp [hw])).2).trans (htmp0 w hw)
        have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) h2 (preSt st)) =
            signedChunkTmpVal ch (clVecVal base h) st := by
          rw [xorWordBasis_clean_regValue tmp htmp_nd s2 _ h2 (preSt st) htmp_clean, htbl _ haddr_lt]; rfl
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) h2 (preSt st)) =
            ECDSAAdd.regValue yReg st := by
          rw [ECDSAAdd.Arithmetic.regValue_congr yReg _ (preSt st) (fun u hu => xorWordBasis_outside true tmp _ h2 (preSt st) u (hnot_tmp u (by simp [hu]))), hpre_y]
        have hneg_val : (xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) h2 (preSt st)) ch.neg = !st ch.neg := by
          rw [xorWordBasis_outside true tmp _ h2 (preSt st) ch.neg (hnot_tmp ch.neg (by simp)), hpre_neg]
        have heff : (if subMode then !(!st ch.neg) else !st ch.neg) = signedChunkEffNeg subMode ch st := by
          cases subMode <;> simp [signedChunkEffNeg]
        have hcast_x : ∀ (ws : List Wire) (v : ClVec ws.length s2) (s0 : BasisState),
            xorWordBasis true ws (castVec (show s2 ≤ s3 by omega) v) h3 s0 = xorWordBasis true ws v h2 s0 := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ih => intro v s0; simp only [xorWordBasis, castVec, hpr3 (v 0)]; exact ih _ _
        refine ⟨?_, rfl⟩
        rw [htmp_val, hy_same, hneg_val, heff]
        have hx_eq : xorWordBasis true tmp (tbl3 (signedChunkAddrVal ch st) haddr_lt) h3 (preSt st) =
            xorWordBasis true tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) h2 (preSt st) :=
          hcast_x tmp (castVec (show s1 ≤ s2 by omega) (tbl (signedChunkAddrVal ch st) haddr_lt)) (preSt st)
        rw [hx_eq]; rfl)
  -- Stage 4: `clQromClearAnf` uncomputes `tmp` back to `|0⟩`!
  have hp04 : CatHistSim y read
      (((((((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))).append
        (clAddModP cl0 cl1 s base base)).append
        (clAffineTableP cl0 cl1 cnt s1a (clAddModPOut s) (castVec (by omega) base))).append
        (clQromLoad q y ch.a ch.rest (carry.take ch.rest.length) tmp tbl)).append
        (if subMode then
            ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append
              (winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
              (.gate (.literal (.X ch.neg)) .done)
          else winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
        (clQromClearAnf q y cl0 cl1 ch.a ch.rest (carry.take (anfTotalAnc w)) tmp tbl3)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedSigned fk fw (signedChunkEffNeg subMode ch st)
          (signedChunkTmpVal ch (clVecVal base h) st) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st) (preSt st))
      (fun _ _ => false) := by
    refine CatHistSim.seq hp03
      (fun h3 _ _ => clQromClearAnf_sim q y cl0 cl1 ch.a hne hcl0y hcl1y ch.rest (carry.take (anfTotalAnc w)) tmp hw hlen_cl hnd_cl hcl0_ntmp hcl1_ntmp tbl3 read h3)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
      (fun h3 _ st _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, htmp0, hca, _, _⟩ => by
        have haddr_lt : signedChunkAddrVal ch st < cnt := by
          have := msbVal_lt (ch.a :: ch.rest) (preSt st); rw [hpre_addr] at this; exact this
        have haddr_same : msbVal (ch.a :: ch.rest)
            (setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
              (xorWordBasis true tmp (tbl3 (signedChunkAddrVal ch st) haddr_lt) h3 (preSt st))) =
            signedChunkAddrVal ch st := by
          rw [msbVal_congr (ch.a :: ch.rest) _ (preSt st) (fun u hu => by
            rw [setRegVal_outside yReg _ _ u (hnot_y u (by rcases List.mem_cons.mp hu with rfl | hm <;> simp [*])),
              xorWordBasis_outside true tmp _ h3 (preSt st) u (hnot_tmp u (by rcases List.mem_cons.mp hu with rfl | hm <;> simp [*]))]), hpre_addr]
        refine ⟨by rw [setRegVal_outside yReg _ _ q (hnot_y q (by simp)), xorWordBasis_outside true tmp _ h3 (preSt st) q (hnot_tmp q (by simp))]; exact (hpre_out st q (hnot_pre q (by simp)).1 (hnot_pre q (by simp)).2).trans hq0,
          by rw [setRegVal_outside yReg _ _ y (hnot_y y (by simp)), xorWordBasis_outside true tmp _ h3 (preSt st) y (hnot_tmp y (by simp))]; exact (hpre_out st y (hnot_pre y (by simp)).1 (hnot_pre y (by simp)).2).trans hy0,
          by rw [setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp)), xorWordBasis_outside true tmp _ h3 (preSt st) cl0 (hnot_tmp cl0 (by simp))]; exact (hpre_out st cl0 (hnot_pre cl0 (by simp)).1 (hnot_pre cl0 (by simp)).2).trans hc0,
          by rw [setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp)), xorWordBasis_outside true tmp _ h3 (preSt st) cl1 (hnot_tmp cl1 (by simp))]; exact (hpre_out st cl1 (hnot_pre cl1 (by simp)).1 (hnot_pre cl1 (by simp)).2).trans hc1,
          fun w hw => by
            have hwc : w ∈ carry := List.mem_of_mem_take hw
            rw [setRegVal_outside yReg _ _ w (hnot_y w (by simp [hwc])), xorWordBasis_outside true tmp _ h3 (preSt st) w (hnot_tmp w (by simp [hwc]))]
            exact (hpre_out st w (hnot_pre w (by simp [hwc])).1 (hnot_pre w (by simp [hwc])).2).trans (hca w hwc),
          fun i => by
            have hwi_tmp : tmp[i.val]'i.isLt ∈ tmp := List.getElem_mem i.isLt
            rw [setRegVal_outside yReg _ _ (tmp[i.val]'i.isLt) (hnot_y _ (by simp [hwi_tmp])),
              xorWordBasis_mem_zero tmp htmp_nd _ h3 (preSt st)
                (fun u hu => (hpre_out st u (hnot_pre u (by simp [hu])).1 (hnot_pre u (by simp [hu])).2).trans (htmp0 u hu)) i]
            have htbl3_eq : ∀ {v1 v2} (h1 : v1 < cnt) (h2 : v2 < cnt), v1 = v2 → tbl3 v1 h1 = tbl3 v2 h2 := by
              rintro _ _ _ _ rfl; rfl
            exact congrArg h3 (congrFun (htbl3_eq _ _ haddr_same.symm) i)⟩)
      (fun h3 _ st _ _ _ _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
        refine ⟨?_, rfl⟩
        funext u
        by_cases hu : u ∈ tmp
        · rw [zeroWires_mem tmp _ u hu, setRegVal_outside yReg _ _ u (hnot_y u (by simp [hu])),
            hpre_out st u (hnot_pre u (by simp [hu])).1 (hnot_pre u (by simp [hu])).2, htmp0 u hu]
        · rw [zeroWires_outside tmp _ u hu]
          by_cases huy : u ∈ yReg
          · exact setRegVal_mem_indep yReg _ _ _ u huy
          · rw [setRegVal_outside yReg _ _ u huy, setRegVal_outside yReg _ _ u huy,
              xorWordBasis_outside true tmp _ h3 (preSt st) u hu])
  -- Stage 5: `pPost` restores `ch.a :: ch.rest` and `ch.neg` back to `st`!
  have hp05 : CatHistSim y read
      ((((((((Straight.gate (n := n) (start := s) (.literal (.X ch.neg)) .done).append (ctrlNotReg ch.neg (ch.a :: ch.rest))).append
        (clAddModP cl0 cl1 s base base)).append
        (clAffineTableP cl0 cl1 cnt s1a (clAddModPOut s) (castVec (by omega) base))).append
        (clQromLoad q y ch.a ch.rest (carry.take ch.rest.length) tmp tbl)).append
        (if subMode then
            ((Straight.gate (n := n) (start := s2) (.literal (.X ch.neg)) .done).append
              (winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
              (.gate (.literal (.X ch.neg)) .done)
          else winAddSignedProg q y fk fw ch.neg tmp yReg carry cout cin zpad)).append
        (clQromClearAnf q y cl0 cl1 ch.a ch.rest (carry.take (anfTotalAnc w)) tmp tbl3)).append
        ((ctrlNotReg ch.neg (ch.a :: ch.rest)).append (.gate (.literal (.X ch.neg)) .done))) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedSigned fk fw (signedChunkEffNeg subMode ch st)
          (signedChunkTmpVal ch (clVecVal base h) st) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st) st)
      (fun _ _ => false) := by
    have hpPost_sim : ∀ (h4 : Fin s4 → Bool),
        CatHistSim y read ((ctrlNotReg (n := n) (s := s4) ch.neg (ch.a :: ch.rest)).append (.gate (.literal (.X ch.neg)) .done)) h4
          (fun _ => True) (fun _ _ => True)
          (fun _ st => (flipWires (st ch.neg) (ch.a :: ch.rest) st)[ch.neg ↦ !(flipWires (st ch.neg) (ch.a :: ch.rest) st) ch.neg])
          (fun _ _ => false) := fun h4 =>
      CatHistSim.seq (ctrlNotReg_sim y ch.neg (ch.a :: ch.rest) hy_ne_neg hy_naddr hneg_naddr read h4)
        (fun h4' _ _ => singleX_sim y ch.neg hy_ne_neg read h4')
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
    refine CatHistSim.seq hp04 (fun h4 _ _ => hpPost_sim h4)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv) (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ st _ _ _ _ _ => by
        refine ⟨?_, rfl⟩
        funext u
        by_cases huy : u ∈ yReg
        · have hne_n : u ≠ ch.neg := (hnot_pre u (by simp [huy])).1
          have hna : u ∉ ch.a :: ch.rest := (hnot_pre u (by simp [huy])).2
          simp only [upd, if_neg hne_n, flipWires_outside _ _ _ u hna]
          exact setRegVal_mem_indep yReg _ _ _ u huy
        · have hneg_s : (setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st) (preSt st)) ch.neg = (preSt st) ch.neg :=
            setRegVal_outside yReg _ _ ch.neg (hnot_y ch.neg (by simp))
          rw [hneg_s, setRegVal_outside yReg _ _ u huy]
          by_cases hun : u = ch.neg
          · subst hun; simp only [upd, ↓reduceIte]; rw [flipWires_outside _ _ _ ch.neg hneg_naddr, hneg_s, hpre_neg, Bool.not_not]
          · simp only [upd, if_neg hun]
            by_cases hua : u ∈ ch.a :: ch.rest
            · have hf1 := hpre_invol st
              have hfu := congrFun hf1 u
              simp only [upd, if_neg hun] at hfu
              rw [← hfu]
              cases hn : preSt st ch.neg
              · simp only [flipWires_false, setRegVal_outside yReg _ _ u huy]
              · rw [flipWires_mem (ch.a :: ch.rest) haddr_nd _ u hua, flipWires_mem (ch.a :: ch.rest) haddr_nd _ u hua,
                  setRegVal_outside yReg _ _ u huy]
            · rw [flipWires_outside _ _ _ u hua, setRegVal_outside yReg _ _ u huy, hpre_out st u hun hua])
  -- Stage 6: `clMul2PowModP` advances `base`
  have hsp5 := clMul2PowModP_spec (n := n) cl0 cl1 hne (w + 1) s4 (castVec (by omega) base)
  have hp06 := CatHistSim.seq hp05
    (fun h4 _ _ => CatHistSim.ofClSpec hcl0y hcl1y hsp5 read h4)
    (fun h4 h5 hpr4 _ _ hmul => by
      have hb4 : clVecVal (castVec (show s ≤ s4 by omega) base) h4 = clVecVal base h := clVecVal_castVec _ base h h4 hpr4
      exact (hmul (by rw [hb4]; exact hbase_lt)).trans (by rw [hb4]))
    (fun _ _ _ _ _ hv => hv)
    (fun _ _ st _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _, _, _⟩ =>
      ⟨(setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp))).trans hc0,
       (setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp))).trans hc1⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  unfold yBlindSignedChunk; dsimp only
  refine (CatHistSim.castEnd _ hp06).weaken ?_ (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  intro h' _ hm
  have hcongr : clVecVal (yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base) h' =
      clVecVal (clMul2PowModPOut (w + 1) s4 (castVec (by omega) base))
        (fun j => h' (Fin.cast (by unfold signedChunkStepLen; dsimp only [s4, s3, s2, s1, s1a, w, cnt]; omega) j)) := by
    unfold yBlindSignedChunkBaseOut
    exact clVecVal_fin_cast _ _ (clMul2PowModPOut (w + 1) s4 (castVec (by omega) base)) h'
  rw [hcongr, hm]

attribute [local irreducible] signedChunkStepLen yBlindSignedChunk

/-- Total endpoint increment of `yBlindSignedChunksLoop`. -/
def signedChunksTotalLen (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    List SignedChunk → Nat
  | [] => 0
  | ch :: cs => signedChunkStepLen fk fw tmp yReg carry cout cin zpad ch.rest.length +
      signedChunksTotalLen fk fw tmp yReg carry cout cin zpad cs

/-- Recursive loop over signed Booth chunks (`yBlindSignedChunksLoop`). -/
def yBlindSignedChunksLoop {n : Nat} (q y cl0 cl1 : Wire) (subMode : Bool) (fk fw : Nat)
    (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    (chunks : List SignedChunk) → (s : Nat) → ClVec 256 s →
    Straight n s (s + signedChunksTotalLen fk fw tmp yReg carry cout cin zpad chunks)
  | [], s, _ => castStraight (by simp [signedChunksTotalLen]) (.done : Straight n s s)
  | ch :: cs, s, base =>
    let step := yBlindSignedChunk (n := n) q y cl0 cl1 subMode fk fw ch tmp yReg carry cout cin zpad base
    let base' := yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base
    let restProg := yBlindSignedChunksLoop q y cl0 cl1 subMode fk fw tmp yReg carry cout cin zpad cs _ base'
    castStraight (by simp only [signedChunksTotalLen]; omega) (step.append restProg)

def yBlindSignedChunksLoopBaseOut (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) :
    (chunks : List SignedChunk) → (s : Nat) → ClVec 256 s →
    ClVec 256 (s + signedChunksTotalLen fk fw tmp yReg carry cout cin zpad chunks)
  | [], s, base => fun i => Fin.cast (by simp [signedChunksTotalLen]) (base i)
  | ch :: cs, s, base =>
    let base' := yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base
    fun i => Fin.cast (by simp only [signedChunksTotalLen]; omega)
      (yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad cs _ base' i)

/-- Recursive goodness predicate across all signed chunks. -/
def GoodSignedChunks (subMode : Bool) (fk fw : Nat) : List SignedChunk → Nat → Nat → BasisState → Prop
  | [], _, _, _ => True
  | ch :: cs, baseVal, yVal, st =>
    GoodWindowedSigned fk fw (signedChunkEffNeg subMode ch st) (signedChunkTmpVal ch baseVal st) yVal ∧
    GoodSignedChunks subMode fk fw cs ((2 ^ (ch.rest.length + 2) * baseVal) % ECDSAAdd.p)
      (signedChunkNextY subMode ch baseVal yVal st) st

instance instDecidableGoodSignedChunks (subMode : Bool) (fk fw : Nat) :
    ∀ (chunks : List SignedChunk) (baseVal yVal : Nat) (st : BasisState),
      Decidable (GoodSignedChunks subMode fk fw chunks baseVal yVal st)
  | [], _, _, _ => isTrue trivial
  | ch :: cs, baseVal, yVal, st =>
    letI := instDecidableGoodSignedChunks subMode fk fw cs ((2 ^ (ch.rest.length + 2) * baseVal) % ECDSAAdd.p)
      (signedChunkNextY subMode ch baseVal yVal st) st
    inferInstanceAs (Decidable (_ ∧ _))

/-- Pure modular-arithmetic effect of `yBlindSignedChunksLoop` in `ZMod pMod` (parametric over `pMod`!). -/
private theorem signedChunk_delta_fp (pMod : Nat) [NeZero pMod] (subMode : Bool) (ch : SignedChunk)
    (baseVal yVal : Nat) (st : BasisState) (hy : yVal < pMod) :
    let w := ch.rest.length + 1
    let effNeg := signedChunkEffNeg subMode ch st
    let tmpVal := ((2 * signedChunkAddrVal ch st + 1) * baseVal) % pMod
    let nextY := if effNeg then (yVal + pMod - tmpVal) % pMod else (yVal + tmpVal) % pMod
    (nextY : ZMod pMod) =
      if subMode then (yVal : ZMod pMod) - ((2 * (ch.uVal st : ZMod pMod) - ((2 ^ (w + 1) - 1 : Nat) : ZMod pMod)) * (baseVal : ZMod pMod))
      else (yVal : ZMod pMod) + ((2 * (ch.uVal st : ZMod pMod) - ((2 ^ (w + 1) - 1 : Nat) : ZMod pMod)) * (baseVal : ZMod pMod)) := by
  intro w effNeg tmpVal nextY
  have htmp_lt : tmpVal < pMod := Nat.mod_lt _ (NeZero.pos pMod)
  have hlow_lt : msbVal (ch.a :: ch.rest) st < 2 ^ w := by simpa [w] using msbVal_lt (ch.a :: ch.rest) st
  have hpow_ge : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hpow2_eq : (2 ^ (w + 1) : Nat) = 2 * 2 ^ w := by rw [pow_succ']
  have hpow2_ge : 1 ≤ 2 ^ (w + 1) := by omega
  have hnext_fp : (nextY : ZMod pMod) = if effNeg then (yVal : ZMod pMod) - (tmpVal : ZMod pMod) else (yVal : ZMod pMod) + (tmpVal : ZMod pMod) := by
    dsimp only [nextY]; split_ifs
    · rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
    · rw [ZMod.natCast_mod, Nat.cast_add]
  have htmp_fp : (tmpVal : ZMod pMod) = (2 * (signedChunkAddrVal ch st : ZMod pMod) + 1) * (baseVal : ZMod pMod) := by
    dsimp only [tmpVal]; rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rw [hnext_fp, htmp_fp]
  have hu_eq : (ch.uVal st : ZMod pMod) = (if st ch.neg then ((2 ^ w : Nat) : ZMod pMod) else 0) + (msbVal (ch.a :: ch.rest) st : ZMod pMod) := by
    rw [SignedChunk.uVal_eq, Nat.cast_add]; cases st ch.neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, w]
  have h2m1 : ((2 ^ (w + 1) - 1 : Nat) : ZMod pMod) = 2 * ((2 ^ w : Nat) : ZMod pMod) - 1 := by
    rw [Nat.cast_sub hpow2_ge, hpow2_eq, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  dsimp only [effNeg, signedChunkEffNeg, signedChunkAddrVal]
  cases hn : st ch.neg with
  | true =>
    simp only [hn, Bool.not_true, ↓reduceIte] at hu_eq ⊢
    dsimp only [w] at hu_eq h2m1 ⊢
    cases subMode <;> simp only [Bool.false_eq_true, ↓reduceIte, hu_eq, h2m1] <;> ring
  | false =>
    simp only [hn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hu_eq ⊢
    have hflip_cast : ((2 ^ (ch.rest.length + 1) - 1 - msbVal (ch.a :: ch.rest) st : Nat) : ZMod pMod) =
        ((2 ^ (ch.rest.length + 1) : Nat) : ZMod pMod) - 1 - (msbVal (ch.a :: ch.rest) st : ZMod pMod) := by
      rw [Nat.cast_sub (by dsimp only [w] at hlow_lt; omega), Nat.cast_sub (by dsimp only [w] at hpow_ge; exact hpow_ge), Nat.cast_one]
    dsimp only [w] at hu_eq h2m1 ⊢
    cases subMode <;> simp only [Bool.false_eq_true, ↓reduceIte, hu_eq, h2m1, hflip_cast] <;> ring

/-- Pure modular-arithmetic loop transition for `yBlindSignedChunksLoop`. -/
def signedChunksAfterY (subMode : Bool) (chunks : List SignedChunk) (baseVal yVal : Nat) (st : BasisState) : Nat :=
  let delta := (2 * signedChunksVal chunks st + 1 : Nat) -- placeholder unused; compute via `ZMod` exact formula below!
  match chunks with
  | [] => yVal % ECDSAAdd.p
  | ch :: cs => signedChunksAfterY subMode cs ((2 ^ (ch.rest.length + 2) * baseVal) % ECDSAAdd.p)
      (signedChunkNextY subMode ch baseVal yVal st) st

theorem signedChunksAfterY_fp (subMode : Bool) :
    ∀ (chunks : List SignedChunk) (baseVal yVal : Nat) (st : BasisState),
      yVal < ECDSAAdd.p →
      (signedChunksAfterY subMode chunks baseVal yVal st : ECDSAAdd.Fp) =
        if subMode then
          (yVal : ECDSAAdd.Fp) - ((2 * (signedChunksVal chunks st : ECDSAAdd.Fp) - ((2 ^ signedChunksBits chunks - 1 : Nat) : ECDSAAdd.Fp)) * (baseVal : ECDSAAdd.Fp))
        else
          (yVal : ECDSAAdd.Fp) + ((2 * (signedChunksVal chunks st : ECDSAAdd.Fp) - ((2 ^ signedChunksBits chunks - 1 : Nat) : ECDSAAdd.Fp)) * (baseVal : ECDSAAdd.Fp)) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hcombine : ∀ (pMod : Nat) [NeZero pMod] (subM : Bool) (y b u1 u2 pw1 pw2 : Nat),
      1 ≤ pw1 → 1 ≤ pw2 →
      let s1 := if subM then (y : ZMod pMod) - (2 * (u1 : ZMod pMod) - ((pw1 - 1 : Nat) : ZMod pMod)) * (b : ZMod pMod)
                else (y : ZMod pMod) + (2 * (u1 : ZMod pMod) - ((pw1 - 1 : Nat) : ZMod pMod)) * (b : ZMod pMod)
      let s2 := if subM then s1 - (2 * (u2 : ZMod pMod) - ((pw2 - 1 : Nat) : ZMod pMod)) * (((pw1 * b) % pMod : Nat) : ZMod pMod)
                else s1 + (2 * (u2 : ZMod pMod) - ((pw2 - 1 : Nat) : ZMod pMod)) * (((pw1 * b) % pMod : Nat) : ZMod pMod)
      s2 = if subM then (y : ZMod pMod) - (2 * ((u1 + pw1 * u2 : Nat) : ZMod pMod) - ((pw1 * pw2 - 1 : Nat) : ZMod pMod)) * (b : ZMod pMod)
           else (y : ZMod pMod) + (2 * ((u1 + pw1 * u2 : Nat) : ZMod pMod) - ((pw1 * pw2 - 1 : Nat) : ZMod pMod)) * (b : ZMod pMod) := by
    intro pMod _ subM y b u1 u2 pw1 pw2 h1 h2
    have h12 : 1 ≤ pw1 * pw2 := Nat.mul_pos h1 h2
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h12, Nat.cast_one]
    cases subM <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  intro chunks; induction chunks with
  | nil =>
    intro baseVal yVal st hy
    have h0 : (yVal : ECDSAAdd.Fp) - ((2 * (0 : ECDSAAdd.Fp) - ((1 - 1 : Nat) : ECDSAAdd.Fp)) * (baseVal : ECDSAAdd.Fp)) = (yVal : ECDSAAdd.Fp) ∧
        (yVal : ECDSAAdd.Fp) + ((2 * (0 : ECDSAAdd.Fp) - ((1 - 1 : Nat) : ECDSAAdd.Fp)) * (baseVal : ECDSAAdd.Fp)) = (yVal : ECDSAAdd.Fp) := by
      simp
    simp only [signedChunksAfterY, Nat.mod_eq_of_lt hy, signedChunksVal, signedChunksBits, pow_zero, Nat.cast_zero]
    cases subMode <;> simp [h0]
  | cons ch cs ih =>
    intro baseVal yVal st hy
    rw [signedChunksAfterY]
    have hnext_lt : signedChunkNextY subMode ch baseVal yVal st < ECDSAAdd.p := by
      unfold signedChunkNextY; split_ifs <;> exact Nat.mod_lt _ p_pos
    rw [ih _ _ st hnext_lt]
    have hstep := signedChunk_delta_fp ECDSAAdd.p subMode ch baseVal yVal st hy
    change (signedChunkNextY subMode ch baseVal yVal st : ECDSAAdd.Fp) = _ at hstep
    rw [hstep]
    simp only [signedChunksVal, signedChunksBits]
    rw [show ch.rest.length + 1 + 1 = ch.rest.length + 2 by omega,
        show 2 ^ (ch.rest.length + 2 + signedChunksBits cs) = 2 ^ (ch.rest.length + 2) * 2 ^ signedChunksBits cs from pow_add 2 _ _]
    have hc := hcombine ECDSAAdd.p subMode yVal baseVal (ch.uVal st) (signedChunksVal cs st)
      (2 ^ (ch.rest.length + 2)) (2 ^ signedChunksBits cs) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    cases subMode <;> simpa only [Bool.false_eq_true, ↓reduceIte] using hc

theorem signedChunksAfterY_lt (subMode : Bool) (chunks : List SignedChunk) (baseVal yVal : Nat) (st : BasisState) :
    signedChunksAfterY subMode chunks baseVal yVal st < ECDSAAdd.p := by
  cases chunks with
  | nil => exact Nat.mod_lt _ p_pos
  | cons ch cs => exact signedChunksAfterY_lt subMode cs _ _ st

theorem yBlindSignedChunksLoop_wf {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (chunks : List SignedChunk)
    (hchunks_len : ∀ ch ∈ chunks, ch.rest.length ≤ 5)
    (hchunks_nd : ∀ ch ∈ chunks,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup) :
    ∀ (s : Nat) (base : ClVec 256 s),
      (yBlindSignedChunksLoop (n := n) q y cl0 cl1 subMode fk fw tmp yReg carry cout cin zpad chunks s base).WellFormed := by
  induction chunks with
  | nil => intro s base; simp [yBlindSignedChunksLoop, castStraight, Straight.WellFormed]
  | cons ch cs ih =>
    intro s base
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
      rintro _ _ rfl _; rfl
    simp only [yBlindSignedChunksLoop, hcast]
    exact YBlindingQrom.straight_append_wf
      (yBlindSignedChunk_wf q y cl0 cl1 hne subMode fk fw ch tmp yReg carry cout cin zpad base
        hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self) (hchunks_nd ch List.mem_cons_self))
      (ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
          (fun c hc => hchunks_nd c (List.mem_cons_of_mem _ hc)) _ _)

theorem yBlindSignedChunksLoop_tCount {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (chunks : List SignedChunk) (hchunks_len : ∀ ch ∈ chunks, ch.rest.length ≤ 5)
    (read : ConstantBit n → Bool) :
    ∀ (s : Nat) (base : ClVec 256 s) (h : Fin s → Bool),
      ((yBlindSignedChunksLoop (n := n) q y cl0 cl1 subMode fk fw tmp yReg carry cout cin zpad chunks s base).instantiate read h).tCount ≤
        (chunks.map (fun ch =>
          4 * (2 ^ (ch.rest.length + 1) - 2) + 4 * (256 + (fw - 1) + fk) + 4 * anfTotalAnc (ch.rest.length + 1))).sum := by
  induction chunks with
  | nil => intro s base h; simp [yBlindSignedChunksLoop, castStraight, Straight.instantiate, AdaptiveCircuit.tCount]
  | cons ch cs ih =>
    intro s base h
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by
      rintro _ _ rfl _; rfl
    simp only [yBlindSignedChunksLoop, hcast, List.map_cons, List.sum_cons]
    exact YBlindingQrom.straight_append_tCount_le _ _ read h _ _
      (yBlindSignedChunk_tCount q y cl0 cl1 hne subMode fk fw ch tmp yReg carry cout cin zpad base
        hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self) read h)
      (fun h1 => ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc)) _ _ h1)

theorem yBlindSignedChunksLoop_removed {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hcar : carry.length = 256) (chunks : List SignedChunk) (hchunks_len : ∀ ch ∈ chunks, ch.rest.length ≤ 5) :
    ∀ (s : Nat) (base : ClVec 256 s),
      removed 21 (yBlindSignedChunksLoop (n := n) q y cl0 cl1 subMode fk fw tmp yReg carry cout cin zpad chunks s base) = 0 := by
  induction chunks with
  | nil => intro s base; rfl
  | cons ch cs ih =>
    intro s base
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by
      rintro _ _ rfl _; rfl
    simp only [yBlindSignedChunksLoop, hcast]
    rw [YBlindingQrom.straight_append_removed,
      yBlindSignedChunk_removed q y cl0 cl1 hne subMode fk fw ch tmp yReg carry cout cin zpad base hcar (hchunks_len ch List.mem_cons_self),
      ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc)) _ _]

theorem yBlindSignedChunksLoop_wires {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S)
    (chunks : List SignedChunk)
    (hchunks_len : ∀ ch ∈ chunks, ch.rest.length ≤ 5)
    (hchunks_sub : ∀ ch ∈ chunks, ch.neg ∈ S ∧ ch.a ∈ S ∧ ch.rest ⊆ S) :
    ∀ (s : Nat) (base : ClVec 256 s),
      ChallengeMigration.straightWires
        (yBlindSignedChunksLoop (n := n) q y cl0 cl1 subMode fk fw tmp yReg carry cout cin zpad chunks s base) ⊆ S := by
  induction chunks with
  | nil => intro s base u hu; simp [yBlindSignedChunksLoop, castStraight, ChallengeMigration.straightWires] at hu
  | cons ch cs ih =>
    intro s base u hu
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1),
        ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
      rintro _ _ rfl _; rfl
    simp only [yBlindSignedChunksLoop, hcast] at hu
    rw [straightWires_append, List.mem_append] at hu
    rcases hu with hu | hu
    · have hc := hchunks_sub ch List.mem_cons_self
      exact yBlindSignedChunk_wires q y cl0 cl1 hne subMode fk fw ch tmp yReg carry S cout cin zpad base
        hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self) hq hyS hcl0 hcl1 hc.1 hc.2.1 hc.2.2 hsub hu
    · exact ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
        (fun c hc => hchunks_sub c (List.mem_cons_of_mem _ hc)) _ _ hu

theorem yBlindSignedChunksLoop_slots {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (chunks : List SignedChunk) (hchunks_len : ∀ ch ∈ chunks, ch.rest.length ≤ 5) :
    ∀ (s : Nat) (base : ClVec 256 s),
      (yBlindSignedChunksLoop (n := n) q y cl0 cl1 subMode fk fw tmp yReg carry cout cin zpad chunks s base).gateSlots ≤
        chunks.length * (6 * (3589 + 3589 * 64 + 3589 * 7) + (64 * 256 + 100 * 63) +
          (514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
          (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) + 20) := by
  induction chunks with
  | nil => intro s base; simp [yBlindSignedChunksLoop, castStraight, Straight.gateSlots]
  | cons ch cs ih =>
    intro s base
    have hcast : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by
      rintro _ _ rfl _; rfl
    simp only [yBlindSignedChunksLoop, hcast, straight_append_gateSlots, List.length_cons]
    have hw := hchunks_len ch List.mem_cons_self
    have h1 := yBlindSignedChunk_slots (n := n) q y cl0 cl1 hne subMode fk fw ch tmp yReg carry cout cin zpad base
      hfk hfw_lo hfw_hi htmp hy hcar hw
    have h2 := ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
      (s + signedChunkStepLen fk fw tmp yReg carry cout cin zpad ch.rest.length)
      (yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base)
    have hpow : 2 ^ (ch.rest.length + 1) ≤ 64 :=
      show 2 ^ (ch.rest.length + 1) ≤ 2 ^ 6 from Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hmob : mobiusLen (ch.rest.length + 1) ≤ mobiusLen 6 := by
      have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
          ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
      rcases hcases with h | h | h | h | h | h <;> simp [h, mobiusLen]
    have hanc : anfTotalAnc (ch.rest.length + 1) ≤ 8 := by
      have hcases : ch.rest.length = 0 ∨ ch.rest.length = 1 ∨ ch.rest.length = 2 ∨
          ch.rest.length = 3 ∨ ch.rest.length = 4 ∨ ch.rest.length = 5 := by omega
      rcases hcases with h | h | h | h | h | h <;> simp [h, anfTotalAnc, anfHalfAnc]
    have hsucc : (cs.length + 1) * (6 * (3589 + 3589 * 64 + 3589 * 7) + (64 * 256 + 100 * 63) +
        (514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) + 20) =
      cs.length * (6 * (3589 + 3589 * 64 + 3589 * 7) + (64 * 256 + 100 * 63) +
        (514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) + 20) +
      (6 * (3589 + 3589 * 64 + 3589 * 7) + (64 * 256 + 100 * 63) +
        (514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) + 20) := by ring
    omega

theorem yBlindSignedChunksLoop_sim {n : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (subMode : Bool) (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hy_nd : yReg.Nodup)
    (chunks : List SignedChunk)
    (hchunks_len : ∀ ch ∈ chunks, ch.rest.length ≤ 5)
    (hchunks_nd : ∀ ch ∈ chunks,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) :
    ∀ (s : Nat) (base : ClVec 256 s) (h : Fin s → Bool),
      clVecVal base h < ECDSAAdd.p →
      CatHistSim y read
        (yBlindSignedChunksLoop (n := n) q y cl0 cl1 subMode fk fw tmp yReg carry cout cin zpad chunks s base) h
        (fun h' => clVecVal (yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad chunks s base) h' =
          (2 ^ signedChunksBits chunks * clVecVal base h) % ECDSAAdd.p)
        (fun _ st =>
          st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
          st cout = false ∧ st cin = false ∧ st zpad = false ∧
          (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
          ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
          GoodSignedChunks subMode fk fw chunks (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
        (fun _ st => setRegVal yReg (signedChunksAfterY subMode chunks (clVecVal base h) (ECDSAAdd.regValue yReg st) st) st)
        (fun _ _ => false) := by
  induction chunks with
  | nil =>
    intro s base h hbase_lt
    unfold yBlindSignedChunksLoop
    refine (CatHistSim.castEnd _ (CatHistSim.ofDone y read h)).weaken
      (fun h' _ heq => by
        have hc : clVecVal (yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad List.nil s base) h' = clVecVal base h := by
          subst heq; apply clVecVal_congr_end; intro i; rfl
        rw [hc]; simp [signedChunksBits, Nat.mod_eq_of_lt hbase_lt])
      (fun _ _ _ _ => trivial)
      (fun _ st _ _ ⟨_, _, _, _, _, _, _, _, _, hylt, _⟩ => ⟨by
        simp only [signedChunksAfterY, Nat.mod_eq_of_lt hylt]
        exact setRegVal_of_basis yReg hy_nd (ECDSAAdd.regValue yReg st) (by rw [hy]; exact hylt.trans p_lt_two256) st st rfl (fun _ _ => rfl), rfl⟩)
  | cons ch cs ih =>
    intro s base h hbase_lt
    have hnd0 := hchunks_nd ch List.mem_cons_self
    have hcnt0 := List.nodup_iff_count.mp hnd0
    have hnot_y0 : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ carry), u ∉ yReg :=
      fun u hu hmy => by
        have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt0 u
        simp only [List.count_cons, List.count_append] at h1 h3; omega
    have hcongr_chunks : ∀ (l : List SignedChunk),
        (∀ c ∈ l, ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ yReg) →
        ∀ (bVal yVal newY : Nat) (st : BasisState),
          (GoodSignedChunks subMode fk fw l bVal yVal (setRegVal yReg newY st) ↔ GoodSignedChunks subMode fk fw l bVal yVal st) ∧
          signedChunksAfterY subMode l bVal yVal (setRegVal yReg newY st) = signedChunksAfterY subMode l bVal yVal st := by
      intro l; induction l with
      | nil => intro _ _ _ _ _; exact ⟨Iff.rfl, rfl⟩
      | cons c ctl ihl =>
        intro hd bVal yVal newY st
        have hneg_eq : (setRegVal yReg newY st) c.neg = st c.neg :=
          setRegVal_outside yReg newY st c.neg (hd c List.mem_cons_self c.neg List.mem_cons_self)
        have hmsb_eq : msbVal (c.a :: c.rest) (setRegVal yReg newY st) = msbVal (c.a :: c.rest) st :=
          msbVal_congr _ _ _ (fun u hu => setRegVal_outside yReg newY st u (hd c List.mem_cons_self u (List.mem_cons_of_mem _ hu)))
        have heff : signedChunkEffNeg subMode c (setRegVal yReg newY st) = signedChunkEffNeg subMode c st := by
          simp [signedChunkEffNeg, hneg_eq]
        have htmp_eq : signedChunkTmpVal c bVal (setRegVal yReg newY st) = signedChunkTmpVal c bVal st := by
          simp [signedChunkTmpVal, signedChunkAddrVal, hneg_eq, hmsb_eq]
        have hnxt_eq : signedChunkNextY subMode c bVal yVal (setRegVal yReg newY st) = signedChunkNextY subMode c bVal yVal st := by
          simp [signedChunkNextY, heff, htmp_eq]
        have hrec := ihl (fun c' hc' => hd c' (List.mem_cons_of_mem _ hc')) ((2 ^ (c.rest.length + 2) * bVal) % ECDSAAdd.p) (signedChunkNextY subMode c bVal yVal st) newY st
        exact ⟨by simp only [GoodSignedChunks, heff, htmp_eq, hnxt_eq]; exact and_congr_right (fun _ => hrec.1),
               by simp only [signedChunksAfterY, hnxt_eq]; exact hrec.2⟩
    have hdisj_cs : ∀ c ∈ cs, ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ yReg := fun c hc u hu hmy => by
      have hcntc := List.nodup_iff_count.mp (hchunks_nd c (List.mem_cons_of_mem _ hc))
      have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcntc u
      simp only [List.count_cons, List.count_append] at h1 h3; omega
    have hstep := yBlindSignedChunk_sim (n := n) q y cl0 cl1 hne subMode fk fw ch tmp yReg carry cout cin zpad base
      hfk hfw_lo hfw_hi htmp hy hcar (hchunks_len ch List.mem_cons_self) hnd0 read h hbase_lt
    have hseq := CatHistSim.seq hstep
      (fun h1 _ hbase1 => ih (fun c hc => hchunks_len c (List.mem_cons_of_mem _ hc))
        (fun c hc => hchunks_nd c (List.mem_cons_of_mem _ hc))
        (s + signedChunkStepLen fk fw tmp yReg carry cout cin zpad ch.rest.length)
        (yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base) h1
        (by rw [hbase1]; exact Nat.mod_lt _ p_pos))
      (Hout := fun h2 =>
        clVecVal (yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad cs
          (s + signedChunkStepLen fk fw tmp yReg carry cout cin zpad ch.rest.length)
          (yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base)) h2 =
          (2 ^ signedChunksBits (ch :: cs) * clVecVal base h) % ECDSAAdd.p)
      (Vout := fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodSignedChunks subMode fk fw (ch :: cs) (clVecVal base h) (ECDSAAdd.regValue yReg st) st)
      (Fout := fun _ st =>
        setRegVal yReg (signedChunksAfterY subMode (ch :: cs) (clVecVal base h) (ECDSAAdd.regValue yReg st) st) st)
      (Pout := fun _ _ => false)
      (fun h1 h2 _ _ hbase1 hbase2 => by
        dsimp only
        rw [hbase2, hbase1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        simp only [signedChunksBits, pow_add]
        exact congrArg (· % ECDSAAdd.p) (by ring))
      (fun _ _ _ _ _ ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc⟩ =>
        ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc.1⟩)
      (fun h1 _ st _ _ hbase1 ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgc⟩ => by
        have hnxt_lt : signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st < ECDSAAdd.p := by
          unfold signedChunkNextY; split_ifs <;> exact Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st) st) =
            signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hnxt_lt.trans p_lt_two256)]
        refine ⟨(setRegVal_outside yReg _ _ q (hnot_y0 q (by simp))).trans hq0,
          (setRegVal_outside yReg _ _ y (hnot_y0 y (by simp))).trans hy0,
          (setRegVal_outside yReg _ _ cl0 (hnot_y0 cl0 (by simp))).trans hc0,
          (setRegVal_outside yReg _ _ cl1 (hnot_y0 cl1 (by simp))).trans hc1,
          (setRegVal_outside yReg _ _ cout (hnot_y0 cout (by simp))).trans hco,
          (setRegVal_outside yReg _ _ cin (hnot_y0 cin (by simp))).trans hci,
          (setRegVal_outside yReg _ _ zpad (hnot_y0 zpad (by simp))).trans hzp,
          fun w hw => (setRegVal_outside yReg _ _ w (hnot_y0 w (by simp [hw]))).trans (htmp0 w hw),
          fun w hw => (setRegVal_outside yReg _ _ w (hnot_y0 w (by simp [hw]))).trans (hca w hw),
          by rw [hry]; exact hnxt_lt,
          by rw [hbase1, hry, (hcongr_chunks cs hdisj_cs _ _ _ st).1]; exact hgc.2⟩)
      (fun h1 _ st _ _ hbase1 _ _ => by
        have hnxt_lt : signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st < ECDSAAdd.p := by
          unfold signedChunkNextY; split_ifs <;> exact Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg (signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st) st) =
            signedChunkNextY subMode ch (clVecVal base h) (ECDSAAdd.regValue yReg st) st := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hnxt_lt.trans p_lt_two256)]
        refine ⟨?_, rfl⟩
        dsimp only
        rw [setRegVal_setRegVal yReg hy_nd, hbase1, hry, (hcongr_chunks cs hdisj_cs _ _ _ st).2, signedChunksAfterY])
    unfold yBlindSignedChunksLoop
    refine (CatHistSim.castEnd _ hseq).weaken ?_ (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
    intro h' _ hm
    have hc : clVecVal (yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad (ch :: cs) s base) h' =
        clVecVal (yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad cs
            (s + signedChunkStepLen fk fw tmp yReg carry cout cin zpad ch.rest.length)
            (yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base))
          (fun j => h' (Fin.cast (by simp only [signedChunksTotalLen]; omega) j)) := by
      conv_lhs => unfold yBlindSignedChunksLoopBaseOut
      exact clVecVal_fin_cast _ _
        (yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad cs
          (s + signedChunkStepLen fk fw tmp yReg carry cout cin zpad ch.rest.length)
          (yBlindSignedChunkBaseOut fk fw tmp yReg carry cout cin zpad ch.rest.length s base)) h'
    rw [hc, hm]

attribute [local irreducible] signedChunksTotalLen yBlindSignedChunksLoop yBlindSignedChunksLoopBaseOut

/-! ### `yBlindDivPreV3`: Zero-`K0` Pre-DIV Y-Blinding (`16,428` Tof at `fk=34, fw=66`!) -/

def c1DivConst : Nat := 2 ^ 31 + 488

theorem c1DivConst_lt : c1DivConst < 2 ^ 32 := by unfold c1DivConst; decide

theorem c1DivConst_fp : (2 : ECDSAAdd.Fp) * (c1DivConst : ECDSAAdd.Fp) = ((2 ^ 256 - 1 : Nat) : ECDSAAdd.Fp) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have heq : 2 ^ 256 - 1 = ECDSAAdd.p + 2 * c1DivConst := by
    have hp := p_add_cNat; unfold cNat c1DivConst at *; omega
  rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_mul, Nat.cast_two]

def yBlindDivPreV3Len (fk fw : Nat) (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  (256 + mulBitsLen (natToBitsMSB 32 c1DivConst)) +
  exactRSubMeas tmp yReg carry cout cin zpad +
  4870 +
  signedChunksTotalLen fk fw tmp yReg carry cout cin zpad (splitSigned7_4 xReg)

attribute [local irreducible] yBlindDivPreV3Len

/-- Zero-`K0` Pre-DIV Y-blinding (`yBlindDivPreV3`): transforms `(X, Y) ↦ (X, (X * k + p - Y) % p)`
    using ONLY a single coin `kVec : ClVec 256 s` (ZERO `k0` coin!).
    - Stage 0: `C_K ← ((2^31 + 488) * k) % p` (`0` T-gates) + `yBlindExactRSub(C_K)` (`766` Tof, `0` failure).
    - Stage 1: `k_half ← div2ModP(k)` (`0` T-gates) + `36×7 + 1×4` signed Booth-7 chunks using `clQromClearAnf` (`15,662` Tof).
    - Total at `(fk=34, fw=66)`: **`16,428` Tof (`65,712` T-gates)**! -/
def yBlindDivPreV3 {n s : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (kVec : ClVec 256 s) :
    Straight n s (s + yBlindDivPreV3Len fk fw xReg tmp yReg carry cout cin zpad) :=
  let s1 := s + (256 + mulBitsLen (natToBitsMSB 32 c1DivConst))
  let p1 : Straight n s s1 :=
    castStraight (by omega) (clMulConstModP cl0 cl1 32 c1DivConst s kVec)
  let cKVec : ClVec 256 s1 := fun i => Fin.cast (by omega) (clMulConstModPOut 32 c1DivConst s i)
  let s2 := s1 + exactRSubMeas tmp yReg carry cout cin zpad
  let p2 : Straight n s1 s2 := yBlindExactRSub q y tmp yReg carry cout cin zpad htmp cKVec
  let s3 := s2 + 4870
  let p3 : Straight n s2 s3 := clDiv2ModP cl0 cl1 s2 (castVec (by omega) kVec)
  let p4 := yBlindSignedChunksLoop q y cl0 cl1 false fk fw tmp yReg carry cout cin zpad
    (splitSigned7_4 xReg) s3 (clDiv2ModPOut s2)
  castStraight (by unfold yBlindDivPreV3Len; dsimp only [s1, s2, s3]; omega)
    (((p1.append p2).append p3).append p4)

/-- Single-coin (`0` `k0`) goodness predicate for `yBlindDivPreV3`. -/
def GoodYBlindDivPreV3 (fk fw : Nat) (xReg : List Wire) (kVal yVal : Nat) (st : BasisState) : Prop :=
  let cK := (c1DivConst * kVal) % ECDSAAdd.p
  let y0 := (cK + ECDSAAdd.p - yVal) % ECDSAAdd.p
  let kHalf := (secp256k1_inv2 * kVal) % ECDSAAdd.p
  GoodSignedChunks false fk fw (splitSigned7_4 xReg) kHalf y0 st

instance instDecidableGoodYBlindDivPreV3 (fk fw : Nat) (xReg : List Wire) (kVal yVal : Nat) (st : BasisState) :
    Decidable (GoodYBlindDivPreV3 fk fw xReg kVal yVal st) := by
  unfold GoodYBlindDivPreV3; infer_instance

theorem yBlindDivPreV3_wf {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (kVec : ClVec 256 s) :
    (yBlindDivPreV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec).WellFormed := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hch_len : ∀ ch ∈ splitSigned7_4 xReg, ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 37 xReg ch hch).1; omega
  have hch_nd : ∀ ch ∈ splitSigned7_4 xReg,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := (splitSignedW_chunk_props 7 37 xReg ch hch).2 u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hcast : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    rintro _ _ _ rfl _; rfl
  unfold yBlindDivPreV3
  rw [hcast]
  let s1 := s + (256 + mulBitsLen (natToBitsMSB 32 c1DivConst))
  let s2 := s1 + exactRSubMeas tmp yReg carry cout cin zpad
  obtain ⟨_, hsd1, _, _⟩ := (clMulConstModP_spec (n := n) cl0 cl1 hne 32 c1DivConst s c1DivConst_lt kVec).exists_eval
  obtain ⟨_, hsd3, _, _⟩ := (clDiv2ModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) kVec)).exists_eval
  apply YBlindingQrom.straight_append_wf
  · apply YBlindingQrom.straight_append_wf
    · apply YBlindingQrom.straight_append_wf
      · rw [hcast]; exact hsd1.wf
      · exact yBlindExactRSub_wf q y tmp yReg carry cout cin zpad htmp _ hnd_win
    · exact hsd3.wf
  · exact yBlindSignedChunksLoop_wf q y cl0 cl1 hne false fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar _ hch_len hch_nd _ _

theorem yBlindDivPreV3_tCount {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (hx : xReg.length = 256) (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec : ClVec 256 s) (read : ConstantBit n → Bool) (h : Fin s → Bool) :
    ((yBlindDivPreV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec).instantiate read h).tCount ≤
      4 * 766 + 36 * (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) +
        (4 * 6 + 4 * (256 + (fw - 1) + fk) + 4 * 1) := by
  have hcast : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1) (hh : Fin s0 → Bool),
      ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by
    rintro _ _ _ rfl _ _; rfl
  have hch_len : ∀ ch ∈ splitSigned7_4 xReg, ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 37 xReg ch hch).1; omega
  unfold yBlindDivPreV3; rw [hcast]
  let s1 := s + (256 + mulBitsLen (natToBitsMSB 32 c1DivConst))
  let cKVec : ClVec 256 s1 := fun i => Fin.cast (by omega) (clMulConstModPOut 32 c1DivConst s i)
  let s2 := s1 + exactRSubMeas tmp yReg carry cout cin zpad
  have t1 : ((castStraight (show s + 256 + mulBitsLen (natToBitsMSB 32 c1DivConst) = s1 by omega)
      (clMulConstModP (n := n) cl0 cl1 32 c1DivConst s kVec)).instantiate read h).tCount ≤ 0 := by
    rw [hcast]; obtain ⟨_, hsd, _, _⟩ := (clMulConstModP_spec (n := n) cl0 cl1 hne 32 c1DivConst s c1DivConst_lt kVec).exists_eval; rw [hsd.t0]
  have t2 : ∀ h1, ((yBlindExactRSub (n := n) (s := s1) q y tmp yReg carry cout cin zpad htmp cKVec).instantiate read h1).tCount ≤ 4 * 766 := fun h1 =>
    yBlindExactRSub_tCount q y tmp yReg carry cout cin zpad htmp hy hcar cKVec read h1
  have t3 : ∀ h2, ((clDiv2ModP (n := n) cl0 cl1 s2 (castVec (by omega) kVec)).instantiate read h2).tCount ≤ 0 := fun h2 => by
    obtain ⟨_, hsd, _, _⟩ := (clDiv2ModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) kVec)).exists_eval; rw [hsd.t0]
  have t4 : ∀ h3, ((yBlindSignedChunksLoop (n := n) q y cl0 cl1 false fk fw tmp yReg carry cout cin zpad
      (splitSigned7_4 xReg) (s2 + 4870) (clDiv2ModPOut s2)).instantiate read h3).tCount ≤
      36 * (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) + (4 * 6 + 4 * (256 + (fw - 1) + fk) + 4 * 1) := fun h3 => by
    rw [← splitSigned7_4_tSum fk fw xReg hx]
    exact yBlindSignedChunksLoop_tCount q y cl0 cl1 hne false fk fw tmp yReg carry cout cin zpad
      hfk hfw_lo hfw_hi htmp hy hcar _ hch_len read (s2 + 4870) (clDiv2ModPOut s2) h3
  have c12 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 (4 * 766) t1 t2
  have c123 := YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 c12 t3
  exact (YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c123 t4).trans (by omega)

theorem yBlindDivPreV3_removed {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (htmp : tmp.length = 256) (hcar : carry.length = 256) (kVec : ClVec 256 s) :
    removed 21 (yBlindDivPreV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec) = 0 := by
  have hcast : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hch_len : ∀ ch ∈ splitSigned7_4 xReg, ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 37 xReg ch hch).1; omega
  unfold yBlindDivPreV3; rw [hcast]
  let s1 := s + (256 + mulBitsLen (natToBitsMSB 32 c1DivConst))
  let s2 := s1 + exactRSubMeas tmp yReg carry cout cin zpad
  obtain ⟨_, hsd1, _, _⟩ := (clMulConstModP_spec (n := n) cl0 cl1 hne 32 c1DivConst s c1DivConst_lt kVec).exists_eval
  obtain ⟨_, hsd3, _, _⟩ := (clDiv2ModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) kVec)).exists_eval
  rw [YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
    hcast, hsd1.rem0, yBlindExactRSub_removed, hsd3.rem0,
    yBlindSignedChunksLoop_removed q y cl0 cl1 hne false fk fw tmp yReg carry cout cin zpad hcar _ hch_len _ _]

theorem yBlindDivPreV3_wires {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec : ClVec 256 s)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (hx : xReg ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    ChallengeMigration.straightWires
      (yBlindDivPreV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec) ⊆ S := by
  have hcast : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  have hch_len : ∀ ch ∈ splitSigned7_4 xReg, ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 37 xReg ch hch).1; omega
  have hch_sub : ∀ ch ∈ splitSigned7_4 xReg, ch.neg ∈ S ∧ ch.a ∈ S ∧ ch.rest ⊆ S := fun ch hch => by
    have hcnt := (splitSignedW_chunk_props 7 37 xReg ch hch).2
    refine ⟨hx (List.count_pos_iff.mp (by have := hcnt ch.neg; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega)),
      hx (List.count_pos_iff.mp (by have := hcnt ch.a; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega)),
      fun u hu => hx (List.count_pos_iff.mp (by have h1 := List.count_pos_iff.mpr hu; have := hcnt u; simp only [List.count_cons] at this; omega))⟩
  unfold yBlindDivPreV3
  let s1 := s + (256 + mulBitsLen (natToBitsMSB 32 c1DivConst))
  let s2 := s1 + exactRSubMeas tmp yReg carry cout cin zpad
  obtain ⟨_, hsd1, _, _⟩ := (clMulConstModP_spec (n := n) cl0 cl1 hne 32 c1DivConst s c1DivConst_lt kVec).exists_eval
  obtain ⟨_, hsd3, _, _⟩ := (clDiv2ModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) kVec)).exists_eval
  intro u hu
  rw [hcast, straightWires_append, straightWires_append, straightWires_append] at hu
  simp only [List.mem_append] at hu
  rcases hu with ((hu | hu) | hu) | hu
  · rw [hcast] at hu; have hm := hsd1.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
  · exact yBlindExactRSub_wires q y tmp yReg carry S cout cin zpad htmp _ hq hyS hsub hu
  · have hm := hsd3.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
  · exact yBlindSignedChunksLoop_wires q y cl0 cl1 hne false fk fw tmp yReg carry S cout cin zpad
      hfk hfw_lo hfw_hi htmp hy hcar hq hyS hcl0 hcl1 hsub _ hch_len hch_sub _ _ hu

theorem yBlindDivPreV3_slots {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (kVec : ClVec 256 s) :
    (yBlindDivPreV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec).gateSlots ≤
      6 * (256 + 7178 * 32) + (2 * 256 + 12 * (66 * 256 + 37) + 72 * 766) + 6 * 4870 +
      37 * (6 * (3589 + 3589 * 64 + 3589 * 7) + (64 * 256 + 100 * 63) +
        (514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) + 20) := by
  have hcast : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hch_len : ∀ ch ∈ splitSigned7_4 xReg, ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 37 xReg ch hch).1; omega
  unfold yBlindDivPreV3
  let s1 := s + (256 + mulBitsLen (natToBitsMSB 32 c1DivConst))
  let s2 := s1 + exactRSubMeas tmp yReg carry cout cin zpad
  rw [hcast, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, hcast]
  have h1 := (clMulConstModP_spec (n := n) cl0 cl1 hne 32 c1DivConst s c1DivConst_lt kVec).slots
  have h1m : mulBitsLen (natToBitsMSB 32 c1DivConst) ≤ 7178 * 32 := by
    have := mulBitsLen_le (natToBitsMSB 32 c1DivConst); rw [natToBitsMSB_length] at this; exact this
  have h1' : (clMulConstModP (n := n) cl0 cl1 32 c1DivConst s kVec).gateSlots ≤ 6 * (256 + 7178 * 32) :=
    h1.trans (by omega)
  have h2 := yBlindExactRSub_slots (n := n) (s := s1) q y tmp yReg carry cout cin zpad htmp hy hcar
    (fun i => Fin.cast (show s + 256 + mulBitsLen (natToBitsMSB 32 c1DivConst) = s1 by omega) (clMulConstModPOut 32 c1DivConst s i))
  have h3' : (clDiv2ModP (n := n) cl0 cl1 s2 (castVec (by omega) kVec)).gateSlots ≤ 6 * 4870 :=
    (clDiv2ModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) kVec)).slots.trans (by omega)
  have h4 := yBlindSignedChunksLoop_slots (n := n) q y cl0 cl1 hne false fk fw tmp yReg carry cout cin zpad
    hfk hfw_lo hfw_hi htmp hy hcar (splitSigned7_4 xReg) hch_len (s2 + 4870) (clDiv2ModPOut s2)
  have hlen37 : (splitSigned7_4 xReg).length ≤ 37 := splitSignedW_length_le 7 37 xReg
  have h4' := h4.trans (Nat.mul_le_mul_right _ hlen37)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1' h2) h3') h4'

private theorem mod_divPreV3_arith (pMod inv2 X Y k : Nat) [NeZero pMod] (hY : Y < pMod)
    (h2inv : (2 : ZMod pMod) * (inv2 : ZMod pMod) = 1)
    (hc1 : (2 : ZMod pMod) * (c1DivConst : ZMod pMod) = ((2 ^ 256 - 1 : Nat) : ZMod pMod)) :
    let cK := (c1DivConst * k) % pMod
    let y0 := (cK + pMod - Y) % pMod
    let kHalf := (inv2 * k) % pMod
    ((y0 : ZMod pMod) + ((2 * (X : ZMod pMod) - ((2 ^ 256 - 1 : Nat) : ZMod pMod)) * (kHalf : ZMod pMod))).val =
      (X * k + pMod - Y) % pMod := by
  intro cK y0 kHalf
  have hfp : ((y0 : ZMod pMod) + ((2 * (X : ZMod pMod) - ((2 ^ 256 - 1 : Nat) : ZMod pMod)) * (kHalf : ZMod pMod))) =
      ((X * k + pMod - Y : Nat) : ZMod pMod) := by
    have hy0 : (y0 : ZMod pMod) = (c1DivConst : ZMod pMod) * (k : ZMod pMod) - (Y : ZMod pMod) := by
      dsimp only [y0, cK]
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_self]; ring
    have hkh : (kHalf : ZMod pMod) = (inv2 : ZMod pMod) * (k : ZMod pMod) := by
      dsimp only [kHalf]; rw [ZMod.natCast_mod, Nat.cast_mul]
    have hsub : ((X * k + pMod - Y : Nat) : ZMod pMod) = (X : ZMod pMod) * (k : ZMod pMod) - (Y : ZMod pMod) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; ring
    have h2m1_kh : ((2 ^ 256 - 1 : Nat) : ZMod pMod) * ((inv2 : ZMod pMod) * (k : ZMod pMod)) =
        (c1DivConst : ZMod pMod) * (k : ZMod pMod) := by
      rw [← hc1]
      calc (2 : ZMod pMod) * (c1DivConst : ZMod pMod) * ((inv2 : ZMod pMod) * (k : ZMod pMod))
          = ((2 : ZMod pMod) * (inv2 : ZMod pMod)) * ((c1DivConst : ZMod pMod) * (k : ZMod pMod)) := by ring
        _ = (c1DivConst : ZMod pMod) * (k : ZMod pMod) := by rw [h2inv, one_mul]
    have h2x_kh : (2 : ZMod pMod) * (X : ZMod pMod) * ((inv2 : ZMod pMod) * (k : ZMod pMod)) =
        (X : ZMod pMod) * (k : ZMod pMod) := by
      calc (2 : ZMod pMod) * (X : ZMod pMod) * ((inv2 : ZMod pMod) * (k : ZMod pMod))
          = ((2 : ZMod pMod) * (inv2 : ZMod pMod)) * ((X : ZMod pMod) * (k : ZMod pMod)) := by ring
        _ = (X : ZMod pMod) * (k : ZMod pMod) := by rw [h2inv, one_mul]
    rw [hy0, hkh, hsub, sub_mul, h2x_kh, h2m1_kh]; ring
  rw [hfp, ZMod.val_natCast]

/-- Exact simulation of `yBlindDivPreV3`: maps `yReg` from `Y` to `(X * k + p - Y) % p` using ONLY `kVec`! -/
theorem yBlindDivPreV3_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (hx : xReg.length = 256) (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (kVec : ClVec 256 s) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindDivPreV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad htmp kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindDivPreV3 fk fw xReg (clVecVal kVec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcl0y : cl0 ≠ y := fun e => by subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := fun e => by subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hch_len : ∀ ch ∈ splitSigned7_4 xReg, ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 37 xReg ch hch).1; omega
  have hch_nd : ∀ ch ∈ splitSigned7_4 xReg,
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := (splitSignedW_chunk_props 7 37 xReg ch hch).2 u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hdisj_x : ∀ c ∈ splitSigned7_4 xReg, ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ yReg := fun c hc u hu hmy => by
    have h1 := (splitSignedW_chunk_props 7 37 xReg c hc).2 u; have h2 := List.count_pos_iff.mpr hu
    exact hnot_y u (by simp [List.count_pos_iff.mp (show 0 < xReg.count u by omega)]) hmy
  have hcongr_gsc : ∀ (l : List SignedChunk), (∀ c ∈ l, ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ yReg) →
      ∀ (bVal yVal newY : Nat) (st : BasisState),
        (GoodSignedChunks false fk fw l bVal yVal (setRegVal yReg newY st) ↔ GoodSignedChunks false fk fw l bVal yVal st) ∧
        signedChunksAfterY false l bVal yVal (setRegVal yReg newY st) = signedChunksAfterY false l bVal yVal st := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; exact ⟨Iff.rfl, rfl⟩
    | cons c ctl ih =>
      intro hd bVal yVal newY st
      have hneg := setRegVal_outside yReg newY st c.neg (hd c List.mem_cons_self c.neg List.mem_cons_self)
      have hmsb := msbVal_congr _ _ _ (fun u hu => setRegVal_outside yReg newY st u (hd c List.mem_cons_self u (List.mem_cons_of_mem _ hu)))
      have heff : signedChunkEffNeg false c (setRegVal yReg newY st) = signedChunkEffNeg false c st := by simp [signedChunkEffNeg, hneg]
      have htmp_eq : signedChunkTmpVal c bVal (setRegVal yReg newY st) = signedChunkTmpVal c bVal st := by simp [signedChunkTmpVal, signedChunkAddrVal, hneg, hmsb]
      have hnxt : signedChunkNextY false c bVal yVal (setRegVal yReg newY st) = signedChunkNextY false c bVal yVal st := by simp [signedChunkNextY, heff, htmp_eq]
      have hr := ih (fun c' hc' => hd c' (List.mem_cons_of_mem _ hc'))
        ((2 ^ (c.rest.length + 2) * bVal) % ECDSAAdd.p) (signedChunkNextY false c bVal yVal st) newY st
      exact ⟨by simp only [GoodSignedChunks, heff, htmp_eq, hnxt]; exact and_congr_right (fun _ => hr.1),
             by simp only [signedChunksAfterY, hnxt]; exact hr.2⟩
  let s1 := s + (256 + mulBitsLen (natToBitsMSB 32 c1DivConst))
  let cKVec : ClVec 256 s1 := fun i => Fin.cast (by omega) (clMulConstModPOut 32 c1DivConst s i)
  let s2 := s1 + exactRSubMeas tmp yReg carry cout cin zpad
  let s3 := s2 + 4870
  have hp1 := CatHistSim.ofClSpec hcl0y hcl1y
    (ClSpec.castEnd (show s + 256 + mulBitsLen (natToBitsMSB 32 c1DivConst) = s1 by omega)
      (clMulConstModP_spec (n := n) cl0 cl1 hne 32 c1DivConst s c1DivConst_lt kVec)) read h
  have hp12 : CatHistSim y read
      ((castStraight (by omega) (clMulConstModP (n := n) cl0 cl1 32 c1DivConst s kVec)).append
        (yBlindExactRSub q y tmp yReg carry cout cin zpad htmp cKVec)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st =>
        setRegVal yReg (((c1DivConst * clVecVal kVec h) % ECDSAAdd.p + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    refine CatHistSim.seq hp1
      (fun h1 _ hck1 => yBlindExactRSub_sim q y tmp yReg carry cout cin zpad htmp hy hcar cKVec hnd_win read h1 (by
        have hc : clVecVal cKVec h1 = (c1DivConst * clVecVal kVec h) % ECDSAAdd.p := by
          have h0 := clVecVal_fin_cast (show s + 256 + mulBitsLen (natToBitsMSB 32 c1DivConst) = s1 by omega)
            (show s + 256 + mulBitsLen (natToBitsMSB 32 c1DivConst) = s1 by omega) (clMulConstModPOut 32 c1DivConst s) h1
          rw [h0, hck1 hk_lt]
        rw [hc]; exact Nat.mod_lt _ p_pos))
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _⟩ => ⟨hc0, hc1⟩)
      (fun _ _ _ _ _ _ ⟨hq0, hy0, _, _, hco, hci, htmp0, hca, hylt⟩ => ⟨hq0, hy0, hco, hci, htmp0, hca, hylt⟩)
      (fun h1 _ st _ _ hck1 _ _ => by
        have hc : clVecVal cKVec h1 = (c1DivConst * clVecVal kVec h) % ECDSAAdd.p := by
          have h0 := clVecVal_fin_cast (show s + 256 + mulBitsLen (natToBitsMSB 32 c1DivConst) = s1 by omega)
            (show s + 256 + mulBitsLen (natToBitsMSB 32 c1DivConst) = s1 by omega) (clMulConstModPOut 32 c1DivConst s) h1
          rw [h0, hck1 hk_lt]
        rw [hc]; exact ⟨rfl, rfl⟩)
  have hp123 : CatHistSim y read
      (((castStraight (by omega) (clMulConstModP (n := n) cl0 cl1 32 c1DivConst s kVec)).append
        (yBlindExactRSub q y tmp yReg carry cout cin zpad htmp cKVec)).append
        (clDiv2ModP cl0 cl1 s2 (castVec (by omega) kVec))) h
      (fun h3 => clVecVal (clDiv2ModPOut s2) h3 = (secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st =>
        setRegVal yReg (((c1DivConst * clVecVal kVec h) % ECDSAAdd.p + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
    have hsp_div := clDiv2ModP_spec (n := n) cl0 cl1 hne s2 (castVec (by omega) kVec)
    refine CatHistSim.seq hp12
      (fun h2 _ _ => CatHistSim.ofClSpec hcl0y hcl1y hsp_div read h2)
      (fun h2 h3 hpr2 _ _ hdiv => by
        have hk2 : clVecVal (castVec (show s ≤ s2 by omega) kVec) h2 = clVecVal kVec h := clVecVal_castVec _ kVec h h2 hpr2
        obtain ⟨hlt, hfp⟩ := hdiv (by rw [hk2]; exact hk_lt)
        rw [hk2] at hfp
        have hv := congrArg ZMod.val hfp
        rw [ZMod.val_natCast_of_lt hlt, ← Nat.cast_mul, ZMod.val_natCast] at hv
        exact hv)
      (fun _ _ _ _ _ hv => hv)
      (fun _ _ st _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _⟩ =>
        ⟨(setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp))).trans hc0,
         (setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp))).trans hc1⟩)
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  have hp1234 : CatHistSim y read
      ((((castStraight (by omega) (clMulConstModP (n := n) cl0 cl1 32 c1DivConst s kVec)).append
        (yBlindExactRSub q y tmp yReg carry cout cin zpad htmp cKVec)).append
        (clDiv2ModP cl0 cl1 s2 (castVec (by omega) kVec))).append
        (yBlindSignedChunksLoop q y cl0 cl1 false fk fw tmp yReg carry cout cin zpad (splitSigned7_4 xReg) s3 (clDiv2ModPOut s2))) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindDivPreV3 fk fw xReg (clVecVal kVec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) :=
    CatHistSim.seq hp123
    (fun h3 _ hkh3 => yBlindSignedChunksLoop_sim q y cl0 cl1 hne false fk fw tmp yReg carry cout cin zpad
      hfk hfw_lo hfw_hi htmp hy hcar hy_nd (splitSigned7_4 xReg) hch_len hch_nd read s3 (clDiv2ModPOut s2) h3
      (by rw [hkh3]; exact Nat.mod_lt _ p_pos))
    (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ ⟨hq0, hy0, hc0, hc1, hco, hci, _, htmp0, hca, hylt, _⟩ => ⟨hq0, hy0, hc0, hc1, hco, hci, htmp0, hca, hylt⟩)
    (fun h3 _ st _ _ hkh3 ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, _, hgood⟩ => by
      let y0 := ((c1DivConst * clVecVal kVec h) % ECDSAAdd.p + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p
      have hy0_lt : y0 < ECDSAAdd.p := Nat.mod_lt _ p_pos
      have hry : ECDSAAdd.regValue yReg (setRegVal yReg y0 st) = y0 := by
        rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy0_lt.trans p_lt_two256)]
      refine ⟨(setRegVal_outside yReg _ _ q (hnot_y q (by simp))).trans hq0,
        (setRegVal_outside yReg _ _ y (hnot_y y (by simp))).trans hy0,
        (setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp))).trans hc0,
        (setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp))).trans hc1,
        (setRegVal_outside yReg _ _ cout (hnot_y cout (by simp))).trans hco,
        (setRegVal_outside yReg _ _ cin (hnot_y cin (by simp))).trans hci,
        (setRegVal_outside yReg _ _ zpad (hnot_y zpad (by simp))).trans hzp,
        fun w hw => (setRegVal_outside yReg _ _ w (hnot_y w (by simp [hw]))).trans (htmp0 w hw),
        fun w hw => (setRegVal_outside yReg _ _ w (hnot_y w (by simp [hw]))).trans (hca w hw),
        by rw [hry]; exact hy0_lt,
        by rw [hkh3, hry, (hcongr_gsc _ hdisj_x _ _ _ st).1]; exact hgood⟩)
    (fun h3 _ st _ _ hkh3 _ ⟨_, _, _, _, _, _, _, _, _, hylt, _⟩ => by
      let y0 := ((c1DivConst * clVecVal kVec h) % ECDSAAdd.p + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p
      have hy0_lt : y0 < ECDSAAdd.p := Nat.mod_lt _ p_pos
      have hry : ECDSAAdd.regValue yReg (setRegVal yReg y0 st) = y0 := by
        rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy0_lt.trans p_lt_two256)]
      refine ⟨?_, rfl⟩
      rw [setRegVal_setRegVal yReg hy_nd, hkh3, hry, (hcongr_gsc _ hdisj_x _ _ _ st).2]
      have hval_lt : signedChunksAfterY false (splitSigned7_4 xReg) ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p) y0 st < ECDSAAdd.p :=
        signedChunksAfterY_lt false _ _ _ st
      have hfp := signedChunksAfterY_fp false (splitSigned7_4 xReg) ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p) y0 st hy0_lt
      simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      obtain ⟨hv_x, hb_x⟩ := splitSignedW_chunksVal 7 (by decide) 37 xReg st (by omega) (by rw [hx]; right; left; decide)
      change signedChunksVal (splitSigned7_4 xReg) st = ECDSAAdd.regValue xReg st at hv_x
      change signedChunksBits (splitSigned7_4 xReg) = xReg.length at hb_x
      rw [hv_x, hb_x, hx] at hfp
      have hnat_eq : signedChunksAfterY false (splitSigned7_4 xReg) ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p) y0 st =
          (ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p := by
        have h1 := congrArg ZMod.val hfp
        rw [ZMod.val_natCast_of_lt hval_lt] at h1
        rw [h1]
        exact mod_divPreV3_arith ECDSAAdd.p secp256k1_inv2 (ECDSAAdd.regValue xReg st) (ECDSAAdd.regValue yReg st)
          (clVecVal kVec h) hylt secp256k1_two_mul_inv2_fp c1DivConst_fp
      rw [hnat_eq])
  unfold yBlindDivPreV3
  exact (CatHistSim.castEnd _ hp1234).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] yBlindDivPreV3

/-! ### `yBlindMulPostV3`: Method 2 — Fused 6b Chunk 0 + 35×7b Signed + 5b Exact Tail (`16,101` Tof!) -/

def c1TailConst : Nat := 2 ^ 32 + 913

theorem c1TailConst_lt : c1TailConst < 2 ^ 33 := by unfold c1TailConst; decide

theorem c1TailConst_fp : (c1TailConst : ECDSAAdd.Fp) = ((2 ^ 256 - 2 ^ 6 : Nat) : ECDSAAdd.Fp) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have heq : 2 ^ 256 - 2 ^ 6 = ECDSAAdd.p + c1TailConst := by
    have hp := p_add_cNat; unfold cNat c1TailConst at *; omega
  rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add]

/-- Value loaded by `yBlindFusedChunk0` for `v < 64`: `(-C_K^{tail} - v * k) % p`. -/
def fusedChunk0TmpVal (kVal v : Nat) : Nat :=
  let cTail := (c1TailConst * ((secp256k1_inv2 * kVal) % ECDSAAdd.p)) % ECDSAAdd.p
  let negCT := if cTail = 0 then 0 else ECDSAAdd.p - cTail
  let negK := if kVal = 0 then 0 else ECDSAAdd.p - kVal
  (negCT + v * negK) % ECDSAAdd.p

/-- Classical 5-stage prep for `yBlindFusedChunk0` (factored & marked `irreducible` so `CatHistSim` stays shallow). -/
def yBlindFusedChunk0PreLen (restLen : Nat) : Nat :=
  4870 +
  (256 + mulBitsLen (natToBitsMSB 33 c1TailConst)) +
  3330 + 3330 +
  3589 * 2 ^ (restLen + 1)

def yBlindFusedChunk0Pre {n s : Nat} (cl0 cl1 : Wire) (restLen : Nat) (kVec : ClVec 256 s) :
    Straight n s (s + yBlindFusedChunk0PreLen restLen) :=
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 4870
  let p1 : Straight n s s1 := clDiv2ModP cl0 cl1 s kVec
  let kHalf := clDiv2ModPOut s
  let s2 := s1 + (256 + mulBitsLen (natToBitsMSB 33 c1TailConst))
  let p2 : Straight n s1 s2 := castStraight (by omega) (clMulConstModP cl0 cl1 33 c1TailConst s1 kHalf)
  let cTailVec : ClVec 256 s2 := fun i => Fin.cast (by omega) (clMulConstModPOut 33 c1TailConst s1 i)
  let s3 := s2 + 3330
  let p3 : Straight n s2 s3 := clNegModP cl0 cl1 s2 cTailVec
  let negCTail := clNegModPOut s2
  let s4 := s3 + 3330
  let p4 : Straight n s3 s4 := clNegModP cl0 cl1 s3 (castVec (by omega) kVec)
  let negK := clNegModPOut s3
  let p5 : Straight n s4 (s4 + 3589 * cnt) := clAffineTableP cl0 cl1 cnt s4 negK (castVec (by omega) negCTail)
  castStraight (by unfold yBlindFusedChunk0PreLen; dsimp only [s1, s2, s3, s4, cnt]; omega)
    ((((p1.append p2).append p3).append p4).append p5)

def yBlindFusedChunk0PreKHalf (restLen s : Nat) : ClVec 256 (s + yBlindFusedChunk0PreLen restLen) :=
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 4870
  let s2 := s1 + (256 + mulBitsLen (natToBitsMSB 33 c1TailConst))
  let s3 := s2 + 3330
  let s4 := s3 + 3330
  fun i => Fin.cast (by unfold yBlindFusedChunk0PreLen; dsimp only [s1, s2, s3, s4, cnt]; omega)
    (castVec (show s1 ≤ s4 + 3589 * cnt by omega) (clDiv2ModPOut s) i)

def yBlindFusedChunk0PreTbl (tmpLen restLen s : Nat) (v : Nat) (hv : v < 2 ^ (restLen + 1)) :
    ClVec tmpLen (s + yBlindFusedChunk0PreLen restLen) :=
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 4870
  let s2 := s1 + (256 + mulBitsLen (natToBitsMSB 33 c1TailConst))
  let s3 := s2 + 3330
  let s4 := s3 + 3330
  fun i => Fin.cast (by unfold yBlindFusedChunk0PreLen; dsimp only [s1, s2, s3, s4, cnt]; omega)
    (clAffineTablePEntry cnt s4 (castVec (by omega) (clNegModPOut s2)) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)

theorem yBlindFusedChunk0Pre_spec {n s : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (tmpLen restLen : Nat) (htmp : tmpLen = 256) (kVec : ClVec 256 s) :
    ClSpec cl0 cl1 (yBlindFusedChunk0Pre (n := n) cl0 cl1 restLen kVec)
      (fun hh h5 =>
        clVecVal kVec hh < ECDSAAdd.p →
        clVecVal (yBlindFusedChunk0PreKHalf restLen s) h5 = (secp256k1_inv2 * clVecVal kVec hh) % ECDSAAdd.p ∧
        ∀ v (hv : v < 2 ^ (restLen + 1)),
          clVecVal (yBlindFusedChunk0PreTbl tmpLen restLen s v hv) h5 = fusedChunk0TmpVal (clVecVal kVec hh) v) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 4870
  let s2 := s1 + (256 + mulBitsLen (natToBitsMSB 33 c1TailConst))
  let s3 := s2 + 3330
  let s4 := s3 + 3330
  let s5raw := s4 + 3589 * cnt
  let tblRaw : ∀ v, v < cnt → ClVec tmpLen s5raw :=
    fun v hv i => clAffineTablePEntry cnt s4 (castVec (by omega) (clNegModPOut s2)) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  have hcl15 : ClSpec cl0 cl1
      (((((clDiv2ModP (n := n) cl0 cl1 s kVec).append
        (castStraight (show s1 + 256 + mulBitsLen (natToBitsMSB 33 c1TailConst) = s2 by omega)
          (clMulConstModP cl0 cl1 33 c1TailConst s1 (clDiv2ModPOut s)))).append
        (clNegModP cl0 cl1 s2 (fun i => Fin.cast (show s1 + 256 + mulBitsLen (natToBitsMSB 33 c1TailConst) = s2 by omega) (clMulConstModPOut 33 c1TailConst s1 i)))).append
        (clNegModP cl0 cl1 s3 (castVec (show s ≤ s3 by omega) kVec))).append
        (clAffineTableP cl0 cl1 cnt s4 (clNegModPOut s3) (castVec (show s3 ≤ s4 by omega) (clNegModPOut s2))))
      (fun hh h5 =>
        clVecVal kVec hh < ECDSAAdd.p →
        clVecVal (castVec (show s1 ≤ s5raw by omega) (clDiv2ModPOut s)) h5 = (secp256k1_inv2 * clVecVal kVec hh) % ECDSAAdd.p ∧
        ∀ v (hv : v < cnt), clVecVal (tblRaw v hv) h5 = fusedChunk0TmpVal (clVecVal kVec hh) v) := by
    have sp1 := clDiv2ModP_spec (n := n) cl0 cl1 hne s kVec
    have sp2 := ClSpec.castEnd (show s1 + 256 + mulBitsLen (natToBitsMSB 33 c1TailConst) = s2 by omega)
      (clMulConstModP_spec (n := n) cl0 cl1 hne 33 c1TailConst s1 c1TailConst_lt (clDiv2ModPOut s))
    have sp3 := clNegModP_spec (n := n) cl0 cl1 hne s2 (fun i => Fin.cast (show s1 + 256 + mulBitsLen (natToBitsMSB 33 c1TailConst) = s2 by omega) (clMulConstModPOut 33 c1TailConst s1 i))
    have sp4 := clNegModP_spec (n := n) cl0 cl1 hne s3 (castVec (show s ≤ s3 by omega) kVec)
    have sp5 := clAffineTableP_spec (n := n) cl0 cl1 hne cnt s4 (clNegModPOut s3) (castVec (show s3 ≤ s4 by omega) (clNegModPOut s2))
    refine ((((sp1.seq sp2).seq sp3).seq sp4).seq sp5).weaken ?_
    intro hh h5 _ ⟨h4, _, hp45, ⟨h3, hp03, hp34, ⟨h2, _, hp23, ⟨h1, _, hp12, hdiv1, hmul2⟩, hneg3⟩, hneg4⟩, htbl5⟩ hkl
    obtain ⟨hkh_lt, hkh_fp⟩ := hdiv1 hkl
    have hkh1 : clVecVal (clDiv2ModPOut s) h1 = (secp256k1_inv2 * clVecVal kVec hh) % ECDSAAdd.p := by
      have hv := congrArg ZMod.val hkh_fp
      rw [ZMod.val_natCast_of_lt hkh_lt, ← Nat.cast_mul, ZMod.val_natCast] at hv; exact hv
    have hp15 : ∀ i : Fin s1, h5 (Fin.castLE (show s1 ≤ s5raw by omega) i) = h1 i := fun i =>
      (hp45 (Fin.castLE (by omega) i)).trans ((hp34 (Fin.castLE (by omega) i)).trans ((hp23 (Fin.castLE (by omega) i)).trans (hp12 i)))
    have hct2 : clVecVal (fun i => Fin.cast (show s1 + 256 + mulBitsLen (natToBitsMSB 33 c1TailConst) = s2 by omega) (clMulConstModPOut 33 c1TailConst s1 i)) h2 =
        (c1TailConst * ((secp256k1_inv2 * clVecVal kVec hh) % ECDSAAdd.p)) % ECDSAAdd.p := by
      have hc := clVecVal_fin_cast (show s1 + 256 + mulBitsLen (natToBitsMSB 33 c1TailConst) = s2 by omega)
        (show s1 + 256 + mulBitsLen (natToBitsMSB 33 c1TailConst) = s2 by omega) (clMulConstModPOut 33 c1TailConst s1) h2
      rw [hc, hmul2 hkh_lt, hkh1]
    have hnegct3 : clVecVal (clNegModPOut s2) h3 =
        let cTail := (c1TailConst * ((secp256k1_inv2 * clVecVal kVec hh) % ECDSAAdd.p)) % ECDSAAdd.p
        if cTail = 0 then 0 else ECDSAAdd.p - cTail := by
      rw [hneg3 (by rw [hct2]; exact Nat.mod_lt _ p_pos), hct2]
    have hnegct4 : clVecVal (castVec (show s3 ≤ s4 by omega) (clNegModPOut s2)) h4 =
        let cTail := (c1TailConst * ((secp256k1_inv2 * clVecVal kVec hh) % ECDSAAdd.p)) % ECDSAAdd.p
        if cTail = 0 then 0 else ECDSAAdd.p - cTail :=
      (clVecVal_castVec _ _ h3 h4 hp34).trans hnegct3
    have hk3 : clVecVal (castVec (show s ≤ s3 by omega) kVec) h3 = clVecVal kVec hh := clVecVal_castVec _ kVec hh h3 hp03
    have hnegk4 : clVecVal (clNegModPOut s3) h4 = if clVecVal kVec hh = 0 then 0 else ECDSAAdd.p - clVecVal kVec hh := by
      rw [hneg4 (by rw [hk3]; exact hkl), hk3]
    refine ⟨(clVecVal_castVec (show s1 ≤ s5raw by omega) (clDiv2ModPOut s) h1 h5 hp15).trans hkh1, fun v hv => ?_⟩
    have hnk_lt : clVecVal (clNegModPOut s3) h4 < ECDSAAdd.p := by rw [hnegk4]; split_ifs; exact p_pos; omega
    have hnct_lt : clVecVal (castVec (show s3 ≤ s4 by omega) (clNegModPOut s2)) h4 < ECDSAAdd.p := by
      rw [hnegct4]; dsimp only; split_ifs; exact p_pos; omega
    have hcongr : clVecVal (tblRaw v hv) h5 = clVecVal (clAffineTablePEntry cnt s4 (castVec (by omega) (clNegModPOut s2)) v hv) h5 := by
      have aux : ∀ (m : Nat) (hm : m = 256) (u : ClVec 256 s5raw),
          clVecVal (fun i : Fin m => u ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩) h5 = clVecVal u h5 := by
        rintro _ rfl u; apply clVecVal_congr_end; intro i
        exact congrArg h5 (congrArg u (Fin.ext (Nat.mod_eq_of_lt i.isLt)))
      exact aux tmpLen htmp _
    rw [hcongr, htbl5 hnk_lt hnct_lt v hv, hnegct4, hnegk4]; rfl
  unfold yBlindFusedChunk0Pre
  refine (ClSpec.castEnd _ hcl15).weaken ?_
  intro hh h5 _ hres hkl
  obtain ⟨hkh, htbl⟩ := hres hkl
  refine ⟨?_, fun v hv => ?_⟩
  · have hc : clVecVal (yBlindFusedChunk0PreKHalf restLen s) h5 =
        clVecVal (castVec (show s1 ≤ s5raw by omega) (clDiv2ModPOut s))
          (fun j => h5 (Fin.cast (by unfold yBlindFusedChunk0PreLen; dsimp only [s5raw, s4, s3, s2, s1, cnt]; omega) j)) := by
      unfold yBlindFusedChunk0PreKHalf
      exact clVecVal_fin_cast _ _ (castVec (show s1 ≤ s5raw by omega) (clDiv2ModPOut s)) h5
    rw [hc, hkh]
  · have hc : clVecVal (yBlindFusedChunk0PreTbl tmpLen restLen s v hv) h5 =
        clVecVal (tblRaw v hv)
          (fun j => h5 (Fin.cast (by unfold yBlindFusedChunk0PreLen; dsimp only [s5raw, s4, s3, s2, s1, cnt]; omega) j)) := by
      unfold yBlindFusedChunk0PreTbl
      exact clVecVal_fin_cast _ _ (tblRaw v hv) h5
    rw [hc, htbl v hv]

theorem yBlindFusedChunk0Pre_slots {n s : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (restLen : Nat) (kVec : ClVec 256 s) :
    (yBlindFusedChunk0Pre (n := n) cl0 cl1 restLen kVec).gateSlots ≤
      6 * (4870 + 256 + 7178 * 33 + 3330 + 3330 + 3589 * 2 ^ (restLen + 1)) := by
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 4870
  let s2 := s1 + (256 + mulBitsLen (natToBitsMSB 33 c1TailConst))
  let s3 := s2 + 3330
  let s4 := s3 + 3330
  unfold yBlindFusedChunk0Pre
  rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, hcast_sl]
  have sl1 := (clDiv2ModP_spec (n := n) cl0 cl1 hne s kVec).slots
  have sl2 := (clMulConstModP_spec (n := n) cl0 cl1 hne 33 c1TailConst s1 c1TailConst_lt (clDiv2ModPOut s)).slots
  have sl2m : mulBitsLen (natToBitsMSB 33 c1TailConst) ≤ 7178 * 33 := by
    have := mulBitsLen_le (natToBitsMSB 33 c1TailConst); rw [natToBitsMSB_length] at this; exact this
  have sl3 := (clNegModP_spec (n := n) cl0 cl1 hne s2 (fun i => Fin.cast (by omega) (clMulConstModPOut 33 c1TailConst s1 i))).slots
  have sl4 := (clNegModP_spec (n := n) cl0 cl1 hne s3 (castVec (by omega) kVec)).slots
  have sl5 := (clAffineTableP_spec (n := n) cl0 cl1 hne cnt s4 (clNegModPOut s3) (castVec (by omega) (clNegModPOut s2))).slots
  have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add sl1 sl2) sl3) sl4) sl5
  exact htot.trans (by dsimp only [cnt]; omega)

attribute [local irreducible] yBlindFusedChunk0PreLen yBlindFusedChunk0Pre yBlindFusedChunk0PreKHalf yBlindFusedChunk0PreTbl

/-- Stage 0 of `yBlindMulPostV3` (`yBlindFusedChunk0`): unsigned 6-bit Chunk 0 absorbing `-C_K^{tail}`!
    Computes `Y ← (Y - C_K^{tail} - (X % 64) * k) % p` in `62 + 355 + 8 = 425` Tof (eliminating `-C_K`
    pre-shift AND jumping directly to `s = 6` with ZERO `s = 0` edge case!). -/
def yBlindFusedChunk0Len (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire) (restLen : Nat) : Nat :=
  yBlindFusedChunk0PreLen restLen +
  4 * (2 ^ restLen - 1) +
  winAddMeas fk fw tmp yReg carry cout cin zpad +
  clQromClearAnfLen (restLen + 1) tmp.length +
  3589 * 6

def yBlindFusedChunk0 {n s : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire) (kVec : ClVec 256 s) :
    Straight n s (s + yBlindFusedChunk0Len fk fw tmp yReg carry cout cin zpad rest.length) :=
  let w := rest.length + 1
  let ancLoad := carry.take rest.length
  let ancClear := carry.take (anfTotalAnc w)
  let s5 := s + yBlindFusedChunk0PreLen rest.length
  let pPre : Straight n s s5 := yBlindFusedChunk0Pre cl0 cl1 rest.length kVec
  let kHalf := yBlindFusedChunk0PreKHalf rest.length s
  let tbl : ∀ v, v < 2 ^ w → ClVec tmp.length s5 := yBlindFusedChunk0PreTbl tmp.length rest.length s
  let s6 := s5 + 4 * (2 ^ rest.length - 1)
  let p6 : Straight n s5 s6 := clQromLoad q y a rest ancLoad tmp tbl
  let s7 := s6 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let p7 : Straight n s6 s7 := winAddProg q y fk fw tmp yReg carry cout cin zpad
  let s8 := s7 + clQromClearAnfLen w tmp.length
  let tbl7 : ∀ v, v < 2 ^ w → ClVec tmp.length s7 := fun v hv => castVec (by omega) (tbl v hv)
  let p8 : Straight n s7 s8 := clQromClearAnf q y cl0 cl1 a rest ancClear tmp tbl7
  let p9 : Straight n s8 (s8 + 3589 * 6) := clMul2PowModP cl0 cl1 6 s8 (castVec (by omega) kHalf)
  castStraight (by unfold yBlindFusedChunk0Len; dsimp only [s5, s6, s7, s8, w]; omega)
    ((((pPre.append p6).append p7).append p8).append p9)

def yBlindFusedChunk0BaseOut (fk fw : Nat) (tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (restLen s : Nat) :
    ClVec 256 (s + yBlindFusedChunk0Len fk fw tmp yReg carry cout cin zpad restLen) :=
  let w := restLen + 1
  let s5 := s + yBlindFusedChunk0PreLen restLen
  let s8 := s5 + 4 * (2 ^ restLen - 1) + winAddMeas fk fw tmp yReg carry cout cin zpad + clQromClearAnfLen w tmp.length
  fun i => Fin.cast (by unfold yBlindFusedChunk0Len; dsimp only [s5, s8, w]; omega)
    (clMul2PowModPOut 6 s8 (castVec (by omega) (yBlindFusedChunk0PreKHalf restLen s)) i)

/-- Value loaded by `yBlindExactTailChunk5` for `v < 32`: `((2*v - 31) * base) % p`. -/
def exactTail5TmpVal (baseVal v : Nat) : Nat :=
  let mul32 := (2 ^ 5 * baseVal) % ECDSAAdd.p
  let neg32 := if mul32 = 0 then 0 else ECDSAAdd.p - mul32
  let neg31 := (baseVal + neg32) % ECDSAAdd.p
  let step2 := (baseVal + baseVal) % ECDSAAdd.p
  (neg31 + v * step2) % ECDSAAdd.p

/-- Classical 5-stage prep for `yBlindExactTailChunk5` (factored & marked `irreducible`). -/
def yBlindExactTailChunk5PreLen (restLen : Nat) : Nat :=
  3589 + (3589 * 5) + 3330 + 3589 + 3589 * 2 ^ (restLen + 1)

def yBlindExactTailChunk5Pre {n s : Nat} (cl0 cl1 : Wire) (restLen : Nat) (base : ClVec 256 s) :
    Straight n s (s + yBlindExactTailChunk5PreLen restLen) :=
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 3589
  let p1 : Straight n s s1 := clAddModP cl0 cl1 s base base
  let step2 := clAddModPOut s
  let s2 := s1 + 3589 * 5
  let p2 : Straight n s1 s2 := clMul2PowModP cl0 cl1 5 s1 (castVec (by omega) base)
  let mul32 := clMul2PowModPOut 5 s1 (castVec (by omega) base)
  let s3 := s2 + 3330
  let p3 : Straight n s2 s3 := clNegModP cl0 cl1 s2 mul32
  let neg32 := clNegModPOut s2
  let s4 := s3 + 3589
  let p4 : Straight n s3 s4 := clAddModP cl0 cl1 s3 (castVec (by omega) base) neg32
  let neg31 := clAddModPOut s3
  let p5 : Straight n s4 (s4 + 3589 * cnt) := clAffineTableP cl0 cl1 cnt s4 (castVec (by omega) step2) neg31
  castStraight (by unfold yBlindExactTailChunk5PreLen; dsimp only [s1, s2, s3, s4, cnt]; omega)
    ((((p1.append p2).append p3).append p4).append p5)

def yBlindExactTailChunk5PreTbl (tmpLen restLen s : Nat) (v : Nat) (hv : v < 2 ^ (restLen + 1)) :
    ClVec tmpLen (s + yBlindExactTailChunk5PreLen restLen) :=
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 3589
  let s2 := s1 + 3589 * 5
  let s3 := s2 + 3330
  let s4 := s3 + 3589
  fun i => Fin.cast (by unfold yBlindExactTailChunk5PreLen; dsimp only [s1, s2, s3, s4, cnt]; omega)
    (clAffineTablePEntry cnt s4 (clAddModPOut s3) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)

theorem yBlindExactTailChunk5Pre_spec {n s : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (tmpLen restLen : Nat) (htmp : tmpLen = 256) (base : ClVec 256 s) :
    ClSpec cl0 cl1 (yBlindExactTailChunk5Pre (n := n) cl0 cl1 restLen base)
      (fun hh h5 =>
        clVecVal base hh < ECDSAAdd.p →
        ∀ v (hv : v < 2 ^ (restLen + 1)),
          clVecVal (yBlindExactTailChunk5PreTbl tmpLen restLen s v hv) h5 = exactTail5TmpVal (clVecVal base hh) v) := by
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 3589
  let s2 := s1 + 3589 * 5
  let s3 := s2 + 3330
  let s4 := s3 + 3589
  let s5raw := s4 + 3589 * cnt
  let tblRaw : ∀ v, v < cnt → ClVec tmpLen s5raw :=
    fun v hv i => clAffineTablePEntry cnt s4 (clAddModPOut s3) v hv ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩
  have hcl15 : ClSpec cl0 cl1
      (((((clAddModP (n := n) cl0 cl1 s base base).append
        (clMul2PowModP cl0 cl1 5 s1 (castVec (show s ≤ s1 by omega) base))).append
        (clNegModP cl0 cl1 s2 (clMul2PowModPOut 5 s1 (castVec (show s ≤ s1 by omega) base)))).append
        (clAddModP cl0 cl1 s3 (castVec (show s ≤ s3 by omega) base) (clNegModPOut s2))).append
        (clAffineTableP cl0 cl1 cnt s4 (castVec (show s1 ≤ s4 by omega) (clAddModPOut s)) (clAddModPOut s3)))
      (fun hh h5 =>
        clVecVal base hh < ECDSAAdd.p →
        ∀ v (hv : v < cnt), clVecVal (tblRaw v hv) h5 = exactTail5TmpVal (clVecVal base hh) v) := by
    have sp1 := clAddModP_spec (n := n) cl0 cl1 hne s base base
    have sp2 := clMul2PowModP_spec (n := n) cl0 cl1 hne 5 s1 (castVec (show s ≤ s1 by omega) base)
    have sp3 := clNegModP_spec (n := n) cl0 cl1 hne s2 (clMul2PowModPOut 5 s1 (castVec (show s ≤ s1 by omega) base))
    have sp4 := clAddModP_spec (n := n) cl0 cl1 hne s3 (castVec (show s ≤ s3 by omega) base) (clNegModPOut s2)
    have sp5 := clAffineTableP_spec (n := n) cl0 cl1 hne cnt s4 (castVec (show s1 ≤ s4 by omega) (clAddModPOut s)) (clAddModPOut s3)
    refine ((((sp1.seq sp2).seq sp3).seq sp4).seq sp5).weaken ?_
    intro hh h5 _ ⟨h4, _, _, ⟨h3, hp03, hp34, ⟨h2, _, hp23, ⟨h1, hp01, hp12, hst1, hm2⟩, hn3⟩, ha4⟩, ht5⟩ hbl v hv
    have hb1 : clVecVal (castVec (show s ≤ s1 by omega) base) h1 = clVecVal base hh := clVecVal_castVec _ base hh h1 hp01
    have hb3 : clVecVal (castVec (show s ≤ s3 by omega) base) h3 = clVecVal base hh := clVecVal_castVec _ base hh h3 hp03
    have hst1' : clVecVal (clAddModPOut s) h1 = (clVecVal base hh + clVecVal base hh) % ECDSAAdd.p := hst1 hbl hbl
    have hm2' : clVecVal (clMul2PowModPOut 5 s1 (castVec (by omega) base)) h2 = (2 ^ 5 * clVecVal base hh) % ECDSAAdd.p := by
      rw [hm2 (by rw [hb1]; exact hbl), hb1]
    have hn3' : clVecVal (clNegModPOut s2) h3 =
        let m32 := (2 ^ 5 * clVecVal base hh) % ECDSAAdd.p
        if m32 = 0 then 0 else ECDSAAdd.p - m32 := by
      rw [hn3 (by rw [hm2']; exact Nat.mod_lt _ p_pos), hm2']
    have hn3_lt : clVecVal (clNegModPOut s2) h3 < ECDSAAdd.p := by rw [hn3']; dsimp only; split_ifs; exact p_pos; omega
    have ha4' : clVecVal (clAddModPOut s3) h4 =
        (clVecVal base hh + (let m32 := (2 ^ 5 * clVecVal base hh) % ECDSAAdd.p; if m32 = 0 then 0 else ECDSAAdd.p - m32)) % ECDSAAdd.p := by
      rw [ha4 (by rw [hb3]; exact hbl) hn3_lt, hb3, hn3']
    have hp14 : ∀ i : Fin s1, h4 (Fin.castLE (show s1 ≤ s4 by omega) i) = h1 i := fun i =>
      (hp34 (Fin.castLE (by omega) i)).trans ((hp23 (Fin.castLE (by omega) i)).trans (hp12 i))
    have hst4 : clVecVal (castVec (show s1 ≤ s4 by omega) (clAddModPOut s)) h4 = (clVecVal base hh + clVecVal base hh) % ECDSAAdd.p :=
      (clVecVal_castVec _ _ h1 h4 hp14).trans hst1'
    have hcongr : clVecVal (tblRaw v hv) h5 = clVecVal (clAffineTablePEntry cnt s4 (clAddModPOut s3) v hv) h5 := by
      have aux : ∀ (m : Nat) (hm : m = 256) (u : ClVec 256 s5raw),
          clVecVal (fun i : Fin m => u ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩) h5 = clVecVal u h5 := by
        rintro _ rfl u; apply clVecVal_congr_end; intro i
        exact congrArg h5 (congrArg u (Fin.ext (Nat.mod_eq_of_lt i.isLt)))
      exact aux tmpLen htmp _
    rw [hcongr, ht5 (by rw [hst4]; exact Nat.mod_lt _ p_pos) (by rw [ha4']; exact Nat.mod_lt _ p_pos) v hv, ha4', hst4]; rfl
  unfold yBlindExactTailChunk5Pre
  refine (ClSpec.castEnd _ hcl15).weaken ?_
  intro hh h5 _ hres hbl v hv
  have hc : clVecVal (yBlindExactTailChunk5PreTbl tmpLen restLen s v hv) h5 =
      clVecVal (tblRaw v hv)
        (fun j => h5 (Fin.cast (by unfold yBlindExactTailChunk5PreLen; dsimp only [s5raw, s4, s3, s2, s1, cnt]; omega) j)) := by
    unfold yBlindExactTailChunk5PreTbl
    exact clVecVal_fin_cast _ _ (tblRaw v hv) h5
  rw [hc, hres hbl v hv]

theorem yBlindExactTailChunk5Pre_slots {n s : Nat} (cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (restLen : Nat) (base : ClVec 256 s) :
    (yBlindExactTailChunk5Pre (n := n) cl0 cl1 restLen base).gateSlots ≤
      6 * (3589 + 3589 * 5 + 3330 + 3589 + 3589 * 2 ^ (restLen + 1)) := by
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  let cnt := 2 ^ (restLen + 1)
  let s1 := s + 3589
  let s2 := s1 + 3589 * 5
  let s3 := s2 + 3330
  let s4 := s3 + 3589
  unfold yBlindExactTailChunk5Pre
  rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
  have sl1 := (clAddModP_spec (n := n) cl0 cl1 hne s base base).slots
  have sl2 := (clMul2PowModP_spec (n := n) cl0 cl1 hne 5 s1 (castVec (by omega) base)).slots
  have sl3 := (clNegModP_spec (n := n) cl0 cl1 hne s2 (clMul2PowModPOut 5 s1 (castVec (by omega) base))).slots
  have sl4 := (clAddModP_spec (n := n) cl0 cl1 hne s3 (castVec (by omega) base) (clNegModPOut s2)).slots
  have sl5 := (clAffineTableP_spec (n := n) cl0 cl1 hne cnt s4 (castVec (by omega) (clAddModPOut s)) (clAddModPOut s3)).slots
  have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add sl1 sl2) sl3) sl4) sl5
  exact htot.trans (by dsimp only [cnt]; omega)

attribute [local irreducible] yBlindExactTailChunk5PreLen yBlindExactTailChunk5Pre yBlindExactTailChunk5PreTbl

/-- Stage 2 of `yBlindMulPostV3` (`yBlindExactTailChunk5`): exact unsigned 5-bit tail chunk!
    Computes `T[v] = ((2*v - 31) * base) % p` (`v < 32`), QROM-loads `T[u]` (`30` Tof), runs
    `exactRSubProg` (`yReg ← (T[u] - yReg) % p`, `766` Tof, **`0%` failure even at `Y_out = 0`**),
    and clears `tmp` via `clQromClearAnf` (`5` Tof) -> total **`801` Tof**! -/
def yBlindExactTailChunk5Len (tmp yReg carry : List Wire) (cout cin zpad : Wire) (restLen : Nat) : Nat :=
  yBlindExactTailChunk5PreLen restLen +
  4 * (2 ^ restLen - 1) +
  exactRSubMeas tmp yReg carry cout cin zpad +
  clQromClearAnfLen (restLen + 1) tmp.length

def yBlindExactTailChunk5 {n s : Nat} (q y cl0 cl1 : Wire)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire) (base : ClVec 256 s) :
    Straight n s (s + yBlindExactTailChunk5Len tmp yReg carry cout cin zpad rest.length) :=
  let w := rest.length + 1
  let ancLoad := carry.take rest.length
  let ancClear := carry.take (anfTotalAnc w)
  let s5 := s + yBlindExactTailChunk5PreLen rest.length
  let pPre : Straight n s s5 := yBlindExactTailChunk5Pre cl0 cl1 rest.length base
  let tbl : ∀ v, v < 2 ^ w → ClVec tmp.length s5 := yBlindExactTailChunk5PreTbl tmp.length rest.length s
  let s6 := s5 + 4 * (2 ^ rest.length - 1)
  let p6 : Straight n s5 s6 := clQromLoad q y a rest ancLoad tmp tbl
  let s7 := s6 + exactRSubMeas tmp yReg carry cout cin zpad
  let p7 : Straight n s6 s7 := exactRSubProg q y tmp yReg carry cout cin zpad
  let tbl7 : ∀ v, v < 2 ^ w → ClVec tmp.length s7 := fun v hv => castVec (by omega) (tbl v hv)
  let p8 : Straight n s7 (s7 + clQromClearAnfLen w tmp.length) := clQromClearAnf q y cl0 cl1 a rest ancClear tmp tbl7
  castStraight (by unfold yBlindExactTailChunk5Len; dsimp only [s5, s6, s7, w]; omega)
    (((pPre.append p6).append p7).append p8)

/-- Helpers to extract the MSB-first 6-bit head `(a0, rest0)` and 5-bit tail `(a36, rest36)` from a 256-bit `xReg`. -/
def headChunk6 (xReg : List Wire) : Wire × List Wire :=
  match (xReg.take 6).reverse with
  | a :: rest => (a, rest)
  | [] => (0, [])

def tailChunk5 (xReg : List Wire) : Wire × List Wire :=
  match (xReg.drop 251).reverse with
  | a :: rest => (a, rest)
  | [] => (0, [])

theorem headChunk6_props (xReg : List Wire) (hx : xReg.length = 256) :
    let ch := headChunk6 xReg
    ch.2.length = 5 ∧ (∀ u, (ch.1 :: ch.2).count u ≤ xReg.count u) ∧
    ∀ st, msbVal (ch.1 :: ch.2) st = ECDSAAdd.regValue xReg st % 2 ^ 6 := by
  have hlen : (xReg.take 6).length = 6 := by simp [hx]
  cases hrev : (xReg.take 6).reverse with
  | nil => have := congrArg List.length hrev; simp [hlen] at this
  | cons a rest =>
    have hr5 : rest.length = 5 := by have := congrArg List.length hrev; simp [hlen] at this; omega
    simp only [headChunk6, hrev]
    refine ⟨hr5, fun u => by rw [← hrev, List.count_reverse]; exact (List.take_sublist 6 xReg).count_le u, fun st => ?_⟩
    rw [← hrev, msbVal_reverse_eq_regValue, (regValue_take_drop xReg 6 st (by omega)).1]

theorem tailChunk5_props (xReg : List Wire) (hx : xReg.length = 256) :
    let ch := tailChunk5 xReg
    ch.2.length = 4 ∧ (∀ u, (ch.1 :: ch.2).count u ≤ xReg.count u) ∧
    ∀ st, msbVal (ch.1 :: ch.2) st = ECDSAAdd.regValue xReg st / 2 ^ 251 := by
  have hlen : (xReg.drop 251).length = 5 := by simp [hx]
  cases hrev : (xReg.drop 251).reverse with
  | nil => have := congrArg List.length hrev; simp [hlen] at this
  | cons a rest =>
    have hr4 : rest.length = 4 := by have := congrArg List.length hrev; simp [hlen] at this; omega
    simp only [tailChunk5, hrev]
    refine ⟨hr4, fun u => by rw [← hrev, List.count_reverse]; exact (List.drop_sublist 251 xReg).count_le u, fun st => ?_⟩
    rw [← hrev, msbVal_reverse_eq_regValue, (regValue_take_drop xReg 251 st (by omega)).2]

/-- Properties & exact simulation of `yBlindFusedChunk0` and `yBlindExactTailChunk5`. -/
theorem yBlindFusedChunk0_props {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry S : List Wire) (cout cin zpad : Wire) (kVec : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (hr5 : rest.length = 5)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (ha : a ∈ S) (hrest : rest ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    (yBlindFusedChunk0 (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad kVec).WellFormed ∧
    removed 21 (yBlindFusedChunk0 (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad kVec) = 0 ∧
    (∀ read h, ((yBlindFusedChunk0 (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad kVec).instantiate read h).tCount ≤
      4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) ∧
    (yBlindFusedChunk0 (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad kVec).gateSlots ≤
      6 * (4870 + 256 + 7178 * 33 + 3330 + 3330 + 3589 * 64 + 3589 * 6) +
      (64 * 256 + 100 * 63) + (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) ∧
    ChallengeMigration.straightWires
      (yBlindFusedChunk0 (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad kVec) ⊆ S := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hlen_ld : (carry.take rest.length).length = rest.length := by simp [hcar, hr5]
  have hlen_cl : (carry.take (anfTotalAnc (rest.length + 1))).length = anfTotalAnc (rest.length + 1) := by
    simp [hcar, hr5, anfTotalAnc, anfHalfAnc]
  have hnd_ld : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist rest.length carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_cl : (q :: y :: a :: (rest ++ carry.take (anfTotalAnc (rest.length + 1)))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist (anfTotalAnc (rest.length + 1)) carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have htmpS : tmp ⊆ S := fun u hu => hsub (by simp [hu])
  have hcarS : carry ⊆ S := fun u hu => hsub (by simp [hu])
  have hcast_wf : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    rintro _ _ _ rfl _; rfl
  have hcast_rem : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_t : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1) read hh,
      ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by
    rintro _ _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  let w := rest.length + 1
  let s5 := s + yBlindFusedChunk0PreLen rest.length
  let s6 := s5 + 4 * (2 ^ rest.length - 1)
  let s7 := s6 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s8 := s7 + clQromClearAnfLen w tmp.length
  obtain ⟨_, hsdPre, _, _⟩ := (yBlindFusedChunk0Pre_spec (n := n) cl0 cl1 hne tmp.length rest.length htmp kVec).exists_eval
  obtain ⟨_, hsd9, _, _⟩ := (clMul2PowModP_spec (n := n) cl0 cl1 hne 6 s8 (castVec (by omega) (yBlindFusedChunk0PreKHalf rest.length s))).exists_eval
  unfold yBlindFusedChunk0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_wf]
    apply YBlindingQrom.straight_append_wf
    · apply YBlindingQrom.straight_append_wf
      · apply YBlindingQrom.straight_append_wf
        · apply YBlindingQrom.straight_append_wf
          · exact hsdPre.wf
          · exact clQromLoad_wf q y a rest _ tmp hlen_ld hnd_ld _
        · exact winAddProg_wf q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win
      · exact clQromClearAnf_wf q y cl0 cl1 a hne rest _ tmp (by omega) hlen_cl hnd_cl _
    · exact hsd9.wf
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      hsdPre.rem0, clQromLoad_removed q y a rest _ tmp hlen_ld _, winAddProg_removed,
      clQromClearAnf_removed q y cl0 cl1 a hne rest _ tmp (by omega) hlen_cl _, hsd9.rem0]
  · intro read h; rw [hcast_t]
    have tPre : ((yBlindFusedChunk0Pre (n := n) cl0 cl1 rest.length kVec).instantiate read h).tCount ≤ 0 := by rw [hsdPre.t0]
    have t6 : ∀ h', ((clQromLoad (n := n) (s := s5) q y a rest (carry.take rest.length) tmp
        (yBlindFusedChunk0PreTbl tmp.length rest.length s)).instantiate read h').tCount ≤ 4 * (2 ^ w - 2) :=
      fun h' => clQromLoad_tCount q y a rest _ tmp hlen_ld _ read h'
    have t7 : ∀ h', ((winAddProg (n := n) (s := s6) q y fk fw tmp yReg carry cout cin zpad).instantiate read h').tCount ≤ 4 * (256 + (fw - 1) + fk) := fun h' =>
      winAddProg_tCount q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar read h'
    have t8 : ∀ h', ((clQromClearAnf (n := n) (s := s7) q y cl0 cl1 a rest (carry.take (anfTotalAnc w)) tmp
        (fun v hv => castVec (show s5 ≤ s7 by omega) (yBlindFusedChunk0PreTbl tmp.length rest.length s v hv))).instantiate read h').tCount ≤ 4 * anfTotalAnc w :=
      fun h' => clQromClearAnf_tCount q y cl0 cl1 a hne rest _ tmp (by omega) hlen_cl _ read h'
    have t9 : ∀ h', ((clMul2PowModP (n := n) cl0 cl1 6 s8 _).instantiate read h').tCount ≤ 0 := fun h' => by rw [hsd9.t0]
    have c1 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 _ tPre t6
    have c2 := YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c1 t7
    have c3 := YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c2 t8
    exact (YBlindingQrom.straight_append_tCount_le _ _ read h _ 0 c3 t9).trans (by dsimp only [w]; rw [hr5]; simp [anfTotalAnc, anfHalfAnc])
  · rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
    have slPre : (yBlindFusedChunk0Pre (n := n) cl0 cl1 rest.length kVec).gateSlots ≤
        6 * (4870 + 256 + 7178 * 33 + 3330 + 3330 + 3589 * 64) :=
      (yBlindFusedChunk0Pre_slots (n := n) cl0 cl1 hne rest.length kVec).trans (by rw [hr5]; omega)
    have sl6 : (clQromLoad (n := n) (s := s5) q y a rest (carry.take rest.length) tmp
        (yBlindFusedChunk0PreTbl tmp.length rest.length s)).gateSlots ≤ 64 * 256 + 100 * 63 :=
      (clQromLoad_slots (n := n) (s := s5) q y a rest (carry.take rest.length) tmp hlen_ld _).trans (by rw [htmp, hr5]; norm_num)
    have sl7 := winAddProg_slots (n := n) (s := s6) q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar
    have sl8 : (clQromClearAnf (n := n) (s := s7) q y cl0 cl1 a rest (carry.take (anfTotalAnc w)) tmp
        (fun v hv => castVec (show s5 ≤ s7 by omega) (yBlindFusedChunk0PreTbl tmp.length rest.length s v hv))).gateSlots ≤
        6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8 :=
      (clQromClearAnf_slots (n := n) (s := s7) q y cl0 cl1 a hne rest (carry.take (anfTotalAnc w)) tmp (by omega) hlen_cl _).trans
        (by
          rw [htmp, hr5]
          change 6 * (2 ^ 6 * (2 * 256 + 1)) + 6 * mobiusLen 6 + 5 * 2 ^ 6 + 96 * anfTotalAnc 6 ≤ _
          have ha6 : anfTotalAnc 6 = 8 := by decide
          rw [ha6]; omega)
    have sl9 := (clMul2PowModP_spec (n := n) cl0 cl1 hne 6 s8 (castVec (by omega) (yBlindFusedChunk0PreKHalf rest.length s))).slots
    have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add slPre sl6) sl7) sl8) sl9
    exact htot.trans (by omega)
  · intro u hu
    rw [hcast_w, straightWires_append, straightWires_append, straightWires_append, straightWires_append] at hu
    simp only [List.mem_append] at hu
    rcases hu with (((hu | hu) | hu) | hu) | hu
    · have hm := hsdPre.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
    · exact clQromLoad_wires q y a rest _ tmp S hlen_ld hq hyS ha hrest (fun v hv => hcarS (List.mem_of_mem_take hv)) htmpS _ hu
    · exact winAddProg_wires q y fk fw tmp yReg carry S cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hq hyS hsub hu
    · exact clQromClearAnf_wires q y cl0 cl1 a hne rest _ tmp S (by omega) hlen_cl hq hyS hcl0 hcl1 ha hrest (fun v hv => hcarS (List.mem_of_mem_take hv)) htmpS _ hu
    · have hm := hsd9.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption

theorem yBlindExactTailChunk5_props {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (a : Wire) (rest tmp yReg carry S : List Wire) (cout cin zpad : Wire) (base : ClVec 256 s)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (hr4 : rest.length = 4)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (ha : a ∈ S) (hrest : rest ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S) :
    (yBlindExactTailChunk5 (n := n) q y cl0 cl1 a rest tmp yReg carry cout cin zpad base).WellFormed ∧
    removed 21 (yBlindExactTailChunk5 (n := n) q y cl0 cl1 a rest tmp yReg carry cout cin zpad base) = 0 ∧
    (∀ read h, ((yBlindExactTailChunk5 (n := n) q y cl0 cl1 a rest tmp yReg carry cout cin zpad base).instantiate read h).tCount ≤
      4 * 30 + 4 * 766 + 4 * 5) ∧
    (yBlindExactTailChunk5 (n := n) q y cl0 cl1 a rest tmp yReg carry cout cin zpad base).gateSlots ≤
      6 * (3589 + 3589 * 5 + 3330 + 3589 + 3589 * 32) +
      (32 * 256 + 100 * 31) + (12 * (66 * 256 + 37) + 72 * 766) +
      (6 * (32 * 513) + 6 * mobiusLen 5 + 5 * 32 + 96 * 5) ∧
    ChallengeMigration.straightWires
      (yBlindExactTailChunk5 (n := n) q y cl0 cl1 a rest tmp yReg carry cout cin zpad base) ⊆ S := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hlen_ld : (carry.take rest.length).length = rest.length := by simp [hcar, hr4]
  have hlen_cl : (carry.take (anfTotalAnc (rest.length + 1))).length = anfTotalAnc (rest.length + 1) := by
    simp [hcar, hr4, anfTotalAnc, anfHalfAnc]
  have hnd_ld : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist rest.length carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_cl : (q :: y :: a :: (rest ++ carry.take (anfTotalAnc (rest.length + 1)))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist (anfTotalAnc (rest.length + 1)) carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have htmpS : tmp ⊆ S := fun u hu => hsub (by simp [hu])
  have hcarS : carry ⊆ S := fun u hu => hsub (by simp [hu])
  have hcast_wf : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by
    rintro _ _ _ rfl _; rfl
  have hcast_rem : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), removed 21 (castStraight heq p) = removed 21 p := by
    rintro _ _ _ rfl _; rfl
  have hcast_t : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1) read hh,
      ((castStraight heq p).instantiate read hh).tCount = (p.instantiate read hh).tCount := by
    rintro _ _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1), (castStraight heq p).gateSlots = p.gateSlots := by
    rintro _ _ _ rfl _; rfl
  have hcast_w : ∀ {s0 e1 e2} (heq : e1 = e2) (p : Straight n s0 e1),
      ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by
    rintro _ _ _ rfl _; rfl
  let w := rest.length + 1
  let s5 := s + yBlindExactTailChunk5PreLen rest.length
  let s6 := s5 + 4 * (2 ^ rest.length - 1)
  let s7 := s6 + exactRSubMeas tmp yReg carry cout cin zpad
  obtain ⟨_, hsdPre, _, _⟩ := (yBlindExactTailChunk5Pre_spec (n := n) cl0 cl1 hne tmp.length rest.length htmp base).exists_eval
  unfold yBlindExactTailChunk5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_wf]
    apply YBlindingQrom.straight_append_wf
    · apply YBlindingQrom.straight_append_wf
      · apply YBlindingQrom.straight_append_wf
        · exact hsdPre.wf
        · exact clQromLoad_wf q y a rest _ tmp hlen_ld hnd_ld _
      · exact exactRSubProg_wf q y tmp yReg carry cout cin zpad hnd_win
    · exact clQromClearAnf_wf q y cl0 cl1 a hne rest _ tmp (by omega) hlen_cl hnd_cl _
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed,
      YBlindingQrom.straight_append_removed, hsdPre.rem0,
      clQromLoad_removed q y a rest _ tmp hlen_ld _, exactRSubProg_removed,
      clQromClearAnf_removed q y cl0 cl1 a hne rest _ tmp (by omega) hlen_cl _]
  · intro read h; rw [hcast_t]
    have tPre : ((yBlindExactTailChunk5Pre (n := n) cl0 cl1 rest.length base).instantiate read h).tCount ≤ 0 := by rw [hsdPre.t0]
    have t6 : ∀ h', ((clQromLoad (n := n) (s := s5) q y a rest (carry.take rest.length) tmp
        (yBlindExactTailChunk5PreTbl tmp.length rest.length s)).instantiate read h').tCount ≤ 4 * (2 ^ w - 2) :=
      fun h' => clQromLoad_tCount q y a rest _ tmp hlen_ld _ read h'
    have t7 : ∀ h', ((exactRSubProg (n := n) (s := s6) q y tmp yReg carry cout cin zpad).instantiate read h').tCount ≤ 4 * 766 := fun h' =>
      exactRSubProg_tCount q y tmp yReg carry cout cin zpad htmp hy hcar read h'
    have t8 : ∀ h', ((clQromClearAnf (n := n) (s := s7) q y cl0 cl1 a rest (carry.take (anfTotalAnc w)) tmp
        (fun v hv => castVec (show s5 ≤ s7 by omega) (yBlindExactTailChunk5PreTbl tmp.length rest.length s v hv))).instantiate read h').tCount ≤ 4 * anfTotalAnc w :=
      fun h' => clQromClearAnf_tCount q y cl0 cl1 a hne rest _ tmp (by omega) hlen_cl _ read h'
    have c1 := YBlindingQrom.straight_append_tCount_le _ _ read h 0 _ tPre t6
    have c2 := YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c1 t7
    exact (YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c2 t8).trans (by dsimp only [w]; rw [hr4]; simp [anfTotalAnc, anfHalfAnc])
  · rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots, straight_append_gateSlots]
    have slPre : (yBlindExactTailChunk5Pre (n := n) cl0 cl1 rest.length base).gateSlots ≤
        6 * (3589 + 3589 * 5 + 3330 + 3589 + 3589 * 32) :=
      (yBlindExactTailChunk5Pre_slots (n := n) cl0 cl1 hne rest.length base).trans (by rw [hr4]; omega)
    have sl6 : (clQromLoad (n := n) (s := s5) q y a rest (carry.take rest.length) tmp
        (yBlindExactTailChunk5PreTbl tmp.length rest.length s)).gateSlots ≤ 32 * 256 + 100 * 31 :=
      (clQromLoad_slots (n := n) (s := s5) q y a rest (carry.take rest.length) tmp hlen_ld _).trans (by rw [htmp, hr4]; norm_num)
    have sl7 := exactRSubProg_slots (n := n) (s := s6) q y tmp yReg carry cout cin zpad htmp hy hcar
    have sl8 : (clQromClearAnf (n := n) (s := s7) q y cl0 cl1 a rest (carry.take (anfTotalAnc w)) tmp
        (fun v hv => castVec (show s5 ≤ s7 by omega) (yBlindExactTailChunk5PreTbl tmp.length rest.length s v hv))).gateSlots ≤
        6 * (32 * 513) + 6 * mobiusLen 5 + 5 * 32 + 96 * 5 :=
      (clQromClearAnf_slots (n := n) (s := s7) q y cl0 cl1 a hne rest (carry.take (anfTotalAnc w)) tmp (by omega) hlen_cl _).trans
        (by
          rw [htmp, hr4]
          change 6 * (2 ^ 5 * (2 * 256 + 1)) + 6 * mobiusLen 5 + 5 * 2 ^ 5 + 96 * anfTotalAnc 5 ≤ _
          have ha5 : anfTotalAnc 5 = 5 := by decide
          rw [ha5]; omega)
    have htot := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add slPre sl6) sl7) sl8
    exact htot.trans (by omega)
  · intro u hu
    rw [hcast_w, straightWires_append, straightWires_append, straightWires_append] at hu
    simp only [List.mem_append] at hu
    rcases hu with ((hu | hu) | hu) | hu
    · have hm := hsdPre.wires hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> assumption
    · exact clQromLoad_wires q y a rest _ tmp S hlen_ld hq hyS ha hrest (fun v hv => hcarS (List.mem_of_mem_take hv)) htmpS _ hu
    · exact exactRSubProg_wires q y tmp yReg carry S cout cin zpad hq hyS hsub hu
    · exact clQromClearAnf_wires q y cl0 cl1 a hne rest _ tmp S (by omega) hlen_cl hq hyS hcl0 hcl1 ha hrest (fun v hv => hcarS (List.mem_of_mem_take hv)) htmpS _ hu

theorem yBlindFusedChunk0_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire) (kVec : ClVec 256 s)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (hr5 : rest.length = 5)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindFusedChunk0 (n := n) q y cl0 cl1 fk fw a rest tmp yReg carry cout cin zpad kVec) h
      (fun h' => clVecVal (yBlindFusedChunk0BaseOut fk fw tmp yReg carry cout cin zpad rest.length s) h' =
        (2 ^ 6 * ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hcnt := List.nodup_iff_count.mp hnd
  have hcl0y : cl0 ≠ y := fun e => by subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := fun e => by subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcl0_ntmp : cl0 ∉ tmp := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cl0; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hcl1_ntmp : cl1 ∉ tmp := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cl1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hlen_ld : (carry.take rest.length).length = rest.length := by simp [hcar, hr5]
  have hlen_cl : (carry.take (anfTotalAnc (rest.length + 1))).length = anfTotalAnc (rest.length + 1) := by
    simp [hcar, hr5, anfTotalAnc, anfHalfAnc]
  have hnd_ld : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist rest.length carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_cl : (q :: y :: a :: (rest ++ carry.take (anfTotalAnc (rest.length + 1)) ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist (anfTotalAnc (rest.length + 1)) carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  let w := rest.length + 1
  let s5 := s + yBlindFusedChunk0PreLen rest.length
  let s6 := s5 + 4 * (2 ^ rest.length - 1)
  let s7 := s6 + winAddMeas fk fw tmp yReg carry cout cin zpad
  let s8 := s7 + clQromClearAnfLen w tmp.length
  let kHalf := yBlindFusedChunk0PreKHalf rest.length s
  let tbl : ∀ v, v < 2 ^ w → ClVec tmp.length s5 := yBlindFusedChunk0PreTbl tmp.length rest.length s
  let tbl7 : ∀ v, v < 2 ^ w → ClVec tmp.length s7 := fun v hv => castVec (by omega) (tbl v hv)
  have hp5 := CatHistSim.ofClSpec hcl0y hcl1y (yBlindFusedChunk0Pre_spec (n := n) cl0 cl1 hne tmp.length rest.length htmp kVec) read h
  have hp6 : CatHistSim y read
      ((yBlindFusedChunk0Pre (n := n) cl0 cl1 rest.length kVec).append
        (clQromLoad q y a rest (carry.take rest.length) tmp tbl)) h
      (fun h6 =>
        clVecVal (castVec (show s5 ≤ s6 by omega) kHalf) h6 = (secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p ∧
        ∀ v (hv : v < 2 ^ w), clVecVal (castVec (show s5 ≤ s6 by omega) (tbl v hv)) h6 = fusedChunk0TmpVal (clVecVal kVec h) v)
      (fun _ st => st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧ (∀ w ∈ carry, st w = false))
      (fun h6 st => xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st)
      (fun _ _ => false) :=
    CatHistSim.seq hp5
      (fun h5 _ _ => clQromLoad_sim q y a rest (carry.take rest.length) tmp hlen_ld hnd_ld tbl read h5)
      (fun h5 h6 _ hpr6 hcl _ => by
        obtain ⟨hkh, htbl⟩ := hcl hk_lt
        exact ⟨(clVecVal_castVec (show s5 ≤ s6 by omega) kHalf h5 h6 hpr6).trans hkh,
         fun v hv => (clVecVal_castVec (show s5 ≤ s6 by omega) (tbl v hv) h5 h6 hpr6).trans (htbl v hv)⟩)
      (fun _ _ _ _ _ ⟨_, _, hc0, hc1, _⟩ => ⟨hc0, hc1⟩)
      (fun _ _ _ _ _ _ ⟨hq0, hy0, _, _, hca⟩ => ⟨hq0, hy0, fun w hw => hca w (List.mem_of_mem_take hw)⟩)
      (fun h5 h6 st _ hpr6 _ _ _ => by
        refine ⟨?_, rfl⟩
        have hcast_x : ∀ (ws : List Wire) (v : ClVec ws.length s5) (s0 : BasisState),
            xorWordBasis true ws (castVec (show s5 ≤ s6 by omega) v) h6 s0 = xorWordBasis true ws v h5 s0 := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ih => intro v s0; simp only [xorWordBasis, castVec, hpr6 (v 0)]; exact ih _ _
        rw [hcast_x])
  have hp7 : CatHistSim y read
      (((yBlindFusedChunk0Pre (n := n) cl0 cl1 rest.length kVec).append
        (clQromLoad q y a rest (carry.take rest.length) tmp tbl)).append
        (winAddProg q y fk fw tmp yReg carry cout cin zpad)) h
      (fun h7 => clVecVal (castVec (show s5 ≤ s7 by omega) kHalf) h7 = (secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun h7 st =>
        setRegVal yReg ((ECDSAAdd.regValue yReg st + fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) % ECDSAAdd.p)
          (xorWordBasis true tmp (tbl7 (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st)) h7 st))
      (fun _ _ => false) :=
    CatHistSim.seq hp6
      (fun h6 _ _ => winAddProg_sim q y fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar hnd_win read h6)
      (fun h6 h7 _ hpr7 h6p _ =>
        (clVecVal_castVec (show s6 ≤ s7 by omega) (castVec (show s5 ≤ s6 by omega) kHalf) h6 h7 hpr7).trans h6p.1)
      (fun _ _ _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, _, hca, _, _⟩ => ⟨hq0, hy0, hc0, hc1, hca⟩)
      (fun h6 _ st _ _ h6p ⟨hq0, hy0, _, _, hco, hci, hzp, htmp0, hca, hylt, hgw⟩ => by
        have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st) := by
          rw [xorWordBasis_clean_regValue tmp htmp_nd s6 _ h6 st htmp0, h6p.2]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ st (fun u hu => xorWordBasis_outside true tmp _ h6 st u (hnot_tmp u (by simp [hu])))
        refine ⟨(xorWordBasis_outside true tmp _ h6 st q (hnot_tmp q (by simp))).trans hq0,
          (xorWordBasis_outside true tmp _ h6 st y (hnot_tmp y (by simp))).trans hy0,
          (xorWordBasis_outside true tmp _ h6 st cout (hnot_tmp cout (by simp))).trans hco,
          (xorWordBasis_outside true tmp _ h6 st cin (hnot_tmp cin (by simp))).trans hci,
          (xorWordBasis_outside true tmp _ h6 st zpad (hnot_tmp zpad (by simp))).trans hzp,
          fun w hw => (xorWordBasis_outside true tmp _ h6 st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
          by rw [htmp_val]; exact Nat.mod_lt _ p_pos,
          by rw [hy_same]; exact hylt,
          by rw [htmp_val, hy_same]; exact hgw⟩)
      (fun h6 h7 st _ hpr7 h6p _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
        have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st) := by
          rw [xorWordBasis_clean_regValue tmp htmp_nd s6 _ h6 st htmp0, h6p.2]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ st (fun u hu => xorWordBasis_outside true tmp _ h6 st u (hnot_tmp u (by simp [hu])))
        have hcast_x : ∀ (ws : List Wire) (v : ClVec ws.length s6) (s0 : BasisState),
            xorWordBasis true ws (castVec (show s6 ≤ s7 by omega) v) h7 s0 = xorWordBasis true ws v h6 s0 := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ih => intro v s0; simp only [xorWordBasis, castVec, hpr7 (v 0)]; exact ih _ _
        refine ⟨?_, rfl⟩
        rw [htmp_val, hy_same]
        have hlt_a : msbVal (a :: rest) st < 2 ^ w := by simpa [w] using msbVal_lt (a :: rest) st
        have hx_eq : xorWordBasis true tmp (tbl7 (msbVal (a :: rest) st) hlt_a) h7 st =
            xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) hlt_a)) h6 st :=
          hcast_x tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) hlt_a)) st
        rw [hx_eq])
  have hp8 : CatHistSim y read
      ((((yBlindFusedChunk0Pre (n := n) cl0 cl1 rest.length kVec).append
        (clQromLoad q y a rest (carry.take rest.length) tmp tbl)).append
        (winAddProg q y fk fw tmp yReg carry cout cin zpad)).append
        (clQromClearAnf q y cl0 cl1 a rest (carry.take (anfTotalAnc w)) tmp tbl7)) h
      (fun h8 => clVecVal (castVec (show s5 ≤ s8 by omega) kHalf) h8 = (secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodWindowedAdd fk fw (fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
      (fun _ st => setRegVal yReg ((ECDSAAdd.regValue yReg st + fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) % ECDSAAdd.p) st)
      (fun _ _ => false) :=
    CatHistSim.seq hp7
      (fun h7 _ _ => clQromClearAnf_sim q y cl0 cl1 a hne hcl0y hcl1y rest (carry.take (anfTotalAnc w)) tmp (by omega) hlen_cl hnd_cl hcl0_ntmp hcl1_ntmp tbl7 read h7)
      (fun h7 h8 _ hpr8 hkh7 _ =>
        (clVecVal_castVec (show s7 ≤ s8 by omega) (castVec (show s5 ≤ s7 by omega) kHalf) h7 h8 hpr8).trans hkh7)
      (fun _ _ _ _ _ hv => hv)
      (fun h7 _ st _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, htmp0, hca, _, _⟩ => by
        have hlt_a : msbVal (a :: rest) st < 2 ^ w := by simpa [w] using msbVal_lt (a :: rest) st
        have haddr_same : msbVal (a :: rest)
            (setRegVal yReg ((ECDSAAdd.regValue yReg st + fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) % ECDSAAdd.p)
              (xorWordBasis true tmp (tbl7 (msbVal (a :: rest) st) hlt_a) h7 st)) = msbVal (a :: rest) st :=
          msbVal_congr (a :: rest) _ st (fun u hu => by
            rw [setRegVal_outside yReg _ _ u (hnot_y u (by rcases List.mem_cons.mp hu with rfl | hm <;> simp [*])),
              xorWordBasis_outside true tmp _ h7 st u (hnot_tmp u (by rcases List.mem_cons.mp hu with rfl | hm <;> simp [*]))])
        refine ⟨by rw [setRegVal_outside yReg _ _ q (hnot_y q (by simp)), xorWordBasis_outside true tmp _ h7 st q (hnot_tmp q (by simp))]; exact hq0,
          by rw [setRegVal_outside yReg _ _ y (hnot_y y (by simp)), xorWordBasis_outside true tmp _ h7 st y (hnot_tmp y (by simp))]; exact hy0,
          by rw [setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp)), xorWordBasis_outside true tmp _ h7 st cl0 (hnot_tmp cl0 (by simp))]; exact hc0,
          by rw [setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp)), xorWordBasis_outside true tmp _ h7 st cl1 (hnot_tmp cl1 (by simp))]; exact hc1,
          fun w hw => by
            have hwc := List.mem_of_mem_take hw
            rw [setRegVal_outside yReg _ _ w (hnot_y w (by simp [hwc])), xorWordBasis_outside true tmp _ h7 st w (hnot_tmp w (by simp [hwc]))]; exact hca w hwc,
          fun i => by
            have hwi : tmp[i.val]'i.isLt ∈ tmp := List.getElem_mem i.isLt
            rw [setRegVal_outside yReg _ _ (tmp[i.val]'i.isLt) (hnot_y _ (by simp [hwi])),
              xorWordBasis_mem_zero tmp htmp_nd _ h7 st htmp0 i]
            have htbl7_eq : ∀ {v1 v2} (h1 : v1 < 2 ^ w) (h2 : v2 < 2 ^ w), v1 = v2 → tbl7 v1 h1 = tbl7 v2 h2 := by
              rintro _ _ _ _ rfl; rfl
            exact congrArg h7 (congrFun (htbl7_eq _ _ haddr_same.symm) i)⟩)
      (fun h7 _ st _ _ _ _ ⟨_, _, _, _, _, _, _, htmp0, _, _, _⟩ => by
        refine ⟨?_, rfl⟩
        funext u
        by_cases hu : u ∈ tmp
        · rw [zeroWires_mem tmp _ u hu, setRegVal_outside yReg _ _ u (hnot_y u (by simp [hu])), htmp0 u hu]
        · rw [zeroWires_outside tmp _ u hu]
          by_cases huy : u ∈ yReg
          · exact setRegVal_mem_indep yReg _ _ _ u huy
          · rw [setRegVal_outside yReg _ _ u huy, setRegVal_outside yReg _ _ u huy, xorWordBasis_outside true tmp _ h7 st u hu])
  have hsp9 := clMul2PowModP_spec (n := n) cl0 cl1 hne 6 s8 (castVec (show s5 ≤ s8 by omega) kHalf)
  have hp9 := CatHistSim.seq hp8
    (fun h8 _ _ => CatHistSim.ofClSpec hcl0y hcl1y hsp9 read h8)
    (Hout := fun h9 =>
      clVecVal (clMul2PowModPOut 6 s8 (castVec (show s5 ≤ s8 by omega) kHalf)) h9 =
        (2 ^ 6 * ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)) % ECDSAAdd.p)
    (Vout := fun _ st =>
      st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
      st cout = false ∧ st cin = false ∧ st zpad = false ∧
      (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
      GoodWindowedAdd fk fw (fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) (ECDSAAdd.regValue yReg st))
    (Fout := fun _ st =>
      setRegVal yReg ((ECDSAAdd.regValue yReg st + fusedChunk0TmpVal (clVecVal kVec h) (msbVal (a :: rest) st)) % ECDSAAdd.p) st)
    (Pout := fun _ _ => false)
    (fun h8 h9 _ _ hkh8 hmul => by dsimp only; exact (hmul (by rw [hkh8]; exact Nat.mod_lt _ p_pos)).trans (by rw [hkh8]))
    (fun _ _ _ _ _ hv => hv)
    (fun _ _ st _ _ _ ⟨_, _, hc0, hc1, _, _, _, _, _, _, _⟩ =>
      ⟨(setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp))).trans hc0,
       (setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp))).trans hc1⟩)
    (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
  unfold yBlindFusedChunk0; dsimp only
  refine (CatHistSim.castEnd _ hp9).weaken ?_ (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
  intro h' _ hm
  have hc : clVecVal (yBlindFusedChunk0BaseOut fk fw tmp yReg carry cout cin zpad rest.length s) h' =
      clVecVal (clMul2PowModPOut 6 s8 (castVec (show s5 ≤ s8 by omega) kHalf))
        (fun j => h' (Fin.cast (by unfold yBlindFusedChunk0Len; dsimp only [s8, s7, s6, s5, w]; omega) j)) := by
    unfold yBlindFusedChunk0BaseOut
    exact clVecVal_fin_cast _ _ (clMul2PowModPOut 6 s8 (castVec (show s5 ≤ s8 by omega) kHalf)) h'
  rw [hc, hm]

theorem yBlindExactTailChunk5_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (a : Wire) (rest tmp yReg carry : List Wire) (cout cin zpad : Wire) (base : ClVec 256 s)
    (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256) (hr4 : rest.length = 4)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ yReg ++ carry)).Nodup)
    (read : ConstantBit n → Bool) (h : Fin s → Bool) (hbase_lt : clVecVal base h < ECDSAAdd.p) :
    CatHistSim y read (yBlindExactTailChunk5 (n := n) q y cl0 cl1 a rest tmp yReg carry cout cin zpad base) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun _ st =>
        setRegVal yReg ((exactTail5TmpVal (clVecVal base h) (msbVal (a :: rest) st) + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hcl0y : cl0 ≠ y := fun e => by subst e; have := hcnt cl0; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have hcl1y : cl1 ≠ y := fun e => by subst e; have := hcnt cl1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega
  have htmp_nd : tmp.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hcl0_ntmp : cl0 ∉ tmp := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cl0; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hcl1_ntmp : cl1 ∉ tmp := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt cl1; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hlen_ld : (carry.take rest.length).length = rest.length := by simp [hcar, hr4]
  have hlen_cl : (carry.take (anfTotalAnc (rest.length + 1))).length = anfTotalAnc (rest.length + 1) := by
    simp [hcar, hr4, anfTotalAnc, anfHalfAnc]
  have hnd_ld : (q :: y :: a :: (rest ++ carry.take rest.length ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist rest.length carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_cl : (q :: y :: a :: (rest ++ carry.take (anfTotalAnc (rest.length + 1)) ++ tmp)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := (List.take_sublist (anfTotalAnc (rest.length + 1)) carry).count_le u
    have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnd_win : (q :: y :: cout :: cin :: zpad :: (tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h2 := hcnt u; simp only [List.count_cons, List.count_append] at h2 ⊢; omega
  have hnot_tmp : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ yReg ++ carry), u ∉ tmp := fun u hu hmt => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: a :: (rest ++ tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  let w := rest.length + 1
  let s5 := s + yBlindExactTailChunk5PreLen rest.length
  let s6 := s5 + 4 * (2 ^ rest.length - 1)
  let s7 := s6 + exactRSubMeas tmp yReg carry cout cin zpad
  let tbl : ∀ v, v < 2 ^ w → ClVec tmp.length s5 := yBlindExactTailChunk5PreTbl tmp.length rest.length s
  let tbl7 : ∀ v, v < 2 ^ w → ClVec tmp.length s7 := fun v hv => castVec (by omega) (tbl v hv)
  have hp5 := CatHistSim.ofClSpec hcl0y hcl1y (yBlindExactTailChunk5Pre_spec (n := n) cl0 cl1 hne tmp.length rest.length htmp base) read h
  have hp6 : CatHistSim y read
      ((yBlindExactTailChunk5Pre (n := n) cl0 cl1 rest.length base).append
        (clQromLoad q y a rest (carry.take rest.length) tmp tbl)) h
      (fun h6 => ∀ v (hv : v < 2 ^ w), clVecVal (castVec (show s5 ≤ s6 by omega) (tbl v hv)) h6 = exactTail5TmpVal (clVecVal base h) v)
      (fun _ st => st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧ (∀ w ∈ carry, st w = false))
      (fun h6 st => xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st)
      (fun _ _ => false) :=
    CatHistSim.seq hp5
      (fun h5 _ _ => clQromLoad_sim q y a rest (carry.take rest.length) tmp hlen_ld hnd_ld tbl read h5)
      (fun h5 h6 _ hpr6 htbl _ v hv => (clVecVal_castVec (show s5 ≤ s6 by omega) (tbl v hv) h5 h6 hpr6).trans (htbl hbase_lt v hv))
      (fun _ _ _ _ _ ⟨_, _, hc0, hc1, _⟩ => ⟨hc0, hc1⟩)
      (fun _ _ _ _ _ _ ⟨hq0, hy0, _, _, hca⟩ => ⟨hq0, hy0, fun w hw => hca w (List.mem_of_mem_take hw)⟩)
      (fun h5 h6 st _ hpr6 _ _ _ => by
        refine ⟨?_, rfl⟩
        have hcast_x : ∀ (ws : List Wire) (v : ClVec ws.length s5) (s0 : BasisState),
            xorWordBasis true ws (castVec (show s5 ≤ s6 by omega) v) h6 s0 = xorWordBasis true ws v h5 s0 := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ih => intro v s0; simp only [xorWordBasis, castVec, hpr6 (v 0)]; exact ih _ _
        rw [hcast_x])
  have hp7 : CatHistSim y read
      (((yBlindExactTailChunk5Pre (n := n) cl0 cl1 rest.length base).append
        (clQromLoad q y a rest (carry.take rest.length) tmp tbl)).append
        (exactRSubProg q y tmp yReg carry cout cin zpad)) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p)
      (fun h7 st =>
        setRegVal yReg ((exactTail5TmpVal (clVecVal base h) (msbVal (a :: rest) st) + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p)
          (xorWordBasis true tmp (tbl7 (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st)) h7 st))
      (fun _ _ => false) :=
    CatHistSim.seq hp6
      (fun h6 _ _ => exactRSubProg_sim q y tmp yReg carry cout cin zpad htmp hy hcar hnd_win read h6)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, _, hca, _⟩ => ⟨hq0, hy0, hc0, hc1, hca⟩)
      (fun h6 _ st _ _ htbl ⟨hq0, hy0, _, _, hco, hci, htmp0, hca, hylt⟩ => by
        have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            exactTail5TmpVal (clVecVal base h) (msbVal (a :: rest) st) := by
          rw [xorWordBasis_clean_regValue tmp htmp_nd s6 _ h6 st htmp0, htbl]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ st (fun u hu => xorWordBasis_outside true tmp _ h6 st u (hnot_tmp u (by simp [hu])))
        refine ⟨(xorWordBasis_outside true tmp _ h6 st q (hnot_tmp q (by simp))).trans hq0,
          (xorWordBasis_outside true tmp _ h6 st y (hnot_tmp y (by simp))).trans hy0,
          (xorWordBasis_outside true tmp _ h6 st cout (hnot_tmp cout (by simp))).trans hco,
          (xorWordBasis_outside true tmp _ h6 st cin (hnot_tmp cin (by simp))).trans hci,
          fun w hw => (xorWordBasis_outside true tmp _ h6 st w (hnot_tmp w (by simp [hw]))).trans (hca w hw),
          by rw [htmp_val]; exact Nat.mod_lt _ p_pos,
          by rw [hy_same]; exact hylt⟩)
      (fun h6 h7 st _ hpr7 htbl _ ⟨_, _, _, _, _, _, htmp0, _, _⟩ => by
        have htmp_val : ECDSAAdd.regValue tmp (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            exactTail5TmpVal (clVecVal base h) (msbVal (a :: rest) st) := by
          rw [xorWordBasis_clean_regValue tmp htmp_nd s6 _ h6 st htmp0, htbl]
        have hy_same : ECDSAAdd.regValue yReg (xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) (by simpa [w] using msbVal_lt (a :: rest) st))) h6 st) =
            ECDSAAdd.regValue yReg st :=
          ECDSAAdd.Arithmetic.regValue_congr yReg _ st (fun u hu => xorWordBasis_outside true tmp _ h6 st u (hnot_tmp u (by simp [hu])))
        have hcast_x : ∀ (ws : List Wire) (v : ClVec ws.length s6) (s0 : BasisState),
            xorWordBasis true ws (castVec (show s6 ≤ s7 by omega) v) h7 s0 = xorWordBasis true ws v h6 s0 := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ih => intro v s0; simp only [xorWordBasis, castVec, hpr7 (v 0)]; exact ih _ _
        refine ⟨?_, rfl⟩
        rw [htmp_val, hy_same]
        have hlt_a : msbVal (a :: rest) st < 2 ^ w := by simpa [w] using msbVal_lt (a :: rest) st
        have hx_eq : xorWordBasis true tmp (tbl7 (msbVal (a :: rest) st) hlt_a) h7 st =
            xorWordBasis true tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) hlt_a)) h6 st :=
          hcast_x tmp (castVec (show s5 ≤ s6 by omega) (tbl (msbVal (a :: rest) st) hlt_a)) st
        rw [hx_eq])
  have hp8 := CatHistSim.seq hp7
    (fun h7 _ _ => clQromClearAnf_sim q y cl0 cl1 a hne hcl0y hcl1y rest (carry.take (anfTotalAnc w)) tmp (by omega) hlen_cl hnd_cl hcl0_ntmp hcl1_ntmp tbl7 read h7)
    (Hout := fun _ => True)
    (Vout := fun _ st =>
      st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
      st cout = false ∧ st cin = false ∧
      (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue yReg st < ECDSAAdd.p)
    (Fout := fun _ st =>
      setRegVal yReg ((exactTail5TmpVal (clVecVal base h) (msbVal (a :: rest) st) + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
    (Pout := fun _ _ => false)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
    (fun h7 _ st _ _ _ ⟨hq0, hy0, hc0, hc1, _, _, htmp0, hca, _⟩ => by
      have hlt_a : msbVal (a :: rest) st < 2 ^ w := by simpa [w] using msbVal_lt (a :: rest) st
      have haddr_same : msbVal (a :: rest)
          (setRegVal yReg ((exactTail5TmpVal (clVecVal base h) (msbVal (a :: rest) st) + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p)
            (xorWordBasis true tmp (tbl7 (msbVal (a :: rest) st) hlt_a) h7 st)) = msbVal (a :: rest) st :=
        msbVal_congr (a :: rest) _ st (fun u hu => by
          rw [setRegVal_outside yReg _ _ u (hnot_y u (by rcases List.mem_cons.mp hu with rfl | hm <;> simp [*])),
            xorWordBasis_outside true tmp _ h7 st u (hnot_tmp u (by rcases List.mem_cons.mp hu with rfl | hm <;> simp [*]))])
      refine ⟨by rw [setRegVal_outside yReg _ _ q (hnot_y q (by simp)), xorWordBasis_outside true tmp _ h7 st q (hnot_tmp q (by simp))]; exact hq0,
        by rw [setRegVal_outside yReg _ _ y (hnot_y y (by simp)), xorWordBasis_outside true tmp _ h7 st y (hnot_tmp y (by simp))]; exact hy0,
        by rw [setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp)), xorWordBasis_outside true tmp _ h7 st cl0 (hnot_tmp cl0 (by simp))]; exact hc0,
        by rw [setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp)), xorWordBasis_outside true tmp _ h7 st cl1 (hnot_tmp cl1 (by simp))]; exact hc1,
        fun w hw => by
          have hwc := List.mem_of_mem_take hw
          rw [setRegVal_outside yReg _ _ w (hnot_y w (by simp [hwc])), xorWordBasis_outside true tmp _ h7 st w (hnot_tmp w (by simp [hwc]))]; exact hca w hwc,
        fun i => by
          have hwi : tmp[i.val]'i.isLt ∈ tmp := List.getElem_mem i.isLt
          rw [setRegVal_outside yReg _ _ (tmp[i.val]'i.isLt) (hnot_y _ (by simp [hwi])),
            xorWordBasis_mem_zero tmp htmp_nd _ h7 st htmp0 i]
          have htbl7_eq : ∀ {v1 v2} (h1 : v1 < 2 ^ w) (h2 : v2 < 2 ^ w), v1 = v2 → tbl7 v1 h1 = tbl7 v2 h2 := by
            rintro _ _ _ _ rfl; rfl
          exact congrArg h7 (congrFun (htbl7_eq _ _ haddr_same.symm) i)⟩)
    (fun h7 _ st _ _ _ _ ⟨_, _, _, _, _, _, htmp0, _, _⟩ => by
      refine ⟨?_, rfl⟩
      funext u
      dsimp only
      by_cases hu : u ∈ tmp
      · rw [zeroWires_mem tmp _ u hu, setRegVal_outside yReg _ _ u (hnot_y u (by simp [hu])), htmp0 u hu]
      · rw [zeroWires_outside tmp _ u hu]
        by_cases huy : u ∈ yReg
        · exact setRegVal_mem_indep yReg _ _ _ u huy
        · rw [setRegVal_outside yReg _ _ u huy, setRegVal_outside yReg _ _ u huy, xorWordBasis_outside true tmp _ h7 st u hu])
  unfold yBlindExactTailChunk5
  exact (CatHistSim.castEnd _ hp8).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] yBlindFusedChunk0Len yBlindFusedChunk0 yBlindFusedChunk0BaseOut yBlindExactTailChunk5Len yBlindExactTailChunk5

def yBlindMulPostV3Len (fk fw : Nat) (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire) : Nat :=
  yBlindFusedChunk0Len fk fw tmp yReg carry cout cin zpad (headChunk6 xReg).2.length +
  signedChunksTotalLen fk fw tmp yReg carry cout cin zpad (splitSigned7_35 ((xReg.drop 6).take 245)) +
  yBlindExactTailChunk5Len tmp yReg carry cout cin zpad (tailChunk5 xReg).2.length

attribute [local irreducible] yBlindMulPostV3Len

/-- Zero-`K0` Post-MUL Y-unblinding (`yBlindMulPostV3`, Method 2): transforms `(X, yIn) ↦ (X, (X * k + p - yIn) % p)`
    using ONLY a single coin `kVec : ClVec 256 s` (ZERO `k0` coin, ZERO `X = C_1` edge case, `0%` failure at `Y_out = 0`!):
    - Stage 0 (`yBlindFusedChunk0`): unsigned 6b `X[0..5]` absorbing `-C_K^{tail}` (`425` Tof).
    - Stage 1 (`yBlindSignedChunksLoop`): 35 × 7b signed chunks on `X[6..250]` (`14,875` Tof).
    - Stage 2 (`yBlindExactTailChunk5`): exact 5b tail `X[251..255]` (`30 + 766 + 5 = 801` Tof).
    - Total at `(fk=34, fw=66)`: **`16,101` Tof (`64,404` T-gates)**! -/
def yBlindMulPostV3 {n s : Nat} (q y cl0 cl1 : Wire) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire) (kVec : ClVec 256 s) :
    Straight n s (s + yBlindMulPostV3Len fk fw xReg tmp yReg carry cout cin zpad) :=
  let h0 := headChunk6 xReg
  let mid := splitSigned7_35 ((xReg.drop 6).take 245)
  let t5 := tailChunk5 xReg
  let s1 := s + yBlindFusedChunk0Len fk fw tmp yReg carry cout cin zpad h0.2.length
  let p1 : Straight n s s1 := yBlindFusedChunk0 q y cl0 cl1 fk fw h0.1 h0.2 tmp yReg carry cout cin zpad kVec
  let b1 : ClVec 256 s1 := yBlindFusedChunk0BaseOut fk fw tmp yReg carry cout cin zpad h0.2.length s
  let s2 := s1 + signedChunksTotalLen fk fw tmp yReg carry cout cin zpad mid
  let p2 : Straight n s1 s2 := yBlindSignedChunksLoop q y cl0 cl1 true fk fw tmp yReg carry cout cin zpad mid s1 b1
  let b2 : ClVec 256 s2 := yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad mid s1 b1
  let p3 := yBlindExactTailChunk5 q y cl0 cl1 t5.1 t5.2 tmp yReg carry cout cin zpad b2
  castStraight (by unfold yBlindMulPostV3Len; dsimp only [s1, s2, h0, mid, t5]; omega)
    ((p1.append p2).append p3)

/-- Single-coin (`0` `k0`) goodness predicate for `yBlindMulPostV3`. -/
def GoodYBlindMulPostV3 (fk fw : Nat) (xReg : List Wire) (kVal yIn : Nat) (st : BasisState) : Prop :=
  let tmp0 := fusedChunk0TmpVal kVal (msbVal ((headChunk6 xReg).1 :: (headChunk6 xReg).2) st)
  let y1 := (yIn + tmp0) % ECDSAAdd.p
  let b1 := (2 ^ 6 * ((secp256k1_inv2 * kVal) % ECDSAAdd.p)) % ECDSAAdd.p
  GoodWindowedAdd fk fw tmp0 yIn ∧
  GoodSignedChunks true fk fw (splitSigned7_35 ((xReg.drop 6).take 245)) b1 y1 st

instance instDecidableGoodYBlindMulPostV3 (fk fw : Nat) (xReg : List Wire) (kVal yIn : Nat) (st : BasisState) :
    Decidable (GoodYBlindMulPostV3 fk fw xReg kVal yIn st) := by
  unfold GoodYBlindMulPostV3; infer_instance

theorem yBlindMulPostV3_props {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 1 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (hx : xReg.length = 256) (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (hxS : xReg ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S)
    (kVec : ClVec 256 s) :
    (yBlindMulPostV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad kVec).WellFormed ∧
    removed 21 (yBlindMulPostV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad kVec) = 0 ∧
    (∀ read h, ((yBlindMulPostV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad kVec).instantiate read h).tCount ≤
      (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) +
      35 * (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) +
      (4 * 30 + 4 * 766 + 4 * 5)) ∧
    (yBlindMulPostV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad kVec).gateSlots ≤
      6 * (4870 + 256 + 7178 * 33 + 3330 + 3330 + 3589 * 64 + 3589 * 6) +
      (64 * 256 + 100 * 63) + (12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
      (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) +
      35 * (6 * (3589 + 3589 * 64 + 3589 * 7) + (64 * 256 + 100 * 63) +
        (514 + 12 * (12 * 257 + 14 * fw + 12 * fk + 4) + 72 * (256 + (fw - 1) + fk)) +
        (6 * (64 * 513) + 6 * mobiusLen 6 + 5 * 64 + 96 * 8) + 20) +
      6 * (3589 + 3589 * 5 + 3330 + 3589 + 3589 * 32) +
      (32 * 256 + 100 * 31) + (12 * (66 * 256 + 37) + 72 * 766) +
      (6 * (32 * 513) + 6 * mobiusLen 5 + 5 * 32 + 96 * 5) ∧
    ChallengeMigration.straightWires
      (yBlindMulPostV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad kVec) ⊆ S := by
  have hcnt := List.nodup_iff_count.mp hnd
  obtain ⟨hh_len, hh_cnt, _⟩ := headChunk6_props xReg hx
  obtain ⟨ht_len, ht_cnt, _⟩ := tailChunk5_props xReg hx
  have hmid_len : ((xReg.drop 6).take 245).length = 245 := by simp [hx]
  have hmid_cnt : ∀ u, ((xReg.drop 6).take 245).count u ≤ xReg.count u := fun u =>
    ((List.take_sublist 245 (xReg.drop 6)).trans (List.drop_sublist 6 xReg)).count_le u
  have hch_len : ∀ ch ∈ splitSigned7_35 ((xReg.drop 6).take 245), ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 35 ((xReg.drop 6).take 245) ch hch).1; omega
  have hch_nd : ∀ ch ∈ splitSigned7_35 ((xReg.drop 6).take 245),
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := ((splitSignedW_chunk_props 7 35 ((xReg.drop 6).take 245) ch hch).2 u).trans (hmid_cnt u); have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hch_sub : ∀ ch ∈ splitSigned7_35 ((xReg.drop 6).take 245), ch.neg ∈ S ∧ ch.a ∈ S ∧ ch.rest ⊆ S := fun ch hch => by
    have hc := fun u => ((splitSignedW_chunk_props 7 35 ((xReg.drop 6).take 245) ch hch).2 u).trans (hmid_cnt u)
    refine ⟨hxS (List.count_pos_iff.mp (by have := hc ch.neg; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega)),
      hxS (List.count_pos_iff.mp (by have := hc ch.a; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega)),
      fun u hu => hxS (List.count_pos_iff.mp (by have h1 := List.count_pos_iff.mpr hu; have := hc u; simp only [List.count_cons] at this; omega))⟩
  have hnd_h0 : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (headChunk6 xReg).1 :: ((headChunk6 xReg).2 ++ tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := hh_cnt u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hnd_t5 : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (tailChunk5 xReg).1 :: ((tailChunk5 xReg).2 ++ tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := ht_cnt u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hh_aS : (headChunk6 xReg).1 ∈ S := hxS (List.count_pos_iff.mp (by have := hh_cnt (headChunk6 xReg).1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega))
  have hh_rS : (headChunk6 xReg).2 ⊆ S := fun u hu => hxS (List.count_pos_iff.mp (by have h1 := List.count_pos_iff.mpr hu; have := hh_cnt u; simp only [List.count_cons] at this; omega))
  have ht_aS : (tailChunk5 xReg).1 ∈ S := hxS (List.count_pos_iff.mp (by have := ht_cnt (tailChunk5 xReg).1; simp only [List.count_cons, beq_self_eq_true, if_true] at this; omega))
  have ht_rS : (tailChunk5 xReg).2 ⊆ S := fun u hu => hxS (List.count_pos_iff.mp (by have h1 := List.count_pos_iff.mpr hu; have := ht_cnt u; simp only [List.count_cons] at this; omega))
  have hp1 := yBlindFusedChunk0_props (n := n) q y cl0 cl1 hne fk fw (headChunk6 xReg).1 (headChunk6 xReg).2 tmp yReg carry S cout cin zpad kVec
    hfk hfw_lo hfw_hi htmp hy hcar hh_len hnd_h0 hq hyS hcl0 hcl1 hh_aS hh_rS hsub
  let s1 := s + yBlindFusedChunk0Len fk fw tmp yReg carry cout cin zpad (headChunk6 xReg).2.length
  let mid := splitSigned7_35 ((xReg.drop 6).take 245)
  let s2 := s1 + signedChunksTotalLen fk fw tmp yReg carry cout cin zpad mid
  let b1 := yBlindFusedChunk0BaseOut fk fw tmp yReg carry cout cin zpad (headChunk6 xReg).2.length s
  let b2 := yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad mid s1 b1
  have hp3 := yBlindExactTailChunk5_props (n := n) q y cl0 cl1 hne (tailChunk5 xReg).1 (tailChunk5 xReg).2 tmp yReg carry S cout cin zpad b2
    htmp hy hcar ht_len hnd_t5 hq hyS hcl0 hcl1 ht_aS ht_rS hsub
  have hcast_wf : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).WellFormed ↔ p.WellFormed := by rintro _ _ rfl _; rfl
  have hcast_rem : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), removed 21 (castStraight heq p) = removed 21 p := by rintro _ _ rfl _; rfl
  have hcast_t : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1) read h, ((castStraight heq p).instantiate read h).tCount = (p.instantiate read h).tCount := by rintro _ _ rfl _ _ _; rfl
  have hcast_sl : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), (castStraight heq p).gateSlots = p.gateSlots := by rintro _ _ rfl _; rfl
  have hcast_w : ∀ {e1 e2} (heq : e1 = e2) (p : Straight n s e1), ChallengeMigration.straightWires (castStraight heq p) = ChallengeMigration.straightWires p := by rintro _ _ rfl _; rfl
  unfold yBlindMulPostV3; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_wf]
    exact YBlindingQrom.straight_append_wf (YBlindingQrom.straight_append_wf hp1.1
      (yBlindSignedChunksLoop_wf q y cl0 cl1 hne true fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar mid hch_len hch_nd s1 b1)) hp3.1
  · rw [hcast_rem, YBlindingQrom.straight_append_removed, YBlindingQrom.straight_append_removed, hp1.2.1,
      yBlindSignedChunksLoop_removed q y cl0 cl1 hne true fk fw tmp yReg carry cout cin zpad hcar mid hch_len s1 b1, hp3.2.1]
  · intro read h; rw [hcast_t]
    have t2 : ∀ h1, ((yBlindSignedChunksLoop (n := n) q y cl0 cl1 true fk fw tmp yReg carry cout cin zpad mid s1 b1).instantiate read h1).tCount ≤
        35 * (4 * 62 + 4 * (256 + (fw - 1) + fk) + 4 * 8) := fun h1 => by
      rw [← splitSigned7_35_tSum fk fw ((xReg.drop 6).take 245) hmid_len]
      exact yBlindSignedChunksLoop_tCount q y cl0 cl1 hne true fk fw tmp yReg carry cout cin zpad hfk hfw_lo hfw_hi htmp hy hcar mid hch_len read s1 b1 h1
    have c12 := YBlindingQrom.straight_append_tCount_le _ _ read h _ _ (hp1.2.2.1 read h) t2
    exact (YBlindingQrom.straight_append_tCount_le _ _ read h _ _ c12 (fun h2 => hp3.2.2.1 read h2)).trans (by omega)
  · rw [hcast_sl, straight_append_gateSlots, straight_append_gateSlots]
    have sl1 := hp1.2.2.2.1
    have sl2 := (yBlindSignedChunksLoop_slots (n := n) q y cl0 cl1 hne true fk fw tmp yReg carry cout cin zpad
      hfk hfw_lo hfw_hi htmp hy hcar mid hch_len s1 b1).trans (Nat.mul_le_mul_right _ (splitSignedW_length_le 7 35 ((xReg.drop 6).take 245)))
    have sl3 := hp3.2.2.2.1
    exact (Nat.add_le_add (Nat.add_le_add sl1 sl2) sl3).trans (by omega)
  · intro u hu; rw [hcast_w, straightWires_append, straightWires_append, List.mem_append, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · exact hp1.2.2.2.2 hu
    · exact yBlindSignedChunksLoop_wires q y cl0 cl1 hne true fk fw tmp yReg carry S cout cin zpad
        hfk hfw_lo hfw_hi htmp hy hcar hq hyS hcl0 hcl1 hsub mid hch_len hch_sub s1 b1 hu
    · exact hp3.2.2.2.2 hu

private theorem mod_mulPostV3_arith (pMod inv2 X yIn k : Nat) [NeZero pMod]
    (hyIn : yIn < pMod) (hk : k < pMod)
    (h2inv : (2 : ZMod pMod) * (inv2 : ZMod pMod) = 1)
    (hct : (c1TailConst : ZMod pMod) = ((2 ^ 256 - 2 ^ 6 : Nat) : ZMod pMod)) :
    let kHalf : Nat := (inv2 * k) % pMod
    let cTail : Nat := (c1TailConst * kHalf) % pMod
    let negCT : Nat := if cTail = 0 then 0 else pMod - cTail
    let negK : Nat := if k = 0 then 0 else pMod - k
    let tmp0 : Nat := (negCT + (X % 2 ^ 6) * negK) % pMod
    let y1 : Nat := (yIn + tmp0) % pMod
    let b1 : Nat := (2 ^ 6 * kHalf) % pMod
    let xMid : Nat := (X / 2 ^ 6) % 2 ^ 245
    let y2 : ZMod pMod := (y1 : ZMod pMod) - ((2 * (xMid : ZMod pMod) - ((2 ^ 245 - 1 : Nat) : ZMod pMod)) * (b1 : ZMod pMod))
    let b2 : Nat := (2 ^ 245 * b1) % pMod
    let m32 : Nat := (2 ^ 5 * b2) % pMod
    let neg32 : Nat := if m32 = 0 then 0 else pMod - m32
    let neg31 : Nat := (b2 + neg32) % pMod
    let step2 : Nat := (b2 + b2) % pMod
    let t36 : Nat := (neg31 + (X / 2 ^ 251) * step2) % pMod
    ((t36 : ZMod pMod) - y2).val = (X * k + pMod - yIn) % pMod := by
  intro kHalf cTail negCT negK tmp0 y1 b1 xMid y2 b2 m32 neg32 neg31 step2 t36
  have hneg_cast : ∀ a : Nat, a < pMod → ((if a = 0 then 0 else pMod - a : Nat) : ZMod pMod) = -(a : ZMod pMod) := by
    intro a ha; split_ifs with h0
    · simp [h0]
    · rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  have hkh : (kHalf : ZMod pMod) = (inv2 : ZMod pMod) * (k : ZMod pMod) := by
    dsimp only [kHalf]; rw [ZMod.natCast_mod, Nat.cast_mul]
  have hct_lt : cTail < pMod := Nat.mod_lt _ (NeZero.pos pMod)
  have hm32_lt : m32 < pMod := Nat.mod_lt _ (NeZero.pos pMod)
  have htmp0 : (tmp0 : ZMod pMod) = -(((2 ^ 256 - 2 ^ 6 : Nat) : ZMod pMod) * (kHalf : ZMod pMod)) - ((X % 2 ^ 6 : Nat) : ZMod pMod) * (k : ZMod pMod) := by
    dsimp only [tmp0, negCT, negK]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hneg_cast cTail hct_lt, hneg_cast k hk]
    dsimp only [cTail]; rw [ZMod.natCast_mod, Nat.cast_mul, hct]; ring
  have hb1 : (b1 : ZMod pMod) = ((2 ^ 6 : Nat) : ZMod pMod) * (kHalf : ZMod pMod) := by
    dsimp only [b1]; rw [ZMod.natCast_mod, Nat.cast_mul]
  have hb2 : (b2 : ZMod pMod) = ((2 ^ 251 : Nat) : ZMod pMod) * (kHalf : ZMod pMod) := by
    dsimp only [b2]; rw [ZMod.natCast_mod, Nat.cast_mul, hb1, ← mul_assoc, ← Nat.cast_mul, ← pow_add]
  have ht36 : (t36 : ZMod pMod) = (2 * ((X / 2 ^ 251 : Nat) : ZMod pMod) - ((2 ^ 5 - 1 : Nat) : ZMod pMod)) * (b2 : ZMod pMod) := by
    dsimp only [t36, neg31, neg32, step2]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hneg_cast m32 hm32_lt, m32,
      Nat.cast_sub (by decide : 1 ≤ 2 ^ 5), Nat.cast_one]
    ring
  -- Express `X = X % 2^6 + 2^6 * xMid + 2^251 * (X / 2^251)`!
  have hX_split : X = X % 2 ^ 6 + 2 ^ 6 * xMid + 2 ^ 251 * (X / 2 ^ 251) := by
    have h1 := Nat.div_add_mod X (2 ^ 6)
    have h2 := Nat.div_add_mod (X / 2 ^ 6) (2 ^ 245)
    have hdiv : (X / 2 ^ 6) / 2 ^ 245 = X / 2 ^ 251 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hpow : 2 ^ 6 * 2 ^ 245 = 2 ^ 251 := by rw [← pow_add]
    dsimp only [xMid]; rw [hdiv] at h2
    calc X = 2 ^ 6 * (X / 2 ^ 6) + X % 2 ^ 6 := h1.symm
      _ = 2 ^ 6 * (2 ^ 245 * (X / 2 ^ 251) + (X / 2 ^ 6) % 2 ^ 245) + X % 2 ^ 6 := by rw [h2]
      _ = X % 2 ^ 6 + 2 ^ 6 * ((X / 2 ^ 6) % 2 ^ 245) + (2 ^ 6 * 2 ^ 245) * (X / 2 ^ 251) := by ring
      _ = X % 2 ^ 6 + 2 ^ 6 * ((X / 2 ^ 6) % 2 ^ 245) + 2 ^ 251 * (X / 2 ^ 251) := by rw [hpow]
  have h256_sub : ((2 ^ 256 - 2 ^ 6 : Nat) : ZMod pMod) = ((2 ^ 256 : Nat) : ZMod pMod) - ((2 ^ 6 : Nat) : ZMod pMod) :=
    Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by decide))
  have h245_sub : ((2 ^ 245 - 1 : Nat) : ZMod pMod) = ((2 ^ 245 : Nat) : ZMod pMod) - 1 := by
    rw [Nat.cast_sub (by decide), Nat.cast_one]
  have h5_sub : ((2 ^ 5 - 1 : Nat) : ZMod pMod) = ((2 ^ 5 : Nat) : ZMod pMod) - 1 := by
    rw [Nat.cast_sub (by decide), Nat.cast_one]
  have hpow6_245 : ((2 ^ 245 : Nat) : ZMod pMod) * ((2 ^ 6 : Nat) : ZMod pMod) = ((2 ^ 251 : Nat) : ZMod pMod) := by
    rw [← Nat.cast_mul, ← pow_add]
  have hpow5_251 : ((2 ^ 5 : Nat) : ZMod pMod) * ((2 ^ 251 : Nat) : ZMod pMod) = ((2 ^ 256 : Nat) : ZMod pMod) := by
    rw [← Nat.cast_mul, ← pow_add]
  have h2kh : (2 : ZMod pMod) * (kHalf : ZMod pMod) = (k : ZMod pMod) := by
    rw [hkh, ← mul_assoc, h2inv, one_mul]
  have hy1_cast : (y1 : ZMod pMod) = (yIn : ZMod pMod) + (tmp0 : ZMod pMod) := by
    dsimp only [y1]; rw [ZMod.natCast_mod, Nat.cast_add]
  have hfp : ((t36 : ZMod pMod) - y2) = ((X * k + pMod - yIn : Nat) : ZMod pMod) := by
    rw [ht36]
    dsimp only [y2]
    rw [hy1_cast, htmp0, hb1, hb2, h256_sub, h245_sub, h5_sub]
    have hsub_r : ((X * k + pMod - yIn : Nat) : ZMod pMod) = (X : ZMod pMod) * (k : ZMod pMod) - (yIn : ZMod pMod) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; ring
    rw [hsub_r]
    have hX_fp : (X : ZMod pMod) = ((X % 2 ^ 6 : Nat) : ZMod pMod) + ((2 ^ 6 : Nat) : ZMod pMod) * (xMid : ZMod pMod) +
        ((2 ^ 251 : Nat) : ZMod pMod) * ((X / 2 ^ 251 : Nat) : ZMod pMod) := by
      conv_lhs => rw [hX_split]
      simp only [Nat.cast_add, Nat.cast_mul]
    rw [hX_fp]
    calc (2 * ((X / 2 ^ 251 : Nat) : ZMod pMod) - (((2 ^ 5 : Nat) : ZMod pMod) - 1)) * (((2 ^ 251 : Nat) : ZMod pMod) * (kHalf : ZMod pMod)) -
          ((yIn : ZMod pMod) + (-((((2 ^ 256 : Nat) : ZMod pMod) - ((2 ^ 6 : Nat) : ZMod pMod)) * (kHalf : ZMod pMod)) - ((X % 2 ^ 6 : Nat) : ZMod pMod) * (k : ZMod pMod)) -
            (2 * (xMid : ZMod pMod) - (((2 ^ 245 : Nat) : ZMod pMod) - 1)) * (((2 ^ 6 : Nat) : ZMod pMod) * (kHalf : ZMod pMod)))
        = (((X / 2 ^ 251 : Nat) : ZMod pMod) * ((2 ^ 251 : Nat) : ZMod pMod) + (xMid : ZMod pMod) * ((2 ^ 6 : Nat) : ZMod pMod)) * ((2 : ZMod pMod) * (kHalf : ZMod pMod)) +
          ((X % 2 ^ 6 : Nat) : ZMod pMod) * (k : ZMod pMod) - (yIn : ZMod pMod) +
          ((((2 ^ 256 : Nat) : ZMod pMod) - ((2 ^ 5 : Nat) : ZMod pMod) * ((2 ^ 251 : Nat) : ZMod pMod)) +
            (((2 ^ 251 : Nat) : ZMod pMod) - ((2 ^ 245 : Nat) : ZMod pMod) * ((2 ^ 6 : Nat) : ZMod pMod))) * (kHalf : ZMod pMod) := by ring
      _ = (((X % 2 ^ 6 : Nat) : ZMod pMod) + ((2 ^ 6 : Nat) : ZMod pMod) * (xMid : ZMod pMod) +
            ((2 ^ 251 : Nat) : ZMod pMod) * ((X / 2 ^ 251 : Nat) : ZMod pMod)) * (k : ZMod pMod) - (yIn : ZMod pMod) := by
          rw [h2kh, hpow5_251, hpow6_245]; ring
  rw [hfp, ZMod.val_natCast]

/-- Exact simulation of `yBlindMulPostV3`: maps `yReg` from `yIn` to `(X * k + p - yIn) % p` using ONLY `kVec`! -/
theorem yBlindMulPostV3_sim {n s : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1) (fk fw : Nat)
    (xReg tmp yReg carry : List Wire) (cout cin zpad : Wire)
    (hfk : fk ≤ 256) (hfw_lo : 34 ≤ fw) (hfw_hi : 2 * fw ≤ 256)
    (hx : xReg.length = 256) (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (kVec : ClVec 256 s) (read : ConstantBit n → Bool) (h : Fin s → Bool)
    (hk_lt : clVecVal kVec h < ECDSAAdd.p) :
    CatHistSim y read (yBlindMulPostV3 (n := n) q y cl0 cl1 fk fw xReg tmp yReg carry cout cin zpad kVec) h
      (fun _ => True)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindMulPostV3 fk fw xReg (clVecVal kVec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
      (fun _ _ => false) := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have hcnt := List.nodup_iff_count.mp hnd
  have hy_nd : yReg.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnot_y : ∀ u ∈ q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ carry), u ∉ yReg := fun u hu hmy => by
    have h1 := List.count_pos_iff.mpr hu; have h2 := List.count_pos_iff.mpr hmy; have h3 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  obtain ⟨hh_len, hh_cnt, hh_val⟩ := headChunk6_props xReg hx
  obtain ⟨ht_len, ht_cnt, ht_val⟩ := tailChunk5_props xReg hx
  have hmid_len : ((xReg.drop 6).take 245).length = 245 := by simp [hx]
  have hmid_cnt : ∀ u, ((xReg.drop 6).take 245).count u ≤ xReg.count u := fun u =>
    ((List.take_sublist 245 (xReg.drop 6)).trans (List.drop_sublist 6 xReg)).count_le u
  have hch_len : ∀ ch ∈ splitSigned7_35 ((xReg.drop 6).take 245), ch.rest.length ≤ 5 := fun ch hch => by
    have := (splitSignedW_chunk_props 7 35 ((xReg.drop 6).take 245) ch hch).1; omega
  have hch_nd : ∀ ch ∈ splitSigned7_35 ((xReg.drop 6).take 245),
      (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: ch.neg :: ch.a :: (ch.rest ++ tmp ++ yReg ++ carry)).Nodup := by
    intro ch hch; apply List.nodup_iff_count.mpr; intro u
    have h1 := ((splitSignedW_chunk_props 7 35 ((xReg.drop 6).take 245) ch hch).2 u).trans (hmid_cnt u); have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hnd_h0 : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (headChunk6 xReg).1 :: ((headChunk6 xReg).2 ++ tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := hh_cnt u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hnd_t5 : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (tailChunk5 xReg).1 :: ((tailChunk5 xReg).2 ++ tmp ++ yReg ++ carry)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have h1 := ht_cnt u; have h2 := hcnt u
    simp only [List.count_cons, List.count_append] at h1 h2 ⊢; omega
  have hdisj_mid : ∀ c ∈ splitSigned7_35 ((xReg.drop 6).take 245), ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ yReg := fun c hc u hu hmy => by
    have h1 := ((splitSignedW_chunk_props 7 35 ((xReg.drop 6).take 245) c hc).2 u).trans (hmid_cnt u); have h2 := List.count_pos_iff.mpr hu
    exact hnot_y u (by simp [List.count_pos_iff.mp (show 0 < xReg.count u by omega)]) hmy
  have hcongr_gsc : ∀ (l : List SignedChunk), (∀ c ∈ l, ∀ u ∈ c.neg :: c.a :: c.rest, u ∉ yReg) →
      ∀ (bVal yVal newY : Nat) (st : BasisState),
        (GoodSignedChunks true fk fw l bVal yVal (setRegVal yReg newY st) ↔ GoodSignedChunks true fk fw l bVal yVal st) ∧
        signedChunksAfterY true l bVal yVal (setRegVal yReg newY st) = signedChunksAfterY true l bVal yVal st := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; exact ⟨Iff.rfl, rfl⟩
    | cons c ctl ih =>
      intro hd bVal yVal newY st
      have hneg := setRegVal_outside yReg newY st c.neg (hd c List.mem_cons_self c.neg List.mem_cons_self)
      have hmsb := msbVal_congr _ _ _ (fun u hu => setRegVal_outside yReg newY st u (hd c List.mem_cons_self u (List.mem_cons_of_mem _ hu)))
      have heff : signedChunkEffNeg true c (setRegVal yReg newY st) = signedChunkEffNeg true c st := by simp [signedChunkEffNeg, hneg]
      have htmp_eq : signedChunkTmpVal c bVal (setRegVal yReg newY st) = signedChunkTmpVal c bVal st := by simp [signedChunkTmpVal, signedChunkAddrVal, hneg, hmsb]
      have hnxt : signedChunkNextY true c bVal yVal (setRegVal yReg newY st) = signedChunkNextY true c bVal yVal st := by simp [signedChunkNextY, heff, htmp_eq]
      have hr := ih (fun c' hc' => hd c' (List.mem_cons_of_mem _ hc'))
        ((2 ^ (c.rest.length + 2) * bVal) % ECDSAAdd.p) (signedChunkNextY true c bVal yVal st) newY st
      exact ⟨by simp only [GoodSignedChunks, heff, htmp_eq, hnxt]; exact and_congr_right (fun _ => hr.1),
             by simp only [signedChunksAfterY, hnxt]; exact hr.2⟩
  have hdisj_t5 : ∀ u ∈ (tailChunk5 xReg).1 :: (tailChunk5 xReg).2, u ∉ yReg := fun u hu hmy => by
    have h1 := ht_cnt u; have h2 := List.count_pos_iff.mpr hu
    exact hnot_y u (by simp [List.count_pos_iff.mp (show 0 < xReg.count u by omega)]) hmy
  let h0 := headChunk6 xReg
  let mid := splitSigned7_35 ((xReg.drop 6).take 245)
  let t5 := tailChunk5 xReg
  let s1 := s + yBlindFusedChunk0Len fk fw tmp yReg carry cout cin zpad h0.2.length
  let b1 := yBlindFusedChunk0BaseOut fk fw tmp yReg carry cout cin zpad h0.2.length s
  let s2 := s1 + signedChunksTotalLen fk fw tmp yReg carry cout cin zpad mid
  let b2 := yBlindSignedChunksLoopBaseOut fk fw tmp yReg carry cout cin zpad mid s1 b1
  have hp1 := yBlindFusedChunk0_sim (n := n) q y cl0 cl1 hne fk fw h0.1 h0.2 tmp yReg carry cout cin zpad kVec
    hfk hfw_lo hfw_hi htmp hy hcar hh_len hnd_h0 read h hk_lt
  have hp12 : CatHistSim y read
      ((yBlindFusedChunk0 (n := n) q y cl0 cl1 fk fw h0.1 h0.2 tmp yReg carry cout cin zpad kVec).append
        (yBlindSignedChunksLoop q y cl0 cl1 true fk fw tmp yReg carry cout cin zpad mid s1 b1)) h
      (fun h2 => clVecVal b2 h2 = (2 ^ 245 * ((2 ^ 6 * ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)) % ECDSAAdd.p)) % ECDSAAdd.p)
      (fun _ st =>
        st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
        st cout = false ∧ st cin = false ∧ st zpad = false ∧
        (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
        ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
        GoodYBlindMulPostV3 fk fw xReg (clVecVal kVec h) (ECDSAAdd.regValue yReg st) st)
      (fun _ st =>
        let tmp0 := fusedChunk0TmpVal (clVecVal kVec h) (msbVal (h0.1 :: h0.2) st)
        let y1 := (ECDSAAdd.regValue yReg st + tmp0) % ECDSAAdd.p
        let b1v := (2 ^ 6 * ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)) % ECDSAAdd.p
        setRegVal yReg (signedChunksAfterY true mid b1v y1 st) st)
      (fun _ _ => false) := by
    have hmid_bits : signedChunksBits mid = 245 := by
      have := (splitSignedW_chunksVal 7 (by decide) 35 ((xReg.drop 6).take 245) (fun _ => false) (by omega) (by rw [hmid_len]; right; right; decide)).2
      rw [hmid_len] at this; exact this
    refine CatHistSim.seq hp1
      (fun h1 _ hb1 => yBlindSignedChunksLoop_sim q y cl0 cl1 hne true fk fw tmp yReg carry cout cin zpad
        hfk hfw_lo hfw_hi htmp hy hcar hy_nd mid hch_len hch_nd read s1 b1 h1 (by rw [hb1]; exact Nat.mod_lt _ p_pos))
      (fun _ _ _ _ hb1 hb2 => by rw [hb2, hmid_bits, hb1])
      (fun _ _ _ _ _ ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgood⟩ =>
        ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, hylt, hgood.1⟩)
      (fun h1 _ st _ _ hb1 ⟨hq0, hy0, hc0, hc1, hco, hci, hzp, htmp0, hca, _, hgood⟩ => by
        let y1 := (ECDSAAdd.regValue yReg st + fusedChunk0TmpVal (clVecVal kVec h) (msbVal (h0.1 :: h0.2) st)) % ECDSAAdd.p
        have hy1_lt : y1 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y1 st) = y1 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy1_lt.trans p_lt_two256)]
        refine ⟨(setRegVal_outside yReg _ _ q (hnot_y q (by simp))).trans hq0,
          (setRegVal_outside yReg _ _ y (hnot_y y (by simp))).trans hy0,
          (setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp))).trans hc0,
          (setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp))).trans hc1,
          (setRegVal_outside yReg _ _ cout (hnot_y cout (by simp))).trans hco,
          (setRegVal_outside yReg _ _ cin (hnot_y cin (by simp))).trans hci,
          (setRegVal_outside yReg _ _ zpad (hnot_y zpad (by simp))).trans hzp,
          fun w hw => (setRegVal_outside yReg _ _ w (hnot_y w (by simp [hw]))).trans (htmp0 w hw),
          fun w hw => (setRegVal_outside yReg _ _ w (hnot_y w (by simp [hw]))).trans (hca w hw),
          by rw [hry]; exact hy1_lt,
          by rw [hb1, hry, (hcongr_gsc mid hdisj_mid _ _ _ st).1]; exact hgood.2⟩)
      (fun h1 _ st _ _ hb1 _ _ => by
        let y1 := (ECDSAAdd.regValue yReg st + fusedChunk0TmpVal (clVecVal kVec h) (msbVal (h0.1 :: h0.2) st)) % ECDSAAdd.p
        have hy1_lt : y1 < ECDSAAdd.p := Nat.mod_lt _ p_pos
        have hry : ECDSAAdd.regValue yReg (setRegVal yReg y1 st) = y1 := by
          rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy1_lt.trans p_lt_two256)]
        refine ⟨?_, rfl⟩
        rw [setRegVal_setRegVal yReg hy_nd, hb1, hry, (hcongr_gsc mid hdisj_mid _ _ _ st).2])
  have hp123 := CatHistSim.seq hp12
    (fun h2 _ hb2 => yBlindExactTailChunk5_sim q y cl0 cl1 hne t5.1 t5.2 tmp yReg carry cout cin zpad b2
      htmp hy hcar ht_len hnd_t5 read h2 (by rw [hb2]; exact Nat.mod_lt _ p_pos))
    (Hout := fun _ => True)
    (Vout := fun _ st =>
      st q = false ∧ st y = false ∧ st cl0 = false ∧ st cl1 = false ∧
      st cout = false ∧ st cin = false ∧ st zpad = false ∧
      (∀ w ∈ tmp, st w = false) ∧ (∀ w ∈ carry, st w = false) ∧
      ECDSAAdd.regValue yReg st < ECDSAAdd.p ∧
      GoodYBlindMulPostV3 fk fw xReg (clVecVal kVec h) (ECDSAAdd.regValue yReg st) st)
    (Fout := fun _ st =>
      setRegVal yReg ((ECDSAAdd.regValue xReg st * clVecVal kVec h + ECDSAAdd.p - ECDSAAdd.regValue yReg st) % ECDSAAdd.p) st)
    (Pout := fun _ _ => false)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ hv => hv)
    (fun _ _ st _ _ _ ⟨hq0, hy0, hc0, hc1, hco, hci, _, htmp0, hca, _, _⟩ => by
      let tmp0 := fusedChunk0TmpVal (clVecVal kVec h) (msbVal (h0.1 :: h0.2) st)
      let y1 := (ECDSAAdd.regValue yReg st + tmp0) % ECDSAAdd.p
      let b1v := (2 ^ 6 * ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)) % ECDSAAdd.p
      let y2v := signedChunksAfterY true mid b1v y1 st
      have hy2_lt : y2v < ECDSAAdd.p := signedChunksAfterY_lt true _ _ _ st
      have hry : ECDSAAdd.regValue yReg (setRegVal yReg y2v st) = y2v := by
        rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy2_lt.trans p_lt_two256)]
      refine ⟨(setRegVal_outside yReg _ _ q (hnot_y q (by simp))).trans hq0,
        (setRegVal_outside yReg _ _ y (hnot_y y (by simp))).trans hy0,
        (setRegVal_outside yReg _ _ cl0 (hnot_y cl0 (by simp))).trans hc0,
        (setRegVal_outside yReg _ _ cl1 (hnot_y cl1 (by simp))).trans hc1,
        (setRegVal_outside yReg _ _ cout (hnot_y cout (by simp))).trans hco,
        (setRegVal_outside yReg _ _ cin (hnot_y cin (by simp))).trans hci,
        fun w hw => (setRegVal_outside yReg _ _ w (hnot_y w (by simp [hw]))).trans (htmp0 w hw),
        fun w hw => (setRegVal_outside yReg _ _ w (hnot_y w (by simp [hw]))).trans (hca w hw),
        by rw [hry]; exact hy2_lt⟩)
    (fun h2 _ st _ _ hb2 _ ⟨_, _, _, _, _, _, _, _, _, hylt, _⟩ => by
      let tmp0 := fusedChunk0TmpVal (clVecVal kVec h) (msbVal (h0.1 :: h0.2) st)
      let y1 := (ECDSAAdd.regValue yReg st + tmp0) % ECDSAAdd.p
      let b1v := (2 ^ 6 * ((secp256k1_inv2 * clVecVal kVec h) % ECDSAAdd.p)) % ECDSAAdd.p
      let y2v := signedChunksAfterY true mid b1v y1 st
      have hy1_lt : y1 < ECDSAAdd.p := Nat.mod_lt _ p_pos
      have hy2_lt : y2v < ECDSAAdd.p := signedChunksAfterY_lt true _ _ _ st
      have hry : ECDSAAdd.regValue yReg (setRegVal yReg y2v st) = y2v := by
        rw [setRegVal_regValue yReg hy_nd, hy, Nat.mod_eq_of_lt (hy2_lt.trans p_lt_two256)]
      have ht5_same : msbVal (t5.1 :: t5.2) (setRegVal yReg y2v st) = msbVal (t5.1 :: t5.2) st :=
        msbVal_congr (t5.1 :: t5.2) _ st (fun u hu => setRegVal_outside yReg y2v st u (hdisj_t5 u hu))
      refine ⟨?_, rfl⟩
      dsimp only
      rw [setRegVal_setRegVal yReg hy_nd, hb2, hry, ht5_same]
      obtain ⟨hv_mid, hb_mid⟩ := splitSignedW_chunksVal 7 (by decide) 35 ((xReg.drop 6).take 245) st (by omega) (by rw [hmid_len]; right; right; decide)
      have hmid_val : ECDSAAdd.regValue ((xReg.drop 6).take 245) st = (ECDSAAdd.regValue xReg st / 2 ^ 6) % 2 ^ 245 := by
        rw [(regValue_take_drop (xReg.drop 6) 245 st (by simp [hx])).1, (regValue_take_drop xReg 6 st (by omega)).2]
      have hy2_fp := signedChunksAfterY_fp true mid b1v y1 st hy1_lt
      simp only [↓reduceIte] at hy2_fp
      change signedChunksVal mid st = ECDSAAdd.regValue ((xReg.drop 6).take 245) st at hv_mid
      change signedChunksBits mid = ((xReg.drop 6).take 245).length at hb_mid
      rw [hv_mid, hmid_val, hb_mid, hmid_len] at hy2_fp
      have hsub_mod : ∀ (pMod a b : Nat) [NeZero pMod], b < pMod →
          (a + pMod - b) % pMod = ((a : ZMod pMod) - (b : ZMod pMod)).val := by
        intro pMod a b _ hb
        have hfp : ((a + pMod - b : Nat) : ZMod pMod) = (a : ZMod pMod) - (b : ZMod pMod) := by
          rw [Nat.cast_sub (Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_left _ _)), Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [← hfp, ZMod.val_natCast]
      have hsub_eq : (exactTail5TmpVal ((2 ^ 245 * b1v) % ECDSAAdd.p) (msbVal (t5.1 :: t5.2) st) + ECDSAAdd.p - y2v) % ECDSAAdd.p =
          ((exactTail5TmpVal ((2 ^ 245 * b1v) % ECDSAAdd.p) (msbVal (t5.1 :: t5.2) st) : ECDSAAdd.Fp) - (y2v : ECDSAAdd.Fp)).val :=
        hsub_mod ECDSAAdd.p _ y2v hy2_lt
      rw [hsub_eq, hy2_fp]
      dsimp only [y1, tmp0, h0, t5]
      rw [hh_val st, ht_val st]
      exact congrArg (setRegVal yReg · st)
        (mod_mulPostV3_arith ECDSAAdd.p secp256k1_inv2 (ECDSAAdd.regValue xReg st) (ECDSAAdd.regValue yReg st)
          (clVecVal kVec h) hylt hk_lt secp256k1_two_mul_inv2_fp c1TailConst_fp))
  unfold yBlindMulPostV3
  exact (CatHistSim.castEnd _ hp123).weaken (fun _ _ _ => trivial) (fun _ _ _ hv => hv) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

attribute [local irreducible] yBlindMulPostV3

/-- Verified total Toffoli / T-gate count of `yBlindDivPreV3 + yBlindMulPostV3` at `(fk=34, fw=66)`:
    `16,428 + 16,101 = 32,529` Toffolis = `130,116` T-gates (vs `43,436` baseline, saving `10,907` Tof/win!). -/
theorem yBlindV3_total_tCount_34_66 {n s1 s2 : Nat} (q y cl0 cl1 : Wire) (hne : cl0 ≠ cl1)
    (xReg tmp yReg carry S : List Wire) (cout cin zpad : Wire)
    (hx : xReg.length = 256) (htmp : tmp.length = 256) (hy : yReg.length = 256) (hcar : carry.length = 256)
    (hnd : (q :: y :: cl0 :: cl1 :: cout :: cin :: zpad :: (xReg ++ tmp ++ yReg ++ carry)).Nodup)
    (hq : q ∈ S) (hyS : y ∈ S) (hcl0 : cl0 ∈ S) (hcl1 : cl1 ∈ S) (hxS : xReg ⊆ S)
    (hsub : (cout :: cin :: zpad :: (tmp ++ yReg ++ carry)) ⊆ S)
    (k1 : ClVec 256 s1) (k2 : ClVec 256 s2)
    (read : ConstantBit n → Bool) (h1 : Fin s1 → Bool) (h2 : Fin s2 → Bool) :
    ((yBlindDivPreV3 (n := n) q y cl0 cl1 34 66 xReg tmp yReg carry cout cin zpad htmp k1).instantiate read h1).tCount +
    ((yBlindMulPostV3 (n := n) q y cl0 cl1 34 66 xReg tmp yReg carry cout cin zpad k2).instantiate read h2).tCount ≤
      4 * 32529 := by
  have hd := yBlindDivPreV3_tCount (n := n) q y cl0 cl1 hne 34 66 xReg tmp yReg carry cout cin zpad
    (by decide) (by decide) (by decide) hx htmp hy hcar k1 read h1
  have hm := (yBlindMulPostV3_props (n := n) q y cl0 cl1 hne 34 66 xReg tmp yReg carry S cout cin zpad
    (by decide) (by decide) (by decide) hx htmp hy hcar hnd hq hyS hcl0 hcl1 hxS hsub k2).2.2.1 read h2
  omega

/-! ## Section B.4. Zero-`K0` Single-Coin (`k ∈ Fin (2^256)`) Failure-Cardinality Theorems -/

/-- Next `Fp` multiplier after one signed chunk `ch` at bit shift `shift`. -/
def signedStepM (subMode : Bool) (shift : Nat) (ch : SignedChunk) (M : ECDSAAdd.Fp) (st : BasisState) : ECDSAAdd.Fp :=
  let delta : ECDSAAdd.Fp :=
    (2 * (ch.uVal st : ECDSAAdd.Fp) - ((2 ^ (ch.rest.length + 2) - 1 : Nat) : ECDSAAdd.Fp)) *
      ((2 ^ shift : Nat) : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp)
  if subMode then M - delta else M + delta

/-- Predicate asserting that every boundary multiplier along `chunks` starting at `(shift, M)` is nonzero in `Fp`. -/
def AllBoundaryMNonZero (subMode : Bool) : List SignedChunk → Nat → ECDSAAdd.Fp → BasisState → Prop
  | [], _, M, _ => M ≠ 0
  | ch :: cs, shift, M, st =>
    M ≠ 0 ∧ AllBoundaryMNonZero subMode cs (shift + (ch.rest.length + 2)) (signedStepM subMode shift ch M st) st

theorem allBoundaryMNonZero_head {subMode : Bool} {chunks : List SignedChunk} {shift : Nat} {M : ECDSAAdd.Fp} {st : BasisState}
    (h : AllBoundaryMNonZero subMode chunks shift M st) : M ≠ 0 := by
  cases chunks with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem gsc_nil {fk fw : Nat} (subMode : Bool) (st : BasisState) (Y_off : ECDSAAdd.Fp)
    (shift : Nat) (M : ECDSAAdd.Fp) :
    (Finset.univ.filter (fun k : ECDSAAdd.Fp =>
      ¬ GoodSignedChunks subMode fk fw List.nil
        ((2 ^ shift * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
        ((M * k + Y_off).val) st)).card ≤
      0 * (2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
  have hempty : Finset.univ.filter (fun k : ECDSAAdd.Fp => ¬ GoodSignedChunks subMode fk fw List.nil
      ((2 ^ shift * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p) ((M * k + Y_off).val) st) = ∅ := by
    ext k; simp [GoodSignedChunks]
  rw [hempty, Finset.card_empty]; simp

private theorem gsc_htmp (subMode : Bool) (st : BasisState) (sh : Nat) (ch : SignedChunk) (M k : ECDSAAdd.Fp) :
    let M' := signedStepM subMode sh ch M st
    let effNeg := signedChunkEffNeg subMode ch st
    let baseV := (2 ^ sh * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p
    ((2 * signedChunkAddrVal ch st + 1) * baseV) % ECDSAAdd.p =
      (if effNeg then (M - M') * k else (M' - M) * k).val := by
  intro M' effNeg baseV
  have hlow_lt : msbVal (ch.a :: ch.rest) st < 2 ^ (ch.rest.length + 1) := by
    simpa using msbVal_lt (ch.a :: ch.rest) st
  have hpow_ge : 1 ≤ 2 ^ (ch.rest.length + 1) := Nat.one_le_pow _ 2 (by decide)
  have hpow2_eq : (2 ^ (ch.rest.length + 2) : Nat) = 2 * 2 ^ (ch.rest.length + 1) := by rw [pow_succ']
  have hpow2_ge : 1 ≤ 2 ^ (ch.rest.length + 2) := by omega
  have hu_eq : (ch.uVal st : ECDSAAdd.Fp) =
      (if st ch.neg then ((2 ^ (ch.rest.length + 1) : Nat) : ECDSAAdd.Fp) else 0) + (msbVal (ch.a :: ch.rest) st : ECDSAAdd.Fp) := by
    rw [SignedChunk.uVal_eq, Nat.cast_add]; cases st ch.neg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
  have h2m1 : ((2 ^ (ch.rest.length + 2) - 1 : Nat) : ECDSAAdd.Fp) = 2 * ((2 ^ (ch.rest.length + 1) : Nat) : ECDSAAdd.Fp) - 1 := by
    rw [Nat.cast_sub hpow2_ge, hpow2_eq, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  have hbv : (baseV : ECDSAAdd.Fp) = ((2 ^ sh : Nat) : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp) * k := by
    dsimp only [baseV]
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]; ring
  have hfp : ((((2 * signedChunkAddrVal ch st + 1) * baseV : Nat) : ECDSAAdd.Fp)) =
      if effNeg then (M - M') * k else (M' - M) * k := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one, hbv]
    dsimp only [effNeg, signedChunkEffNeg, signedChunkAddrVal, M', signedStepM]
    cases hn : st ch.neg with
    | true =>
      simp only [hn, Bool.not_true, ↓reduceIte] at hu_eq ⊢
      cases subMode <;> simp only [Bool.false_eq_true, ↓reduceIte, hu_eq, h2m1] <;> ring
    | false =>
      simp only [hn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_add] at hu_eq ⊢
      have hflip : ((2 ^ (ch.rest.length + 1) - 1 - msbVal (ch.a :: ch.rest) st : Nat) : ECDSAAdd.Fp) =
          ((2 ^ (ch.rest.length + 1) : Nat) : ECDSAAdd.Fp) - 1 - (msbVal (ch.a :: ch.rest) st : ECDSAAdd.Fp) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hpow_ge, Nat.cast_one]
      cases subMode <;> simp only [Bool.false_eq_true, ↓reduceIte, hu_eq, h2m1, hflip] <;> ring
  have hv := congrArg ZMod.val hfp; simpa only [ZMod.val_natCast] using hv

private theorem card_filter_le_add {α : Type*} (s : Finset α) (r p q : α → Prop)
    [DecidablePred r] [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ s, r x → p x ∨ q x) :
    (s.filter r).card ≤ (s.filter p).card + (s.filter q).card := by
  classical
  have hsub : s.filter r ⊆ s.filter p ∪ s.filter q := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases h x hx.1 hx.2 with hp | hq
    · exact Or.inl ⟨hx.1, hp⟩
    · exact Or.inr ⟨hx.1, hq⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem gsc_step_base (pMod sh w x : Nat) :
    (2 ^ w * ((2 ^ sh * x) % pMod)) % pMod = (2 ^ (sh + w) * x) % pMod := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, ← pow_add, Nat.add_comm w sh]

private theorem gsc_hnxt (subMode : Bool) (st : BasisState) (Y_off : ECDSAAdd.Fp)
    (ch : SignedChunk) (shift : Nat) (M k : ECDSAAdd.Fp) :
    let M' := signedStepM subMode shift ch M st
    signedChunkNextY subMode ch ((2 ^ shift * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
      ((M * k + Y_off).val) st = (M' * k + Y_off).val := by
  intro M'
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  have htmp_eq : signedChunkTmpVal ch ((2 ^ shift * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p) st =
      (if signedChunkEffNeg subMode ch st then (M - M') * k else (M' - M) * k).val :=
    gsc_htmp subMode st shift ch M k
  unfold signedChunkNextY; rw [htmp_eq]
  cases h : signedChunkEffNeg subMode ch st
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact zmod_lin_add_val ECDSAAdd.p M M' Y_off k
  · simp only [↓reduceIte]
    exact zmod_lin_sub_val ECDSAAdd.p M M' Y_off k

private theorem gsc_imp {fk fw : Nat} (subMode : Bool) (st : BasisState) (Y_off : ECDSAAdd.Fp)
    (ch : SignedChunk) (cs : List SignedChunk) (shift : Nat) (M k : ECDSAAdd.Fp) :
    let M' := signedStepM subMode shift ch M st
    ¬ GoodSignedChunks subMode fk fw (ch :: cs)
        ((2 ^ shift * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
        ((M * k + Y_off).val) st →
    (let yIn := (M * k + Y_off).val
     let tmp := (if signedChunkEffNeg subMode ch st then (M - M') * k else (M' - M) * k).val
     ¬ GoodWindowedSigned fk fw (signedChunkEffNeg subMode ch st) tmp yIn) ∨
    ¬ GoodSignedChunks subMode fk fw cs
        ((2 ^ (shift + (ch.rest.length + 2)) * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
        ((M' * k + Y_off).val) st := by
  intro M' hk
  simp only [GoodSignedChunks, not_and_or] at hk
  have hstep_base := gsc_step_base ECDSAAdd.p shift (ch.rest.length + 2) ((secp256k1_inv2 * k.val) % ECDSAAdd.p)
  have htmp_eq : signedChunkTmpVal ch ((2 ^ shift * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p) st =
      (if signedChunkEffNeg subMode ch st then (M - M') * k else (M' - M) * k).val :=
    gsc_htmp subMode st shift ch M k
  have hnxt_eq := gsc_hnxt subMode st Y_off ch shift M k
  rcases hk with h1 | h2
  · left; rw [← htmp_eq]; exact h1
  · right; rw [← hnxt_eq, ← hstep_base]; exact h2

/-- Inductive zero-`K0` failure-cardinality bound across any list of signed chunks! -/
theorem goodSignedChunks_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (subMode : Bool) (st : BasisState) (Y_off : ECDSAAdd.Fp) :
    ∀ (chunks : List SignedChunk) (shift : Nat) (M : ECDSAAdd.Fp),
      AllBoundaryMNonZero subMode chunks shift M st →
      (Finset.univ.filter (fun k : ECDSAAdd.Fp =>
        ¬ GoodSignedChunks subMode fk fw chunks
          ((2 ^ shift * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
          ((M * k + Y_off).val) st)).card ≤
        chunks.length * (2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
  intro chunks; induction chunks with
  | nil => intro shift M _; exact gsc_nil subMode st Y_off shift M
  | cons ch cs ih =>
    intro shift M ⟨hM, hrest⟩
    let M' := signedStepM subMode shift ch M st
    have hM' : M' ≠ 0 := allBoundaryMNonZero_head hrest
    have h1 := windowedSigned_linear_bad_card hfk hfw_hi (signedChunkEffNeg subMode ch st) M M' Y_off hM hM'
    have h2 := ih (shift + (ch.rest.length + 2)) M' hrest
    have htot := (card_filter_le_add Finset.univ _ _ _ (fun k _ hk => gsc_imp subMode st Y_off ch cs shift M k hk)).trans
      (Nat.add_le_add h1 h2)
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact htot

/-- Helper: boundary multiplier formula along `splitSignedW` for Div-Pre (`subMode = false`). -/
private theorem divPre_boundaries_nonzero (xReg : List Wire) (st : BasisState)
    (hx : xReg.length = 256) (hx_nz : (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) ≠ 0) :
    AllBoundaryMNonZero false (splitSigned7_4 xReg) 0 (c1DivConst : ECDSAAdd.Fp) st := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let X := ECDSAAdd.regValue xReg st
  let M_of (s : Nat) : ECDSAAdd.Fp := ((2 ^ 256 + 2 * (X % 2 ^ s) - 2 ^ s : Nat) : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp)
  have hM0 : M_of 0 = (c1DivConst : ECDSAAdd.Fp) := by
    dsimp only [M_of]
    simp only [pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero]
    rw [← c1DivConst_fp]
    calc ((2 : ECDSAAdd.Fp) * (c1DivConst : ECDSAAdd.Fp)) * (secp256k1_inv2 : ECDSAAdd.Fp)
        = ((2 : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp)) * (c1DivConst : ECDSAAdd.Fp) := mul_right_comm _ _ _
      _ = (c1DivConst : ECDSAAdd.Fp) := by rw [secp256k1_two_mul_inv2_fp, one_mul]
  have hM_nz : ∀ s : Nat, (s = 0 ∨ (1 ≤ s ∧ s ≤ 252) ∨ s = 256) → M_of s ≠ 0 := by
    intro s hs
    rcases hs with rfl | ⟨hs1, hs2⟩ | rfl
    · rw [hM0]
      apply fp_ne_zero_of_nat_mod_ne
      have hlt : c1DivConst < ECDSAAdd.p := by have := p_add_cNat; unfold cNat c1DivConst at *; omega
      rw [Nat.mod_eq_of_lt hlt]; unfold c1DivConst; decide
    · exact mul_ne_zero (fp_ne_zero_of_nat_mod_ne (secp256k1_zero_k0_div_ok hs1 hs2 X)) fp_inv2_ne_zero
    · have hXlt : X < 2 ^ 256 := by simpa [hx] using ECDSAAdd.Arithmetic.regValue_lt xReg st
      have heq : 2 ^ 256 + 2 * (X % 2 ^ 256) - 2 ^ 256 = 2 * X := by rw [Nat.mod_eq_of_lt hXlt]; omega
      dsimp only [M_of]; rw [heq, Nat.cast_mul, Nat.cast_two]
      have hsimpl : ((2 : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp)) * (secp256k1_inv2 : ECDSAAdd.Fp) = (X : ECDSAAdd.Fp) := by
        calc ((2 : ECDSAAdd.Fp) * (X : ECDSAAdd.Fp)) * (secp256k1_inv2 : ECDSAAdd.Fp)
            = ((2 : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp)) * (X : ECDSAAdd.Fp) := mul_right_comm _ _ _
          _ = (X : ECDSAAdd.Fp) := by rw [secp256k1_two_mul_inv2_fp, one_mul]
      rw [hsimpl]; exact hx_nz
  -- Step relation: adding signed chunk covering `xReg[s .. s + w - 1]` maps `M_of s` to `M_of (s + w)`!
  have hstep_M : ∀ (pMod : Nat) [NeZero pMod] (s w inv2 : Nat),
      s + w ≤ 256 → 2 ≤ w →
      let u := (X / 2 ^ s) % 2 ^ w
      ((2 ^ 256 + 2 * (X % 2 ^ s) - 2 ^ s : Nat) : ZMod pMod) * (inv2 : ZMod pMod) +
        (2 * (u : ZMod pMod) - ((2 ^ w - 1 : Nat) : ZMod pMod)) * ((2 ^ s : Nat) : ZMod pMod) * (inv2 : ZMod pMod) =
      ((2 ^ 256 + 2 * (X % 2 ^ (s + w)) - 2 ^ (s + w) : Nat) : ZMod pMod) * (inv2 : ZMod pMod) := by
    intro pMod _ s w inv2 hsw hw u
    have h1 : 2 ^ s ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (s + w) ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hsw
    have hmod_step : X % 2 ^ (s + w) = X % 2 ^ s + 2 ^ s * u := by
      dsimp only [u]
      have hdm := Nat.div_add_mod X (2 ^ s)
      have hdm2 := Nat.div_add_mod (X / 2 ^ s) (2 ^ w)
      have hdiv : (X / 2 ^ s) / 2 ^ w = X / 2 ^ (s + w) := by rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hlt : X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ w) < 2 ^ (s + w) := by
        have ha := Nat.mod_lt X (Nat.two_pow_pos s)
        have hb := Nat.mod_lt (X / 2 ^ s) (Nat.two_pow_pos w)
        have hmul : ((X / 2 ^ s) % 2 ^ w + 1) * 2 ^ s ≤ 2 ^ w * 2 ^ s := Nat.mul_le_mul_right _ hb
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ s), Nat.mul_comm (2 ^ w), ← pow_add] at hmul; omega
      have hdecomp : X = (X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ w)) + 2 ^ (s + w) * (X / 2 ^ (s + w)) := by
        rw [hdiv] at hdm2
        calc X = 2 ^ s * (X / 2 ^ s) + X % 2 ^ s := hdm.symm
          _ = 2 ^ s * (2 ^ w * (X / 2 ^ (s + w)) + (X / 2 ^ s) % 2 ^ w) + X % 2 ^ s := by rw [hdm2]
          _ = (X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ w)) + (2 ^ s * 2 ^ w) * (X / 2 ^ (s + w)) := by ring
          _ = (X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ w)) + 2 ^ (s + w) * (X / 2 ^ (s + w)) := by rw [← pow_add]
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [Nat.cast_sub (le_trans h1 (Nat.le_add_right _ _)), Nat.cast_add, Nat.cast_mul, Nat.cast_two,
      Nat.cast_sub (le_trans h2 (Nat.le_add_right _ _)), Nat.cast_add, Nat.cast_mul, Nat.cast_two,
      Nat.cast_sub (Nat.one_le_pow w 2 (by decide)), Nat.cast_one,
      hmod_step, Nat.cast_add, Nat.cast_mul, pow_add, Nat.cast_mul]
    ring
  -- Induction over `fuel` slices of `xReg.drop s`!
  have haux : ∀ (fuel s : Nat), s + fuel * 7 = 259 → s ≤ 256 → (s = 0 ∨ (1 ≤ s ∧ s ≤ 252) ∨ s = 256) →
      AllBoundaryMNonZero false (splitSignedW 7 fuel (xReg.drop s)) s (M_of s) st := by
    intro fuel; induction fuel with
    | zero => intro s h1; omega
    | succ f ih =>
      intro s hsum hsle hsr
      by_cases hlast : s = 252
      · subst hlast
        have hf0 : f = 0 := by omega
        subst hf0
        have hdl : (xReg.drop 252).length = 4 := by simp [hx]
        cases hd : xReg.drop 252 with
        | nil => rw [hd] at hdl; simp at hdl
        | cons d0 ds =>
          have htk : ((d0 :: ds).take 7).length = 4 := by rw [← hd, List.length_take, hdl]; decide
          cases hrev : ((d0 :: ds).take 7).reverse with
          | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp at this
          | cons neg tl =>
            cases tl with
            | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp at this
            | cons a rest =>
              have hr2 : rest.length = 2 := by have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp only [List.length_cons] at this; omega
              have hu : SignedChunk.uVal ⟨neg, a, rest⟩ st = (X / 2 ^ 252) % 2 ^ 4 := by
                rw [SignedChunk.uVal, ← hrev, msbVal_reverse_eq_regValue]
                have htake_all : (d0 :: ds).take 7 = xReg.drop 252 := by rw [← hd]; exact List.take_of_length_le (by omega)
                rw [htake_all, (regValue_take_drop xReg 252 st (by omega)).2]
                have hlt16 : X / 2 ^ 252 < 2 ^ 4 := by
                  have hXlt : X < 2 ^ 252 * 2 ^ 4 := by
                    have h1 : 2 ^ 252 * 2 ^ 4 = 2 ^ 256 := by decide
                    rw [h1]; simpa [hx] using ECDSAAdd.Arithmetic.regValue_lt xReg st
                  exact Nat.div_lt_of_lt_mul hXlt
                rw [Nat.mod_eq_of_lt hlt16]
              have hnext : signedStepM false 252 ⟨neg, a, rest⟩ (M_of 252) st = M_of 256 := by
                dsimp only [signedStepM, M_of]; simp only [Bool.false_eq_true, ↓reduceIte, hr2, hu]
                exact hstep_M ECDSAAdd.p 252 4 secp256k1_inv2 (by decide) (by decide)
              simp only [splitSignedW, hrev, AllBoundaryMNonZero, hnext, hr2]
              exact ⟨hM_nz 252 hsr, hM_nz 256 (Or.inr (Or.inr rfl))⟩
      · have hs_le_245 : s ≤ 245 := by omega
        have hdl : (xReg.drop s).length = 256 - s := by simp [hx]
        cases hd : xReg.drop s with
        | nil => rw [hd] at hdl; simp at hdl; omega
        | cons d0 ds =>
          have htk : ((d0 :: ds).take 7).length = 7 := by rw [← hd, List.length_take, hdl]; omega
          cases hrev : ((d0 :: ds).take 7).reverse with
          | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp at this
          | cons neg tl =>
            cases tl with
            | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp at this
            | cons a rest =>
              have hr5 : rest.length = 5 := by have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp only [List.length_cons] at this; omega
              have hu : SignedChunk.uVal ⟨neg, a, rest⟩ st = (X / 2 ^ s) % 2 ^ 7 := by
                rw [SignedChunk.uVal, ← hrev, msbVal_reverse_eq_regValue, ← hd,
                  (regValue_take_drop (xReg.drop s) 7 st (by omega)).1, (regValue_take_drop xReg s st (by omega)).2]
              have hnext : signedStepM false s ⟨neg, a, rest⟩ (M_of s) st = M_of (s + 7) := by
                dsimp only [signedStepM, M_of]; simp only [Bool.false_eq_true, ↓reduceIte, hr5, hu]
                exact hstep_M ECDSAAdd.p s 7 secp256k1_inv2 (by omega) (by decide)
              have hdrop_eq : (d0 :: ds).drop 7 = xReg.drop (s + 7) := by rw [← hd, List.drop_drop]
              simp only [splitSignedW, hrev, AllBoundaryMNonZero, hnext, hr5, hdrop_eq]
              exact ⟨hM_nz s hsr, ih (s + 7) (by omega) (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
  rw [← hM0]
  have := haux 37 0 (by decide) (by decide) (Or.inl rfl)
  simpa [splitSigned7_4] using this

/-- Zero-`K0` failure-cardinality theorem for `yBlindDivPreV3` over a SINGLE coin `k ∈ Fin (2^256)`!
    At most `cNat + 37 * (2 * cNat + cNat * 2^(256 - fw) + 2^(256 - fk))` coins `k ∈ Fin (2^256)` fail! -/
theorem yBlindDivPreV3_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (xReg : List Wire) (hx : xReg.length = 256) (Y : Nat) (hY : Y < ECDSAAdd.p) (st : BasisState)
    (hx_nz : (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) ≠ 0) :
    (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
      ¬ (k.val < ECDSAAdd.p ∧ GoodYBlindDivPreV3 fk fw xReg k.val Y st))).card ≤
      cNat + 37 * (2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
  let S_hi := Finset.univ.filter (fun k : Fin (2 ^ 256) => ECDSAAdd.p ≤ k.val)
  let S_bad := Finset.univ.filter (fun k : Fin (2 ^ 256) => k.val < ECDSAAdd.p ∧ ¬ GoodYBlindDivPreV3 fk fw xReg k.val Y st)
  have hsub : Finset.univ.filter (fun k : Fin (2 ^ 256) => ¬ (k.val < ECDSAAdd.p ∧ GoodYBlindDivPreV3 fk fw xReg k.val Y st)) ⊆ S_hi ∪ S_bad := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_hi, S_bad] at hk ⊢
    by_cases hlt : k.val < ECDSAAdd.p
    · right; exact ⟨hlt, fun hg => hk ⟨hlt, hg⟩⟩
    · left; omega
  have hhi_card : S_hi.card = cNat := by
    have h1 := Finset.card_bij (fun (x : Fin (2 ^ 256)) (hx' : x ∈ S_hi) =>
        (⟨x.val - ECDSAAdd.p, by have hge := (Finset.mem_filter.mp hx').2; have := x.isLt; have := p_add_cNat; omega⟩ : Fin cNat))
      (s := S_hi) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨ECDSAAdd.p + j.val, by have := j.isLt; have := p_add_cNat; omega⟩,
        by simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; omega, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using h1
  have hbad_le : S_bad.card ≤ 37 * (2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
    let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k => (k.val : ECDSAAdd.Fp)
    have hinj : Set.InjOn f (S_bad : Set (Fin (2 ^ 256))) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S_bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hv := congrArg ZMod.val heq
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hv
      exact Fin.ext hv
    have hmaps : Set.MapsTo f (S_bad : Set (Fin (2 ^ 256)))
        (Finset.univ.filter (fun k : ECDSAAdd.Fp =>
          ¬ GoodSignedChunks false fk fw (splitSigned7_4 xReg)
            ((2 ^ 0 * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
            (((c1DivConst : ECDSAAdd.Fp) * k + (-(Y : ECDSAAdd.Fp))).val) st) : Set ECDSAAdd.Fp) := by
      intro k hk
      simp only [Finset.mem_coe, S_bad, Finset.mem_filter, Finset.mem_univ, true_and, GoodYBlindDivPreV3] at hk ⊢
      have hkval : (f k).val = k.val := by simp [f, ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]
      have hkh : (2 ^ 0 * ((secp256k1_inv2 * (f k).val) % ECDSAAdd.p)) % ECDSAAdd.p = (secp256k1_inv2 * k.val) % ECDSAAdd.p := by
        rw [hkval, pow_zero, Nat.one_mul, Nat.mod_mod]
      have hy0 : (((c1DivConst : ECDSAAdd.Fp) * f k + -(Y : ECDSAAdd.Fp))).val =
          ((c1DivConst * k.val) % ECDSAAdd.p + ECDSAAdd.p - Y) % ECDSAAdd.p := by
        have hfp : (((c1DivConst * k.val) % ECDSAAdd.p + ECDSAAdd.p - Y : Nat) : ECDSAAdd.Fp) =
            (c1DivConst : ECDSAAdd.Fp) * f k + -(Y : ECDSAAdd.Fp) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_self, add_zero, sub_eq_add_neg]
        rw [← hfp, ZMod.val_natCast]
      rw [hkh, hy0]; exact hk.2
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
      ((goodSignedChunks_bad_card hfk hfw_hi false st (-(Y : ECDSAAdd.Fp)) (splitSigned7_4 xReg) 0 (c1DivConst : ECDSAAdd.Fp)
        (divPre_boundaries_nonzero xReg st hx hx_nz)).trans
        (Nat.mul_le_mul_right _ (splitSignedW_length_le 7 37 xReg)))
  have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (le_of_eq hhi_card) hbad_le))
  exact htot

/-- Helper: boundary multiplier formula along `splitSigned7_35` for Mul-Post Method 2 (`subMode = true`, `s = 6, 13, ..., 251`). -/
private theorem mulPost_boundaries_nonzero (xReg : List Wire) (st : BasisState)
    (hx : xReg.length = 256) (hXlt : ECDSAAdd.regValue xReg st < ECDSAAdd.p) :
    let X := ECDSAAdd.regValue xReg st
    let M_of (s : Nat) : ECDSAAdd.Fp :=
      ((((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ 256 : Nat) : Int) : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp)
    M_of 6 ≠ 0 ∧ AllBoundaryMNonZero true (splitSigned7_35 ((xReg.drop 6).take 245)) 6 (M_of 6) st := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  intro X M_of
  have hM_nz : ∀ s : Nat, 1 ≤ s → s ≤ 255 → M_of s ≠ 0 := fun s hs1 hs2 =>
    mul_ne_zero (fp_ne_zero_of_int_mod_ne (secp256k1_zero_k0_mul_ok hs1 hs2 hXlt)) fp_inv2_ne_zero
  have hstep_M : ∀ (pMod : Nat) [NeZero pMod] (s inv2 : Nat),
      s + 7 ≤ 256 →
      let u : Nat := (X / 2 ^ s) % 2 ^ 7
      ((((2 * (X - X % 2 ^ s) + 2 ^ s : Nat) : Int) - (2 ^ 256 : Nat) : Int) : ZMod pMod) * (inv2 : ZMod pMod) -
        (2 * (u : ZMod pMod) - ((2 ^ 7 - 1 : Nat) : ZMod pMod)) * ((2 ^ s : Nat) : ZMod pMod) * (inv2 : ZMod pMod) =
      ((((2 * (X - X % 2 ^ (s + 7)) + 2 ^ (s + 7) : Nat) : Int) - (2 ^ 256 : Nat) : Int) : ZMod pMod) * (inv2 : ZMod pMod) := by
    intro pMod _ s inv2 hsw u
    have hmod_step : X % 2 ^ (s + 7) = X % 2 ^ s + 2 ^ s * u := by
      dsimp only [u]
      have hdm := Nat.div_add_mod X (2 ^ s)
      have hdm2 := Nat.div_add_mod (X / 2 ^ s) (2 ^ 7)
      have hdiv : (X / 2 ^ s) / 2 ^ 7 = X / 2 ^ (s + 7) := by rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hlt : X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ 7) < 2 ^ (s + 7) := by
        have ha := Nat.mod_lt X (Nat.two_pow_pos s)
        have hb := Nat.mod_lt (X / 2 ^ s) (Nat.two_pow_pos 7)
        have hmul : ((X / 2 ^ s) % 2 ^ 7 + 1) * 2 ^ s ≤ 2 ^ 7 * 2 ^ s := Nat.mul_le_mul_right _ hb
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ s), Nat.mul_comm (2 ^ 7), ← pow_add] at hmul; omega
      have hdecomp : X = (X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ 7)) + 2 ^ (s + 7) * (X / 2 ^ (s + 7)) := by
        rw [hdiv] at hdm2
        calc X = 2 ^ s * (X / 2 ^ s) + X % 2 ^ s := hdm.symm
          _ = 2 ^ s * (2 ^ 7 * (X / 2 ^ (s + 7)) + (X / 2 ^ s) % 2 ^ 7) + X % 2 ^ s := by rw [hdm2]
          _ = (X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ 7)) + (2 ^ s * 2 ^ 7) * (X / 2 ^ (s + 7)) := by ring
          _ = (X % 2 ^ s + 2 ^ s * ((X / 2 ^ s) % 2 ^ 7)) + 2 ^ (s + 7) * (X / 2 ^ (s + 7)) := by rw [← pow_add]
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod_step]
    have hle1 : X % 2 ^ s ≤ X := Nat.mod_le X _
    have hle2 : X % 2 ^ s + 2 ^ s * u ≤ X := hmod_step ▸ Nat.mod_le X _
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_sub hle2,
      Nat.cast_sub (by decide : 1 ≤ 2 ^ 7), Nat.cast_two, Nat.cast_one, pow_add]
    ring
  have haux : ∀ (fuel s : Nat), 6 ≤ s → s + fuel * 7 = 251 →
      AllBoundaryMNonZero true (splitSignedW 7 fuel ((xReg.drop s).take (fuel * 7))) s (M_of s) st := by
    intro fuel; induction fuel with
    | zero => intro s hs1 hsum; simp [splitSignedW, AllBoundaryMNonZero]; exact hM_nz s (by omega) (by omega)
    | succ f ih =>
      intro s hs1 hsum
      have hlen_sub : ((xReg.drop s).take ((f + 1) * 7)).length = (f + 1) * 7 := by simp [hx]; omega
      cases hd : (xReg.drop s).take ((f + 1) * 7) with
      | nil => rw [hd] at hlen_sub; simp at hlen_sub
      | cons d0 ds =>
        have htk : ((d0 :: ds).take 7).length = 7 := by rw [← hd, List.length_take, hlen_sub]; omega
        cases hrev : ((d0 :: ds).take 7).reverse with
        | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp at this
        | cons neg tl =>
          cases tl with
          | nil => have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp at this
          | cons a rest =>
            have hr5 : rest.length = 5 := by have := congrArg List.length hrev; rw [List.length_reverse, htk] at this; simp only [List.length_cons] at this; omega
            have htk_eq : (d0 :: ds).take 7 = (xReg.drop s).take 7 := by
              rw [← hd, List.take_take]; congr 1; omega
            have hdrop_eq : (d0 :: ds).drop 7 = (xReg.drop (s + 7)).take (f * 7) := by
              rw [← hd, List.drop_take, List.drop_drop]; congr 1; omega
            have hu : SignedChunk.uVal ⟨neg, a, rest⟩ st = (X / 2 ^ s) % 2 ^ 7 := by
              rw [SignedChunk.uVal, ← hrev, msbVal_reverse_eq_regValue, htk_eq,
                (regValue_take_drop (xReg.drop s) 7 st (by simp [hx]; omega)).1, (regValue_take_drop xReg s st (by omega)).2]
            have hnext : signedStepM true s ⟨neg, a, rest⟩ (M_of s) st = M_of (s + 7) := by
              dsimp only [signedStepM, M_of]; simp only [↓reduceIte, hr5, hu]
              exact hstep_M ECDSAAdd.p s secp256k1_inv2 (by omega)
            simp only [splitSignedW, hrev, AllBoundaryMNonZero, hnext, hr5, hdrop_eq]
            exact ⟨hM_nz s (by omega) (by omega), ih (s + 7) (by omega) (by omega)⟩
  exact ⟨hM_nz 6 (by decide) (by decide), haux 35 6 (by decide) (by decide)⟩

/-- Zero-`K0` failure-cardinality theorem for `yBlindMulPostV3` over a SINGLE coin `k ∈ Fin (2^256)`!
    Works for EVERY `0 < X < p` and EVERY `0 ≤ Y_out < p` (including `Y_out = 0`!), ZERO `X = C_1` edge case!
    At most `cNat + 36 * (2 * cNat + cNat * 2^(256 - fw) + 2^(256 - fk))` coins `k ∈ Fin (2^256)` fail! -/
theorem yBlindMulPostV3_bad_card {fk fw : Nat} (hfk : fk ≤ 256) (hfw_hi : fw ≤ 256)
    (xReg : List Wire) (hx : xReg.length = 256) (Y_out : Nat) (hY : Y_out < ECDSAAdd.p) (st : BasisState)
    (hXlt : ECDSAAdd.regValue xReg st < ECDSAAdd.p)
    (hx_nz : (ECDSAAdd.regValue xReg st : ECDSAAdd.Fp) ≠ 0) :
    (Finset.univ.filter (fun k : Fin (2 ^ 256) =>
      ¬ (k.val < ECDSAAdd.p ∧
         GoodYBlindMulPostV3 fk fw xReg k.val ((ECDSAAdd.regValue xReg st * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p) st))).card ≤
      cNat + 36 * (2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
  let X := ECDSAAdd.regValue xReg st
  let M6 : ECDSAAdd.Fp := ((((2 * (X - X % 2 ^ 6) + 2 ^ 6 : Nat) : Int) - (2 ^ 256 : Nat) : Int) : ECDSAAdd.Fp) * (secp256k1_inv2 : ECDSAAdd.Fp)
  obtain ⟨hM6_nz, hbd_mid⟩ := mulPost_boundaries_nonzero xReg st hx hXlt
  obtain ⟨_, _, hh_val⟩ := headChunk6_props xReg hx
  let S_hi := Finset.univ.filter (fun k : Fin (2 ^ 256) => ECDSAAdd.p ≤ k.val)
  let S_c0 := Finset.univ.filter (fun k : Fin (2 ^ 256) =>
    k.val < ECDSAAdd.p ∧ ¬ GoodWindowedAdd fk fw (fusedChunk0TmpVal k.val (X % 2 ^ 6)) ((X * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p))
  let S_mid := Finset.univ.filter (fun k : Fin (2 ^ 256) =>
    k.val < ECDSAAdd.p ∧
    ¬ GoodSignedChunks true fk fw (splitSigned7_35 ((xReg.drop 6).take 245))
      ((2 ^ 6 * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
      (((X * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p + fusedChunk0TmpVal k.val (X % 2 ^ 6)) % ECDSAAdd.p) st)
  have hsub : Finset.univ.filter (fun k : Fin (2 ^ 256) =>
      ¬ (k.val < ECDSAAdd.p ∧ GoodYBlindMulPostV3 fk fw xReg k.val ((X * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p) st)) ⊆
      (S_hi ∪ S_c0) ∪ S_mid := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodYBlindMulPostV3, hh_val st,
      Finset.mem_union, S_hi, S_c0, S_mid] at hk ⊢
    by_cases hlt : k.val < ECDSAAdd.p
    · by_cases hc0 : GoodWindowedAdd fk fw (fusedChunk0TmpVal k.val (X % 2 ^ 6)) ((X * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p)
      · right; exact ⟨hlt, fun hm => hk ⟨hlt, hc0, hm⟩⟩
      · left; right; exact ⟨hlt, hc0⟩
    · left; left; omega
  have hhi_card : S_hi.card = cNat := by
    have h1 := Finset.card_bij (fun (x : Fin (2 ^ 256)) (hx' : x ∈ S_hi) =>
        (⟨x.val - ECDSAAdd.p, by have hge := (Finset.mem_filter.mp hx').2; have := x.isLt; have := p_add_cNat; omega⟩ : Fin cNat))
      (s := S_hi) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Fin.mk.injEq] at heq; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨ECDSAAdd.p + j.val, by have := j.isLt; have := p_add_cNat; omega⟩,
        by simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]; omega, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using h1
  -- Pure ZMod identity connecting `fusedChunk0TmpVal` to `(M6 - X) * k`!
  have hc0_arith : ∀ (pMod inv2 kv : Nat) [NeZero pMod], kv < pMod →
      (2 : ZMod pMod) * (inv2 : ZMod pMod) = 1 →
      (c1TailConst : ZMod pMod) = ((2 ^ 256 - 2 ^ 6 : Nat) : ZMod pMod) →
      let cTail := (c1TailConst * ((inv2 * kv) % pMod)) % pMod
      let negCT := if cTail = 0 then 0 else pMod - cTail
      let negK := if kv = 0 then 0 else pMod - kv
      let tmp0 : Nat := (negCT + (X % 2 ^ 6) * negK) % pMod
      let M6p : ZMod pMod := ((((2 * (X - X % 2 ^ 6) + 2 ^ 6 : Nat) : Int) - (2 ^ 256 : Nat) : Int) : ZMod pMod) * (inv2 : ZMod pMod)
      (tmp0 : ZMod pMod) = (M6p - (X : ZMod pMod)) * (kv : ZMod pMod) := by
    intro pMod inv2 kv _ hkv h2inv hct cTail negCT negK tmp0 M6p
    have hneg_cast : ∀ a : Nat, a < pMod → ((if a = 0 then 0 else pMod - a : Nat) : ZMod pMod) = -(a : ZMod pMod) := by
      intro a ha; split_ifs with h0
      · simp [h0]
      · rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    have hct_lt : cTail < pMod := Nat.mod_lt _ (NeZero.pos pMod)
    have hle6 : X % 2 ^ 6 ≤ X := Nat.mod_le X _
    dsimp only [tmp0, negCT, negK, M6p]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hneg_cast cTail hct_lt, hneg_cast kv hkv]
    dsimp only [cTail]
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hct,
      Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by decide)),
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle6, Nat.cast_two]
    have h2m : (2 : ZMod pMod) * ((inv2 : ZMod pMod) * (kv : ZMod pMod)) = (kv : ZMod pMod) := by
      rw [← mul_assoc, h2inv, one_mul]
    calc -((((2 ^ 256 : Nat) : ZMod pMod) - ((2 ^ 6 : Nat) : ZMod pMod)) * ((inv2 : ZMod pMod) * (kv : ZMod pMod))) +
          ((X % 2 ^ 6 : Nat) : ZMod pMod) * -(kv : ZMod pMod)
        = ((((2 ^ 6 : Nat) : ZMod pMod) - ((2 ^ 256 : Nat) : ZMod pMod)) * (inv2 : ZMod pMod)) * (kv : ZMod pMod) -
          ((X % 2 ^ 6 : Nat) : ZMod pMod) * ((2 : ZMod pMod) * ((inv2 : ZMod pMod) * (kv : ZMod pMod))) := by rw [h2m]; ring
      _ = ((2 * ((X : ZMod pMod) - ((X % 2 ^ 6 : Nat) : ZMod pMod)) + ((2 ^ 6 : Nat) : ZMod pMod) - ((2 ^ 256 : Nat) : ZMod pMod)) * (inv2 : ZMod pMod) -
          (X : ZMod pMod)) * (kv : ZMod pMod) + (X : ZMod pMod) * (kv : ZMod pMod) - (X : ZMod pMod) * ((2 : ZMod pMod) * ((inv2 : ZMod pMod) * (kv : ZMod pMod))) := by ring
      _ = ((2 * ((X : ZMod pMod) - ((X % 2 ^ 6 : Nat) : ZMod pMod)) + ((2 ^ 6 : Nat) : ZMod pMod) - ((2 ^ 256 : Nat) : ZMod pMod)) * (inv2 : ZMod pMod) -
          (X : ZMod pMod)) * (kv : ZMod pMod) := by rw [h2m]; ring
  let f : Fin (2 ^ 256) → ECDSAAdd.Fp := fun k => (k.val : ECDSAAdd.Fp)
  have hc0_le : S_c0.card ≤ 2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk) := by
    have hinj : Set.InjOn f (S_c0 : Set (Fin (2 ^ 256))) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S_c0, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hv := congrArg ZMod.val heq
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hv; exact Fin.ext hv
    have hmaps : Set.MapsTo f (S_c0 : Set (Fin (2 ^ 256)))
        (Finset.univ.filter (fun k : ECDSAAdd.Fp =>
          let yIn := ((X : ECDSAAdd.Fp) * k + (-(Y_out : ECDSAAdd.Fp))).val
          let tmp := ((M6 - (X : ECDSAAdd.Fp)) * k).val
          ¬ GoodWindowedSigned fk fw false tmp yIn) : Set ECDSAAdd.Fp) := by
      intro k hk
      simp only [Finset.mem_coe, S_c0, Finset.mem_filter, Finset.mem_univ, true_and, GoodWindowedSigned, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      have htmp_eq : ((M6 - (X : ECDSAAdd.Fp)) * f k).val = fusedChunk0TmpVal k.val (X % 2 ^ 6) := by
        have h1 := hc0_arith ECDSAAdd.p secp256k1_inv2 k.val hk.1 secp256k1_two_mul_inv2_fp c1TailConst_fp
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ p_pos)] at hv; exact hv.symm
      have hyin_eq : ((X : ECDSAAdd.Fp) * f k + -(Y_out : ECDSAAdd.Fp)).val = (X * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p := by
        have hfp : ((X * k.val + ECDSAAdd.p - Y_out : Nat) : ECDSAAdd.Fp) = (X : ECDSAAdd.Fp) * f k + -(Y_out : ECDSAAdd.Fp) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero, sub_eq_add_neg]
        rw [← hfp, ZMod.val_natCast]
      rw [htmp_eq, hyin_eq]; exact hk.2
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
      (windowedSigned_linear_bad_card hfk hfw_hi false (X : ECDSAAdd.Fp) M6 (-(Y_out : ECDSAAdd.Fp)) hx_nz hM6_nz)
  have hmid_le : S_mid.card ≤ 35 * (2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)) := by
    have hinj : Set.InjOn f (S_mid : Set (Fin (2 ^ 256))) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hv := congrArg ZMod.val heq
      simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hv; exact Fin.ext hv
    have hmaps : Set.MapsTo f (S_mid : Set (Fin (2 ^ 256)))
        (Finset.univ.filter (fun k : ECDSAAdd.Fp =>
          ¬ GoodSignedChunks true fk fw (splitSigned7_35 ((xReg.drop 6).take 245))
            ((2 ^ 6 * ((secp256k1_inv2 * k.val) % ECDSAAdd.p)) % ECDSAAdd.p)
            ((M6 * k + (-(Y_out : ECDSAAdd.Fp))).val) st) : Set ECDSAAdd.Fp) := by
      intro k hk
      simp only [Finset.mem_coe, S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hkval : (f k).val = k.val := by simp [f, ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]
      have hy1_eq : (M6 * f k + -(Y_out : ECDSAAdd.Fp)).val =
          ((X * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p + fusedChunk0TmpVal k.val (X % 2 ^ 6)) % ECDSAAdd.p := by
        have htmp_fp := hc0_arith ECDSAAdd.p secp256k1_inv2 k.val hk.1 secp256k1_two_mul_inv2_fp c1TailConst_fp
        have hfp : (((X * k.val + ECDSAAdd.p - Y_out) % ECDSAAdd.p + fusedChunk0TmpVal k.val (X % 2 ^ 6) : Nat) : ECDSAAdd.Fp) =
            M6 * f k + -(Y_out : ECDSAAdd.Fp) := by
          rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, add_zero]
          change (X : ECDSAAdd.Fp) * f k - (Y_out : ECDSAAdd.Fp) + (fusedChunk0TmpVal k.val (X % 2 ^ 6) : ECDSAAdd.Fp) = _
          unfold fusedChunk0TmpVal
          rw [htmp_fp]
          exact (fun (a b c d : ECDSAAdd.Fp) => (by ring : a * d - b + (c - a) * d = c * d + -b))
            (X : ECDSAAdd.Fp) (Y_out : ECDSAAdd.Fp) M6 (f k)
        rw [← hfp, ZMod.val_natCast]
      rw [hkval, hy1_eq]; exact hk.2
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
      ((goodSignedChunks_bad_card hfk hfw_hi true st (-(Y_out : ECDSAAdd.Fp))
        (splitSigned7_35 ((xReg.drop 6).take 245)) 6 M6 hbd_mid).trans
        (Nat.mul_le_mul_right _ (splitSignedW_length_le 7 35 ((xReg.drop 6).take 245))))
  have htot := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (le_of_eq hhi_card) hc0_le)) hmid_le))
  exact htot.trans (by
    let B := 2 * cNat + cNat * 2 ^ (256 - fw) + 2 ^ (256 - fk)
    change cNat + B + 35 * B ≤ cNat + 36 * B; omega)

end
end ShorECDLP.Entrant.AnfQromAndBooth7
end MergePart_AnfQromAndBooth7
