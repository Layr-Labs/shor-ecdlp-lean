import ShorECDLP.Submission.Entrant.ECDSAAdd.Part4

set_option Elab.async false

namespace ShorECDLP.Entrant.SuperCodec
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge ECDSAAdd.RecordedQuantum
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Local 91-Wire Escape-Code Super-Codec (`88` Tof pack, `89` Tof unpack, `12` ancillas)

Wire layout (`0..90`):
- `0..6`: `Codec4Opt` 7 live wires (`3` = escape flag, freed to `false` by `superPack`!)
- `7 + 8 * k + j` (`k < 9`, `j < 8`): 9 `MeasuredCodec5` groups' live wires (`j = 0..4` = `f 0..f 4`, `j = 5..7` = `f 6..f 8`)
- `79 + k` (`k < 9`): one-hot escape flags `f[0..8]` (clean ancillas)
- `88, 89, 90`: 3 temporary AND-tree ancillas `t0, t1, t2` (clean ancillas)
-/

private def andC (a b t : Nat) : Program := [Instr.CCX a b t]
private def andU (a b t : Nat) : Program := [Instr.measureX t ([] : List Correction) ([Correction.CZ a b])]
private def fredkin (ctrl a b : Nat) : Program := [Instr.CX b a, Instr.CCX ctrl a b, Instr.CX b a]

private def hW (k j : Nat) : Nat := 7 + 8 * k + j
private def fW (k : Nat) : Nat := 79 + k
private def t0W : Nat := 88
private def t1W : Nat := 89
private def t2W : Nat := 90

private def cZero5 (j : Nat) : Nat :=
  match j with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6

/-- Step 1 of `superPack`: in-place demux of `c[3]` by `(c[5], c[4], c[2], c[1])` into `f[0..8]` (`8` Tof, `0` Meas). -/
private def demuxInit : Program := [Instr.CCX 3 5 87, Instr.CX 3 79, Instr.CX 87 79]
private def demuxStep (u c v : Nat) : Program := [Instr.CCX u c v, Instr.CX v u]

private def demuxC : Program :=
  demuxInit ++
  demuxStep 79 4 83 ++
  demuxStep 79 2 81 ++ demuxStep 83 2 85 ++
  demuxStep 79 1 80 ++ demuxStep 81 1 82 ++ demuxStep 83 1 84 ++ demuxStep 85 1 86

/-- Step 4 of `superUnpack`: measurement-based uncomputation of `f[0..8]` from `c` (`0` Tof, `8` Meas). -/
private def undemuxStep (u v c : Nat) : Program := [Instr.CX v u] ++ andU u c v
private def undemuxLast : Program := [Instr.CX 87 79, Instr.CX 3 79] ++ andU 3 5 87

private def undemuxC : Program :=
  undemuxStep 79 80 1 ++ undemuxStep 81 82 1 ++ undemuxStep 83 84 1 ++ undemuxStep 85 86 1 ++
  undemuxStep 79 81 2 ++ undemuxStep 83 85 2 ++
  undemuxStep 79 83 4 ++
  undemuxLast

/-- Step 2 of `superPack` (and self-inverse Step 3 of `superUnpack`): clear known bits of `c` (`0` Tof, `0` Meas). -/
private def cxList (t : Nat) (cs : List Nat) : Program := cs.map (fun c => Instr.CX c t)

private def clearC : Program :=
  cxList 1 [80, 82, 84, 86] ++
  cxList 2 [81, 82, 85, 86] ++
  cxList 4 [83, 84, 85, 86, 87] ++
  cxList 5 [87] ++
  cxList 3 [79, 80, 81, 82, 83, 84, 85, 86, 87]

/-- Per-group controlled swap `H[k]` <-> `c` + tag `H[k][0..3]` (`6` Tof for `k < 8`, `5` Tof for `k = 8`). -/
private def swapGroup (k : Nat) : Program :=
  fredkin (fW k) (hW k 0) 1 ++
  fredkin (fW k) (hW k 1) 2 ++
  fredkin (fW k) (hW k 2) 4 ++
  fredkin (fW k) (hW k 3) 5 ++
  fredkin (fW k) (hW k 4) 6 ++
  (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) ++
  [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)]

private def unswapGroup (k : Nat) : Program :=
  [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] ++
  (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) ++
  fredkin (fW k) (hW k 4) 6 ++
  fredkin (fW k) (hW k 3) 5 ++
  fredkin (fW k) (hW k 2) 4 ++
  fredkin (fW k) (hW k 1) 2 ++
  fredkin (fW k) (hW k 0) 1

private def swapAll : Program := (List.range 9).flatMap swapGroup
private def unswapAll : Program := (List.range 9).reverse.flatMap unswapGroup

/-- Uncompute `f[k]` from `H[k][0..4] = 11110` (`3` Tof, `4` Meas). -/
private def uncomputeFk (k : Nat) : Program :=
  andC (hW k 0) (hW k 1) t0W ++
  andC (hW k 2) (hW k 3) t1W ++
  andC t0W t1W t2W ++
  [Instr.X (hW k 4)] ++ andU t2W (hW k 4) (fW k) ++ [Instr.X (hW k 4)] ++
  andU t0W t1W t2W ++
  andU (hW k 2) (hW k 3) t1W ++
  andU (hW k 0) (hW k 1) t0W

/-- Compute `f[k] = (H[k][0..4] == 11110)` (`4` Tof, `3` Meas). -/
private def computeFk (k : Nat) : Program :=
  andC (hW k 0) (hW k 1) t0W ++
  andC (hW k 2) (hW k 3) t1W ++
  andC t0W t1W t2W ++
  [Instr.X (hW k 4)] ++ andC t2W (hW k 4) (fW k) ++ [Instr.X (hW k 4)] ++
  andU t0W t1W t2W ++
  andU (hW k 2) (hW k 3) t1W ++
  andU (hW k 0) (hW k 1) t0W

private def uncomputeFAll : Program := (List.range 9).flatMap uncomputeFk
private def computeFAll : Program := (List.range 9).flatMap computeFk

def superPack : Program := demuxC ++ clearC ++ swapAll ++ uncomputeFAll
def superUnpack : Program := computeFAll ++ unswapAll ++ clearC ++ undemuxC

/-! ### 1. Counts, Slots, Physicality, and Support -/

theorem counts :
    ECDSAAdd.toffoliCount superPack = 88 ∧ ECDSAAdd.measurementCount superPack = 36 ∧
    ECDSAAdd.toffoliCount superUnpack = 89 ∧ ECDSAAdd.measurementCount superUnpack = 35 := by
  decide +kernel

theorem slots :
    ECDSAAdd.Challenge.gateSlots superPack ≤ 400 ∧ ECDSAAdd.Challenge.gateSlots superUnpack ≤ 400 := by
  decide +kernel

private def physicalBool : ECDSAAdd.Instr → Bool
  | .X _ => true
  | .CX a b => decide (a ≠ b)
  | .CCX a b c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .measureX _ _ _ => true

private theorem physicalBool_spec (i : ECDSAAdd.Instr) (h : physicalBool i = true) :
    ECDSAAdd.RecordedQuantum.PhysicalInstr (.gate i) := by
  cases i <;> simp_all [physicalBool, ECDSAAdd.RecordedQuantum.PhysicalInstr, ProperGate]

private theorem physical_of_all (p : ECDSAAdd.Program) (h : p.all physicalBool = true) :
    ECDSAAdd.Arithmetic.GatePhysical p := fun i hi =>
  physicalBool_spec i ((List.all_eq_true.mp h) i hi)

theorem physical : GatePhysical superPack ∧ GatePhysical superUnpack :=
  ⟨physical_of_all superPack (by decide +kernel), physical_of_all superUnpack (by decide +kernel)⟩

private def instrWiresLt91 : ECDSAAdd.Instr → Bool
  | .X a => decide (a < 91)
  | .CX a b => decide (a < 91 ∧ b < 91)
  | .CCX a b c => decide (a < 91 ∧ b < 91 ∧ c < 91)
  | .measureX t c0 c1 =>
      decide (t < 91) &&
      c0.all (fun c => match c with | .Z a => decide (a < 91) | .CZ a b => decide (a < 91 ∧ b < 91)) &&
      c1.all (fun c => match c with | .Z a => decide (a < 91) | .CZ a b => decide (a < 91 ∧ b < 91))

private theorem support_of_lt91 (p : ECDSAAdd.Program) (h : p.all instrWiresLt91 = true) :
    ECDSAAdd.wires p ⊆ Finset.range 91 := by
  induction p with
  | nil => intro q hq; simp [ECDSAAdd.wires] at hq
  | cons i ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro q hq
    simp only [ECDSAAdd.wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · cases i with
      | X a =>
        simp only [Instr.wires, Finset.mem_singleton] at hq; subst hq
        exact Finset.mem_range.mpr (by simpa [instrWiresLt91] using h.1)
      | CX a b =>
        simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
        have h1 : a < 91 ∧ b < 91 := by simpa [instrWiresLt91] using h.1
        rcases hq with rfl | rfl
        · exact Finset.mem_range.mpr h1.1
        · exact Finset.mem_range.mpr h1.2
      | CCX a b c =>
        simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
        have h1 : a < 91 ∧ b < 91 ∧ c < 91 := by simpa [instrWiresLt91] using h.1
        rcases hq with rfl | rfl | rfl
        · exact Finset.mem_range.mpr h1.1
        · exact Finset.mem_range.mpr h1.2.1
        · exact Finset.mem_range.mpr h1.2.2
      | measureX t c0 c1 =>
        simp only [instrWiresLt91, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at hq
        have hcw : ∀ (cs : List Correction),
            cs.all (fun c => match c with | .Z a => decide (a < 91) | .CZ a b => decide (a < 91 ∧ b < 91)) = true →
            q ∈ ECDSAAdd.correctionWires cs → q < 91 := by
          intro cs hcs hqm
          induction cs with
          | nil => simp [ECDSAAdd.correctionWires] at hqm
          | cons c cs' ihc =>
            simp only [List.all_cons, Bool.and_eq_true] at hcs
            cases c with
            | Z a =>
              simp only [ECDSAAdd.correctionWires, Finset.mem_union, Finset.mem_singleton] at hqm
              rcases hqm with rfl | hq2
              · simpa using hcs.1
              · exact ihc hcs.2 hq2
            | CZ a b =>
              simp only [ECDSAAdd.correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hqm
              have hab : a < 91 ∧ b < 91 := by simpa using hcs.1
              rcases hqm with (rfl | rfl) | hq2
              · exact hab.1
              · exact hab.2
              · exact ihc hcs.2 hq2
        rcases hq with (rfl | hq0) | hq1
        · exact Finset.mem_range.mpr h.1.1.1
        · exact Finset.mem_range.mpr (hcw c0 h.1.1.2 hq0)
        · exact Finset.mem_range.mpr (hcw c1 h.1.2 hq1)
    · exact ih h.2 hq

theorem support : ECDSAAdd.wires superPack ⊆ Finset.range 91 ∧ ECDSAAdd.wires superUnpack ⊆ Finset.range 91 :=
  ⟨support_of_lt91 superPack (by decide +kernel), support_of_lt91 superUnpack (by decide +kernel)⟩

/-! ### 2. Exact Symbolic Semantics of `superPack` and `superUnpack` -/

/-- Valid input predicate for `superPack` on local wires `0..90`:
    - `0..6` satisfy `Codec4Opt`'s escape invariant
    - each of the 9 `MeasuredCodec5` groups `k < 9` avoids the `U8` cube `(1,1,1,1,0)`
    - ancillas `79..90` are clean (`false`). -/
def ValidInput (b : BasisState) : Prop :=
  (b 3 = true → b 6 = false ∧ (b 5 = true → b 4 = true ∧ b 0 = false ∧ b 1 = false ∧ b 2 = false)) ∧
  (∀ k < 9, (b (hW k 0) && b (hW k 1) && b (hW k 2) && b (hW k 3) && !b (hW k 4)) = false) ∧
  (∀ w : Nat, 79 ≤ w → w < 91 → b w = false)

theorem validInput_mk (b : BasisState)
    (hc : b 3 = true → b 6 = false ∧ (b 5 = true → b 4 = true ∧ b 0 = false ∧ b 1 = false ∧ b 2 = false))
    (hu : ∀ k < 9, (b (7 + 8 * k) && b (7 + 8 * k + 1) && b (7 + 8 * k + 2) && b (7 + 8 * k + 3) && !b (7 + 8 * k + 4)) = false)
    (ha : ∀ w : Nat, 79 ≤ w → w < 91 → b w = false) :
    ValidInput b :=
  ⟨hc, hu, ha⟩

private def wantF (b : BasisState) (k : Nat) : Bool :=
  if k = 8 then b 3 && b 5
  else if k < 8 then
    b 3 && !b 5 && (b 4 == decide (4 ≤ k)) && (b 2 == decide ((k / 2) % 2 = 1)) && (b 1 == decide (k % 2 = 1))
  else false

private theorem wantF_unique (b : BasisState) (k₁ k₂ : Nat) (h1 : k₁ < 9) (h2 : k₂ < 9)
    (hf1 : wantF b k₁ = true) (hf2 : wantF b k₂ = true) : k₁ = k₂ := by
  unfold wantF at hf1 hf2
  interval_cases k₁ <;> interval_cases k₂ <;> simp_all

private theorem wantF_false_of_c3_false (b : BasisState) (hc3 : b 3 = false) (k : Nat) :
    wantF b k = false := by
  unfold wantF; split_ifs <;> simp [hc3]

private theorem wantF_exists_of_c3_true (b : BasisState) (hc3 : b 3 = true) :
    ∃ k < 9, wantF b k = true := by
  by_cases h5 : b 5 = true
  · exact ⟨8, by omega, by simp [wantF, hc3, h5]⟩
  · have h5f : b 5 = false := Bool.eq_false_iff.mpr h5
    refine ⟨(if b 4 then 4 else 0) + (if b 2 then 2 else 0) + (if b 1 then 1 else 0), by split_ifs <;> omega, ?_⟩
    cases hb4 : b 4 <;> cases hb2 : b 2 <;> cases hb1 : b 1 <;> simp [wantF, hc3, h5f, hb4, hb2, hb1]

private theorem run_andC (a b t : Nat) (s : State) (m : List Bool) :
    ECDSAAdd.run (andC a b t) m s = ⟨s.phase, ECDSAAdd.writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩ := rfl

private theorem run_andU (a b t : Nat) (ha : a ≠ t) (hb : b ≠ t) (s : State) (m : List Bool)
    (ht : s.basis t = (s.basis a && s.basis b)) :
    ECDSAAdd.run (andU a b t) m s = ⟨s.phase, ECDSAAdd.writeBit s.basis t false⟩ := by
  unfold andU
  cases hm : m.headD false
  · simp only [ECDSAAdd.run, ECDSAAdd.measureAndCorrect, hm, Bool.false_eq_true, ↓reduceIte,
      ECDSAAdd.correct, Bool.false_and, Bool.xor_false]
  · simp only [ECDSAAdd.run, ECDSAAdd.measureAndCorrect, hm, ↓reduceIte, ECDSAAdd.correct,
      ECDSAAdd.writeBit, Function.update_of_ne ha, Function.update_of_ne hb, ht, Bool.true_and]
    apply ECDSAAdd.State.extensionality
    · dsimp only; cases s.phase <;> cases (s.basis a && s.basis b) <;> rfl
    · rfl

private theorem run_fredkin (ctrl a b : Nat) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (s : State) (m : List Bool) :
    ECDSAAdd.run (fredkin ctrl a b) m s =
      ⟨s.phase, fun q =>
        if s.basis ctrl then (if q = a then s.basis b else if q = b then s.basis a else s.basis q)
        else s.basis q⟩ := by
  apply ECDSAAdd.State.extensionality
  · rfl
  · funext q
    simp only [fredkin, ECDSAAdd.run, ECDSAAdd.writeBit, Function.update_self,
      Function.update_of_ne hca, Function.update_of_ne hcb, Function.update_of_ne hab,
      Function.update_of_ne hca.symm, Function.update_of_ne hcb.symm, Function.update_of_ne hab.symm]
    by_cases hqa : q = a
    · subst hqa
      simp only [Function.update_self, Function.update_of_ne hab, ↓reduceIte]
      cases s.basis ctrl <;> cases s.basis q <;> cases s.basis b <;> rfl
    · by_cases hqb : q = b
      · subst hqb
        simp only [Function.update_of_ne hqa, Function.update_self, hqa, ↓reduceIte]
        cases s.basis ctrl <;> cases s.basis a <;> cases s.basis q <;> rfl
      · simp only [Function.update_of_ne hqa, Function.update_of_ne hqb, hqa, hqb, ↓reduceIte]
        cases s.basis ctrl <;> rfl

private theorem run_demuxInit (s : State) (m : List Bool) (h79 : s.basis 79 = false) (h87 : s.basis 87 = false) :
    ECDSAAdd.run demuxInit m s =
      ⟨s.phase, fun q =>
        if q = 79 then s.basis 3 && !s.basis 5
        else if q = 87 then s.basis 3 && s.basis 5
        else s.basis q⟩ := by
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  simp only [demuxInit, ECDSAAdd.run, ECDSAAdd.writeBit]
  by_cases hq1 : q = 79
  · subst hq1
    simp only [Function.update_self, Function.update_of_ne (by decide : (87 : Nat) ≠ 79),
      Function.update_of_ne (by decide : (3 : Nat) ≠ 79), Function.update_of_ne (by decide : (3 : Nat) ≠ 87),
      Function.update_of_ne (by decide : (5 : Nat) ≠ 87), Function.update_of_ne (by decide : (79 : Nat) ≠ 87),
      h79, h87, ↓reduceIte]
    cases s.basis 3 <;> cases s.basis 5 <;> rfl
  · by_cases hq2 : q = 87
    · subst hq2
      simp only [hq1, Function.update_self, Function.update_of_ne (by decide : (87 : Nat) ≠ 79),
        Function.update_of_ne (by decide : (3 : Nat) ≠ 87), Function.update_of_ne (by decide : (5 : Nat) ≠ 87),
        h87, ↓reduceIte]
      cases s.basis 3 <;> cases s.basis 5 <;> rfl
    · simp only [hq1, hq2, Function.update_of_ne hq1, Function.update_of_ne hq2, ↓reduceIte]

private theorem run_demuxStep (u c v : Nat) (huc : u ≠ c) (hvc : v ≠ c) (huv : u ≠ v)
    (s : State) (m : List Bool) (hv : s.basis v = false) :
    ECDSAAdd.run (demuxStep u c v) m s =
      ⟨s.phase, fun q =>
        if q = u then s.basis u && !s.basis c
        else if q = v then s.basis u && s.basis c
        else s.basis q⟩ := by
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  simp only [demuxStep, ECDSAAdd.run, ECDSAAdd.writeBit]
  by_cases hqu : q = u
  · subst hqu
    simp only [Function.update_self, Function.update_of_ne huv, Function.update_of_ne huv.symm,
      Function.update_of_ne hvc, hv, ↓reduceIte]
    cases s.basis q <;> cases s.basis c <;> rfl
  · by_cases hqv : q = v
    · subst hqv
      simp only [hqu, Function.update_self, Function.update_of_ne hqu, hv, ↓reduceIte]
      cases s.basis u <;> cases s.basis c <;> rfl
    · simp only [hqu, hqv, Function.update_of_ne hqu, Function.update_of_ne hqv, ↓reduceIte]

private theorem run_demuxC (s : State) (m : List Bool) (hf : ∀ k < 9, s.basis (fW k) = false) :
    let res := ECDSAAdd.run demuxC m s
    res.phase = s.phase ∧
    (∀ k < 9, res.basis (fW k) = wantF s.basis k) ∧
    (∀ q : Nat, (q < 79 ∨ 88 ≤ q) → res.basis q = s.basis q) := by
  have h79 := hf 0 (by decide); have h80 := hf 1 (by decide); have h81 := hf 2 (by decide)
  have h82 := hf 3 (by decide); have h83 := hf 4 (by decide); have h84 := hf 5 (by decide)
  have h85 := hf 6 (by decide); have h86 := hf 7 (by decide); have h87 := hf 8 (by decide)
  dsimp only [fW] at h79 h80 h81 h82 h83 h84 h85 h86 h87
  let c1 := s.basis 1; let c2 := s.basis 2; let c3 := s.basis 3; let c4 := s.basis 4; let c5 := s.basis 5
  have hstep_b (u c v : Nat) (huc : u ≠ c) (hvc : v ≠ c) (huv : u ≠ v) (st : State) (ms : List Bool)
      (hv : st.basis v = false) :
      let st' := ECDSAAdd.run (demuxStep u c v) ms st
      st'.phase = st.phase ∧ st'.basis u = (st.basis u && !st.basis c) ∧ st'.basis v = (st.basis u && st.basis c) ∧
      (∀ q : Nat, q ≠ u → q ≠ v → st'.basis q = st.basis q) := by
    rw [run_demuxStep u c v huc hvc huv st ms hv]
    exact ⟨rfl, by simp, by simp [huv.symm], fun q h1 h2 => by simp [h1, h2]⟩
  have hchain : ∀ (m1 m2 m3 m4 m5 m6 m7 m8 : List Bool),
      let s1 := ECDSAAdd.run demuxInit m1 s
      let s2 := ECDSAAdd.run (demuxStep 79 4 83) m2 s1
      let s3 := ECDSAAdd.run (demuxStep 79 2 81) m3 s2
      let s4 := ECDSAAdd.run (demuxStep 83 2 85) m4 s3
      let s5 := ECDSAAdd.run (demuxStep 79 1 80) m5 s4
      let s6 := ECDSAAdd.run (demuxStep 81 1 82) m6 s5
      let s7 := ECDSAAdd.run (demuxStep 83 1 84) m7 s6
      let s8 := ECDSAAdd.run (demuxStep 85 1 86) m8 s7
      s8.phase = s.phase ∧
      (∀ k < 9, s8.basis (fW k) = wantF s.basis k) ∧
      (∀ q : Nat, (q < 79 ∨ 88 ≤ q) → s8.basis q = s.basis q) := by
    intro m1 m2 m3 m4 m5 m6 m7 m8
    set s1 := ECDSAAdd.run demuxInit m1 s
    have hs1 : s1.phase = s.phase ∧ s1.basis 79 = (c3 && !c5) ∧ s1.basis 87 = (c3 && c5) ∧
        (∀ q : Nat, q ≠ 79 → q ≠ 87 → s1.basis q = s.basis q) := by
      dsimp only [s1]; rw [run_demuxInit s m1 h79 h87]
      exact ⟨rfl, by simp [c3, c5], by simp [c3, c5], fun q h1 h2 => by simp [h1, h2]⟩
    set s2 := ECDSAAdd.run (demuxStep 79 4 83) m2 s1
    have hs2 := hstep_b 79 4 83 (by decide) (by decide) (by decide) s1 m2 (by rw [hs1.2.2.2 83 (by decide) (by decide), h83])
    set s3 := ECDSAAdd.run (demuxStep 79 2 81) m3 s2
    have hs3 := hstep_b 79 2 81 (by decide) (by decide) (by decide) s2 m3 (by rw [hs2.2.2.2 81 (by decide) (by decide), hs1.2.2.2 81 (by decide) (by decide), h81])
    set s4 := ECDSAAdd.run (demuxStep 83 2 85) m4 s3
    have hs4 := hstep_b 83 2 85 (by decide) (by decide) (by decide) s3 m4 (by rw [hs3.2.2.2 85 (by decide) (by decide), hs2.2.2.2 85 (by decide) (by decide), hs1.2.2.2 85 (by decide) (by decide), h85])
    set s5 := ECDSAAdd.run (demuxStep 79 1 80) m5 s4
    have hs5 := hstep_b 79 1 80 (by decide) (by decide) (by decide) s4 m5 (by rw [hs4.2.2.2 80 (by decide) (by decide), hs3.2.2.2 80 (by decide) (by decide), hs2.2.2.2 80 (by decide) (by decide), hs1.2.2.2 80 (by decide) (by decide), h80])
    set s6 := ECDSAAdd.run (demuxStep 81 1 82) m6 s5
    have hs6 := hstep_b 81 1 82 (by decide) (by decide) (by decide) s5 m6 (by rw [hs5.2.2.2 82 (by decide) (by decide), hs4.2.2.2 82 (by decide) (by decide), hs3.2.2.2 82 (by decide) (by decide), hs2.2.2.2 82 (by decide) (by decide), hs1.2.2.2 82 (by decide) (by decide), h82])
    set s7 := ECDSAAdd.run (demuxStep 83 1 84) m7 s6
    have hs7 := hstep_b 83 1 84 (by decide) (by decide) (by decide) s6 m7 (by rw [hs6.2.2.2 84 (by decide) (by decide), hs5.2.2.2 84 (by decide) (by decide), hs4.2.2.2 84 (by decide) (by decide), hs3.2.2.2 84 (by decide) (by decide), hs2.2.2.2 84 (by decide) (by decide), hs1.2.2.2 84 (by decide) (by decide), h84])
    set s8 := ECDSAAdd.run (demuxStep 85 1 86) m8 s7
    have hs8 := hstep_b 85 1 86 (by decide) (by decide) (by decide) s7 m8 (by rw [hs7.2.2.2 86 (by decide) (by decide), hs6.2.2.2 86 (by decide) (by decide), hs5.2.2.2 86 (by decide) (by decide), hs4.2.2.2 86 (by decide) (by decide), hs3.2.2.2 86 (by decide) (by decide), hs2.2.2.2 86 (by decide) (by decide), hs1.2.2.2 86 (by decide) (by decide), h86])
    have hout (q : Nat) (h79q : q ≠ 79) (h80q : q ≠ 80) (h81q : q ≠ 81) (h82q : q ≠ 82)
        (h83q : q ≠ 83) (h84q : q ≠ 84) (h85q : q ≠ 85) (h86q : q ≠ 86) (h87q : q ≠ 87) :
        s8.basis q = s.basis q := by
      rw [hs8.2.2.2 q h85q h86q, hs7.2.2.2 q h83q h84q, hs6.2.2.2 q h81q h82q, hs5.2.2.2 q h79q h80q,
          hs4.2.2.2 q h83q h85q, hs3.2.2.2 q h79q h81q, hs2.2.2.2 q h79q h83q, hs1.2.2.2 q h79q h87q]
    have hs1_c (q : Nat) (hq : q < 79) : s1.basis q = s.basis q := hs1.2.2.2 q (by omega) (by omega)
    have hs2_c (q : Nat) (hq : q < 79) : s2.basis q = s.basis q := (hs2.2.2.2 q (by omega) (by omega)).trans (hs1_c q hq)
    have hs3_c (q : Nat) (hq : q < 79) : s3.basis q = s.basis q := (hs3.2.2.2 q (by omega) (by omega)).trans (hs2_c q hq)
    have hs4_c (q : Nat) (hq : q < 79) : s4.basis q = s.basis q := (hs4.2.2.2 q (by omega) (by omega)).trans (hs3_c q hq)
    have hs5_c (q : Nat) (hq : q < 79) : s5.basis q = s.basis q := (hs5.2.2.2 q (by omega) (by omega)).trans (hs4_c q hq)
    have hs6_c (q : Nat) (hq : q < 79) : s6.basis q = s.basis q := (hs6.2.2.2 q (by omega) (by omega)).trans (hs5_c q hq)
    have hs7_c (q : Nat) (hq : q < 79) : s7.basis q = s.basis q := (hs7.2.2.2 q (by omega) (by omega)).trans (hs6_c q hq)
    have hv2_79 : s2.basis 79 = (c3 && !c5 && !c4) := by rw [hs2.2.1, hs1.2.1, hs1_c 4 (by decide)]
    have hv2_83 : s2.basis 83 = (c3 && !c5 && c4) := by rw [hs2.2.2.1, hs1.2.1, hs1_c 4 (by decide)]
    have hv3_79 : s3.basis 79 = (c3 && !c5 && !c4 && !c2) := by rw [hs3.2.1, hv2_79, hs2_c 2 (by decide)]
    have hv3_81 : s3.basis 81 = (c3 && !c5 && !c4 && c2) := by rw [hs3.2.2.1, hv2_79, hs2_c 2 (by decide)]
    have hv3_83 : s3.basis 83 = (c3 && !c5 && c4) := (hs3.2.2.2 83 (by decide) (by decide)).trans hv2_83
    have hv4_79 : s4.basis 79 = (c3 && !c5 && !c4 && !c2) := (hs4.2.2.2 79 (by decide) (by decide)).trans hv3_79
    have hv4_81 : s4.basis 81 = (c3 && !c5 && !c4 && c2) := (hs4.2.2.2 81 (by decide) (by decide)).trans hv3_81
    have hv4_83 : s4.basis 83 = (c3 && !c5 && c4 && !c2) := by rw [hs4.2.1, hv3_83, hs3_c 2 (by decide)]
    have hv4_85 : s4.basis 85 = (c3 && !c5 && c4 && c2) := by rw [hs4.2.2.1, hv3_83, hs3_c 2 (by decide)]
    have hv5_79 : s5.basis 79 = (c3 && !c5 && !c4 && !c2 && !c1) := by rw [hs5.2.1, hv4_79, hs4_c 1 (by decide)]
    have hv5_80 : s5.basis 80 = (c3 && !c5 && !c4 && !c2 && c1) := by rw [hs5.2.2.1, hv4_79, hs4_c 1 (by decide)]
    have hv5_81 : s5.basis 81 = (c3 && !c5 && !c4 && c2) := (hs5.2.2.2 81 (by decide) (by decide)).trans hv4_81
    have hv5_83 : s5.basis 83 = (c3 && !c5 && c4 && !c2) := (hs5.2.2.2 83 (by decide) (by decide)).trans hv4_83
    have hv5_85 : s5.basis 85 = (c3 && !c5 && c4 && c2) := (hs5.2.2.2 85 (by decide) (by decide)).trans hv4_85
    have hv6_81 : s6.basis 81 = (c3 && !c5 && !c4 && c2 && !c1) := by rw [hs6.2.1, hv5_81, hs5_c 1 (by decide)]
    have hv6_82 : s6.basis 82 = (c3 && !c5 && !c4 && c2 && c1) := by rw [hs6.2.2.1, hv5_81, hs5_c 1 (by decide)]
    have hv6_83 : s6.basis 83 = (c3 && !c5 && c4 && !c2) := (hs6.2.2.2 83 (by decide) (by decide)).trans hv5_83
    have hv6_85 : s6.basis 85 = (c3 && !c5 && c4 && c2) := (hs6.2.2.2 85 (by decide) (by decide)).trans hv5_85
    have hv7_83 : s7.basis 83 = (c3 && !c5 && c4 && !c2 && !c1) := by rw [hs7.2.1, hv6_83, hs6_c 1 (by decide)]
    have hv7_84 : s7.basis 84 = (c3 && !c5 && c4 && !c2 && c1) := by rw [hs7.2.2.1, hv6_83, hs6_c 1 (by decide)]
    have hv7_85 : s7.basis 85 = (c3 && !c5 && c4 && c2) := (hs7.2.2.2 85 (by decide) (by decide)).trans hv6_85
    have hv8_85 : s8.basis 85 = (c3 && !c5 && c4 && c2 && !c1) := by rw [hs8.2.1, hv7_85, hs7_c 1 (by decide)]
    have hv8_86 : s8.basis 86 = (c3 && !c5 && c4 && c2 && c1) := by rw [hs8.2.2.1, hv7_85, hs7_c 1 (by decide)]
    refine ⟨hs8.1.trans (hs7.1.trans (hs6.1.trans (hs5.1.trans (hs4.1.trans (hs3.1.trans (hs2.1.trans hs1.1)))))),
      fun k hk => ?_, fun q hq => hout q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    interval_cases k
    · dsimp only [fW, wantF]; rw [hs8.2.2.2 79 (by decide) (by decide), hs7.2.2.2 79 (by decide) (by decide), hs6.2.2.2 79 (by decide) (by decide), hv5_79]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]; rw [hs8.2.2.2 80 (by decide) (by decide), hs7.2.2.2 80 (by decide) (by decide), hs6.2.2.2 80 (by decide) (by decide), hv5_80]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]; rw [hs8.2.2.2 81 (by decide) (by decide), hs7.2.2.2 81 (by decide) (by decide), hv6_81]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]; rw [hs8.2.2.2 82 (by decide) (by decide), hs7.2.2.2 82 (by decide) (by decide), hv6_82]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]; rw [hs8.2.2.2 83 (by decide) (by decide), hv7_83]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]; rw [hs8.2.2.2 84 (by decide) (by decide), hv7_84]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]; rw [hv8_85]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]; rw [hv8_86]
      dsimp only [c1, c2, c3, c4, c5]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    · dsimp only [fW, wantF]
      rw [hs8.2.2.2 87 (by decide) (by decide), hs7.2.2.2 87 (by decide) (by decide), hs6.2.2.2 87 (by decide) (by decide),
          hs5.2.2.2 87 (by decide) (by decide), hs4.2.2.2 87 (by decide) (by decide), hs3.2.2.2 87 (by decide) (by decide),
          hs2.2.2.2 87 (by decide) (by decide), hs1.2.2.1]; rfl
  unfold demuxC
  simp only [ECDSAAdd.run_append]
  exact hchain _ _ _ _ _ _ _ _

private theorem run_undemuxC (s : State) (m : List Bool) (hf : ∀ k < 9, s.basis (fW k) = wantF s.basis k) :
    let res := ECDSAAdd.run undemuxC m s
    res.phase = s.phase ∧
    (∀ k < 9, res.basis (fW k) = false) ∧
    (∀ q : Nat, (q < 79 ∨ 88 ≤ q) → res.basis q = s.basis q) := by
  have h79 := hf 0 (by decide); have h80 := hf 1 (by decide); have h81 := hf 2 (by decide)
  have h82 := hf 3 (by decide); have h83 := hf 4 (by decide); have h84 := hf 5 (by decide)
  have h85 := hf 6 (by decide); have h86 := hf 7 (by decide); have h87 := hf 8 (by decide)
  dsimp only [fW, wantF] at h79 h80 h81 h82 h83 h84 h85 h86 h87
  let c1 := s.basis 1; let c2 := s.basis 2; let c3 := s.basis 3; let c4 := s.basis 4; let c5 := s.basis 5
  have run_pair (u v c : Nat) (huc : u ≠ c) (hvc : v ≠ c) (huv : u ≠ v) (st : State) (ms : List Bool)
      (hv : st.basis v = ((st.basis u ^^ st.basis v) && st.basis c)) :
      let st' := ECDSAAdd.run (undemuxStep u v c) ms st
      st'.phase = st.phase ∧ st'.basis u = (st.basis u ^^ st.basis v) ∧ st'.basis v = false ∧
      (∀ q : Nat, q ≠ u → q ≠ v → st'.basis q = st.basis q) := by
    dsimp only [undemuxStep]
    rw [ECDSAAdd.run_append]
    have hcx : ECDSAAdd.run [Instr.CX v u] (ms.take (ECDSAAdd.measurementCount [Instr.CX v u])) st =
        ⟨st.phase, ECDSAAdd.writeBit st.basis u (st.basis u ^^ st.basis v)⟩ := rfl
    rw [hcx]
    rw [run_andU u c v huv hvc.symm _ _ (by
      simp only [ECDSAAdd.writeBit, Function.update_of_ne huv.symm, Function.update_self, Function.update_of_ne huc.symm]; exact hv)]
    exact ⟨rfl, by simp [ECDSAAdd.writeBit, Function.update_of_ne huv, Function.update_self],
      by simp [ECDSAAdd.writeBit], fun q h1 h2 => by simp [ECDSAAdd.writeBit, Function.update_of_ne h1, Function.update_of_ne h2]⟩
  have hlast (st : State) (ms : List Bool) (h87s : st.basis 87 = (st.basis 3 && st.basis 5)) :
      let st' := ECDSAAdd.run undemuxLast ms st
      st'.phase = st.phase ∧ st'.basis 79 = (st.basis 79 ^^ st.basis 87 ^^ st.basis 3) ∧ st'.basis 87 = false ∧
      (∀ q : Nat, q ≠ 79 → q ≠ 87 → st'.basis q = st.basis q) := by
    dsimp only [undemuxLast]
    rw [ECDSAAdd.run_append]
    have hcx : ECDSAAdd.run [Instr.CX 87 79, Instr.CX 3 79] (ms.take (ECDSAAdd.measurementCount [Instr.CX 87 79, Instr.CX 3 79])) st =
        ⟨st.phase, ECDSAAdd.writeBit st.basis 79 (st.basis 79 ^^ st.basis 87 ^^ st.basis 3)⟩ := by
      simp only [ECDSAAdd.run, ECDSAAdd.writeBit]
      apply ECDSAAdd.State.extensionality; · rfl
      funext q; by_cases hq : q = 79
      · subst hq; simp [Function.update_self, Function.update_of_ne (by decide : (3 : Nat) ≠ 79)]
      · simp [Function.update_of_ne hq]
    rw [hcx, run_andU 3 5 87 (by decide) (by decide) _ _ (by
      simp only [ECDSAAdd.writeBit, Function.update_of_ne (by decide : (87 : Nat) ≠ 79),
        Function.update_of_ne (by decide : (3 : Nat) ≠ 79), Function.update_of_ne (by decide : (5 : Nat) ≠ 79)]
      exact h87s)]
    exact ⟨rfl, by simp [ECDSAAdd.writeBit, Function.update_of_ne (by decide : (79 : Nat) ≠ 87), Function.update_self],
      by simp [ECDSAAdd.writeBit], fun q h1 h2 => by simp [ECDSAAdd.writeBit, Function.update_of_ne h1, Function.update_of_ne h2]⟩
  have hchain : ∀ (m1 m2 m3 m4 m5 m6 m7 m8 : List Bool),
      let s1 := ECDSAAdd.run (undemuxStep 79 80 1) m1 s
      let s2 := ECDSAAdd.run (undemuxStep 81 82 1) m2 s1
      let s3 := ECDSAAdd.run (undemuxStep 83 84 1) m3 s2
      let s4 := ECDSAAdd.run (undemuxStep 85 86 1) m4 s3
      let s5 := ECDSAAdd.run (undemuxStep 79 81 2) m5 s4
      let s6 := ECDSAAdd.run (undemuxStep 83 85 2) m6 s5
      let s7 := ECDSAAdd.run (undemuxStep 79 83 4) m7 s6
      let s8 := ECDSAAdd.run undemuxLast m8 s7
      s8.phase = s.phase ∧
      (∀ k < 9, s8.basis (fW k) = false) ∧
      (∀ q : Nat, (q < 79 ∨ 88 ≤ q) → s8.basis q = s.basis q) := by
    intro m1 m2 m3 m4 m5 m6 m7 m8
    set s1 := ECDSAAdd.run (undemuxStep 79 80 1) m1 s
    have hs1 := run_pair 79 80 1 (by decide) (by decide) (by decide) s m1 (by
      rw [h79, h80]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl)
    set s2 := ECDSAAdd.run (undemuxStep 81 82 1) m2 s1
    have hs2 := run_pair 81 82 1 (by decide) (by decide) (by decide) s1 m2 (by
      rw [hs1.2.2.2 81 (by decide) (by decide), hs1.2.2.2 82 (by decide) (by decide), hs1.2.2.2 1 (by decide) (by decide), h81, h82]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl)
    set s3 := ECDSAAdd.run (undemuxStep 83 84 1) m3 s2
    have hs3 := run_pair 83 84 1 (by decide) (by decide) (by decide) s2 m3 (by
      rw [hs2.2.2.2 83 (by decide) (by decide), hs1.2.2.2 83 (by decide) (by decide),
          hs2.2.2.2 84 (by decide) (by decide), hs1.2.2.2 84 (by decide) (by decide),
          hs2.2.2.2 1 (by decide) (by decide), hs1.2.2.2 1 (by decide) (by decide), h83, h84]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl)
    set s4 := ECDSAAdd.run (undemuxStep 85 86 1) m4 s3
    have hs4 := run_pair 85 86 1 (by decide) (by decide) (by decide) s3 m4 (by
      rw [hs3.2.2.2 85 (by decide) (by decide), hs2.2.2.2 85 (by decide) (by decide), hs1.2.2.2 85 (by decide) (by decide),
          hs3.2.2.2 86 (by decide) (by decide), hs2.2.2.2 86 (by decide) (by decide), hs1.2.2.2 86 (by decide) (by decide),
          hs3.2.2.2 1 (by decide) (by decide), hs2.2.2.2 1 (by decide) (by decide), hs1.2.2.2 1 (by decide) (by decide), h85, h86]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl)
    have hu1_79 : s4.basis 79 = (s.basis 3 && !s.basis 5 && !s.basis 4 && !s.basis 2) := by
      rw [hs4.2.2.2 79 (by decide) (by decide), hs3.2.2.2 79 (by decide) (by decide), hs2.2.2.2 79 (by decide) (by decide), hs1.2.1, h79, h80]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    have hu1_81 : s4.basis 81 = (s.basis 3 && !s.basis 5 && !s.basis 4 && s.basis 2) := by
      rw [hs4.2.2.2 81 (by decide) (by decide), hs3.2.2.2 81 (by decide) (by decide), hs2.2.1,
          hs1.2.2.2 81 (by decide) (by decide), hs1.2.2.2 82 (by decide) (by decide), h81, h82]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    have hu1_83 : s4.basis 83 = (s.basis 3 && !s.basis 5 && s.basis 4 && !s.basis 2) := by
      rw [hs4.2.2.2 83 (by decide) (by decide), hs3.2.1,
          hs2.2.2.2 83 (by decide) (by decide), hs1.2.2.2 83 (by decide) (by decide),
          hs2.2.2.2 84 (by decide) (by decide), hs1.2.2.2 84 (by decide) (by decide), h83, h84]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    have hu1_85 : s4.basis 85 = (s.basis 3 && !s.basis 5 && s.basis 4 && s.basis 2) := by
      rw [hs4.2.1, hs3.2.2.2 85 (by decide) (by decide), hs2.2.2.2 85 (by decide) (by decide), hs1.2.2.2 85 (by decide) (by decide),
          hs3.2.2.2 86 (by decide) (by decide), hs2.2.2.2 86 (by decide) (by decide), hs1.2.2.2 86 (by decide) (by decide), h85, h86]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
    have hs4_c (q : Nat) (hq : q < 79) : s4.basis q = s.basis q := by
      rw [hs4.2.2.2 q (by omega) (by omega), hs3.2.2.2 q (by omega) (by omega), hs2.2.2.2 q (by omega) (by omega), hs1.2.2.2 q (by omega) (by omega)]
    set s5 := ECDSAAdd.run (undemuxStep 79 81 2) m5 s4
    have hs5 := run_pair 79 81 2 (by decide) (by decide) (by decide) s4 m5 (by
      rw [hu1_79, hu1_81, hs4_c 2 (by decide)]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> rfl)
    set s6 := ECDSAAdd.run (undemuxStep 83 85 2) m6 s5
    have hs6 := run_pair 83 85 2 (by decide) (by decide) (by decide) s5 m6 (by
      rw [hs5.2.2.2 83 (by decide) (by decide), hs5.2.2.2 85 (by decide) (by decide), hs5.2.2.2 2 (by decide) (by decide), hu1_83, hu1_85, hs4_c 2 (by decide)]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> rfl)
    have hu2_79 : s6.basis 79 = (s.basis 3 && !s.basis 5 && !s.basis 4) := by
      rw [hs6.2.2.2 79 (by decide) (by decide), hs5.2.1, hu1_79, hu1_81]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> rfl
    have hu2_83 : s6.basis 83 = (s.basis 3 && !s.basis 5 && s.basis 4) := by
      rw [hs6.2.1, hs5.2.2.2 83 (by decide) (by decide), hs5.2.2.2 85 (by decide) (by decide), hu1_83, hu1_85]
      cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> rfl
    have hs6_c (q : Nat) (hq : q < 79) : s6.basis q = s.basis q := by
      rw [hs6.2.2.2 q (by omega) (by omega), hs5.2.2.2 q (by omega) (by omega), hs4_c q hq]
    set s7 := ECDSAAdd.run (undemuxStep 79 83 4) m7 s6
    have hs7 := run_pair 79 83 4 (by decide) (by decide) (by decide) s6 m7 (by
      rw [hu2_79, hu2_83, hs6_c 4 (by decide)]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> rfl)
    have hu3_79 : s7.basis 79 = (s.basis 3 && !s.basis 5) := by
      rw [hs7.2.1, hu2_79, hu2_83]; cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> rfl
    have hu3_87 : s7.basis 87 = (s.basis 3 && s.basis 5) := by
      rw [hs7.2.2.2 87 (by decide) (by decide), hs6.2.2.2 87 (by decide) (by decide), hs5.2.2.2 87 (by decide) (by decide),
          hs4.2.2.2 87 (by decide) (by decide), hs3.2.2.2 87 (by decide) (by decide), hs2.2.2.2 87 (by decide) (by decide),
          hs1.2.2.2 87 (by decide) (by decide), h87]; rfl
    have hs7_c (q : Nat) (hq : q < 79) : s7.basis q = s.basis q := by
      rw [hs7.2.2.2 q (by omega) (by omega), hs6_c q hq]
    set s8 := ECDSAAdd.run undemuxLast m8 s7
    have hs8 := hlast s7 m8 (by rw [hu3_87, hs7_c 3 (by decide), hs7_c 5 (by decide)])
    refine ⟨hs8.1.trans (hs7.1.trans (hs6.1.trans (hs5.1.trans (hs4.1.trans (hs3.1.trans (hs2.1.trans hs1.1)))))),
      fun k hk => ?_, fun q hq => by
        rw [hs8.2.2.2 q (by omega) (by omega), hs7.2.2.2 q (by omega) (by omega), hs6.2.2.2 q (by omega) (by omega),
            hs5.2.2.2 q (by omega) (by omega), hs4.2.2.2 q (by omega) (by omega), hs3.2.2.2 q (by omega) (by omega),
            hs2.2.2.2 q (by omega) (by omega), hs1.2.2.2 q (by omega) (by omega)]⟩
    interval_cases k
    · dsimp only [fW]; rw [hs8.2.1, hu3_79, hu3_87, hs7_c 3 (by decide)]; cases s.basis 3 <;> cases s.basis 5 <;> rfl
    · dsimp only [fW]; rw [hs8.2.2.2 80 (by decide) (by decide), hs7.2.2.2 80 (by decide) (by decide), hs6.2.2.2 80 (by decide) (by decide),
          hs5.2.2.2 80 (by decide) (by decide), hs4.2.2.2 80 (by decide) (by decide), hs3.2.2.2 80 (by decide) (by decide),
          hs2.2.2.2 80 (by decide) (by decide), hs1.2.2.1]
    · dsimp only [fW]; rw [hs8.2.2.2 81 (by decide) (by decide), hs7.2.2.2 81 (by decide) (by decide), hs6.2.2.2 81 (by decide) (by decide), hs5.2.2.1]
    · dsimp only [fW]; rw [hs8.2.2.2 82 (by decide) (by decide), hs7.2.2.2 82 (by decide) (by decide), hs6.2.2.2 82 (by decide) (by decide),
          hs5.2.2.2 82 (by decide) (by decide), hs4.2.2.2 82 (by decide) (by decide), hs3.2.2.2 82 (by decide) (by decide), hs2.2.2.1]
    · dsimp only [fW]; rw [hs8.2.2.2 83 (by decide) (by decide), hs7.2.2.1]
    · dsimp only [fW]; rw [hs8.2.2.2 84 (by decide) (by decide), hs7.2.2.2 84 (by decide) (by decide), hs6.2.2.2 84 (by decide) (by decide),
          hs5.2.2.2 84 (by decide) (by decide), hs4.2.2.2 84 (by decide) (by decide), hs3.2.2.1]
    · dsimp only [fW]; rw [hs8.2.2.2 85 (by decide) (by decide), hs7.2.2.2 85 (by decide) (by decide), hs6.2.2.1]
    · dsimp only [fW]; rw [hs8.2.2.2 86 (by decide) (by decide), hs7.2.2.2 86 (by decide) (by decide), hs6.2.2.2 86 (by decide) (by decide),
          hs5.2.2.2 86 (by decide) (by decide), hs4.2.2.1]
    · dsimp only [fW]; exact hs8.2.2.1
  unfold undemuxC
  simp only [ECDSAAdd.run_append]
  exact hchain _ _ _ _ _ _ _ _

private def xorMask (cs : List Nat) (b : BasisState) : Bool :=
  cs.foldl (fun acc c => acc ^^ b c) false

private theorem run_cxList (t : Nat) (cs : List Nat) (ht : t ∉ cs) (s : State) (m : List Bool) :
    ECDSAAdd.run (cxList t cs) m s = ⟨s.phase, ECDSAAdd.writeBit s.basis t (s.basis t ^^ xorMask cs s.basis)⟩ := by
  have hgen : ∀ (acc : Bool) (l : List Nat) (hl : t ∉ l) (b : BasisState) (ph : Bool) (ms : List Bool),
      ECDSAAdd.run (cxList t l) ms ⟨ph, ECDSAAdd.writeBit b t acc⟩ =
        ⟨ph, ECDSAAdd.writeBit b t (l.foldl (fun a c => a ^^ b c) acc)⟩ := by
    intro acc l
    induction l generalizing acc with
    | nil => intro _ b ph ms; rfl
    | cons c rest ih =>
      intro hl b ph ms
      have hct : c ≠ t := fun h => hl (h ▸ List.mem_cons_self)
      have hrt : t ∉ rest := fun h => hl (List.mem_cons_of_mem c h)
      simp only [cxList, List.map_cons, ECDSAAdd.run, List.foldl_cons]
      have hwb : ECDSAAdd.writeBit (ECDSAAdd.writeBit b t acc) t
          (ECDSAAdd.writeBit b t acc t ^^ ECDSAAdd.writeBit b t acc c) =
          ECDSAAdd.writeBit b t (acc ^^ b c) := by
        funext q; simp only [ECDSAAdd.writeBit, Function.update_self, Function.update_of_ne hct]
        by_cases hq : q = t <;> simp [hq]
      rw [hwb]
      exact ih (acc ^^ b c) hrt b ph ms
  have hfold : ∀ (x : Bool) (l : List Nat) (b : BasisState),
      l.foldl (fun a c => a ^^ b c) x = (x ^^ l.foldl (fun a c => a ^^ b c) false) := by
    intro x l b
    induction l generalizing x with
    | nil => simp
    | cons c rest ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (x ^^ b c), ih (b c), Bool.xor_assoc]
  have hself : (⟨s.phase, ECDSAAdd.writeBit s.basis t (s.basis t)⟩ : State) = s := by
    apply ECDSAAdd.State.extensionality; · rfl
    funext q; simp only [ECDSAAdd.writeBit]; by_cases hq : q = t <;> simp [hq]
  have h0 := hgen (s.basis t) cs ht s.basis s.phase m
  rw [hself] at h0
  rw [h0]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q; simp only [ECDSAAdd.writeBit, xorMask, hfold (s.basis t) cs s.basis]

private theorem run_clearC_eq (s : State) (m : List Bool) :
    ECDSAAdd.run clearC m s = ⟨s.phase, fun q =>
      if q = 1 then s.basis 1 ^^ xorMask [80, 82, 84, 86] s.basis
      else if q = 2 then s.basis 2 ^^ xorMask [81, 82, 85, 86] s.basis
      else if q = 3 then s.basis 3 ^^ xorMask [79, 80, 81, 82, 83, 84, 85, 86, 87] s.basis
      else if q = 4 then s.basis 4 ^^ xorMask [83, 84, 85, 86, 87] s.basis
      else if q = 5 then s.basis 5 ^^ xorMask [87] s.basis
      else s.basis q⟩ := by
  unfold clearC
  simp only [ECDSAAdd.run_append]
  rw [run_cxList 1 [80, 82, 84, 86] (by decide),
      run_cxList 2 [81, 82, 85, 86] (by decide),
      run_cxList 4 [83, 84, 85, 86, 87] (by decide),
      run_cxList 5 [87] (by decide),
      run_cxList 3 [79, 80, 81, 82, 83, 84, 85, 86, 87] (by decide)]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  have hxm (cs : List Nat) (b1 b2 : BasisState) (h : ∀ c ∈ cs, b1 c = b2 c) :
      xorMask cs b1 = xorMask cs b2 := by
    have hg : ∀ (acc : Bool) (l : List Nat), (∀ c ∈ l, b1 c = b2 c) →
        l.foldl (fun a c => a ^^ b1 c) acc = l.foldl (fun a c => a ^^ b2 c) acc := by
      intro acc l; induction l generalizing acc with
      | nil => intro _; rfl
      | cons c rest ih => intro hl; simp only [List.foldl_cons, hl c List.mem_cons_self]; exact ih _ (fun x hx => hl x (List.mem_cons_of_mem c hx))
    exact hg false cs h
  have hne : ∀ c ∈ ([79, 80, 81, 82, 83, 84, 85, 86, 87] : List Nat), c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ c ≠ 5 := by decide
  simp only [ECDSAAdd.writeBit]
  by_cases h1 : q = 1
  · subst h1
    simp only [↓reduceIte, Function.update_of_ne (by decide : (1 : Nat) ≠ 3),
      Function.update_of_ne (by decide : (1 : Nat) ≠ 5), Function.update_of_ne (by decide : (1 : Nat) ≠ 4),
      Function.update_of_ne (by decide : (1 : Nat) ≠ 2), Function.update_self]
  · by_cases h2 : q = 2
    · subst h2
      simp only [h1, ↓reduceIte, Function.update_of_ne (by decide : (2 : Nat) ≠ 3),
        Function.update_of_ne (by decide : (2 : Nat) ≠ 5), Function.update_of_ne (by decide : (2 : Nat) ≠ 4),
        Function.update_of_ne (by decide : (2 : Nat) ≠ 1), Function.update_self]
      congr 1
    · by_cases h3 : q = 3
      · subst h3
        simp only [h1, h2, ↓reduceIte, Function.update_self, Function.update_of_ne (by decide : (3 : Nat) ≠ 5),
          Function.update_of_ne (by decide : (3 : Nat) ≠ 4), Function.update_of_ne (by decide : (3 : Nat) ≠ 2),
          Function.update_of_ne (by decide : (3 : Nat) ≠ 1)]
        congr 1
      · by_cases h4 : q = 4
        · subst h4
          simp only [h1, h2, h3, ↓reduceIte, Function.update_of_ne (by decide : (4 : Nat) ≠ 3),
            Function.update_of_ne (by decide : (4 : Nat) ≠ 5), Function.update_self,
            Function.update_of_ne (by decide : (4 : Nat) ≠ 2), Function.update_of_ne (by decide : (4 : Nat) ≠ 1)]
          congr 1
        · by_cases h5 : q = 5
          · subst h5
            simp only [h1, h2, h3, h4, ↓reduceIte, Function.update_of_ne (by decide : (5 : Nat) ≠ 3),
              Function.update_self, Function.update_of_ne (by decide : (5 : Nat) ≠ 4),
              Function.update_of_ne (by decide : (5 : Nat) ≠ 2), Function.update_of_ne (by decide : (5 : Nat) ≠ 1)]
            congr 1
          · simp [h1, h2, h3, h4, h5]

private theorem run_clearC_invol (s : State) (m1 m2 : List Bool) :
    ECDSAAdd.run clearC m2 (ECDSAAdd.run clearC m1 s) = s := by
  let b1 : BasisState := fun q =>
    if q = 1 then s.basis 1 ^^ xorMask [80, 82, 84, 86] s.basis
    else if q = 2 then s.basis 2 ^^ xorMask [81, 82, 85, 86] s.basis
    else if q = 3 then s.basis 3 ^^ xorMask [79, 80, 81, 82, 83, 84, 85, 86, 87] s.basis
    else if q = 4 then s.basis 4 ^^ xorMask [83, 84, 85, 86, 87] s.basis
    else if q = 5 then s.basis 5 ^^ xorMask [87] s.basis
    else s.basis q
  have hxm (cs : List Nat) (h : ∀ c ∈ cs, c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ c ≠ 5) :
      xorMask cs b1 = xorMask cs s.basis := by
    have hg : ∀ (acc : Bool) (l : List Nat), (∀ c ∈ l, c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ c ≠ 5) →
        l.foldl (fun a c => a ^^ b1 c) acc = l.foldl (fun a c => a ^^ s.basis c) acc := by
      intro acc l; induction l generalizing acc with
      | nil => intro _; rfl
      | cons c rest ih =>
        intro hl; have hc := hl c List.mem_cons_self
        have hbc : b1 c = s.basis c := by simp [b1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
        simp only [List.foldl_cons, hbc]
        exact ih _ (fun x hx => hl x (List.mem_cons_of_mem c hx))
    exact hg false cs h
  have hcancel : ∀ x y : Bool, ((x ^^ y) ^^ y) = x := fun x y => by cases x <;> cases y <;> rfl
  rw [run_clearC_eq, run_clearC_eq]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  change (if q = 1 then b1 1 ^^ xorMask [80, 82, 84, 86] b1
    else if q = 2 then b1 2 ^^ xorMask [81, 82, 85, 86] b1
    else if q = 3 then b1 3 ^^ xorMask [79, 80, 81, 82, 83, 84, 85, 86, 87] b1
    else if q = 4 then b1 4 ^^ xorMask [83, 84, 85, 86, 87] b1
    else if q = 5 then b1 5 ^^ xorMask [87] b1
    else b1 q) = s.basis q
  by_cases h1 : q = 1
  · subst h1; simp only [↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, ↓reduceIte]; exact hcancel _ _
  · by_cases h2 : q = 2
    · subst h2; simp only [h1, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h1, ↓reduceIte]; exact hcancel _ _
    · by_cases h3 : q = 3
      · subst h3; simp only [h1, h2, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h1, h2, ↓reduceIte]; exact hcancel _ _
      · by_cases h4 : q = 4
        · subst h4; simp only [h1, h2, h3, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h1, h2, h3, ↓reduceIte]; exact hcancel _ _
        · by_cases h5 : q = 5
          · subst h5; simp only [h1, h2, h3, h4, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h1, h2, h3, h4, ↓reduceIte]; exact hcancel _ _
          · simp [h1, h2, h3, h4, h5, b1]

private theorem run_clearC_spec (s : State) (m : List Bool)
    (hval : s.basis 3 = true → s.basis 6 = false ∧ (s.basis 5 = true → s.basis 4 = true ∧ s.basis 0 = false ∧ s.basis 1 = false ∧ s.basis 2 = false))
    (hf : ∀ k < 9, s.basis (fW k) = wantF s.basis k) :
    let res := ECDSAAdd.run clearC m s
    res.phase = s.phase ∧
    res.basis 3 = false ∧
    (∀ k < 9, res.basis (fW k) = s.basis (fW k)) ∧
    (∀ q : Nat, q ≥ 6 → res.basis q = s.basis q) ∧
    (res.basis 0 = s.basis 0) ∧
    (s.basis 3 = false → ∀ q : Nat, res.basis q = s.basis q) ∧
    (s.basis 3 = true → res.basis 1 = false ∧ res.basis 2 = false ∧ res.basis 4 = false ∧ res.basis 5 = false ∧ res.basis 6 = false) := by
  have h79 := hf 0 (by decide); have h80 := hf 1 (by decide); have h81 := hf 2 (by decide)
  have h82 := hf 3 (by decide); have h83 := hf 4 (by decide); have h84 := hf 5 (by decide)
  have h85 := hf 6 (by decide); have h86 := hf 7 (by decide); have h87 := hf 8 (by decide)
  dsimp only [fW, wantF] at h79 h80 h81 h82 h83 h84 h85 h86 h87
  dsimp only
  rw [run_clearC_eq]
  have h3_zero : (s.basis 3 ^^ xorMask [79, 80, 81, 82, 83, 84, 85, 86, 87] s.basis) = false := by
    simp only [xorMask, List.foldl_cons, List.foldl_nil, h79, h80, h81, h82, h83, h84, h85, h86, h87]
    cases s.basis 3 <;> cases s.basis 5 <;> cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
  refine ⟨rfl, by simp [h3_zero], fun k hk => by
      dsimp only [fW]; simp [show 79 + k ≠ 1 by omega, show 79 + k ≠ 2 by omega, show 79 + k ≠ 3 by omega, show 79 + k ≠ 4 by omega, show 79 + k ≠ 5 by omega],
    fun q hq => by
      have h1 : q ≠ 1 := by omega
      have h2 : q ≠ 2 := by omega
      have h3 : q ≠ 3 := by omega
      have h4 : q ≠ 4 := by omega
      have h5 : q ≠ 5 := by omega
      simp [h1, h2, h3, h4, h5],
    by simp, ?_, ?_⟩
  · intro hc3 q
    by_cases h1 : q = 1
    · subst h1; simp [xorMask, h80, h82, h84, h86, hc3]
    · by_cases h2 : q = 2
      · subst h2; simp [xorMask, h81, h82, h85, h86, hc3]
      · by_cases h3 : q = 3
        · subst h3; dsimp only; simp only [h1, h2, ↓reduceIte, h3_zero]; exact hc3.symm
        · by_cases h4 : q = 4
          · subst h4; simp [xorMask, h83, h84, h85, h86, h87, hc3]
          · by_cases h5 : q = 5
            · subst h5; simp [xorMask, h87, hc3]
            · simp [h1, h2, h3, h4, h5]
  · intro hc3
    have hv := hval hc3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, xorMask, List.foldl_cons, List.foldl_nil, h80, h82, h84, h86, hc3]
      cases hb5 : s.basis 5
      · cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
      · have := hv.2 hb5; simp [this.2.2.1]
    · simp only [↓reduceIte, xorMask, List.foldl_cons, List.foldl_nil, h81, h82, h85, h86, hc3]
      cases hb5 : s.basis 5
      · cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
      · have := hv.2 hb5; simp [this.2.2.2]
    · simp only [↓reduceIte, xorMask, List.foldl_cons, List.foldl_nil, h83, h84, h85, h86, h87, hc3]
      cases hb5 : s.basis 5
      · cases s.basis 4 <;> cases s.basis 2 <;> cases s.basis 1 <;> rfl
      · have := hv.2 hb5; simp [this.1]
    · simp only [↓reduceIte, xorMask, List.foldl_cons, List.foldl_nil, h87, hc3]
      cases s.basis 5 <;> rfl
    · simp [hv.1]

private theorem run_swapGroup_false (k : Nat) (hk : k < 9) (s : State) (m : List Bool)
    (hfk : s.basis (fW k) = false) :
    ECDSAAdd.run (swapGroup k) m s = s ∧ ECDSAAdd.run (unswapGroup k) m s = s := by
  have hfr (a b : Nat) (hca : fW k ≠ a) (hcb : fW k ≠ b) (hab : a ≠ b) (st : State) (ms : List Bool)
      (h0 : st.basis (fW k) = false) : ECDSAAdd.run (fredkin (fW k) a b) ms st = st := by
    rw [run_fredkin (fW k) a b hca hcb hab st ms, h0]; rfl
  have hcx (a : Nat) (st : State) (ms : List Bool) (h0 : st.basis (fW k) = false) :
      ECDSAAdd.run [Instr.CX (fW k) a] ms st = st := by
    simp only [ECDSAAdd.run, ECDSAAdd.writeBit, h0, Bool.xor_false]
    apply ECDSAAdd.State.extensionality; · rfl
    funext q; by_cases hq : q = a <;> simp [hq]
  have hcxs (st : State) (ms : List Bool) (h0 : st.basis (fW k) = false) :
      ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] ms st = st := by
    have heq : [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] =
        [Instr.CX (fW k) (hW k 0)] ++ [Instr.CX (fW k) (hW k 1)] ++ [Instr.CX (fW k) (hW k 2)] ++ [Instr.CX (fW k) (hW k 3)] := rfl
    rw [heq]; simp only [ECDSAAdd.run_append, hcx _ _ _ h0]
  have hopt (st : State) (ms : List Bool) (h0 : st.basis (fW k) = false) :
      ECDSAAdd.run (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) ms st = st := by
    split_ifs with h8
    · exact hfr (hW k 5) 0 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) st ms h0
    · rfl
  constructor
  · unfold swapGroup; simp only [ECDSAAdd.run_append]
    rw [hfr (hW k 0) 1 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 1) 2 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 2) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 3) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 4) 6 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hopt _ _ hfk, hcxs _ _ hfk]
  · unfold unswapGroup; simp only [ECDSAAdd.run_append]
    rw [hcxs _ _ hfk, hopt _ _ hfk,
        hfr (hW k 4) 6 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 3) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 2) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 1) 2 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 0) 1 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk]

private theorem run_swapGroup_roundtrip (k : Nat) (hk : k < 9) (s : State) (m1 m2 : List Bool) :
    ECDSAAdd.run (unswapGroup k) m2 (ECDSAAdd.run (swapGroup k) m1 s) = s := by
  have hfr_inv (a b : Nat) (hca : fW k ≠ a) (hcb : fW k ≠ b) (hab : a ≠ b) (st : State) (ma mb : List Bool) :
      ECDSAAdd.run (fredkin (fW k) a b) mb (ECDSAAdd.run (fredkin (fW k) a b) ma st) = st := by
    rw [run_fredkin (fW k) a b hca hcb hab st ma, run_fredkin (fW k) a b hca hcb hab _ mb]
    dsimp only
    have hfk : (if st.basis (fW k) then (if fW k = a then st.basis b else if fW k = b then st.basis a else st.basis (fW k)) else st.basis (fW k)) = st.basis (fW k) := by
      simp [hca, hcb]
    rw [hfk]
    apply ECDSAAdd.State.extensionality; · rfl
    funext q
    by_cases hctrl : st.basis (fW k) = true
    · simp only [hctrl, ↓reduceIte]
      by_cases hqa : q = a
      · subst hqa; simp [hab.symm]
      · by_cases hqb : q = b
        · subst hqb; simp [hab, hab.symm]
        · simp [hqa, hqb]
    · simp [hctrl]
  have hcxs_inv (st : State) (ma mb : List Bool) :
      ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] mb
        (ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] ma st) = st := by
    have hcx_one (a : Nat) (hne : fW k ≠ a) (st' : State) (m' : List Bool) :
        ECDSAAdd.run [Instr.CX (fW k) a] m' st' = ⟨st'.phase, ECDSAAdd.writeBit st'.basis a (st'.basis a ^^ st'.basis (fW k))⟩ := rfl
    apply ECDSAAdd.State.extensionality; · rfl
    funext q
    simp only [ECDSAAdd.run, ECDSAAdd.writeBit]
    have hne0 : fW k ≠ hW k 0 := by unfold fW hW; omega
    have hne1 : fW k ≠ hW k 1 := by unfold fW hW; omega
    have hne2 : fW k ≠ hW k 2 := by unfold fW hW; omega
    have hne3 : fW k ≠ hW k 3 := by unfold fW hW; omega
    have h01 : hW k 0 ≠ hW k 1 := by unfold hW; omega
    have h02 : hW k 0 ≠ hW k 2 := by unfold hW; omega
    have h03 : hW k 0 ≠ hW k 3 := by unfold hW; omega
    have h12 : hW k 1 ≠ hW k 2 := by unfold hW; omega
    have h13 : hW k 1 ≠ hW k 3 := by unfold hW; omega
    have h23 : hW k 2 ≠ hW k 3 := by unfold hW; omega
    by_cases q0 : q = hW k 0
    · subst q0; simp [hne0, hne1, hne2, hne3, h01, h02, h03, h12, h13, h23]
    · by_cases q1 : q = hW k 1
      · subst q1; simp [hne0, hne1, hne2, hne3, h01.symm, h02, h03, h12, h13, h23]
      · by_cases q2 : q = hW k 2
        · subst q2; simp [hne0, hne1, hne2, hne3, h01, h02.symm, h03, h12.symm, h13, h23]
        · by_cases q3 : q = hW k 3
          · subst q3; simp [hne0, hne1, hne2, hne3, h01, h02, h03.symm, h12, h13.symm, h23.symm]
          · simp [q0, q1, q2, q3]
  have hopt_inv (st : State) (ma mb : List Bool) :
      ECDSAAdd.run (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) mb
        (ECDSAAdd.run (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) ma st) = st := by
    split_ifs with h8
    · exact hfr_inv (hW k 5) 0 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) st ma mb
    · rfl
  unfold swapGroup unswapGroup
  simp only [ECDSAAdd.run_append]
  rw [hcxs_inv, hopt_inv,
      hfr_inv (hW k 4) 6 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 3) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 2) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 1) 2 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 0) 1 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega)]

private theorem run_swapGroup_true_u8 (k : Nat) (hk : k < 9) (s : State) (m : List Bool)
    (hfk : s.basis (fW k) = true)
    (hz : s.basis 1 = false ∧ s.basis 2 = false ∧ s.basis 4 = false ∧ s.basis 5 = false ∧ s.basis 6 = false) :
    let res := ECDSAAdd.run (swapGroup k) m s
    res.phase = s.phase ∧
    res.basis 3 = s.basis 3 ∧
    (res.basis (hW k 0) && res.basis (hW k 1) && res.basis (hW k 2) && res.basis (hW k 3) && !res.basis (hW k 4)) = true ∧
    (∀ q : Nat, q ≠ 0 → q ≠ 1 → q ≠ 2 → q ≠ 4 → q ≠ 5 → q ≠ 6 →
      (q < 7 + 8 * k ∨ 7 + 8 * k + 6 ≤ q) → res.basis q = s.basis q) := by
  have hfr (a b : Nat) (hca : fW k ≠ a) (hcb : fW k ≠ b) (hab : a ≠ b) (st : State) (ms : List Bool)
      (h1 : st.basis (fW k) = true) :
      ECDSAAdd.run (fredkin (fW k) a b) ms st =
        ⟨st.phase, fun q => if q = a then st.basis b else if q = b then st.basis a else st.basis q⟩ := by
    rw [run_fredkin (fW k) a b hca hcb hab st ms, h1]; rfl
  have hopt_out (st : State) (ms : List Bool) (h1 : st.basis (fW k) = true) :
      (ECDSAAdd.run (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) ms st).phase = st.phase ∧
      (∀ q : Nat, q ≠ 0 → q ≠ hW k 5 →
        (ECDSAAdd.run (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) ms st).basis q = st.basis q) := by
    split_ifs with h8
    · rw [hfr (hW k 5) 0 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) st ms h1]
      exact ⟨rfl, fun q hq0 hq5 => by simp [hq0, hq5]⟩
    · exact ⟨rfl, fun _ _ _ => rfl⟩
  have hchain : ∀ (m0 m1 m2 m3 m4 m5 m6 : List Bool),
      let s1 := ECDSAAdd.run (fredkin (fW k) (hW k 0) 1) m0 s
      let s2 := ECDSAAdd.run (fredkin (fW k) (hW k 1) 2) m1 s1
      let s3 := ECDSAAdd.run (fredkin (fW k) (hW k 2) 4) m2 s2
      let s4 := ECDSAAdd.run (fredkin (fW k) (hW k 3) 5) m3 s3
      let s5 := ECDSAAdd.run (fredkin (fW k) (hW k 4) 6) m4 s4
      let s6 := ECDSAAdd.run (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) m5 s5
      let res := ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m6 s6
      res.phase = s.phase ∧
      res.basis 3 = s.basis 3 ∧
      (res.basis (hW k 0) && res.basis (hW k 1) && res.basis (hW k 2) && res.basis (hW k 3) && !res.basis (hW k 4)) = true ∧
      (∀ q : Nat, q ≠ 0 → q ≠ 1 → q ≠ 2 → q ≠ 4 → q ≠ 5 → q ≠ 6 →
        (q < 7 + 8 * k ∨ 7 + 8 * k + 6 ≤ q) → res.basis q = s.basis q) := by
    intro m0 m1 m2 m3 m4 m5 m6
    have hfr_step (a b : Nat) (hca : fW k ≠ a) (hcb : fW k ≠ b) (hab : a ≠ b) (st : State) (ms : List Bool)
        (h1 : st.basis (fW k) = true) :
        let st' := ECDSAAdd.run (fredkin (fW k) a b) ms st
        st'.phase = st.phase ∧ st'.basis a = st.basis b ∧ st'.basis b = st.basis a ∧
        (∀ q : Nat, q ≠ a → q ≠ b → st'.basis q = st.basis q) := by
      rw [hfr a b hca hcb hab st ms h1]
      exact ⟨rfl, by simp, by simp [hab.symm], fun q hqa hqb => by simp [hqa, hqb]⟩
    set s1 := ECDSAAdd.run (fredkin (fW k) (hW k 0) 1) m0 s
    have hs1 := hfr_step (hW k 0) 1 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s m0 hfk
    have hfk1 : s1.basis (fW k) = true := (hs1.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk
    set s2 := ECDSAAdd.run (fredkin (fW k) (hW k 1) 2) m1 s1
    have hs2 := hfr_step (hW k 1) 2 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s1 m1 hfk1
    have hfk2 : s2.basis (fW k) = true := (hs2.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk1
    set s3 := ECDSAAdd.run (fredkin (fW k) (hW k 2) 4) m2 s2
    have hs3 := hfr_step (hW k 2) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s2 m2 hfk2
    have hfk3 : s3.basis (fW k) = true := (hs3.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk2
    set s4 := ECDSAAdd.run (fredkin (fW k) (hW k 3) 5) m3 s3
    have hs4 := hfr_step (hW k 3) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s3 m3 hfk3
    have hfk4 : s4.basis (fW k) = true := (hs4.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk3
    set s5 := ECDSAAdd.run (fredkin (fW k) (hW k 4) 6) m4 s4
    have hs5 := hfr_step (hW k 4) 6 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s4 m4 hfk4
    have hs5_fk : s5.basis (fW k) = true := (hs5.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk4
    have hs5_ph : s5.phase = s.phase := hs5.1.trans (hs4.1.trans (hs3.1.trans (hs2.1.trans hs1.1)))
    have hs5_out (q : Nat) (h1 : q ≠ 1) (h2 : q ≠ 2) (h4 : q ≠ 4) (h5 : q ≠ 5) (h6 : q ≠ 6)
        (hnot : q < 7 + 8 * k ∨ 7 + 8 * k + 5 ≤ q) : s5.basis q = s.basis q := by
      rw [hs5.2.2.2 q (by unfold hW; omega) h6, hs4.2.2.2 q (by unfold hW; omega) h5,
          hs3.2.2.2 q (by unfold hW; omega) h4, hs2.2.2.2 q (by unfold hW; omega) h2,
          hs1.2.2.2 q (by unfold hW; omega) h1]
    have hs5_h : s5.basis (hW k 0) = false ∧ s5.basis (hW k 1) = false ∧ s5.basis (hW k 2) = false ∧
        s5.basis (hW k 3) = false ∧ s5.basis (hW k 4) = false := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hs5.2.2.2 (hW k 0) (by unfold hW; omega) (by unfold hW; omega),
            hs4.2.2.2 (hW k 0) (by unfold hW; omega) (by unfold hW; omega),
            hs3.2.2.2 (hW k 0) (by unfold hW; omega) (by unfold hW; omega),
            hs2.2.2.2 (hW k 0) (by unfold hW; omega) (by unfold hW; omega), hs1.2.1, hz.1]
      · rw [hs5.2.2.2 (hW k 1) (by unfold hW; omega) (by unfold hW; omega),
            hs4.2.2.2 (hW k 1) (by unfold hW; omega) (by unfold hW; omega),
            hs3.2.2.2 (hW k 1) (by unfold hW; omega) (by unfold hW; omega), hs2.2.1,
            hs1.2.2.2 2 (by unfold hW; omega) (by decide), hz.2.1]
      · rw [hs5.2.2.2 (hW k 2) (by unfold hW; omega) (by unfold hW; omega),
            hs4.2.2.2 (hW k 2) (by unfold hW; omega) (by unfold hW; omega), hs3.2.1,
            hs2.2.2.2 4 (by unfold hW; omega) (by decide), hs1.2.2.2 4 (by unfold hW; omega) (by decide), hz.2.2.1]
      · rw [hs5.2.2.2 (hW k 3) (by unfold hW; omega) (by unfold hW; omega), hs4.2.1,
            hs3.2.2.2 5 (by unfold hW; omega) (by decide), hs2.2.2.2 5 (by unfold hW; omega) (by decide),
            hs1.2.2.2 5 (by unfold hW; omega) (by decide), hz.2.2.2.1]
      · rw [hs5.2.1, hs4.2.2.2 6 (by unfold hW; omega) (by decide), hs3.2.2.2 6 (by unfold hW; omega) (by decide),
            hs2.2.2.2 6 (by unfold hW; omega) (by decide), hs1.2.2.2 6 (by unfold hW; omega) (by decide), hz.2.2.2.2]
    have hop := hopt_out s5 m5 hs5_fk
    set s6 := ECDSAAdd.run (if k < 8 then fredkin (fW k) (hW k 5) 0 else []) m5 s5
    have hs6_fk : s6.basis (fW k) = true := (hop.2 (fW k) (by unfold fW; omega) (by unfold fW hW; omega)).trans hs5_fk
    have hs6_h : s6.basis (hW k 0) = false ∧ s6.basis (hW k 1) = false ∧ s6.basis (hW k 2) = false ∧
        s6.basis (hW k 3) = false ∧ s6.basis (hW k 4) = false :=
      ⟨(hop.2 (hW k 0) (by unfold hW; omega) (by unfold hW; omega)).trans hs5_h.1,
       (hop.2 (hW k 1) (by unfold hW; omega) (by unfold hW; omega)).trans hs5_h.2.1,
       (hop.2 (hW k 2) (by unfold hW; omega) (by unfold hW; omega)).trans hs5_h.2.2.1,
       (hop.2 (hW k 3) (by unfold hW; omega) (by unfold hW; omega)).trans hs5_h.2.2.2.1,
       (hop.2 (hW k 4) (by unfold hW; omega) (by unfold hW; omega)).trans hs5_h.2.2.2.2⟩
    refine ⟨hop.1.trans hs5_ph, ?_, ?_, ?_⟩
    · simp only [ECDSAAdd.run, ECDSAAdd.writeBit,
        Function.update_of_ne (by unfold hW; omega : (3 : Nat) ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : (3 : Nat) ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : (3 : Nat) ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : (3 : Nat) ≠ hW k 3)]
      exact (hop.2 3 (by decide) (by unfold hW; omega)).trans (hs5_out 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega))
    · change ((ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m6 s6).basis (hW k 0) &&
        (ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m6 s6).basis (hW k 1) &&
        (ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m6 s6).basis (hW k 2) &&
        (ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m6 s6).basis (hW k 3) &&
        !(ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m6 s6).basis (hW k 4)) = true
      simp only [ECDSAAdd.run, ECDSAAdd.writeBit,
        Function.update_self,
        Function.update_of_ne (by unfold fW hW; omega : fW k ≠ hW k 0),
        Function.update_of_ne (by unfold fW hW; omega : fW k ≠ hW k 1),
        Function.update_of_ne (by unfold fW hW; omega : fW k ≠ hW k 2),
        Function.update_of_ne (by unfold fW hW; omega : fW k ≠ hW k 3),
        Function.update_of_ne (by unfold hW; omega : hW k 0 ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : hW k 0 ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : hW k 0 ≠ hW k 3),
        Function.update_of_ne (by unfold hW; omega : hW k 1 ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : hW k 1 ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : hW k 1 ≠ hW k 3),
        Function.update_of_ne (by unfold hW; omega : hW k 2 ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : hW k 2 ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : hW k 2 ≠ hW k 3),
        Function.update_of_ne (by unfold hW; omega : hW k 3 ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : hW k 3 ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : hW k 3 ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : hW k 4 ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : hW k 4 ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : hW k 4 ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : hW k 4 ≠ hW k 3),
        hs6_fk, hs6_h.1, hs6_h.2.1, hs6_h.2.2.1, hs6_h.2.2.2.1, hs6_h.2.2.2.2]
      rfl
    · intro q h0 h1 h2 h4 h5 h6 hnot
      simp only [ECDSAAdd.run, ECDSAAdd.writeBit,
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 3)]
      exact (hop.2 q h0 (by unfold hW; omega)).trans (hs5_out q h1 h2 h4 h5 h6 (by omega))
  unfold swapGroup
  simp only [ECDSAAdd.run_append]
  exact hchain _ _ _ _ _ _ _

private theorem run_swapAll_roundtrip (s : State) (m1 m2 : List Bool) :
    ECDSAAdd.run unswapAll m2 (ECDSAAdd.run swapAll m1 s) = s := by
  have hgen : ∀ (ks : List Nat), (∀ k ∈ ks, k < 9) → ∀ (st : State) (ma mb : List Bool),
      ECDSAAdd.run (ks.reverse.flatMap unswapGroup) mb (ECDSAAdd.run (ks.flatMap swapGroup) ma st) = st := by
    intro ks hks
    induction ks with
    | nil => intro st ma mb; rfl
    | cons k rest ih =>
      intro st ma mb
      simp only [List.flatMap_cons, List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ECDSAAdd.run_append]
      rw [ih (fun x hx => hks x (List.mem_cons_of_mem _ hx))]
      exact run_swapGroup_roundtrip k (hks k List.mem_cons_self) st _ _
  exact hgen (List.range 9) (fun k hk => List.mem_range.mp hk) s m1 m2

private theorem run_swapAll_spec (s : State) (m : List Bool)
    (huniq : ∀ k₁ < 9, ∀ k₂ < 9, s.basis (fW k₁) = true → s.basis (fW k₂) = true → k₁ = k₂)
    (hnu : ∀ k < 9, (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4)) = false)
    (hz : (∃ k < 9, s.basis (fW k) = true) →
      s.basis 1 = false ∧ s.basis 2 = false ∧ s.basis 4 = false ∧ s.basis 5 = false ∧ s.basis 6 = false) :
    let res := ECDSAAdd.run swapAll m s
    res.phase = s.phase ∧
    res.basis 3 = s.basis 3 ∧
    (∀ k < 9, res.basis (fW k) = s.basis (fW k)) ∧
    (∀ w : Nat, 88 ≤ w → w < 91 → res.basis w = s.basis w) ∧
    (∀ k < 9, (res.basis (hW k 0) && res.basis (hW k 1) && res.basis (hW k 2) && res.basis (hW k 3) && !res.basis (hW k 4)) = res.basis (fW k)) := by
  have hnoop : ∀ (ks : List Nat) (st : State) (ms : List Bool),
      (∀ k ∈ ks, k < 9 ∧ st.basis (fW k) = false) → ECDSAAdd.run (ks.flatMap swapGroup) ms st = st := by
    intro ks
    induction ks with
    | nil => intro st ms _; rfl
    | cons k rest ih =>
      intro st ms h
      simp only [List.flatMap_cons, ECDSAAdd.run_append]
      have h1 := h k List.mem_cons_self
      rw [(run_swapGroup_false k h1.1 st _ h1.2).1]
      exact ih st _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
  by_cases hex : ∃ k < 9, s.basis (fW k) = true
  · obtain ⟨k0, hk0, hfk0⟩ := hex
    have hsplit : List.range 9 = List.range k0 ++ [k0] ++ List.range' (k0 + 1) (8 - k0) := by
      interval_cases k0 <;> decide
    have hpre_eq : ∀ ms, ECDSAAdd.run ((List.range k0).flatMap swapGroup) ms s = s := fun ms =>
      hnoop (List.range k0) s ms (fun k hk => by
        have hklt := List.mem_range.mp hk
        refine ⟨by omega, Bool.eq_false_iff.mpr (fun ht => ?_)⟩
        have := huniq k (by omega) k0 hk0 ht hfk0; omega)
    set mMid := (m.take (ECDSAAdd.measurementCount ((List.range k0).flatMap swapGroup ++ swapGroup k0))).drop
      (ECDSAAdd.measurementCount ((List.range k0).flatMap swapGroup))
    have hmid := run_swapGroup_true_u8 k0 hk0 s mMid hfk0 (hz ⟨k0, hk0, hfk0⟩)
    set s1 := ECDSAAdd.run (swapGroup k0) mMid s
    have hs1_fk (k : Nat) (hk : k < 9) : s1.basis (fW k) = s.basis (fW k) :=
      hmid.2.2.2 (fW k) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega)
    have hpost_eq : ∀ ms, ECDSAAdd.run ((List.range' (k0 + 1) (8 - k0)).flatMap swapGroup) ms s1 = s1 := fun ms =>
      hnoop _ s1 ms (fun k hk => by
        rw [List.mem_range'_1] at hk
        refine ⟨by omega, ?_⟩
        rw [hs1_fk k (by omega)]
        exact Bool.eq_false_iff.mpr (fun ht => by have := huniq k (by omega) k0 hk0 ht hfk0; omega))
    have hrun : ECDSAAdd.run swapAll m s = s1 := by
      unfold swapAll
      rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, ECDSAAdd.run_append, ECDSAAdd.run_append, hpre_eq, hpost_eq]
    rw [hrun]
    refine ⟨hmid.1, hmid.2.1, hs1_fk,
      fun w hw1 hw2 => hmid.2.2.2 w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      fun k hk => ?_⟩
    rw [hs1_fk k hk]
    by_cases heq : k = k0
    · subst heq; rw [hfk0]; exact hmid.2.2.1
    · have hkf : s.basis (fW k) = false := Bool.eq_false_iff.mpr (fun ht => heq (huniq k hk k0 hk0 ht hfk0))
      rw [hkf]
      have hsame (j : Nat) (hj : j < 5) : s1.basis (hW k j) = s.basis (hW k j) :=
        hmid.2.2.2 (hW k j) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega)
      rw [hsame 0 (by decide), hsame 1 (by decide), hsame 2 (by decide), hsame 3 (by decide), hsame 4 (by decide)]
      exact hnu k hk
  · have hall_f : ∀ k < 9, s.basis (fW k) = false := fun k hk =>
      Bool.eq_false_iff.mpr (fun ht => hex ⟨k, hk, ht⟩)
    have hrun : ECDSAAdd.run swapAll m s = s :=
      hnoop (List.range 9) s m (fun k hk => ⟨List.mem_range.mp hk, hall_f k (List.mem_range.mp hk)⟩)
    rw [hrun]
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun k hk => by rw [hall_f k hk, hnu k hk]⟩

private theorem run_uncomputeFk (k : Nat) (hk : k < 9) (s : State) (m : List Bool)
    (ht0 : s.basis t0W = false) (ht1 : s.basis t1W = false) (ht2 : s.basis t2W = false)
    (hfk : s.basis (fW k) = (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4))) :
    ECDSAAdd.run (uncomputeFk k) m s = ⟨s.phase, ECDSAAdd.writeBit s.basis (fW k) false⟩ := by
  have hdisj (j : Nat) (hj : j < 5) : hW k j ≠ t0W ∧ hW k j ≠ t1W ∧ hW k j ≠ t2W ∧ hW k j ≠ fW k := by
    unfold hW t0W t1W t2W fW; omega
  have hf_t : fW k ≠ t0W ∧ fW k ≠ t1W ∧ fW k ≠ t2W := by unfold fW t0W t1W t2W; omega
  have ht01 : t0W ≠ t1W := by decide
  have ht02 : t0W ≠ t2W := by decide
  have ht12 : t1W ≠ t2W := by decide
  unfold uncomputeFk
  simp only [ECDSAAdd.run_append]
  rw [run_andC, run_andC, run_andC]
  have hx1 (st : State) (ms : List Bool) :
      ECDSAAdd.run [Instr.X (hW k 4)] ms st = ⟨st.phase, ECDSAAdd.writeBit st.basis (hW k 4) (!st.basis (hW k 4))⟩ := rfl
  rw [hx1, hx1]
  rw [run_andU t2W (hW k 4) (fW k) hf_t.2.2.symm (hdisj 4 (by decide)).2.2.2 _ _ (by
        simp only [ECDSAAdd.writeBit, Function.update_self,
          Function.update_of_ne (hdisj 4 (by decide)).2.2.2.symm, Function.update_of_ne hf_t.2.2,
          Function.update_of_ne hf_t.2.1, Function.update_of_ne hf_t.1,
          Function.update_of_ne (hdisj 4 (by decide)).2.2.1.symm, Function.update_of_ne ht02, Function.update_of_ne ht12,
          Function.update_of_ne ht02.symm, Function.update_of_ne ht12.symm,
          Function.update_of_ne ht01, Function.update_of_ne ht01.symm,
          Function.update_of_ne (hdisj 0 (by decide)).1, Function.update_of_ne (hdisj 1 (by decide)).1,
          Function.update_of_ne (hdisj 2 (by decide)).1, Function.update_of_ne (hdisj 3 (by decide)).1,
          Function.update_of_ne (hdisj 4 (by decide)).1, Function.update_of_ne (hdisj 4 (by decide)).2.1,
          Function.update_of_ne (hdisj 4 (by decide)).2.2.1,
          ht0, ht1, ht2, Bool.false_xor, hfk]
        cases s.basis (hW k 0) <;> cases s.basis (hW k 1) <;> cases s.basis (hW k 2) <;> cases s.basis (hW k 3) <;> cases s.basis (hW k 4) <;> rfl)]
  rw [run_andU t0W t1W t2W ht02 ht12 _ _ (by
        simp only [ECDSAAdd.writeBit, Function.update_self,
          Function.update_of_ne (hdisj 4 (by decide)).2.2.1.symm, Function.update_of_ne (hdisj 4 (by decide)).2.1.symm,
          Function.update_of_ne (hdisj 4 (by decide)).1.symm,
          Function.update_of_ne hf_t.2.2.symm, Function.update_of_ne hf_t.2.1.symm, Function.update_of_ne hf_t.1.symm,
          Function.update_of_ne ht02, Function.update_of_ne ht12, Function.update_of_ne ht02.symm, Function.update_of_ne ht12.symm,
          Function.update_of_ne ht01, Function.update_of_ne ht01.symm,
          ht0, ht1, ht2, Bool.false_xor])]
  rw [run_andU (hW k 2) (hW k 3) t1W (hdisj 2 (by decide)).2.1 (hdisj 3 (by decide)).2.1 _ _ (by
        have h24 : hW k 2 ≠ hW k 4 := by unfold hW; omega
        have h34 : hW k 3 ≠ hW k 4 := by unfold hW; omega
        simp only [ECDSAAdd.writeBit, Function.update_self,
          Function.update_of_ne ht12, Function.update_of_ne ht01.symm, Function.update_of_ne (hdisj 4 (by decide)).2.1.symm, Function.update_of_ne hf_t.2.1.symm,
          Function.update_of_ne (hdisj 2 (by decide)).2.2.1, Function.update_of_ne (hdisj 3 (by decide)).2.2.1,
          Function.update_of_ne h24, Function.update_of_ne h34,
          Function.update_of_ne (hdisj 2 (by decide)).2.2.2, Function.update_of_ne (hdisj 3 (by decide)).2.2.2,
          Function.update_of_ne (hdisj 2 (by decide)).2.1, Function.update_of_ne (hdisj 3 (by decide)).2.1,
          Function.update_of_ne (hdisj 2 (by decide)).1, Function.update_of_ne (hdisj 3 (by decide)).1,
          ht0, ht1, ht2, Bool.false_xor])]
  rw [run_andU (hW k 0) (hW k 1) t0W (hdisj 0 (by decide)).1 (hdisj 1 (by decide)).1 _ _ (by
        have h04 : hW k 0 ≠ hW k 4 := by unfold hW; omega
        have h14 : hW k 1 ≠ hW k 4 := by unfold hW; omega
        simp only [ECDSAAdd.writeBit, Function.update_self,
          Function.update_of_ne ht01, Function.update_of_ne ht02, Function.update_of_ne (hdisj 4 (by decide)).1.symm,
          Function.update_of_ne hf_t.1.symm,
          Function.update_of_ne (hdisj 0 (by decide)).2.1, Function.update_of_ne (hdisj 1 (by decide)).2.1,
          Function.update_of_ne (hdisj 0 (by decide)).2.2.1, Function.update_of_ne (hdisj 1 (by decide)).2.2.1,
          Function.update_of_ne h04, Function.update_of_ne h14,
          Function.update_of_ne (hdisj 0 (by decide)).2.2.2, Function.update_of_ne (hdisj 1 (by decide)).2.2.2,
          Function.update_of_ne (hdisj 0 (by decide)).1, Function.update_of_ne (hdisj 1 (by decide)).1,
          ht0, ht1, ht2, Bool.false_xor])]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  simp only [ECDSAAdd.writeBit]
  by_cases hq0 : q = t0W
  · subst hq0; simp [hf_t.1.symm, ht0]
  · by_cases hq1 : q = t1W
    · subst hq1; simp [hq0, hf_t.2.1.symm, ht1]
    · by_cases hq2 : q = t2W
      · subst hq2; simp [hq0, hq1, hf_t.2.2.symm, ht2]
      · by_cases hq4 : q = hW k 4
        · subst hq4; simp [hq0, hq1, hq2, (hdisj 4 (by decide)).2.2.2]
        · by_cases hqf : q = fW k
          · subst hqf; simp [hq0, hq1, hq2, hq4]
          · simp [hq0, hq1, hq2, hq4, hqf]

private theorem run_computeFk (k : Nat) (hk : k < 9) (s : State) (m : List Bool)
    (ht0 : s.basis t0W = false) (ht1 : s.basis t1W = false) (ht2 : s.basis t2W = false)
    (hfk : s.basis (fW k) = false) :
    ECDSAAdd.run (computeFk k) m s =
      ⟨s.phase, ECDSAAdd.writeBit s.basis (fW k)
        (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4))⟩ := by
  have hdisj (j : Nat) (hj : j < 5) : hW k j ≠ t0W ∧ hW k j ≠ t1W ∧ hW k j ≠ t2W ∧ hW k j ≠ fW k := by
    unfold hW t0W t1W t2W fW; omega
  have hf_t : fW k ≠ t0W ∧ fW k ≠ t1W ∧ fW k ≠ t2W := by unfold fW t0W t1W t2W; omega
  have ht01 : t0W ≠ t1W := by decide
  have ht02 : t0W ≠ t2W := by decide
  have ht12 : t1W ≠ t2W := by decide
  unfold computeFk
  simp only [ECDSAAdd.run_append]
  rw [run_andC, run_andC, run_andC, run_andC]
  have hx1 (st : State) (ms : List Bool) :
      ECDSAAdd.run [Instr.X (hW k 4)] ms st = ⟨st.phase, ECDSAAdd.writeBit st.basis (hW k 4) (!st.basis (hW k 4))⟩ := rfl
  rw [hx1, hx1]
  rw [run_andU t0W t1W t2W ht02 ht12 _ _ (by
        simp only [ECDSAAdd.writeBit, Function.update_self,
          Function.update_of_ne (hdisj 4 (by decide)).2.2.1.symm, Function.update_of_ne (hdisj 4 (by decide)).2.1.symm,
          Function.update_of_ne (hdisj 4 (by decide)).1.symm,
          Function.update_of_ne hf_t.2.2.symm, Function.update_of_ne hf_t.2.1.symm, Function.update_of_ne hf_t.1.symm,
          Function.update_of_ne ht02, Function.update_of_ne ht12, Function.update_of_ne ht02.symm, Function.update_of_ne ht12.symm,
          Function.update_of_ne ht01, Function.update_of_ne ht01.symm,
          ht0, ht1, ht2, Bool.false_xor])]
  rw [run_andU (hW k 2) (hW k 3) t1W (hdisj 2 (by decide)).2.1 (hdisj 3 (by decide)).2.1 _ _ (by
        have h24 : hW k 2 ≠ hW k 4 := by unfold hW; omega
        have h34 : hW k 3 ≠ hW k 4 := by unfold hW; omega
        simp only [ECDSAAdd.writeBit, Function.update_self,
          Function.update_of_ne ht12, Function.update_of_ne ht01.symm, Function.update_of_ne (hdisj 4 (by decide)).2.1.symm, Function.update_of_ne hf_t.2.1.symm,
          Function.update_of_ne (hdisj 2 (by decide)).2.2.1, Function.update_of_ne (hdisj 3 (by decide)).2.2.1,
          Function.update_of_ne h24, Function.update_of_ne h34,
          Function.update_of_ne (hdisj 2 (by decide)).2.2.2, Function.update_of_ne (hdisj 3 (by decide)).2.2.2,
          Function.update_of_ne (hdisj 2 (by decide)).2.1, Function.update_of_ne (hdisj 3 (by decide)).2.1,
          Function.update_of_ne (hdisj 2 (by decide)).1, Function.update_of_ne (hdisj 3 (by decide)).1,
          ht0, ht1, ht2, Bool.false_xor])]
  rw [run_andU (hW k 0) (hW k 1) t0W (hdisj 0 (by decide)).1 (hdisj 1 (by decide)).1 _ _ (by
        have h04 : hW k 0 ≠ hW k 4 := by unfold hW; omega
        have h14 : hW k 1 ≠ hW k 4 := by unfold hW; omega
        simp only [ECDSAAdd.writeBit, Function.update_self,
          Function.update_of_ne ht01, Function.update_of_ne ht02, Function.update_of_ne (hdisj 4 (by decide)).1.symm,
          Function.update_of_ne hf_t.1.symm,
          Function.update_of_ne (hdisj 0 (by decide)).2.1, Function.update_of_ne (hdisj 1 (by decide)).2.1,
          Function.update_of_ne (hdisj 0 (by decide)).2.2.1, Function.update_of_ne (hdisj 1 (by decide)).2.2.1,
          Function.update_of_ne h04, Function.update_of_ne h14,
          Function.update_of_ne (hdisj 0 (by decide)).2.2.2, Function.update_of_ne (hdisj 1 (by decide)).2.2.2,
          Function.update_of_ne (hdisj 0 (by decide)).1, Function.update_of_ne (hdisj 1 (by decide)).1,
          ht0, ht1, ht2, Bool.false_xor])]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  simp only [ECDSAAdd.writeBit]
  by_cases hq0 : q = t0W
  · subst hq0; simp [hf_t.1.symm, ht0]
  · by_cases hq1 : q = t1W
    · subst hq1; simp [hq0, hf_t.2.1.symm, ht1]
    · by_cases hq2 : q = t2W
      · subst hq2; simp [hq0, hq1, hf_t.2.2.symm, ht2]
      · by_cases hq4 : q = hW k 4
        · subst hq4; simp [hq0, hq1, hq2, (hdisj 4 (by decide)).2.2.2]
        · by_cases hqf : q = fW k
          · subst hqf
            simp only [Function.update_self,
              Function.update_of_ne hf_t.1, Function.update_of_ne hf_t.2.1, Function.update_of_ne hf_t.2.2,
              Function.update_of_ne (hdisj 4 (by decide)).2.2.2.symm,
              Function.update_of_ne (hdisj 4 (by decide)).2.2.1.symm,
              Function.update_of_ne (hdisj 4 (by decide)).2.1.symm, Function.update_of_ne (hdisj 4 (by decide)).1.symm,
              Function.update_of_ne ht01, Function.update_of_ne ht01.symm, Function.update_of_ne ht02, Function.update_of_ne ht12,
              Function.update_of_ne ht02.symm, Function.update_of_ne ht12.symm,
              Function.update_of_ne (hdisj 0 (by decide)).1, Function.update_of_ne (hdisj 1 (by decide)).1,
              Function.update_of_ne (hdisj 2 (by decide)).1, Function.update_of_ne (hdisj 3 (by decide)).1,
              Function.update_of_ne (hdisj 4 (by decide)).1, Function.update_of_ne (hdisj 4 (by decide)).2.1,
              Function.update_of_ne (hdisj 4 (by decide)).2.2.1,
              ht0, ht1, ht2, hfk, Bool.false_xor]
            cases s.basis (hW k 0) <;> cases s.basis (hW k 1) <;> cases s.basis (hW k 2) <;> cases s.basis (hW k 3) <;> cases s.basis (hW k 4) <;> rfl
          · simp [hq0, hq1, hq2, hq4, hqf]

private theorem run_uncomputeFAll (s : State) (m : List Bool)
    (ht0 : s.basis t0W = false) (ht1 : s.basis t1W = false) (ht2 : s.basis t2W = false)
    (hf : ∀ k < 9, s.basis (fW k) = (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4))) :
    ECDSAAdd.run uncomputeFAll m s = ⟨s.phase, fun (q : Nat) => if 79 ≤ q ∧ q < 88 then false else s.basis q⟩ := by
  have hgen : ∀ n ≤ 9, ∀ (ms : List Bool),
      ECDSAAdd.run ((List.range n).flatMap uncomputeFk) ms s =
        ⟨s.phase, fun (q : Nat) => if 79 ≤ q ∧ q < 79 + n then false else s.basis q⟩ := by
    intro n hn
    induction n with
    | zero =>
      intro ms; simp only [List.range_zero, List.flatMap_nil, ECDSAAdd.run]
      apply ECDSAAdd.State.extensionality; · rfl
      funext (q : Nat); dsimp only; rw [if_neg (by omega)]
    | succ n ih =>
      intro ms
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ECDSAAdd.run_append, ih (by omega)]
      rw [run_uncomputeFk n (by omega) _ _ (by dsimp only; rw [if_neg (by unfold t0W; omega)]; exact ht0)
        (by dsimp only; rw [if_neg (by unfold t1W; omega)]; exact ht1)
        (by dsimp only; rw [if_neg (by unfold t2W; omega)]; exact ht2) (by
          dsimp only
          rw [if_neg (by unfold fW; omega), if_neg (by unfold hW; omega), if_neg (by unfold hW; omega),
              if_neg (by unfold hW; omega), if_neg (by unfold hW; omega), if_neg (by unfold hW; omega)]
          exact hf n (by omega))]
      apply ECDSAAdd.State.extensionality; · rfl
      funext (q : Nat)
      dsimp only
      simp only [ECDSAAdd.writeBit, fW]
      by_cases hqn : q = 79 + n
      · subst hqn; simp [Function.update_self]
      · rw [Function.update_of_ne hqn]
        by_cases h1 : 79 ≤ q ∧ q < 79 + n
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  simpa [uncomputeFAll] using hgen 9 (le_refl 9) m

private theorem run_computeFAll (s : State) (m : List Bool)
    (ht0 : s.basis t0W = false) (ht1 : s.basis t1W = false) (ht2 : s.basis t2W = false)
    (hf : ∀ k < 9, s.basis (fW k) = false) :
    ECDSAAdd.run computeFAll m s =
      ⟨s.phase, fun (q : Nat) =>
        if 79 ≤ q ∧ q < 88 then
          let k := q - 79
          (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4))
        else s.basis q⟩ := by
  have hgen : ∀ n ≤ 9, ∀ (ms : List Bool),
      ECDSAAdd.run ((List.range n).flatMap computeFk) ms s =
        ⟨s.phase, fun (q : Nat) =>
          if 79 ≤ q ∧ q < 79 + n then
            let k := q - 79
            (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4))
          else s.basis q⟩ := by
    intro n hn
    induction n with
    | zero =>
      intro ms; simp only [List.range_zero, List.flatMap_nil, ECDSAAdd.run]
      apply ECDSAAdd.State.extensionality; · rfl
      funext (q : Nat); dsimp only; rw [if_neg (by omega)]
    | succ n ih =>
      intro ms
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ECDSAAdd.run_append, ih (by omega)]
      rw [run_computeFk n (by omega) _ _ (by dsimp only; rw [if_neg (by unfold t0W; omega)]; exact ht0)
        (by dsimp only; rw [if_neg (by unfold t1W; omega)]; exact ht1)
        (by dsimp only; rw [if_neg (by unfold t2W; omega)]; exact ht2)
        (by dsimp only; rw [if_neg (by unfold fW; omega)]; exact hf n (by omega))]
      apply ECDSAAdd.State.extensionality; · rfl
      funext (q : Nat)
      dsimp only
      simp only [ECDSAAdd.writeBit, fW]
      by_cases hqn : q = 79 + n
      · subst hqn
        simp only [Function.update_self, Nat.add_sub_cancel_left,
          if_neg (by unfold hW; omega : ¬(79 ≤ hW n 0 ∧ hW n 0 < 79 + n)),
          if_neg (by unfold hW; omega : ¬(79 ≤ hW n 1 ∧ hW n 1 < 79 + n)),
          if_neg (by unfold hW; omega : ¬(79 ≤ hW n 2 ∧ hW n 2 < 79 + n)),
          if_neg (by unfold hW; omega : ¬(79 ≤ hW n 3 ∧ hW n 3 < 79 + n)),
          if_neg (by unfold hW; omega : ¬(79 ≤ hW n 4 ∧ hW n 4 < 79 + n)),
          if_pos (show 79 ≤ 79 + n ∧ 79 + n < 79 + (n + 1) by omega)]
      · rw [Function.update_of_ne hqn]
        by_cases h1 : 79 ≤ q ∧ q < 79 + n
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  simpa [computeFAll] using hgen 9 (le_refl 9) m

theorem superPack_correct (s : State) (m : List Bool) (hv : ValidInput s.basis) :
    let res := ECDSAAdd.run superPack m s
    res.phase = s.phase ∧
    res.basis 3 = false ∧
    (∀ w : Nat, 79 ≤ w → w < 91 → res.basis w = false) ∧
    (∀ q : Nat, 91 ≤ q → res.basis q = s.basis q) ∧
    (∀ mU, ECDSAAdd.run superUnpack mU res = s) := by
  have hres_out : ∀ q : Nat, 91 ≤ q → (ECDSAAdd.run superPack m s).basis q = s.basis q := fun q hq =>
    ECDSAAdd.run_preserves_outside superPack m s q (fun hm => by have := Finset.mem_range.mp (support.1 hm); omega)
  have hchain : ∀ (m1 m2 m3 m4 : List Bool),
      let s1 := ECDSAAdd.run demuxC m1 s
      let s2 := ECDSAAdd.run clearC m2 s1
      let s3 := ECDSAAdd.run swapAll m3 s2
      let res := ECDSAAdd.run uncomputeFAll m4 s3
      res.phase = s.phase ∧
      res.basis 3 = false ∧
      (∀ w : Nat, 79 ≤ w → w < 91 → res.basis w = false) ∧
      (∀ mU, ECDSAAdd.run superUnpack mU res = s) := by
    intro m1 m2 m3 m4
    set s1 := ECDSAAdd.run demuxC m1 s
    have h1 := run_demuxC s m1 (fun k hk => hv.2.2 (fW k) (by unfold fW; omega) (by unfold fW; omega))
    set s2 := ECDSAAdd.run clearC m2 s1
    have hs1_lt79 (q : Nat) (hq : q < 79) : s1.basis q = s.basis q := h1.2.2 q (Or.inl hq)
    have hs1_t (q : Nat) (hq1 : 88 ≤ q) (hq2 : q < 91) : s1.basis q = false :=
      (h1.2.2 q (Or.inr hq1)).trans (hv.2.2 q (by omega) hq2)
    have hs1_wantF (k : Nat) (hk : k < 9) : s1.basis (fW k) = wantF s1.basis k := by
      rw [h1.2.1 k hk]
      unfold wantF
      rw [hs1_lt79 3 (by decide), hs1_lt79 5 (by decide), hs1_lt79 4 (by decide), hs1_lt79 2 (by decide), hs1_lt79 1 (by decide)]
    have h2 := run_clearC_spec s1 m2 (by
      rw [hs1_lt79 3 (by decide), hs1_lt79 6 (by decide), hs1_lt79 5 (by decide), hs1_lt79 4 (by decide),
          hs1_lt79 0 (by decide), hs1_lt79 1 (by decide), hs1_lt79 2 (by decide)]
      exact hv.1) hs1_wantF
    set s3 := ECDSAAdd.run swapAll m3 s2
    have hs2_f (k : Nat) (hk : k < 9) : s2.basis (fW k) = wantF s.basis k :=
      (h2.2.2.1 k hk).trans (h1.2.1 k hk)
    have hs2_h (k j : Nat) (hk : k < 9) (hj : j < 8) : s2.basis (hW k j) = s.basis (hW k j) :=
      (h2.2.2.2.1 (hW k j) (by unfold hW; omega)).trans (hs1_lt79 (hW k j) (by unfold hW; omega))
    have h3 := run_swapAll_spec s2 m3
      (fun k1 hk1 k2 hk2 h1t h2t => wantF_unique s.basis k1 k2 hk1 hk2 (hs2_f k1 hk1 ▸ h1t) (hs2_f k2 hk2 ▸ h2t))
      (fun k hk => by
        rw [hs2_h k 0 hk (by decide), hs2_h k 1 hk (by decide), hs2_h k 2 hk (by decide), hs2_h k 3 hk (by decide), hs2_h k 4 hk (by decide)]
        exact hv.2.1 k hk)
      (fun ⟨k, hk, hkt⟩ => by
        have hc3 : s1.basis 3 = true := by
          rw [hs2_f k hk] at hkt
          have hs3 : s.basis 3 = true := by
            by_contra hnf; have hcf := Bool.eq_false_iff.mpr hnf
            rw [wantF_false_of_c3_false s.basis hcf k] at hkt; cases hkt
          rwa [hs1_lt79 3 (by decide)]
        exact h2.2.2.2.2.2.2 hc3)
    have hs3_t (w : Nat) (hw1 : 88 ≤ w) (hw2 : w < 91) : s3.basis w = false :=
      (h3.2.2.2.1 w hw1 hw2).trans ((h2.2.2.2.1 w (by omega)).trans (hs1_t w hw1 hw2))
    have h4 := run_uncomputeFAll s3 m4 (hs3_t t0W (by decide) (by decide)) (hs3_t t1W (by decide) (by decide))
      (hs3_t t2W (by decide) (by decide)) (fun k hk => (h3.2.2.2.2 k hk).symm)
    set res := ECDSAAdd.run uncomputeFAll m4 s3
    have hres_eq : res = ⟨s3.phase, fun (q : Nat) => if 79 ≤ q ∧ q < 88 then false else s3.basis q⟩ := h4
    have hph_res : res.phase = s.phase := by
      rw [hres_eq]; exact h3.1.trans (h2.1.trans h1.1)
    have hres_3 : res.basis 3 = false := by
      rw [hres_eq]; dsimp only; rw [if_neg (by omega), h3.2.1, h2.2.1]
    have hres_anc : ∀ w : Nat, 79 ≤ w → w < 91 → res.basis w = false := fun w hw1 hw2 => by
      rw [hres_eq]; dsimp only
      by_cases h88 : w < 88
      · rw [if_pos ⟨hw1, h88⟩]
      · rw [if_neg (by omega)]; exact hs3_t w (by omega) hw2
    refine ⟨hph_res, hres_3, hres_anc, fun mU => ?_⟩
    unfold superUnpack
    simp only [ECDSAAdd.run_append]
    have hcf_eq_s3 : ∀ ms, ECDSAAdd.run computeFAll ms res = s3 := fun ms => by
      rw [run_computeFAll res ms (hres_anc t0W (by decide) (by decide)) (hres_anc t1W (by decide) (by decide))
        (hres_anc t2W (by decide) (by decide)) (fun k hk => hres_anc (fW k) (by unfold fW; omega) (by unfold fW; omega))]
      apply ECDSAAdd.State.extensionality
      · rw [hres_eq]
      · funext (q : Nat); dsimp only
        by_cases hq : 79 ≤ q ∧ q < 88
        · rw [if_pos hq]
          set k := q - 79
          have hk : k < 9 := by omega
          have hq_eq : q = fW k := by unfold fW; omega
          rw [hres_eq]; dsimp only
          rw [if_neg (by unfold hW; omega), if_neg (by unfold hW; omega), if_neg (by unfold hW; omega),
              if_neg (by unfold hW; omega), if_neg (by unfold hW; omega), h3.2.2.2.2 k hk, ← hq_eq]
        · rw [if_neg hq, hres_eq]; dsimp only; rw [if_neg hq]
    rw [hcf_eq_s3, run_swapAll_roundtrip s2 m3 _, run_clearC_invol s1 m2 _]
    have hu := run_undemuxC s1 (mU.drop (ECDSAAdd.measurementCount (computeFAll ++ unswapAll ++ clearC))) hs1_wantF
    apply ECDSAAdd.State.extensionality
    · exact hu.1.trans h1.1
    · funext (q : Nat)
      by_cases hq : 79 ≤ q ∧ q < 88
      · set k := q - 79
        have hk : k < 9 := by omega
        have hq_eq : q = fW k := by unfold fW; omega
        rw [hq_eq, hu.2.1 k hk, hv.2.2 (fW k) (by unfold fW; omega) (by unfold fW; omega)]
      · rw [hu.2.2 q (by omega), h1.2.2 q (by omega)]
  dsimp only
  set m4 := m.drop (ECDSAAdd.measurementCount (demuxC ++ clearC ++ swapAll))
  set m3 := (m.take (ECDSAAdd.measurementCount (demuxC ++ clearC ++ swapAll))).drop (ECDSAAdd.measurementCount (demuxC ++ clearC))
  set m2 := ((m.take (ECDSAAdd.measurementCount (demuxC ++ clearC ++ swapAll))).take (ECDSAAdd.measurementCount (demuxC ++ clearC))).drop (ECDSAAdd.measurementCount demuxC)
  set m1 := ((m.take (ECDSAAdd.measurementCount (demuxC ++ clearC ++ swapAll))).take (ECDSAAdd.measurementCount (demuxC ++ clearC))).take (ECDSAAdd.measurementCount demuxC)
  have hsp : ECDSAAdd.run superPack m s =
      ECDSAAdd.run uncomputeFAll m4 (ECDSAAdd.run swapAll m3 (ECDSAAdd.run clearC m2 (ECDSAAdd.run demuxC m1 s))) := by
    unfold superPack; simp only [ECDSAAdd.run_append, m1, m2, m3, m4]
  have hc := hchain m1 m2 m3 m4
  dsimp only at hc
  rw [← hsp] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hres_out, hc.2.2.2⟩

/-! ### 3. Relocated `superPackAt` / `superUnpackAt` (`f : Fin 91 → Wire`) -/

def label (f : Fin 91 → Wire) (q : Wire) : Wire := if h : q < 91 then f ⟨q, h⟩ else q
def superPackAt (f : Fin 91 → Wire) : Program := ECDSAAdd.renameProgram (label f) superPack
def superUnpackAt (f : Fin 91 → Wire) : Program := ECDSAAdd.renameProgram (label f) superUnpack

private theorem label_inj (f : Fin 91 → Wire) (hf : Function.Injective f) :
    ∀ a ∈ Finset.range 91, ∀ b ∈ Finset.range 91, label f a = label f b → a = b := by
  intro a ha b hb e
  have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
  exact congrArg Fin.val (hf (by simpa only [label, dif_pos ha', dif_pos hb'] using e))

private theorem label_image (f : Fin 91 → Wire) :
    (Finset.range 91).image (label f) = Finset.univ.image f := by
  ext q; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, hi⟩, by simpa only [label, dif_pos hi] using e⟩
  · rintro ⟨i, e⟩; exact ⟨i.val, i.isLt, by simpa only [label, dif_pos i.isLt] using e⟩

theorem countsAt (f : Fin 91 → Wire) :
    ECDSAAdd.toffoliCount (superPackAt f) = 88 ∧ ECDSAAdd.measurementCount (superPackAt f) = 36 ∧
    ECDSAAdd.toffoliCount (superUnpackAt f) = 89 ∧ ECDSAAdd.measurementCount (superUnpackAt f) = 35 := by
  simpa only [superPackAt, superUnpackAt, (ECDSAAdd.renameProgram_counts (label f) superPack).1,
    (ECDSAAdd.renameProgram_counts (label f) superPack).2, (ECDSAAdd.renameProgram_counts (label f) superUnpack).1,
    (ECDSAAdd.renameProgram_counts (label f) superUnpack).2] using counts

theorem slotsAt (f : Fin 91 → Wire) :
    ECDSAAdd.Challenge.gateSlots (superPackAt f) ≤ 400 ∧ ECDSAAdd.Challenge.gateSlots (superUnpackAt f) ≤ 400 := by
  simpa only [superPackAt, superUnpackAt, ECDSAAdd.Baselines.rename_gateSlots] using slots

theorem physicalAt (f : Fin 91 → Wire) (hf : Function.Injective f) :
    GatePhysical (superPackAt f) ∧ GatePhysical (superUnpackAt f) :=
  ⟨ECDSAAdd.Arithmetic.gatePhysical_rename_support _ _
    (fun a ha b hb e => label_inj f hf a (support.1 ha) b (support.1 hb) e) physical.1,
   ECDSAAdd.Arithmetic.gatePhysical_rename_support _ _
    (fun a ha b hb e => label_inj f hf a (support.2 ha) b (support.2 hb) e) physical.2⟩

theorem supportAt (f : Fin 91 → Wire) :
    ECDSAAdd.wires (superPackAt f) ⊆ Finset.univ.image f ∧ ECDSAAdd.wires (superUnpackAt f) ⊆ Finset.univ.image f := by
  refine ⟨?_, ?_⟩
  · rw [superPackAt, ECDSAAdd.renameProgram_support, ← label_image]; exact Finset.image_subset_image support.1
  · rw [superUnpackAt, ECDSAAdd.renameProgram_support, ← label_image]; exact Finset.image_subset_image support.2

/-- Full relocated specification of `superPackAt f` and `superUnpackAt f`! -/
theorem superPackAt_spec (f : Fin 91 → Wire) (hf : Function.Injective f)
    (s : State) (mP : List Bool)
    (hval : ValidInput (fun q => s.basis (label f q))) :
    let mid := ECDSAAdd.run (superPackAt f) mP s
    mid.phase = s.phase ∧
    mid.basis (f 3) = false ∧
    (∀ i : Fin 91, 79 ≤ i.val → mid.basis (f i) = false) ∧
    (∀ q : Nat, (∀ i : Fin 91, q ≠ f i) → mid.basis q = s.basis q) ∧
    (∀ (s' : State) (mU : List Bool),
      (∀ i : Fin 91, s'.basis (f i) = mid.basis (f i)) →
      let out := ECDSAAdd.run (superUnpackAt f) mU s'
      out.phase = s'.phase ∧
      (∀ i : Fin 91, out.basis (f i) = s.basis (f i)) ∧
      (∀ q : Nat, (∀ i : Fin 91, q ≠ f i) → out.basis q = s'.basis q)) := by
  let t : State := ⟨s.phase, fun q => s.basis (label f q)⟩
  have hloc := superPack_correct t mP hval
  have hp := ECDSAAdd.run_rename_pool (label f) (Finset.range 91) (label_inj f hf) superPack support.1 mP t s rfl (fun _ _ => rfl)
  have hbit (i : Fin 91) : (ECDSAAdd.run (superPackAt f) mP s).basis (f i) = (ECDSAAdd.run superPack mP t).basis i.val := by
    have h1 := hp.2 i.val (Finset.mem_range.mpr i.isLt)
    simpa only [label, dif_pos i.isLt] using h1
  refine ⟨hp.1.trans hloc.1, (hbit 3).trans hloc.2.1,
    fun i hi => (hbit i).trans (hloc.2.2.1 i.val hi i.isLt),
    fun q hq => ECDSAAdd.run_preserves_outside (superPackAt f) mP s q (fun hm => by
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp ((supportAt f).1 hm); exact hq i he.symm),
    fun s' mU hag => ?_⟩
  let t' : State := ⟨s'.phase, (ECDSAAdd.run superPack mP t).basis⟩
  have hpu := ECDSAAdd.run_rename_pool (label f) (Finset.range 91) (label_inj f hf) superUnpack support.2 mU t' s' rfl
    (fun q hq => by
      have hqlt : q < 91 := Finset.mem_range.mp hq
      dsimp only [t']; rw [← hbit ⟨q, hqlt⟩]
      simpa only [label, dif_pos hqlt] using (hag ⟨q, hqlt⟩).symm)
  -- Phase shift between t' and (ECDSAAdd.run superPack mP t)
  have hloc_rt := hloc.2.2.2.2 mU
  have hph_t : (ECDSAAdd.run superPack mP t).phase = s.phase := hloc.1
  have hrun_t' : ECDSAAdd.run superUnpack mU t' = ⟨s'.phase, t.basis⟩ := by
    have hshift : ∀ (P : Program) (ms : List Bool) (b : BasisState) (p1 p2 : Bool),
        ECDSAAdd.run P ms ⟨p1, b⟩ = ⟨(ECDSAAdd.run P ms ⟨p2, b⟩).phase ^^ (p1 ^^ p2), (ECDSAAdd.run P ms ⟨p2, b⟩).basis⟩ := by
      intro P; induction P with
      | nil => intro ms b p1 p2; apply ECDSAAdd.State.extensionality; · dsimp only; cases p1 <;> cases p2 <;> rfl
               · rfl
      | cons instr ps ih =>
        intro ms b p1 p2
        cases instr with
        | X a => simpa [ECDSAAdd.run] using ih ms (ECDSAAdd.writeBit b a (!b a)) p1 p2
        | CX a c => simpa [ECDSAAdd.run] using ih ms (ECDSAAdd.writeBit b c (b c ^^ b a)) p1 p2
        | CCX a c d => simpa [ECDSAAdd.run] using ih ms (ECDSAAdd.writeBit b d (b d ^^ (b a && b c))) p1 p2
        | measureX w c0 c1 =>
          simp only [ECDSAAdd.run, ECDSAAdd.measureAndCorrect]
          set cs := if ms.headD false then c1 else c0
          set b' := ECDSAAdd.writeBit b w false
          have hc : ∀ (l : List Correction) (bb : BasisState) (q1 q2 : Bool),
              ECDSAAdd.correct l ⟨q1, bb⟩ = ⟨(ECDSAAdd.correct l ⟨q2, bb⟩).phase ^^ (q1 ^^ q2), (ECDSAAdd.correct l ⟨q2, bb⟩).basis⟩ := by
            intro l; induction l with
            | nil => intro bb q1 q2; apply ECDSAAdd.State.extensionality; · dsimp only; cases q1 <;> cases q2 <;> rfl
                     · rfl
            | cons cc l' ihl =>
              intro bb q1 q2
              cases cc with
              | Z z =>
                simp only [ECDSAAdd.correct]; rw [ihl bb (q1 ^^ bb z) (q2 ^^ bb z)]
                apply ECDSAAdd.State.extensionality
                · dsimp only; cases (ECDSAAdd.correct l' ⟨q2 ^^ bb z, bb⟩).phase <;> cases q1 <;> cases q2 <;> cases bb z <;> rfl
                · rfl
              | CZ z1 z2 =>
                simp only [ECDSAAdd.correct]; rw [ihl bb (q1 ^^ (bb z1 && bb z2)) (q2 ^^ (bb z1 && bb z2))]
                apply ECDSAAdd.State.extensionality
                · dsimp only; cases (ECDSAAdd.correct l' ⟨q2 ^^ (bb z1 && bb z2), bb⟩).phase <;> cases q1 <;> cases q2 <;> cases (bb z1 && bb z2) <;> rfl
                · rfl
          rw [hc cs b' (p1 ^^ (ms.headD false && b w)) (p2 ^^ (ms.headD false && b w))]
          rw [ih ms.tail _ _ (ECDSAAdd.correct cs ⟨p2 ^^ (ms.headD false && b w), b'⟩).phase]
          apply ECDSAAdd.State.extensionality
          · dsimp only
            cases (ECDSAAdd.run ps ms.tail ⟨(ECDSAAdd.correct cs ⟨p2 ^^ (ms.headD false && b w), b'⟩).phase,
                (ECDSAAdd.correct cs ⟨p2 ^^ (ms.headD false && b w), b'⟩).basis⟩).phase <;>
              cases (ECDSAAdd.correct cs ⟨p2 ^^ (ms.headD false && b w), b'⟩).phase <;>
              cases p1 <;> cases p2 <;> cases (ms.headD false && b w) <;> rfl
          · rfl
    have hs := hshift superUnpack mU (ECDSAAdd.run superPack mP t).basis s'.phase (ECDSAAdd.run superPack mP t).phase
    have hmid_eq : (⟨(ECDSAAdd.run superPack mP t).phase, (ECDSAAdd.run superPack mP t).basis⟩ : State) =
        ECDSAAdd.run superPack mP t := rfl
    rw [hmid_eq, hloc_rt] at hs
    dsimp only [t']; rw [hs, hph_t]
    apply ECDSAAdd.State.extensionality
    · dsimp only [t]; cases s.phase <;> cases s'.phase <;> rfl
    · rfl
  refine ⟨by unfold superUnpackAt; rw [hpu.1, hrun_t'], fun i => ?_, fun q hq =>
    ECDSAAdd.run_preserves_outside (superUnpackAt f) mU s' q (fun hm => by
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp ((supportAt f).2 hm); exact hq i he.symm)⟩
  have h1 := hpu.2 i.val (Finset.mem_range.mpr i.isLt)
  rw [hrun_t'] at h1
  simpa only [t, label, dif_pos i.isLt] using h1

end
end ShorECDLP.Entrant.SuperCodec
