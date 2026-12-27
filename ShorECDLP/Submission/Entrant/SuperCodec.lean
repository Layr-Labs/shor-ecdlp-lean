import ShorECDLP.Submission.Entrant.ECDSAAdd.Part4

set_option Elab.async false


namespace ShorECDLP.Entrant.GroupSuperCodec
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge ECDSAAdd.RecordedQuantum
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ## Local 189-Wire Group-to-Group Escape Super-Codec (`269` Tof pack, `270` Tof unpack, `33` ancillas)

Packs one `MeasuredCodec5` source group (`wires 0..5` = `r = 0,1,2,3,4,6`, freeing `wire 0` to `false`!)
into the `U8` escape patterns `(1,1,1,1,0)` of `30` target `MeasuredCodec5` groups (`wires 6..155`),
using `33` clean ancillas (`156..188`, restored to `false` by both `groupSuperPack` and `groupSuperUnpack`).
-/

private def andC (a b t : Nat) : Program := [Instr.CCX a b t]
private def andU (a b t : Nat) : Program := [Instr.measureX t ([] : List Correction) ([Correction.CZ a b])]
private def fredkin (ctrl a b : Nat) : Program := [Instr.CX b a, Instr.CCX ctrl a b, Instr.CX b a]

private def hW (k j : Nat) : Nat := 6 + 5 * k + j
private def fW (k : Nat) : Nat := 156 + k
private def t0W : Nat := 186
private def t1W : Nat := 187
private def t2W : Nat := 188

private def demuxStep (u c v : Nat) : Program := [Instr.CCX u c v, Instr.CX v u]
private def undemuxStep (u v c : Nat) : Program := [Instr.CX v u] ++ andU u c v

private def pairsL1 : List (Nat × Nat) := [(156, 172)]
private def pairsL2 : List (Nat × Nat) := [(156, 164), (172, 180)]
private def pairsL3 : List (Nat × Nat) := [(156, 160), (164, 168), (172, 176), (180, 184)]
private def pairsL4 : List (Nat × Nat) := [(156, 158), (160, 162), (164, 166), (168, 170), (172, 174), (176, 178), (180, 182)]
private def pairsL5 : List (Nat × Nat) := [(156, 157), (158, 159), (160, 161), (162, 163), (164, 165), (166, 167), (168, 169), (170, 171), (172, 173), (174, 175), (176, 177), (178, 179), (180, 181), (182, 183), (184, 185)]

private def demuxPairs (c : Nat) (ps : List (Nat × Nat)) : Program :=
  ps.flatMap (fun p => demuxStep p.1 c p.2)

private def undemuxPairs (c : Nat) (ps : List (Nat × Nat)) : Program :=
  ps.flatMap (fun p => undemuxStep p.1 p.2 c)

private def demuxS : Program :=
  [Instr.CX 0 156] ++
  demuxPairs 1 pairsL1 ++
  demuxPairs 2 pairsL2 ++
  demuxPairs 3 pairsL3 ++
  demuxPairs 4 pairsL4 ++
  demuxPairs 5 pairsL5

private def undemuxS : Program :=
  undemuxPairs 5 pairsL5 ++
  undemuxPairs 4 pairsL4 ++
  undemuxPairs 3 pairsL3 ++
  undemuxPairs 2 pairsL2 ++
  undemuxPairs 1 pairsL1 ++
  [Instr.CX 0 156]

private def cxList (t : Nat) (cs : List Nat) : Program := cs.map (fun c => Instr.CX c t)

private def clear1List : List Nat := [172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185]
private def clear2List : List Nat := [164, 165, 166, 167, 168, 169, 170, 171, 180, 181, 182, 183, 184, 185]
private def clear3List : List Nat := [160, 161, 162, 163, 168, 169, 170, 171, 176, 177, 178, 179, 184, 185]
private def clear4List : List Nat := [158, 159, 162, 163, 166, 167, 170, 171, 174, 175, 178, 179, 182, 183, 184, 185]
private def clear5List : List Nat := [157, 159, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185]
private def clear0List : List Nat := [156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185]

private def clearS : Program :=
  cxList 1 clear1List ++
  cxList 2 clear2List ++
  cxList 3 clear3List ++
  cxList 4 clear4List ++
  cxList 5 clear5List ++
  cxList 0 clear0List

private def swapGroup (k : Nat) : Program :=
  fredkin (fW k) (hW k 0) 1 ++
  fredkin (fW k) (hW k 1) 2 ++
  fredkin (fW k) (hW k 2) 3 ++
  fredkin (fW k) (hW k 3) 4 ++
  fredkin (fW k) (hW k 4) 5 ++
  [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)]

private def unswapGroup (k : Nat) : Program :=
  [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] ++
  fredkin (fW k) (hW k 4) 5 ++
  fredkin (fW k) (hW k 3) 4 ++
  fredkin (fW k) (hW k 2) 3 ++
  fredkin (fW k) (hW k 1) 2 ++
  fredkin (fW k) (hW k 0) 1

private def swapAll : Program := (List.range 30).flatMap swapGroup
private def unswapAll : Program := (List.range 30).reverse.flatMap unswapGroup

private def uncomputeFk (k : Nat) : Program :=
  andC (hW k 0) (hW k 1) t0W ++
  andC (hW k 2) (hW k 3) t1W ++
  andC t0W t1W t2W ++
  [Instr.X (hW k 4)] ++ andU t2W (hW k 4) (fW k) ++ [Instr.X (hW k 4)] ++
  andU t0W t1W t2W ++
  andU (hW k 2) (hW k 3) t1W ++
  andU (hW k 0) (hW k 1) t0W

private def computeFk (k : Nat) : Program :=
  andC (hW k 0) (hW k 1) t0W ++
  andC (hW k 2) (hW k 3) t1W ++
  andC t0W t1W t2W ++
  [Instr.X (hW k 4)] ++ andC t2W (hW k 4) (fW k) ++ [Instr.X (hW k 4)] ++
  andU t0W t1W t2W ++
  andU (hW k 2) (hW k 3) t1W ++
  andU (hW k 0) (hW k 1) t0W

private def uncomputeFAll : Program := (List.range 30).flatMap uncomputeFk
private def computeFAll : Program := (List.range 30).flatMap computeFk

def groupSuperPack : Program := demuxS ++ clearS ++ swapAll ++ uncomputeFAll
def groupSuperUnpack : Program := computeFAll ++ unswapAll ++ clearS ++ undemuxS

/-! ### 1. Counts, Slots, Physicality, and Support -/

theorem counts :
    ECDSAAdd.toffoliCount groupSuperPack = 269 ∧ ECDSAAdd.measurementCount groupSuperPack = 120 ∧
    ECDSAAdd.toffoliCount groupSuperUnpack = 270 ∧ ECDSAAdd.measurementCount groupSuperUnpack = 119 := by
  decide +kernel

theorem slots :
    ECDSAAdd.Challenge.gateSlots groupSuperPack ≤ 1300 ∧ ECDSAAdd.Challenge.gateSlots groupSuperUnpack ≤ 1300 := by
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

theorem physical : GatePhysical groupSuperPack ∧ GatePhysical groupSuperUnpack :=
  ⟨physical_of_all groupSuperPack (by decide +kernel), physical_of_all groupSuperUnpack (by decide +kernel)⟩

private def instrWiresLt189 : ECDSAAdd.Instr → Bool
  | .X a => decide (a < 189)
  | .CX a b => decide (a < 189 ∧ b < 189)
  | .CCX a b c => decide (a < 189 ∧ b < 189 ∧ c < 189)
  | .measureX t c0 c1 =>
      decide (t < 189) &&
      c0.all (fun c => match c with | .Z a => decide (a < 189) | .CZ a b => decide (a < 189 ∧ b < 189)) &&
      c1.all (fun c => match c with | .Z a => decide (a < 189) | .CZ a b => decide (a < 189 ∧ b < 189))

private theorem support_of_lt189 (p : ECDSAAdd.Program) (h : p.all instrWiresLt189 = true) :
    ECDSAAdd.wires p ⊆ Finset.range 189 := by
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
        exact Finset.mem_range.mpr (by simpa [instrWiresLt189] using h.1)
      | CX a b =>
        simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
        have h1 : a < 189 ∧ b < 189 := by simpa [instrWiresLt189] using h.1
        rcases hq with rfl | rfl
        · exact Finset.mem_range.mpr h1.1
        · exact Finset.mem_range.mpr h1.2
      | CCX a b c =>
        simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
        have h1 : a < 189 ∧ b < 189 ∧ c < 189 := by simpa [instrWiresLt189] using h.1
        rcases hq with rfl | rfl | rfl
        · exact Finset.mem_range.mpr h1.1
        · exact Finset.mem_range.mpr h1.2.1
        · exact Finset.mem_range.mpr h1.2.2
      | measureX t c0 c1 =>
        simp only [instrWiresLt189, Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at hq
        have hcw : ∀ (cs : List Correction),
            cs.all (fun c => match c with | .Z a => decide (a < 189) | .CZ a b => decide (a < 189 ∧ b < 189)) = true →
            q ∈ ECDSAAdd.correctionWires cs → q < 189 := by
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
              have hab : a < 189 ∧ b < 189 := by simpa using hcs.1
              rcases hqm with (rfl | rfl) | hq2
              · exact hab.1
              · exact hab.2
              · exact ihc hcs.2 hq2
        rcases hq with (rfl | hq0) | hq1
        · exact Finset.mem_range.mpr h.1.1.1
        · exact Finset.mem_range.mpr (hcw c0 h.1.1.2 hq0)
        · exact Finset.mem_range.mpr (hcw c1 h.1.2 hq1)
    · exact ih h.2 hq

theorem support : ECDSAAdd.wires groupSuperPack ⊆ Finset.range 189 ∧ ECDSAAdd.wires groupSuperUnpack ⊆ Finset.range 189 :=
  ⟨support_of_lt189 groupSuperPack (by decide +kernel), support_of_lt189 groupSuperUnpack (by decide +kernel)⟩

/-! ### 2. Exact Symbolic Semantics of `groupSuperPack` and `groupSuperUnpack` -/

def ValidInput (b : BasisState) : Prop :=
  (b 0 && b 1 && b 2 && b 3 && !b 4) = false ∧
  (∀ k < 30, (b (hW k 0) && b (hW k 1) && b (hW k 2) && b (hW k 3) && !b (hW k 4)) = false) ∧
  (∀ w : Nat, 156 ≤ w → w < 189 → b w = false)

theorem validInput_mk (b : BasisState)
    (hs : (b 0 && b 1 && b 2 && b 3 && !b 4) = false)
    (hu : ∀ k < 30, (b (6 + 5 * k) && b (6 + 5 * k + 1) && b (6 + 5 * k + 2) && b (6 + 5 * k + 3) && !b (6 + 5 * k + 4)) = false)
    (ha : ∀ w : Nat, 156 ≤ w → w < 189 → b w = false) :
    ValidInput b :=
  ⟨hs, hu, ha⟩

private def wantM (b : BasisState) (m : Nat) : Bool :=
  if m = 14 then b 0 && b 1 && b 2 && b 3
  else if m < 14 then
    b 0 && (b 1 == decide (8 ≤ m)) && (b 2 == decide ((m / 4) % 2 = 1)) &&
      (b 3 == decide ((m / 2) % 2 = 1)) && (b 4 == decide (m % 2 = 1))
  else false

private def wantF (b : BasisState) (k : Nat) : Bool :=
  if k < 30 then wantM b (k / 2) && (b 5 == decide (k % 2 = 1))
  else false

private theorem wantF_unique (b : BasisState) (k₁ k₂ : Nat) (h1 : k₁ < 30) (h2 : k₂ < 30)
    (hf1 : wantF b k₁ = true) (hf2 : wantF b k₂ = true) : k₁ = k₂ := by
  have hm_u : ∀ m₁ < 15, ∀ m₂ < 15, wantM b m₁ = true → wantM b m₂ = true → m₁ = m₂ := by
    intro m₁ hm1 m₂ hm2 a1 a2
    unfold wantM at a1 a2
    interval_cases m₁ <;> interval_cases m₂ <;> simp_all
  unfold wantF at hf1 hf2
  simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf1 hf2
  have heqm := hm_u (k₁ / 2) (by omega) (k₂ / 2) (by omega) hf1.1 hf2.1
  have heqp : (k₁ % 2 = 1) ↔ (k₂ % 2 = 1) := decide_eq_decide.mp (hf1.2.symm.trans hf2.2)
  by_cases hk1 : k₁ % 2 = 1 <;> simp_all <;> omega

private theorem wantF_false_of_b0_false (b : BasisState) (hb0 : b 0 = false) (k : Nat) :
    wantF b k = false := by
  unfold wantF wantM; split_ifs <;> simp [hb0]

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

private theorem run_undemuxStep (u v c : Nat) (huc : u ≠ c) (hvc : v ≠ c) (huv : u ≠ v)
    (s : State) (m : List Bool) (hv : s.basis v = ((s.basis u ^^ s.basis v) && s.basis c)) :
    ECDSAAdd.run (undemuxStep u v c) m s =
      ⟨s.phase, fun q =>
        if q = u then s.basis u ^^ s.basis v
        else if q = v then false
        else s.basis q⟩ := by
  dsimp only [undemuxStep]
  rw [ECDSAAdd.run_append]
  have hcx : ECDSAAdd.run [Instr.CX v u] (m.take (ECDSAAdd.measurementCount [Instr.CX v u])) s =
      ⟨s.phase, ECDSAAdd.writeBit s.basis u (s.basis u ^^ s.basis v)⟩ := rfl
  rw [hcx]
  rw [run_andU u c v huv hvc.symm _ _ (by
    simp only [ECDSAAdd.writeBit, Function.update_of_ne huv.symm, Function.update_self, Function.update_of_ne huc.symm]; exact hv)]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  simp only [ECDSAAdd.writeBit]
  by_cases hqu : q = u
  · subst hqu; simp [Function.update_of_ne huv, Function.update_self]
  · by_cases hqv : q = v
    · subst hqv; simp [hqu, Function.update_self]
    · simp [hqu, hqv, Function.update_of_ne hqu, Function.update_of_ne hqv]

private def applyDemuxPair (c : Nat) (b : BasisState) (p : Nat × Nat) (q : Nat) : Bool :=
  if q = p.1 then b p.1 && !b c else if q = p.2 then b p.1 && b c else b q

private def applyDemuxList (c : Nat) : List (Nat × Nat) → BasisState → BasisState
  | [], b => b
  | p :: ps, b => applyDemuxList c ps (applyDemuxPair c b p)

private theorem run_demuxPairs (c : Nat) (ps : List (Nat × Nat))
    (hc : ∀ p ∈ ps, p.1 ≠ c ∧ p.2 ≠ c ∧ p.1 ≠ p.2)
    (hdisj : (ps.flatMap (fun p => [p.1, p.2])).Nodup) :
    ∀ (s : State) (m : List Bool),
      (∀ p ∈ ps, s.basis p.2 = false) →
      ECDSAAdd.run (demuxPairs c ps) m s = ⟨s.phase, applyDemuxList c ps s.basis⟩ := by
  induction ps with
  | nil => intro s m _; rfl
  | cons p rest ih =>
    intro s m hv0
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hdisj
    have hp := hc p List.mem_cons_self
    simp only [demuxPairs, List.flatMap_cons, ECDSAAdd.run_append, applyDemuxList]
    have h1 := run_demuxStep p.1 c p.2 hp.1 hp.2.1 hp.2.2 s
      (m.take (ECDSAAdd.measurementCount (demuxStep p.1 c p.2))) (hv0 p List.mem_cons_self)
    rw [h1]
    apply ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hdisj.2.2
    intro x hx
    have hx_mem : x.2 ∈ rest.flatMap (fun q => [q.1, q.2]) :=
      List.mem_flatMap.mpr ⟨x, hx, by simp⟩
    have hne1 : x.2 ≠ p.1 := fun e => hdisj.1.2 (e ▸ hx_mem)
    have hne2 : x.2 ≠ p.2 := fun e => hdisj.2.1 (e ▸ hx_mem)
    dsimp only
    simp [hne1, hne2, hv0 x (List.mem_cons_of_mem _ hx)]

private def applyUndemuxPair (b : BasisState) (p : Nat × Nat) (q : Nat) : Bool :=
  if q = p.1 then b p.1 ^^ b p.2 else if q = p.2 then false else b q

private def applyUndemuxList : List (Nat × Nat) → BasisState → BasisState
  | [], b => b
  | p :: ps, b => applyUndemuxList ps (applyUndemuxPair b p)

private theorem run_undemuxPairs (c : Nat) (ps : List (Nat × Nat))
    (hc : ∀ p ∈ ps, p.1 ≠ c ∧ p.2 ≠ c ∧ p.1 ≠ p.2)
    (hdisj : (ps.flatMap (fun p => [p.1, p.2])).Nodup) :
    ∀ (s : State) (m : List Bool),
      (∀ p ∈ ps, s.basis p.2 = ((s.basis p.1 ^^ s.basis p.2) && s.basis c)) →
      ECDSAAdd.run (undemuxPairs c ps) m s = ⟨s.phase, applyUndemuxList ps s.basis⟩ := by
  induction ps with
  | nil => intro s m _; rfl
  | cons p rest ih =>
    intro s m hv0
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at hdisj
    have hp := hc p List.mem_cons_self
    simp only [undemuxPairs, List.flatMap_cons, ECDSAAdd.run_append, applyUndemuxList]
    have h1 := run_undemuxStep p.1 p.2 c hp.1 hp.2.1 hp.2.2 s
      (m.take (ECDSAAdd.measurementCount (undemuxStep p.1 p.2 c))) (hv0 p List.mem_cons_self)
    rw [h1]
    apply ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hdisj.2.2
    intro x hx
    have hx1_mem : x.1 ∈ rest.flatMap (fun q => [q.1, q.2]) := List.mem_flatMap.mpr ⟨x, hx, by simp⟩
    have hx2_mem : x.2 ∈ rest.flatMap (fun q => [q.1, q.2]) := List.mem_flatMap.mpr ⟨x, hx, by simp⟩
    have h11 : x.1 ≠ p.1 := fun e => hdisj.1.2 (e ▸ hx1_mem)
    have h12 : x.1 ≠ p.2 := fun e => hdisj.2.1 (e ▸ hx1_mem)
    have h21 : x.2 ≠ p.1 := fun e => hdisj.1.2 (e ▸ hx2_mem)
    have h22 : x.2 ≠ p.2 := fun e => hdisj.2.1 (e ▸ hx2_mem)
    dsimp only
    simp only [h11, h12, h21, h22, hp.1.symm, hp.2.1.symm, ↓reduceIte]
    exact hv0 x (List.mem_cons_of_mem _ hx)

private theorem applyDemuxList_outside (c : Nat) (ps : List (Nat × Nat)) (b : BasisState) (q : Nat)
    (hq : ∀ p ∈ ps, q ≠ p.1 ∧ q ≠ p.2) :
    applyDemuxList c ps b q = b q := by
  induction ps generalizing b with
  | nil => rfl
  | cons p rest ih =>
    simp only [applyDemuxList]
    rw [ih _ (fun x hx => hq x (List.mem_cons_of_mem _ hx))]
    have hp := hq p List.mem_cons_self
    simp [applyDemuxPair, hp.1, hp.2]

private theorem applyUndemuxList_outside (ps : List (Nat × Nat)) (b : BasisState) (q : Nat)
    (hq : ∀ p ∈ ps, q ≠ p.1 ∧ q ≠ p.2) :
    applyUndemuxList ps b q = b q := by
  induction ps generalizing b with
  | nil => rfl
  | cons p rest ih =>
    simp only [applyUndemuxList]
    rw [ih _ (fun x hx => hq x (List.mem_cons_of_mem _ hx))]
    have hp := hq p List.mem_cons_self
    simp [applyUndemuxPair, hp.1, hp.2]

/-- Finite 6-bit model of `demuxS` and `undemuxS` on `0..5` and `156..185`. -/
private def basis6 (b0 b1 b2 b3 b4 b5 : Bool) (q : Nat) : Bool :=
  match q with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => false

private def dm0 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := ECDSAAdd.writeBit (basis6 b0 b1 b2 b3 b4 b5) 156 b0
private def dm1 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyDemuxList 1 pairsL1 (dm0 b0 b1 b2 b3 b4 b5)
private def dm2 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyDemuxList 2 pairsL2 (dm1 b0 b1 b2 b3 b4 b5)
private def dm3 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyDemuxList 3 pairsL3 (dm2 b0 b1 b2 b3 b4 b5)
private def dm4 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyDemuxList 4 pairsL4 (dm3 b0 b1 b2 b3 b4 b5)
private def demuxModel (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyDemuxList 5 pairsL5 (dm4 b0 b1 b2 b3 b4 b5)

private theorem demux_congr (c : Nat) (hc : c < 6) (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, (p.1 < 6 ∨ (156 ≤ p.1 ∧ p.1 < 186)) ∧ (p.2 < 6 ∨ (156 ≤ p.2 ∧ p.2 < 186)))
    (u1 u2 : BasisState)
    (hag : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) → u1 q = u2 q) :
    ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) → applyDemuxList c ps u1 q = applyDemuxList c ps u2 q := by
  induction ps generalizing u1 u2 with
  | nil => exact hag
  | cons p rest ih =>
    apply ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    intro q hq
    have hp := hps p List.mem_cons_self
    simp only [applyDemuxPair]
    rw [hag p.1 hp.1, hag c (Or.inl hc), hag q hq]

private theorem demuxModel_check :
    (∀ b0 b1 b2 b3 b4 b5 : Bool,
      (b0 && b1 && b2 && b3 && !b4) = false →
      (∀ k < 30, demuxModel b0 b1 b2 b3 b4 b5 (156 + k) = wantF (basis6 b0 b1 b2 b3 b4 b5) k) ∧
      (∀ i < 6, demuxModel b0 b1 b2 b3 b4 b5 i = basis6 b0 b1 b2 b3 b4 b5 i)) := by
  decide +kernel

/-- Finite 6-bit model of `undemuxS` starting from `wantF` on `156..185`. -/
private def initWant6 (b0 b1 b2 b3 b4 b5 : Bool) (q : Nat) : Bool :=
  if q < 6 then basis6 b0 b1 b2 b3 b4 b5 q
  else if 156 ≤ q ∧ q < 186 then wantF (basis6 b0 b1 b2 b3 b4 b5) (q - 156)
  else false

private def um0 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := initWant6 b0 b1 b2 b3 b4 b5
private def um1 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyUndemuxList pairsL5 (um0 b0 b1 b2 b3 b4 b5)
private def um2 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyUndemuxList pairsL4 (um1 b0 b1 b2 b3 b4 b5)
private def um3 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyUndemuxList pairsL3 (um2 b0 b1 b2 b3 b4 b5)
private def um4 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyUndemuxList pairsL2 (um3 b0 b1 b2 b3 b4 b5)
private def um5 (b0 b1 b2 b3 b4 b5 : Bool) : BasisState := applyUndemuxList pairsL1 (um4 b0 b1 b2 b3 b4 b5)

private theorem undemux_congr (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, (p.1 < 6 ∨ (156 ≤ p.1 ∧ p.1 < 186)) ∧ (p.2 < 6 ∨ (156 ≤ p.2 ∧ p.2 < 186)))
    (v1 v2 : BasisState)
    (hag : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) → v1 q = v2 q) :
    ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) → applyUndemuxList ps v1 q = applyUndemuxList ps v2 q := by
  induction ps generalizing v1 v2 with
  | nil => exact hag
  | cons p rest ih =>
    apply ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    intro q hq
    have hp := hps p List.mem_cons_self
    simp only [applyUndemuxPair]
    rw [hag p.1 hp.1, hag p.2 hp.2, hag q hq]

private theorem undemuxModel_check :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (b0 && b1 && b2 && b3 && !b4) = false →
      (∀ p ∈ pairsL5, um0 b0 b1 b2 b3 b4 b5 p.2 = ((um0 b0 b1 b2 b3 b4 b5 p.1 ^^ um0 b0 b1 b2 b3 b4 b5 p.2) && um0 b0 b1 b2 b3 b4 b5 5)) ∧
      (∀ p ∈ pairsL4, um1 b0 b1 b2 b3 b4 b5 p.2 = ((um1 b0 b1 b2 b3 b4 b5 p.1 ^^ um1 b0 b1 b2 b3 b4 b5 p.2) && um1 b0 b1 b2 b3 b4 b5 4)) ∧
      (∀ p ∈ pairsL3, um2 b0 b1 b2 b3 b4 b5 p.2 = ((um2 b0 b1 b2 b3 b4 b5 p.1 ^^ um2 b0 b1 b2 b3 b4 b5 p.2) && um2 b0 b1 b2 b3 b4 b5 3)) ∧
      (∀ p ∈ pairsL2, um3 b0 b1 b2 b3 b4 b5 p.2 = ((um3 b0 b1 b2 b3 b4 b5 p.1 ^^ um3 b0 b1 b2 b3 b4 b5 p.2) && um3 b0 b1 b2 b3 b4 b5 2)) ∧
      (∀ p ∈ pairsL1, um4 b0 b1 b2 b3 b4 b5 p.2 = ((um4 b0 b1 b2 b3 b4 b5 p.1 ^^ um4 b0 b1 b2 b3 b4 b5 p.2) && um4 b0 b1 b2 b3 b4 b5 1)) ∧
      (∀ k < 30, ECDSAAdd.writeBit (um5 b0 b1 b2 b3 b4 b5) 156 (um5 b0 b1 b2 b3 b4 b5 156 ^^ um5 b0 b1 b2 b3 b4 b5 0) (156 + k) = false) := by
  decide +kernel

attribute [local irreducible] applyDemuxList applyUndemuxList

private theorem run_demuxS (s : State) (m : List Bool)
    (hs_valid : (s.basis 0 && s.basis 1 && s.basis 2 && s.basis 3 && !s.basis 4) = false)
    (hf : ∀ k < 30, s.basis (fW k) = false) :
    let res := ECDSAAdd.run demuxS m s
    res.phase = s.phase ∧
    (∀ k < 30, res.basis (fW k) = wantF s.basis k) ∧
    (∀ q : Nat, (q < 156 ∨ 186 ≤ q) → res.basis q = s.basis q) := by
  have h156 : s.basis 156 = false := hf 0 (by decide)
  have hcx0 : ∀ ms, ECDSAAdd.run [Instr.CX 0 156] ms s = ⟨s.phase, ECDSAAdd.writeBit s.basis 156 (s.basis 0)⟩ := by
    intro ms; simp only [ECDSAAdd.run, h156, Bool.false_xor]
  set b0 := ECDSAAdd.writeBit s.basis 156 (s.basis 0)
  set b1 := applyDemuxList 1 pairsL1 b0
  set b2 := applyDemuxList 2 pairsL2 b1
  set b3 := applyDemuxList 3 pairsL3 b2
  set b4 := applyDemuxList 4 pairsL4 b3
  set b5 := applyDemuxList 5 pairsL5 b4
  have hout0 (q : Nat) (hq : q ≠ 156) : b0 q = s.basis q := by simp [b0, ECDSAAdd.writeBit, Function.update_of_ne hq]
  have hf_zero (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 30) : b0 (156 + k) = false := by
    rw [hout0 _ (by omega)]; exact hf k hk2
  have hl1 : ∀ ms, ECDSAAdd.run (demuxPairs 1 pairsL1) ms ⟨s.phase, b0⟩ = ⟨s.phase, b1⟩ := fun ms =>
    run_demuxPairs 1 pairsL1 (by decide) (by decide) _ ms (fun p hp => by
      simp [pairsL1] at hp; subst hp; exact hf_zero 16 (by decide) (by decide))
  have hl2 : ∀ ms, ECDSAAdd.run (demuxPairs 2 pairsL2) ms ⟨s.phase, b1⟩ = ⟨s.phase, b2⟩ := fun ms =>
    run_demuxPairs 2 pairsL2 (by decide) (by decide) _ ms (fun p hp => by
      change b1 p.2 = false
      have hp_out1 : ∀ q ∈ pairsL1, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_rng : 157 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      have s1 : b1 p.2 = b0 p.2 := applyDemuxList_outside 1 pairsL1 b0 p.2 hp_out1
      rw [s1, show p.2 = 156 + (p.2 - 156) by omega]
      exact hf_zero (p.2 - 156) (by omega) (by omega))
  have hl3 : ∀ ms, ECDSAAdd.run (demuxPairs 3 pairsL3) ms ⟨s.phase, b2⟩ = ⟨s.phase, b3⟩ := fun ms =>
    run_demuxPairs 3 pairsL3 (by decide) (by decide) _ ms (fun p hp => by
      change b2 p.2 = false
      have hp_out2 : ∀ q ∈ pairsL2, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_out1 : ∀ q ∈ pairsL1, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_rng : 157 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      have s2 : b2 p.2 = b1 p.2 := applyDemuxList_outside 2 pairsL2 b1 p.2 hp_out2
      have s1 : b1 p.2 = b0 p.2 := applyDemuxList_outside 1 pairsL1 b0 p.2 hp_out1
      rw [s2, s1, show p.2 = 156 + (p.2 - 156) by omega]
      exact hf_zero (p.2 - 156) (by omega) (by omega))
  have hl4 : ∀ ms, ECDSAAdd.run (demuxPairs 4 pairsL4) ms ⟨s.phase, b3⟩ = ⟨s.phase, b4⟩ := fun ms =>
    run_demuxPairs 4 pairsL4 (by decide) (by decide) _ ms (fun p hp => by
      change b3 p.2 = false
      have hp_out3 : ∀ q ∈ pairsL3, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_out2 : ∀ q ∈ pairsL2, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_out1 : ∀ q ∈ pairsL1, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_rng : 157 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      have s3 : b3 p.2 = b2 p.2 := applyDemuxList_outside 3 pairsL3 b2 p.2 hp_out3
      have s2 : b2 p.2 = b1 p.2 := applyDemuxList_outside 2 pairsL2 b1 p.2 hp_out2
      have s1 : b1 p.2 = b0 p.2 := applyDemuxList_outside 1 pairsL1 b0 p.2 hp_out1
      rw [s3, s2, s1, show p.2 = 156 + (p.2 - 156) by omega]
      exact hf_zero (p.2 - 156) (by omega) (by omega))
  have hl5 : ∀ ms, ECDSAAdd.run (demuxPairs 5 pairsL5) ms ⟨s.phase, b4⟩ = ⟨s.phase, b5⟩ := fun ms =>
    run_demuxPairs 5 pairsL5 (by decide) (by decide) _ ms (fun p hp => by
      change b4 p.2 = false
      have hp_out4 : ∀ q ∈ pairsL4, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_out3 : ∀ q ∈ pairsL3, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_out2 : ∀ q ∈ pairsL2, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_out1 : ∀ q ∈ pairsL1, p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by revert p hp; decide
      have hp_rng : 157 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      have s4 : b4 p.2 = b3 p.2 := applyDemuxList_outside 4 pairsL4 b3 p.2 hp_out4
      have s3 : b3 p.2 = b2 p.2 := applyDemuxList_outside 3 pairsL3 b2 p.2 hp_out3
      have s2 : b2 p.2 = b1 p.2 := applyDemuxList_outside 2 pairsL2 b1 p.2 hp_out2
      have s1 : b1 p.2 = b0 p.2 := applyDemuxList_outside 1 pairsL1 b0 p.2 hp_out1
      rw [s4, s3, s2, s1, show p.2 = 156 + (p.2 - 156) by omega]
      exact hf_zero (p.2 - 156) (by omega) (by omega))
  have hrun : ECDSAAdd.run demuxS m s = ⟨s.phase, b5⟩ := by
    unfold demuxS
    simp only [ECDSAAdd.run_append]
    rw [hcx0, hl1, hl2, hl3, hl4, hl5]
  rw [hrun]
  have hd0 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      b0 q = dm0 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q := by
    intro q hq
    dsimp only [b0, dm0]
    by_cases h156 : q = 156
    · subst h156; simp [ECDSAAdd.writeBit]
    · simp only [ECDSAAdd.writeBit, Function.update_of_ne h156]
      rcases hq with h6 | hhi
      · interval_cases q <;> rfl
      · have hk : q - 156 < 30 := by omega
        have heq : 156 + (q - 156) = q := by omega
        have hfk := hf (q - 156) hk
        rw [show fW (q - 156) = q by unfold fW; omega] at hfk
        have hbas : basis6 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q = false := by
          rcases q with _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
        rw [hfk, hbas]
  have hd1 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      b1 q = dm1 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    demux_congr 1 (by decide) pairsL1 (by decide) b0 _ hd0
  have hd2 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      b2 q = dm2 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    demux_congr 2 (by decide) pairsL2 (by decide) b1 _ hd1
  have hd3 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      b3 q = dm3 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    demux_congr 3 (by decide) pairsL3 (by decide) b2 _ hd2
  have hd4 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      b4 q = dm4 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    demux_congr 4 (by decide) pairsL4 (by decide) b3 _ hd3
  have hd5 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      b5 q = demuxModel (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    demux_congr 5 (by decide) pairsL5 (by decide) b4 _ hd4
  have hmod := demuxModel_check (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) hs_valid
  refine ⟨rfl, fun k hk => ?_, fun q hq => ?_⟩
  · change b5 (156 + k) = wantF s.basis k
    rw [hd5 (156 + k) (Or.inr ⟨by omega, by omega⟩), hmod.1 k hk]
    unfold wantF wantM basis6; rfl
  · change b5 q = s.basis q
    have ho5 : ∀ p ∈ pairsL5, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho4 : ∀ p ∈ pairsL4, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho3 : ∀ p ∈ pairsL3, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho2 : ∀ p ∈ pairsL2, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho1 : ∀ p ∈ pairsL1, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have s5 : b5 q = b4 q := applyDemuxList_outside 5 pairsL5 b4 q ho5
    have s4 : b4 q = b3 q := applyDemuxList_outside 4 pairsL4 b3 q ho4
    have s3 : b3 q = b2 q := applyDemuxList_outside 3 pairsL3 b2 q ho3
    have s2 : b2 q = b1 q := applyDemuxList_outside 2 pairsL2 b1 q ho2
    have s1 : b1 q = b0 q := applyDemuxList_outside 1 pairsL1 b0 q ho1
    rw [s5, s4, s3, s2, s1, hout0 q (by omega)]

private theorem run_undemuxS (s : State) (m : List Bool)
    (hs_valid : (s.basis 0 && s.basis 1 && s.basis 2 && s.basis 3 && !s.basis 4) = false)
    (hf : ∀ k < 30, s.basis (fW k) = wantF s.basis k) :
    let res := ECDSAAdd.run undemuxS m s
    res.phase = s.phase ∧
    (∀ k < 30, res.basis (fW k) = false) ∧
    (∀ q : Nat, (q < 156 ∨ 186 ≤ q) → res.basis q = s.basis q) := by
  have hag0 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      s.basis q = um0 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q := by
    intro q hq
    dsimp only [um0, initWant6]
    rcases hq with h6 | hhi
    · rw [if_pos h6]; interval_cases q <;> rfl
    · rw [if_neg (by omega), if_pos hhi]
      have hk : q - 156 < 30 := by omega
      have heq : fW (q - 156) = q := by unfold fW; omega
      have hfk := hf (q - 156) hk
      rw [heq] at hfk
      rw [hfk]; unfold wantF wantM basis6; rfl
  set u1 := applyUndemuxList pairsL5 s.basis
  set u2 := applyUndemuxList pairsL4 u1
  set u3 := applyUndemuxList pairsL3 u2
  set u4 := applyUndemuxList pairsL2 u3
  set u5 := applyUndemuxList pairsL1 u4
  have hag1 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      u1 q = um1 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    undemux_congr pairsL5 (by decide) s.basis _ hag0
  have hag2 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      u2 q = um2 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    undemux_congr pairsL4 (by decide) u1 _ hag1
  have hag3 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      u3 q = um3 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    undemux_congr pairsL3 (by decide) u2 _ hag2
  have hag4 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      u4 q = um4 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    undemux_congr pairsL2 (by decide) u3 _ hag3
  have hag5 : ∀ q : Nat, (q < 6 ∨ (156 ≤ q ∧ q < 186)) →
      u5 q = um5 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) q :=
    undemux_congr pairsL1 (by decide) u4 _ hag4
  have hmchk := undemuxModel_check (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) hs_valid
  have hl5 : ∀ ms, ECDSAAdd.run (undemuxPairs 5 pairsL5) ms s = ⟨s.phase, u1⟩ := fun ms =>
    run_undemuxPairs 5 pairsL5 (by decide) (by decide) s ms (fun p hp => by
      have hpr : (p.1 < 6 ∨ (156 ≤ p.1 ∧ p.1 < 186)) ∧ (p.2 < 6 ∨ (156 ≤ p.2 ∧ p.2 < 186)) := by revert p hp; decide
      rw [hag0 p.2 hpr.2, hag0 p.1 hpr.1, hag0 5 (Or.inl (by decide))]
      exact hmchk.1 p hp)
  have hl4 : ∀ ms, ECDSAAdd.run (undemuxPairs 4 pairsL4) ms ⟨s.phase, u1⟩ = ⟨s.phase, u2⟩ := fun ms =>
    run_undemuxPairs 4 pairsL4 (by decide) (by decide) _ ms (fun p hp => by
      change u1 p.2 = ((u1 p.1 ^^ u1 p.2) && u1 4)
      have hpr : (p.1 < 6 ∨ (156 ≤ p.1 ∧ p.1 < 186)) ∧ (p.2 < 6 ∨ (156 ≤ p.2 ∧ p.2 < 186)) := by revert p hp; decide
      rw [hag1 p.2 hpr.2, hag1 p.1 hpr.1, hag1 4 (Or.inl (by decide))]
      exact hmchk.2.1 p hp)
  have hl3 : ∀ ms, ECDSAAdd.run (undemuxPairs 3 pairsL3) ms ⟨s.phase, u2⟩ = ⟨s.phase, u3⟩ := fun ms =>
    run_undemuxPairs 3 pairsL3 (by decide) (by decide) _ ms (fun p hp => by
      change u2 p.2 = ((u2 p.1 ^^ u2 p.2) && u2 3)
      have hpr : (p.1 < 6 ∨ (156 ≤ p.1 ∧ p.1 < 186)) ∧ (p.2 < 6 ∨ (156 ≤ p.2 ∧ p.2 < 186)) := by revert p hp; decide
      rw [hag2 p.2 hpr.2, hag2 p.1 hpr.1, hag2 3 (Or.inl (by decide))]
      exact hmchk.2.2.1 p hp)
  have hl2 : ∀ ms, ECDSAAdd.run (undemuxPairs 2 pairsL2) ms ⟨s.phase, u3⟩ = ⟨s.phase, u4⟩ := fun ms =>
    run_undemuxPairs 2 pairsL2 (by decide) (by decide) _ ms (fun p hp => by
      change u3 p.2 = ((u3 p.1 ^^ u3 p.2) && u3 2)
      have hpr : (p.1 < 6 ∨ (156 ≤ p.1 ∧ p.1 < 186)) ∧ (p.2 < 6 ∨ (156 ≤ p.2 ∧ p.2 < 186)) := by revert p hp; decide
      rw [hag3 p.2 hpr.2, hag3 p.1 hpr.1, hag3 2 (Or.inl (by decide))]
      exact hmchk.2.2.2.1 p hp)
  have hl1 : ∀ ms, ECDSAAdd.run (undemuxPairs 1 pairsL1) ms ⟨s.phase, u4⟩ = ⟨s.phase, u5⟩ := fun ms =>
    run_undemuxPairs 1 pairsL1 (by decide) (by decide) _ ms (fun p hp => by
      change u4 p.2 = ((u4 p.1 ^^ u4 p.2) && u4 1)
      have hpr : (p.1 < 6 ∨ (156 ≤ p.1 ∧ p.1 < 186)) ∧ (p.2 < 6 ∨ (156 ≤ p.2 ∧ p.2 < 186)) := by revert p hp; decide
      rw [hag4 p.2 hpr.2, hag4 p.1 hpr.1, hag4 1 (Or.inl (by decide))]
      exact hmchk.2.2.2.2.1 p hp)
  have hcx0 : ∀ ms, ECDSAAdd.run [Instr.CX 0 156] ms ⟨s.phase, u5⟩ = ⟨s.phase, ECDSAAdd.writeBit u5 156 (u5 156 ^^ u5 0)⟩ :=
    fun _ => rfl
  have hrun : ECDSAAdd.run undemuxS m s = ⟨s.phase, ECDSAAdd.writeBit u5 156 (u5 156 ^^ u5 0)⟩ := by
    unfold undemuxS
    simp only [ECDSAAdd.run_append]
    rw [hl5, hl4, hl3, hl2, hl1, hcx0]
  rw [hrun]
  refine ⟨rfl, fun k hk => ?_, fun q hq => ?_⟩
  · change ECDSAAdd.writeBit u5 156 (u5 156 ^^ u5 0) (156 + k) = false
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.add_zero, ECDSAAdd.writeBit, Function.update_self]
      rw [hag5 156 (Or.inr ⟨by decide, by decide⟩), hag5 0 (Or.inl (by decide))]
      have h0 := hmchk.2.2.2.2.2 0 (by decide)
      simpa only [Nat.add_zero, ECDSAAdd.writeBit, Function.update_self] using h0
    · simp only [ECDSAAdd.writeBit, Function.update_of_ne (by omega : 156 + k ≠ 156)]
      rw [hag5 (156 + k) (Or.inr ⟨by omega, by omega⟩)]
      have hk' := hmchk.2.2.2.2.2 k hk
      simpa only [ECDSAAdd.writeBit, Function.update_of_ne (by omega : 156 + k ≠ 156)] using hk'
  · change ECDSAAdd.writeBit u5 156 (u5 156 ^^ u5 0) q = s.basis q
    rw [show ECDSAAdd.writeBit u5 156 (u5 156 ^^ u5 0) q = u5 q by
      simp only [ECDSAAdd.writeBit, Function.update_of_ne (by omega : q ≠ 156)]]
    have ho5 : ∀ p ∈ pairsL5, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho4 : ∀ p ∈ pairsL4, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho3 : ∀ p ∈ pairsL3, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho2 : ∀ p ∈ pairsL2, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have ho1 : ∀ p ∈ pairsL1, q ≠ p.1 ∧ q ≠ p.2 := fun p hp => by
      have hr : 156 ≤ p.1 ∧ p.1 < 186 ∧ 156 ≤ p.2 ∧ p.2 < 186 := by revert p hp; decide
      omega
    have s5 : u5 q = u4 q := applyUndemuxList_outside pairsL1 u4 q ho1
    have s4 : u4 q = u3 q := applyUndemuxList_outside pairsL2 u3 q ho2
    have s3 : u3 q = u2 q := applyUndemuxList_outside pairsL3 u2 q ho3
    have s2 : u2 q = u1 q := applyUndemuxList_outside pairsL4 u1 q ho4
    have s1 : u1 q = s.basis q := applyUndemuxList_outside pairsL5 s.basis q ho5
    rw [s5, s4, s3, s2, s1]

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

private theorem xorMask_congr (cs : List Nat) (b1 b2 : BasisState) (h : ∀ c ∈ cs, b1 c = b2 c) :
    xorMask cs b1 = xorMask cs b2 := by
  have hg : ∀ (acc : Bool) (l : List Nat), (∀ c ∈ l, b1 c = b2 c) →
      l.foldl (fun a c => a ^^ b1 c) acc = l.foldl (fun a c => a ^^ b2 c) acc := by
    intro acc l; induction l generalizing acc with
    | nil => intro _; rfl
    | cons c rest ih =>
      intro hl; simp only [List.foldl_cons, hl c List.mem_cons_self]
      exact ih _ (fun x hx => hl x (List.mem_cons_of_mem c hx))
  exact hg false cs h

attribute [local irreducible] xorMask in
private theorem run_clearS_eq (s : State) (m : List Bool) :
    ECDSAAdd.run clearS m s = ⟨s.phase, fun q =>
      if q = 0 then s.basis 0 ^^ xorMask clear0List s.basis
      else if q = 1 then s.basis 1 ^^ xorMask clear1List s.basis
      else if q = 2 then s.basis 2 ^^ xorMask clear2List s.basis
      else if q = 3 then s.basis 3 ^^ xorMask clear3List s.basis
      else if q = 4 then s.basis 4 ^^ xorMask clear4List s.basis
      else if q = 5 then s.basis 5 ^^ xorMask clear5List s.basis
      else s.basis q⟩ := by
  set c1 := ECDSAAdd.writeBit s.basis 1 (s.basis 1 ^^ xorMask clear1List s.basis)
  have ho1 (q : Nat) (h1 : q ≠ 1) : c1 q = s.basis q := by
    simp [c1, ECDSAAdd.writeBit, Function.update_of_ne h1]
  have hx2 : xorMask clear2List c1 = xorMask clear2List s.basis :=
    xorMask_congr clear2List c1 s.basis (fun c hc => ho1 c (by revert c hc; decide))
  set c2 := ECDSAAdd.writeBit c1 2 (s.basis 2 ^^ xorMask clear2List s.basis)
  have ho2 (q : Nat) (h1 : q ≠ 1) (h2 : q ≠ 2) : c2 q = s.basis q := by
    simp [c2, ECDSAAdd.writeBit, Function.update_of_ne h2, ho1 q h1]
  have hx3 : xorMask clear3List c2 = xorMask clear3List s.basis :=
    xorMask_congr clear3List c2 s.basis (fun c hc => ho2 c (by revert c hc; decide) (by revert c hc; decide))
  set c3 := ECDSAAdd.writeBit c2 3 (s.basis 3 ^^ xorMask clear3List s.basis)
  have ho3 (q : Nat) (h1 : q ≠ 1) (h2 : q ≠ 2) (h3 : q ≠ 3) : c3 q = s.basis q := by
    simp [c3, ECDSAAdd.writeBit, Function.update_of_ne h3, ho2 q h1 h2]
  have hx4 : xorMask clear4List c3 = xorMask clear4List s.basis :=
    xorMask_congr clear4List c3 s.basis (fun c hc =>
      ho3 c (by revert c hc; decide) (by revert c hc; decide) (by revert c hc; decide))
  set c4 := ECDSAAdd.writeBit c3 4 (s.basis 4 ^^ xorMask clear4List s.basis)
  have ho4 (q : Nat) (h1 : q ≠ 1) (h2 : q ≠ 2) (h3 : q ≠ 3) (h4 : q ≠ 4) : c4 q = s.basis q := by
    simp [c4, ECDSAAdd.writeBit, Function.update_of_ne h4, ho3 q h1 h2 h3]
  have hx5 : xorMask clear5List c4 = xorMask clear5List s.basis :=
    xorMask_congr clear5List c4 s.basis (fun c hc =>
      ho4 c (by revert c hc; decide) (by revert c hc; decide) (by revert c hc; decide) (by revert c hc; decide))
  set c5 := ECDSAAdd.writeBit c4 5 (s.basis 5 ^^ xorMask clear5List s.basis)
  have ho5 (q : Nat) (h1 : q ≠ 1) (h2 : q ≠ 2) (h3 : q ≠ 3) (h4 : q ≠ 4) (h5 : q ≠ 5) : c5 q = s.basis q := by
    simp [c5, ECDSAAdd.writeBit, Function.update_of_ne h5, ho4 q h1 h2 h3 h4]
  have hx0 : xorMask clear0List c5 = xorMask clear0List s.basis :=
    xorMask_congr clear0List c5 s.basis (fun c hc =>
      ho5 c (by revert c hc; decide) (by revert c hc; decide) (by revert c hc; decide) (by revert c hc; decide) (by revert c hc; decide))
  set c0 := ECDSAAdd.writeBit c5 0 (s.basis 0 ^^ xorMask clear0List s.basis)
  have hrun1 : ∀ ms, ECDSAAdd.run (cxList 1 clear1List) ms s = ⟨s.phase, c1⟩ :=
    fun ms => run_cxList 1 clear1List (by decide) s ms
  have hrun2 : ∀ ms, ECDSAAdd.run (cxList 2 clear2List) ms ⟨s.phase, c1⟩ = ⟨s.phase, c2⟩ := fun ms => by
    rw [run_cxList 2 clear2List (by decide)]; dsimp only [c2]; rw [ho1 2 (by decide), hx2]
  have hrun3 : ∀ ms, ECDSAAdd.run (cxList 3 clear3List) ms ⟨s.phase, c2⟩ = ⟨s.phase, c3⟩ := fun ms => by
    rw [run_cxList 3 clear3List (by decide)]; dsimp only [c3]; rw [ho2 3 (by decide) (by decide), hx3]
  have hrun4 : ∀ ms, ECDSAAdd.run (cxList 4 clear4List) ms ⟨s.phase, c3⟩ = ⟨s.phase, c4⟩ := fun ms => by
    rw [run_cxList 4 clear4List (by decide)]; dsimp only [c4]; rw [ho3 4 (by decide) (by decide) (by decide), hx4]
  have hrun5 : ∀ ms, ECDSAAdd.run (cxList 5 clear5List) ms ⟨s.phase, c4⟩ = ⟨s.phase, c5⟩ := fun ms => by
    rw [run_cxList 5 clear5List (by decide)]; dsimp only [c5]; rw [ho4 5 (by decide) (by decide) (by decide) (by decide), hx5]
  have hrun0 : ∀ ms, ECDSAAdd.run (cxList 0 clear0List) ms ⟨s.phase, c5⟩ = ⟨s.phase, c0⟩ := fun ms => by
    rw [run_cxList 0 clear0List (by decide)]; dsimp only [c0]; rw [ho5 0 (by decide) (by decide) (by decide) (by decide) (by decide), hx0]
  unfold clearS
  simp only [ECDSAAdd.run_append]
  rw [hrun1, hrun2, hrun3, hrun4, hrun5, hrun0]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  dsimp only
  by_cases h0 : q = 0
  · subst h0; simp [c0, ECDSAAdd.writeBit]
  · have e0 : c0 q = c5 q := by simp [c0, ECDSAAdd.writeBit, Function.update_of_ne h0]
    rw [e0]; simp only [h0, ↓reduceIte]
    by_cases h1 : q = 1
    · subst h1; simp [c5, c4, c3, c2, c1, ECDSAAdd.writeBit]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q = 2
      · subst h2; simp [c5, c4, c3, c2, ECDSAAdd.writeBit]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q = 3
        · subst h3; simp [c5, c4, c3, ECDSAAdd.writeBit]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q = 4
          · subst h4; simp [c5, c4, ECDSAAdd.writeBit]
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q = 5
            · subst h5; simp [c5, ECDSAAdd.writeBit]
            · simp [h5, ho5 q h1 h2 h3 h4 h5]

private theorem run_clearS_invol (s : State) (m1 m2 : List Bool) :
    ECDSAAdd.run clearS m2 (ECDSAAdd.run clearS m1 s) = s := by
  let b1 : BasisState := fun q =>
    if q = 0 then s.basis 0 ^^ xorMask clear0List s.basis
    else if q = 1 then s.basis 1 ^^ xorMask clear1List s.basis
    else if q = 2 then s.basis 2 ^^ xorMask clear2List s.basis
    else if q = 3 then s.basis 3 ^^ xorMask clear3List s.basis
    else if q = 4 then s.basis 4 ^^ xorMask clear4List s.basis
    else if q = 5 then s.basis 5 ^^ xorMask clear5List s.basis
    else s.basis q
  have hxm (cs : List Nat) (h : ∀ c ∈ cs, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 4 ∧ c ≠ 5) :
      xorMask cs b1 = xorMask cs s.basis :=
    xorMask_congr cs b1 s.basis (fun c hc => by
      have h0 := h c hc; simp [b1, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2])
  have hcancel : ∀ x y : Bool, ((x ^^ y) ^^ y) = x := fun x y => by cases x <;> cases y <;> rfl
  rw [run_clearS_eq, run_clearS_eq]
  apply ECDSAAdd.State.extensionality; · rfl
  funext q
  change (if q = 0 then b1 0 ^^ xorMask clear0List b1
    else if q = 1 then b1 1 ^^ xorMask clear1List b1
    else if q = 2 then b1 2 ^^ xorMask clear2List b1
    else if q = 3 then b1 3 ^^ xorMask clear3List b1
    else if q = 4 then b1 4 ^^ xorMask clear4List b1
    else if q = 5 then b1 5 ^^ xorMask clear5List b1
    else b1 q) = s.basis q
  by_cases h0 : q = 0
  · subst h0; simp only [↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, ↓reduceIte]; exact hcancel _ _
  · by_cases h1 : q = 1
    · subst h1; simp only [h0, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h0, ↓reduceIte]; exact hcancel _ _
    · by_cases h2 : q = 2
      · subst h2; simp only [h0, h1, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h0, h1, ↓reduceIte]; exact hcancel _ _
      · by_cases h3 : q = 3
        · subst h3; simp only [h0, h1, h2, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h0, h1, h2, ↓reduceIte]; exact hcancel _ _
        · by_cases h4 : q = 4
          · subst h4; simp only [h0, h1, h2, h3, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h0, h1, h2, h3, ↓reduceIte]; exact hcancel _ _
          · by_cases h5 : q = 5
            · subst h5; simp only [h0, h1, h2, h3, h4, ↓reduceIte]; rw [hxm _ (by decide)]; simp only [b1, h0, h1, h2, h3, h4, ↓reduceIte]; exact hcancel _ _
            · simp [h0, h1, h2, h3, h4, h5, b1]

private theorem clearModel_check :
    ∀ b0 b1 b2 b3 b4 b5 : Bool,
      (b0 && b1 && b2 && b3 && !b4) = false →
      let w := initWant6 b0 b1 b2 b3 b4 b5
      (w 0 ^^ xorMask clear0List w) = false ∧
      (b0 = false →
        (w 1 ^^ xorMask clear1List w) = w 1 ∧
        (w 2 ^^ xorMask clear2List w) = w 2 ∧
        (w 3 ^^ xorMask clear3List w) = w 3 ∧
        (w 4 ^^ xorMask clear4List w) = w 4 ∧
        (w 5 ^^ xorMask clear5List w) = w 5) ∧
      (b0 = true →
        (w 1 ^^ xorMask clear1List w) = false ∧
        (w 2 ^^ xorMask clear2List w) = false ∧
        (w 3 ^^ xorMask clear3List w) = false ∧
        (w 4 ^^ xorMask clear4List w) = false ∧
        (w 5 ^^ xorMask clear5List w) = false) := by
  decide +kernel

private theorem run_clearS_spec (s : State) (m : List Bool)
    (hs_valid : (s.basis 0 && s.basis 1 && s.basis 2 && s.basis 3 && !s.basis 4) = false)
    (hf : ∀ k < 30, s.basis (fW k) = wantF s.basis k) :
    let res := ECDSAAdd.run clearS m s
    res.phase = s.phase ∧
    res.basis 0 = false ∧
    (∀ k < 30, res.basis (fW k) = s.basis (fW k)) ∧
    (∀ q : Nat, q ≥ 6 → res.basis q = s.basis q) ∧
    (s.basis 0 = false → ∀ q : Nat, res.basis q = s.basis q) ∧
    (s.basis 0 = true → res.basis 1 = false ∧ res.basis 2 = false ∧ res.basis 3 = false ∧ res.basis 4 = false ∧ res.basis 5 = false) := by
  let w := initWant6 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5)
  have hxm_w (cs : List Nat) (hcs : ∀ c ∈ cs, 156 ≤ c ∧ c < 186) : xorMask cs s.basis = xorMask cs w :=
    xorMask_congr cs s.basis w (fun c hc => by
      have hr := hcs c hc
      dsimp only [w, initWant6]
      rw [if_neg (by omega), if_pos hr]
      have hk : c - 156 < 30 := by omega
      have heq : fW (c - 156) = c := by unfold fW; omega
      have hfk := hf (c - 156) hk
      rw [heq] at hfk
      rw [hfk]; unfold wantF wantM basis6; rfl)
  have hc0 := hxm_w clear0List (by decide)
  have hc1 := hxm_w clear1List (by decide)
  have hc2 := hxm_w clear2List (by decide)
  have hc3 := hxm_w clear3List (by decide)
  have hc4 := hxm_w clear4List (by decide)
  have hc5 := hxm_w clear5List (by decide)
  have hm := clearModel_check (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4) (s.basis 5) hs_valid
  dsimp only at hm ⊢
  rw [run_clearS_eq]
  have hw_low : w 0 = s.basis 0 ∧ w 1 = s.basis 1 ∧ w 2 = s.basis 2 ∧ w 3 = s.basis 3 ∧ w 4 = s.basis 4 ∧ w 5 = s.basis 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, ?_, fun k hk => by dsimp only [fW]; simp [show 156 + k ≠ 0 by omega, show 156 + k ≠ 1 by omega, show 156 + k ≠ 2 by omega, show 156 + k ≠ 3 by omega, show 156 + k ≠ 4 by omega, show 156 + k ≠ 5 by omega],
    fun q hq => by simp [show q ≠ 0 by omega, show q ≠ 1 by omega, show q ≠ 2 by omega, show q ≠ 3 by omega, show q ≠ 4 by omega, show q ≠ 5 by omega],
    ?_, ?_⟩
  · dsimp only; simp only [↓reduceIte, hc0, ← hw_low.1]; exact hm.1
  · intro hb0 q
    have hm0 := hm.2.1 hb0
    by_cases q0 : q = 0
    · subst q0; dsimp only; rw [if_pos rfl, hc0]; conv_lhs => rw [← hw_low.1]
      exact hm.1.trans hb0.symm
    · by_cases q1 : q = 1
      · subst q1; dsimp only; simp only [q0, ↓reduceIte, hc1, ← hw_low.2.1]; exact hm0.1
      · by_cases q2 : q = 2
        · subst q2; dsimp only; simp only [q0, q1, ↓reduceIte, hc2, ← hw_low.2.2.1]; exact hm0.2.1
        · by_cases q3 : q = 3
          · subst q3; dsimp only; simp only [q0, q1, q2, ↓reduceIte, hc3, ← hw_low.2.2.2.1]; exact hm0.2.2.1
          · by_cases q4 : q = 4
            · subst q4; dsimp only; simp only [q0, q1, q2, q3, ↓reduceIte, hc4, ← hw_low.2.2.2.2.1]; exact hm0.2.2.2.1
            · by_cases q5 : q = 5
              · subst q5; dsimp only; simp only [q0, q1, q2, q3, q4, ↓reduceIte, hc5, ← hw_low.2.2.2.2.2]; exact hm0.2.2.2.2
              · simp [q0, q1, q2, q3, q4, q5]
  · intro hb0
    have hm1 := hm.2.2 hb0
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, hc1, ← hw_low.2.1]; exact hm1.1
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hc2, ← hw_low.2.2.1]; exact hm1.2.1
    · simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, hc3, ← hw_low.2.2.2.1]; exact hm1.2.2.1
    · simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte, hc4, ← hw_low.2.2.2.2.1]; exact hm1.2.2.2.1
    · simp only [show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, ↓reduceIte, hc5, ← hw_low.2.2.2.2.2]; exact hm1.2.2.2.2

private theorem run_swapGroup_false (k : Nat) (hk : k < 30) (s : State) (m : List Bool)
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
  constructor
  · unfold swapGroup; simp only [ECDSAAdd.run_append]
    rw [hfr (hW k 0) 1 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 1) 2 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 2) 3 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 3) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 4) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hcxs _ _ hfk]
  · unfold unswapGroup; simp only [ECDSAAdd.run_append]
    rw [hcxs _ _ hfk,
        hfr (hW k 4) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 3) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 2) 3 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 1) 2 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk,
        hfr (hW k 0) 1 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) _ _ hfk]

private theorem run_swapGroup_roundtrip (k : Nat) (hk : k < 30) (s : State) (m1 m2 : List Bool) :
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
  unfold swapGroup unswapGroup
  simp only [ECDSAAdd.run_append]
  rw [hcxs_inv,
      hfr_inv (hW k 4) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 3) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 2) 3 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 1) 2 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega),
      hfr_inv (hW k 0) 1 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega)]

private theorem run_swapGroup_true_u8 (k : Nat) (hk : k < 30) (s : State) (m : List Bool)
    (hfk : s.basis (fW k) = true)
    (hz : s.basis 1 = false ∧ s.basis 2 = false ∧ s.basis 3 = false ∧ s.basis 4 = false ∧ s.basis 5 = false) :
    let res := ECDSAAdd.run (swapGroup k) m s
    res.phase = s.phase ∧
    res.basis 0 = s.basis 0 ∧
    (res.basis (hW k 0) && res.basis (hW k 1) && res.basis (hW k 2) && res.basis (hW k 3) && !res.basis (hW k 4)) = true ∧
    (∀ q : Nat, q ≠ 1 → q ≠ 2 → q ≠ 3 → q ≠ 4 → q ≠ 5 →
      (q < 6 + 5 * k ∨ 6 + 5 * k + 5 ≤ q) → res.basis q = s.basis q) := by
  have hfr (a b : Nat) (hca : fW k ≠ a) (hcb : fW k ≠ b) (hab : a ≠ b) (st : State) (ms : List Bool)
      (h1 : st.basis (fW k) = true) :
      ECDSAAdd.run (fredkin (fW k) a b) ms st =
        ⟨st.phase, fun q => if q = a then st.basis b else if q = b then st.basis a else st.basis q⟩ := by
    rw [run_fredkin (fW k) a b hca hcb hab st ms, h1]; rfl
  have hchain : ∀ (m0 m1 m2 m3 m4 m5 : List Bool),
      let s1 := ECDSAAdd.run (fredkin (fW k) (hW k 0) 1) m0 s
      let s2 := ECDSAAdd.run (fredkin (fW k) (hW k 1) 2) m1 s1
      let s3 := ECDSAAdd.run (fredkin (fW k) (hW k 2) 3) m2 s2
      let s4 := ECDSAAdd.run (fredkin (fW k) (hW k 3) 4) m3 s3
      let s5 := ECDSAAdd.run (fredkin (fW k) (hW k 4) 5) m4 s4
      let res := ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m5 s5
      res.phase = s.phase ∧
      res.basis 0 = s.basis 0 ∧
      (res.basis (hW k 0) && res.basis (hW k 1) && res.basis (hW k 2) && res.basis (hW k 3) && !res.basis (hW k 4)) = true ∧
      (∀ q : Nat, q ≠ 1 → q ≠ 2 → q ≠ 3 → q ≠ 4 → q ≠ 5 →
        (q < 6 + 5 * k ∨ 6 + 5 * k + 5 ≤ q) → res.basis q = s.basis q) := by
    intro m0 m1 m2 m3 m4 m5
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
    set s3 := ECDSAAdd.run (fredkin (fW k) (hW k 2) 3) m2 s2
    have hs3 := hfr_step (hW k 2) 3 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s2 m2 hfk2
    have hfk3 : s3.basis (fW k) = true := (hs3.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk2
    set s4 := ECDSAAdd.run (fredkin (fW k) (hW k 3) 4) m3 s3
    have hs4 := hfr_step (hW k 3) 4 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s3 m3 hfk3
    have hfk4 : s4.basis (fW k) = true := (hs4.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk3
    set s5 := ECDSAAdd.run (fredkin (fW k) (hW k 4) 5) m4 s4
    have hs5 := hfr_step (hW k 4) 5 (by unfold fW hW; omega) (by unfold fW; omega) (by unfold hW; omega) s4 m4 hfk4
    have hs5_fk : s5.basis (fW k) = true := (hs5.2.2.2 (fW k) (by unfold fW hW; omega) (by unfold fW; omega)).trans hfk4
    have hs5_ph : s5.phase = s.phase := hs5.1.trans (hs4.1.trans (hs3.1.trans (hs2.1.trans hs1.1)))
    have hs5_out (q : Nat) (h1 : q ≠ 1) (h2 : q ≠ 2) (h3 : q ≠ 3) (h4 : q ≠ 4) (h5 : q ≠ 5)
        (hnot : q < 6 + 5 * k ∨ 6 + 5 * k + 5 ≤ q) : s5.basis q = s.basis q := by
      rw [hs5.2.2.2 q (by unfold hW; omega) h5, hs4.2.2.2 q (by unfold hW; omega) h4,
          hs3.2.2.2 q (by unfold hW; omega) h3, hs2.2.2.2 q (by unfold hW; omega) h2,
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
            hs2.2.2.2 3 (by unfold hW; omega) (by decide), hs1.2.2.2 3 (by unfold hW; omega) (by decide), hz.2.2.1]
      · rw [hs5.2.2.2 (hW k 3) (by unfold hW; omega) (by unfold hW; omega), hs4.2.1,
            hs3.2.2.2 4 (by unfold hW; omega) (by decide), hs2.2.2.2 4 (by unfold hW; omega) (by decide),
            hs1.2.2.2 4 (by unfold hW; omega) (by decide), hz.2.2.2.1]
      · rw [hs5.2.1, hs4.2.2.2 5 (by unfold hW; omega) (by decide), hs3.2.2.2 5 (by unfold hW; omega) (by decide),
            hs2.2.2.2 5 (by unfold hW; omega) (by decide), hs1.2.2.2 5 (by unfold hW; omega) (by decide), hz.2.2.2.2]
    refine ⟨hs5_ph, ?_, ?_, ?_⟩
    · simp only [ECDSAAdd.run, ECDSAAdd.writeBit,
        Function.update_of_ne (by unfold hW; omega : (0 : Nat) ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : (0 : Nat) ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : (0 : Nat) ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : (0 : Nat) ≠ hW k 3)]
      exact hs5_out 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    · change ((ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m5 s5).basis (hW k 0) &&
        (ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m5 s5).basis (hW k 1) &&
        (ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m5 s5).basis (hW k 2) &&
        (ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m5 s5).basis (hW k 3) &&
        !(ECDSAAdd.run [Instr.CX (fW k) (hW k 0), Instr.CX (fW k) (hW k 1), Instr.CX (fW k) (hW k 2), Instr.CX (fW k) (hW k 3)] m5 s5).basis (hW k 4)) = true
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
        hs5_fk, hs5_h.1, hs5_h.2.1, hs5_h.2.2.1, hs5_h.2.2.2.1, hs5_h.2.2.2.2]
      rfl
    · intro q h1 h2 h3 h4 h5 hnot
      simp only [ECDSAAdd.run, ECDSAAdd.writeBit,
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 0),
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 1),
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 2),
        Function.update_of_ne (by unfold hW; omega : q ≠ hW k 3)]
      exact hs5_out q h1 h2 h3 h4 h5 hnot
  unfold swapGroup
  simp only [ECDSAAdd.run_append]
  exact hchain _ _ _ _ _ _

private theorem run_swapAll_roundtrip (s : State) (m1 m2 : List Bool) :
    ECDSAAdd.run unswapAll m2 (ECDSAAdd.run swapAll m1 s) = s := by
  have hgen : ∀ (ks : List Nat), (∀ k ∈ ks, k < 30) → ∀ (st : State) (ma mb : List Bool),
      ECDSAAdd.run (ks.reverse.flatMap unswapGroup) mb (ECDSAAdd.run (ks.flatMap swapGroup) ma st) = st := by
    intro ks hks
    induction ks with
    | nil => intro st ma mb; rfl
    | cons k rest ih =>
      intro st ma mb
      simp only [List.flatMap_cons, List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ECDSAAdd.run_append]
      set n1 := ECDSAAdd.measurementCount (swapGroup k)
      set n2 := ECDSAAdd.measurementCount (rest.reverse.flatMap unswapGroup)
      rw [ih (fun x hx => hks x (List.mem_cons_of_mem _ hx))
        (ECDSAAdd.run (swapGroup k) (ma.take n1) st) (ma.drop n1) (mb.take n2)]
      exact run_swapGroup_roundtrip k (hks k List.mem_cons_self) st (ma.take n1) (mb.drop n2)
  rw [show unswapAll = (List.range 30).reverse.flatMap unswapGroup from rfl,
      show swapAll = (List.range 30).flatMap swapGroup from rfl]
  exact hgen (List.range 30) (fun k hk => List.mem_range.mp hk) s m1 m2

private theorem run_swapAll_spec (s : State) (m : List Bool)
    (huniq : ∀ k₁ < 30, ∀ k₂ < 30, s.basis (fW k₁) = true → s.basis (fW k₂) = true → k₁ = k₂)
    (hnu : ∀ k < 30, (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4)) = false)
    (hz : (∃ k < 30, s.basis (fW k) = true) →
      s.basis 1 = false ∧ s.basis 2 = false ∧ s.basis 3 = false ∧ s.basis 4 = false ∧ s.basis 5 = false) :
    let res := ECDSAAdd.run swapAll m s
    res.phase = s.phase ∧
    res.basis 0 = s.basis 0 ∧
    (∀ k < 30, res.basis (fW k) = s.basis (fW k)) ∧
    (∀ w : Nat, 186 ≤ w → w < 189 → res.basis w = s.basis w) ∧
    (∀ k < 30, (res.basis (hW k 0) && res.basis (hW k 1) && res.basis (hW k 2) && res.basis (hW k 3) && !res.basis (hW k 4)) = res.basis (fW k)) := by
  have hnoop : ∀ (ks : List Nat) (st : State) (ms : List Bool),
      (∀ k ∈ ks, k < 30 ∧ st.basis (fW k) = false) → ECDSAAdd.run (ks.flatMap swapGroup) ms st = st := by
    intro ks
    induction ks with
    | nil => intro st ms _; rfl
    | cons k rest ih =>
      intro st ms h
      simp only [List.flatMap_cons, ECDSAAdd.run_append]
      have h1 := h k List.mem_cons_self
      rw [(run_swapGroup_false k h1.1 st _ h1.2).1]
      exact ih st _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
  by_cases hex : ∃ k < 30, s.basis (fW k) = true
  · obtain ⟨k0, hk0, hfk0⟩ := hex
    have hsplit : List.range 30 = List.range k0 ++ [k0] ++ List.range' (k0 + 1) (29 - k0) := by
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
    have hs1_fk (k : Nat) (hk : k < 30) : s1.basis (fW k) = s.basis (fW k) :=
      hmid.2.2.2 (fW k) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega) (by unfold fW; omega)
    have hpost_eq : ∀ ms, ECDSAAdd.run ((List.range' (k0 + 1) (29 - k0)).flatMap swapGroup) ms s1 = s1 := fun ms =>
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
      fun w hw1 hw2 => hmid.2.2.2 w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      fun k hk => ?_⟩
    rw [hs1_fk k hk]
    by_cases heq : k = k0
    · subst heq; rw [hfk0]; exact hmid.2.2.1
    · have hkf : s.basis (fW k) = false := Bool.eq_false_iff.mpr (fun ht => heq (huniq k hk k0 hk0 ht hfk0))
      rw [hkf]
      have hsame (j : Nat) (hj : j < 5) : s1.basis (hW k j) = s.basis (hW k j) :=
        hmid.2.2.2 (hW k j) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega) (by unfold hW; omega)
      rw [hsame 0 (by decide), hsame 1 (by decide), hsame 2 (by decide), hsame 3 (by decide), hsame 4 (by decide)]
      exact hnu k hk
  · have hall_f : ∀ k < 30, s.basis (fW k) = false := fun k hk =>
      Bool.eq_false_iff.mpr (fun ht => hex ⟨k, hk, ht⟩)
    have hrun : ECDSAAdd.run swapAll m s = s :=
      hnoop (List.range 30) s m (fun k hk => ⟨List.mem_range.mp hk, hall_f k (List.mem_range.mp hk)⟩)
    rw [hrun]
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun k hk => by rw [hall_f k hk, hnu k hk]⟩

private theorem run_uncomputeFk (k : Nat) (hk : k < 30) (s : State) (m : List Bool)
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

private theorem run_computeFk (k : Nat) (hk : k < 30) (s : State) (m : List Bool)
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
    (hf : ∀ k < 30, s.basis (fW k) = (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4))) :
    ECDSAAdd.run uncomputeFAll m s = ⟨s.phase, fun (q : Nat) => if 156 ≤ q ∧ q < 186 then false else s.basis q⟩ := by
  have hgen : ∀ n ≤ 30, ∀ (ms : List Bool),
      ECDSAAdd.run ((List.range n).flatMap uncomputeFk) ms s =
        ⟨s.phase, fun (q : Nat) => if 156 ≤ q ∧ q < 156 + n then false else s.basis q⟩ := by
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
      by_cases hqn : q = 156 + n
      · subst hqn; simp [Function.update_self]
      · rw [Function.update_of_ne hqn]
        by_cases h1 : 156 ≤ q ∧ q < 156 + n
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  rw [show uncomputeFAll = (List.range 30).flatMap uncomputeFk from rfl]
  exact hgen 30 (le_refl 30) m

private theorem run_computeFAll (s : State) (m : List Bool)
    (ht0 : s.basis t0W = false) (ht1 : s.basis t1W = false) (ht2 : s.basis t2W = false)
    (hf : ∀ k < 30, s.basis (fW k) = false) :
    ECDSAAdd.run computeFAll m s =
      ⟨s.phase, fun (q : Nat) =>
        if 156 ≤ q ∧ q < 186 then
          let k := q - 156
          (s.basis (hW k 0) && s.basis (hW k 1) && s.basis (hW k 2) && s.basis (hW k 3) && !s.basis (hW k 4))
        else s.basis q⟩ := by
  have hgen : ∀ n ≤ 30, ∀ (ms : List Bool),
      ECDSAAdd.run ((List.range n).flatMap computeFk) ms s =
        ⟨s.phase, fun (q : Nat) =>
          if 156 ≤ q ∧ q < 156 + n then
            let k := q - 156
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
      by_cases hqn : q = 156 + n
      · subst hqn
        simp only [Function.update_self, Nat.add_sub_cancel_left,
          if_neg (by unfold hW; omega : ¬(156 ≤ hW n 0 ∧ hW n 0 < 156 + n)),
          if_neg (by unfold hW; omega : ¬(156 ≤ hW n 1 ∧ hW n 1 < 156 + n)),
          if_neg (by unfold hW; omega : ¬(156 ≤ hW n 2 ∧ hW n 2 < 156 + n)),
          if_neg (by unfold hW; omega : ¬(156 ≤ hW n 3 ∧ hW n 3 < 156 + n)),
          if_neg (by unfold hW; omega : ¬(156 ≤ hW n 4 ∧ hW n 4 < 156 + n)),
          if_pos (show 156 ≤ 156 + n ∧ 156 + n < 156 + (n + 1) by omega)]
      · rw [Function.update_of_ne hqn]
        by_cases h1 : 156 ≤ q ∧ q < 156 + n
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
  rw [show computeFAll = (List.range 30).flatMap computeFk from rfl]
  exact hgen 30 (le_refl 30) m

theorem groupSuperPack_correct (s : State) (m : List Bool) (hv : ValidInput s.basis) :
    let res := ECDSAAdd.run groupSuperPack m s
    res.phase = s.phase ∧
    res.basis 0 = false ∧
    (∀ w : Nat, 156 ≤ w → w < 189 → res.basis w = false) ∧
    (∀ q : Nat, 189 ≤ q → res.basis q = s.basis q) ∧
    (∀ mU, ECDSAAdd.run groupSuperUnpack mU res = s) := by
  have hres_out : ∀ q : Nat, 189 ≤ q → (ECDSAAdd.run groupSuperPack m s).basis q = s.basis q := fun q hq =>
    ECDSAAdd.run_preserves_outside groupSuperPack m s q (fun hm => by have := Finset.mem_range.mp (support.1 hm); omega)
  have hchain : ∀ (m1 m2 m3 m4 : List Bool),
      let s1 := ECDSAAdd.run demuxS m1 s
      let s2 := ECDSAAdd.run clearS m2 s1
      let s3 := ECDSAAdd.run swapAll m3 s2
      let res := ECDSAAdd.run uncomputeFAll m4 s3
      res.phase = s.phase ∧
      res.basis 0 = false ∧
      (∀ w : Nat, 156 ≤ w → w < 189 → res.basis w = false) ∧
      (∀ mU, ECDSAAdd.run groupSuperUnpack mU res = s) := by
    intro m1 m2 m3 m4
    set s1 := ECDSAAdd.run demuxS m1 s
    have h1 := run_demuxS s m1 hv.1 (fun k hk => hv.2.2 (fW k) (by unfold fW; omega) (by unfold fW; omega))
    set s2 := ECDSAAdd.run clearS m2 s1
    have hs1_lt156 (q : Nat) (hq : q < 156) : s1.basis q = s.basis q := h1.2.2 q (Or.inl hq)
    have hs1_t (q : Nat) (hq1 : 186 ≤ q) (hq2 : q < 189) : s1.basis q = false :=
      (h1.2.2 q (Or.inr hq1)).trans (hv.2.2 q (by omega) hq2)
    have hs1_valid : (s1.basis 0 && s1.basis 1 && s1.basis 2 && s1.basis 3 && !s1.basis 4) = false := by
      rw [hs1_lt156 0 (by decide), hs1_lt156 1 (by decide), hs1_lt156 2 (by decide),
          hs1_lt156 3 (by decide), hs1_lt156 4 (by decide)]
      exact hv.1
    have hs1_wantF (k : Nat) (hk : k < 30) : s1.basis (fW k) = wantF s1.basis k := by
      rw [h1.2.1 k hk]
      unfold wantF wantM
      rw [hs1_lt156 0 (by decide), hs1_lt156 1 (by decide), hs1_lt156 2 (by decide),
          hs1_lt156 3 (by decide), hs1_lt156 4 (by decide), hs1_lt156 5 (by decide)]
    have h2 := run_clearS_spec s1 m2 hs1_valid hs1_wantF
    set s3 := ECDSAAdd.run swapAll m3 s2
    have hs2_f (k : Nat) (hk : k < 30) : s2.basis (fW k) = wantF s.basis k :=
      (h2.2.2.1 k hk).trans (h1.2.1 k hk)
    have hs2_h (k j : Nat) (hk : k < 30) (hj : j < 5) : s2.basis (hW k j) = s.basis (hW k j) :=
      (h2.2.2.2.1 (hW k j) (by unfold hW; omega)).trans (hs1_lt156 (hW k j) (by unfold hW; omega))
    have h3 := run_swapAll_spec s2 m3
      (fun k1 hk1 k2 hk2 h1t h2t => wantF_unique s.basis k1 k2 hk1 hk2 (hs2_f k1 hk1 ▸ h1t) (hs2_f k2 hk2 ▸ h2t))
      (fun k hk => by
        rw [hs2_h k 0 hk (by decide), hs2_h k 1 hk (by decide), hs2_h k 2 hk (by decide), hs2_h k 3 hk (by decide), hs2_h k 4 hk (by decide)]
        exact hv.2.1 k hk)
      (fun ⟨k, hk, hkt⟩ => by
        have hb0 : s1.basis 0 = true := by
          rw [hs2_f k hk] at hkt
          have hs0 : s.basis 0 = true := by
            by_contra hnf; have hcf := Bool.eq_false_iff.mpr hnf
            rw [wantF_false_of_b0_false s.basis hcf k] at hkt; cases hkt
          rwa [hs1_lt156 0 (by decide)]
        exact h2.2.2.2.2.2 hb0)
    have hs3_t (w : Nat) (hw1 : 186 ≤ w) (hw2 : w < 189) : s3.basis w = false :=
      (h3.2.2.2.1 w hw1 hw2).trans ((h2.2.2.2.1 w (by omega)).trans (hs1_t w hw1 hw2))
    have h4 := run_uncomputeFAll s3 m4 (hs3_t t0W (by decide) (by decide)) (hs3_t t1W (by decide) (by decide))
      (hs3_t t2W (by decide) (by decide)) (fun k hk => (h3.2.2.2.2 k hk).symm)
    set res := ECDSAAdd.run uncomputeFAll m4 s3
    have hres_eq : res = ⟨s3.phase, fun (q : Nat) => if 156 ≤ q ∧ q < 186 then false else s3.basis q⟩ := h4
    have hph_res : res.phase = s.phase := by
      rw [hres_eq]; exact h3.1.trans (h2.1.trans h1.1)
    have hres_0 : res.basis 0 = false := by
      rw [hres_eq]; dsimp only; rw [if_neg (by omega), h3.2.1, h2.2.1]
    have hres_anc : ∀ w : Nat, 156 ≤ w → w < 189 → res.basis w = false := fun w hw1 hw2 => by
      rw [hres_eq]; dsimp only
      by_cases h186 : w < 186
      · rw [if_pos ⟨hw1, h186⟩]
      · rw [if_neg (by omega)]; exact hs3_t w (by omega) hw2
    refine ⟨hph_res, hres_0, hres_anc, fun mU => ?_⟩
    unfold groupSuperUnpack
    simp only [ECDSAAdd.run_append]
    have hcf_eq_s3 : ∀ ms, ECDSAAdd.run computeFAll ms res = s3 := fun ms => by
      rw [run_computeFAll res ms (hres_anc t0W (by decide) (by decide)) (hres_anc t1W (by decide) (by decide))
        (hres_anc t2W (by decide) (by decide)) (fun k hk => hres_anc (fW k) (by unfold fW; omega) (by unfold fW; omega))]
      apply ECDSAAdd.State.extensionality
      · rw [hres_eq]
      · funext (q : Nat); dsimp only
        by_cases hq : 156 ≤ q ∧ q < 186
        · rw [if_pos hq]
          set k := q - 156
          have hk : k < 30 := by omega
          have hq_eq : q = fW k := by unfold fW; omega
          rw [hres_eq]; dsimp only
          rw [if_neg (by unfold hW; omega), if_neg (by unfold hW; omega), if_neg (by unfold hW; omega),
              if_neg (by unfold hW; omega), if_neg (by unfold hW; omega), h3.2.2.2.2 k hk, ← hq_eq]
        · rw [if_neg hq, hres_eq]; dsimp only; rw [if_neg hq]
    rw [hcf_eq_s3, run_swapAll_roundtrip s2 m3 _, run_clearS_invol s1 m2 _]
    have hu := run_undemuxS s1 (mU.drop (ECDSAAdd.measurementCount (computeFAll ++ unswapAll ++ clearS))) hs1_valid hs1_wantF
    apply ECDSAAdd.State.extensionality
    · exact hu.1.trans h1.1
    · funext (q : Nat)
      by_cases hq : 156 ≤ q ∧ q < 186
      · set k := q - 156
        have hk : k < 30 := by omega
        have hq_eq : q = fW k := by unfold fW; omega
        rw [hq_eq, hu.2.1 k hk, hv.2.2 (fW k) (by unfold fW; omega) (by unfold fW; omega)]
      · rw [hu.2.2 q (by omega), h1.2.2 q (by omega)]
  dsimp only
  set m4 := m.drop (ECDSAAdd.measurementCount (demuxS ++ clearS ++ swapAll))
  set m3 := (m.take (ECDSAAdd.measurementCount (demuxS ++ clearS ++ swapAll))).drop (ECDSAAdd.measurementCount (demuxS ++ clearS))
  set m2 := ((m.take (ECDSAAdd.measurementCount (demuxS ++ clearS ++ swapAll))).take (ECDSAAdd.measurementCount (demuxS ++ clearS))).drop (ECDSAAdd.measurementCount demuxS)
  set m1 := ((m.take (ECDSAAdd.measurementCount (demuxS ++ clearS ++ swapAll))).take (ECDSAAdd.measurementCount (demuxS ++ clearS))).take (ECDSAAdd.measurementCount demuxS)
  have hsp : ECDSAAdd.run groupSuperPack m s =
      ECDSAAdd.run uncomputeFAll m4 (ECDSAAdd.run swapAll m3 (ECDSAAdd.run clearS m2 (ECDSAAdd.run demuxS m1 s))) := by
    unfold groupSuperPack; simp only [ECDSAAdd.run_append, m1, m2, m3, m4]
  have hc := hchain m1 m2 m3 m4
  dsimp only at hc
  rw [← hsp] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hres_out, hc.2.2.2⟩

/-! ### 3. Relocated `superPackAt` / `superUnpackAt` (`f : Fin 189 → Wire`) -/

def label (f : Fin 189 → Wire) (q : Wire) : Wire := if h : q < 189 then f ⟨q, h⟩ else q
def superPackAt (f : Fin 189 → Wire) : Program := ECDSAAdd.renameProgram (label f) groupSuperPack
def superUnpackAt (f : Fin 189 → Wire) : Program := ECDSAAdd.renameProgram (label f) groupSuperUnpack

private theorem label_inj (f : Fin 189 → Wire) (hf : Function.Injective f) :
    ∀ a ∈ Finset.range 189, ∀ b ∈ Finset.range 189, label f a = label f b → a = b := by
  intro a ha b hb e
  have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
  exact congrArg Fin.val (hf (by simpa only [label, dif_pos ha', dif_pos hb'] using e))

private theorem label_image (f : Fin 189 → Wire) :
    (Finset.range 189).image (label f) = Finset.univ.image f := by
  ext q; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, hi⟩, by simpa only [label, dif_pos hi] using e⟩
  · rintro ⟨i, e⟩; exact ⟨i.val, i.isLt, by simpa only [label, dif_pos i.isLt] using e⟩

theorem countsAt (f : Fin 189 → Wire) :
    ECDSAAdd.toffoliCount (superPackAt f) = 269 ∧ ECDSAAdd.measurementCount (superPackAt f) = 120 ∧
    ECDSAAdd.toffoliCount (superUnpackAt f) = 270 ∧ ECDSAAdd.measurementCount (superUnpackAt f) = 119 := by
  simpa only [superPackAt, superUnpackAt, (ECDSAAdd.renameProgram_counts (label f) groupSuperPack).1,
    (ECDSAAdd.renameProgram_counts (label f) groupSuperPack).2, (ECDSAAdd.renameProgram_counts (label f) groupSuperUnpack).1,
    (ECDSAAdd.renameProgram_counts (label f) groupSuperUnpack).2] using counts

theorem slotsAt (f : Fin 189 → Wire) :
    ECDSAAdd.Challenge.gateSlots (superPackAt f) ≤ 1300 ∧ ECDSAAdd.Challenge.gateSlots (superUnpackAt f) ≤ 1300 := by
  simpa only [superPackAt, superUnpackAt, ECDSAAdd.Baselines.rename_gateSlots] using slots

theorem physicalAt (f : Fin 189 → Wire) (hf : Function.Injective f) :
    GatePhysical (superPackAt f) ∧ GatePhysical (superUnpackAt f) :=
  ⟨ECDSAAdd.Arithmetic.gatePhysical_rename_support _ _
    (fun a ha b hb e => label_inj f hf a (support.1 ha) b (support.1 hb) e) physical.1,
   ECDSAAdd.Arithmetic.gatePhysical_rename_support _ _
    (fun a ha b hb e => label_inj f hf a (support.2 ha) b (support.2 hb) e) physical.2⟩

theorem supportAt (f : Fin 189 → Wire) :
    ECDSAAdd.wires (superPackAt f) ⊆ Finset.univ.image f ∧ ECDSAAdd.wires (superUnpackAt f) ⊆ Finset.univ.image f := by
  refine ⟨?_, ?_⟩
  · rw [superPackAt, ECDSAAdd.renameProgram_support, ← label_image]; exact Finset.image_subset_image support.1
  · rw [superUnpackAt, ECDSAAdd.renameProgram_support, ← label_image]; exact Finset.image_subset_image support.2

theorem superPackAt_spec (f : Fin 189 → Wire) (hf : Function.Injective f)
    (s : State) (mP : List Bool)
    (hval : ValidInput (fun q => s.basis (label f q))) :
    let mid := ECDSAAdd.run (superPackAt f) mP s
    mid.phase = s.phase ∧
    mid.basis (f 0) = false ∧
    (∀ i : Fin 189, 156 ≤ i.val → mid.basis (f i) = false) ∧
    (∀ q : Nat, (∀ i : Fin 189, q ≠ f i) → mid.basis q = s.basis q) ∧
    (∀ (s' : State) (mU : List Bool),
      (∀ i : Fin 189, s'.basis (f i) = mid.basis (f i)) →
      let out := ECDSAAdd.run (superUnpackAt f) mU s'
      out.phase = s'.phase ∧
      (∀ i : Fin 189, out.basis (f i) = s.basis (f i)) ∧
      (∀ q : Nat, (∀ i : Fin 189, q ≠ f i) → out.basis q = s'.basis q)) := by
  let t : State := ⟨s.phase, fun q => s.basis (label f q)⟩
  have hloc := groupSuperPack_correct t mP hval
  have hp := ECDSAAdd.run_rename_pool (label f) (Finset.range 189) (label_inj f hf) groupSuperPack support.1 mP t s rfl (fun _ _ => rfl)
  have hbit (i : Fin 189) : (ECDSAAdd.run (superPackAt f) mP s).basis (f i) = (ECDSAAdd.run groupSuperPack mP t).basis i.val := by
    have h1 := hp.2 i.val (Finset.mem_range.mpr i.isLt)
    simpa only [label, dif_pos i.isLt] using h1
  refine ⟨hp.1.trans hloc.1, (hbit 0).trans hloc.2.1,
    fun i hi => (hbit i).trans (hloc.2.2.1 i.val hi i.isLt),
    fun q hq => ECDSAAdd.run_preserves_outside (superPackAt f) mP s q (fun hm => by
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp ((supportAt f).1 hm); exact hq i he.symm),
    fun s' mU hag => ?_⟩
  let t' : State := ⟨s'.phase, (ECDSAAdd.run groupSuperPack mP t).basis⟩
  have hpu := ECDSAAdd.run_rename_pool (label f) (Finset.range 189) (label_inj f hf) groupSuperUnpack support.2 mU t' s' rfl
    (fun q hq => by
      have hqlt : q < 189 := Finset.mem_range.mp hq
      dsimp only [t']; rw [← hbit ⟨q, hqlt⟩]
      simpa only [label, dif_pos hqlt] using (hag ⟨q, hqlt⟩).symm)
  have hloc_rt := hloc.2.2.2.2 mU
  have hph_t : (ECDSAAdd.run groupSuperPack mP t).phase = s.phase := hloc.1
  have hrun_t' : ECDSAAdd.run groupSuperUnpack mU t' = ⟨s'.phase, t.basis⟩ := by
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
    have hs := hshift groupSuperUnpack mU (ECDSAAdd.run groupSuperPack mP t).basis s'.phase (ECDSAAdd.run groupSuperPack mP t).phase
    have hmid_eq : (⟨(ECDSAAdd.run groupSuperPack mP t).phase, (ECDSAAdd.run groupSuperPack mP t).basis⟩ : State) =
        ECDSAAdd.run groupSuperPack mP t := rfl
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
end ShorECDLP.Entrant.GroupSuperCodec
