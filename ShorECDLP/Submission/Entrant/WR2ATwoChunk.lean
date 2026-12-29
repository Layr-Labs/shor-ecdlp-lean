import ShorECDLP.Submission.Entrant.PMFusedWalk

set_option Elab.async false

namespace ShorECDLP.Entrant.PMFusedWalk
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Baselines ECDSAAdd.Frontier
open MappedCompressed ECDSAAdd.Secp256k1 DirectSkywalk
open ShorECDLP.Entrant.YBlinding
open ShorECDLP.Entrant.PMFused
open ShorECDLP.Entrant.PMFusedCells
open ShorECDLP.Entrant.PMFusedDouble
open ShorECDLP.Entrant.PMFusedStep1
open ShorECDLP.Entrant.Env460Walk
noncomputable section

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

/-!
WR 2A Part 2: 2-Chunk `[128, 128]` / `[127, 128]` Windowed Adders (`wChunkedAdd2`, `wChunkedAdd2_255`),
2-Chunk Fused PM Cells (`pmAddHalve2`, `pmDoubleAdd2`), and Zero-T Register Mover (`moveReg`).

- `wChunkedAdd2`: `carry.length = 128`, `256 + ck` Toffolis (`-ck = -26` Tof vs `wChunkedAdd3`!),
  `1 * 2^(256 - ck)` bad mass (half of `wChunkedAdd3`!).
- `wChunkedAdd2_255`: `carry.length = 127`, `256 + ck` Toffolis (`-ck = -26` Tof vs `wChunkedAdd3_255`!),
  `1 * 2^(256 - ck)` bad mass.
- `pmAddHalve2` / `pmDoubleAdd2`: `carry.length = 123` + `6` scalars = `129` ancillas total!
  Toffolis: `256 + ck + 3 + (fw - 2) + fk`.
- `moveReg src dst`: moves a register to a clean target (`0` Toffolis, `0` measurements, `2 * diff` CNOTs).
-/

namespace WR2ATwoChunk
open ECDSAAdd ECDSAAdd.Arithmetic

/-- Zero-T register mover: moves `src` to clean `dst` (skipping identical wires `a = b`,
    requires differing `src` and `dst` wires to be pairwise disjoint and `dst \ src` clean `false`). -/
def moveReg : List Wire → List Wire → Program
  | a :: as, b :: bs =>
      if a = b then moveReg as bs
      else [Instr.CX a b, Instr.CX b a] ++ moveReg as bs
  | _, _ => []

theorem moveReg_counts : ∀ (src dst : List Wire),
    toffoliCount (moveReg src dst) = 0 ∧ measurementCount (moveReg src dst) = 0
  | [], _ => ⟨rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl⟩
  | a :: as, b :: bs => by
    unfold moveReg
    split_ifs
    · exact moveReg_counts as bs
    · have ih := moveReg_counts as bs
      simp only [toffoliCount_append, measurementCount_append, ih.1, ih.2]; exact ⟨rfl, rfl⟩

theorem moveReg_slots : ∀ (src dst : List Wire),
    ECDSAAdd.Challenge.gateSlots (moveReg src dst) ≤ 2 * src.length
  | [], _ => by simp [moveReg, ECDSAAdd.Challenge.gateSlots]
  | _ :: _, [] => by simp [moveReg, ECDSAAdd.Challenge.gateSlots]
  | a :: as, b :: bs => by
    unfold moveReg
    split_ifs
    · have ih := moveReg_slots as bs; simp; omega
    · have ih := moveReg_slots as bs
      simp only [ECDSAAdd.Challenge.gateSlots_append, List.length_cons]
      have h2 : ECDSAAdd.Challenge.gateSlots [Instr.CX a b, Instr.CX b a] = 2 := rfl
      omega

theorem moveReg_wires : ∀ (src dst : List Wire),
    ECDSAAdd.wires (moveReg src dst) ⊆ (src ++ dst).toFinset
  | [], _ => by intro w hw; simp [moveReg, ECDSAAdd.wires] at hw
  | _ :: _, [] => by intro w hw; simp [moveReg, ECDSAAdd.wires] at hw
  | a :: as, b :: bs => by
    unfold moveReg
    split_ifs
    · intro w hw
      have h1 := moveReg_wires as bs hw
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at h1 ⊢
      rcases h1 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · intro w hw
      simp only [ECDSAAdd.wires_append, Finset.mem_union] at hw
      rcases hw with h | h
      · simp [ECDSAAdd.wires, Instr.wires] at h
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
        rcases h with (rfl | rfl) | (rfl | rfl) <;> tauto
      · have h1 := moveReg_wires as bs h
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at h1 ⊢
        rcases h1 with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')

theorem moveReg_physical : ∀ (src dst : List Wire), GatePhysical (moveReg src dst)
  | [], _ => fun _ h => nomatch h
  | _ :: _, [] => fun _ h => nomatch h
  | a :: as, b :: bs => by
    unfold moveReg
    split_ifs with h
    · exact moveReg_physical as bs
    · rw [gatePhysical_append]
      exact ⟨by simp [GatePhysical, RecordedQuantum.PhysicalInstr, ProperGate, h, Ne.symm h], moveReg_physical as bs⟩

/-- Exact semantics of `moveReg src dst`: assuming `src.length = dst.length`, `src.Nodup`, `dst.Nodup`,
    matching wires only appear at the same index (`∀ i j, src[i] = dst[j] → i = j`), and all wires
    in `dst` not in `src` are clean `false`:
    moves `ECDSAAdd.regValue src` to `ECDSAAdd.regValue dst`, cleans `src \ dst` to `false`, and preserves all other wires! -/
theorem moveReg_correct :
    ∀ (src dst : List Wire), src.length = dst.length → src.Nodup → dst.Nodup →
      (∀ a ∈ src, ∀ b ∈ dst, a = b → src.idxOf a = dst.idxOf b) →
      ∀ (s : State) (m : List Bool), (∀ w ∈ dst, w ∉ src → s.basis w = false) →
      let res := run (moveReg src dst) m s
      res.phase = s.phase ∧
      ECDSAAdd.regValue dst res.basis = ECDSAAdd.regValue src s.basis ∧
      (∀ w ∈ src, w ∉ dst → res.basis w = false) ∧
      (∀ q, q ∉ src → q ∉ dst → res.basis q = s.basis q) := by
  intro src
  induction src with
  | nil =>
    intro dst hl _ _ _ s m _
    cases dst with
    | nil => exact ⟨rfl, rfl, (fun _ h _ => nomatch h), (fun _ _ _ => rfl)⟩
    | cons _ _ => simp at hl
  | cons a as ih =>
    intro dst hl hnds hndd hidx s m hcl
    cases dst with
    | nil => simp at hl
    | cons b bs =>
      have ha_not_as : a ∉ as := (List.nodup_cons.mp hnds).1
      have hb_not_bs : b ∉ bs := (List.nodup_cons.mp hndd).1
      have hidx_tail : ∀ x ∈ as, ∀ y ∈ bs, x = y → as.idxOf x = bs.idxOf y := by
        intro x hx y hy hxy
        have h1 := hidx x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy
        have hxa : x ≠ a := fun e => ha_not_as (e ▸ hx)
        have hyb : y ≠ b := fun e => hb_not_bs (e ▸ hy)
        simp only [List.idxOf_cons_ne _ hxa.symm, List.idxOf_cons_ne _ hyb.symm] at h1
        omega
      by_cases hab : a = b
      · subst hab
        have hcl_tail : ∀ w ∈ bs, w ∉ as → s.basis w = false := fun w hw hna =>
          hcl w (List.mem_cons_of_mem _ hw) (fun hm => by
            rcases List.mem_cons.mp hm with rfl | h'
            · exact hb_not_bs hw
            · exact hna h')
        have hrec := ih bs (by simpa using hl) (List.nodup_cons.mp hnds).2 (List.nodup_cons.mp hndd).2 hidx_tail s m hcl_tail
        simp only [moveReg, ↓reduceIte]
        have ha_pres : (run (moveReg as bs) m s).basis a = s.basis a := hrec.2.2.2 a ha_not_as hb_not_bs
        refine ⟨hrec.1, ?_, ?_, ?_⟩
        · have hrv : ∀ (w : Wire) (ws : List Wire) (st : BasisState),
              ECDSAAdd.regValue (w :: ws) st = (st w).toNat + 2 * ECDSAAdd.regValue ws st := fun w ws st => by
            cases h : st w <;> simp [ECDSAAdd.regValue, h]
          rw [hrv, hrv, ha_pres, hrec.2.1]
        · intro w hw hnd
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd List.mem_cons_self hnd
          · exact hrec.2.2.1 w hw' (fun hm => hnd (List.mem_cons_of_mem _ hm))
        · intro q hns hnd
          exact hrec.2.2.2 q (fun hm => hns (List.mem_cons_of_mem _ hm)) (fun hm => hnd (List.mem_cons_of_mem _ hm))
      · -- `a ≠ b`, so `a ∉ bs` and `b ∉ as` (by `hidx`!)
        have ha_not_bs : a ∉ bs := fun hm => by
          have h1 := hidx a List.mem_cons_self a (List.mem_cons_of_mem _ hm) rfl
          simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hab)] at h1; omega
        have hb_not_as : b ∉ as := fun hm => by
          have h1 := hidx b (List.mem_cons_of_mem _ hm) b List.mem_cons_self rfl
          simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hab] at h1; omega
        have hb_clean : s.basis b = false := hcl b List.mem_cons_self (fun hm => by
          rcases List.mem_cons.mp hm with h | h
          · exact hab h.symm
          · exact hb_not_as h)
        -- Step `[CX a b, CX b a]`: moves `s.basis a` into `b` and sets `a := false`!
        have hstep : run [Instr.CX a b, Instr.CX b a] List.nil s =
            ⟨s.phase, writeBit (writeBit s.basis b (s.basis a)) a false⟩ := by
          simp only [run]
          apply congrArg (State.mk s.phase)
          funext q
          by_cases hqa : q = a <;> by_cases hqb : q = b <;> simp_all [writeBit, Function.update, Ne.symm hab]
        simp only [moveReg, if_neg hab, run_append, measurementCount, List.take_zero, List.drop_zero]
        rw [hstep]
        set s1 : State := ⟨s.phase, writeBit (writeBit s.basis b (s.basis a)) a false⟩
        have hs1_out (w : Wire) (hwa : w ≠ a) (hwb : w ≠ b) : s1.basis w = s.basis w := by
          simp [s1, writeBit, hwa, hwb]
        have hcl_tail : ∀ w ∈ bs, w ∉ as → s1.basis w = false := fun w hw hna => by
          have hwa : w ≠ a := fun e => ha_not_bs (e ▸ hw)
          have hwb : w ≠ b := fun e => hb_not_bs (e ▸ hw)
          rw [hs1_out w hwa hwb]
          exact hcl w (List.mem_cons_of_mem _ hw) (fun hm => by
            rcases List.mem_cons.mp hm with rfl | h'
            · exact hwa rfl
            · exact hna h')
        have hrec := ih bs (by simpa using hl) (List.nodup_cons.mp hnds).2 (List.nodup_cons.mp hndd).2 hidx_tail s1 m hcl_tail
        have hras : ECDSAAdd.regValue as s1.basis = ECDSAAdd.regValue as s.basis := by
          apply ECDSAAdd.Arithmetic.regValue_congr; intro w hw
          exact hs1_out w (fun e => ha_not_as (e ▸ hw)) (fun e => hb_not_as (e ▸ hw))
        have hb_res : (run (moveReg as bs) m s1).basis b = s.basis a := by
          rw [hrec.2.2.2 b hb_not_as hb_not_bs]; simp [s1, writeBit, Ne.symm hab]
        have ha_res : (run (moveReg as bs) m s1).basis a = false := by
          rw [hrec.2.2.2 a ha_not_as ha_not_bs]; simp [s1, writeBit]
        refine ⟨hrec.1, ?_, ?_, ?_⟩
        · have hrv : ∀ (w : Wire) (ws : List Wire) (st : BasisState),
              ECDSAAdd.regValue (w :: ws) st = (st w).toNat + 2 * ECDSAAdd.regValue ws st := fun w ws st => by
            cases h : st w <;> simp [ECDSAAdd.regValue, h]
          rw [hrv, hrv, hb_res, hrec.2.1, hras]
        · intro w hw hnd
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ha_res
          · exact hrec.2.2.1 w hw' (fun hm => hnd (List.mem_cons_of_mem _ hm))
        · intro q hns hnd
          have hqa : q ≠ a := fun e => hns (e ▸ List.mem_cons_self)
          have hqb : q ≠ b := fun e => hnd (e ▸ List.mem_cons_self)
          rw [hrec.2.2.2 q (fun hm => hns (List.mem_cons_of_mem _ hm)) (fun hm => hnd (List.mem_cons_of_mem _ hm))]
          exact hs1_out q hqa hqb

/-- 2-chunk `[128, 128]` Gidney ripple adder with top-`ck` windowed boundary carry erase:
    `tgt ++ [ov] ← (src + tgt) mod 2^257`.
    Uses `carry.length = 128` (`carry.take 127` as ripple carries, `carry[126]` as `cin0`, `carry[127]` as `bc0`),
    `256 + ck` Toffolis (`-ck = -26` Tof vs `wChunkedAdd3`!), `254 + ck` measurements (`ck ≤ 80`)! -/
def wChunkedAdd2 (src tgt carry : List Wire) (ov : Wire) (ck : Nat) : Program :=
  let s0 := src.take 128
  let s1 := src.drop 128
  let t0 := tgt.take 128
  let t1 := tgt.drop 128
  let cin0 := carry.getD 126 0
  let bc0 := carry.getD 127 0
  addInPlaceCout0 s0 t0 (carry.take 127) bc0 ++
  addInPlaceCout s1 t1 (carry.take 127) bc0 ov ++
  compareLt none (t0.drop (128 - ck)) (s0.drop (128 - ck)) (carry.take ck) cin0 bc0

/-- Single-boundary goodness predicate for `wChunkedAdd2`: ONLY `1 * 2^(256 - ck)` bad values! -/
def GoodChunkedAdd2 (ck t0 : Nat) : Prop :=
  (t0 % 2 ^ 128) / 2 ^ (128 - ck) < 2 ^ ck - 1

/-- 2-chunk `[127, 128]` Gidney ripple adder on `src.drop 1` / `tgt.drop 1` with initial carry-in
    `sign && src[0]`, using `carry.length = 127` + `cin0` + `ov` (`129` work wires total!).
    Toffoli count: `256 + ck`; measurements: `254 + ck`. -/
def wChunkedAdd2_255 (sign : Wire) (src tgt carry : List Wire) (cin0 ov : Wire) (ck : Nat) : Program :=
  let s := src.drop 1
  let t := tgt.drop 1
  let s0 := s.take 127
  let s1 := s.drop 127
  let t0 := t.take 127
  let t1 := t.drop 127
  let bc0 := carry.getD 126 0
  ([Instr.CCX sign (src.headD 0) cin0] : Program) ++
  addInPlaceCout s0 t0 (carry.take 126) cin0 bc0 ++
  ([Instr.measureX cin0 ([] : List Correction) ([Correction.CZ sign (src.headD 0)])] : Program) ++
  addInPlaceCout s1 t1 (carry.take 126 ++ [cin0]) bc0 ov ++
  compareLt none (t0.drop (127 - ck)) (s0.drop (127 - ck)) (carry.take ck) cin0 bc0

/-- 2-chunk fused pseudo-Mersenne division cell (`carry.length = 123` + `6` scalars = `129` ancillas!).
    Toffoli count: `256 + ck + 3 + (fw - 2) + fk` (`-ck = -26` Tof vs `pmAddHalve`!). -/
def pmAddHalve2 (ck fk fw : Nat) (sign : Wire) (src tgt carry : List Wire)
    (ov par nsP sP minusF plus2F : Wire) : Program :=
  ctrlNotReg sign tgt ++
  wChunkedAdd2 src tgt (carry ++ [par, nsP, sP, minusF, plus2F]) ov ck ++
  [Instr.CX (tgt.headD 0) par, Instr.X sign] ++
  andCompute sign par nsP ++
  [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] ++
  andCompute ov nsP minusF ++
  [Instr.X ov] ++
  andCompute ov sP plus2F ++
  [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par] ++
  pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP ++
  [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] ++
  andUncompute ov sP plus2F ++
  [Instr.X ov] ++
  andUncompute ov nsP minusF ++
  [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] ++
  andUncompute sign par nsP ++
  [Instr.X sign, Instr.CX ov par, Instr.CX sign par] ++
  compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov ++
  ctrlNotReg sign tgt ++
  rotateRight (tgt ++ [par])

/-- 2-chunk fused pseudo-Mersenne multiplication cell (`carry.length = 123` + `6` scalars = `129` ancillas!).
    Toffoli count: `256 + ck + 3 + (fw - 2) + fk` (`-ck = -26` Tof vs `pmDoubleAdd`!). -/
def pmDoubleAdd2 (ck fk fw : Nat) (sign : Wire) (src tgt carry : List Wire)
    (addOut dOut routed minusF plus2F firstC : Wire) : Program :=
  let tmpBit := carry.getLastD 0
  rotateLeft tgt ++
  ctrlNotReg sign (tgt.drop 1) ++
  wChunkedAdd2_255 sign src tgt (carry ++ [routed, minusF, plus2F, firstC]) dOut addOut ck ++
  [Instr.CX (tgt.headD 0) dOut, Instr.CX dOut (tgt.headD 0),
   Instr.CX sign (tgt.headD 0), Instr.CX (src.headD 0) (tgt.headD 0)] ++
  [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++
  andCompute dOut tmpBit routed ++
  [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++
  andCompute routed sign minusF ++
  [Instr.CX routed plus2F, Instr.CX minusF plus2F] ++
  [Instr.CX dOut tmpBit, Instr.CX addOut tmpBit] ++
  andCompute (tgt.headD 0) tmpBit firstC ++
  [Instr.CX addOut tmpBit, Instr.CX dOut tmpBit] ++
  [Instr.CX dOut addOut, Instr.CX minusF addOut] ++
  pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC ++
  [Instr.CX minusF addOut, Instr.CX dOut addOut,
   Instr.CX dOut tmpBit, Instr.CX addOut tmpBit, Instr.CX tmpBit (tgt.headD 0)] ++
  andUncompute (tgt.headD 0) tmpBit firstC ++
  [Instr.CX tmpBit (tgt.headD 0), Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
   Instr.CX minusF plus2F, Instr.CX routed plus2F] ++
  andUncompute routed sign minusF ++
  [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++
  andUncompute dOut tmpBit routed ++
  [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++
  [Instr.CX (tgt.headD 0) dOut, Instr.CX sign dOut, Instr.CX (src.headD 0) dOut, Instr.CX addOut dOut] ++
  compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut ++
  ctrlNotReg sign tgt

end WR2ATwoChunk

/-! ### Counts, slots, physical, wires, and correctness for `wChunkedAdd2` and `wChunkedAdd2_255` -/

namespace WR2ATwoChunk
open ECDSAAdd ECDSAAdd.Arithmetic

private theorem count_take_add_127_le (l : List Wire) (hl : l.length = 128) (u : Wire) :
    (if l.getD 127 0 == u then 1 else 0) + (l.take 127).count u ≤ l.count u := by
  have hsp : l = l.take 127 ++ [l[127]'(by omega)] := by
    have h1 := (List.take_append_drop 127 l).symm
    have hd : (l.drop 127).length = 1 := by simp [hl]
    match h : l.drop 127 with
    | [x] =>
      have hx : l[127]'(by omega) = x := by
        have := @List.getElem_drop _ l 127 0 (by simp [hl])
        simp [h] at this; exact this.symm
      rw [hx]; exact h1.trans (by rw [h])
    | [] => simp [h] at hd
    | _ :: _ :: _ => simp [h] at hd
  have hgd : l.getD 127 0 = l[127]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  conv_rhs => rw [hsp]
  rw [hgd, List.count_append, List.count_cons, List.count_nil]; omega

private theorem count_take_add_126_127_le (l : List Wire) (ck : Nat) (hl : l.length = 128) (hck : ck ≤ 80) (u : Wire) :
    (if l.getD 126 0 == u then 1 else 0) + (if l.getD 127 0 == u then 1 else 0) + (l.take ck).count u ≤ l.count u := by
  have hsp : l = l.take 126 ++ [l[126]'(by omega), l[127]'(by omega)] := by
    have h1 := (List.take_append_drop 126 l).symm
    have hd : (l.drop 126).length = 2 := by simp [hl]
    match h : l.drop 126 with
    | [x, y] =>
      have hx : l[126]'(by omega) = x := by
        have := @List.getElem_drop _ l 126 0 (by simp [hl])
        simp [h] at this; exact this.symm
      have hy : l[127]'(by omega) = y := by
        have := @List.getElem_drop _ l 126 1 (by simp [hl])
        simp [h] at this; exact this.symm
      rw [hx, hy]; exact h1.trans (by rw [h])
    | [] => simp [h] at hd
    | [_] => simp [h] at hd
    | _ :: _ :: _ :: _ => simp [h] at hd
  have hgd6 : l.getD 126 0 = l[126]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hgd7 : l.getD 127 0 = l[127]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have htk_le : (l.take ck).count u ≤ (l.take 126).count u := by
    have htk : l.take ck = (l.take 126).take ck := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htk]; exact (List.take_sublist ck (l.take 126)).count_le u
  conv_rhs => rw [hsp]
  rw [hgd6, hgd7, List.count_append, List.count_cons, List.count_cons, List.count_nil]; omega

private theorem count_take_add_126_le (l : List Wire) (hl : l.length = 127) (u : Wire) :
    (if l.getD 126 0 == u then 1 else 0) + (l.take 126).count u ≤ l.count u := by
  have hsp : l = l.take 126 ++ [l[126]'(by omega)] := by
    have h1 := (List.take_append_drop 126 l).symm
    have hd : (l.drop 126).length = 1 := by simp [hl]
    match h : l.drop 126 with
    | [x] =>
      have hx : l[126]'(by omega) = x := by
        have := @List.getElem_drop _ l 126 0 (by simp [hl])
        simp [h] at this; exact this.symm
      rw [hx]; exact h1.trans (by rw [h])
    | [] => simp [h] at hd
    | _ :: _ :: _ => simp [h] at hd
  have hgd : l.getD 126 0 = l[126]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  conv_rhs => rw [hsp]
  rw [hgd, List.count_append, List.count_cons, List.count_nil]; omega

theorem wChunkedAdd2_counts (src tgt carry : List Wire) (ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 128) (hck : ck ≤ 80) :
    toffoliCount (wChunkedAdd2 src tgt carry ov ck) = 256 + ck ∧
    measurementCount (wChunkedAdd2 src tgt carry ov ck) = 254 + ck := by
  have ha0 := addInPlaceCout0_counts (src.take 128) (tgt.take 128) (carry.take 127) (carry.getD 127 0)
    (by simp [ht]) (by simp [hs, ht]) (by simp [ht, hc])
  have ha1 := addInPlaceCout_counts (src.drop 128) (tgt.drop 128) (carry.take 127) (carry.getD 127 0) ov
    (by simp [hs, ht]) (by simp [ht, hc])
  have hc0 := compareLt_counts none ((tgt.take 128).drop (128 - ck)) ((src.take 128).drop (128 - ck))
    (carry.take ck) (carry.getD 126 0) (carry.getD 127 0) (by simp [hs, ht]) (by simp [ht, hc]; omega)
  simp only [wChunkedAdd2, toffoliCount_append, measurementCount_append,
    ha0.1, ha0.2, ha1.1, ha1.2, hc0.1, hc0.2.1, List.length_take, List.length_drop, hs, ht, hc,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  omega

theorem wChunkedAdd2_255_counts (sign : Wire) (src tgt carry : List Wire) (cin0 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 127) (hck : ck ≤ 80) :
    toffoliCount (wChunkedAdd2_255 sign src tgt carry cin0 ov ck) = 256 + ck ∧
    measurementCount (wChunkedAdd2_255 sign src tgt carry cin0 ov ck) = 254 + ck := by
  have ha0 := addInPlaceCout_counts ((src.drop 1).take 127) ((tgt.drop 1).take 127) (carry.take 126) cin0 (carry.getD 126 0)
    (by simp [hs, ht]) (by simp [ht, hc])
  have ha1 := addInPlaceCout_counts ((src.drop 1).drop 127) ((tgt.drop 1).drop 127) (carry.take 126 ++ [cin0]) (carry.getD 126 0) ov
    (by simp [hs, ht]) (by simp [ht, hc])
  have hc0 := compareLt_counts none (((tgt.drop 1).take 127).drop (127 - ck)) (((src.drop 1).take 127).drop (127 - ck))
    (carry.take ck) cin0 (carry.getD 126 0) (by simp [hs, ht]) (by simp [ht, hc]; omega)
  have h1 : toffoliCount [Instr.CCX sign (src.headD 0) cin0] = 1 ∧ measurementCount [Instr.CCX sign (src.headD 0) cin0] = 0 := ⟨rfl, rfl⟩
  have h2 : toffoliCount [Instr.measureX cin0 ([] : List Correction) ([Correction.CZ sign (src.headD 0)])] = 0 ∧
      measurementCount [Instr.measureX cin0 ([] : List Correction) ([Correction.CZ sign (src.headD 0)])] = 1 := ⟨rfl, rfl⟩
  simp only [wChunkedAdd2_255, toffoliCount_append, measurementCount_append,
    h1.1, h1.2, h2.1, h2.2, ha0.1, ha0.2, ha1.1, ha1.2, hc0.1, hc0.2.1,
    List.length_take, List.length_drop, hs, ht, hc,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  omega

theorem wChunkedAdd2_correct (src tgt carry : List Wire) (ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 128) (hck : ck ≤ 80)
    (hnd : (ov :: (src ++ tgt ++ carry)).Nodup)
    (st : State) (m : List Bool)
    (hov0 : st.basis ov = false)
    (hcar0 : ∀ w ∈ carry, st.basis w = false)
    (hgood : GoodChunkedAdd2 ck (ECDSAAdd.regValue tgt st.basis) ∨
      (ECDSAAdd.regValue src st.basis = ECDSAAdd.regValue tgt st.basis ∧
       1 ≤ ck ∧ (ECDSAAdd.regValue tgt st.basis % 2 ^ 128) + 2 ^ (127 - ck) < 2 ^ 128)) :
    let res := run (wChunkedAdd2 src tgt carry ov ck) m st
    res.phase = st.phase ∧
    (∀ q, q ∉ tgt ++ [ov] → res.basis q = st.basis q) ∧
    ECDSAAdd.regValue (tgt ++ [ov]) res.basis = ECDSAAdd.regValue src st.basis + ECDSAAdd.regValue tgt st.basis := by
  have hcnt := List.nodup_iff_count.mp hnd
  let cin0 := carry.getD 126 0
  let bc0 := carry.getD 127 0
  have hcin0_mem : cin0 ∈ carry := by
    have hlt : 126 < carry.length := by omega
    show carry.getD 126 0 ∈ carry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  have hbc0_mem : bc0 ∈ carry := by
    have hlt : 127 < carry.length := by omega
    show carry.getD 127 0 ∈ carry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  have hcin0_ne_bc0 : cin0 ≠ bc0 := by
    intro e
    have h3 := count_take_add_126_127_le carry ck hc hck cin0
    have h1 := hcnt cin0
    change (if cin0 == cin0 then 1 else 0) + (if bc0 == cin0 then 1 else 0) + (carry.take ck).count cin0 ≤ carry.count cin0 at h3
    rw [e] at h1 h3; simp only [beq_self_eq_true, ↓reduceIte] at h3
    simp only [List.count_cons, List.count_append] at h1; omega
  have hbc0_not_take127 : bc0 ∉ carry.take 127 := fun hm => by
    have h3 := count_take_add_127_le carry hc bc0
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt bc0
    change (if bc0 == bc0 then 1 else 0) + (carry.take 127).count bc0 ≤ carry.count bc0 at h3
    simp only [beq_self_eq_true, ↓reduceIte] at h3
    simp only [List.count_cons, List.count_append] at h2; omega
  have hov_ne_car (w : Wire) (hw : w ∈ carry) : w ≠ ov := fun e => by
    subst e; have h1 := List.count_pos_iff.mpr hw; have h2 := hcnt w
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  let s0 := src.take 128; let s1 := src.drop 128
  let t0 := tgt.take 128; let t1 := tgt.drop 128
  have hs0_l : s0.length = 128 := by simp [s0, hs]
  have hs1_l : s1.length = 128 := by simp [s1, hs]
  have ht0_l : t0.length = 128 := by simp [t0, ht]
  have ht1_l : t1.length = 128 := by simp [t1, ht]
  have htgt_nd : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hdisj_t01 : ∀ q ∈ t0, q ∉ t1 := by
    intro q h0 h1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h0
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp h1
    simp only [t0, List.length_take, ht] at hi; simp only [t1, List.length_drop, ht] at hj
    simp only [t0, t1, List.getElem_take, List.getElem_drop] at heq
    have hinj := (List.Nodup.getElem_inj_iff htgt_nd).mp heq; omega
  have hnot_tgt : ∀ q ∈ ov :: (src ++ carry), q ∉ tgt := fun q hq hmt => by
    have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hmt; have h3 := hcnt q
    simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hsrc_ne_car (q : Wire) (hq : q ∈ src) (hc' : q ∈ carry) : False := by
    have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hc'; have h3 := hcnt q
    simp only [List.count_cons, List.count_append] at h3; omega
  have hsrc_ne_ov (q : Wire) (hq : q ∈ src) : q ≠ ov := fun e => by
    subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  let P1 := addInPlaceCout0 s0 t0 (carry.take 127) bc0
  let P2 := addInPlaceCout s1 t1 (carry.take 127) bc0 ov
  let P3 := compareLt none (t0.drop (128 - ck)) (s0.drop (128 - ck)) (carry.take ck) cin0 bc0
  let m12 := m.take (measurementCount (P1 ++ P2))
  let m3 := m.drop (measurementCount (P1 ++ P2))
  let m1 := m12.take (measurementCount P1)
  let m2 := m12.drop (measurementCount P1)
  let st1 := run P1 m1 st
  let st2 := run P2 m2 st1
  let st3 := run P3 m3 st2
  have hrun_eq : run (wChunkedAdd2 src tgt carry ov ck) m st = st3 := by
    change run ((P1 ++ P2) ++ P3) m st = st3; rw [run_append, run_append]
  set A0 := ECDSAAdd.regValue s0 st.basis; set A1 := ECDSAAdd.regValue s1 st.basis
  set B0 := ECDSAAdd.regValue t0 st.basis; set B1 := ECDSAAdd.regValue t1 st.basis
  have hA0_lt : A0 < 2 ^ 128 := hs0_l ▸ regValue_lt s0 st.basis
  have hA1_lt : A1 < 2 ^ 128 := hs1_l ▸ regValue_lt s1 st.basis
  have hB0_lt : B0 < 2 ^ 128 := ht0_l ▸ regValue_lt t0 st.basis
  have hB1_lt : B1 < 2 ^ 128 := ht1_l ▸ regValue_lt t1 st.basis
  have hB0_eq : B0 = ECDSAAdd.regValue tgt st.basis % 2 ^ 128 := (regValue_take_drop tgt 128 st.basis (by omega)).1
  have hnd0 : (bc0 :: (s0 ++ t0 ++ carry.take 127)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.take_sublist 128 src).count_le u
    have h2 := (List.take_sublist 128 tgt).count_le u
    have h3 := count_take_add_127_le carry hc u
    simp only [s0, t0, bc0, List.count_cons, List.count_append] at this ⊢; omega
  have hnd1 : (bc0 :: ov :: (s1 ++ t1 ++ carry.take 127)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.drop_sublist 128 src).count_le u
    have h2 := (List.drop_sublist 128 tgt).count_le u
    have h3 := count_take_add_127_le carry hc u
    simp only [s1, t1, bc0, List.count_cons, List.count_append] at this ⊢; omega
  have hnd2 : (bc0 :: cin0 :: (t0.drop (128 - ck) ++ s0.drop (128 - ck) ++ carry.take ck)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.drop_sublist (128 - ck) (tgt.take 128)).trans (List.take_sublist 128 tgt)).count_le u
    have h2 := ((List.drop_sublist (128 - ck) (src.take 128)).trans (List.take_sublist 128 src)).count_le u
    have h3 := count_take_add_126_127_le carry ck hc hck u
    simp only [s0, t0, bc0, cin0, List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp1, hfr1, hrv1⟩ := addInPlaceCout0_correct s0 t0 (carry.take 127) bc0 hnd0 (by omega) (by omega) (by simp [hc, ht0_l]) st m1 (fun w hw => hcar0 w (List.mem_of_mem_take hw)) (hcar0 bc0 hbc0_mem)
  have hst1_val : ECDSAAdd.regValue t0 st1.basis + 2 ^ 128 * (st1.basis bc0).toNat = A0 + B0 := by
    rw [regValue_append, ht0_l] at hrv1
    have hbc : ECDSAAdd.regValue [bc0] st1.basis = (st1.basis bc0).toNat := by cases h : st1.basis bc0 <;> simp [ECDSAAdd.regValue, h]
    rw [hbc] at hrv1; exact hrv1
  have hst1_t0 : ECDSAAdd.regValue t0 st1.basis = (A0 + B0) % 2 ^ 128 := by
    have hlt := ht0_l ▸ regValue_lt t0 st1.basis
    rw [← hst1_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hst1_bc0 : st1.basis bc0 = decide (2 ^ 128 ≤ A0 + B0) := by
    have hlt := ht0_l ▸ regValue_lt t0 st1.basis
    cases h : st1.basis bc0 <;> simp [h] at hst1_val ⊢ <;> omega
  have hst1_car127 : ∀ w ∈ carry.take 127, st1.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne : w ≠ bc0 := fun e => hbc0_not_take127 (e ▸ hw)
    exact (hfr1 w (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt w (by simp [hwc]) (List.mem_of_mem_take hm), hne⟩)).trans (hcar0 w hwc)
  have hst1_ov : st1.basis ov = false :=
    (hfr1 ov (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt ov (by simp) (List.mem_of_mem_take hm), (hov_ne_car bc0 hbc0_mem).symm⟩)).trans hov0
  obtain ⟨hp2, hfr2, hrv2⟩ := addInPlaceCout_correct s1 t1 (carry.take 127) bc0 ov hnd1 (by omega) (by simp [hc, ht1_l]) st1 m2 hst1_car127 hst1_ov
  have hst1_s1 : ECDSAAdd.regValue s1 st1.basis = A1 :=
    ECDSAAdd.Arithmetic.regValue_congr s1 _ _ (fun q hq => hfr1 q (by
      have hqs : q ∈ src := List.mem_of_mem_drop hq
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt q (by simp [hqs]) (List.mem_of_mem_take hm), fun e => hsrc_ne_car q hqs (e ▸ hbc0_mem)⟩))
  have hst1_t1 : ECDSAAdd.regValue t1 st1.basis = B1 :=
    ECDSAAdd.Arithmetic.regValue_congr t1 _ _ (fun q hq => hfr1 q (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hdisj_t01 q hm hq, fun e => hnot_tgt bc0 (by simp [hbc0_mem]) (e ▸ List.mem_of_mem_drop hq)⟩))
  have hst2_val : ECDSAAdd.regValue (t1 ++ [ov]) st2.basis = A1 + B1 + (st1.basis bc0).toNat := by
    rw [hst1_s1, hst1_t1] at hrv2; exact hrv2
  have hst2_t0 : ECDSAAdd.regValue t0 st2.basis = (A0 + B0) % 2 ^ 128 := by
    rw [← hst1_t0]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hdisj_t01 q hq, fun e => hnot_tgt ov (by simp) (e ▸ List.mem_of_mem_take hq)⟩)
  have hst2_s0 : ECDSAAdd.regValue s0 st2.basis = A0 := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hqs : q ∈ src := List.mem_of_mem_take hq
    exact (hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt q (by simp [hqs]) (List.mem_of_mem_drop hm), hsrc_ne_ov q hqs⟩)).trans
      (hfr1 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt q (by simp [hqs]) (List.mem_of_mem_take hm), fun e => hsrc_ne_car q hqs (e ▸ hbc0_mem)⟩))
  have hst2_car127 : ∀ w ∈ carry.take 127, st2.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    exact (hfr2 w (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hnot_tgt w (by simp [hwc]) (List.mem_of_mem_drop hm), hov_ne_car w hwc⟩)).trans (hst1_car127 w hw)
  have hcin0_t127 : cin0 ∈ carry.take 127 := by
    have hlt : 126 < (carry.take 127).length := by simp [hc]
    have heq : (carry.take 127)[126]'hlt = cin0 := by
      simp only [List.getElem_take, cin0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 126 < carry.length by omega), Option.getD_some]
    exact heq ▸ List.getElem_mem hlt
  have htake_ck_127 : ∀ w ∈ carry.take ck, w ∈ carry.take 127 := fun w hw => by
    have htk : carry.take ck = (carry.take 127).take ck := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htk] at hw; exact List.mem_of_mem_take hw
  obtain ⟨hp3, hfr3, htg3⟩ := compareLt_correct none (t0.drop (128 - ck)) (s0.drop (128 - ck)) (carry.take ck) cin0 bc0 hnd2
    (by simp) (by simp [ht0_l, hs0_l]) (by simp [ht0_l, hc]; omega) st2 m3 (hst2_car127 cin0 hcin0_t127) (fun w hw => hst2_car127 w (htake_ck_127 w hw))
  have hst3_bc0 : st3.basis bc0 = false := by
    have hbc2 : st2.basis bc0 = st1.basis bc0 := hfr2 bc0 (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun hm => hnot_tgt bc0 (by simp [hbc0_mem]) (List.mem_of_mem_drop hm), hov_ne_car bc0 hbc0_mem⟩)
    have htd : ECDSAAdd.regValue (t0.drop (128 - ck)) st2.basis = ((A0 + B0) % 2 ^ 128) / 2 ^ (128 - ck) := by
      rw [← hst2_t0]; exact (regValue_take_drop t0 (128 - ck) st2.basis (by omega)).2
    have hsd : ECDSAAdd.regValue (s0.drop (128 - ck)) st2.basis = A0 / 2 ^ (128 - ck) := by
      rw [← hst2_s0]; exact (regValue_take_drop s0 (128 - ck) st2.basis (by omega)).2
    have hcmp : decide (((A0 + B0) % 2 ^ 128) / 2 ^ (128 - ck) < A0 / 2 ^ (128 - ck)) = decide (2 ^ 128 ≤ A0 + B0) := by
      rcases hgood with hg | ⟨hAB, hck1, h0⟩
      · simpa only [Nat.add_zero] using
          chunk_cmp_exact (w := 128) (ck := ck) (a := A0) (b := B0) (cin := 0) (by omega) hA0_lt hB0_lt (by omega) (hB0_eq ▸ hg)
      · have hA0_eq : A0 = B0 := by
          have h1 : A0 = ECDSAAdd.regValue src st.basis % 2 ^ 128 := (regValue_take_drop src 128 st.basis (by omega)).1
          rw [h1, hAB, ← hB0_eq]
        rw [hA0_eq]
        simpa only [Nat.add_zero] using chunk_cmp_exact_double 128 ck B0 0 hck1 (by omega) (hB0_eq ▸ h0) (by omega)
    rw [htg3, hbc2, hst1_bc0, htd, hsd]; simp only [controlValue, Bool.true_and, hcmp, Bool.xor_self]
  dsimp only; rw [hrun_eq]
  refine ⟨hp3.trans (hp2.trans hp1), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_singleton, not_or] at hq
    by_cases hqbc : q = bc0
    · subst q; rw [hst3_bc0, hcar0 bc0 hbc0_mem]
    · have h3 := hfr3 q hqbc
      have h2 := hfr2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hq.1 (List.mem_of_mem_drop hm), hq.2⟩)
      have h1 := hfr1 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun hm => hq.1 (List.mem_of_mem_take hm), hqbc⟩)
      exact h3.trans (h2.trans h1)
  · have hsp_tgt : tgt ++ [ov] = t0 ++ (t1 ++ [ov]) := by rw [← List.append_assoc, List.take_append_drop]
    have hsp_src : src = s0 ++ s1 := (List.take_append_drop 128 src).symm
    have hsp_t : tgt = t0 ++ t1 := (List.take_append_drop 128 tgt).symm
    have ht0_3 : ECDSAAdd.regValue t0 st3.basis = (A0 + B0) % 2 ^ 128 := by
      rw [← hst2_t0]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      exact hfr3 q (fun e => hnot_tgt bc0 (by simp [hbc0_mem]) (e ▸ List.mem_of_mem_take hq))
    have ht1_3 : ECDSAAdd.regValue (t1 ++ [ov]) st3.basis = A1 + B1 + (st1.basis bc0).toNat := by
      rw [← hst2_val]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      refine hfr3 q (fun e => ?_)
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hm | rfl
      · exact hnot_tgt bc0 (by simp [hbc0_mem]) (e ▸ List.mem_of_mem_drop hm)
      · exact hov_ne_car bc0 hbc0_mem e.symm
    rw [hsp_tgt, regValue_append, ht0_l, ht0_3, ht1_3]
    conv_rhs => rw [hsp_src, regValue_append, hs0_l, hsp_t, regValue_append, ht0_l]
    change (A0 + B0) % 2 ^ 128 + 2 ^ 128 * (A1 + B1 + (st1.basis bc0).toNat) = (A0 + 2 ^ 128 * A1) + (B0 + 2 ^ 128 * B1)
    rw [hst1_t0] at hst1_val
    have : (A0 + B0) % 2 ^ 128 + 2 ^ 128 * (st1.basis bc0).toNat = A0 + B0 := hst1_val
    omega

end WR2ATwoChunk

namespace WR2ATwoChunk
open ECDSAAdd ECDSAAdd.Arithmetic

theorem wChunkedAdd2_255_correct (sign : Wire) (src tgt carry : List Wire) (cin0 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 127) (hck : ck ≤ 80)
    (hnd : (sign :: cin0 :: ov :: (src ++ tgt ++ carry)).Nodup)
    (st : State) (m : List Bool)
    (hcin0_0 : st.basis cin0 = false) (hov0 : st.basis ov = false)
    (hcar0 : ∀ w ∈ carry, st.basis w = false)
    (hgood : GoodChunkedAdd2 ck (2 * ECDSAAdd.regValue (tgt.drop 1) st.basis + (st.basis sign).toNat) ∨
      (1 ≤ ck ∧ st.basis sign = true ∧
       ECDSAAdd.regValue (tgt.drop 1) st.basis = 2 ^ 255 - 1 - (ECDSAAdd.regValue src st.basis % 2 ^ 255))) :
    let res := run (wChunkedAdd2_255 sign src tgt carry cin0 ov ck) m st
    res.phase = st.phase ∧
    (∀ q, q ∉ tgt.drop 1 ++ [ov] → res.basis q = st.basis q) ∧
    ECDSAAdd.regValue (tgt.drop 1 ++ [ov]) res.basis =
      ECDSAAdd.regValue (src.drop 1) st.basis + ECDSAAdd.regValue (tgt.drop 1) st.basis +
        (st.basis sign && st.basis (src.headD 0)).toNat := by
  have hcnt := List.nodup_iff_count.mp hnd
  let s := src.drop 1; let t := tgt.drop 1
  let s0 := s.take 127; let s1 := s.drop 127
  let t0 := t.take 127; let t1 := t.drop 127
  let bc0 := carry.getD 126 0
  have hs_l : s.length = 255 := by simp [s, hs]
  have ht_l : t.length = 255 := by simp [t, ht]
  have hs0_l : s0.length = 127 := by simp [s0, hs_l]
  have hs1_l : s1.length = 128 := by simp [s1, hs_l]
  have ht0_l : t0.length = 127 := by simp [t0, ht_l]
  have ht1_l : t1.length = 128 := by simp [t1, ht_l]
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons _ _ => exact List.mem_cons_self
  have hbc0_mem : bc0 ∈ carry := by
    have hlt : 126 < carry.length := by omega
    show carry.getD 126 0 ∈ carry
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  have hbc0_not_take126 : bc0 ∉ carry.take 126 := fun hm => by
    have h3 := count_take_add_126_le carry hc bc0
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt bc0
    change (if bc0 == bc0 then 1 else 0) + (carry.take 126).count bc0 ≤ carry.count bc0 at h3
    simp only [beq_self_eq_true, ↓reduceIte] at h3
    simp only [List.count_cons, List.count_append] at h2; omega
  have ht_nd : t.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.drop_sublist 1 tgt).count_le u
    simp only [t, List.count_cons, List.count_append] at this ⊢; omega
  have hdisj_t01 : ∀ q ∈ t0, q ∉ t1 := by
    intro q h0 h1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h0
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp h1
    simp only [t0, List.length_take, ht_l] at hi; simp only [t1, List.length_drop, ht_l] at hj
    simp only [t0, t1, List.getElem_take, List.getElem_drop] at heq
    have := (List.Nodup.getElem_inj_iff ht_nd).mp heq; omega
  have hnot_t : ∀ q ∈ sign :: cin0 :: ov :: (src ++ carry), q ∉ t := fun q hq hmt => by
    have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr (List.mem_of_mem_drop hmt)
    have h3 := hcnt q; simp only [List.count_cons, List.count_append] at h1 h3; omega
  have hsc : sign ≠ cin0 := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hso : sign ≠ ov := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hco : cin0 ≠ ov := by intro e; subst e; have := hcnt cin0; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hsrc_ne_c (q : Wire) (hq : q ∈ src) : q ≠ cin0 := fun e => by
    subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsrc_ne_o (q : Wire) (hq : q ∈ src) : q ≠ ov := fun e => by
    subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsrc_ne_car (q : Wire) (hq : q ∈ src) (hc' : q ∈ carry) : False := by
    have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hc'; have h3 := hcnt q
    simp only [List.count_cons, List.count_append] at h3; omega
  have hcar_ne_c (q : Wire) (hq : q ∈ carry) : q ≠ cin0 := fun e => by
    subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hcar_ne_o (q : Wire) (hq : q ∈ carry) : q ≠ ov := fun e => by
    subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hcar_ne_s (q : Wire) (hq : q ∈ carry) : q ≠ sign := fun e => by
    subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd0 : (cin0 :: bc0 :: (s0 ++ t0 ++ carry.take 126)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.take_sublist 127 (src.drop 1)).trans (List.drop_sublist 1 src)).count_le u
    have h2 := ((List.take_sublist 127 (tgt.drop 1)).trans (List.drop_sublist 1 tgt)).count_le u
    have h3 := count_take_add_126_le carry hc u
    simp only [s0, t0, s, t, bc0, List.count_cons, List.count_append] at this ⊢; omega
  have hnd1 : (bc0 :: ov :: (s1 ++ t1 ++ (carry.take 126 ++ [cin0]))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.drop_sublist 127 (src.drop 1)).trans (List.drop_sublist 1 src)).count_le u
    have h2 := ((List.drop_sublist 127 (tgt.drop 1)).trans (List.drop_sublist 1 tgt)).count_le u
    have h3 := count_take_add_126_le carry hc u
    simp only [s1, t1, s, t, bc0, List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd2 : (bc0 :: cin0 :: (t0.drop (127 - ck) ++ s0.drop (127 - ck) ++ carry.take ck)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.drop_sublist (127 - ck) ((tgt.drop 1).take 127)).trans ((List.take_sublist 127 (tgt.drop 1)).trans (List.drop_sublist 1 tgt))).count_le u
    have h2 := ((List.drop_sublist (127 - ck) ((src.drop 1).take 127)).trans ((List.take_sublist 127 (src.drop 1)).trans (List.drop_sublist 1 src))).count_le u
    have h3 := count_take_add_126_le carry hc u
    have h4 : (carry.take ck).count u ≤ (carry.take 126).count u := by
      have htk : carry.take ck = (carry.take 126).take ck := by rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htk]; exact (List.take_sublist ck (carry.take 126)).count_le u
    simp only [s0, t0, s, t, bc0, List.count_cons, List.count_append] at this ⊢; omega
  let P0 := [Instr.CCX sign (src.headD 0) cin0]
  let P1 := addInPlaceCout s0 t0 (carry.take 126) cin0 bc0
  let P2 := [Instr.measureX cin0 ([] : List Correction) ([Correction.CZ sign (src.headD 0)])]
  let P3 := addInPlaceCout s1 t1 (carry.take 126 ++ [cin0]) bc0 ov
  let P4 := compareLt none (t0.drop (127 - ck)) (s0.drop (127 - ck)) (carry.take ck) cin0 bc0
  let m03 := m.take (measurementCount (((P0 ++ P1) ++ P2) ++ P3))
  let m4 := m.drop (measurementCount (((P0 ++ P1) ++ P2) ++ P3))
  let m02 := m03.take (measurementCount ((P0 ++ P1) ++ P2))
  let m3 := m03.drop (measurementCount ((P0 ++ P1) ++ P2))
  let m01 := m02.take (measurementCount (P0 ++ P1))
  let m2 := m02.drop (measurementCount (P0 ++ P1))
  let m0 := m01.take (measurementCount P0)
  let m1 := m01.drop (measurementCount P0)
  let st0 := run P0 m0 st
  let st1 := run P1 m1 st0
  let st2 := run P2 m2 st1
  let st3 := run P3 m3 st2
  let st4 := run P4 m4 st3
  have hrun_eq : run (wChunkedAdd2_255 sign src tgt carry cin0 ov ck) m st = st4 := by
    change run ((((P0 ++ P1) ++ P2) ++ P3) ++ P4) m st = st4
    rw [run_append, run_append, run_append, run_append]
  set A0 := ECDSAAdd.regValue s0 st.basis; set A1 := ECDSAAdd.regValue s1 st.basis
  set B0 := ECDSAAdd.regValue t0 st.basis; set B1 := ECDSAAdd.regValue t1 st.basis
  set cIn := st.basis sign && st.basis (src.headD 0)
  have hA0_lt : A0 < 2 ^ 127 := hs0_l ▸ regValue_lt s0 st.basis
  have hB0_lt : B0 < 2 ^ 127 := ht0_l ▸ regValue_lt t0 st.basis
  have h0_eq : st0.phase = st.phase ∧ st0.basis cin0 = cIn ∧ ∀ q, q ≠ cin0 → st0.basis q = st.basis q := by
    have h : st0 = ⟨st.phase, writeBit st.basis cin0 (st.basis cin0 ^^ cIn)⟩ := by simp [st0, P0, run, cIn]
    refine ⟨by rw [h], by rw [h]; simp [writeBit, hcin0_0], fun q hq => by rw [h]; simp [writeBit, hq]⟩
  have hst0_car126 : ∀ w ∈ carry.take 126, st0.basis w = false := fun w hw =>
    (h0_eq.2.2 w (hcar_ne_c w (List.mem_of_mem_take hw))).trans (hcar0 w (List.mem_of_mem_take hw))
  have hst0_bc0 : st0.basis bc0 = false := (h0_eq.2.2 bc0 (hcar_ne_c bc0 hbc0_mem)).trans (hcar0 bc0 hbc0_mem)
  obtain ⟨hp1, hfr1, hrv1⟩ := addInPlaceCout_correct s0 t0 (carry.take 126) cin0 bc0 hnd0 (by omega) (by simp [hc, ht0_l]) st0 m1 hst0_car126 hst0_bc0
  have hst0_s0 : ECDSAAdd.regValue s0 st0.basis = A0 :=
    ECDSAAdd.Arithmetic.regValue_congr s0 _ _ (fun q hq => h0_eq.2.2 q (hsrc_ne_c q (List.mem_of_mem_drop (List.mem_of_mem_take hq))))
  have hst0_t0 : ECDSAAdd.regValue t0 st0.basis = B0 :=
    ECDSAAdd.Arithmetic.regValue_congr t0 _ _ (fun q hq => h0_eq.2.2 q (fun e => hnot_t cin0 (by simp) (e ▸ List.mem_of_mem_take hq)))
  have hst1_val : ECDSAAdd.regValue t0 st1.basis + 2 ^ 127 * (st1.basis bc0).toNat = A0 + B0 + cIn.toNat := by
    rw [hst0_s0, hst0_t0, h0_eq.2.1, regValue_append, ht0_l] at hrv1
    have hbc : ECDSAAdd.regValue [bc0] st1.basis = (st1.basis bc0).toNat := by cases h : st1.basis bc0 <;> simp [ECDSAAdd.regValue, h]
    rw [hbc] at hrv1; exact hrv1
  have hst1_t0 : ECDSAAdd.regValue t0 st1.basis = (A0 + B0 + cIn.toNat) % 2 ^ 127 := by
    have hlt := ht0_l ▸ regValue_lt t0 st1.basis
    rw [← hst1_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hst1_bc0 : st1.basis bc0 = decide (2 ^ 127 ≤ A0 + B0 + cIn.toNat) := by
    have hlt := ht0_l ▸ regValue_lt t0 st1.basis
    cases h : st1.basis bc0 <;> simp [h] at hst1_val ⊢ <;> omega
  have hnot_t0 (q : Wire) (hq : q ∉ t) : q ∉ t0 := fun hm => hq (List.mem_of_mem_take hm)
  have hnot_t1 (q : Wire) (hq : q ∉ t) : q ∉ t1 := fun hm => hq (List.mem_of_mem_drop hm)
  have hst1_sign : st1.basis sign = st.basis sign :=
    (hfr1 sign (by simp [hnot_t0 sign (hnot_t sign (by simp)), (hcar_ne_s bc0 hbc0_mem).symm])).trans (h0_eq.2.2 sign hsc)
  have hst1_src0 : st1.basis (src.headD 0) = st.basis (src.headD 0) :=
    (hfr1 (src.headD 0) (by
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨hnot_t0 _ (hnot_t _ (by simp only [List.mem_cons, List.mem_append]; right; right; right; left; exact hs0_mem)),
        fun e => hsrc_ne_car _ hs0_mem (e ▸ hbc0_mem)⟩)).trans (h0_eq.2.2 _ (hsrc_ne_c _ hs0_mem))
  have hst1_cin0 : st1.basis cin0 = cIn :=
    (hfr1 cin0 (by simp [hnot_t0 cin0 (hnot_t cin0 (by simp)), (hcar_ne_c bc0 hbc0_mem).symm])).trans h0_eq.2.1
  have h2_eq : st2.phase = st1.phase ∧ st2.basis cin0 = false ∧ ∀ q, q ≠ cin0 → st2.basis q = st1.basis q := by
    have hne1 : sign ≠ cin0 := hsc
    have hne2 : src.headD 0 ≠ cin0 := hsrc_ne_c _ hs0_mem
    have hmeas : st2 = ⟨st1.phase, writeBit st1.basis cin0 false⟩ := by
      simp only [st2, P2, run]
      cases hm : m2.headD false
      · simp only [measureAndCorrect, correct, writeBit, Bool.false_eq_true, ↓reduceIte,
          List.foldl_nil, Bool.false_and, Bool.xor_false]
      · simp only [measureAndCorrect, correct, writeBit, ↓reduceIte,
          List.foldl_cons, List.foldl_nil, Function.update_of_ne hne1, Function.update_of_ne hne2,
          hst1_sign, hst1_src0, hst1_cin0, cIn, Bool.true_and]
        cases st1.phase <;> cases st.basis sign <;> cases st.basis (src.headD 0) <;> rfl
    refine ⟨by rw [hmeas], by rw [hmeas]; simp [writeBit], fun q hq => by rw [hmeas]; simp [writeBit, hq]⟩
  have hst2_car126 : ∀ w ∈ carry.take 126, st2.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne : w ≠ bc0 := fun e => hbc0_not_take126 (e ▸ hw)
    exact (h2_eq.2.2 w (hcar_ne_c w hwc)).trans ((hfr1 w (by simp [hnot_t0 w (hnot_t w (by simp [hwc])), hne])).trans (hst0_car126 w hw))
  have hst2_car : ∀ w ∈ carry.take 126 ++ [cin0], st2.basis w = false := fun w hw => by
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hm | rfl
    · exact hst2_car126 w hm
    · exact h2_eq.2.1
  have hst2_ov : st2.basis ov = false :=
    (h2_eq.2.2 ov hco.symm).trans ((hfr1 ov (by simp [hnot_t0 ov (hnot_t ov (by simp)), (hcar_ne_o bc0 hbc0_mem).symm])).trans ((h0_eq.2.2 ov hco.symm).trans hov0))
  obtain ⟨hp3, hfr3, hrv3⟩ := addInPlaceCout_correct s1 t1 (carry.take 126 ++ [cin0]) bc0 ov hnd1 (by omega) (by simp [hc, ht1_l]) st2 m3 hst2_car hst2_ov
  have hst2_bc0 : st2.basis bc0 = st1.basis bc0 := h2_eq.2.2 bc0 (hcar_ne_c bc0 hbc0_mem)
  have hst2_s1 : ECDSAAdd.regValue s1 st2.basis = A1 :=
    ECDSAAdd.Arithmetic.regValue_congr s1 _ _ (fun q hq => by
      have hqs := List.mem_of_mem_drop (List.mem_of_mem_drop hq)
      have hqnb : q ≠ bc0 := fun e => hsrc_ne_car q hqs (e ▸ hbc0_mem)
      exact (h2_eq.2.2 q (hsrc_ne_c q hqs)).trans ((hfr1 q (by simp [hnot_t0 q (hnot_t q (by simp [hqs])), hqnb])).trans (h0_eq.2.2 q (hsrc_ne_c q hqs))))
  have hst2_t1 : ECDSAAdd.regValue t1 st2.basis = B1 :=
    ECDSAAdd.Arithmetic.regValue_congr t1 _ _ (fun q hq => by
      have hqt := List.mem_of_mem_drop hq
      have hqnc : q ≠ cin0 := fun e => hnot_t cin0 (by simp) (e ▸ hqt)
      have hqnb : q ≠ bc0 := fun e => hnot_t bc0 (by simp [hbc0_mem]) (e ▸ hqt)
      have hqnt0 : q ∉ t0 := fun hm => hdisj_t01 q hm hq
      exact (h2_eq.2.2 q hqnc).trans ((hfr1 q (by simp [hqnt0, hqnb])).trans (h0_eq.2.2 q hqnc)))
  have hst3_val : ECDSAAdd.regValue (t1 ++ [ov]) st3.basis = A1 + B1 + (st1.basis bc0).toNat := by
    rw [hst2_s1, hst2_t1, hst2_bc0] at hrv3; exact hrv3
  have hst3_cin0 : st3.basis cin0 = false :=
    (hfr3 cin0 (by simp [hnot_t1 cin0 (hnot_t cin0 (by simp)), hco])).trans h2_eq.2.1
  have hst3_car : ∀ w ∈ carry.take ck, st3.basis w = false := fun w hw => by
    have hw126 : w ∈ carry.take 126 := by
      have htk : carry.take ck = (carry.take 126).take ck := by rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htk] at hw; exact List.mem_of_mem_take hw
    have hwc := List.mem_of_mem_take hw126
    exact (hfr3 w (by simp [hnot_t1 w (hnot_t w (by simp [hwc])), hcar_ne_o w hwc])).trans (hst2_car126 w hw126)
  obtain ⟨hp4, hfr4, htg4⟩ := compareLt_correct none (t0.drop (127 - ck)) (s0.drop (127 - ck)) (carry.take ck) cin0 bc0 hnd2
    (by simp) (by simp [ht0_l, hs0_l]) (by simp [ht0_l, hc]; omega) st3 m4 hst3_cin0 hst3_car
  have hst3_t0 : ECDSAAdd.regValue t0 st3.basis = (A0 + B0 + cIn.toNat) % 2 ^ 127 := by
    rw [← hst1_t0]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hqt : q ∈ t := List.mem_of_mem_take hq
    have hqno : q ≠ ov := fun e => hnot_t ov (by simp) (e ▸ hqt)
    have hqnc : q ≠ cin0 := fun e => hnot_t cin0 (by simp) (e ▸ hqt)
    exact (hfr3 q (by simp [hdisj_t01 q hq, hqno])).trans (h2_eq.2.2 q hqnc)
  have hst3_s0 : ECDSAAdd.regValue s0 st3.basis = A0 := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hqs := List.mem_of_mem_drop (List.mem_of_mem_take hq)
    have hqnb : q ≠ bc0 := fun e => hsrc_ne_car q hqs (e ▸ hbc0_mem)
    exact (hfr3 q (by simp [hnot_t1 q (hnot_t q (by simp [hqs])), hsrc_ne_o q hqs])).trans
      ((h2_eq.2.2 q (hsrc_ne_c q hqs)).trans ((hfr1 q (by simp [hnot_t0 q (hnot_t q (by simp [hqs])), hqnb])).trans (h0_eq.2.2 q (hsrc_ne_c q hqs))))
  have hst4_bc0 : st4.basis bc0 = false := by
    have hbc3 : st3.basis bc0 = st1.basis bc0 :=
      (hfr3 bc0 (by simp [hnot_t1 bc0 (hnot_t bc0 (by simp [hbc0_mem])), hcar_ne_o bc0 hbc0_mem])).trans hst2_bc0
    have htd : ECDSAAdd.regValue (t0.drop (127 - ck)) st3.basis = ((A0 + B0 + cIn.toNat) % 2 ^ 127) / 2 ^ (127 - ck) := by
      rw [← hst3_t0]; exact (regValue_take_drop t0 (127 - ck) st3.basis (by omega)).2
    have hsd : ECDSAAdd.regValue (s0.drop (127 - ck)) st3.basis = A0 / 2 ^ (127 - ck) := by
      rw [← hst3_s0]; exact (regValue_take_drop s0 (127 - ck) st3.basis (by omega)).2
    have hcmp : decide (((A0 + B0 + cIn.toNat) % 2 ^ 127) / 2 ^ (127 - ck) < A0 / 2 ^ (127 - ck)) = decide (2 ^ 127 ≤ A0 + B0 + cIn.toNat) := by
      rcases hgood with hg | ⟨hck1, hsg, hcomp⟩
      · have hB0_good : B0 / 2 ^ (127 - ck) < 2 ^ ck - 1 := by
          have h1 : B0 = ECDSAAdd.regValue t st.basis % 2 ^ 127 := (regValue_take_drop t 127 st.basis (by omega)).1
          have h2 : (2 * ECDSAAdd.regValue t st.basis + (st.basis sign).toNat) % 2 ^ 128 = 2 * B0 + (st.basis sign).toNat := by
            have h128 : (2 ^ 128 : Nat) = 2 * 2 ^ 127 := by norm_num
            have hmod : ECDSAAdd.regValue t st.basis = B0 + 2 ^ 127 * (ECDSAAdd.regValue t st.basis / 2 ^ 127) := by
              rw [h1]; exact (Nat.mod_add_div _ _).symm
            have hlt : 2 * B0 + (st.basis sign).toNat < 2 ^ 128 := by cases st.basis sign <;> simp <;> omega
            conv_lhs => rw [hmod, show 2 * (B0 + 2 ^ 127 * (ECDSAAdd.regValue t st.basis / 2 ^ 127)) + (st.basis sign).toNat =
              (2 * B0 + (st.basis sign).toNat) + 2 ^ 128 * (ECDSAAdd.regValue t st.basis / 2 ^ 127) by ring]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          have h3 : (2 * B0 + (st.basis sign).toNat) / 2 ^ (128 - ck) = B0 / 2 ^ (127 - ck) := by
            have he : 128 - ck = (127 - ck) + 1 := by omega
            rw [he, pow_succ', ← Nat.div_div_eq_div_mul]
            have hdiv2 : (2 * B0 + (st.basis sign).toNat) / 2 = B0 := by cases st.basis sign <;> simp <;> omega
            rw [hdiv2]
          unfold GoodChunkedAdd2 at hg; rw [h2, h3] at hg; exact hg
        exact chunk_cmp_exact (w := 127) (ck := ck) (a := A0) (b := B0) (cin := cIn.toNat) (by omega) hA0_lt hB0_lt (by cases cIn <;> decide) hB0_good
      · set T := ECDSAAdd.regValue src st.basis
        have hT_split : T = cIn.toNat + 2 * ECDSAAdd.regValue s st.basis := by
          have hc_eq : cIn = st.basis (src.headD 0) := by simp [cIn, hsg]
          rw [hc_eq]
          have hcons : src = src.headD 0 :: s := by cases src with | nil => simp at hs | cons _ _ => rfl
          conv_lhs => dsimp only [T]; rw [hcons]
          cases h : st.basis (src.headD 0)
          · simp only [ECDSAAdd.regValue, List.foldr_cons]; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.zero_add]
          · simp only [ECDSAAdd.regValue, List.foldr_cons]; rw [h]; simp only [↓reduceIte, Bool.toNat_true]
        have hA0_eq : A0 = ECDSAAdd.regValue s st.basis % 2 ^ 127 := (regValue_take_drop s 127 st.basis (by omega)).1
        have hB0_eq : B0 = 2 ^ 127 - 1 - (T % 2 ^ 127) := by
          have hb0 : B0 = ECDSAAdd.regValue t st.basis % 2 ^ 127 := (regValue_take_drop t 127 st.basis (by omega)).1
          rw [hb0, hcomp]
          have hmod_lt : T % 2 ^ 255 < 2 ^ 255 := Nat.mod_lt _ (Nat.two_pow_pos 255)
          have hq_lt : (T % 2 ^ 255) / 2 ^ 127 < 2 ^ 128 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 127), show 2 ^ 128 * 2 ^ 127 = 2 ^ 255 by norm_num]; exact hmod_lt
          have hdiv := Nat.div_add_mod (T % 2 ^ 255) (2 ^ 127)
          have hmm : (T % 2 ^ 255) % 2 ^ 127 = T % 2 ^ 127 := Nat.mod_mod_of_dvd T ⟨2 ^ 128, by norm_num⟩
          have hmul : 2 ^ 127 * (2 ^ 128 - 1 - (T % 2 ^ 255) / 2 ^ 127) = 2 ^ 255 - 2 ^ 127 - 2 ^ 127 * ((T % 2 ^ 255) / 2 ^ 127) := by
            have h1 : 2 ^ 127 * (2 ^ 128 - 1) = 2 ^ 255 - 2 ^ 127 := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]; norm_num
            rw [Nat.mul_sub_left_distrib, h1]
          have hle : 2 ^ 127 * ((T % 2 ^ 255) / 2 ^ 127) + 2 ^ 127 ≤ 2 ^ 255 := by
            have := Nat.mul_le_mul_left (2 ^ 127) (Nat.succ_le_of_lt hq_lt)
            rw [Nat.mul_succ, show 2 ^ 127 * 2 ^ 128 = 2 ^ 255 by norm_num] at this; exact this
          have hlt127 : T % 2 ^ 127 < 2 ^ 127 := Nat.mod_lt _ (Nat.two_pow_pos 127)
          have heq : 2 ^ 255 - 1 - T % 2 ^ 255 = (2 ^ 127 - 1 - T % 2 ^ 127) + 2 ^ 127 * (2 ^ 128 - 1 - (T % 2 ^ 255) / 2 ^ 127) := by omega
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hT128 : T % 2 ^ 128 = cIn.toNat + 2 * A0 := by
          have hd := Nat.div_add_mod (ECDSAAdd.regValue s st.basis) (2 ^ 127)
          have hc_le : cIn.toNat ≤ 1 := by cases cIn <;> decide
          rw [hT_split, show cIn.toNat + 2 * ECDSAAdd.regValue s st.basis =
              (cIn.toNat + 2 * A0) + 2 ^ 128 * (ECDSAAdd.regValue s st.basis / 2 ^ 127) by
            rw [hA0_eq, show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num]; linarith,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        set b127 := (T / 2 ^ 127) % 2
        have hb127_eq : T % 2 ^ 128 = T % 2 ^ 127 + 2 ^ 127 * b127 := by
          have h1 := Nat.div_add_mod T (2 ^ 127)
          have h2 := Nat.div_add_mod (T / 2 ^ 127) 2
          have hlt127 := Nat.mod_lt T (Nat.two_pow_pos 127)
          have hlt2 : b127 < 2 := Nat.mod_lt _ (by decide)
          have hTeq : T = (T % 2 ^ 127 + 2 ^ 127 * b127) + 2 ^ 128 * (T / 2 ^ 127 / 2) := by
            have h128 : (2 ^ 128 : Nat) = 2 ^ 127 * 2 := by norm_num
            dsimp only [b127]; linarith
          conv_lhs => rw [hTeq]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hlt127 := Nat.mod_lt T (Nat.two_pow_pos 127)
        have hlt2 : b127 < 2 := Nat.mod_lt _ (by decide)
        have hc_le : cIn.toNat ≤ 1 := by cases cIn <;> decide
        exact chunk_cmp_exact_comp 127 ck A0 B0 cIn.toNat b127 hck1 (by omega) hA0_lt (by omega)
          (by omega) (fun h0 => by omega) (fun h1 => by omega)
    rw [htg4, hbc3, hst1_bc0, htd, hsd]; simp only [controlValue, Bool.true_and, hcmp, Bool.xor_self]
  dsimp only; rw [hrun_eq]
  refine ⟨hp4.trans (hp3.trans (h2_eq.1.trans (hp1.trans h0_eq.1))), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append, List.mem_singleton, not_or] at hq
    by_cases hqbc : q = bc0
    · subst q; rw [hst4_bc0, hcar0 bc0 hbc0_mem]
    · by_cases hqc : q = cin0
      · subst q; rw [hfr4 cin0 hqbc, hst3_cin0, hcin0_0]
      · exact (hfr4 q hqbc).trans ((hfr3 q (by simp [hnot_t1 q hq.1, hq.2])).trans
          ((h2_eq.2.2 q hqc).trans ((hfr1 q (by simp [hnot_t0 q hq.1, hqbc])).trans (h0_eq.2.2 q hqc))))
  · have hsp_t : t ++ [ov] = t0 ++ (t1 ++ [ov]) := by rw [← List.append_assoc, List.take_append_drop]
    have hsp_s : s = s0 ++ s1 := (List.take_append_drop 127 s).symm
    have hsp_t' : t = t0 ++ t1 := (List.take_append_drop 127 t).symm
    have ht0_4 : ECDSAAdd.regValue t0 st4.basis = (A0 + B0 + cIn.toNat) % 2 ^ 127 := by
      rw [← hst3_t0]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      exact hfr4 q (fun e => hnot_t bc0 (by simp [hbc0_mem]) (e ▸ List.mem_of_mem_take hq))
    have ht1_4 : ECDSAAdd.regValue (t1 ++ [ov]) st4.basis = A1 + B1 + (st1.basis bc0).toNat := by
      rw [← hst3_val]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      refine hfr4 q (fun e => ?_)
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hm | rfl
      · exact hnot_t bc0 (by simp [hbc0_mem]) (e ▸ List.mem_of_mem_drop hm)
      · exact hcar_ne_o bc0 hbc0_mem e.symm
    change ECDSAAdd.regValue (t ++ [ov]) st4.basis = ECDSAAdd.regValue s st.basis + ECDSAAdd.regValue t st.basis + cIn.toNat
    rw [hsp_t, regValue_append, ht0_l, ht0_4, ht1_4]
    conv_rhs => rw [hsp_s, regValue_append, hs0_l, hsp_t', regValue_append, ht0_l]
    change (A0 + B0 + cIn.toNat) % 2 ^ 127 + 2 ^ 127 * (A1 + B1 + (st1.basis bc0).toNat) = (A0 + 2 ^ 127 * A1) + (B0 + 2 ^ 127 * B1) + cIn.toNat
    rw [hst1_t0] at hst1_val; omega

end WR2ATwoChunk


/-! ### Slots, physicality, wires for `wChunkedAdd2`, `wChunkedAdd2_255`, `pmAddHalve2`, `pmDoubleAdd2`,
    and exact single-scalar failure cardinality bounds (`GoodPMAddHalve2`, `GoodPMDoubleAdd2`)! -/

namespace WR2ATwoChunk
open ECDSAAdd ECDSAAdd.Arithmetic

theorem wChunkedAdd2_slots (src tgt carry : List Wire) (ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 128) (hck : ck ≤ 80) :
    ECDSAAdd.Challenge.gateSlots (wChunkedAdd2 src tgt carry ov ck) ≤
      12 * 259 + (12 * ck + 4) := by
  have ha0 := addInPlaceCout0_slots (src.take 128) (tgt.take 128) (carry.take 127) (carry.getD 127 0)
  have ha1 := addInPlaceCout_slots (src.drop 128) (tgt.drop 128) (carry.take 127) (carry.getD 127 0) ov
  have hc0 := ECDSAAdd.Baselines.compareLt_gateSlots_le none ((tgt.take 128).drop (128 - ck)) ((src.take 128).drop (128 - ck))
    (carry.take ck) (carry.getD 126 0) (carry.getD 127 0)
  simp only [wChunkedAdd2, ECDSAAdd.Challenge.gateSlots_append]
  simp only [List.length_take, List.length_drop, hs, ht, hc] at ha0 ha1 hc0
  omega

theorem wChunkedAdd2_physical (src tgt carry : List Wire) (ov : Wire) (ck : Nat)
    (hc : carry.length = 128) (hck : ck ≤ 80)
    (hnd : (ov :: (src ++ tgt ++ carry)).Nodup) :
    GatePhysical (wChunkedAdd2 src tgt carry ov ck) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hnd0 : (carry.getD 127 0 :: (src.take 128 ++ tgt.take 128 ++ carry.take 127)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.take_sublist 128 src).count_le u
    have h2 := (List.take_sublist 128 tgt).count_le u
    have h3 := count_take_add_127_le carry hc u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd1 : (carry.getD 127 0 :: ov :: (src.drop 128 ++ tgt.drop 128 ++ carry.take 127)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.drop_sublist 128 src).count_le u
    have h2 := (List.drop_sublist 128 tgt).count_le u
    have h3 := count_take_add_127_le carry hc u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd2 : (carry.getD 127 0 :: carry.getD 126 0 :: ((tgt.take 128).drop (128 - ck) ++ (src.take 128).drop (128 - ck) ++ carry.take ck)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.drop_sublist (128 - ck) (tgt.take 128)).trans (List.take_sublist 128 tgt)).count_le u
    have h2 := ((List.drop_sublist (128 - ck) (src.take 128)).trans (List.take_sublist 128 src)).count_le u
    have h3 := count_take_add_126_127_le carry ck hc hck u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  simp only [wChunkedAdd2, gatePhysical_append]
  exact ⟨⟨addInPlaceCout0_physical _ _ _ _ hnd0,
    addInPlaceCout_physical _ _ _ _ _ hnd1⟩,
    ECDSAAdd.Arithmetic.compareLt_physical none _ _ _ _ _ hnd2 (by simp)⟩

theorem wChunkedAdd2_wires (src tgt carry : List Wire) (ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 128) (hck : ck ≤ 80) :
    ECDSAAdd.wires (wChunkedAdd2 src tgt carry ov ck) ⊆ (ov :: (src ++ tgt ++ carry)).toFinset := by
  have h126 : carry.getD 126 0 ∈ carry := by
    have hlt : 126 < carry.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  have h127 : carry.getD 127 0 ∈ carry := by
    have hlt : 127 < carry.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  have ha0 := addInPlaceCout0_wires (src.take 128) (tgt.take 128) (carry.take 127) (carry.getD 127 0)
  have ha1 := addInPlaceCout_wires (src.drop 128) (tgt.drop 128) (carry.take 127) (carry.getD 127 0) ov
  have hc0 := (compareLt_wires none ((tgt.take 128).drop (128 - ck)) ((src.take 128).drop (128 - ck))
    (carry.take ck) (carry.getD 126 0) (carry.getD 127 0) (by simp [hs, ht]) (by simp [ht, hc]; omega)).1
  intro w hw
  simp only [wChunkedAdd2, ECDSAAdd.wires_append, Finset.mem_union] at hw
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
  rcases hw with (h | h) | h
  · have hm := ha0 h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | ((h1 | h1) | h1)
    · exact Or.inr (Or.inr h127)
    · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take h1)))
    · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take h1)))
    · exact Or.inr (Or.inr (List.mem_of_mem_take h1))
  · have hm := ha1 h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | ((h1 | h1) | h1)
    · exact Or.inr (Or.inr h127)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop h1)))
    · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop h1)))
    · exact Or.inr (Or.inr (List.mem_of_mem_take h1))
  · rw [hc0] at h; simp only [Option.toList, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | ((h1 | h1) | h1)
    · exact Or.inr (Or.inr h127)
    · exact Or.inr (Or.inr h126)
    · exact Or.inr (Or.inl (Or.inr (List.mem_of_mem_take (List.mem_of_mem_drop h1))))
    · exact Or.inr (Or.inl (Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop h1))))
    · exact Or.inr (Or.inr (List.mem_of_mem_take h1))

theorem wChunkedAdd2_255_slots (sign : Wire) (src tgt carry : List Wire) (cin0 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 127) (hck : ck ≤ 80) :
    ECDSAAdd.Challenge.gateSlots (wChunkedAdd2_255 sign src tgt carry cin0 ov ck) ≤
      12 * 259 + (12 * ck + 4) := by
  have ha0 := addInPlaceCout_slots ((src.drop 1).take 127) ((tgt.drop 1).take 127) (carry.take 126) cin0 (carry.getD 126 0)
  have ha1 := addInPlaceCout_slots ((src.drop 1).drop 127) ((tgt.drop 1).drop 127) (carry.take 126 ++ [cin0]) (carry.getD 126 0) ov
  have hc0 := ECDSAAdd.Baselines.compareLt_gateSlots_le none (((tgt.drop 1).take 127).drop (127 - ck))
    (((src.drop 1).take 127).drop (127 - ck)) (carry.take ck) cin0 (carry.getD 126 0)
  have h1 : ECDSAAdd.Challenge.gateSlots [Instr.CCX sign (src.headD 0) cin0] = 1 := rfl
  have h2 : ECDSAAdd.Challenge.gateSlots [Instr.measureX cin0 ([] : List Correction) ([Correction.CZ sign (src.headD 0)])] = 2 := rfl
  simp only [wChunkedAdd2_255, ECDSAAdd.Challenge.gateSlots_append, h1, h2]
  simp only [List.length_take, List.length_drop, hs, ht, hc] at ha0 ha1 hc0
  omega

theorem wChunkedAdd2_255_physical (sign : Wire) (src tgt carry : List Wire) (cin0 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (hc : carry.length = 127) (hck : ck ≤ 80)
    (hnd : (sign :: cin0 :: ov :: (src ++ tgt ++ carry)).Nodup) :
    GatePhysical (wChunkedAdd2_255 sign src tgt carry cin0 ov ck) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons _ _ => exact List.mem_cons_self
  have hsc : sign ≠ cin0 := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hss0 : sign ≠ src.headD 0 := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [← e] at h1; have h2 := hcnt sign
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hs0c : src.headD 0 ≠ cin0 := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt cin0
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd0 : (cin0 :: carry.getD 126 0 :: ((src.drop 1).take 127 ++ (tgt.drop 1).take 127 ++ carry.take 126)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.take_sublist 127 (src.drop 1)).trans (List.drop_sublist 1 src)).count_le u
    have h2 := ((List.take_sublist 127 (tgt.drop 1)).trans (List.drop_sublist 1 tgt)).count_le u
    have h3 := count_take_add_126_le carry hc u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd1 : (carry.getD 126 0 :: ov :: ((src.drop 1).drop 127 ++ (tgt.drop 1).drop 127 ++ (carry.take 126 ++ [cin0]))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.drop_sublist 127 (src.drop 1)).trans (List.drop_sublist 1 src)).count_le u
    have h2 := ((List.drop_sublist 127 (tgt.drop 1)).trans (List.drop_sublist 1 tgt)).count_le u
    have h3 := count_take_add_126_le carry hc u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd2 : (carry.getD 126 0 :: cin0 :: (((tgt.drop 1).take 127).drop (127 - ck) ++ ((src.drop 1).take 127).drop (127 - ck) ++ carry.take ck)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := ((List.drop_sublist (127 - ck) ((tgt.drop 1).take 127)).trans ((List.take_sublist 127 (tgt.drop 1)).trans (List.drop_sublist 1 tgt))).count_le u
    have h2 := ((List.drop_sublist (127 - ck) ((src.drop 1).take 127)).trans ((List.take_sublist 127 (src.drop 1)).trans (List.drop_sublist 1 src))).count_le u
    have h3 := count_take_add_126_le carry hc u
    have h4 : (carry.take ck).count u ≤ (carry.take 126).count u := by
      have htk : carry.take ck = (carry.take 126).take ck := by rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htk]; exact (List.take_sublist ck (carry.take 126)).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  simp only [wChunkedAdd2_255, gatePhysical_append]
  refine ⟨⟨⟨⟨?_, addInPlaceCout_physical _ _ _ _ _ hnd0⟩, ?_⟩, addInPlaceCout_physical _ _ _ _ _ hnd1⟩,
    ECDSAAdd.Arithmetic.compareLt_physical none _ _ _ _ _ hnd2 (by simp)⟩
  · intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact ⟨hsc, hs0c⟩
  · intro i hi; simp at hi; subst hi; trivial

theorem wChunkedAdd2_255_wires (sign : Wire) (src tgt carry : List Wire) (cin0 ov : Wire) (ck : Nat)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 127) (hck : ck ≤ 80) :
    ECDSAAdd.wires (wChunkedAdd2_255 sign src tgt carry cin0 ov ck) ⊆
      (sign :: cin0 :: ov :: (src ++ tgt ++ carry)).toFinset := by
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons _ _ => exact List.mem_cons_self
  have h126 : carry.getD 126 0 ∈ carry := by
    have hlt : 126 < carry.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  have ha0 := addInPlaceCout_wires ((src.drop 1).take 127) ((tgt.drop 1).take 127) (carry.take 126) cin0 (carry.getD 126 0)
  have ha1 := addInPlaceCout_wires ((src.drop 1).drop 127) ((tgt.drop 1).drop 127) (carry.take 126 ++ [cin0]) (carry.getD 126 0) ov
  have hc0 := (compareLt_wires none (((tgt.drop 1).take 127).drop (127 - ck)) (((src.drop 1).take 127).drop (127 - ck))
    (carry.take ck) cin0 (carry.getD 126 0) (by simp [hs, ht]) (by simp [ht, hc]; omega)).1
  intro w hw
  simp only [wChunkedAdd2_255, ECDSAAdd.wires_append, Finset.mem_union] at hw
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
  rcases hw with (((h | h) | h) | h) | h
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp only [hs0_mem, true_or, or_true]
  · have hm := ha0 h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | ((h1 | h1) | h1)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h126)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h1))))
  · simp only [ECDSAAdd.wires, Instr.wires, correctionWires, List.foldr, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at h
    rcases h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl hs0_mem))))
  · have hm := ha1 h; simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | ((h1 | h1) | (h1 | rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h126)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_drop h1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_drop h1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h1))))
    · exact Or.inr (Or.inl rfl)
  · rw [hc0] at h; simp only [Option.toList, List.nil_append, List.mem_toFinset, List.mem_cons, List.mem_append] at h
    rcases h with rfl | rfl | ((h1 | h1) | h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h126)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h1)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_drop h1)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_take h1))))

end WR2ATwoChunk

/-!
WR 2A Part 2b: `pmAddHalve2` and `pmDoubleAdd2` counts, slots, physicality, wires,
and exact single-scalar failure cardinality bounds (`GoodPMAddHalve2`, `GoodPMAddHalveTerm2`, `GoodPMDoubleAdd2`).
Note: at `ck2 = ck - 1`, `GoodChunkedAdd2 (ck - 1)` has bad set size `≤ 2^(256 - (ck - 1)) = 2 * 2^(256 - ck)`,
matching `pmDivTickBadBound ck fk fw` and `pmMulTickBadBound ck fk fw` EXACTLY!
-/

namespace WR2ATwoChunk
open ECDSAAdd ECDSAAdd.Arithmetic

theorem pmAddHalve2_counts (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 80) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 82)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123) :
    toffoliCount (pmAddHalve2 ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) =
      256 + ck + 3 + (fw - 2) + fk ∧
    measurementCount (pmAddHalve2 ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) =
      254 + ck + 3 + (fw - 2) + fk := by
  have hnot := ctrlNotReg_counts sign tgt
  have hadd := wChunkedAdd2_counts src tgt (carry ++ [par, nsP, sP, minusF, plus2F]) ov ck hs ht (by simp [hc]) hck
  have hfold := pmFoldSelected_counts (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
    (by simp [ht]; omega) (by simp [ht, hc]; omega)
  have hcmp := compareLt_counts none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
    (by simp [ht, hs]) (by simp [hs, hc]; omega)
  have hrot := rotate_counts (tgt ++ [par])
  have hc1 := andCompute_counts sign par nsP
  have hc2 := andCompute_counts ov nsP minusF
  have hc3 := andCompute_counts ov sP plus2F
  have hu1 := andUncompute_counts ov sP plus2F
  have hu2 := andUncompute_counts ov nsP minusF
  have hu3 := andUncompute_counts sign par nsP
  simp only [pmAddHalve2, toffoliCount_append, measurementCount_append,
    hnot.1, hnot.2, hadd.1, hadd.2, hfold.1, hfold.2, hcmp.1, hcmp.2.1, hrot.1, hrot.2.1,
    hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2, hu1.1, hu1.2, hu2.1, hu2.2, hu3.1, hu3.2,
    toffoliCount, measurementCount, List.length_take, List.length_drop, hs, ht, hc,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 123 by omega), Nat.min_eq_left (show fk ≤ 123 by omega)]
  omega

theorem pmAddHalve2_slots (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 80) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 82)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123) :
    ECDSAAdd.Challenge.gateSlots (pmAddHalve2 ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) ≤
      1286 + 24 * ck + 17 * fw + 12 * fk + 3088 + 771 + 40 := by
  have hnot := ctrlNotReg_slots sign tgt
  have hadd := wChunkedAdd2_slots src tgt (carry ++ [par, nsP, sP, minusF, plus2F]) ov ck hs ht (by simp [hc]) hck
  have hfold := pmFoldSelected_slots (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
    (by simp [ht, hc]; omega)
  have hcmp := ECDSAAdd.Baselines.compareLt_gateSlots_le none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
  have hrot := (rotate_slots (tgt ++ [par])).1
  simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton, ht, hs, hc,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 123 by omega)] at hnot hfold hcmp hrot
  simp only [pmAddHalve2, ECDSAAdd.Challenge.gateSlots_append, hnot, andCompute_slots, andUncompute_slots]
  have hx1 : ECDSAAdd.Challenge.gateSlots [Instr.CX (tgt.headD 0) par, Instr.X sign] = 2 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] = 4 := rfl
  have hx3 : ECDSAAdd.Challenge.gateSlots [Instr.X ov] = 1 := rfl
  have hx4 : ECDSAAdd.Challenge.gateSlots [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par] = 4 := rfl
  have hx5 : ECDSAAdd.Challenge.gateSlots [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] = 4 := rfl
  have hx6 : ECDSAAdd.Challenge.gateSlots [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] = 4 := rfl
  have hx7 : ECDSAAdd.Challenge.gateSlots [Instr.X sign, Instr.CX ov par, Instr.CX sign par] = 3 := rfl
  rw [hx1, hx2, hx3, hx4, hx5, hx6, hx7]
  omega

theorem pmAddHalve2_physical (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 80) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 82)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123)
    (hnd : (sign :: ov :: par :: nsP :: sP :: minusF :: plus2F :: (src ++ tgt ++ carry)).Nodup) :
    GatePhysical (pmAddHalve2 ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) := by
  have hcnt := List.nodup_iff_count.mp hnd
  have h0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have h0_ne_par : tgt.headD 0 ≠ par := fun e => by
    have h1 := List.count_pos_iff.mpr h0_mem; rw [e] at h1; have h2 := hcnt par
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsign_not_tgt : sign ∉ tgt := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt sign
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_add : (ov :: (src ++ tgt ++ (carry ++ [par, nsP, sP, minusF, plus2F]))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_fold : (par :: plus2F :: minusF :: nsP :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_cmp : (ov :: nsP :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_rot : (tgt ++ [par]).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hd_sp : sign ≠ par := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sn : sign ≠ nsP := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pn : par ≠ nsP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ps : par ≠ sP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ns : nsP ≠ sP := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_on : ov ≠ nsP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_om : ov ≠ minusF := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_nm : nsP ≠ minusF := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_os : ov ≠ sP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op2 : ov ≠ plus2F := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2 : sP ≠ plus2F := by intro e; subst e; have := hcnt sP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp : minusF ≠ par := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op : ov ≠ par := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  simp only [pmAddHalve2, gatePhysical_append, and_assoc]
  refine ⟨
    ctrlNotReg_physical sign tgt hsign_not_tgt,
    wChunkedAdd2_physical src tgt (carry ++ [par, nsP, sP, minusF, plus2F]) ov ck (by simp [hc]) hck hnd_add,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact h0_ne_par; trivial,
    andCompute_physical sign par nsP (by simp [hd_sp, hd_sn, hd_pn]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; trivial; exact hd_ps; exact hd_ns; trivial,
    andCompute_physical ov nsP minusF (by simp [hd_on, hd_om, hd_nm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial,
    andCompute_physical ov sP plus2F (by simp [hd_os, hd_op2, hd_sp2]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; exact hd_ns; exact hd_ps; exact hd_sp; exact hd_mp,
    pmFoldSelected_physical (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP hnd_fold,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; exact hd_mp; exact hd_sp; exact hd_ps; exact hd_ns,
    andUncompute_physical ov sP plus2F (by simp [hd_os, hd_op2, hd_sp2]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial,
    andUncompute_physical ov nsP minusF (by simp [hd_on, hd_om, hd_nm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; trivial; exact hd_ps; exact hd_ns; trivial,
    andUncompute_physical sign par nsP (by simp [hd_sp, hd_sn, hd_pn]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl; trivial; exact hd_op; exact hd_sp,
    YBlinding.compareLt_physical none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov hnd_cmp (by simp),
    ctrlNotReg_physical sign tgt hsign_not_tgt,
    (PMFusedCells.rotate_physical (tgt ++ [par]) hnd_rot).1⟩

theorem pmAddHalve2_wires (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 80) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 82)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123) :
    ECDSAAdd.wires (pmAddHalve2 ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) ⊆
      (sign :: ov :: par :: nsP :: sP :: minusF :: plus2F :: (src ++ tgt ++ carry)).toFinset := by
  have h0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hnot := ctrlNotReg_wires sign tgt
  have hadd := wChunkedAdd2_wires src tgt (carry ++ [par, nsP, sP, minusF, plus2F]) ov ck hs ht (by simp [hc]) hck
  have hfold := pmFoldSelected_wires (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
  have hcmp := (ECDSAAdd.Arithmetic.compareLt_wires none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
    (by simp [ht, hs]) (by simp [hs, hc]; omega)).1
  have hrot := (PMFusedCells.rotate_wires (tgt ++ [par])).1
  intro u hu
  simp only [pmAddHalve2, ECDSAAdd.wires_append, Finset.mem_union, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have := hnot h; simp at this ⊢; tauto
  · have := hadd h; simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, h0_mem, true_or, or_true]
  · have := andCompute_wires sign par nsP h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andCompute_wires ov nsP minusF h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andCompute_wires ov sP plus2F h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := hfold h
    have ht1 : u ∈ tgt.take fw → u ∈ tgt := List.mem_of_mem_take
    have hc1 : u ∈ carry.take (fw - 2) → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andUncompute_wires ov sP plus2F h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andUncompute_wires ov nsP minusF h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := andUncompute_wires sign par nsP h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · rw [hcmp] at h
    have ht1 : u ∈ tgt.drop (256 - fk) → u ∈ tgt := List.mem_of_mem_drop
    have hs1 : u ∈ src.drop (256 - fk) → u ∈ src := List.mem_of_mem_drop
    have hc1 : u ∈ carry.take fk → u ∈ carry := List.mem_of_mem_take
    simp at h ⊢; tauto
  · have := hnot h; simp at this ⊢; tauto
  · have := hrot h; simp at this ⊢; tauto

theorem pmDoubleAdd2_counts (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 81)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123) :
    toffoliCount (pmDoubleAdd2 ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) =
      256 + ck + 3 + (fw - 2) + fk ∧
    measurementCount (pmDoubleAdd2 ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) =
      254 + ck + 3 + (fw - 2) + fk := by
  have hrot := rotate_counts tgt
  have hnot1 := ctrlNotReg_counts sign (tgt.drop 1)
  have hadd := wChunkedAdd2_255_counts sign src tgt (carry ++ [routed, minusF, plus2F, firstC]) dOut addOut ck hs ht (by simp [hc]) hck
  have hfold := pmFoldSelected_counts (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
    (by simp [ht]; omega) (by simp [ht, hc]; omega)
  have hcmp := compareLt_counts none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
    (by simp [ht, hs]) (by simp [hs, hc]; omega)
  have hnot2 := ctrlNotReg_counts sign tgt
  have hc1 := andCompute_counts dOut (carry.getLastD 0) routed
  have hc2 := andCompute_counts routed sign minusF
  have hc3 := andCompute_counts (tgt.headD 0) (carry.getLastD 0) firstC
  have hu1 := andUncompute_counts (tgt.headD 0) (carry.getLastD 0) firstC
  have hu2 := andUncompute_counts routed sign minusF
  have hu3 := andUncompute_counts dOut (carry.getLastD 0) routed
  simp only [pmDoubleAdd2, toffoliCount_append, measurementCount_append,
    hrot.2.2.1, hrot.2.2.2, hnot1.1, hnot1.2, hadd.1, hadd.2, hfold.1, hfold.2, hcmp.1, hcmp.2.1, hnot2.1, hnot2.2,
    hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2, hu1.1, hu1.2, hu2.1, hu2.2, hu3.1, hu3.2,
    toffoliCount, measurementCount, List.length_take, List.length_drop, hs, ht, hc,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 123 by omega), Nat.min_eq_left (show fk ≤ 123 by omega)]
  omega

theorem pmDoubleAdd2_slots (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 81)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123) :
    ECDSAAdd.Challenge.gateSlots (pmDoubleAdd2 ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) ≤
      1286 + 24 * ck + 17 * fw + 12 * fk + 3088 + 771 + 60 := by
  have hrot := (rotate_slots tgt).2
  have hnot1 := ctrlNotReg_slots sign (tgt.drop 1)
  have hadd := wChunkedAdd2_255_slots sign src tgt (carry ++ [routed, minusF, plus2F, firstC]) dOut addOut ck hs ht (by simp [hc]) hck
  have hfold := pmFoldSelected_slots (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
    (by simp [ht, hc]; omega)
  have hcmp := ECDSAAdd.Baselines.compareLt_gateSlots_le none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
  have hnot2 := ctrlNotReg_slots sign tgt
  simp only [List.length_take, List.length_drop, ht, hs, hc,
    Nat.min_eq_left (show fw ≤ 256 by omega), Nat.min_eq_left (show fk ≤ 256 by omega),
    Nat.min_eq_left (show fw - 2 ≤ 123 by omega)] at hrot hnot1 hfold hcmp hnot2
  simp only [pmDoubleAdd2, ECDSAAdd.Challenge.gateSlots_append, hnot1, hnot2, andCompute_slots, andUncompute_slots]
  have hx1 : ECDSAAdd.Challenge.gateSlots [Instr.CX (tgt.headD 0) dOut, Instr.CX dOut (tgt.headD 0), Instr.CX sign (tgt.headD 0), Instr.CX (src.headD 0) (tgt.headD 0)] = 4 := rfl
  have hx2 : ECDSAAdd.Challenge.gateSlots [Instr.CX sign (carry.getLastD 0), Instr.CX addOut (carry.getLastD 0)] = 2 := rfl
  have hx3 : ECDSAAdd.Challenge.gateSlots [Instr.CX addOut (carry.getLastD 0), Instr.CX sign (carry.getLastD 0)] = 2 := rfl
  have hx4 : ECDSAAdd.Challenge.gateSlots [Instr.CX routed plus2F, Instr.CX minusF plus2F] = 2 := rfl
  have hx5 : ECDSAAdd.Challenge.gateSlots [Instr.CX dOut (carry.getLastD 0), Instr.CX addOut (carry.getLastD 0)] = 2 := rfl
  have hx6 : ECDSAAdd.Challenge.gateSlots [Instr.CX addOut (carry.getLastD 0), Instr.CX dOut (carry.getLastD 0)] = 2 := rfl
  have hx7 : ECDSAAdd.Challenge.gateSlots [Instr.CX dOut addOut, Instr.CX minusF addOut] = 2 := rfl
  have hx8 : ECDSAAdd.Challenge.gateSlots [Instr.CX minusF addOut, Instr.CX dOut addOut, Instr.CX dOut (carry.getLastD 0), Instr.CX addOut (carry.getLastD 0), Instr.CX (carry.getLastD 0) (tgt.headD 0)] = 5 := rfl
  have hx9 : ECDSAAdd.Challenge.gateSlots [Instr.CX (carry.getLastD 0) (tgt.headD 0), Instr.CX dOut (carry.getLastD 0), Instr.CX addOut (carry.getLastD 0), Instr.CX minusF plus2F, Instr.CX routed plus2F] = 5 := rfl
  have hx10 : ECDSAAdd.Challenge.gateSlots [Instr.CX (tgt.headD 0) dOut, Instr.CX sign dOut, Instr.CX (src.headD 0) dOut, Instr.CX addOut dOut] = 4 := rfl
  rw [hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10]
  omega

/-- Goodness predicate for `pmAddHalve2` (`GoodChunkedAdd2` replacing `GoodChunkedAdd3`). -/
def GoodPMAddHalve2 (ck fk fw : Nat) (sign : Bool) (T S : Nat) : Prop :=
  let T1 := if sign then 2 ^ 256 - 1 - T else T
  let sumLo := (T1 + S) % 2 ^ 256
  let ov := decide (2 ^ 256 ≤ T1 + S)
  let par := decide (sumLo % 2 = 1)
  let nsP := (!sign) && par
  let sP := par ^^ nsP
  let minusF := (!ov) && nsP
  let plus2F := ov && sP
  let plusF := par ^^ sign ^^ minusF
  GoodChunkedAdd2 ck T1 ∧
  (minusF = true → cNat ≤ sumLo % 2 ^ fw) ∧
  ((plusF = true → sumLo % 2 ^ fw + cNat < 2 ^ fw) ∧
   (plus2F = true → sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw)) ∧
  cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 ∧
  cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256

/-- Terminal-tick goodness predicate for `pmAddHalve2`. -/
def GoodPMAddHalveTerm2 (ck fk : Nat) (T : Nat) : Prop :=
  (T % 2 ^ 128) + 2 ^ (127 - ck) < 2 ^ 128 ∧
  T + 2 ^ (255 - fk) < 2 ^ 256

/-- Goodness predicate for `pmDoubleAdd2` (`GoodChunkedAdd2` replacing `GoodChunkedAdd3`). -/
def GoodPMDoubleAdd2 (ck fk fw : Nat) (sign : Bool) (T S : Nat) : Prop :=
  let dOut := decide (2 ^ 255 ≤ T)
  let Tdbl := (2 * T) % 2 ^ 256
  let T1 := if sign then 2 ^ 256 - 1 - Tdbl else Tdbl
  let sumLo := (T1 + S) % 2 ^ 256
  let addOut := decide (2 ^ 256 ≤ T1 + S)
  let routed := dOut && (sign ^^ addOut)
  let minusF := routed && sign
  let plus2F := routed ^^ minusF
  let plusF := addOut ^^ dOut ^^ minusF
  GoodChunkedAdd2 ck T1 ∧
  (minusF = true → cNat ≤ sumLo % 2 ^ fw) ∧
  ((plusF = true → sumLo % 2 ^ fw + cNat < 2 ^ fw) ∧
   (plus2F = true → sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw)) ∧
  cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 ∧
  cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256

/-- Exact bad cardinality of `GoodChunkedAdd2 ck2` on `Fin (2^256)`: `≤ 2^(256 - ck2)`. -/
theorem goodChunkedAdd2_bad_card {ck2 : Nat} (hck : ck2 ≤ 128) :
    (Finset.univ.filter (fun x : Fin (2 ^ 256) => ¬ GoodChunkedAdd2 ck2 x.val)).card ≤ 2 ^ (256 - ck2) := by
  let S := Finset.univ.filter (fun x : Fin (2 ^ 256) => ¬ GoodChunkedAdd2 ck2 x.val)
  let R : Finset (Nat × Nat) := Finset.range (2 ^ 128) ×ˢ Finset.range (2 ^ (128 - ck2))
  let f : Fin (2 ^ 256) → Nat × Nat := fun x =>
    (x.val / 2 ^ 128, x.val % 2 ^ 128 - (2 ^ 128 - 2 ^ (128 - ck2)))
  have hge : ∀ x ∈ S, 2 ^ 128 - 2 ^ (128 - ck2) ≤ x.val % 2 ^ 128 := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, GoodChunkedAdd2, not_lt] at hx
    have hpow : 2 ^ (128 - ck2) * 2 ^ ck2 = 2 ^ 128 := by rw [← pow_add, Nat.sub_add_cancel hck]
    have h1 := Nat.mul_le_mul_left (2 ^ (128 - ck2)) hx
    have h2 : 2 ^ (128 - ck2) * (2 ^ ck2 - 1) = 2 ^ 128 - 2 ^ (128 - ck2) := by
      rw [Nat.mul_sub_left_distrib, hpow, Nat.mul_one]
    have h3 := Nat.div_mul_le_self (x.val % 2 ^ 128) (2 ^ (128 - ck2))
    rw [Nat.mul_comm] at h3; omega
  have hmaps : Set.MapsTo f (S : Set (Fin (2 ^ 256))) (R : Set (Nat × Nat)) := by
    intro x _
    simp only [Finset.mem_coe, R, Finset.mem_product, Finset.mem_range, f]
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)]; have := x.isLt; norm_num at this ⊢; omega
    · have hle : 2 ^ (128 - ck2) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 0 < 2 ^ (128 - ck2) := Nat.two_pow_pos _
      have hlt := Nat.mod_lt x.val (Nat.two_pow_pos 128)
      generalize 2 ^ (128 - ck2) = K at hle hpos ⊢; omega
  have hinj : Set.InjOn f (S : Set (Fin (2 ^ 256))) := by
    intro a ha b hb heq
    have hga := hge a ha; have hgb := hge b hb
    have hpair := Prod.mk.inj heq
    have hda := Nat.div_add_mod a.val (2 ^ 128)
    have hdb := Nat.div_add_mod b.val (2 ^ 128)
    exact Fin.ext (by omega)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  dsimp only [R] at hcard
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have hmul : 2 ^ 128 * 2 ^ (128 - ck2) = 2 ^ (256 - ck2) := by rw [← pow_add]; congr 1; omega
  exact hcard.trans_eq hmul

/-- Exact parity-restricted bad cardinality of `GoodChunkedAdd2 ck2` (for `pmDoubleAdd2`): `≤ 2^(255 - ck2)`. -/
theorem goodChunkedAdd2_bad_card_parity {ck2 : Nat} (hck : ck2 ≤ 127) (b0 : Nat) (hb0 : b0 < 2) :
    (Finset.univ.filter (fun x : Fin (2 ^ 256) => x.val % 2 = b0 ∧ ¬ GoodChunkedAdd2 ck2 x.val)).card ≤
      2 ^ (255 - ck2) := by
  let S := Finset.univ.filter (fun x : Fin (2 ^ 256) => x.val % 2 = b0 ∧ ¬ GoodChunkedAdd2 ck2 x.val)
  let R : Finset (Nat × Nat) := Finset.range (2 ^ 128) ×ˢ Finset.range (2 ^ (127 - ck2))
  let f : Fin (2 ^ 256) → Nat × Nat := fun x =>
    (x.val / 2 ^ 128, (x.val % 2 ^ 128 - (2 ^ 128 - 2 ^ (128 - ck2))) / 2)
  have hge : ∀ x ∈ S, 2 ^ 128 - 2 ^ (128 - ck2) ≤ x.val % 2 ^ 128 ∧ (x.val % 2 ^ 128) % 2 = b0 := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, GoodChunkedAdd2, not_lt] at hx
    have hpow : 2 ^ (128 - ck2) * 2 ^ ck2 = 2 ^ 128 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h1 := Nat.mul_le_mul_left (2 ^ (128 - ck2)) hx.2
    have h2 : 2 ^ (128 - ck2) * (2 ^ ck2 - 1) = 2 ^ 128 - 2 ^ (128 - ck2) := by
      rw [Nat.mul_sub_left_distrib, hpow, Nat.mul_one]
    have h3 := Nat.div_mul_le_self (x.val % 2 ^ 128) (2 ^ (128 - ck2))
    rw [Nat.mul_comm] at h3
    have hpar : (x.val % 2 ^ 128) % 2 = b0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 128)]; exact hx.1
    exact ⟨by omega, hpar⟩
  have hmaps : Set.MapsTo f (S : Set (Fin (2 ^ 256))) (R : Set (Nat × Nat)) := by
    intro x _
    simp only [Finset.mem_coe, R, Finset.mem_product, Finset.mem_range, f]
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)]; have := x.isLt; norm_num at this ⊢; omega
    · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      have h2 : 2 ^ (127 - ck2) * 2 = 2 ^ (128 - ck2) := by rw [← pow_succ]; congr 1; omega
      have hle : 2 ^ (128 - ck2) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 0 < 2 ^ (128 - ck2) := Nat.two_pow_pos _
      have hlt := Nat.mod_lt x.val (Nat.two_pow_pos 128)
      rw [h2]; generalize 2 ^ (128 - ck2) = K at hle hpos ⊢; omega
  have hev : (2 ^ 128 - 2 ^ (128 - ck2)) % 2 = 0 := by
    have h1 : 2 ^ 128 % 2 = 0 := by decide
    have h2 : 2 ^ (128 - ck2) % 2 = 0 := by
      have : 2 ^ (128 - ck2) = 2 * 2 ^ (127 - ck2) := by rw [← pow_succ']; congr 1; omega
      omega
    have hle : 2 ^ (128 - ck2) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hinj : Set.InjOn f (S : Set (Fin (2 ^ 256))) := by
    intro a ha b hb heq
    have hga := hge a ha; have hgb := hge b hb
    have hpair := Prod.mk.inj heq
    have hda := Nat.div_add_mod a.val (2 ^ 128)
    have hdb := Nat.div_add_mod b.val (2 ^ 128)
    exact Fin.ext (by omega)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  dsimp only [R] at hcard
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have hmul : 2 ^ 128 * 2 ^ (127 - ck2) = 2 ^ (255 - ck2) := by rw [← pow_add]; congr 1; omega
  exact hcard.trans_eq hmul

/-- Single-scalar terminal-tick 2-chunk bad cardinality (`≤ 2^(255 - ck2)`). -/
theorem goodPMAddHalveTerm2_chunk_bad_card {ck2 : Nat} (hck : ck2 ≤ 127) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ ((κ.val % 2 ^ 128) + 2 ^ (127 - ck2) < 2 ^ 128))).card ≤
      2 ^ (255 - ck2) := by
  let S := Finset.univ.filter (fun κ : ECDSAAdd.Fp => ¬ ((κ.val % 2 ^ 128) + 2 ^ (127 - ck2) < 2 ^ 128))
  let R : Finset (Nat × Nat) := Finset.range (2 ^ 128) ×ˢ Finset.range (2 ^ (127 - ck2))
  let f : ECDSAAdd.Fp → Nat × Nat := fun κ =>
    (κ.val / 2 ^ 128, κ.val % 2 ^ 128 - (2 ^ 128 - 2 ^ (127 - ck2)))
  have hmaps : Set.MapsTo f (S : Set ECDSAAdd.Fp) (R : Set (Nat × Nat)) := by
    intro κ _
    simp only [Finset.mem_coe, R, Finset.mem_product, Finset.mem_range, f]
    refine ⟨?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)]; have := (ZMod.val_lt κ).trans p_lt_two256; norm_num at this ⊢; omega
    · have hle : 2 ^ (127 - ck2) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 0 < 2 ^ (127 - ck2) := Nat.two_pow_pos _
      have hlt := Nat.mod_lt κ.val (Nat.two_pow_pos 128)
      generalize 2 ^ (127 - ck2) = K at hle hpos ⊢; omega
  have hinj : Set.InjOn f (S : Set ECDSAAdd.Fp) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
    have hpair := Prod.mk.inj heq
    have hda := Nat.div_add_mod a.val (2 ^ 128)
    have hdb := Nat.div_add_mod b.val (2 ^ 128)
    exact ZMod.val_injective _ (by omega)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  dsimp only [R] at hcard
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have hmul : 2 ^ 128 * 2 ^ (127 - ck2) = 2 ^ (255 - ck2) := by rw [← pow_add]; congr 1; omega
  exact hcard.trans_eq hmul

end WR2ATwoChunk

namespace WR2ATwoChunk
open ECDSAAdd ECDSAAdd.Arithmetic

theorem pmDoubleAdd2_physical (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 81)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123)
    (hnd : (sign :: addOut :: dOut :: routed :: minusF :: plus2F :: firstC :: (src ++ tgt ++ carry)).Nodup) :
    GatePhysical (pmDoubleAdd2 ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) := by
  have hcnt := List.nodup_iff_count.mp hnd
  let tmpBit := carry.getLastD 0
  have htmp_mem : tmpBit ∈ carry := getLastD_mem_of_pos carry (by omega)
  have ht0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons b _ => exact List.mem_cons_self
  have htmp_ne_head (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : u ≠ tmpBit := fun e => by
    have h1 := List.count_pos_iff.mpr htmp_mem; rw [← e] at h1; have h2 := hcnt u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
  have ht0_ne_tmp : tgt.headD 0 ≠ tmpBit := fun e => by
    have h1 := List.count_pos_iff.mpr ht0_mem; rw [e] at h1
    have h2 := List.count_pos_iff.mpr htmp_mem; have h3 := hcnt tmpBit
    simp only [List.count_cons, List.count_append] at h3; omega
  have ht0_ne_head (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : tgt.headD 0 ≠ u := fun e => by
    have h1 := List.count_pos_iff.mpr ht0_mem; rw [e] at h1; have h2 := hcnt u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
  have hs0_ne_t0 : src.headD 0 ≠ tgt.headD 0 := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1
    have h2 := List.count_pos_iff.mpr ht0_mem; have h3 := hcnt (tgt.headD 0)
    simp only [List.count_cons, List.count_append] at h3; omega
  have hs0_ne_d : src.headD 0 ≠ dOut := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt dOut
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hsign_not_tgt : sign ∉ tgt := fun hm => by
    have h1 := List.count_pos_iff.mpr hm; have h2 := hcnt sign
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hnd_rot : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_add : (sign :: dOut :: addOut :: (src ++ tgt ++ (carry ++ [routed, minusF, plus2F, firstC]))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hnd_fold : (addOut :: plus2F :: minusF :: firstC :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hnd_cmp : (addOut :: routed :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hd_dr : dOut ≠ routed := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rs : routed ≠ sign := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rm : routed ≠ minusF := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm : sign ≠ minusF := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rp2 : routed ≠ plus2F := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp2 : minusF ≠ plus2F := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_da : dOut ≠ addOut := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ma : minusF ≠ addOut := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sd : sign ≠ dOut := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hnd_t0_fc : [tgt.headD 0, tmpBit, firstC].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      ht0_ne_tmp, ht0_ne_head firstC (by simp), (htmp_ne_head firstC (by simp)).symm]
  simp only [pmDoubleAdd2, gatePhysical_append, and_assoc]
  refine ⟨
    (PMFusedCells.rotate_physical tgt hnd_rot).2,
    ctrlNotReg_physical sign (tgt.drop 1) (fun hm => hsign_not_tgt (List.mem_of_mem_drop hm)),
    wChunkedAdd2_255_physical sign src tgt (carry ++ [routed, minusF, plus2F, firstC]) dOut addOut ck hs (by simp [hc]) hck hnd_add,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; exact ht0_ne_head dOut (by simp); exact (ht0_ne_head dOut (by simp)).symm; exact (ht0_ne_head sign (by simp)).symm; exact hs0_ne_t0,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head sign (by simp); exact htmp_ne_head addOut (by simp),
    andCompute_physical dOut tmpBit routed (by simp [htmp_ne_head dOut (by simp), hd_dr, (htmp_ne_head routed (by simp)).symm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head addOut (by simp); exact htmp_ne_head sign (by simp),
    andCompute_physical routed sign minusF (by simp [hd_rs, hd_rm, hd_sm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact hd_rp2; exact hd_mp2,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head dOut (by simp); exact htmp_ne_head addOut (by simp),
    andCompute_physical (tgt.headD 0) tmpBit firstC hnd_t0_fc,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head addOut (by simp); exact htmp_ne_head dOut (by simp),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact hd_da; exact hd_ma,
    pmFoldSelected_physical (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC hnd_fold,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl; exact hd_ma; exact hd_da; exact htmp_ne_head dOut (by simp); exact htmp_ne_head addOut (by simp); exact ht0_ne_tmp.symm,
    andUncompute_physical (tgt.headD 0) tmpBit firstC hnd_t0_fc,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl; exact ht0_ne_tmp.symm; exact htmp_ne_head dOut (by simp); exact htmp_ne_head addOut (by simp); exact hd_mp2; exact hd_rp2,
    andUncompute_physical routed sign minusF (by simp [hd_rs, hd_rm, hd_sm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head sign (by simp); exact htmp_ne_head addOut (by simp),
    andUncompute_physical dOut tmpBit routed (by simp [htmp_ne_head dOut (by simp), hd_dr, (htmp_ne_head routed (by simp)).symm]),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl; exact htmp_ne_head addOut (by simp); exact htmp_ne_head sign (by simp),
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl; exact ht0_ne_head dOut (by simp); exact hd_sd; exact hs0_ne_d; exact hd_da.symm,
    YBlinding.compareLt_physical none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut hnd_cmp (by simp),
    ctrlNotReg_physical sign tgt hsign_not_tgt⟩

theorem pmDoubleAdd2_wires (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 81)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123) :
    ECDSAAdd.wires (pmDoubleAdd2 ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) ⊆
      (sign :: addOut :: dOut :: routed :: minusF :: plus2F :: firstC :: (src ++ tgt ++ carry)).toFinset := by
  have htmp_mem : carry.getLastD 0 ∈ carry := getLastD_mem_of_pos carry (by omega)
  have ht0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons b _ => exact List.mem_cons_self
  have hrot := (PMFusedCells.rotate_wires tgt).2
  have hnot1 := ctrlNotReg_wires sign (tgt.drop 1)
  have hnot2 := ctrlNotReg_wires sign tgt
  have hadd := wChunkedAdd2_255_wires sign src tgt (carry ++ [routed, minusF, plus2F, firstC]) dOut addOut ck hs ht (by simp [hc]) hck
  have hfold := pmFoldSelected_wires (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
  have hcmp := (ECDSAAdd.Arithmetic.compareLt_wires none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
    (by simp [ht, hs]) (by simp [hs, hc]; omega)).1
  intro u hu
  simp only [pmDoubleAdd2, ECDSAAdd.wires_append, Finset.mem_union, or_assoc] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have := hrot h; simp at this ⊢; tauto
  · have := hnot1 h
    simp only [List.mem_toFinset, List.mem_cons] at this
    have ht1 : u ∈ tgt.drop 1 → u ∈ tgt := List.mem_of_mem_drop
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
  · have := hadd h; simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, hs0_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andCompute_wires dOut _ routed h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andCompute_wires routed sign minusF h; simp at this ⊢; tauto
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andCompute_wires (tgt.headD 0) _ firstC h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp [ECDSAAdd.wires, Instr.wires] at h; simp; tauto
  · have := hfold h
    have ht1 : u ∈ tgt.take fw → u ∈ tgt := List.mem_of_mem_take
    have hc1 : u ∈ carry.take (fw - 2) → u ∈ carry := List.mem_of_mem_take
    simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · have := andUncompute_wires (tgt.headD 0) _ firstC h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, htmp_mem, true_or, or_true]
  · have := andUncompute_wires routed sign minusF h; simp at this ⊢; tauto
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · have := andUncompute_wires dOut _ routed h
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, htmp_mem, true_or, or_true]
  · simp only [ECDSAAdd.wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at h
    rcases h with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, ht0_mem, hs0_mem, true_or, or_true]
  · rw [hcmp] at h
    have ht1 : u ∈ tgt.drop (256 - fk) → u ∈ tgt := List.mem_of_mem_drop
    have hs1 : u ∈ src.drop (256 - fk) → u ∈ src := List.mem_of_mem_drop
    have hc1 : u ∈ carry.take fk → u ∈ carry := List.mem_of_mem_take
    simp at h ⊢; tauto
  · have := hnot2 h; simp at this ⊢; tauto

end WR2ATwoChunk


namespace WR2ATwoChunk
open ECDSAAdd ECDSAAdd.Arithmetic

theorem pmAddHalve2_correct (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 80) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 82)
    (sign : Wire) (src tgt carry : List Wire) (ov par nsP sP minusF plus2F : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123)
    (hnd : (sign :: ov :: par :: nsP :: sP :: minusF :: plus2F :: (src ++ tgt ++ carry)).Nodup)
    (s : State) (m : List Bool)
    (hS_lt : ECDSAAdd.regValue src s.basis < ECDSAAdd.p)
    (hT_lt : ECDSAAdd.regValue tgt s.basis < ECDSAAdd.p)
    (hov0 : s.basis ov = false) (hpar0 : s.basis par = false) (hns0 : s.basis nsP = false)
    (hsp0 : s.basis sP = false) (hmf0 : s.basis minusF = false) (hp20 : s.basis plus2F = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodPMAddHalve2 ck fk fw (s.basis sign) (ECDSAAdd.regValue tgt s.basis) (ECDSAAdd.regValue src s.basis) ∨
      (s.basis sign = false ∧ ECDSAAdd.regValue tgt s.basis = ECDSAAdd.regValue src s.basis ∧
       1 ≤ ck ∧ 1 ≤ fk ∧ GoodPMAddHalveTerm2 ck fk (ECDSAAdd.regValue tgt s.basis))) :
    let res := run (pmAddHalve2 ck fk fw sign src tgt carry ov par nsP sP minusF plus2F) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ tgt → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue tgt res.basis =
      halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p (!s.basis sign) (ECDSAAdd.regValue tgt s.basis) (ECDSAAdd.regValue src s.basis)) := by
  have hcnt := List.nodup_iff_count.mp hnd
  set T := ECDSAAdd.regValue tgt s.basis
  set S := ECDSAAdd.regValue src s.basis
  set sg := s.basis sign
  set T1 := if sg then 2 ^ 256 - 1 - T else T
  set sumLo := (T1 + S) % 2 ^ 256
  set ovB := decide (2 ^ 256 ≤ T1 + S)
  set parB := decide (sumLo % 2 = 1)
  set nsPB := (!sg) && parB
  set sPB := parB ^^ nsPB
  set mFB := (!ovB) && nsPB
  set p2FB := ovB && sPB
  set pFB := parB ^^ sg ^^ mFB
  set topB := parB ^^ ovB ^^ sg
  have hnot_tgt (u : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F] ∨ u ∈ src ∨ u ∈ carry) : u ∉ tgt := fun hmt => by
    have h1 := List.count_pos_iff.mpr hmt; have h2 := hcnt u
    rcases hu with hu | hu | hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hdisj7 (u v : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F])
      (hv : v ∈ [sign, ov, par, nsP, sP, minusF, plus2F]) :
      u = v ∨ u ≠ v := eq_or_ne u v
  have hd_sp : sign ≠ par := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sn : sign ≠ nsP := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ss : sign ≠ sP := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm : sign ≠ minusF := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2 : sign ≠ plus2F := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_so : sign ≠ ov := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op : ov ≠ par := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_on : ov ≠ nsP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_os : ov ≠ sP := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_om : ov ≠ minusF := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_op2 : ov ≠ plus2F := by intro e; subst e; have := hcnt ov; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pn : par ≠ nsP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ps : par ≠ sP := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pm : par ≠ minusF := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_pp2 : par ≠ plus2F := by intro e; subst e; have := hcnt par; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ns : nsP ≠ sP := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_nm : nsP ≠ minusF := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_np2 : nsP ≠ plus2F := by intro e; subst e; have := hcnt nsP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm2 : sP ≠ minusF := by intro e; subst e; have := hcnt sP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2' : sP ≠ plus2F := by intro e; subst e; have := hcnt sP; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp2 : minusF ≠ plus2F := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  -- Split `pmAddHalve` into 6 clean phases:
  -- P1 = ctrlNotReg sign tgt
  -- P2 = wChunkedAdd2 src tgt carry par nsP sP minusF ov ck
  -- P3 = selector setup (ending with plusF hosted on par)
  -- P4 = pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
  -- P5 = selector uncompute + par ← topBit
  -- P6 = compareLt (erase ov)
  -- P7 = ctrlNotReg sign tgt
  -- P8 = rotateRight (tgt ++ [par])
  let P1 := ctrlNotReg sign tgt
  let P2 := wChunkedAdd2 src tgt (carry ++ [par, nsP, sP, minusF, plus2F]) ov ck
  let P3 := [Instr.CX (tgt.headD 0) par, Instr.X sign] ++ andCompute sign par nsP ++
    [Instr.X sign, Instr.CX par sP, Instr.CX nsP sP, Instr.X ov] ++ andCompute ov nsP minusF ++
    [Instr.X ov] ++ andCompute ov sP plus2F ++
    [Instr.CX nsP sP, Instr.CX par sP, Instr.CX sign par, Instr.CX minusF par]
  let P4 := pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
  let P5 := [Instr.CX minusF par, Instr.CX sign par, Instr.CX par sP, Instr.CX nsP sP] ++
    andUncompute ov sP plus2F ++ [Instr.X ov] ++ andUncompute ov nsP minusF ++
    [Instr.X ov, Instr.CX par sP, Instr.CX nsP sP, Instr.X sign] ++ andUncompute sign par nsP ++
    [Instr.X sign, Instr.CX ov par, Instr.CX sign par]
  let P6 := compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
  let P7 := ctrlNotReg sign tgt
  let P8 := rotateRight (tgt ++ [par])
  have hpm_eq : pmAddHalve2 ck fk fw sign src tgt carry ov par nsP sP minusF plus2F =
      ((((((P1 ++ P2) ++ P3) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8 := by
    simp only [pmAddHalve2, P1, P2, P3, P4, P5, P6, P7, P8, List.append_assoc]
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only
  rw [hpm_eq]
  obtain ⟨m17, m8, hr⟩ := hsplit _ _ m s; rw [hr]; clear hr
  obtain ⟨m16, m7, hr⟩ := hsplit _ _ m17 s; rw [hr]; clear hr
  obtain ⟨m15, m6, hr⟩ := hsplit _ _ m16 s; rw [hr]; clear hr
  obtain ⟨m14, m5, hr⟩ := hsplit _ _ m15 s; rw [hr]; clear hr
  obtain ⟨m13, m4, hr⟩ := hsplit _ _ m14 s; rw [hr]; clear hr
  obtain ⟨m12, m3, hr⟩ := hsplit _ _ m13 s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := hsplit _ _ m12 s; rw [hr]; clear hr
  obtain ⟨s1, hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨s3, hs3⟩ : ∃ st, run P3 m3 s2 = st := ⟨_, rfl⟩; rw [hs3]
  obtain ⟨s4, hs4⟩ : ∃ st, run P4 m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
  obtain ⟨s5, hs5⟩ : ∃ st, run P5 m5 s4 = st := ⟨_, rfl⟩; rw [hs5]
  obtain ⟨s6, hs6⟩ : ∃ st, run P6 m6 s5 = st := ⟨_, rfl⟩; rw [hs6]
  obtain ⟨s7, hs7⟩ : ∃ st, run P7 m7 s6 = st := ⟨_, rfl⟩; rw [hs7]
  obtain ⟨s8, hs8⟩ : ∃ st, run P8 m8 s7 = st := ⟨_, rfl⟩; rw [hs8]
  -- Phase 1: `P1 = ctrlNotReg sign tgt`
  have hnd_not : (sign :: tgt).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp1, hfr1, hrv1⟩ := ctrlNotReg_correct sign tgt hnd_not s m1
  rw [hs1] at hp1 hfr1 hrv1
  rw [ht] at hrv1
  have hs1_tgt : ECDSAAdd.regValue tgt s1.basis = T1 := hrv1
  have hs1_src : ECDSAAdd.regValue src s1.basis = S :=
    ECDSAAdd.Arithmetic.regValue_congr src _ _ (fun q hq => hfr1 q (hnot_tgt q (Or.inr (Or.inl hq))))
  -- Phase 2: `P2 = wChunkedAdd3`
  have hnd_add : (ov :: (src ++ tgt ++ (carry ++ [par, nsP, sP, minusF, plus2F]))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hs1_car_ext : ∀ w ∈ carry ++ [par, nsP, sP, minusF, plus2F], s1.basis w = false := fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | h | h | h | h | h
    · exact (hfr1 w (hnot_tgt w (Or.inr (Or.inr hw)))).trans (hcar0 w hw)
    · rw [h]; exact (hfr1 par (hnot_tgt par (by simp))).trans hpar0
    · rw [h]; exact (hfr1 nsP (hnot_tgt nsP (by simp))).trans hns0
    · rw [h]; exact (hfr1 sP (hnot_tgt sP (by simp))).trans hsp0
    · rw [h]; exact (hfr1 minusF (hnot_tgt minusF (by simp))).trans hmf0
    · rw [h]; exact (hfr1 plus2F (hnot_tgt plus2F (by simp))).trans hp20
  obtain ⟨hp2, hfr2, hrv2_snoc⟩ := wChunkedAdd2_correct src tgt (carry ++ [par, nsP, sP, minusF, plus2F]) ov ck hs ht (by simp [hc]) hck hnd_add s1 m2
    ((hfr1 ov (hnot_tgt ov (by simp))).trans hov0)
    hs1_car_ext
    (by
      rcases hgood with hg | ⟨hsg0, hTS, hck1, _, htm⟩
      · exact Or.inl (hs1_tgt.symm ▸ hg.1)
      · right
        have hT1_eq : T1 = T := by simp [T1, sg, hsg0]
        rw [hs1_src, hs1_tgt, hT1_eq]
        exact ⟨hTS.symm, hck1, htm.1⟩)
  rw [hs2] at hp2 hfr2 hrv2_snoc
  rw [hs1_src, hs1_tgt, Nat.add_comm S T1] at hrv2_snoc
  have hT1_lt_256 : T1 < 2 ^ 256 := by dsimp only [T1]; split_ifs <;> (have := hT_lt.trans p_lt_two256; omega)
  have hS_lt_256 : S < 2 ^ 256 := hS_lt.trans p_lt_two256
  obtain ⟨hrv2, hov2⟩ := regValue_snoc_split tgt ov s2.basis ht (T1 + S) (by omega) hrv2_snoc
  have hs2_out (q : Wire) (hqt : q ∉ tgt) (hqo : q ≠ ov) : s2.basis q = s.basis q :=
    (hfr2 q (by simp [hqt, hqo])).trans (hfr1 q hqt)
  have hs2_b0 : s2.basis (tgt.headD 0) = parB := by
    rw [regValue_headD_parity tgt s2.basis (by omega), hrv2]
  -- Phase 3: `P3` selector setup via standalone `pmAddHalve_selSetup_spec`
  have hnd8 : [tgt.headD 0, sign, ov, par, nsP, sP, minusF, plus2F].Nodup := by
    have h0m : tgt.headD 0 ∈ tgt := headD_mem_of_pos tgt (by omega)
    have h0_ne (u : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F]) : tgt.headD 0 ≠ u := fun e =>
      hnot_tgt u (Or.inl hu) (e ▸ h0m)
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      h0_ne sign (by simp), h0_ne ov (by simp), h0_ne par (by simp), h0_ne nsP (by simp),
      h0_ne sP (by simp), h0_ne minusF (by simp), h0_ne plus2F (by simp),
      hd_so, hd_sp, hd_sn, hd_ss, hd_sm, hd_sp2,
      hd_op, hd_on, hd_os, hd_om, hd_op2, hd_pn, hd_ps, hd_pm, hd_pp2,
      hd_ns, hd_nm, hd_np2, hd_sm2, hd_sp2', hd_mp2]
  have hs3_eval : s3.phase = s2.phase ∧
      (∀ q, q ≠ par → q ≠ nsP → q ≠ sP → q ≠ minusF → q ≠ plus2F → s3.basis q = s2.basis q) ∧
      s3.basis par = pFB ∧ s3.basis nsP = nsPB ∧ s3.basis sP = false ∧
      s3.basis minusF = mFB ∧ s3.basis plus2F = p2FB := by
    have h := pmAddHalve_selSetup_spec (tgt.headD 0) sign ov par nsP sP minusF plus2F hnd8 s2 m3 sg ovB parB
      hs2_b0 (hs2_out sign (hnot_tgt sign (by simp)) hd_so) hov2
      ((hs2_out par (hnot_tgt par (by simp)) hd_op.symm).trans hpar0)
      ((hs2_out nsP (hnot_tgt nsP (by simp)) hd_on.symm).trans hns0)
      ((hs2_out sP (hnot_tgt sP (by simp)) hd_os.symm).trans hsp0)
      ((hs2_out minusF (hnot_tgt minusF (by simp)) hd_om.symm).trans hmf0)
      ((hs2_out plus2F (hnot_tgt plus2F (by simp)) hd_op2.symm).trans hp20)
    dsimp only at h; rw [show run _ m3 s2 = s3 from hs3] at h; exact h
  -- Phase 4: `P4 = pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP`
  have hnd_fold : (par :: plus2F :: minusF :: nsP :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have harith : (pFB.toNat + p2FB.toNat + mFB.toNat ≤ 1) ∧
      ((if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo) < 2 ^ 256) ∧
      ((if sg then 2 ^ 256 - 1 - (if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo)
        else (if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo)) % 2 = 0) ∧
      ((if sg then 2 ^ 256 - 1 - (if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo)
        else (if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo)) / 2 + 2 ^ 255 * topB.toNat =
        halveMod ECDSAAdd.p (skywalkSignedNat ECDSAAdd.p (!sg) T S)) := by
    rcases hgood with hg | ⟨hsg0, hTS, _, _, _⟩
    · exact pmAddHalve_mod_exact sg T S hT_lt hS_lt hg.2.2.2.1 hg.2.2.2.2.1
    · have hmt := pmAddHalve_mod_exact_term T hT_lt
      have hsg' : sg = false := hsg0
      have hS' : S = T := hTS.symm
      have hT1' : T1 = T := by simp [T1, hsg']
      dsimp only [pFB, p2FB, mFB, sPB, nsPB, parB, ovB, topB, sumLo] at ⊢
      simp only [hsg', hS', hT1', Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact hmt.2
  have hs3_b0 : s3.basis ((tgt.take fw).headD 0) = parB := by
    have hhead : (tgt.take fw).headD 0 = tgt.headD 0 := by cases tgt with | nil => simp at ht | cons b _ => cases fw with | zero => omega | succ _ => rfl
    rw [hhead]
    have h0m : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
    have hne5 : tgt.headD 0 ≠ par ∧ tgt.headD 0 ≠ nsP ∧ tgt.headD 0 ≠ sP ∧ tgt.headD 0 ≠ minusF ∧ tgt.headD 0 ≠ plus2F :=
      ⟨fun e => hnot_tgt par (by simp) (e ▸ h0m), fun e => hnot_tgt nsP (by simp) (e ▸ h0m),
       fun e => hnot_tgt sP (by simp) (e ▸ h0m), fun e => hnot_tgt minusF (by simp) (e ▸ h0m),
       fun e => hnot_tgt plus2F (by simp) (e ▸ h0m)⟩
    exact (hs3_eval.2.1 _ hne5.1 hne5.2.1 hne5.2.2.1 hne5.2.2.2.1 hne5.2.2.2.2).trans hs2_b0
  have hs3_car : ∀ w ∈ carry.take (fw - 2), s3.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [ov, par, nsP, sP, minusF, plus2F]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs3_eval.2.1 w (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
      ((hs2_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne ov (by simp))).trans (hcar0 w hwc))
  have hs3_fc : s3.basis nsP = (s3.basis ((tgt.take fw).headD 0) && (s3.basis par ^^ s3.basis minusF)) := by
    rw [hs3_eval.2.2.2.1, hs3_b0, hs3_eval.2.2.1, hs3_eval.2.2.2.2.2.1]
    dsimp only [nsPB, pFB, mFB]
    cases sg <;> cases ovB <;> cases parB <;> rfl
  obtain ⟨hp4, hfr4, hrv4⟩ := pmFoldSelected_correct (tgt.take fw) (carry.take (fw - 2)) par plus2F minusF nsP
    (by simp [ht]; omega) (by simp [ht, hc]; omega) hnd_fold s3 m4
    (by rw [hs3_eval.2.2.1, hs3_eval.2.2.2.2.2.2, hs3_eval.2.2.2.2.2.1]; exact harith.1)
    hs3_car hs3_fc
  rw [hs4] at hp4 hfr4 hrv4
  -- Compute exact `ECDSAAdd.regValue tgt s4.basis = xFold`!
  set xFold := if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo
  have hs3_tgt : ECDSAAdd.regValue tgt s3.basis = sumLo := by
    dsimp only [sumLo]; rw [← hrv2]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs3_eval.2.1 q (fun e => hnot_tgt par (by simp) (e ▸ hq)) (fun e => hnot_tgt nsP (by simp) (e ▸ hq))
      (fun e => hnot_tgt sP (by simp) (e ▸ hq)) (fun e => hnot_tgt minusF (by simp) (e ▸ hq))
      (fun e => hnot_tgt plus2F (by simp) (e ▸ hq))
  have hnd_tgt : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs4_tgt : ECDSAAdd.regValue tgt s4.basis = xFold := by
    have hsp4 := regValue_take_drop tgt fw s4.basis (by omega)
    have hsp3 := regValue_take_drop tgt fw s3.basis (by omega)
    have hhi_same : ECDSAAdd.regValue (tgt.drop fw) s4.basis = ECDSAAdd.regValue (tgt.drop fw) s3.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      apply hfr4 q; intro hmt
      have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hmt
      have h3 := List.nodup_iff_count.mp hnd_tgt q
      have h4 : tgt.count q = (tgt.take fw).count q + (tgt.drop fw).count q := by
        conv_lhs => rw [← List.take_append_drop fw tgt]
        rw [List.count_append]
      omega
    have hlo_val : ECDSAAdd.regValue (tgt.take fw) s4.basis =
        (sumLo % 2 ^ fw + foldDelta fw pFB p2FB mFB) % 2 ^ fw := by
      rw [hrv4, hsp3.1, hs3_tgt, hs3_eval.2.2.1, hs3_eval.2.2.2.2.2.2, hs3_eval.2.2.2.2.2.1,
        List.length_take, ht, Nat.min_eq_left (by omega)]
    have hhi_val : ECDSAAdd.regValue (tgt.drop fw) s4.basis = sumLo / 2 ^ fw := by
      rw [hhi_same, hsp3.2, hs3_tgt]
    have hrec_full : ECDSAAdd.regValue tgt s4.basis =
        ECDSAAdd.regValue (tgt.take fw) s4.basis + 2 ^ fw * ECDSAAdd.regValue (tgt.drop fw) s4.basis := by
      conv_lhs => rw [← List.take_append_drop fw tgt]
      rw [regValue_append, List.length_take, ht, Nat.min_eq_left (by omega)]
    rw [hrec_full, hlo_val, hhi_val]
    have hc_lt_fw : 2 * cNat < 2 ^ fw := by
      have h35 : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
      exact h35.trans_le (Nat.pow_le_pow_right (by decide) hfw_lo)
    rcases hgood with hg | ⟨hsg0, hTS, _, _, _⟩
    · exact foldDelta_recombine sumLo fw pFB p2FB mFB hg.2.1 hg.2.2.1.1 hg.2.2.1.2 hc_lt_fw
    · have hmt := (pmAddHalve_mod_exact_term T hT_lt).1
      have hsg' : sg = false := hsg0
      have hS' : S = T := hTS.symm
      have hT1' : T1 = T := by simp [T1, hsg']
      have hfl : pFB = false ∧ p2FB = false ∧ mFB = false := by
        dsimp only [pFB, p2FB, mFB, sPB, nsPB, parB, ovB, sumLo]
        simp only [hsg', hS', hT1']
        exact hmt
      exact foldDelta_recombine sumLo fw pFB p2FB mFB
        (fun h => by rw [hfl.2.2] at h; cases h)
        (fun h => by rw [hfl.1] at h; cases h)
        (fun h => by rw [hfl.2.1] at h; cases h) hc_lt_fw
  -- Phase 5: `P5` uncomputes `plus2F, minusF, nsP` and sets `par ← topB` via standalone `pmAddHalve_selUncomp_spec`!
  have hs4_not_tgt (u : Wire) (hu : u ∈ [sign, ov, par, nsP, sP, minusF, plus2F]) : s4.basis u = s3.basis u :=
    hfr4 u (fun hm => hnot_tgt u (Or.inl hu) (List.mem_of_mem_take hm))
  have hs5_eval : s5.phase = s4.phase ∧
      (∀ q, q ≠ par → q ≠ nsP → q ≠ sP → q ≠ minusF → q ≠ plus2F → s5.basis q = s4.basis q) ∧
      s5.basis par = topB ∧ s5.basis nsP = false ∧ s5.basis sP = false ∧
      s5.basis minusF = false ∧ s5.basis plus2F = false := by
    have h := pmAddHalve_selUncomp_spec sign ov par nsP sP minusF plus2F (List.nodup_cons.mp hnd8).2 s4 m5 sg ovB parB
      ((hs4_not_tgt sign (by simp)).trans ((hs3_eval.2.1 sign hd_sp hd_sn hd_ss hd_sm hd_sp2).trans (hs2_out sign (hnot_tgt sign (by simp)) hd_so)))
      ((hs4_not_tgt ov (by simp)).trans ((hs3_eval.2.1 ov hd_op hd_on hd_os hd_om hd_op2).trans hov2))
      ((hs4_not_tgt par (by simp)).trans hs3_eval.2.2.1)
      ((hs4_not_tgt nsP (by simp)).trans hs3_eval.2.2.2.1)
      ((hs4_not_tgt sP (by simp)).trans hs3_eval.2.2.2.2.1)
      ((hs4_not_tgt minusF (by simp)).trans hs3_eval.2.2.2.2.2.1)
      ((hs4_not_tgt plus2F (by simp)).trans hs3_eval.2.2.2.2.2.2)
    dsimp only at h; rw [show run _ m5 s4 = s5 from hs5] at h; exact h
  -- Phase 6: `P6 = compareLt` erases `ov ← false`!
  have hnd_cmp : (ov :: nsP :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs5_car : ∀ w ∈ carry.take fk, s5.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [ov, par, nsP, sP, minusF, plus2F]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs5_eval.2.1 w (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
      ((hfr4 w (fun hm => hnot_tgt w (Or.inr (Or.inr hwc)) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 w (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
          ((hs2_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne ov (by simp))).trans (hcar0 w hwc))))
  obtain ⟨hs6_ph', hs6_other, hs6_ov'⟩ := compareLt_correct none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) nsP ov
    hnd_cmp (by simp) (by simp [ht, hs]) (by simp [hs, hc]; omega) s5 m6 hs5_eval.2.2.2.1 hs5_car
  rw [hs6] at hs6_ph' hs6_other hs6_ov'
  have hs5_tgt : ECDSAAdd.regValue tgt s5.basis = xFold := by
    rw [← hs4_tgt]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs5_eval.2.1 q (fun e => hnot_tgt par (by simp) (e ▸ hq)) (fun e => hnot_tgt nsP (by simp) (e ▸ hq))
      (fun e => hnot_tgt sP (by simp) (e ▸ hq)) (fun e => hnot_tgt minusF (by simp) (e ▸ hq))
      (fun e => hnot_tgt plus2F (by simp) (e ▸ hq))
  have hs5_src : ECDSAAdd.regValue src s5.basis = S := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hne (u : Wire) (hu : u ∈ [ov, par, nsP, sP, minusF, plus2F]) : q ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs5_eval.2.1 q (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
      ((hfr4 q (fun hm => hnot_tgt q (Or.inr (Or.inl hq)) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 q (hne par (by simp)) (hne nsP (by simp)) (hne sP (by simp)) (hne minusF (by simp)) (hne plus2F (by simp))).trans
          (hs2_out q (hnot_tgt q (Or.inr (Or.inl hq))) (hne ov (by simp)))))
  have hs5_ov : s5.basis ov = ovB :=
    (hs5_eval.2.1 ov hd_op hd_on hd_os hd_om hd_op2).trans
      ((hfr4 ov (fun hm => hnot_tgt ov (by simp) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 ov hd_op hd_on hd_os hd_om hd_op2).trans hov2))
  have hcmp_match : decide (ECDSAAdd.regValue (tgt.drop (256 - fk)) s5.basis < ECDSAAdd.regValue (src.drop (256 - fk)) s5.basis) = ovB := by
    rw [(regValue_take_drop tgt (256 - fk) s5.basis (by omega)).2,
        (regValue_take_drop src (256 - fk) s5.basis (by omega)).2, hs5_tgt, hs5_src]
    rcases hgood with hg | ⟨hsg0, hTS, _, hfk1, htm⟩
    · have hd_lo : sumLo ≤ xFold + cNat := by dsimp only [xFold]; split_ifs <;> omega
      have hd_hi : xFold ≤ sumLo + 2 * cNat := by dsimp only [xFold]; split_ifs <;> omega
      exact pmAddHalve_cmp_exact (by omega) T1 S xFold hT1_lt_256 hS_lt_256 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2 hd_lo hd_hi
    · have hmt := (pmAddHalve_mod_exact_term T hT_lt).1
      have hsg' : sg = false := hsg0
      have hS' : S = T := hTS.symm
      have hT1' : T1 = T := by simp [T1, hsg']
      have hfl : pFB = false ∧ p2FB = false ∧ mFB = false := by
        dsimp only [pFB, p2FB, mFB, sPB, nsPB, parB, ovB, sumLo]
        simp only [hsg', hS', hT1']
        exact hmt
      have hxf : xFold = (T + T) % 2 ^ 256 := by
        simp only [xFold, hfl.1, hfl.2.1, hfl.2.2, Bool.false_eq_true, ↓reduceIte, sumLo, hT1', hS']
      have hov_eq : ovB = decide (2 ^ 256 ≤ T + T) := by simp only [ovB, hT1', hS']
      rw [hxf, hS', hov_eq]
      simpa only [Nat.add_zero] using chunk_cmp_exact_double 256 fk T 0 hfk1 (by omega) htm.2 (by omega)
  have hs6_ov : s6.basis ov = false := by
    rw [hs6_ov']; simp only [controlValue, hs5_ov, hcmp_match, Bool.true_and, Bool.xor_self]
  have hs6_ph : s6.phase = s.phase :=
    hs6_ph'.trans (hs5_eval.1.trans (hp4.trans (hs3_eval.1.trans (hp2.trans hp1))))
  -- Phase 7: `P7 = ctrlNotReg sign tgt`
  obtain ⟨hp7, hfr7, hrv7⟩ := ctrlNotReg_correct sign tgt hnd_not s6 m7
  rw [hs7] at hp7 hfr7 hrv7
  have hs6_sg : s6.basis sign = sg :=
    (hs6_other sign hd_so).trans ((hs5_eval.2.1 sign hd_sp hd_sn hd_ss hd_sm hd_sp2).trans
      ((hfr4 sign (fun hm => hnot_tgt sign (by simp) (List.mem_of_mem_take hm))).trans
        ((hs3_eval.2.1 sign hd_sp hd_sn hd_ss hd_sm hd_sp2).trans (hs2_out sign (hnot_tgt sign (by simp)) hd_so))))
  have hs6_tgt : ECDSAAdd.regValue tgt s6.basis = xFold :=
    (ECDSAAdd.Arithmetic.regValue_congr tgt _ _ (fun q hq => hs6_other q (fun e => hnot_tgt ov (by simp) (e ▸ hq)))).trans hs5_tgt
  rw [ht, hs6_sg, hs6_tgt] at hrv7
  -- Phase 8: `P8 = rotateRight (tgt ++ [par])`
  have hnd_rot : (par :: tgt).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs7_par : s7.basis par = topB :=
    (hfr7 par (hnot_tgt par (by simp))).trans ((hs6_other par hd_op.symm).trans hs5_eval.2.2.1)
  obtain ⟨hp8, hfr8, hpar8, hrv8⟩ := finishHalving_correct tgt par ht hnd_rot s7 m8 (hrv7.symm ▸ harith.2.2.1)
  rw [hs8] at hp8 hfr8 hpar8 hrv8
  refine ⟨hp8.trans (hp7.trans hs6_ph), ?_, ?_⟩
  · intro q hq
    by_cases hqp : q = par
    · rw [hqp, hpar8, hpar0]
    · rw [hfr8 q hq hqp, hfr7 q hq]
      by_cases hqo : q = ov
      · rw [hqo, hs6_ov, hov0]
      · rw [hs6_other q hqo]
        by_cases hqn : q = nsP
        · rw [hqn, hs5_eval.2.2.2.1, hns0]
        · by_cases hqs : q = sP
          · rw [hqs, hs5_eval.2.2.2.2.1, hsp0]
          · by_cases hqm : q = minusF
            · rw [hqm, hs5_eval.2.2.2.2.2.1, hmf0]
            · by_cases hqp2 : q = plus2F
              · rw [hqp2, hs5_eval.2.2.2.2.2.2, hp20]
              · exact (hs5_eval.2.1 q hqp hqn hqs hqm hqp2).trans
                  ((hfr4 q (fun hm => hq (List.mem_of_mem_take hm))).trans
                    ((hs3_eval.2.1 q hqp hqn hqs hqm hqp2).trans (hs2_out q hq hqo)))
  · rw [hrv8, hrv7, hs7_par]
    exact harith.2.2.2


theorem pmDoubleAdd2_correct (ck fk fw : Nat) (hck : ck ≤ 80) (hfk : fk ≤ 79) (hfw_lo : 35 ≤ fw) (hfw_hi : fw ≤ 81)
    (sign : Wire) (src tgt carry : List Wire) (addOut dOut routed minusF plus2F firstC : Wire)
    (hs : src.length = 256) (ht : tgt.length = 256) (hc : carry.length = 123)
    (hnd : (sign :: addOut :: dOut :: routed :: minusF :: plus2F :: firstC :: (src ++ tgt ++ carry)).Nodup)
    (s : State) (m : List Bool)
    (hS_lt : ECDSAAdd.regValue src s.basis < ECDSAAdd.p)
    (hT_lt : ECDSAAdd.regValue tgt s.basis < ECDSAAdd.p)
    (hao0 : s.basis addOut = false) (hdo0 : s.basis dOut = false) (hro0 : s.basis routed = false)
    (hmf0 : s.basis minusF = false) (hp20 : s.basis plus2F = false) (hfc0 : s.basis firstC = false)
    (hcar0 : ∀ w ∈ carry, s.basis w = false)
    (hgood : GoodPMDoubleAdd2 ck fk fw (s.basis sign) (ECDSAAdd.regValue tgt s.basis) (ECDSAAdd.regValue src s.basis) ∨
      (s.basis sign = true ∧ ECDSAAdd.regValue tgt s.basis = ECDSAAdd.regValue src s.basis ∧ 1 ≤ ck ∧ 1 ≤ fk)) :
    let res := run (pmDoubleAdd2 ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC) m s
    res.phase = s.phase ∧
    (∀ q, q ∉ tgt → res.basis q = s.basis q) ∧
    ECDSAAdd.regValue tgt res.basis =
      (2 * ECDSAAdd.regValue tgt s.basis + if s.basis sign then ECDSAAdd.p - ECDSAAdd.regValue src s.basis else ECDSAAdd.regValue src s.basis) % ECDSAAdd.p := by
  have hcnt := List.nodup_iff_count.mp hnd
  let tmpBit := carry.getLastD 0
  have htmp_mem : tmpBit ∈ carry := getLastD_mem_of_pos carry (by omega)
  have hnd_car : carry.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have htmp_not_fold : tmpBit ∉ carry.take (fw - 2) := getLastD_not_mem_take carry (fw - 2) hnd_car (by omega)
  have htmp_not_cmp : tmpBit ∉ carry.take fk := getLastD_not_mem_take carry fk hnd_car (by omega)
  set T := ECDSAAdd.regValue tgt s.basis
  set S := ECDSAAdd.regValue src s.basis
  set sg := s.basis sign
  set dB := decide (2 ^ 255 ≤ T)
  set Tdbl := (2 * T) % 2 ^ 256
  set T1 := if sg then 2 ^ 256 - 1 - Tdbl else Tdbl
  set sumLo := (T1 + S) % 2 ^ 256
  set aB := decide (2 ^ 256 ≤ T1 + S)
  set rB := dB && (sg ^^ aB)
  set mFB := rB && sg
  set p2FB := rB ^^ mFB
  set pFB := aB ^^ dB ^^ mFB
  set s0B := decide (S % 2 = 1)
  set b0B := sg ^^ s0B
  set fcB := b0B && (dB ^^ aB)
  have hnot_tgt (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC] ∨ u ∈ src ∨ u ∈ carry) : u ∉ tgt := fun hmt => by
    have h1 := List.count_pos_iff.mpr hmt; have h2 := hcnt u
    rcases hu with hu | hu | hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
    · have h3 := List.count_pos_iff.mpr hu; simp only [List.count_cons, List.count_append] at h2; omega
  have hne_pair (u v : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC, tmpBit]) :
      u ≠ v → v ≠ u := Ne.symm
  have htmp_ne (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : u ≠ tmpBit := fun e => by
    have h1 := List.count_pos_iff.mpr htmp_mem; rw [← e] at h1; have h2 := hcnt u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
  have ht0_mem : tgt.headD 0 ∈ tgt := by cases tgt with | nil => simp at ht | cons b _ => exact List.mem_cons_self
  have hs0_mem : src.headD 0 ∈ src := by cases src with | nil => simp at hs | cons b _ => exact List.mem_cons_self
  have ht0_ne (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : tgt.headD 0 ≠ u := fun e =>
    hnot_tgt u (Or.inl hu) (e ▸ ht0_mem)
  have ht0_ne_tmp : tgt.headD 0 ≠ tmpBit := fun e => hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem)) (e ▸ ht0_mem)
  have hs0_ne_d : src.headD 0 ≠ dOut := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt dOut
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hs0_ne_sg : src.headD 0 ≠ sign := fun e => by
    have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt sign
    simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega
  have hd_sa : sign ≠ addOut := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sd : sign ≠ dOut := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sr : sign ≠ routed := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sm : sign ≠ minusF := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sp2 : sign ≠ plus2F := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_sfc : sign ≠ firstC := by intro e; subst e; have := hcnt sign; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ad : addOut ≠ dOut := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ar : addOut ≠ routed := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_am : addOut ≠ minusF := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_ap2 : addOut ≠ plus2F := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_afc : addOut ≠ firstC := by intro e; subst e; have := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dr : dOut ≠ routed := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dm : dOut ≠ minusF := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dp2 : dOut ≠ plus2F := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_dfc : dOut ≠ firstC := by intro e; subst e; have := hcnt dOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rm : routed ≠ minusF := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rp2 : routed ≠ plus2F := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_rfc : routed ≠ firstC := by intro e; subst e; have := hcnt routed; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mp2 : minusF ≠ plus2F := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_mfc : minusF ≠ firstC := by intro e; subst e; have := hcnt minusF; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  have hd_p2fc : plus2F ≠ firstC := by intro e; subst e; have := hcnt plus2F; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
  -- Split into 9 phases (P1..P3b produce the exact same `s3` state as before!)
  let P1 := rotateLeft tgt
  let P2 := ctrlNotReg sign (tgt.drop 1)
  let P3a := wChunkedAdd2_255 sign src tgt (carry ++ [routed, minusF, plus2F, firstC]) dOut addOut ck
  let P3b := [Instr.CX (tgt.headD 0) dOut, Instr.CX dOut (tgt.headD 0),
    Instr.CX sign (tgt.headD 0), Instr.CX (src.headD 0) (tgt.headD 0)]
  let P4 := [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andCompute dOut tmpBit routed ++
    [Instr.CX addOut tmpBit, Instr.CX sign tmpBit] ++ andCompute routed sign minusF ++
    [Instr.CX routed plus2F, Instr.CX minusF plus2F, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit] ++
    andCompute (tgt.headD 0) tmpBit firstC ++
    [Instr.CX addOut tmpBit, Instr.CX dOut tmpBit, Instr.CX dOut addOut, Instr.CX minusF addOut]
  let P5 := pmFoldSelected (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
  let P6 := [Instr.CX minusF addOut, Instr.CX dOut addOut, Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
    Instr.CX tmpBit (tgt.headD 0)] ++ andUncompute (tgt.headD 0) tmpBit firstC ++
    [Instr.CX tmpBit (tgt.headD 0), Instr.CX dOut tmpBit, Instr.CX addOut tmpBit,
     Instr.CX minusF plus2F, Instr.CX routed plus2F] ++ andUncompute routed sign minusF ++
    [Instr.CX sign tmpBit, Instr.CX addOut tmpBit] ++ andUncompute dOut tmpBit routed ++
    [Instr.CX addOut tmpBit, Instr.CX sign tmpBit,
     Instr.CX (tgt.headD 0) dOut, Instr.CX sign dOut, Instr.CX (src.headD 0) dOut, Instr.CX addOut dOut]
  let P7 := compareLt none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
  let P8 := ctrlNotReg sign tgt
  have hpm_eq : pmDoubleAdd2 ck fk fw sign src tgt carry addOut dOut routed minusF plus2F firstC =
      (((((((P1 ++ P2) ++ P3a) ++ P3b) ++ P4) ++ P5) ++ P6) ++ P7) ++ P8 := by
    simp only [pmDoubleAdd2, P1, P2, P3a, P3b, P4, P5, P6, P7, P8, tmpBit, List.append_assoc, List.cons_append, List.nil_append]
  have hsplit (p q : Program) (r : List Bool) (st : State) :
      ∃ r1 r2, run (p ++ q) r st = run q r2 (run p r1 st) := ⟨_, _, run_append p q r st⟩
  dsimp only
  rw [hpm_eq]
  obtain ⟨m17, m8, hr⟩ := hsplit _ _ m s; rw [hr]; clear hr
  obtain ⟨m16, m7, hr⟩ := hsplit _ _ m17 s; rw [hr]; clear hr
  obtain ⟨m15, m6, hr⟩ := hsplit _ _ m16 s; rw [hr]; clear hr
  obtain ⟨m14, m5, hr⟩ := hsplit _ _ m15 s; rw [hr]; clear hr
  obtain ⟨m13, m4, hr⟩ := hsplit _ _ m14 s; rw [hr]; clear hr
  obtain ⟨m13a, m3b, hr⟩ := hsplit _ _ m13 s; rw [hr]; clear hr
  obtain ⟨m12, m3a, hr⟩ := hsplit _ _ m13a s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := hsplit _ _ m12 s; rw [hr]; clear hr
  obtain ⟨s1, hs1⟩ : ∃ st, run P1 m1 s = st := ⟨_, rfl⟩; rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ st, run P2 m2 s1 = st := ⟨_, rfl⟩; rw [hs2]
  obtain ⟨s3a, hs3a⟩ : ∃ st, run P3a m3a s2 = st := ⟨_, rfl⟩; rw [hs3a]
  obtain ⟨s3, hs3⟩ : ∃ st, run P3b m3b s3a = st := ⟨_, rfl⟩; rw [hs3]
  obtain ⟨s4, hs4⟩ : ∃ st, run P4 m4 s3 = st := ⟨_, rfl⟩; rw [hs4]
  obtain ⟨s5, hs5⟩ : ∃ st, run P5 m5 s4 = st := ⟨_, rfl⟩; rw [hs5]
  obtain ⟨s6, hs6⟩ : ∃ st, run P6 m6 s5 = st := ⟨_, rfl⟩; rw [hs6]
  obtain ⟨s7, hs7⟩ : ∃ st, run P7 m7 s6 = st := ⟨_, rfl⟩; rw [hs7]
  obtain ⟨s8, hs8⟩ : ∃ st, run P8 m8 s7 = st := ⟨_, rfl⟩; rw [hs8]
  -- Phase 1: `rotateLeft tgt` -> `tgt[0] = dB`, `tgt.drop 1 = T % 2^255`
  have hnd_tgt0 : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp1, hfr1, hd1, hrv1⟩ := rotateLeft_cyclic_256 tgt ht hnd_tgt0 s m1
  rw [hs1] at hp1 hfr1 hd1 hrv1
  -- Phase 2: `ctrlNotReg sign (tgt.drop 1)`
  have hnd_not1 : (sign :: tgt.drop 1).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have h1 := (List.drop_sublist 1 tgt).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp2, hfr2, hrv2⟩ := ctrlNotReg_correct sign (tgt.drop 1) hnd_not1 s1 m2
  rw [hs2] at hp2 hfr2 hrv2
  have hs1_sg : s1.basis sign = sg := hfr1 sign (hnot_tgt sign (by simp))
  have ht0_not_drop : tgt.headD 0 ∉ tgt.drop 1 := by
    cases tgt with
    | nil => simp at ht
    | cons b bs => exact (List.nodup_cons.mp hnd_tgt0).1
  have htdrop_len : (tgt.drop 1).length = 255 := by simp [ht]
  have hTdbl_div2 : Tdbl = 2 * (T % 2 ^ 255) := by
    dsimp only [Tdbl]
    have h256 : (2 ^ 256 : Nat) = 2 * 2 ^ 255 := by norm_num
    have hdiv := Nat.div_add_mod T (2 ^ 255)
    have hlt := Nat.mod_lt T (Nat.two_pow_pos 255)
    rw [show 2 * T = 2 * (T % 2 ^ 255) + 2 ^ 256 * (T / 2 ^ 255) by rw [h256]; linarith,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hT1_eq : 2 * ECDSAAdd.regValue (tgt.drop 1) s2.basis + sg.toNat = T1 := by
    rw [hrv2, htdrop_len, hs1_sg, hrv1]
    have hlt := Nat.mod_lt T (Nat.two_pow_pos 255)
    have h256 : (2 ^ 256 : Nat) = 2 * 2 ^ 255 := by norm_num
    dsimp only [T1]; rw [hTdbl_div2]
    cases sg <;> simp <;> omega
  have hs2_out (q : Wire) (hqt : q ∉ tgt) : s2.basis q = s.basis q :=
    (hfr2 q (fun hm => hqt (List.mem_of_mem_drop hm))).trans (hfr1 q hqt)
  have hs2_t0 : s2.basis (tgt.headD 0) = dB := (hfr2 _ ht0_not_drop).trans hd1
  have hs2_sg : s2.basis sign = sg := hs2_out sign (hnot_tgt sign (by simp))
  have hs2_src : ECDSAAdd.regValue src s2.basis = S :=
    ECDSAAdd.Arithmetic.regValue_congr src _ _ (fun q hq => hs2_out q (hnot_tgt q (Or.inr (Or.inl hq))))
  have hs2_src0 : s2.basis (src.headD 0) = s0B := by
    rw [regValue_headD_parity src s2.basis (by omega), hs2_src]
  -- Phase 3a: `wChunkedAdd3_255`
  have hnd_add : (sign :: dOut :: addOut :: (src ++ tgt ++ (carry ++ [routed, minusF, plus2F, firstC]))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢; omega
  have hs2_car_ext : ∀ w ∈ carry ++ [routed, minusF, plus2F, firstC], s2.basis w = false := fun w hw => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | h | h | h | h
    · exact (hs2_out w (hnot_tgt w (Or.inr (Or.inr hw)))).trans (hcar0 w hw)
    · rw [h]; exact (hs2_out routed (hnot_tgt routed (by simp))).trans hro0
    · rw [h]; exact (hs2_out minusF (hnot_tgt minusF (by simp))).trans hmf0
    · rw [h]; exact (hs2_out plus2F (hnot_tgt plus2F (by simp))).trans hp20
    · rw [h]; exact (hs2_out firstC (hnot_tgt firstC (by simp))).trans hfc0
  obtain ⟨hp3a, hfr3a, hrv3a⟩ := wChunkedAdd2_255_correct sign src tgt (carry ++ [routed, minusF, plus2F, firstC]) dOut addOut ck
    hs ht (by simp [hc]) hck hnd_add s2 m3a
    ((hs2_out dOut (hnot_tgt dOut (by simp))).trans hdo0)
    ((hs2_out addOut (hnot_tgt addOut (by simp))).trans hao0)
    hs2_car_ext
    (by
      rcases hgood with hg | ⟨hsg1, hTS, hck1, _⟩
      · exact Or.inl (by rw [hs2_sg, hT1_eq]; exact hg.1)
      · right
        refine ⟨hck1, hs2_sg.trans hsg1, ?_⟩
        rw [hrv2, htdrop_len, hs1_sg, hrv1, hs2_src]
        have hsg' : sg = true := hsg1
        have hS' : S = T := hTS.symm
        simp only [hsg', hS', ↓reduceIte]; rfl)
  rw [hs3a] at hp3a hfr3a hrv3a
  -- Phase 3b: 4-CX move of `dOut` from `tgt[0]` to `dOut` and set `tgt[0] ← sg ^^ s0B`
  have hnot_d1 (q : Wire) (hqt : q ∉ tgt.drop 1) (hqa : q ≠ addOut) : q ∉ tgt.drop 1 ++ [addOut] := fun hm => by
    rw [List.mem_append, List.mem_singleton] at hm; exact hm.elim hqt hqa
  have hs3a_d0 : s3a.basis dOut = false :=
    (hfr3a dOut (hnot_d1 dOut (fun hm => hnot_tgt dOut (by simp) (List.mem_of_mem_drop hm)) hd_ad.symm)).trans
      ((hs2_out dOut (hnot_tgt dOut (by simp))).trans hdo0)
  have hnd4 : [tgt.headD 0, src.headD 0, sign, dOut].Nodup := by
    have ht0_ne_s0 : tgt.headD 0 ≠ src.headD 0 := fun e => hnot_tgt (src.headD 0) (Or.inr (Or.inl hs0_mem)) (e ▸ ht0_mem)
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      ht0_ne_s0, ht0_ne sign (by simp), ht0_ne dOut (by simp), hs0_ne_sg, hs0_ne_d, hd_sd]
  obtain ⟨hp3b, hfr3b, hs3_d_eq, hs3_t0_eq⟩ := pmDoubleAdd_move_dOut (tgt.headD 0) (src.headD 0) sign dOut hnd4 s3a m3b hs3a_d0
  rw [hs3] at hp3b hfr3b hs3_d_eq hs3_t0_eq
  have hp3 : s3.phase = s2.phase := hp3b.trans hp3a
  have hs3a_t0 : s3a.basis (tgt.headD 0) = dB := (hfr3a _ (hnot_d1 _ ht0_not_drop (ht0_ne addOut (by simp)))).trans hs2_t0
  have hs3a_sg : s3a.basis sign = sg := (hfr3a sign (hnot_d1 sign (fun hm => hnot_tgt sign (by simp) (List.mem_of_mem_drop hm)) hd_sa)).trans hs2_sg
  have hs3a_src0 : s3a.basis (src.headD 0) = s0B :=
    (hfr3a _ (hnot_d1 _ (fun hm => hnot_tgt _ (Or.inr (Or.inl hs0_mem)) (List.mem_of_mem_drop hm))
      (fun e => by have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt addOut; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega))).trans hs2_src0
  have hs3_d : s3.basis dOut = dB := hs3_d_eq.trans hs3a_t0
  have hs3_b0 : s3.basis (tgt.headD 0) = b0B := by rw [hs3_t0_eq, hs3a_sg, hs3a_src0]
  have hs3_out (q : Wire) (hqt : q ∉ tgt) (hqa : q ≠ addOut) (hqd : q ≠ dOut) : s3.basis q = s.basis q :=
    (hfr3b q (fun e => hqt (e ▸ ht0_mem)) hqd).trans
      ((hfr3a q (hnot_d1 q (fun hm => hqt (List.mem_of_mem_drop hm)) hqa)).trans (hs2_out q hqt))
  have hrv3_snoc : ECDSAAdd.regValue (tgt ++ [addOut]) s3.basis = T1 + S := by
    have hdrop_eq : ECDSAAdd.regValue (tgt.drop 1 ++ [addOut]) s3.basis = ECDSAAdd.regValue (tgt.drop 1 ++ [addOut]) s3a.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      simp only [List.mem_append, List.mem_singleton] at hq
      apply hfr3b q
      · rcases hq with hq | hqa
        · exact fun e => ht0_not_drop (e ▸ hq)
        · rw [hqa]; exact (ht0_ne addOut (by simp)).symm
      · rcases hq with hq | hqa
        · exact fun e => hnot_tgt dOut (by simp) (e ▸ List.mem_of_mem_drop hq)
        · rw [hqa]; exact hd_ad
    have hcons : tgt = tgt.headD 0 :: tgt.drop 1 := by cases tgt with | nil => simp at ht | cons _ _ => rfl
    have hsrc_split : S = (s0B).toNat + 2 * ECDSAAdd.regValue (src.drop 1) s2.basis := by
      rw [← hs2_src, ← hs2_src0]
      have hs_cons : src = src.headD 0 :: src.drop 1 := by cases src with | nil => simp at hs | cons _ _ => rfl
      conv_lhs => rw [hs_cons]
      cases h : s2.basis (src.headD 0) <;> (simp only [ECDSAAdd.regValue, List.foldr_cons]; rw [h]; simp)
    have hrv_cons : ECDSAAdd.regValue (tgt ++ [addOut]) s3.basis =
        (s3.basis (tgt.headD 0)).toNat + 2 * ECDSAAdd.regValue (tgt.drop 1 ++ [addOut]) s3.basis := by
      conv_lhs => rw [hcons, List.cons_append]
      cases h : s3.basis (tgt.headD 0) <;> (simp only [ECDSAAdd.regValue, List.foldr_cons]; rw [h]; simp)
    rw [hrv_cons, hdrop_eq, hrv3a, hs3_b0, hs2_sg, hs2_src0]
    dsimp only [b0B]
    have hbit : (sg ^^ s0B).toNat + 2 * (sg && s0B).toNat = sg.toNat + s0B.toNat := by cases sg <;> cases s0B <;> decide
    omega
  have hT1_lt_256 : T1 < 2 ^ 256 := by dsimp only [T1, Tdbl]; split_ifs <;> (have := Nat.mod_lt (2 * T) (Nat.two_pow_pos 256); omega)
  have hS_lt_256 : S < 2 ^ 256 := hS_lt.trans p_lt_two256
  obtain ⟨hrv3, ha3⟩ := regValue_snoc_split tgt addOut s3.basis ht (T1 + S) (by omega) hrv3_snoc
  -- Phase 4: selector setup via standalone `pmDoubleAdd_selSetup_spec`
  have hnd9 : [tgt.headD 0, tmpBit, sign, addOut, dOut, routed, minusF, plus2F, firstC].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      ht0_ne_tmp, ht0_ne sign (by simp), ht0_ne addOut (by simp), ht0_ne dOut (by simp),
      ht0_ne routed (by simp), ht0_ne minusF (by simp), ht0_ne plus2F (by simp), ht0_ne firstC (by simp),
      (htmp_ne sign (by simp)).symm, (htmp_ne addOut (by simp)).symm, (htmp_ne dOut (by simp)).symm,
      (htmp_ne routed (by simp)).symm, (htmp_ne minusF (by simp)).symm, (htmp_ne plus2F (by simp)).symm, (htmp_ne firstC (by simp)).symm,
      hd_sa, hd_sd, hd_sr, hd_sm, hd_sp2, hd_sfc, hd_ad, hd_ar, hd_am, hd_ap2, hd_afc,
      hd_dr, hd_dm, hd_dp2, hd_dfc, hd_rm, hd_rp2, hd_rfc, hd_mp2, hd_mfc, hd_p2fc]
  have hs4_eval : s4.phase = s3.phase ∧
      (∀ q, q ≠ addOut → q ≠ routed → q ≠ minusF → q ≠ plus2F → q ≠ firstC → s4.basis q = s3.basis q) ∧
      s4.basis addOut = pFB ∧ s4.basis routed = rB ∧ s4.basis minusF = mFB ∧
      s4.basis plus2F = p2FB ∧ s4.basis firstC = fcB := by
    have h := pmDoubleAdd_selSetup_spec (tgt.headD 0) tmpBit sign addOut dOut routed minusF plus2F firstC hnd9 s3 m4 sg dB aB b0B
      hs3_b0
      ((hs3_out tmpBit (hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem))) (htmp_ne addOut (by simp)).symm (htmp_ne dOut (by simp)).symm).trans (hcar0 tmpBit htmp_mem))
      (hs3_out sign (hnot_tgt sign (by simp)) hd_sa hd_sd)
      ha3 hs3_d
      ((hs3_out routed (hnot_tgt routed (by simp)) hd_ar.symm hd_dr.symm).trans hro0)
      ((hs3_out minusF (hnot_tgt minusF (by simp)) hd_am.symm hd_dm.symm).trans hmf0)
      ((hs3_out plus2F (hnot_tgt plus2F (by simp)) hd_ap2.symm hd_dp2.symm).trans hp20)
      ((hs3_out firstC (hnot_tgt firstC (by simp)) hd_afc.symm hd_dfc.symm).trans hfc0)
    dsimp only at h; rw [show run _ m4 s3 = s4 from hs4] at h; exact h
  -- Phase 5: `pmFoldSelected`
  have harith : (pFB.toNat + p2FB.toNat + mFB.toNat ≤ 1) ∧
      ((if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo) < 2 ^ 256) ∧
      ((decide ((if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo) % 2 = 1) ^^
        sg ^^ decide (S % 2 = 1) ^^ aB) = dB) ∧
      ((if sg then 2 ^ 256 - 1 - (if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo)
        else (if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo)) =
        (2 * T + if sg then ECDSAAdd.p - S else S) % ECDSAAdd.p) := by
    rcases hgood with hg | ⟨hsg1, hTS, _, _⟩
    · exact pmDoubleAdd_mod_exact sg T S hT_lt hS_lt hg.2.2.2.1 hg.2.2.2.2.1
    · have hmt := pmDoubleAdd_mod_exact_term T hT_lt
      have hsg' : sg = true := hsg1
      have hS' : S = T := hTS.symm
      have hT1' : T1 = 2 ^ 256 - 1 - Tdbl := by simp [T1, hsg']
      dsimp only [pFB, p2FB, mFB, rB, aB, dB, sumLo] at ⊢
      simp only [hsg', hS', hT1', ↓reduceIte]
      exact hmt.2
  have hnd_fold : (addOut :: plus2F :: minusF :: firstC :: (tgt.take fw ++ carry.take (fw - 2))).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.take_sublist fw tgt).count_le u
    have hc1 := (List.take_sublist (fw - 2) carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs4_b0 : s4.basis ((tgt.take fw).headD 0) = b0B := by
    have hhead : (tgt.take fw).headD 0 = tgt.headD 0 := by cases tgt with | nil => simp at ht | cons b _ => cases fw with | zero => omega | succ _ => rfl
    rw [hhead]
    exact (hs4_eval.2.1 _ (ht0_ne addOut (by simp)) (ht0_ne routed (by simp)) (ht0_ne minusF (by simp))
      (ht0_ne plus2F (by simp)) (ht0_ne firstC (by simp))).trans hs3_b0
  have hs4_car : ∀ w ∈ carry.take (fw - 2), s4.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs4_eval.2.1 w (hne addOut (by simp)) (hne routed (by simp)) (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
      ((hs3_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne addOut (by simp)) (hne dOut (by simp))).trans (hcar0 w hwc))
  have hs4_fc_eq : s4.basis firstC = (s4.basis ((tgt.take fw).headD 0) && (s4.basis addOut ^^ s4.basis minusF)) := by
    rw [hs4_eval.2.2.2.2.2.2, hs4_b0, hs4_eval.2.2.1, hs4_eval.2.2.2.2.1]
    dsimp only [fcB, b0B, pFB, mFB, rB]
    cases sg <;> cases dB <;> cases aB <;> cases s0B <;> rfl
  obtain ⟨hp5, hfr5, hrv5⟩ := pmFoldSelected_correct (tgt.take fw) (carry.take (fw - 2)) addOut plus2F minusF firstC
    (by simp [ht]; omega) (by simp [ht, hc]; omega) hnd_fold s4 m5
    (by rw [hs4_eval.2.2.1, hs4_eval.2.2.2.2.2.1, hs4_eval.2.2.2.2.1]; exact harith.1)
    hs4_car hs4_fc_eq
  rw [hs5] at hp5 hfr5 hrv5
  set xFold := if pFB then sumLo + cNat else if p2FB then sumLo + 2 * cNat else if mFB then sumLo - cNat else sumLo
  have hs4_tgt : ECDSAAdd.regValue tgt s4.basis = sumLo := by
    dsimp only [sumLo]; rw [← hrv3]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs4_eval.2.1 q (fun e => hnot_tgt addOut (by simp) (e ▸ hq)) (fun e => hnot_tgt routed (by simp) (e ▸ hq))
      (fun e => hnot_tgt minusF (by simp) (e ▸ hq)) (fun e => hnot_tgt plus2F (by simp) (e ▸ hq))
      (fun e => hnot_tgt firstC (by simp) (e ▸ hq))
  have hnd_tgt : tgt.Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs5_tgt : ECDSAAdd.regValue tgt s5.basis = xFold := by
    have hsp4 := regValue_take_drop tgt fw s4.basis (by omega)
    have hhi_same : ECDSAAdd.regValue (tgt.drop fw) s5.basis = ECDSAAdd.regValue (tgt.drop fw) s4.basis := by
      apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
      apply hfr5 q; intro hmt
      have h1 := List.count_pos_iff.mpr hq; have h2 := List.count_pos_iff.mpr hmt
      have h3 := List.nodup_iff_count.mp hnd_tgt q
      have h4 : tgt.count q = (tgt.take fw).count q + (tgt.drop fw).count q := by
        conv_lhs => rw [← List.take_append_drop fw tgt]; rw [List.count_append]
      omega
    have hlo_val : ECDSAAdd.regValue (tgt.take fw) s5.basis =
        (sumLo % 2 ^ fw + foldDelta fw pFB p2FB mFB) % 2 ^ fw := by
      rw [hrv5, hsp4.1, hs4_tgt, hs4_eval.2.2.1, hs4_eval.2.2.2.2.2.1, hs4_eval.2.2.2.2.1,
        List.length_take, ht, Nat.min_eq_left (by omega)]
    have hhi_val : ECDSAAdd.regValue (tgt.drop fw) s5.basis = sumLo / 2 ^ fw := by
      rw [hhi_same, hsp4.2, hs4_tgt]
    have hrec_full : ECDSAAdd.regValue tgt s5.basis =
        ECDSAAdd.regValue (tgt.take fw) s5.basis + 2 ^ fw * ECDSAAdd.regValue (tgt.drop fw) s5.basis := by
      conv_lhs => rw [← List.take_append_drop fw tgt]
      rw [regValue_append, List.length_take, ht, Nat.min_eq_left (by omega)]
    rw [hrec_full, hlo_val, hhi_val]
    have hc_lt_fw : 2 * cNat < 2 ^ fw := by
      have h35 : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
      exact h35.trans_le (Nat.pow_le_pow_right (by decide) hfw_lo)
    rcases hgood with hg | ⟨hsg1, hTS, _, _⟩
    · exact foldDelta_recombine sumLo fw pFB p2FB mFB hg.2.1 hg.2.2.1.1 hg.2.2.1.2 hc_lt_fw
    · have hmt := (pmDoubleAdd_mod_exact_term T hT_lt).1
      have hsg' : sg = true := hsg1
      have hS' : S = T := hTS.symm
      have hT1' : T1 = 2 ^ 256 - 1 - Tdbl := by simp [T1, hsg']
      have hfl : pFB = false ∧ p2FB = false ∧ mFB = false := by
        dsimp only [pFB, p2FB, mFB, rB, aB, dB, sumLo]
        simp only [hsg', hS', hT1']
        exact ⟨hmt.1, hmt.2.1, hmt.2.2.1⟩
      exact foldDelta_recombine sumLo fw pFB p2FB mFB
        (fun h => by rw [hfl.2.2] at h; cases h)
        (fun h => by rw [hfl.1] at h; cases h)
        (fun h => by rw [hfl.2.1] at h; cases h) hc_lt_fw
  have hs5_b0 : s5.basis (tgt.headD 0) = decide (xFold % 2 = 1) := by
    rw [regValue_headD_parity tgt s5.basis (by omega), hs5_tgt]
  -- Phase 6: uncompute `firstC, plus2F, minusF, routed` and clear `dOut ← false`, restore `addOut ← aB`!
  have hs5_not_tgt (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC] ∨ u ∈ src ∨ u = tmpBit) :
      s5.basis u = s4.basis u := by
    apply hfr5 u; intro hm
    rcases hu with hu | hu | rfl
    · exact hnot_tgt u (Or.inl hu) (List.mem_of_mem_take hm)
    · exact hnot_tgt u (Or.inr (Or.inl hu)) (List.mem_of_mem_take hm)
    · exact hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem)) (List.mem_of_mem_take hm)
  have hs5_src : ECDSAAdd.regValue src s5.basis = S := by
    apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : q ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs5_not_tgt q (Or.inr (Or.inl hq))).trans
      ((hs4_eval.2.1 q (hne addOut (by simp)) (hne routed (by simp)) (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
        (hs3_out q (hnot_tgt q (Or.inr (Or.inl hq))) (hne addOut (by simp)) (hne dOut (by simp))))
  have hs5_s0 : s5.basis (src.headD 0) = s0B := by
    rw [regValue_headD_parity src s5.basis (by omega), hs5_src]
  have hb0_rel : decide (xFold % 2 = 1) = ((sg ^^ s0B) ^^ (dB ^^ aB)) := by
    have h1 : (decide (xFold % 2 = 1) ^^ sg ^^ s0B ^^ aB) = dB := harith.2.2.1
    revert h1; generalize decide (xFold % 2 = 1) = bx; generalize sg = bsg; generalize s0B = bs0; generalize aB = ba; generalize dB = bd
    cases bx <;> cases bsg <;> cases bs0 <;> cases ba <;> cases bd <;> decide
  have hnd10 : [tgt.headD 0, src.headD 0, tmpBit, sign, addOut, dOut, routed, minusF, plus2F, firstC].Nodup := by
    have hs0_ne_t0 : tgt.headD 0 ≠ src.headD 0 := fun e => hnot_tgt (src.headD 0) (Or.inr (Or.inl hs0_mem)) (e ▸ ht0_mem)
    have hs0_ne_other (u : Wire) (hu : u ∈ [sign, addOut, dOut, routed, minusF, plus2F, firstC]) : src.headD 0 ≠ u := fun e => by
      have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1; have h2 := hcnt u
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    have hs0_ne_tmp : src.headD 0 ≠ tmpBit := fun e => by
      have h1 := List.count_pos_iff.mpr hs0_mem; rw [e] at h1
      have h2 := List.count_pos_iff.mpr htmp_mem; have h3 := hcnt tmpBit
      simp only [List.count_cons, List.count_append] at h3; omega
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, true_and, and_true, ← ne_eq,
      hs0_ne_t0, hs0_ne_tmp,
      hs0_ne_other sign (by simp), hs0_ne_other addOut (by simp), hs0_ne_other dOut (by simp),
      hs0_ne_other routed (by simp), hs0_ne_other minusF (by simp), hs0_ne_other plus2F (by simp), hs0_ne_other firstC (by simp),
      ht0_ne_tmp, ht0_ne sign (by simp), ht0_ne addOut (by simp), ht0_ne dOut (by simp),
      ht0_ne routed (by simp), ht0_ne minusF (by simp), ht0_ne plus2F (by simp), ht0_ne firstC (by simp),
      (htmp_ne sign (by simp)).symm, (htmp_ne addOut (by simp)).symm, (htmp_ne dOut (by simp)).symm,
      (htmp_ne routed (by simp)).symm, (htmp_ne minusF (by simp)).symm, (htmp_ne plus2F (by simp)).symm, (htmp_ne firstC (by simp)).symm,
      hd_sa, hd_sd, hd_sr, hd_sm, hd_sp2, hd_sfc, hd_ad, hd_ar, hd_am, hd_ap2, hd_afc,
      hd_dr, hd_dm, hd_dp2, hd_dfc, hd_rm, hd_rp2, hd_rfc, hd_mp2, hd_mfc, hd_p2fc]
  have hs6_eval : s6.phase = s5.phase ∧
      (∀ q, q ≠ addOut → q ≠ dOut → q ≠ routed → q ≠ minusF → q ≠ plus2F → q ≠ firstC → s6.basis q = s5.basis q) ∧
      s6.basis addOut = aB ∧ s6.basis dOut = false ∧ s6.basis routed = false ∧
      s6.basis minusF = false ∧ s6.basis plus2F = false ∧ s6.basis firstC = false := by
    have h := pmDoubleAdd_selUncomp_spec (tgt.headD 0) (src.headD 0) tmpBit sign addOut dOut routed minusF plus2F firstC hnd10 s5 m6 sg dB aB s0B
      (hs5_b0.trans hb0_rel) hs5_s0
      ((hs5_not_tgt tmpBit (Or.inr (Or.inr rfl))).trans
        ((hs4_eval.2.1 tmpBit (htmp_ne addOut (by simp)).symm (htmp_ne routed (by simp)).symm
          (htmp_ne minusF (by simp)).symm (htmp_ne plus2F (by simp)).symm (htmp_ne firstC (by simp)).symm).trans
          ((hs3_out tmpBit (hnot_tgt tmpBit (Or.inr (Or.inr htmp_mem))) (htmp_ne addOut (by simp)).symm (htmp_ne dOut (by simp)).symm).trans
            (hcar0 tmpBit htmp_mem))))
      ((hs5_not_tgt sign (by simp)).trans ((hs4_eval.2.1 sign hd_sa hd_sr hd_sm hd_sp2 hd_sfc).trans (hs3_out sign (hnot_tgt sign (by simp)) hd_sa hd_sd)))
      ((hs5_not_tgt addOut (by simp)).trans hs4_eval.2.2.1)
      ((hs5_not_tgt dOut (by simp)).trans ((hs4_eval.2.1 dOut hd_ad.symm hd_dr hd_dm hd_dp2 hd_dfc).trans hs3_d))
      ((hs5_not_tgt routed (by simp)).trans hs4_eval.2.2.2.1)
      ((hs5_not_tgt minusF (by simp)).trans hs4_eval.2.2.2.2.1)
      ((hs5_not_tgt plus2F (by simp)).trans hs4_eval.2.2.2.2.2.1)
      ((hs5_not_tgt firstC (by simp)).trans hs4_eval.2.2.2.2.2.2)
    dsimp only at h; rw [show run _ m6 s5 = s6 from hs6] at h; exact h
  -- Phase 7: `compareLt` erases `addOut ← false`!
  have hnd_cmp : (addOut :: routed :: (tgt.drop (256 - fk) ++ src.drop (256 - fk) ++ carry.take fk)).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u
    have ht1 := (List.drop_sublist (256 - fk) tgt).count_le u
    have hs1 := (List.drop_sublist (256 - fk) src).count_le u
    have hc1 := (List.take_sublist fk carry).count_le u
    simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hs6_car : ∀ w ∈ carry.take fk, s6.basis w = false := fun w hw => by
    have hwc := List.mem_of_mem_take hw
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : w ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hwc; have h2 := hcnt w
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact (hs6_eval.2.1 w (hne addOut (by simp)) (hne dOut (by simp)) (hne routed (by simp))
      (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
      ((hfr5 w (fun hm => hnot_tgt w (Or.inr (Or.inr hwc)) (List.mem_of_mem_take hm))).trans
        ((hs4_eval.2.1 w (hne addOut (by simp)) (hne routed (by simp)) (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))).trans
          ((hs3_out w (hnot_tgt w (Or.inr (Or.inr hwc))) (hne addOut (by simp)) (hne dOut (by simp))).trans (hcar0 w hwc))))
  obtain ⟨hs7_ph', hs7_other, hs7_ao'⟩ := compareLt_correct none (tgt.drop (256 - fk)) (src.drop (256 - fk)) (carry.take fk) routed addOut
    hnd_cmp (by simp) (by simp [ht, hs]) (by simp [hs, hc]; omega) s6 m7 hs6_eval.2.2.2.2.1 hs6_car
  rw [hs7] at hs7_ph' hs7_other hs7_ao'
  have hs6_tgt : ECDSAAdd.regValue tgt s6.basis = xFold := by
    rw [← hs5_tgt]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    exact hs6_eval.2.1 q (fun e => hnot_tgt addOut (by simp) (e ▸ hq)) (fun e => hnot_tgt dOut (by simp) (e ▸ hq))
      (fun e => hnot_tgt routed (by simp) (e ▸ hq)) (fun e => hnot_tgt minusF (by simp) (e ▸ hq))
      (fun e => hnot_tgt plus2F (by simp) (e ▸ hq)) (fun e => hnot_tgt firstC (by simp) (e ▸ hq))
  have hs6_src : ECDSAAdd.regValue src s6.basis = S := by
    rw [← hs5_src]; apply ECDSAAdd.Arithmetic.regValue_congr; intro q hq
    have hne (u : Wire) (hu : u ∈ [addOut, dOut, routed, minusF, plus2F, firstC]) : q ≠ u := fun e => by
      subst e; have h1 := List.count_pos_iff.mpr hq; have h2 := hcnt q
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at h2; omega)
    exact hs6_eval.2.1 q (hne addOut (by simp)) (hne dOut (by simp)) (hne routed (by simp))
      (hne minusF (by simp)) (hne plus2F (by simp)) (hne firstC (by simp))
  have hcmp_match : decide (ECDSAAdd.regValue (tgt.drop (256 - fk)) s6.basis < ECDSAAdd.regValue (src.drop (256 - fk)) s6.basis) = aB := by
    rw [(regValue_take_drop tgt (256 - fk) s6.basis (by omega)).2,
        (regValue_take_drop src (256 - fk) s6.basis (by omega)).2, hs6_tgt, hs6_src]
    rcases hgood with hg | ⟨hsg1, hTS, _, hfk1⟩
    · have hd_lo : sumLo ≤ xFold + cNat := by dsimp only [xFold]; split_ifs <;> omega
      have hd_hi : xFold ≤ sumLo + 2 * cNat := by dsimp only [xFold]; split_ifs <;> omega
      exact pmAddHalve_cmp_exact (by omega) T1 S xFold hT1_lt_256 hS_lt_256 hg.2.2.2.2.2.1 hg.2.2.2.2.2.2 hd_lo hd_hi
    · have hmt := (pmDoubleAdd_mod_exact_term T hT_lt).1
      have hsg' : sg = true := hsg1
      have hS' : S = T := hTS.symm
      have hT1' : T1 = 2 ^ 256 - 1 - Tdbl := by simp [T1, hsg']
      have hfl : pFB = false ∧ p2FB = false ∧ mFB = false ∧ sumLo = 2 ^ 256 - 1 - T ∧ aB = dB := by
        dsimp only [pFB, p2FB, mFB, rB, aB, dB, sumLo]
        simp only [hsg', hS', hT1']
        exact hmt
      have hxf : xFold = 2 ^ 256 - 1 - T := by
        simp only [xFold, hfl.1, hfl.2.1, hfl.2.2.1, Bool.false_eq_true, ↓reduceIte, hfl.2.2.2.1]
      rw [hxf, hS', hfl.2.2.2.2]
      exact pmDoubleAdd_cmp_exact_term fk T hfk1 (by omega) (hT_lt.trans p_lt_two256)
  have hs7_ao : s7.basis addOut = false := by
    rw [hs7_ao']; simp only [controlValue, hs6_eval.2.2.1, hcmp_match, Bool.true_and, Bool.xor_self]
  have hs7_ph : s7.phase = s.phase :=
    hs7_ph'.trans (hs6_eval.1.trans (hp5.trans (hs4_eval.1.trans (hp3.trans (hp2.trans hp1)))))
  -- Phase 8: final `ctrlNotReg sign tgt`
  have hnd_not : (sign :: tgt).Nodup := by
    apply List.nodup_iff_count.mpr; intro u; have := hcnt u; simp only [List.count_cons, List.count_append] at this ⊢; omega
  obtain ⟨hp8, hfr8, hrv8⟩ := ctrlNotReg_correct sign tgt hnd_not s7 m8
  rw [hs8] at hp8 hfr8 hrv8
  have hs7_sg : s7.basis sign = sg :=
    (hs7_other sign hd_sa).trans ((hs6_eval.2.1 sign hd_sa hd_sd hd_sr hd_sm hd_sp2 hd_sfc).trans
      ((hs5_not_tgt sign (by simp)).trans ((hs4_eval.2.1 sign hd_sa hd_sr hd_sm hd_sp2 hd_sfc).trans
        (hs3_out sign (hnot_tgt sign (by simp)) hd_sa hd_sd))))
  have hs7_tgt : ECDSAAdd.regValue tgt s7.basis = xFold :=
    (ECDSAAdd.Arithmetic.regValue_congr tgt _ _ (fun q hq => hs7_other q (fun e => hnot_tgt addOut (by simp) (e ▸ hq)))).trans hs6_tgt
  rw [ht, hs7_sg, hs7_tgt] at hrv8
  refine ⟨hp8.trans hs7_ph, ?_, ?_⟩
  · intro q hq
    rw [hfr8 q hq]
    by_cases hqa : q = addOut
    · rw [hqa, hs7_ao, hao0]
    · rw [hs7_other q hqa]
      by_cases hqd : q = dOut
      · rw [hqd, hs6_eval.2.2.2.1, hdo0]
      · by_cases hqr : q = routed
        · rw [hqr, hs6_eval.2.2.2.2.1, hro0]
        · by_cases hqm : q = minusF
          · rw [hqm, hs6_eval.2.2.2.2.2.1, hmf0]
          · by_cases hqp2 : q = plus2F
            · rw [hqp2, hs6_eval.2.2.2.2.2.2.1, hp20]
            · by_cases hqfc : q = firstC
              · rw [hqfc, hs6_eval.2.2.2.2.2.2.2, hfc0]
              · exact (hs6_eval.2.1 q hqa hqd hqr hqm hqp2 hqfc).trans
                  ((hfr5 q (fun hm => hq (List.mem_of_mem_take hm))).trans
                    ((hs4_eval.2.1 q hqa hqr hqm hqp2 hqfc).trans (hs3_out q hq hqa hqd)))
  · rw [hrv8]; exact harith.2.2.2


theorem pmAddHalve2_bad_card {ck fk fw : Nat} (hck_lo : 1 ≤ ck) (hck : ck ≤ 85) (hfk : fk ≤ 256) (hfw : 35 ≤ fw) (hfw_hi : fw ≤ 256)
    (sign : Bool) (α β : ECDSAAdd.Fp)
    (hα : α ≠ 0) (hγ : (if sign then α - β else α + β) ≠ 0) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMAddHalve2 (ck - 1) fk fw sign (α * κ).val (β * κ).val)).card ≤
      2 * 2 ^ (256 - ck) + 2 ^ (256 - fk) + (cNat + cNat / 2) * 2 ^ (256 - fw) + 9 * cNat := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let γ : ECDSAAdd.Fp := if sign then α - β else α + β
  let B1 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    ¬ GoodChunkedAdd2 (ck - 1) (if sign then 2 ^ 256 - 1 - (α * κ).val else (α * κ).val))
  let B2 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let T1 := if sign then 2 ^ 256 - 1 - (α * κ).val else (α * κ).val
    ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
  let B3 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let U := (γ * κ).val
    U < 3 * cNat ∨ ECDSAAdd.p ≤ U + 3 * cNat ∨
      (U % 2 ^ fw < cNat ∧ (sign = false ∨ U % 2 = 1)) ∨
      (sign = true ∧ 2 ^ fw ≤ U % 2 ^ fw + cNat))
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMAddHalve2 (ck - 1) fk fw sign (α * κ).val (β * κ).val) ⊆ B1 ∪ B2 ∪ B3 := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3] at hκ ⊢
    by_contra hnot
    push_neg at hnot
    obtain ⟨⟨h1, h2a, h2b⟩, h3a, h3b, h3c, h3d⟩ := hnot
    apply hκ
    have h4 :
        let T1 := if sign then 2 ^ 256 - 1 - (α * κ).val else (α * κ).val
        let sumLo := (T1 + (β * κ).val) % 2 ^ 256
        let ov := decide (2 ^ 256 ≤ T1 + (β * κ).val)
        let par := decide (sumLo % 2 = 1)
        let nsP := (!sign) && par
        let sP := par ^^ nsP
        let minusF := (!ov) && nsP
        let plus2F := ov && sP
        let plusF := par ^^ sign ^^ minusF
        (minusF = true → cNat ≤ sumLo % 2 ^ fw) ∧
        ((plusF = true → sumLo % 2 ^ fw + cNat < 2 ^ fw) ∧
         (plus2F = true → sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw)) ∧
        cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 := by
      dsimp only
      have hp := p_add_cNat
      have hT : (α * κ).val < ECDSAAdd.p := (α * κ).isLt
      have hS : (β * κ).val < ECDSAAdd.p := (β * κ).isLt
      have hc_fw : 3 * cNat < 2 ^ fw := by
        have : 3 * cNat < 2 ^ 35 := by unfold cNat; decide
        exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
      cases hsi : sign
      · have hU_eq : (γ * κ).val = ((α * κ).val + (β * κ).val) % ECDSAAdd.p := by
          have : γ * κ = α * κ + β * κ := by dsimp only [γ]; rw [hsi]; simp only [Bool.false_eq_true, ↓reduceIte, add_mul]
          rw [this, ZMod.val_add]
        simp only [hsi, Bool.false_eq_true, ↓reduceIte] at h3a h3b ⊢
        have h3c' : cNat ≤ (γ * κ).val % 2 ^ fw := by
          by_contra hlt; exact (h3c (not_le.mp hlt)).1 hsi
        by_cases hsum_p : (α * κ).val + (β * κ).val < ECDSAAdd.p
        · have hU : (γ * κ).val = (α * κ).val + (β * κ).val := by rw [hU_eq, Nat.mod_eq_of_lt hsum_p]
          have hlo : ((α * κ).val + (β * κ).val) % 2 ^ 256 = (γ * κ).val := by rw [Nat.mod_eq_of_lt (by omega), hU]
          have hov : decide (2 ^ 256 ≤ (α * κ).val + (β * κ).val) = false := decide_eq_false (by omega)
          rw [hov, hlo]
          refine ⟨fun _ => by omega, ⟨fun hf => ?_, fun hf => ?_⟩, by omega, by omega⟩
          · cases decide ((γ * κ).val % 2 = 1) <;> simp at hf
          · cases decide ((γ * κ).val % 2 = 1) <;> simp at hf
        · by_cases hsum_256 : (α * κ).val + (β * κ).val < 2 ^ 256
          · have hU : (γ * κ).val = (α * κ).val + (β * κ).val - ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          · have hU : (γ * κ).val = (α * κ).val + (β * κ).val - ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hlo : ((α * κ).val + (β * κ).val) % 2 ^ 256 = (γ * κ).val - cNat := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hov : decide (2 ^ 256 ≤ (α * κ).val + (β * κ).val) = true := decide_eq_true (by omega)
            have hmod_sub : ((γ * κ).val - cNat) % 2 ^ fw = (γ * κ).val % 2 ^ fw - cNat := by
              have hdiv := Nat.div_add_mod (γ * κ).val (2 ^ fw)
              have heq : (γ * κ).val - cNat = ((γ * κ).val % 2 ^ fw - cNat) + 2 ^ fw * ((γ * κ).val / 2 ^ fw) := by omega
              rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega)]
            rw [hov, hlo, hmod_sub]
            have hm_lt : (γ * κ).val % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
            refine ⟨fun hf => by simp at hf, ⟨fun _ => by omega, fun hf => ?_⟩, by omega, by omega⟩
            cases decide (((γ * κ).val - cNat) % 2 = 1) <;> simp at hf
      · have hU_eq : (γ * κ).val = ((α * κ).val + ECDSAAdd.p - (β * κ).val) % ECDSAAdd.p := by
          have h1 : γ * κ = α * κ - β * κ := by dsimp only [γ]; rw [hsi]; simp only [↓reduceIte, sub_mul]
          have h2 : α * κ - β * κ = (((α * κ).val + ECDSAAdd.p - (β * κ).val : Nat) : ECDSAAdd.Fp) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]
          rw [h1, h2, ZMod.val_natCast]
        simp only [hsi, ↓reduceIte] at h3a h3b ⊢
        have h3d' : (γ * κ).val % 2 ^ fw + cNat < 2 ^ fw := h3d hsi
        have h3c_odd : (γ * κ).val % 2 = 1 → cNat ≤ (γ * κ).val % 2 ^ fw := fun hodd => by
          by_contra hlt; exact (h3c (not_le.mp hlt)).2 hodd
        by_cases hST : (β * κ).val ≤ (α * κ).val
        · have hU : (γ * κ).val = (α * κ).val - (β * κ).val := by
            rw [hU_eq, Nat.mod_eq_sub_mod (by omega), show (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p = (α * κ).val - (β * κ).val by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hlo : (2 ^ 256 - 1 - (α * κ).val + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - (γ * κ).val := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hov : decide (2 ^ 256 ≤ 2 ^ 256 - 1 - (α * κ).val + (β * κ).val) = false := decide_eq_false (by omega)
          have hmod_comp : (2 ^ 256 - 1 - (γ * κ).val) % 2 ^ fw = 2 ^ fw - 1 - (γ * κ).val % 2 ^ fw := by
            have hq_lt : (γ * κ).val / 2 ^ fw < 2 ^ (256 - fw) := by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; omega
            have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add, Nat.add_sub_cancel' hfw_hi]
            have hdiv := Nat.div_add_mod (γ * κ).val (2 ^ fw)
            have hmul : 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) = 2 ^ 256 - 2 ^ fw - 2 ^ fw * ((γ * κ).val / 2 ^ fw) := by
              have h1 : 2 ^ fw * (2 ^ (256 - fw) - 1) = 2 ^ 256 - 2 ^ fw := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
              rw [Nat.mul_sub_left_distrib, h1]
            have hle : 2 ^ fw * ((γ * κ).val / 2 ^ fw) + 2 ^ fw ≤ 2 ^ 256 := by
              have := Nat.mul_le_mul_left (2 ^ fw) (Nat.succ_le_of_lt hq_lt); rw [Nat.mul_succ, hpow] at this; exact this
            have heq : 2 ^ 256 - 1 - (γ * κ).val = (2 ^ fw - 1 - (γ * κ).val % 2 ^ fw) + 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) := by
              have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega)]
          rw [hov, hlo, hmod_comp]
          refine ⟨fun hf => by simp at hf, ⟨fun hpf => ?_, fun hf => by simp at hf⟩, by omega, by omega⟩
          have hpar0 : decide ((2 ^ 256 - 1 - (γ * κ).val) % 2 = 1) = false := by
            revert hpf; cases decide ((2 ^ 256 - 1 - (γ * κ).val) % 2 = 1) <;> simp
          have hU_odd : (γ * κ).val % 2 = 1 := by
            have h256_ev : (2 ^ 256 : Nat) % 2 = 0 := by decide
            have hltU : (γ * κ).val < 2 ^ 256 := (ZMod.val_lt _).trans p_lt_two256
            have h0 : (2 ^ 256 - 1 - (γ * κ).val) % 2 ≠ 1 := of_decide_eq_false hpar0
            omega
          have := h3c_odd hU_odd; omega
        · have hU : (γ * κ).val = ECDSAAdd.p - ((β * κ).val - (α * κ).val) := by
            rw [hU_eq, show (α * κ).val + ECDSAAdd.p - (β * κ).val = ECDSAAdd.p - ((β * κ).val - (α * κ).val) by omega,
              Nat.mod_eq_of_lt (by omega)]
          have hlo : (2 ^ 256 - 1 - (α * κ).val + (β * κ).val) % 2 ^ 256 = ECDSAAdd.p - 1 - (γ * κ).val := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hov : decide (2 ^ 256 ≤ 2 ^ 256 - 1 - (α * κ).val + (β * κ).val) = true := decide_eq_true (by omega)
          have hmod_comp : (ECDSAAdd.p - 1 - (γ * κ).val) % 2 ^ fw = 2 ^ fw - 1 - cNat - (γ * κ).val % 2 ^ fw := by
            have hq_lt : (γ * κ).val / 2 ^ fw < 2 ^ (256 - fw) := by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; omega
            have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add, Nat.add_sub_cancel' hfw_hi]
            have hdiv := Nat.div_add_mod (γ * κ).val (2 ^ fw)
            have hmul : 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) = 2 ^ 256 - 2 ^ fw - 2 ^ fw * ((γ * κ).val / 2 ^ fw) := by
              have h1 : 2 ^ fw * (2 ^ (256 - fw) - 1) = 2 ^ 256 - 2 ^ fw := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
              rw [Nat.mul_sub_left_distrib, h1]
            have hle : 2 ^ fw * ((γ * κ).val / 2 ^ fw) + 2 ^ fw ≤ 2 ^ 256 := by
              have := Nat.mul_le_mul_left (2 ^ fw) (Nat.succ_le_of_lt hq_lt); rw [Nat.mul_succ, hpow] at this; exact this
            have heq : ECDSAAdd.p - 1 - (γ * κ).val = (2 ^ fw - 1 - cNat - (γ * κ).val % 2 ^ fw) + 2 ^ fw * (2 ^ (256 - fw) - 1 - (γ * κ).val / 2 ^ fw) := by
              have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (γ * κ).val (Nat.two_pow_pos fw); omega)]
          rw [hov, hlo, hmod_comp]
          refine ⟨fun hf => by simp at hf, ⟨fun _ => by omega, fun hp2f => ?_⟩, by omega, by omega⟩
          have hpar1 : decide ((ECDSAAdd.p - 1 - (γ * κ).val) % 2 = 1) = true := by
            revert hp2f; cases decide ((ECDSAAdd.p - 1 - (γ * κ).val) % 2 = 1) <;> simp
          have hU_odd : (γ * κ).val % 2 = 1 := by
            have hp_odd : ECDSAAdd.p % 2 = 1 := by decide
            have hltU : (γ * κ).val < ECDSAAdd.p := ZMod.val_lt _
            have h1 : (ECDSAAdd.p - 1 - (γ * κ).val) % 2 = 1 := of_decide_eq_true hpar1
            omega
          have := h3c_odd hU_odd; omega
    exact ⟨h1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h2a, h2b⟩
  -- Now bound `B1.card`, `B2.card`, `B3.card` via bijections `κ ↦ α * κ` and `κ ↦ γ * κ`!
  have hB1 : B1.card ≤ 2 * 2 ^ (256 - ck) := by
    have hpow2 : 2 ^ (256 - (ck - 1)) = 2 * 2 ^ (256 - ck) := by rw [← pow_succ']; congr 1; omega
    let g1 : ECDSAAdd.Fp → Fin (2 ^ 256) := fun κ =>
      ⟨if sign then 2 ^ 256 - 1 - (α * κ).val else (α * κ).val, by
        have hlt : (α * κ).val < 2 ^ 256 := (α * κ).isLt.trans p_lt_two256
        split_ifs <;> omega⟩
    have hinj : Set.InjOn g1 (B1 : Set ECDSAAdd.Fp) := fun a _ b _ heq => by
      have ha_lt : (α * a).val < 2 ^ 256 := (α * a).isLt.trans p_lt_two256
      have hb_lt : (α * b).val < 2 ^ 256 := (α * b).isLt.trans p_lt_two256
      have hv := congrArg Fin.val heq
      dsimp only [g1] at hv
      cases hsi : sign <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hv
      · exact mul_left_cancel₀ hα (ZMod.val_injective _ hv)
      · exact mul_left_cancel₀ hα (ZMod.val_injective _ (by omega))
    have hmaps : Set.MapsTo g1 (B1 : Set ECDSAAdd.Fp)
        (Finset.univ.filter (fun x : Fin (2 ^ 256) => ¬ GoodChunkedAdd2 (ck - 1) x.val) : Set (Fin (2 ^ 256))) := by
      intro κ hκ
      simp only [Finset.mem_coe, B1, Finset.mem_filter, Finset.mem_univ, true_and, g1] at hκ ⊢
      exact hκ
    exact (Finset.card_le_card_of_injOn g1 hmaps hinj).trans ((goodChunkedAdd2_bad_card (by omega)).trans_eq hpow2)
  have hB2 : B2.card ≤ 2 ^ (256 - fk) + 3 * cNat := by
    let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun κ => α * κ
    have hinj : Set.InjOn f (B2 : Set ECDSAAdd.Fp) := fun a _ b _ heq => mul_left_cancel₀ hα heq
    let S2 := Finset.univ.filter (fun z : ECDSAAdd.Fp =>
      let T1 := if sign then 2 ^ 256 - 1 - z.val else z.val
      ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
    have hmaps : Set.MapsTo f (B2 : Set ECDSAAdd.Fp) (S2 : Set ECDSAAdd.Fp) := by
      intro κ hκ; simpa [B2, S2, f] using hκ
    have hS2 : S2.card ≤ 2 ^ (256 - fk) + 3 * cNat := by
      have hp := p_add_cNat
      have hpow_pos : 0 < 2 ^ (256 - fk) := Nat.two_pow_pos (256 - fk)
      cases hsi : sign
      · -- `z.val < cNat ∨ 2^256 ≤ z.val + 2^(256-fk) + 2*cNat`
        let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fk) + 3 * cNat) := fun z =>
          if h1 : z.val < cNat then ⟨z.val, by omega⟩
          else ⟨cNat + (2 ^ 256 - 1 - z.val) % (2 ^ (256 - fk) + 2 * cNat), by
            have := Nat.mod_lt (2 ^ 256 - 1 - z.val) (by omega : 0 < 2 ^ (256 - fk) + 2 * cNat); omega⟩
        have hginj : Set.InjOn g (S2 : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S2, hsi, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at ha hb
          have ha_lt : a.val < 2 ^ 256 := a.isLt.trans p_lt_two256
          have hb_lt : b.val < 2 ^ 256 := b.isLt.trans p_lt_two256
          dsimp only [g] at heq
          split_ifs at heq with h1 h2 h2
          · simp only [Fin.mk.injEq] at heq; exact ZMod.val_injective _ heq
          · simp only [Fin.mk.injEq] at heq; omega
          · simp only [Fin.mk.injEq] at heq; omega
          · simp only [Fin.mk.injEq] at heq
            have ha2 : 2 ^ 256 ≤ a.val + 2 ^ (256 - fk) + 2 * cNat := by rcases ha with h | h; omega; exact h
            have hb2 : 2 ^ 256 ≤ b.val + 2 ^ (256 - fk) + 2 * cNat := by rcases hb with h | h; omega; exact h
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
            exact ZMod.val_injective _ (by omega)
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
      · -- `z.val < 2^(256 - fk) + 2 * cNat` (since `2^256 - 1 - z.val ≥ cNat` always for `z.val < p`)
        let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fk) + 3 * cNat) := fun z =>
          ⟨z.val % (2 ^ (256 - fk) + 3 * cNat), Nat.mod_lt _ (by have := Nat.two_pow_pos (256 - fk); omega)⟩
        have hginj : Set.InjOn g (S2 : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S2, hsi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at ha hb
          have ha_lt : a.val < ECDSAAdd.p := a.isLt; have hb_lt : b.val < ECDSAAdd.p := b.isLt
          have ha2 : a.val < 2 ^ (256 - fk) + 3 * cNat := by rcases ha with h | h <;> omega
          have hb2 : b.val < 2 ^ (256 - fk) + 3 * cNat := by rcases hb with h | h <;> omega
          simp only [g, Fin.mk.injEq, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at heq
          exact ZMod.val_injective _ heq
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hS2
  have hB3 : B3.card ≤ (cNat + cNat / 2) * 2 ^ (256 - fw) + 6 * cNat := by
    let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun κ => γ * κ
    have hinj : Set.InjOn f (B3 : Set ECDSAAdd.Fp) := fun a _ b _ heq => mul_left_cancel₀ hγ heq
    let S3a := Finset.univ.filter (fun z : ECDSAAdd.Fp => z.val < 3 * cNat ∨ ECDSAAdd.p ≤ z.val + 3 * cNat)
    let S3b := Finset.univ.filter (fun z : ECDSAAdd.Fp =>
      (z.val % 2 ^ fw < cNat ∧ (sign = false ∨ z.val % 2 = 1)) ∨ (sign = true ∧ 2 ^ fw ≤ z.val % 2 ^ fw + cNat))
    have hmaps : Set.MapsTo f (B3 : Set ECDSAAdd.Fp) ((S3a ∪ S3b : Finset ECDSAAdd.Fp) : Set ECDSAAdd.Fp) := by
      intro κ hκ; simp only [Finset.mem_coe, B3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S3a, S3b, f] at hκ ⊢
      rcases hκ with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hc3a : S3a.card ≤ 6 * cNat := by
      have hc_pos : 0 < 3 * cNat := by unfold cNat; decide
      let g : ECDSAAdd.Fp → Fin (6 * cNat) := fun z =>
        if h1 : z.val < 3 * cNat then ⟨z.val, by omega⟩
        else ⟨3 * cNat + (ECDSAAdd.p - 1 - z.val) % (3 * cNat), by
          have := Nat.mod_lt (ECDSAAdd.p - 1 - z.val) hc_pos; omega⟩
      have hginj : Set.InjOn g (S3a : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S3a, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha_lt : a.val < ECDSAAdd.p := ZMod.val_lt a
        have hb_lt : b.val < ECDSAAdd.p := ZMod.val_lt b
        dsimp only [g] at heq
        split_ifs at heq with h1 h2 h2
        · simp only [Fin.mk.injEq] at heq; exact ZMod.val_injective _ heq
        · simp only [Fin.mk.injEq] at heq; omega
        · simp only [Fin.mk.injEq] at heq; omega
        · simp only [Fin.mk.injEq] at heq
          have ha2 : ECDSAAdd.p ≤ a.val + 3 * cNat := by rcases ha with h | h; omega; exact h
          have hb2 : ECDSAAdd.p ≤ b.val + 3 * cNat := by rcases hb with h | h; omega; exact h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
          exact ZMod.val_injective _ (by omega)
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    have hc3b : S3b.card ≤ (cNat + cNat / 2) * 2 ^ (256 - fw) := by
      have hc_pos : 0 < cNat := by unfold cNat; decide
      have hc_odd : cNat % 2 = 1 := by unfold cNat; decide
      cases hsi : sign
      · let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fw)) × Fin cNat := fun z =>
          (⟨z.val / 2 ^ fw, by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]
              exact z.isLt.trans p_lt_two256⟩,
           ⟨z.val % 2 ^ fw % cNat, Nat.mod_lt _ hc_pos⟩)
        have hginj : Set.InjOn g (S3b : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S3b, hsi, Bool.false_eq_true, false_and, or_false, true_or, and_true,
            Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hq : ZMod.val a / 2 ^ fw = ZMod.val b / 2 ^ fw := congrArg (fun x => x.1.val) heq
          have hr : ZMod.val a % 2 ^ fw % cNat = ZMod.val b % 2 ^ fw % cNat := congrArg (fun x => x.2.val) heq
          rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hr
          exact ZMod.val_injective _ (by rw [← Nat.div_add_mod (ZMod.val a) (2 ^ fw), ← Nat.div_add_mod (ZMod.val b) (2 ^ fw), hq, hr])
        have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
        rw [Nat.mul_comm] at hcard
        exact hcard.trans (Nat.mul_le_mul_right _ (by omega))
      · let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fw)) × Fin (cNat + cNat / 2) := fun z =>
          (⟨z.val / 2 ^ fw, by
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]
              exact z.isLt.trans p_lt_two256⟩,
           if h1 : z.val % 2 ^ fw < cNat then ⟨(z.val % 2 ^ fw) / 2, by omega⟩
           else ⟨cNat / 2 + (2 ^ fw - 1 - z.val % 2 ^ fw) % cNat, by
             have := Nat.mod_lt (2 ^ fw - 1 - z.val % 2 ^ fw) hc_pos; omega⟩)
        have hginj : Set.InjOn g (S3b : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S3b, hsi, Bool.true_eq_false, false_or, true_and,
            Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hq : ZMod.val a / 2 ^ fw = ZMod.val b / 2 ^ fw := congrArg (fun x => x.1.val) heq
          have hr := congrArg (fun x => x.2.val) heq
          dsimp only [g] at hr
          have ham : ZMod.val a % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
          have hbm : ZMod.val b % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
          have h2dvd : 2 ∣ 2 ^ fw := ⟨2 ^ (fw - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩
          have hmod_eq : ZMod.val a % 2 ^ fw = ZMod.val b % 2 ^ fw := by
            split_ifs at hr with h1 h2 h2
            · dsimp only at hr
              have ha_odd : ZMod.val a % 2 ^ fw % 2 = 1 := by
                rw [Nat.mod_mod_of_dvd _ h2dvd]
                rcases ha with ⟨_, ho⟩ | hhi
                · exact ho
                · have hc_fw : 2 * cNat < 2 ^ fw := by
                    have : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
                    exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
                  omega
              have hb_odd : ZMod.val b % 2 ^ fw % 2 = 1 := by
                rw [Nat.mod_mod_of_dvd _ h2dvd]
                rcases hb with ⟨_, ho⟩ | hhi
                · exact ho
                · have hc_fw : 2 * cNat < 2 ^ fw := by
                    have : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
                    exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
                  omega
              omega
            · dsimp only at hr
              have ha_odd : ZMod.val a % 2 ^ fw % 2 = 1 := by
                rw [Nat.mod_mod_of_dvd _ h2dvd]
                rcases ha with ⟨_, ho⟩ | hhi
                · exact ho
                · have hc_fw : 2 * cNat < 2 ^ fw := by
                    have : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
                    exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
                  omega
              omega
            · dsimp only at hr
              have hb_odd : ZMod.val b % 2 ^ fw % 2 = 1 := by
                rw [Nat.mod_mod_of_dvd _ h2dvd]
                rcases hb with ⟨_, ho⟩ | hhi
                · exact ho
                · have hc_fw : 2 * cNat < 2 ^ fw := by
                    have : 2 * cNat < 2 ^ 35 := by unfold cNat; decide
                    exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
                  omega
              omega
            · dsimp only at hr
              have ha2 : 2 ^ fw ≤ ZMod.val a % 2 ^ fw + cNat := by rcases ha with ⟨hlt, _⟩ | h; omega; exact h
              have hb2 : 2 ^ fw ≤ ZMod.val b % 2 ^ fw + cNat := by rcases hb with ⟨hlt, _⟩ | h; omega; exact h
              have hma : (2 ^ fw - 1 - ZMod.val a % 2 ^ fw) % cNat = 2 ^ fw - 1 - ZMod.val a % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
              have hmb : (2 ^ fw - 1 - ZMod.val b % 2 ^ fw) % cNat = 2 ^ fw - 1 - ZMod.val b % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
              rw [hma, hmb] at hr; omega
          exact ZMod.val_injective _ (by rw [← Nat.div_add_mod (ZMod.val a) (2 ^ fw), ← Nat.div_add_mod (ZMod.val b) (2 ^ fw), hq, hmod_eq])
        have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
        rw [Nat.mul_comm] at hcard; exact hcard
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans ((Finset.card_union_le S3a S3b).trans (by omega))
  have htot := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hB1 hB2)) hB3))
  omega


theorem pmDoubleAdd2_bad_card {ck fk fw : Nat} (hck_lo : 1 ≤ ck) (hck : ck ≤ 85) (hfk : fk ≤ 255) (hfw : 35 ≤ fw) (hfw_hi : fw ≤ 256)
    (sign : Bool) (α β : ECDSAAdd.Fp)
    (hα : α ≠ 0) (hγ : (if sign then 2 * α - β else 2 * α + β) ≠ 0) :
    (Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMDoubleAdd2 (ck - 1) fk fw sign (α * κ).val (β * κ).val)).card ≤
      2 * 2 ^ (256 - ck) + 2 ^ (256 - fk) + 2 * cNat * 2 ^ (256 - fw) + 10 * cNat := by
  haveI : NeZero ECDSAAdd.p := ⟨Nat.ne_of_gt p_pos⟩
  haveI : Fact (Nat.Prime ECDSAAdd.p) := ⟨ECDSAAdd.Secp256k1.p_prime⟩
  let γ : ECDSAAdd.Fp := if sign then 2 * α - β else 2 * α + β
  -- Helper: any subset of `z : Fp` satisfying a predicate on `(2 * z.val) % 2^256` splits by `z.val < 2^255` vs `2^255 ≤ z.val`,
  -- each mapping injectively into `Fin (2^256)` via `z ↦ (2*z.val) % 2^256` (whose image is strictly even)!
  let B1 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let Tdbl := (2 * (α * κ).val) % 2 ^ 256
    ¬ GoodChunkedAdd2 (ck - 1) (if sign then 2 ^ 256 - 1 - Tdbl else Tdbl))
  let B2 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let Tdbl := (2 * (α * κ).val) % 2 ^ 256
    let T1 := if sign then 2 ^ 256 - 1 - Tdbl else Tdbl
    ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
  let B3 := Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
    let U := (γ * κ).val
    U < 3 * cNat ∨ ECDSAAdd.p ≤ U + 3 * cNat ∨
      (if sign then U % 2 ^ fw < cNat ∨ 2 ^ fw ≤ U % 2 ^ fw + cNat else U % 2 ^ fw < 2 * cNat))
  have hsub : Finset.univ.filter (fun κ : ECDSAAdd.Fp =>
      ¬ GoodPMDoubleAdd2 (ck - 1) fk fw sign (α * κ).val (β * κ).val) ⊆ B1 ∪ B2 ∪ B3 := by
    intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, B1, B2, B3] at hκ ⊢
    by_contra hnot
    push_neg at hnot
    obtain ⟨⟨h1, h2a, h2b⟩, h3a, h3b, h3m⟩ := hnot
    apply hκ
    have h4 :
        let dOut := decide (2 ^ 255 ≤ (α * κ).val)
        let Tdbl := (2 * (α * κ).val) % 2 ^ 256
        let T1 := if sign then 2 ^ 256 - 1 - Tdbl else Tdbl
        let sumLo := (T1 + (β * κ).val) % 2 ^ 256
        let addOut := decide (2 ^ 256 ≤ T1 + (β * κ).val)
        let routed := dOut && (sign ^^ addOut)
        let minusF := routed && sign
        let plus2F := routed ^^ minusF
        let plusF := addOut ^^ dOut ^^ minusF
        (minusF = true → cNat ≤ sumLo % 2 ^ fw) ∧
        ((plusF = true → sumLo % 2 ^ fw + cNat < 2 ^ fw) ∧
         (plus2F = true → sumLo % 2 ^ fw + 2 * cNat < 2 ^ fw)) ∧
        cNat ≤ sumLo ∧ sumLo + 2 * cNat < 2 ^ 256 := by
      dsimp only
      have hp := p_add_cNat
      have hT : (α * κ).val < ECDSAAdd.p := (α * κ).isLt
      have hS : (β * κ).val < ECDSAAdd.p := (β * κ).isLt
      have hc_fw : 3 * cNat < 2 ^ fw := by
        have : 3 * cNat < 2 ^ 35 := by unfold cNat; decide
        exact this.trans_le (Nat.pow_le_pow_right (by decide) hfw)
      set Tdbl := (2 * (α * κ).val) % 2 ^ 256
      have hTdbl_lt : Tdbl < 2 ^ 256 := Nat.mod_lt _ (Nat.two_pow_pos 256)
      have hmod_sub_c (x : Nat) (k : Nat) (hx_lo : k * cNat ≤ x % 2 ^ fw) :
          (x - k * cNat) % 2 ^ fw = x % 2 ^ fw - k * cNat := by
        have hdiv := Nat.div_add_mod x (2 ^ fw)
        have heq : x - k * cNat = (x % 2 ^ fw - k * cNat) + 2 ^ fw * (x / 2 ^ fw) := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (Nat.two_pow_pos fw); omega)]
      have hmod_comp (x : Nat) (hx_lt : x < ECDSAAdd.p) (d : Nat) (hd : d ≤ cNat) (hx_hi : x % 2 ^ fw + d < 2 ^ fw) :
          (2 ^ 256 - 1 - d - x) % 2 ^ fw = 2 ^ fw - 1 - d - x % 2 ^ fw := by
        have hq_lt : x / 2 ^ fw < 2 ^ (256 - fw) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; omega
        have hpow : 2 ^ fw * 2 ^ (256 - fw) = 2 ^ 256 := by rw [← pow_add, Nat.add_sub_cancel' hfw_hi]
        have hdiv := Nat.div_add_mod x (2 ^ fw)
        have hmul : 2 ^ fw * (2 ^ (256 - fw) - 1 - x / 2 ^ fw) = 2 ^ 256 - 2 ^ fw - 2 ^ fw * (x / 2 ^ fw) := by
          have h1 : 2 ^ fw * (2 ^ (256 - fw) - 1) = 2 ^ 256 - 2 ^ fw := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, hpow]
          rw [Nat.mul_sub_left_distrib, h1]
        have hle : 2 ^ fw * (x / 2 ^ fw) + 2 ^ fw ≤ 2 ^ 256 := by
          have := Nat.mul_le_mul_left (2 ^ fw) (Nat.succ_le_of_lt hq_lt); rw [Nat.mul_succ, hpow] at this; exact this
        have heq : 2 ^ 256 - 1 - d - x = (2 ^ fw - 1 - d - x % 2 ^ fw) + 2 ^ fw * (2 ^ (256 - fw) - 1 - x / 2 ^ fw) := by
          have := Nat.mod_lt x (Nat.two_pow_pos fw); omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (Nat.two_pow_pos fw); omega)]
      cases hsi : sign
      · have hU_eq : (γ * κ).val = (2 * (α * κ).val + (β * κ).val) % ECDSAAdd.p := by
          have h1 : γ * κ = ((2 * (α * κ).val + (β * κ).val : Nat) : ECDSAAdd.Fp) := by
            dsimp only [γ]; rw [hsi]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_mul, mul_assoc]
          rw [h1, ZMod.val_natCast]
        simp only [hsi, Bool.false_eq_true, ↓reduceIte] at h3a h3b h3m ⊢
        have h3c : 2 * cNat ≤ (γ * κ).val % 2 ^ fw := by omega
        have hm_lt : (γ * κ).val % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
        by_cases hq0 : 2 * (α * κ).val + (β * κ).val < ECDSAAdd.p
        · have hU : (γ * κ).val = 2 * (α * κ).val + (β * κ).val := by rw [hU_eq, Nat.mod_eq_of_lt hq0]
          have htd : Tdbl = 2 * (α * κ).val := Nat.mod_eq_of_lt (by omega)
          have hlo : (Tdbl + (β * κ).val) % 2 ^ 256 = (γ * κ).val := by rw [htd, Nat.mod_eq_of_lt (by omega), hU]
          have hd0 : decide (2 ^ 255 ≤ (α * κ).val) = false := decide_eq_false (by omega)
          have ha0 : decide (2 ^ 256 ≤ Tdbl + (β * κ).val) = false := decide_eq_false (by omega)
          rw [hd0, ha0, hlo]
          exact ⟨fun hf => by simp at hf, ⟨fun hf => by simp at hf, fun hf => by simp at hf⟩, by omega, by omega⟩
        · by_cases hq1 : 2 * (α * κ).val + (β * κ).val < 2 * ECDSAAdd.p
          · have hU : (γ * κ).val = 2 * (α * κ).val + (β * κ).val - ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            by_cases h256 : 2 * (α * κ).val + (β * κ).val < 2 ^ 256
            · omega
            · by_cases hd : 2 * (α * κ).val < 2 ^ 256
              · have htd : Tdbl = 2 * (α * κ).val := Nat.mod_eq_of_lt hd
                have hlo : (Tdbl + (β * κ).val) % 2 ^ 256 = (γ * κ).val - cNat := by
                  rw [htd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hd0 : decide (2 ^ 255 ≤ (α * κ).val) = false := decide_eq_false (by omega)
                have ha1 : decide (2 ^ 256 ≤ Tdbl + (β * κ).val) = true := decide_eq_true (by omega)
                have hm1 : ((γ * κ).val - cNat) % 2 ^ fw = (γ * κ).val % 2 ^ fw - cNat := by
                  simpa only [Nat.one_mul] using hmod_sub_c (γ * κ).val 1 (by omega)
                rw [hd0, ha1, hlo, hm1]
                exact ⟨fun hf => by simp at hf, ⟨fun _ => by omega, fun hf => by simp at hf⟩, by omega, by omega⟩
              · have htd : Tdbl = 2 * (α * κ).val - 2 ^ 256 := by
                  dsimp only [Tdbl]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                have hlo : (Tdbl + (β * κ).val) % 2 ^ 256 = (γ * κ).val - cNat := by
                  rw [htd, Nat.mod_eq_of_lt (by omega)]; omega
                have hd1 : decide (2 ^ 255 ≤ (α * κ).val) = true := decide_eq_true (by omega)
                have ha0 : decide (2 ^ 256 ≤ Tdbl + (β * κ).val) = false := decide_eq_false (by omega)
                have hm1 : ((γ * κ).val - cNat) % 2 ^ fw = (γ * κ).val % 2 ^ fw - cNat := by
                  simpa only [Nat.one_mul] using hmod_sub_c (γ * κ).val 1 (by omega)
                rw [hd1, ha0, hlo, hm1]
                exact ⟨fun hf => by simp at hf, ⟨fun _ => by omega, fun hf => by simp at hf⟩, by omega, by omega⟩
          · have hU : (γ * κ).val = 2 * (α * κ).val + (β * κ).val - 2 * ECDSAAdd.p := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                show 2 * (α * κ).val + (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = 2 * (α * κ).val + (β * κ).val - 2 * ECDSAAdd.p by omega,
                Nat.mod_eq_of_lt (by omega)]
            by_cases h512 : 2 * (α * κ).val + (β * κ).val < 2 * 2 ^ 256
            · omega
            · have htd : Tdbl = 2 * (α * κ).val - 2 ^ 256 := by
                dsimp only [Tdbl]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have hlo : (Tdbl + (β * κ).val) % 2 ^ 256 = (γ * κ).val - 2 * cNat := by
                rw [htd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              have hd1 : decide (2 ^ 255 ≤ (α * κ).val) = true := decide_eq_true (by omega)
              have ha1 : decide (2 ^ 256 ≤ Tdbl + (β * κ).val) = true := decide_eq_true (by omega)
              rw [hd1, ha1, hlo, hmod_sub_c _ 2 (by omega)]
              exact ⟨fun hf => by simp at hf, ⟨fun hf => by simp at hf, fun _ => by omega⟩, by omega, by omega⟩
      · have hU_eq : (γ * κ).val = (2 * (α * κ).val + ECDSAAdd.p - (β * κ).val) % ECDSAAdd.p := by
          have h1 : γ * κ = ((2 * (α * κ).val + ECDSAAdd.p - (β * κ).val : Nat) : ECDSAAdd.Fp) := by
            dsimp only [γ]; rw [hsi]; simp only [↓reduceIte]
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero, sub_mul, mul_assoc]
          rw [h1, ZMod.val_natCast]
        simp only [hsi, ↓reduceIte] at h3a h3b h3m ⊢
        have h3c : cNat ≤ (γ * κ).val % 2 ^ fw := by omega
        have h3d : (γ * κ).val % 2 ^ fw + cNat < 2 ^ fw := by omega
        have hm_lt : (γ * κ).val % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
        by_cases hd : 2 * (α * κ).val < 2 ^ 256
        · have htd : Tdbl = 2 * (α * κ).val := Nat.mod_eq_of_lt hd
          have hd0 : decide (2 ^ 255 ≤ (α * κ).val) = false := decide_eq_false (by omega)
          by_cases hST : (β * κ).val ≤ 2 * (α * κ).val
          · have hU : (γ * κ).val = 2 * (α * κ).val - (β * κ).val := by
              by_cases hlt : 2 * (α * κ).val - (β * κ).val < ECDSAAdd.p
              · rw [hU_eq, Nat.mod_eq_sub_mod (by omega), show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p = 2 * (α * κ).val - (β * κ).val by omega,
                  Nat.mod_eq_of_lt hlt]
              · have hU2 : (γ * κ).val = 2 * (α * κ).val - (β * κ).val - ECDSAAdd.p := by
                  rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                    show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = 2 * (α * κ).val - (β * κ).val - ECDSAAdd.p by omega,
                    Nat.mod_eq_of_lt (by omega)]
                omega
            have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - 0 - (γ * κ).val := by
              rw [htd, Nat.mod_eq_of_lt (by omega)]; omega
            have ha0 : decide (2 ^ 256 ≤ 2 ^ 256 - 1 - Tdbl + (β * κ).val) = false := decide_eq_false (by omega)
            rw [hd0, ha0, hlo]
            exact ⟨fun hf => by simp at hf, ⟨fun hf => by simp at hf, fun hf => by simp at hf⟩, by omega, by omega⟩
          · have hU : (γ * κ).val = ECDSAAdd.p - ((β * κ).val - 2 * (α * κ).val) := by
              rw [hU_eq, show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val = ECDSAAdd.p - ((β * κ).val - 2 * (α * κ).val) by omega,
                Nat.mod_eq_of_lt (by omega)]
            have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - cNat - (γ * κ).val := by
              rw [htd, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have ha1 : decide (2 ^ 256 ≤ 2 ^ 256 - 1 - Tdbl + (β * κ).val) = true := decide_eq_true (by omega)
            rw [hd0, ha1, hlo, hmod_comp _ (ZMod.val_lt (γ * κ)) cNat (by omega) h3d]
            exact ⟨fun hf => by simp at hf, ⟨fun _ => by omega, fun hf => by simp at hf⟩, by omega, by omega⟩
        · have htd : Tdbl = 2 * (α * κ).val - 2 ^ 256 := by
            dsimp only [Tdbl]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hd1 : decide (2 ^ 255 ≤ (α * κ).val) = true := decide_eq_true (by omega)
          by_cases hST : (β * κ).val ≤ Tdbl
          · have hU : (γ * κ).val = Tdbl - (β * κ).val + cNat := by
              rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = Tdbl - (β * κ).val + cNat by omega,
                Nat.mod_eq_of_lt (by omega)]
            have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - (γ * κ).val + cNat := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have ha0 : decide (2 ^ 256 ≤ 2 ^ 256 - 1 - Tdbl + (β * κ).val) = false := decide_eq_false (by omega)
            have hmod_plus_c : (2 ^ 256 - 1 - (γ * κ).val + cNat) % 2 ^ fw = 2 ^ fw - 1 - (γ * κ).val % 2 ^ fw + cNat := by
              have h1 := hmod_comp ((γ * κ).val - cNat) (by omega) 0 (by omega) (by
                rw [show (γ * κ).val - cNat = (γ * κ).val - 1 * cNat by omega, hmod_sub_c _ 1 (by omega)]; omega)
              rw [show 2 ^ 256 - 1 - 0 - ((γ * κ).val - cNat) = 2 ^ 256 - 1 - (γ * κ).val + cNat by omega,
                show (γ * κ).val - cNat = (γ * κ).val - 1 * cNat by omega, hmod_sub_c _ 1 (by omega)] at h1
              rw [h1]; omega
            rw [hd1, ha0, hlo, hmod_plus_c]
            exact ⟨fun _ => by omega, ⟨fun hf => by simp at hf, fun hf => by simp at hf⟩, by omega, by omega⟩
          · by_cases hUhi : 2 ^ 256 - ((β * κ).val - Tdbl) < ECDSAAdd.p
            · have hU : (γ * κ).val = 2 ^ 256 - ((β * κ).val - Tdbl) := by
                rw [hU_eq, Nat.mod_eq_sub_mod (by omega),
                  show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p = 2 ^ 256 - ((β * κ).val - Tdbl) by omega,
                  Nat.mod_eq_of_lt hUhi]
              have hlo : (2 ^ 256 - 1 - Tdbl + (β * κ).val) % 2 ^ 256 = 2 ^ 256 - 1 - 0 - (γ * κ).val := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              have ha1 : decide (2 ^ 256 ≤ 2 ^ 256 - 1 - Tdbl + (β * κ).val) = true := decide_eq_true (by omega)
              rw [hd1, ha1, hlo]
              exact ⟨fun hf => by simp at hf, ⟨fun hf => by simp at hf, fun hf => by simp at hf⟩, by omega, by omega⟩
            · have hU : (γ * κ).val = 2 ^ 256 - ((β * κ).val - Tdbl) - ECDSAAdd.p := by
                rw [hU_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
                  show 2 * (α * κ).val + ECDSAAdd.p - (β * κ).val - ECDSAAdd.p - ECDSAAdd.p = 2 ^ 256 - ((β * κ).val - Tdbl) - ECDSAAdd.p by omega,
                  Nat.mod_eq_of_lt (by omega)]
              omega
    exact ⟨h1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, h2a, h2b⟩
  -- Helper: split any set `S : Finset Fp` mapping into `T : Finset (Fin (2^256))` into `lo` and `hi`!
  have hdbl_bound (S : Finset ECDSAAdd.Fp) (T : Finset (Fin (2 ^ 256))) (M : Nat)
      (hS : ∀ κ ∈ S, (⟨(2 * (α * κ).val) % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩ : Fin (2 ^ 256)) ∈ T)
      (hM : T.card ≤ M) :
      S.card ≤ 2 * M := by
    let Slo := S.filter (fun κ : ECDSAAdd.Fp => (α * κ).val < 2 ^ 255)
    let Shi := S.filter (fun κ : ECDSAAdd.Fp => 2 ^ 255 ≤ (α * κ).val)
    have hsp : S ⊆ Slo ∪ Shi := by
      intro κ hκ; simp only [Finset.mem_union, Finset.mem_filter, Slo, Shi]
      by_cases hlt : (α * κ).val < 2 ^ 255
      · exact Or.inl ⟨hκ, hlt⟩
      · exact Or.inr ⟨hκ, by omega⟩
    let f : ECDSAAdd.Fp → Fin (2 ^ 256) := fun κ => ⟨(2 * (α * κ).val) % 2 ^ 256, Nat.mod_lt _ (Nat.two_pow_pos 256)⟩
    have hlo : Slo.card ≤ M := by
      have hinj : Set.InjOn f (Slo : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Slo, Finset.mem_filter] at ha hb
        simp only [f, Fin.mk.injEq, Nat.mod_eq_of_lt (show 2 * (α * a).val < 2 ^ 256 by omega),
          Nat.mod_eq_of_lt (show 2 * (α * b).val < 2 ^ 256 by omega)] at heq
        exact mul_left_cancel₀ hα (ZMod.val_injective _ (by omega))
      have hmaps : Set.MapsTo f (Slo : Set ECDSAAdd.Fp) (T : Set (Fin (2 ^ 256))) := by
        intro κ hκ; simp only [Finset.mem_coe, Slo, Finset.mem_filter] at hκ; exact hS κ hκ.1
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hM
    have hhi : Shi.card ≤ M := by
      have hinj : Set.InjOn f (Shi : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Shi, Finset.mem_filter] at ha hb
        have ha_lt : (α * a).val < 2 ^ 256 := (α * a).isLt.trans p_lt_two256
        have hb_lt : (α * b).val < 2 ^ 256 := (α * b).isLt.trans p_lt_two256
        have ha_mod : (2 * (α * a).val) % 2 ^ 256 = 2 * (α * a).val - 2 ^ 256 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hb_mod : (2 * (α * b).val) % 2 ^ 256 = 2 * (α * b).val - 2 ^ 256 := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [f, Fin.mk.injEq, ha_mod, hb_mod] at heq
        exact mul_left_cancel₀ hα (ZMod.val_injective _ (by omega))
      have hmaps : Set.MapsTo f (Shi : Set ECDSAAdd.Fp) (T : Set (Fin (2 ^ 256))) := by
        intro κ hκ; simp only [Finset.mem_coe, Shi, Finset.mem_filter] at hκ; exact hS κ hκ.1
      exact (Finset.card_le_card_of_injOn f hmaps hinj).trans hM
    exact (Finset.card_le_card hsp).trans ((Finset.card_union_le Slo Shi).trans (by omega))
  -- Now bound `B1`, `B2`, `B3` using strict evenness of `Tdbl = (2 * z) % 2^256`!
  have hTdbl_even (z : Nat) : ((2 * z) % 2 ^ 256) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 256)]; omega
  have hB1 : B1.card ≤ 2 * 2 ^ (256 - ck) := by
    let T1set := Finset.univ.filter (fun x : Fin (2 ^ 256) =>
        x.val % 2 = 0 ∧ ¬ GoodChunkedAdd2 (ck - 1) (if sign then 2 ^ 256 - 1 - x.val else x.val))
    have hM : T1set.card ≤ 2 ^ (256 - ck) := by
      let b0 : Nat := if sign then 1 else 0
      let g : Fin (2 ^ 256) → Fin (2 ^ 256) := fun x =>
        if sign then ⟨2 ^ 256 - 1 - x.val, by have := x.isLt; omega⟩ else x
      have hginj : Set.InjOn g (Set.univ : Set (Fin (2 ^ 256))) := by
        intro a _ b _ heq; dsimp only [g] at heq; cases sign <;> simp at heq
        · exact heq
        · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      have hmaps : Set.MapsTo g (T1set : Set (Fin (2 ^ 256)))
          (Finset.univ.filter (fun y : Fin (2 ^ 256) => y.val % 2 = b0 ∧ ¬ GoodChunkedAdd2 (ck - 1) y.val) : Set (Fin (2 ^ 256))) := by
        intro x hx; simp only [Finset.mem_coe, T1set, Finset.mem_filter, Finset.mem_univ, true_and, g, b0] at hx ⊢
        have hxlt := x.isLt
        cases sign <;> simp at hx ⊢
        · exact hx
        · exact ⟨by omega, hx.2⟩
      have hpow : 2 ^ (255 - (ck - 1)) = 2 ^ (256 - ck) := by congr 1; omega
      have hfin : (Finset.univ.filter (fun y : Fin (2 ^ 256) => y.val % 2 = b0 ∧ ¬ GoodChunkedAdd2 (ck - 1) y.val)).card ≤ 2 ^ (256 - ck) :=
        (goodChunkedAdd2_bad_card_parity (by omega) b0 (by dsimp only [b0]; split_ifs <;> omega)).trans_eq hpow
      exact (Finset.card_le_card_of_injOn g hmaps (hginj.mono (by intro _ _; trivial))).trans hfin
    exact hdbl_bound B1 T1set (2 ^ (256 - ck))
      (fun κ hκ => by
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
        simp only [T1set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hTdbl_even (α * κ).val, hκ⟩) hM
  have hB2 : B2.card ≤ 2 ^ (256 - fk) + 4 * cNat := by
    let T2set := Finset.univ.filter (fun x : Fin (2 ^ 256) =>
        x.val % 2 = 0 ∧
        let T1 := if sign then 2 ^ 256 - 1 - x.val else x.val
        ¬ (cNat ≤ T1 ∧ T1 + 2 ^ (256 - fk) + 2 * cNat < 2 ^ 256))
    have h2pow : 2 * 2 ^ (255 - fk) = 2 ^ (256 - fk) := by rw [← pow_succ']; congr 1; omega
    have hM : T2set.card ≤ 2 ^ (255 - fk) + 2 * cNat := by
      have hpow_pos : 0 < 2 ^ (255 - fk) := Nat.two_pow_pos (255 - fk)
      let g : Fin (2 ^ 256) → Fin (2 ^ (255 - fk) + 2 * cNat) := fun x =>
        let T1 := if sign then 2 ^ 256 - 1 - x.val else x.val
        if h1 : T1 < cNat then ⟨T1 / 2, by omega⟩
        else ⟨cNat + ((2 ^ 256 - 1 - T1) / 2) % (2 ^ (255 - fk) + cNat), by
          have := Nat.mod_lt ((2 ^ 256 - 1 - T1) / 2) (by omega : 0 < 2 ^ (255 - fk) + cNat); omega⟩
      have hginj : Set.InjOn g (T2set : Set (Fin (2 ^ 256))) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, T2set, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at ha hb
        have ha_lt := a.isLt; have hb_lt := b.isLt
        set Ta := if sign then 2 ^ 256 - 1 - a.val else a.val
        set Tb := if sign then 2 ^ 256 - 1 - b.val else b.val
        have hpar : Ta % 2 = Tb % 2 := by
          cases sign <;> simp only [Ta, Tb, Bool.false_eq_true, ↓reduceIte] <;> omega
        have hTa_eq : Ta = Tb := by
          have heq' : (if h1 : Ta < cNat then (⟨Ta / 2, by omega⟩ : Fin (2 ^ (255 - fk) + 2 * cNat))
                else ⟨cNat + ((2 ^ 256 - 1 - Ta) / 2) % (2 ^ (255 - fk) + cNat), by
                  have := Nat.mod_lt ((2 ^ 256 - 1 - Ta) / 2) (by omega : 0 < 2 ^ (255 - fk) + cNat); omega⟩).val =
              (if h2 : Tb < cNat then (⟨Tb / 2, by omega⟩ : Fin (2 ^ (255 - fk) + 2 * cNat))
                else ⟨cNat + ((2 ^ 256 - 1 - Tb) / 2) % (2 ^ (255 - fk) + cNat), by
                  have := Nat.mod_lt ((2 ^ 256 - 1 - Tb) / 2) (by omega : 0 < 2 ^ (255 - fk) + cNat); omega⟩).val :=
            congrArg Fin.val heq
          split_ifs at heq' with h1 h2 h2
          · dsimp only at heq'; omega
          · dsimp only at heq'; omega
          · dsimp only at heq'; omega
          · dsimp only at heq'
            have ha2 : 2 ^ 256 ≤ Ta + 2 ^ (256 - fk) + 2 * cNat := by rcases ha.2 with h | h; omega; exact h
            have hb2 : 2 ^ 256 ≤ Tb + 2 ^ (256 - fk) + 2 * cNat := by rcases hb.2 with h | h; omega; exact h
            have hTa_lt : Ta < 2 ^ 256 := by dsimp only [Ta]; split_ifs <;> omega
            have hTb_lt : Tb < 2 ^ 256 := by dsimp only [Tb]; split_ifs <;> omega
            have hma : ((2 ^ 256 - 1 - Ta) / 2) % (2 ^ (255 - fk) + cNat) = (2 ^ 256 - 1 - Ta) / 2 := Nat.mod_eq_of_lt (by omega)
            have hmb : ((2 ^ 256 - 1 - Tb) / 2) % (2 ^ (255 - fk) + cNat) = (2 ^ 256 - 1 - Tb) / 2 := Nat.mod_eq_of_lt (by omega)
            rw [hma, hmb] at heq'; omega
        cases sign <;> simp only [Ta, Tb, Bool.false_eq_true, ↓reduceIte] at hTa_eq <;> exact Fin.ext (by omega)
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    exact (hdbl_bound B2 T2set (2 ^ (255 - fk) + 2 * cNat)
      (fun κ hκ => by
        simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
        simp only [T2set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hTdbl_even (α * κ).val, hκ⟩) hM).trans (by omega)
  have hB3 : B3.card ≤ 2 * cNat * 2 ^ (256 - fw) + 6 * cNat := by
    let f : ECDSAAdd.Fp → ECDSAAdd.Fp := fun κ => γ * κ
    have hinj : Set.InjOn f (B3 : Set ECDSAAdd.Fp) := fun a _ b _ heq => mul_left_cancel₀ hγ heq
    let S3a := Finset.univ.filter (fun z : ECDSAAdd.Fp => z.val < 3 * cNat ∨ ECDSAAdd.p ≤ z.val + 3 * cNat)
    let S3b := Finset.univ.filter (fun z : ECDSAAdd.Fp =>
      if sign then z.val % 2 ^ fw < cNat ∨ 2 ^ fw ≤ z.val % 2 ^ fw + cNat else z.val % 2 ^ fw < 2 * cNat)
    have hmaps : Set.MapsTo f (B3 : Set ECDSAAdd.Fp) ((S3a ∪ S3b : Finset ECDSAAdd.Fp) : Set ECDSAAdd.Fp) := by
      intro κ hκ; simp only [Finset.mem_coe, B3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S3a, S3b, f] at hκ ⊢
      rcases hκ with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hc3a : S3a.card ≤ 6 * cNat := by
      have hc_pos : 0 < 3 * cNat := by unfold cNat; decide
      let g : ECDSAAdd.Fp → Fin (6 * cNat) := fun z =>
        if h1 : z.val < 3 * cNat then ⟨z.val, by omega⟩
        else ⟨3 * cNat + (ECDSAAdd.p - 1 - z.val) % (3 * cNat), by have := Nat.mod_lt (ECDSAAdd.p - 1 - z.val) hc_pos; omega⟩
      have hginj : Set.InjOn g (S3a : Set ECDSAAdd.Fp) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, S3a, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have ha_lt : a.val < ECDSAAdd.p := ZMod.val_lt a
        have hb_lt : b.val < ECDSAAdd.p := ZMod.val_lt b
        have heq' := congrArg Fin.val heq
        dsimp only [g] at heq'
        split_ifs at heq' with h1 h2 h2
        · exact ZMod.val_injective _ heq'
        · dsimp only at heq'; omega
        · dsimp only at heq'; omega
        · dsimp only at heq'
          have ha2 : ECDSAAdd.p ≤ a.val + 3 * cNat := by rcases ha with h | h; omega; exact h
          have hb2 : ECDSAAdd.p ≤ b.val + 3 * cNat := by rcases hb with h | h; omega; exact h
          have hma : (ECDSAAdd.p - 1 - a.val) % (3 * cNat) = ECDSAAdd.p - 1 - a.val := Nat.mod_eq_of_lt (by omega)
          have hmb : (ECDSAAdd.p - 1 - b.val) % (3 * cNat) = ECDSAAdd.p - 1 - b.val := Nat.mod_eq_of_lt (by omega)
          rw [hma, hmb] at heq'; exact ZMod.val_injective _ (by omega)
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
    have hc3b : S3b.card ≤ 2 * cNat * 2 ^ (256 - fw) := by
      have hc1_pos : 0 < cNat := by unfold cNat; decide
      cases hsi : sign
      · let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fw)) × Fin (2 * cNat) := fun z =>
          (⟨z.val / 2 ^ fw, by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; exact z.isLt.trans p_lt_two256⟩,
           ⟨(z.val % 2 ^ fw) % (2 * cNat), Nat.mod_lt _ (by omega)⟩)
        have hginj : Set.InjOn g (S3b : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S3b, hsi, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hq : ZMod.val a / 2 ^ fw = ZMod.val b / 2 ^ fw := congrArg (fun x => x.1.val) heq
          have hr := congrArg (fun x => x.2.val) heq
          simp only [g, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hr
          exact ZMod.val_injective _ (by rw [← Nat.div_add_mod (ZMod.val a) (2 ^ fw), ← Nat.div_add_mod (ZMod.val b) (2 ^ fw), hq, hr])
        have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard; rw [Nat.mul_comm] at hcard; exact hcard
      · let g : ECDSAAdd.Fp → Fin (2 ^ (256 - fw)) × Fin (2 * cNat) := fun z =>
          (⟨z.val / 2 ^ fw, by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos fw), ← pow_add, Nat.sub_add_cancel hfw_hi]; exact z.isLt.trans p_lt_two256⟩,
           if h1 : z.val % 2 ^ fw < cNat then ⟨z.val % 2 ^ fw, by omega⟩
           else ⟨cNat + (2 ^ fw - 1 - z.val % 2 ^ fw) % cNat, by have := Nat.mod_lt (2 ^ fw - 1 - z.val % 2 ^ fw) hc1_pos; omega⟩)
        have hginj : Set.InjOn g (S3b : Set ECDSAAdd.Fp) := by
          intro a ha b hb heq
          simp only [Finset.mem_coe, S3b, hsi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hq : ZMod.val a / 2 ^ fw = ZMod.val b / 2 ^ fw := congrArg (fun x => x.1.val) heq
          have hr := congrArg (fun x => x.2.val) heq
          dsimp only [g] at hr
          have ham : ZMod.val a % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
          have hbm : ZMod.val b % 2 ^ fw < 2 ^ fw := Nat.mod_lt _ (Nat.two_pow_pos fw)
          have hmod_eq : ZMod.val a % 2 ^ fw = ZMod.val b % 2 ^ fw := by
            split_ifs at hr with h1 h2 h2
            · exact hr
            · dsimp only at hr; omega
            · dsimp only at hr; omega
            · dsimp only at hr
              have ha2 : 2 ^ fw ≤ ZMod.val a % 2 ^ fw + cNat := by rcases ha with h | h; omega; exact h
              have hb2 : 2 ^ fw ≤ ZMod.val b % 2 ^ fw + cNat := by rcases hb with h | h; omega; exact h
              have hma : (2 ^ fw - 1 - ZMod.val a % 2 ^ fw) % cNat = 2 ^ fw - 1 - ZMod.val a % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
              have hmb : (2 ^ fw - 1 - ZMod.val b % 2 ^ fw) % cNat = 2 ^ fw - 1 - ZMod.val b % 2 ^ fw := Nat.mod_eq_of_lt (by omega)
              rw [hma, hmb] at hr; omega
          exact ZMod.val_injective _ (by rw [← Nat.div_add_mod (ZMod.val a) (2 ^ fw), ← Nat.div_add_mod (ZMod.val b) (2 ^ fw), hq, hmod_eq])
        have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hginj
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard; rw [Nat.mul_comm] at hcard; exact hcard
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans ((Finset.card_union_le S3a S3b).trans (by omega))
  have htot := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hB1 hB2)) hB3))
  omega

end WR2ATwoChunk

end
end ShorECDLP.Entrant.PMFusedWalk
