/-
Copyright (c) 2026 cryptography.consulting. All rights reserved.
Released under Apache 2.0 license (derived from ecdsafail-lean held-carry Karatsuba squarer).
-/
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part2

namespace ECDSAAdd.Entrant.OptChallenge

open ECDSAAdd

def correctionValid : Correction → Prop
  | .Z _ => True
  | .CZ a b => a ≠ b

def instructionValid : Instr → Prop
  | .X _ => True
  | .CX c t => c ≠ t
  | .CCX a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t
  | .measureX _ c₀ c₁ =>
      (∀ c ∈ c₀, correctionValid c) ∧ (∀ c ∈ c₁, correctionValid c)

def instructionSlots : Instr → Nat
  | .measureX _ c₀ c₁ => 1 + c₀.length + c₁.length
  | _ => 1

def gateSlots (p : Program) : Nat := (p.map instructionSlots).sum

@[simp] theorem gateSlots_append (p q : Program) :
    gateSlots (p ++ q) = gateSlots p + gateSlots q := by
  simp [gateSlots]

end ECDSAAdd.Entrant.OptChallenge

section

/-!
# `OptSquareCore`: Zero-Offset Held-Carry Streamed Karatsuba Squarer (`K2-Held`)

Author attribution: `cryptography.consulting`.

Standalone, kernel-verified quantum squaring engine for even register widths `m = 2 * h` (`h ≥ 3`),
computing exact `regValue dst = x * x` (zero constant offset) with phase preservation, clean pool
restoration, `GatePhysical`, exact wire support, and exact gate/measurement/slot counts.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace ECDSAAdd.Entrant.OptSquareCore

open ECDSAAdd ECDSAAdd.Entrant.OptChallenge

/-! ## Section 1: Basic State, Bitwise, Wire, and Register Helpers -/

def AllZero (ws : List Wire) (b : BasisState) : Prop :=
  ∀ w ∈ ws, b w = false

def GatePhysical (P : Program) : Prop :=
  ∀ i ∈ P, OptChallenge.instructionValid i

abbrev b2n (x : Bool) : Nat := if x then 1 else 0

def maj (a b c : Bool) : Bool :=
  (a && b) ^^ (a && c) ^^ (b && c)

structure Counts where
  toffoli  : Nat
  measures : Nat
  slots    : Nat
  deriving DecidableEq, Repr

def Counts.add (x y : Counts) : Counts :=
  ⟨x.toffoli + y.toffoli, x.measures + y.measures, x.slots + y.slots⟩

def Counts.zero : Counts := ⟨0, 0, 0⟩

def progCounts (P : Program) : Counts :=
  ⟨toffoliCount P, measurementCount P, OptChallenge.gateSlots P⟩

theorem progCounts_append (P Q : Program) :
    progCounts (P ++ Q) = (progCounts P).add (progCounts Q) := by
  simp [progCounts, Counts.add, toffoliCount_append, measurementCount_append,
    OptChallenge.gateSlots_append]

theorem gatePhysical_nil : GatePhysical [] := fun _ h => nomatch h

theorem gatePhysical_cons {i : Instr} {P : Program}
    (hi : OptChallenge.instructionValid i) (hp : GatePhysical P) :
    GatePhysical (i :: P) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hi
  · exact hp x hx

theorem gatePhysical_append {P Q : Program}
    (hp : GatePhysical P) (hq : GatePhysical Q) : GatePhysical (P ++ Q) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hq x h

theorem nodup2 {a b : Wire} (h : [a, b].Nodup) : a ≠ b := by
  simp_all [List.nodup_cons]

theorem nodup3 {a b c : Wire} (h : [a, b, c].Nodup) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp_all [List.nodup_cons]

theorem nodup4 {a b c d : Wire} (h : [a, b, c, d].Nodup) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
  simp_all [List.nodup_cons]

theorem state_ext {s t : State} (hp : s.phase = t.phase) (hb : ∀ w, s.basis w = t.basis w) :
    s = t := by
  cases s; cases t; simp only [State.mk.injEq] at *; exact ⟨hp, funext hb⟩

@[simp] theorem writeBit_self (b : BasisState) (w : Wire) (v : Bool) :
    writeBit b w v w = v := by
  simp [writeBit, Function.update]

@[simp] theorem writeBit_ne (b : BasisState) {w u : Wire} (h : u ≠ w) (v : Bool) :
    writeBit b w v u = b u := by
  simp [writeBit, Function.update, h]

theorem b2n_xor_maj (a b c : Bool) :
    b2n (a ^^ b ^^ c) + 2 * b2n (maj a b c) = b2n a + b2n b + b2n c := by
  cases a <;> cases b <;> cases c <;> decide

theorem b2n_not (a : Bool) : b2n (!a) + b2n a = 1 := by
  cases a <;> decide

theorem correct_agrees (cs : List Correction) (s t : State) (p : Bool)
    (hp : s.phase = (t.phase ^^ p))
    (hb : ∀ w ∈ correctionWires cs, s.basis w = t.basis w) :
    (correct cs s).phase = ((correct cs t).phase ^^ p) := by
  induction cs generalizing s t with
  | nil => exact hp
  | cons c cs ih =>
    cases c with
    | Z u =>
      have hu : s.basis u = t.basis u := hb u (by simp [correctionWires])
      simp only [correct]
      apply ih
      · dsimp only; rw [hp, hu]; cases t.phase <;> cases p <;> cases t.basis u <;> rfl
      · intro w hw; exact hb w (by simp [correctionWires, hw])
    | CZ a b =>
      have ha : s.basis a = t.basis a := hb a (by simp [correctionWires])
      have hb' : s.basis b = t.basis b := hb b (by simp [correctionWires])
      simp only [correct]
      apply ih
      · dsimp only; rw [hp, ha, hb']; cases t.phase <;> cases p <;> cases t.basis a <;> cases t.basis b <;> rfl
      · intro w hw; exact hb w (by simp [correctionWires, hw])

/-- Locality with phase offset `p`. -/
theorem run_agrees_on_wires (P : Program) (m : List Bool) (s t : State) (p : Bool)
    (hp : s.phase = (t.phase ^^ p))
    (hb : ∀ w ∈ wires P, s.basis w = t.basis w) :
    (run P m s).phase = ((run P m t).phase ^^ p) ∧
    (∀ w ∈ wires P, (run P m s).basis w = (run P m t).basis w) := by
  induction P generalizing m s t with
  | nil => exact ⟨hp, fun w hw => nomatch hw⟩
  | cons ins rest ih =>
    have hb_i : ∀ w ∈ ins.wires, s.basis w = t.basis w :=
      fun w hw => hb w (Finset.mem_union_left _ hw)
    have hb_r : ∀ w ∈ wires rest, s.basis w = t.basis w :=
      fun w hw => hb w (Finset.mem_union_right _ hw)
    cases ins with
    | X u =>
      simp only [run]
      have hu := hb_i u (by simp [Instr.wires])
      have hstep : ∀ w ∈ wires rest,
          writeBit s.basis u (!s.basis u) w = writeBit t.basis u (!t.basis u) w := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [hu]
        · simp [writeBit_ne _ hwu, hb_r w hw]
      obtain ⟨hph, hbr⟩ := ih m ⟨s.phase, writeBit s.basis u (!s.basis u)⟩
        ⟨t.phase, writeBit t.basis u (!t.basis u)⟩ hp hstep
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · simp only [Instr.wires, Finset.mem_singleton] at hwi; subst hwi
        by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m _ w hr, run_preserves_outside rest m _ w hr]
          simp [hu]
      · exact hbr w hwr
    | CX c u =>
      simp only [run]
      have hc := hb_i c (by simp [Instr.wires])
      have hu := hb_i u (by simp [Instr.wires])
      have hstep : ∀ w ∈ wires rest,
          writeBit s.basis u (s.basis u ^^ s.basis c) w =
          writeBit t.basis u (t.basis u ^^ t.basis c) w := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [hc, hu]
        · simp [writeBit_ne _ hwu, hb_r w hw]
      obtain ⟨hph, hbr⟩ := ih m ⟨s.phase, writeBit s.basis u (s.basis u ^^ s.basis c)⟩
        ⟨t.phase, writeBit t.basis u (t.basis u ^^ t.basis c)⟩ hp hstep
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m _ w hr, run_preserves_outside rest m _ w hr]
          by_cases hwu : w = u
          · subst hwu; simp [hc, hu]
          · dsimp only; rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_i w hwi
      · exact hbr w hwr
    | CCX a b u =>
      simp only [run]
      have ha := hb_i a (by simp [Instr.wires])
      have hbb := hb_i b (by simp [Instr.wires])
      have hu := hb_i u (by simp [Instr.wires])
      have hstep : ∀ w ∈ wires rest,
          writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b)) w =
          writeBit t.basis u (t.basis u ^^ (t.basis a && t.basis b)) w := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [ha, hbb, hu]
        · simp [writeBit_ne _ hwu, hb_r w hw]
      obtain ⟨hph, hbr⟩ := ih m ⟨s.phase, writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b))⟩
        ⟨t.phase, writeBit t.basis u (t.basis u ^^ (t.basis a && t.basis b))⟩ hp hstep
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m _ w hr, run_preserves_outside rest m _ w hr]
          by_cases hwu : w = u
          · subst hwu; simp [ha, hbb, hu]
          · dsimp only; rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_i w hwi
      · exact hbr w hwr
    | measureX u c0 c1 =>
      simp only [run]
      have hu := hb_i u (by simp [Instr.wires])
      have hstep_b : ∀ w ∈ wires rest,
          (measureAndCorrect u c0 c1 (m.headD false) s).basis w =
          (measureAndCorrect u c0 c1 (m.headD false) t).basis w := by
        intro w hw
        simp only [measureAndCorrect, correct_basis]
        by_cases hwu : w = u
        · subst hwu; simp
        · rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_r w hw
      have hstep_p :
          (measureAndCorrect u c0 c1 (m.headD false) s).phase =
          ((measureAndCorrect u c0 c1 (m.headD false) t).phase ^^ p) := by
        unfold measureAndCorrect
        apply correct_agrees
        · dsimp only; rw [hp, hu]
          cases t.phase <;> cases p <;> cases m.headD false <;> cases t.basis u <;> rfl
        · intro w hw
          dsimp only
          by_cases hwu : w = u
          · subst hwu; simp
          · rw [writeBit_ne _ hwu, writeBit_ne _ hwu]
            apply hb_i w
            simp only [Instr.wires, Finset.mem_union]
            by_cases hm : m.headD false = true
            · simp only [hm, ↓reduceIte] at hw; exact Or.inr hw
            · simp only [hm, ↓reduceIte] at hw; exact Or.inl (Or.inr hw)
      obtain ⟨hph, hbr⟩ := ih m.tail
        (measureAndCorrect u c0 c1 (m.headD false) s)
        (measureAndCorrect u c0 c1 (m.headD false) t) hstep_p hstep_b
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m.tail _ w hr, run_preserves_outside rest m.tail _ w hr]
          simp only [measureAndCorrect, correct_basis]
          by_cases hwu : w = u
          · subst hwu; simp
          · rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_i w hwi
      · exact hbr w hwr

/-- Conjugation transfer lemma: if `mk ++ cl` is the exact identity on `s0`,
    and `body` preserves phase and all wires of `cl`, then `mk ++ body ++ cl` restores all
    wires of `cl` to `s0`, preserves `body`'s effect outside `wires cl`, and restores phase. -/
theorem run_conjugate_cancel (mk body cl : Program) (s0 : State) (m : List Bool)
    (hcancel : ∀ m1 m2, run cl m2 (run mk m1 s0) = s0)
    (hbody_phase : (run body (m.drop (measurementCount mk)) (run mk (m.take (measurementCount mk)) s0)).phase =
        (run mk (m.take (measurementCount mk)) s0).phase)
    (hbody_cl : ∀ w ∈ wires cl,
        (run body (m.drop (measurementCount mk)) (run mk (m.take (measurementCount mk)) s0)).basis w =
        (run mk (m.take (measurementCount mk)) s0).basis w) :
    let m1 := m.take (measurementCount mk)
    let m2 := (m.drop (measurementCount mk)).take (measurementCount body)
    let s1 := run mk m1 s0
    let s2 := run body m2 s1
    let s3 := run (mk ++ body ++ cl) m s0
    s3.phase = s0.phase ∧
    (∀ w ∈ wires cl, s3.basis w = s0.basis w) ∧
    (∀ w, w ∉ wires cl → s3.basis w = s2.basis w) := by
  intro m1 m2 s1 s2 s3
  have hs3 : s3 = run cl (m.drop (measurementCount mk + measurementCount body)) s2 := by
    have hassoc : mk ++ body ++ cl = mk ++ (body ++ cl) := List.append_assoc mk body cl
    change run (mk ++ body ++ cl) m s0 = _
    rw [hassoc, run_append, run_append, List.drop_drop]
  have hs2_eq : s2 = run body (m.drop (measurementCount mk)) s1 := by
    dsimp only [s2, m2]
    exact run_take body (m.drop (measurementCount mk)) s1
  have hbp : s2.phase = (s1.phase ^^ false) := by
    rw [hs2_eq, hbody_phase, Bool.xor_false]
  have hbb : ∀ w ∈ wires cl, s2.basis w = s1.basis w := by
    intro w hw; rw [hs2_eq]; exact hbody_cl w hw
  have hag := run_agrees_on_wires cl (m.drop (measurementCount mk + measurementCount body)) s2 s1 false hbp hbb
  have hcan := hcancel m1 (m.drop (measurementCount mk + measurementCount body))
  refine ⟨?_, ?_, ?_⟩
  · rw [hs3, hag.1, Bool.xor_false, hcan]
  · intro w hw
    rw [hs3, hag.2 w hw, hcan]
  · intro w hw
    rw [hs3]
    exact run_preserves_outside cl _ s2 w hw

/-! ### `regValue` lemmas -/

@[simp] theorem regValue_nil (b : BasisState) : regValue [] b = 0 := rfl

@[simp] theorem regValue_cons (w : Wire) (ws : List Wire) (b : BasisState) :
    regValue (w :: ws) b = b2n (b w) + 2 * regValue ws b := rfl

theorem regValue_append (xs ys : List Wire) (b : BasisState) :
    regValue (xs ++ ys) b = regValue xs b + 2 ^ xs.length * regValue ys b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, regValue_cons, List.length_cons, ih, pow_succ]
    ring

theorem regValue_congr (r : List Wire) (b1 b2 : BasisState)
    (h : ∀ w ∈ r, b1 w = b2 w) : regValue r b1 = regValue r b2 := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [regValue_cons]
    rw [h w List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem regValue_lt (r : List Wire) (b : BasisState) : regValue r b < 2 ^ r.length := by
  induction r with
  | nil => simp
  | cons w ws ih =>
    simp only [regValue_cons, List.length_cons, pow_succ]
    cases b w <;> simp [b2n] <;> omega

theorem regValue_zero_of_allZero {r : List Wire} {b : BasisState} (h : AllZero r b) :
    regValue r b = 0 := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [regValue_cons, h w List.mem_cons_self, b2n, Bool.false_eq_true, ↓reduceIte,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem allZero_of_regValue_zero {r : List Wire} {b : BasisState} (h : regValue r b = 0) :
    AllZero r b := by
  induction r with
  | nil => intro _ hm; nomatch hm
  | cons w ws ih =>
    simp only [regValue_cons] at h
    have hw : b w = false := by cases hbw : b w <;> simp [b2n, hbw] at h ⊢
    have hws : regValue ws b = 0 := by omega
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hw
    · exact ih hws u hu

theorem regValue_not (r : List Wire) (b : BasisState) :
    regValue r (fun w => !b w) + regValue r b = 2 ^ r.length - 1 := by
  induction r with
  | nil => simp
  | cons w ws ih =>
    simp only [regValue_cons, List.length_cons, pow_succ]
    have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
    cases b w <;> simp [b2n] <;> omega

theorem regValue_allTrue (r : List Wire) (b : BasisState) (h : ∀ w ∈ r, b w = true) :
    regValue r b = 2 ^ r.length - 1 := by
  have h1 := regValue_not r (fun w => !b w)
  have h2 : regValue r (fun w => !b w) = 0 := regValue_zero_of_allZero (fun w hw => by simp [h w hw])
  have h3 : regValue r (fun w => !!b w) = regValue r b := regValue_congr r _ _ (fun w _ => Bool.not_not _)
  rw [h2, h3] at h1
  omega

theorem regValue_writeBit_not_mem (r : List Wire) (b : BasisState) (w : Wire) (v : Bool)
    (hw : w ∉ r) : regValue r (writeBit b w v) = regValue r b :=
  regValue_congr r _ _ (fun u hu => writeBit_ne b (fun he => hw (by subst he; exact hu)) v)

/-! ### Basic register gates (`notReg`, `copyReg`, `fanOut`, `xorWhenFalse`) -/

def notReg : List Wire → Program
  | [] => []
  | w :: ws => .X w :: notReg ws

def copyReg : List Wire → List Wire → Program
  | s :: ss, d :: ds => .CX s d :: copyReg ss ds
  | _, _ => []

def fanOut (c : Wire) : List Wire → Program
  | [] => []
  | y :: ys => .CX c y :: fanOut c ys

def xorWhenFalse (c : Wire) : List Wire → Program
  | [] => []
  | y :: ys => .X y :: .CX c y :: xorWhenFalse c ys

theorem notReg_counts (r : List Wire) :
    progCounts (notReg r) = ⟨0, 0, r.length⟩ := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [notReg, progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots,
      OptChallenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
      Counts.mk.injEq] at ih ⊢
    omega

theorem notReg_wires (r : List Wire) : wires (notReg r) = r.toFinset := by
  induction r with
  | nil => simp [notReg, wires]
  | cons w ws ih => simp [notReg, wires, Instr.wires, ih]

theorem notReg_physical (r : List Wire) : GatePhysical (notReg r) := by
  induction r with
  | nil => exact gatePhysical_nil
  | cons w ws ih => exact gatePhysical_cons trivial ih

theorem notReg_spec (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    let out := run (notReg r) m s
    out.phase = s.phase ∧
    (∀ w ∈ r, out.basis w = !s.basis w) ∧
    (∀ w, w ∉ r → out.basis w = s.basis w) := by
  induction r generalizing s with
  | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons w ws ih =>
    rcases List.nodup_cons.mp hnd with ⟨hwws, hndws⟩
    simp only [notReg, run]
    obtain ⟨hp, hmem, hout⟩ := ih hndws ⟨s.phase, writeBit s.basis w (!s.basis w)⟩
    refine ⟨hp, fun u hu => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hout u hwws]; simp
      · rw [hmem u hu']; dsimp only
        rw [writeBit_ne _ (fun he => hwws (by rw [← he]; exact hu'))]
    · have h1 : u ≠ w := fun he => hu (by subst he; exact List.mem_cons_self)
      have h2 : u ∉ ws := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hout u h2]; dsimp only; rw [writeBit_ne _ h1]

theorem notReg_regValue (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    regValue r (run (notReg r) m s).basis = 2 ^ r.length - 1 - regValue r s.basis := by
  obtain ⟨_, hmem, _⟩ := notReg_spec r hnd s m
  have h1 := regValue_congr r (run (notReg r) m s).basis (fun w => !s.basis w) hmem
  have h2 := regValue_not r s.basis
  omega

theorem notReg_inv (r : List Wire) (hnd : r.Nodup) (s : State) (m1 m2 : List Bool) :
    run (notReg r) m2 (run (notReg r) m1 s) = s := by
  obtain ⟨hp1, hm1, ho1⟩ := notReg_spec r hnd s m1
  obtain ⟨hp2, hm2, ho2⟩ := notReg_spec r hnd (run (notReg r) m1 s) m2
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ r
  · rw [hm2 w hw, hm1 w hw, Bool.not_not]
  · rw [ho2 w hw, ho1 w hw]

theorem copyReg_counts (xs ys : List Wire) (hlen : xs.length = ys.length) :
    progCounts (copyReg xs ys) = ⟨0, 0, xs.length⟩ := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [copyReg, progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots] at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h := ih ys hlen
      simp only [copyReg, progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots,
        OptChallenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
        Counts.mk.injEq] at h ⊢
      omega

theorem copyReg_wires (xs ys : List Wire) (hlen : xs.length = ys.length) :
    wires (copyReg xs ys) ⊆ (xs ++ ys).toFinset := by
  induction xs generalizing ys with
  | nil => simp [copyReg, wires]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      intro w hw
      simp only [copyReg, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hw
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      rcases hw with (rfl | rfl) | hrest
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · have h := ih ys hlen hrest
        simp only [List.mem_toFinset, List.mem_append] at h
        rcases h with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)

theorem copyReg_physical (xs ys : List Wire) (hnd : (xs ++ ys).Nodup) :
    GatePhysical (copyReg xs ys) := by
  induction xs generalizing ys with
  | nil => exact gatePhysical_nil
  | cons x xs ih =>
    cases ys with
    | nil => exact gatePhysical_nil
    | cons y ys =>
      have hxy : x ≠ y := by
        have hx := (List.nodup_cons.mp hnd).1
        intro he; apply hx; rw [he]; simp
      have hsub : (xs ++ ys).Nodup := by
        have h1 := (List.nodup_cons.mp hnd).2
        have h2 : (xs ++ ys).Sublist (xs ++ y :: ys) :=
          (List.Sublist.refl xs).append (List.sublist_cons_self y ys)
        exact h2.nodup h1
      exact gatePhysical_cons hxy (ih ys hsub)

theorem copyReg_spec (xs ys : List Wire) (hlen : xs.length = ys.length)
    (hnd : (xs ++ ys).Nodup) (s : State) (m : List Bool) :
    let out := run (copyReg xs ys) m s
    out.phase = s.phase ∧
    (∀ (i : Nat) (hi : i < xs.length),
      out.basis ys[i] = (s.basis ys[i] ^^ s.basis xs[i])) ∧
    (∀ w, w ∉ ys → out.basis w = s.basis w) := by
  induction xs generalizing ys s with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, (fun _ hi => nomatch hi), (fun _ _ => rfl)⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx_not : x ∉ xs ++ y :: ys := (List.nodup_cons.mp hnd).1
      have hrest_nd : (xs ++ y :: ys).Nodup := (List.nodup_cons.mp hnd).2
      have hsub_nd : (xs ++ ys).Nodup :=
        ((List.Sublist.refl xs).append (List.sublist_cons_self y ys)).nodup hrest_nd
      have hy_not_ys : y ∉ ys := (List.nodup_cons.mp (List.nodup_append.mp hrest_nd).2.1).1
      have hy_not_xs : y ∉ xs := by
        have h := (List.nodup_append.mp hrest_nd).2.2
        intro hmem; exact h y hmem y List.mem_cons_self rfl
      simp only [copyReg, run]
      obtain ⟨hp, hget, hout⟩ := ih ys hlen hsub_nd ⟨s.phase, writeBit s.basis y (s.basis y ^^ s.basis x)⟩
      refine ⟨hp, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [hout y hy_not_ys]; simp
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
          rw [hget j hj]; dsimp only
          have hne1 : ys[j] ≠ y := fun he => hy_not_ys (by rw [← he]; exact List.getElem_mem (hlen ▸ hj))
          have hne2 : xs[j] ≠ y := fun he => hy_not_xs (by rw [← he]; exact List.getElem_mem hj)
          rw [writeBit_ne _ hne1, writeBit_ne _ hne2]
      · intro w hw
        have hwy : w ≠ y := fun he => hw (by subst he; exact List.mem_cons_self)
        have hwys : w ∉ ys := fun h => hw (List.mem_cons_of_mem _ h)
        rw [hout w hwys]; dsimp only; rw [writeBit_ne _ hwy]

theorem copyReg_allZero_regValue (xs ys : List Wire) (hlen : xs.length = ys.length)
    (hnd : (xs ++ ys).Nodup) (s : State) (m : List Bool) (hy0 : AllZero ys s.basis) :
    regValue ys (run (copyReg xs ys) m s).basis = regValue xs s.basis := by
  obtain ⟨_, hget, _⟩ := copyReg_spec xs ys hlen hnd s m
  suffices ∀ (a b : List Wire) (hl : a.length = b.length) (b1 b2 : BasisState),
      (∀ (i : Nat) (hi : i < a.length), b1 b[i] = b2 a[i]) → regValue b b1 = regValue a b2 by
    apply this xs ys hlen _ s.basis
    intro i hi
    rw [hget i hi, hy0 ys[i] (List.getElem_mem (hlen ▸ hi)), Bool.false_xor]
  intro a b hl b1 b2 h
  induction a generalizing b with
  | nil => cases b <;> simp at hl ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [regValue_cons]
      have h0 : b1 y = b2 x := h 0 (Nat.zero_lt_succ _)
      rw [h0, ih ys hl (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem copyReg_inv (xs ys : List Wire) (hlen : xs.length = ys.length)
    (hnd : (xs ++ ys).Nodup) (s : State) (m1 m2 : List Bool) :
    run (copyReg xs ys) m2 (run (copyReg xs ys) m1 s) = s := by
  obtain ⟨hp1, hg1, ho1⟩ := copyReg_spec xs ys hlen hnd s m1
  obtain ⟨hp2, hg2, ho2⟩ := copyReg_spec xs ys hlen hnd (run (copyReg xs ys) m1 s) m2
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ ys
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hix : i < xs.length := hlen.symm ▸ hi
    have hx_not_ys : xs[i] ∉ ys := by
      have hd := (List.nodup_append.mp hnd).2.2
      intro hm; exact hd xs[i] (List.getElem_mem hix) xs[i] hm rfl
    rw [hg2 i hix, hg1 i hix, ho1 xs[i] hx_not_ys]
    cases s.basis ys[i] <;> cases s.basis xs[i] <;> rfl
  · rw [ho2 w hw, ho1 w hw]

theorem fanOut_counts (c : Wire) (r : List Wire) :
    progCounts (fanOut c r) = ⟨0, 0, r.length⟩ := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    simp only [fanOut, progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots,
      OptChallenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
      Counts.mk.injEq] at ih ⊢
    omega

theorem fanOut_wires (c : Wire) (r : List Wire) :
    wires (fanOut c r) ⊆ (c :: r).toFinset := by
  induction r with
  | nil => simp [fanOut, wires]
  | cons y ys ih =>
    intro w hw
    simp only [fanOut, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hw
    simp only [List.mem_toFinset, List.mem_cons]
    rcases hw with (rfl | rfl) | hrest
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have h := ih hrest
      simp only [List.mem_toFinset, List.mem_cons] at h
      rcases h with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)

theorem fanOut_physical (c : Wire) (r : List Wire) (hc : c ∉ r) :
    GatePhysical (fanOut c r) := by
  induction r with
  | nil => exact gatePhysical_nil
  | cons y ys ih =>
    have hcy : c ≠ y := fun he => hc (by subst he; exact List.mem_cons_self)
    have hcys : c ∉ ys := fun h => hc (List.mem_cons_of_mem _ h)
    exact gatePhysical_cons hcy (ih hcys)

theorem fanOut_spec (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup) (s : State) (m : List Bool) :
    let out := run (fanOut c r) m s
    out.phase = s.phase ∧
    (∀ w ∈ r, out.basis w = (s.basis w ^^ s.basis c)) ∧
    (∀ w, w ∉ r → out.basis w = s.basis w) := by
  induction r generalizing s with
  | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons y ys ih =>
    have hc_not : c ∉ y :: ys := (List.nodup_cons.mp hnd).1
    have hcy : c ≠ y := fun he => hc_not (by subst he; exact List.mem_cons_self)
    have hy_not_ys : y ∉ ys := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd' : (c :: ys).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hc_not (List.mem_cons_of_mem _ h),
        (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    simp only [fanOut, run]
    obtain ⟨hp, hmem, hout⟩ := ih hnd' ⟨s.phase, writeBit s.basis y (s.basis y ^^ s.basis c)⟩
    refine ⟨hp, fun u hu => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hout u hy_not_ys]; simp
      · rw [hmem u hu']; dsimp only
        rw [writeBit_ne _ (fun he => hy_not_ys (by rw [← he]; exact hu')), writeBit_ne _ hcy]
    · have huy : u ≠ y := fun he => hu (by subst he; exact List.mem_cons_self)
      have huys : u ∉ ys := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hout u huys]; dsimp only; rw [writeBit_ne _ huy]

theorem fanOut_inv (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup) (s : State) (m1 m2 : List Bool) :
    run (fanOut c r) m2 (run (fanOut c r) m1 s) = s := by
  obtain ⟨hp1, hm1, ho1⟩ := fanOut_spec c r hnd s m1
  obtain ⟨hp2, hm2, ho2⟩ := fanOut_spec c r hnd (run (fanOut c r) m1 s) m2
  have hc_not : c ∉ r := (List.nodup_cons.mp hnd).1
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ r
  · rw [hm2 w hw, hm1 w hw, ho1 c hc_not]
    cases s.basis w <;> cases s.basis c <;> rfl
  · rw [ho2 w hw, ho1 w hw]

theorem xorWhenFalse_counts (c : Wire) (r : List Wire) :
    progCounts (xorWhenFalse c r) = ⟨0, 0, 2 * r.length⟩ := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    simp only [xorWhenFalse, progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots,
      OptChallenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
      Counts.mk.injEq] at ih ⊢
    omega

theorem xorWhenFalse_wires (c : Wire) (r : List Wire) :
    wires (xorWhenFalse c r) ⊆ (c :: r).toFinset := by
  induction r with
  | nil => simp [xorWhenFalse, wires]
  | cons y ys ih =>
    intro w hw
    simp only [xorWhenFalse, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hw
    simp only [List.mem_toFinset, List.mem_cons]
    rcases hw with rfl | (rfl | rfl) | hrest
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have h := ih hrest
      simp only [List.mem_toFinset, List.mem_cons] at h
      rcases h with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)

theorem xorWhenFalse_physical (c : Wire) (r : List Wire) (hc : c ∉ r) :
    GatePhysical (xorWhenFalse c r) := by
  induction r with
  | nil => exact gatePhysical_nil
  | cons y ys ih =>
    have hcy : c ≠ y := fun he => hc (by subst he; exact List.mem_cons_self)
    have hcys : c ∉ ys := fun h => hc (List.mem_cons_of_mem _ h)
    exact gatePhysical_cons trivial (gatePhysical_cons hcy (ih hcys))

theorem xorWhenFalse_spec (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup)
    (s : State) (m : List Bool) :
    let out := run (xorWhenFalse c r) m s
    out.phase = s.phase ∧
    (∀ w ∈ r, out.basis w = (s.basis w ^^ (!s.basis c))) ∧
    (∀ w, w ∉ r → out.basis w = s.basis w) := by
  induction r generalizing s with
  | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons y ys ih =>
    have hc_not : c ∉ y :: ys := (List.nodup_cons.mp hnd).1
    have hcy : c ≠ y := fun he => hc_not (by subst he; exact List.mem_cons_self)
    have hy_not_ys : y ∉ ys := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd' : (c :: ys).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hc_not (List.mem_cons_of_mem _ h),
        (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    simp only [xorWhenFalse, run]
    have hwb : writeBit (writeBit s.basis y (!s.basis y)) y
        ((writeBit s.basis y (!s.basis y)) y ^^ (writeBit s.basis y (!s.basis y)) c) =
        writeBit s.basis y (s.basis y ^^ !s.basis c) := by
      funext w
      by_cases hwy : w = y
      · subst hwy; simp [writeBit_ne _ hcy]
      · simp [writeBit_ne _ hwy]
    rw [hwb]
    obtain ⟨hp, hmem, hout⟩ := ih hnd' ⟨s.phase, writeBit s.basis y (s.basis y ^^ !s.basis c)⟩
    refine ⟨hp, fun u hu => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hout u hy_not_ys]; simp
      · rw [hmem u hu']; dsimp only
        rw [writeBit_ne _ (fun he => hy_not_ys (by rw [← he]; exact hu')), writeBit_ne _ hcy]
    · have huy : u ≠ y := fun he => hu (by subst he; exact List.mem_cons_self)
      have huys : u ∉ ys := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hout u huys]; dsimp only; rw [writeBit_ne _ huy]

theorem xorWhenFalse_inv (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup)
    (s : State) (m1 m2 : List Bool) :
    run (xorWhenFalse c r) m2 (run (xorWhenFalse c r) m1 s) = s := by
  obtain ⟨hp1, hm1, ho1⟩ := xorWhenFalse_spec c r hnd s m1
  obtain ⟨hp2, hm2, ho2⟩ := xorWhenFalse_spec c r hnd (run (xorWhenFalse c r) m1 s) m2
  have hc_not : c ∉ r := (List.nodup_cons.mp hnd).1
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ r
  · rw [hm2 w hw, hm1 w hw, ho1 c hc_not]
    cases s.basis w <;> cases s.basis c <;> rfl
  · rw [ho2 w hw, ho1 w hw]

theorem xorWhenFalse_regValue (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup)
    (s : State) (m : List Bool) :
    regValue r (run (xorWhenFalse c r) m s).basis =
      if s.basis c then regValue r s.basis else 2 ^ r.length - 1 - regValue r s.basis := by
  obtain ⟨_, hm, _⟩ := xorWhenFalse_spec c r hnd s m
  cases hbc : s.basis c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := regValue_congr r (run (xorWhenFalse c r) m s).basis (fun w => !s.basis w)
      (fun w hw => by rw [hm w hw, hbc]; dsimp only; cases s.basis w <;> rfl)
    have h2 := regValue_not r s.basis
    omega
  · simp only [↓reduceIte]
    exact regValue_congr r _ _ (fun w hw => by rw [hm w hw, hbc]; simp)

/-! ## Section 2: Gidney Adder/Subtractor & Out-of-Place Adder -/

def addGidneyStepFwd (aOpt cin : Option Wire) (b co : Wire) : Program :=
  match aOpt, cin with
  | some a, none    => [.CCX a b co]
  | some a, some ci => [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a]
  | none,   some ci => [.CCX ci b co]
  | none,   none    => []

def addGidneyStepBwd (aOpt cin : Option Wire) (b co : Wire) : Program :=
  match aOpt, cin with
  | some a, none    => [.measureX co [] [.CZ a b], .CX a b]
  | some a, some ci => [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b]
  | none,   some ci => [.measureX co [] [.CZ ci b], .CX ci b]
  | none,   none    => []

def addGidney (A B carries : List Wire) (cin cout : Option Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let aOpt := A.head?
      match cout with
      | none =>
          (match aOpt with | some a => [.CX a b] | none => []) ++
          (match cin with | some ci => [.CX ci b] | none => [])
      | some co =>
          match aOpt, cin with
          | some a, some ci => [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b]
          | some a, none    => [.CCX a b co, .CX a b]
          | none,   some ci => [.CCX ci b co, .CX ci b]
          | none,   none    => []
  | b :: b' :: bs =>
      match carries with
      | [] => []
      | co :: cs =>
          addGidneyStepFwd A.head? cin b co ++
          addGidney A.tail (b' :: bs) cs (some co) cout ++
          addGidneyStepBwd A.head? cin b co

def subGidney (A B carries : List Wire) (cin cout : Option Wire) : Program :=
  notReg B ++ addGidney A B carries cin cout ++ notReg B

def addGidneyCnt : Nat → Nat → Bool → Bool → Counts
  | _, 0, _, _ => Counts.zero
  | la, 1, hasCin, hasCout =>
      let hasA : Bool := decide (la > 0)
      if !hasCout then
        ⟨0, 0, (if hasA then 1 else 0) + (if hasCin then 1 else 0)⟩
      else
        match hasA, hasCin with
        | true,  true  => ⟨1, 0, 6⟩
        | true,  false => ⟨1, 0, 2⟩
        | false, true  => ⟨1, 0, 2⟩
        | false, false => Counts.zero
  | la, lb + 2, hasCin, hasCout =>
      let hasA : Bool := decide (la > 0)
      let step : Counts :=
        match hasA, hasCin with
        | true,  false => ⟨1, 1, 4⟩
        | true,  true  => ⟨1, 1, 10⟩
        | false, true  => ⟨1, 1, 4⟩
        | false, false => Counts.zero
      step.add (addGidneyCnt (la - 1) (lb + 1) true hasCout)

theorem addGidney_counts (A B cs : List Wire) (cin cout : Option Wire)
    (hcs : B.length - 1 ≤ cs.length) :
    progCounts (addGidney A B cs cin cout) =
      addGidneyCnt A.length B.length cin.isSome cout.isSome := by
  induction B generalizing A cs cin with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases A <;> cases cin <;> cases cout <;>
        simp [addGidney, addGidneyCnt, progCounts, toffoliCount, measurementCount,
          OptChallenge.gateSlots, OptChallenge.instructionSlots, Counts.zero]
    | cons b' bs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        simp only [List.length_cons, Nat.add_sub_cancel] at hcs
        have hih := ih A.tail cs' (some co) (by simp; omega)
        cases A with
        | nil =>
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              List.nil_append, List.append_nil, List.length_nil, List.length_cons, Option.isSome_none,
              Option.isSome_some, addGidneyCnt, Nat.lt_irrefl, decide_false, Counts.zero, Counts.add,
              Nat.zero_add, Nat.zero_sub] at hih ⊢
            exact hih
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              List.length_nil, List.length_cons, Option.isSome_some, addGidneyCnt, Nat.lt_irrefl,
              decide_false, Nat.zero_sub, progCounts_append] at hih ⊢
            rw [hih]
            rcases addGidneyCnt 0 (bs'.length + 1) true cout.isSome with ⟨t, ms, sl⟩
            simp only [progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots,
              OptChallenge.instructionSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.length_cons, List.length_nil, Counts.add, Counts.mk.injEq]
            omega
        | cons a as =>
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              List.length_cons, Option.isSome_none, Option.isSome_some, addGidneyCnt, Nat.zero_lt_succ,
              decide_true, Nat.add_sub_cancel, progCounts_append] at hih ⊢
            rw [hih]
            rcases addGidneyCnt as.length (bs'.length + 1) true cout.isSome with ⟨t, ms, sl⟩
            simp only [progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots,
              OptChallenge.instructionSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.length_cons, List.length_nil, Counts.add, Counts.mk.injEq]
            omega
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              List.length_cons, Option.isSome_some, addGidneyCnt, Nat.zero_lt_succ, decide_true,
              Nat.add_sub_cancel, progCounts_append] at hih ⊢
            rw [hih]
            rcases addGidneyCnt as.length (bs'.length + 1) true cout.isSome with ⟨t, ms, sl⟩
            simp only [progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots,
              OptChallenge.instructionSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.length_cons, List.length_nil, Counts.add, Counts.mk.injEq]
            omega

theorem addGidney_wires (A B cs : List Wire) (cin cout : Option Wire) :
    wires (addGidney A B cs cin cout) ⊆
      (A ++ B ++ cs ++ cin.toList ++ cout.toList).toFinset := by
  induction B generalizing A cs cin with
  | nil => simp [addGidney, wires]
  | cons b bs ih =>
    cases bs with
    | nil =>
      intro w hw
      cases A <;> cases cin <;> cases cout <;>
        simp [addGidney, wires, Instr.wires, correctionWires] at hw ⊢ <;>
        rcases hw with rfl | rfl | rfl | rfl <;> simp
    | cons b' bs' =>
      cases cs with
      | nil => simp [addGidney, wires]
      | cons co cs' =>
        intro w hw
        cases A with
        | nil =>
          have hih := ih [] cs' (some co)
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              List.nil_append, List.append_nil] at hw
            have hm := hih hw
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
              Option.some.injEq] at hm ⊢
            tauto
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              wires_append, Finset.mem_union] at hw
            rcases hw with (h1 | h2) | h3
            · simp [wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h1 with rfl | rfl | rfl <;> tauto
            · have hm := hih h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq] at hm ⊢
              tauto
            · simp [wires, Instr.wires, correctionWires] at h3
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h3 with rfl | rfl | rfl <;> tauto
        | cons a as =>
          have hih := ih as cs' (some co)
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              wires_append, Finset.mem_union] at hw
            rcases hw with (h1 | h2) | h3
            · simp [wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h1 with rfl | rfl | rfl <;> tauto
            · have hm := hih h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq] at hm ⊢
              tauto
            · simp [wires, Instr.wires, correctionWires] at h3
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h3 with rfl | rfl | rfl <;> tauto
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              wires_append, Finset.mem_union] at hw
            rcases hw with (h1 | h2) | h3
            · simp [wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h1 with rfl | rfl | rfl | rfl <;> tauto
            · have hm := hih h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq] at hm ⊢
              tauto
            · simp [wires, Instr.wires, correctionWires] at h3
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h3 with rfl | rfl | rfl | rfl <;> tauto

theorem addGidney_physical (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup) :
    GatePhysical (addGidney A B cs cin cout) := by
  induction B generalizing A cs cin with
  | nil => exact gatePhysical_nil
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases A with
      | nil =>
        cases cin with
        | none =>
          cases cout <;> simp [addGidney] <;> exact gatePhysical_nil
        | some ci =>
          have hsub2 : [b, ci].Sublist ([] ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
            simp only [List.nil_append, List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.nil_sublist _)))
          have hbci : b ≠ ci := nodup2 (hsub2.nodup hnd)
          cases cout with
          | none =>
            simp only [addGidney, List.head?_nil, List.nil_append]
            exact gatePhysical_cons hbci.symm gatePhysical_nil
          | some co =>
            have hsub3 : [b, ci, co].Sublist ([] ++ [b] ++ cs ++ [ci] ++ [co]) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))
            obtain ⟨_, hbco, hcico⟩ := nodup3 (hsub3.nodup hnd)
            simp only [addGidney, List.head?_nil]
            exact gatePhysical_cons ⟨hbci.symm, hcico, hbco⟩ (gatePhysical_cons hbci.symm gatePhysical_nil)
      | cons a as =>
        have hab : a ≠ b := by
          have h := (List.nodup_cons.mp hnd).1
          intro he; apply h; simp [he]
        cases cin with
        | none =>
          cases cout with
          | none =>
            simp only [addGidney, List.head?_cons, List.append_nil]
            exact gatePhysical_cons hab gatePhysical_nil
          | some co =>
            have hac : a ≠ co := by
              have h := (List.nodup_cons.mp hnd).1
              intro he; apply h; simp [he]
            have hbc : b ≠ co := by
              have hsub : [b, co].Sublist (a :: as ++ [b] ++ cs ++ ([] : List Wire) ++ [co]) := by
                simp only [List.cons_append, List.nil_append, List.append_assoc]
                exact List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))))
              exact nodup2 (hsub.nodup (by simpa using hnd))
            simp only [addGidney, List.head?_cons]
            exact gatePhysical_cons ⟨hab, hac, hbc⟩ (gatePhysical_cons hab gatePhysical_nil)
        | some ci =>
          have hsub_abci : [a, b, ci].Sublist (a :: as ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
            simp only [List.cons_append, List.nil_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.nil_sublist _)))))
          obtain ⟨hab', haci, hbci⟩ := nodup3 (hsub_abci.nodup hnd)
          cases cout with
          | none =>
            simp only [addGidney, List.head?_cons]
            exact gatePhysical_cons hab' (gatePhysical_cons hbci.symm gatePhysical_nil)
          | some co =>
            have hsub4 : [a, b, ci, co].Sublist (a :: as ++ [b] ++ cs ++ [ci] ++ [co]) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))))
            obtain ⟨⟨_, _, haco⟩, ⟨_, hbco⟩, hcico⟩ := nodup4 (hsub4.nodup hnd)
            simp only [addGidney, List.head?_cons]
            exact gatePhysical_cons haci.symm
              (gatePhysical_cons hbci.symm
                (gatePhysical_cons ⟨hab', haco, hbco⟩
                  (gatePhysical_cons hcico
                    (gatePhysical_cons haci.symm
                      (gatePhysical_cons hab' gatePhysical_nil)))))
    | cons b' bs' =>
      cases cs with
      | nil => exact gatePhysical_nil
      | cons co cs' =>
        have hnd_next : (A.tail ++ (b' :: bs') ++ cs' ++ (some co).toList ++ cout.toList).Nodup := by
          have hperm : List.Perm
              (A.tail ++ (b' :: bs') ++ cs' ++ [co] ++ cout.toList)
              (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left A.tail (List.Perm.append_left (b' :: bs') ?_)
            have hp : List.Perm (cs' ++ [co]) (co :: cs') := List.perm_append_singleton co cs'
            simpa only [List.append_assoc] using hp.append_right cout.toList
          apply hperm.nodup_iff.mpr
          have hsub : (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            have hB : (b' :: bs').Sublist (b :: b' :: bs') := List.sublist_cons_self _ _
            have h3 : (A.tail ++ (b' :: bs') ++ (co :: cs')).Sublist
                (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList) :=
              ((hA.append hB).append (List.Sublist.refl (co :: cs'))).trans (List.sublist_append_left _ _)
            exact h3.append (List.Sublist.refl cout.toList)
          exact hsub.nodup hnd
        have hih := ih A.tail cs' (some co) hnd_next
        cases A with
        | nil =>
          cases cin with
          | none =>
            simpa [addGidney, addGidneyStepFwd, addGidneyStepBwd] using hih
          | some ci =>
            have hsub3 : [b, co, ci].Sublist
                ([] ++ (b :: b' :: bs') ++ (co :: cs') ++ [ci] ++ cout.toList) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.nil_sublist _))))))
            obtain ⟨hbco, hbci, hcoci⟩ := nodup3 (hsub3.nodup hnd)
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil]
            apply gatePhysical_append (gatePhysical_append _ hih) _
            · exact gatePhysical_cons ⟨hbci.symm, hcoci.symm, hbco⟩ gatePhysical_nil
            · exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_singleton] at hc; subst hc; exact hbci.symm)⟩
                (gatePhysical_cons hbci.symm gatePhysical_nil)
        | cons a as =>
          cases cin with
          | none =>
            have hsub3 : [a, b, co].Sublist
                ((a :: as) ++ (b :: b' :: bs') ++ (co :: cs') ++ ([] : List Wire) ++ cout.toList) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.nil_sublist _))))))
            obtain ⟨hab, haco, hbco⟩ := nodup3 (hsub3.nodup (by simpa using hnd))
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons]
            apply gatePhysical_append (gatePhysical_append _ hih) _
            · exact gatePhysical_cons ⟨hab, haco, hbco⟩ gatePhysical_nil
            · exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_singleton] at hc; subst hc; exact hab)⟩
                (gatePhysical_cons hab gatePhysical_nil)
          | some ci =>
            have hsub4 : [a, b, co, ci].Sublist
                ((a :: as) ++ (b :: b' :: bs') ++ (co :: cs') ++ [ci] ++ cout.toList) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.nil_sublist _))))))))
            obtain ⟨⟨hab, haco, haci⟩, ⟨hbco, hbci⟩, hcoci⟩ := nodup4 (hsub4.nodup hnd)
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons]
            apply gatePhysical_append (gatePhysical_append _ hih) _
            · exact gatePhysical_cons haci.symm
                (gatePhysical_cons hbci.symm
                  (gatePhysical_cons ⟨hab, haco, hbco⟩
                    (gatePhysical_cons hcoci.symm
                      (gatePhysical_cons haci.symm gatePhysical_nil))))
            · exact gatePhysical_cons hcoci.symm
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl
                  · exact hab
                  · exact hbci.symm)⟩
                  (gatePhysical_cons hab gatePhysical_nil))

private theorem addGidney_step_fwd_bwd
    (aOpt cin : Option Wire) (b co : Wire)
    (hnd : (aOpt.toList ++ [b, co] ++ cin.toList).Nodup)
    (s : State) (hco0 : s.basis co = false) :
    let av := match aOpt with | some a => s.basis a | none => false
    let cv := match cin with | some ci => s.basis ci | none => false
    let s1 := run (addGidneyStepFwd aOpt cin b co) [] s
    s1.phase = s.phase ∧
    s1.basis co = maj av (s.basis b) cv ∧
    (∀ w, w ≠ b → w ≠ co → s1.basis w = s.basis w) ∧
    (∀ (s2 : State) (m : List Bool),
      s2.phase = s.phase →
      (∀ w ∈ aOpt.toList ++ [b, co] ++ cin.toList, s2.basis w = s1.basis w) →
      let s3 := run (addGidneyStepBwd aOpt cin b co) m s2
      s3.phase = s.phase ∧
      s3.basis b = (av ^^ s.basis b ^^ cv) ∧
      s3.basis co = false ∧
      (∀ w, w ≠ b → w ≠ co → s3.basis w = s2.basis w)) := by
  cases aOpt with
  | none =>
    cases cin with
    | none =>
      simp only [addGidneyStepFwd, addGidneyStepBwd, Option.toList_none, List.nil_append,
        List.append_nil, run, maj, Bool.false_and, Bool.false_xor, Bool.xor_false, Bool.and_false]
      refine ⟨trivial, hco0, (fun _ _ _ => trivial), ?_⟩
      intro s2 m hph hag
      have h1 : s2.basis b = s.basis b := hag b (by simp)
      have h2 : s2.basis co = s.basis co := hag co (by simp)
      exact ⟨hph, h1, h2.trans hco0, fun _ _ _ => trivial⟩
    | some ci =>
      obtain ⟨hbco, hbci, hcoci⟩ := nodup3 (by simpa using hnd : [b, co, ci].Nodup)
      simp only [addGidneyStepFwd, addGidneyStepBwd]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp [run, writeBit_self, hco0, maj, Bool.and_comm]
      · intro w hwb hwco; simp [run, writeBit_ne _ hwco]
      · intro s2 m hph hag
        have hb2 : s2.basis b = s.basis b := by
          have := hag b (by simp); simp [run, writeBit_ne _ hbco] at this; exact this
        have hci2 : s2.basis ci = s.basis ci := by
          have := hag ci (by simp); simp [run, writeBit_ne _ hcoci.symm] at this; exact this
        have hco2 : s2.basis co = (s.basis ci && s.basis b) := by
          have := hag co (by simp); simp [run, writeBit_self, hco0] at this; exact this
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [run, measureAndCorrect, correct]
          cases hm : m.headD false
          · simp [correct, hph]
          · simp only [↓reduceIte, correct, hph, hco2, writeBit_ne _ hcoci.symm,
              writeBit_ne _ hbco, hci2, hb2]
            cases s.phase <;> cases s.basis ci <;> cases s.basis b <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_self,
            writeBit_ne _ hbco, writeBit_ne _ hcoci.symm, hb2, hci2]
          cases s.basis b <;> cases s.basis ci <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hbco.symm, writeBit_self]
        · intro w hwb hwco
          simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwb, writeBit_ne _ hwco]
  | some a =>
    cases cin with
    | none =>
      obtain ⟨hab, haco, hbco⟩ := nodup3 (by simpa using hnd : [a, b, co].Nodup)
      simp only [addGidneyStepFwd, addGidneyStepBwd]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp [run, writeBit_self, hco0, maj]
      · intro w hwb hwco; simp [run, writeBit_ne _ hwco]
      · intro s2 m hph hag
        have ha2 : s2.basis a = s.basis a := by
          have := hag a (by simp); simp [run, writeBit_ne _ haco] at this; exact this
        have hb2 : s2.basis b = s.basis b := by
          have := hag b (by simp); simp [run, writeBit_ne _ hbco] at this; exact this
        have hco2 : s2.basis co = (s.basis a && s.basis b) := by
          have := hag co (by simp); simp [run, writeBit_self, hco0] at this; exact this
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [run, measureAndCorrect, correct]
          cases hm : m.headD false
          · simp [correct, hph]
          · simp only [↓reduceIte, correct, hph, hco2, writeBit_ne _ haco,
              writeBit_ne _ hbco, ha2, hb2]
            cases s.phase <;> cases s.basis a <;> cases s.basis b <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_self,
            writeBit_ne _ hbco, writeBit_ne _ haco, ha2, hb2]
          cases s.basis a <;> cases s.basis b <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hbco.symm, writeBit_self]
        · intro w hwb hwco
          simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwb, writeBit_ne _ hwco]
    | some ci =>
      obtain ⟨⟨hab, haco, haci⟩, ⟨hbco, hbci⟩, hcoci⟩ := nodup4 (by simpa using hnd : [a, b, co, ci].Nodup)
      simp only [addGidneyStepFwd, addGidneyStepBwd]
      have hs1_co : (run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] [] s).basis co =
          maj (s.basis a) (s.basis b) (s.basis ci) := by
        simp only [run, writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_self,
          writeBit_ne _ hcoci, writeBit_ne _ hcoci.symm, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
          writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
          writeBit_ne _ hbci, writeBit_ne _ hbci.symm, hco0, maj]
        cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
      have hs1_b : (run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] [] s).basis b =
          (s.basis b ^^ s.basis ci) := by
        simp only [run, writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ hbco,
          writeBit_ne _ hbco.symm, writeBit_self, writeBit_ne _ haci, writeBit_ne _ haci.symm,
          writeBit_ne _ hbci, writeBit_ne _ hbci.symm]
      have hs1_out : ∀ w, w ≠ b → w ≠ co →
          (run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] [] s).basis w = s.basis w := by
        intro w hwb hwco
        by_cases hwa : w = a
        · subst hwa
          simp only [run, writeBit_self, writeBit_ne _ haco, writeBit_ne _ haco.symm,
            writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
            writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
            writeBit_ne _ hcoci, writeBit_ne _ hcoci.symm]
          cases s.basis w <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_ne _ hwa, writeBit_ne _ hwco, writeBit_ne _ hwb]
      refine ⟨rfl, hs1_co, hs1_out, ?_⟩
      intro s2 m hph hag
      have ha2 : s2.basis a = s.basis a := (hag a (by simp)).trans (hs1_out a hab haco)
      have hb2 : s2.basis b = (s.basis b ^^ s.basis ci) := (hag b (by simp)).trans hs1_b
      have hci2 : s2.basis ci = s.basis ci := (hag ci (by simp)).trans (hs1_out ci hbci.symm hcoci.symm)
      have hco2 : s2.basis co = maj (s.basis a) (s.basis b) (s.basis ci) := (hag co (by simp)).trans hs1_co
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [run, measureAndCorrect, correct]
        cases hm : m.headD false
        · simp [correct, hph]
        · simp only [↓reduceIte, correct, hph, writeBit_self, writeBit_ne _ haco,
            writeBit_ne _ hbco, writeBit_ne _ hcoci.symm, ha2, hb2, hci2, hco2, maj]
          cases s.phase <;> cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
      · simp only [run, measureAndCorrect, correct_basis, writeBit_self, writeBit_ne _ hbco,
          writeBit_ne _ haco, ha2, hb2]
        cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
      · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hbco.symm, writeBit_self]
      · intro w hwb hwco
        simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwb, writeBit_ne _ hwco]

/-- Master specification for `addGidney` (`1 ≤ B.length`, `A.length ≤ B.length`,
    `B.length - 1 ≤ cs.length`, `AllZero cs`, `cout` clean if present). -/
theorem addGidney_spec (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m : List Bool)
    (hcs0 : AllZero cs s.basis)
    (hcout0 : ∀ co, cout = some co → s.basis co = false) :
    let out := run (addGidney A B cs cin cout) m s
    let cinVal := match cin with | some ci => b2n (s.basis ci) | none => 0
    out.phase = s.phase ∧
    (match cout with
     | some co =>
         regValue B out.basis + 2 ^ B.length * b2n (out.basis co) =
           regValue B s.basis + regValue A s.basis + cinVal
     | none =>
         regValue B out.basis = (regValue B s.basis + regValue A s.basis + cinVal) % 2 ^ B.length) ∧
    (∀ w, w ∉ B ++ cout.toList → out.basis w = s.basis w) := by
  dsimp only
  induction B generalizing A cs cin s m with
  | nil => exact absurd rfl hBne
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hA_len : A.length ≤ 1 := by simpa using hAB
      cases A with
      | nil =>
        cases cin with
        | none =>
          cases cout with
          | none =>
            simp only [addGidney, List.head?_nil, List.append_nil, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero]
            refine ⟨trivial, ?_, fun _ _ => trivial⟩
            cases s.basis b <;> decide
          | some co =>
            simp only [addGidney, List.head?_nil, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, hcout0 co rfl, b2n, Bool.false_eq_true, ↓reduceIte,
              Nat.mul_zero, Nat.add_zero]
            exact ⟨trivial, trivial, fun _ _ => trivial⟩
        | some ci =>
          have hbci : b ≠ ci := by
            have hsub : [b, ci].Sublist ([] ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.nil_sublist _)))
            exact nodup2 (hsub.nodup hnd)
          cases cout with
          | none =>
            simp only [addGidney, List.head?_nil, List.nil_append, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self]
            refine ⟨trivial, ?_, ?_⟩
            · cases s.basis b <;> cases s.basis ci <;> decide
            · intro w hw
              simp only [Option.toList_none, List.append_nil, List.mem_singleton] at hw
              exact writeBit_ne _ hw _
          | some co =>
            have hsub3 : [b, ci, co].Sublist ([] ++ [b] ++ cs ++ [ci] ++ [co]) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))
            obtain ⟨_, hbco, hcico⟩ := nodup3 (hsub3.nodup hnd)
            simp only [addGidney, List.head?_nil, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hcico,
              writeBit_ne _ hcico.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm, hcout0 co rfl]
            refine ⟨trivial, ?_, ?_⟩
            · cases s.basis b <;> cases s.basis ci <;> decide
            · intro w hw
              simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or] at hw
              rw [writeBit_ne _ hw.1, writeBit_ne _ hw.2]
      | cons a as =>
        cases as with
        | cons _ _ => simp at hA_len
        | nil =>
          have hab : a ≠ b := by
            have h := (List.nodup_cons.mp hnd).1; intro he; apply h; simp [he]
          cases cin with
          | none =>
            cases cout with
            | none =>
              simp only [addGidney, List.head?_cons, List.append_nil, run, regValue_cons, regValue_nil,
                List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self]
              refine ⟨trivial, ?_, ?_⟩
              · cases s.basis a <;> cases s.basis b <;> decide
              · intro w hw
                simp only [Option.toList_none, List.append_nil, List.mem_singleton] at hw
                exact writeBit_ne _ hw _
            | some co =>
              have hsub3 : [a, b, co].Sublist ([a] ++ [b] ++ cs ++ ([] : List Wire) ++ [co]) := by
                simp only [List.cons_append, List.nil_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                  (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
              obtain ⟨_, haco, hbco⟩ := nodup3 (hsub3.nodup (by simpa using hnd))
              simp only [addGidney, List.head?_cons, run, regValue_cons, regValue_nil,
                List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self,
                writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ haco,
                writeBit_ne _ haco.symm, writeBit_ne _ hab, writeBit_ne _ hab.symm, hcout0 co rfl]
              refine ⟨trivial, ?_, ?_⟩
              · cases s.basis a <;> cases s.basis b <;> decide
              · intro w hw
                simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or] at hw
                rw [writeBit_ne _ hw.1, writeBit_ne _ hw.2]
          | some ci =>
            have hsub3 : [a, b, ci].Sublist ([a] ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
            obtain ⟨_, haci, hbci⟩ := nodup3 (hsub3.nodup hnd)
            cases cout with
            | none =>
              simp only [addGidney, List.head?_cons, List.cons_append, List.nil_append, run,
                regValue_cons, regValue_nil, List.length_singleton, pow_one, Nat.mul_zero,
                Nat.add_zero, writeBit_self, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
                writeBit_ne _ hab, writeBit_ne _ hab.symm]
              refine ⟨trivial, ?_, ?_⟩
              · cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> decide
              · intro w hw
                simp only [Option.toList_none, List.append_nil, List.mem_singleton] at hw
                rw [writeBit_ne _ hw, writeBit_ne _ hw]
            | some co =>
              have hsub4 : [a, b, ci, co].Sublist ([a] ++ [b] ++ cs ++ [ci] ++ [co]) := by
                simp only [List.cons_append, List.nil_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                  (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
              obtain ⟨⟨_, _, haco⟩, ⟨_, hbco⟩, hcico⟩ := nodup4 (hsub4.nodup hnd)
              simp only [addGidney, List.head?_cons, run, regValue_cons, regValue_nil,
                List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero]
              refine ⟨trivial, ?_, ?_⟩
              · simp only [writeBit_self, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
                  writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_ne _ hab,
                  writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
                  writeBit_ne _ hbci, writeBit_ne _ hbci.symm, writeBit_ne _ hcico,
                  writeBit_ne _ hcico.symm, hcout0 co rfl]
                cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> decide
              · intro w hw
                simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or] at hw
                by_cases hwa : w = a
                · subst hwa
                  simp only [writeBit_ne _ hw.1, writeBit_ne _ (Ne.symm hw.1), writeBit_self,
                    writeBit_ne _ hw.2, writeBit_ne _ (Ne.symm hw.2), writeBit_ne _ haci,
                    writeBit_ne _ haci.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
                    writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hcico,
                    writeBit_ne _ hcico.symm]
                  cases s.basis w <;> cases s.basis ci <;> rfl
                · simp only [writeBit_ne _ hw.1, writeBit_ne _ hwa, writeBit_ne _ hw.2]
    | cons b' bs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hco0 : s.basis co = false := hcs0 co List.mem_cons_self
        have hcs'0 : AllZero cs' s.basis := fun w hw => hcs0 w (List.mem_cons_of_mem _ hw)
        have hnd_step : (A.head?.toList ++ [b, co] ++ cin.toList).Nodup := by
          have hsub : (A.head?.toList ++ [b, co] ++ cin.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.head?.toList.Sublist A := by cases A <;> simp
            have hB : [b].Sublist (b :: b' :: bs') := List.Sublist.cons₂ _ (List.nil_sublist _)
            have hC : [co].Sublist (co :: cs') := List.Sublist.cons₂ _ (List.nil_sublist _)
            have h1 : (A.head?.toList ++ [b, co]).Sublist (A ++ (b :: b' :: bs') ++ (co :: cs')) := by
              simpa only [List.append_assoc] using ((hA.append hB).append hC)
            exact (h1.append (List.Sublist.refl cin.toList)).trans (List.sublist_append_left _ _)
          exact hsub.nodup hnd
        have hnd_next : (A.tail ++ (b' :: bs') ++ cs' ++ (some co).toList ++ cout.toList).Nodup := by
          have hperm : List.Perm
              (A.tail ++ (b' :: bs') ++ cs' ++ [co] ++ cout.toList)
              (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left A.tail (List.Perm.append_left (b' :: bs') ?_)
            have hp : List.Perm (cs' ++ [co]) (co :: cs') := List.perm_append_singleton co cs'
            simpa only [List.append_assoc] using hp.append_right cout.toList
          apply hperm.nodup_iff.mpr
          have hsub : (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            have hB : (b' :: bs').Sublist (b :: b' :: bs') := List.sublist_cons_self _ _
            have h3 : (A.tail ++ (b' :: bs') ++ (co :: cs')).Sublist
                (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList) :=
              ((hA.append hB).append (List.Sublist.refl (co :: cs'))).trans (List.sublist_append_left _ _)
            exact h3.append (List.Sublist.refl cout.toList)
          exact hsub.nodup hnd
        have hb_not_next : b ∉ (b' :: bs') ++ cout.toList := by
          have hsub : (b :: ((b' :: bs') ++ cout.toList)).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ ((List.Sublist.refl (b' :: bs')).append
                (List.sublist_append_of_sublist_right
                  (List.sublist_append_of_sublist_right (List.Sublist.refl cout.toList)))))
          exact (List.nodup_cons.mp (hsub.nodup hnd)).1
        have hco_not_next : co ∉ (b' :: bs') ++ cout.toList := by
          have hperm : List.Perm (co :: ((b' :: bs') ++ cout.toList))
              ((b' :: bs') ++ [co] ++ cout.toList) := by
            simp only [List.append_assoc]; exact List.perm_middle.symm
          have hsub : ((b' :: bs') ++ [co] ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons _ ((List.Sublist.refl (b' :: bs')).append
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                  (List.sublist_append_of_sublist_right (List.Sublist.refl cout.toList))))))
          exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
        have hdisj_step_next : ∀ w ∈ A.head?.toList ++ [b, co] ++ cin.toList,
            w ∉ (b' :: bs') ++ cout.toList := by
          intro w hw hmem
          have hperm : List.Perm
              ((A.head?.toList ++ [b, co] ++ cin.toList) ++ ((b' :: bs') ++ cout.toList))
              (A.head?.toList ++ (b :: b' :: bs') ++ [co] ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left A.head?.toList (List.Perm.cons b ?_)
            have hp1 := List.perm_append_comm_assoc (co :: cin.toList) (b' :: bs') cout.toList
            exact hp1.trans (List.Perm.append_left (b' :: bs') (by simp))
          have hsub : (A.head?.toList ++ (b :: b' :: bs') ++ [co] ++ cin.toList ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.head?.toList.Sublist A := by cases A <;> simp
            have hC : [co].Sublist (co :: cs') := List.Sublist.cons₂ _ (List.nil_sublist _)
            exact (((hA.append (List.Sublist.refl (b :: b' :: bs'))).append hC).append
              (List.Sublist.refl cin.toList)).append (List.Sublist.refl cout.toList)
          have hnd_all := hperm.nodup_iff.mpr (hsub.nodup hnd)
          exact (List.nodup_append.mp hnd_all).2.2 w hw w hmem rfl
        have hb_not_A_tail : b ∉ A.tail := by
          have hsub : (A.tail ++ [b]).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            simp only [List.append_assoc]
            exact hA.append (List.Sublist.cons₂ _ (List.nil_sublist _))
          have hd := (List.nodup_append.mp (hsub.nodup hnd)).2.2
          intro hm; exact hd b hm b List.mem_cons_self rfl
        have hco_not_A_tail : co ∉ A.tail := by
          have hsub : (A.tail ++ [co]).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            simp only [List.append_assoc]
            exact hA.append (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.nil_sublist _)))
          have hd := (List.nodup_append.mp (hsub.nodup hnd)).2.2
          intro hm; exact hd co hm co List.mem_cons_self rfl
        have hb_not_cs' : b ∉ cs' := by
          have hsub : (b :: cs').Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons _ (List.sublist_append_left _ _))))
          exact (List.nodup_cons.mp (hsub.nodup hnd)).1
        have hco_not_cs' : co ∉ cs' := by
          have hsub : (co :: cs').Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.sublist_append_of_sublist_right (List.sublist_append_left _ _))
          exact (List.nodup_cons.mp (hsub.nodup hnd)).1
        obtain ⟨hs1_ph, hs1_co, hs1_out, hbwd_spec⟩ := addGidney_step_fwd_bwd A.head? cin b co hnd_step s hco0
        set fwd : Program := addGidneyStepFwd A.head? cin b co
        set mid : Program := addGidney A.tail (b' :: bs') cs' (some co) cout
        set bwd : Program := addGidneyStepBwd A.head? cin b co
        have hfwd_m : measurementCount fwd = 0 := by
          dsimp only [fwd, addGidneyStepFwd]; cases A.head? <;> cases cin <;> rfl
        have hrun_split : run (addGidney A (b :: b' :: bs') (co :: cs') cin cout) m s =
            run bwd (m.drop (measurementCount mid))
              (run mid (m.take (measurementCount mid)) (run fwd [] s)) := by
          have heq : addGidney A (b :: b' :: bs') (co :: cs') cin cout = fwd ++ (mid ++ bwd) := by
            simp only [addGidney, fwd, mid, bwd, List.append_assoc]
          rw [heq, run_append, hfwd_m, List.take_zero, List.drop_zero, run_append]
        set s1 := run fwd [] s
        set m1 := m.take (measurementCount mid)
        set m2 := m.drop (measurementCount mid)
        set s2 := run mid m1 s1
        have hs1_cs'0 : AllZero cs' s1.basis := by
          intro w hw
          have h1 : w ≠ b := fun he => hb_not_cs' (by rw [← he]; exact hw)
          have h2 : w ≠ co := fun he => hco_not_cs' (by rw [← he]; exact hw)
          exact (hs1_out w h1 h2).trans (hcs'0 w hw)
        have hs1_cout0 : ∀ co', cout = some co' → s1.basis co' = false := by
          intro co' hce
          have h1 : co' ≠ b := fun he => hb_not_next (by rw [← he]; simp [hce])
          have h2 : co' ≠ co := fun he => hco_not_next (by rw [← he]; simp [hce])
          exact (hs1_out co' h1 h2).trans (hcout0 co' hce)
        obtain ⟨hs2_ph, hs2_val, hs2_out⟩ := ih A.tail cs' (some co) hnd_next
          (List.cons_ne_nil _ _) (by cases A with | nil => simp | cons _ _ => simp at hAB ⊢; omega)
          (by simp at hcs ⊢; omega) s1 m1 hs1_cs'0 hs1_cout0
        have hs2_ph' : s2.phase = s.phase := hs2_ph.trans hs1_ph
        have hs2_ag : ∀ w ∈ A.head?.toList ++ [b, co] ++ cin.toList, s2.basis w = s1.basis w :=
          fun w hw => hs2_out w (hdisj_step_next w hw)
        obtain ⟨hs3_ph, hs3_b, hs3_co, hs3_out⟩ := hbwd_spec s2 m2 hs2_ph' hs2_ag
        have hreg_s1_bs : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := by
          apply regValue_congr; intro w hw
          exact hs1_out w (fun he => hb_not_next (by rw [← he]; exact List.mem_append_left _ hw))
            (fun he => hco_not_next (by rw [← he]; exact List.mem_append_left _ hw))
        have hreg_s1_Atail : regValue A.tail s1.basis = regValue A.tail s.basis := by
          apply regValue_congr; intro w hw
          exact hs1_out w (fun he => hb_not_A_tail (by rw [← he]; exact hw))
            (fun he => hco_not_A_tail (by rw [← he]; exact hw))
        have hreg_s3_bs : regValue (b' :: bs') (run bwd m2 s2).basis = regValue (b' :: bs') s2.basis := by
          apply regValue_congr; intro w hw
          exact hs3_out w (fun he => hb_not_next (by rw [← he]; exact List.mem_append_left _ hw))
            (fun he => hco_not_next (by rw [← he]; exact List.mem_append_left _ hw))
        have hA_split : regValue A s.basis =
            b2n (match A.head? with | some a => s.basis a | none => false) +
            2 * regValue A.tail s.basis := by
          cases A <;> simp [b2n]
        have hbit0 := b2n_xor_maj
          (match A.head? with | some a => s.basis a | none => false)
          (s.basis b)
          (match cin with | some ci => s.basis ci | none => false)
        rw [hrun_split]
        refine ⟨hs3_ph, ?_, ?_⟩
        · cases cin with
          | none =>
            cases cout with
            | some coTop =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              have hcoTop_eq : (run bwd m2 s2).basis coTop = s2.basis coTop :=
                hs3_out coTop (fun he => hb_not_next (by rw [← he]; simp))
                  (fun he => hco_not_next (by rw [← he]; simp))
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis +
                  2 ^ (b :: b' :: bs').length * b2n ((run bwd m2 s2).basis coTop) =
                (b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + 0
              rw [hs3_b, hreg_s3_bs, hcoTop_eq, hA_split]
              have hpow : 2 ^ (b :: b' :: bs').length * b2n (s2.basis coTop) =
                  2 * (2 ^ (b' :: bs').length * b2n (s2.basis coTop)) := by
                simp only [List.length_cons, pow_succ]; ring
              rw [hpow]
              have h2 : regValue (b' :: bs') s2.basis + 2 ^ (b' :: bs').length * b2n (s2.basis coTop) =
                  regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                  b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) false) := by
                cases A <;> exact hs2_val
              cases A <;> simp only [List.head?_nil, List.head?_cons, b2n, Bool.false_eq_true,
                ↓reduceIte] at hbit0 h2 ⊢ <;> omega
            | none =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis =
                ((b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + 0) %
                2 ^ (b :: b' :: bs').length
              rw [hs3_b, hreg_s3_bs, hA_split]
              have h2 : regValue (b' :: bs') s2.basis =
                  (regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                    b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) false)) %
                  2 ^ (b' :: bs').length := by
                cases A <;> exact hs2_val
              have hmod : ∀ (x y k : Nat), x < 2 → x + 2 * (y % k) = (x + 2 * y) % (2 * k) := by
                intro x y k hx
                rcases Nat.eq_zero_or_pos k with rfl | hk
                · simp
                · have hdiv : x + 2 * y = (x + 2 * (y % k)) + (2 * k) * (y / k) := by
                    calc x + 2 * y = x + 2 * (k * (y / k) + y % k) := by rw [Nat.div_add_mod]
                      _ = (x + 2 * (y % k)) + (2 * k) * (y / k) := by ring
                  rw [hdiv, Nat.add_mul_mod_self_left]
                  have hlt : x + 2 * (y % k) < 2 * k := by have := Nat.mod_lt y hk; omega
                  exact (Nat.mod_eq_of_lt hlt).symm
              have hpow : 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length := by
                simp only [List.length_cons, pow_succ]; ring
              rw [h2, hpow]
              cases A with
              | nil =>
                simp only [List.head?_nil, List.tail_nil] at hbit0 ⊢
                have hlt2 : b2n (false ^^ s.basis b ^^ false) < 2 := by cases s.basis b <;> decide
                rw [hmod _ _ _ hlt2]; congr 1
                simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hbit0 ⊢; omega
              | cons a as =>
                simp only [List.head?_cons, List.tail_cons] at hbit0 ⊢
                have hlt2 : b2n (s.basis a ^^ s.basis b ^^ false) < 2 := by
                  cases s.basis a <;> cases s.basis b <;> decide
                rw [hmod _ _ _ hlt2]; congr 1
                simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hbit0 ⊢; omega
          | some ci =>
            cases cout with
            | some coTop =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              have hcoTop_eq : (run bwd m2 s2).basis coTop = s2.basis coTop :=
                hs3_out coTop (fun he => hb_not_next (by rw [← he]; simp))
                  (fun he => hco_not_next (by rw [← he]; simp))
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis +
                  2 ^ (b :: b' :: bs').length * b2n ((run bwd m2 s2).basis coTop) =
                (b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + b2n (s.basis ci)
              rw [hs3_b, hreg_s3_bs, hcoTop_eq, hA_split]
              have hpow : 2 ^ (b :: b' :: bs').length * b2n (s2.basis coTop) =
                  2 * (2 ^ (b' :: bs').length * b2n (s2.basis coTop)) := by
                simp only [List.length_cons, pow_succ]; ring
              rw [hpow]
              have h2 : regValue (b' :: bs') s2.basis + 2 ^ (b' :: bs').length * b2n (s2.basis coTop) =
                  regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                  b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) (s.basis ci)) := by
                cases A <;> exact hs2_val
              cases A <;> simp only [List.head?_nil, List.head?_cons, b2n] at hbit0 h2 ⊢ <;> omega
            | none =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis =
                ((b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + b2n (s.basis ci)) %
                2 ^ (b :: b' :: bs').length
              rw [hs3_b, hreg_s3_bs, hA_split]
              have h2 : regValue (b' :: bs') s2.basis =
                  (regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                    b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) (s.basis ci))) %
                  2 ^ (b' :: bs').length := by
                cases A <;> exact hs2_val
              have hmod : ∀ (x y k : Nat), x < 2 → x + 2 * (y % k) = (x + 2 * y) % (2 * k) := by
                intro x y k hx
                rcases Nat.eq_zero_or_pos k with rfl | hk
                · simp
                · have hdiv : x + 2 * y = (x + 2 * (y % k)) + (2 * k) * (y / k) := by
                    calc x + 2 * y = x + 2 * (k * (y / k) + y % k) := by rw [Nat.div_add_mod]
                      _ = (x + 2 * (y % k)) + (2 * k) * (y / k) := by ring
                  rw [hdiv, Nat.add_mul_mod_self_left]
                  have hlt : x + 2 * (y % k) < 2 * k := by have := Nat.mod_lt y hk; omega
                  exact (Nat.mod_eq_of_lt hlt).symm
              have hpow : 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length := by
                simp only [List.length_cons, pow_succ]; ring
              rw [h2, hpow]
              cases A with
              | nil =>
                simp only [List.head?_nil, List.tail_nil] at hbit0 ⊢
                have hlt2 : b2n (false ^^ s.basis b ^^ s.basis ci) < 2 := by
                  cases s.basis b <;> cases s.basis ci <;> decide
                rw [hmod _ _ _ hlt2]; congr 1; simp only [b2n] at hbit0 ⊢; omega
              | cons a as =>
                simp only [List.head?_cons, List.tail_cons] at hbit0 ⊢
                have hlt2 : b2n (s.basis a ^^ s.basis b ^^ s.basis ci) < 2 := by
                  cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> decide
                rw [hmod _ _ _ hlt2]; congr 1; simp only [b2n] at hbit0 ⊢; omega
        · intro w hw
          simp only [List.mem_append, List.mem_cons, not_or] at hw
          rcases hw with ⟨⟨hwb, hwbs⟩, hwcout⟩
          by_cases hwco : w = co
          · subst hwco; exact hs3_co.trans hco0.symm
          · rw [hs3_out w hwb hwco, hs2_out w (by simp [hwbs, hwcout]), hs1_out w hwb hwco]

/-- Specification for `subGidney` (`notReg B ++ addGidney A B cs cin cout ++ notReg B`). -/
theorem subGidney_spec (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m : List Bool)
    (hcs0 : AllZero cs s.basis)
    (hcout0 : ∀ co, cout = some co → s.basis co = false) :
    let out := run (subGidney A B cs cin cout) m s
    let cinVal := match cin with | some ci => b2n (s.basis ci) | none => 0
    out.phase = s.phase ∧
    (match cout with
     | some co =>
         regValue B out.basis + regValue A s.basis + cinVal =
           regValue B s.basis + 2 ^ B.length * b2n (out.basis co)
     | none =>
         regValue B out.basis =
           (2 ^ B.length + 2 ^ B.length + regValue B s.basis - regValue A s.basis - cinVal) % 2 ^ B.length) ∧
    (∀ w, w ∉ B ++ cout.toList → out.basis w = s.basis w) := by
  dsimp only
  have hBnd : B.Nodup := by
    have hsub : B.Sublist (A ++ B ++ cs ++ cin.toList ++ cout.toList) := by
      simp only [List.append_assoc]
      exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
    exact hsub.nodup hnd
  have hdisj_B : ∀ w ∈ A ++ cs ++ cin.toList ++ cout.toList, w ∉ B := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs ++ cin.toList ++ cout.toList) ++ B)
        (A ++ B ++ cs ++ cin.toList ++ cout.toList) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      have hp := List.perm_append_comm (l₁ := cs ++ cin.toList ++ cout.toList) (l₂ := B)
      simpa only [List.append_assoc] using hp
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  have hm_not : measurementCount (notReg B) = 0 := by
    have h := notReg_counts B; simp [progCounts] at h; exact h.2.1
  have hsplit : run (subGidney A B cs cin cout) m s =
      run (notReg B) (m.drop (measurementCount (addGidney A B cs cin cout)))
        (run (addGidney A B cs cin cout) (m.take (measurementCount (addGidney A B cs cin cout)))
          (run (notReg B) [] s)) := by
    rw [subGidney, List.append_assoc, run_append, hm_not, List.take_zero, List.drop_zero, run_append]
  rw [hsplit]
  set s1 := run (notReg B) [] s
  obtain ⟨hp1, hmem1, hout1⟩ := notReg_spec B hBnd s []
  have hs1_B : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis :=
    notReg_regValue B hBnd s []
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (hdisj_B w (by simp [hw])))
  have hs1_cs0 : AllZero cs s1.basis :=
    fun w hw => (hout1 w (hdisj_B w (by simp [hw]))).trans (hcs0 w hw)
  have hs1_cout0 : ∀ co, cout = some co → s1.basis co = false :=
    fun co hce => (hout1 co (hdisj_B co (by simp [hce]))).trans (hcout0 co hce)
  have hs1_cin : (match cin with | some ci => b2n (s1.basis ci) | none => 0) =
      (match cin with | some ci => b2n (s.basis ci) | none => 0) := by
    cases cin with
    | none => rfl
    | some ci => dsimp only [s1]; rw [hout1 ci (hdisj_B ci (by simp))]
  set m1 := m.take (measurementCount (addGidney A B cs cin cout))
  set m2 := m.drop (measurementCount (addGidney A B cs cin cout))
  set s2 := run (addGidney A B cs cin cout) m1 s1
  obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs cin cout hnd hBne hAB hcs s1 m1 hs1_cs0 hs1_cout0
  obtain ⟨hp3, hmem3, hout3⟩ := notReg_spec B hBnd s2 m2
  have hs3_B : regValue B (run (notReg B) m2 s2).basis = 2 ^ B.length - 1 - regValue B s2.basis :=
    notReg_regValue B hBnd s2 m2
  have hltA : regValue A s.basis < 2 ^ B.length :=
    lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
  have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hltB2 : regValue B s2.basis < 2 ^ B.length := regValue_lt B s2.basis
  have hpos : 1 ≤ 2 ^ B.length := Nat.one_le_pow _ _ (by decide)
  have hcin_le : (match cin with | some ci => b2n (s.basis ci) | none => 0) ≤ 1 := by
    cases cin with | none => simp | some ci => cases hci : s.basis ci <;> simp [b2n, hci]
  refine ⟨hp3.trans (hp2.trans hp1), ?_, ?_⟩
  · cases cout with
    | some co =>
      have hco_eq : (run (notReg B) m2 s2).basis co = s2.basis co :=
        hout3 co (hdisj_B co (by simp))
      cases cin with
      | none =>
        dsimp only at hval2 hcin_le ⊢
        rw [hs1_B, hs1_A] at hval2
        have hval2' : regValue B s2.basis + 2 ^ B.length * b2n (s2.basis co) =
            2 ^ B.length - 1 - regValue B s.basis + regValue A s.basis + 0 := hval2
        rw [hs3_B, hco_eq]
        cases hbc : s2.basis co <;> simp [b2n, hbc] at hval2' ⊢ <;> omega
      | some ci =>
        dsimp only at hval2 hs1_cin hcin_le ⊢
        rw [hs1_B, hs1_A, hs1_cin] at hval2
        have hval2' : regValue B s2.basis + 2 ^ B.length * b2n (s2.basis co) =
            2 ^ B.length - 1 - regValue B s.basis + regValue A s.basis + b2n (s.basis ci) := hval2
        rw [hs3_B, hco_eq]
        cases hbc : s2.basis co <;> simp [b2n, hbc] at hval2' ⊢ <;> omega
    | none =>
      have hsub_mod : ∀ (cV : Nat), cV ≤ 1 →
          regValue B s2.basis = (2 ^ B.length - 1 - regValue B s.basis + regValue A s.basis + cV) % 2 ^ B.length →
          2 ^ B.length - 1 - regValue B s2.basis =
            (2 ^ B.length + 2 ^ B.length + regValue B s.basis - regValue A s.basis - cV) % 2 ^ B.length := by
        intro cV hcV hval2_eq
        set N := 2 ^ B.length
        set aV := regValue A s.basis
        set bV := regValue B s.basis
        by_cases hge : N ≤ (N - 1 - bV) + aV + cV
        · have hmod1 : ((N - 1 - bV) + aV + cV) % N = (N - 1 - bV) + aV + cV - N := by
            have h1 : (N - 1 - bV) + aV + cV = ((N - 1 - bV) + aV + cV - N) + N * 1 := by omega
            nth_rw 1 [h1]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1] at hval2_eq
          have hrhs : (N + N + bV - aV - cV) % N = N + bV - aV - cV := by
            have h1 : N + N + bV - aV - cV = (N + bV - aV - cV) + N * 1 := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hrhs]; omega
        · have hmod1 : ((N - 1 - bV) + aV + cV) % N = (N - 1 - bV) + aV + cV :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod1] at hval2_eq
          have hrhs : (N + N + bV - aV - cV) % N = bV - aV - cV := by
            have h1 : N + N + bV - aV - cV = (bV - aV - cV) + N * 2 := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hrhs]; omega
      cases cin with
      | none =>
        dsimp only at hval2 hcin_le ⊢
        rw [hs1_B, hs1_A] at hval2
        rw [hs3_B]
        exact hsub_mod 0 hcin_le hval2
      | some ci =>
        dsimp only at hval2 hs1_cin hcin_le ⊢
        rw [hs1_B, hs1_A, hs1_cin] at hval2
        rw [hs3_B]
        exact hsub_mod (b2n (s.basis ci)) hcin_le hval2
  · intro w hw
    simp only [List.mem_append, not_or] at hw
    rw [hout3 w hw.1, hout2 w (by simp [hw.1, hw.2]), hout1 w hw.1]

theorem subGidney_wires (A B cs : List Wire) (cin cout : Option Wire) :
    wires (subGidney A B cs cin cout) ⊆
      (A ++ B ++ cs ++ cin.toList ++ cout.toList).toFinset := by
  intro w hw
  simp only [subGidney, wires_append, Finset.mem_union, notReg_wires, List.mem_toFinset] at hw
  rcases hw with (hB | hA) | hB
  · simp [hB]
  · exact addGidney_wires A B cs cin cout hA
  · simp [hB]

theorem subGidney_physical (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup) :
    GatePhysical (subGidney A B cs cin cout) :=
  gatePhysical_append (gatePhysical_append (notReg_physical B) (addGidney_physical A B cs cin cout hnd))
    (notReg_physical B)

theorem subGidney_counts (A B cs : List Wire) (cin cout : Option Wire)
    (hcs : B.length - 1 ≤ cs.length) :
    progCounts (subGidney A B cs cin cout) =
      (⟨0, 0, 2 * B.length⟩ : Counts).add (addGidneyCnt A.length B.length cin.isSome cout.isSome) := by
  simp only [subGidney, progCounts_append, notReg_counts, addGidney_counts A B cs cin cout hcs,
    Counts.add, Counts.mk.injEq]
  omega

/-! ### Out-of-Place Adder (`addOutOfPlace` / `uncomputeAddOop0T`) -/

def addOutOfPlaceLoop : List Wire → List Wire → List Wire → Program
  | a :: as, b :: bs, c :: co :: cs =>
      [.CX c a, .CX c b, .CCX a b co, .CX c co, .CX c a, .CX c b, .CX a c, .CX b c] ++
      addOutOfPlaceLoop as bs (co :: cs)
  | _, _, _ => []

def addOutOfPlace (A B out : List Wire) : Program :=
  match A, B, out with
  | a :: as, b :: bs, o0 :: o1 :: os =>
      [.CCX a b o1, .CX a o0, .CX b o0] ++ addOutOfPlaceLoop as bs (o1 :: os)
  | _, _, _ => []

def uncomputeAddOopLoop0T : List Wire → List Wire → List Wire → Program
  | a :: as, b :: bs, c :: co :: cs =>
      uncomputeAddOopLoop0T as bs (co :: cs) ++
      [.CX a c, .CX b c, .measureX co [] [.CZ a b, .CZ a c, .CZ b c]]
  | _, _, _ => []

def uncomputeAddOop0T (A B out : List Wire) : Program :=
  match A, B, out with
  | a :: as, b :: bs, o0 :: o1 :: os =>
      uncomputeAddOopLoop0T as bs (o1 :: os) ++
      [.CX b o0, .CX a o0, .measureX o1 [] [.CZ a b]]
  | _, _, _ => []

theorem addOutOfPlaceLoop_spec (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hnd : (A ++ B ++ out).Nodup) (s : State) (m : List Bool)
    (hout0 : AllZero out.tail s.basis) :
    let res := run (addOutOfPlaceLoop A B out) m s
    res.phase = s.phase ∧
    regValue out res.basis = regValue A s.basis + regValue B s.basis + b2n (s.basis (out.headD 0)) ∧
    (∀ w, w ∉ out → res.basis w = s.basis w) := by
  induction A generalizing B out s m with
  | nil =>
    cases B with
    | cons _ _ => simp at hAB
    | nil =>
      cases out with
      | nil => simp at hout
      | cons c cs =>
        cases cs with
        | cons _ _ => simp at hout
        | nil => simp [addOutOfPlaceLoop, run]
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hco0 : s.basis co = false := hout0 co List.mem_cons_self
          set step : Program :=
            [.CX c a, .CX c b, .CCX a b co, .CX c co, .CX c a, .CX c b, .CX a c, .CX b c]
          set s1 := run step [] s
          have hs1_c : s1.basis c = (s.basis a ^^ s.basis b ^^ s.basis c) := by
            simp only [s1, step, run, writeBit_self, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_co : s1.basis co = maj (s.basis a) (s.basis b) (s.basis c) := by
            simp only [s1, step, run, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_self, writeBit_ne _ hab, writeBit_ne _ hab.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              hco0, maj]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_out : ∀ w, w ≠ c → w ≠ co → s1.basis w = s.basis w := by
            intro w hwc hwco
            by_cases hwa : w = a
            · subst hwa
              simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_self,
                writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                writeBit_ne _ hac, writeBit_ne _ hac.symm,
                writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
                writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
              cases s.basis w <;> cases s.basis c <;> rfl
            · by_cases hwb : w = b
              · subst hwb
                simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                  writeBit_self, writeBit_ne _ hwa, writeBit_ne _ (Ne.symm hwa),
                  writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                  writeBit_ne _ hac, writeBit_ne _ hac.symm,
                  writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                  writeBit_ne _ haco, writeBit_ne _ haco.symm,
                  writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
                cases s.basis w <;> cases s.basis c <;> rfl
              · simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwb, writeBit_ne _ hwa,
                  writeBit_ne _ hwco]
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup := by
            have hsub : (as ++ bs ++ (co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
              exact ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self c (co :: cs))
            exact hsub.nodup hnd
          have hc_not_next : c ∉ as ++ bs ++ (co :: cs) := by
            have hperm : List.Perm (c :: (as ++ bs ++ (co :: cs)))
                (as ++ bs ++ (c :: co :: cs)) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (c :: co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have hco_not_asbs : co ∉ as ++ bs := by
            have hd := (List.nodup_append.mp hnd_next).2.2
            intro hm; exact hd co hm co List.mem_cons_self rfl
          have hs1_cs0 : AllZero cs s1.basis := by
            intro w hw
            have h1 : w ≠ c := fun he => hc_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ co := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ hw)
          have hrun_eq : run (addOutOfPlaceLoop (a :: as) (b :: bs) (c :: co :: cs)) m s =
              run (addOutOfPlaceLoop as bs (co :: cs)) m s1 := by
            change run (step ++ addOutOfPlaceLoop as bs (co :: cs)) m s = _
            rw [run_append]; rfl
          rw [hrun_eq]
          obtain ⟨hph, hval, hout'⟩ := ih bs (co :: cs) (by simp at hAB; omega)
            (by simp at hout ⊢; omega) hnd_next s1 m hs1_cs0
          have hc_eq : (run (addOutOfPlaceLoop as bs (co :: cs)) m s1).basis c = s1.basis c :=
            hout' c (fun hm => hc_not_next (by simp [hm]))
          have hAs : regValue as s1.basis = regValue as s.basis :=
            regValue_congr as _ _ (fun w hw => hs1_out w (fun he => hc_not_next (by rw [← he]; simp [hw]))
              (fun he => hco_not_asbs (by rw [← he]; simp [hw])))
          have hBs : regValue bs s1.basis = regValue bs s.basis :=
            regValue_congr bs _ _ (fun w hw => hs1_out w (fun he => hc_not_next (by rw [← he]; simp [hw]))
              (fun he => hco_not_asbs (by rw [← he]; simp [hw])))
          refine ⟨hph, ?_, ?_⟩
          · simp only [regValue_cons, List.headD_cons] at hval ⊢
            rw [hc_eq, hs1_c, hval, hAs, hBs, hs1_co]
            have hbit := b2n_xor_maj (s.basis a) (s.basis b) (s.basis c)
            omega
          · intro w hw
            simp only [List.mem_cons, not_or] at hw
            rw [hout' w (by simp [hw.2.1, hw.2.2]), hs1_out w hw.1 hw.2.1]

theorem addOutOfPlaceLoop_cancel (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hnd : (A ++ B ++ out).Nodup) (s : State) (m1 m2 : List Bool)
    (hout0 : AllZero out.tail s.basis) :
    run (uncomputeAddOopLoop0T A B out) m2 (run (addOutOfPlaceLoop A B out) m1 s) = s := by
  induction A generalizing B out s m1 m2 with
  | nil =>
    cases B with
    | cons _ _ => simp at hAB
    | nil =>
      cases out with
      | nil => simp at hout
      | cons c cs =>
        cases cs with
        | cons _ _ => simp at hout
        | nil => rfl
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hco0 : s.basis co = false := hout0 co List.mem_cons_self
          set step : Program :=
            [.CX c a, .CX c b, .CCX a b co, .CX c co, .CX c a, .CX c b, .CX a c, .CX b c]
          set invStep : Program :=
            [.CX a c, .CX b c, .measureX co [] [.CZ a b, .CZ a c, .CZ b c]]
          set s1 := run step [] s
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup := by
            have hsub : (as ++ bs ++ (co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self c (co :: cs))
            exact hsub.nodup hnd
          have hc_not_next : c ∉ as ++ bs ++ (co :: cs) := by
            have hperm : List.Perm (c :: (as ++ bs ++ (co :: cs)))
                (as ++ bs ++ (c :: co :: cs)) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (c :: co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have hs1_out : ∀ w, w ≠ c → w ≠ co → s1.basis w = s.basis w := by
            intro w hwc hwco
            by_cases hwa : w = a
            · subst hwa
              simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_self,
                writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                writeBit_ne _ hac, writeBit_ne _ hac.symm,
                writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
                writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
              cases s.basis w <;> cases s.basis c <;> rfl
            · by_cases hwb : w = b
              · subst hwb
                simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                  writeBit_self, writeBit_ne _ hwa, writeBit_ne _ (Ne.symm hwa),
                  writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                  writeBit_ne _ hac, writeBit_ne _ hac.symm,
                  writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                  writeBit_ne _ haco, writeBit_ne _ haco.symm,
                  writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
                cases s.basis w <;> cases s.basis c <;> rfl
              · simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwb, writeBit_ne _ hwa,
                  writeBit_ne _ hwco]
          have hs1_cs0 : AllZero cs s1.basis := by
            intro w hw
            have h1 : w ≠ c := fun he => hc_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ co := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ hw)
          have hfwd : run (addOutOfPlaceLoop (a :: as) (b :: bs) (c :: co :: cs)) m1 s =
              run (addOutOfPlaceLoop as bs (co :: cs)) m1 s1 := by
            change run (step ++ addOutOfPlaceLoop as bs (co :: cs)) m1 s = _
            rw [run_append]; rfl
          change run (uncomputeAddOopLoop0T as bs (co :: cs) ++ invStep) m2 _ = s
          rw [hfwd, run_append,
            ih bs (co :: cs) (by simp at hAB; omega) (by simp at hout ⊢; omega) hnd_next s1 m1 _ hs1_cs0]
          -- Now prove `run invStep m2' s1 = s`!
          have hs1_ph : s1.phase = s.phase := rfl
          have hs1_c : s1.basis c = (s.basis a ^^ s.basis b ^^ s.basis c) := by
            simp only [s1, step, run, writeBit_self, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_co : s1.basis co = maj (s.basis a) (s.basis b) (s.basis c) := by
            simp only [s1, step, run, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_self, writeBit_ne _ hab, writeBit_ne _ hab.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              hco0, maj]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_a : s1.basis a = s.basis a := hs1_out a hac haco
          have hs1_b : s1.basis b = s.basis b := hs1_out b hbc hbco
          apply state_ext
          · simp only [invStep, run, measureAndCorrect, correct]
            cases hm : (m2.drop (measurementCount (uncomputeAddOopLoop0T as bs (co :: cs)))).headD false
            · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hs1_ph]
            · simp only [↓reduceIte, correct, hs1_ph, writeBit_ne _ haco, writeBit_ne _ hbco,
                writeBit_ne _ hcco, writeBit_ne _ hcco.symm, writeBit_self, writeBit_ne _ hac,
                writeBit_ne _ hbc, hs1_a, hs1_b, hs1_c, hs1_co, maj]
              cases s.phase <;> cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          · intro w
            simp only [invStep, run, measureAndCorrect, correct_basis]
            by_cases hwco : w = co
            · subst hwco; simp [hco0]
            · by_cases hwc : w = c
              · subst hwc
                simp only [writeBit_ne _ hwco, writeBit_self, writeBit_ne _ hbc, hs1_a, hs1_b, hs1_c]
                cases s.basis a <;> cases s.basis b <;> cases s.basis w <;> rfl
              · simp only [writeBit_ne _ hwco, writeBit_ne _ hwc]; exact hs1_out w hwc hwco

theorem addOutOfPlace_spec (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hAne : A ≠ []) (hnd : (A ++ B ++ out).Nodup) (s : State) (m : List Bool)
    (hout0 : AllZero out s.basis) :
    let res := run (addOutOfPlace A B out) m s
    res.phase = s.phase ∧
    regValue out res.basis = regValue A s.basis + regValue B s.basis ∧
    (∀ w, w ∉ out → res.basis w = s.basis w) := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have ho0_0 : s.basis o0 = false := hout0 o0 List.mem_cons_self
          have ho1_0 : s.basis o1 = false := hout0 o1 (List.mem_cons_of_mem _ List.mem_cons_self)
          set step0 : Program := [.CCX a b o1, .CX a o0, .CX b o0]
          set s1 := run step0 [] s
          have hs1_o0 : s1.basis o0 = (s.basis a ^^ s.basis b) := by
            simp only [s1, step0, run, writeBit_self, writeBit_ne _ hbo0, writeBit_ne _ hao0,
              writeBit_ne _ ho0o1, writeBit_ne _ hao1, writeBit_ne _ hbo1, ho0_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_o1 : s1.basis o1 = (s.basis a && s.basis b) := by
            simp only [s1, step0, run, writeBit_ne _ ho0o1.symm, writeBit_self, ho1_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_out : ∀ w, w ≠ o0 → w ≠ o1 → s1.basis w = s.basis w := by
            intro w h1 h2; simp [s1, step0, run, writeBit_ne _ h1, writeBit_ne _ h2]
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup := by
            have hsub : (as ++ bs ++ (o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self o0 (o1 :: os'))
            exact hsub.nodup hnd
          have ho0_not_next : o0 ∉ as ++ bs ++ (o1 :: os') := by
            have hperm : List.Perm (o0 :: (as ++ bs ++ (o1 :: os')))
                (as ++ bs ++ (o0 :: o1 :: os')) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (o0 :: o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have ho1_not_asbs : o1 ∉ as ++ bs := by
            have hd := (List.nodup_append.mp hnd_next).2.2
            intro hm; exact hd o1 hm o1 List.mem_cons_self rfl
          have hs1_os'0 : AllZero os' s1.basis := by
            intro w hw
            have h1 : w ≠ o0 := fun he => ho0_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ o1 := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          have hrun_eq : run (addOutOfPlace (a :: as) (b :: bs) (o0 :: o1 :: os')) m s =
              run (addOutOfPlaceLoop as bs (o1 :: os')) m s1 := by
            change run (step0 ++ addOutOfPlaceLoop as bs (o1 :: os')) m s = _
            rw [run_append]; rfl
          rw [hrun_eq]
          obtain ⟨hph, hval, hout'⟩ := addOutOfPlaceLoop_spec as bs (o1 :: os')
            (by simp at hAB; omega) (by simp at hout ⊢; omega) hnd_next s1 m hs1_os'0
          have ho0_eq : (run (addOutOfPlaceLoop as bs (o1 :: os')) m s1).basis o0 = s1.basis o0 :=
            hout' o0 (fun hm => ho0_not_next (by simp [hm]))
          have hAs : regValue as s1.basis = regValue as s.basis :=
            regValue_congr as _ _ (fun w hw => hs1_out w (fun he => ho0_not_next (by rw [← he]; simp [hw]))
              (fun he => ho1_not_asbs (by rw [← he]; simp [hw])))
          have hBs : regValue bs s1.basis = regValue bs s.basis :=
            regValue_congr bs _ _ (fun w hw => hs1_out w (fun he => ho0_not_next (by rw [← he]; simp [hw]))
              (fun he => ho1_not_asbs (by rw [← he]; simp [hw])))
          refine ⟨hph, ?_, ?_⟩
          · simp only [regValue_cons, List.headD_cons] at hval ⊢
            rw [ho0_eq, hs1_o0, hval, hAs, hBs, hs1_o1]
            cases s.basis a <;> cases s.basis b <;> simp [b2n] <;> omega
          · intro w hw
            simp only [List.mem_cons, not_or] at hw
            rw [hout' w (by simp [hw.2.1, hw.2.2]), hs1_out w hw.1 hw.2.1]

theorem addOutOfPlace_cancel (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hAne : A ≠ []) (hnd : (A ++ B ++ out).Nodup) (s : State) (m1 m2 : List Bool)
    (hout0 : AllZero out s.basis) :
    run (uncomputeAddOop0T A B out) m2 (run (addOutOfPlace A B out) m1 s) = s := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have ho0_0 : s.basis o0 = false := hout0 o0 List.mem_cons_self
          have ho1_0 : s.basis o1 = false := hout0 o1 (List.mem_cons_of_mem _ List.mem_cons_self)
          set step0 : Program := [.CCX a b o1, .CX a o0, .CX b o0]
          set inv0 : Program := [.CX b o0, .CX a o0, .measureX o1 [] [.CZ a b]]
          set s1 := run step0 [] s
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup := by
            have hsub : (as ++ bs ++ (o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self o0 (o1 :: os'))
            exact hsub.nodup hnd
          have ho0_not_next : o0 ∉ as ++ bs ++ (o1 :: os') := by
            have hperm : List.Perm (o0 :: (as ++ bs ++ (o1 :: os')))
                (as ++ bs ++ (o0 :: o1 :: os')) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (o0 :: o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have hs1_out : ∀ w, w ≠ o0 → w ≠ o1 → s1.basis w = s.basis w := by
            intro w h1 h2; simp [s1, step0, run, writeBit_ne _ h1, writeBit_ne _ h2]
          have hs1_os'0 : AllZero os' s1.basis := by
            intro w hw
            have h1 : w ≠ o0 := fun he => ho0_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ o1 := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          have hfwd : run (addOutOfPlace (a :: as) (b :: bs) (o0 :: o1 :: os')) m1 s =
              run (addOutOfPlaceLoop as bs (o1 :: os')) m1 s1 := by
            change run (step0 ++ addOutOfPlaceLoop as bs (o1 :: os')) m1 s = _
            rw [run_append]; rfl
          change run (uncomputeAddOopLoop0T as bs (o1 :: os') ++ inv0) m2 _ = s
          rw [hfwd, run_append,
            addOutOfPlaceLoop_cancel as bs (o1 :: os') (by simp at hAB; omega)
              (by simp at hout ⊢; omega) hnd_next s1 m1 _ hs1_os'0]
          have hs1_ph : s1.phase = s.phase := rfl
          have hs1_o0 : s1.basis o0 = (s.basis a ^^ s.basis b) := by
            simp only [s1, step0, run, writeBit_self, writeBit_ne _ hbo0, writeBit_ne _ hao0,
              writeBit_ne _ ho0o1, writeBit_ne _ hao1, writeBit_ne _ hbo1, ho0_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_o1 : s1.basis o1 = (s.basis a && s.basis b) := by
            simp only [s1, step0, run, writeBit_ne _ ho0o1.symm, writeBit_self, ho1_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_a : s1.basis a = s.basis a := hs1_out a hao0 hao1
          have hs1_b : s1.basis b = s.basis b := hs1_out b hbo0 hbo1
          apply state_ext
          · simp only [inv0, run, measureAndCorrect, correct]
            cases hm : (m2.drop (measurementCount (uncomputeAddOopLoop0T as bs (o1 :: os')))).headD false
            · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hs1_ph]
            · simp only [↓reduceIte, correct, hs1_ph, writeBit_ne _ hao1, writeBit_ne _ hbo1,
                writeBit_ne _ hao0, writeBit_ne _ hbo0, writeBit_ne _ ho0o1.symm,
                hs1_a, hs1_b, hs1_o1]
              cases s.phase <;> cases s.basis a <;> cases s.basis b <;> rfl
          · intro w
            simp only [inv0, run, measureAndCorrect, correct_basis]
            by_cases hw1 : w = o1
            · subst hw1; simp [ho1_0]
            · by_cases hw0 : w = o0
              · subst hw0
                simp only [writeBit_ne _ hw1, writeBit_self, writeBit_ne _ hao0,
                  writeBit_ne _ hbo0, hs1_a, hs1_b, hs1_o0, ho0_0]
                cases s.basis a <;> cases s.basis b <;> rfl
              · simp only [writeBit_ne _ hw1, writeBit_ne _ hw0]; exact hs1_out w hw0 hw1

theorem addOutOfPlaceLoop_wires (A B out : List Wire) :
    wires (addOutOfPlaceLoop A B out) ⊆ (A ++ B ++ out).toFinset := by
  induction A generalizing B out with
  | nil => simp [addOutOfPlaceLoop, wires]
  | cons a as ih =>
    cases B with
    | nil => simp [addOutOfPlaceLoop, wires]
    | cons b bs =>
      cases out with
      | nil => simp [addOutOfPlaceLoop, wires]
      | cons c os =>
        cases os with
        | nil => simp [addOutOfPlaceLoop, wires]
        | cons co cs =>
          intro w hw
          simp only [addOutOfPlaceLoop, wires_append, Finset.mem_union] at hw
          rcases hw with h1 | h2
          · simp [wires, Instr.wires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto
          · have hm := ih bs (co :: cs) h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto

theorem uncomputeAddOopLoop0T_wires (A B out : List Wire) :
    wires (uncomputeAddOopLoop0T A B out) ⊆ (A ++ B ++ out).toFinset := by
  induction A generalizing B out with
  | nil => simp [uncomputeAddOopLoop0T, wires]
  | cons a as ih =>
    cases B with
    | nil => simp [uncomputeAddOopLoop0T, wires]
    | cons b bs =>
      cases out with
      | nil => simp [uncomputeAddOopLoop0T, wires]
      | cons c os =>
        cases os with
        | nil => simp [uncomputeAddOopLoop0T, wires]
        | cons co cs =>
          intro w hw
          simp only [uncomputeAddOopLoop0T, wires_append, Finset.mem_union] at hw
          rcases hw with h2 | h1
          · have hm := ih bs (co :: cs) h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto
          · simp [wires, Instr.wires, correctionWires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto

theorem addOutOfPlace_wires (A B out : List Wire) :
    wires (addOutOfPlace A B out) ⊆ (A ++ B ++ out).toFinset := by
  cases A with
  | nil => simp [addOutOfPlace, wires]
  | cons a as =>
    cases B with
    | nil => simp [addOutOfPlace, wires]
    | cons b bs =>
      cases out with
      | nil => simp [addOutOfPlace, wires]
      | cons o0 os =>
        cases os with
        | nil => simp [addOutOfPlace, wires]
        | cons o1 os' =>
          intro w hw
          simp only [addOutOfPlace, wires_append, Finset.mem_union] at hw
          rcases hw with h1 | h2
          · simp [wires, Instr.wires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto
          · have hm := addOutOfPlaceLoop_wires as bs (o1 :: os') h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto

theorem uncomputeAddOop0T_wires (A B out : List Wire) :
    wires (uncomputeAddOop0T A B out) ⊆ (A ++ B ++ out).toFinset := by
  cases A with
  | nil => simp [uncomputeAddOop0T, wires]
  | cons a as =>
    cases B with
    | nil => simp [uncomputeAddOop0T, wires]
    | cons b bs =>
      cases out with
      | nil => simp [uncomputeAddOop0T, wires]
      | cons o0 os =>
        cases os with
        | nil => simp [uncomputeAddOop0T, wires]
        | cons o1 os' =>
          intro w hw
          simp only [uncomputeAddOop0T, wires_append, Finset.mem_union] at hw
          rcases hw with h2 | h1
          · have hm := uncomputeAddOopLoop0T_wires as bs (o1 :: os') h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto
          · simp [wires, Instr.wires, correctionWires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto

theorem addOutOfPlaceLoop_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (addOutOfPlaceLoop A B out) := by
  induction A generalizing B out with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons c os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self c (co :: cs))).nodup hnd
          simp only [addOutOfPlaceLoop]
          apply gatePhysical_append _ (ih bs (co :: cs) hnd_next)
          exact gatePhysical_cons hac.symm (gatePhysical_cons hbc.symm
            (gatePhysical_cons ⟨hab, haco, hbco⟩ (gatePhysical_cons hcco
              (gatePhysical_cons hac.symm (gatePhysical_cons hbc.symm
                (gatePhysical_cons hac (gatePhysical_cons hbc gatePhysical_nil)))))))

theorem uncomputeAddOopLoop0T_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (uncomputeAddOopLoop0T A B out) := by
  induction A generalizing B out with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons c os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self c (co :: cs))).nodup hnd
          simp only [uncomputeAddOopLoop0T]
          apply gatePhysical_append (ih bs (co :: cs) hnd_next)
          exact gatePhysical_cons hac (gatePhysical_cons hbc
            (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact hab
              · exact hac
              · exact hbc)⟩ gatePhysical_nil))

theorem addOutOfPlace_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (addOutOfPlace A B out) := by
  cases A with
  | nil => exact gatePhysical_nil
  | cons a as =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons o0 os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self o0 (o1 :: os'))).nodup hnd
          simp only [addOutOfPlace]
          exact gatePhysical_append
            (gatePhysical_cons ⟨hab, hao1, hbo1⟩ (gatePhysical_cons hao0 (gatePhysical_cons hbo0 gatePhysical_nil)))
            (addOutOfPlaceLoop_physical as bs (o1 :: os') hnd_next)

theorem uncomputeAddOop0T_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (uncomputeAddOop0T A B out) := by
  cases A with
  | nil => exact gatePhysical_nil
  | cons a as =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons o0 os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self o0 (o1 :: os'))).nodup hnd
          simp only [uncomputeAddOop0T]
          exact gatePhysical_append (uncomputeAddOopLoop0T_physical as bs (o1 :: os') hnd_next)
            (gatePhysical_cons hbo0 (gatePhysical_cons hao0
              (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
                simp only [List.mem_singleton] at hx; subst hx; exact hab)⟩ gatePhysical_nil)))

theorem addOutOfPlaceLoop_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) :
    progCounts (addOutOfPlaceLoop A B out) = ⟨A.length, 0, 8 * A.length⟩ := by
  induction A generalizing B out with
  | nil => cases B <;> cases out <;> simp [addOutOfPlaceLoop, progCounts, toffoliCount,
      measurementCount, OptChallenge.gateSlots] at hAB hout ⊢
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have h := ih bs (co :: cs) (by simp at hAB; omega) (by simp at hout ⊢; omega)
          have hstep : progCounts [.CX c a, .CX c b, .CCX a b co, .CX c co,
              .CX c a, .CX c b, .CX a c, .CX b c] = ⟨1, 0, 8⟩ := rfl
          rw [addOutOfPlaceLoop, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1 <;> omega

theorem uncomputeAddOopLoop0T_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) :
    progCounts (uncomputeAddOopLoop0T A B out) = ⟨0, A.length, 6 * A.length⟩ := by
  induction A generalizing B out with
  | nil => cases B <;> cases out <;> simp [uncomputeAddOopLoop0T, progCounts, toffoliCount,
      measurementCount, OptChallenge.gateSlots] at hAB hout ⊢
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have h := ih bs (co :: cs) (by simp at hAB; omega) (by simp at hout ⊢; omega)
          have hstep : progCounts [.CX a c, .CX b c, .measureX co [] [.CZ a b, .CZ a c, .CZ b c]] =
              ⟨0, 1, 6⟩ := rfl
          rw [uncomputeAddOopLoop0T, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1

theorem addOutOfPlace_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) (hAne : A ≠ []) :
    progCounts (addOutOfPlace A B out) = ⟨A.length, 0, 8 * A.length - 5⟩ := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have h := addOutOfPlaceLoop_counts as bs (o1 :: os') (by simp at hAB; omega)
            (by simp at hout ⊢; omega)
          have hstep : progCounts [.CCX a b o1, .CX a o0, .CX b o0] = ⟨1, 0, 3⟩ := rfl
          rw [addOutOfPlace, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1 <;> omega

theorem uncomputeAddOop0T_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) (hAne : A ≠ []) :
    progCounts (uncomputeAddOop0T A B out) = ⟨0, A.length, 6 * A.length - 2⟩ := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have h := uncomputeAddOopLoop0T_counts as bs (o1 :: os') (by simp at hAB; omega)
            (by simp at hout ⊢; omega)
          have hstep : progCounts [.CX b o0, .CX a o0, .measureX o1 [] [.CZ a b]] = ⟨0, 1, 4⟩ := rfl
          rw [uncomputeAddOop0T, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1

/-! ## Section 3: Held-Carry Row Adder (`addGidneyKeep`/`subGidneyKept0T`) & `0-T` Row 1 (`sqRow1Inv0T`) -/

def faStep (a b ci co : Wire) : Program :=
  [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b]

def faStepInv0T (a b ci co : Wire) : Program :=
  [.CX a b, .CX ci b, .measureX co [] [.CZ a b, .CZ a ci, .CZ b ci]]

def addGidneyKeep : List Wire → List Wire → List Wire → Wire → Wire → Program
  | [a], [b], _, ci, co => faStep a b ci co
  | a :: a' :: as, b :: b' :: bs, c :: cs, ci, co =>
      faStep a b ci c ++ addGidneyKeep (a' :: as) (b' :: bs) cs c co
  | _, _, _, _, _ => []

def subGidneyKept0T : List Wire → List Wire → List Wire → Wire → Wire → Program
  | [a], [b], _, ci, co => faStepInv0T a b ci co
  | a :: a' :: as, b :: b' :: bs, c :: cs, ci, co =>
      subGidneyKept0T (a' :: as) (b' :: bs) cs c co ++ faStepInv0T a b ci c
  | _, _, _, _, _ => []

theorem faStep_spec (a b ci co : Wire) (hnd : [a, b, ci, co].Nodup)
    (s : State) (hco0 : s.basis co = false) :
    let s1 := run (faStep a b ci co) [] s
    s1.phase = s.phase ∧
    s1.basis b = (s.basis a ^^ s.basis b ^^ s.basis ci) ∧
    s1.basis co = maj (s.basis a) (s.basis b) (s.basis ci) ∧
    (∀ w, w ≠ b → w ≠ co → s1.basis w = s.basis w) := by
  obtain ⟨⟨hab, haci, haco⟩, ⟨hbci, hbco⟩, hcico⟩ := nodup4 hnd
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [faStep, run, writeBit_self, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
      writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
      writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
      writeBit_ne _ hcico, writeBit_ne _ hcico.symm]
    cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · simp only [faStep, run, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
      writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_self,
      writeBit_ne _ hcico, writeBit_ne _ hcico.symm, writeBit_ne _ hab, writeBit_ne _ hab.symm,
      writeBit_ne _ haci, writeBit_ne _ haci.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
      hco0, maj]
    cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · intro w hwb hwco
    by_cases hwa : w = a
    · subst hwa
      simp only [faStep, run, writeBit_ne _ hwb, writeBit_ne _ hwb.symm, writeBit_self,
        writeBit_ne _ hwco, writeBit_ne _ hwco.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
        writeBit_ne _ hbci, writeBit_ne _ hbci.symm, writeBit_ne _ hcico, writeBit_ne _ hcico.symm]
      cases s.basis w <;> cases s.basis ci <;> rfl
    · simp only [faStep, run, writeBit_ne _ hwb, writeBit_ne _ hwa, writeBit_ne _ hwco]

theorem faStep_cancel (a b ci co : Wire) (hnd : [a, b, ci, co].Nodup)
    (s : State) (hco0 : s.basis co = false) (m2 : List Bool) :
    run (faStepInv0T a b ci co) m2 (run (faStep a b ci co) [] s) = s := by
  obtain ⟨hph, hb1, hco1, hout1⟩ := faStep_spec a b ci co hnd s hco0
  obtain ⟨⟨hab, haci, haco⟩, ⟨hbci, hbco⟩, hcico⟩ := nodup4 hnd
  set s1 := run (faStep a b ci co) [] s
  have ha1 : s1.basis a = s.basis a := hout1 a hab haco
  have hci1 : s1.basis ci = s.basis ci := hout1 ci hbci.symm hcico
  apply state_ext
  · simp only [faStepInv0T, run, measureAndCorrect, correct]
    cases hm : m2.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hph]
    · simp only [↓reduceIte, correct, hph, writeBit_ne _ haco, writeBit_ne _ haco.symm,
        writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hcico, writeBit_ne _ hcico.symm,
        writeBit_self, writeBit_ne _ hab, writeBit_ne _ haci,
        writeBit_ne _ hbci, writeBit_ne _ hbci.symm, ha1, hb1, hci1, hco1, maj]
      cases s.phase <;> cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · intro w
    simp only [faStepInv0T, run, measureAndCorrect, correct_basis]
    by_cases hwco : w = co
    · subst hwco; simp [hco0]
    · by_cases hwb : w = b
      · subst hwb
        simp only [writeBit_ne _ hwco, writeBit_self, writeBit_ne _ hbci, writeBit_ne _ hbci.symm, ha1, hb1, hci1]
        cases s.basis a <;> cases s.basis w <;> cases s.basis ci <;> rfl
      · simp only [writeBit_ne _ hwco, writeBit_ne _ hwb]; exact hout1 w hwb hwco

theorem addGidneyKeep_spec (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup)
    (s : State) (m : List Bool)
    (hcs0 : AllZero cs s.basis) (hco0 : s.basis co = false) :
    let out := run (addGidneyKeep A B cs ci co) m s
    out.phase = s.phase ∧
    regValue B out.basis + 2 ^ B.length * b2n (out.basis co) =
      regValue B s.basis + regValue A s.basis + b2n (s.basis ci) ∧
    (∀ w, w ∉ B ++ cs ++ [co] → out.basis w = s.basis w) := by
  induction A generalizing B cs ci s m with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil =>
          have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hcs)
          subst hcs_nil
          have h4 : [a, b, ci, co].Nodup := by simpa using hnd
          obtain ⟨hph, hb1, hco1, hout1⟩ := faStep_spec a b ci co h4 s hco0
          have hrun : run (addGidneyKeep [a] [b] [] ci co) m s = run (faStep a b ci co) [] s := rfl
          rw [hrun]
          refine ⟨hph, ?_, ?_⟩
          · simp only [regValue_cons, regValue_nil, List.length_singleton, pow_one,
              Nat.mul_zero, Nat.add_zero, hb1, hco1]
            have hbit := b2n_xor_maj (s.basis a) (s.basis b) (s.basis ci)
            omega
          · intro w hw
            simp only [List.append_nil, List.mem_append, List.mem_singleton, not_or] at hw
            exact hout1 w hw.1 hw.2
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                exact (((List.sublist_cons_self a (a' :: as')).append
                  (List.sublist_cons_self b (b' :: bs'))).append
                  (List.Sublist.refl (c :: cs'))).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            have hb_not_next : b ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co] := by
              have hperm : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                  ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                have h1 : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                    ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co]) := by
                  simpa only [List.append_assoc] using
                    (List.perm_middle (a := b) (l₁ := a' :: as') (l₂ := (b' :: bs') ++ cs' ++ [c, co])).symm
                have h2 : List.Perm ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co])
                    ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                  simp only [List.append_assoc]
                  refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b :: b' :: bs') ?_)
                  simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
                exact h1.trans h2
              have hsub : ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.Sublist.refl _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc_not_rest : c ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [co] := by
              have hperm : List.Perm (c :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [co]))
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simpa only [List.append_assoc] using
                  (List.perm_middle (a := c) (l₁ := (a' :: as') ++ (b' :: bs')) (l₂ := cs' ++ [co])).symm
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc0 : s.basis c = false := hcs0 c List.mem_cons_self
            obtain ⟨hph1, hb1, hc1, hout1⟩ := faStep_spec a b ci c h4 s hc0
            set s1 := run (faStep a b ci c) [] s
            have hrun_eq : run (addGidneyKeep (a :: a' :: as') (b :: b' :: bs') (c :: cs') ci co) m s =
                run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s1 := by
              change run (faStep a b ci c ++ addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s = _
              rw [run_append]; rfl
            rw [hrun_eq]
            have hs1_cs'0 : AllZero cs' s1.basis := by
              intro w hw
              rw [hout1 w (fun he => hb_not_next (by rw [← he]; simp [hw]))
                (fun he => hc_not_rest (by rw [← he]; simp [hw]))]
              exact hcs0 w (List.mem_cons_of_mem _ hw)
            have hs1_co0 : s1.basis co = false := by
              rw [hout1 co (fun he => hb_not_next (by rw [← he]; simp))
                (fun he => hc_not_rest (by rw [← he]; simp))]
              exact hco0
            obtain ⟨hph2, hval2, hout2⟩ := ih (b' :: bs') cs' c
              (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _) (by simp at hcs ⊢; omega) hnd_next
              s1 m hs1_cs'0 hs1_co0
            have hb_eq : (run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s1).basis b = s1.basis b :=
              hout2 b (fun hm => hb_not_next (by simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hm ⊢; tauto))
            have hAs : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis :=
              regValue_congr (a' :: as') _ _ (fun w hw => hout1 w
                (fun he => hb_not_next (by rw [← he]; simp only [List.mem_append]; tauto))
                (fun he => hc_not_rest (by rw [← he]; simp only [List.mem_append]; tauto)))
            have hBs : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis :=
              regValue_congr (b' :: bs') _ _ (fun w hw => hout1 w
                (fun he => hb_not_next (by rw [← he]; simp only [List.mem_append]; tauto))
                (fun he => hc_not_rest (by rw [← he]; simp only [List.mem_append]; tauto)))
            refine ⟨hph2.trans hph1, ?_, ?_⟩
            · rw [hAs, hBs, hc1] at hval2
              set out2 := run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s1
              change b2n (out2.basis b) + 2 * regValue (b' :: bs') out2.basis +
                  2 ^ (b :: b' :: bs').length * b2n (out2.basis co) =
                (b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) +
                  (b2n (s.basis a) + 2 * regValue (a' :: as') s.basis) + b2n (s.basis ci)
              rw [hb_eq, hb1]
              have hpow : 2 ^ (b :: b' :: bs').length * b2n (out2.basis co) =
                  2 * (2 ^ (b' :: bs').length * b2n (out2.basis co)) := by
                simp only [List.length_cons, pow_succ]; ring
              rw [hpow]
              have hbit := b2n_xor_maj (s.basis a) (s.basis b) (s.basis ci)
              omega
            · intro w hw
              simp only [List.mem_append, List.mem_cons, List.mem_singleton, not_or] at hw
              rcases hw with ⟨⟨⟨hwb, hwbs⟩, ⟨hwc, hwcs⟩⟩, hwco⟩
              rw [hout2 w (by simp [hwbs, hwcs, hwco]), hout1 w hwb hwc]

theorem addGidneyKeep_cancel (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hcs0 : AllZero cs s.basis) (hco0 : s.basis co = false) :
    run (subGidneyKept0T A B cs ci co) m2 (run (addGidneyKeep A B cs ci co) m1 s) = s := by
  induction A generalizing B cs ci s m1 m2 with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil =>
          have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hcs)
          subst hcs_nil
          exact faStep_cancel a b ci co (by simpa using hnd) s hco0 m2
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            have hb_not_next : b ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co] := by
              have hperm : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                  ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                have h1 : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                    ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co]) := by
                  simpa only [List.append_assoc] using
                    (List.perm_middle (a := b) (l₁ := a' :: as') (l₂ := (b' :: bs') ++ cs' ++ [c, co])).symm
                have h2 : List.Perm ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co])
                    ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                  simp only [List.append_assoc]
                  refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b :: b' :: bs') ?_)
                  simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
                exact h1.trans h2
              have hsub : ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.Sublist.refl _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc_not_rest : c ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [co] := by
              have hperm : List.Perm (c :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [co]))
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simpa only [List.append_assoc] using
                  (List.perm_middle (a := c) (l₁ := (a' :: as') ++ (b' :: bs')) (l₂ := cs' ++ [co])).symm
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc0 : s.basis c = false := hcs0 c List.mem_cons_self
            obtain ⟨_, _, _, hout1⟩ := faStep_spec a b ci c h4 s hc0
            set s1 := run (faStep a b ci c) [] s
            have hs1_cs'0 : AllZero cs' s1.basis := by
              intro w hw
              rw [hout1 w (fun he => hb_not_next (by rw [← he]; simp [hw]))
                (fun he => hc_not_rest (by rw [← he]; simp [hw]))]
              exact hcs0 w (List.mem_cons_of_mem _ hw)
            have hs1_co0 : s1.basis co = false := by
              rw [hout1 co (fun he => hb_not_next (by rw [← he]; simp))
                (fun he => hc_not_rest (by rw [← he]; simp))]
              exact hco0
            have hfwd : run (addGidneyKeep (a :: a' :: as') (b :: b' :: bs') (c :: cs') ci co) m1 s =
                run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m1 s1 := by
              change run (faStep a b ci c ++ addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m1 s = _
              rw [run_append]; rfl
            change run (subGidneyKept0T (a' :: as') (b' :: bs') cs' c co ++ faStepInv0T a b ci c) m2 _ = s
            rw [hfwd, run_append,
              ih (b' :: bs') cs' c (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _)
                (by simp at hcs ⊢; omega) hnd_next s1 m1 _ hs1_cs'0 hs1_co0]
            exact faStep_cancel a b ci c h4 s hc0 _

theorem addGidneyKeep_wires (A B cs : List Wire) (ci co : Wire) :
    wires (addGidneyKeep A B cs ci co) ⊆ (A ++ B ++ cs ++ [ci, co]).toFinset := by
  induction A generalizing B cs ci with
  | nil => simp [addGidneyKeep, wires]
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp [addGidneyKeep, wires]
      | cons b bs =>
        cases bs with
        | cons _ _ => simp [addGidneyKeep, wires]
        | nil =>
          intro w hw
          simp [addGidneyKeep, faStep, wires, Instr.wires] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> tauto
    | cons a' as' =>
      cases B with
      | nil => simp [addGidneyKeep, wires]
      | cons b bs =>
        cases bs with
        | nil => simp [addGidneyKeep, wires]
        | cons b' bs' =>
          cases cs with
          | nil => simp [addGidneyKeep, wires]
          | cons c cs' =>
            intro w hw
            simp only [addGidneyKeep, wires_append, Finset.mem_union] at hw
            rcases hw with h1 | h2
            · simp [faStep, wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton]
              rcases h1 with rfl | rfl | rfl | rfl <;> tauto
            · have hm := ih (b' :: bs') cs' c h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton] at hm ⊢
              tauto

theorem subGidneyKept0T_wires (A B cs : List Wire) (ci co : Wire) :
    wires (subGidneyKept0T A B cs ci co) ⊆ (A ++ B ++ cs ++ [ci, co]).toFinset := by
  induction A generalizing B cs ci with
  | nil => simp [subGidneyKept0T, wires]
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp [subGidneyKept0T, wires]
      | cons b bs =>
        cases bs with
        | cons _ _ => simp [subGidneyKept0T, wires]
        | nil =>
          intro w hw
          simp [subGidneyKept0T, faStepInv0T, wires, Instr.wires, correctionWires] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> tauto
    | cons a' as' =>
      cases B with
      | nil => simp [subGidneyKept0T, wires]
      | cons b bs =>
        cases bs with
        | nil => simp [subGidneyKept0T, wires]
        | cons b' bs' =>
          cases cs with
          | nil => simp [subGidneyKept0T, wires]
          | cons c cs' =>
            intro w hw
            simp only [subGidneyKept0T, wires_append, Finset.mem_union] at hw
            rcases hw with h2 | h1
            · have hm := ih (b' :: bs') cs' c h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton] at hm ⊢
              tauto
            · simp [faStepInv0T, wires, Instr.wires, correctionWires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton]
              rcases h1 with rfl | rfl | rfl | rfl <;> tauto

theorem addGidneyKeep_physical (A B cs : List Wire) (ci co : Wire)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup) :
    GatePhysical (addGidneyKeep A B cs ci co) := by
  induction A generalizing B cs ci with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | cons _ _ => exact gatePhysical_nil
        | nil =>
          have h4 : [a, b, ci, co].Nodup := by
            have hsub : [a, b, ci, co].Sublist ([a] ++ [b] ++ cs ++ [ci, co]) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
            exact hsub.nodup hnd
          obtain ⟨⟨hab, haci, haco⟩, ⟨hbci, hbco⟩, hcico⟩ := nodup4 h4
          exact gatePhysical_cons haci.symm (gatePhysical_cons hbci.symm
            (gatePhysical_cons ⟨hab, haco, hbco⟩ (gatePhysical_cons hcico
              (gatePhysical_cons haci.symm (gatePhysical_cons hab gatePhysical_nil)))))
    | cons a' as' =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | nil => exact gatePhysical_nil
        | cons b' bs' =>
          cases cs with
          | nil => exact gatePhysical_nil
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            obtain ⟨⟨hab, haci, hac⟩, ⟨hbci, hbc⟩, hcic⟩ := nodup4 h4
            exact gatePhysical_append
              (gatePhysical_cons haci.symm (gatePhysical_cons hbci.symm
                (gatePhysical_cons ⟨hab, hac, hbc⟩ (gatePhysical_cons hcic
                  (gatePhysical_cons haci.symm (gatePhysical_cons hab gatePhysical_nil))))))
              (ih (b' :: bs') cs' c hnd_next)

theorem subGidneyKept0T_physical (A B cs : List Wire) (ci co : Wire)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup) :
    GatePhysical (subGidneyKept0T A B cs ci co) := by
  induction A generalizing B cs ci with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | cons _ _ => exact gatePhysical_nil
        | nil =>
          have h4 : [a, b, ci, co].Nodup := by
            have hsub : [a, b, ci, co].Sublist ([a] ++ [b] ++ cs ++ [ci, co]) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
            exact hsub.nodup hnd
          obtain ⟨⟨hab, haci, _⟩, ⟨hbci, _⟩, _⟩ := nodup4 h4
          exact gatePhysical_cons hab (gatePhysical_cons hbci.symm
            (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact hab
              · exact haci
              · exact hbci)⟩ gatePhysical_nil))
    | cons a' as' =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | nil => exact gatePhysical_nil
        | cons b' bs' =>
          cases cs with
          | nil => exact gatePhysical_nil
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            obtain ⟨⟨hab, haci, _⟩, ⟨hbci, _⟩, _⟩ := nodup4 h4
            exact gatePhysical_append (ih (b' :: bs') cs' c hnd_next)
              (gatePhysical_cons hab (gatePhysical_cons hbci.symm
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact hab
                  · exact haci
                  · exact hbci)⟩ gatePhysical_nil)))

theorem addGidneyKeep_counts (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1) :
    progCounts (addGidneyKeep A B cs ci co) = ⟨A.length, 0, 6 * A.length⟩ := by
  induction A generalizing B cs ci with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil => rfl
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h := ih (b' :: bs') cs' c (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _)
              (by simp at hcs ⊢; omega)
            have hstep : progCounts (faStep a b ci c) = ⟨1, 0, 6⟩ := rfl
            rw [addGidneyKeep, progCounts_append, h, hstep]
            simp only [Counts.add, List.length_cons]
            congr 1 <;> omega

theorem subGidneyKept0T_counts (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1) :
    progCounts (subGidneyKept0T A B cs ci co) = ⟨0, A.length, 6 * A.length⟩ := by
  induction A generalizing B cs ci with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil => rfl
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h := ih (b' :: bs') cs' c (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _)
              (by simp at hcs ⊢; omega)
            have hstep : progCounts (faStepInv0T a b ci c) = ⟨0, 1, 6⟩ := rfl
            rw [subGidneyKept0T, progCounts_append, h, hstep]
            simp only [Counts.add, List.length_cons]
            congr 1

/-! ### Row 0 (`row0InitLoop` / `row0AndChain` / `row0ClearMeasAcc`), `0-T` Row 1 (`sqRow1Inv0T`), and Unheld `clearRowInner` -/

def row0InitLoop (c0 : Wire) : List Wire → List Wire → Program
  | r :: rs, w :: ws => .CX r w :: .X w :: .CX c0 w :: row0InitLoop c0 rs ws
  | _, _ => []

def row0AndChain (kin : Wire) (rowMid : List Wire) (rLast : Wire) (cs : List Wire) : Program :=
  match rowMid with
  | [] => []
  | [rj] => [.CCX kin rj rLast, .CX kin rj]
  | rj :: rs =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.CCX kin rj co] ++ row0AndChain co rs rLast cs' ++
            [.measureX co [] [.CZ kin rj], .CX kin rj]

def row0ClearMeasAcc (c0 : Wire) : List Wire → List Wire → List Wire → Program → Program
  | r :: rs, w :: ws, wNext :: wns, acc =>
      row0ClearMeasAcc c0 rs ws wns (.measureX wNext [] [.Z w, .CZ w r, .CZ w c0] :: acc)
  | _, _, _, acc => acc

def sqRow1InvAux (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool) : Program :=
  match rest, row with
  | [a], [w, wTop] =>
      if isFirst then
        [.CX a w, .X w, .CX c1 w, .measureX wTop [] [.Z a]]
      else
        [.CX a w, .X w, .CX c1 w,
         .measureX wTop [] [.Z a, .Z w, .CZ a c1, .CZ a w, .CZ c1 w]]
  | a :: r' :: rs, w :: w' :: ws =>
      let pre : Program := [.CX a w, .CX r' w, .CX c0 w, .CX c1 w]
      let measW' : Program :=
        if isFirst then
          [.measureX w' [] [.Z c1, .CZ a r', .CZ a c0, .CZ c1 r', .CZ c1 c0]]
        else
          [.measureX w' [] [.CZ a w, .CZ a r', .CZ a c0, .CZ a c1,
                            .CZ w r', .CZ w c0, .CZ w c1]]
      pre ++ sqRow1InvAux c0 c1 (r' :: rs) (w' :: ws) false ++ measW'
  | _, _ => []

def sqRow1Inv0T (c0 c1 : Wire) (rest row : List Wire) : Program :=
  match row with
  | [] => []
  | w0 :: _ =>
      xorWhenFalse c1 row ++
      sqRow1InvAux c0 c1 rest row true ++
      [.CX c1 w0] ++
      row0InitLoop c0 (rest.drop 1) (row.take (rest.length - 1))

def clearRowInner (rest row cs : List Wire) (cin : Wire) : Program :=
  match rest, row with
  | [r], w :: wTop :: _ =>
      [.X w, .CX r w, .CX cin w, .measureX wTop [] [.CZ r w, .CZ r cin, .CZ w cin]]
  | r :: rs, w :: w' :: ws =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.CX cin r, .CX cin w, .CCX r w co, .CX cin co, .CX cin r] ++
          clearRowInner rs (w' :: ws) cs' co ++
          [.CX cin co, .measureX co [] [.CZ r w, .CZ cin w], .CX r w, .X w]
  | _, _ => []

end ECDSAAdd.Entrant.OptSquareCore

end

section

/-!
# OptSquareRows: Row 0, Zero-Toffoli Row 1 (`sqRow1Inv0T`), and Full-Held Triangular/Raw Squarers

Provides formally verified full-held `ptriNoTopFullHeldMake`/`Clear`
with exact integer identities, exact
cancellation (`run cl m2 (run mk m1 s) = s`), wire containment, physicality,
and exact resource counts. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ECDSAAdd.Entrant.OptSquareRows

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open ECDSAAdd ECDSAAdd.Entrant.OptSquareCore

/-! ## Section 1: Row 0 (`row0InitLoop`, `row0AndChain`, `row0ClearMeasAcc`, `prawRow0`) -/

def Row0Bits (c0 : Wire) : List Wire → List Wire → BasisState → BasisState → Prop
  | r :: rs, w :: ws, b0, b1 =>
      b1 w = (b0 r ^^ true ^^ b0 c0) ∧ Row0Bits c0 rs ws b0 b1
  | [], [], _, _ => True
  | _, _, _, _ => False

theorem row0InitLoop_counts (c0 : Wire) (rs ws : List Wire) (hlen : rs.length = ws.length) :
    progCounts (row0InitLoop c0 rs ws) = ⟨0, 0, 3 * rs.length⟩ := by
  induction rs generalizing ws with
  | nil =>
    cases ws with
    | cons _ _ => simp at hlen
    | nil => rfl
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have h := ih ws (by simpa using hlen)
      have hstep : progCounts [.CX r w, .X w, .CX c0 w] = ⟨0, 0, 3⟩ := rfl
      have hcons : row0InitLoop c0 (r :: rs) (w :: ws) =
          [.CX r w, .X w, .CX c0 w] ++ row0InitLoop c0 rs ws := rfl
      rw [hcons, progCounts_append, h, hstep]
      simp only [Counts.add, List.length_cons]
      congr 1; omega

theorem row0InitLoop_meas (c0 : Wire) (rs ws : List Wire) (hlen : rs.length = ws.length) :
    measurementCount (row0InitLoop c0 rs ws) = 0 := by
  have h := row0InitLoop_counts c0 rs ws hlen
  simp only [progCounts, Counts.mk.injEq] at h
  exact h.2.1

theorem row0InitLoop_wires (c0 : Wire) (rs ws : List Wire) :
    wires (row0InitLoop c0 rs ws) ⊆ (c0 :: (rs ++ ws)).toFinset := by
  induction rs generalizing ws with
  | nil => simp [row0InitLoop, wires]
  | cons r rs ih =>
    cases ws with
    | nil => simp [row0InitLoop, wires]
    | cons w ws =>
      intro u hu
      have hcons : row0InitLoop c0 (r :: rs) (w :: ws) =
          [.CX r w, .X w, .CX c0 w] ++ row0InitLoop c0 rs ws := rfl
      rw [hcons, wires_append, Finset.mem_union] at hu
      rcases hu with h1 | h2
      · simp [wires, Instr.wires] at h1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
        rcases h1 with rfl | rfl | rfl <;> tauto
      · have hm := ih ws h2
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        tauto

theorem row0InitLoop_physical (c0 : Wire) (rs ws : List Wire)
    (hnd : (c0 :: (rs ++ ws)).Nodup) :
    GatePhysical (row0InitLoop c0 rs ws) := by
  induction rs generalizing ws with
  | nil => exact gatePhysical_nil
  | cons r rs ih =>
    cases ws with
    | nil => exact gatePhysical_nil
    | cons w ws =>
      have hsub3 : [c0, r, w].Sublist (c0 :: ((r :: rs) ++ (w :: ws))) := by
        simp only [List.cons_append]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
          (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨_, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      have hnd_next : (c0 :: (rs ++ ws)).Nodup := by
        have hsub : (c0 :: (rs ++ ws)).Sublist (c0 :: ((r :: rs) ++ (w :: ws))) :=
          List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.sublist_cons_self w ws))
        exact hsub.nodup hnd
      exact gatePhysical_cons hrw (gatePhysical_cons trivial
        (gatePhysical_cons hc0w (ih ws hnd_next)))

theorem row0InitLoop_spec (c0 : Wire) (rs ws : List Wire)
    (hlen : rs.length = ws.length) (hnd : (c0 :: (rs ++ ws)).Nodup)
    (s : State) (m : List Bool) (hws0 : AllZero ws s.basis) :
    let out := run (row0InitLoop c0 rs ws) m s
    out.phase = s.phase ∧
    (∀ u, u ∉ ws → out.basis u = s.basis u) ∧
    Row0Bits c0 rs ws s.basis out.basis ∧
    regValue ws out.basis =
      if s.basis c0 then regValue rs s.basis else 2 ^ rs.length - 1 - regValue rs s.basis := by
  induction rs generalizing ws s m with
  | nil =>
    cases ws with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [row0InitLoop, run, Row0Bits, regValue_nil, List.length_nil, pow_zero]
      exact ⟨trivial, fun _ _ => trivial, trivial, by cases s.basis c0 <;> rfl⟩
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have hsub3 : [c0, r, w].Sublist (c0 :: ((r :: rs) ++ (w :: ws))) := by
        simp only [List.cons_append]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
          (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨hc0r, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      have hnd_next : (c0 :: (rs ++ ws)).Nodup :=
        (List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.sublist_cons_self w ws))).nodup hnd
      have hw_not_next : w ∉ c0 :: (rs ++ ws) := by
        have hperm : List.Perm (w :: (c0 :: (rs ++ ws))) (c0 :: (rs ++ (w :: ws))) := by
          have hp1 : List.Perm (w :: (rs ++ ws)) (rs ++ (w :: ws)) := List.perm_middle.symm
          exact (List.Perm.swap c0 w (rs ++ ws)).trans (List.Perm.cons c0 hp1)
        have hsub : (c0 :: (rs ++ (w :: ws))).Sublist (c0 :: ((r :: rs) ++ (w :: ws))) :=
          List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.Sublist.refl _))
        exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
      have hw0 : s.basis w = false := hws0 w List.mem_cons_self
      set step : Program := [.CX r w, .X w, .CX c0 w]
      set s1 := run step [] s
      have hs1_ph : s1.phase = s.phase := rfl
      have hs1_w : s1.basis w = (s.basis r ^^ true ^^ s.basis c0) := by
        simp only [s1, step, run, writeBit_self, writeBit_ne _ hc0w, writeBit_ne _ hrw, hw0]
        cases s.basis r <;> cases s.basis c0 <;> rfl
      have hs1_out : ∀ u, u ≠ w → s1.basis u = s.basis u := by
        intro u hu; simp [s1, step, run, writeBit_ne _ hu]
      have hs1_ws0 : AllZero ws s1.basis := fun u hu => by
        rw [hs1_out u (fun he => hw_not_next (by rw [← he]; simp [hu]))]
        exact hws0 u (List.mem_cons_of_mem _ hu)
      have hrun_eq : run (row0InitLoop c0 (r :: rs) (w :: ws)) m s =
          run (row0InitLoop c0 rs ws) m s1 := by
        change run (step ++ row0InitLoop c0 rs ws) m s = _
        rw [run_append]; rfl
      rw [hrun_eq]
      obtain ⟨hph, hout, hbits, hval⟩ := ih ws (by simpa using hlen) hnd_next s1 m hs1_ws0
      have hw_final : (run (row0InitLoop c0 rs ws) m s1).basis w = (s.basis r ^^ true ^^ s.basis c0) := by
        rw [hout w (fun hm => hw_not_next (by simp [hm])), hs1_w]
      have hc0_s1 : s1.basis c0 = s.basis c0 := hs1_out c0 hc0w
      have hrs_s1 : regValue rs s1.basis = regValue rs s.basis :=
        regValue_congr rs _ _ (fun u hu => hs1_out u (fun he => hw_not_next (by rw [← he]; simp [hu])))
      have hbits' : Row0Bits c0 rs ws s.basis (run (row0InitLoop c0 rs ws) m s1).basis := by
        have htr : ∀ (rs' ws' : List Wire), (∀ u ∈ rs', s1.basis u = s.basis u) →
            Row0Bits c0 rs' ws' s1.basis (run (row0InitLoop c0 rs ws) m s1).basis →
            Row0Bits c0 rs' ws' s.basis (run (row0InitLoop c0 rs ws) m s1).basis := by
          intro rs'
          induction rs' with
          | nil => intro ws' _ hb; cases ws' <;> exact hb
          | cons r' rs'' ihr =>
            intro ws' hag hb
            cases ws' with
            | nil => exact hb
            | cons w' ws'' =>
              exact ⟨by rw [hb.1, hag r' List.mem_cons_self, hc0_s1],
                ihr ws'' (fun u hu => hag u (List.mem_cons_of_mem _ hu)) hb.2⟩
        exact htr rs ws (fun u hu => hs1_out u (fun he => hw_not_next (by rw [← he]; simp [hu]))) hbits
      refine ⟨hph.trans hs1_ph, ?_, ⟨hw_final, hbits'⟩, ?_⟩
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        rw [hout u hu.2, hs1_out u hu.1]
      · rw [hc0_s1, hrs_s1] at hval
        simp only [regValue_cons, List.length_cons, pow_succ]
        rw [hw_final, hval]
        have hlt : regValue rs s.basis < 2 ^ rs.length := regValue_lt rs s.basis
        cases hc0v : s.basis c0 <;> cases hrv : s.basis r <;> simp [b2n, hc0v, hrv] <;> omega

theorem row0InitLoop_self_inv (c0 : Wire) (rs ws : List Wire)
    (hlen : rs.length = ws.length) (hnd : (c0 :: (rs ++ ws)).Nodup)
    (s : State) (m1 m2 : List Bool) :
    run (row0InitLoop c0 rs ws) m2 (run (row0InitLoop c0 rs ws) m1 s) = s := by
  induction rs generalizing ws s m1 m2 with
  | nil =>
    cases ws with
    | cons _ _ => simp at hlen
    | nil => rfl
  | cons r rs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have hsub3 : [c0, r, w].Sublist (c0 :: ((r :: rs) ++ (w :: ws))) := by
        simp only [List.cons_append]
        exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
          (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
      obtain ⟨_, hc0w, hrw⟩ := nodup3 (hsub3.nodup hnd)
      have hnd_next : (c0 :: (rs ++ ws)).Nodup :=
        (List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.sublist_cons_self w ws))).nodup hnd
      have hw_not_next : w ∉ c0 :: (rs ++ ws) := by
        have hperm : List.Perm (w :: (c0 :: (rs ++ ws))) (c0 :: (rs ++ (w :: ws))) :=
          (List.Perm.swap c0 w (rs ++ ws)).trans (List.Perm.cons c0 List.perm_middle.symm)
        have hsub : (c0 :: (rs ++ (w :: ws))).Sublist (c0 :: ((r :: rs) ++ (w :: ws))) :=
          List.Sublist.cons₂ _ ((List.sublist_cons_self r rs).append (List.Sublist.refl _))
        exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
      set step : Program := [.CX r w, .X w, .CX c0 w]
      set restP := row0InitLoop c0 rs ws
      have hstep_comm : ∀ (t : State) (m : List Bool),
          run (step ++ restP) m t = run (restP ++ step) m t := by
        intro t m
        have hmt : measurementCount step = 0 := rfl
        have hmr : measurementCount restP = 0 := row0InitLoop_meas c0 rs ws (by simpa using hlen)
        rw [run_append, run_append, hmt, hmr, List.take_zero, List.drop_zero]
        rw [← run_take restP m, hmr, List.take_zero]
        have hstep_m : ∀ q : State, run step m q = run step [] q := fun _ => rfl
        rw [hstep_m]
        have hws_rest := row0InitLoop_wires c0 rs ws
        have hr_not_rest : ∀ u, u ∈ [w] → u ∉ wires restP := by
          intro u hu hm
          simp only [List.mem_singleton] at hu; subst hu
          exact hw_not_next (List.mem_toFinset.mp (hws_rest hm))
        have hst : ∀ u ∈ wires restP, (run step [] t).basis u = t.basis u := by
          intro u hu
          have huw : u ≠ w := fun he => hr_not_rest w (by simp) (he ▸ hu)
          simp [step, run, writeBit_ne _ huw]
        have hag := run_agrees_on_wires restP [] (run step [] t) t false (by simp [step, run]) hst
        apply OptSquareCore.state_ext
        · show (run restP [] (run step [] t)).phase = (run restP [] t).phase
          exact hag.1.trans (Bool.xor_false _)
        · intro u
          by_cases hu : u = w
          · subst u
            rw [run_preserves_outside restP [] _ w (hr_not_rest w (by simp))]
            have hc0_eq : (run restP [] t).basis c0 = t.basis c0 := by
              by_cases hc : c0 ∈ wires restP
              · have := hag.2 c0 hc
                exact (by
                  have hrec : ∀ (rs' ws' : List Wire) (st : State) (mb : List Bool),
                      c0 ∉ ws' → (run (row0InitLoop c0 rs' ws') mb st).basis c0 = st.basis c0 := by
                    intro rs' ws'
                    induction rs' generalizing ws' with
                    | nil => intro st mb _; rfl
                    | cons r' rs'' ih' =>
                      intro st mb hnc
                      cases ws' with
                      | nil => rfl
                      | cons w' ws'' =>
                        simp only [List.mem_cons, not_or] at hnc
                        change (run ([.CX r' w', .X w', .CX c0 w'] ++ row0InitLoop c0 rs'' ws'') mb st).basis c0 = _
                        rw [run_append, ih' ws'' _ _ hnc.2]
                        simp [run, writeBit_ne _ hnc.1]
                  exact hrec rs ws t [] (fun hm => (List.nodup_cons.mp hnd_next).1 (by simp [hm])))
              · exact run_preserves_outside restP [] t c0 hc
            have hr_eq : (run restP [] t).basis r = t.basis r := by
              have hrec : ∀ (rs' ws' : List Wire) (st : State) (mb : List Bool),
                  r ∉ ws' → (run (row0InitLoop c0 rs' ws') mb st).basis r = st.basis r := by
                intro rs' ws'
                induction rs' generalizing ws' with
                | nil => intro st mb _; rfl
                | cons r' rs'' ih' =>
                  intro st mb hnr
                  cases ws' with
                  | nil => rfl
                  | cons w' ws'' =>
                    simp only [List.mem_cons, not_or] at hnr
                    change (run ([.CX r' w', .X w', .CX c0 w'] ++ row0InitLoop c0 rs'' ws'') mb st).basis r = _
                    rw [run_append, ih' ws'' _ _ hnr.2]
                    simp [run, writeBit_ne _ hnr.1]
              have hr_nws : r ∉ ws := by
                have hnd2 : (r :: ws).Nodup :=
                  (List.Sublist.cons _ ((List.Sublist.cons₂ _ (List.nil_sublist _)).append
                    (List.sublist_cons_self w ws))).nodup hnd
                exact (List.nodup_cons.mp hnd2).1
              exact hrec rs ws t [] hr_nws
            have hw_eq : (run restP [] t).basis w = t.basis w :=
              run_preserves_outside restP [] t w (hr_not_rest w (by simp))
            simp only [step, run, writeBit_self, writeBit_ne _ hc0w, writeBit_ne _ hrw, hc0_eq, hr_eq, hw_eq]
          · have hstep_out : ∀ q : State, (run step [] q).basis u = q.basis u := fun q => by
              simp [step, run, writeBit_ne _ hu]
            change (run restP [] (run step [] t)).basis u = (run step [] (run restP [] t)).basis u
            rw [hstep_out]
            by_cases hmem : u ∈ wires restP
            · exact hag.2 u hmem
            · rw [run_preserves_outside restP [] _ u hmem, run_preserves_outside restP [] t u hmem, hstep_out]
      have hcons : row0InitLoop c0 (r :: rs) (w :: ws) = step ++ restP := rfl
      rw [hcons, hstep_comm (run (step ++ restP) m1 s) m2]
      rw [run_append, run_append]
      have hmt : measurementCount step = 0 := rfl
      rw [hmt, List.take_zero, List.drop_zero]
      have hcancel_rest := ih ws (by simpa using hlen) hnd_next (run step [] s) m1 (m2.take (measurementCount restP))
      change run step (m2.drop (measurementCount restP))
        (run restP (m2.take (measurementCount restP)) (run restP m1 (run step [] s))) = s
      rw [hcancel_rest]
      apply OptSquareCore.state_ext
      · rfl
      · intro u
        by_cases hu : u = w
        · subst hu
          simp only [step, run, writeBit_self, writeBit_ne _ hc0w, writeBit_ne _ hrw]
          cases s.basis r <;> cases s.basis c0 <;> cases s.basis u <;> rfl
        · simp [step, run, writeBit_ne _ hu]

/-! ## Section 2: Zero-Toffoli Row 1 Inverter (`sqRow1Inv0T`) -/

private theorem getLastD_mem {α : Type*} [Inhabited α] (l : List α) (h : l ≠ []) :
    l.getLastD default ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have : (a :: b :: bs).getLastD default = (b :: bs).getLastD default := rfl
      rw [this]; exact List.mem_cons_of_mem a (ih (List.cons_ne_nil _ _))

private theorem dropLast_append_getLastD {α : Type*} [Inhabited α] (l : List α) (h : l ≠ []) :
    l.dropLast ++ [l.getLastD default] = l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have h1 : (a :: b :: bs).dropLast = a :: (b :: bs).dropLast := rfl
      have h2 : (a :: b :: bs).getLastD default = (b :: bs).getLastD default := rfl
      rw [h1, h2, List.cons_append, ih (List.cons_ne_nil _ _)]

private theorem getLastD_append_singleton {α : Type*} [Inhabited α] (l : List α) (x : α) :
    (l ++ [x]).getLastD default = x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      have : ((a :: b :: bs) ++ [x]).getLastD default = ((b :: bs) ++ [x]).getLastD default := rfl
      rw [this, ih]

def AddGidneyChain : List Wire → List Wire → BasisState → Bool → BasisState → Wire → Prop
  | [a], [b], b0, cin, b1, co =>
      b1 b = (b0 a ^^ b0 b ^^ cin) ∧ b1 co = maj (b0 a) (b0 b) cin
  | a :: a' :: as, b :: b' :: bs, b0, cin, b1, co =>
      b1 b = (b0 a ^^ b0 b ^^ cin) ∧
      AddGidneyChain (a' :: as) (b' :: bs) b0 (maj (b0 a) (b0 b) cin) b1 co
  | _, _, _, _, _, _ => False

theorem addGidneyChain_of_regValue (A B : List Wire) (b0 b1 : BasisState) (cin : Bool) (co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ [])
    (hval : regValue B b1 + 2 ^ B.length * b2n (b1 co) = regValue B b0 + regValue A b0 + b2n cin) :
    AddGidneyChain A B b0 cin b1 co := by
  induction A generalizing B cin with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil =>
          simp only [AddGidneyChain]
          simp only [regValue_cons, regValue_nil, List.length_singleton, pow_one,
            Nat.mul_zero, Nat.add_zero] at hval
          cases ha : b0 a <;> cases hb : b0 b <;> cases hc : cin <;>
            cases h1 : b1 b <;> cases h2 : b1 co <;>
            simp [b2n, maj, ha, hb, hc, h1, h2] at hval ⊢
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          simp only [AddGidneyChain]
          have hbit := b2n_xor_maj (b0 a) (b0 b) cin
          have hpow : 2 ^ (b :: b' :: bs').length * b2n (b1 co) =
              2 * (2 ^ (b' :: bs').length * b2n (b1 co)) := by
            simp only [List.length_cons, pow_succ]; ring
          change b2n (b1 b) + 2 * regValue (b' :: bs') b1 +
              2 ^ (b :: b' :: bs').length * b2n (b1 co) =
            (b2n (b0 b) + 2 * regValue (b' :: bs') b0) +
              (b2n (b0 a) + 2 * regValue (a' :: as') b0) + b2n cin at hval
          rw [hpow] at hval
          have hb_eq : b1 b = (b0 a ^^ b0 b ^^ cin) := by
            cases h1 : b1 b <;> cases h2 : (b0 a ^^ b0 b ^^ cin)
            · rfl
            · rw [h1] at hval; rw [h2] at hbit; simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hval hbit; omega
            · rw [h1] at hval; rw [h2] at hbit; simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hval hbit; omega
            · rfl
          refine ⟨hb_eq, ih (b' :: bs') (maj (b0 a) (b0 b) cin) (by simp at hAB ⊢; omega)
            (List.cons_ne_nil _ _) ?_⟩
          rw [hb_eq] at hval
          omega

def Row1Pre (c0 : Wire) : List Wire → List Wire → BasisState → Prop
  | [_], [w, wTop], b => b w = false ∧ b wTop = false
  | _ :: r' :: rs, w :: w' :: ws, b =>
      b w = (b r' ^^ true ^^ b c0) ∧ Row1Pre c0 (r' :: rs) (w' :: ws) b
  | _, _, _ => False

def Row1U (c0 c1 : Wire) : List Wire → List Wire → BasisState → Prop
  | [_], [w], b => b w = !b c1
  | _ :: r' :: rs, w :: ws, b =>
      b w = (b r' ^^ b c0 ^^ b c1) ∧ Row1U c0 c1 (r' :: rs) ws b
  | _, _, _ => False

theorem sqRow1InvAux_spec (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool)
    (hnd : (c0 :: c1 :: (rest ++ row)).Nodup)
    (b0 : BasisState) (s : State) (m : List Bool) (cin : Bool)
    (hrest_eq : ∀ w ∈ c0 :: c1 :: rest, s.basis w = b0 w)
    (hU : Row1U c0 c1 rest row.dropLast b0)
    (hchain : AddGidneyChain rest row.dropLast b0 cin s.basis (row.getLastD 0))
    (hcin : isFirst = true → cin = b0 c1) :
    match row with
    | [] => True
    | w0 :: ws =>
      let out := run (sqRow1InvAux c0 c1 rest row isFirst) m s
      out.phase = s.phase ∧
      out.basis w0 = cin ∧
      AllZero ws out.basis ∧
      (∀ u, u ∉ w0 :: ws → out.basis u = s.basis u) := by
  induction rest generalizing row isFirst s m cin with
  | nil =>
    cases row <;> simp [AddGidneyChain] at hchain
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => simp [AddGidneyChain] at hchain
      | cons w ws =>
        cases ws with
        | nil => simp [AddGidneyChain] at hchain
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => simp [AddGidneyChain] at hchain
          | nil =>
            simp only [List.dropLast, List.getLastD_cons, List.getLastD_nil, Row1U,
              AddGidneyChain] at hU hchain
            have hsub5 : [c0, c1, a, w, wTop].Sublist (c0 :: c1 :: ([a] ++ [w, wTop])) := by
              simp only [List.cons_append, List.nil_append]; exact List.Sublist.refl _
            have hnd5 := hsub5.nodup hnd
            have hnd_a : [c1, a, w, wTop].Nodup := (List.nodup_cons.mp hnd5).2
            obtain ⟨⟨hc1a, hc1w, hc1t⟩, ⟨haw, hat⟩, hwt⟩ := nodup4 hnd_a
            have ha_s : s.basis a = b0 a := hrest_eq a (by simp)
            have hc1_s : s.basis c1 = b0 c1 := hrest_eq c1 (by simp)
            have hw_after : (s.basis w ^^ s.basis a ^^ true ^^ s.basis c1) = cin := by
              rw [hchain.1, hU, ha_s, hc1_s]
              cases b0 a <;> cases b0 c1 <;> cases cin <;> rfl
            cases isFirst with
            | true =>
              have hc : cin = b0 c1 := hcin rfl
              simp only [sqRow1InvAux, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [run, measureAndCorrect, correct]
                cases hm : m.headD false
                · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false]
                · simp only [↓reduceIte, correct, writeBit_ne _ hwt.symm, writeBit_ne _ hat,
                    writeBit_ne _ haw, hchain.2, hU, hc, ha_s, maj]
                  cases s.phase <;> cases b0 a <;> cases b0 c1 <;> rfl
              · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwt, writeBit_self,
                  writeBit_ne _ hc1w, writeBit_ne _ haw]
                rw [← hw_after]; cases s.basis w <;> cases s.basis a <;> cases s.basis c1 <;> rfl
              · intro u hu; simp only [List.mem_singleton] at hu; subst hu
                simp [run, measureAndCorrect, correct_basis, writeBit_self]
              · intro u hu
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hu
                simp [run, measureAndCorrect, correct_basis, writeBit_ne _ hu.1, writeBit_ne _ hu.2]
            | false =>
              simp only [sqRow1InvAux, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [run, measureAndCorrect, correct]
                cases hm : m.headD false
                · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false]
                · simp only [↓reduceIte, correct, writeBit_ne _ hwt.symm, writeBit_ne _ hwt,
                    writeBit_ne _ hat, writeBit_ne _ hc1t, writeBit_ne _ hc1w, writeBit_ne _ haw,
                    writeBit_self, hchain.2, hU, ha_s, hc1_s, maj]
                  have hw_eq : (!((s.basis w ^^ b0 a)) ^^ b0 c1) = cin := by
                    rw [hchain.1, hU]; cases b0 a <;> cases b0 c1 <;> cases cin <;> rfl
                  rw [hw_eq]
                  cases s.phase <;> cases b0 a <;> cases b0 c1 <;> cases cin <;> rfl
              · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwt, writeBit_self,
                  writeBit_ne _ hc1w, writeBit_ne _ haw]
                rw [← hw_after]; cases s.basis w <;> cases s.basis a <;> cases s.basis c1 <;> rfl
              · intro u hu; simp only [List.mem_singleton] at hu; subst hu
                simp [run, measureAndCorrect, correct_basis, writeBit_self]
              · intro u hu
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hu
                simp [run, measureAndCorrect, correct_basis, writeBit_ne _ hu.1, writeBit_ne _ hu.2]
    | cons r' rs' =>
      cases row with
      | nil => simp [AddGidneyChain] at hchain
      | cons w ws =>
        cases ws with
        | nil => simp [AddGidneyChain] at hchain
        | cons w' ws' =>
          have hdl_eq : (w :: w' :: ws').dropLast = w :: (w' :: ws').dropLast := rfl
          have hgl_eq : (w :: w' :: ws').getLastD 0 = (w' :: ws').getLastD 0 := by
            cases ws' <;> rfl
          rw [hdl_eq] at hU hchain
          rw [hgl_eq] at hchain
          have hdl_ne : ∃ wh wt, (w' :: ws').dropLast = wh :: wt := by
            cases ws' with
            | nil => simp [AddGidneyChain] at hchain
            | cons w2 ws2 => exact ⟨w', (w2 :: ws2).dropLast, rfl⟩
          obtain ⟨wh, wt, hdl2⟩ := hdl_ne
          have hwh_eq : wh = w' := by
            cases ws' with
            | nil => simp [AddGidneyChain] at hchain
            | cons w2 ws2 => simp [List.dropLast] at hdl2; exact hdl2.1.symm
          subst wh
          rw [hdl2] at hU hchain
          simp only [Row1U, AddGidneyChain] at hU hchain
          have hnd_next : (c0 :: c1 :: ((r' :: rs') ++ (w' :: ws'))).Nodup :=
            (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              ((List.sublist_cons_self a _).append (List.sublist_cons_self w _)))).nodup hnd
          have hsub6 : [c0, c1, a, r', w, w'].Sublist
              (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))))))
          have hnd6 := hsub6.nodup hnd
          have hc0w : c0 ≠ w := by
            have h := (List.nodup_cons.mp hnd6).1; intro he; apply h; simp [he]
          have hc0w' : c0 ≠ w' := by
            have h := (List.nodup_cons.mp hnd6).1; intro he; apply h; simp [he]
          have hc1w : c1 ≠ w := by
            have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd6).2).1; intro he; apply h; simp [he]
          have hc1w' : c1 ≠ w' := by
            have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd6).2).1; intro he; apply h; simp [he]
          obtain ⟨⟨har', haw, haw'⟩, ⟨hr'w, hr'w'⟩, hww'⟩ :=
            nodup4 (List.nodup_cons.mp (List.nodup_cons.mp hnd6).2).2
          have hw_not_next : w ∉ c0 :: c1 :: ((r' :: rs') ++ (w' :: ws')) := by
            have hperm : List.Perm (w :: (c0 :: c1 :: ((r' :: rs') ++ (w' :: ws'))))
                (c0 :: c1 :: ((r' :: rs') ++ (w :: w' :: ws'))) := by
              have h1 := List.Perm.cons c0 (List.Perm.cons c1
                (List.perm_middle (a := w) (l₁ := r' :: rs') (l₂ := w' :: ws')).symm)
              exact ((List.Perm.swap c0 w _).trans (List.Perm.cons c0 (List.Perm.swap c1 w _))).trans h1
            have hsub : (c0 :: c1 :: ((r' :: rs') ++ (w :: w' :: ws'))).Sublist
                (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) :=
              List.Sublist.cons₂ _ (List.Sublist.cons₂ _ ((List.sublist_cons_self a _).append (List.Sublist.refl _)))
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have ha_not_ws : a ∉ w' :: ws' := by
            have hsub : (a :: (w' :: ws')).Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons₂ _
                (List.Sublist.cons _ (List.sublist_append_of_sublist_right (List.Sublist.cons _ (List.Sublist.refl _))))))
            exact (List.nodup_cons.mp (hsub.nodup hnd)).1
          have hr'_not_ws : r' ∉ w' :: ws' := by
            have hsub : (r' :: (w' :: ws')).Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.cons _ (List.Sublist.refl _))))))
            exact (List.nodup_cons.mp (hsub.nodup hnd)).1
          have hc0_not_ws : c0 ∉ w' :: ws' := by
            have h := (List.nodup_cons.mp hnd).1; intro hm; apply h; simp [hm]
          have hc1_not_ws : c1 ∉ w' :: ws' := by
            have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1; intro hm; apply h; simp [hm]
          have hw'_not_ws' : w' ∉ ws' := by
            have hsub : (w' :: ws').Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) :=
              List.Sublist.cons _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                (List.sublist_cons_self w _)))
            exact (List.nodup_cons.mp (hsub.nodup hnd)).1
          set pre : Program := [.CX a w, .CX r' w, .CX c0 w, .CX c1 w]
          set recP := sqRow1InvAux c0 c1 (r' :: rs') (w' :: ws') false
          set measW' : Program :=
            if isFirst then
              [.measureX w' [] [.Z c1, .CZ a r', .CZ a c0, .CZ c1 r', .CZ c1 c0]]
            else
              [.measureX w' [] [.CZ a w, .CZ a r', .CZ a c0, .CZ a c1,
                                .CZ w r', .CZ w c0, .CZ w c1]]
          have hpre_m : measurementCount pre = 0 := rfl
          set s1 := run pre [] s
          have hs1_out : ∀ u, u ≠ w → s1.basis u = s.basis u := fun u hu => by
            simp [s1, pre, run, writeBit_ne _ hu]
          have hs1_w : s1.basis w = cin := by
            simp only [s1, pre, run, writeBit_self, writeBit_ne _ hc1w, writeBit_ne _ hc0w,
              writeBit_ne _ hr'w, writeBit_ne _ haw]
            rw [hchain.1, hU.1, hrest_eq a (by simp), hrest_eq r' (by simp),
                hrest_eq c0 (by simp), hrest_eq c1 (by simp)]
            cases b0 a <;> cases b0 r' <;> cases b0 c0 <;> cases b0 c1 <;> cases cin <;> rfl
          have hs1_chain : AddGidneyChain (r' :: rs') (w' :: ws').dropLast b0
              (maj (b0 a) (b0 w) cin) s1.basis ((w' :: ws').getLastD 0) := by
            rw [hdl2]
            have htr : ∀ (l1 l2 : List Wire) (k : Bool),
                (∀ u ∈ l2, u ≠ w) → (w' :: ws').getLastD 0 ≠ w →
                AddGidneyChain l1 l2 b0 k s.basis ((w' :: ws').getLastD 0) →
                AddGidneyChain l1 l2 b0 k s1.basis ((w' :: ws').getLastD 0) := by
              intro l1
              induction l1 with
              | nil => intro _ _ _ _ hc; cases ‹List Wire› <;> exact hc
              | cons x xs' ihc =>
                intro l2 k hne2 hgl hc
                cases xs' with
                | nil =>
                  cases l2 with
                  | nil => exact hc
                  | cons y ys =>
                    cases ys with
                    | cons _ _ => exact hc
                    | nil =>
                      simp only [AddGidneyChain] at hc ⊢
                      rw [hs1_out y (hne2 y List.mem_cons_self), hs1_out _ hgl]; exact hc
                | cons x' xs'' =>
                  cases l2 with
                  | nil => exact hc
                  | cons y ys =>
                    cases ys with
                    | nil => exact hc
                    | cons y' ys' =>
                      simp only [AddGidneyChain] at hc ⊢
                      exact ⟨by rw [hs1_out y (hne2 y List.mem_cons_self)]; exact hc.1,
                        ihc (y' :: ys') _ (fun u hu => hne2 u (List.mem_cons_of_mem _ hu)) hgl hc.2⟩
            exact htr (r' :: rs') (w' :: wt) _
              (fun u hu he => hw_not_next (by
                have hmem : u ∈ w' :: ws' := List.dropLast_subset (w' :: ws') (hdl2 ▸ hu)
                rw [← he]; simp only [List.mem_cons, List.mem_append] at hmem ⊢; tauto))
              (fun he => hw_not_next (by
                have hmem : (w' :: ws').getLastD 0 ∈ w' :: ws' := getLastD_mem (w' :: ws') (List.cons_ne_nil _ _)
                rw [← he]; simp only [List.mem_cons, List.mem_append] at hmem ⊢; tauto))
              hchain.2
          have hsplit : run (sqRow1InvAux c0 c1 (a :: r' :: rs') (w :: w' :: ws') isFirst) m s =
              run measW' (m.drop (measurementCount recP)) (run recP (m.take (measurementCount recP)) s1) := by
            rw [sqRow1InvAux, List.append_assoc, run_append, hpre_m, List.take_zero, List.drop_zero, run_append]
          rw [hsplit]
          set s2 := run recP (m.take (measurementCount recP)) s1
          have hrec := ih (w' :: ws') false hnd_next s1 (m.take (measurementCount recP))
            (maj (b0 a) (b0 w) cin)
            (fun u hu => (hs1_out u (fun he => hw_not_next (by rw [← he]; simp only [List.mem_cons, List.mem_append] at hu ⊢; tauto))).trans
              (hrest_eq u (by simp only [List.mem_cons] at hu ⊢; tauto)))
            (by rw [hdl2]; exact hU.2) hs1_chain (by intro h; cases h)
          obtain ⟨hp2, hw'2, hzs2, hout2⟩ := hrec
          have hp2' : s2.phase = s.phase := hp2
          have hw'2' : s2.basis w' = maj (b0 a) (b0 w) cin := hw'2
          have hzs2' : AllZero ws' s2.basis := hzs2
          have hout2' : ∀ u ∉ w' :: ws', s2.basis u = s1.basis u := hout2
          have hs2_w : s2.basis w = cin :=
            (hout2' w (fun hm => hw_not_next (by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto))).trans hs1_w
          have hs2_a : s2.basis a = b0 a :=
            (hout2' a ha_not_ws).trans ((hs1_out a haw).trans (hrest_eq a (by simp)))
          have hs2_r' : s2.basis r' = b0 r' :=
            (hout2' r' hr'_not_ws).trans ((hs1_out r' hr'w).trans (hrest_eq r' (by simp)))
          have hs2_c0 : s2.basis c0 = b0 c0 :=
            (hout2' c0 hc0_not_ws).trans ((hs1_out c0 hc0w).trans (hrest_eq c0 (by simp)))
          have hs2_c1 : s2.basis c1 = b0 c1 :=
            (hout2' c1 hc1_not_ws).trans ((hs1_out c1 hc1w).trans (hrest_eq c1 (by simp)))
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases isFirst with
            | true =>
              have hc : cin = b0 c1 := hcin rfl
              simp only [measW', ↓reduceIte, run, measureAndCorrect, correct]
              cases hm : (m.drop (measurementCount recP)).headD false
              · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hp2']
              · simp only [↓reduceIte, correct, writeBit_ne _ hc1w', writeBit_ne _ haw',
                  writeBit_ne _ hr'w', writeBit_ne _ hc0w', hw'2', hU.1, hc,
                  hs2_a, hs2_r', hs2_c0, hs2_c1, hp2', maj]
                cases s.phase <;> cases b0 a <;> cases b0 r' <;> cases b0 c0 <;> cases b0 c1 <;> rfl
            | false =>
              simp only [measW', Bool.false_eq_true, ↓reduceIte, run, measureAndCorrect, correct]
              cases hm : (m.drop (measurementCount recP)).headD false
              · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hp2']
              · simp only [↓reduceIte, correct, writeBit_ne _ hc1w', writeBit_ne _ haw',
                  writeBit_ne _ hr'w', writeBit_ne _ hc0w', writeBit_ne _ hww', hw'2', hU.1,
                  hs2_w, hs2_a, hs2_r', hs2_c0, hs2_c1, hp2', maj]
                cases s.phase <;> cases b0 a <;> cases b0 r' <;> cases b0 c0 <;> cases b0 c1 <;> cases cin <;> rfl
          · cases isFirst <;> simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect,
              correct_basis, writeBit_ne _ hww', hs2_w]
          · intro u hu
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hrest
            · cases isFirst <;> simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect,
                correct_basis, writeBit_self]
            · have huw' : u ≠ w' := fun he => hw'_not_ws' (he ▸ hrest)
              cases isFirst <;> simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect,
                correct_basis, writeBit_ne _ huw', hzs2' u hrest]
          · intro u hu
            simp only [List.mem_cons, not_or] at hu
            cases isFirst <;>
              simp only [measW', ↓reduceIte, Bool.false_eq_true, run, measureAndCorrect, correct_basis,
                writeBit_ne _ hu.2.1, hout2' u (by simp [hu.2.1, hu.2.2]), hs1_out u hu.1]

theorem sqRow1InvAux_counts (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool)
    (hlen : row.length = rest.length + 1) (hne : rest ≠ []) :
    progCounts (sqRow1InvAux c0 c1 rest row isFirst) =
      if isFirst then
        if rest.length = 1 then ⟨0, 1, 5⟩
        else ⟨0, rest.length, 12 * rest.length - 5⟩
      else
        ⟨0, rest.length, 12 * rest.length - 3⟩ := by
  induction rest generalizing row isFirst with
  | nil => exact absurd rfl hne
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => simp at hlen
      | cons w ws =>
        cases ws with
        | nil => simp at hlen
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => simp at hlen
          | nil => cases isFirst <;> rfl
    | cons r' rs' =>
      cases row with
      | nil => simp at hlen
      | cons w ws =>
        cases ws with
        | nil => simp at hlen
        | cons w' ws' =>
          have hrec := ih (w' :: ws') false (by simp at hlen ⊢; omega) (List.cons_ne_nil _ _)
          have hpre : progCounts [.CX a w, .CX r' w, .CX c0 w, .CX c1 w] = ⟨0, 0, 4⟩ := rfl
          cases isFirst with
          | true =>
            have hmw : progCounts [.measureX w' [] [.Z c1, .CZ a r', .CZ a c0, .CZ c1 r', .CZ c1 c0]] = ⟨0, 1, 6⟩ := rfl
            rw [sqRow1InvAux, progCounts_append, progCounts_append, hpre, hrec]
            simp only [Bool.false_eq_true, ↓reduceIte, hmw]
            have hne2 : (a :: r' :: rs').length ≠ 1 := by simp
            simp only [hne2, ↓reduceIte, Counts.add, List.length_cons]
            congr 1 <;> omega
          | false =>
            have hmw : progCounts [.measureX w' [] [.CZ a w, .CZ a r', .CZ a c0, .CZ a c1,
                .CZ w r', .CZ w c0, .CZ w c1]] = ⟨0, 1, 8⟩ := rfl
            rw [sqRow1InvAux, progCounts_append, progCounts_append, hpre, hrec]
            simp only [Bool.false_eq_true, ↓reduceIte, hmw, Counts.add, List.length_cons]
            congr 1 <;> omega

theorem sqRow1InvAux_wires (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool) :
    wires (sqRow1InvAux c0 c1 rest row isFirst) ⊆ (c0 :: c1 :: (rest ++ row)).toFinset := by
  induction rest generalizing row isFirst with
  | nil => simp [sqRow1InvAux, wires]
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => simp [sqRow1InvAux, wires]
      | cons w ws =>
        cases ws with
        | nil => simp [sqRow1InvAux, wires]
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => simp [sqRow1InvAux, wires]
          | nil =>
            intro u hu
            cases isFirst <;>
              (simp [sqRow1InvAux, wires, Instr.wires, correctionWires] at hu;
               simp only [List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_singleton];
               rcases hu with rfl | rfl | rfl | rfl <;> tauto)
    | cons r' rs' =>
      cases row with
      | nil => simp [sqRow1InvAux, wires]
      | cons w ws =>
        cases ws with
        | nil => simp [sqRow1InvAux, wires]
        | cons w' ws' =>
          intro u hu
          simp only [sqRow1InvAux, wires_append, Finset.mem_union] at hu
          rcases hu with (h1 | h2) | h3
          · simp [wires, Instr.wires] at h1
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
            rcases h1 with rfl | rfl | rfl | rfl | rfl <;> tauto
          · have hm := ih (w' :: ws') false h2
            simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
          · cases isFirst <;>
              (simp [wires, Instr.wires, correctionWires] at h3;
               simp only [List.mem_toFinset, List.mem_cons, List.mem_append];
               rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto)

theorem sqRow1InvAux_physical (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool)
    (hnd : (c0 :: c1 :: (rest ++ row)).Nodup) :
    GatePhysical (sqRow1InvAux c0 c1 rest row isFirst) := by
  induction rest generalizing row isFirst with
  | nil => exact gatePhysical_nil
  | cons a rs ih =>
    cases rs with
    | nil =>
      cases row with
      | nil => exact gatePhysical_nil
      | cons w ws =>
        cases ws with
        | nil => exact gatePhysical_nil
        | cons wTop ws' =>
          cases ws' with
          | cons _ _ => exact gatePhysical_nil
          | nil =>
            obtain ⟨⟨hc1a, hc1w, _⟩, ⟨haw, _⟩, _⟩ := nodup4 (List.nodup_cons.mp hnd).2
            cases isFirst with
            | true =>
              simp only [sqRow1InvAux, ↓reduceIte]
              exact gatePhysical_cons haw (gatePhysical_cons trivial (gatePhysical_cons hc1w
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                  simp only [List.mem_singleton] at hc; subst hc; exact trivial)⟩ gatePhysical_nil)))
            | false =>
              simp only [sqRow1InvAux, Bool.false_eq_true, ↓reduceIte]
              exact gatePhysical_cons haw (gatePhysical_cons trivial (gatePhysical_cons hc1w
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl | rfl | rfl | rfl
                  · exact trivial
                  · exact trivial
                  · exact hc1a.symm
                  · exact haw
                  · exact hc1w)⟩ gatePhysical_nil)))
    | cons r' rs' =>
      cases row with
      | nil => exact gatePhysical_nil
      | cons w ws =>
        cases ws with
        | nil => exact gatePhysical_nil
        | cons w' ws' =>
          have hnd_next : (c0 :: c1 :: ((r' :: rs') ++ (w' :: ws'))).Nodup :=
            (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              ((List.sublist_cons_self a _).append (List.sublist_cons_self w _)))).nodup hnd
          have hsub5 : [c0, c1, a, r', w].Sublist (c0 :: c1 :: ((a :: r' :: rs') ++ (w :: w' :: ws'))) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          have hnd5 := hsub5.nodup hnd
          have hc0a : c0 ≠ a := fun he => (List.nodup_cons.mp hnd5).1 (by simp [he])
          have hc0r' : c0 ≠ r' := fun he => (List.nodup_cons.mp hnd5).1 (by simp [he])
          have hc0w : c0 ≠ w := fun he => (List.nodup_cons.mp hnd5).1 (by simp [he])
          obtain ⟨⟨hc1a, hc1r', hc1w⟩, ⟨har', haw⟩, hr'w⟩ := nodup4 (List.nodup_cons.mp hnd5).2
          simp only [sqRow1InvAux]
          apply gatePhysical_append (gatePhysical_append _ (ih (w' :: ws') false hnd_next)) _
          · exact gatePhysical_cons haw (gatePhysical_cons hr'w
              (gatePhysical_cons hc0w (gatePhysical_cons hc1w gatePhysical_nil)))
          · cases isFirst with
            | true =>
              simp only [↓reduceIte]
              exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl | rfl | rfl
                · exact trivial
                · exact har'
                · exact hc0a.symm
                · exact hc1r'
                · exact fun he => (List.nodup_cons.mp hnd5).1 (by simp [he]))⟩ gatePhysical_nil
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact haw
                · exact har'
                · exact hc0a.symm
                · exact hc1a.symm
                · exact hr'w.symm
                · exact hc0w.symm
                · exact hc1w.symm)⟩ gatePhysical_nil

theorem sqRow1Inv0T_counts (c0 c1 : Wire) (rest row : List Wire)
    (hlen : row.length = rest.length + 1) (hne : rest ≠ []) :
    progCounts (sqRow1Inv0T c0 c1 rest row) =
      if rest.length = 1 then ⟨0, 1, 10⟩
      else ⟨0, rest.length, 17 * rest.length - 5⟩ := by
  cases row with
  | nil => simp at hlen
  | cons w0 ws =>
    have h1 := xorWhenFalse_counts c1 (w0 :: ws)
    have h2 := sqRow1InvAux_counts c0 c1 rest (w0 :: ws) true hlen hne
    have h3 : progCounts [.CX c1 w0] = ⟨0, 0, 1⟩ := rfl
    have h4 := row0InitLoop_counts c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1))
      (by simp [hlen]; omega)
    rw [sqRow1Inv0T, progCounts_append, progCounts_append, progCounts_append, h1, h2, h3, h4]
    simp only [↓reduceIte, List.length_cons, List.length_drop]
    have hws_l : ws.length = rest.length := by simp only [List.length_cons] at hlen; omega
    have hpos : 1 ≤ rest.length := Nat.pos_of_ne_zero (fun h => hne (List.eq_nil_of_length_eq_zero h))
    by_cases hr1 : rest.length = 1
    · simp [hr1, hws_l, Counts.add]
    · simp only [hr1, ↓reduceIte, Counts.add]
      congr 1 <;> omega

theorem sqRow1Inv0T_wires (c0 c1 : Wire) (rest row : List Wire) :
    wires (sqRow1Inv0T c0 c1 rest row) ⊆ (c0 :: c1 :: (rest ++ row)).toFinset := by
  cases row with
  | nil => simp [sqRow1Inv0T, wires]
  | cons w0 ws =>
    intro u hu
    simp only [sqRow1Inv0T, wires_append, Finset.mem_union] at hu
    rcases hu with ((h1 | h2) | h3) | h4
    · have hm := xorWhenFalse_wires c1 (w0 :: ws) h1
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢; tauto
    · exact sqRow1InvAux_wires c0 c1 rest (w0 :: ws) true h2
    · simp [wires, Instr.wires] at h3
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases h3 with rfl | rfl <;> tauto
    · have hm := row0InitLoop_wires c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1)) h4
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
      rcases hm with rfl | hr | hw
      · left; rfl
      · right; right; left; exact List.mem_of_mem_drop hr
      · right; right; right; exact List.mem_cons.mp (List.mem_of_mem_take hw)

theorem sqRow1Inv0T_physical (c0 c1 : Wire) (rest row : List Wire)
    (hnd : (c0 :: c1 :: (rest ++ row)).Nodup) :
    GatePhysical (sqRow1Inv0T c0 c1 rest row) := by
  cases row with
  | nil => exact gatePhysical_nil
  | cons w0 ws =>
    have hc1_not_row : c1 ∉ w0 :: ws := by
      have h := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      intro hm; apply h; simp [hm]
    have hc1w0 : c1 ≠ w0 := fun he => hc1_not_row (by simp [he])
    have hnd_r0 : (c0 :: (rest.drop 1 ++ (w0 :: ws).take (rest.length - 1))).Nodup := by
      have hsub : (c0 :: (rest.drop 1 ++ (w0 :: ws).take (rest.length - 1))).Sublist
          (c0 :: c1 :: (rest ++ (w0 :: ws))) :=
        List.Sublist.cons₂ _ (List.Sublist.cons _
          ((List.drop_sublist 1 rest).append (List.take_sublist _ (w0 :: ws))))
      exact hsub.nodup hnd
    simp only [sqRow1Inv0T]
    exact gatePhysical_append
      (gatePhysical_append
        (gatePhysical_append (xorWhenFalse_physical c1 (w0 :: ws) hc1_not_row)
          (sqRow1InvAux_physical c0 c1 rest (w0 :: ws) true hnd))
        (gatePhysical_cons hc1w0 gatePhysical_nil))
      (row0InitLoop_physical c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1)) hnd_r0)

theorem sqRow1Inv0T_cancel (c0 c1 : Wire) (rest row cs : List Wire)
    (hlen : row.length = rest.length + 1) (hne : rest ≠ [])
    (hcs : rest.length - 1 ≤ cs.length)
    (hnd : (c0 :: c1 :: (rest ++ row ++ cs)).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hpre : Row1Pre c0 rest row s.basis) (hcs0 : AllZero cs s.basis) :
    let rowLo := row.dropLast
    let rowTop := row.getLastD 0
    let row1Make := xorWhenFalse c1 rowLo ++
      addGidney rest rowLo cs (some c1) (some rowTop) ++ xorWhenFalse c1 row
    run (sqRow1Inv0T c0 c1 rest row) m2 (run row1Make m1 s) = s := by
  intro rowLo rowTop row1Make
  cases row with
  | nil => simp at hlen
  | cons w0 ws =>
    have hrow_eq : w0 :: ws = rowLo ++ [rowTop] :=
      (dropLast_append_getLastD (w0 :: ws) (List.cons_ne_nil w0 ws)).symm
    have hlo_len : rowLo.length = rest.length := by
      have := congrArg List.length hrow_eq; simp at this hlen; omega
    have hnd_inv : (c0 :: c1 :: (rest ++ (w0 :: ws))).Nodup :=
      (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.sublist_append_left _ _))).nodup hnd
    have hnd_xwf_row : (c1 :: (w0 :: ws)).Nodup := by
      have hsub : (c1 :: (w0 :: ws)).Sublist (c0 :: c1 :: (rest ++ (w0 :: ws) ++ cs)) :=
        List.Sublist.cons _ (List.Sublist.cons₂ _
          ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)))
      exact hsub.nodup hnd
    have hnd_xwf_lo : (c1 :: rowLo).Nodup :=
      (List.Sublist.cons₂ _ (List.dropLast_sublist _)).nodup hnd_xwf_row
    have hnd_add : (rest ++ rowLo ++ cs ++ (some c1).toList ++ (some rowTop).toList).Nodup := by
      have hperm : List.Perm (rest ++ rowLo ++ cs ++ [c1] ++ [rowTop])
          (c1 :: (rest ++ (rowLo ++ [rowTop]) ++ cs)) := by
        have h1 : List.Perm (rest ++ rowLo ++ cs ++ [c1] ++ [rowTop])
            (c1 :: (rest ++ rowLo ++ cs ++ [rowTop])) := by
          simp only [List.append_assoc]
          have hp := List.perm_middle (a := c1) (l₁ := rest ++ rowLo ++ cs) (l₂ := [rowTop])
          simpa only [List.append_assoc] using hp
        have h2 : List.Perm (rest ++ rowLo ++ cs ++ [rowTop])
            (rest ++ (rowLo ++ [rowTop]) ++ cs) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left rest (List.Perm.append_left rowLo ?_)
          exact List.perm_append_singleton rowTop cs
        exact h1.trans (List.Perm.cons c1 h2)
      rw [← hrow_eq] at hperm
      exact hperm.nodup_iff.mpr (List.nodup_cons.mp hnd).2
    have hdisj_c : ∀ u ∈ c0 :: c1 :: rest, u ∉ w0 :: ws := by
      intro u hu hm
      have hnd_sep : ((c0 :: c1 :: rest) ++ (w0 :: ws)).Nodup := by
        simpa only [List.cons_append] using hnd_inv
      exact (List.nodup_append.mp hnd_sep).2.2 u hu u hm rfl
    have hdisj_cs : ∀ u ∈ cs, u ∉ w0 :: ws := by
      intro u hu hm
      have hnd_sep : ((w0 :: ws) ++ cs).Nodup :=
        (List.Sublist.cons _ (List.Sublist.cons _ (by
          simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)))).nodup hnd
      exact (List.nodup_append.mp hnd_sep).2.2 u hm u hu rfl
    -- Step 1: cancel the outer `xorWhenFalse c1 (w0 :: ws)`!
    have hmx_lo : measurementCount (xorWhenFalse c1 rowLo) = 0 := by
      have h := xorWhenFalse_counts c1 rowLo; simp [progCounts] at h; exact h.2.1
    have hmx_row : measurementCount (xorWhenFalse c1 (w0 :: ws)) = 0 := by
      have h := xorWhenFalse_counts c1 (w0 :: ws); simp [progCounts] at h; exact h.2.1
    set s1 := run (xorWhenFalse c1 rowLo) [] s
    set s2 := run (addGidney rest rowLo cs (some c1) (some rowTop)) m1 s1
    have hmake_eq : run row1Make m1 s = run (xorWhenFalse c1 (w0 :: ws)) [] s2 := by
      dsimp only [row1Make]
      rw [List.append_assoc, run_append, hmx_lo, List.take_zero, List.drop_zero, run_append]
      have ht := run_take (addGidney rest rowLo cs (some c1) (some rowTop)) m1 s1
      rw [ht, ← run_take (xorWhenFalse c1 (w0 :: ws)), hmx_row, List.take_zero]
    rw [hmake_eq, sqRow1Inv0T, List.append_assoc, List.append_assoc, run_append, hmx_row,
      List.take_zero, List.drop_zero, xorWhenFalse_inv c1 (w0 :: ws) hnd_xwf_row s2 [] []]
    -- Now we run `sqRow1InvAux ... ++ [.CX c1 w0] ++ row0InitLoop ...` on `s2`!
    obtain ⟨hp1, hmem1, hout1⟩ := xorWhenFalse_spec c1 rowLo hnd_xwf_lo s []
    have hs1_cs0 : AllZero cs s1.basis := fun u hu =>
      (hout1 u (fun hm => hdisj_cs u hu (List.dropLast_subset _ hm))).trans (hcs0 u hu)
    have htop_not_lo : rowTop ∉ rowLo := by
      have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_xwf_row).2
      exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (by simp) rfl
    have htop0 : s.basis rowTop = false := by
      have hgen : ∀ (rs' r' : List Wire), r'.length = rs'.length + 1 → rs' ≠ [] →
          Row1Pre c0 rs' r' s.basis → s.basis (r'.getLastD 0) = false := by
        intro rs'
        induction rs' with
        | nil => intro _ _ h; exact absurd rfl h
        | cons a rs'' ihr =>
          intro r' hl _ hpr
          cases rs'' with
          | nil =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons wt ws'' =>
                cases ws'' with
                | cons _ _ => simp at hl
                | nil => exact hpr.2
          | cons r'2 rs''' =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons w1 ws'' =>
                have hgl : (w :: w1 :: ws'').getLastD 0 = (w1 :: ws'').getLastD 0 := by cases ws'' <;> rfl
                rw [hgl]
                exact ihr (w1 :: ws'') (by simp at hl ⊢; omega) (List.cons_ne_nil _ _) hpr.2
      exact hgen rest (w0 :: ws) hlen hne hpre
    have hs1_top0 : ∀ co, some rowTop = some co → s1.basis co = false := by
      intro co hce; injection hce with hce; subst hce
      exact (hout1 rowTop htop_not_lo).trans htop0
    obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec rest rowLo cs (some c1) (some rowTop)
      hnd_add (by intro h; rw [h] at hlo_len; exact hne (List.eq_nil_of_length_eq_zero hlo_len.symm))
      (by omega) (by omega) s1 m1 hs1_cs0 hs1_top0
    dsimp only at hval2
    have hchain2 : AddGidneyChain rest rowLo s1.basis (s1.basis c1) s2.basis rowTop :=
      addGidneyChain_of_regValue rest rowLo s1.basis s2.basis (s1.basis c1) rowTop
        hlo_len.symm hne hval2
    have hs1_rest : ∀ u ∈ c0 :: c1 :: rest, s1.basis u = s.basis u := fun u hu =>
      hout1 u (fun hm => hdisj_c u hu (List.dropLast_subset _ hm))
    have hs2_rest : ∀ u ∈ c0 :: c1 :: rest, s2.basis u = s1.basis u := fun u hu =>
      hout2 u (fun hm => hdisj_c u hu (by rw [hrow_eq]; exact hm))
    have hU1 : Row1U c0 c1 rest rowLo s1.basis := by
      have hgen : ∀ (rs' r' : List Wire),
          r'.length = rs'.length + 1 → rs' ≠ [] →
          Row1Pre c0 rs' r' s.basis →
          (∀ u ∈ r'.dropLast, s1.basis u = (s.basis u ^^ !s.basis c1)) →
          (∀ u ∈ c0 :: c1 :: rs', s1.basis u = s.basis u) →
          Row1U c0 c1 rs' r'.dropLast s1.basis := by
        intro rs'
        induction rs' with
        | nil => intro _ _ h; exact absurd rfl h
        | cons a rs'' ihr =>
          intro r' hl _ hpr hfl hre
          cases rs'' with
          | nil =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons wt ws'' =>
                cases ws'' with
                | cons _ _ => simp at hl
                | nil =>
                  simp only [List.dropLast, Row1U, Row1Pre] at hpr ⊢
                  rw [hfl w (by simp), hpr.1, hre c1 (by simp)]
                  cases s.basis c1 <;> rfl
          | cons r2 rs''' =>
            cases r' with
            | nil => simp at hl
            | cons w ws' =>
              cases ws' with
              | nil => simp at hl
              | cons w1 ws'' =>
                have hdl : (w :: w1 :: ws'').dropLast = w :: (w1 :: ws'').dropLast := rfl
                rw [hdl]; simp only [Row1U, Row1Pre] at hpr ⊢
                refine ⟨?_, ihr (w1 :: ws'') (by simp at hl ⊢; omega) (List.cons_ne_nil _ _) hpr.2
                  (fun u hu => hfl u (by rw [hdl]; exact List.mem_cons_of_mem _ hu))
                  (fun u hu => hre u (by simp only [List.mem_cons] at hu ⊢; tauto))⟩
                rw [hfl w (by rw [hdl]; simp), hpr.1, hre r2 (by simp), hre c0 (by simp), hre c1 (by simp)]
                cases s.basis r2 <;> cases s.basis c0 <;> cases s.basis c1 <;> rfl
      exact hgen rest (w0 :: ws) hlen hne hpre (fun u hu => hmem1 u hu) hs1_rest
    rw [run_append]
    set auxP := sqRow1InvAux c0 c1 rest (w0 :: ws) true
    set s3 := run auxP (m2.take (measurementCount auxP)) s2
    have haux := sqRow1InvAux_spec c0 c1 rest (w0 :: ws) true hnd_inv s1.basis s2
      (m2.take (measurementCount auxP)) (s1.basis c1) hs2_rest hU1 hchain2 (fun _ => rfl)
    obtain ⟨hp3, hw0_3, hzs3, hout3⟩ := haux
    have hw0_3' : s3.basis w0 = s1.basis c1 := hw0_3
    have hs3_c1 : s3.basis c1 = s.basis c1 :=
      (hout3 c1 (hdisj_c c1 (by simp))).trans ((hs2_rest c1 (by simp)).trans (hs1_rest c1 (by simp)))
    have hmcx : measurementCount [.CX c1 w0] = 0 := rfl
    rw [run_append, hmcx, List.take_zero, List.drop_zero]
    set s4 := run [.CX c1 w0] [] s3
    have hc1w0 : c1 ≠ w0 := fun he => hdisj_c c1 (by simp) (by simp [he])
    have hs4_allZero : AllZero (w0 :: ws) s4.basis := by
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hrest
      · simp only [s4, run, writeBit_self, hw0_3', hs3_c1, hs1_rest c1 (by simp), Bool.xor_self]
      · have huw0 : u ≠ w0 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hnd_xwf_row).2).1 (he ▸ hrest)
        simp only [s4, run, writeBit_ne _ huw0]
        exact hzs3 u hrest
    have hs4_out : ∀ u, u ∉ w0 :: ws → s4.basis u = s.basis u := fun u hu => by
      have huw0 : u ≠ w0 := fun he => hu (by simp [he])
      simp only [s4, run, writeBit_ne _ huw0]
      rw [hout3 u hu, hout2 u (by simp only [Option.toList_some]; rw [← hrow_eq]; exact hu),
          hout1 u (fun hm => hu (List.dropLast_subset _ hm))]
    have hnd_r0 : (c0 :: (rest.drop 1 ++ (w0 :: ws).take (rest.length - 1))).Nodup :=
      (List.Sublist.cons₂ _ (List.Sublist.cons _
        ((List.drop_sublist 1 rest).append (List.take_sublist _ (w0 :: ws))))).nodup hnd_inv
    have hr0_len : (rest.drop 1).length = ((w0 :: ws).take (rest.length - 1)).length := by
      simp [hlen]; omega
    obtain ⟨hp5, hout5, hbits5, _⟩ :=
      row0InitLoop_spec c0 (rest.drop 1) ((w0 :: ws).take (rest.length - 1)) hr0_len hnd_r0 s4
        (m2.drop (measurementCount auxP)) (fun u hu => hs4_allZero u (List.mem_of_mem_take hu))
    apply OptSquareCore.state_ext
    · exact hp5.trans (hp3.trans (hp2.trans hp1))
    · intro u
      by_cases hu : u ∈ w0 :: ws
      · -- u is in w0 :: ws: either in prefix (restored by Row0Bits) or in last 2 bits (0 by Row1Pre)!
        have hpre_eq : ∀ (rs' r' : List Wire) (b_out : BasisState),
            r'.length = rs'.length + 1 → rs' ≠ [] →
            Row1Pre c0 rs' r' s.basis →
            Row0Bits c0 (rs'.drop 1) (r'.take (rs'.length - 1)) s4.basis b_out →
            (∀ x ∈ r'.drop (rs'.length - 1), b_out x = false) →
            (∀ x ∈ c0 :: rs', s4.basis x = s.basis x) →
            ∀ x ∈ r', b_out x = s.basis x := by
          intro rs'
          induction rs' with
          | nil => intro _ _ _ h; exact absurd rfl h
          | cons a rs'' ihr =>
            intro r' b_out hl _ hpr hb0 hdz hs4c x hx
            cases rs'' with
            | nil =>
              cases r' with
              | nil => simp at hl
              | cons w ws' =>
                cases ws' with
                | nil => simp at hl
                | cons wt ws'' =>
                  cases ws'' with
                  | cons _ _ => simp at hl
                  | nil =>
                    simp only [List.length_singleton, Nat.sub_self, List.drop_zero] at hdz
                    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl
                    · exact (hdz x (by simp)).trans hpr.1.symm
                    · exact (hdz x (by simp)).trans hpr.2.symm
            | cons r2 rs''' =>
              cases r' with
              | nil => simp at hl
              | cons w ws' =>
                cases ws' with
                | nil => simp at hl
                | cons w1 ws'' =>
                  simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons,
                    List.drop_succ_cons, List.drop_zero, Row0Bits, Row1Pre] at hb0 hpr hdz
                  rcases List.mem_cons.mp hx with rfl | hrest
                  · rw [hb0.1, hs4c r2 (by simp), hs4c c0 (by simp), hpr.1]
                  · exact ihr (w1 :: ws'') b_out (by simp at hl ⊢; omega) (List.cons_ne_nil _ _)
                      hpr.2 hb0.2 hdz (fun y hy => hs4c y (by simp only [List.mem_cons] at hy ⊢; tauto))
                      x hrest
        exact hpre_eq rest (w0 :: ws) _ hlen hne hpre hbits5
          (fun x hx => by
            have hx_not : x ∉ (w0 :: ws).take (rest.length - 1) := by
              have hnd_r : ((w0 :: ws).take (rest.length - 1) ++ (w0 :: ws).drop (rest.length - 1)).Nodup := by
                rw [List.take_append_drop]; exact (List.nodup_cons.mp hnd_xwf_row).2
              exact fun hm => (List.nodup_append.mp hnd_r).2.2 x hm x hx rfl
            rw [hout5 x hx_not]; exact hs4_allZero x (List.mem_of_mem_drop hx))
          (fun x hx => hs4_out x (hdisj_c x (by simp only [List.mem_cons] at hx ⊢; tauto))) u hu
      · rw [hout5 u (fun hm => hu (List.mem_of_mem_take hm)), hs4_out u hu]

/-! ## Section 3: Full-Held Triangular Rows (`triRowsKeepMake`/`Clear`) and `praw`/`ptri` -/

def triContrib : List Wire → BasisState → Nat
  | [], _ => 0
  | [_], _ => 0
  | ci :: rest, b =>
      (if b ci then regValue rest b + 1 else 2 ^ rest.length - regValue rest b) +
      4 * triContrib rest b

theorem two_mul_triContrib (xs : List Wire) (b : BasisState) (h : 1 ≤ xs.length) :
    2 * triContrib xs b + 2 ^ xs.length * regValue xs b =
      regValue xs b * regValue xs b + regValue xs b + 2 ^ xs.length * (2 ^ (xs.length - 1) - 1) := by
  induction xs with
  | nil => simp at h
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [triContrib, regValue_cons, regValue_nil, List.length_singleton, pow_one,
        Nat.sub_self, pow_zero, Nat.mul_zero, Nat.add_zero]
      cases b c <;> decide
    | cons r rs =>
      have hih := ih (by simp)
      set L := (r :: rs).length
      have hL1 : 1 ≤ L := by simp [L]
      have hpowL : 2 ^ (L - 1) ≥ 1 := Nat.one_le_pow _ _ (by decide)
      have hpow2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
        cases hL : L with
        | zero => omega
        | succ m => simp [pow_succ, Nat.mul_comm]
      have hlt : regValue (r :: rs) b < 2 ^ L := regValue_lt (r :: rs) b
      simp only [triContrib, regValue_cons, List.length_cons, Nat.add_sub_cancel]
      change 2 * ((if b c then regValue (r :: rs) b + 1 else 2 ^ L - regValue (r :: rs) b) +
          4 * triContrib (r :: rs) b) +
          2 ^ (L + 1) * (b2n (b c) + 2 * regValue (r :: rs) b) =
        (b2n (b c) + 2 * regValue (r :: rs) b) * (b2n (b c) + 2 * regValue (r :: rs) b) +
          (b2n (b c) + 2 * regValue (r :: rs) b) + 2 ^ (L + 1) * (2 ^ L - 1)
      have hpowS : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, Nat.mul_comm]
      set R := regValue (r :: rs) b
      set T := triContrib (r :: rs) b
      have hih' : 2 * T + 2 ^ L * R = R * R + R + 2 ^ L * (2 ^ (L - 1) - 1) := hih
      cases hbc : b c with
      | true =>
        simp only [↓reduceIte, b2n]
        zify [hpowL, hlt.le, Nat.one_le_pow L 2 (by decide)] at hih' hpow2 hpowS ⊢
        nlinarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, b2n]
        zify [hpowL, hlt.le, Nat.one_le_pow L 2 (by decide)] at hih' hpow2 hpowS ⊢
        nlinarith

def triRowsKeepMake : List Wire → List Wire → List Wire → Program
  | ci :: r :: rs, dstTail, pool =>
      let rest := r :: rs
      let L := rest.length
      let row := dstTail.take (L + 1)
      let rowLo := dstTail.take L
      let rowTop := (dstTail.drop L).headD 0
      let cs := pool.take (L - 1)
      (xorWhenFalse ci rowLo ++ addGidneyKeep rest rowLo cs ci rowTop ++ xorWhenFalse ci row) ++
      triRowsKeepMake rest (dstTail.drop 2) (pool.drop (L - 1))
  | _, _, _ => []

def triRowsKeepClear : List Wire → List Wire → List Wire → Program
  | ci :: r :: rs, dstTail, pool =>
      let rest := r :: rs
      let L := rest.length
      let row := dstTail.take (L + 1)
      let rowLo := dstTail.take L
      let rowTop := (dstTail.drop L).headD 0
      let cs := pool.take (L - 1)
      triRowsKeepClear rest (dstTail.drop 2) (pool.drop (L - 1)) ++
      (xorWhenFalse ci row ++ subGidneyKept0T rest rowLo cs ci rowTop ++ xorWhenFalse ci rowLo)
  | _, _, _ => []

def triCarryNeed (k : Nat) : Nat := (k - 1) * (k - 2) / 2
def triTofNeed (k : Nat) : Nat := k * (k - 1) / 2

theorem triCarryNeed_succ (k : Nat) (h : 1 ≤ k) :
    triCarryNeed (k + 1) = (k - 1) + triCarryNeed k := by
  by_cases h1 : k = 1
  · subst h1; rfl
  · unfold triCarryNeed
    have h2 : 2 ≤ k := by omega
    have ha : k * (k - 1) = 2 * (k - 1) + (k - 1) * (k - 2) := by
      zify [h, h2]; ring
    have hb : (k + 1 - 1) * (k + 1 - 2) = k * (k - 1) := by
      have : k + 1 - 1 = k := by omega
      have : k + 1 - 2 = k - 1 := by omega
      rw [‹k + 1 - 1 = k›, ‹k + 1 - 2 = k - 1›]
    rw [hb, ha]; omega

theorem triTofNeed_succ (k : Nat) (h : 1 ≤ k) :
    triTofNeed (k + 1) = k + triTofNeed k := by
  unfold triTofNeed
  have h1 : (k + 1) * k = 2 * k + k * (k - 1) := by
    zify [h]; ring
  have h2 : (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
  rw [h2, h1]; omega

theorem triRowsKeepMake_counts (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) (hpool : triCarryNeed xs.length ≤ pool.length) :
    progCounts (triRowsKeepMake xs dstTail pool) =
      ⟨triTofNeed xs.length, 0, 10 * triTofNeed xs.length + 2 * (xs.length - 1)⟩ := by
  induction xs generalizing dstTail pool with
  | nil => rfl
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepMake, triTofNeed, progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have hL : 1 ≤ L := by omega
      have hcs_len : (pool.take (L - 1)).length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [List.length_take]; omega
      have hrow_len : (dstTail.take (L + 1)).length = L + 1 := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hlo_len : (dstTail.take L).length = L := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hrec := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
      rw [triRowsKeepMake, progCounts_append, progCounts_append, progCounts_append,
        xorWhenFalse_counts, addGidneyKeep_counts _ _ _ _ _ hlo_len.symm (List.cons_ne_nil _ _) hcs_len,
        xorWhenFalse_counts, hrec, hlo_len, hrow_len]
      have htf2 := triTofNeed_succ L (by omega)
      rw [show (ci :: r :: rs).length = L + 1 from rfl]
      change Counts.add (Counts.add (Counts.add ⟨0, 0, 2 * L⟩ ⟨L, 0, 6 * L⟩) ⟨0, 0, 2 * (L + 1)⟩)
          ⟨triTofNeed L, 0, 10 * triTofNeed L + 2 * (L - 1)⟩ =
        ⟨triTofNeed (L + 1), 0, 10 * triTofNeed (L + 1) + 2 * (L + 1 - 1)⟩
      simp only [Counts.add]
      congr 1 <;> omega

theorem triRowsKeepClear_counts (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) (hpool : triCarryNeed xs.length ≤ pool.length) :
    progCounts (triRowsKeepClear xs dstTail pool) =
      ⟨0, triTofNeed xs.length, 10 * triTofNeed xs.length + 2 * (xs.length - 1)⟩ := by
  induction xs generalizing dstTail pool with
  | nil => rfl
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepClear, triTofNeed, progCounts, toffoliCount, measurementCount, OptChallenge.gateSlots]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have hL : 1 ≤ L := by omega
      have hcs_len : (pool.take (L - 1)).length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [List.length_take]; omega
      have hrow_len : (dstTail.take (L + 1)).length = L + 1 := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hlo_len : (dstTail.take L).length = L := by
        have hd' : 2 * (L + 1) - 2 ≤ dstTail.length := by simpa [L] using hdst
        simp only [List.length_take]; omega
      have hrec := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
      rw [triRowsKeepClear, progCounts_append, progCounts_append, progCounts_append,
        hrec, xorWhenFalse_counts,
        subGidneyKept0T_counts _ _ _ _ _ hlo_len.symm (List.cons_ne_nil _ _) hcs_len,
        xorWhenFalse_counts, hlo_len, hrow_len]
      have htf2 := triTofNeed_succ L (by omega)
      rw [show (ci :: r :: rs).length = L + 1 from rfl]
      change Counts.add ⟨0, triTofNeed L, 10 * triTofNeed L + 2 * (L - 1)⟩
          (Counts.add (Counts.add ⟨0, 0, 2 * (L + 1)⟩ ⟨0, L, 6 * L⟩) ⟨0, 0, 2 * L⟩) =
        ⟨0, triTofNeed (L + 1), 10 * triTofNeed (L + 1) + 2 * (L + 1 - 1)⟩
      simp only [Counts.add]
      congr 1 <;> omega

theorem triRowsKeepMake_wires (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) :
    wires (triRowsKeepMake xs dstTail pool) ⊆ (xs ++ dstTail ++ pool).toFinset := by
  induction xs generalizing dstTail pool with
  | nil => simp [triRowsKeepMake, wires]
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepMake, wires]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have htop_mem : (dstTail.drop L).headD 0 ∈ dstTail := by
        have hne : dstTail.drop L ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this
          simp only [List.length_cons] at hdst; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' =>
          simp only [List.headD_cons]
          exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
      intro u hu
      simp only [triRowsKeepMake, wires_append, Finset.mem_union] at hu
      rcases hu with ((h1 | h2) | h3) | h4
      · have hm := xorWhenFalse_wires ci (dstTail.take L) h1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := addGidneyKeep_wires (r :: rs) (dstTail.take L) (pool.take (L - 1)) ci
          ((dstTail.drop L).headD 0) h2
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hm ⊢
        rcases hm with (((hr | hd) | hp) | (rfl | rfl))
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_take hd
        · right; exact List.mem_of_mem_take hp
        · left; left; left; rfl
        · left; right; exact htop_mem
      · have hm := xorWhenFalse_wires ci (dstTail.take (L + 1)) h3
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := ih (dstTail.drop 2) (pool.drop (L - 1))
          (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega) h4
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (hr | hd) | hp
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_drop hd
        · right; exact List.mem_of_mem_drop hp

theorem triRowsKeepClear_wires (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length) :
    wires (triRowsKeepClear xs dstTail pool) ⊆ (xs ++ dstTail ++ pool).toFinset := by
  induction xs generalizing dstTail pool with
  | nil => simp [triRowsKeepClear, wires]
  | cons ci rest ih =>
    cases rest with
    | nil => simp [triRowsKeepClear, wires]
    | cons r rs =>
      set L := (r :: rs).length
      have hL_eq : L = rs.length + 1 := rfl
      have htop_mem : (dstTail.drop L).headD 0 ∈ dstTail := by
        have hne : dstTail.drop L ≠ [] := by
          intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this
          simp only [List.length_cons] at hdst; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' =>
          simp only [List.headD_cons]
          exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
      intro u hu
      simp only [triRowsKeepClear, wires_append, Finset.mem_union] at hu
      rcases hu with h4 | ((h3 | h2) | h1)
      · have hm := ih (dstTail.drop 2) (pool.drop (L - 1))
          (by simp only [List.length_drop, List.length_cons] at hdst ⊢; omega) h4
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (hr | hd) | hp
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_drop hd
        · right; exact List.mem_of_mem_drop hp
      · have hm := xorWhenFalse_wires ci (dstTail.take (L + 1)) h3
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht
      · have hm := subGidneyKept0T_wires (r :: rs) (dstTail.take L) (pool.take (L - 1)) ci
          ((dstTail.drop L).headD 0) h2
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at hm ⊢
        rcases hm with (((hr | hd) | hp) | (rfl | rfl))
        · left; left; right; exact hr
        · left; right; exact List.mem_of_mem_take hd
        · right; exact List.mem_of_mem_take hp
        · left; left; left; rfl
        · left; right; exact htop_mem
      · have hm := xorWhenFalse_wires ci (dstTail.take L) h1
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
        rcases hm with rfl | ht
        · left; left; left; rfl
        · left; right; exact List.mem_of_mem_take ht

private theorem triRow_nodup_helpers (ci : Wire) (rest dstTail pool : List Wire)
    (hdst : rest.length + 1 ≤ dstTail.length)
    (hnd : ((ci :: rest) ++ dstTail ++ pool).Nodup) :
    let L := rest.length
    let row := dstTail.take (L + 1)
    let rowLo := dstTail.take L
    let rowTop := (dstTail.drop L).headD 0
    let cs := pool.take (L - 1)
    row = rowLo ++ [rowTop] ∧
    (ci :: row).Nodup ∧
    (ci :: rowLo).Nodup ∧
    (rest ++ rowLo ++ cs ++ [ci, rowTop]).Nodup ∧
    (rest ++ dstTail.drop 2 ++ pool.drop (L - 1)).Nodup := by
  intro L row rowLo rowTop cs
  have hdrop_ne : dstTail.drop L ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hrow_eq : row = rowLo ++ [rowTop] := by
    dsimp only [row, rowLo, rowTop]
    cases h : dstTail.drop L with
    | nil => exact absurd h hdrop_ne
    | cons x xs' =>
      simp only [List.headD_cons]
      have hsplit : dstTail = dstTail.take L ++ x :: xs' := by
        rw [← h, List.take_append_drop]
      have hlen_t : (dstTail.take L).length = L := by simp; omega
      conv_lhs => rw [hsplit, List.take_append]
      rw [hlen_t]; simp [Nat.add_sub_cancel_left]
  have hnd_row : (ci :: row).Nodup := by
    have hsub : (ci :: row).Sublist ((ci :: rest) ++ dstTail ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_lo : (ci :: rowLo).Nodup :=
    (List.Sublist.cons₂ _ (hrow_eq ▸ List.sublist_append_left rowLo [rowTop])).nodup hnd_row
  have hnd_keep : (rest ++ rowLo ++ cs ++ [ci, rowTop]).Nodup := by
    have hsub : ((ci :: rest) ++ row ++ cs).Sublist ((ci :: rest) ++ dstTail ++ pool) :=
      ((List.Sublist.refl _).append (List.take_sublist _ _)).append (List.take_sublist _ _)
    have hnd_sub := hsub.nodup hnd
    rw [hrow_eq] at hnd_sub
    have hperm : List.Perm (rest ++ rowLo ++ cs ++ [ci, rowTop])
        ((ci :: rest) ++ (rowLo ++ [rowTop]) ++ cs) := by
      have h1 : List.Perm (rest ++ rowLo ++ cs ++ [ci, rowTop])
          (ci :: (rest ++ rowLo ++ cs ++ [rowTop])) := by
        have hp := List.perm_middle (a := ci) (l₁ := rest ++ rowLo ++ cs) (l₂ := [rowTop])
        simpa only [List.append_assoc] using hp
      have h2 : List.Perm (rest ++ rowLo ++ cs ++ [rowTop])
          (rest ++ (rowLo ++ [rowTop]) ++ cs) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left rest (List.Perm.append_left rowLo (List.perm_append_singleton rowTop cs))
      exact h1.trans (List.Perm.cons ci h2)
    exact hperm.nodup_iff.mpr hnd_sub
  have hnd_next : (rest ++ dstTail.drop 2 ++ pool.drop (L - 1)).Nodup :=
    (((List.sublist_cons_self ci rest).append (List.drop_sublist 2 dstTail)).append
      (List.drop_sublist (L - 1) pool)).nodup hnd
  exact ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩

theorem triRowsKeepMake_physical (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup) :
    GatePhysical (triRowsKeepMake xs dstTail pool) := by
  induction xs generalizing dstTail pool with
  | nil => exact gatePhysical_nil
  | cons ci rest ih =>
    cases rest with
    | nil => exact gatePhysical_nil
    | cons r rs =>
      obtain ⟨_, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool (by simp at hdst ⊢; omega) hnd
      simp only [triRowsKeepMake]
      exact gatePhysical_append
        (gatePhysical_append
          (gatePhysical_append (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_lo).1)
            (addGidneyKeep_physical _ _ _ _ _ hnd_keep))
          (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_row).1))
        (ih (dstTail.drop 2) (pool.drop ((r :: rs).length - 1)) (by simp at hdst ⊢; omega) hnd_next)

theorem triRowsKeepClear_physical (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup) :
    GatePhysical (triRowsKeepClear xs dstTail pool) := by
  induction xs generalizing dstTail pool with
  | nil => exact gatePhysical_nil
  | cons ci rest ih =>
    cases rest with
    | nil => exact gatePhysical_nil
    | cons r rs =>
      obtain ⟨_, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool (by simp at hdst ⊢; omega) hnd
      simp only [triRowsKeepClear]
      exact gatePhysical_append
        (ih (dstTail.drop 2) (pool.drop ((r :: rs).length - 1)) (by simp at hdst ⊢; omega) hnd_next)
        (gatePhysical_append
          (gatePhysical_append (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_row).1)
            (subGidneyKept0T_physical _ _ _ _ _ hnd_keep))
          (xorWhenFalse_physical ci _ (List.nodup_cons.mp hnd_lo).1))

theorem triRowsKeep_spec (xs dstTail pool : List Wire)
    (hdst : dstTail.length = 2 * xs.length - 2)
    (hpool : triCarryNeed xs.length ≤ pool.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hhi0 : AllZero (dstTail.drop (xs.length - 1)) s.basis)
    (hpool0 : AllZero pool s.basis) :
    let out := run (triRowsKeepMake xs dstTail pool) m s
    out.phase = s.phase ∧
    regValue dstTail out.basis = regValue (dstTail.take (xs.length - 1)) s.basis + triContrib xs s.basis ∧
    (∀ w, w ∉ dstTail ++ pool → out.basis w = s.basis w) := by
  induction xs generalizing dstTail pool s m with
  | nil =>
    have hdn : dstTail = [] := List.eq_nil_of_length_eq_zero (by simpa using hdst)
    subst hdn; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons ci rest ih =>
    cases rest with
    | nil =>
      have hdn : dstTail = [] := List.eq_nil_of_length_eq_zero (by simpa using hdst)
      subst hdn; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | cons r rs =>
      set L := (r :: rs).length
      have hL : 1 ≤ L := by simp [L]
      have hdst_ge : L + 1 ≤ dstTail.length := by simp [L] at hdst ⊢; omega
      obtain ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool hdst_ge hnd
      set row := dstTail.take (L + 1)
      set rowLo := dstTail.take L
      set rowTop := (dstTail.drop L).headD 0
      set cs := pool.take (L - 1)
      have hlo_len : rowLo.length = L := by simp [rowLo]; omega
      have hrow_len : row.length = L + 1 := by simp [row]; omega
      have hcs_len : cs.length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [cs, List.length_take]; omega
      have htop_mem : rowTop ∈ dstTail.drop L := by
        have hne : dstTail.drop L ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' => simp [rowTop, h]
      have htop0 : s.basis rowTop = false := hhi0 rowTop (by simpa [L] using htop_mem)
      have hcs0 : AllZero cs s.basis := fun w hw => hpool0 w (List.mem_of_mem_take hw)
      have hrow_disj_x : ∀ w ∈ ci :: r :: rs, w ∉ row ++ cs := by
        intro w hw hm
        have hsub : ((ci :: r :: rs) ++ (row ++ cs)).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
          simp only [List.append_assoc]
          exact List.Sublist.append (List.Sublist.refl _)
            ((List.take_sublist _ _).append (List.take_sublist _ _))
        exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
      have hrow_disj_dp : ∀ w ∈ dstTail.drop (L + 1) ++ pool.drop (L - 1), w ∉ row ++ cs := by
        intro w hw hm
        have hperm : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
            (dstTail ++ pool) := by
          have h1 : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
              ((row ++ dstTail.drop (L + 1)) ++ (cs ++ pool.drop (L - 1))) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left row
              ((List.perm_append_comm_assoc cs (dstTail.drop (L + 1)) (pool.drop (L - 1))))
          rwa [List.take_append_drop, List.take_append_drop] at h1
        have hnd_dp : (dstTail ++ pool).Nodup := by
          have hsub : (dstTail ++ pool).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
          exact hsub.nodup hnd
        exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd_dp)).2.2 w hm w hw rfl
      -- Execute one row!
      set rowP := xorWhenFalse ci rowLo ++ addGidneyKeep (r :: rs) rowLo cs ci rowTop ++ xorWhenFalse ci row
      have hrowP_m : measurementCount rowP = 0 := by
        have h1 := xorWhenFalse_counts ci rowLo
        have h2 := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
        have h3 := xorWhenFalse_counts ci row
        simp only [rowP, measurementCount_append]
        simp only [progCounts, Counts.mk.injEq] at h1 h2 h3
        omega
      rw [triRowsKeepMake, run_append, hrowP_m, List.take_zero, List.drop_zero]
      set s0a := run (xorWhenFalse ci rowLo) [] s
      set s0b := run (addGidneyKeep (r :: rs) rowLo cs ci rowTop) [] s0a
      set s1 := run rowP [] s
      have hs1_eq : s1 = run (xorWhenFalse ci row) [] s0b := by
        dsimp only [s1, rowP, s0b, s0a]
        have hm1 : measurementCount (xorWhenFalse ci rowLo) = 0 := by
          have h := xorWhenFalse_counts ci rowLo; simp [progCounts] at h; exact h.2.1
        have hm2 : measurementCount (addGidneyKeep (r :: rs) rowLo cs ci rowTop) = 0 := by
          have h := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
          simp [progCounts] at h; exact h.2.1
        rw [List.append_assoc, run_append, hm1, List.take_zero, List.drop_zero, run_append, hm2,
          List.take_zero, List.drop_zero]
      obtain ⟨hp0a, _, hout0a⟩ := xorWhenFalse_spec ci rowLo hnd_lo s []
      have hval0a := xorWhenFalse_regValue ci rowLo hnd_lo s []
      have hs0a_cs0 : AllZero cs s0a.basis := fun w hw =>
        (hout0a w (fun hm => (List.nodup_append.mp (by
          have hsub : (rowLo ++ cs).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) :=
            List.sublist_append_of_sublist_right ((List.take_sublist _ _).append (List.take_sublist _ _)) |> fun hs => by
              simpa only [List.append_assoc] using hs
          exact hsub.nodup hnd)).2.2 w hm w hw rfl)).trans (hcs0 w hw)
      have htop_not_lo : rowTop ∉ rowLo := by
        have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_row).2
        exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (List.mem_singleton_self _) rfl
      have hs0a_top0 : s0a.basis rowTop = false := (hout0a rowTop htop_not_lo).trans htop0
      have hs0a_ci : s0a.basis ci = s.basis ci := hout0a ci (List.nodup_cons.mp hnd_lo).1
      have hs0a_rest : regValue (r :: rs) s0a.basis = regValue (r :: rs) s.basis :=
        regValue_congr (r :: rs) _ _ (fun w hw => hout0a w (fun hm =>
          hrow_disj_x w (List.mem_cons_of_mem _ hw) (by rw [hrow_eq]; simp [hm])))
      obtain ⟨hp0b, hval0b, hout0b⟩ := addGidneyKeep_spec (r :: rs) rowLo cs ci rowTop
        hlo_len.symm (List.cons_ne_nil _ _) hcs_len hnd_keep s0a [] hs0a_cs0 hs0a_top0
      obtain ⟨hp0c, _, hout0c⟩ := xorWhenFalse_spec ci row hnd_row s0b []
      have hval0c := xorWhenFalse_regValue ci row hnd_row s0b []
      have hs0b_ci : s0b.basis ci = s.basis ci :=
        (hout0b ci (fun hm => hrow_disj_x ci List.mem_cons_self (by rw [hrow_eq]; simp only [List.mem_append] at hm ⊢; tauto))).trans hs0a_ci
      have hs1_ph : s1.phase = s.phase := by rw [hs1_eq]; exact hp0c.trans (hp0b.trans hp0a)
      have hs1_out : ∀ w, w ∉ row ++ cs → s1.basis w = s.basis w := fun w hw => by
        rw [hs1_eq]
        simp only [List.mem_append, not_or] at hw
        rw [hout0c w hw.1,
            hout0b w (fun hm => by rw [hrow_eq] at hw; simp only [List.mem_append, not_or] at hw hm; tauto),
            hout0a w (fun hm => hw.1 (by rw [hrow_eq]; simp [hm]))]
      have hs1_row_val : regValue row s1.basis =
          regValue rowLo s.basis + (if s.basis ci then regValue (r :: rs) s.basis + 1 else 2 ^ L - regValue (r :: rs) s.basis) := by
        rw [hs1_eq, hval0c, hs0b_ci, hrow_len]
        have hrow_v : regValue row s0b.basis = regValue rowLo s0b.basis + 2 ^ L * b2n (s0b.basis rowTop) := by
          rw [hrow_eq, regValue_append, regValue_cons, regValue_nil, hlo_len]; ring
        rw [hrow_v]
        rw [hlo_len] at hval0b
        rw [hval0b, hval0a, hs0a_rest, hs0a_ci, hlo_len]
        have hltA : regValue (r :: rs) s.basis < 2 ^ L := regValue_lt (r :: rs) s.basis
        have hltB : regValue rowLo s.basis < 2 ^ L := hlo_len ▸ regValue_lt rowLo s.basis
        have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, Nat.mul_comm]
        cases hci : s.basis ci <;> simp only [b2n, hci, ↓reduceIte, Bool.false_eq_true] <;> omega
      -- Now run the recursive tail on `s1`!
      have hs1_hi0 : AllZero ((dstTail.drop 2).drop ((r :: rs).length - 1)) s1.basis := by
        intro w hw
        rw [List.drop_drop] at hw
        have heq : 2 + ((r :: rs).length - 1) = L + 1 := by simp [L]; omega
        rw [heq] at hw
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_left _ hw))]
        have hw' : w ∈ dstTail.drop L := by
          have hsub : (dstTail.drop (L + 1)).Sublist (dstTail.drop L) := by
            rw [show L + 1 = L + 1 from rfl, ← List.drop_drop]; exact List.drop_sublist 1 _
          exact hsub.subset hw
        exact hhi0 w (by simpa [L] using hw')
      have hs1_pool0 : AllZero (pool.drop (L - 1)) s1.basis := fun w hw => by
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_right _ hw))]
        exact hpool0 w (List.mem_of_mem_drop hw)
      obtain ⟨hp2, hval2, hout2⟩ := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp [L] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
        hnd_next s1 m hs1_hi0 hs1_pool0
      have htake2_out : ∀ w ∈ dstTail.take 2,
          (run (triRowsKeepMake (r :: rs) (dstTail.drop 2) (pool.drop (L - 1))) m s1).basis w = s1.basis w := by
        intro w hw
        apply hout2 w
        have hnd_dp : (dstTail.take 2 ++ (dstTail.drop 2 ++ pool.drop (L - 1))).Nodup := by
          rw [← List.append_assoc, List.take_append_drop]
          have hsub : (dstTail ++ pool.drop (L - 1)).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              ((List.Sublist.refl _).append (List.drop_sublist _ _))
          exact hsub.nodup hnd
        exact fun hm => (List.nodup_append.mp hnd_dp).2.2 w hw w hm rfl
      have htri_s1 : triContrib (r :: rs) s1.basis = triContrib (r :: rs) s.basis := by
        have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s1.basis w = s.basis w) →
            triContrib l s1.basis = triContrib l s.basis := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as' iht =>
            intro hag
            cases as' with
            | nil => rfl
            | cons a' as'' =>
              simp only [triContrib]
              rw [hag a List.mem_cons_self,
                  regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
                  iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
        exact hcongr (r :: rs) (fun w hw => hs1_out w (hrow_disj_x w (List.mem_cons_of_mem _ hw)))
      refine ⟨hp2.trans hs1_ph, ?_, ?_⟩
      · have hdst_split : dstTail = dstTail.take 2 ++ dstTail.drop 2 := (List.take_append_drop 2 dstTail).symm
        have htake2_len : (dstTail.take 2).length = 2 := by simp; omega
        conv_lhs => arg 1; rw [hdst_split]
        rw [regValue_append, htake2_len, regValue_congr (dstTail.take 2) _ _ htake2_out, hval2, htri_s1]
        have hrow_split : row = dstTail.take 2 ++ (dstTail.drop 2).take (L - 1) := by
          dsimp only [row]
          have h1 : (dstTail.take 2 ++ dstTail.drop 2).take (L + 1) =
              dstTail.take 2 ++ (dstTail.drop 2).take (L - 1) := by
            rw [List.take_append, htake2_len]
            have : L + 1 - 2 = L - 1 := by omega
            rw [this, List.take_of_length_le (by omega)]
          rwa [List.take_append_drop] at h1
        have hrow_v1 : regValue row s1.basis =
            regValue (dstTail.take 2) s1.basis + 4 * regValue ((dstTail.drop 2).take (L - 1)) s1.basis := by
          rw [hrow_split, regValue_append, htake2_len]; norm_num
        simp only [triContrib, List.length_cons, Nat.add_sub_cancel]
        change regValue (dstTail.take 2) s1.basis +
            2 ^ 2 * (regValue ((dstTail.drop 2).take (L - 1)) s1.basis + triContrib (r :: rs) s.basis) =
          regValue rowLo s.basis +
            ((if s.basis ci then regValue (r :: rs) s.basis + 1 else 2 ^ L - regValue (r :: rs) s.basis) +
             4 * triContrib (r :: rs) s.basis)
        omega
      · intro w hw
        simp only [List.mem_append, not_or] at hw
        rw [hout2 w (by simp only [List.mem_append, not_or]; exact ⟨fun hm => hw.1 (List.mem_of_mem_drop hm),
          fun hm => hw.2 (List.mem_of_mem_drop hm)⟩)]
        exact hs1_out w (by simp only [List.mem_append, not_or]; exact ⟨fun hm => hw.1 (List.mem_of_mem_take hm),
          fun hm => hw.2 (List.mem_of_mem_take hm)⟩)

theorem triRowsKeep_cancel (xs dstTail pool : List Wire)
    (hdst : 2 * xs.length - 2 ≤ dstTail.length)
    (hpool : triCarryNeed xs.length ≤ pool.length)
    (hnd : (xs ++ dstTail ++ pool).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hhi0 : AllZero (dstTail.drop (xs.length - 1)) s.basis)
    (hpool0 : AllZero pool s.basis) :
    run (triRowsKeepClear xs dstTail pool) m2 (run (triRowsKeepMake xs dstTail pool) m1 s) = s := by
  induction xs generalizing dstTail pool s m1 m2 with
  | nil => rfl
  | cons ci rest ih =>
    cases rest with
    | nil => rfl
    | cons r rs =>
      set L := (r :: rs).length
      have hL : 1 ≤ L := by simp [L]
      have hdst_ge : L + 1 ≤ dstTail.length := by simp [L] at hdst ⊢; omega
      obtain ⟨hrow_eq, hnd_row, hnd_lo, hnd_keep, hnd_next⟩ :=
        triRow_nodup_helpers ci (r :: rs) dstTail pool hdst_ge hnd
      set row := dstTail.take (L + 1)
      set rowLo := dstTail.take L
      set rowTop := (dstTail.drop L).headD 0
      set cs := pool.take (L - 1)
      have hlo_len : rowLo.length = L := by simp [rowLo]; omega
      have hcs_len : cs.length = L - 1 := by
        have hcn := triCarryNeed_succ L (by omega)
        have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
        simp only [cs, List.length_take]; omega
      have htop_mem : rowTop ∈ dstTail.drop L := by
        have hne : dstTail.drop L ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        cases h : dstTail.drop L with
        | nil => exact absurd h hne
        | cons x xs' => simp [rowTop, h]
      have htop0 : s.basis rowTop = false := hhi0 rowTop (by simpa [L] using htop_mem)
      have hcs0 : AllZero cs s.basis := fun w hw => hpool0 w (List.mem_of_mem_take hw)
      have hrow_disj_dp : ∀ w ∈ dstTail.drop (L + 1) ++ pool.drop (L - 1), w ∉ row ++ cs := by
        intro w hw hm
        have hperm : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
            (dstTail ++ pool) := by
          have h1 : List.Perm ((row ++ cs) ++ (dstTail.drop (L + 1) ++ pool.drop (L - 1)))
              ((row ++ dstTail.drop (L + 1)) ++ (cs ++ pool.drop (L - 1))) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left row
              (List.perm_append_comm_assoc cs (dstTail.drop (L + 1)) (pool.drop (L - 1)))
          rwa [List.take_append_drop, List.take_append_drop] at h1
        have hnd_dp : (dstTail ++ pool).Nodup := by
          have hsub : (dstTail ++ pool).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
          exact hsub.nodup hnd
        exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd_dp)).2.2 w hm w hw rfl
      set rowP := xorWhenFalse ci rowLo ++ addGidneyKeep (r :: rs) rowLo cs ci rowTop ++ xorWhenFalse ci row
      set rowC := xorWhenFalse ci row ++ subGidneyKept0T (r :: rs) rowLo cs ci rowTop ++ xorWhenFalse ci rowLo
      have hrowP_m : measurementCount rowP = 0 := by
        have h1 := xorWhenFalse_counts ci rowLo
        have h2 := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
        have h3 := xorWhenFalse_counts ci row
        simp only [rowP, measurementCount_append]
        simp only [progCounts, Counts.mk.injEq] at h1 h2 h3; omega
      have hmk_eq : triRowsKeepMake (ci :: r :: rs) dstTail pool =
          rowP ++ triRowsKeepMake (r :: rs) (dstTail.drop 2) (pool.drop (L - 1)) := rfl
      have hcl_eq : triRowsKeepClear (ci :: r :: rs) dstTail pool =
          triRowsKeepClear (r :: rs) (dstTail.drop 2) (pool.drop (L - 1)) ++ rowC := rfl
      rw [hmk_eq, hcl_eq,
          run_append (triRowsKeepClear (r :: rs) (dstTail.drop 2) (pool.drop (L - 1))) rowC,
          run_append rowP, hrowP_m, List.take_zero, List.drop_zero]
      set s1 := run rowP [] s
      have hs1_out : ∀ w, w ∉ row ++ cs → s1.basis w = s.basis w := fun w hw => by
        have hm1 : measurementCount (xorWhenFalse ci rowLo) = 0 := by
          have h := xorWhenFalse_counts ci rowLo; simp [progCounts] at h; exact h.2.1
        have hm2 : measurementCount (addGidneyKeep (r :: rs) rowLo cs ci rowTop) = 0 := by
          have h := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
          simp [progCounts] at h; exact h.2.1
        have hstep : s1 = run (xorWhenFalse ci row) []
            (run (addGidneyKeep (r :: rs) rowLo cs ci rowTop) [] (run (xorWhenFalse ci rowLo) [] s)) := by
          dsimp only [s1, rowP]
          rw [List.append_assoc, run_append, hm1, List.take_zero, List.drop_zero,
              run_append, hm2, List.take_zero, List.drop_zero]
        rw [hstep]
        obtain ⟨_, _, ho1⟩ := xorWhenFalse_spec ci rowLo hnd_lo s []
        have htop_not_lo : rowTop ∉ rowLo := by
          have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_row).2
          exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (List.mem_singleton_self _) rfl
        have hs0a_cs0 : AllZero cs (run (xorWhenFalse ci rowLo) [] s).basis := fun u hu =>
          (ho1 u (fun hm => (List.nodup_append.mp (by
            have hsub : (rowLo ++ cs).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
              simp only [List.append_assoc]
              exact List.sublist_append_of_sublist_right ((List.take_sublist _ _).append (List.take_sublist _ _))
            exact hsub.nodup hnd)).2.2 u hm u hu rfl)).trans (hcs0 u hu)
        obtain ⟨_, _, ho2⟩ := addGidneyKeep_spec (r :: rs) rowLo cs ci rowTop hlo_len.symm
          (List.cons_ne_nil _ _) hcs_len hnd_keep _ [] hs0a_cs0 ((ho1 rowTop htop_not_lo).trans htop0)
        obtain ⟨_, _, ho3⟩ := xorWhenFalse_spec ci row hnd_row _ []
        simp only [List.mem_append, not_or] at hw
        rw [ho3 w hw.1,
            ho2 w (fun hm => by rw [hrow_eq] at hw; simp only [List.mem_append, not_or] at hw hm; tauto),
            ho1 w (fun hm => hw.1 (by rw [hrow_eq]; simp [hm]))]
      have hs1_hi0 : AllZero ((dstTail.drop 2).drop ((r :: rs).length - 1)) s1.basis := by
        intro w hw; rw [List.drop_drop] at hw
        have heq : 2 + ((r :: rs).length - 1) = L + 1 := by simp [L]; omega
        rw [heq] at hw
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_left _ hw))]
        have hw' : w ∈ dstTail.drop L := by
          have hsub : (dstTail.drop (L + 1)).Sublist (dstTail.drop L) := by
            rw [← List.drop_drop]; exact List.drop_sublist 1 _
          exact hsub.subset hw
        exact hhi0 w (by simpa [L] using hw')
      have hs1_pool0 : AllZero (pool.drop (L - 1)) s1.basis := fun w hw => by
        rw [hs1_out w (hrow_disj_dp w (List.mem_append_right _ hw))]
        exact hpool0 w (List.mem_of_mem_drop hw)
      have hrec := ih (dstTail.drop 2) (pool.drop (L - 1))
        (by simp [L] at hdst ⊢; omega)
        (by
          have hcn2 := triCarryNeed_succ L (by omega)
          have hp' : triCarryNeed (L + 1) ≤ pool.length := by simpa [L] using hpool
          have htl : (pool.drop (L - 1)).length = pool.length - (L - 1) := List.length_drop
          change triCarryNeed L ≤ (pool.drop (L - 1)).length
          omega)
        hnd_next s1 m1 (m2.take (measurementCount (triRowsKeepClear (r :: rs) (dstTail.drop 2) (pool.drop (L - 1)))))
        hs1_hi0 hs1_pool0
      rw [hrec]
      -- Now cancel `rowC` against `rowP`!
      have hm1 : measurementCount (xorWhenFalse ci rowLo) = 0 := by
        have h := xorWhenFalse_counts ci rowLo; simp [progCounts] at h; exact h.2.1
      have hm2 : measurementCount (addGidneyKeep (r :: rs) rowLo cs ci rowTop) = 0 := by
        have h := addGidneyKeep_counts (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _) hcs_len
        simp [progCounts] at h; exact h.2.1
      have hm3 : measurementCount (xorWhenFalse ci row) = 0 := by
        have h := xorWhenFalse_counts ci row; simp [progCounts] at h; exact h.2.1
      have hstep : s1 = run (xorWhenFalse ci row) []
          (run (addGidneyKeep (r :: rs) rowLo cs ci rowTop) [] (run (xorWhenFalse ci rowLo) [] s)) := by
        dsimp only [s1, rowP]
        rw [List.append_assoc, run_append, hm1, List.take_zero, List.drop_zero,
            run_append, hm2, List.take_zero, List.drop_zero]
      rw [hstep]
      dsimp only [rowC]
      rw [List.append_assoc, run_append, hm3, List.take_zero, List.drop_zero,
          xorWhenFalse_inv ci row hnd_row _ [] [], run_append]
      obtain ⟨_, _, ho1⟩ := xorWhenFalse_spec ci rowLo hnd_lo s []
      have htop_not_lo : rowTop ∉ rowLo := by
        have hnd_r : (rowLo ++ [rowTop]).Nodup := hrow_eq ▸ (List.nodup_cons.mp hnd_row).2
        exact fun hm => (List.nodup_append.mp hnd_r).2.2 rowTop hm rowTop (List.mem_singleton_self _) rfl
      have hs0a_cs0 : AllZero cs (run (xorWhenFalse ci rowLo) [] s).basis := fun u hu =>
        (ho1 u (fun hm => (List.nodup_append.mp (by
          have hsub : (rowLo ++ cs).Sublist ((ci :: r :: rs) ++ dstTail ++ pool) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right ((List.take_sublist _ _).append (List.take_sublist _ _))
          exact hsub.nodup hnd)).2.2 u hm u hu rfl)).trans (hcs0 u hu)
      rw [addGidneyKeep_cancel (r :: rs) rowLo cs ci rowTop hlo_len.symm (List.cons_ne_nil _ _)
            hcs_len hnd_keep _ [] _ hs0a_cs0 ((ho1 rowTop htop_not_lo).trans htop0)]
      exact xorWhenFalse_inv ci rowLo hnd_lo s [] _

/-! ### Full-Held `prawNoTopFullHeld` and `ptriNoTopFullHeld` -/

def ptriNoTopFullHeldMake (xs dstFrom1 pool : List Wire) : Program :=
  match xs with
  | c0 :: c1 :: r2 :: rs =>
      let rest0 := c1 :: r2 :: rs
      let rest1 := r2 :: rs
      let k0 := rest0.length
      let L1 := rest1.length
      let row1 := (dstFrom1.drop 2).take (L1 + 1)
      let row1Lo := (dstFrom1.drop 2).take L1
      let row1Top := (dstFrom1.drop (2 + L1)).headD 0
      let cs1 := pool.take (L1 - 1)
      row0InitLoop c0 rest0 (dstFrom1.take k0) ++
      (xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++
        xorWhenFalse c1 row1) ++
      triRowsKeepMake rest1 (dstFrom1.drop 4) pool
  | _ => []

def ptriNoTopFullHeldClear (xs dstFrom1 pool : List Wire) : Program :=
  match xs with
  | c0 :: c1 :: r2 :: rs =>
      let rest0 := c1 :: r2 :: rs
      let rest1 := r2 :: rs
      let k0 := rest0.length
      let L1 := rest1.length
      let row1 := (dstFrom1.drop 2).take (L1 + 1)
      triRowsKeepClear rest1 (dstFrom1.drop 4) pool ++
      sqRow1Inv0T c0 c1 rest1 row1 ++
      row0InitLoop c0 rest0 (dstFrom1.take k0)
  | _ => []

def ptriNoTopFullHeld_poolUsed (k : Nat) : Nat := triCarryNeed (k - 2)

theorem ptriNoTopFullHeldMake_counts (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 2)) ≤ pool.length) :
    progCounts (ptriNoTopFullHeldMake xs dstFrom1 pool) =
      Counts.add
        (Counts.add ⟨0, 0, 3 * (xs.length - 1)⟩
          (Counts.add (Counts.add ⟨0, 0, 2 * (xs.length - 2)⟩
            (addGidneyCnt (xs.length - 2) (xs.length - 2) true true))
            ⟨0, 0, 2 * (xs.length - 1)⟩))
        ⟨triTofNeed (xs.length - 2), 0,
         10 * triTofNeed (xs.length - 2) + 2 * (xs.length - 3)⟩ := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rw [this] at hpool; omega
  have h0len : rest0.length = (dstFrom1.take rest0.length).length := by simp [hr0_l, hdst]; omega
  have hlo_len : ((dstFrom1.drop 2).take rest1.length).length = rest1.length := by
    simp [hr1_l, hdst]; omega
  have hrow_len : ((dstFrom1.drop 2).take (rest1.length + 1)).length = rest1.length + 1 := by
    simp [hr1_l, hdst]; omega
  have hcs_len : (pool.take (rest1.length - 1)).length = rest1.length - 1 := by
    simp only [List.length_take]; omega
  rw [ptriNoTopFullHeldMake, progCounts_append, progCounts_append, progCounts_append, progCounts_append,
    row0InitLoop_counts c0 rest0 _ h0len, xorWhenFalse_counts,
    addGidney_counts rest1 _ _ (some c1) (some _) (by rw [hlo_len, hcs_len]),
    xorWhenFalse_counts,
    triRowsKeepMake_counts rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hpool_r]
  dsimp only [rest1] at hlo_len hrow_len
  simp only [hlo_len, hrow_len, Option.isSome_some]
  rfl

theorem ptriNoTopFullHeldClear_counts (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : triCarryNeed (xs.length - 2) ≤ pool.length) :
    progCounts (ptriNoTopFullHeldClear xs dstFrom1 pool) =
      Counts.add
        (Counts.add ⟨0, triTofNeed (xs.length - 2),
          10 * triTofNeed (xs.length - 2) + 2 * (xs.length - 3)⟩
          (if xs.length - 2 = 1 then ⟨0, 1, 10⟩ else ⟨0, xs.length - 2, 17 * (xs.length - 2) - 5⟩))
        ⟨0, 0, 3 * (xs.length - 1)⟩ := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rwa [this] at hpool
  have h0len : rest0.length = (dstFrom1.take rest0.length).length := by simp [hr0_l, hdst]; omega
  have hrow_len : ((dstFrom1.drop 2).take (rest1.length + 1)).length = rest1.length + 1 := by
    simp [hr1_l, hdst]; omega
  rw [ptriNoTopFullHeldClear, progCounts_append, progCounts_append,
    triRowsKeepClear_counts rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hpool_r,
    sqRow1Inv0T_counts c0 c1 rest1 _ hrow_len (List.cons_ne_nil _ _),
    row0InitLoop_counts c0 rest0 _ h0len]
  rfl

theorem ptriNoTopFullHeldMake_wires (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2) :
    wires (ptriNoTopFullHeldMake xs dstFrom1 pool) ⊆ (xs ++ dstFrom1 ++ pool).toFinset := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  have htop_mem : (dstFrom1.drop (2 + rest1.length)).headD 0 ∈ dstFrom1 := by
    have hne : dstFrom1.drop (2 + rest1.length) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hr1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + rest1.length) with
    | nil => exact absurd h hne
    | cons x xs' => simp only [List.headD_cons]; exact List.mem_of_mem_drop (h ▸ List.mem_cons_self)
  intro u hu
  rw [ptriNoTopFullHeldMake] at hu
  simp only [wires_append, Finset.mem_union] at hu
  rcases hu with (h0 | ((h1a | h1b) | h1c)) | h2
  · have hm := row0InitLoop_wires c0 rest0 (dstFrom1.take rest0.length) h0
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hr | hd
    · left; left; left; rfl
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_take hd
  · have hm := xorWhenFalse_wires c1 ((dstFrom1.drop 2).take rest1.length) h1a
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hd
    · left; left; right; exact List.mem_cons_self
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := addGidney_wires rest1 ((dstFrom1.drop 2).take rest1.length)
      (pool.take (rest1.length - 1)) (some c1) (some ((dstFrom1.drop (2 + rest1.length)).headD 0)) h1b
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.toList_some,
      List.mem_singleton, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with ((((hr | hd) | hp) | rfl) | rfl)
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
    · right; exact List.mem_of_mem_take hp
    · left; left; right; exact List.mem_cons_self
    · left; right; exact htop_mem
  · have hm := xorWhenFalse_wires c1 ((dstFrom1.drop 2).take (rest1.length + 1)) h1c
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hd
    · left; left; right; exact List.mem_cons_self
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := triRowsKeepMake_wires rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) h2
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (hr | hd) | hp
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop hd
    · right; exact hp

theorem ptriNoTopFullHeldClear_wires (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2) :
    wires (ptriNoTopFullHeldClear xs dstFrom1 pool) ⊆ (xs ++ dstFrom1 ++ pool).toFinset := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  intro u hu
  rw [ptriNoTopFullHeldClear] at hu
  simp only [wires_append, Finset.mem_union] at hu
  rcases hu with (h2 | h1) | h0
  · have hm := triRowsKeepClear_wires rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) h2
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with (hr | hd) | hp
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop hd
    · right; exact hp
  · have hm := sqRow1Inv0T_wires c0 c1 rest1 ((dstFrom1.drop 2).take (rest1.length + 1)) h1
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | rfl | hr | hd
    · left; left; left; rfl
    · left; left; right; exact List.mem_cons_self
    · left; left; right; right; exact hr
    · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
  · have hm := row0InitLoop_wires c0 rest0 (dstFrom1.take rest0.length) h0
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with rfl | hr | hd
    · left; left; left; rfl
    · left; left; right; exact hr
    · left; right; exact List.mem_of_mem_take hd

private theorem take_append_drop_headD {α : Type*} [Inhabited α] (l : List α) (n : Nat)
    (hn : n + 1 ≤ l.length) :
    l.take (n + 1) = l.take n ++ [(l.drop n).headD default] := by
  have hne : l.drop n ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  cases h : l.drop n with
  | nil => exact absurd h hne
  | cons x xs' =>
    simp only [List.headD_cons]
    have hsp : l = l.take n ++ x :: xs' := by rw [← h, List.take_append_drop]
    have hlen : (l.take n).length = n := by simp; omega
    conv_lhs => rw [hsp, List.take_append]
    rw [hlen]; simp [Nat.add_sub_cancel_left]

theorem ptriNoTopFullHeldMake_physical (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup) :
    GatePhysical (ptriNoTopFullHeldMake xs dstFrom1 pool) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_helpers c1 rest1 (dstFrom1.drop 2) pool (by simp [hr1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop rest1.length).headD 0 = (dstFrom1.drop (2 + rest1.length)).headD 0 := by
    rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_add1 : (rest1 ++ (dstFrom1.drop 2).take rest1.length ++ pool.take (rest1.length - 1) ++
      (some c1).toList ++ (some ((dstFrom1.drop (2 + rest1.length)).headD 0)).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup := by
    have hsub : (rest1 ++ dstFrom1.drop 4 ++ pool).Sublist ((c0 :: c1 :: rest1) ++ dstFrom1 ++ pool) :=
      (((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 (c1 :: rest1))).append
        (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)
    exact hsub.nodup hnd
  exact gatePhysical_append
    (gatePhysical_append
      (row0InitLoop_physical c0 rest0 _ hnd0)
      (gatePhysical_append
        (gatePhysical_append (xorWhenFalse_physical c1 _ (List.nodup_cons.mp hnd_lo1).1)
          (addGidney_physical _ _ _ _ _ hnd_add1))
        (xorWhenFalse_physical c1 _ (List.nodup_cons.mp hnd_row1).1)))
    (triRowsKeepMake_physical rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hnd2)

theorem ptriNoTopFullHeldClear_physical (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup) :
    GatePhysical (ptriNoTopFullHeldClear xs dstFrom1 pool) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr1_l : rest1.length = rs.length + 1 := rfl
  rw [hxs_l] at hdst
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take rest0.length)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd1 : (c0 :: c1 :: (rest1 ++ (dstFrom1.drop 2).take (rest1.length + 1))).Nodup := by
    have hsub : (c0 :: c1 :: (rest1 ++ (dstFrom1.drop 2).take (rest1.length + 1))).Sublist
        ((c0 :: c1 :: rest1) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        (((List.take_sublist _ _).trans (List.drop_sublist 2 dstFrom1)).trans (List.sublist_append_left _ _))))
    exact hsub.nodup hnd
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 (c1 :: rest1))).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  exact gatePhysical_append
    (gatePhysical_append
      (triRowsKeepClear_physical rest1 (dstFrom1.drop 4) pool (by simp [hr1_l, hdst]; omega) hnd2)
      (sqRow1Inv0T_physical c0 c1 rest1 _ hnd1))
    (row0InitLoop_physical c0 rest0 _ hnd0)

theorem ptriNoTopFullHeld_spec (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 2)) ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hdst0 : AllZero dstFrom1 s.basis) (hpool0 : AllZero pool s.basis) :
    let out := run (ptriNoTopFullHeldMake xs dstFrom1 pool) m s
    out.phase = s.phase ∧
    2 * regValue dstFrom1 out.basis + 2 + 2 ^ xs.length * regValue xs s.basis =
      regValue xs s.basis * regValue xs s.basis + regValue xs s.basis +
        2 ^ xs.length * (2 ^ (xs.length - 1) - 1) ∧
    (∀ w, w ∉ dstFrom1 ++ pool → out.basis w = s.basis w) := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  set k0 := rest0.length
  set L1 := rest1.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  have hL1_l : L1 = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rw [this] at hpool; omega
  set row1 := (dstFrom1.drop 2).take (L1 + 1)
  set row1Lo := (dstFrom1.drop 2).take L1
  set row1Top := (dstFrom1.drop (2 + L1)).headD 0
  set cs1 := pool.take (L1 - 1)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take k0)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_helpers c1 rest1 (dstFrom1.drop 2) pool (by simp [hL1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop L1).headD 0 = row1Top := by
    dsimp only [row1Top]; rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_add1 : (rest1 ++ row1Lo ++ cs1 ++ (some c1).toList ++ (some row1Top).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 rest0)).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  have hm0 : measurementCount (row0InitLoop c0 rest0 (dstFrom1.take k0)) = 0 :=
    row0InitLoop_meas c0 rest0 _ (by simp [hk0_l, hr0_l, hdst]; omega)
  rw [ptriNoTopFullHeldMake, List.append_assoc, run_append, hm0, List.take_zero, List.drop_zero, run_append]
  set s1 := run (row0InitLoop c0 rest0 (dstFrom1.take k0)) [] s
  obtain ⟨hp1, hout1, _, hval1⟩ := row0InitLoop_spec c0 rest0 (dstFrom1.take k0)
    (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s [] (fun w hw => hdst0 w (List.mem_of_mem_take hw))
  set row1P := xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1
  set s2 := run row1P (m.take (measurementCount row1P)) s1
  -- Evaluate row1P on s1!
  have hmx_lo : measurementCount (xorWhenFalse c1 row1Lo) = 0 := by
    have h := xorWhenFalse_counts c1 row1Lo; simp [progCounts] at h; exact h.2.1
  have hmx_row : measurementCount (xorWhenFalse c1 row1) = 0 := by
    have h := xorWhenFalse_counts c1 row1; simp [progCounts] at h; exact h.2.1
  have hs2_eq : s2 = run (xorWhenFalse c1 row1) []
      (run (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) (m.take (measurementCount row1P))
        (run (xorWhenFalse c1 row1Lo) [] s1)) := by
    dsimp only [s2, row1P]
    rw [List.append_assoc, run_append, hmx_lo, List.take_zero, List.drop_zero, run_append]
    have hmt : measurementCount (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) =
        measurementCount row1P := by
      simp only [row1P, measurementCount_append, hmx_lo, hmx_row]; omega
    have hmt' : measurementCount (xorWhenFalse c1 row1Lo ++ (addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1)) =
        measurementCount row1P := by
      simp only [row1P, measurementCount_append]; omega
    rw [hmt, hmt', List.take_take, Nat.min_self, ← run_take (xorWhenFalse c1 row1), hmx_row, List.take_zero]
  have hlo1_len : row1Lo.length = L1 := by simp [row1Lo, hL1_l, hdst]; omega
  have hrow1_len : row1.length = L1 + 1 := by simp [row1, hL1_l, hdst]; omega
  have hcs1_len : cs1.length = L1 - 1 := by
    simp only [cs1, List.length_take]; omega
  have hdisj_dst_pool : ∀ w ∈ pool, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hm w hw rfl
  have hdisj_x_dst : ∀ w ∈ c0 :: rest0, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : ((c0 :: rest0) ++ dstFrom1).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
      List.sublist_append_left _ _
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
  have hs1_pool0 : AllZero pool s1.basis := fun w hw =>
    (hout1 w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_take hm))).trans (hpool0 w hw)
  have hs1_cs10 : AllZero cs1 s1.basis := fun w hw => hs1_pool0 w (List.mem_of_mem_take hw)
  have htop_not_k0 : row1Top ∉ dstFrom1.take k0 := by
    have htop_in : row1Top ∈ dstFrom1.drop k0 := by
      have hne : dstFrom1.drop (2 + L1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
      have hsub : (dstFrom1.drop (2 + L1)).Sublist (dstFrom1.drop k0) := by
        have heq : 2 + L1 = k0 + 1 := by omega
        rw [heq, ← List.drop_drop]; exact List.drop_sublist 1 _
      cases h : dstFrom1.drop (2 + L1) with
      | nil => exact absurd h hne
      | cons x xs' => exact hsub.subset (by simp [row1Top, h])
    have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
      rw [List.take_append_drop]
      have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
        (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 row1Top hm row1Top htop_in rfl
  have hs1_top0 : s1.basis row1Top = false := (hout1 row1Top htop_not_k0).trans (by
    have hne : dstFrom1.drop (2 + L1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + L1) with
    | nil => exact absurd h hne
    | cons x xs' =>
      have hrt : row1Top = x := by simp [row1Top, h]
      rw [hrt]; exact hdst0 x (List.mem_of_mem_drop (h ▸ List.mem_cons_self)))
  set s1a := run (xorWhenFalse c1 row1Lo) [] s1
  obtain ⟨hp1a, _, hout1a⟩ := xorWhenFalse_spec c1 row1Lo hnd_lo1 s1 []
  have hval1a := xorWhenFalse_regValue c1 row1Lo hnd_lo1 s1 []
  have htop_not_lo1 : row1Top ∉ row1Lo := by
    have hnd_r : (row1Lo ++ [row1Top]).Nodup := hrow1_eq ▸ (List.nodup_cons.mp hnd_row1).2
    exact fun hm => (List.nodup_append.mp hnd_r).2.2 row1Top hm row1Top (List.mem_singleton_self _) rfl
  set s1b := run (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) (m.take (measurementCount row1P)) s1a
  obtain ⟨hp1b, hval1b, hout1b⟩ := addGidney_spec rest1 row1Lo cs1 (some c1) (some row1Top) hnd_add1
    (by intro h; rw [h] at hlo1_len; simp [hL1_l] at hlo1_len) (by omega) (by omega) s1a _
    (fun w hw => (hout1a w (fun hm => hdisj_dst_pool w (List.mem_of_mem_take hw)
      (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hs1_cs10 w hw))
    (fun co hce => by injection hce with hce; subst hce; exact (hout1a row1Top htop_not_lo1).trans hs1_top0)
  dsimp only at hval1b
  obtain ⟨hp1c, _, hout1c⟩ := xorWhenFalse_spec c1 row1 hnd_row1 s1b []
  have hval1c := xorWhenFalse_regValue c1 row1 hnd_row1 s1b []
  have hs2_ph : s2.phase = s.phase := by rw [hs2_eq]; exact hp1c.trans (hp1b.trans (hp1a.trans hp1))
  have hs2_out : ∀ w, w ∉ row1 → s2.basis w = s1.basis w := fun w hw => by
    have hw_sp : w ∉ row1Lo ++ [row1Top] := by
      dsimp only [row1, row1Lo] at hw ⊢; rwa [← hrow1_eq]
    rw [hs2_eq, hout1c w hw, hout1b w (by simpa only [Option.toList_some] using hw_sp),
        hout1a w (fun hm => hw_sp (List.mem_append_left _ hm))]
  have hs1_c1 : s1.basis c1 = s.basis c1 := hout1 c1 (fun hm => hdisj_x_dst c1 (by simp [rest0]) (List.mem_of_mem_take hm))
  have hs1_rest1 : regValue rest1 s1.basis = regValue rest1 s.basis :=
    regValue_congr rest1 _ _ (fun w hw => hout1 w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto) (List.mem_of_mem_take hm)))
  have hs1a_c1 : s1a.basis c1 = s.basis c1 := (hout1a c1 (List.nodup_cons.mp hnd_lo1).1).trans hs1_c1
  have hs1a_rest1 : regValue rest1 s1a.basis = regValue rest1 s.basis :=
    (regValue_congr rest1 _ _ (fun w hw => hout1a w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto)
      (List.mem_of_mem_drop (List.mem_of_mem_take hm))))).trans hs1_rest1
  have hs1b_c1 : s1b.basis c1 = s.basis c1 :=
    (hout1b c1 (fun hm => hdisj_x_dst c1 (by simp [rest0]) (by
      rw [Option.toList_some] at hm
      have hm' : c1 ∈ row1 := by dsimp only [row1, row1Lo] at hm ⊢; rwa [hrow1_eq]
      exact List.mem_of_mem_drop (List.mem_of_mem_take hm')))).trans hs1a_c1
  have hs2_row1_val : regValue row1 s2.basis =
      regValue row1Lo s1.basis +
        (if s.basis c1 then regValue rest1 s.basis + 1 else 2 ^ L1 - regValue rest1 s.basis) := by
    rw [hs2_eq, hval1c, hs1b_c1, hrow1_len]
    have hrv : regValue row1 s1b.basis = regValue row1Lo s1b.basis + 2 ^ L1 * b2n (s1b.basis row1Top) := by
      have hre : row1 = row1Lo ++ [row1Top] := hrow1_eq
      rw [hre, regValue_append, regValue_cons, regValue_nil, hlo1_len]; ring
    rw [hrv]
    rw [hlo1_len] at hval1b
    rw [hval1b, hval1a, hs1a_rest1, hs1a_c1, hs1_c1, hlo1_len]
    have hltA : regValue rest1 s.basis < 2 ^ L1 := regValue_lt rest1 s.basis
    have hltB : regValue row1Lo s1.basis < 2 ^ L1 := hlo1_len ▸ regValue_lt row1Lo s1.basis
    have hpow : 2 ^ (L1 + 1) = 2 * 2 ^ L1 := by rw [pow_succ, Nat.mul_comm]
    cases hc1 : s.basis c1 <;> simp [b2n, hc1] <;> omega
  -- Now run `triRowsKeepMake rest1 (dstFrom1.drop 4) pool` on `s2`!
  have hs2_hi0 : AllZero ((dstFrom1.drop 4).drop (L1 - 1)) s2.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have hw_not_r1 : w ∉ row1 := by
      have hnd_d : ((dstFrom1.drop 2).take (L1 + 1) ++ (dstFrom1.drop 2).drop (L1 + 1)).Nodup := by
        rw [List.take_append_drop]
        have hsub : (dstFrom1.drop 2).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.drop_sublist 2 dstFrom1)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ (dstFrom1.drop 2).drop (L1 + 1) := by
        rw [List.drop_drop]; simpa only [show 2 + (L1 + 1) = 4 + (L1 - 1) by omega] using hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hs2_out w hw_not_r1]
    have hw_not_k0 : w ∉ dstFrom1.take k0 := by
      have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
        rw [List.take_append_drop]
        have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ dstFrom1.drop k0 := by
        have hsub : (dstFrom1.drop (4 + (L1 - 1))).Sublist (dstFrom1.drop k0) := by
          have heq : 4 + (L1 - 1) = k0 + 2 := by omega
          rw [heq, ← List.drop_drop]; exact List.drop_sublist 2 _
        exact hsub.subset hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hout1 w hw_not_k0]; exact hdst0 w (List.mem_of_mem_drop hw)
  have hs2_pool0 : AllZero pool s2.basis := fun w hw => by
    rw [hs2_out w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    exact hs1_pool0 w hw
  obtain ⟨hp3, hval3, hout3⟩ := triRowsKeep_spec rest1 (dstFrom1.drop 4) pool
    (by simp [hL1_l, hdst]; omega) hpool_r hnd2 s2 _ hs2_hi0 hs2_pool0
  have htake4_out : ∀ w ∈ dstFrom1.take 4,
      (run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m.drop (measurementCount row1P)) s2).basis w = s2.basis w := by
    intro w hw; apply hout3 w
    have hnd_dp : (dstFrom1.take 4 ++ (dstFrom1.drop 4 ++ pool)).Nodup := by
      rw [← List.append_assoc, List.take_append_drop]
      have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
        simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_dp).2.2 w hw w hm rfl
  have htake2_s2 : ∀ w ∈ dstFrom1.take 2, s2.basis w = s1.basis w := by
    intro w hw; apply hs2_out w
    have hnd_d : (dstFrom1.take 2 ++ dstFrom1.drop 2).Nodup := by
      rw [List.take_append_drop]
      have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
        (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hw w (List.mem_of_mem_take hm) rfl
  have htri_s2 : triContrib rest1 s2.basis = triContrib rest1 s.basis := by
    have hcongr : ∀ (l : List Wire), (∀ w ∈ l, s2.basis w = s.basis w) →
        triContrib l s2.basis = triContrib l s.basis := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a as' iht =>
        intro hag; cases as' with
        | nil => rfl
        | cons a' as'' =>
          simp only [triContrib]
          rw [hag a List.mem_cons_self,
              regValue_congr (a' :: as'') _ _ (fun w hw => hag w (List.mem_cons_of_mem _ hw)),
              iht (fun w hw => hag w (List.mem_cons_of_mem _ hw))]
    exact hcongr rest1 (fun w hw =>
      (hs2_out w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto) (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans
      (hout1 w (fun hm => hdisj_x_dst w (by simp [rest0, rest1] at hw ⊢; tauto) (List.mem_of_mem_take hm))))
  refine ⟨hp3.trans hs2_ph, ?_, ?_⟩
  · -- Compute exact `regValue dstFrom1`!
    have hdst_sp : dstFrom1 = dstFrom1.take 2 ++ dstFrom1.drop 2 := (List.take_append_drop 2 dstFrom1).symm
    have hd2_sp : dstFrom1.drop 2 = (dstFrom1.drop 2).take 2 ++ dstFrom1.drop 4 := by
      have := (List.take_append_drop 2 (dstFrom1.drop 2)).symm; rwa [List.drop_drop] at this
    have ht4_sp : dstFrom1.take 4 = dstFrom1.take 2 ++ (dstFrom1.drop 2).take 2 := by
      have h1 : (dstFrom1.take 2 ++ dstFrom1.drop 2).take 4 =
          dstFrom1.take 2 ++ (dstFrom1.drop 2).take 2 := by
        rw [List.take_append, List.length_take_of_le (by omega),
            List.take_of_length_le (by simp)]
      rwa [List.take_append_drop] at h1
    have ht2_len : (dstFrom1.take 2).length = 2 := by simp [hdst]; omega
    have ht2b_len : ((dstFrom1.drop 2).take 2).length = 2 := by simp [hdst]; omega
    have hrv_out : regValue dstFrom1
        (run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m.drop (measurementCount row1P)) s2).basis =
        regValue (dstFrom1.take 2) s1.basis + 4 * regValue row1 s2.basis + 16 * triContrib rest1 s.basis := by
      have hsp4 : dstFrom1 = dstFrom1.take 4 ++ dstFrom1.drop 4 := (List.take_append_drop 4 dstFrom1).symm
      have ht4_len : (dstFrom1.take 4).length = 4 := by simp [hdst]; omega
      conv_lhs => arg 1; rw [hsp4]
      rw [regValue_append, ht4_len, regValue_congr (dstFrom1.take 4) _ _ htake4_out, hval3, htri_s2,
          ht4_sp, regValue_append, ht2_len, regValue_congr (dstFrom1.take 2) _ _ htake2_s2]
      have hrow1_sp : row1 = (dstFrom1.drop 2).take 2 ++ (dstFrom1.drop 4).take (L1 - 1) := by
        dsimp only [row1]
        have h1 : ((dstFrom1.drop 2).take 2 ++ dstFrom1.drop 4).take (L1 + 1) =
            (dstFrom1.drop 2).take 2 ++ (dstFrom1.drop 4).take (L1 - 1) := by
          rw [List.take_append, ht2b_len, List.take_of_length_le (by omega)]
          have : L1 + 1 - 2 = L1 - 1 := by omega
          rw [this]
        rwa [← hd2_sp] at h1
      have hrv_r1 : regValue row1 s2.basis =
          regValue ((dstFrom1.drop 2).take 2) s2.basis + 4 * regValue ((dstFrom1.drop 4).take (L1 - 1)) s2.basis := by
        rw [hrow1_sp, regValue_append, ht2b_len]; norm_num
      dsimp only [L1] at hrv_r1
      have : 2 ^ 2 = 4 := rfl
      have : 2 ^ 4 = 16 := rfl
      omega
    have hrow1Lo_val : regValue (dstFrom1.take k0) s1.basis =
        regValue (dstFrom1.take 2) s1.basis + 4 * regValue row1Lo s1.basis := by
      have hk0_sp : dstFrom1.take k0 = dstFrom1.take 2 ++ (dstFrom1.drop 2).take (L1 - 1) := by
        have h1 : (dstFrom1.take 2 ++ dstFrom1.drop 2).take k0 =
            dstFrom1.take 2 ++ (dstFrom1.drop 2).take (L1 - 1) := by
          rw [List.take_append, ht2_len, List.take_of_length_le (by omega)]
          have : k0 - 2 = L1 - 1 := by omega
          rw [this]
        rwa [List.take_append_drop] at h1
      have hlo_sp : row1Lo = (dstFrom1.drop 2).take (L1 - 1) ++ [(dstFrom1.drop k0).headD 0] := by
        dsimp only [row1Lo]
        have h1 := take_append_drop_headD (dstFrom1.drop 2) (L1 - 1) (by simp [hL1_l, hdst]; omega)
        have h2 : L1 - 1 + 1 = L1 := by omega
        have h3 : 2 + (L1 - 1) = k0 := by omega
        rw [h2, List.drop_drop, h3] at h1
        exact h1
      have hlast_zero : s1.basis ((dstFrom1.drop k0).headD 0) = false := by
        have hmem : (dstFrom1.drop k0).headD 0 ∈ dstFrom1.drop k0 := by
          have hne : dstFrom1.drop k0 ≠ [] := by
            intro h; have := congrArg List.length h; simp [hk0_l, hdst] at this; omega
          cases h : dstFrom1.drop k0 with
          | nil => exact absurd h hne
          | cons x xs' => simp [h]
        have hnot : (dstFrom1.drop k0).headD 0 ∉ dstFrom1.take k0 := by
          have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
            rw [List.take_append_drop]
            have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
              (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
            exact hsub.nodup hnd
          exact fun hm => (List.nodup_append.mp hnd_d).2.2 _ hm _ hmem rfl
        rw [hout1 _ hnot]; exact hdst0 _ (List.mem_of_mem_drop hmem)
      rw [hk0_sp, regValue_append, ht2_len, hlo_sp, regValue_append, regValue_cons, regValue_nil,
          hlast_zero]
      simp [b2n]
    have htot : regValue dstFrom1
        (run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m.drop (measurementCount row1P)) s2).basis + 1 =
        triContrib (c0 :: rest0) s.basis := by
      rw [hrv_out, hs2_row1_val]
      have h1 : regValue (dstFrom1.take k0) s1.basis + 1 =
          if s.basis c0 then regValue rest0 s.basis + 1 else 2 ^ k0 - regValue rest0 s.basis := by
        rw [hval1]
        have hlt : regValue rest0 s.basis < 2 ^ rest0.length := regValue_lt rest0 s.basis
        have hpos : 1 ≤ 2 ^ rest0.length := Nat.one_le_two_pow
        change (if s.basis c0 = true then regValue rest0 s.basis else 2 ^ rest0.length - 1 - regValue rest0 s.basis) + 1 =
          if s.basis c0 = true then regValue rest0 s.basis + 1 else 2 ^ rest0.length - regValue rest0 s.basis
        cases s.basis c0
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
      have htc : triContrib (c0 :: rest0) s.basis =
          (if s.basis c0 then regValue rest0 s.basis + 1 else 2 ^ k0 - regValue rest0 s.basis) +
            4 * ((if s.basis c1 then regValue rest1 s.basis + 1 else 2 ^ L1 - regValue rest1 s.basis) +
                 4 * triContrib rest1 s.basis) := by
        simp only [rest0, rest1, k0, L1, triContrib]
      omega
    have htri_id := two_mul_triContrib (c0 :: rest0) s.basis (by simp)
    dsimp only [rest0, rest1] at htot htri_id ⊢
    omega
  · intro w hw
    simp only [List.mem_append, not_or] at hw
    rw [hout3 w (by simp only [List.mem_append, not_or]; exact ⟨fun hm => hw.1 (List.mem_of_mem_drop hm), hw.2⟩),
        hs2_out w (fun hm => hw.1 (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
        hout1 w (fun hm => hw.1 (List.mem_of_mem_take hm))]

theorem ptriNoTopFullHeld_cancel (xs dstFrom1 pool : List Wire)
    (hge : 3 ≤ xs.length) (hdst : dstFrom1.length = 2 * xs.length - 2)
    (hpool : max (xs.length - 3) (triCarryNeed (xs.length - 2)) ≤ pool.length)
    (hnd : (xs ++ dstFrom1 ++ pool).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hdst0 : AllZero dstFrom1 s.basis) (hpool0 : AllZero pool s.basis) :
    run (ptriNoTopFullHeldClear xs dstFrom1 pool) m2
      (run (ptriNoTopFullHeldMake xs dstFrom1 pool) m1 s) = s := by
  rcases xs with _ | ⟨c0, _ | ⟨c1, _ | ⟨r2, rs⟩⟩⟩ <;> simp at hge
  set rest0 := c1 :: r2 :: rs
  set rest1 := r2 :: rs
  set k0 := rest0.length
  set L1 := rest1.length
  have hxs_l : (c0 :: rest0).length = rs.length + 3 := rfl
  have hr0_l : rest0.length = rs.length + 2 := rfl
  have hk0_l : k0 = rs.length + 2 := rfl
  have hL1_l : L1 = rs.length + 1 := rfl
  rw [hxs_l] at hdst hpool
  have hpool_r : triCarryNeed rest1.length ≤ pool.length := by
    have : rs.length + 3 - 2 = rest1.length := by omega
    rw [this] at hpool; omega
  set row1 := (dstFrom1.drop 2).take (L1 + 1)
  set row1Lo := (dstFrom1.drop 2).take L1
  set row1Top := (dstFrom1.drop (2 + L1)).headD 0
  set cs1 := pool.take (L1 - 1)
  have hnd0 : (c0 :: (rest0 ++ dstFrom1.take k0)).Nodup := by
    have hsub : (c0 :: (rest0 ++ dstFrom1.take k0)).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        ((List.take_sublist _ _).trans (List.sublist_append_left _ _)))
    exact hsub.nodup hnd
  have hnd_r1_base : ((c1 :: rest1) ++ dstFrom1.drop 2 ++ pool).Nodup :=
    (((List.sublist_cons_self c0 rest0).append (List.drop_sublist 2 dstFrom1)).append
      (List.Sublist.refl pool)).nodup hnd
  obtain ⟨hrow1_eq, hnd_row1, hnd_lo1, hnd_keep1, _⟩ :=
    triRow_nodup_helpers c1 rest1 (dstFrom1.drop 2) pool (by simp [hL1_l, hdst]; omega) hnd_r1_base
  have htop_eq : ((dstFrom1.drop 2).drop L1).headD 0 = row1Top := by
    dsimp only [row1Top]; rw [List.drop_drop]
  rw [htop_eq] at hrow1_eq hnd_keep1
  have hnd_inv1 : (c0 :: c1 :: (rest1 ++ row1 ++ cs1)).Nodup := by
    have hsub : (c0 :: c1 :: (rest1 ++ row1 ++ cs1)).Sublist ((c0 :: c1 :: rest1) ++ dstFrom1 ++ pool) := by
      simp only [List.cons_append, List.append_assoc]
      exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.append (List.Sublist.refl _)
        (((List.take_sublist _ _).trans (List.drop_sublist 2 dstFrom1)).append (List.take_sublist _ _))))
    exact hsub.nodup hnd
  have hnd2 : (rest1 ++ dstFrom1.drop 4 ++ pool).Nodup :=
    ((((List.sublist_cons_self c1 rest1).trans (List.sublist_cons_self c0 rest0)).append
      (List.drop_sublist 4 dstFrom1)).append (List.Sublist.refl pool)).nodup hnd
  have hm0 : measurementCount (row0InitLoop c0 rest0 (dstFrom1.take k0)) = 0 :=
    row0InitLoop_meas c0 rest0 _ (by simp [hk0_l, hr0_l, hdst]; omega)
  set p0 := row0InitLoop c0 rest0 (dstFrom1.take k0)
  set row1P := xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1
  set s1 := run p0 [] s
  set s2 := run row1P (m1.take (measurementCount row1P)) s1
  have hmk_split : run (ptriNoTopFullHeldMake (c0 :: rest0) dstFrom1 pool) m1 s =
      run (triRowsKeepMake rest1 (dstFrom1.drop 4) pool) (m1.drop (measurementCount row1P)) s2 := by
    rw [ptriNoTopFullHeldMake, List.append_assoc, run_append, hm0, List.take_zero, List.drop_zero, run_append]
  rw [hmk_split, ptriNoTopFullHeldClear, List.append_assoc, run_append]
  -- Show `s2` satisfies `hi0` and `pool0` for `triRowsKeep_cancel`!
  obtain ⟨_, hout1, hbits1, _⟩ := row0InitLoop_spec c0 rest0 (dstFrom1.take k0)
    (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s [] (fun w hw => hdst0 w (List.mem_of_mem_take hw))
  have hdisj_dst_pool : ∀ w ∈ pool, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : (dstFrom1 ++ pool).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) := by
      simp only [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hm w hw rfl
  have hdisj_x_dst : ∀ w ∈ c0 :: rest0, w ∉ dstFrom1 := fun w hw hm => by
    have hsub : ((c0 :: rest0) ++ dstFrom1).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
      List.sublist_append_left _ _
    exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 w hw w hm rfl
  have hs1_pool0 : AllZero pool s1.basis := fun w hw =>
    (hout1 w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_take hm))).trans (hpool0 w hw)
  have hmx_lo : measurementCount (xorWhenFalse c1 row1Lo) = 0 := by
    have h := xorWhenFalse_counts c1 row1Lo; simp [progCounts] at h; exact h.2.1
  have hmx_row : measurementCount (xorWhenFalse c1 row1) = 0 := by
    have h := xorWhenFalse_counts c1 row1; simp [progCounts] at h; exact h.2.1
  have hnd_add1 : (rest1 ++ row1Lo ++ cs1 ++ (some c1).toList ++ (some row1Top).toList).Nodup := by
    simpa only [Option.toList_some, List.append_assoc] using hnd_keep1
  have hlo1_len : row1Lo.length = L1 := by simp [row1Lo, hL1_l, hdst]; omega
  have hcs1_len : cs1.length = L1 - 1 := by
    simp only [cs1, List.length_take]; omega
  have htop_not_k0 : row1Top ∉ dstFrom1.take k0 := by
    have htop_in : row1Top ∈ dstFrom1.drop k0 := by
      have hne : dstFrom1.drop (2 + L1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
      have hsub : (dstFrom1.drop (2 + L1)).Sublist (dstFrom1.drop k0) := by
        have heq : 2 + L1 = k0 + 1 := by omega
        rw [heq, ← List.drop_drop]; exact List.drop_sublist 1 _
      cases h : dstFrom1.drop (2 + L1) with
      | nil => exact absurd h hne
      | cons x xs' => exact hsub.subset (by simp [row1Top, h])
    have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
      rw [List.take_append_drop]
      have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
        (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
      exact hsub.nodup hnd
    exact fun hm => (List.nodup_append.mp hnd_d).2.2 row1Top hm row1Top htop_in rfl
  have hs1_top0 : s1.basis row1Top = false := (hout1 row1Top htop_not_k0).trans (by
    have hne : dstFrom1.drop (2 + L1) ≠ [] := by
      intro h; have := congrArg List.length h; simp [hL1_l, hdst] at this; omega
    cases h : dstFrom1.drop (2 + L1) with
    | nil => exact absurd h hne
    | cons x xs' =>
      have hrt : row1Top = x := by simp [row1Top, h]
      rw [hrt]; exact hdst0 x (List.mem_of_mem_drop (h ▸ List.mem_cons_self)))
  have htop_not_lo1 : row1Top ∉ row1Lo := by
    have hnd_r : (row1Lo ++ [row1Top]).Nodup := hrow1_eq ▸ (List.nodup_cons.mp hnd_row1).2
    exact fun hm => (List.nodup_append.mp hnd_r).2.2 row1Top hm row1Top (List.mem_singleton_self _) rfl
  have hs2_out : ∀ w, w ∉ row1 → s2.basis w = s1.basis w := fun w hw => by
    have hs2_eq : s2 = run (xorWhenFalse c1 row1) []
        (run (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) (m1.take (measurementCount row1P))
          (run (xorWhenFalse c1 row1Lo) [] s1)) := by
      dsimp only [s2, row1P]
      rw [List.append_assoc, run_append, hmx_lo, List.take_zero, List.drop_zero, run_append]
      have hmt : measurementCount (addGidney rest1 row1Lo cs1 (some c1) (some row1Top)) =
          measurementCount row1P := by simp only [row1P, measurementCount_append, hmx_lo, hmx_row]; omega
      have hmt' : measurementCount (xorWhenFalse c1 row1Lo ++ (addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1)) =
          measurementCount row1P := by simp only [row1P, measurementCount_append]; omega
      rw [hmt, hmt', List.take_take, Nat.min_self, ← run_take (xorWhenFalse c1 row1), hmx_row, List.take_zero]
    rw [hs2_eq]
    obtain ⟨_, _, ho1a⟩ := xorWhenFalse_spec c1 row1Lo hnd_lo1 s1 []
    obtain ⟨_, _, ho1b⟩ := addGidney_spec rest1 row1Lo cs1 (some c1) (some row1Top) hnd_add1
      (by intro h; rw [h] at hlo1_len; simp [hL1_l] at hlo1_len) (by omega) (by omega) _ _
      (fun u hu => (ho1a u (fun hm => hdisj_dst_pool u (List.mem_of_mem_take hu)
        (List.mem_of_mem_drop (List.mem_of_mem_take hm)))).trans (hs1_pool0 u (List.mem_of_mem_take hu)))
      (fun co hce => by injection hce with hce; subst hce; exact (ho1a row1Top htop_not_lo1).trans hs1_top0)
    obtain ⟨_, _, ho1c⟩ := xorWhenFalse_spec c1 row1 hnd_row1 _ []
    have hw_sp : w ∉ row1Lo ++ [row1Top] := by
      dsimp only [row1, row1Lo] at hw ⊢; rwa [← hrow1_eq]
    rw [ho1c w hw, ho1b w (by simpa only [Option.toList_some] using hw_sp),
        ho1a w (fun hm => hw_sp (List.mem_append_left _ hm))]
  have hs2_hi0 : AllZero ((dstFrom1.drop 4).drop (L1 - 1)) s2.basis := by
    intro w hw; rw [List.drop_drop] at hw
    have hw_not_r1 : w ∉ row1 := by
      have hnd_d : ((dstFrom1.drop 2).take (L1 + 1) ++ (dstFrom1.drop 2).drop (L1 + 1)).Nodup := by
        rw [List.take_append_drop]
        have hsub : (dstFrom1.drop 2).Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.drop_sublist 2 dstFrom1)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ (dstFrom1.drop 2).drop (L1 + 1) := by
        rw [List.drop_drop]; simpa only [show 2 + (L1 + 1) = 4 + (L1 - 1) by omega] using hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hs2_out w hw_not_r1]
    have hw_not_k0 : w ∉ dstFrom1.take k0 := by
      have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
        rw [List.take_append_drop]
        have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
          (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
        exact hsub.nodup hnd
      have hw' : w ∈ dstFrom1.drop k0 := by
        have hsub : (dstFrom1.drop (4 + (L1 - 1))).Sublist (dstFrom1.drop k0) := by
          have heq : 4 + (L1 - 1) = k0 + 2 := by omega
          rw [heq, ← List.drop_drop]; exact List.drop_sublist 2 _
        exact hsub.subset hw
      exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw' rfl
    rw [hout1 w hw_not_k0]; exact hdst0 w (List.mem_of_mem_drop hw)
  have hs2_pool0 : AllZero pool s2.basis := fun w hw => by
    rw [hs2_out w (fun hm => hdisj_dst_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    exact hs1_pool0 w hw
  rw [triRowsKeep_cancel rest1 (dstFrom1.drop 4) pool (by simp [hL1_l, hdst]; omega)
    hpool_r hnd2 s2 _ _ hs2_hi0 hs2_pool0]
  rw [run_append]
  -- Prove `Row1Pre c0 rest1 row1 s1.basis` from `hbits1`!
  have hpre1 : Row1Pre c0 rest1 row1 s1.basis := by
    have hrow1_len : row1.length = L1 + 1 := by simp [row1, hL1_l, hdst]; omega
    have hrow1_take : row1.take (L1 - 1) = (dstFrom1.take k0).drop 2 := by
      dsimp only [row1]
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      have : k0 - 2 = L1 - 1 := by omega
      rw [this]
    have hrow1_drop_zero : AllZero (row1.drop (L1 - 1)) s1.basis := by
      intro w hw
      have hw_d : w ∈ dstFrom1.drop k0 := by
        dsimp only [row1] at hw
        have hsub : (((dstFrom1.drop 2).take (L1 + 1)).drop (L1 - 1)).Sublist (dstFrom1.drop k0) := by
          rw [List.drop_take, List.drop_drop]
          have : 2 + (L1 - 1) = k0 := by omega
          rw [this]; exact List.take_sublist _ _
        exact hsub.subset hw
      have hnot : w ∉ dstFrom1.take k0 := by
        have hnd_d : (dstFrom1.take k0 ++ dstFrom1.drop k0).Nodup := by
          rw [List.take_append_drop]
          have hsub : dstFrom1.Sublist ((c0 :: rest0) ++ dstFrom1 ++ pool) :=
            (List.sublist_append_of_sublist_right (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
          exact hsub.nodup hnd
        exact fun hm => (List.nodup_append.mp hnd_d).2.2 w hm w hw_d rfl
      rw [hout1 w hnot]; exact hdst0 w (List.mem_of_mem_drop hw_d)
    have hbits_tail : Row0Bits c0 (rest1.drop 1) (row1.take (L1 - 1)) s.basis s1.basis := by
      rw [hrow1_take]
      rcases hdk : dstFrom1.take k0 with _ | ⟨d0, _ | ⟨d1, drest⟩⟩
      · have := congrArg List.length hdk; simp [hk0_l, hdst] at this; omega
      · have := congrArg List.length hdk; simp [hk0_l, hdst] at this; omega
      · rw [hdk] at hbits1
        dsimp only [rest0, Row0Bits] at hbits1
        dsimp only [s1, p0, rest0, rest1]
        rw [hdk]
        exact hbits1.2.2
    have hgen : ∀ (rs' r' : List Wire),
        r'.length = rs'.length + 1 → rs' ≠ [] →
        Row0Bits c0 (rs'.drop 1) (r'.take (rs'.length - 1)) s.basis s1.basis →
        AllZero (r'.drop (rs'.length - 1)) s1.basis →
        (∀ x ∈ c0 :: rs', s1.basis x = s.basis x) →
        Row1Pre c0 rs' r' s1.basis := by
      intro rs'; induction rs' with
      | nil => intro _ _ h; exact absurd rfl h
      | cons a rs'' ihr =>
        intro r' hl _ hb0 hdz hs1x
        cases rs'' with
        | nil =>
          cases r' with
          | nil => simp at hl
          | cons w ws' =>
            cases ws' with
            | nil => simp at hl
            | cons wt ws'' =>
              cases ws'' with
              | cons _ _ => simp at hl
              | nil =>
                simp only [List.length_singleton, Nat.sub_self, List.drop_zero] at hdz
                exact ⟨hdz w (by simp), hdz wt (by simp)⟩
        | cons r'2 rs''' =>
          cases r' with
          | nil => simp at hl
          | cons w ws' =>
            cases ws' with
            | nil => simp at hl
            | cons w1 ws'' =>
              simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons,
                List.drop_succ_cons, List.drop_zero, Row0Bits] at hb0 hdz
              refine ⟨?_, ihr (w1 :: ws'') (by simp at hl ⊢; omega) (List.cons_ne_nil _ _)
                hb0.2 hdz (fun x hx => hs1x x (by simp only [List.mem_cons] at hx ⊢; tauto))⟩
              rw [hb0.1, hs1x r'2 (by simp), hs1x c0 (by simp)]
    exact hgen rest1 row1 hrow1_len (List.cons_ne_nil _ _) hbits_tail hrow1_drop_zero
      (fun x hx => hout1 x (fun hm => hdisj_x_dst x (by simp only [List.mem_cons, rest0, rest1] at hx ⊢; tauto)
        (List.mem_of_mem_take hm)))
  have hdl_eq : row1.dropLast = row1Lo := by
    dsimp only [row1, row1Lo]
    rw [hrow1_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp; rfl
  have hgl_eq : row1.getLastD 0 = row1Top := by
    dsimp only [row1]
    rw [hrow1_eq]; exact getLastD_append_singleton row1Lo row1Top
  have hcancel1 := sqRow1Inv0T_cancel c0 c1 rest1 row1 cs1 (by simp [row1, hL1_l, hdst]; omega)
    (List.cons_ne_nil _ _) (by omega) hnd_inv1 s1
    (m1.take (measurementCount row1P))
    ((m2.drop (measurementCount (triRowsKeepClear rest1 (dstFrom1.drop 4) pool))).take
      (measurementCount (sqRow1Inv0T c0 c1 rest1 row1)))
    hpre1 (fun w hw => hs1_pool0 w (List.mem_of_mem_take hw))
  rw [hdl_eq, hgl_eq] at hcancel1
  dsimp only [s2, row1P]
  change run p0 _ (run (sqRow1Inv0T c0 c1 rest1 row1)
    ((m2.drop (measurementCount (triRowsKeepClear rest1 (dstFrom1.drop 4) pool))).take
      (measurementCount (sqRow1Inv0T c0 c1 rest1 row1)))
    (run (xorWhenFalse c1 row1Lo ++ addGidney rest1 row1Lo cs1 (some c1) (some row1Top) ++ xorWhenFalse c1 row1)
      (m1.take (measurementCount row1P)) s1)) = s
  rw [hcancel1]
  exact row0InitLoop_self_inv c0 rest0 (dstFrom1.take k0) (by simp [hk0_l, hr0_l, hdst]; omega) hnd0 s [] _

end ECDSAAdd.Entrant.OptSquareRows

end

section

/-!
# OptSquareK2: Zero-Borrow Exact-Width Held-Carry Karatsuba Squarer (`k2HeldV3Make`/`Clear`)

For any even width `m = 2 * h` (`h ≥ 6`), computes `dst = xs^2` (zero constant offset)
using full-held `ptriNoTopFullHeld`, zero-borrow Steps 1 and 2 with `0-T` out-of-place
increment uncomputation (`incOopMake`/`incOopClear`), exact-width Step 2 accumulation,
direct `dst[1..2]` handling in Step 4 with `0-T` measurement uncomputation of `dst[2]`,
and untouched-destination wire borrowing.
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace ECDSAAdd.Entrant.OptSquareK2

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

open ECDSAAdd ECDSAAdd.Entrant.OptSquareCore ECDSAAdd.Entrant.OptSquareRows

/-! ## Section 1: Generic Bit-Uniqueness, `add`/`sub` Cancellation, `measureX`, and `incOop` -/

theorem regValue_inj (r : List Wire) (b1 b2 : BasisState)
    (h : regValue r b1 = regValue r b2) :
    ∀ w ∈ r, b1 w = b2 w := by
  induction r with
  | nil => intro _ hw; exact nomatch hw
  | cons x xs ih =>
    simp only [regValue_cons] at h
    have hx : b1 x = b2 x := by
      cases h1 : b1 x <;> cases h2 : b2 x <;> simp [b2n, h1, h2] at h ⊢ <;> omega
    have hxs : regValue xs b1 = regValue xs b2 := by rw [hx] at h; omega
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact hx
    · exact ih hxs w hmem

def flipState (u : Wire) (s : State) : State :=
  ⟨s.phase, writeBit s.basis u (!s.basis u)⟩

theorem flipState_inv (u : Wire) (s : State) : flipState u (flipState u s) = s := by
  apply OptSquareCore.state_ext
  · rfl
  · intro w
    by_cases hw : w = u
    · subst hw; simp [flipState, writeBit_self]
    · simp [flipState, writeBit_ne _ hw]

def instrOnlyTarget (u : Wire) : Instr → Prop
  | .X _ => True
  | .CX c _ => c ≠ u
  | .CCX a b _ => a ≠ u ∧ b ≠ u
  | .measureX t c0 c1 => t ≠ u ∧ u ∉ correctionWires c0 ∧ u ∉ correctionWires c1

def OnlyTarget (u : Wire) (P : Program) : Prop :=
  ∀ i ∈ P, instrOnlyTarget u i

theorem onlyTarget_append {u : Wire} {P Q : Program}
    (hp : OnlyTarget u P) (hq : OnlyTarget u Q) : OnlyTarget u (P ++ Q) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact hp i h
  · exact hq i h

private theorem correct_flipState (u : Wire) (cs : List Correction) (s : State)
    (hu : u ∉ correctionWires cs) :
    correct cs (flipState u s) = flipState u (correct cs s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z a =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton, not_or] at hu
      have hne : a ≠ u := Ne.symm hu.1
      simp only [correct]
      have hst : { phase := (flipState u s).phase ^^ (flipState u s).basis a, basis := (flipState u s).basis } =
          flipState u { phase := s.phase ^^ s.basis a, basis := s.basis } := by
        simp [flipState, writeBit_ne _ hne]
      rw [hst]; exact ih _ hu.2
    | CZ a b =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have hna : a ≠ u := Ne.symm hu.1.1
      have hnb : b ≠ u := Ne.symm hu.1.2
      simp only [correct]
      have hst : { phase := (flipState u s).phase ^^ ((flipState u s).basis a && (flipState u s).basis b),
                   basis := (flipState u s).basis } =
          flipState u { phase := s.phase ^^ (s.basis a && s.basis b), basis := s.basis } := by
        simp [flipState, writeBit_ne _ hna, writeBit_ne _ hnb]
      rw [hst]; exact ih _ hu.2

theorem run_flip_onlyTarget (u : Wire) (P : Program) (h : OnlyTarget u P)
    (m : List Bool) (s : State) :
    run P m (flipState u s) = flipState u (run P m s) := by
  induction P generalizing m s with
  | nil => rfl
  | cons i rest ih =>
    have hi := h i List.mem_cons_self
    have hrest : OnlyTarget u rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases i with
    | X t =>
      simp only [run]
      have hst : { phase := (flipState u s).phase,
                   basis := writeBit (flipState u s).basis t (!(flipState u s).basis t) } =
          flipState u { phase := s.phase, basis := writeBit s.basis t (!s.basis t) } := by
        apply OptSquareCore.state_ext
        · rfl
        intro w
        by_cases hwt : w = t
        · subst hwt
          by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_self]
          · simp [flipState, writeBit_self, writeBit_ne _ hwu]
        · by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
          · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]; exact ih hrest m _
    | CX c t =>
      have hcu : c ≠ u := hi
      simp only [run]
      have hst : { phase := (flipState u s).phase,
                   basis := writeBit (flipState u s).basis t ((flipState u s).basis t ^^ (flipState u s).basis c) } =
          flipState u { phase := s.phase, basis := writeBit s.basis t (s.basis t ^^ s.basis c) } := by
        apply OptSquareCore.state_ext
        · rfl
        intro w
        by_cases hwt : w = t
        · subst w
          by_cases hwu : t = u
          · subst t; simp only [flipState, writeBit_self, writeBit_ne _ hcu]
            cases s.basis u <;> cases s.basis c <;> rfl
          · simp [flipState, writeBit_self, writeBit_ne _ hwu, writeBit_ne _ hcu]
        · by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
          · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]; exact ih hrest m _
    | CCX a b t =>
      obtain ⟨hau, hbu⟩ := hi
      simp only [run]
      have hst : { phase := (flipState u s).phase,
                   basis := writeBit (flipState u s).basis t
                     ((flipState u s).basis t ^^ ((flipState u s).basis a && (flipState u s).basis b)) } =
          flipState u { phase := s.phase,
                        basis := writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b)) } := by
        apply OptSquareCore.state_ext
        · rfl
        intro w
        by_cases hwt : w = t
        · subst w
          by_cases hwu : t = u
          · subst t; simp only [flipState, writeBit_self, writeBit_ne _ hau, writeBit_ne _ hbu]
            cases s.basis u <;> cases s.basis a <;> cases s.basis b <;> rfl
          · simp [flipState, writeBit_self, writeBit_ne _ hwu, writeBit_ne _ hau, writeBit_ne _ hbu]
        · by_cases hwu : w = u
          · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
          · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]; exact ih hrest m _
    | measureX t c0 c1 =>
      obtain ⟨htu, hc0, hc1⟩ := hi
      simp only [run, measureAndCorrect]
      have hst : { phase := (flipState u s).phase ^^ (m.headD false && (flipState u s).basis t),
                   basis := writeBit (flipState u s).basis t false } =
          flipState u { phase := s.phase ^^ (m.headD false && s.basis t),
                        basis := writeBit s.basis t false } := by
        apply OptSquareCore.state_ext
        · simp [flipState, writeBit_ne _ htu]
        · intro w
          by_cases hwt : w = t
          · subst hwt; simp [flipState, writeBit_self, writeBit_ne _ htu]
          · by_cases hwu : w = u
            · subst hwu; simp [flipState, writeBit_ne _ hwt, writeBit_self]
            · simp [flipState, writeBit_ne _ hwt, writeBit_ne _ hwu]
      rw [hst]
      have hcorr : correct (if m.headD false = true then c1 else c0)
          (flipState u { phase := s.phase ^^ (m.headD false && s.basis t), basis := writeBit s.basis t false }) =
          flipState u (correct (if m.headD false = true then c1 else c0)
            { phase := s.phase ^^ (m.headD false && s.basis t), basis := writeBit s.basis t false }) := by
        cases m.headD false
        · exact correct_flipState u c0 _ hc0
        · exact correct_flipState u c1 _ hc1
      rw [hcorr]; exact ih hrest m.tail _

theorem addGidney_onlyTarget_cout (A B cs : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ [co]).Nodup) :
    OnlyTarget co (addGidney A B cs cin (some co)) := by
  have hco_not : ∀ w ∈ A ++ B ++ cs ++ cin.toList, w ≠ co := by
    intro w hw he; subst he
    exact (List.nodup_append.mp hnd).2.2 w hw w (List.mem_singleton_self _) rfl
  induction B generalizing A cs cin with
  | nil => intro i hi; exact nomatch hi
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases A with
      | nil =>
        cases cin with
        | none => intro i hi; exact nomatch hi
        | some ci =>
          intro i hi
          simp only [addGidney, List.head?_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨hco_not ci (by simp), hco_not b (by simp)⟩
          · exact hco_not ci (by simp)
      | cons a as =>
        cases cin with
        | none =>
          intro i hi
          simp only [addGidney, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
          · exact hco_not a (by simp)
        | some ci =>
          intro i hi
          simp only [addGidney, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hco_not ci (by simp)
          · exact hco_not ci (by simp)
          · exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
          · exact hco_not ci (by simp)
          · exact hco_not ci (by simp)
          · exact hco_not a (by simp)
    | cons b' bs' =>
      cases cs with
      | nil => intro i hi; exact nomatch hi
      | cons c cs' =>
        have hnd_next : (A.tail ++ (b' :: bs') ++ cs' ++ (some c).toList ++ [co]).Nodup := by
          have hperm : List.Perm (A.tail ++ (b' :: bs') ++ cs' ++ [c] ++ [co])
              (A.tail ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left A.tail (List.Perm.append_left (b' :: bs')
              (by simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]))
          apply hperm.nodup_iff.mpr
          have hsub : (A.tail ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
              (A ++ (b :: b' :: bs') ++ (c :: cs') ++ cin.toList ++ [co]) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            exact (((hA.append (List.sublist_cons_self b _)).append (List.Sublist.refl _)).trans
              (List.sublist_append_left _ _)).append (List.Sublist.refl [co])
          exact hsub.nodup hnd
        have hco_next : ∀ w ∈ A.tail ++ (b' :: bs') ++ cs' ++ (some c).toList, w ≠ co := by
          intro w hw he; subst he
          exact (List.nodup_append.mp hnd_next).2.2 w hw w (List.mem_singleton_self _) rfl
        have hih := ih A.tail cs' (some c) hnd_next hco_next
        have hfwd : OnlyTarget co (addGidneyStepFwd A.head? cin b c) := by
          cases A with
          | nil =>
            cases cin with
            | none => intro i hi; exact nomatch hi
            | some ci =>
              intro i hi; simp only [addGidneyStepFwd, List.head?_nil, List.mem_singleton] at hi; subst hi
              exact ⟨hco_not ci (by simp), hco_not b (by simp)⟩
          | cons a as =>
            cases cin with
            | none =>
              intro i hi; simp only [addGidneyStepFwd, List.head?_cons, List.mem_singleton] at hi; subst hi
              exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
            | some ci =>
              intro i hi
              simp only [addGidneyStepFwd, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl | rfl | rfl
              · exact hco_not ci (by simp)
              · exact hco_not ci (by simp)
              · exact ⟨hco_not a (by simp), hco_not b (by simp)⟩
              · exact hco_not ci (by simp)
              · exact hco_not ci (by simp)
        have hbwd : OnlyTarget co (addGidneyStepBwd A.head? cin b c) := by
          cases A with
          | nil =>
            cases cin with
            | none => intro i hi; exact nomatch hi
            | some ci =>
              intro i hi
              simp only [addGidneyStepBwd, List.head?_nil, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · refine ⟨hco_not c (by simp), by simp [correctionWires], ?_⟩
                simp only [correctionWires, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hco_not ci (by simp)).symm, (hco_not b (by simp)).symm⟩
              · exact hco_not ci (by simp)
          | cons a as =>
            cases cin with
            | none =>
              intro i hi
              simp only [addGidneyStepBwd, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · refine ⟨hco_not c (by simp), by simp [correctionWires], ?_⟩
                simp only [correctionWires, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨(hco_not a (by simp)).symm, (hco_not b (by simp)).symm⟩
              · exact hco_not a (by simp)
            | some ci =>
              intro i hi
              simp only [addGidneyStepBwd, List.head?_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl
              · exact hco_not ci (by simp)
              · refine ⟨hco_not c (by simp), by simp [correctionWires], ?_⟩
                simp only [correctionWires, Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨⟨(hco_not a (by simp)).symm, (hco_not b (by simp)).symm⟩,
                  ⟨(hco_not ci (by simp)).symm, (hco_not b (by simp)).symm⟩⟩
              · exact hco_not a (by simp)
        exact onlyTarget_append (onlyTarget_append hfwd hih) hbwd

theorem addGidney_subGidney_cancel (A B cs : List Wire) (cin : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m1 m2 : List Bool) (hcs0 : AllZero cs s.basis) :
    run (subGidney A B cs cin none) m2 (run (addGidney A B cs cin none) m1 s) = s := by
  have hnd' : (A ++ B ++ cs ++ cin.toList ++ (none : Option Wire).toList).Nodup := by simpa using hnd
  have hdisj_B : ∀ w ∈ A ++ cs ++ cin.toList, w ∉ B := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs ++ cin.toList) ++ B) (A ++ B ++ cs ++ cin.toList) := by
      simp only [List.append_assoc]
      have hc : List.Perm ((cs ++ cin.toList) ++ B) (B ++ (cs ++ cin.toList)) := List.perm_append_comm
      exact List.Perm.append_left A (by simpa only [List.append_assoc] using hc)
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  set s1 := run (addGidney A B cs cin none) m1 s
  obtain ⟨hp1, hval1, hout1⟩ := addGidney_spec A B cs cin none hnd' hBne hAB hcs s m1 hcs0 (fun _ h => nomatch h)
  dsimp only at hval1
  have hs1_cs0 : AllZero cs s1.basis := fun w hw =>
    (hout1 w (by simp [hdisj_B w (by simp [hw])])).trans (hcs0 w hw)
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (by simp [hdisj_B w (by simp [hw])]))
  have hs1_cin : (match cin with | some ci => b2n (s1.basis ci) | none => 0) =
      (match cin with | some ci => b2n (s.basis ci) | none => 0) := by
    cases cin with
    | none => rfl
    | some ci => exact congrArg b2n (hout1 ci (by simp [hdisj_B ci (by simp)]))
  set s2 := run (subGidney A B cs cin none) m2 s1
  obtain ⟨hp2, hval2, hout2⟩ := subGidney_spec A B cs cin none hnd' hBne hAB hcs s1 m2 hs1_cs0 (fun _ h => nomatch h)
  dsimp only at hval2
  have hval2_eq : regValue B s2.basis = regValue B s.basis := by
    have hltA : regValue A s.basis < 2 ^ B.length :=
      lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
    have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
    have hpos : 1 ≤ 2 ^ B.length := Nat.one_le_pow _ _ (by decide)
    have hcin_le : (match cin with | some ci => b2n (s.basis ci) | none => 0) ≤ 1 := by
      cases cin with | none => simp | some ci => cases h : s.basis ci <;> simp [b2n, h]
    set N := 2 ^ B.length
    set aV := regValue A s.basis
    set bV := regValue B s.basis
    set cV := match cin with | some ci => b2n (s.basis ci) | none => 0
    have h1 : regValue B s1.basis = (bV + aV + cV) % N := by
      cases cin <;> exact hval1
    have h2 : regValue B s2.basis = (N + N + regValue B s1.basis - aV - cV) % N := by
      rw [hs1_A] at hval2
      cases cin with
      | none => exact hval2
      | some ci =>
        dsimp only at hval2
        dsimp only [cV]
        rw [hout1 ci (by simp [hdisj_B ci (by simp)])] at hval2
        exact hval2
    rw [h2, h1]
    have hdiv : (bV + aV + cV) / N ≤ 2 := Nat.div_le_of_le_mul (by omega)
    have hdm := Nat.div_add_mod (bV + aV + cV) N
    have hmod_lt : (bV + aV + cV) % N < N := Nat.mod_lt _ (by omega)
    have hq : N + N + (bV + aV + cV) % N - aV - cV = bV + N * (2 - (bV + aV + cV) / N) := by
      generalize (bV + aV + cV) / N = q at hdiv hdm ⊢
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with hq0 | hq1 | hq2
      · rw [hq0] at hdm ⊢; omega
      · rw [hq1] at hdm ⊢; omega
      · rw [hq2] at hdm ⊢; omega
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltB]
  apply OptSquareCore.state_ext
  · exact hp2.trans hp1
  · intro w
    by_cases hw : w ∈ B
    · exact regValue_inj B s2.basis s.basis hval2_eq w hw
    · rw [hout2 w (by simp [hw]), hout1 w (by simp [hw])]

theorem subGidney_addGidney_cancel (A B cs : List Wire) (cin : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m1 m2 : List Bool) (hcs0 : AllZero cs s.basis) :
    run (addGidney A B cs cin none) m2 (run (subGidney A B cs cin none) m1 s) = s := by
  have hnd' : (A ++ B ++ cs ++ cin.toList ++ (none : Option Wire).toList).Nodup := by simpa using hnd
  have hdisj_B : ∀ w ∈ A ++ cs ++ cin.toList, w ∉ B := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs ++ cin.toList) ++ B) (A ++ B ++ cs ++ cin.toList) := by
      simp only [List.append_assoc]
      have hc : List.Perm ((cs ++ cin.toList) ++ B) (B ++ (cs ++ cin.toList)) := List.perm_append_comm
      exact List.Perm.append_left A (by simpa only [List.append_assoc] using hc)
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  set s1 := run (subGidney A B cs cin none) m1 s
  obtain ⟨hp1, hval1, hout1⟩ := subGidney_spec A B cs cin none hnd' hBne hAB hcs s m1 hcs0 (fun _ h => nomatch h)
  dsimp only at hval1
  have hs1_cs0 : AllZero cs s1.basis := fun w hw =>
    (hout1 w (by simp [hdisj_B w (by simp [hw])])).trans (hcs0 w hw)
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (by simp [hdisj_B w (by simp [hw])]))
  have hs1_cin : (match cin with | some ci => b2n (s1.basis ci) | none => 0) =
      (match cin with | some ci => b2n (s.basis ci) | none => 0) := by
    cases cin with
    | none => rfl
    | some ci => exact congrArg b2n (hout1 ci (by simp [hdisj_B ci (by simp)]))
  set s2 := run (addGidney A B cs cin none) m2 s1
  obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs cin none hnd' hBne hAB hcs s1 m2 hs1_cs0 (fun _ h => nomatch h)
  dsimp only at hval2
  have hval2_eq : regValue B s2.basis = regValue B s.basis := by
    have hltA : regValue A s.basis < 2 ^ B.length :=
      lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
    have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
    have hpos : 1 ≤ 2 ^ B.length := Nat.one_le_pow _ _ (by decide)
    have hcin_le : (match cin with | some ci => b2n (s.basis ci) | none => 0) ≤ 1 := by
      cases cin with | none => simp | some ci => cases h : s.basis ci <;> simp [b2n, h]
    set N := 2 ^ B.length
    set aV := regValue A s.basis
    set bV := regValue B s.basis
    set cV := match cin with | some ci => b2n (s.basis ci) | none => 0
    have h1 : regValue B s1.basis = (N + N + bV - aV - cV) % N := by
      cases cin <;> exact hval1
    have h2 : regValue B s2.basis = (regValue B s1.basis + aV + cV) % N := by
      rw [hs1_A] at hval2
      cases cin with
      | none => exact hval2
      | some ci =>
        dsimp only at hval2
        dsimp only [cV]
        rw [hout1 ci (by simp [hdisj_B ci (by simp)])] at hval2
        exact hval2
    rw [h2, h1, Nat.add_assoc, Nat.mod_add_mod]
    have hsum : N + N + bV - aV - cV + (aV + cV) = bV + N * 2 := by omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltB]
  apply OptSquareCore.state_ext
  · exact hp2.trans hp1
  · intro w
    by_cases hw : w ∈ B
    · exact regValue_inj B s2.basis s.basis hval2_eq w hw
    · rw [hout2 w (by simp [hw]), hout1 w (by simp [hw])]

theorem subGidney_addGidney_cout_cancel (A B cs : List Wire) (co : Wire)
    (hnd : (A ++ B ++ cs ++ [co]).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m1 m2 : List Bool) (hcs0 : AllZero cs s.basis) (hco0 : s.basis co = false) :
    run (addGidney A B cs none (some co)) m2 (run (subGidney A B cs none (some co)) m1 s) = s := by
  have hnd' : (A ++ B ++ cs ++ (none : Option Wire).toList ++ (some co).toList).Nodup := by simpa using hnd
  have hdisj_Bco : ∀ w ∈ A ++ cs, w ∉ B ++ [co] := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs) ++ (B ++ [co])) (A ++ B ++ cs ++ [co]) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left A (by simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := cs) (l₂ := B)).append_right [co])
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  set s1 := run (subGidney A B cs none (some co)) m1 s
  obtain ⟨hp1, hval1, hout1⟩ := subGidney_spec A B cs none (some co) hnd' hBne hAB hcs s m1 hcs0
    (fun c hc => by injection hc with hc; subst hc; exact hco0)
  dsimp only at hval1
  change regValue B s1.basis + regValue A s.basis + 0 = regValue B s.basis + 2 ^ B.length * b2n (s1.basis co) at hval1
  have hs1_cs0 : AllZero cs s1.basis := fun w hw =>
    (hout1 w (by simpa using hdisj_Bco w (by simp [hw]))).trans (hcs0 w hw)
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (by simpa using hdisj_Bco w (by simp [hw])))
  have hot : OnlyTarget co (addGidney A B cs none (some co)) := addGidney_onlyTarget_cout A B cs none co hnd'
  have hltA : regValue A s.basis < 2 ^ B.length :=
    lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
  have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hltB1 : regValue B s1.basis < 2 ^ B.length := regValue_lt B s1.basis
  cases hco1 : s1.basis co with
  | false =>
    obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs none (some co) hnd' hBne hAB hcs s1 m2 hs1_cs0
      (fun c hc => by injection hc with hc; subst hc; exact hco1)
    dsimp only at hval2
    rw [hs1_A] at hval2
    simp only [hco1, b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hval1
    have hco2 : (run (addGidney A B cs none (some co)) m2 s1).basis co = false := by
      cases h : (run (addGidney A B cs none (some co)) m2 s1).basis co
      · rfl
      · simp [h, b2n] at hval2; omega
    have hB2 : regValue B (run (addGidney A B cs none (some co)) m2 s1).basis = regValue B s.basis := by
      simp [hco2, b2n] at hval2; omega
    apply OptSquareCore.state_ext
    · exact hp2.trans hp1
    · intro w
      by_cases hw : w ∈ B
      · exact regValue_inj B _ _ hB2 w hw
      · by_cases hwc : w = co
        · subst hwc; exact hco2.trans hco0.symm
        · rw [hout2 w (by simp [hw, hwc]), hout1 w (by simp [hw, hwc])]
  | true =>
    set t1 := flipState co s1
    have ht1_co : t1.basis co = false := by simp [t1, flipState, writeBit_self, hco1]
    have hco_not_ABcs : co ∉ A ++ B ++ cs := by
      intro hm; exact (List.nodup_append.mp hnd).2.2 co hm co (List.mem_singleton_self _) rfl
    have ht1_out : ∀ w, w ≠ co → t1.basis w = s1.basis w := fun w hw => by
      simp [t1, flipState, writeBit_ne _ hw]
    have ht1_cs0 : AllZero cs t1.basis := fun w hw =>
      (ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw]))).trans (hs1_cs0 w hw)
    have ht1_A : regValue A t1.basis = regValue A s.basis :=
      (regValue_congr A _ _ (fun w hw => ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw])))).trans hs1_A
    have ht1_B : regValue B t1.basis = regValue B s1.basis :=
      regValue_congr B _ _ (fun w hw => ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw])))
    have hrun_eq : run (addGidney A B cs none (some co)) m2 s1 =
        flipState co (run (addGidney A B cs none (some co)) m2 t1) := by
      have := run_flip_onlyTarget co (addGidney A B cs none (some co)) hot m2 t1
      rwa [flipState_inv co s1] at this
    rw [hrun_eq]
    obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs none (some co) hnd' hBne hAB hcs t1 m2 ht1_cs0
      (fun c hc => by injection hc with hc; subst hc; exact ht1_co)
    dsimp only at hval2
    rw [ht1_A, ht1_B] at hval2
    simp only [hco1, b2n, ↓reduceIte, Nat.mul_one, Nat.add_zero] at hval1
    have hco2 : (run (addGidney A B cs none (some co)) m2 t1).basis co = true := by
      cases h : (run (addGidney A B cs none (some co)) m2 t1).basis co
      · simp [h, b2n] at hval2; have := regValue_lt B (run (addGidney A B cs none (some co)) m2 t1).basis; omega
      · rfl
    have hB2 : regValue B (run (addGidney A B cs none (some co)) m2 t1).basis = regValue B s.basis := by
      simp [hco2, b2n] at hval2; omega
    apply OptSquareCore.state_ext
    · exact hp2.trans hp1
    · intro w
      by_cases hwc : w = co
      · subst hwc; simp [flipState, writeBit_self, hco2, hco0]
      · simp only [flipState, writeBit_ne _ hwc]
        by_cases hw : w ∈ B
        · exact regValue_inj B _ _ hB2 w hw
        · rw [hout2 w (by simp [hw, hwc]), ht1_out w hwc, hout1 w (by simp [hw, hwc])]


private theorem notReg_onlyTarget (u : Wire) (B : List Wire) : OnlyTarget u (notReg B) := by
  induction B with
  | nil => intro i hi; exact nomatch hi
  | cons b bs ih =>
    intro i hi
    simp only [notReg, List.mem_cons] at hi
    rcases hi with rfl | hr
    · trivial
    · exact ih i hr

private theorem subGidney_onlyTarget_cout (A B cs : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ [co]).Nodup) :
    OnlyTarget co (subGidney A B cs cin (some co)) := by
  unfold subGidney
  exact onlyTarget_append (onlyTarget_append (notReg_onlyTarget co B)
    (addGidney_onlyTarget_cout A B cs cin co hnd)) (notReg_onlyTarget co B)

theorem addGidney_subGidney_cout_cancel (A B cs : List Wire) (co : Wire)
    (hnd : (A ++ B ++ cs ++ [co]).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m1 m2 : List Bool) (hcs0 : AllZero cs s.basis) (hco0 : s.basis co = false) :
    run (subGidney A B cs none (some co)) m2 (run (addGidney A B cs none (some co)) m1 s) = s := by
  have hnd' : (A ++ B ++ cs ++ (none : Option Wire).toList ++ (some co).toList).Nodup := by simpa using hnd
  have hdisj_Bco : ∀ w ∈ A ++ cs, w ∉ B ++ [co] := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs) ++ (B ++ [co])) (A ++ B ++ cs ++ [co]) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left A (by simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := cs) (l₂ := B)).append_right [co])
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  set s1 := run (addGidney A B cs none (some co)) m1 s
  obtain ⟨hp1, hval1, hout1⟩ := addGidney_spec A B cs none (some co) hnd' hBne hAB hcs s m1 hcs0
    (fun c hc => by injection hc with hc; subst hc; exact hco0)
  dsimp only at hval1
  change regValue B s1.basis + 2 ^ B.length * b2n (s1.basis co) = regValue B s.basis + regValue A s.basis + 0 at hval1
  have hs1_cs0 : AllZero cs s1.basis := fun w hw =>
    (hout1 w (by simpa using hdisj_Bco w (by simp [hw]))).trans (hcs0 w hw)
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (by simpa using hdisj_Bco w (by simp [hw])))
  have hot : OnlyTarget co (subGidney A B cs none (some co)) := subGidney_onlyTarget_cout A B cs none co hnd'
  have hltA : regValue A s.basis < 2 ^ B.length :=
    lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
  have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hltB1 : regValue B s1.basis < 2 ^ B.length := regValue_lt B s1.basis
  cases hco1 : s1.basis co with
  | false =>
    obtain ⟨hp2, hval2, hout2⟩ := subGidney_spec A B cs none (some co) hnd' hBne hAB hcs s1 m2 hs1_cs0
      (fun c hc => by injection hc with hc; subst hc; exact hco1)
    dsimp only at hval2
    change regValue B (run (subGidney A B cs none (some co)) m2 s1).basis + regValue A s1.basis + 0 =
      regValue B s1.basis + 2 ^ B.length * b2n ((run (subGidney A B cs none (some co)) m2 s1).basis co) at hval2
    rw [hs1_A] at hval2
    simp only [hco1, b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hval1
    have hco2 : (run (subGidney A B cs none (some co)) m2 s1).basis co = false := by
      cases h : (run (subGidney A B cs none (some co)) m2 s1).basis co
      · rfl
      · simp [h, b2n] at hval2; have := regValue_lt B (run (subGidney A B cs none (some co)) m2 s1).basis; omega
    have hB2 : regValue B (run (subGidney A B cs none (some co)) m2 s1).basis = regValue B s.basis := by
      simp [hco2, b2n] at hval2; omega
    apply OptSquareCore.state_ext
    · exact hp2.trans hp1
    · intro w
      by_cases hw : w ∈ B
      · exact regValue_inj B _ _ hB2 w hw
      · by_cases hwc : w = co
        · subst hwc; exact hco2.trans hco0.symm
        · rw [hout2 w (by simp [hw, hwc]), hout1 w (by simp [hw, hwc])]
  | true =>
    set t1 := flipState co s1
    have ht1_co : t1.basis co = false := by simp [t1, flipState, writeBit_self, hco1]
    have hco_not_ABcs : co ∉ A ++ B ++ cs := by
      intro hm; exact (List.nodup_append.mp hnd).2.2 co hm co (List.mem_singleton_self _) rfl
    have ht1_out : ∀ w, w ≠ co → t1.basis w = s1.basis w := fun w hw => by
      simp [t1, flipState, writeBit_ne _ hw]
    have ht1_cs0 : AllZero cs t1.basis := fun w hw =>
      (ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw]))).trans (hs1_cs0 w hw)
    have ht1_A : regValue A t1.basis = regValue A s.basis :=
      (regValue_congr A _ _ (fun w hw => ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw])))).trans hs1_A
    have ht1_B : regValue B t1.basis = regValue B s1.basis :=
      regValue_congr B _ _ (fun w hw => ht1_out w (fun he => hco_not_ABcs (by rw [← he]; simp [hw])))
    have hrun_eq : run (subGidney A B cs none (some co)) m2 s1 =
        flipState co (run (subGidney A B cs none (some co)) m2 t1) := by
      have := run_flip_onlyTarget co (subGidney A B cs none (some co)) hot m2 t1
      rwa [flipState_inv co s1] at this
    rw [hrun_eq]
    obtain ⟨hp2, hval2, hout2⟩ := subGidney_spec A B cs none (some co) hnd' hBne hAB hcs t1 m2 ht1_cs0
      (fun c hc => by injection hc with hc; subst hc; exact ht1_co)
    dsimp only at hval2
    change regValue B (run (subGidney A B cs none (some co)) m2 t1).basis + regValue A t1.basis + 0 =
      regValue B t1.basis + 2 ^ B.length * b2n ((run (subGidney A B cs none (some co)) m2 t1).basis co) at hval2
    rw [ht1_A, ht1_B] at hval2
    simp only [hco1, b2n, ↓reduceIte, Nat.mul_one, Nat.add_zero] at hval1
    have hco2 : (run (subGidney A B cs none (some co)) m2 t1).basis co = true := by
      cases h : (run (subGidney A B cs none (some co)) m2 t1).basis co
      · simp [h, b2n] at hval2; omega
      · rfl
    have hB2 : regValue B (run (subGidney A B cs none (some co)) m2 t1).basis = regValue B s.basis := by
      simp [hco2, b2n] at hval2; omega
    apply OptSquareCore.state_ext
    · exact hp2.trans hp1
    · intro w
      by_cases hwc : w = co
      · subst hwc; simp [flipState, writeBit_self, hco2, hco0]
      · simp only [flipState, writeBit_ne _ hwc]
        by_cases hw : w ∈ B
        · exact regValue_inj B _ _ hB2 w hw
        · rw [hout2 w (by simp [hw, hwc]), ht1_out w hwc, hout1 w (by simp [hw, hwc])]

private theorem two_pow_mul_eq (m k : Nat) (h : k ≤ m) :
    2 ^ m = 2 ^ k * 2 ^ (m - k) := by
  rw [← pow_add, show k + (m - k) = m by omega]

private theorem two_pow_mul_eq_int (m k : Nat) (h : k ≤ m) :
    (2 : Int) ^ m = (2 : Int) ^ k * (2 : Int) ^ (m - k) := by
  rw [← pow_add, show k + (m - k) = m by omega]

private theorem add_mul_mod_mul (a b k c : Nat) (ha : a < k) :
    (a + k * b) % (k * c) = a + k * (b % c) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsp : a + k * b = (a + k * (b % c)) + (k * c) * (b / c) := by
      have h1 := Nat.div_add_mod b c
      calc a + k * b = a + k * (c * (b / c) + b % c) := by rw [h1]
        _ = (a + k * (b % c)) + (k * c) * (b / c) := by ring
    have hlt : a + k * (b % c) < k * c := by
      have hbc : b % c + 1 ≤ c := Nat.mod_lt b (Nat.pos_of_ne_zero hc)
      calc a + k * (b % c) < k + k * (b % c) := by omega
        _ = k * (b % c + 1) := by ring
        _ ≤ k * c := Nat.mul_le_mul_left k hbc
    rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem run_measureX_cz (u v t : Wire) (hu : u ≠ t) (hv : v ≠ t)
    (s : State) (m : List Bool) (ht : s.basis t = (s.basis u && s.basis v)) :
    run [.measureX t [] [.CZ u v]] m s = { phase := s.phase, basis := writeBit s.basis t false } := by
  apply OptSquareCore.state_ext
  · simp only [run, measureAndCorrect]
    cases m.headD false
    · simp [correct]
    · simp only [↓reduceIte, correct, writeBit_ne _ hu, writeBit_ne _ hv, ht]
      cases s.phase <;> cases s.basis u <;> cases s.basis v <;> rfl
  · intro w; simp only [run, measureAndCorrect, correct_basis]

/-- Out-of-place increment `Z := (A + Z[0]) mod 2^n` assuming `Z.tail = 0`, using `n - 1` Toffolis. -/
def incOopMake (A Z : List Wire) : Program :=
  match A, Z with
  | a :: as, z :: z' :: zs => [.CCX a z z'] ++ incOopMake as (z' :: zs) ++ [.CX a z]
  | a :: _,  [z]           => [.CX a z]
  | _,       _             => []

/-- Exact `0-T` measurement-based uncomputation of `incOopMake`. -/
def incOopClear (A Z : List Wire) : Program :=
  match A, Z with
  | a :: as, z :: z' :: zs => [.CX a z] ++ incOopClear as (z' :: zs) ++ [.measureX z' [] [.CZ a z]]
  | a :: _,  [z]           => [.CX a z]
  | _,       _             => []

private theorem incOopMake_counts (A Z : List Wire) (hlen : A.length = Z.length) (hne : 1 ≤ Z.length) :
    progCounts (incOopMake A Z) = ⟨Z.length - 1, 0, 2 * Z.length - 1⟩ := by
  induction Z generalizing A with
  | nil => simp at hne
  | cons z zs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases zs with
      | nil =>
        have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hlen; omega)
        subst has; rfl
      | cons z' zs' =>
        simp only [incOopMake, progCounts_append]
        have hrec := ih as (by simp at hlen ⊢; omega) (by simp)
        rw [hrec]
        have hc1 : progCounts [.CCX a z z'] = ⟨1, 0, 1⟩ := rfl
        have hc2 : progCounts [.CX a z] = ⟨0, 0, 1⟩ := rfl
        rw [hc1, hc2]; simp only [Counts.add, List.length_cons]; congr 1 <;> omega

private theorem incOopClear_counts (A Z : List Wire) (hlen : A.length = Z.length) (hne : 1 ≤ Z.length) :
    progCounts (incOopClear A Z) = ⟨0, Z.length - 1, 3 * Z.length - 2⟩ := by
  induction Z generalizing A with
  | nil => simp at hne
  | cons z zs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases zs with
      | nil =>
        have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hlen; omega)
        subst has; rfl
      | cons z' zs' =>
        simp only [incOopClear, progCounts_append]
        have hrec := ih as (by simp at hlen ⊢; omega) (by simp)
        rw [hrec]
        have hc1 : progCounts [.CX a z] = ⟨0, 0, 1⟩ := rfl
        have hc2 : progCounts [.measureX z' [] [.CZ a z]] = ⟨0, 1, 2⟩ := rfl
        rw [hc1, hc2]; simp only [Counts.add, List.length_cons]; congr 1 <;> omega

private theorem incOopMake_wires (A Z : List Wire) :
    wires (incOopMake A Z) ⊆ (A ++ Z).toFinset := by
  induction Z generalizing A with
  | nil => cases A <;> simp [incOopMake, wires]
  | cons z zs ih =>
    cases A with
    | nil => simp [incOopMake, wires]
    | cons a as =>
      cases zs with
      | nil =>
        intro w hw; simp [incOopMake, wires, Instr.wires] at hw ⊢; tauto
      | cons z' zs' =>
        intro w hw
        simp only [incOopMake, wires_append, Finset.mem_union] at hw
        rcases hw with (h1 | h1) | h1
        · simp [wires, Instr.wires] at h1 ⊢; rcases h1 with rfl | rfl | rfl <;> simp
        · have hm := List.mem_toFinset.mp (ih as h1)
          simp only [List.mem_append, List.mem_cons] at hm
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons]; tauto
        · simp [wires, Instr.wires] at h1 ⊢; rcases h1 with rfl | rfl <;> simp

private theorem incOopClear_wires (A Z : List Wire) :
    wires (incOopClear A Z) ⊆ (A ++ Z).toFinset := by
  induction Z generalizing A with
  | nil => cases A <;> simp [incOopClear, wires]
  | cons z zs ih =>
    cases A with
    | nil => simp [incOopClear, wires]
    | cons a as =>
      cases zs with
      | nil =>
        intro w hw; simp [incOopClear, wires, Instr.wires] at hw ⊢; tauto
      | cons z' zs' =>
        intro w hw
        simp only [incOopClear, wires_append, Finset.mem_union] at hw
        rcases hw with (h1 | h1) | h1
        · simp [wires, Instr.wires] at h1 ⊢; rcases h1 with rfl | rfl <;> simp
        · have hm := List.mem_toFinset.mp (ih as h1)
          simp only [List.mem_append, List.mem_cons] at hm
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons]; tauto
        · simp [wires, Instr.wires, correctionWires] at h1 ⊢; rcases h1 with rfl | rfl | rfl <;> simp

private theorem incOopMake_physical (A Z : List Wire) (hnd : (A ++ Z).Nodup) :
    GatePhysical (incOopMake A Z) := by
  induction Z generalizing A with
  | nil => cases A <;> exact gatePhysical_nil
  | cons z zs ih =>
    cases A with
    | nil => exact gatePhysical_nil
    | cons a as =>
      have hnd_a := List.nodup_cons.mp hnd
      have haz : a ≠ z := fun he => hnd_a.1 (by simp [he])
      cases zs with
      | nil => exact gatePhysical_cons haz gatePhysical_nil
      | cons z' zs' =>
        have haz' : a ≠ z' := fun he => hnd_a.1 (by simp [he])
        have hzz' : z ≠ z' := by
          have hnd_z : (z :: z' :: zs').Nodup := (List.sublist_append_right (a :: as) _).nodup hnd
          exact fun he => (List.nodup_cons.mp hnd_z).1 (by simp [he])
        have hnd_rec : (as ++ z' :: zs').Nodup := by
          have hsub : (as ++ z' :: zs').Sublist ((a :: as) ++ (z :: z' :: zs')) :=
            (List.sublist_cons_self a as).append (List.sublist_cons_self z (z' :: zs'))
          exact hsub.nodup hnd
        exact gatePhysical_append (gatePhysical_append
          (gatePhysical_cons ⟨haz, haz', hzz'⟩ gatePhysical_nil) (ih as hnd_rec))
          (gatePhysical_cons haz gatePhysical_nil)

private theorem incOopClear_physical (A Z : List Wire) (hnd : (A ++ Z).Nodup) :
    GatePhysical (incOopClear A Z) := by
  induction Z generalizing A with
  | nil => cases A <;> exact gatePhysical_nil
  | cons z zs ih =>
    cases A with
    | nil => exact gatePhysical_nil
    | cons a as =>
      have hnd_a := List.nodup_cons.mp hnd
      have haz : a ≠ z := fun he => hnd_a.1 (by simp [he])
      cases zs with
      | nil => exact gatePhysical_cons haz gatePhysical_nil
      | cons z' zs' =>
        have hnd_rec : (as ++ z' :: zs').Nodup := by
          have hsub : (as ++ z' :: zs').Sublist ((a :: as) ++ (z :: z' :: zs')) :=
            (List.sublist_cons_self a as).append (List.sublist_cons_self z (z' :: zs'))
          exact hsub.nodup hnd
        exact gatePhysical_append (gatePhysical_append
          (gatePhysical_cons haz gatePhysical_nil) (ih as hnd_rec))
          (gatePhysical_cons ⟨(fun _ h => nomatch h), fun x hx => (by
            simp only [List.mem_singleton] at hx; subst hx; exact haz)⟩ gatePhysical_nil)

private theorem incOopMake_spec (A Z : List Wire) (hlen : A.length = Z.length) (hne : 1 ≤ Z.length)
    (hnd : (A ++ Z).Nodup) (s : State) (m : List Bool) (hZtail : AllZero Z.tail s.basis) :
    let out := run (incOopMake A Z) m s
    out.phase = s.phase ∧
    regValue Z out.basis = (regValue A s.basis + b2n (s.basis (Z.headD 0))) % 2 ^ Z.length ∧
    (∀ w, w ∉ Z → out.basis w = s.basis w) := by
  induction Z generalizing A s m with
  | nil => simp at hne
  | cons z zs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      have hnd_a := List.nodup_cons.mp hnd
      have haz : a ≠ z := fun he => hnd_a.1 (by simp [he])
      cases zs with
      | nil =>
        have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hlen; omega)
        subst has
        refine ⟨rfl, ?_, fun w hw => by
          have hwz : w ≠ z := fun he => hw (by simp [he])
          simp [incOopMake, run, writeBit_ne _ hwz]⟩
        simp only [incOopMake, run, regValue_cons, regValue_nil, List.headD_cons, List.length_singleton,
          pow_one, writeBit_self, Nat.mul_zero, Nat.add_zero]
        cases s.basis a <;> cases s.basis z <;> rfl
      | cons z' zs' =>
        have haz' : a ≠ z' := fun he => hnd_a.1 (by simp [he])
        have hnd_z : (z :: z' :: zs').Nodup := (List.sublist_append_right (a :: as) _).nodup hnd
        have hzz' : z ≠ z' := fun he => (List.nodup_cons.mp hnd_z).1 (by simp [he])
        have hz_not_tail : z ∉ z' :: zs' := (List.nodup_cons.mp hnd_z).1
        have ha_not_tail : a ∉ z' :: zs' := fun hm => hnd_a.1 (by simp [hm])
        have hz'_not_as : z' ∉ as := fun hm => by
          have hsub : (as ++ z' :: zs').Sublist ((a :: as) ++ (z :: z' :: zs')) :=
            (List.sublist_cons_self a as).append (List.sublist_cons_self z (z' :: zs'))
          exact (List.nodup_append.mp (hsub.nodup hnd)).2.2 z' hm z' List.mem_cons_self rfl
        have hnd_rec : (as ++ z' :: zs').Nodup :=
          ((List.sublist_cons_self a as).append (List.sublist_cons_self z (z' :: zs'))).nodup hnd
        have hmc : measurementCount (incOopMake as (z' :: zs')) = 0 := by
          have hc := incOopMake_counts as (z' :: zs') (by simp at hlen ⊢; omega) (by simp)
          simp [progCounts] at hc; exact hc.2.1
        dsimp only [incOopMake]
        rw [List.append_assoc, run_append, show measurementCount [.CCX a z z'] = 0 from rfl, List.take_zero, List.drop_zero,
            run_append, hmc, List.take_zero, List.drop_zero]
        set s1 := run [.CCX a z z'] [] s
        have hs1_z' : s1.basis z' = (s.basis a && s.basis z) := by
          simp [s1, run, writeBit_self, hZtail z' List.mem_cons_self]
        have hs1_out : ∀ w, w ≠ z' → s1.basis w = s.basis w := fun w hw => by
          simp [s1, run, writeBit_ne _ hw]
        have hs1_zs' : AllZero zs' s1.basis := fun w hw => by
          have hne : w ≠ z' := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hnd_z).2).1 (he ▸ hw)
          rw [hs1_out w hne]; exact hZtail w (List.mem_cons_of_mem _ hw)
        obtain ⟨hp2, hv2, ho2⟩ := ih as (by simp at hlen ⊢; omega) (by simp) hnd_rec s1 [] hs1_zs'
        set s2 := run (incOopMake as (z' :: zs')) [] s1
        have hs2_as : regValue as s1.basis = regValue as s.basis :=
          regValue_congr as _ _ (fun w hw => hs1_out w (fun he => hz'_not_as (he ▸ hw)))
        have hs2_z : s2.basis z = s.basis z := (ho2 z hz_not_tail).trans (hs1_out z hzz')
        have hs2_a : s2.basis a = s.basis a := (ho2 a ha_not_tail).trans (hs1_out a haz')
        refine ⟨hp2, ?_, fun w hw => ?_⟩
        · have htl_eq : regValue (z' :: zs') (run [.CX a z] m s2).basis = regValue (z' :: zs') s2.basis :=
            regValue_congr (z' :: zs') _ _ (fun w hw => by
              have hwz : w ≠ z := fun he => hz_not_tail (he ▸ hw)
              simp [run, writeBit_ne _ hwz])
          have hz_eq : (run [.CX a z] m s2).basis z = (s.basis z ^^ s.basis a) := by
            simp [run, writeBit_self, hs2_z, hs2_a]
          rw [regValue_cons, hz_eq, htl_eq, hv2, hs2_as, List.headD_cons, hs1_z', regValue_cons, List.headD_cons]
          have hlen_p : (z :: z' :: zs').length = (z' :: zs').length + 1 := rfl
          rw [hlen_p, pow_succ, Nat.mul_comm (2 ^ (z' :: zs').length) 2]
          have hbit : b2n (s.basis a) + b2n (s.basis z) =
              b2n (s.basis z ^^ s.basis a) + 2 * b2n (s.basis a && s.basis z) := by
            cases s.basis a <;> cases s.basis z <;> rfl
          have hlt2 : b2n (s.basis z ^^ s.basis a) < 2 := by cases s.basis z <;> cases s.basis a <;> decide
          have hrhs : b2n (s.basis a) + 2 * regValue as s.basis + b2n (s.basis z) =
              b2n (s.basis z ^^ s.basis a) + 2 * (regValue as s.basis + b2n (s.basis a && s.basis z)) := by omega
          rw [hrhs, add_mul_mod_mul _ _ 2 _ hlt2]
        · simp only [List.mem_cons, not_or] at hw
          simp only [run, writeBit_ne _ hw.1]
          rw [ho2 w (by simp [hw.2]), hs1_out w hw.2.1]

private theorem incOop_cancel (A Z : List Wire) (hlen : A.length = Z.length) (hne : 1 ≤ Z.length)
    (hnd : (A ++ Z).Nodup) (s : State) (m1 m2 : List Bool) (hZtail : AllZero Z.tail s.basis) :
    run (incOopClear A Z) m2 (run (incOopMake A Z) m1 s) = s := by
  induction Z generalizing A s m1 m2 with
  | nil => simp at hne
  | cons z zs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      have hnd_a := List.nodup_cons.mp hnd
      have haz : a ≠ z := fun he => hnd_a.1 (by simp [he])
      cases zs with
      | nil =>
        have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hlen; omega)
        subst has
        apply OptSquareCore.state_ext
        · rfl
        intro w
        by_cases hw : w = z
        · subst hw; simp [incOopMake, incOopClear, run, writeBit_self, writeBit_ne _ haz]
        · simp [incOopMake, incOopClear, run, writeBit_ne _ hw]
      | cons z' zs' =>
        have haz' : a ≠ z' := fun he => hnd_a.1 (by simp [he])
        have hnd_z : (z :: z' :: zs').Nodup := (List.sublist_append_right (a :: as) _).nodup hnd
        have hzz' : z ≠ z' := fun he => (List.nodup_cons.mp hnd_z).1 (by simp [he])
        have hnd_rec : (as ++ z' :: zs').Nodup :=
          ((List.sublist_cons_self a as).append (List.sublist_cons_self z (z' :: zs'))).nodup hnd
        have hmc : measurementCount (incOopMake as (z' :: zs')) = 0 := by
          have hc := incOopMake_counts as (z' :: zs') (by simp at hlen ⊢; omega) (by simp)
          simp [progCounts] at hc; exact hc.2.1
        dsimp only [incOopMake, incOopClear]
        rw [List.append_assoc, List.append_assoc,
            run_append [.CCX a z z'], show measurementCount [.CCX a z z'] = 0 from rfl, List.take_zero, List.drop_zero,
            run_append (incOopMake as (z' :: zs')), hmc, List.take_zero, List.drop_zero]
        rw [run_append [.CX a z], show measurementCount [.CX a z] = 0 from rfl, List.take_zero, List.drop_zero,
            run_append (incOopClear as (z' :: zs'))]
        have hcx_inv : ∀ q : State, run [.CX a z] [] (run [.CX a z] m1 q) = q := fun q => by
          apply OptSquareCore.state_ext
          · rfl
          · intro w
            by_cases hw : w = z
            · subst hw; simp [run, writeBit_self, writeBit_ne _ haz]
            · simp [run, writeBit_ne _ hw]
        rw [hcx_inv]
        set s1 := run [.CCX a z z'] [] s
        have hs1_zs' : AllZero zs' s1.basis := fun w hw => by
          have hne : w ≠ z' := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hnd_z).2).1 (he ▸ hw)
          simp [s1, run, writeBit_ne _ hne, hZtail w (List.mem_cons_of_mem _ hw)]
        rw [ih as (by simp at hlen ⊢; omega) (by simp) hnd_rec s1 [] _ hs1_zs']
        rw [run_measureX_cz a z z' haz' hzz' s1 _ (by
          simp [s1, run, writeBit_self, writeBit_ne _ haz', writeBit_ne _ hzz', hZtail z' List.mem_cons_self])]
        apply OptSquareCore.state_ext
        · rfl
        intro w
        by_cases hw : w = z'
        · rw [hw]; simp [s1, run, writeBit_self, hZtail z' List.mem_cons_self]
        · simp [s1, run, writeBit_ne _ hw]

/-! ## Section 2: `k2HeldV3Make` / `k2HeldV3Clear` Construction and Counts -/

def k2PoolNeed (h : Nat) : Nat :=
  max (max (max ((h + 1) + max (h - 2) (triCarryNeed (h - 1)))
                ((2 * h - 1) + max (h - 3) (triCarryNeed (h - 2))))
           ((3 * h - 5) + max (h - 3) (triCarryNeed (h - 2))))
      (6 * h - 3)

private def nH3Of (h : Nat) : Nat := max (h - 2) (triCarryNeed (h - 1))
private def nH1Of (h : Nat) : Nat := max (h - 3) (triCarryNeed (h - 2))

private theorem nH3Of_ge_left (h : Nat) : h - 2 ≤ nH3Of h := le_max_left _ _
private theorem nH3Of_ge_tri (h : Nat) : triCarryNeed (h - 1) ≤ nH3Of h := le_max_right _ _
private theorem nH1Of_ge_left (h : Nat) : h - 3 ≤ nH1Of h := le_max_left _ _
private theorem nH1Of_ge_tri (h : Nat) : triCarryNeed (h - 2) ≤ nH1Of h := le_max_right _ _

private theorem k2PoolNeed_ge_s3 (h : Nat) : (h + 1) + nH3Of h ≤ k2PoolNeed h :=
  le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)

private theorem k2PoolNeed_ge_s1 (h : Nat) : (2 * h - 1) + nH1Of h ≤ k2PoolNeed h :=
  le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)

private theorem k2PoolNeed_ge_s2 (h : Nat) : (3 * h - 5) + nH1Of h ≤ k2PoolNeed h :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private theorem k2PoolNeed_ge_s4 (h : Nat) : 6 * h - 3 ≤ k2PoolNeed h :=
  le_max_right _ _

def k2Step3Make (h : Nat) (a b dst pool : List Wire) : Program :=
  let t := pool.take (h + 1)
  let p3 := pool.drop (h + 1)
  let tmp3 := p3.take (2 * h)
  let p3a := p3.drop (2 * h) ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))
  addOutOfPlace a b t ++
  ptriNoTopFullHeldMake t tmp3 p3a ++
  copyReg tmp3 ((dst.drop (h + 1)).take (2 * h)) ++
  ptriNoTopFullHeldClear t tmp3 p3a ++
  uncomputeAddOop0T a b t

def k2Step1BodyMake (h : Nat) (tmp1 dst p1Body : List Wire) : Program :=
  let one1 := p1Body.headD 0
  let one2 := (p1Body.drop 1).headD 0
  let cs1 := (p1Body.drop 2).take (2 * h - 1)
  let dMid := (dst.drop (h + 1)).take (2 * h)
  let dLo3 := (dst.drop 3).take (h - 2)
  [.X one1, .X one2] ++
  addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++
  [.X one2] ++
  subGidney tmp1 dMid cs1 (some one1) none ++
  [.X one1] ++
  [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] ++
  incOopMake ((tmp1.drop 2).take (h - 2)) dLo3

def k2Step1BodyClear (h : Nat) (tmp1 dst p1Body : List Wire) : Program :=
  let one1 := p1Body.headD 0
  let one2 := (p1Body.drop 1).headD 0
  let cs1 := (p1Body.drop 2).take (2 * h - 1)
  let dMid := (dst.drop (h + 1)).take (2 * h)
  let dLo3 := (dst.drop 3).take (h - 2)
  incOopClear ((tmp1.drop 2).take (h - 2)) dLo3 ++
  [.measureX (dLo3.headD 0) [] [.CZ (tmp1.headD 0) ((tmp1.drop 1).headD 0)]] ++
  [.X one1] ++
  addGidney tmp1 dMid cs1 (some one1) none ++
  [.X one2] ++
  subGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++
  [.X one1, .X one2]

def k2Step1Make (h : Nat) (a dst pool : List Wire) : Program :=
  let tmp1 := pool.take (2 * h - 2)
  let p1 := pool.drop (2 * h - 2)
  let nH1 := max (h - 3) (triCarryNeed (h - 2))
  let p1Held := p1.take nH1
  let p1Body := p1.drop nH1 ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))
  ptriNoTopFullHeldMake a tmp1 p1Held ++
  k2Step1BodyMake h tmp1 dst p1Body ++
  ptriNoTopFullHeldClear a tmp1 p1Held

def k2Step1Clear (h : Nat) (a dst pool : List Wire) : Program :=
  let tmp1 := pool.take (2 * h - 2)
  let p1 := pool.drop (2 * h - 2)
  let nH1 := max (h - 3) (triCarryNeed (h - 2))
  let p1Held := p1.take nH1
  let p1Body := p1.drop nH1 ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))
  ptriNoTopFullHeldMake a tmp1 p1Held ++
  k2Step1BodyClear h tmp1 dst p1Body ++
  ptriNoTopFullHeldClear a tmp1 p1Held

def k2Step2BodyMake (h : Nat) (tmp2 dst p2Body : List Wire) : Program :=
  let dMid := (dst.drop (h + 1)).take (2 * h)
  let dTopLo := (dst.drop (2 * h + 1)).take h
  let dTopHi := (dst.drop (3 * h + 1)).take (h - 2)
  let dHi0 := dTopHi.headD 0
  let cs2a := (p2Body ++ dst.drop (3 * h + 1)).take (2 * h - 1)
  let cs2b := (dst.take 3 ++ dst.drop (3 * h + 2)).take (h - 1)
  subGidney tmp2 dMid cs2a none none ++
  addGidney (tmp2.take h) dTopLo cs2b none (some dHi0) ++
  incOopMake (tmp2.drop h) dTopHi

def k2Step2BodyClear (h : Nat) (tmp2 dst p2Body : List Wire) : Program :=
  let dMid := (dst.drop (h + 1)).take (2 * h)
  let dTopLo := (dst.drop (2 * h + 1)).take h
  let dTopHi := (dst.drop (3 * h + 1)).take (h - 2)
  let dHi0 := dTopHi.headD 0
  let cs2a := (p2Body ++ dst.drop (3 * h + 1)).take (2 * h - 1)
  let cs2b := (dst.take 3 ++ dst.drop (3 * h + 2)).take (h - 1)
  incOopClear (tmp2.drop h) dTopHi ++
  subGidney (tmp2.take h) dTopLo cs2b none (some dHi0) ++
  addGidney tmp2 dMid cs2a none none

def k2Step2Make (h : Nat) (b dst pool : List Wire) : Program :=
  let tmp2 := pool.take (2 * h - 2)
  let p2 := pool.drop (2 * h - 2)
  let nH2 := max (h - 3) (triCarryNeed (h - 2))
  let p2Held := p2.take nH2
  let p2Body := p2.drop nH2 ++ dst.take 3
  ptriNoTopFullHeldMake b tmp2 p2Held ++
  k2Step2BodyMake h tmp2 dst p2Body ++
  ptriNoTopFullHeldClear b tmp2 p2Held

def k2Step2Clear (h : Nat) (b dst pool : List Wire) : Program :=
  let tmp2 := pool.take (2 * h - 2)
  let p2 := pool.drop (2 * h - 2)
  let nH2 := max (h - 3) (triCarryNeed (h - 2))
  let p2Held := p2.take nH2
  let p2Body := p2.drop nH2 ++ dst.take 3
  ptriNoTopFullHeldMake b tmp2 p2Held ++
  k2Step2BodyClear h tmp2 dst p2Body ++
  ptriNoTopFullHeldClear b tmp2 p2Held

def k2Step4Make (h : Nat) (a b dst pool : List Wire) : Program :=
  let a0 := a.headD 0
  let a1w := (a.drop 1).headD 0
  let a2w := (a.drop 2).headD 0
  let d0 := dst.headD 0
  let d2 := (dst.drop 2).headD 0
  let dTop := (dst.drop (4 * h - 1)).headD 0
  let c1 := pool.take h
  let c2 := (pool.drop h).take h
  let wc3 := (pool.drop (2 * h)).headD 0
  let cs4 := (pool.drop (2 * h + 1)).take (4 * h - 4)
  let src := a.drop 3 ++ c1 ++ c2 ++ b
  [.CX a0 d0, .X a0, .CCX a0 a1w d2, .X a0, .CCX a1w a2w wc3, .X wc3] ++
  copyReg a c1 ++ copyReg a c2 ++
  notReg (a.drop 3) ++
  addGidney src (dst.drop 3) cs4 (some wc3) none ++
  notReg (a.drop 3) ++
  copyReg a c2 ++ copyReg a c1 ++
  [.X wc3, .measureX wc3 [] [.CZ a1w a2w], .X dTop]

def k2Step4Clear (h : Nat) (a b dst pool : List Wire) : Program :=
  let a0 := a.headD 0
  let a1w := (a.drop 1).headD 0
  let a2w := (a.drop 2).headD 0
  let d0 := dst.headD 0
  let d2 := (dst.drop 2).headD 0
  let dTop := (dst.drop (4 * h - 1)).headD 0
  let c1 := pool.take h
  let c2 := (pool.drop h).take h
  let wc3 := (pool.drop (2 * h)).headD 0
  let cs4 := (pool.drop (2 * h + 1)).take (4 * h - 4)
  let src := a.drop 3 ++ c1 ++ c2 ++ b
  [.X dTop, .CCX a1w a2w wc3, .X wc3] ++
  copyReg a c1 ++ copyReg a c2 ++
  notReg (a.drop 3) ++
  subGidney src (dst.drop 3) cs4 (some wc3) none ++
  notReg (a.drop 3) ++
  copyReg a c2 ++ copyReg a c1 ++
  [.X wc3, .measureX wc3 [] [.CZ a1w a2w], .X a0, .measureX d2 [] [.CZ a0 a1w], .X a0, .CX a0 d0]

def k2HeldV3Make (xs dst pool : List Wire) : Program :=
  let h := xs.length / 2
  let a := xs.take h
  let b := xs.drop h
  k2Step3Make h a b dst pool ++
  k2Step1Make h a dst pool ++
  k2Step2Make h b dst pool ++
  k2Step4Make h a b dst pool

def k2HeldV3Clear (xs dst pool : List Wire) : Program :=
  let h := xs.length / 2
  let a := xs.take h
  let b := xs.drop h
  k2Step4Clear h a b dst pool ++
  k2Step2Clear h b dst pool ++
  k2Step1Clear h a dst pool ++
  k2Step3Make h a b dst pool

/-! ### Exact Closed-Form Counts for `k2HeldV3Make` and `k2HeldV3Clear` -/

def ptriMakeCnt (k : Nat) : Counts :=
  Counts.add
    (Counts.add ⟨0, 0, 3 * (k - 1)⟩
      (Counts.add (Counts.add ⟨0, 0, 2 * (k - 2)⟩ (addGidneyCnt (k - 2) (k - 2) true true))
        ⟨0, 0, 2 * (k - 1)⟩))
    ⟨triTofNeed (k - 2), 0, 10 * triTofNeed (k - 2) + 2 * (k - 3)⟩

def ptriClearCnt (k : Nat) : Counts :=
  Counts.add
    (Counts.add ⟨0, triTofNeed (k - 2), 10 * triTofNeed (k - 2) + 2 * (k - 3)⟩
      (if k - 2 = 1 then ⟨0, 1, 10⟩ else ⟨0, k - 2, 17 * (k - 2) - 5⟩))
    ⟨0, 0, 3 * (k - 1)⟩

def subGidneyCnt (aLen bLen : Nat) (hasCin hasCout : Bool) : Counts :=
  Counts.add ⟨0, 0, 2 * bLen⟩ (addGidneyCnt aLen bLen hasCin hasCout)

def k2Step3Cnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (Counts.add
    ⟨h, 0, 8 * h - 5⟩ (ptriMakeCnt (h + 1))) ⟨0, 0, 2 * h⟩) (ptriClearCnt (h + 1))) ⟨0, h, 6 * h - 2⟩

def k2Step1MakeCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨0, 0, 2⟩ (addGidneyCnt h (2 * h) false false)) ⟨0, 0, 1⟩)
    (subGidneyCnt (2 * h - 2) (2 * h) true false)) ⟨0, 0, 1⟩)
    ⟨1, 0, 1⟩) ⟨h - 3, 0, 2 * (h - 2) - 1⟩
  Counts.add (Counts.add (ptriMakeCnt h) body) (ptriClearCnt h)

def k2Step1ClearCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨0, h - 3, 3 * (h - 2) - 2⟩ ⟨0, 1, 2⟩) ⟨0, 0, 1⟩)
    (addGidneyCnt (2 * h - 2) (2 * h) true false)) ⟨0, 0, 1⟩)
    (subGidneyCnt h (2 * h) false false)) ⟨0, 0, 2⟩
  Counts.add (Counts.add (ptriMakeCnt h) body) (ptriClearCnt h)

def k2Step2MakeCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add
    (subGidneyCnt (2 * h - 2) (2 * h) false false)
    (addGidneyCnt h h false true))
    ⟨h - 3, 0, 2 * (h - 2) - 1⟩
  Counts.add (Counts.add (ptriMakeCnt h) body) (ptriClearCnt h)

def k2Step2ClearCnt (h : Nat) : Counts :=
  let body := Counts.add (Counts.add
    ⟨0, h - 3, 3 * (h - 2) - 2⟩
    (subGidneyCnt h h false true))
    (addGidneyCnt (2 * h - 2) (2 * h) false false)
  Counts.add (Counts.add (ptriMakeCnt h) body) (ptriClearCnt h)

def k2Step4MakeCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨2, 0, 6⟩ ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, h - 3⟩)
    (addGidneyCnt (4 * h - 3) (4 * h - 3) true false)) ⟨0, 0, h - 3⟩) ⟨0, 0, h⟩)
    (Counts.add ⟨0, 0, h⟩ ⟨0, 1, 4⟩)

def k2Step4ClearCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add (Counts.add
    ⟨1, 0, 3⟩ ⟨0, 0, h⟩) ⟨0, 0, h⟩) ⟨0, 0, h - 3⟩)
    (subGidneyCnt (4 * h - 3) (4 * h - 3) true false)) ⟨0, 0, h - 3⟩) ⟨0, 0, h⟩)
    (Counts.add ⟨0, 0, h⟩ ⟨0, 2, 8⟩)

def k2HeldV3MakeCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (k2Step3Cnt h) (k2Step1MakeCnt h)) (k2Step2MakeCnt h)) (k2Step4MakeCnt h)

def k2HeldV3ClearCnt (h : Nat) : Counts :=
  Counts.add (Counts.add (Counts.add (k2Step4ClearCnt h) (k2Step2ClearCnt h)) (k2Step1ClearCnt h)) (k2Step3Cnt h)

theorem k2HeldV3Make_counts (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    progCounts (k2HeldV3Make xs dst pool) = k2HeldV3MakeCnt h := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  rw [k2HeldV3Make, hh_eq]
  simp only [progCounts_append]
  have hs3 : progCounts (k2Step3Make h (xs.take h) (xs.drop h) dst pool) = k2Step3Cnt h := by
    rw [k2Step3Make]; simp only [progCounts_append]
    have ht3_len : (pool.take (h + 1)).length = h + 1 := by simp; omega
    have hdst3_len : ((pool.drop (h + 1)).take (2 * h)).length = 2 * h := by simp; omega
    have hp3_len : max (h - 2) (triCarryNeed (h - 1)) ≤
        ((pool.drop (h + 1)).drop (2 * h) ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))).length := by
      simp [hdst]; omega
    rw [addOutOfPlace_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega),
        ptriNoTopFullHeldMake_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len, show h + 1 - 3 = h - 2 by omega, show h + 1 - 2 = h - 1 by omega]; exact hp3_len),
        copyReg_counts _ _ (by rw [hdst3_len]; simp [hdst]; omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len, show h + 1 - 2 = h - 1 by omega]; exact le_trans (le_max_right _ _) hp3_len),
        uncomputeAddOop0T_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega)]
    simp only [ha_len, ht3_len, hdst3_len, Nat.add_sub_cancel, k2Step3Cnt, ptriMakeCnt, ptriClearCnt]
  have hs1 : progCounts (k2Step1Make h (xs.take h) dst pool) = k2Step1MakeCnt h := by
    rw [k2Step1Make, k2Step1BodyMake]; simp only [progCounts_append]
    have htmp1_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph1_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 2)))).length =
        max (h - 3) (triCarryNeed (h - 2)) := by simp; omega
    have hdMid_len : ((dst.drop (h + 1)).take (2 * h)).length = 2 * h := by simp [hdst]; omega
    have hdLo3_len : ((dst.drop 3).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    have hcs1_len : ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
        (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 2).take (2 * h - 1)).length =
        2 * h - 1 := by simp [hdst]; omega
    rw [ptriNoTopFullHeldMake_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len]) (by rw [ha_len, hph1_len]),
        addGidney_counts _ _ _ none none (by rw [hdMid_len, hcs1_len]),
        subGidney_counts _ _ _ (some _) none (by rw [hdMid_len, hcs1_len]),
        incOopMake_counts _ _ (by simp [htmp1_len, hdLo3_len]; omega) (by omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len])
          (by rw [ha_len, hph1_len]; omega)]
    have hx12 : progCounts [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).headD 0),
        .X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 1).headD 0)] = ⟨0, 0, 2⟩ := rfl
    have hx2 : progCounts [.X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 1).headD 0)] = ⟨0, 0, 1⟩ := rfl
    have hx1 : progCounts [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).headD 0)] = ⟨0, 0, 1⟩ := rfl
    have hccx : progCounts [.CCX ((pool.take (2 * h - 2)).headD 0)
          (((pool.take (2 * h - 2)).drop 1).headD 0) (((dst.drop 3).take (h - 2)).headD 0)] = ⟨1, 0, 1⟩ := rfl
    rw [hx12, hx2, hx1, hccx]
    simp only [ha_len, htmp1_len, hdMid_len, hdLo3_len, List.length_append, List.length_drop, List.length_take,
      List.length_cons, List.length_nil, Option.isSome_none, Option.isSome_some,
      show 2 * h - 2 - h + (0 + 1 + 1) = h by omega,
      show h - 2 - 1 = h - 3 by omega,
      k2Step1MakeCnt, ptriMakeCnt, ptriClearCnt, subGidneyCnt]
  have hs2 : progCounts (k2Step2Make h (xs.drop h) dst pool) = k2Step2MakeCnt h := by
    rw [k2Step2Make, k2Step2BodyMake]; simp only [progCounts_append]
    have htmp2_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph2_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 2)))).length =
        max (h - 3) (triCarryNeed (h - 2)) := by simp; omega
    have hdMid_len : ((dst.drop (h + 1)).take (2 * h)).length = 2 * h := by simp [hdst]; omega
    have hdTopLo_len : ((dst.drop (2 * h + 1)).take h).length = h := by simp [hdst]; omega
    have hdTopHi_len : ((dst.drop (3 * h + 1)).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    have hcs2a_len : ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++ dst.take 3) ++
        dst.drop (3 * h + 1)).take (2 * h - 1)).length = 2 * h - 1 := by simp [hdst]; omega
    have hcs2b_len : ((dst.take 3 ++ dst.drop (3 * h + 2)).take (h - 1)).length = h - 1 := by simp [hdst]; omega
    rw [ptriNoTopFullHeldMake_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len]) (by rw [hb_len, hph2_len]),
        subGidney_counts _ _ _ none none (by rw [hdMid_len, hcs2a_len]),
        addGidney_counts _ _ _ none (some _) (by rw [hdTopLo_len, hcs2b_len]),
        incOopMake_counts _ _ (by simp [htmp2_len, hdTopHi_len]; omega) (by omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len])
          (by rw [hb_len, hph2_len]; omega)]
    simp only [hb_len, htmp2_len, hdMid_len, hdTopLo_len, hdTopHi_len, List.length_take,
      Nat.min_eq_left (show h ≤ 2 * h - 2 by omega),
      Option.isSome_none, Option.isSome_some,
      show h - 2 - 1 = h - 3 by omega,
      k2Step2MakeCnt, ptriMakeCnt, ptriClearCnt, subGidneyCnt]
  have hs4 : progCounts (k2Step4Make h (xs.take h) (xs.drop h) dst pool) = k2Step4MakeCnt h := by
    rw [k2Step4Make]; simp only [progCounts_append]
    have hc1_len : (pool.take h).length = h := by simp; omega
    have hc2_len : ((pool.drop h).take h).length = h := by simp; omega
    have hcs4_len : ((pool.drop (2 * h + 1)).take (4 * h - 4)).length = 4 * h - 4 := by simp; omega
    have hsrc_len : ((xs.take h).drop 3 ++ pool.take h ++ (pool.drop h).take h ++ xs.drop h).length = 4 * h - 3 := by
      simp [ha_len, hb_len, hc1_len, hc2_len]; omega
    have hd3_len : (dst.drop 3).length = 4 * h - 3 := by simp [hdst]
    have hpre : progCounts [.CX ((xs.take h).headD 0) (dst.headD 0), .X ((xs.take h).headD 0),
        .CCX ((xs.take h).headD 0) (((xs.take h).drop 1).headD 0) ((dst.drop 2).headD 0),
        .X ((xs.take h).headD 0),
        .CCX (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0) ((pool.drop (2 * h)).headD 0),
        .X ((pool.drop (2 * h)).headD 0)] = ⟨2, 0, 6⟩ := rfl
    have hpost : progCounts [.X ((pool.drop (2 * h)).headD 0),
        .measureX ((pool.drop (2 * h)).headD 0) [] [.CZ (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0)],
        .X ((dst.drop (4 * h - 1)).headD 0)] = ⟨0, 1, 4⟩ := rfl
    rw [hpre, hpost, copyReg_counts _ _ (by rw [ha_len, hc1_len]), copyReg_counts _ _ (by rw [ha_len, hc2_len]),
        notReg_counts, addGidney_counts _ _ _ (some _) none (by rw [hd3_len, hcs4_len]; omega)]
    simp only [ha_len, hsrc_len, hd3_len, List.length_drop, Option.isSome_some, Option.isSome_none,
      k2Step4MakeCnt, Counts.add, Nat.add_assoc]
  rw [hs3, hs1, hs2, hs4, k2HeldV3MakeCnt]

theorem k2HeldV3Clear_counts (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    progCounts (k2HeldV3Clear xs dst pool) = k2HeldV3ClearCnt h := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  rw [k2HeldV3Clear, hh_eq]
  simp only [progCounts_append]
  have hs3 : progCounts (k2Step3Make h (xs.take h) (xs.drop h) dst pool) = k2Step3Cnt h := by
    rw [k2Step3Make]; simp only [progCounts_append]
    have ht3_len : (pool.take (h + 1)).length = h + 1 := by simp; omega
    have hdst3_len : ((pool.drop (h + 1)).take (2 * h)).length = 2 * h := by simp; omega
    have hp3_len : max (h - 2) (triCarryNeed (h - 1)) ≤
        ((pool.drop (h + 1)).drop (2 * h) ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))).length := by
      simp [hdst]; omega
    rw [addOutOfPlace_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega),
        ptriNoTopFullHeldMake_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len, show h + 1 - 3 = h - 2 by omega, show h + 1 - 2 = h - 1 by omega]; exact hp3_len),
        copyReg_counts _ _ (by rw [hdst3_len]; simp [hdst]; omega),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [ht3_len]; omega) (by rw [ht3_len, hdst3_len]; omega)
          (by rw [ht3_len, show h + 1 - 2 = h - 1 by omega]; exact le_trans (le_max_right _ _) hp3_len),
        uncomputeAddOop0T_counts _ _ _ (by rw [ha_len, hb_len]) (by rw [ha_len, ht3_len]) (by intro e; rw [e] at ha_len; simp at ha_len; omega)]
    simp only [ha_len, ht3_len, hdst3_len, Nat.add_sub_cancel, k2Step3Cnt, ptriMakeCnt, ptriClearCnt]
  have hs1 : progCounts (k2Step1Clear h (xs.take h) dst pool) = k2Step1ClearCnt h := by
    rw [k2Step1Clear, k2Step1BodyClear]; simp only [progCounts_append]
    have htmp1_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph1_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 2)))).length =
        max (h - 3) (triCarryNeed (h - 2)) := by simp; omega
    have hdMid_len : ((dst.drop (h + 1)).take (2 * h)).length = 2 * h := by simp [hdst]; omega
    have hdLo3_len : ((dst.drop 3).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    have hcs1_len : ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
        (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 2).take (2 * h - 1)).length =
        2 * h - 1 := by simp [hdst]; omega
    rw [ptriNoTopFullHeldMake_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len]) (by rw [ha_len, hph1_len]),
        incOopClear_counts _ _ (by simp [htmp1_len, hdLo3_len]; omega) (by omega),
        addGidney_counts _ _ _ (some _) none (by rw [hdMid_len, hcs1_len]),
        subGidney_counts _ _ _ none none (by rw [hdMid_len, hcs1_len]),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [ha_len]; omega) (by rw [ha_len, htmp1_len])
          (by rw [ha_len, hph1_len]; omega)]
    have hm1 : progCounts [.measureX (((dst.drop 3).take (h - 2)).headD 0) []
          [.CZ ((pool.take (2 * h - 2)).headD 0) (((pool.take (2 * h - 2)).drop 1).headD 0)]] = ⟨0, 1, 2⟩ := rfl
    have hx1 : progCounts [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).headD 0)] = ⟨0, 0, 1⟩ := rfl
    have hx2 : progCounts [.X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 1).headD 0)] = ⟨0, 0, 1⟩ := rfl
    have hx12 : progCounts [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).headD 0),
        .X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 1).headD 0)] = ⟨0, 0, 2⟩ := rfl
    rw [hm1, hx1, hx2, hx12]
    simp only [ha_len, htmp1_len, hdMid_len, hdLo3_len, List.length_append, List.length_drop, List.length_take,
      List.length_cons, List.length_nil, Option.isSome_none, Option.isSome_some,
      show 2 * h - 2 - h + (0 + 1 + 1) = h by omega,
      show h - 2 - 1 = h - 3 by omega,
      k2Step1ClearCnt, ptriMakeCnt, ptriClearCnt, subGidneyCnt]
  have hs2 : progCounts (k2Step2Clear h (xs.drop h) dst pool) = k2Step2ClearCnt h := by
    rw [k2Step2Clear, k2Step2BodyClear]; simp only [progCounts_append]
    have htmp2_len : (pool.take (2 * h - 2)).length = 2 * h - 2 := by simp; omega
    have hph2_len : ((pool.drop (2 * h - 2)).take (max (h - 3) (triCarryNeed (h - 2)))).length =
        max (h - 3) (triCarryNeed (h - 2)) := by simp; omega
    have hdMid_len : ((dst.drop (h + 1)).take (2 * h)).length = 2 * h := by simp [hdst]; omega
    have hdTopLo_len : ((dst.drop (2 * h + 1)).take h).length = h := by simp [hdst]; omega
    have hdTopHi_len : ((dst.drop (3 * h + 1)).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    have hcs2a_len : ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++ dst.take 3) ++
        dst.drop (3 * h + 1)).take (2 * h - 1)).length = 2 * h - 1 := by simp [hdst]; omega
    have hcs2b_len : ((dst.take 3 ++ dst.drop (3 * h + 2)).take (h - 1)).length = h - 1 := by simp [hdst]; omega
    rw [ptriNoTopFullHeldMake_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len]) (by rw [hb_len, hph2_len]),
        incOopClear_counts _ _ (by simp [htmp2_len, hdTopHi_len]; omega) (by omega),
        subGidney_counts _ _ _ none (some _) (by rw [hdTopLo_len, hcs2b_len]),
        addGidney_counts _ _ _ none none (by rw [hdMid_len, hcs2a_len]),
        ptriNoTopFullHeldClear_counts _ _ _ (by rw [hb_len]; omega) (by rw [hb_len, htmp2_len])
          (by rw [hb_len, hph2_len]; omega)]
    simp only [hb_len, htmp2_len, hdMid_len, hdTopLo_len, hdTopHi_len, List.length_take,
      Nat.min_eq_left (show h ≤ 2 * h - 2 by omega),
      Option.isSome_none, Option.isSome_some,
      show h - 2 - 1 = h - 3 by omega,
      k2Step2ClearCnt, ptriMakeCnt, ptriClearCnt, subGidneyCnt]
  have hs4 : progCounts (k2Step4Clear h (xs.take h) (xs.drop h) dst pool) = k2Step4ClearCnt h := by
    rw [k2Step4Clear]; simp only [progCounts_append]
    have hc1_len : (pool.take h).length = h := by simp; omega
    have hc2_len : ((pool.drop h).take h).length = h := by simp; omega
    have hcs4_len : ((pool.drop (2 * h + 1)).take (4 * h - 4)).length = 4 * h - 4 := by simp; omega
    have hsrc_len : ((xs.take h).drop 3 ++ pool.take h ++ (pool.drop h).take h ++ xs.drop h).length = 4 * h - 3 := by
      simp [ha_len, hb_len, hc1_len, hc2_len]; omega
    have hd3_len : (dst.drop 3).length = 4 * h - 3 := by simp [hdst]
    have hpre : progCounts [.X ((dst.drop (4 * h - 1)).headD 0),
        .CCX (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0) ((pool.drop (2 * h)).headD 0),
        .X ((pool.drop (2 * h)).headD 0)] = ⟨1, 0, 3⟩ := rfl
    have hpost : progCounts [.X ((pool.drop (2 * h)).headD 0),
        .measureX ((pool.drop (2 * h)).headD 0) [] [.CZ (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0)],
        .X ((xs.take h).headD 0),
        .measureX ((dst.drop 2).headD 0) [] [.CZ ((xs.take h).headD 0) (((xs.take h).drop 1).headD 0)],
        .X ((xs.take h).headD 0),
        .CX ((xs.take h).headD 0) (dst.headD 0)] = ⟨0, 2, 8⟩ := rfl
    rw [hpre, hpost, copyReg_counts _ _ (by rw [ha_len, hc1_len]), copyReg_counts _ _ (by rw [ha_len, hc2_len]),
        notReg_counts, subGidney_counts _ _ _ (some _) none (by rw [hd3_len, hcs4_len]; omega)]
    simp only [ha_len, hsrc_len, hd3_len, List.length_drop, Option.isSome_some, Option.isSome_none,
      k2Step4ClearCnt, subGidneyCnt, Counts.add, Nat.add_assoc]
  rw [hs4, hs2, hs1, hs3, k2HeldV3ClearCnt]

/-! ### Exact Concrete Count Checks (`h = 34, 33, 32`) -/

theorem k2_R5_make_cnt : k2HeldV3MakeCnt 34 = ⟨2083, 2112, 38953⟩ := by decide
theorem k2_R5_clear_cnt : k2HeldV3ClearCnt 34 = ⟨2019, 2176, 39215⟩ := by decide
theorem k2_R1_make_cnt : k2HeldV3MakeCnt 33 = ⟨1972, 2000, 36812⟩ := by decide
theorem k2_R1_clear_cnt : k2HeldV3ClearCnt 33 = ⟨1910, 2062, 37066⟩ := by decide
theorem k2_R6_make_cnt : k2HeldV3MakeCnt 32 = ⟨1864, 1891, 34731⟩ := by decide
theorem k2_R6_clear_cnt : k2HeldV3ClearCnt 32 = ⟨1804, 1951, 34977⟩ := by decide

/-! ## Section 3: Wire Containment (`k2HeldV3Make_wires`, `k2HeldV3Clear_wires`) -/

private theorem headD_drop_mem (l : List Wire) (n : Nat) (h : n < l.length) :
    (l.drop n).headD 0 ∈ l := by
  have hne : l.drop n ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
  cases h' : l.drop n with
  | nil => exact absurd h' hne
  | cons x xs =>
    have : x ∈ l.drop n := by rw [h']; exact List.mem_cons_self
    exact List.mem_of_mem_drop this

private theorem sublist_drop_take_pair {α : Type*} (l : List α) (n : Nat) :
    ((l.take n) ++ (l.drop n)).Sublist l := by
  rw [List.take_append_drop]

theorem k2HeldV3Make_wires (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    wires (k2HeldV3Make xs dst pool) ⊆ (xs ++ dst ++ pool).toFinset := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  intro w hw
  rw [k2HeldV3Make, hh_eq] at hw
  simp only [wires_append, Finset.mem_union] at hw
  have mem_all : ∀ {u}, u ∈ xs ∨ u ∈ dst ∨ u ∈ pool → u ∈ (xs ++ dst ++ pool).toFinset := fun hu => by
    rw [List.mem_toFinset]; simp only [List.mem_append]; tauto
  rcases hw with ((hw | hw) | hw) | hw
  · rw [k2Step3Make] at hw; simp only [wires_append, Finset.mem_union] at hw
    rcases hw with (((h0 | h0) | h0) | h0) | h0
    · have hm := List.mem_toFinset.mp (addOutOfPlace_wires _ _ _ h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_take h1
      · left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_take h1
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldMake_wires _ _ _ (by simp; omega) (by simp; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | (h1 | (h1 | h1))
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop h1
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [hdst]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldClear_wires _ _ _ (by simp; omega) (by simp; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | (h1 | (h1 | h1))
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop h1
    · have hm := List.mem_toFinset.mp (uncomputeAddOop0T_wires _ _ _ h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_take h1
      · left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_take h1
  · rw [k2Step1Make, k2Step1BodyMake] at hw; simp only [wires_append, Finset.mem_union] at hw
    set tmp1 := pool.take (2 * h - 2)
    set p1B := (pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))
    have hp1B_mem : ∀ u ∈ p1B, u ∈ xs ∨ u ∈ dst ∨ u ∈ pool := fun u hu => by
      simp only [p1B, List.mem_append] at hu
      rcases hu with h1 | h1 | h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop h1
    have hp1B_len : 2 * h + 1 ≤ p1B.length := by simp [p1B, hdst]; omega
    have htmp1_len : tmp1.length = 2 * h - 2 := by simp [tmp1]; omega
    have hdLo3_len : ((dst.drop 3).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    rcases hw with (h0 | ((((((h0 | h0) | h0) | h0) | h0) | h0) | h0)) | h0
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldMake_wires _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h0
      apply mem_all
      rcases h0 with rfl | rfl
      · exact hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
    · have hm := List.mem_toFinset.mp (addGidney_wires _ _ _ none none h0)
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, Option.toList_none, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with ((h1 | rfl | rfl) | h1) | h1
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
      · exact hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take h1))
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h0
      subst h0; exact mem_all (hp1B_mem _ (headD_drop_mem p1B 1 (by omega)))
    · have hm := List.mem_toFinset.mp (subGidney_wires _ _ _ (some _) none h0)
      simp only [List.mem_append, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with ((h1 | h1) | h1) | rfl
      · right; right; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take h1))
      · exact hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega))
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h0
      subst h0; exact mem_all (hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega)))
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false, or_assoc] at h0
      apply mem_all
      rcases h0 with rfl | rfl | rfl
      · right; right; exact List.mem_of_mem_take (by simpa using headD_drop_mem tmp1 0 (by omega))
      · right; right; exact List.mem_of_mem_take (headD_drop_mem tmp1 1 (by omega))
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take (by simpa using headD_drop_mem ((dst.drop 3).take (h - 2)) 0 (by omega)))
    · have hm := List.mem_toFinset.mp (incOopMake_wires _ _ h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h1))
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldClear_wires _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  · rw [k2Step2Make, k2Step2BodyMake] at hw; simp only [wires_append, Finset.mem_union] at hw
    set p2B := (pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++ dst.take 3
    have hp2B_mem : ∀ u ∈ p2B, u ∈ xs ∨ u ∈ dst ∨ u ∈ pool := fun u hu => by
      simp only [p2B, List.mem_append] at hu
      rcases hu with h1 | h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_take h1
    have hdTopHi_len : ((dst.drop (3 * h + 1)).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    rcases hw with (h0 | ((h0 | h0) | h0)) | h0
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldMake_wires _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (subGidney_wires _ _ _ none none h0)
      simp only [List.mem_append, Option.toList_none, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · right; right; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · rcases List.mem_append.mp (List.mem_of_mem_take h1) with h2 | h2
        · exact hp2B_mem _ h2
        · right; left; exact List.mem_of_mem_drop h2
    · have hm := List.mem_toFinset.mp (addGidney_wires _ _ _ none (some _) h0)
      simp only [List.mem_append, Option.toList_none, Option.toList_some, List.mem_singleton, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with ((h1 | h1) | h1) | rfl
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_take h1)
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · rcases List.mem_append.mp (List.mem_of_mem_take h1) with h2 | h2
        · right; left; exact List.mem_of_mem_take h2
        · right; left; exact List.mem_of_mem_drop h2
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take (by simpa using headD_drop_mem ((dst.drop (3 * h + 1)).take (h - 2)) 0 (by omega)))
    · have hm := List.mem_toFinset.mp (incOopMake_wires _ _ h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldClear_wires _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  · rw [k2Step4Make] at hw; simp only [wires_append, Finset.mem_union] at hw
    have ha0 : (xs.take h).headD 0 ∈ xs := List.mem_of_mem_take (by simpa using headD_drop_mem (xs.take h) 0 (by omega))
    have ha1 : ((xs.take h).drop 1).headD 0 ∈ xs := List.mem_of_mem_take (headD_drop_mem (xs.take h) 1 (by omega))
    have ha2 : ((xs.take h).drop 2).headD 0 ∈ xs := List.mem_of_mem_take (headD_drop_mem (xs.take h) 2 (by omega))
    have hd0 : dst.headD 0 ∈ dst := by simpa using headD_drop_mem dst 0 (by omega)
    have hd2 : (dst.drop 2).headD 0 ∈ dst := headD_drop_mem dst 2 (by omega)
    have hdT : (dst.drop (4 * h - 1)).headD 0 ∈ dst := headD_drop_mem dst (4 * h - 1) (by omega)
    have hwc : (pool.drop (2 * h)).headD 0 ∈ pool := headD_drop_mem pool (2 * h) (by omega)
    rcases hw with (((((((h0 | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false, or_assoc] at h0
      apply mem_all
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp ((notReg_wires _) ▸ h0)
      exact mem_all (Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop hm)))
    · have hm := List.mem_toFinset.mp (addGidney_wires _ _ _ (some _) none h0)
      simp only [List.mem_append, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with (((((h1 | h1) | h1) | h1) | h1) | h1) | rfl
      · left; exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · left; exact List.mem_of_mem_drop h1
      · right; left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · right; right; exact hwc
    · have hm := List.mem_toFinset.mp ((notReg_wires _) ▸ h0)
      exact mem_all (Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop hm)))
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
    · simp only [wires, Instr.wires, correctionWires, List.foldl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false, or_assoc] at h0
      apply mem_all
      rcases h0 with rfl | rfl | rfl | rfl | rfl <;> tauto

theorem k2HeldV3Clear_wires (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) :
    wires (k2HeldV3Clear xs dst pool) ⊆ (xs ++ dst ++ pool).toFinset := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  intro w hw
  rw [k2HeldV3Clear, hh_eq] at hw
  simp only [wires_append, Finset.mem_union] at hw
  have mem_all : ∀ {u}, u ∈ xs ∨ u ∈ dst ∨ u ∈ pool → u ∈ (xs ++ dst ++ pool).toFinset := fun hu => by
    rw [List.mem_toFinset]; simp only [List.mem_append]; tauto
  rcases hw with ((hw | hw) | hw) | hw
  · rw [k2Step4Clear] at hw; simp only [wires_append, Finset.mem_union] at hw
    have ha0 : (xs.take h).headD 0 ∈ xs := List.mem_of_mem_take (by simpa using headD_drop_mem (xs.take h) 0 (by omega))
    have ha1 : ((xs.take h).drop 1).headD 0 ∈ xs := List.mem_of_mem_take (headD_drop_mem (xs.take h) 1 (by omega))
    have ha2 : ((xs.take h).drop 2).headD 0 ∈ xs := List.mem_of_mem_take (headD_drop_mem (xs.take h) 2 (by omega))
    have hd0 : dst.headD 0 ∈ dst := by simpa using headD_drop_mem dst 0 (by omega)
    have hd2 : (dst.drop 2).headD 0 ∈ dst := headD_drop_mem dst 2 (by omega)
    have hdT : (dst.drop (4 * h - 1)).headD 0 ∈ dst := headD_drop_mem dst (4 * h - 1) (by omega)
    have hwc : (pool.drop (2 * h)).headD 0 ∈ pool := headD_drop_mem pool (2 * h) (by omega)
    rcases hw with (((((((h0 | h0) | h0) | h0) | h0) | h0) | h0) | h0) | h0
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false, or_assoc] at h0
      exact mem_all (by rcases h0 with rfl | rfl | rfl | rfl | rfl <;> tauto)
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp ((notReg_wires _) ▸ h0)
      exact mem_all (Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop hm)))
    · have hm := List.mem_toFinset.mp (subGidney_wires _ _ _ (some _) none h0)
      simp only [List.mem_append, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with (((((h1 | h1) | h1) | h1) | h1) | h1) | rfl
      · left; exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · left; exact List.mem_of_mem_drop h1
      · right; left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · right; right; exact hwc
    · have hm := List.mem_toFinset.mp ((notReg_wires _) ▸ h0)
      exact mem_all (Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop hm)))
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (copyReg_wires _ _ (by simp [ha_len]; omega) h0); simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
    · simp only [wires, Instr.wires, correctionWires, List.foldl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false, or_assoc] at h0
      apply mem_all
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · rw [k2Step2Clear, k2Step2BodyClear] at hw; simp only [wires_append, Finset.mem_union] at hw
    set p2B := (pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++ dst.take 3
    have hp2B_mem : ∀ u ∈ p2B, u ∈ xs ∨ u ∈ dst ∨ u ∈ pool := fun u hu => by
      simp only [p2B, List.mem_append] at hu
      rcases hu with h1 | h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_take h1
    have hdTopHi_len : ((dst.drop (3 * h + 1)).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    rcases hw with (h0 | ((h0 | h0) | h0)) | h0
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldMake_wires _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (incOopClear_wires _ _ h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (subGidney_wires _ _ _ none (some _) h0)
      simp only [List.mem_append, Option.toList_none, Option.toList_some, List.mem_singleton, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with ((h1 | h1) | h1) | rfl
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_take h1)
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · rcases List.mem_append.mp (List.mem_of_mem_take h1) with h2 | h2
        · right; left; exact List.mem_of_mem_take h2
        · right; left; exact List.mem_of_mem_drop h2
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take (by simpa using headD_drop_mem ((dst.drop (3 * h + 1)).take (h - 2)) 0 (by omega)))
    · have hm := List.mem_toFinset.mp (addGidney_wires _ _ _ none none h0)
      simp only [List.mem_append, Option.toList_none, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · right; right; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · rcases List.mem_append.mp (List.mem_of_mem_take h1) with h2 | h2
        · exact hp2B_mem _ h2
        · right; left; exact List.mem_of_mem_drop h2
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldClear_wires _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_drop h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  · rw [k2Step1Clear, k2Step1BodyClear] at hw; simp only [wires_append, Finset.mem_union] at hw
    set tmp1 := pool.take (2 * h - 2)
    set p1B := (pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))
    have hp1B_mem : ∀ u ∈ p1B, u ∈ xs ∨ u ∈ dst ∨ u ∈ pool := fun u hu => by
      simp only [p1B, List.mem_append] at hu
      rcases hu with h1 | h1 | h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_drop h1)
      · right; left; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop h1
    have hp1B_len : 2 * h + 1 ≤ p1B.length := by simp [p1B, hdst]; omega
    have htmp1_len : tmp1.length = 2 * h - 2 := by simp [tmp1]; omega
    have hdLo3_len : ((dst.drop 3).take (h - 2)).length = h - 2 := by simp [hdst]; omega
    rcases hw with (h0 | ((((((h0 | h0) | h0) | h0) | h0) | h0) | h0)) | h0
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldMake_wires _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · have hm := List.mem_toFinset.mp (incOopClear_wires _ _ h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with h1 | h1
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take h1))
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    · simp only [wires, Instr.wires, correctionWires, List.foldl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false, or_assoc] at h0
      apply mem_all
      rcases h0 with rfl | rfl | rfl
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take (by simpa using headD_drop_mem ((dst.drop 3).take (h - 2)) 0 (by omega)))
      · right; right; exact List.mem_of_mem_take (by simpa using headD_drop_mem tmp1 0 (by omega))
      · right; right; exact List.mem_of_mem_take (headD_drop_mem tmp1 1 (by omega))
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h0
      subst h0; exact mem_all (hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega)))
    · have hm := List.mem_toFinset.mp (addGidney_wires _ _ _ (some _) none h0)
      simp only [List.mem_append, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with ((h1 | h1) | h1) | rfl
      · right; right; exact List.mem_of_mem_take h1
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take h1))
      · exact hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega))
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h0
      subst h0; exact mem_all (hp1B_mem _ (headD_drop_mem p1B 1 (by omega)))
    · have hm := List.mem_toFinset.mp (subGidney_wires _ _ _ none none h0)
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, Option.toList_none, List.not_mem_nil, or_false] at hm
      apply mem_all
      rcases hm with ((h1 | rfl | rfl) | h1) | h1
      · right; right; exact List.mem_of_mem_take (List.mem_of_mem_drop h1)
      · exact hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
      · right; left; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
      · exact hp1B_mem _ (List.mem_of_mem_drop (List.mem_of_mem_take h1))
    · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h0
      apply mem_all
      rcases h0 with rfl | rfl
      · exact hp1B_mem _ (by simpa using headD_drop_mem p1B 0 (by omega))
      · exact hp1B_mem _ (headD_drop_mem p1B 1 (by omega))
    · have hm := List.mem_toFinset.mp (ptriNoTopFullHeldClear_wires _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h0)
      simp only [List.mem_append] at hm
      apply mem_all
      rcases hm with (h1 | h1) | h1
      · left; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_take h1
      · right; right; exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
  · exact k2HeldV3Make_wires h xs dst pool hh hxs hdst hpool (by rw [k2HeldV3Make, hh_eq]; simp [wires_append, hw])

/-! ## Section 4: `GatePhysical` (`k2HeldV3Make_physical`, `k2HeldV3Clear_physical`) -/

private theorem nodup_of_perm_sublist {α : Type*} {l1 l2 l3 : List α}
    (hp : List.Perm l1 l2) (hs : l2.Sublist l3) (h3 : l3.Nodup) : l1.Nodup :=
  hp.nodup_iff.mpr (hs.nodup h3)

private theorem nodup_split3 {α : Type*} (l : List α) (k1 k2 : Nat) (hnd : l.Nodup) :
    (l.take k1 ++ (l.drop k1).take k2 ++ (l.drop k1).drop k2).Nodup := by
  rwa [List.append_assoc, List.take_append_drop, List.take_append_drop]

private theorem headD_pair_sublist (l : List Wire) (h : 2 ≤ l.length) :
    ([l.headD 0, (l.drop 1).headD 0] ++ l.drop 2).Sublist l := by
  rcases l with _ | ⟨x, _ | ⟨y, rs⟩⟩ <;> simp at h ⊢

private theorem headD_sublist (l : List Wire) (h : 1 ≤ l.length) :
    ([l.headD 0] ++ l.drop 1).Sublist l := by
  rcases l with _ | ⟨x, rs⟩ <;> simp at h ⊢

private theorem dst_step3_perm (h : Nat) (dst : List Wire) (hh : 6 ≤ h) (hdst : dst.length = 4 * h) :
    List.Perm ((dst.drop (h + 1)).take (2 * h) ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))) dst := by
  have h1 : dst = dst.take (h + 1) ++ ((dst.drop (h + 1)).take (2 * h) ++ dst.drop (3 * h + 1)) := by
    conv_lhs => rw [← List.take_append_drop (h + 1) dst]
    congr 1
    conv_lhs => rw [← List.take_append_drop (2 * h) (dst.drop (h + 1))]
    rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega]
  conv_rhs => rw [h1]
  rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega

private theorem dst_bor3_mem (h : Nat) (dst : List Wire) {w : Wire}
    (hw : w ∈ dst.take (h + 1) ++ dst.drop (3 * h + 1)) : w ∈ dst := by
  rcases List.mem_append.mp hw with h1 | h1
  · exact List.mem_of_mem_take h1
  · exact List.mem_of_mem_drop h1

theorem k2Step3Make_physical (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    GatePhysical (k2Step3Make h (xs.take h) (xs.drop h) dst pool) := by
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  set a := xs.take h; set b := xs.drop h
  set t := pool.take (h + 1); set tmp3 := (pool.drop (h + 1)).take (2 * h)
  set p3Tail := (pool.drop (h + 1)).drop (2 * h)
  set dMid := (dst.drop (h + 1)).take (2 * h)
  set dBor3 := dst.take (h + 1) ++ dst.drop (3 * h + 1)
  have hnd_ab_t : (a ++ b ++ t).Nodup := by
    have hsub : (a ++ b ++ t).Sublist (xs ++ dst ++ pool) := by
      rw [show a ++ b = xs from List.take_append_drop h xs]
      exact (List.sublist_append_left xs dst).append (List.take_sublist _ _)
    exact hsub.nodup hnd
  have hnd_all3 : (dMid ++ t ++ tmp3 ++ (p3Tail ++ dBor3)).Nodup := by
    have h1 : (dMid ++ dBor3 ++ (t ++ tmp3 ++ p3Tail)).Nodup := by
      have hp : List.Perm (dMid ++ dBor3 ++ (t ++ tmp3 ++ p3Tail)) (dst ++ pool) :=
        (dst_step3_perm h dst hh hdst).append (by rw [List.append_assoc, List.take_append_drop, List.take_append_drop])
      exact hp.nodup_iff.mpr ((List.sublist_append_right xs (dst ++ pool)).nodup (by simpa [List.append_assoc] using hnd))
    have hperm : List.Perm (dMid ++ t ++ tmp3 ++ (p3Tail ++ dBor3)) (dMid ++ dBor3 ++ (t ++ tmp3 ++ p3Tail)) := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega
    exact hperm.nodup_iff.mpr h1
  have hnd_t_tmp_p3 : (t ++ tmp3 ++ (p3Tail ++ dBor3)).Nodup :=
    ((List.sublist_append_right dMid _).nodup (by simpa [List.append_assoc] using hnd_all3))
  have hnd_cp : (tmp3 ++ dMid).Nodup := by
    have hperm : List.Perm (tmp3 ++ dMid) (dMid ++ tmp3) := List.perm_append_comm
    have hsub : (dMid ++ tmp3).Sublist (dMid ++ t ++ tmp3 ++ (p3Tail ++ dBor3)) := by
      simp only [List.append_assoc]
      exact (List.Sublist.refl dMid).append (List.sublist_append_of_sublist_right (List.sublist_append_left tmp3 _))
    exact nodup_of_perm_sublist hperm hsub hnd_all3
  have ht3_len : t.length = h + 1 := by simp [t]; omega
  have htmp3_len : tmp3.length = 2 * h := by simp [tmp3]; omega
  have hp3a_len : max (h - 2) (triCarryNeed (h - 1)) ≤ (p3Tail ++ dBor3).length := by
    simp [p3Tail, dBor3, hdst]; omega
  rw [k2Step3Make]
  exact gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append
    (addOutOfPlace_physical a b t hnd_ab_t)
    (ptriNoTopFullHeldMake_physical t tmp3 (p3Tail ++ dBor3) (by omega) (by omega) hnd_t_tmp_p3))
    (copyReg_physical tmp3 dMid hnd_cp))
    (ptriNoTopFullHeldClear_physical t tmp3 (p3Tail ++ dBor3) (by omega) (by omega) hnd_t_tmp_p3))
    (uncomputeAddOop0T_physical a b t hnd_ab_t)

private theorem k2Step1_nodups (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    let a := xs.take h
    let tmp1 := pool.take (2 * h - 2)
    let nH1 := nH1Of h
    let p1Held := (pool.drop (2 * h - 2)).take nH1
    let p1Body := (pool.drop (2 * h - 2)).drop nH1 ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1))
    let one1 := p1Body.headD 0
    let one2 := (p1Body.drop 1).headD 0
    let cs1 := (p1Body.drop 2).take (2 * h - 1)
    let dMid := (dst.drop (h + 1)).take (2 * h)
    let dLo3 := (dst.drop 3).take (h - 2)
    (a ++ tmp1 ++ p1Held).Nodup ∧
    (tmp1 ++ dLo3).Nodup ∧
    ((tmp1.drop h ++ [one1, one2]) ++ dMid ++ cs1).Nodup ∧
    (tmp1 ++ dMid ++ cs1 ++ [one1]).Nodup := by
  intro a tmp1 nH1 p1Held p1Body one1 one2 cs1 dMid dLo3
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp1B_len : 2 * h + 1 ≤ p1Body.length := by simp [p1Body, nH1, hdst]; omega
  have hnd_a : (a ++ tmp1 ++ p1Held).Nodup := by
    have hsub : (a ++ tmp1 ++ p1Held).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.take_sublist _ _).append (List.sublist_append_of_sublist_right
        (((List.Sublist.refl tmp1).append (List.take_sublist _ _)).trans (sublist_drop_take_pair pool (2 * h - 2))))
    exact hsub.nodup hnd
  have hnd_dp : (dMid ++ tmp1 ++ p1Body).Nodup := by
    have h1 : (dst ++ pool).Nodup := (List.sublist_append_right xs (dst ++ pool)).nodup (by simpa [List.append_assoc] using hnd)
    have h2 : (dMid ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1)) ++ (tmp1 ++ p1Held ++ (pool.drop (2 * h - 2)).drop nH1)).Nodup := by
      have hp : List.Perm (dMid ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1)) ++ (tmp1 ++ p1Held ++ (pool.drop (2 * h - 2)).drop nH1)) (dst ++ pool) :=
        (dst_step3_perm h dst hh hdst).append (by rw [List.append_assoc, List.take_append_drop, List.take_append_drop])
      exact hp.nodup_iff.mpr h1
    have hsub : (dMid ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1)) ++ (tmp1 ++ (pool.drop (2 * h - 2)).drop nH1)).Sublist
        (dMid ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1)) ++ (tmp1 ++ p1Held ++ (pool.drop (2 * h - 2)).drop nH1)) := by
      simp only [List.append_assoc]
      exact (List.Sublist.refl _).append ((List.Sublist.refl _).append ((List.Sublist.refl _).append
        ((List.Sublist.refl tmp1).append (List.sublist_append_right p1Held _))))
    have hperm : List.Perm (dMid ++ tmp1 ++ p1Body)
        (dMid ++ (dst.take (h + 1) ++ dst.drop (3 * h + 1)) ++ (tmp1 ++ (pool.drop (2 * h - 2)).drop nH1)) := by
      dsimp only [p1Body]; rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega
    exact nodup_of_perm_sublist hperm hsub h2
  have hnd_td : (tmp1 ++ dLo3).Nodup := by
    have h1 : (dLo3 ++ tmp1).Sublist (dst ++ pool) :=
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).append (List.take_sublist _ _)
    exact List.perm_append_comm.nodup_iff.mpr
      (h1.nodup ((List.sublist_append_right xs (dst ++ pool)).nodup (by simpa [List.append_assoc] using hnd)))
  have hnd_body : (dMid ++ tmp1 ++ ([one1, one2] ++ cs1)).Nodup := by
    have hsub1 : ([one1, one2] ++ cs1).Sublist p1Body :=
      ((List.Sublist.refl [one1, one2]).append (List.take_sublist _ _)).trans (headD_pair_sublist p1Body (by omega))
    exact ((List.Sublist.refl (dMid ++ tmp1)).append hsub1).nodup hnd_dp
  refine ⟨hnd_a, hnd_td, ?_, ?_⟩
  · have hsub : (dMid ++ tmp1.drop h ++ ([one1, one2] ++ cs1)).Sublist (dMid ++ tmp1 ++ ([one1, one2] ++ cs1)) :=
      ((List.Sublist.refl dMid).append (List.drop_sublist h tmp1)).append (List.Sublist.refl _)
    have hperm : List.Perm ((tmp1.drop h ++ [one1, one2]) ++ dMid ++ cs1)
        (dMid ++ tmp1.drop h ++ ([one1, one2] ++ cs1)) := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega
    exact nodup_of_perm_sublist hperm hsub hnd_body
  · have hsub : (dMid ++ tmp1 ++ ([one1] ++ cs1)).Sublist (dMid ++ tmp1 ++ ([one1, one2] ++ cs1)) := by
      refine (List.Sublist.refl (dMid ++ tmp1)).append ?_
      exact (List.Sublist.cons₂ one1 (List.Sublist.cons one2 (List.nil_sublist _))).append (List.Sublist.refl cs1)
    have hperm : List.Perm (tmp1 ++ dMid ++ cs1 ++ [one1]) (dMid ++ tmp1 ++ ([one1] ++ cs1)) := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega
    exact nodup_of_perm_sublist hperm hsub hnd_body

private theorem k2Step2_nodups (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    let b := xs.drop h
    let tmp2 := pool.take (2 * h - 2)
    let nH2 := max (h - 3) (triCarryNeed (h - 2))
    let p2Held := (pool.drop (2 * h - 2)).take nH2
    let p2Body := (pool.drop (2 * h - 2)).drop nH2 ++ dst.take 3
    let dMid := (dst.drop (h + 1)).take (2 * h)
    let dTopLo := (dst.drop (2 * h + 1)).take h
    let dTopHi := (dst.drop (3 * h + 1)).take (h - 2)
    let dHi0 := dTopHi.headD 0
    let cs2a := (p2Body ++ dst.drop (3 * h + 1)).take (2 * h - 1)
    let cs2b := (dst.take 3 ++ dst.drop (3 * h + 2)).take (h - 1)
    (b ++ tmp2 ++ p2Held).Nodup ∧
    (tmp2 ++ dMid ++ cs2a).Nodup ∧
    (tmp2.take h ++ dTopLo ++ cs2b ++ [dHi0]).Nodup ∧
    (tmp2.drop h ++ dTopHi).Nodup := by
  intro b tmp2 nH2 p2Held p2Body dMid dTopLo dTopHi dHi0 cs2a cs2b
  have hnd_dp : (dst ++ pool).Nodup :=
    (List.sublist_append_right xs (dst ++ pool)).nodup (by simpa [List.append_assoc] using hnd)
  have hnd_b : (b ++ tmp2 ++ p2Held).Nodup := by
    have hsub : (b ++ tmp2 ++ p2Held).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.drop_sublist h xs).append (List.sublist_append_of_sublist_right
        (((List.Sublist.refl tmp2).append (List.take_sublist _ _)).trans (sublist_drop_take_pair pool (2 * h - 2))))
    exact hsub.nodup hnd
  have hnd_a : (tmp2 ++ dMid ++ cs2a).Nodup := by
    have hdst_sub : (dst.take 3 ++ dMid ++ dst.drop (3 * h + 1)).Sublist dst := by
      have h1 : dst = dst.take 3 ++ ((dst.drop 3).take (h - 2) ++ (dMid ++ dst.drop (3 * h + 1))) := by
        conv_lhs => rw [← List.take_append_drop 3 dst]
        congr 1
        conv_lhs => rw [← List.take_append_drop (h - 2) (dst.drop 3)]
        congr 1
        rw [List.drop_drop, show 3 + (h - 2) = h + 1 by omega]
        conv_lhs => rw [← List.take_append_drop (2 * h) (dst.drop (h + 1))]
        rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by omega]
      conv_rhs => rw [h1]
      simp only [List.append_assoc]
      exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
    have hpool_sub : (tmp2 ++ (pool.drop (2 * h - 2)).drop nH2).Sublist pool := by
      have h1 : pool = tmp2 ++ (p2Held ++ (pool.drop (2 * h - 2)).drop nH2) := by
        dsimp only [tmp2, p2Held]; rw [List.take_append_drop, List.take_append_drop]
      conv_rhs => rw [h1]
      exact (List.Sublist.refl tmp2).append (List.sublist_append_right p2Held _)
    have hbig : ((dst.take 3 ++ dMid ++ dst.drop (3 * h + 1)) ++ (tmp2 ++ (pool.drop (2 * h - 2)).drop nH2)).Nodup :=
      (hdst_sub.append hpool_sub).nodup hnd_dp
    have hperm : List.Perm (tmp2 ++ dMid ++ (p2Body ++ dst.drop (3 * h + 1)))
        ((dst.take 3 ++ dMid ++ dst.drop (3 * h + 1)) ++ (tmp2 ++ (pool.drop (2 * h - 2)).drop nH2)) := by
      dsimp only [p2Body]; rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega
    exact ((List.Sublist.refl (tmp2 ++ dMid)).append (List.take_sublist _ _)).nodup (hperm.nodup_iff.mpr hbig)
  have hnd_c : (tmp2.take h ++ dTopLo ++ cs2b ++ [dHi0]).Nodup := by
    have hdhi0_eq : dst.drop (3 * h + 1) = dHi0 :: dst.drop (3 * h + 2) := by
      have hlen : 1 ≤ (dst.drop (3 * h + 1)).length := by simp [hdst]; omega
      cases h' : dst.drop (3 * h + 1) with
      | nil => rw [h'] at hlen; simp at hlen
      | cons x rs =>
        have hd1 : dHi0 = x := by
          dsimp only [dHi0, dTopHi]; rw [h']
          cases h2 : h - 2 with | zero => omega | succ k => rfl
        have hdrop : dst.drop (3 * h + 2) = rs := by
          rw [show 3 * h + 2 = (3 * h + 1) + 1 by omega, ← List.drop_drop, h']; rfl
        rw [hd1, hdrop]
    have hdst_sub : (dst.take 3 ++ dTopLo ++ [dHi0] ++ dst.drop (3 * h + 2)).Sublist dst := by
      have h1 : dst = dst.take 3 ++ ((dst.drop 3).take (2 * h - 2) ++ (dTopLo ++ ([dHi0] ++ dst.drop (3 * h + 2)))) := by
        conv_lhs => rw [← List.take_append_drop 3 dst]
        congr 1
        conv_lhs => rw [← List.take_append_drop (2 * h - 2) (dst.drop 3)]
        congr 1
        rw [List.drop_drop, show 3 + (2 * h - 2) = 2 * h + 1 by omega]
        conv_lhs => rw [← List.take_append_drop h (dst.drop (2 * h + 1))]
        rw [List.drop_drop, show 2 * h + 1 + h = 3 * h + 1 by omega, hdhi0_eq]; rfl
      conv_rhs => rw [h1]
      simp only [List.append_assoc]
      exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
    have hbig : ((dst.take 3 ++ dTopLo ++ [dHi0] ++ dst.drop (3 * h + 2)) ++ tmp2.take h).Nodup :=
      (hdst_sub.append ((List.take_sublist _ _).trans (List.take_sublist _ _))).nodup hnd_dp
    have hperm : List.Perm (tmp2.take h ++ dTopLo ++ (dst.take 3 ++ dst.drop (3 * h + 2)) ++ [dHi0])
        ((dst.take 3 ++ dTopLo ++ [dHi0] ++ dst.drop (3 * h + 2)) ++ tmp2.take h) := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega
    have hsub : (tmp2.take h ++ dTopLo ++ cs2b ++ [dHi0]).Sublist
        (tmp2.take h ++ dTopLo ++ (dst.take 3 ++ dst.drop (3 * h + 2)) ++ [dHi0]) :=
      ((List.Sublist.refl (tmp2.take h ++ dTopLo)).append (List.take_sublist _ _)).append (List.Sublist.refl _)
    exact hsub.nodup (hperm.nodup_iff.mpr hbig)
  have hnd_d : (tmp2.drop h ++ dTopHi).Nodup := by
    have hsub : (dTopHi ++ tmp2.drop h).Sublist (dst ++ pool) :=
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).append
        ((List.drop_sublist _ _).trans (List.take_sublist _ _))
    exact List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_dp)
  exact ⟨hnd_b, hnd_a, hnd_c, hnd_d⟩

private theorem k2Step4_nodups (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    let a := xs.take h
    let b := xs.drop h
    let a0 := a.headD 0
    let a1w := (a.drop 1).headD 0
    let a2w := (a.drop 2).headD 0
    let d0 := dst.headD 0
    let d2 := (dst.drop 2).headD 0
    let c1 := pool.take h
    let c2 := (pool.drop h).take h
    let wc3 := (pool.drop (2 * h)).headD 0
    let cs4 := (pool.drop (2 * h + 1)).take (4 * h - 4)
    [a0, a1w, a2w, d0, d2, wc3].Nodup ∧
    (a ++ c1).Nodup ∧
    (a ++ c2).Nodup ∧
    (a.drop 3).Nodup ∧
    ((a.drop 3 ++ c1 ++ c2 ++ b) ++ dst.drop 3 ++ cs4 ++ [wc3]).Nodup := by
  intro a b a0 a1w a2w d0 d2 c1 c2 wc3 cs4
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  have ha_len : a.length = h := by simp [a, hxs]; omega
  have ha_sub3 : [a0, a1w, a2w].Sublist a := by
    cases h1 : a with
    | nil => rw [h1] at ha_len; simp at ha_len; omega
    | cons x0 rs0 =>
      cases rs0 with
      | nil => rw [h1] at ha_len; simp at ha_len; omega
      | cons x1 rs1 =>
        cases rs1 with
        | nil => rw [h1] at ha_len; simp at ha_len; omega
        | cons x2 rs2 =>
          simp only [a0, a1w, a2w, h1, List.headD_cons, List.drop_succ_cons, List.drop_zero]
          exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _)))
  have hd_sub2 : [d0, d2].Sublist dst := by
    cases h1 : dst with
    | nil => rw [h1] at hdst; simp at hdst; omega
    | cons y0 rs0 =>
      cases rs0 with
      | nil => rw [h1] at hdst; simp at hdst; omega
      | cons y1 rs1 =>
        cases rs1 with
        | nil => rw [h1] at hdst; simp at hdst; omega
        | cons y2 rs2 =>
          simp only [d0, d2, h1, List.headD_cons, List.drop_succ_cons, List.drop_zero]
          exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.cons₂ _ (List.nil_sublist _)))
  have hwc_sub : [wc3].Sublist pool := by
    have h1 := headD_sublist (pool.drop (2 * h)) (by simp; omega)
    exact ((List.sublist_append_left [wc3] _).trans h1).trans (List.drop_sublist _ _)
  have h6 : [a0, a1w, a2w, d0, d2, wc3].Nodup := by
    have hsub : ([a0, a1w, a2w] ++ [d0, d2] ++ [wc3]).Sublist (xs ++ dst ++ pool) :=
      ((ha_sub3.trans (List.take_sublist h xs)).append hd_sub2).append hwc_sub
    simpa using hsub.nodup hnd
  have hc1 : (a ++ c1).Nodup := by
    have hsub : (a ++ c1).Sublist (xs ++ dst ++ pool) :=
      ((List.take_sublist h xs).trans (List.sublist_append_left xs dst)).append (List.take_sublist h pool)
    exact hsub.nodup hnd
  have hc2 : (a ++ c2).Nodup := by
    have hsub : (a ++ c2).Sublist (xs ++ dst ++ pool) :=
      ((List.take_sublist h xs).trans (List.sublist_append_left xs dst)).append
        ((List.take_sublist h (pool.drop h)).trans (List.drop_sublist h pool))
    exact hsub.nodup hnd
  have ha3 : (a.drop 3).Nodup :=
    (((List.drop_sublist 3 a).trans (List.take_sublist h xs)).trans
      ((List.sublist_append_left xs dst).trans (List.sublist_append_left _ pool))).nodup hnd
  have hadd : ((a.drop 3 ++ c1 ++ c2 ++ b) ++ dst.drop 3 ++ cs4 ++ [wc3]).Nodup := by
    have hpool4 : (c1 ++ c2 ++ ([wc3] ++ cs4)).Sublist pool := by
      have h1 : pool = c1 ++ (c2 ++ pool.drop (2 * h)) := by
        dsimp only [c1, c2]; rw [show 2 * h = h + h by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      conv_rhs => rw [h1]
      simp only [List.append_assoc]
      refine (List.Sublist.refl c1).append ((List.Sublist.refl c2).append ?_)
      have h2 := headD_sublist (pool.drop (2 * h)) (by simp; omega)
      have h3 : (pool.drop (2 * h)).drop 1 = pool.drop (2 * h + 1) := by rw [List.drop_drop]
      rw [h3] at h2
      exact ((List.Sublist.refl [wc3]).append (List.take_sublist _ _)).trans h2
    have hxs_sub : (a.drop 3 ++ b).Sublist xs := by
      conv_rhs => rw [← List.take_append_drop h xs]
      exact (List.drop_sublist 3 a).append (List.Sublist.refl b)
    have hbig : ((a.drop 3 ++ b) ++ dst.drop 3 ++ (c1 ++ c2 ++ ([wc3] ++ cs4))).Nodup :=
      ((hxs_sub.append (List.drop_sublist 3 dst)).append hpool4).nodup hnd
    have hperm : List.Perm ((a.drop 3 ++ c1 ++ c2 ++ b) ++ dst.drop 3 ++ cs4 ++ [wc3])
        ((a.drop 3 ++ b) ++ dst.drop 3 ++ (c1 ++ c2 ++ ([wc3] ++ cs4))) := by
      rw [List.perm_iff_count]; intro w; simp only [List.count_append]; omega
    exact hperm.nodup_iff.mpr hbig
  exact ⟨h6, hc1, hc2, ha3, hadd⟩

theorem k2HeldV3Make_physical (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    GatePhysical (k2HeldV3Make xs dst pool) := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  obtain ⟨h1a, h1b, h1c, h1d⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, h4d, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  rw [k2HeldV3Make, hh_eq]
  refine gatePhysical_append (gatePhysical_append (gatePhysical_append
    (k2Step3Make_physical h xs dst pool hh hxs hdst hpool hnd) ?_) ?_) ?_
  · rw [k2Step1Make, k2Step1BodyMake]
    set tmp1 := pool.take (2 * h - 2)
    set dLo3 := (dst.drop 3).take (h - 2)
    have htmp1_len : tmp1.length = 2 * h - 2 := by simp [tmp1]; omega
    have hdLo3_len : dLo3.length = h - 2 := by simp [dLo3, hdst]; omega
    have hnd_ccx : [tmp1.headD 0, (tmp1.drop 1).headD 0, dLo3.headD 0].Nodup := by
      have hsub : ([tmp1.headD 0, (tmp1.drop 1).headD 0] ++ [dLo3.headD 0]).Sublist (tmp1 ++ dLo3) :=
        ((List.sublist_append_left _ _).trans (headD_pair_sublist tmp1 (by omega))).append
          ((List.sublist_append_left _ _).trans (headD_sublist dLo3 (by omega)))
      simpa using hsub.nodup h1b
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_ccx
    have hnd_inc : ((tmp1.drop 2).take (h - 2) ++ dLo3).Nodup :=
      (((List.take_sublist _ _).trans (List.drop_sublist _ _)).append (List.Sublist.refl dLo3)).nodup h1b
    have hx12 : GatePhysical [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).headD 0),
        .X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 1).headD 0)] :=
      gatePhysical_cons trivial (gatePhysical_cons trivial gatePhysical_nil)
    exact gatePhysical_append (gatePhysical_append
      (ptriNoTopFullHeldMake_physical _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h1a)
      (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append hx12
        (addGidney_physical _ _ _ none none (by simpa using h1c)))
        (gatePhysical_cons trivial gatePhysical_nil))
        (subGidney_physical _ _ _ (some _) none (by simpa using h1d)))
        (gatePhysical_cons trivial gatePhysical_nil))
        (gatePhysical_cons ⟨hnd_ccx.1.1, hnd_ccx.1.2, hnd_ccx.2.1⟩ gatePhysical_nil))
        (incOopMake_physical _ _ hnd_inc)))
      (ptriNoTopFullHeldClear_physical _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h1a)
  · rw [k2Step2Make, k2Step2BodyMake]
    exact gatePhysical_append (gatePhysical_append
      (ptriNoTopFullHeldMake_physical _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h2a)
      (gatePhysical_append (gatePhysical_append
        (subGidney_physical _ _ _ none none (by simpa using h2b))
        (addGidney_physical _ _ _ none (some _) (by simpa using h2c)))
        (incOopMake_physical _ _ h2d)))
      (ptriNoTopFullHeldClear_physical _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h2a)
  · rw [k2Step4Make]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4a
    obtain ⟨⟨ha01, ha02, ha0d0, ha0d2, ha0w⟩, ⟨ha12, _, ha1d2, ha1w⟩, ⟨_, _, ha2w⟩, _, _, _⟩ := h4a
    have hpre : GatePhysical [.CX ((xs.take h).headD 0) (dst.headD 0), .X ((xs.take h).headD 0),
        .CCX ((xs.take h).headD 0) (((xs.take h).drop 1).headD 0) ((dst.drop 2).headD 0),
        .X ((xs.take h).headD 0),
        .CCX (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0) ((pool.drop (2 * h)).headD 0),
        .X ((pool.drop (2 * h)).headD 0)] :=
      gatePhysical_cons ha0d0 (gatePhysical_cons trivial (gatePhysical_cons ⟨ha01, ha0d2, ha1d2⟩
        (gatePhysical_cons trivial (gatePhysical_cons ⟨ha12, ha1w, ha2w⟩ (gatePhysical_cons trivial gatePhysical_nil)))))
    have hpost : GatePhysical [.X ((pool.drop (2 * h)).headD 0),
        .measureX ((pool.drop (2 * h)).headD 0) [] [.CZ (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0)],
        .X ((dst.drop (4 * h - 1)).headD 0)] :=
      gatePhysical_cons trivial (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact ha12)⟩ (gatePhysical_cons trivial gatePhysical_nil))
    exact gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append
      (gatePhysical_append (gatePhysical_append (gatePhysical_append
        hpre (copyReg_physical _ _ h4b)) (copyReg_physical _ _ h4c)) (notReg_physical _))
      (addGidney_physical _ _ _ (some _) none (by simpa using h4e)))
      (notReg_physical _)) (copyReg_physical _ _ h4c)) (copyReg_physical _ _ h4b)) hpost

theorem k2HeldV3Clear_physical (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup) :
    GatePhysical (k2HeldV3Clear xs dst pool) := by
  have hh_eq : xs.length / 2 = h := by omega
  have ha_len : (xs.take h).length = h := by simp [hxs]; omega
  have hb_len : (xs.drop h).length = h := by simp [hxs]; omega
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  obtain ⟨h1a, h1b, h1c, h1d⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, h4d, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  rw [k2HeldV3Clear, hh_eq]
  refine gatePhysical_append (gatePhysical_append (gatePhysical_append ?_ ?_) ?_)
    (k2Step3Make_physical h xs dst pool hh hxs hdst hpool hnd)
  · rw [k2Step4Clear]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4a
    obtain ⟨⟨ha01, ha02, ha0d0, ha0d2, ha0w⟩, ⟨ha12, _, ha1d2, ha1w⟩, ⟨_, _, ha2w⟩, _, _, _⟩ := h4a
    have hpre : GatePhysical [.X ((dst.drop (4 * h - 1)).headD 0),
        .CCX (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0) ((pool.drop (2 * h)).headD 0),
        .X ((pool.drop (2 * h)).headD 0)] :=
      gatePhysical_cons trivial (gatePhysical_cons ⟨ha12, ha1w, ha2w⟩ (gatePhysical_cons trivial gatePhysical_nil))
    have hpost : GatePhysical [.X ((pool.drop (2 * h)).headD 0),
        .measureX ((pool.drop (2 * h)).headD 0) [] [.CZ (((xs.take h).drop 1).headD 0) (((xs.take h).drop 2).headD 0)],
        .X ((xs.take h).headD 0),
        .measureX ((dst.drop 2).headD 0) [] [.CZ ((xs.take h).headD 0) (((xs.take h).drop 1).headD 0)],
        .X ((xs.take h).headD 0),
        .CX ((xs.take h).headD 0) (dst.headD 0)] :=
      gatePhysical_cons trivial (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact ha12)⟩
        (gatePhysical_cons trivial (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact ha01)⟩
          (gatePhysical_cons trivial (gatePhysical_cons ha0d0 gatePhysical_nil)))))
    exact gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append
      (gatePhysical_append (gatePhysical_append (gatePhysical_append
        hpre (copyReg_physical _ _ h4b)) (copyReg_physical _ _ h4c)) (notReg_physical _))
      (subGidney_physical _ _ _ (some _) none (by simpa using h4e)))
      (notReg_physical _)) (copyReg_physical _ _ h4c)) (copyReg_physical _ _ h4b)) hpost
  · rw [k2Step2Clear, k2Step2BodyClear]
    exact gatePhysical_append (gatePhysical_append
      (ptriNoTopFullHeldMake_physical _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h2a)
      (gatePhysical_append (gatePhysical_append
        (incOopClear_physical _ _ h2d)
        (subGidney_physical _ _ _ none (some _) (by simpa using h2c)))
        (addGidney_physical _ _ _ none none (by simpa using h2b))))
      (ptriNoTopFullHeldClear_physical _ _ _ (by rw [hb_len]; omega) (by simp [hb_len]; omega) h2a)
  · rw [k2Step1Clear, k2Step1BodyClear]
    set tmp1 := pool.take (2 * h - 2)
    set dLo3 := (dst.drop 3).take (h - 2)
    have htmp1_len : tmp1.length = 2 * h - 2 := by simp [tmp1]; omega
    have hdLo3_len : dLo3.length = h - 2 := by simp [dLo3, hdst]; omega
    have hnd_ccx : [tmp1.headD 0, (tmp1.drop 1).headD 0, dLo3.headD 0].Nodup := by
      have hsub : ([tmp1.headD 0, (tmp1.drop 1).headD 0] ++ [dLo3.headD 0]).Sublist (tmp1 ++ dLo3) :=
        ((List.sublist_append_left _ _).trans (headD_pair_sublist tmp1 (by omega))).append
          ((List.sublist_append_left _ _).trans (headD_sublist dLo3 (by omega)))
      simpa using hsub.nodup h1b
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_ccx
    have hnd_inc : ((tmp1.drop 2).take (h - 2) ++ dLo3).Nodup :=
      (((List.take_sublist _ _).trans (List.drop_sublist _ _)).append (List.Sublist.refl dLo3)).nodup h1b
    have hx12 : GatePhysical [.X (((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).headD 0),
        .X ((((pool.drop (2 * h - 2)).drop (max (h - 3) (triCarryNeed (h - 2))) ++
          (dst.take (h + 1) ++ dst.drop (3 * h + 1))).drop 1).headD 0)] :=
      gatePhysical_cons trivial (gatePhysical_cons trivial gatePhysical_nil)
    exact gatePhysical_append (gatePhysical_append
      (ptriNoTopFullHeldMake_physical _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h1a)
      (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append (gatePhysical_append
        (incOopClear_physical _ _ hnd_inc)
        (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact hnd_ccx.1.1)⟩ gatePhysical_nil))
        (gatePhysical_cons trivial gatePhysical_nil))
        (addGidney_physical _ _ _ (some _) none (by simpa using h1d)))
        (gatePhysical_cons trivial gatePhysical_nil))
        (subGidney_physical _ _ _ none none (by simpa using h1c))) hx12))
      (ptriNoTopFullHeldClear_physical _ _ _ (by rw [ha_len]; omega) (by simp [ha_len]; omega) h1a)

/-! ## Section 5: Karatsuba Integer Identity, `ptri` Wrap-Free Lemma, & Zero-Borrow Bounds -/

theorem k2_v3_ident (h : Nat) (hh : 3 ≤ h)
    (aV bV a0 aHi P1 P2 P3 D1 W3 V4 : Nat) (s1b : Nat)
    (ha_lt : aV < 2 ^ h) (hb_lt : bV < 2 ^ h)
    (ha_split : aV = a0 + 2 * aHi) (ha0 : a0 ≤ 1)
    (hP1 : 2 * P1 + 2 ^ h * aV = aV * aV + aV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP2 : 2 * P2 + 2 + 2 ^ h * bV = bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP3 : 2 * P3 + 2 + 2 ^ (h + 1) * (aV + bV) =
      (aV + bV) * (aV + bV) + (aV + bV) + 2 ^ (h + 1) * (2 ^ h - 1))
    (hD1 : D1 + P1 = P3 + P1 / 2 ^ h + 3 * 2 ^ (h - 2) + 2 ^ (2 * h) * s1b)
    (hW3 : (W3 + P2 + 2 ^ (2 * h) * s1b) % 2 ^ (3 * h - 1) = (D1 + 2 ^ h * P2) % 2 ^ (3 * h - 1))
    (hV4 : V4 = ((P1 % 2 ^ h + 2 ^ h * W3 +
      ((2 ^ (h - 1) - 1 - aHi) + 2 ^ (h - 1) * aV + 2 ^ (2 * h - 1) * aV + 2 ^ (3 * h - 1) * bV) +
      (1 - a0)) % 2 ^ (4 * h - 1) + 2 ^ (4 * h - 2)) % 2 ^ (4 * h - 1)) :
    a0 + 2 * V4 = (aV + 2 ^ h * bV) * (aV + 2 ^ h * bV) := by
  have hV4_lt : V4 < 2 ^ (4 * h - 1) := by rw [hV4]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
  have hx_lt : (aV + 2 ^ h * bV) * (aV + 2 ^ h * bV) < 2 ^ (4 * h) := by
    have h1 : aV + 2 ^ h * bV < 2 ^ (2 * h) := by
      have : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [← pow_add, two_mul]
      nlinarith
    have h2 : 2 ^ (4 * h) = 2 ^ (2 * h) * 2 ^ (2 * h) := by rw [← pow_add]; congr 1; omega
    rw [h2]; exact Nat.mul_lt_mul'' h1 h1
  have hlhs_lt : a0 + 2 * V4 < 2 ^ (4 * h) := by
    have : 2 ^ (4 * h) = 2 * 2 ^ (4 * h - 1) := by
      conv_lhs => rw [show 4 * h = (4 * h - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  -- Prove congruence mod 2^(4h) in ℤ!
  set M : Int := (2 : Int) ^ (4 * h)
  set H : Int := (2 : Int) ^ h
  set H1 : Int := (2 : Int) ^ (h - 1)
  set H2 : Int := (2 : Int) ^ (h - 2)
  have hH1 : H = 2 * H1 := by
    dsimp [H, H1]; conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
    ring
  have hH2 : H1 = 2 * H2 := by
    dsimp [H1, H2]; conv_lhs => rw [show h - 1 = (h - 2) + 1 by omega, pow_succ]
    ring
  have hM : M = H * H * H * H := by
    dsimp [M, H]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hM_half : (2 : Int) ^ (4 * h - 1) * 2 = M := by
    dsimp [M]; conv_rhs => rw [show 4 * h = (4 * h - 1) + 1 by omega, pow_succ]
  have hM_qtr : (2 : Int) ^ (4 * h - 2) * 4 = M := by
    dsimp [M]; conv_rhs => rw [show 4 * h = (4 * h - 2) + 2 by omega, pow_add]
    ring
  have h3h1 : (2 : Int) ^ (3 * h - 1) * H * 2 = M := by
    dsimp [M, H]; rw [← pow_add, ← pow_succ]; congr 1; omega
  -- Lift `hW3` to ∃ q1 : Int
  obtain ⟨q1, hq1⟩ : ∃ q1 : Int,
      ((W3 : Int) + P2 + (2 : Int) ^ (2 * h) * s1b) - (D1 + H * P2) = q1 * (2 : Int) ^ (3 * h - 1) := by
    set A1 := W3 + P2 + 2 ^ (2 * h) * s1b
    set B1 := D1 + 2 ^ h * P2
    have hdm1 : (2 : Int) ^ (3 * h - 1) * (A1 / 2 ^ (3 * h - 1) : Nat) + (A1 % 2 ^ (3 * h - 1) : Nat) = (A1 : Int) := by
      exact_mod_cast Nat.div_add_mod A1 (2 ^ (3 * h - 1))
    have hdm2 : (2 : Int) ^ (3 * h - 1) * (B1 / 2 ^ (3 * h - 1) : Nat) + (B1 % 2 ^ (3 * h - 1) : Nat) = (B1 : Int) := by
      exact_mod_cast Nat.div_add_mod B1 (2 ^ (3 * h - 1))
    have hmod_eq : ((A1 % 2 ^ (3 * h - 1) : Nat) : Int) = ((B1 % 2 ^ (3 * h - 1) : Nat) : Int) :=
      congrArg Nat.cast hW3
    have hA1 : (A1 : Int) = (W3 : Int) + P2 + (2 : Int) ^ (2 * h) * s1b := by
      simp only [A1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hB1 : (B1 : Int) = (D1 : Int) + H * P2 := by
      simp only [B1, H, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨(A1 / 2 ^ (3 * h - 1) : Nat) - (B1 / 2 ^ (3 * h - 1) : Nat), ?_⟩
    rw [hA1] at hdm1; rw [hB1] at hdm2; rw [hmod_eq] at hdm1
    linarith
  -- Lift `hV4` to ∃ q2 : Int
  have hhi_le : aHi ≤ 2 ^ (h - 1) - 1 := by
    have : 2 ^ h = 2 * 2 ^ (h - 1) := by conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  obtain ⟨q2, hq2⟩ : ∃ q2 : Int,
      (V4 : Int) - ((P1 % 2 ^ h : Nat) + H * W3 +
        ((H1 - 1 - aHi) + H1 * aV + H1 * H * aV + H1 * H * H * bV) + (1 - a0) +
        (2 : Int) ^ (4 * h - 2)) = q2 * (2 : Int) ^ (4 * h - 1) := by
    have hV4' : V4 = (P1 % 2 ^ h + 2 ^ h * W3 +
        ((2 ^ (h - 1) - 1 - aHi) + 2 ^ (h - 1) * aV + 2 ^ (2 * h - 1) * aV + 2 ^ (3 * h - 1) * bV) +
        (1 - a0) + 2 ^ (4 * h - 2)) % 2 ^ (4 * h - 1) := by
      rw [hV4, Nat.mod_add_mod]
    set S := P1 % 2 ^ h + 2 ^ h * W3 +
        ((2 ^ (h - 1) - 1 - aHi) + 2 ^ (h - 1) * aV + 2 ^ (2 * h - 1) * aV + 2 ^ (3 * h - 1) * bV) +
        (1 - a0) + 2 ^ (4 * h - 2)
    have hdm := Nat.div_add_mod S (2 ^ (4 * h - 1))
    rw [← hV4'] at hdm
    refine ⟨-(S / 2 ^ (4 * h - 1) : Int), ?_⟩
    have h2h1 : (2 : Int) ^ (2 * h - 1) = H1 * H := by
      dsimp [H1, H]; rw [← pow_add]; congr 1; omega
    have h3h1' : (2 : Int) ^ (3 * h - 1) = H1 * H * H := by
      dsimp [H1, H]; rw [← pow_add, ← pow_add]; congr 1; omega
    have hcast : (S : Int) = (P1 % 2 ^ h : Nat) + H * W3 +
        ((H1 - 1 - aHi) + H1 * aV + H1 * H * aV + H1 * H * H * bV) + (1 - a0) +
        (2 : Int) ^ (4 * h - 2) := by
      dsimp only [S]
      have h1pow : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
      zify [ha0, h1pow, hhi_le]
      rw [h2h1, h3h1']
    have hdmZ : (2 : Int) ^ (4 * h - 1) * (S / 2 ^ (4 * h - 1) : Nat) + V4 = (S : Int) := by
      exact_mod_cast hdm
    rw [hcast] at hdmZ
    linarith
  -- Combine `P1 % 2^h + 2^h * (P1 / 2^h) = P1` and all equations in ℤ!
  have hP1_div : ((P1 % 2 ^ h : Nat) : Int) + H * (P1 / 2 ^ h : Nat) = P1 := by
    have := Nat.div_add_mod P1 (2 ^ h)
    have hZ : (2 : Int) ^ h * (P1 / 2 ^ h : Nat) + (P1 % 2 ^ h : Nat) = P1 := by exact_mod_cast this
    dsimp [H]; linarith
  have hD1Z : (D1 : Int) + P1 = P3 + (P1 / 2 ^ h : Nat) + 3 * H2 + H * H * s1b := by
    have h2h : (2 : Int) ^ (2 * h) = H * H := by dsimp [H]; rw [← pow_add, two_mul]
    have hZ : (D1 : Int) + P1 = P3 + (P1 / 2 ^ h : Nat) + 3 * (2 : Int) ^ (h - 2) + (2 : Int) ^ (2 * h) * s1b := by
      exact_mod_cast hD1
    rw [h2h] at hZ; exact hZ
  have hP1Z : 2 * (P1 : Int) + H * aV = aV * aV + aV + H * (H1 - 1) := by
    have h1pow : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
    zify [h1pow] at hP1; exact hP1
  have hP2Z : 2 * (P2 : Int) + 2 + H * bV = bV * bV + bV + H * (H1 - 1) := by
    have h1pow : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
    zify [h1pow] at hP2; exact hP2
  have hP3Z : 2 * (P3 : Int) + 2 + 2 * H * (aV + bV) =
      (aV + bV) * (aV + bV) + (aV + bV) + 2 * H * (H - 1) := by
    have h1pow : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    have hsh : (2 : Int) ^ (h + 1) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
    zify [h1pow] at hP3; rw [hsh] at hP3; exact hP3
  have haZ : (aV : Int) = a0 + 2 * aHi := by exact_mod_cast ha_split
  have h2h_eq : (2 : Int) ^ (2 * h) = H * H := by dsimp [H]; rw [← pow_add, two_mul]
  rw [h2h_eq] at hq1
  -- Show `(a0 + 2 * V4 : Int) - (aV + H * bV)^2` is a multiple of `M = 2^(4h)`!
  have hdiff : ((a0 : Int) + 2 * V4) - ((aV : Int) + H * bV) * ((aV : Int) + H * bV) =
      (q2 + q1 + 1) * M := by
    -- Multiply `hq2` by 2, `hq1` by `2 * H`, `hD1Z` by `2 * H`, substitute `hP1Z, hP2Z, hP3Z`!
    have he1 : 2 * (V4 : Int) = 2 * ((P1 % 2 ^ h : Nat) : Int) + 2 * H * W3 +
        2 * ((H1 - 1 - aHi) + H1 * aV + H1 * H * aV + H1 * H * H * bV) + 2 * (1 - a0) +
        2 * (2 : Int) ^ (4 * h - 2) + q2 * M := by
      have := congrArg (· * 2) hq2
      dsimp only at this
      rw [mul_assoc q2, hM_half] at this
      linarith
    have he2 : 2 * H * (W3 : Int) = 2 * H * D1 + 2 * H * H * P2 - 2 * H * P2 - 2 * H * H * H * s1b + q1 * M := by
      have := congrArg (· * (H * 2)) hq1
      dsimp only at this
      rw [mul_assoc q1, ← mul_assoc ((2 : Int) ^ (3 * h - 1)), h3h1] at this
      linarith
    have he3 : 2 * H * (D1 : Int) = 2 * H * P3 + 2 * H * (P1 / 2 ^ h : Nat) + 6 * H * H2 +
        2 * H * H * H * s1b - 2 * H * P1 := by
      have := congrArg (2 * H * ·) hD1Z
      dsimp only at this
      linarith
    have he4 : 2 * ((P1 % 2 ^ h : Nat) : Int) + 2 * H * (P1 / 2 ^ h : Nat) = 2 * (P1 : Int) := by
      linarith [hP1_div]
    have h4h : 4 * H2 = H := by linarith [hH1, hH2]
    have hqtr : 2 * (2 : Int) ^ (4 * h - 2) = 2 * H2 * H * H * H := by
      have h1 : 2 * (2 : Int) ^ (4 * h - 2) * 2 = M := by linarith [hM_qtr]
      have h2 : 2 * H2 * H * H * H * 2 = M := by
        rw [hM]; linear_combination H * H * H * h4h
      linarith
    have hM_alt : M = 4 * H2 * H * H * H := by
      rw [hM]; linear_combination -(H * H * H) * h4h
    -- Now pure polynomial identity in `(a0, aHi, aV, bV, P1, P2, P3, H, H1, H2, M, q1, q2)`!
    have hP1_sol : 2 * (P1 : Int) = aV * aV + aV - H * aV + H * (H1 - 1) := by linarith
    have hP2_sol : 2 * (P2 : Int) = bV * bV + bV - H * bV + H * (H1 - 1) - 2 := by linarith
    have hP3_sol : 2 * (P3 : Int) = (aV + bV) * (aV + bV) + (aV + bV) - 2 * H * (aV + bV) + 2 * H * (H - 1) - 2 := by linarith
    -- Express `a0 + 2 * V4` solely in terms of `2*P1, 2*P2, 2*P3` and linear terms:
    have hcomb : (a0 : Int) + 2 * V4 =
        (1 - H) * (2 * P1) + (H * H - H) * (2 * P2) + H * (2 * P3) +
        6 * H * H2 + (a0 + 2 * (1 - a0) + 2 * (H1 - 1 - aHi)) +
        2 * H1 * aV + 2 * H1 * H * aV + 2 * H1 * H * H * bV +
        2 * H2 * H * H * H + (q2 + q1) * M := by
      linear_combination he1 + he2 + he3 + he4 + hqtr
    rw [hcomb, hP1_sol, hP2_sol, hP3_sol, haZ, hM_alt, hH1, hH2]
    ring
  -- Since `0 ≤ lhs < M` and `0 ≤ rhs < M` and `lhs - rhs = k * M`, we must have `k = 0`!
  have hM_pos : (0 : Int) < M := by positivity
  have hlhsZ : (0 : Int) ≤ (a0 : Int) + 2 * V4 ∧ (a0 : Int) + 2 * V4 < M :=
    ⟨by positivity, by dsimp only [M]; exact_mod_cast hlhs_lt⟩
  have hrhsZ : (0 : Int) ≤ ((aV : Int) + H * bV) * ((aV : Int) + H * bV) ∧
      ((aV : Int) + H * bV) * ((aV : Int) + H * bV) < M :=
    ⟨by positivity, by dsimp only [M, H]; exact_mod_cast hx_lt⟩
  have hk0 : q2 + q1 + 1 = 0 := by nlinarith
  have heqZ : ((a0 : Int) + 2 * V4) = ((aV : Int) + H * bV) * ((aV : Int) + H * bV) := by
    rw [hk0, zero_mul] at hdiff; linarith
  dsimp only [H] at heqZ
  exact_mod_cast heqZ

/-! ### Step-by-Step Semantics & Cancellation for `k2HeldV3Make` / `k2HeldV3Clear` -/


private theorem ptri_add_one_mod_ne_zero (h aV T1 : Nat) (hh : 6 ≤ h) (ha_lt : aV < 2 ^ h)
    (hT1 : 2 * T1 + 2 + 2 ^ h * aV = aV * aV + aV + 2 ^ h * (2 ^ (h - 1) - 1)) :
    T1 % 2 ^ h + 1 < 2 ^ h := by
  have hlt : T1 % 2 ^ h < 2 ^ h := Nat.mod_lt _ (by positivity)
  suffices hne : (T1 + 1) % 2 ^ h ≠ 0 by
    by_contra hge
    have heq : T1 % 2 ^ h = 2 ^ h - 1 := by omega
    have hdiv : (T1 + 1) % 2 ^ h = 0 := by
      have h1 := Nat.div_add_mod T1 (2 ^ h)
      have h2 : T1 + 1 = 2 ^ h * (T1 / 2 ^ h + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    exact hne hdiv
  intro hmod0
  have hdvdP : 2 ^ h ∣ (T1 + 1) := Nat.dvd_of_mod_eq_zero hmod0
  obtain ⟨k, hk⟩ := hdvdP
  have hP1 : 2 * (T1 + 1) + 2 ^ h * aV = aV * (aV + 1) + 2 ^ h * (2 ^ (h - 1) - 1) := by
    nlinarith
  have hdvd_mul : 2 ^ h ∣ aV * (aV + 1) := by
    have h1 : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
    have hge : 2 ^ h * (2 ^ (h - 1) - 1) ≤ 2 * (T1 + 1) + 2 ^ h * aV := by omega
    rw [hk] at hP1
    have heq : aV * (aV + 1) = 2 ^ h * (2 * k + aV - (2 ^ (h - 1) - 1)) := by
      have : 2 ^ h * (2 ^ (h - 1) - 1) ≤ 2 ^ h * (2 * k + aV) := by nlinarith
      have hle : 2 ^ (h - 1) - 1 ≤ 2 * k + aV := Nat.le_of_mul_le_mul_left this (by positivity)
      zify [h1, hle] at hP1 ⊢; nlinarith
    exact ⟨2 * k + aV - (2 ^ (h - 1) - 1), heq⟩
  have hdiv_or : 2 ^ h ∣ aV ∨ 2 ^ h ∣ (aV + 1) := by
    rcases Nat.even_or_odd aV with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      have hcop : Nat.Coprime (2 ^ h) (aV + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      exact hcop.dvd_of_dvd_mul_right hdvd_mul
    · right
      have hcop : Nat.Coprime (2 ^ h) aV := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
      exact hcop.dvd_of_dvd_mul_left hdvd_mul
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have h2div : 2 ∣ 2 ^ (h - 1) := ⟨2 ^ (h - 2), by
    conv_lhs => rw [show h - 1 = (h - 2) + 1 by omega, pow_succ, Nat.mul_comm]⟩
  have h1le : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
  rcases hdiv_or with hda | hda1
  · have ha0 : aV = 0 := by
      obtain ⟨m, hm⟩ := hda; cases m with | zero => simp [hm] | succ m' => nlinarith
    subst ha0; rw [hk] at hP1
    have : 2 * k = 2 ^ (h - 1) - 1 := by
      have : 2 ^ h * (2 * k) = 2 ^ h * (2 ^ (h - 1) - 1) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    obtain ⟨q, hq⟩ := h2div; omega
  · have haM : aV + 1 = 2 ^ h := by
      obtain ⟨m, hm⟩ := hda1
      cases m with
      | zero => simp at hm
      | succ m' => cases m' with | zero => omega | succ m'' => nlinarith
    have hmul : aV * (aV + 1) = 2 ^ h * aV := by rw [haM, Nat.mul_comm]
    rw [hmul, hk] at hP1
    have : 2 * k = 2 ^ (h - 1) - 1 := by
      have : 2 ^ h * (2 * k) = 2 ^ h * (2 ^ (h - 1) - 1) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    obtain ⟨q, hq⟩ := h2div; omega

private theorem k2_zero_borrow_bounds (h aV bV P1 P2 P3 : Nat) (hh : 6 ≤ h)
    (ha_lt : aV < 2 ^ h) (hb_lt : bV < 2 ^ h)
    (hP1 : 2 * P1 + 2 ^ h * aV = aV * aV + aV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP2 : 2 * P2 + 2 + 2 ^ h * bV = bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP3 : 2 * P3 + 2 + 2 ^ (h + 1) * (aV + bV) =
      (aV + bV) * (aV + bV) + (aV + bV) + 2 ^ (h + 1) * (2 ^ h - 1)) :
    P1 + P2 ≤ P3 ∧
    (P3 - P1 - P2) + P1 / 2 ^ h + 3 * 2 ^ (h - 2) + 2 ^ h * P2 < 2 ^ (3 * h - 2) := by
  set H : Int := (2 : Int) ^ h
  set H1 : Int := (2 : Int) ^ (h - 1)
  set H2 : Int := (2 : Int) ^ (h - 2)
  have hH1 : H = 2 * H1 := by simpa [H, H1] using two_pow_mul_eq_int h 1 (by omega)
  have hH2 : H1 = 2 * H2 := by
    have := two_pow_mul_eq_int (h - 1) 1 (by omega)
    simpa [H1, H2, show h - 1 - 1 = h - 2 by omega] using this
  have h1leH : (1 : Nat) ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
  have h1leH1 : (1 : Nat) ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
  have ha_lt_z : (aV : Int) < H := by dsimp [H]; exact_mod_cast ha_lt
  have hb_lt_z : (bV : Int) < H := by dsimp [H]; exact_mod_cast hb_lt
  have hP1z : 2 * (P1 : Int) + H * aV = aV * aV + aV + H * (H1 - 1) := by
    have := congrArg (Nat.cast (R := Int)) hP1
    push_cast [Nat.cast_sub h1leH1] at this; exact this
  have hP2z : 2 * (P2 : Int) + 2 + H * bV = bV * bV + bV + H * (H1 - 1) := by
    have := congrArg (Nat.cast (R := Int)) hP2
    push_cast [Nat.cast_sub h1leH1] at this; exact this
  have hP3z : 2 * (P3 : Int) + 2 + (2 * H) * (aV + bV) =
      (aV + bV) * (aV + bV) + (aV + bV) + (2 * H) * (H - 1) := by
    have hpow : (2 ^ (h + 1) : Int) = 2 * H := by dsimp [H]; rw [pow_succ]; ring
    have := congrArg (Nat.cast (R := Int)) hP3
    push_cast [Nat.cast_sub h1leH] at this; rwa [hpow] at this
  have hdiff : 2 * ((P3 : Int) - P1 - P2) = 2 * ((aV : Int) - H1) * ((bV : Int) - H1) + 2 * H1 * H1 := by
    rw [hH1] at hP1z hP2z hP3z
    linear_combination hP3z - hP1z - hP2z
  have ha_lo : -H1 ≤ (aV : Int) - H1 := by omega
  have ha_hi : (aV : Int) - H1 ≤ H1 - 1 := by linarith only [ha_lt_z, hH1]
  have hb_lo : -H1 ≤ (bV : Int) - H1 := by omega
  have hb_hi : (bV : Int) - H1 ≤ H1 - 1 := by linarith only [hb_lt_z, hH1]
  have hprod_lo : -(H1 * H1) ≤ ((aV : Int) - H1) * ((bV : Int) - H1) := by
    nlinarith only [ha_lo, ha_hi, hb_lo, hb_hi]
  have hprod_hi : ((aV : Int) - H1) * ((bV : Int) - H1) ≤ H1 * H1 := by
    nlinarith only [ha_lo, ha_hi, hb_lo, hb_hi]
  have hsum_le : P1 + P2 ≤ P3 := by
    have : (0 : Int) ≤ (P3 : Int) - P1 - P2 := by linarith only [hdiff, hprod_lo]
    omega
  refine ⟨hsum_le, ?_⟩
  have hdiff_ub : (P3 : Int) - P1 - P2 ≤ 2 * H1 * H1 := by linarith only [hdiff, hprod_hi]
  have hP1_ub : 2 * (P1 : Int) ≤ H * (H1 - 1) := by
    have hq : (aV : Int) * ((aV : Int) - H + 1) ≤ 0 := by nlinarith only [ha_lt_z]
    linarith only [hP1z, hq]
  have hP2_ub : 2 * (P2 : Int) ≤ H * (H1 - 1) - 2 := by
    have hq : (bV : Int) * ((bV : Int) - H + 1) ≤ 0 := by nlinarith only [hb_lt_z]
    linarith only [hP2z, hq]
  have hHpos : (0 : Int) < H := by dsimp [H]; positivity
  have hP1_div : ((P1 / 2 ^ h : Nat) : Int) ≤ H2 - 1 := by
    have h1 : H * ((P1 / 2 ^ h : Nat) : Int) ≤ P1 := by
      dsimp [H]; exact_mod_cast Nat.mul_div_le P1 (2 ^ h)
    have hlt : ((P1 / 2 ^ h : Nat) : Int) * H < H2 * H := by
      have : 2 * (((P1 / 2 ^ h : Nat) : Int) * H) ≤ H * (H1 - 1) := by linarith only [h1, hP1_ub]
      have : H * (H1 - 1) < 2 * (H2 * H) := by nlinarith only [hH2, hHpos]
      linarith only [‹2 * (((P1 / 2 ^ h : Nat) : Int) * H) ≤ H * (H1 - 1)›, ‹H * (H1 - 1) < 2 * (H2 * H)›]
    nlinarith only [hlt, hHpos]
  have h3h2 : (2 : Int) ^ (3 * h - 2) = H * H1 * H1 := by
    dsimp [H, H1]; rw [← pow_add, ← pow_add]; congr 1; omega
  have hH2_ge : (16 : Int) ≤ H2 := by
    have : (2 : Nat) ^ 4 ≤ 2 ^ (h - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [H2]; exact_mod_cast this
  have hmain : ((P3 - P1 - P2 : Nat) : Int) + (P1 / 2 ^ h : Nat) + 3 * H2 + H * P2 < H * H1 * H1 := by
    have hsub : ((P3 - P1 - P2 : Nat) : Int) = (P3 : Int) - P1 - P2 := by omega
    rw [hsub]
    have hHP2 : 2 * (H * P2) ≤ H * (H * (H1 - 1) - 2) := by nlinarith only [hP2_ub, hHpos]
    have h2lhs : 2 * ((P3 : Int) - P1 - P2 + (P1 / 2 ^ h : Nat) + 3 * H2 + H * P2) ≤
        4 * H1 * H1 + 2 * (H2 - 1) + 6 * H2 + H * (H * (H1 - 1) - 2) := by
      linarith only [hdiff_ub, hP1_div, hHP2]
    have h2gap : 4 * H1 * H1 + 2 * (H2 - 1) + 6 * H2 + H * (H * (H1 - 1) - 2) < 2 * (H * H1 * H1) := by
      have heq : 2 * (H * H1 * H1) - (4 * H1 * H1 + 2 * (H2 - 1) + 6 * H2 + H * (H * (H1 - 1) - 2)) = 2 := by
        rw [hH1, hH2]; ring
      linarith only [heq]
    linarith only [h2lhs, h2gap]
  have hmain' : ((P3 - P1 - P2 + P1 / 2 ^ h + 3 * 2 ^ (h - 2) + 2 ^ h * P2 : Nat) : Int) <
      ((2 ^ (3 * h - 2) : Nat) : Int) := by
    push_cast; rw [h3h2]; exact hmain
  exact_mod_cast hmain'

private theorem k2_v4_ident (h : Nat) (hh : 6 ≤ h)
    (aV bV a0 a1 a2 aHi3 P1 P2 P3 D1 W3 V4hi : Nat)
    (ha_lt : aV < 2 ^ h) (hb_lt : bV < 2 ^ h)
    (ha_split : aV = a0 + 2 * a1 + 4 * a2 + 8 * aHi3)
    (ha0 : a0 ≤ 1) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hP1 : 2 * P1 + 2 ^ h * aV = aV * aV + aV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP2 : 2 * P2 + 2 + 2 ^ h * bV = bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1))
    (hP3 : 2 * P3 + 2 + 2 ^ (h + 1) * (aV + bV) =
      (aV + bV) * (aV + bV) + (aV + bV) + 2 ^ (h + 1) * (2 ^ h - 1))
    (hD1 : D1 + P1 = P3 + P1 / 2 ^ h + 3 * 2 ^ (h - 2))
    (hW3 : W3 + P2 = D1 + 2 ^ h * P2)
    (hV4hi : V4hi = (((P1 / 4) % 2 ^ (h - 2) + 2 ^ (h - 2) * W3 +
      ((2 ^ (h - 3) - 1 - aHi3) + 2 ^ (h - 3) * aV + 2 ^ (2 * h - 3) * aV + 2 ^ (3 * h - 3) * bV) +
      (1 - a1 * a2)) % 2 ^ (4 * h - 3) + 2 ^ (4 * h - 4)) % 2 ^ (4 * h - 3)) :
    a0 + 4 * ((1 - a0) * a1) + 8 * V4hi = (aV + 2 ^ h * bV) * (aV + 2 ^ h * bV) := by
  set aHi := a1 + 2 * a2 + 4 * aHi3
  have ha_sp1 : aV = a0 + 2 * aHi := by omega
  have h8div : 8 ∣ 2 ^ h := by
    rw [show h = (h - 3) + 3 by omega, pow_add]; exact ⟨2 ^ (h - 3), by ring⟩
  have hP1_mod4 : (2 * (P1 % 4)) % 8 = (aV * aV + aV) % 8 := by
    obtain ⟨q, hq⟩ := h8div
    have h1 : (2 * P1 + 2 ^ h * aV) % 8 = (aV * aV + aV + 2 ^ h * (2 ^ (h - 1) - 1)) % 8 := congrArg (· % 8) hP1
    rw [hq] at h1
    have h2 : (2 * P1 + 8 * q * aV) % 8 = (2 * P1) % 8 := by
      rw [show 8 * q * aV = 8 * (q * aV) by ring, Nat.add_mul_mod_self_left]
    have h3 : (aV * aV + aV + 8 * q * (2 ^ (h - 1) - 1)) % 8 = (aV * aV + aV) % 8 := by
      rw [show 8 * q * (2 ^ (h - 1) - 1) = 8 * (q * (2 ^ (h - 1) - 1)) by ring, Nat.add_mul_mod_self_left]
    rw [h2, h3] at h1
    rw [← h1, show 2 * P1 = 2 * (4 * (P1 / 4) + P1 % 4) by rw [Nat.div_add_mod],
        show 2 * (4 * (P1 / 4) + P1 % 4) = 2 * (P1 % 4) + 8 * (P1 / 4) by ring,
        Nat.add_mul_mod_self_left]
  have hlo : P1 % 4 + (3 - a1 - 2 * a2) + (1 - a0) = 2 * ((1 - a0) * a1) + 4 * (1 - a1 * a2) := by
    have hsq8 : (aV * aV + aV) % 8 = ((a0 + 2 * a1 + 4 * a2) * (a0 + 2 * a1 + 4 * a2) + (a0 + 2 * a1 + 4 * a2)) % 8 := by
      have : aV = 8 * aHi3 + (a0 + 2 * a1 + 4 * a2) := by omega
      rw [this]
      have hmul : (8 * aHi3 + (a0 + 2 * a1 + 4 * a2)) * (8 * aHi3 + (a0 + 2 * a1 + 4 * a2)) +
          (8 * aHi3 + (a0 + 2 * a1 + 4 * a2)) =
          ((a0 + 2 * a1 + 4 * a2) * (a0 + 2 * a1 + 4 * a2) + (a0 + 2 * a1 + 4 * a2)) +
          8 * (aHi3 * (8 * aHi3 + 2 * (a0 + 2 * a1 + 4 * a2) + 1)) := by ring
      rw [hmul, Nat.add_mul_mod_self_left]
    rw [hsq8] at hP1_mod4
    have hlt4 : P1 % 4 < 4 := Nat.mod_lt _ (by decide)
    rcases (show a0 = 0 ∨ a0 = 1 by omega) with rfl | rfl <;>
    rcases (show a1 = 0 ∨ a1 = 1 by omega) with rfl | rfl <;>
    rcases (show a2 = 0 ∨ a2 = 1 by omega) with rfl | rfl <;> omega
  have haHi3_le : aHi3 ≤ 2 ^ (h - 3) - 1 := by
    have : 2 ^ h = 8 * 2 ^ (h - 3) := by simpa using two_pow_mul_eq h 3 (by omega)
    omega
  have hP1_sp : P1 % 2 ^ h = P1 % 4 + 4 * ((P1 / 4) % 2 ^ (h - 2)) := by
    have hpow : 2 ^ h = 4 * 2 ^ (h - 2) := by simpa using two_pow_mul_eq h 2 (by omega)
    conv_lhs =>
      rw [hpow, show P1 = P1 % 4 + 4 * (P1 / 4) by have := Nat.div_add_mod P1 4; omega,
          add_mul_mod_mul _ _ 4 _ (Nat.mod_lt P1 (by decide))]
  have hneg_sp : 2 ^ (h - 1) - 1 - aHi = (3 - a1 - 2 * a2) + 4 * (2 ^ (h - 3) - 1 - aHi3) := by
    have hpow : 2 ^ (h - 1) = 4 * 2 ^ (h - 3) := by simpa [show h - 1 - 2 = h - 3 by omega] using two_pow_mul_eq (h - 1) 2 (by omega)
    have : 1 ≤ 2 ^ (h - 3) := Nat.one_le_pow _ _ (by decide)
    omega
  set B_hi := (P1 / 4) % 2 ^ (h - 2) + 2 ^ (h - 2) * W3 +
      ((2 ^ (h - 3) - 1 - aHi3) + 2 ^ (h - 3) * aV + 2 ^ (2 * h - 3) * aV + 2 ^ (3 * h - 3) * bV) +
      (1 - a1 * a2)
  set S_full := P1 % 2 ^ h + 2 ^ h * W3 +
      ((2 ^ (h - 1) - 1 - aHi) + 2 ^ (h - 1) * aV + 2 ^ (2 * h - 1) * aV + 2 ^ (3 * h - 1) * bV) +
      (1 - a0)
  have hS_eq : S_full = 2 * ((1 - a0) * a1) + 4 * B_hi := by
    have hp1 : 2 ^ h = 4 * 2 ^ (h - 2) := by simpa using two_pow_mul_eq h 2 (by omega)
    have hp2 : 2 ^ (h - 1) = 4 * 2 ^ (h - 3) := by simpa [show h - 1 - 2 = h - 3 by omega] using two_pow_mul_eq (h - 1) 2 (by omega)
    have hp3 : 2 ^ (2 * h - 1) = 4 * 2 ^ (2 * h - 3) := by simpa [show 2 * h - 1 - 2 = 2 * h - 3 by omega] using two_pow_mul_eq (2 * h - 1) 2 (by omega)
    have hp4 : 2 ^ (3 * h - 1) = 4 * 2 ^ (3 * h - 3) := by simpa [show 3 * h - 1 - 2 = 3 * h - 3 by omega] using two_pow_mul_eq (3 * h - 1) 2 (by omega)
    dsimp only [S_full, B_hi]
    rw [hP1_sp, hneg_sp, hp1, hp2, hp3, hp4]
    linarith only [hlo]
  set V4 := (S_full % 2 ^ (4 * h - 1) + 2 ^ (4 * h - 2)) % 2 ^ (4 * h - 1)
  have hV4_eq : V4 = 2 * ((1 - a0) * a1) + 4 * V4hi := by
    have hpM : 2 ^ (4 * h - 1) = 4 * 2 ^ (4 * h - 3) := by simpa [show 4 * h - 1 - 2 = 4 * h - 3 by omega] using two_pow_mul_eq (4 * h - 1) 2 (by omega)
    have hpQ : 2 ^ (4 * h - 2) = 4 * 2 ^ (4 * h - 4) := by simpa [show 4 * h - 2 - 2 = 4 * h - 4 by omega] using two_pow_mul_eq (4 * h - 2) 2 (by omega)
    have hV4' : V4 = (S_full + 2 ^ (4 * h - 2)) % 2 ^ (4 * h - 1) := by dsimp [V4]; rw [Nat.mod_add_mod]
    have hV4hi' : V4hi = (B_hi + 2 ^ (4 * h - 4)) % 2 ^ (4 * h - 3) := by rw [hV4hi, Nat.mod_add_mod]
    have hrem : 2 * ((1 - a0) * a1) < 4 := by
      rcases (show a0 = 0 ∨ a0 = 1 by omega) with rfl | rfl <;>
      rcases (show a1 = 0 ∨ a1 = 1 by omega) with rfl | rfl <;> omega
    rw [hV4', hS_eq, hpQ, hpM, hV4hi',
        show 2 * ((1 - a0) * a1) + 4 * B_hi + 4 * 2 ^ (4 * h - 4) =
          2 * ((1 - a0) * a1) + 4 * (B_hi + 2 ^ (4 * h - 4)) by ring,
        add_mul_mod_mul _ _ 4 _ hrem]
  have hid := k2_v3_ident h (by omega) aV bV a0 aHi P1 P2 P3 D1 W3 V4 0 ha_lt hb_lt ha_sp1 ha0
    hP1 hP2 hP3 (by simpa using hD1) (by simp only [Nat.mul_zero, Nat.add_zero]; exact congrArg (· % 2 ^ (3 * h - 1)) hW3) rfl
  rw [hV4_eq] at hid
  omega

/-! ## Section 6: Exact Functional Correctness (`k2Step3Make_spec`, `k2HeldV3Make_spec`) -/

theorem k2Step3Make_spec (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m : List Bool) (hpool0 : AllZero pool s.basis)
    (hdstBor30 : AllZero (dst.take (h + 1) ++ dst.drop (3 * h + 1)) s.basis) :
    let a := xs.take h
    let b := xs.drop h
    let dMid := (dst.drop (h + 1)).take (2 * h)
    let out := run (k2Step3Make h a b dst pool) m s
    out.phase = s.phase ∧
    (∀ w, w ∉ dMid → out.basis w = s.basis w) ∧
    (AllZero dMid s.basis →
      2 * regValue dMid out.basis + 2 + 2 ^ (h + 1) * (regValue a s.basis + regValue b s.basis) =
        (regValue a s.basis + regValue b s.basis) * (regValue a s.basis + regValue b s.basis) +
        (regValue a s.basis + regValue b s.basis) + 2 ^ (h + 1) * (2 ^ h - 1)) ∧
    (∀ m2, run (k2Step3Make h a b dst pool) m2 out = s) := by
  intro a b dMid out
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  set t := pool.take (h + 1)
  set p3 := pool.drop (h + 1)
  set tmp3 := p3.take (2 * h)
  set dstBor3 := dst.take (h + 1) ++ dst.drop (3 * h + 1)
  set p3a := p3.drop (2 * h) ++ dstBor3
  have ha_len : a.length = h := by simp [a, hxs]; omega
  have hb_len : b.length = h := by simp [b, hxs]; omega
  have ht_len : t.length = h + 1 := by simp [t]; omega
  have htmp3_len : tmp3.length = 2 * h := by simp [tmp3, p3]; omega
  have hdMid_len : dMid.length = 2 * h := by simp [dMid, hdst]; omega
  have hp3a_len : max (t.length - 3) (triCarryNeed (t.length - 2)) ≤ p3a.length := by
    rw [ht_len, show h + 1 - 3 = h - 2 by omega, show h + 1 - 2 = h - 1 by omega]
    simp [p3a, p3, dstBor3, hdst]; omega
  have hnd_dp : (dst ++ pool).Nodup := by
    simp only [List.append_assoc] at hnd
    exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
  have hnd_dst : dst.Nodup := (List.sublist_append_left _ _).nodup hnd_dp
  have hnd_ab_t : (a ++ b ++ t).Nodup := by
    rw [show a ++ b = xs from List.take_append_drop h xs]
    have hsub : (xs ++ t).Sublist (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]
      exact (List.Sublist.refl xs).append (List.sublist_append_of_sublist_right (List.take_sublist _ _))
    exact hsub.nodup hnd
  have hnd_p3 : (t ++ tmp3 ++ p3a).Nodup := by
    have hsp : t ++ tmp3 ++ p3.drop (2 * h) = pool := by
      dsimp only [t, tmp3, p3]; rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    have hsub_d : dstBor3.Sublist dst := by
      have h1 : dst = dst.take (h + 1) ++ dst.drop (h + 1) := (List.take_append_drop (h + 1) dst).symm
      have h2 : (dst.drop (3 * h + 1)).Sublist (dst.drop (h + 1)) := by
        rw [show 3 * h + 1 = (h + 1) + 2 * h by omega, ← List.drop_drop]; exact List.drop_sublist _ _
      conv_rhs => rw [h1]
      exact (List.Sublist.refl _).append h2
    have hnd_pd : (pool ++ dstBor3).Nodup :=
      List.perm_append_comm.nodup_iff.mpr ((hsub_d.append (List.Sublist.refl pool)).nodup hnd_dp)
    rw [← hsp] at hnd_pd
    simpa only [p3a, List.append_assoc] using hnd_pd
  have hnd_cp : (tmp3 ++ dMid).Nodup := by
    have hsub : (dMid ++ tmp3).Sublist (dst ++ pool) :=
      ((List.take_sublist _ _).trans (List.drop_sublist _ _)).append
        ((List.take_sublist _ _).trans (List.drop_sublist _ _))
    exact List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_dp)
  have hdisj_d_p : ∀ w ∈ dMid, w ∉ xs ++ pool ++ dstBor3 := by
    intro w hw hm
    simp only [List.mem_append] at hm
    rcases hm with (hxp | hxp) | hdb
    · have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left xs List.perm_append_comm
      exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w (List.mem_append_left _ hxp) w
        (List.mem_of_mem_drop (List.mem_of_mem_take hw)) rfl
    · exact (List.nodup_append.mp hnd_dp).2.2 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)) w hxp rfl
    · have hnd_sp : (dMid ++ dstBor3).Nodup := (dst_step3_perm h dst hh hdst).nodup_iff.mpr hnd_dst
      exact (List.nodup_append.mp hnd_sp).2.2 w hw w hdb rfl
  -- Group `k2Step3Make = mk ++ body ++ cl` where `mk = addOutOfPlace ++ ptriMake`, `body = copyReg`, `cl = ptriClear ++ uncomputeAddOop0T`!
  set mk := addOutOfPlace a b t ++ ptriNoTopFullHeldMake t tmp3 p3a
  set body := copyReg tmp3 dMid
  set cl := ptriNoTopFullHeldClear t tmp3 p3a ++ uncomputeAddOop0T a b t
  have hprog_eq : k2Step3Make h a b dst pool = mk ++ body ++ cl := by
    simp only [k2Step3Make, mk, body, cl, t, p3, tmp3, p3a, dstBor3, dMid, List.append_assoc]
  have hp3a_zero_of : ∀ (s' : State), AllZero pool s'.basis → AllZero dstBor3 s'.basis → AllZero p3a s'.basis :=
    fun s' hp0' hb30' w hw => (List.mem_append.mp hw).elim
      (fun hp => hp0' w (List.mem_of_mem_drop (List.mem_of_mem_drop hp)))
      (fun hd => hb30' w hd)
  have hcancel_mk : ∀ (s' : State) (m1 m2 : List Bool), AllZero pool s'.basis → AllZero dstBor3 s'.basis →
      run cl m2 (run mk m1 s') = s' := by
    intro s' m1 m2 hp0' hb30'
    dsimp only [mk, cl]
    have hma : measurementCount (addOutOfPlace a b t) = 0 := by
      have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
        (by intro e; rw [e] at ha_len; simp at ha_len; omega)
      simp [progCounts] at hc; exact hc.2.1
    rw [run_append (ptriNoTopFullHeldClear t tmp3 p3a), run_append (addOutOfPlace a b t), hma, List.take_zero, List.drop_zero]
    set s1' := run (addOutOfPlace a b t) [] s'
    obtain ⟨_, _, hout1'⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s' [] (fun w hw => hp0' w (List.mem_of_mem_take hw))
    have ht_disj : ∀ w ∈ tmp3 ++ p3a, w ∉ t := fun w hw hm =>
      (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 w hm w hw rfl
    rw [ptriNoTopFullHeld_cancel t tmp3 p3a (by omega) (by omega) hp3a_len hnd_p3 s1' _ _
      (fun w hw => (hout1' w (ht_disj w (by simp [hw]))).trans (hp0' w (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
      (fun w hw => (hout1' w (ht_disj w (by simp [hw]))).trans (hp3a_zero_of s' hp0' hb30' w hw))]
    exact addOutOfPlace_cancel a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s' [] _ (fun w hw => hp0' w (List.mem_of_mem_take hw))
  have hcl_wires : wires cl ⊆ (xs ++ pool ++ dstBor3).toFinset := by
    intro w hw
    simp only [cl, wires_append, Finset.mem_union] at hw
    simp only [List.mem_toFinset, List.mem_append]
    rcases hw with h1 | h2
    · have hm := ptriNoTopFullHeldClear_wires t tmp3 p3a (by omega) (by omega) h1
      simp only [p3a, List.mem_toFinset, List.mem_append] at hm
      rcases hm with (ht | ht2) | (hp | hd)
      · left; right; exact List.mem_of_mem_take ht
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take ht2)
      · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_drop hp)
      · right; exact hd
    · have hm := uncomputeAddOop0T_wires a b t h2
      simp only [List.mem_toFinset, List.mem_append] at hm
      rcases hm with (hx | hx) | hp
      · left; left; exact List.mem_of_mem_take hx
      · left; left; exact List.mem_of_mem_drop hx
      · left; right; exact List.mem_of_mem_take hp
  -- Apply `run_conjugate_cancel`!
  have hconj := run_conjugate_cancel mk body cl s m (fun x y => hcancel_mk s x y hpool0 hdstBor30)
    (by exact (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).1)
    (fun w hw => (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).2.2 w
      (fun hm => hdisj_d_p w hm (List.mem_toFinset.mp (hcl_wires hw))))
  dsimp only at hconj
  rw [← hprog_eq] at hconj
  set m1 := m.take (measurementCount mk)
  set s1 := run mk m1 s
  set s2 := run body ((m.drop (measurementCount mk)).take (measurementCount body)) s1
  have hmk_out : ∀ w, w ∉ pool ++ dstBor3 → s1.basis w = s.basis w := by
    intro w hw
    simp only [List.mem_append, not_or] at hw
    dsimp only [s1, mk]
    have hma : measurementCount (addOutOfPlace a b t) = 0 := by
      have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
        (by intro e; rw [e] at ha_len; simp at ha_len; omega)
      simp [progCounts] at hc; exact hc.2.1
    rw [run_append, hma, List.take_zero, List.drop_zero]
    obtain ⟨_, _, hout_a⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s [] (fun u hu => hpool0 u (List.mem_of_mem_take hu))
    have ht_disj : ∀ u ∈ tmp3 ++ p3a, u ∉ t := fun u hu hm =>
      (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 u hm u hu rfl
    obtain ⟨_, _, hout_p⟩ := ptriNoTopFullHeld_spec t tmp3 p3a (by omega) (by omega) hp3a_len
      hnd_p3 _ m1
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hpool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hp3a_zero_of s hpool0 hdstBor30 u hu))
    rw [hout_p w (fun hm => by
      simp only [p3a, List.mem_append] at hm
      rcases hm with h | (h | h)
      · exact hw.1 (List.mem_of_mem_drop (List.mem_of_mem_take h))
      · exact hw.1 (List.mem_of_mem_drop (List.mem_of_mem_drop h))
      · exact hw.2 h)]
    exact hout_a w (fun hm => hw.1 (List.mem_of_mem_take hm))
  have hout_outside : ∀ w, w ∉ dMid → out.basis w = s.basis w := by
    intro w hw
    by_cases hclw : w ∈ wires cl
    · exact hconj.2.1 w hclw
    · rw [hconj.2.2 w hclw, (copyReg_spec tmp3 dMid (by omega) hnd_cp s1 _).2.2 w hw]
      have hcan := hcancel_mk s m1 [] hpool0 hdstBor30
      have := congrArg (fun st => st.basis w) hcan
      dsimp only at this
      rwa [run_preserves_outside cl [] s1 w hclw] at this
  refine ⟨hconj.1, hout_outside, ?_, ?_⟩
  · intro hd0
    have hdMid_not_cl : ∀ w ∈ dMid, w ∉ wires cl := fun w hw hcw =>
      hdisj_d_p w hw (List.mem_toFinset.mp (hcl_wires hcw))
    have hreg_out : regValue dMid out.basis = regValue tmp3 s1.basis := by
      rw [regValue_congr dMid out.basis s2.basis (fun w hw => hconj.2.2 w (hdMid_not_cl w hw))]
      exact copyReg_allZero_regValue tmp3 dMid (by omega) hnd_cp s1 _
        (fun w hw => (hmk_out w (fun hp => hdisj_d_p w hw (by
          simp only [List.mem_append] at hp ⊢; tauto))).trans (hd0 w hw))
    rw [hreg_out]
    dsimp only [s1, mk]
    have hma : measurementCount (addOutOfPlace a b t) = 0 := by
      have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
        (by intro e; rw [e] at ha_len; simp at ha_len; omega)
      simp [progCounts] at hc; exact hc.2.1
    rw [run_append, hma, List.take_zero, List.drop_zero]
    obtain ⟨_, ht_val, hout_a⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
      (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t s [] (fun u hu => hpool0 u (List.mem_of_mem_take hu))
    have ht_disj : ∀ u ∈ tmp3 ++ p3a, u ∉ t := fun u hu hm =>
      (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 u hm u hu rfl
    obtain ⟨_, hp3_val, _⟩ := ptriNoTopFullHeld_spec t tmp3 p3a (by omega) (by omega) hp3a_len
      hnd_p3 _ m1
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hpool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
      (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hp3a_zero_of s hpool0 hdstBor30 u hu))
    rw [ht_val, ht_len, Nat.add_sub_cancel] at hp3_val
    exact hp3_val
  · intro m2
    have hout_pool0 : AllZero pool out.basis := fun w hw =>
      (hout_outside w (fun hm => hdisj_d_p w hm (by simp [hw]))).trans (hpool0 w hw)
    have hout_dstBor30 : AllZero dstBor3 out.basis := fun w hw =>
      (hout_outside w (fun hm => hdisj_d_p w hm (by simp [hw]))).trans (hdstBor30 w hw)
    have hconj2 := run_conjugate_cancel mk body cl out m2 (fun x y => hcancel_mk out x y hout_pool0 hout_dstBor30)
      (by exact (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).1)
      (fun w hw => (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).2.2 w
        (fun hm => hdisj_d_p w hm (List.mem_toFinset.mp (hcl_wires hw))))
    dsimp only at hconj2
    rw [← hprog_eq] at hconj2
    have htmp3_eq : ∀ w ∈ tmp3, (run mk (m2.take (measurementCount mk)) out).basis w = s1.basis w := by
      have hma : measurementCount (addOutOfPlace a b t) = 0 := by
        have hc := addOutOfPlace_counts a b t (by rw [ha_len, hb_len]) (by omega)
          (by intro e; rw [e] at ha_len; simp at ha_len; omega)
        simp [progCounts] at hc; exact hc.2.1
      have ha_out : regValue a out.basis = regValue a s.basis :=
        regValue_congr a _ _ (fun w hw => hout_outside w (fun hm => hdisj_d_p w hm (by simp [List.mem_of_mem_take hw])))
      have hb_out : regValue b out.basis = regValue b s.basis :=
        regValue_congr b _ _ (fun w hw => hout_outside w (fun hm => hdisj_d_p w hm (by simp [List.mem_of_mem_drop hw])))
      have hval_mk : ∀ (st : State) (mb : List Bool), AllZero pool st.basis → AllZero dstBor3 st.basis →
          2 * regValue tmp3 (run mk mb st).basis + 2 + 2 ^ (h + 1) * (regValue a st.basis + regValue b st.basis) =
            (regValue a st.basis + regValue b st.basis) * (regValue a st.basis + regValue b st.basis) +
            (regValue a st.basis + regValue b st.basis) + 2 ^ (h + 1) * (2 ^ h - 1) := by
        intro st mb hp0 hb30
        dsimp only [mk]
        rw [run_append, hma, List.take_zero, List.drop_zero]
        obtain ⟨_, ht_v, hout_a⟩ := addOutOfPlace_spec a b t (by rw [ha_len, hb_len]) (by omega)
          (by intro e; rw [e] at ha_len; simp at ha_len; omega) hnd_ab_t st [] (fun u hu => hp0 u (List.mem_of_mem_take hu))
        have ht_disj : ∀ u ∈ tmp3 ++ p3a, u ∉ t := fun u hu hm =>
          (List.nodup_append.mp (by simpa only [List.append_assoc] using hnd_p3)).2.2 u hm u hu rfl
        obtain ⟨_, hp3_v, _⟩ := ptriNoTopFullHeld_spec t tmp3 p3a (by omega) (by omega) hp3a_len
          hnd_p3 _ mb
          (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu))))
          (fun u hu => (hout_a u (ht_disj u (by simp [hu]))).trans (hp3a_zero_of st hp0 hb30 u hu))
        rw [ht_v, ht_len, Nat.add_sub_cancel] at hp3_v
        exact hp3_v
      have hv1 := hval_mk s m1 hpool0 hdstBor30
      have hv2 := hval_mk out (m2.take (measurementCount mk)) hout_pool0 hout_dstBor30
      rw [ha_out, hb_out] at hv2
      dsimp only [s1]
      exact regValue_inj tmp3 _ _ (by omega)
    apply OptSquareCore.state_ext
    · exact hconj2.1.trans hconj.1
    · intro w
      by_cases hw : w ∈ dMid
      · have hw_ncl : w ∉ wires cl := fun hcw => hdisj_d_p w hw (List.mem_toFinset.mp (hcl_wires hcw))
        rw [hconj2.2.2 w hw_ncl]
        have hidx : ∃ i, ∃ hi : i < dMid.length, dMid[i]'hi = w := List.mem_iff_getElem.mp hw
        obtain ⟨i, hi, rfl⟩ := hidx
        have hcp2 := (copyReg_spec tmp3 dMid (by omega) hnd_cp (run mk (m2.take (measurementCount mk)) out)
          ((m2.drop (measurementCount mk)).take (measurementCount body))).2.1 i (by omega)
        have hcp1 := (copyReg_spec tmp3 dMid (by omega) hnd_cp s1
          ((m.drop (measurementCount mk)).take (measurementCount body))).2.1 i (by omega)
        have hd_s1 : (run mk (m2.take (measurementCount mk)) out).basis (dMid[i]'hi) = out.basis (dMid[i]'hi) := by
          have hmk_w : dMid[i]'hi ∉ wires mk := by
            intro hm; apply hdisj_d_p (dMid[i]'hi) (List.getElem_mem hi)
            simp only [mk, wires_append, Finset.mem_union] at hm
            rcases hm with h1 | h2
            · have h' := addOutOfPlace_wires a b t h1; simp only [List.mem_toFinset, List.mem_append] at h'
              rcases h' with (hx | hx) | ht
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_take hx))
              · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop hx))
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take ht))
            · have h' := ptriNoTopFullHeldMake_wires t tmp3 p3a (by omega) (by omega) h2
              simp only [p3a, List.mem_toFinset, List.mem_append] at h'
              rcases h' with (ht | ht2) | (hp' | hd')
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_take ht))
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_take ht2)))
              · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop (List.mem_of_mem_drop hp')))
              · exact List.mem_append_right _ hd'
          exact run_preserves_outside mk _ out _ hmk_w
        have hd_s1' : s1.basis (dMid[i]'hi) = s.basis (dMid[i]'hi) :=
          hmk_out _ (fun hp => hdisj_d_p _ (List.getElem_mem hi) (by simp only [List.mem_append] at hp ⊢; tauto))
        rw [hcp2, hd_s1, hconj.2.2 _ hw_ncl, hcp1, hd_s1', htmp3_eq _ (List.getElem_mem _)]
        cases s.basis (dMid[i]'hi) <;> cases s1.basis (tmp3[i]'(by omega)) <;> rfl
      · exact (by
          have hcan_out : ∀ w, w ∉ dMid → (run (k2Step3Make h a b dst pool) m2 out).basis w = out.basis w := by
            intro u hu
            by_cases hclw : u ∈ wires cl
            · exact hconj2.2.1 u hclw
            · rw [hconj2.2.2 u hclw, (copyReg_spec tmp3 dMid (by omega) hnd_cp _ _).2.2 u hu]
              have hcan := hcancel_mk out (m2.take (measurementCount mk)) [] hout_pool0 hout_dstBor30
              have := congrArg (fun st => st.basis u) hcan
              dsimp only at this
              rwa [run_preserves_outside cl [] _ u hclw] at this
          rw [hcan_out w hw, hout_outside w hw])





theorem k2HeldV3Make_spec (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hdst0 : AllZero dst s.basis) (hpool0 : AllZero pool s.basis) :
    let out := run (k2HeldV3Make xs dst pool) m s
    out.phase = s.phase ∧
    regValue dst out.basis = regValue xs s.basis * regValue xs s.basis ∧
    AllZero pool out.basis ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) := by
  have hh_eq : xs.length / 2 = h := by omega
  set a := xs.take h
  set b := xs.drop h
  have ha_len : a.length = h := by simp [a, hxs]; omega
  have hb_len : b.length = h := by simp [b, hxs]; omega
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  obtain ⟨h1a, h1b, h1c, h1d⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, h4d, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  have hdisj_dst_xp : ∀ w ∈ dst, w ∉ xs ++ pool := fun w hw hm => by
    have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
      rw [List.perm_iff_count]; intro u; simp only [List.count_append]; omega
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hm w hw rfl
  have hdisj_pool_xd : ∀ w ∈ pool, w ∉ xs ++ dst := fun w hw hm =>
    (List.nodup_append.mp hnd).2.2 w hm w hw rfl
  have hnd_dst : dst.Nodup :=
    ((List.sublist_append_right xs dst).trans (List.sublist_append_left (xs ++ dst) pool)).nodup hnd
  have hxs_split : regValue xs s.basis = regValue a s.basis + 2 ^ h * regValue b s.basis := by
    conv_lhs => rw [← List.take_append_drop h xs, regValue_append]
    rw [ha_len]
  -- Split `k2HeldV3Make` into 4 sequential steps
  set pS3 := k2Step3Make h a b dst pool
  set pS1 := k2Step1Make h a dst pool
  set pS2 := k2Step2Make h b dst pool
  set pS4 := k2Step4Make h a b dst pool
  have hsplit : run (k2HeldV3Make xs dst pool) m s =
      run pS4 (((m.drop (measurementCount pS3)).drop (measurementCount pS1)).drop (measurementCount pS2))
        (run pS2 ((m.drop (measurementCount pS3)).drop (measurementCount pS1))
          (run pS1 (m.drop (measurementCount pS3))
            (run pS3 m s))) := by
    rw [k2HeldV3Make, hh_eq]
    change run (pS3 ++ pS1 ++ pS2 ++ pS4) m s = _
    rw [run_append (pS3 ++ pS1 ++ pS2) pS4, run_append (pS3 ++ pS1) pS2, run_append pS3 pS1,
        measurementCount_append, measurementCount_append,
        List.take_take, Nat.min_eq_left (by clear * - hh; omega),
        List.take_take, Nat.min_eq_left (by clear * - hh; omega),
        List.drop_take, List.drop_take,
        show measurementCount pS3 + measurementCount pS1 - measurementCount pS3 = measurementCount pS1 by omega,
        show measurementCount pS3 + measurementCount pS1 + measurementCount pS2 - (measurementCount pS3 + measurementCount pS1) = measurementCount pS2 by omega,
        run_take pS3 m s,
        run_take pS1 (m.drop (measurementCount pS3)),
        run_take pS2 (m.drop (measurementCount pS3 + measurementCount pS1))]
    simp only [List.drop_drop, Nat.add_assoc]
  rw [hsplit]
  set s3 := run pS3 m s
  set m1 := m.drop (measurementCount pS3)
  set s1 := run pS1 m1 s3
  set m2 := m1.drop (measurementCount pS1)
  set s2 := run pS2 m2 s1
  set m4 := m2.drop (measurementCount pS2)
  set s4 := run pS4 m4 s2
  set dMid := (dst.drop (h + 1)).take (2 * h)
  set dLo3 := (dst.drop 3).take (h - 2)
  set dTop := (dst.drop (2 * h + 1)).take (2 * h - 2)
  set dTopLo := (dst.drop (2 * h + 1)).take h
  set dTopHi := (dst.drop (3 * h + 1)).take (h - 2)
  set dHi0 := dTopHi.headD 0
  set dLast := (dst.drop (4 * h - 1)).headD 0
  have hdMid_len : dMid.length = 2 * h := by simp [dMid, hdst]; omega
  have hdLo3_len : dLo3.length = h - 2 := by simp [dLo3, hdst]; omega
  have hdTop_len : dTop.length = 2 * h - 2 := by simp [dTop, hdst]; omega
  have hdTopLo_len : dTopLo.length = h := by simp [dTopLo, hdst]; omega
  have hdTopHi_len : dTopHi.length = h - 2 := by simp [dTopHi, hdst]; omega
  -- === STEP 3 ===
  obtain ⟨hp3, hout3, hP3_fn, _⟩ := k2Step3Make_spec h xs dst pool hh hxs hdst hpool hnd s m hpool0
    (fun w hw => hdst0 w (dst_bor3_mem h dst hw))
  have hP3 := hP3_fn (fun w hw => hdst0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set P3 := regValue dMid s3.basis
  have hs3_pool0 : AllZero pool s3.basis := fun w hw => by
    rw [hout3 w (fun hm => hdisj_pool_xd w hw (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm))))]
    exact hpool0 w hw
  have hs3_xs : ∀ w ∈ xs, s3.basis w = s.basis w := fun w hw =>
    hout3 w (fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm)) (List.mem_append_left pool hw))
  have hs3_dst_out : ∀ w ∈ dst, w ∉ dMid → s3.basis w = false := fun w hw hnm => by
    rw [hout3 w hnm]; exact hdst0 w hw
  -- === STEP 1 (all-ptri + 0-T incOop) ===
  set tmp1 := pool.take (2 * h - 2)
  set nH1 := nH1Of h
  set p1Held := (pool.drop (2 * h - 2)).take nH1
  set p1Tail := (pool.drop (2 * h - 2)).drop nH1
  set dstBor1 := dst.take (h + 1) ++ dst.drop (3 * h + 1)
  set p1Body := p1Tail ++ dstBor1
  set one1 := p1Body.headD 0
  set one2 := (p1Body.drop 1).headD 0
  set cs1 := (p1Body.drop 2).take (2 * h - 1)
  set mk1 := ptriNoTopFullHeldMake a tmp1 p1Held
  set b1 := k2Step1BodyMake h tmp1 dst p1Body
  set cl1 := ptriNoTopFullHeldClear a tmp1 p1Held
  have htmp1_len : tmp1.length = 2 * h - 2 := by simp [tmp1]; clear * - hh hp_s4; omega
  have hp1B_len : 2 * h + 1 ≤ p1Body.length := by simp [p1Body, p1Tail, dstBor1, nH1, hdst]; clear * - hh hp_s1; omega
  have hcs1_len : cs1.length = 2 * h - 1 := by simp [cs1]; clear * - hh hp1B_len; omega
  have hp1B_disj_tmpH : ∀ w ∈ p1Body, w ∉ a ++ tmp1 ++ p1Held := fun w hw hm => by
    have hsp : tmp1 ++ p1Held ++ p1Tail = pool := by
      dsimp only [tmp1, p1Held, p1Tail]; rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    rcases List.mem_append.mp hw with hp | hd
    · rcases List.mem_append.mp hm with h1 | h1
      · rcases List.mem_append.mp h1 with ha' | ht'
        · exact hdisj_pool_xd w (hsp ▸ List.mem_append_right _ hp) (List.mem_append_left dst (List.mem_of_mem_take ha'))
        · have hnd_p : (tmp1 ++ p1Held ++ p1Tail).Nodup := hsp ▸ ((List.sublist_append_right (xs ++ dst) pool).nodup hnd)
          exact (List.nodup_append.mp hnd_p).2.2 w (List.mem_append_left p1Held ht') w hp rfl
      · have hnd_p : (tmp1 ++ p1Held ++ p1Tail).Nodup := hsp ▸ ((List.sublist_append_right (xs ++ dst) pool).nodup hnd)
        exact (List.nodup_append.mp hnd_p).2.2 w (List.mem_append_right tmp1 h1) w hp rfl
    · have hwd : w ∈ dst := dst_bor3_mem h dst hd
      rcases List.mem_append.mp hm with h1 | h1
      · rcases List.mem_append.mp h1 with ha' | ht'
        · exact hdisj_dst_xp w hwd (List.mem_append_left pool (List.mem_of_mem_take ha'))
        · exact hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_take ht'))
      · exact hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take h1)))
  have hp1B_disj_mid : ∀ w ∈ p1Body, w ∉ dMid := fun w hw hm => by
    rcases List.mem_append.mp hw with hp | hd
    · exact hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_drop hp))
        (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
    · have hnd_m : (dMid ++ dstBor1).Nodup := (dst_step3_perm h dst hh hdst).nodup_iff.mpr hnd_dst
      exact (List.nodup_append.mp hnd_m).2.2 w hm w hd rfl
  have hdLo3_sub_bor : ∀ w ∈ dLo3, w ∈ dstBor1 := fun w hw => by
    apply List.mem_append_left
    have hsub : dLo3.Sublist (dst.take (h + 1)) := by
      have h1 : dst.take (h + 1) = dst.take 3 ++ dLo3 := by
        dsimp only [dLo3]
        conv_lhs => rw [← List.take_append_drop 3 (dst.take (h + 1))]
        rw [List.take_take, Nat.min_eq_left (by clear * - hh; omega), List.drop_take, show h + 1 - 3 = h - 2 by clear * - hh; omega]
      rw [h1]; exact List.sublist_append_right _ _
    exact hsub.subset hw
  have hdLo3_disj_mid : ∀ w ∈ dMid, w ∉ dLo3 := fun w hw hlo =>
    hp1B_disj_mid w (List.mem_append_right p1Tail (hdLo3_sub_bor w hlo)) hw
  have hcl1_w : wires cl1 ⊆ (a ++ tmp1 ++ p1Held).toFinset :=
    ptriNoTopFullHeldClear_wires a tmp1 p1Held (by clear * - hh ha_len; omega) (by rw [ha_len, htmp1_len])
  have hact_disj_cl1 : ∀ w ∈ dLo3 ++ dMid, w ∉ a ++ tmp1 ++ p1Held := fun w hw hm => by
    have hwd : w ∈ dst := by
      rcases List.mem_append.mp hw with h1 | h1 <;> exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    simp only [List.mem_append] at hm
    rcases hm with (h1 | h1) | h1
    · exact hdisj_dst_xp w hwd (List.mem_append_left pool (List.mem_of_mem_take h1))
    · exact hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_take h1))
    · exact hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take h1)))
  -- Step 1 body spec (for `T1 = regValue tmp1`, `P1 = T1 + 1`, with `T1 % 2^h + 1 < 2^h`)
  have hb1_spec : ∀ (st1 : State) (mb : List Bool),
      AllZero p1Body st1.basis →
      regValue tmp1 st1.basis % 2 ^ h + 1 < 2 ^ h →
      regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) < 2 ^ (2 * h) →
      regValue tmp1 st1.basis + 1 ≤ regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) →
      let st2 := run b1 mb st1
      st2.phase = st1.phase ∧
      (∀ w, w ∉ dLo3 ++ dMid → st2.basis w = st1.basis w) ∧
      regValue dLo3 st2.basis = ((regValue tmp1 st1.basis + 1) / 4) % 2 ^ (h - 2) ∧
      regValue dMid st2.basis + (regValue tmp1 st1.basis + 1) =
        regValue dMid st1.basis + (regValue tmp1 st1.basis + 1) / 2 ^ h + 3 * 2 ^ (h - 2) := by
    intro st1 mb hp1B0 hnowrap hub hge1
    have ho1o2_cs1 : ([one1, one2] ++ cs1).Nodup := by
      have hsub1 : ([one1, one2] ++ cs1).Sublist ((tmp1.drop h ++ [one1, one2]) ++ dMid ++ cs1) := by
        simp only [List.append_assoc]
        exact List.sublist_append_of_sublist_right
          ((List.Sublist.refl [one1, one2]).append (List.sublist_append_right dMid cs1))
      exact hsub1.nodup h1c
    have ho1o2 : one1 ≠ one2 := by
      have hsub : [one1, one2].Sublist ([one1, one2] ++ cs1) := List.sublist_append_left _ _
      exact (List.nodup_cons.mp (hsub.nodup ho1o2_cs1)).1 ∘ List.mem_singleton.mpr
    have ho1_not_d : one1 ∉ dMid := hp1B_disj_mid one1 (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))
    have ho2_not_d : one2 ∉ dMid := hp1B_disj_mid one2 (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega))
    dsimp only [b1, k2Step1BodyMake]
    have hm_x12 : measurementCount [.X one1, .X one2] = 0 := rfl
    have hm_x2 : measurementCount [.X one2] = 0 := rfl
    have hm_x1 : measurementCount [.X one1] = 0 := rfl
    have hm_ccx : measurementCount [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] = 0 := rfl
    have hm_inc : measurementCount (incOopMake ((tmp1.drop 2).take (h - 2)) dLo3) = 0 := by
      have hc := incOopMake_counts ((tmp1.drop 2).take (h - 2)) dLo3 (by simp [htmp1_len, hdLo3_len]; clear * - hh; omega) (by omega)
      simp [progCounts] at hc; exact hc.2.1
    set pAdd := addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none
    set pSub := subGidney tmp1 dMid cs1 (some one1) none
    set pCcx : Program := [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)]
    set pInc := incOopMake ((tmp1.drop 2).take (h - 2)) dLo3
    simp only [List.append_assoc]
    rw [run_append, hm_x12, List.take_zero, List.drop_zero,
        run_append, run_append, hm_x2, List.take_zero, List.drop_zero,
        run_append, run_append, hm_x1, List.take_zero, List.drop_zero,
        run_append, hm_ccx, List.take_zero, List.drop_zero]
    set u1 := run [.X one1, .X one2] [] st1
    have hu1_o1 : u1.basis one1 = true := by
      simp [u1, run, writeBit_ne _ ho1o2, writeBit_self, hp1B0 one1 (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))]
    have hu1_o2 : u1.basis one2 = true := by
      simp [u1, run, writeBit_self, writeBit_ne _ ho1o2.symm, hp1B0 one2 (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega))]
    have hu1_out : ∀ w, w ≠ one1 → w ≠ one2 → u1.basis w = st1.basis w := fun w h1 h2 => by
      simp [u1, run, writeBit_ne _ h1, writeBit_ne _ h2]
    have hu1_cs1 : AllZero cs1 u1.basis := fun w hw => by
      have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
      have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
      rw [hu1_out w h1 h2]; exact hp1B0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
    set u2 := run pAdd (mb.take (measurementCount pAdd)) u1
    obtain ⟨hpu2, hvu2, hou2⟩ := addGidney_spec (tmp1.drop h ++ [one1, one2]) dMid cs1 none none
      (by simpa using h1c) (by intro e; rw [e] at hdMid_len; simp at hdMid_len; clear * - hh hdMid_len; omega)
      (by simp [htmp1_len, hdMid_len]; clear * - hh; omega) (by rw [hdMid_len, hcs1_len]) u1 (mb.take (measurementCount pAdd)) hu1_cs1 (fun _ h => nomatch h)
    have hu1_dMid : regValue dMid u1.basis = regValue dMid st1.basis :=
      regValue_congr dMid _ _ (fun w hw => hu1_out w (fun he => ho1_not_d (he ▸ hw)) (fun he => ho2_not_d (he ▸ hw)))
    have hu1_src : regValue (tmp1.drop h ++ [one1, one2]) u1.basis =
        regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) := by
      rw [regValue_append, regValue_cons, regValue_cons, regValue_nil, hu1_o1, hu1_o2,
          show (tmp1.drop h).length = h - 2 by simp [htmp1_len]; clear * - hh; omega]
      have hcg : regValue (tmp1.drop h) u1.basis = regValue (tmp1.drop h) st1.basis :=
        regValue_congr (tmp1.drop h) _ _ (fun w hw => by
          have hnw1 : w ≠ one1 := fun he => hp1B_disj_tmpH one1 (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega)) (by rw [← he]; simp [List.mem_of_mem_drop hw])
          have hnw2 : w ≠ one2 := fun he => hp1B_disj_tmpH one2 (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega)) (by rw [← he]; simp [List.mem_of_mem_drop hw])
          exact hu1_out w hnw1 hnw2)
      rw [hcg]; simp [b2n]; ring
    rw [hu1_dMid, hu1_src, hdMid_len, Nat.add_zero, show regValue dMid st1.basis + (regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2)) = regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) by omega, Nat.mod_eq_of_lt hub] at hvu2
    set u3 := run [.X one2] [] u2
    have hu3_out : ∀ w, w ≠ one2 → u3.basis w = u2.basis w := fun w h2 => by simp [u3, run, writeBit_ne _ h2]
    have hu3_o1 : u3.basis one1 = true := by
      rw [hu3_out one1 ho1o2, hou2 one1 (by simp [ho1_not_d]), hu1_o1]
    have hu3_o2 : u3.basis one2 = st1.basis one2 := by
      have ho2_2 : u2.basis one2 = true := (hou2 one2 (by simp [ho2_not_d])).trans hu1_o2
      simp [u3, run, writeBit_self, ho2_2, hp1B0 one2 (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega))]
    have hu3_cs1 : AllZero cs1 u3.basis := fun w hw => by
      have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
      have hnm : w ∉ dMid := hp1B_disj_mid w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
      rw [hu3_out w h2, hou2 w (by simp [hnm])]; exact hu1_cs1 w hw
    set u4 := run pSub ((mb.drop (measurementCount pAdd)).take (measurementCount pSub)) u3
    obtain ⟨hpu4, hvu4, hou4⟩ := subGidney_spec tmp1 dMid cs1 (some one1) none
      (by simpa using h1d) (by intro e; rw [e] at hdMid_len; simp at hdMid_len; clear * - hh hdMid_len; omega)
      (by omega) (by rw [hdMid_len, hcs1_len]) u3 _ hu3_cs1 (fun _ h => nomatch h)
    have hu3_tmp1 : regValue tmp1 u3.basis = regValue tmp1 st1.basis :=
      regValue_congr tmp1 _ _ (fun w hw => by
        have hw_n1 : w ≠ one1 := fun he => hp1B_disj_tmpH one1 (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega)) (by rw [← he]; simp [hw])
        have hw_n2 : w ≠ one2 := fun he => hp1B_disj_tmpH one2 (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega)) (by rw [← he]; simp [hw])
        have hw_nm : w ∉ dMid := fun hm => hact_disj_cl1 w (by simp [hm]) (by simp [hw])
        rw [hu3_out w hw_n2, hou2 w (by simp [hw_nm]), hu1_out w hw_n1 hw_n2])
    have hu3_dMid : regValue dMid u3.basis = regValue dMid u2.basis :=
      regValue_congr dMid _ _ (fun w hw => hu3_out w (fun he => ho2_not_d (he ▸ hw)))
    set u5 := run [.X one1] [] u4
    have hu5_out : ∀ w, w ∉ dMid → u5.basis w = st1.basis w := fun w hnm => by
      by_cases ho1 : w = one1
      · subst ho1; dsimp only [u5, run]; rw [writeBit_self]
        dsimp only [u4]; rw [hou4 one1 (by simp [ho1_not_d]), hu3_o1,
          hp1B0 one1 (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))]; rfl
      · simp only [u5, run, writeBit_ne _ ho1]
        rw [hou4 w (by simp [hnm])]
        by_cases ho2 : w = one2
        · subst ho2; exact hu3_o2
        · rw [hu3_out w ho2, hou2 w (by simp [hnm]), hu1_out w ho1 ho2]
    have hu5_dMid : regValue dMid u5.basis = regValue dMid u4.basis :=
      regValue_congr dMid _ _ (fun w hw => by
        have hne : w ≠ one1 := fun he => ho1_not_d (he ▸ hw)
        simp only [u5, run, writeBit_ne _ hne])
    have hu5_dLo30 : AllZero dLo3 u5.basis := fun w hw => by
      have hwp : w ∈ p1Body := List.mem_append_right p1Tail (hdLo3_sub_bor w hw)
      rw [hu5_out w (hp1B_disj_mid w hwp)]; exact hp1B0 w hwp
    have hu5_tmp1 : ∀ w ∈ tmp1, u5.basis w = st1.basis w := fun w hw =>
      hu5_out w (fun hm => hact_disj_cl1 w (by simp [hm]) (by simp [hw]))
    -- Run `[.CCX t0 t1 dLo0]` and `incOopMake ((tmp1.drop 2).take (h - 2)) dLo3` on `u5`!
    set u6 := run pCcx [] u5
    have hnd_td : (tmp1 ++ dLo3).Nodup := h1b
    have hnd_inc : ((tmp1.drop 2).take (h - 2) ++ dLo3).Nodup :=
      (((List.take_sublist _ _).trans (List.drop_sublist _ _)).append (List.Sublist.refl dLo3)).nodup h1b
    have ht0_mem : tmp1.headD 0 ∈ tmp1 := by simpa using headD_drop_mem tmp1 0 (by clear * - hh htmp1_len; omega)
    have ht1_mem : (tmp1.drop 1).headD 0 ∈ tmp1 := headD_drop_mem tmp1 1 (by clear * - hh htmp1_len; omega)
    have hdLo0_mem : dLo3.headD 0 ∈ dLo3 := by simpa using headD_drop_mem dLo3 0 (by clear * - hh hdLo3_len; omega)
    have hu6_dLo0 : u6.basis (dLo3.headD 0) = (st1.basis (tmp1.headD 0) && st1.basis ((tmp1.drop 1).headD 0)) := by
      simp only [u6, pCcx, run, writeBit_self, hu5_dLo30 _ hdLo0_mem, hu5_tmp1 _ ht0_mem, hu5_tmp1 _ ht1_mem, Bool.false_xor]
    have hu6_out : ∀ w, w ≠ dLo3.headD 0 → u6.basis w = u5.basis w := fun w hw => by
      simp only [u6, pCcx, run, writeBit_ne _ hw]
    have hu6_tail0 : AllZero dLo3.tail u6.basis := fun w hw => by
      have hne : w ≠ dLo3.headD 0 := by
        have hnd_d : dLo3.Nodup := (List.sublist_append_right tmp1 dLo3).nodup h1b
        cases h' : dLo3 with
        | nil => rw [h'] at hdLo3_len; simp at hdLo3_len; clear * - hh hdLo3_len; omega
        | cons x rs =>
          rw [h'] at hw hnd_d
          intro he; simp only [List.headD_cons] at he; exact (List.nodup_cons.mp hnd_d).1 (he ▸ hw)
      rw [hu6_out w hne]; exact hu5_dLo30 w (by cases h' : dLo3 with | nil => rw [h'] at hw; simp at hw | cons x rs => rw [h'] at hw; exact List.mem_cons_of_mem _ hw)
    obtain ⟨hpu7, hvu7, hou7⟩ := incOopMake_spec ((tmp1.drop 2).take (h - 2)) dLo3
      (by simp [htmp1_len, hdLo3_len]; clear * - hh; omega) (by omega) hnd_inc u6 _ hu6_tail0
    have htmp1_divh : regValue (tmp1.drop h) st1.basis = (regValue tmp1 st1.basis + 1) / 2 ^ h := by
      have hsp : regValue tmp1 st1.basis = regValue (tmp1.take h) st1.basis + 2 ^ h * regValue (tmp1.drop h) st1.basis := by
        conv_lhs => rw [← List.take_append_drop h tmp1, regValue_append]
        rw [show (tmp1.take h).length = h by simp [htmp1_len]; clear * - hh; omega]
      have hlt : regValue (tmp1.take h) st1.basis < 2 ^ h := by
        have := regValue_lt (tmp1.take h) st1.basis; rwa [show (tmp1.take h).length = h by simp [htmp1_len]; clear * - hh; omega] at this
      have hmod_eq : regValue tmp1 st1.basis % 2 ^ h = regValue (tmp1.take h) st1.basis := by
        rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hlt1 : regValue (tmp1.take h) st1.basis + 1 < 2 ^ h := by clear * - hnowrap hmod_eq; omega
      have hsp1 : regValue tmp1 st1.basis + 1 = (regValue (tmp1.take h) st1.basis + 1) + 2 ^ h * regValue (tmp1.drop h) st1.basis := by clear * - hsp; omega
      rw [hsp1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt1, Nat.zero_add]
    have htmp1_mid : (regValue ((tmp1.drop 2).take (h - 2)) u6.basis +
        b2n (st1.basis (tmp1.headD 0) && st1.basis ((tmp1.drop 1).headD 0))) % 2 ^ (h - 2) =
        ((regValue tmp1 st1.basis + 1) / 4) % 2 ^ (h - 2) := by
      have hcg : regValue ((tmp1.drop 2).take (h - 2)) u6.basis = regValue ((tmp1.drop 2).take (h - 2)) st1.basis :=
        regValue_congr _ _ _ (fun w hw => by
          have hwt : w ∈ tmp1 := List.mem_of_mem_drop (List.mem_of_mem_take hw)
          have hne : w ≠ dLo3.headD 0 := fun he => (List.nodup_append.mp h1b).2.2 w hwt _ hdLo0_mem he
          rw [hu6_out w hne, hu5_tmp1 w hwt])
      rw [hcg]
      have htmp1_eq2 : tmp1 = tmp1.headD 0 :: (tmp1.drop 1).headD 0 :: tmp1.drop 2 := by
        cases h' : tmp1 with
        | nil => rw [h'] at htmp1_len; simp at htmp1_len; clear * - hh htmp1_len; omega
        | cons x0 rs0 => cases rs0 with
          | nil => rw [h'] at htmp1_len; simp at htmp1_len; clear * - hh htmp1_len; omega
          | cons x1 rs1 => simp [h']
      have hsp1 : regValue tmp1 st1.basis =
          b2n (st1.basis (tmp1.headD 0)) + 2 * b2n (st1.basis ((tmp1.drop 1).headD 0)) +
          4 * regValue (tmp1.drop 2) st1.basis := by
        conv_lhs => rw [htmp1_eq2]
        simp only [regValue_cons]; ring
      have hdiv4_carry : (regValue tmp1 st1.basis + 1) / 4 =
          regValue (tmp1.drop 2) st1.basis + b2n (st1.basis (tmp1.headD 0) && st1.basis ((tmp1.drop 1).headD 0)) := by
        rw [hsp1]
        cases st1.basis (tmp1.headD 0) <;> cases st1.basis ((tmp1.drop 1).headD 0) <;> simp [b2n] <;> omega
      have hdrop2_mod : regValue (tmp1.drop 2) st1.basis % 2 ^ (h - 2) = regValue ((tmp1.drop 2).take (h - 2)) st1.basis := by
        conv_lhs => rw [← List.take_append_drop (h - 2) (tmp1.drop 2), regValue_append]
        have hlen_m : ((tmp1.drop 2).take (h - 2)).length = h - 2 := by simp [htmp1_len]; clear * - hh; omega
        rw [hlen_m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := regValue_lt ((tmp1.drop 2).take (h - 2)) st1.basis; rwa [hlen_m] at this)]
      rw [hdiv4_carry, ← hdrop2_mod, Nat.mod_add_mod]
    refine ⟨hpu7.trans (hpu4.trans hpu2), ?_, ?_, ?_⟩
    · intro w hw
      have hnl : w ∉ dLo3 := fun h => hw (by simp [h])
      have hnm : w ∉ dMid := fun h => hw (by simp [h])
      rw [hou7 w hnl, hu6_out w (fun he => hnl (he ▸ hdLo0_mem)), hu5_out w hnm]
    · rw [hvu7, hdLo3_len, hu6_dLo0]; exact htmp1_mid
    · have hdMid_eq : regValue dMid (run pInc ((mb.drop (measurementCount pAdd)).drop (measurementCount pSub)) u6).basis = regValue dMid u4.basis := by
        rw [← hu5_dMid]
        exact regValue_congr dMid _ _ (fun w hw => by
          rw [hou7 w (hdLo3_disj_mid w hw), hu6_out w (fun he => hdLo3_disj_mid w hw (he ▸ hdLo0_mem))])
      rw [hdMid_eq]
      dsimp only at hvu4
      rw [hu3_tmp1, hu3_dMid, hu3_o1, hvu2, hdMid_len] at hvu4
      simp only [b2n, ↓reduceIte] at hvu4
      have hsub_lt : regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) - (regValue tmp1 st1.basis + 1) < 2 ^ (2 * h) := by clear * - hub; omega
      have hmod : (2 ^ (2 * h) + 2 ^ (2 * h) + (regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2)) - regValue tmp1 st1.basis - 1) % 2 ^ (2 * h) =
          regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) - (regValue tmp1 st1.basis + 1) := by
        rw [show 2 ^ (2 * h) + 2 ^ (2 * h) + (regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2)) - regValue tmp1 st1.basis - 1 =
              (regValue dMid st1.basis + regValue (tmp1.drop h) st1.basis + 3 * 2 ^ (h - 2) - (regValue tmp1 st1.basis + 1)) + 2 * 2 ^ (2 * h) by omega,
            show 2 * 2 ^ (2 * h) = 2 ^ (2 * h) * 2 by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod] at hvu4
      rw [htmp1_divh] at hvu4 hge1
      change regValue dMid u4.basis = _ at hvu4
      omega
  -- Run Step 1 via `run_conjugate_cancel`
  have hS1_eq : pS1 = mk1 ++ b1 ++ cl1 := by
    simp only [pS1, k2Step1Make, mk1, b1, cl1, tmp1, nH1, p1Held, p1Body, p1Tail, dstBor1]; rfl
  have hS1_cancel : ∀ m1a m1b, run cl1 m1b (run mk1 m1a s3) = s3 := fun m1a m1b =>
    ptriNoTopFullHeld_cancel a tmp1 p1Held (by clear * - hh ha_len; omega) (by simp [tmp1]; clear * - hh hp_s4 ha_len; omega) (by rw [ha_len]; simp [p1Held, nH1]; clear * - hh hp_s1 _hnH1_l _hnH1_t; omega)
      h1a s3 m1a m1b
      (fun w hw => hs3_pool0 w (List.mem_of_mem_take hw))
      (fun w hw => hs3_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set s3a := run mk1 (m1.take (measurementCount mk1)) s3
  obtain ⟨hp3a, hT1_raw, hout3a⟩ := ptriNoTopFullHeld_spec a tmp1 p1Held (by clear * - hh ha_len; omega) (by simp [tmp1]; clear * - hh hp_s4 ha_len; omega)
    (by rw [ha_len]; simp [p1Held, nH1]; clear * - hh hp_s1 _hnH1_l _hnH1_t; omega) h1a s3 (m1.take (measurementCount mk1))
    (fun w hw => hs3_pool0 w (List.mem_of_mem_take hw))
    (fun w hw => hs3_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set T1 := regValue tmp1 s3a.basis
  set P1 := T1 + 1
  have hT1 : 2 * T1 + 2 + 2 ^ h * regValue a s.basis =
      regValue a s.basis * regValue a s.basis + regValue a s.basis + 2 ^ h * (2 ^ (h - 1) - 1) := by
    have ha_s3 : regValue a s3.basis = regValue a s.basis :=
      regValue_congr a _ _ (fun w hw => hs3_xs w (List.mem_of_mem_take hw))
    rw [ha_s3, ha_len] at hT1_raw; exact hT1_raw
  have hP1 : 2 * P1 + 2 ^ h * regValue a s.basis =
      regValue a s.basis * regValue a s.basis + regValue a s.basis + 2 ^ h * (2 ^ (h - 1) - 1) := by
    dsimp only [P1]; omega
  have ha_lt : regValue a s.basis < 2 ^ h := by have := regValue_lt a s.basis; rwa [ha_len] at this
  have hb_lt : regValue b s.basis < 2 ^ h := by have := regValue_lt b s.basis; rwa [hb_len] at this
  have hT1_nowrap : T1 % 2 ^ h + 1 < 2 ^ h := ptri_add_one_mod_ne_zero h (regValue a s.basis) T1 hh ha_lt hT1
  have hs3a_p1B0 : AllZero p1Body s3a.basis := fun w hw => by
    rw [hout3a w (fun hm => hp1B_disj_tmpH w hw (by simp [hm]))]
    rcases List.mem_append.mp hw with hp | hd
    · exact hs3_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_drop hp))
    · exact hs3_dst_out w (dst_bor3_mem h dst hd) (fun hm => hp1B_disj_mid w hw hm)
  have hs3a_dst : ∀ w ∈ dst, s3a.basis w = s3.basis w := fun w hw =>
    hout3a w (fun hm => hdisj_dst_xp w hw (by
      rcases List.mem_append.mp hm with ht | hp
      · exact List.mem_append_right xs (List.mem_of_mem_take ht)
      · exact List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  have hP3_ub : regValue dMid s3a.basis + regValue (tmp1.drop h) s3a.basis + 3 * 2 ^ (h - 2) < 2 ^ (2 * h) := by
    rw [regValue_congr dMid s3a.basis s3.basis (fun w hw => hs3a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))]
    have hdh : regValue (tmp1.drop h) s3a.basis < 2 ^ (h - 2) := by
      have := regValue_lt (tmp1.drop h) s3a.basis; rwa [show (tmp1.drop h).length = h - 2 by simp [tmp1]; omega] at this
    have ht_lt : regValue a s.basis + regValue b s.basis < 2 ^ (h + 1) := by rw [pow_succ]; clear * - ha_lt hb_lt; omega
    have hP3_bound : P3 ≤ 2 ^ (2 * h) - 2 ^ h - 1 := by
      set tV := regValue a s.basis + regValue b s.basis
      have hq : tV * tV + tV ≤ 2 ^ (h + 1) * tV := by
        have h1 : tV + 1 ≤ 2 ^ (h + 1) := ht_lt
        have h2 : tV * (tV + 1) ≤ tV * 2 ^ (h + 1) := Nat.mul_le_mul_left tV h1
        linarith only [h2]
      have hpow1 : 2 ^ (h + 1) * (2 ^ h - 1) = 2 * 2 ^ (2 * h) - 2 * 2 ^ h := by
        have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, Nat.mul_comm]
        have h3 : 2 ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [← pow_add, two_mul]
        have hle : 2 * 2 ^ h ≤ 2 * 2 ^ (2 * h) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by clear * - hh; omega))
        rw [h2, Nat.mul_sub, Nat.mul_one, show 2 * 2 ^ h * 2 ^ h = 2 * (2 ^ h * 2 ^ h) by ring, ← h3]
      omega
    have h4 : 4 * 2 ^ (h - 2) = 2 ^ h := by symm; simpa using two_pow_mul_eq h 2 (by clear * - hh; omega)
    have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by decide) (by clear * - hh; omega)
    omega
  have hP1_le_P3 : P1 ≤ P3 := by
    have hP2_ex : ∃ P2v, 2 * P2v + 2 + 2 ^ h * regValue b s.basis =
        regValue b s.basis * regValue b s.basis + regValue b s.basis + 2 ^ h * (2 ^ (h - 1) - 1) := by
      set bV := regValue b s.basis
      have hge : 2 + 2 ^ h * bV ≤ bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (h - 1) := Nat.one_le_pow _ _ (by decide)
        have h2 : (2 : Int) ^ h = 2 * (2 : Int) ^ (h - 1) := by simpa using two_pow_mul_eq_int h 1 (by clear * - hh; omega)
        have h3 : (4 : Int) ≤ (2 : Int) ^ (h - 1) := by
          have : (2 : Nat) ^ 2 ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by decide) (by clear * - hh; omega); exact_mod_cast this
        have hsq : 0 ≤ ((bV : Int) - (2 : Int) ^ (h - 1)) * ((bV : Int) - (2 : Int) ^ (h - 1)) := mul_self_nonneg _
        have hz : (2 : Int) + (2 : Int) ^ h * (bV : Int) ≤ (bV : Int) * bV + bV + (2 : Int) ^ h * ((2 : Int) ^ (h - 1) - 1) := by
          have h0 : (0 : Int) ≤ (bV : Int) := Nat.cast_nonneg _
          nlinarith only [h2, h3, hsq, h0]
        zify [h1]; exact hz
      have heven : 2 ∣ (bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1) - 2 - 2 ^ h * bV) := by
        have h2a : 2 ∣ (bV * bV + bV) := by
          rcases Nat.even_or_odd bV with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨2 * k * k + k, by rw [hk]; ring⟩
          · exact ⟨2 * k * k + 3 * k + 1, by rw [hk]; ring⟩
        have h2h : 2 ∣ 2 ^ h := ⟨2 ^ (h - 1), by simpa using two_pow_mul_eq h 1 (by clear * - hh; omega)⟩
        obtain ⟨qa, hqa⟩ := h2a; obtain ⟨qh, hqh⟩ := h2h
        have h1' : bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1) - 2 - 2 ^ h * bV =
            2 * (qa + qh * (2 ^ (h - 1) - 1) - 1 - qh * bV) := by
          rw [hqa, hqh] at hge ⊢
          have hm1 : 2 * qh * (2 ^ (h - 1) - 1) = 2 * (qh * (2 ^ (h - 1) - 1)) := by ring
          have hm2 : 2 * qh * bV = 2 * (qh * bV) := by ring
          rw [hm1, hm2] at hge ⊢; omega
        exact ⟨_, h1'⟩
      refine ⟨(bV * bV + bV + 2 ^ h * (2 ^ (h - 1) - 1) - 2 - 2 ^ h * bV) / 2, ?_⟩
      omega
    obtain ⟨P2v, hP2v⟩ := hP2_ex
    have hbd := (k2_zero_borrow_bounds h (regValue a s.basis) (regValue b s.basis) P1 P2v P3 hh ha_lt hb_lt hP1 hP2v hP3).1
    omega
  have hP1_ge1 : T1 + 1 ≤ regValue dMid s3a.basis + regValue (tmp1.drop h) s3a.basis + 3 * 2 ^ (h - 2) := by
    rw [regValue_congr dMid s3a.basis s3.basis (fun w hw => hs3a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))]
    dsimp only [P1] at hP1_le_P3; omega
  have hb1_run := hb1_spec s3a (m1.drop (measurementCount mk1)) hs3a_p1B0 hT1_nowrap hP3_ub hP1_ge1
  have hconj1 := run_conjugate_cancel mk1 b1 cl1 s3 m1 hS1_cancel hb1_run.1
    (fun w hw => hb1_run.2.1 w (fun hm => hact_disj_cl1 w hm (List.mem_toFinset.mp (hcl1_w hw))))
  dsimp only at hconj1
  rw [← hS1_eq] at hconj1
  set s3b := run b1 ((m1.drop (measurementCount mk1)).take (measurementCount b1)) s3a
  have hs3b_eq : s3b = run b1 (m1.drop (measurementCount mk1)) s3a := run_take b1 _ s3a
  have hdst_ncl1 : ∀ w ∈ dst, w ∉ wires cl1 := fun w hw hcw =>
    hdisj_dst_xp w hw (by
      have hm := List.mem_toFinset.mp (hcl1_w hcw)
      simp only [List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · exact List.mem_append_left pool (List.mem_of_mem_take hx)
      · exact List.mem_append_right xs (List.mem_of_mem_take ht)
      · exact List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
  have hs1_dst_eq : ∀ w ∈ dst, s1.basis w = s3b.basis w := fun w hw => hconj1.2.2 w (hdst_ncl1 w hw)
  have hs1_out_dst : ∀ w, w ∉ dst → s1.basis w = s3.basis w := fun w hw => by
    by_cases hcw : w ∈ wires cl1
    · exact hconj1.2.1 w hcw
    · rw [hconj1.2.2 w hcw, hs3b_eq, hb1_run.2.1 w (fun hm => hw (by
        rcases List.mem_append.mp hm with h1 | h1 <;> exact List.mem_of_mem_drop (List.mem_of_mem_take h1)))]
      have hcan := hS1_cancel (m1.take (measurementCount mk1)) []
      have := congrArg (fun st => st.basis w) hcan; dsimp only at this
      rwa [run_preserves_outside cl1 [] s3a w hcw] at this
  set D1 := regValue dMid s1.basis
  have hs1_dLo3 : regValue dLo3 s1.basis = (P1 / 4) % 2 ^ (h - 2) := by
    rw [regValue_congr dLo3 s1.basis s3b.basis (fun w hw => hs1_dst_eq w (List.mem_of_mem_drop (List.mem_of_mem_take hw))),
        hs3b_eq]; exact hb1_run.2.2.1
  have hs1_D1 : D1 + P1 = P3 + P1 / 2 ^ h + 3 * 2 ^ (h - 2) := by
    dsimp only [D1]
    rw [regValue_congr dMid s1.basis s3b.basis (fun w hw => hs1_dst_eq w (List.mem_of_mem_drop (List.mem_of_mem_take hw))),
        hs3b_eq]
    have h := hb1_run.2.2.2
    rwa [regValue_congr dMid s3a.basis s3.basis (fun w hw => hs3a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))] at h
  have hs1_dst_take3 : AllZero (dst.take 3) s1.basis := fun w hw => by
    have hwd : w ∈ dst := List.mem_of_mem_take hw
    have hnot : w ∉ dLo3 ++ dMid := by
      have hsp : dst = dst.take 3 ++ (dLo3 ++ (dMid ++ dst.drop (3 * h + 1))) := by
        conv_lhs => rw [← List.take_append_drop 3 dst]
        congr 1; conv_lhs => rw [← List.take_append_drop (h - 2) (dst.drop 3)]
        congr 1; rw [List.drop_drop, show 3 + (h - 2) = h + 1 by clear * - hh; omega]
        conv_lhs => rw [← List.take_append_drop (2 * h) (dst.drop (h + 1))]
        rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by clear * - hh; omega]
      have hnd3 : (dst.take 3 ++ (dLo3 ++ dMid)).Nodup := by
        have hsub : (dst.take 3 ++ (dLo3 ++ dMid)).Sublist dst := by
          conv_rhs => rw [hsp]
          exact (List.Sublist.refl _).append ((List.Sublist.refl _).append (List.sublist_append_left dMid _))
        exact hsub.nodup hnd_dst
      exact fun hm => (List.nodup_append.mp hnd3).2.2 w hw w hm rfl
    rw [hs1_dst_eq w hwd, hs3b_eq, hb1_run.2.1 w hnot, hs3a_dst w hwd, hs3_dst_out w hwd (fun hm => hnot (by simp [hm]))]
  have hs1_dst_drop3h1 : AllZero (dst.drop (3 * h + 1)) s1.basis := fun w hw => by
    have hwd : w ∈ dst := List.mem_of_mem_drop hw
    have hnot : w ∉ dLo3 ++ dMid := by
      have hsp : dst = dst.take 3 ++ (dLo3 ++ (dMid ++ dst.drop (3 * h + 1))) := by
        conv_lhs => rw [← List.take_append_drop 3 dst]
        congr 1; conv_lhs => rw [← List.take_append_drop (h - 2) (dst.drop 3)]
        congr 1; rw [List.drop_drop, show 3 + (h - 2) = h + 1 by clear * - hh; omega]
        conv_lhs => rw [← List.take_append_drop (2 * h) (dst.drop (h + 1))]
        rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by clear * - hh; omega]
      have hnd3 : ((dLo3 ++ dMid) ++ dst.drop (3 * h + 1)).Nodup := by
        have hsub : ((dLo3 ++ dMid) ++ dst.drop (3 * h + 1)).Sublist dst := by
          conv_rhs => rw [hsp]
          simp only [List.append_assoc]
          exact List.sublist_append_right (dst.take 3) _
        exact hsub.nodup hnd_dst
      exact fun hm => (List.nodup_append.mp hnd3).2.2 w hm w hw rfl
    rw [hs1_dst_eq w hwd, hs3b_eq, hb1_run.2.1 w hnot, hs3a_dst w hwd, hs3_dst_out w hwd (fun hm => hnot (by simp [hm]))]
  have hs1_pool0 : AllZero pool s1.basis := fun w hw => by
    rw [hs1_out_dst w (fun hm => hdisj_pool_xd w hw (List.mem_append_right xs hm))]; exact hs3_pool0 w hw
  have hs1_xs : ∀ w ∈ xs, s1.basis w = s.basis w := fun w hw => by
    rw [hs1_out_dst w (fun hm => hdisj_dst_xp w hm (List.mem_append_left pool hw))]; exact hs3_xs w hw
  -- === STEP 2 (split dTopLo / dTopHi + 0-T incOop) ===
  set tmp2 := pool.take (2 * h - 2)
  set nH2 := max (h - 3) (triCarryNeed (h - 2))
  set p2Held := (pool.drop (2 * h - 2)).take nH2
  set p2Tail := (pool.drop (2 * h - 2)).drop nH2
  set p2Body := p2Tail ++ dst.take 3
  set cs2a := (p2Body ++ dst.drop (3 * h + 1)).take (2 * h - 1)
  set cs2b := (dst.take 3 ++ dst.drop (3 * h + 2)).take (h - 1)
  set mk2 := ptriNoTopFullHeldMake b tmp2 p2Held
  set b2 := k2Step2BodyMake h tmp2 dst p2Body
  set cl2 := ptriNoTopFullHeldClear b tmp2 p2Held
  set dHi := dst.drop (h + 1)
  have htmp2_len : tmp2.length = 2 * h - 2 := by simp [tmp2]; clear * - hh hp_s4; omega
  have hcs2a_len : cs2a.length = 2 * h - 1 := by simp [cs2a, p2Body, p2Tail, nH2, hdst]; clear * - hh hp_s2 _hnH1_l _hnH1_t; omega
  have hcs2b_len : cs2b.length = h - 1 := by simp [cs2b, hdst]; clear * - hh; omega
  have hcl2_w : wires cl2 ⊆ (b ++ tmp2 ++ p2Held).toFinset :=
    ptriNoTopFullHeldClear_wires b tmp2 p2Held (by clear * - hh hb_len; omega) (by rw [hb_len, htmp2_len])
  have hdHi_disj_cl2 : ∀ w ∈ dHi, w ∉ b ++ tmp2 ++ p2Held := fun w hw hm => by
    have hwd : w ∈ dst := List.mem_of_mem_drop hw
    simp only [List.mem_append] at hm
    rcases hm with (h1 | h1) | h1
    · exact hdisj_dst_xp w hwd (List.mem_append_left pool (List.mem_of_mem_drop h1))
    · exact hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_take h1))
    · exact hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take h1)))
  have hS2_eq : pS2 = mk2 ++ b2 ++ cl2 := by
    simp only [pS2, k2Step2Make, mk2, b2, cl2, tmp2, nH2, p2Held, p2Body, p2Tail]
  have hS2_cancel : ∀ m2a m2b, run cl2 m2b (run mk2 m2a s1) = s1 := fun m2a m2b =>
    ptriNoTopFullHeld_cancel b tmp2 p2Held (by clear * - hh hb_len; omega) (by simp [tmp2]; clear * - hh hp_s4 hb_len; omega) (by rw [hb_len]; simp [p2Held, nH2]; clear * - hh hp_s2 _hnH1_l _hnH1_t; omega)
      h2a s1 m2a m2b
      (fun w hw => hs1_pool0 w (List.mem_of_mem_take hw))
      (fun w hw => hs1_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set s1a := run mk2 (m2.take (measurementCount mk2)) s1
  obtain ⟨hp1a, hP2_raw, hout1a⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by clear * - hh hb_len; omega) (by simp [tmp2]; clear * - hh hp_s4 hb_len; omega)
    (by rw [hb_len]; simp [p2Held, nH2]; clear * - hh hp_s2 _hnH1_l _hnH1_t; omega) h2a s1 (m2.take (measurementCount mk2))
    (fun w hw => hs1_pool0 w (List.mem_of_mem_take hw))
    (fun w hw => hs1_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  set P2 := regValue tmp2 s1a.basis
  have hP2 : 2 * P2 + 2 + 2 ^ h * regValue b s.basis =
      regValue b s.basis * regValue b s.basis + regValue b s.basis + 2 ^ h * (2 ^ (h - 1) - 1) := by
    have hb_s1 : regValue b s1.basis = regValue b s.basis :=
      regValue_congr b _ _ (fun w hw => hs1_xs w (List.mem_of_mem_drop hw))
    rw [hb_s1, hb_len] at hP2_raw; exact hP2_raw
  obtain ⟨hP12_le_P3, hStep2_ub⟩ := k2_zero_borrow_bounds h (regValue a s.basis) (regValue b s.basis) P1 P2 P3 hh ha_lt hb_lt hP1 hP2 hP3
  have hs1a_dst : ∀ w ∈ dst, s1a.basis w = s1.basis w := fun w hw =>
    hout1a w (fun hm => hdisj_dst_xp w hw (by
      rcases List.mem_append.mp hm with ht | hp
      · exact List.mem_append_right xs (List.mem_of_mem_take ht)
      · exact List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hp))))
  have hs1a_p2B0 : AllZero p2Body s1a.basis := fun w hw => by
    rcases List.mem_append.mp hw with hp | hd
    · have hnw : w ∉ tmp2 ++ p2Held := by
        have hsp : tmp2 ++ p2Held ++ p2Tail = pool := by
          dsimp only [tmp2, p2Held, p2Tail]; rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
        have hnd_p : (tmp2 ++ p2Held ++ p2Tail).Nodup := hsp ▸ ((List.sublist_append_right (xs ++ dst) pool).nodup hnd)
        exact fun hm => (List.nodup_append.mp hnd_p).2.2 w hm w hp rfl
      rw [hout1a w hnw]; exact hs1_pool0 w (List.mem_of_mem_drop (List.mem_of_mem_drop hp))
    · rw [hs1a_dst w (List.mem_of_mem_take hd)]; exact hs1_dst_take3 w hd
  have hs1a_cs2a0 : AllZero cs2a s1a.basis := fun w hw => by
    rcases List.mem_append.mp (List.mem_of_mem_take hw) with hp | hd
    · exact hs1a_p2B0 w hp
    · rw [hs1a_dst w (List.mem_of_mem_drop hd)]; exact hs1_dst_drop3h1 w hd
  -- Run `b2 = subGidney tmp2 dMid cs2a none none ++ addGidney (tmp2.take h) dTopLo cs2b none (some dHi0) ++ incOopMake (tmp2.drop h) dTopHi`
  set p2Sub := subGidney tmp2 dMid cs2a none none
  set p2AddLo := addGidney (tmp2.take h) dTopLo cs2b none (some dHi0)
  set p2Inc := incOopMake (tmp2.drop h) dTopHi
  set m2b := m2.drop (measurementCount mk2)
  have hb2_split : run b2 m2b s1a =
      run p2Inc ((m2b.drop (measurementCount p2Sub)).drop (measurementCount p2AddLo))
        (run p2AddLo ((m2b.drop (measurementCount p2Sub)).take (measurementCount p2AddLo))
          (run p2Sub (m2b.take (measurementCount p2Sub)) s1a)) := by
    change run ((p2Sub ++ p2AddLo) ++ p2Inc) m2b s1a = _
    rw [run_append, run_append]
    simp only [measurementCount_append, List.take_take, List.drop_take, List.drop_drop,
      Nat.min_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  set v1 := run p2Sub (m2b.take (measurementCount p2Sub)) s1a
  set v1b := run p2AddLo ((m2b.drop (measurementCount p2Sub)).take (measurementCount p2AddLo)) v1
  set v2 := run p2Inc ((m2b.drop (measurementCount p2Sub)).drop (measurementCount p2AddLo)) v1b
  obtain ⟨hpv1, hvv1, hov1⟩ := subGidney_spec tmp2 dMid cs2a none none (by simpa using h2b)
    (by intro e; rw [e] at hdMid_len; simp at hdMid_len; clear * - hh hdMid_len; omega)
    (by omega) (by rw [hdMid_len, hcs2a_len]) s1a _ hs1a_cs2a0 (fun _ h => nomatch h)
  have hdMid_s1a : regValue dMid s1a.basis = D1 :=
    regValue_congr dMid s1a.basis s1.basis (fun w hw => hs1a_dst w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
  have hP2_le_D1 : P2 ≤ D1 := by
    have h1 : P2 + P1 ≤ D1 + P1 := by
      rw [hs1_D1, Nat.add_comm P2 P1]
      exact Nat.le_trans hP12_le_P3 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact Nat.le_of_add_le_add_right h1
  have hD1_lt : D1 < 2 ^ (2 * h) := by have := regValue_lt dMid s1.basis; rwa [hdMid_len] at this
  have hv1_dMid : regValue dMid v1.basis = D1 - P2 := by
    rw [hdMid_s1a, hdMid_len, Nat.sub_zero] at hvv1
    have hmod : (2 ^ (2 * h) + 2 ^ (2 * h) + D1 - P2) % 2 ^ (2 * h) = D1 - P2 := by
      rw [show 2 ^ (2 * h) + 2 ^ (2 * h) + D1 - P2 = (D1 - P2) + 2 ^ (2 * h) * 2 by clear * - hP2_le_D1; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by clear * - hD1_lt hP2_le_D1; omega)]
    rwa [hmod] at hvv1
  have hdrop3h1_ndMid : ∀ w ∈ dst.drop (3 * h + 1), w ∉ dMid := fun w hw hm => by
    have hsp := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
    rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by clear * - hh; omega] at hsp
    have hnd_m : (dMid ++ dst.drop (3 * h + 1)).Nodup := hsp ▸ (List.drop_sublist _ _).nodup hnd_dst
    exact (List.nodup_append.mp hnd_m).2.2 w hm w hw rfl
  have htake3_ndMid : ∀ w ∈ dst.take 3, w ∉ dMid := fun w hw hm => by
    have hsub : (dst.take 3 ++ dMid).Sublist dst := by
      have hsp : dst = dst.take 3 ++ ((dst.drop 3).take (h - 2) ++ (dMid ++ dst.drop (3 * h + 1))) := by
        conv_lhs => rw [← List.take_append_drop 3 dst]
        congr 1; conv_lhs => rw [← List.take_append_drop (h - 2) (dst.drop 3)]
        congr 1; rw [List.drop_drop, show 3 + (h - 2) = h + 1 by clear * - hh; omega]
        conv_lhs => rw [← List.take_append_drop (2 * h) (dst.drop (h + 1))]
        rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by clear * - hh; omega]
      conv_rhs => rw [hsp]
      exact (List.Sublist.refl _).append (List.sublist_append_of_sublist_right (List.sublist_append_left dMid _))
    exact (List.nodup_append.mp (hsub.nodup hnd_dst)).2.2 w hw w hm rfl
  have hv1_drop3h1 : AllZero (dst.drop (3 * h + 1)) v1.basis := fun w hw => by
    rw [hov1 w (by simp [hdrop3h1_ndMid w hw]), hs1a_dst w (List.mem_of_mem_drop hw), hs1_dst_drop3h1 w hw]
  have hd3h2_sub : ∀ w ∈ dst.drop (3 * h + 2), w ∈ dst.drop (3 * h + 1) := fun w hw => by
    rw [show 3 * h + 2 = (3 * h + 1) + 1 by clear * - hh; omega, ← List.drop_drop] at hw
    exact List.mem_of_mem_drop hw
  have hv1_cs2b0 : AllZero cs2b v1.basis := fun w hw => by
    rcases List.mem_append.mp (List.mem_of_mem_take hw) with ht3 | hd2
    · rw [hov1 w (by simp [htake3_ndMid w ht3]), hs1a_dst w (List.mem_of_mem_take ht3), hs1_dst_take3 w ht3]
    · exact hv1_drop3h1 w (hd3h2_sub w hd2)
  have hdHi0_mem_dTopHi : dHi0 ∈ dTopHi := by simpa [dHi0] using headD_drop_mem dTopHi 0 (by clear * - hh hdTopHi_len; omega)
  have hv1_dHi0 : v1.basis dHi0 = false := hv1_drop3h1 dHi0 (List.mem_of_mem_take hdHi0_mem_dTopHi)
  obtain ⟨hpv1b, hvv1b, hov1b⟩ := addGidney_spec (tmp2.take h) dTopLo cs2b none (some dHi0) (by simpa using h2c)
    (by intro e; rw [e] at hdTopLo_len; simp at hdTopLo_len; clear * - hh hdTopLo_len; omega)
    (by simp [htmp2_len, hdTopLo_len]) (by rw [hdTopLo_len, hcs2b_len]) v1 _ hv1_cs2b0
    (fun c hc => by injection hc with hc; subst hc; exact hv1_dHi0)
  dsimp only at hvv1b
  change regValue dTopLo v1b.basis + 2 ^ dTopLo.length * b2n (v1b.basis dHi0) =
    regValue dTopLo v1.basis + regValue (tmp2.take h) v1.basis + 0 at hvv1b
  have hdTop_sp : dTop = dTopLo ++ dTopHi := by
    dsimp only [dTop, dTopLo, dTopHi]
    conv_lhs => rw [← List.take_append_drop h ((dst.drop (2 * h + 1)).take (2 * h - 2))]
    rw [List.take_take, Nat.min_eq_left (by clear * - hh; omega), List.drop_take, List.drop_drop,
        show 2 * h + 1 + h = 3 * h + 1 by clear * - hh; omega, show 2 * h - 2 - h = h - 2 by omega]
  have hdTopLo_eq_dMid : dTopLo = dMid.drop h := by
    dsimp only [dTopLo, dMid]
    rw [List.drop_take, List.drop_drop, show h + 1 + h = 2 * h + 1 by clear * - hh; omega, show 2 * h - h = h by omega]
  have hdTopLo_disj_dTopHi : ∀ w ∈ dTopLo, w ∉ dTopHi := fun w hw hm => by
    have hnd_t : (dTopLo ++ dTopHi).Nodup := hdTop_sp ▸ ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hnd_dst
    exact (List.nodup_append.mp hnd_t).2.2 w hw w hm rfl
  have hv1b_tail0 : AllZero dTopHi.tail v1b.basis := fun w hw => by
    have hw_hi : w ∈ dTopHi := by cases h' : dTopHi with | nil => rw [h'] at hw; simp at hw | cons x rs => rw [h'] at hw; exact List.mem_cons_of_mem _ hw
    have hw_nlo : w ∉ dTopLo := fun hm => hdTopLo_disj_dTopHi w hm hw_hi
    have hw_nhi0 : w ≠ dHi0 := by
      have hnd_hi : dTopHi.Nodup := ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hnd_dst
      cases h' : dTopHi with
      | nil => rw [h'] at hw; simp at hw
      | cons x rs =>
        rw [h'] at hw hnd_hi
        intro he; simp only [dHi0, h', List.headD_cons] at he; exact (List.nodup_cons.mp hnd_hi).1 (he ▸ hw)
    rw [hov1b w (by simp [hw_nlo, hw_nhi0])]; exact hv1_drop3h1 w (List.mem_of_mem_take hw_hi)
  obtain ⟨hpv2, hvv2, hov2⟩ := incOopMake_spec (tmp2.drop h) dTopHi (by simp [htmp2_len, hdTopHi_len]; clear * - hh; omega)
    (by omega) h2d v1b _ hv1b_tail0
  have hv1_tmp2 : ∀ w ∈ tmp2, v1.basis w = s1a.basis w := fun w hw =>
    hov1 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm =>
      hdisj_pool_xd w (List.mem_of_mem_take hw) (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm))))
  have hv1b_tmp2 : ∀ w ∈ tmp2, v1b.basis w = s1a.basis w := fun w hw => by
    have hwp : w ∈ pool := List.mem_of_mem_take hw
    rw [hov1b w (by simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
                    exact ⟨fun hm => hdisj_pool_xd w hwp (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
                           fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ List.mem_of_mem_drop (List.mem_of_mem_take hdHi0_mem_dTopHi)))⟩)]
    exact hv1_tmp2 w hw
  have hv1_dTopLo : regValue dTopLo v1.basis = (D1 - P2) / 2 ^ h := by
    rw [hdTopLo_eq_dMid]
    have hsp : regValue dMid v1.basis = regValue (dMid.take h) v1.basis + 2 ^ h * regValue (dMid.drop h) v1.basis := by
      conv_lhs => rw [← List.take_append_drop h dMid, regValue_append]
      rw [show (dMid.take h).length = h by simp [hdMid_len]; clear * - hh; omega]
    have hlt : regValue (dMid.take h) v1.basis < 2 ^ h := by
      have := regValue_lt (dMid.take h) v1.basis; rwa [show (dMid.take h).length = h by simp [hdMid_len]; clear * - hh; omega] at this
    rw [← hv1_dMid, hsp, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hP2_sp : P2 = regValue (tmp2.take h) s1a.basis + 2 ^ h * regValue (tmp2.drop h) s1a.basis := by
    dsimp only [P2]; conv_lhs => rw [← List.take_append_drop h tmp2, regValue_append]
    rw [show (tmp2.take h).length = h by simp [htmp2_len]; clear * - hh; omega]
  have hstep2_no_ov : (D1 - P2) / 2 ^ h + P2 < 2 ^ (2 * h - 2) := by
    have h1 : D1 - P2 = P3 - P1 - P2 + P1 / 2 ^ h + 3 * 2 ^ (h - 2) := by clear * - hs1_D1 hP12_le_P3 hP2_le_D1; omega
    have h2 : (D1 - P2) + 2 ^ h * P2 < 2 ^ (3 * h - 2) := by clear * - h1 hStep2_ub; omega
    have hpow : 2 ^ (3 * h - 2) = 2 ^ h * 2 ^ (2 * h - 2) := by rw [← pow_add]; congr 1; clear * - hh; omega
    have hmul : 2 ^ h * ((D1 - P2) / 2 ^ h) ≤ D1 - P2 := Nat.mul_div_le _ _
    have h3 : 2 ^ h * ((D1 - P2) / 2 ^ h + P2) < 2 ^ h * 2 ^ (2 * h - 2) := by rw [mul_add, ← hpow]; clear * - h2 hmul; omega
    exact Nat.lt_of_mul_lt_mul_left h3
  have hv2_dTop : regValue dTop v2.basis = (D1 - P2) / 2 ^ h + P2 := by
    have hlo_v2 : regValue dTopLo v2.basis = regValue dTopLo v1b.basis :=
      regValue_congr dTopLo _ _ (fun w hw => hov2 w (hdTopLo_disj_dTopHi w hw))
    have htk_eq : regValue (tmp2.take h) v1.basis = regValue (tmp2.take h) s1a.basis :=
      regValue_congr _ _ _ (fun w hw => hv1_tmp2 w (List.mem_of_mem_take hw))
    have hdr_eq : regValue (tmp2.drop h) v1b.basis = regValue (tmp2.drop h) s1a.basis :=
      regValue_congr _ _ _ (fun w hw => hv1b_tmp2 w (List.mem_of_mem_drop hw))
    rw [htk_eq, hv1_dTopLo, hdTopLo_len, Nat.add_zero] at hvv1b
    have hpow2 : 2 ^ (2 * h - 2) = 2 ^ h * 2 ^ (h - 2) := by rw [← pow_add]; congr 1; clear * - hh; omega
    have hhi_lt : regValue (tmp2.drop h) s1a.basis + b2n (v1b.basis dHi0) < 2 ^ (h - 2) := by
      have htot : regValue dTopLo v1b.basis + 2 ^ h * (regValue (tmp2.drop h) s1a.basis + b2n (v1b.basis dHi0)) =
          (D1 - P2) / 2 ^ h + P2 := by linarith only [hvv1b, hP2_sp]
      have h3 : 2 ^ h * (regValue (tmp2.drop h) s1a.basis + b2n (v1b.basis dHi0)) < 2 ^ h * 2 ^ (h - 2) := by
        rw [← hpow2]; clear * - htot hstep2_no_ov; omega
      exact Nat.lt_of_mul_lt_mul_left h3
    rw [hdTop_sp, regValue_append, hdTopLo_len, hlo_v2, hvv2, hdr_eq, hdTopHi_len, Nat.mod_eq_of_lt hhi_lt]
    linarith only [hvv1b, hP2_sp]
  have hv2_out_dHi : ∀ w, w ∉ dMid ++ dTop → v2.basis w = s1a.basis w := fun w hw => by
    have hnm : w ∉ dMid := fun h => hw (by simp [h])
    have hnt : w ∉ dTop := fun h => hw (by simp [h])
    have hnlo : w ∉ dTopLo := fun h => hnt (by rw [hdTop_sp]; exact List.mem_append_left _ h)
    have hnhi : w ∉ dTopHi := fun h => hnt (by rw [hdTop_sp]; exact List.mem_append_right _ h)
    rw [hov2 w hnhi, hov1b w (by simp [hnlo, show w ≠ dHi0 from fun he => hnhi (he ▸ hdHi0_mem_dTopHi)]), hov1 w (by simp [hnm])]
  have hdMid_sub_dHi : ∀ w ∈ dMid ++ dTop, w ∈ dHi := fun w hw => by
    rcases List.mem_append.mp hw with h1 | h1
    · exact List.mem_of_mem_take h1
    · have hsub : dTop.Sublist dHi := by
        dsimp only [dTop, dHi]
        have : dst.drop (2 * h + 1) = (dst.drop (h + 1)).drop h := by rw [List.drop_drop, show h + 1 + h = 2 * h + 1 by clear * - hh; omega]
        rw [this]; exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
      exact hsub.subset h1
  have hconj2 := run_conjugate_cancel mk2 b2 cl2 s1 m2 hS2_cancel (by rw [hb2_split]; exact hpv2.trans (hpv1b.trans hpv1))
    (fun w hw => by
      rw [hb2_split]
      exact hv2_out_dHi w (fun hm => hdHi_disj_cl2 w (hdMid_sub_dHi w hm) (List.mem_toFinset.mp (hcl2_w hw))))
  dsimp only at hconj2
  rw [← hS2_eq] at hconj2
  set s1b := run b2 (m2b.take (measurementCount b2)) s1a
  have hs1b_eq : s1b = v2 := by rw [← hb2_split]; exact run_take b2 m2b s1a
  have hdst_ncl2 : ∀ w ∈ dst, w ∉ wires cl2 := fun w hw hcw =>
    hdisj_dst_xp w hw (by
      have hm := List.mem_toFinset.mp (hcl2_w hcw)
      simp only [List.mem_append] at hm
      rcases hm with (hx | ht) | hp
      · exact List.mem_append_left pool (List.mem_of_mem_drop hx)
      · exact List.mem_append_right xs (List.mem_of_mem_take ht)
      · exact List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hp)))
  have hs2_dst_eq : ∀ w ∈ dst, s2.basis w = v2.basis w := fun w hw => by
    rw [hconj2.2.2 w (hdst_ncl2 w hw), hs1b_eq]
  have hs2_out_dst : ∀ w, w ∉ dst → s2.basis w = s1.basis w := fun w hw => by
    by_cases hcw : w ∈ wires cl2
    · exact hconj2.2.1 w hcw
    · rw [hconj2.2.2 w hcw, hs1b_eq, hv2_out_dHi w (fun hm => hw (List.mem_of_mem_drop (hdMid_sub_dHi w hm)))]
      have hcan := hS2_cancel (m2.take (measurementCount mk2)) []
      have := congrArg (fun st => st.basis w) hcan; dsimp only at this
      rwa [run_preserves_outside cl2 [] s1a w hcw] at this
  have hs2_pool0 : AllZero pool s2.basis := fun w hw => by
    rw [hs2_out_dst w (fun hm => hdisj_pool_xd w hw (List.mem_append_right xs hm))]; exact hs1_pool0 w hw
  have hs2_xs : ∀ w ∈ xs, s2.basis w = s.basis w := fun w hw => by
    rw [hs2_out_dst w (fun hm => hdisj_dst_xp w hm (List.mem_append_left pool hw))]; exact hs1_xs w hw
  have hs2_dst_pre : ∀ w ∈ dst.take (h + 1), s2.basis w = s1.basis w := fun w hw => by
    have hwd : w ∈ dst := List.mem_of_mem_take hw
    have hnot : w ∉ dMid ++ dTop := fun hm => by
      have hnd_hi : (dst.take (h + 1) ++ dHi).Nodup := by rw [List.take_append_drop]; exact hnd_dst
      exact (List.nodup_append.mp hnd_hi).2.2 w hw w (hdMid_sub_dHi w hm) rfl
    rw [hs2_dst_eq w hwd, hv2_out_dHi w hnot, hs1a_dst w hwd]
  have hs2_take3 : AllZero (dst.take 3) s2.basis := fun w hw => by
    have hsub : (dst.take 3).Sublist (dst.take (h + 1)) := by
      have : dst.take 3 = (dst.take (h + 1)).take 3 := by rw [List.take_take, Nat.min_eq_left (by clear * - hh; omega)]
      rw [this]; exact List.take_sublist _ _
    rw [hs2_dst_pre w (hsub.subset hw)]; exact hs1_dst_take3 w hw
  have hs2_dLo3 : regValue dLo3 s2.basis = (P1 / 4) % 2 ^ (h - 2) := by
    rw [regValue_congr dLo3 s2.basis s1.basis (fun w hw => by
      have hsub : dLo3.Sublist (dst.take (h + 1)) := by
        have h1 : dst.take (h + 1) = dst.take 3 ++ dLo3 := by
          dsimp only [dLo3]; conv_lhs => rw [← List.take_append_drop 3 (dst.take (h + 1))]
          rw [List.take_take, Nat.min_eq_left (by clear * - hh; omega), List.drop_take, show h + 1 - 3 = h - 2 by clear * - hh; omega]
        rw [h1]; exact List.sublist_append_right _ _
      exact hs2_dst_pre w (hsub.subset hw))]
    exact hs1_dLo3
  have hdHi_sp : dHi = dMid.take h ++ (dTop ++ [dLast]) := by
    have hdlast_eq : dst.drop (4 * h - 1) = [dLast] := by
      have hl : (dst.drop (4 * h - 1)).length = 1 := by simp [hdst]; clear * - hh; omega
      cases h' : dst.drop (4 * h - 1) with
      | nil => rw [h'] at hl; simp at hl
      | cons x rs => cases rs with | cons _ _ => rw [h'] at hl; simp at hl | nil => simp [dLast, h']
    dsimp only [dHi, dMid, dTop]
    conv_lhs => rw [← List.take_append_drop h (dst.drop (h + 1))]
    rw [List.take_take, Nat.min_eq_left (by clear * - hh; omega), List.drop_drop, show h + 1 + h = 2 * h + 1 by clear * - hh; omega]
    congr 1
    conv_lhs => rw [← List.take_append_drop (2 * h - 2) (dst.drop (2 * h + 1))]
    rw [List.drop_drop, show 2 * h + 1 + (2 * h - 2) = 4 * h - 1 by clear * - hh; omega, hdlast_eq]
  have hs2_dLast : s2.basis dLast = false := by
    have hnot : dLast ∉ dMid ++ dTop := by
      have hnd_hi : (dMid.take h ++ (dTop ++ [dLast])).Nodup := hdHi_sp ▸ (List.drop_sublist _ _).nodup hnd_dst
      have hnt : dLast ∉ dTop := fun hm =>
        (List.nodup_append.mp (List.nodup_append.mp hnd_hi).2.1).2.2 dLast hm dLast (List.mem_singleton_self _) rfl
      have hnm : dLast ∉ dMid := by
        have hmem3 : dLast ∈ dst.drop (3 * h + 1) := by
          have := headD_drop_mem (dst.drop (3 * h + 1)) (h - 2) (by simp [hdst]; clear * - hh; omega)
          rwa [List.drop_drop, show 3 * h + 1 + (h - 2) = 4 * h - 1 by clear * - hh; omega] at this
        exact hdrop3h1_ndMid dLast hmem3
      simp [hnm, hnt]
    rw [hs2_dst_eq dLast (headD_drop_mem dst (4 * h - 1) (by clear * - hh hdst; omega)), hv2_out_dHi dLast hnot,
        hs1a_dst dLast (headD_drop_mem dst (4 * h - 1) (by clear * - hh hdst; omega))]
    have hmem3 : dLast ∈ dst.drop (3 * h + 1) := by
      have := headD_drop_mem (dst.drop (3 * h + 1)) (h - 2) (by simp [hdst]; clear * - hh; omega)
      rwa [List.drop_drop, show 3 * h + 1 + (h - 2) = 4 * h - 1 by clear * - hh; omega] at this
    exact hs1_dst_drop3h1 dLast hmem3
  set W3 := regValue dHi s2.basis
  have hs2_W3 : W3 + P2 = D1 + 2 ^ h * P2 := by
    have hv2_lo : regValue (dMid.take h) s2.basis = (D1 - P2) % 2 ^ h := by
      have hcg : regValue (dMid.take h) s2.basis = regValue (dMid.take h) v1.basis :=
        regValue_congr _ _ _ (fun w hw => by
          have hwd : w ∈ dst := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take hw))
          have hnt : w ∉ dTop := by
            have hnd_hi : (dMid.take h ++ (dTop ++ [dLast])).Nodup := hdHi_sp ▸ (List.drop_sublist _ _).nodup hnd_dst
            exact fun hm => (List.nodup_append.mp hnd_hi).2.2 w hw w (List.mem_append_left _ hm) rfl
          have hnlo : w ∉ dTopLo := fun h => hnt (by rw [hdTop_sp]; exact List.mem_append_left _ h)
          have hnhi : w ∉ dTopHi := fun h => hnt (by rw [hdTop_sp]; exact List.mem_append_right _ h)
          rw [hs2_dst_eq w hwd, hov2 w hnhi, hov1b w (by simp [hnlo, show w ≠ dHi0 from fun he => hnhi (he ▸ hdHi0_mem_dTopHi)])])
      rw [hcg]
      have hsp : regValue dMid v1.basis = regValue (dMid.take h) v1.basis + 2 ^ h * regValue (dMid.drop h) v1.basis := by
        conv_lhs => rw [← List.take_append_drop h dMid, regValue_append]
        rw [show (dMid.take h).length = h by simp [hdMid_len]; clear * - hh; omega]
      have hlt : regValue (dMid.take h) v1.basis < 2 ^ h := by
        have := regValue_lt (dMid.take h) v1.basis; rwa [show (dMid.take h).length = h by simp [hdMid_len]; clear * - hh; omega] at this
      rw [← hv1_dMid, hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hv2_top : regValue dTop s2.basis = (D1 - P2) / 2 ^ h + P2 := by
      rw [regValue_congr dTop s2.basis v2.basis (fun w hw => hs2_dst_eq w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))]
      exact hv2_dTop
    have hW3_eq : W3 = (D1 - P2) % 2 ^ h + 2 ^ h * ((D1 - P2) / 2 ^ h + P2) := by
      dsimp only [W3]
      rw [hdHi_sp, regValue_append, regValue_append, regValue_cons, regValue_nil, hs2_dLast,
          show (dMid.take h).length = h by simp [hdMid_len]; clear * - hh; omega, hv2_lo, hv2_top]
      simp [b2n]
    have hdm := Nat.div_add_mod (D1 - P2) (2 ^ h)
    rw [hW3_eq, Nat.mul_add]; clear * - hdm hP2_le_D1; omega
  -- === STEP 4 (unchanged from v4!) ===
  set a0w := a.headD 0
  set a1w := (a.drop 1).headD 0
  set a2w := (a.drop 2).headD 0
  set d0w := dst.headD 0
  set d1w := (dst.drop 1).headD 0
  set d2w := (dst.drop 2).headD 0
  set c1 := pool.take h
  set c2 := (pool.drop h).take h
  set wc3 := (pool.drop (2 * h)).headD 0
  set cs4 := (pool.drop (2 * h + 1)).take (4 * h - 4)
  set src := a.drop 3 ++ c1 ++ c2 ++ b
  have ha_eq3 : a = a0w :: a1w :: a2w :: a.drop 3 := by
    cases h1 : a with
    | nil => rw [h1] at ha_len; simp at ha_len; clear * - hh ha_len; omega
    | cons x0 rs0 =>
      cases rs0 with
      | nil => rw [h1] at ha_len; simp at ha_len; clear * - hh ha_len; omega
      | cons x1 rs1 =>
        cases rs1 with
        | nil => rw [h1] at ha_len; simp at ha_len; clear * - hh ha_len; omega
        | cons x2 rs2 => simp [a0w, a1w, a2w, h1]
  have hd_eq3 : dst = d0w :: d1w :: d2w :: dst.drop 3 := by
    cases h1 : dst with
    | nil => rw [h1] at hdst; simp at hdst; clear * - hh hdst; omega
    | cons y0 rs0 =>
      cases rs0 with
      | nil => rw [h1] at hdst; simp at hdst; clear * - hh hdst; omega
      | cons y1 rs1 =>
        cases rs1 with
        | nil => rw [h1] at hdst; simp at hdst; clear * - hh hdst; omega
        | cons y2 rs2 => simp [d0w, d1w, d2w, h1]
  have hd_take3_eq : dst.take 3 = [d0w, d1w, d2w] := by rw [hd_eq3]; rfl
  have hc1_len : c1.length = h := by simp [c1]; clear * - hh hp_s4; omega
  have hc2_len : c2.length = h := by simp [c2]; clear * - hh hp_s4; omega
  have hcs4_len : cs4.length = 4 * h - 4 := by simp [cs4]; clear * - hh hp_s4; omega
  have hd3_len : (dst.drop 3).length = 4 * h - 3 := by simp [hdst]
  have hsrc_len : src.length = 4 * h - 3 := by simp [src, ha_len, hb_len, hc1_len, hc2_len]; clear * - hh; omega
  have h4a_unp := h4a
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4a_unp
  obtain ⟨⟨ha01, ha02, ha0d0, ha0d2, ha0w⟩, ⟨ha12, ha1d0, ha1d2, ha1w⟩, ⟨ha2d0, ha2d2, ha2w⟩, ⟨hd0d2, hd0w⟩, hd2w, _⟩ := h4a_unp
  have ha0_in : a0w ∈ a := by rw [ha_eq3]; simp
  have ha1_in : a1w ∈ a := by rw [ha_eq3]; simp
  have ha2_in : a2w ∈ a := by rw [ha_eq3]; simp
  have hd0_in : d0w ∈ dst := by rw [hd_eq3]; simp
  have hd1_in : d1w ∈ dst := by rw [hd_eq3]; simp
  have hd2_in : d2w ∈ dst := by rw [hd_eq3]; simp
  have hwc_in : wc3 ∈ pool := headD_drop_mem pool (2 * h) (by clear * - hh hp_s4; omega)
  have hd0_zero : s2.basis d0w = false := hs2_take3 d0w (by rw [hd_take3_eq]; simp)
  have hd1_zero : s2.basis d1w = false := hs2_take3 d1w (by rw [hd_take3_eq]; simp)
  have hd2_zero : s2.basis d2w = false := hs2_take3 d2w (by rw [hd_take3_eq]; simp)
  have hwc_zero : s2.basis wc3 = false := hs2_pool0 wc3 hwc_in
  have hm_pre4 : measurementCount [.CX a0w d0w, .X a0w, .CCX a0w a1w d2w, .X a0w, .CCX a1w a2w wc3, .X wc3] = 0 := rfl
  have hm_c1 : measurementCount (copyReg a c1) = 0 := by
    have hc := copyReg_counts a c1 (ha_len.trans hc1_len.symm); simp [progCounts] at hc; exact hc.2.1
  have hm_c2 : measurementCount (copyReg a c2) = 0 := by
    have hc := copyReg_counts a c2 (ha_len.trans hc2_len.symm); simp [progCounts] at hc; exact hc.2.1
  have hm_nt : measurementCount (notReg (a.drop 3)) = 0 := by
    have hc := notReg_counts (a.drop 3); simp [progCounts] at hc; exact hc.2.1
  set pre4 : Program := [.CX a0w d0w, .X a0w, .CCX a0w a1w d2w, .X a0w, .CCX a1w a2w wc3, .X wc3]
  set pAdd4 : Program := addGidney src (dst.drop 3) cs4 (some wc3) none
  set post4 : Program := [.X wc3, .measureX wc3 [] [.CZ a1w a2w], .X dLast]
  have hs4_split : s4 =
      run post4 (m4.drop (measurementCount pAdd4))
        (run (copyReg a c1) []
          (run (copyReg a c2) []
            (run (notReg (a.drop 3)) []
              (run pAdd4 (m4.take (measurementCount pAdd4))
                (run (notReg (a.drop 3)) []
                  (run (copyReg a c2) []
                    (run (copyReg a c1) []
                      (run pre4 [] s2)))))))) := by
    have hp4 : pS4 = pre4 ++ (copyReg a c1 ++ (copyReg a c2 ++ (notReg (a.drop 3) ++
        (pAdd4 ++ (notReg (a.drop 3) ++ (copyReg a c2 ++ (copyReg a c1 ++ post4))))))) := by
      dsimp only [pS4, k2Step4Make, pre4, pAdd4, post4, a0w, a1w, a2w, d0w, d2w, dLast, c1, c2, wc3, cs4, src]
      simp only [List.append_assoc]
    dsimp only [s4]
    rw [hp4, run_append, hm_pre4, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_nt, List.take_zero, List.drop_zero,
        run_append,
        run_append, hm_nt, List.take_zero, List.drop_zero,
        run_append, hm_c2, List.take_zero, List.drop_zero,
        run_append, hm_c1, List.take_zero, List.drop_zero]
  set w1 := run pre4 [] s2
  set w2 := run (copyReg a c1) [] w1
  set w3 := run (copyReg a c2) [] w2
  set w4 := run (notReg (a.drop 3)) [] w3
  set w5 := run pAdd4 (m4.take (measurementCount pAdd4)) w4
  set w6 := run (notReg (a.drop 3)) [] w5
  set w7 := run (copyReg a c2) [] w6
  set w8 := run (copyReg a c1) [] w7
  have hw1_ph : w1.phase = s2.phase := rfl
  have hw1_out : ∀ w, w ≠ d0w → w ≠ d2w → w ≠ wc3 → w1.basis w = s2.basis w := fun w h0 h2 hw => by
    by_cases ha0' : w = a0w
    · subst ha0'
      simp [w1, pre4, run, writeBit_ne _ h0, writeBit_ne _ h2, writeBit_ne _ hw, writeBit_self]
    · simp [w1, pre4, run, writeBit_ne _ h0, writeBit_ne _ h2, writeBit_ne _ hw, writeBit_ne _ ha0']
  have hw1_d0 : w1.basis d0w = s.basis a0w := by
    simp [w1, pre4, run, writeBit_ne _ hd0w, writeBit_ne _ hd0d2, writeBit_ne _ (Ne.symm ha0d0), writeBit_self,
      hd0_zero, hs2_xs a0w (List.mem_of_mem_take ha0_in)]
  have hw1_d2 : w1.basis d2w = (!s.basis a0w && s.basis a1w) := by
    simp [w1, pre4, run, writeBit_ne _ hd2w, writeBit_ne _ (Ne.symm ha0d2), writeBit_ne _ (Ne.symm ha01),
      writeBit_ne _ ha1d0, writeBit_ne _ (Ne.symm hd0d2), writeBit_ne _ ha0d0, writeBit_self,
      hd2_zero, hs2_xs a0w (List.mem_of_mem_take ha0_in), hs2_xs a1w (List.mem_of_mem_take ha1_in)]
  have hw1_wc3 : w1.basis wc3 = !(s.basis a1w && s.basis a2w) := by
    simp [w1, pre4, run, writeBit_self, writeBit_ne _ ha1w, writeBit_ne _ ha2w,
      writeBit_ne _ (Ne.symm ha01), writeBit_ne _ (Ne.symm ha02), writeBit_ne _ ha1d2, writeBit_ne _ ha2d2,
      writeBit_ne _ ha1d0, writeBit_ne _ ha2d0, writeBit_ne _ (Ne.symm hd2w), writeBit_ne _ (Ne.symm hd0w),
      writeBit_ne _ (Ne.symm ha0w), hwc_zero,
      hs2_xs a1w (List.mem_of_mem_take ha1_in), hs2_xs a2w (List.mem_of_mem_take ha2_in)]
  -- Track w2..w8
  obtain ⟨hpw2, _, how2⟩ := copyReg_spec a c1 (ha_len.trans hc1_len.symm) h4b w1 []
  obtain ⟨hpw3, _, how3⟩ := copyReg_spec a c2 (ha_len.trans hc2_len.symm) h4c w2 []
  obtain ⟨hpw4, hmw4, how4⟩ := notReg_spec (a.drop 3) h4d w3 []
  have hpool_disj_c1c2 : ∀ w ∈ c1, w ∉ c2 := fun w h1 h2 => by
    have hnd_p : (c1 ++ c2 ++ pool.drop (2 * h)).Nodup := by
      have : c1 ++ c2 ++ pool.drop (2 * h) = pool := by
        dsimp only [c1, c2]; rw [List.append_assoc, Nat.two_mul h, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      rw [this]; exact (List.sublist_append_right (xs ++ dst) pool).nodup hnd
    exact (List.nodup_append.mp (List.nodup_append.mp hnd_p).1).2.2 w h1 w h2 rfl
  have hwc_not_c1c2 : wc3 ∉ c1 ∧ wc3 ∉ c2 := by
    have hnd_p : (c1 ++ c2 ++ pool.drop (2 * h)).Nodup := by
      have : c1 ++ c2 ++ pool.drop (2 * h) = pool := by
        dsimp only [c1, c2]; rw [List.append_assoc, Nat.two_mul h, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      rw [this]; exact (List.sublist_append_right (xs ++ dst) pool).nodup hnd
    have hmem : wc3 ∈ pool.drop (2 * h) := by simpa [wc3] using headD_drop_mem (pool.drop (2 * h)) 0 (by simp; clear * - hh hp_s4; omega)
    exact ⟨fun h => (List.nodup_append.mp hnd_p).2.2 wc3 (List.mem_append_left c2 h) wc3 hmem rfl,
           fun h => (List.nodup_append.mp hnd_p).2.2 wc3 (List.mem_append_right c1 h) wc3 hmem rfl⟩
  have hcs4_disj_c1c2w : ∀ w ∈ cs4, w ∉ c1 ∧ w ∉ c2 ∧ w ≠ wc3 := fun w hw => by
    have hsub : (c1 ++ c2 ++ [wc3] ++ cs4).Sublist pool := by
      have h1 : pool = c1 ++ (c2 ++ pool.drop (2 * h)) := by
        dsimp only [c1, c2]; rw [Nat.two_mul h, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      conv_rhs => rw [h1]
      simp only [List.append_assoc]
      refine (List.Sublist.refl c1).append ((List.Sublist.refl c2).append ?_)
      have h2 := headD_sublist (pool.drop (2 * h)) (by simp; clear * - hh hp_s4; omega)
      have h3 : (pool.drop (2 * h)).drop 1 = pool.drop (2 * h + 1) := by rw [List.drop_drop]
      rw [h3] at h2
      exact ((List.Sublist.refl [wc3]).append (List.take_sublist _ _)).trans h2
    have hnd4 := hsub.nodup ((List.sublist_append_right (xs ++ dst) pool).nodup hnd)
    refine ⟨fun h => (List.nodup_append.mp hnd4).2.2 w (by simp [h]) w hw rfl,
            fun h => (List.nodup_append.mp hnd4).2.2 w (by simp [h]) w hw rfl,
            fun h => (List.nodup_append.mp hnd4).2.2 w (by simp [h]) w hw rfl⟩
  have hw4_cs40 : AllZero cs4 w4.basis := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := hcs4_disj_c1c2w w hw
    have hwp : w ∈ pool := List.mem_of_mem_drop (List.mem_of_mem_take hw)
    have hna : w ∉ a.drop 3 := fun hm => hdisj_pool_xd w hwp (List.mem_append_left dst (List.mem_of_mem_take (List.mem_of_mem_drop hm)))
    have hnd0 : w ≠ d0w := fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd0_in))
    have hnd2 : w ≠ d2w := fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd2_in))
    rw [how4 w hna, how3 w h2, how2 w h1, hw1_out w hnd0 hnd2 h3, hs2_pool0 w hwp]
  obtain ⟨hpw5, hvw5, how5⟩ := addGidney_spec src (dst.drop 3) cs4 (some wc3) none (by simpa using h4e)
    (by intro e; rw [e] at hd3_len; simp at hd3_len; clear * - hh hd3_len; omega) (by rw [hsrc_len, hd3_len])
    (by rw [hd3_len, hcs4_len]; clear * - hh; omega) w4 _ hw4_cs40 (fun _ h => nomatch h)
  obtain ⟨hpw6, hmw6, how6⟩ := notReg_spec (a.drop 3) h4d w5 []
  obtain ⟨hpw7, _, how7⟩ := copyReg_spec a c2 (ha_len.trans hc2_len.symm) h4c w6 []
  obtain ⟨hpw8, _, how8⟩ := copyReg_spec a c1 (ha_len.trans hc1_len.symm) h4b w7 []
  have ha_not_pool : ∀ w ∈ a, w ∉ pool := fun w hw hp => hdisj_pool_xd w hp (List.mem_append_left dst (List.mem_of_mem_take hw))
  have hw1_c10 : AllZero c1 w1.basis := fun w hw => by
    have hwp : w ∈ pool := List.mem_of_mem_take hw
    rw [hw1_out w (fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd0_in)))
                  (fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd2_in)))
                  (fun he => hwc_not_c1c2.1 (he ▸ hw)), hs2_pool0 w hwp]
  have hw2_c20 : AllZero c2 w2.basis := fun w hw => by
    have hwp : w ∈ pool := List.mem_of_mem_drop (List.mem_of_mem_take hw)
    rw [how2 w (fun hm => hpool_disj_c1c2 w hm hw),
        hw1_out w (fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd0_in)))
                  (fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd2_in)))
                  (fun he => hwc_not_c1c2.2 (he ▸ hw)), hs2_pool0 w hwp]
  have hw1_a_eq : ∀ w ∈ a, w1.basis w = s.basis w := fun w hw => by
    rw [hw1_out w (fun he => hdisj_dst_xp d0w hd0_in (by rw [← he]; exact List.mem_append_left pool (List.mem_of_mem_take hw)))
                  (fun he => hdisj_dst_xp d2w hd2_in (by rw [← he]; exact List.mem_append_left pool (List.mem_of_mem_take hw)))
                  (fun he => ha_not_pool w hw (he ▸ hwc_in)),
        hs2_xs w (List.mem_of_mem_take hw)]
  have hw2_c1 : regValue c1 w2.basis = regValue a s.basis := by
    rw [copyReg_allZero_regValue a c1 (ha_len.trans hc1_len.symm) h4b w1 [] hw1_c10]
    exact regValue_congr a _ _ hw1_a_eq
  have hw3_c2 : regValue c2 w3.basis = regValue a s.basis := by
    rw [copyReg_allZero_regValue a c2 (ha_len.trans hc2_len.symm) h4c w2 [] hw2_c20]
    exact regValue_congr a _ _ (fun w hw => by rw [how2 w (fun hm => ha_not_pool w hw (List.mem_of_mem_take hm)), hw1_a_eq w hw])
  have hw4_wc3 : w4.basis wc3 = !(s.basis a1w && s.basis a2w) := by
    rw [how4 wc3 (fun hm => ha_not_pool wc3 (List.mem_of_mem_drop hm) hwc_in),
        how3 wc3 hwc_not_c1c2.2, how2 wc3 hwc_not_c1c2.1, hw1_wc3]
  have hw8_wc3 : w8.basis wc3 = !(s.basis a1w && s.basis a2w) := by
    rw [how8 wc3 hwc_not_c1c2.1, how7 wc3 hwc_not_c1c2.2,
        how6 wc3 (fun hm => ha_not_pool wc3 (List.mem_of_mem_drop hm) hwc_in),
        how5 wc3 (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_pool_xd wc3 hwc_in (List.mem_append_right xs (List.mem_of_mem_drop hm))),
        hw4_wc3]
  have hw8_a_eq : ∀ w ∈ a, w8.basis w = s.basis w := fun w hw => by
    rw [how8 w (fun hm => ha_not_pool w hw (List.mem_of_mem_take hm)),
        how7 w (fun hm => ha_not_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
    by_cases h3 : w ∈ a.drop 3
    · rw [hmw6 w h3, how5 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp w (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take hw))),
          hmw4 w h3, Bool.not_not, how3 w (fun hm => ha_not_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
          how2 w (fun hm => ha_not_pool w hw (List.mem_of_mem_take hm)), hw1_a_eq w hw]
    · rw [how6 w h3, how5 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp w (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take hw))),
          how4 w h3, how3 w (fun hm => ha_not_pool w hw (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
          how2 w (fun hm => ha_not_pool w hw (List.mem_of_mem_take hm)), hw1_a_eq w hw]
  have hw7_c2_zero : AllZero c2 w7.basis := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hi_a : i < a.length := by rw [ha_len, ← hc2_len]; exact hi
    have hcp7 := (copyReg_spec a c2 (ha_len.trans hc2_len.symm) h4c w6 []).2.1 i hi_a
    have hcp3 := (copyReg_spec a c2 (ha_len.trans hc2_len.symm) h4c w2 []).2.1 i hi_a
    have hw6_c2 : w6.basis (c2[i]'hi) = w3.basis (c2[i]'hi) := by
      have hwp : c2[i]'hi ∈ pool := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hi))
      rw [how6 _ (fun hm => ha_not_pool _ (List.mem_of_mem_drop hm) hwp),
          how5 _ (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_pool_xd _ hwp (List.mem_append_right xs (List.mem_of_mem_drop hm))),
          how4 _ (fun hm => ha_not_pool _ (List.mem_of_mem_drop hm) hwp)]
    have hw6_ai : w6.basis (a[i]'hi_a) = w2.basis (a[i]'hi_a) := by
      have hwa : a[i]'hi_a ∈ a := List.getElem_mem _
      have hnc2 : a[i]'hi_a ∉ c2 := fun hm => ha_not_pool _ hwa (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      by_cases h3 : a[i]'hi_a ∈ a.drop 3
      · rw [hmw6 _ h3, how5 _ (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp _ (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take hwa))),
            hmw4 _ h3, Bool.not_not, how3 _ hnc2]
      · rw [how6 _ h3, how5 _ (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp _ (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take hwa))),
            how4 _ h3, how3 _ hnc2]
    rw [hcp7, hw6_c2, hw6_ai, hcp3, hw2_c20 _ (List.getElem_mem hi)]; simp
  have hw8_c1_zero : AllZero c1 w8.basis := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hi_a : i < a.length := by rw [ha_len, ← hc1_len]; exact hi
    have hcp8 := (copyReg_spec a c1 (ha_len.trans hc1_len.symm) h4b w7 []).2.1 i hi_a
    have hcp2 := (copyReg_spec a c1 (ha_len.trans hc1_len.symm) h4b w1 []).2.1 i hi_a
    have hwp : c1[i]'hi ∈ pool := List.mem_of_mem_take (List.getElem_mem hi)
    have hnc2 : c1[i]'hi ∉ c2 := hpool_disj_c1c2 _ (List.getElem_mem hi)
    have hw7_c1 : w7.basis (c1[i]'hi) = w2.basis (c1[i]'hi) := by
      rw [how7 _ hnc2, how6 _ (fun hm => ha_not_pool _ (List.mem_of_mem_drop hm) hwp),
          how5 _ (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_pool_xd _ hwp (List.mem_append_right xs (List.mem_of_mem_drop hm))),
          how4 _ (fun hm => ha_not_pool _ (List.mem_of_mem_drop hm) hwp), how3 _ hnc2]
    have hw7_ai : w7.basis (a[i]'hi_a) = w1.basis (a[i]'hi_a) := by
      have hwa : a[i]'hi_a ∈ a := List.getElem_mem _
      have hnc1' : a[i]'hi_a ∉ c1 := fun hm => ha_not_pool _ hwa (List.mem_of_mem_take hm)
      have hnc2' : a[i]'hi_a ∉ c2 := fun hm => ha_not_pool _ hwa (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      rw [how7 _ hnc2']
      by_cases h3 : a[i]'hi_a ∈ a.drop 3
      · rw [hmw6 _ h3, how5 _ (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp _ (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take hwa))),
            hmw4 _ h3, Bool.not_not, how3 _ hnc2', how2 _ hnc1']
      · rw [how6 _ h3, how5 _ (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp _ (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take hwa))),
            how4 _ h3, how3 _ hnc2', how2 _ hnc1']
    rw [hcp8, hw7_c1, hw7_ai, hcp2, hw1_c10 _ (List.getElem_mem hi)]; simp
  have hw8_dst : ∀ w ∈ dst, w8.basis w = w5.basis w := fun w hw => by
    rw [how8 w (fun hm => hdisj_dst_xp w hw (List.mem_append_right xs (List.mem_of_mem_take hm))),
        how7 w (fun hm => hdisj_dst_xp w hw (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm)))),
        how6 w (fun hm => hdisj_dst_xp w hw (List.mem_append_left pool (List.mem_of_mem_take (List.mem_of_mem_drop hm))))]
  -- Evaluate `post4 = [.X wc3, .measureX wc3 [] [.CZ a1w a2w], .X dLast]` on `w8`!
  have hs4_eq_post : s4 = { phase := w8.phase, basis := writeBit (writeBit w8.basis wc3 false) dLast (!w8.basis dLast) } := by
    rw [hs4_split]
    change run ([.X wc3] ++ [.measureX wc3 [] [.CZ a1w a2w]] ++ [.X dLast]) (m4.drop (measurementCount pAdd4)) w8 = _
    have hmx1 : measurementCount [.X wc3] = 0 := rfl
    rw [run_append, run_append, hmx1, List.take_zero, List.drop_zero]
    set w9 := run [.X wc3] [] w8
    have hw9_wc3 : w9.basis wc3 = (w9.basis a1w && w9.basis a2w) := by
      simp only [w9, run, writeBit_self, writeBit_ne _ ha1w, writeBit_ne _ ha2w, hw8_wc3,
        hw8_a_eq a1w ha1_in, hw8_a_eq a2w ha2_in, Bool.not_not]
    rw [run_measureX_cz a1w a2w wc3 ha1w ha2w w9 _ hw9_wc3]
    have hwc_ne_dlast : wc3 ≠ dLast := fun he =>
      hdisj_pool_xd wc3 hwc_in (List.mem_append_right xs (he ▸ headD_drop_mem dst (4 * h - 1) (by clear * - hh hdst; omega)))
    apply OptSquareCore.state_ext
    · rfl
    · intro w
      simp only [run, w9, writeBit_ne _ hwc_ne_dlast.symm]
      by_cases hwl : w = dLast
      · subst hwl; simp [writeBit_self, writeBit_ne _ hwc_ne_dlast.symm]
      · simp only [writeBit_ne _ hwl]
        by_cases hww : w = wc3
        · subst hww; simp [writeBit_self]
        · simp [writeBit_ne _ hww]
  -- Phase and outside-dst preservation
  have hs4_phase : s4.phase = s.phase := by
    rw [hs4_eq_post]; dsimp only
    exact hpw8.trans (hpw7.trans (hpw6.trans (hpw5.trans (hpw4.trans (hpw3.trans (hpw2.trans
      (hw1_ph.trans (hconj2.1.trans (hconj1.1.trans hp3)))))))))
  have hs4_out_dst : ∀ w, w ∉ dst → s4.basis w = s.basis w := fun w hw => by
    rw [hs4_eq_post]; dsimp only
    have hnl : w ≠ dLast := fun he => hw (he ▸ headD_drop_mem dst (4 * h - 1) (by clear * - hh hdst; omega))
    rw [writeBit_ne _ hnl]
    by_cases hww : w = wc3
    · subst hww; rw [writeBit_self]; exact (hpool0 wc3 hwc_in).symm
    · rw [writeBit_ne _ hww]
      by_cases h1 : w ∈ c1
      · rw [hw8_c1_zero w h1]; exact (hpool0 w (List.mem_of_mem_take h1)).symm
      · rw [how8 w h1]
        by_cases h2 : w ∈ c2
        · rw [hw7_c2_zero w h2]; exact (hpool0 w (List.mem_of_mem_drop (List.mem_of_mem_take h2))).symm
        · rw [how7 w h2]
          by_cases ha_m : w ∈ a
          · have : w8.basis w = s.basis w := hw8_a_eq w ha_m
            rwa [how8 w h1, how7 w h2] at this
          · rw [how6 w (fun hm => ha_m (List.mem_of_mem_drop hm)),
                how5 w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hw (List.mem_of_mem_drop hm)),
                how4 w (fun hm => ha_m (List.mem_of_mem_drop hm)),
                how3 w h2, how2 w h1,
                hw1_out w (fun he => hw (he ▸ hd0_in)) (fun he => hw (he ▸ hd2_in)) hww,
                hs2_out_dst w hw, hs1_out_dst w hw,
                hout3 w (fun hm => hw (List.mem_of_mem_drop (List.mem_of_mem_take hm)))]
  -- Final `regValue dst s4.basis = (regValue xs s.basis)^2`!
  have hs4_val : regValue dst s4.basis = regValue xs s.basis * regValue xs s.basis := by
    have hd_drop3_disj_take3 : ∀ w ∈ dst.drop 3, w ≠ d0w ∧ w ≠ d1w ∧ w ≠ d2w := fun w hw => by
      have hnd3 : (d0w :: d1w :: d2w :: dst.drop 3).Nodup := hd_eq3 ▸ hnd_dst
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd3
      exact ⟨fun he => hnd3.1.2.2 (he ▸ hw), fun he => hnd3.2.1.2 (he ▸ hw), fun he => hnd3.2.2.1 (he ▸ hw)⟩
    have hwc_ndst : ∀ w ∈ dst, w ≠ wc3 := fun w hw he => hdisj_pool_xd wc3 hwc_in (List.mem_append_right xs (he ▸ hw))
    have hdLast_in3 : dLast ∈ dst.drop 3 := by
      have := headD_drop_mem (dst.drop 3) (4 * h - 4) (by simp [hdst]; clear * - hh; omega)
      rwa [List.drop_drop, show 3 + (4 * h - 4) = 4 * h - 1 by clear * - hh; omega] at this
    have hs4_d0 : s4.basis d0w = s.basis a0w := by
      rw [hs4_eq_post]; dsimp only
      rw [writeBit_ne _ (hd_drop3_disj_take3 dLast hdLast_in3).1.symm, writeBit_ne _ (hwc_ndst d0w hd0_in),
          hw8_dst d0w hd0_in,
          how5 d0w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => (hd_drop3_disj_take3 d0w hm).1 rfl),
          how4 d0w (fun hm => hdisj_dst_xp d0w hd0_in (List.mem_append_left pool (List.mem_of_mem_take (List.mem_of_mem_drop hm)))),
          how3 d0w (fun hm => hdisj_dst_xp d0w hd0_in (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm)))),
          how2 d0w (fun hm => hdisj_dst_xp d0w hd0_in (List.mem_append_right xs (List.mem_of_mem_take hm))),
          hw1_d0]
    have hs4_d1 : s4.basis d1w = false := by
      rw [hs4_eq_post]; dsimp only
      rw [writeBit_ne _ (hd_drop3_disj_take3 dLast hdLast_in3).2.1.symm, writeBit_ne _ (hwc_ndst d1w hd1_in),
          hw8_dst d1w hd1_in,
          how5 d1w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => (hd_drop3_disj_take3 d1w hm).2.1 rfl),
          how4 d1w (fun hm => hdisj_dst_xp d1w hd1_in (List.mem_append_left pool (List.mem_of_mem_take (List.mem_of_mem_drop hm)))),
          how3 d1w (fun hm => hdisj_dst_xp d1w hd1_in (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm)))),
          how2 d1w (fun hm => hdisj_dst_xp d1w hd1_in (List.mem_append_right xs (List.mem_of_mem_take hm))),
          hw1_out d1w (by have hnd3 : (d0w :: d1w :: d2w :: dst.drop 3).Nodup := hd_eq3 ▸ hnd_dst; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd3; exact Ne.symm hnd3.1.1)
                      (by have hnd3 : (d0w :: d1w :: d2w :: dst.drop 3).Nodup := hd_eq3 ▸ hnd_dst; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd3; exact hnd3.2.1.1)
                      (hwc_ndst d1w hd1_in),
          hd1_zero]
    have hs4_d2 : s4.basis d2w = (!s.basis a0w && s.basis a1w) := by
      rw [hs4_eq_post]; dsimp only
      rw [writeBit_ne _ (hd_drop3_disj_take3 dLast hdLast_in3).2.2.symm, writeBit_ne _ (hwc_ndst d2w hd2_in),
          hw8_dst d2w hd2_in,
          how5 d2w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => (hd_drop3_disj_take3 d2w hm).2.2 rfl),
          how4 d2w (fun hm => hdisj_dst_xp d2w hd2_in (List.mem_append_left pool (List.mem_of_mem_take (List.mem_of_mem_drop hm)))),
          how3 d2w (fun hm => hdisj_dst_xp d2w hd2_in (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm)))),
          how2 d2w (fun hm => hdisj_dst_xp d2w hd2_in (List.mem_append_right xs (List.mem_of_mem_take hm))),
          hw1_d2]
    have hd3_sp : dst.drop 3 = (dst.drop 3).dropLast ++ [dLast] := by
      have hsp := (List.take_append_drop (4 * h - 4) (dst.drop 3)).symm
      have hd_drop : (dst.drop 3).drop (4 * h - 4) = [dLast] := by
        rw [List.drop_drop, show 3 + (4 * h - 4) = 4 * h - 1 by clear * - hh; omega]
        have hl : (dst.drop (4 * h - 1)).length = 1 := by simp [hdst]; clear * - hh; omega
        cases h' : dst.drop (4 * h - 1) with
        | nil => rw [h'] at hl; simp at hl
        | cons x rs => cases rs with | cons _ _ => rw [h'] at hl; simp at hl | nil => simp [dLast, h']
      rw [List.dropLast_eq_take, hd3_len, show 4 * h - 3 - 1 = 4 * h - 4 by clear * - hh; omega, ← hd_drop]; exact hsp
    have hs4_d3 : regValue (dst.drop 3) s4.basis =
        (regValue (dst.drop 3) w5.basis + 2 ^ (4 * h - 4)) % 2 ^ (4 * h - 3) := by
      have hdl_len : (dst.drop 3).dropLast.length = 4 * h - 4 := by rw [List.length_dropLast, hd3_len]; clear * - hh; omega
      have hlast_ndl : dLast ∉ (dst.drop 3).dropLast := by
        have hnd3 : ((dst.drop 3).dropLast ++ [dLast]).Nodup := hd3_sp ▸ (List.drop_sublist 3 dst).nodup hnd_dst
        exact fun hm => (List.nodup_append.mp hnd3).2.2 dLast hm dLast (List.mem_singleton_self _) rfl
      have hlo_eq : regValue (dst.drop 3).dropLast s4.basis = regValue (dst.drop 3).dropLast w5.basis :=
        regValue_congr _ _ _ (fun w hw => by
          have hwd : w ∈ dst := List.mem_of_mem_drop (List.dropLast_subset _ hw)
          rw [hs4_eq_post]; dsimp only
          have hne : w ≠ dLast := fun he => hlast_ndl (he ▸ hw)
          rw [writeBit_ne _ hne, writeBit_ne _ (hwc_ndst w hwd), hw8_dst w hwd])
      have htop_eq : s4.basis dLast = !w5.basis dLast := by
        rw [hs4_eq_post]; dsimp only
        rw [writeBit_self, hw8_dst dLast (List.mem_of_mem_drop hdLast_in3)]
      conv_lhs => rw [hd3_sp, regValue_append, regValue_cons, regValue_nil, hdl_len, hlo_eq, htop_eq]
      conv_rhs => rw [hd3_sp, regValue_append, regValue_cons, regValue_nil, hdl_len]
      have hlt : regValue (dst.drop 3).dropLast w5.basis < 2 ^ (4 * h - 4) := by
        have := regValue_lt (dst.drop 3).dropLast w5.basis; rwa [hdl_len] at this
      have hpow : 2 ^ (4 * h - 3) = 2 * 2 ^ (4 * h - 4) := by
        conv_lhs => rw [show 4 * h - 3 = (4 * h - 4) + 1 by clear * - hh; omega, pow_succ, Nat.mul_comm]
      cases w5.basis dLast <;> simp [b2n]
      · rw [Nat.mod_eq_of_lt (by clear * - hlt hpow; omega)]
      · rw [show regValue (dst.drop 3).dropLast w5.basis + 2 ^ (4 * h - 4) + 2 ^ (4 * h - 4) =
              regValue (dst.drop 3).dropLast w5.basis + 2 ^ (4 * h - 3) by clear * - hpow; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - hlt hpow; omega)]
    -- Compute `regValue (dst.drop 3) w4.basis` and `regValue src w4.basis`!
    have hw4_d3 : regValue (dst.drop 3) w4.basis = (P1 / 4) % 2 ^ (h - 2) + 2 ^ (h - 2) * W3 := by
      have hcg : regValue (dst.drop 3) w4.basis = regValue (dst.drop 3) s2.basis :=
        regValue_congr _ _ _ (fun w hw => by
          have hwd : w ∈ dst := List.mem_of_mem_drop hw
          obtain ⟨h0, _, h2⟩ := hd_drop3_disj_take3 w hw
          rw [how4 w (fun hm => hdisj_dst_xp w hwd (List.mem_append_left pool (List.mem_of_mem_take (List.mem_of_mem_drop hm)))),
              how3 w (fun hm => hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm)))),
              how2 w (fun hm => hdisj_dst_xp w hwd (List.mem_append_right xs (List.mem_of_mem_take hm))),
              hw1_out w h0 h2 (hwc_ndst w hwd)])
      rw [hcg]
      have hsp : dst.drop 3 = dLo3 ++ dHi := by
        dsimp only [dLo3, dHi]
        conv_lhs => rw [← List.take_append_drop (h - 2) (dst.drop 3)]
        rw [List.drop_drop, show 3 + (h - 2) = h + 1 by clear * - hh; omega]
      rw [hsp, regValue_append, hdLo3_len, hs2_dLo3]
    have hw4_src : regValue src w4.basis =
        (2 ^ (h - 3) - 1 - regValue (a.drop 3) s.basis) +
        2 ^ (h - 3) * regValue a s.basis +
        2 ^ (2 * h - 3) * regValue a s.basis +
        2 ^ (3 * h - 3) * regValue b s.basis := by
      dsimp only [src]
      rw [regValue_append, regValue_append, regValue_append]
      have h1 : (a.drop 3).length = h - 3 := by simp [ha_len]
      simp only [List.length_append, h1, hc1_len, hc2_len]
      have ha3_v : regValue (a.drop 3) w4.basis = 2 ^ (h - 3) - 1 - regValue (a.drop 3) s.basis := by
        have hnot_eq : ∀ w ∈ a.drop 3, w4.basis w = !s.basis w := fun w hw => by
          have hwa : w ∈ a := List.mem_of_mem_drop hw
          rw [hmw4 w hw,
              how3 w (fun hm => ha_not_pool w hwa (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
              how2 w (fun hm => ha_not_pool w hwa (List.mem_of_mem_take hm)),
              hw1_a_eq w hwa]
        have hnot := regValue_not (a.drop 3) s.basis; rw [h1] at hnot
        rw [regValue_congr (a.drop 3) w4.basis (fun w => !s.basis w) hnot_eq]; clear * - hnot; omega
      have hc1_v : regValue c1 w4.basis = regValue a s.basis := by
        rw [← hw2_c1]
        exact regValue_congr c1 _ _ (fun w hw =>
          (how4 w (fun hm => ha_not_pool w (List.mem_of_mem_drop hm) (List.mem_of_mem_take hw))).trans
          (how3 w (fun hm => hpool_disj_c1c2 w hw hm)))
      have hc2_v : regValue c2 w4.basis = regValue a s.basis := by
        rw [← hw3_c2]
        exact regValue_congr c2 _ _ (fun w hw =>
          how4 w (fun hm => ha_not_pool w (List.mem_of_mem_drop hm) (List.mem_of_mem_drop (List.mem_of_mem_take hw))))
      have hb_v : regValue b w4.basis = regValue b s.basis :=
        regValue_congr b _ _ (fun w hw => by
          have hnb_a : w ∉ a := fun hm => (List.nodup_append.mp (by
            rw [show a ++ b = xs from List.take_append_drop h xs]
            exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).nodup hnd)).2.2 w hm w hw rfl
          have hnb_p : w ∉ pool := fun hm => hdisj_pool_xd w hm (List.mem_append_left dst (List.mem_of_mem_drop hw))
          rw [how4 w (fun hm => hnb_a (List.mem_of_mem_drop hm)),
              how3 w (fun hm => hnb_p (List.mem_of_mem_drop (List.mem_of_mem_take hm))),
              how2 w (fun hm => hnb_p (List.mem_of_mem_take hm)),
              hw1_out w (fun he => hdisj_dst_xp d0w hd0_in (by rw [← he]; exact List.mem_append_left pool (List.mem_of_mem_drop hw)))
                        (fun he => hdisj_dst_xp d2w hd2_in (by rw [← he]; exact List.mem_append_left pool (List.mem_of_mem_drop hw)))
                        (fun he => hnb_p (he ▸ hwc_in)),
              hs2_xs w (List.mem_of_mem_drop hw)])
      rw [ha3_v, hc1_v, hc2_v, hb_v, show h - 3 + h = 2 * h - 3 by clear * - hh; omega, show 2 * h - 3 + h = 3 * h - 3 by clear * - hh; omega]
    -- Assemble via `k2_v4_ident`!
    have ha_val_sp : regValue a s.basis =
        b2n (s.basis a0w) + 2 * b2n (s.basis a1w) + 4 * b2n (s.basis a2w) + 8 * regValue (a.drop 3) s.basis := by
      conv_lhs => rw [ha_eq3]
      simp only [regValue_cons]; ring
    have hb2n_d2 : b2n (!s.basis a0w && s.basis a1w) = (1 - b2n (s.basis a0w)) * b2n (s.basis a1w) := by
      cases s.basis a0w <;> cases s.basis a1w <;> rfl
    have hb2n_c3 : b2n (!(s.basis a1w && s.basis a2w)) = 1 - b2n (s.basis a1w) * b2n (s.basis a2w) := by
      cases s.basis a1w <;> cases s.basis a2w <;> rfl
    have hvw5' : regValue (dst.drop 3) w5.basis =
        ((P1 / 4) % 2 ^ (h - 2) + 2 ^ (h - 2) * W3 +
         ((2 ^ (h - 3) - 1 - regValue (a.drop 3) s.basis) +
          2 ^ (h - 3) * regValue a s.basis + 2 ^ (2 * h - 3) * regValue a s.basis + 2 ^ (3 * h - 3) * regValue b s.basis) +
         (1 - b2n (s.basis a1w) * b2n (s.basis a2w))) % 2 ^ (4 * h - 3) := by
      dsimp only at hvw5; rw [hvw5, hw4_d3, hw4_src, hw4_wc3, hd3_len, hb2n_c3]
    have hV4hi : regValue (dst.drop 3) s4.basis =
        (((P1 / 4) % 2 ^ (h - 2) + 2 ^ (h - 2) * W3 +
          ((2 ^ (h - 3) - 1 - regValue (a.drop 3) s.basis) +
           2 ^ (h - 3) * regValue a s.basis + 2 ^ (2 * h - 3) * regValue a s.basis + 2 ^ (3 * h - 3) * regValue b s.basis) +
          (1 - b2n (s.basis a1w) * b2n (s.basis a2w))) % 2 ^ (4 * h - 3) + 2 ^ (4 * h - 4)) % 2 ^ (4 * h - 3) := by
      rw [hs4_d3, hvw5']
    have hid := k2_v4_ident h hh (regValue a s.basis) (regValue b s.basis)
      (b2n (s.basis a0w)) (b2n (s.basis a1w)) (b2n (s.basis a2w)) (regValue (a.drop 3) s.basis)
      P1 P2 P3 D1 W3 (regValue (dst.drop 3) s4.basis)
      ha_lt hb_lt ha_val_sp
      (by cases s.basis a0w <;> decide) (by cases s.basis a1w <;> decide) (by cases s.basis a2w <;> decide)
      hP1 hP2 hP3 hs1_D1 hs2_W3 hV4hi
    conv_lhs => rw [hd_eq3]
    simp only [regValue_cons, hs4_d0, hs4_d1, hs4_d2, hb2n_d2]
    have hb2n_false : b2n false = 0 := rfl
    rw [hb2n_false, hxs_split, ← hid]; ring
  refine ⟨hs4_phase, hs4_val, fun w hw => by
    rw [hs4_out_dst w (fun hm => hdisj_pool_xd w hw (List.mem_append_right xs hm))]; exact hpool0 w hw,
    hs4_out_dst⟩

/-! ## Section 7: Exact Inverse Cancellation (`k2HeldV3_cancel`) and `k2HeldV3Clear_spec` -/

theorem k2HeldV3_cancel (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hdst0 : AllZero dst s.basis) (hpool0 : AllZero pool s.basis) :
    run (k2HeldV3Clear xs dst pool) m2 (run (k2HeldV3Make xs dst pool) m1 s) = s := by
  have hh_eq : xs.length / 2 = h := by omega
  set a := xs.take h
  set b := xs.drop h
  have ha_len : a.length = h := by simp [a, hxs]; omega
  have hb_len : b.length = h := by simp [b, hxs]; omega
  have hp_s3 : (h + 1) + nH3Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s3 h) hpool
  have _hnH3_l := nH3Of_ge_left h
  have _hnH3_t := nH3Of_ge_tri h
  have hp_s1 : (2 * h - 1) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s1 h) hpool
  have _hnH1_l := nH1Of_ge_left h
  have _hnH1_t := nH1Of_ge_tri h
  have hp_s2 : (3 * h - 5) + nH1Of h ≤ pool.length := le_trans (k2PoolNeed_ge_s2 h) hpool
  have hp_s4 : 6 * h - 3 ≤ pool.length := le_trans (k2PoolNeed_ge_s4 h) hpool
  obtain ⟨h1a, h1b, h1c, h1d⟩ := k2Step1_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h2a, h2b, h2c, h2d⟩ := k2Step2_nodups h xs dst pool hh hxs hdst hpool hnd
  obtain ⟨h4a, h4b, h4c, h4d, h4e⟩ := k2Step4_nodups h xs dst pool hh hxs hdst hpool hnd
  have hdisj_dst_xp : ∀ w ∈ dst, w ∉ xs ++ pool := fun w hw hm => by
    have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
      rw [List.perm_iff_count]; intro u; simp only [List.count_append]; omega
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hm w hw rfl
  have hdisj_pool_xd : ∀ w ∈ pool, w ∉ xs ++ dst := fun w hw hm =>
    (List.nodup_append.mp hnd).2.2 w hm w hw rfl
  have hnd_dst : dst.Nodup :=
    ((List.sublist_append_right xs dst).trans (List.sublist_append_left (xs ++ dst) pool)).nodup hnd
  set dMid := (dst.drop (h + 1)).take (2 * h)
  set dLo3 := (dst.drop 3).take (h - 2)
  set dTop := (dst.drop (2 * h + 1)).take (2 * h - 2)
  set dLast := (dst.drop (4 * h - 1)).headD 0
  have hdMid_len : dMid.length = 2 * h := by simp [dMid, hdst]; omega
  have hdLo3_len : dLo3.length = h - 2 := by simp [dLo3, hdst]; omega
  have hdTop_len : dTop.length = 2 * h - 2 := by simp [dTop, hdst]; omega
  -- Step 4 cancel: on any `t` with `AllZero (dst.take 3) t.basis` and `AllZero pool t.basis`!
  have hcan4 : ∀ (t : State) (ma mb : List Bool),
      AllZero (dst.take 3) t.basis → AllZero pool t.basis →
      run (k2Step4Clear h a b dst pool) mb (run (k2Step4Make h a b dst pool) ma t) = t := by
    intro t ma mb ht3 htpool
    set a0w := a.headD 0; set a1w := (a.drop 1).headD 0; set a2w := (a.drop 2).headD 0
    set d0w := dst.headD 0; set d2w := (dst.drop 2).headD 0
    set c1 := pool.take h; set c2 := (pool.drop h).take h
    set wc3 := (pool.drop (2 * h)).headD 0; set cs4 := (pool.drop (2 * h + 1)).take (4 * h - 4)
    set src := a.drop 3 ++ c1 ++ c2 ++ b
    have h4a_u := h4a
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4a_u
    obtain ⟨⟨ha01, ha02, ha0d0, ha0d2, ha0w⟩, ⟨ha12, ha1d0, ha1d2, ha1w⟩, ⟨ha2d0, ha2d2, ha2w⟩, ⟨hd0d2, hd0w⟩, hd2w, _⟩ := h4a_u
    have ha_eq3 : a = a0w :: a1w :: a2w :: a.drop 3 := by
      cases h1 : a with
      | nil => rw [h1] at ha_len; simp at ha_len; omega
      | cons x0 rs0 => cases rs0 with
        | nil => rw [h1] at ha_len; simp at ha_len; omega
        | cons x1 rs1 => cases rs1 with
          | nil => rw [h1] at ha_len; simp at ha_len; omega
          | cons x2 rs2 => simp [a0w, a1w, a2w, h1]
    have hd_eq3 : dst = d0w :: (dst.drop 1).headD 0 :: d2w :: dst.drop 3 := by
      cases h1 : dst with
      | nil => rw [h1] at hdst; simp at hdst; omega
      | cons y0 rs0 => cases rs0 with
        | nil => rw [h1] at hdst; simp at hdst; omega
        | cons y1 rs1 => cases rs1 with
          | nil => rw [h1] at hdst; simp at hdst; omega
          | cons y2 rs2 => simp [d0w, d2w, h1]
    have ha0_in : a0w ∈ a := by rw [ha_eq3]; simp
    have ha1_in : a1w ∈ a := by rw [ha_eq3]; simp
    have ha2_in : a2w ∈ a := by rw [ha_eq3]; simp
    have hd0_in : d0w ∈ dst := by rw [hd_eq3]; simp
    have hd2_in : d2w ∈ dst := by rw [hd_eq3]; simp
    have hwc_in : wc3 ∈ pool := headD_drop_mem pool (2 * h) (by clear * - hh hp_s4; omega)
    have hc1_len : c1.length = h := by simp [c1]; omega
    have hc2_len : c2.length = h := by simp [c2]; omega
    have hcs4_len : cs4.length = 4 * h - 4 := by simp [cs4]; omega
    have hd3_len : (dst.drop 3).length = 4 * h - 3 := by simp [hdst]
    have hsrc_len : src.length = 4 * h - 3 := by simp [src, ha_len, hb_len, hc1_len, hc2_len]; omega
    have hpool_disj_c1c2 : ∀ w ∈ c1, w ∉ c2 := fun w h1 h2 => by
      have hnd_p : (c1 ++ c2 ++ pool.drop (2 * h)).Nodup := by
        have : c1 ++ c2 ++ pool.drop (2 * h) = pool := by
          dsimp only [c1, c2]; rw [List.append_assoc, Nat.two_mul h, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        rw [this]; exact (List.sublist_append_right (xs ++ dst) pool).nodup hnd
      exact (List.nodup_append.mp (List.nodup_append.mp hnd_p).1).2.2 w h1 w h2 rfl
    have hwc_not_c1c2 : wc3 ∉ c1 ∧ wc3 ∉ c2 := by
      have hnd_p : (c1 ++ c2 ++ pool.drop (2 * h)).Nodup := by
        have : c1 ++ c2 ++ pool.drop (2 * h) = pool := by
          dsimp only [c1, c2]; rw [List.append_assoc, Nat.two_mul h, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        rw [this]; exact (List.sublist_append_right (xs ++ dst) pool).nodup hnd
      have hmem : wc3 ∈ pool.drop (2 * h) := by simpa [wc3] using headD_drop_mem (pool.drop (2 * h)) 0 (by simp; omega)
      exact ⟨fun h => (List.nodup_append.mp hnd_p).2.2 wc3 (List.mem_append_left c2 h) wc3 hmem rfl,
             fun h => (List.nodup_append.mp hnd_p).2.2 wc3 (List.mem_append_right c1 h) wc3 hmem rfl⟩
    have hcs4_disj : ∀ w ∈ cs4, w ∉ c1 ∧ w ∉ c2 ∧ w ≠ wc3 := fun w hw => by
      have hsub : (c1 ++ c2 ++ [wc3] ++ cs4).Sublist pool := by
        have h1 : pool = c1 ++ (c2 ++ pool.drop (2 * h)) := by
          dsimp only [c1, c2]; rw [Nat.two_mul h, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
        conv_rhs => rw [h1]
        simp only [List.append_assoc]
        refine (List.Sublist.refl c1).append ((List.Sublist.refl c2).append ?_)
        have h2 := headD_sublist (pool.drop (2 * h)) (by simp; omega)
        have h3 : (pool.drop (2 * h)).drop 1 = pool.drop (2 * h + 1) := by rw [List.drop_drop]
        rw [h3] at h2; exact ((List.Sublist.refl [wc3]).append (List.take_sublist _ _)).trans h2
      have hnd4 := hsub.nodup ((List.sublist_append_right (xs ++ dst) pool).nodup hnd)
      exact ⟨fun h => (List.nodup_append.mp hnd4).2.2 w (by simp [h]) w hw rfl,
             fun h => (List.nodup_append.mp hnd4).2.2 w (by simp [h]) w hw rfl,
             fun h => (List.nodup_append.mp hnd4).2.2 w (by simp [h]) w hw rfl⟩
    have ha_not_pool : ∀ w ∈ a, w ∉ pool := fun w hw hp => hdisj_pool_xd w hp (List.mem_append_left dst (List.mem_of_mem_take hw))
    have hm_c1 : measurementCount (copyReg a c1) = 0 := by have hc := copyReg_counts a c1 (ha_len.trans hc1_len.symm); simp [progCounts] at hc; exact hc.2.1
    have hm_c2 : measurementCount (copyReg a c2) = 0 := by have hc := copyReg_counts a c2 (ha_len.trans hc2_len.symm); simp [progCounts] at hc; exact hc.2.1
    have hm_nt : measurementCount (notReg (a.drop 3)) = 0 := by have hc := notReg_counts (a.drop 3); simp [progCounts] at hc; exact hc.2.1
    set pPreA : Program := [.CX a0w d0w, .X a0w, .CCX a0w a1w d2w, .X a0w]
    set pWc : Program := [.CCX a1w a2w wc3, .X wc3]
    set pUnWc : Program := [.X wc3, .measureX wc3 [] [.CZ a1w a2w]]
    set pPrep : Program := copyReg a c1 ++ copyReg a c2 ++ notReg (a.drop 3)
    set pUnprep : Program := notReg (a.drop 3) ++ copyReg a c2 ++ copyReg a c1
    set pAdd4 : Program := addGidney src (dst.drop 3) cs4 (some wc3) none
    set pSub4 : Program := subGidney src (dst.drop 3) cs4 (some wc3) none
    set pPostB : Program := [.X a0w, .measureX d2w [] [.CZ a0w a1w], .X a0w, .CX a0w d0w]
    have hmk_eq : k2Step4Make h a b dst pool = pPreA ++ pWc ++ pPrep ++ pAdd4 ++ pUnprep ++ pUnWc ++ [.X dLast] := by
      unfold k2Step4Make; dsimp only
      simp only [pPreA, pWc, pPrep, pAdd4, pUnprep, pUnWc, a0w, a1w, a2w, d0w, d2w, dLast, c1, c2, wc3, cs4, src, List.append_assoc]
      rfl
    have hcl_eq : k2Step4Clear h a b dst pool = [.X dLast] ++ pWc ++ pPrep ++ pSub4 ++ pUnprep ++ pUnWc ++ pPostB := by
      unfold k2Step4Clear; dsimp only
      simp only [pWc, pPrep, pSub4, pUnprep, pUnWc, pPostB, a0w, a1w, a2w, d0w, d2w, dLast, c1, c2, wc3, cs4, src, List.append_assoc]
      rfl
    have hm_0 : measurementCount pPreA = 0 ∧ measurementCount pWc = 0 ∧ measurementCount pPrep = 0 ∧
        measurementCount pUnprep = 0 ∧ measurementCount [.X dLast] = 0 := by
      refine ⟨rfl, rfl, ?_, ?_, rfl⟩
      · simp [pPrep, measurementCount_append, hm_c1, hm_c2, hm_nt]
      · simp [pUnprep, measurementCount_append, hm_c1, hm_c2, hm_nt]
    rw [hmk_eq, hcl_eq]
    -- Peel Step 4 Make into `u0 -> u1 -> u2 -> u3 -> u4 -> u5 -> u6`
    have hmk_run : run (pPreA ++ pWc ++ pPrep ++ pAdd4 ++ pUnprep ++ pUnWc ++ [.X dLast]) ma t =
        run [.X dLast] [] (run pUnWc (ma.drop (measurementCount pAdd4))
          (run pUnprep [] (run pAdd4 (ma.take (measurementCount pAdd4))
            (run pPrep [] (run pWc [] (run pPreA [] t)))))) := by
      simp only [List.append_assoc]
      rw [run_append, hm_0.1, List.take_zero, List.drop_zero,
          run_append, hm_0.2.1, List.take_zero, List.drop_zero,
          run_append, hm_0.2.2.1, List.take_zero, List.drop_zero,
          run_append,
          run_append, hm_0.2.2.2.1, List.take_zero, List.drop_zero,
          run_append]
      rw [← run_take [.X dLast], hm_0.2.2.2.2, List.take_zero, run_take pUnWc]
    rw [hmk_run]
    -- Peel Step 4 Clear
    have hcl_run : ∀ q, run ([.X dLast] ++ pWc ++ pPrep ++ pSub4 ++ pUnprep ++ pUnWc ++ pPostB) mb q =
        run pPostB ((mb.drop (measurementCount pSub4)).drop 1)
          (run pUnWc (mb.drop (measurementCount pSub4))
            (run pUnprep [] (run pSub4 (mb.take (measurementCount pSub4))
              (run pPrep [] (run pWc [] (run [.X dLast] [] q)))))) := by
      intro q
      simp only [List.append_assoc]
      rw [run_append, hm_0.2.2.2.2, List.take_zero, List.drop_zero,
          run_append, hm_0.2.1, List.take_zero, List.drop_zero,
          run_append, hm_0.2.2.1, List.take_zero, List.drop_zero,
          run_append,
          run_append, hm_0.2.2.2.1, List.take_zero, List.drop_zero,
          run_append]
      rw [run_take pUnWc, show measurementCount pUnWc = 1 from rfl]
    rw [hcl_run]
    -- Cancel `[.X dLast]` immediately!
    have hx_inv : ∀ q, run [.X dLast] [] (run [.X dLast] [] q) = q := fun q => by
      apply OptSquareCore.state_ext
      · rfl
      · intro w; by_cases hw : w = dLast <;> simp [run, hw, writeBit_self, writeBit_ne]
    rw [hx_inv]
    -- Prove `run pUnprep [] (run pPrep [] q) = q` and `run pPrep [] (run pUnprep [] q) = q`
    have hp_up : ∀ q, run pPrep [] (run pUnprep [] q) = q := fun q => by
      dsimp only [pPrep, pUnprep]; simp only [List.append_assoc]
      rw [run_append (copyReg a c1), hm_c1, List.take_zero, List.drop_zero,
          run_append (copyReg a c2), hm_c2, List.take_zero, List.drop_zero,
          run_append (notReg (a.drop 3)), hm_nt, List.take_zero, List.drop_zero,
          run_append (copyReg a c2), hm_c2, List.take_zero, List.drop_zero,
          copyReg_inv a c1 (by omega) h4b _ [] [],
          copyReg_inv a c2 (by omega) h4c _ [] [],
          notReg_inv (a.drop 3) h4d _ [] []]
    have hup_p : ∀ q, run pUnprep [] (run pPrep [] q) = q := fun q => by
      dsimp only [pPrep, pUnprep]; simp only [List.append_assoc]
      rw [run_append (notReg (a.drop 3)), hm_nt, List.take_zero, List.drop_zero,
          run_append (copyReg a c2), hm_c2, List.take_zero, List.drop_zero,
          run_append (copyReg a c1), hm_c1, List.take_zero, List.drop_zero,
          run_append (copyReg a c2), hm_c2, List.take_zero, List.drop_zero,
          notReg_inv (a.drop 3) h4d _ [] [],
          copyReg_inv a c2 (by omega) h4c _ [] [],
          copyReg_inv a c1 (by omega) h4b _ [] []]
    -- Helper: `run pWc [] (run pUnWc mx q) = q` when `q.basis wc3 = !(q.basis a1w && q.basis a2w)`!
    have hwc_re : ∀ (q : State) (mx : List Bool),
        q.basis wc3 = !(q.basis a1w && q.basis a2w) →
        run pWc [] (run pUnWc mx q) = q := fun q mx hq => by
      dsimp only [pWc, pUnWc]
      have h1 : run [.X wc3, .measureX wc3 [] [.CZ a1w a2w]] mx q =
          run [.measureX wc3 [] [.CZ a1w a2w]] mx (run [.X wc3] [] q) := by
        rw [show ([.X wc3, .measureX wc3 [] [.CZ a1w a2w]] : Program) = [.X wc3] ++ [.measureX wc3 [] [.CZ a1w a2w]] from rfl,
            run_append]; rfl
      rw [h1, run_measureX_cz a1w a2w wc3 ha1w ha2w _ mx (by simp [run, writeBit_self, writeBit_ne _ ha1w, writeBit_ne _ ha2w, hq])]
      apply OptSquareCore.state_ext
      · rfl
      · intro w
        by_cases hw : w = wc3
        · subst hw; simp [run, writeBit_self, writeBit_ne _ ha1w, writeBit_ne _ ha2w, hq]
        · simp [run, writeBit_ne _ hw]
    -- Evaluate `u1 := run pPreA [] t`, `u2 := run pWc [] u1`, `u3 := run pPrep [] u2`, `u4 := run pAdd4 ... u3`, `u5 := run pUnprep [] u4`
    set u1 := run pPreA [] t
    set u2 := run pWc [] u1
    set u3 := run pPrep [] u2
    set u4 := run pAdd4 (ma.take (measurementCount pAdd4)) u3
    set u5 := run pUnprep [] u4
    have hu1_out : ∀ w, w ≠ d0w → w ≠ d2w → u1.basis w = t.basis w := fun w h0 h2 => by
      by_cases ha0' : w = a0w
      · subst ha0'; simp [u1, pPreA, run, writeBit_ne _ h0, writeBit_ne _ h2, writeBit_self]
      · simp [u1, pPreA, run, writeBit_ne _ h0, writeBit_ne _ h2, writeBit_ne _ ha0']
    have hu1_a : ∀ w ∈ a, u1.basis w = t.basis w := fun w hw =>
      hu1_out w (fun he => hdisj_dst_xp d0w hd0_in (by rw [← he]; exact List.mem_append_left pool (List.mem_of_mem_take hw)))
                (fun he => hdisj_dst_xp d2w hd2_in (by rw [← he]; exact List.mem_append_left pool (List.mem_of_mem_take hw)))
    have hu2_wc3 : u2.basis wc3 = !(t.basis a1w && t.basis a2w) := by
      simp [u2, pWc, run, writeBit_self, writeBit_ne _ ha1w, writeBit_ne _ ha2w,
        hu1_a a1w ha1_in, hu1_a a2w ha2_in, hu1_out wc3 (Ne.symm hd0w) (Ne.symm hd2w), htpool wc3 hwc_in]
    have hu2_out : ∀ w, w ≠ wc3 → u2.basis w = u1.basis w := fun w hw => by
      simp [u2, pWc, run, writeBit_ne _ hw]
    have hp_pres : ∀ (q : State) w, w ∉ c1 → w ∉ c2 → w ∉ a.drop 3 → (run pPrep [] q).basis w = q.basis w := fun q w h1 h2 h3 => by
      dsimp only [pPrep]; simp only [List.append_assoc]
      rw [run_append, hm_c1, List.take_zero, List.drop_zero, run_append, hm_c2, List.take_zero, List.drop_zero]
      obtain ⟨_, _, ho3⟩ := notReg_spec (a.drop 3) h4d _ []
      obtain ⟨_, _, ho2⟩ := copyReg_spec a c2 (ha_len.trans hc2_len.symm) h4c _ []
      obtain ⟨_, _, ho1⟩ := copyReg_spec a c1 (ha_len.trans hc1_len.symm) h4b q []
      rw [ho3 w h3, ho2 w h2, ho1 w h1]
    have hup_pres : ∀ (q : State) w, w ∉ c1 → w ∉ c2 → w ∉ a.drop 3 → (run pUnprep [] q).basis w = q.basis w := fun q w h1 h2 h3 => by
      dsimp only [pUnprep]; simp only [List.append_assoc]
      rw [run_append, hm_nt, List.take_zero, List.drop_zero, run_append, hm_c2, List.take_zero, List.drop_zero]
      obtain ⟨_, _, ho3⟩ := copyReg_spec a c1 (ha_len.trans hc1_len.symm) h4b _ []
      obtain ⟨_, _, ho2⟩ := copyReg_spec a c2 (ha_len.trans hc2_len.symm) h4c _ []
      obtain ⟨_, _, ho1⟩ := notReg_spec (a.drop 3) h4d q []
      rw [ho3 w h1, ho2 w h2, ho1 w h3]
    have hu3_cs40 : AllZero cs4 u3.basis := fun w hw => by
      obtain ⟨h1, h2, h3⟩ := hcs4_disj w hw
      have hwp : w ∈ pool := List.mem_of_mem_drop (List.mem_of_mem_take hw)
      rw [hp_pres u2 w h1 h2 (fun hm => ha_not_pool w (List.mem_of_mem_drop hm) hwp),
          hu2_out w h3,
          hu1_out w (fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd0_in)))
                    (fun he => hdisj_pool_xd w hwp (List.mem_append_right xs (he ▸ hd2_in))),
          htpool w hwp]
    obtain ⟨_, _, ho4⟩ := addGidney_spec src (dst.drop 3) cs4 (some wc3) none (by simpa using h4e)
      (by intro e; rw [e] at hd3_len; simp at hd3_len; omega) (by rw [hsrc_len, hd3_len])
      (by rw [hd3_len, hcs4_len]; omega) u3 _ hu3_cs40 (fun _ h => nomatch h)
    have ha12_n3 : a1w ∉ a.drop 3 ∧ a2w ∉ a.drop 3 := by
      have hnd_a : (a0w :: a1w :: a2w :: a.drop 3).Nodup :=
        ha_eq3 ▸ ((List.take_sublist h xs).trans ((List.sublist_append_left xs dst).trans (List.sublist_append_left _ pool))).nodup hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd_a
      exact ⟨hnd_a.2.1.2, hnd_a.2.2.1⟩
    have hu5_a1 : u5.basis a1w = t.basis a1w := by
      rw [hup_pres u4 a1w (fun h => ha_not_pool a1w ha1_in (List.mem_of_mem_take h))
            (fun h => ha_not_pool a1w ha1_in (List.mem_of_mem_drop (List.mem_of_mem_take h))) ha12_n3.1,
          ho4 a1w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp a1w (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take ha1_in))),
          hp_pres u2 a1w (fun h => ha_not_pool a1w ha1_in (List.mem_of_mem_take h))
            (fun h => ha_not_pool a1w ha1_in (List.mem_of_mem_drop (List.mem_of_mem_take h))) ha12_n3.1,
          hu2_out a1w ha1w, hu1_a a1w ha1_in]
    have hu5_a2 : u5.basis a2w = t.basis a2w := by
      rw [hup_pres u4 a2w (fun h => ha_not_pool a2w ha2_in (List.mem_of_mem_take h))
            (fun h => ha_not_pool a2w ha2_in (List.mem_of_mem_drop (List.mem_of_mem_take h))) ha12_n3.2,
          ho4 a2w (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_dst_xp a2w (List.mem_of_mem_drop hm) (List.mem_append_left pool (List.mem_of_mem_take ha2_in))),
          hp_pres u2 a2w (fun h => ha_not_pool a2w ha2_in (List.mem_of_mem_take h))
            (fun h => ha_not_pool a2w ha2_in (List.mem_of_mem_drop (List.mem_of_mem_take h))) ha12_n3.2,
          hu2_out a2w ha2w, hu1_a a2w ha2_in]
    have hu5_wc3 : u5.basis wc3 = !(u5.basis a1w && u5.basis a2w) := by
      rw [hu5_a1, hu5_a2,
          hup_pres u4 wc3 hwc_not_c1c2.1 hwc_not_c1c2.2 (fun h => ha_not_pool wc3 (List.mem_of_mem_drop h) hwc_in),
          ho4 wc3 (by simp only [Option.toList_none, List.append_nil]; exact fun hm => hdisj_pool_xd wc3 hwc_in (List.mem_append_right xs (List.mem_of_mem_drop hm))),
          hp_pres u2 wc3 hwc_not_c1c2.1 hwc_not_c1c2.2 (fun h => ha_not_pool wc3 (List.mem_of_mem_drop h) hwc_in),
          hu2_wc3]
    -- Collapse `pWc (pUnWc u5) = u5`, `pPrep (pUnprep u4) = u4`, `pSub4 (pAdd4 u3) = u3`, `pUnprep (pPrep u2) = u2`!
    rw [hwc_re u5 _ hu5_wc3, hp_up u4,
        addGidney_subGidney_cancel src (dst.drop 3) cs4 (some wc3) (by simpa using h4e)
          (by intro e; rw [e] at hd3_len; simp at hd3_len; omega) (by rw [hsrc_len, hd3_len])
          (by rw [hd3_len, hcs4_len]; omega) u3 _ _ hu3_cs40,
        hup_p u2]
    -- Collapse `pUnWc u2 = u1`!
    have hunwc_u2 : run pUnWc (mb.drop (measurementCount pSub4)) u2 = u1 := by
      dsimp only [pUnWc]
      rw [show ([.X wc3, .measureX wc3 [] [.CZ a1w a2w]] : Program) = [.X wc3] ++ [.measureX wc3 [] [.CZ a1w a2w]] from rfl,
          run_append, show measurementCount [.X wc3] = 0 from rfl, List.take_zero, List.drop_zero,
          run_measureX_cz a1w a2w wc3 ha1w ha2w _ _ (by
            simp [run, writeBit_self, writeBit_ne _ ha1w, writeBit_ne _ ha2w, hu2_wc3,
              hu2_out a1w ha1w, hu2_out a2w ha2w, hu1_a a1w ha1_in, hu1_a a2w ha2_in])]
      apply OptSquareCore.state_ext
      · rfl
      · intro w
        by_cases hw : w = wc3
        · subst hw; simp [writeBit_self, hu1_out wc3 (Ne.symm hd0w) (Ne.symm hd2w), htpool wc3 hwc_in]
        · simp [run, writeBit_ne _ hw, hu2_out w hw]
    rw [hunwc_u2]
    -- Collapse `pPostB u1 = t`!
    dsimp only [pPostB]
    have hpb_split : run [.X a0w, .measureX d2w [] [.CZ a0w a1w], .X a0w, .CX a0w d0w]
        ((mb.drop (measurementCount pSub4)).drop 1) u1 =
        run [.X a0w, .CX a0w d0w] []
          (run [.measureX d2w [] [.CZ a0w a1w]] ((mb.drop (measurementCount pSub4)).drop 1)
            (run [.X a0w] [] u1)) := by
      rw [show ([.X a0w, .measureX d2w [] [.CZ a0w a1w], .X a0w, .CX a0w d0w] : Program) =
            [.X a0w] ++ ([.measureX d2w [] [.CZ a0w a1w]] ++ [.X a0w, .CX a0w d0w]) from rfl,
          run_append, show measurementCount [.X a0w] = 0 from rfl, List.take_zero, List.drop_zero,
          run_append, run_take [.measureX d2w [] [.CZ a0w a1w]],
          ← run_take [.X a0w, .CX a0w d0w], show measurementCount [.X a0w, .CX a0w d0w] = 0 from rfl, List.take_zero]
    rw [hpb_split]
    have ht_d0 : t.basis d0w = false := ht3 d0w (by rw [hd_eq3]; simp)
    have ht_d2 : t.basis d2w = false := ht3 d2w (by rw [hd_eq3]; simp)
    have hu1_d2 : u1.basis d2w = (!t.basis a0w && t.basis a1w) := by
      simp [u1, pPreA, run, writeBit_ne _ (Ne.symm ha0d2), writeBit_ne _ (Ne.symm ha01),
        writeBit_ne _ ha1d0, writeBit_ne _ (Ne.symm hd0d2), writeBit_ne _ ha0d0, writeBit_self, ht_d2]
    have hu1_d0 : u1.basis d0w = t.basis a0w := by
      simp [u1, pPreA, run, writeBit_ne _ hd0d2, writeBit_ne _ (Ne.symm ha0d0), writeBit_self, ht_d0]
    rw [run_measureX_cz a0w a1w d2w ha0d2 ha1d2 _ _ (by
      simp only [run, writeBit_self, writeBit_ne _ (Ne.symm ha0d2), writeBit_ne _ (Ne.symm ha01),
        hu1_a a0w ha0_in, hu1_a a1w ha1_in, hu1_d2])]
    apply OptSquareCore.state_ext
    · rfl
    · intro w
      by_cases h0 : w = d0w
      · subst h0; simp only [run, writeBit_self, writeBit_ne _ (Ne.symm ha0d0), writeBit_ne _ hd0d2,
          writeBit_ne _ ha0d2, hu1_a a0w ha0_in, hu1_d0, ht_d0, Bool.not_not, Bool.xor_self]
      · by_cases h2 : w = d2w
        · subst h2; simp [run, writeBit_ne _ h0, writeBit_ne _ (Ne.symm ha0d2), writeBit_self, ht_d2]
        · by_cases ha0' : w = a0w
          · subst ha0'; simp [run, writeBit_ne _ h0, writeBit_ne _ h2, writeBit_self, hu1_a a0w ha0_in]
          · simp [run, writeBit_ne _ h0, writeBit_ne _ h2, writeBit_ne _ ha0', hu1_out w h0 h2]
  -- Unfold into 4 make steps and 4 clear steps!
  rw [k2HeldV3Make, k2HeldV3Clear, hh_eq]
  set pS3 := k2Step3Make h a b dst pool
  set pS1 := k2Step1Make h a dst pool
  set pS2 := k2Step2Make h b dst pool
  set pS4 := k2Step4Make h a b dst pool
  set cS4 := k2Step4Clear h a b dst pool
  set cS2 := k2Step2Clear h b dst pool
  set cS1 := k2Step1Clear h a dst pool
  rw [run_append (pS3 ++ pS1 ++ pS2) pS4, run_append (pS3 ++ pS1) pS2, run_append pS3 pS1]
  set m3 := ((m1.take (measurementCount (pS3 ++ pS1 ++ pS2))).take (measurementCount (pS3 ++ pS1))).take (measurementCount pS3)
  set m1' := ((m1.take (measurementCount (pS3 ++ pS1 ++ pS2))).take (measurementCount (pS3 ++ pS1))).drop (measurementCount pS3)
  set m2' := (m1.take (measurementCount (pS3 ++ pS1 ++ pS2))).drop (measurementCount (pS3 ++ pS1))
  set m4 := m1.drop (measurementCount (pS3 ++ pS1 ++ pS2))
  set s3 := run pS3 m3 s
  set s1 := run pS1 m1' s3
  set s2 := run pS2 m2' s1
  obtain ⟨_, hout3, _, hcan3⟩ := k2Step3Make_spec h xs dst pool hh hxs hdst hpool hnd s m3 hpool0
    (fun w hw => hdst0 w (dst_bor3_mem h dst hw))
  have hs3_pool0 : AllZero pool s3.basis := fun w hw =>
    (hout3 w (fun hm => hdisj_dst_xp w (List.mem_of_mem_drop (List.mem_of_mem_take hm)) (by simp [hw]))).trans (hpool0 w hw)
  have hs3_bor0 : AllZero (dst.take (h + 1) ++ dst.drop (3 * h + 1)) s3.basis := fun w hw => by
    have hnd_dst_sp := (dst_step3_perm h dst hh hdst).nodup_iff.mpr hnd_dst
    have hnm : w ∉ dMid := fun hm => (List.nodup_append.mp hnd_dst_sp).2.2 w hm w hw rfl
    exact (hout3 w hnm).trans (hdst0 w (dst_bor3_mem h dst hw))
  -- Step 2 cancel: `cS2 ∘ pS2 = id` (streamlined via `run_agrees_on_wires`!)
  have hcan2 : ∀ (st : State) (ma mb : List Bool),
      AllZero pool st.basis → AllZero (dst.take 3) st.basis → AllZero (dst.drop (3 * h + 1)) st.basis →
      AllZero pool (run pS2 ma st).basis ∧ AllZero (dst.take 3) (run pS2 ma st).basis ∧
      run cS2 mb (run pS2 ma st) = st := by
    intro st ma mb hp0 ht3 htdrop
    set tmp2 := pool.take (2 * h - 2)
    set nH2 := max (h - 3) (triCarryNeed (h - 2))
    set p2Held := (pool.drop (2 * h - 2)).take nH2
    set p2Tail := (pool.drop (2 * h - 2)).drop nH2
    set p2Body := p2Tail ++ dst.take 3
    set dTopLo := (dst.drop (2 * h + 1)).take h
    set dTopHi := (dst.drop (3 * h + 1)).take (h - 2)
    set dHi0 := dTopHi.headD 0
    set cs2a := (p2Body ++ dst.drop (3 * h + 1)).take (2 * h - 1)
    set cs2b := (dst.take 3 ++ dst.drop (3 * h + 2)).take (h - 1)
    set mk2 := ptriNoTopFullHeldMake b tmp2 p2Held
    set cl2 := ptriNoTopFullHeldClear b tmp2 p2Held
    set b2 := k2Step2BodyMake h tmp2 dst p2Body
    set b2c := k2Step2BodyClear h tmp2 dst p2Body
    have htmp2_len : tmp2.length = 2 * h - 2 := by simp [tmp2]; omega
    have hdTopLo_len : dTopLo.length = h := by simp [dTopLo, hdst]; omega
    have hdTopHi_len : dTopHi.length = h - 2 := by simp [dTopHi, hdst]; omega
    have hcs2a_len : cs2a.length = 2 * h - 1 := by simp [cs2a, p2Body, p2Tail, nH2, hdst]; omega
    have hcs2b_len : cs2b.length = h - 1 := by simp [cs2b, hdst]; omega
    have hdTop_sp : dTop = dTopLo ++ dTopHi := by
      dsimp only [dTop, dTopLo, dTopHi]
      conv_lhs => rw [← List.take_append_drop h ((dst.drop (2 * h + 1)).take (2 * h - 2))]
      rw [List.take_take, Nat.min_eq_left (by clear * - hh; omega), List.drop_take, List.drop_drop,
          show 2 * h + 1 + h = 3 * h + 1 by clear * - hh; omega, show 2 * h - 2 - h = h - 2 by omega]
    have hdHi0_mem_dTopHi : dHi0 ∈ dTopHi := by simpa [dHi0] using headD_drop_mem dTopHi 0 (by omega)
    have hdTopLo_disj_dTopHi : ∀ w ∈ dTopLo, w ∉ dTopHi := fun w hw hm => by
      have hnd_t : (dTopLo ++ dTopHi).Nodup := hdTop_sp ▸ ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hnd_dst
      exact (List.nodup_append.mp hnd_t).2.2 w hw w hm rfl
    have hS2_eq : pS2 = mk2 ++ b2 ++ cl2 := by
      simp only [pS2, k2Step2Make, mk2, b2, cl2, tmp2, nH2, p2Held, p2Body, p2Tail]
    have hC2_eq : cS2 = mk2 ++ b2c ++ cl2 := by
      simp only [cS2, k2Step2Clear, mk2, b2c, cl2, tmp2, nH2, p2Held, p2Body, p2Tail]
    have hcl2_w : wires cl2 ⊆ (b ++ tmp2 ++ p2Held).toFinset :=
      ptriNoTopFullHeldClear_wires b tmp2 p2Held (by omega) (by rw [hb_len, htmp2_len])
    have hcl2_ndst : ∀ w ∈ wires cl2, w ∉ dst := fun w hw hm =>
      hdisj_dst_xp w hm (by
        have h := List.mem_toFinset.mp (hcl2_w hw)
        simp only [List.mem_append] at h ⊢
        rcases h with (hx | ht) | hp
        · left; exact List.mem_of_mem_drop hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    have hact2_sub_dst : ∀ w ∈ dMid ++ dTop, w ∈ dst := fun w hm => by
      rcases List.mem_append.mp hm with h1 | h1 <;> exact List.mem_of_mem_drop (List.mem_of_mem_take h1)
    have htake3_ndact : ∀ w ∈ dst.take 3, w ∉ dMid ++ dTop := fun w hw hm => by
      have hnd3 : (dst.take 3 ++ dst.drop 3).Nodup := by rw [List.take_append_drop]; exact hnd_dst
      apply (List.nodup_append.mp hnd3).2.2 w hw w _ rfl
      rcases List.mem_append.mp hm with h1 | h1
      · have hsub : dMid.Sublist (dst.drop 3) := by
          dsimp only [dMid]; rw [show h + 1 = 3 + (h - 2) by omega, ← List.drop_drop]
          exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
        exact hsub.subset h1
      · have hsub : dTop.Sublist (dst.drop 3) := by
          dsimp only [dTop]; rw [show 2 * h + 1 = 3 + (2 * h - 2) by omega, ← List.drop_drop]
          exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
        exact hsub.subset h1
    have hp2B_ndact : ∀ w ∈ p2Body, w ∉ dMid ++ dTop := fun w hw => by
      rcases List.mem_append.mp hw with hp | ht3'
      · exact fun hm => hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_drop hp)) (List.mem_append_right xs (hact2_sub_dst w hm))
      · exact htake3_ndact w ht3'
    have hdrop_ndMid : ∀ w ∈ dst.drop (3 * h + 1), w ∉ dMid := fun w hw hm => by
      have hsp := (List.take_append_drop (2 * h) (dst.drop (h + 1))).symm
      rw [List.drop_drop, show h + 1 + 2 * h = 3 * h + 1 by clear * - hh; omega] at hsp
      have hnd_m : (dMid ++ dst.drop (3 * h + 1)).Nodup := hsp ▸ (List.drop_sublist _ _).nodup hnd_dst
      exact (List.nodup_append.mp hnd_m).2.2 w hm w hw rfl
    have hd3h2_sub : ∀ w ∈ dst.drop (3 * h + 2), w ∈ dst.drop (3 * h + 1) := fun w hw => by
      rw [show 3 * h + 2 = (3 * h + 1) + 1 by omega, ← List.drop_drop] at hw; exact List.mem_of_mem_drop hw
    have hnd_p_sp : (tmp2 ++ p2Held ++ p2Tail).Nodup :=
      nodup_split3 pool (2 * h - 2) nH2 ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
    have hmk2_cancel : ∀ (t : State) (x y : List Bool), AllZero pool t.basis → run cl2 y (run mk2 x t) = t :=
      fun t x y hp => ptriNoTopFullHeld_cancel b tmp2 p2Held (by omega) (by rw [hb_len, htmp2_len])
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a t x y (fun w hw => hp w (List.mem_of_mem_take hw))
        (fun w hw => hp w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    have hmk2_dst : ∀ (t : State) (x : List Bool), AllZero pool t.basis → ∀ w ∈ dst, (run mk2 x t).basis w = t.basis w := by
      intro t x hp w hw
      obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by rw [hb_len, htmp2_len])
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a t x (fun u hu => hp u (List.mem_of_mem_take hu))
        (fun u hu => hp u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      exact ho w (fun hm => hdisj_dst_xp w hw (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with h | h
        · right; exact List.mem_of_mem_take h
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take h)))
    have hmk2_p2B : ∀ (t : State) (x : List Bool), AllZero pool t.basis → AllZero (dst.take 3) t.basis →
        AllZero p2Body (run mk2 x t).basis := by
      intro t x hp h3 w hw
      rcases List.mem_append.mp hw with hpt | hd
      · obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by rw [hb_len, htmp2_len])
          (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a t x (fun u hu => hp u (List.mem_of_mem_take hu))
          (fun u hu => hp u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
        rw [ho w (fun hm => (List.nodup_append.mp hnd_p_sp).2.2 w hm w hpt rfl)]
        exact hp w (List.mem_of_mem_drop (List.mem_of_mem_drop hpt))
      · rw [hmk2_dst t x hp w (List.mem_of_mem_take hd), h3 w hd]
    have hb2_out : ∀ (t : State) (x : List Bool), AllZero p2Body t.basis → AllZero (dst.drop (3 * h + 1)) t.basis →
        (run b2 x t).phase = t.phase ∧ (∀ w, w ∉ dMid ++ dTop → (run b2 x t).basis w = t.basis w) := by
      intro t x hpB hdtop
      dsimp only [b2, k2Step2BodyMake]; rw [run_append, run_append]
      obtain ⟨hp1, _, ho1⟩ := subGidney_spec tmp2 dMid cs2a none none (by simpa using h2b)
        (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega) (by omega)
        (by rw [hdMid_len, hcs2a_len]) t _
        (fun w hw => (List.mem_append.mp (List.mem_of_mem_take hw)).elim (hpB w) (hdtop w)) (fun _ h => nomatch h)
      set m2_1 := (x.take (measurementCount (subGidney tmp2 dMid cs2a none none ++ addGidney (tmp2.take h) dTopLo cs2b none (some dHi0)))).take (measurementCount (subGidney tmp2 dMid cs2a none none))
      set m2_2 := (x.take (measurementCount (subGidney tmp2 dMid cs2a none none ++ addGidney (tmp2.take h) dTopLo cs2b none (some dHi0)))).drop (measurementCount (subGidney tmp2 dMid cs2a none none))
      have hcs2b0 : AllZero cs2b (run (subGidney tmp2 dMid cs2a none none) m2_1 t).basis := fun w hw => by
        rcases List.mem_append.mp (List.mem_of_mem_take hw) with ht3' | hd2
        · rw [ho1 w (by simp [show w ∉ dMid from fun hm => htake3_ndact w ht3' (by simp [hm])])]; exact hpB w (List.mem_append_right _ ht3')
        · rw [ho1 w (by simp [hdrop_ndMid w (hd3h2_sub w hd2)])]; exact hdtop w (hd3h2_sub w hd2)
      have hdHi0_0 : (run (subGidney tmp2 dMid cs2a none none) m2_1 t).basis dHi0 = false := by
        rw [ho1 dHi0 (by simp [hdrop_ndMid dHi0 (List.mem_of_mem_take hdHi0_mem_dTopHi)])]
        exact hdtop dHi0 (List.mem_of_mem_take hdHi0_mem_dTopHi)
      obtain ⟨hp2, _, ho2⟩ := addGidney_spec (tmp2.take h) dTopLo cs2b none (some dHi0) (by simpa using h2c)
        (by intro e; rw [e] at hdTopLo_len; simp at hdTopLo_len; omega) (by simp [htmp2_len, hdTopLo_len])
        (by rw [hdTopLo_len, hcs2b_len]) _ m2_2 hcs2b0 (fun c hc => by injection hc with hc; subst hc; exact hdHi0_0)
      have htail0 : AllZero dTopHi.tail (run (addGidney (tmp2.take h) dTopLo cs2b none (some dHi0)) _ _).basis := fun w hw => by
        have hw_hi : w ∈ dTopHi := by cases h' : dTopHi with | nil => rw [h'] at hw; simp at hw | cons _ _ => rw [h'] at hw; exact List.mem_cons_of_mem _ hw
        have hw_nhi0 : w ≠ dHi0 := by
          have hnd_hi : dTopHi.Nodup := ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hnd_dst
          cases h' : dTopHi with
          | nil => rw [h'] at hw; simp at hw
          | cons _ _ =>
            rw [h'] at hw hnd_hi
            intro he; simp only [dHi0, h', List.headD_cons] at he; exact (List.nodup_cons.mp hnd_hi).1 (he ▸ hw)
        have hw_nlo : w ∉ dTopLo := fun hm => hdTopLo_disj_dTopHi w hm hw_hi
        rw [ho2 w (by simp [hw_nlo, hw_nhi0]),
            ho1 w (by simp [hdrop_ndMid w (List.mem_of_mem_take hw_hi)])]
        exact hdtop w (List.mem_of_mem_take hw_hi)
      obtain ⟨hp3, _, ho3⟩ := incOopMake_spec (tmp2.drop h) dTopHi (by simp [htmp2_len, hdTopHi_len]; clear * - hh; omega)
        (by omega) h2d _ _ htail0
      refine ⟨hp3.trans (hp2.trans hp1), fun w hw => ?_⟩
      have hnm : w ∉ dMid := fun h => hw (by simp [h])
      have hnt : w ∉ dTop := fun h => hw (by simp [h])
      have hnlo : w ∉ dTopLo := fun h => hnt (by rw [hdTop_sp]; exact List.mem_append_left _ h)
      have hnhi : w ∉ dTopHi := fun h => hnt (by rw [hdTop_sp]; exact List.mem_append_right _ h)
      rw [ho3 w hnhi, ho2 w (by simp [hnlo, show w ≠ dHi0 from fun he => hnhi (he ▸ hdHi0_mem_dTopHi)]), ho1 w (by simp [hnm])]
    set z0 := run mk2 (ma.take (measurementCount mk2)) st
    have hz0_drop0 : AllZero (dst.drop (3 * h + 1)) z0.basis := fun w hw =>
      (hmk2_dst st _ hp0 w (List.mem_of_mem_drop hw)).trans (htdrop w hw)
    set st1 := run pS2 ma st
    have hconjA := run_conjugate_cancel mk2 b2 cl2 st ma (fun x y => hmk2_cancel st x y hp0)
      (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).1
      (fun w hw => (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w (fun hm => hcl2_ndst w hw (hact2_sub_dst w hm)))
    dsimp only at hconjA; rw [← hS2_eq] at hconjA
    have hst1_pool0 : AllZero pool st1.basis := fun w hw => by
      have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
      by_cases hcw : w ∈ wires cl2
      · exact (hconjA.2.1 w hcw).trans (hp0 w hw)
      · rw [hconjA.2.2 w hcw, run_take b2 _ _,
            (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w (fun hm => hndst (hact2_sub_dst w hm))]
        have hc := congrArg (fun z => z.basis w) (hmk2_cancel st (ma.take (measurementCount mk2)) [] hp0)
        dsimp only at hc; rw [run_preserves_outside cl2 [] z0 w hcw] at hc
        exact hc.trans (hp0 w hw)
    have hst1_take3 : AllZero (dst.take 3) st1.basis := fun w hw => by
      have hcw : w ∉ wires cl2 := fun hc => hcl2_ndst w hc (List.mem_of_mem_take hw)
      rw [hconjA.2.2 w hcw, run_take b2 _ _,
          (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w (htake3_ndact w hw),
          hmk2_dst st _ hp0 w (List.mem_of_mem_take hw), ht3 w hw]
    have htmp2_eq : ∀ w ∈ tmp2, (run mk2 (mb.take (measurementCount mk2)) st1).basis w = z0.basis w := by
      have hb_eq : regValue b st1.basis = regValue b st.basis :=
        regValue_congr b _ _ (fun w hw => by
          have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_drop hw])
          by_cases hcw : w ∈ wires cl2
          · exact hconjA.2.1 w hcw
          · rw [hconjA.2.2 w hcw, run_take b2 _ _,
                (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w (fun hm => hndst (hact2_sub_dst w hm))]
            have hc := congrArg (fun z => z.basis w) (hmk2_cancel st (ma.take (measurementCount mk2)) [] hp0)
            dsimp only at hc; rwa [run_preserves_outside cl2 [] z0 w hcw] at hc)
      obtain ⟨_, hv1, _⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by rw [hb_len, htmp2_len])
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st (ma.take (measurementCount mk2))
        (fun u hu => hp0 u (List.mem_of_mem_take hu)) (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      obtain ⟨_, hv2, _⟩ := ptriNoTopFullHeld_spec b tmp2 p2Held (by omega) (by rw [hb_len, htmp2_len])
        (by rw [hb_len]; simp [p2Held, nH2]; omega) h2a st1 (mb.take (measurementCount mk2))
        (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu)) (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [hb_eq] at hv2; dsimp only [z0, mk2] at hv1 hv2 ⊢
      exact regValue_inj tmp2 _ _ (by omega)
    set z1 := run b2 ((ma.drop (measurementCount mk2)).take (measurementCount b2)) z0
    set z2 := run mk2 (mb.take (measurementCount mk2)) st1
    have hz2_dst : ∀ w ∈ dst, z2.basis w = z1.basis w := fun w hw => by
      dsimp only [z2, z1, z0]
      rw [hmk2_dst st1 _ hst1_pool0 w hw]; exact hconjA.2.2 w (fun hcw => hcl2_ndst w hcw hw)
    have hz2_ag : ∀ w ∈ wires b2c, z2.basis w = z1.basis w := by
      intro w hw
      have hb2c_w : wires b2c ⊆ (tmp2 ++ dst ++ p2Tail).toFinset := by
        intro u hu; simp only [b2c, k2Step2BodyClear, wires_append, Finset.mem_union] at hu
        simp only [List.mem_toFinset, List.mem_append]
        rcases hu with (h1 | h1) | h1
        · have hm := List.mem_toFinset.mp (incOopClear_wires _ _ h1)
          simp only [List.mem_append] at hm
          rcases hm with ht | hd
          · left; left; exact List.mem_of_mem_drop ht
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
        · have hm := List.mem_toFinset.mp (subGidney_wires _ _ _ none (some dHi0) h1)
          simp only [List.mem_append, Option.toList_none, Option.toList_some, List.mem_singleton, List.not_mem_nil, or_false] at hm
          rcases hm with ((ht | hd) | hc) | rfl
          · left; left; exact List.mem_of_mem_take ht
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
          · rcases List.mem_append.mp (List.mem_of_mem_take hc) with ht3' | hd2
            · left; right; exact List.mem_of_mem_take ht3'
            · left; right; exact List.mem_of_mem_drop hd2
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hdHi0_mem_dTopHi)
        · have hm := List.mem_toFinset.mp (addGidney_wires tmp2 dMid cs2a none none h1)
          simp only [List.mem_append, Option.toList_none, List.append_nil] at hm
          rcases hm with (ht | hd) | hc
          · left; left; exact ht
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
          · rcases List.mem_append.mp (List.mem_of_mem_take hc) with hp2b | hdt
            · rcases List.mem_append.mp hp2b with hp | ht3'
              · right; exact hp
              · left; right; exact List.mem_of_mem_take ht3'
            · left; right; exact List.mem_of_mem_drop hdt
      have hm := List.mem_toFinset.mp (hb2c_w hw)
      simp only [List.mem_append] at hm
      rcases hm with (ht | hd) | hpT
      · dsimp only [z2, z1, z0]
        rw [htmp2_eq w ht, run_take b2 _ _]
        exact ((hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w
          (fun hact => hdisj_dst_xp w (hact2_sub_dst w hact) (by simp [List.mem_of_mem_take ht]))).symm
      · exact hz2_dst w hd
      · dsimp only [z2, z1, z0]
        rw [hmk2_p2B st1 _ hst1_pool0 hst1_take3 w (List.mem_append_left _ hpT), run_take b2 _ _,
            (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w (hp2B_ndact w (List.mem_append_left _ hpT)),
            hmk2_p2B st _ hp0 ht3 w (List.mem_append_left _ hpT)]
    have hb2_cancel : ∀ x y, run b2c y (run b2 x z0) = z0 := by
      intro x y
      dsimp only [b2, b2c, k2Step2BodyMake, k2Step2BodyClear]
      simp only [List.append_assoc]
      rw [run_append, run_append, run_append, run_append]
      set mS := x.take (measurementCount (subGidney tmp2 dMid cs2a none none))
      set mA := (x.drop (measurementCount (subGidney tmp2 dMid cs2a none none))).take (measurementCount (addGidney (tmp2.take h) dTopLo cs2b none (some dHi0)))
      obtain ⟨_, _, ho1⟩ := subGidney_spec tmp2 dMid cs2a none none (by simpa using h2b)
        (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega) (by omega)
        (by rw [hdMid_len, hcs2a_len]) z0 mS
        (fun u hu => (List.mem_append.mp (List.mem_of_mem_take hu)).elim (hmk2_p2B st _ hp0 ht3 u) (hz0_drop0 u))
        (fun _ h => nomatch h)
      have hcs2b0 : AllZero cs2b (run (subGidney tmp2 dMid cs2a none none) mS z0).basis := fun w hw => by
        rcases List.mem_append.mp (List.mem_of_mem_take hw) with ht3' | hd2
        · rw [ho1 w (by simp [show w ∉ dMid from fun hm => htake3_ndact w ht3' (by simp [hm])])]; exact hmk2_p2B st _ hp0 ht3 w (List.mem_append_right _ ht3')
        · rw [ho1 w (by simp [hdrop_ndMid w (hd3h2_sub w hd2)])]; exact hz0_drop0 w (hd3h2_sub w hd2)
      have hdHi0_0 : (run (subGidney tmp2 dMid cs2a none none) mS z0).basis dHi0 = false := by
        rw [ho1 dHi0 (by simp [hdrop_ndMid dHi0 (List.mem_of_mem_take hdHi0_mem_dTopHi)])]
        exact hz0_drop0 dHi0 (List.mem_of_mem_take hdHi0_mem_dTopHi)
      obtain ⟨_, _, ho2⟩ := addGidney_spec (tmp2.take h) dTopLo cs2b none (some dHi0) (by simpa using h2c)
        (by intro e; rw [e] at hdTopLo_len; simp at hdTopLo_len; omega) (by simp [htmp2_len, hdTopLo_len])
        (by rw [hdTopLo_len, hcs2b_len]) (run (subGidney tmp2 dMid cs2a none none) mS z0) mA hcs2b0 (fun c hc => by injection hc with hc; subst hc; exact hdHi0_0)
      have htail0 : AllZero dTopHi.tail (run (addGidney (tmp2.take h) dTopLo cs2b none (some dHi0)) mA (run (subGidney tmp2 dMid cs2a none none) mS z0)).basis := fun w hw => by
        have hw_hi : w ∈ dTopHi := by cases h' : dTopHi with | nil => rw [h'] at hw; simp at hw | cons _ _ => rw [h'] at hw; exact List.mem_cons_of_mem _ hw
        have hw_nhi0 : w ≠ dHi0 := by
          have hnd_hi : dTopHi.Nodup := ((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup hnd_dst
          cases h' : dTopHi with
          | nil => rw [h'] at hw; simp at hw
          | cons _ _ =>
            rw [h'] at hw hnd_hi
            intro he; simp only [dHi0, h', List.headD_cons] at he; exact (List.nodup_cons.mp hnd_hi).1 (he ▸ hw)
        have hw_nlo : w ∉ dTopLo := fun hm => hdTopLo_disj_dTopHi w hm hw_hi
        rw [ho2 w (by simp [hw_nlo, hw_nhi0]),
            ho1 w (by simp [hdrop_ndMid w (List.mem_of_mem_take hw_hi)])]
        exact hz0_drop0 w (List.mem_of_mem_take hw_hi)
      rw [incOop_cancel (tmp2.drop h) dTopHi (by simp [htmp2_len, hdTopHi_len]; clear * - hh; omega) (by omega) h2d _ _ _ htail0,
          addGidney_subGidney_cout_cancel (tmp2.take h) dTopLo cs2b dHi0 h2c
            (by intro e; rw [e] at hdTopLo_len; simp at hdTopLo_len; omega) (by simp [htmp2_len, hdTopLo_len])
            (by rw [hdTopLo_len, hcs2b_len]) _ _ _ hcs2b0 hdHi0_0]
      exact subGidney_addGidney_cancel tmp2 dMid cs2a none (by simpa using h2b)
        (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega) (by omega)
        (by rw [hdMid_len, hcs2a_len]) z0 _ _
        (fun u hu => (List.mem_append.mp (List.mem_of_mem_take hu)).elim (hmk2_p2B st _ hp0 ht3 u) (hz0_drop0 u))
    -- Derive `hb2c_z2` directly from `hz2_ag` + `hb2_cancel` + `hb2_out`!
    have hb2c_z2 : ∀ (my : List Bool),
        (run b2c my z2).phase = z2.phase ∧
        (∀ w, w ∉ dMid ++ dTop → (run b2c my z2).basis w = z2.basis w) := by
      intro my
      have hag := run_agrees_on_wires b2c my z2 z1 (z2.phase ^^ z1.phase)
        (by cases z2.phase <;> cases z1.phase <;> rfl) hz2_ag
      have hz1_ph : z1.phase = z0.phase := by
        dsimp only [z1]; rw [run_take b2 _ _]; exact (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).1
      have hcan_z1 : run b2c my z1 = z0 := hb2_cancel _ my
      refine ⟨?_, fun w hw => ?_⟩
      · have hp := hag.1; rw [hcan_z1, hz1_ph] at hp
        rw [hp]; cases z2.phase <;> cases z0.phase <;> rfl
      · by_cases hwb : w ∈ wires b2c
        · rw [hag.2 w hwb, hcan_z1, hz2_ag w hwb]
          dsimp only [z1]; rw [run_take b2 _ _]
          exact ((hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w hw).symm
        · exact run_preserves_outside b2c my z2 w hwb
    have hconjB := run_conjugate_cancel mk2 b2c cl2 st1 mb (fun x y => hmk2_cancel st1 x y hst1_pool0)
      (hb2c_z2 _).1 (fun w hw => (hb2c_z2 _).2 w (fun hm => hcl2_ndst w hw (hact2_sub_dst w hm)))
    dsimp only at hconjB; rw [← hC2_eq] at hconjB
    refine ⟨hst1_pool0, hst1_take3, ?_⟩
    apply OptSquareCore.state_ext
    · exact hconjB.1.trans hconjA.1
    · intro w
      by_cases hw : w ∈ dst
      · rw [hconjB.2.2 w (fun hcw => hcl2_ndst w hcw hw)]
        change (run b2c ((mb.drop (measurementCount mk2)).take (measurementCount b2c)) z2).basis w = st.basis w
        have hag := run_agrees_on_wires b2c ((mb.drop (measurementCount mk2)).take (measurementCount b2c)) z2 z1
          (z2.phase ^^ z1.phase) (by cases z2.phase <;> cases z1.phase <;> rfl) hz2_ag
        by_cases hwb : w ∈ wires b2c
        · rw [hag.2 w hwb]; dsimp only [z1]; rw [hb2_cancel]; exact hmk2_dst st _ hp0 w hw
        · rw [run_preserves_outside b2c _ z2 w hwb, hz2_dst w hw]
          have h1 := congrArg (fun z => z.basis w) (hb2_cancel ((ma.drop (measurementCount mk2)).take (measurementCount b2)) [])
          dsimp only at h1; rw [run_preserves_outside b2c [] z1 w hwb] at h1
          dsimp only [z1] at h1; rw [h1]; exact hmk2_dst st _ hp0 w hw
      · by_cases hcw : w ∈ wires cl2
        · rw [hconjB.2.1 w hcw, hconjA.2.1 w hcw]
        · rw [hconjB.2.2 w hcw, run_take b2c _ _,
              (hb2c_z2 _).2 w (fun hm => hw (hact2_sub_dst w hm))]
          have hc1 := congrArg (fun z => z.basis w) (hmk2_cancel st1 (mb.take (measurementCount mk2)) [] hst1_pool0)
          dsimp only at hc1; rw [run_preserves_outside cl2 [] z2 w hcw] at hc1
          rw [hc1, hconjA.2.2 w hcw]; dsimp only [z1]
          rw [run_take b2 _ _, (hb2_out z0 _ (hmk2_p2B st _ hp0 ht3) hz0_drop0).2 w (fun hm => hw (hact2_sub_dst w hm))]
          have hc0 := congrArg (fun z => z.basis w) (hmk2_cancel st (ma.take (measurementCount mk2)) [] hp0)
          dsimp only at hc0; rwa [run_preserves_outside cl2 [] z0 w hcw] at hc0
  -- Step 1 cancel: `cS1 ∘ pS1 = id` (streamlined via `run_agrees_on_wires`!)
  have hcan1 : ∀ (st : State) (ma mb : List Bool),
      AllZero pool st.basis → AllZero (dst.take (h + 1) ++ dst.drop (3 * h + 1)) st.basis →
      AllZero pool (run pS1 ma st).basis ∧
      AllZero (dst.take 3) (run pS1 ma st).basis ∧
      AllZero (dst.drop (3 * h + 1)) (run pS1 ma st).basis ∧
      run cS1 mb (run pS1 ma st) = st := by
    intro st ma mb hp0 hbor0
    set tmp1 := pool.take (2 * h - 2)
    set nH1 := nH1Of h
    set p1Held := (pool.drop (2 * h - 2)).take nH1
    set p1Tail := (pool.drop (2 * h - 2)).drop nH1
    set dstBor := dst.take (h + 1) ++ dst.drop (3 * h + 1)
    set p1Body := p1Tail ++ dstBor
    set one1 := p1Body.headD 0; set one2 := (p1Body.drop 1).headD 0
    set cs1 := (p1Body.drop 2).take (2 * h - 1)
    set mk1 := ptriNoTopFullHeldMake a tmp1 p1Held
    set cl1 := ptriNoTopFullHeldClear a tmp1 p1Held
    set b1 := k2Step1BodyMake h tmp1 dst p1Body
    set b1c := k2Step1BodyClear h tmp1 dst p1Body
    have htmp1_len : tmp1.length = 2 * h - 2 := by simp [tmp1]; omega
    have hnd_dst_sp : (dMid ++ dstBor).Nodup := (dst_step3_perm h dst hh hdst).nodup_iff.mpr hnd_dst
    have hp1B_len : 2 * h + 1 ≤ p1Body.length := by simp [p1Body, p1Tail, dstBor, nH1, hdst]; omega
    have hcs1_len : cs1.length = 2 * h - 1 := by simp [cs1]; omega
    have hnd_p_sp : (tmp1 ++ p1Held ++ p1Tail).Nodup :=
      nodup_split3 pool (2 * h - 2) nH1 ((List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd)
    have hnd_p1B : p1Body.Nodup := by
      have hnd_dp : (dst ++ pool).Nodup := by
        simp only [List.append_assoc] at hnd; exact (List.sublist_append_of_sublist_right (List.Sublist.refl _)).nodup hnd
      have hsub : (dstBor ++ p1Tail).Sublist (dst ++ pool) := by
        have hbd : dstBor.Sublist dst := by
          have h1 : dst = dst.take (h + 1) ++ dst.drop (h + 1) := (List.take_append_drop (h + 1) dst).symm
          have h2 : (dst.drop (3 * h + 1)).Sublist (dst.drop (h + 1)) := by
            rw [show 3 * h + 1 = (h + 1) + 2 * h by omega, ← List.drop_drop]; exact List.drop_sublist _ _
          dsimp only [dstBor]
          conv_rhs => rw [h1]
          exact (List.Sublist.refl _).append h2
        exact hbd.append ((List.drop_sublist _ _).trans (List.drop_sublist _ _))
      exact List.perm_append_comm.nodup_iff.mpr (hsub.nodup hnd_dp)
    have hp1B_disj_mid : ∀ w ∈ p1Body, w ∉ dMid := fun w hw hm => by
      rcases List.mem_append.mp hw with hp | hd
      · exact hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_drop hp))
          (List.mem_append_right xs (List.mem_of_mem_drop (List.mem_of_mem_take hm)))
      · exact (List.nodup_append.mp hnd_dst_sp).2.2 w hm w hd rfl
    have ho1o2_cs1 : ([one1, one2] ++ cs1).Nodup :=
      (((List.Sublist.refl _).append (List.take_sublist _ _)).trans (headD_pair_sublist p1Body (by omega))).nodup hnd_p1B
    have ho1o2 : one1 ≠ one2 := by
      have := (List.nodup_cons.mp ((List.sublist_append_left [one1, one2] cs1).nodup ho1o2_cs1)).1
      simpa using this
    have ho1_nmid : one1 ∉ dMid := hp1B_disj_mid one1 (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))
    have ho2_nmid : one2 ∉ dMid := hp1B_disj_mid one2 (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega))
    have hcl1_w : wires cl1 ⊆ (a ++ tmp1 ++ p1Held).toFinset :=
      ptriNoTopFullHeldClear_wires a tmp1 p1Held (by omega) (by rw [ha_len, htmp1_len])
    have hcl1_ndst : ∀ w ∈ wires cl1, w ∉ dst := fun w hw hm =>
      hdisj_dst_xp w hm (by
        have h := List.mem_toFinset.mp (hcl1_w hw)
        simp only [List.mem_append] at h ⊢
        rcases h with (hx | ht) | hp
        · left; exact List.mem_of_mem_take hx
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hp))
    have hact_sub_dst : ∀ w ∈ dLo3 ++ dMid, w ∈ dst := fun w hm => by
      rcases List.mem_append.mp hm with h | h <;> exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    have htake_h1_eq : dst.take (h + 1) = dst.take 3 ++ dLo3 := by
      dsimp only [dLo3]
      conv_lhs => rw [← List.take_append_drop 3 (dst.take (h + 1))]
      rw [List.take_take, Nat.min_eq_left (by clear * - hh; omega), List.drop_take, show h + 1 - 3 = h - 2 by clear * - hh; omega]
    have hnd_bor : dstBor.Nodup := (List.nodup_append.mp hnd_dst_sp).2.1
    have htake3_ndLo3 : ∀ w ∈ dst.take 3, w ∉ dLo3 := fun w hw hlo => by
      have hnd_t : (dst.take 3 ++ dLo3).Nodup := htake_h1_eq ▸ (List.sublist_append_left _ _).nodup hnd_bor
      exact (List.nodup_append.mp hnd_t).2.2 w hw w hlo rfl
    have hdrop_ndLo3 : ∀ w ∈ dst.drop (3 * h + 1), w ∉ dLo3 := fun w hw hlo =>
      (List.nodup_append.mp hnd_bor).2.2 w (by rw [htake_h1_eq]; exact List.mem_append_right _ hlo) w hw rfl
    have htake3_nact : ∀ w ∈ dst.take 3, w ∉ dLo3 ++ dMid := fun w hw hm => by
      rcases List.mem_append.mp hm with hlo | hmid
      · exact htake3_ndLo3 w hw hlo
      · exact (List.nodup_append.mp hnd_dst_sp).2.2 w hmid w (List.mem_append_left _ (by rw [htake_h1_eq]; exact List.mem_append_left _ hw)) rfl
    have hdrop_nact : ∀ w ∈ dst.drop (3 * h + 1), w ∉ dLo3 ++ dMid := fun w hw hm => by
      rcases List.mem_append.mp hm with hlo | hmid
      · exact hdrop_ndLo3 w hw hlo
      · exact (List.nodup_append.mp hnd_dst_sp).2.2 w hmid w (List.mem_append_right _ hw) rfl
    have hdLo3_sub_p1B : ∀ w ∈ dLo3, w ∈ p1Body := fun w hw =>
      List.mem_append_right p1Tail (List.mem_append_left _ (by rw [htake_h1_eq]; exact List.mem_append_right _ hw))
    have hnd_inc1 : ((tmp1.drop 2).take (h - 2) ++ dLo3).Nodup :=
      (((List.take_sublist _ _).trans (List.drop_sublist _ _)).append (List.Sublist.refl dLo3)).nodup h1b
    have hdLo0_mem : dLo3.headD 0 ∈ dLo3 := by simpa using headD_drop_mem dLo3 0 (by omega)
    have ht0_mem : tmp1.headD 0 ∈ tmp1 := by simpa using headD_drop_mem tmp1 0 (by omega)
    have ht1_mem : (tmp1.drop 1).headD 0 ∈ tmp1 := headD_drop_mem tmp1 1 (by omega)
    have ht0_ndLo0 : tmp1.headD 0 ≠ dLo3.headD 0 := fun he =>
      (List.nodup_append.mp h1b).2.2 _ ht0_mem _ hdLo0_mem he
    have ht1_ndLo0 : (tmp1.drop 1).headD 0 ≠ dLo3.headD 0 := fun he =>
      (List.nodup_append.mp h1b).2.2 _ ht1_mem _ hdLo0_mem he
    have hS1_eq : pS1 = mk1 ++ b1 ++ cl1 := by
      simp only [pS1, k2Step1Make, mk1, b1, cl1, tmp1, nH1, p1Held, p1Body, p1Tail, dstBor]; rfl
    have hC1_eq : cS1 = mk1 ++ b1c ++ cl1 := by
      simp only [cS1, k2Step1Clear, mk1, b1c, cl1, tmp1, nH1, p1Held, p1Body, p1Tail, dstBor]; rfl
    have hmk1_cancel : ∀ (t : State) (x y : List Bool), AllZero pool t.basis → run cl1 y (run mk1 x t) = t :=
      fun t x y hp => ptriNoTopFullHeld_cancel a tmp1 p1Held (by omega) (by rw [ha_len, htmp1_len])
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a t x y (fun w hw => hp w (List.mem_of_mem_take hw))
        (fun w hw => hp w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    have hmk1_dst : ∀ (t : State) (x : List Bool), AllZero pool t.basis → ∀ w ∈ dst, (run mk1 x t).basis w = t.basis w := by
      intro t x hp w hw
      obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec a tmp1 p1Held (by omega) (by rw [ha_len, htmp1_len])
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a t x (fun u hu => hp u (List.mem_of_mem_take hu))
        (fun u hu => hp u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      exact ho w (fun hm => hdisj_dst_xp w hw (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with ht | hph
        · right; exact List.mem_of_mem_take ht
        · right; exact List.mem_of_mem_drop (List.mem_of_mem_take hph)))
    have hmk1_p1Tail : ∀ (t : State) (x : List Bool), AllZero pool t.basis → AllZero p1Tail (run mk1 x t).basis := by
      intro t x hp w hpt
      obtain ⟨_, _, ho⟩ := ptriNoTopFullHeld_spec a tmp1 p1Held (by omega) (by rw [ha_len, htmp1_len])
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a t x (fun u hu => hp u (List.mem_of_mem_take hu))
        (fun u hu => hp u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [ho w (fun hm => (List.nodup_append.mp hnd_p_sp).2.2 w hm w hpt rfl)]
      exact hp w (List.mem_of_mem_drop (List.mem_of_mem_drop hpt))
    have hmk1_p1B : ∀ (t : State) (x : List Bool), AllZero pool t.basis → AllZero dstBor t.basis →
        AllZero p1Body (run mk1 x t).basis := fun t x hp hdb w hw =>
      (List.mem_append.mp hw).elim (hmk1_p1Tail t x hp w)
        (fun hbd => (hmk1_dst t x hp w (dst_bor3_mem h dst hbd)).trans (hdb w hbd))
    have hm_x12 : measurementCount [.X one1, .X one2] = 0 := rfl
    have hm_x2 : measurementCount [.X one2] = 0 := rfl
    have hm_x1 : measurementCount [.X one1] = 0 := rfl
    have hm_ccx : measurementCount [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] = 0 := rfl
    have hm_inc : measurementCount (incOopMake ((tmp1.drop 2).take (h - 2)) dLo3) = 0 := by
      have hc := incOopMake_counts ((tmp1.drop 2).take (h - 2)) dLo3 (by simp [htmp1_len, hdLo3_len]; clear * - hh; omega) (by omega)
      simp [progCounts] at hc; exact hc.2.1
    have hb1_pre_out : ∀ (t : State) (x : List Bool), AllZero p1Body t.basis →
        let pre := [.X one1, .X one2] ++ addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++
          [.X one2] ++ subGidney tmp1 dMid cs1 (some one1) none ++ [.X one1]
        (run pre x t).phase = t.phase ∧ (∀ w, w ∉ dMid → (run pre x t).basis w = t.basis w) := by
      intro t x hpB
      simp only [List.append_assoc]
      rw [run_append, hm_x12, List.take_zero, List.drop_zero,
          run_append, run_append, hm_x2, List.take_zero, List.drop_zero,
          run_append, ← run_take [.X one1], hm_x1, List.take_zero]
      set pA := addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none
      set pS := subGidney tmp1 dMid cs1 (some one1) none
      set v1 := run [.X one1, .X one2] [] t
      set v2 := run pA (x.take (measurementCount pA)) v1
      set v3 := run [.X one2] [] v2
      set v4 := run pS ((x.drop (measurementCount pA)).take (measurementCount pS)) v3
      set v5 := run [.X one1] [] v4
      have hcs1_0 : AllZero cs1 v1.basis := fun w hw => by
        have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        dsimp only [v1, run]; rw [writeBit_ne _ h2, writeBit_ne _ h1]
        exact hpB w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
      obtain ⟨hp3, _, ho3⟩ := addGidney_spec (tmp1.drop h ++ [one1, one2]) dMid cs1 none none (by simpa using h1c)
        (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega)
        (by simp [htmp1_len, hdMid_len]; clear * - hh; omega) (by rw [hdMid_len, hcs1_len]) v1 (x.take (measurementCount pA)) hcs1_0 (fun _ h => nomatch h)
      have hcs1_0b : AllZero cs1 v3.basis := fun w hw => by
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        dsimp only [v3, run]; rw [writeBit_ne _ h2]; dsimp only [v2, pA]; rw [ho3 w (by simp [hp1B_disj_mid w hwp])]; exact hcs1_0 w hw
      obtain ⟨hp5, _, ho5⟩ := subGidney_spec tmp1 dMid cs1 (some one1) none (by simpa using h1d)
        (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega)
        (by omega) (by rw [hdMid_len, hcs1_len]) v3 ((x.drop (measurementCount pA)).take (measurementCount pS)) hcs1_0b (fun _ h => nomatch h)
      change v5.phase = t.phase ∧ ∀ w, w ∉ dMid → v5.basis w = t.basis w
      refine ⟨hp5.trans hp3, fun w hw => ?_⟩
      by_cases h1 : w = one1
      · subst h1
        dsimp only [v5, run]; rw [writeBit_self]; dsimp only [v4, pS]; rw [ho5 one1 (by simp [ho1_nmid])]
        dsimp only [v3, run]; rw [writeBit_ne _ ho1o2]; dsimp only [v2, pA]; rw [ho3 one1 (by simp [ho1_nmid])]
        dsimp only [v1, run]; rw [writeBit_ne _ ho1o2, writeBit_self, Bool.not_not]
      · by_cases h2 : w = one2
        · subst h2
          dsimp only [v5, run]; rw [writeBit_ne _ h1]; dsimp only [v4, pS]; rw [ho5 one2 (by simp [ho2_nmid])]
          dsimp only [v3, run]; rw [writeBit_self]; dsimp only [v2, pA]; rw [ho3 one2 (by simp [ho2_nmid])]
          dsimp only [v1, run]; rw [writeBit_self, writeBit_ne _ (Ne.symm ho1o2), Bool.not_not]
        · dsimp only [v5, run]; rw [writeBit_ne _ h1]; dsimp only [v4, pS]; rw [ho5 w (by simp [hw])]
          dsimp only [v3, run]; rw [writeBit_ne _ h2]; dsimp only [v2, pA]; rw [ho3 w (by simp [hw])]
          dsimp only [v1, run]; rw [writeBit_ne _ h2, writeBit_ne _ h1]
    have hb1_out : ∀ (t : State) (x : List Bool), AllZero p1Body t.basis →
        (run b1 x t).phase = t.phase ∧ (∀ w, w ∉ dLo3 ++ dMid → (run b1 x t).basis w = t.basis w) := by
      intro t x hpB
      set pre := [.X one1, .X one2] ++ addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none ++
        [.X one2] ++ subGidney tmp1 dMid cs1 (some one1) none ++ [.X one1]
      have hb1_sp : b1 = pre ++ [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] ++
          incOopMake ((tmp1.drop 2).take (h - 2)) dLo3 := by
        dsimp only [b1, pre]; unfold k2Step1BodyMake; simp only [List.append_assoc]; rfl
      rw [hb1_sp, run_append, run_append, ← run_take [.CCX _ _ _], hm_ccx, List.take_zero]
      set mPre := (x.take (measurementCount (pre ++ [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)]))).take (measurementCount pre)
      obtain ⟨hp_pre, ho_pre⟩ := hb1_pre_out t mPre hpB
      have htail0 : AllZero dLo3.tail (run [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] [] (run pre mPre t)).basis := fun w hw => by
        have hw_lo : w ∈ dLo3 := by cases h' : dLo3 with | nil => rw [h'] at hw; simp at hw | cons _ _ => rw [h'] at hw; exact List.mem_cons_of_mem _ hw
        have hw_n0 : w ≠ dLo3.headD 0 := by
          have hnd_d : dLo3.Nodup := (List.sublist_append_right tmp1 dLo3).nodup h1b
          cases h' : dLo3 with
          | nil => rw [h'] at hw; simp at hw
          | cons x' rs' =>
            rw [h'] at hw hnd_d
            intro he; simp only [List.headD_cons] at he; exact (List.nodup_cons.mp hnd_d).1 (he ▸ hw)
        simp only [run, writeBit_ne _ hw_n0]
        rw [ho_pre w (hp1B_disj_mid w (hdLo3_sub_p1B w hw_lo))]; exact hpB w (hdLo3_sub_p1B w hw_lo)
      obtain ⟨hp_inc, _, ho_inc⟩ := incOopMake_spec ((tmp1.drop 2).take (h - 2)) dLo3
        (by simp [htmp1_len, hdLo3_len]; clear * - hh; omega) (by omega) hnd_inc1
        (run [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] [] (run pre mPre t))
        (x.drop (measurementCount (pre ++ [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)]))) htail0
      refine ⟨hp_inc.trans hp_pre, fun w hw => ?_⟩
      have hnl : w ∉ dLo3 := fun hm => hw (by simp [hm])
      have hnm : w ∉ dMid := fun hm => hw (by simp [hm])
      have hne0 : w ≠ dLo3.headD 0 := fun he => hnl (he ▸ hdLo0_mem)
      rw [ho_inc w hnl]; simp only [run, writeBit_ne _ hne0]; exact ho_pre w hnm
    set z0 := run mk1 (ma.take (measurementCount mk1)) st
    have hb1_cancel : ∀ x y, run b1c y (run b1 x z0) = z0 := by
      intro x y
      dsimp only [b1, b1c, k2Step1BodyMake, k2Step1BodyClear]
      simp only [List.append_assoc]
      -- Peel `b1` into 7 stages
      rw [run_append [.X one1, .X one2], hm_x12, List.take_zero, List.drop_zero,
          run_append (addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none),
          run_append [.X one2], hm_x2, List.take_zero, List.drop_zero,
          run_append (subGidney tmp1 dMid cs1 (some one1) none),
          run_append [.X one1], hm_x1, List.take_zero, List.drop_zero,
          run_append [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)], hm_ccx, List.take_zero, List.drop_zero]
      -- Peel `b1c` into 7 stages
      rw [run_append (incOopClear ((tmp1.drop 2).take (h - 2)) dLo3),
          run_append [.measureX (dLo3.headD 0) [] [.CZ (tmp1.headD 0) ((tmp1.drop 1).headD 0)]],
          run_append [.X one1], hm_x1, List.take_zero, List.drop_zero,
          run_append (addGidney tmp1 dMid cs1 (some one1) none),
          run_append [.X one2], hm_x2, List.take_zero, List.drop_zero,
          run_append (subGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none)]
      have hx1_inv : ∀ (q : State), run [.X one1] [] (run [.X one1] [] q) = q := fun q => by
        apply OptSquareCore.state_ext
        · rfl
        intro w; by_cases h1 : w = one1 <;> simp [run, h1, writeBit_self, writeBit_ne]
      have hx2_inv : ∀ (q : State), run [.X one2] [] (run [.X one2] [] q) = q := fun q => by
        apply OptSquareCore.state_ext
        · rfl
        intro w; by_cases h2 : w = one2 <;> simp [run, h2, writeBit_self, writeBit_ne]
      have hx12_inv : ∀ (m : List Bool) (q : State), run [.X one1, .X one2] m (run [.X one1, .X one2] [] q) = q := fun m q => by
        rw [← run_take [.X one1, .X one2] m, hm_x12, List.take_zero]
        apply OptSquareCore.state_ext
        · rfl
        intro w; by_cases h1 : w = one1
        · subst h1; simp [run, writeBit_ne _ ho1o2, writeBit_self]
        · by_cases h2 : w = one2
          · subst h2; simp [run, writeBit_self, writeBit_ne _ h1]
          · simp [run, writeBit_ne _ h1, writeBit_ne _ h2]
      set mA := x.take (measurementCount (addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none))
      set mS := (x.drop (measurementCount (addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none))).take (measurementCount (subGidney tmp1 dMid cs1 (some one1) none))
      set q1 := run [.X one1, .X one2] [] z0
      set q2 := run (addGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none) mA q1
      set q3 := run [.X one2] [] q2
      set q4 := run (subGidney tmp1 dMid cs1 (some one1) none) mS q3
      set q5 := run [.X one1] [] q4
      have hcs1_0a : AllZero cs1 q1.basis := fun w hw => by
        have h1 : w ≠ one1 := fun he => (List.nodup_cons.mp ho1o2_cs1).1 (by rw [← he]; simp [hw])
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        dsimp only [q1, z0, run]; rw [writeBit_ne _ h2, writeBit_ne _ h1]; exact hmk1_p1B st _ hp0 hbor0 w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
      obtain ⟨_, _, ho2⟩ := addGidney_spec (tmp1.drop h ++ [one1, one2]) dMid cs1 none none (by simpa using h1c)
        (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega)
        (by simp [htmp1_len, hdMid_len]; clear * - hh; omega) (by rw [hdMid_len, hcs1_len]) q1 mA hcs1_0a (fun _ h => nomatch h)
      have hcs1_0b : AllZero cs1 q3.basis := fun w hw => by
        have h2 : w ≠ one2 := fun he => (List.nodup_cons.mp (List.nodup_cons.mp ho1o2_cs1).2).1 (by rw [← he]; simp [hw])
        have hwp : w ∈ p1Body := List.mem_of_mem_drop (List.mem_of_mem_take hw)
        simp only [q3, run, writeBit_ne _ h2]; rw [ho2 w (by simp [hp1B_disj_mid w hwp])]; exact hcs1_0a w hw
      obtain ⟨_, _, ho4⟩ := subGidney_spec tmp1 dMid cs1 (some one1) none (by simpa using h1d)
        (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega)
        (by omega) (by rw [hdMid_len, hcs1_len]) q3 mS hcs1_0b (fun _ h => nomatch h)
      have hq5_dLo30 : AllZero dLo3 q5.basis := fun w hw => by
        have hwp : w ∈ p1Body := hdLo3_sub_p1B w hw
        have hnm : w ∉ dMid := hp1B_disj_mid w hwp
        by_cases h1 : w = one1
        · subst h1
          dsimp only [q5, run]; rw [writeBit_self]; dsimp only [q4]; rw [ho4 one1 (by simp [ho1_nmid])]
          dsimp only [q3, run]; rw [writeBit_ne _ ho1o2]; dsimp only [q2]; rw [ho2 one1 (by simp [ho1_nmid])]
          dsimp only [q1, z0, run]; rw [writeBit_ne _ ho1o2, writeBit_self, Bool.not_not]
          exact hmk1_p1B st _ hp0 hbor0 one1 hwp
        · by_cases h2 : w = one2
          · subst h2
            dsimp only [q5, run]; rw [writeBit_ne _ h1]; dsimp only [q4]; rw [ho4 one2 (by simp [ho2_nmid])]
            dsimp only [q3, run]; rw [writeBit_self]; dsimp only [q2]; rw [ho2 one2 (by simp [ho2_nmid])]
            dsimp only [q1, z0, run]; rw [writeBit_self, writeBit_ne _ (Ne.symm ho1o2), Bool.not_not]
            exact hmk1_p1B st _ hp0 hbor0 one2 hwp
          · dsimp only [q5, run]; rw [writeBit_ne _ h1]; dsimp only [q4]; rw [ho4 w (by simp [hnm])]
            dsimp only [q3, run]; rw [writeBit_ne _ h2]; dsimp only [q2]; rw [ho2 w (by simp [hnm])]
            dsimp only [q1, z0, run]; rw [writeBit_ne _ h2, writeBit_ne _ h1]
            exact hmk1_p1B st _ hp0 hbor0 w hwp
      have hq6_tail0 : AllZero dLo3.tail (run [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] [] q5).basis := fun w hw => by
        have hw_lo : w ∈ dLo3 := by cases h' : dLo3 with | nil => rw [h'] at hw; simp at hw | cons _ _ => rw [h'] at hw; exact List.mem_cons_of_mem _ hw
        have hw_n0 : w ≠ dLo3.headD 0 := by
          have hnd_d : dLo3.Nodup := (List.sublist_append_right tmp1 dLo3).nodup h1b
          cases h' : dLo3 with
          | nil => rw [h'] at hw; simp at hw
          | cons x' rs' =>
            rw [h'] at hw hnd_d
            intro he; simp only [List.headD_cons] at he; exact (List.nodup_cons.mp hnd_d).1 (he ▸ hw)
        simp only [run, writeBit_ne _ hw_n0, hq5_dLo30 w hw_lo]
      have hccx_cancel : ∀ mx, run [.measureX (dLo3.headD 0) [] [.CZ (tmp1.headD 0) ((tmp1.drop 1).headD 0)]] mx
          (run [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] [] q5) = q5 := fun mx => by
        rw [run_measureX_cz _ _ _ ht0_ndLo0 ht1_ndLo0 _ mx (by
          simp only [run, writeBit_self, writeBit_ne _ ht0_ndLo0, writeBit_ne _ ht1_ndLo0, hq5_dLo30 _ hdLo0_mem, Bool.false_xor])]
        apply OptSquareCore.state_ext
        · rfl
        · intro w; by_cases hw : w = dLo3.headD 0
          · subst hw; simp only [run, writeBit_self, hq5_dLo30 _ hdLo0_mem]
          · simp only [run, writeBit_ne _ hw]
      change run [.X one1, .X one2] _ (run (subGidney (tmp1.drop h ++ [one1, one2]) dMid cs1 none none) _
        (run [.X one2] [] (run (addGidney tmp1 dMid cs1 (some one1) none) _
          (run [.X one1] [] (run [.measureX (dLo3.headD 0) [] [.CZ (tmp1.headD 0) ((tmp1.drop 1).headD 0)]] _
            (run (incOopClear ((tmp1.drop 2).take (h - 2)) dLo3) _
              (run (incOopMake ((tmp1.drop 2).take (h - 2)) dLo3) _
                (run [.CCX (tmp1.headD 0) ((tmp1.drop 1).headD 0) (dLo3.headD 0)] [] q5)))))))) = z0
      rw [incOop_cancel ((tmp1.drop 2).take (h - 2)) dLo3 (by simp [htmp1_len, hdLo3_len]; clear * - hh; omega) (by omega) hnd_inc1 _ _ _ hq6_tail0,
          hccx_cancel]
      dsimp only [q5, q4]
      rw [hx1_inv,
          subGidney_addGidney_cancel tmp1 dMid cs1 (some one1) (by simpa using h1d)
            (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega)
            (by omega) (by rw [hdMid_len, hcs1_len]) q3 mS _ hcs1_0b]
      dsimp only [q3, q2]
      rw [hx2_inv,
          addGidney_subGidney_cancel (tmp1.drop h ++ [one1, one2]) dMid cs1 none (by simpa using h1c)
            (by intro e; rw [e] at hdMid_len; simp at hdMid_len; omega)
            (by simp [htmp1_len, hdMid_len]; clear * - hh; omega) (by rw [hdMid_len, hcs1_len]) q1 mA _ hcs1_0a]
      exact hx12_inv _ z0
    set st1 := run pS1 ma st
    have hconjA := run_conjugate_cancel mk1 b1 cl1 st ma (fun x y => hmk1_cancel st x y hp0)
      (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).1
      (fun w hw => (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w (fun hm => hcl1_ndst w hw (hact_sub_dst w hm)))
    dsimp only at hconjA; rw [← hS1_eq] at hconjA
    have hst1_pool0 : AllZero pool st1.basis := fun w hw => by
      have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
      by_cases hcw : w ∈ wires cl1
      · exact (hconjA.2.1 w hcw).trans (hp0 w hw)
      · rw [hconjA.2.2 w hcw, run_take b1 _ _, (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w (fun hm => hndst (hact_sub_dst w hm))]
        have hc := congrArg (fun z => z.basis w) (hmk1_cancel st (ma.take (measurementCount mk1)) [] hp0)
        dsimp only at hc; rw [run_preserves_outside cl1 [] z0 w hcw] at hc
        exact hc.trans (hp0 w hw)
    have hst1_take3 : AllZero (dst.take 3) st1.basis := fun w hw => by
      have hcw : w ∉ wires cl1 := fun hc => hcl1_ndst w hc (List.mem_of_mem_take hw)
      rw [hconjA.2.2 w hcw, run_take b1 _ _, (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w (htake3_nact w hw)]
      exact hmk1_p1B st _ hp0 hbor0 w (List.mem_append_right p1Tail (List.mem_append_left _ (by rw [htake_h1_eq]; exact List.mem_append_left _ hw)))
    have hst1_drop0 : AllZero (dst.drop (3 * h + 1)) st1.basis := fun w hw => by
      have hcw : w ∉ wires cl1 := fun hc => hcl1_ndst w hc (List.mem_of_mem_drop hw)
      rw [hconjA.2.2 w hcw, run_take b1 _ _, (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w (hdrop_nact w hw)]
      exact hmk1_p1B st _ hp0 hbor0 w (List.mem_append_right p1Tail (List.mem_append_right _ hw))
    have htmp1_eq : ∀ w ∈ tmp1, (run mk1 (mb.take (measurementCount mk1)) st1).basis w = z0.basis w := by
      have ha_eq : regValue a st1.basis = regValue a st.basis :=
        regValue_congr a _ _ (fun w hw => by
          have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [List.mem_of_mem_take hw])
          by_cases hcw : w ∈ wires cl1
          · exact hconjA.2.1 w hcw
          · rw [hconjA.2.2 w hcw, run_take b1 _ _, (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w (fun hm => hndst (hact_sub_dst w hm))]
            have hc := congrArg (fun z => z.basis w) (hmk1_cancel st (ma.take (measurementCount mk1)) [] hp0)
            dsimp only at hc; rwa [run_preserves_outside cl1 [] z0 w hcw] at hc)
      obtain ⟨_, hv1, _⟩ := ptriNoTopFullHeld_spec a tmp1 p1Held (by omega) (by rw [ha_len, htmp1_len])
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st (ma.take (measurementCount mk1))
        (fun u hu => hp0 u (List.mem_of_mem_take hu)) (fun u hu => hp0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      obtain ⟨_, hv2, _⟩ := ptriNoTopFullHeld_spec a tmp1 p1Held (by omega) (by rw [ha_len, htmp1_len])
        (by rw [ha_len]; simp [p1Held, nH1]; omega) h1a st1 (mb.take (measurementCount mk1))
        (fun u hu => hst1_pool0 u (List.mem_of_mem_take hu)) (fun u hu => hst1_pool0 u (List.mem_of_mem_drop (List.mem_of_mem_take hu)))
      rw [ha_eq] at hv2; dsimp only [z0, mk1] at hv1 hv2 ⊢
      exact regValue_inj tmp1 _ _ (by omega)
    set z1 := run b1 ((ma.drop (measurementCount mk1)).take (measurementCount b1)) z0
    set z2 := run mk1 (mb.take (measurementCount mk1)) st1
    have hz2_dst : ∀ w ∈ dst, z2.basis w = z1.basis w := fun w hw => by
      dsimp only [z2, z1, z0]
      rw [hmk1_dst st1 _ hst1_pool0 w hw]; exact hconjA.2.2 w (fun hcw => hcl1_ndst w hcw hw)
    have hz2_ag : ∀ w ∈ wires b1c, z2.basis w = z1.basis w := by
      intro w hw
      have hb1c_w : wires b1c ⊆ (tmp1 ++ dst ++ p1Tail).toFinset := by
        have hp1B_sub : ∀ u ∈ p1Body, (u ∈ tmp1 ∨ u ∈ dst) ∨ u ∈ p1Tail := fun u hu =>
          (List.mem_append.mp hu).elim (fun hpt => Or.inr hpt) (fun hbd => Or.inl (Or.inr (dst_bor3_mem h dst hbd)))
        intro u hu; simp only [b1c, k2Step1BodyClear, wires_append, Finset.mem_union] at hu
        simp only [List.mem_toFinset, List.mem_append]
        rcases hu with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
        · have hm := List.mem_toFinset.mp (incOopClear_wires _ _ h1)
          simp only [List.mem_append] at hm
          rcases hm with ht | hd
          · left; left; exact List.mem_of_mem_drop (List.mem_of_mem_take ht)
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
        · simp only [wires, Instr.wires, correctionWires, List.foldl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false, or_assoc] at h2
          rcases h2 with rfl | rfl | rfl
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hdLo0_mem)
          · left; left; exact ht0_mem
          · left; left; exact ht1_mem
        · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h3
          subst h3; exact hp1B_sub _ (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))
        · have hm := List.mem_toFinset.mp (addGidney_wires tmp1 dMid cs1 (some one1) none h4)
          simp only [List.mem_append, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil, or_false] at hm
          rcases hm with ((ht | hd) | hc) | rfl
          · left; left; exact ht
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
          · exact hp1B_sub _ (List.mem_of_mem_drop (List.mem_of_mem_take hc))
          · exact hp1B_sub _ (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))
        · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h5
          subst h5; exact hp1B_sub _ (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega))
        · have hm := List.mem_toFinset.mp (subGidney_wires (tmp1.drop h ++ [one1, one2]) dMid cs1 none none h6)
          simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Option.toList_none, List.append_nil] at hm
          rcases hm with ((ht | (rfl | rfl)) | hd) | hc
          · left; left; exact List.mem_of_mem_drop ht
          · exact hp1B_sub _ (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))
          · exact hp1B_sub _ (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega))
          · left; right; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)
          · exact hp1B_sub _ (List.mem_of_mem_drop (List.mem_of_mem_take hc))
        · simp only [wires, Instr.wires, List.foldl, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, or_false] at h7
          rcases h7 with rfl | rfl
          · exact hp1B_sub _ (by simpa [one1] using headD_drop_mem p1Body 0 (by clear * - hh hp1B_len; omega))
          · exact hp1B_sub _ (headD_drop_mem p1Body 1 (by clear * - hh hp1B_len; omega))
      have hm := List.mem_toFinset.mp (hb1c_w hw)
      simp only [List.mem_append] at hm
      rcases hm with (ht | hd) | hpT
      · dsimp only [z2, z1]
        rw [htmp1_eq w ht, run_take b1 _ _]
        exact ((hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w
          (fun hact => hdisj_dst_xp w (hact_sub_dst w hact) (by simp [List.mem_of_mem_take ht]))).symm
      · exact hz2_dst w hd
      · dsimp only [z2, z1]
        rw [hmk1_p1Tail st1 _ hst1_pool0 w hpT, run_take b1 _ _,
            (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w
              (fun hact => hdisj_pool_xd w (List.mem_of_mem_drop (List.mem_of_mem_drop hpT)) (List.mem_append_right xs (hact_sub_dst w hact))),
            hmk1_p1Tail st _ hp0 w hpT]
    have hb1c_z2 : ∀ (my : List Bool),
        (run b1c my z2).phase = z2.phase ∧
        (∀ w, w ∉ dLo3 ++ dMid → (run b1c my z2).basis w = z2.basis w) := by
      intro my
      have hag := run_agrees_on_wires b1c my z2 z1 (z2.phase ^^ z1.phase)
        (by cases z2.phase <;> cases z1.phase <;> rfl) hz2_ag
      have hz1_ph : z1.phase = z0.phase := by
        dsimp only [z1]; rw [run_take b1 _ _]; exact (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).1
      have hcan_z1 : run b1c my z1 = z0 := hb1_cancel _ my
      refine ⟨?_, fun w hw => ?_⟩
      · have hp := hag.1; rw [hcan_z1, hz1_ph] at hp
        rw [hp]; cases z2.phase <;> cases z0.phase <;> rfl
      · by_cases hwb : w ∈ wires b1c
        · rw [hag.2 w hwb, hcan_z1, hz2_ag w hwb]
          dsimp only [z1]; rw [run_take b1 _ _]
          exact ((hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w hw).symm
        · exact run_preserves_outside b1c my z2 w hwb
    have hconjB := run_conjugate_cancel mk1 b1c cl1 st1 mb (fun x y => hmk1_cancel st1 x y hst1_pool0)
      (hb1c_z2 _).1 (fun w hw => (hb1c_z2 _).2 w (fun hm => hcl1_ndst w hw (hact_sub_dst w hm)))
    dsimp only at hconjB; rw [← hC1_eq] at hconjB
    refine ⟨hst1_pool0, hst1_take3, hst1_drop0, ?_⟩
    apply OptSquareCore.state_ext
    · exact hconjB.1.trans hconjA.1
    · intro w
      by_cases hw : w ∈ dst
      · rw [hconjB.2.2 w (fun hcw => hcl1_ndst w hcw hw)]
        change (run b1c ((mb.drop (measurementCount mk1)).take (measurementCount b1c)) z2).basis w = st.basis w
        have hag := run_agrees_on_wires b1c ((mb.drop (measurementCount mk1)).take (measurementCount b1c)) z2 z1
          (z2.phase ^^ z1.phase) (by cases z2.phase <;> cases z1.phase <;> rfl) hz2_ag
        by_cases hwb : w ∈ wires b1c
        · rw [hag.2 w hwb]; dsimp only [z1]; rw [hb1_cancel]; exact hmk1_dst st _ hp0 w hw
        · rw [run_preserves_outside b1c _ z2 w hwb, hz2_dst w hw]
          have h1 := congrArg (fun z => z.basis w) (hb1_cancel ((ma.drop (measurementCount mk1)).take (measurementCount b1)) [])
          dsimp only at h1; rw [run_preserves_outside b1c [] z1 w hwb] at h1
          dsimp only [z1] at h1; rw [h1]; exact hmk1_dst st _ hp0 w hw
      · by_cases hcw : w ∈ wires cl1
        · rw [hconjB.2.1 w hcw, hconjA.2.1 w hcw]
        · rw [hconjB.2.2 w hcw, run_take b1c _ _,
              (hb1c_z2 _).2 w (fun hm => hw (hact_sub_dst w hm))]
          have hc1 := congrArg (fun z => z.basis w) (hmk1_cancel st1 (mb.take (measurementCount mk1)) [] hst1_pool0)
          dsimp only at hc1; rw [run_preserves_outside cl1 [] z2 w hcw] at hc1
          rw [hc1, hconjA.2.2 w hcw]; dsimp only [z1]
          rw [run_take b1 _ _, (hb1_out z0 _ (hmk1_p1B st _ hp0 hbor0)).2 w (fun hm => hw (hact_sub_dst w hm))]
          have hc0 := congrArg (fun z => z.basis w) (hmk1_cancel st (ma.take (measurementCount mk1)) [] hp0)
          dsimp only at hc0; rwa [run_preserves_outside cl1 [] z0 w hcw] at hc0
  -- Telescope all 4 steps!
  have hs1_inv := hcan1 s3 m1' [] hs3_pool0 hs3_bor0
  have hs2_inv := hcan2 s1 m2' [] hs1_inv.1 hs1_inv.2.1 hs1_inv.2.2.1
  rw [List.append_assoc, List.append_assoc, run_append]
  rw [hcan4 s2 m4 _ hs2_inv.2.1 hs2_inv.1, run_append]
  dsimp only [s2]
  rw [(hcan2 s1 m2' _ hs1_inv.1 hs1_inv.2.1 hs1_inv.2.2.1).2.2, run_append]
  dsimp only [s1]
  rw [(hcan1 s3 m1' _ hs3_pool0 hs3_bor0).2.2.2]
  exact hcan3 _

/-- Exact `k2HeldV3Clear_spec` derived from `k2HeldV3Make_spec` + `k2HeldV3_cancel`. -/
theorem k2HeldV3Clear_spec (h : Nat) (xs dst pool : List Wire)
    (hh : 6 ≤ h) (hxs : xs.length = 2 * h) (hdst : dst.length = 4 * h)
    (hpool : k2PoolNeed h ≤ pool.length) (hnd : (xs ++ dst ++ pool).Nodup)
    (s : State) (m : List Bool)
    (hval : regValue dst s.basis = regValue xs s.basis * regValue xs s.basis)
    (hpool0 : AllZero pool s.basis) :
    let out := run (k2HeldV3Clear xs dst pool) m s
    out.phase = s.phase ∧
    AllZero dst out.basis ∧
    AllZero pool out.basis ∧
    (∀ w, w ∉ dst → out.basis w = s.basis w) := by
  have hdisj_dst_xp : ∀ w ∈ dst, w ∉ xs ++ pool := fun w hw hm => by
    have hperm : List.Perm ((xs ++ pool) ++ dst) (xs ++ dst ++ pool) := by
      simp only [List.append_assoc]; exact List.Perm.append_left xs List.perm_append_comm
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hm w hw rfl
  set s0 : State := ⟨s.phase, fun w => if w ∈ dst then false else s.basis w⟩
  have hs0_dst0 : AllZero dst s0.basis := fun w hw => by simp [s0, hw]
  have hs0_pool0 : AllZero pool s0.basis := fun w hw => by
    have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
    simp [s0, hndst, hpool0 w hw]
  have hs0_xs : regValue xs s0.basis = regValue xs s.basis :=
    regValue_congr xs _ _ (fun w hw => by
      have hndst : w ∉ dst := fun hm => hdisj_dst_xp w hm (by simp [hw])
      simp [s0, hndst])
  obtain ⟨hp, hmv, _, hout⟩ := k2HeldV3Make_spec h xs dst pool hh hxs hdst hpool hnd s0 [] hs0_dst0 hs0_pool0
  have hmk_eq_s : run (k2HeldV3Make xs dst pool) [] s0 = s := by
    apply OptSquareCore.state_ext
    · exact hp
    · intro w
      by_cases hw : w ∈ dst
      · rw [hs0_xs] at hmv
        exact regValue_inj dst _ _ (hmv.trans hval.symm) w hw
      · rw [hout w hw]; simp [s0, hw]
  have hclr := k2HeldV3_cancel h xs dst pool hh hxs hdst hpool hnd s0 [] m hs0_dst0 hs0_pool0
  rw [hmk_eq_s] at hclr
  rw [hclr]
  exact ⟨rfl, hs0_dst0, hs0_pool0, fun w hw => by simp [s0, hw]⟩

end ECDSAAdd.Entrant.OptSquareK2

end
