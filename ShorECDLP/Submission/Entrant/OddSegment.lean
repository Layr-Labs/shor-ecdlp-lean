import ShorECDLP.Submission.Entrant.ECDSAAdd.Part4

set_option Elab.async false

/-! ### Prefix1590 -/
section Prefix1590Section

/-
Prefix1590 first-packet compression and G0 carry-loan lemmas for ShorECDLP.
Ported from Apache-2.0 ecdsafail-lean (cryptography.consulting attribution).
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

open ECDSAAdd ECDSAAdd.Frontier

section
namespace ECDSAAdd.Entrant.CodecBitSliceVerify
open ECDSAAdd Arithmetic
open MeasuredCodec5 (bitsOf bitRun corrSim)
set_option maxRecDepth 30000
set_option maxHeartbeats 400000
abbrev Cols := List Nat
def get (s : Cols) (q : Wire) : Nat := (s[q]?).getD 0
def step (mask : Nat) (i : Instr) (s : Cols) : Cols :=
  match i with
  | .X t => s.set t (get s t ^^^ mask)
  | .CX c t => s.set t (get s t ^^^ get s c)
  | .CCX a b t => s.set t (get s t ^^^ (get s a &&& get s b))
  | .measureX t _ _ => s.set t 0
def corr : List Correction → Cols → Nat
  | [], _ => 0
  | .Z t::cs, s => get s t ^^^ corr cs s
  | .CZ a b::cs, s => (get s a &&& get s b) ^^^ corr cs s
def safeStep (i : Instr) (s : Cols) : Bool :=
  match i with
  | .measureX t c0 c1 =>
      let z := s.set t 0
      (corr c0 z == 0) && (corr c1 z == get s t)
  | _ => true
def eval (mask : Nat) : Program → Cols → Bool × Cols
  | [], s => (true,s)
  | i::p,s => let rest:=eval mask p (step mask i s); (safeStep i s && rest.1, rest.2)


def Rel (s : Cols) (x row : Nat) : Prop := ∀ q : Wire, x.testBit q=(get s q).testBit row

theorem get_set (s : Cols) (t v : Nat) (ht : t<s.length) (q : Nat) :
    get (s.set t v) q=if q=t then v else get s q := by
  simp only [get,List.getElem?_set]
  by_cases h:q=t
  · subst q; simp [ht]
  · simp [h,Ne.symm h]

theorem flip_bit (x t q : Nat) :
    (x ^^^ 2^t).testBit q=if q=t then !x.testBit q else x.testBit q := by
  have h:=congrFun (MeasuredCodec5.bitsOf_flip x t) q
  by_cases hq:q=t
  · subst q; simp
  · simpa [MeasuredCodec5.bitsOf,writeBit,Function.update_of_ne hq,hq] using h

theorem clear_bit (x t q : Nat) :
    (MeasuredCodec5.clear x t).testBit q=if q=t then false else x.testBit q := by
  have h:=congrFun (MeasuredCodec5.bitsOf_clear x t) q
  by_cases hq:q=t
  · subst q; simpa [MeasuredCodec5.bitsOf,writeBit] using h
  · simpa [MeasuredCodec5.bitsOf,writeBit,Function.update_of_ne hq,hq] using h

theorem rel_xor (s : Cols) (x row t v : Nat) (ht:t<s.length) (hr:Rel s x row) :
    Rel (s.set t (get s t ^^^ v)) (if v.testBit row then x ^^^ 2^t else x) row := by
  intro q
  rw [get_set s t _ ht q]
  by_cases hq:q=t
  · subst q
    cases hv:v.testBit row <;> simp [hv,Nat.testBit_xor,flip_bit,hr t]
  · cases hv:v.testBit row <;> simp [hv,hq,Ne.symm hq,flip_bit,hr q]

theorem rel_clear (s : Cols) (x row t : Nat) (ht:t<s.length) (hr:Rel s x row) :
    Rel (s.set t 0) (MeasuredCodec5.clear x t) row := by
  intro q
  rw [get_set s t _ ht q,clear_bit]
  by_cases hq:q=t <;> simp [hq,hr q]

def target : Instr→Nat
  | .X t => t
  | .CX _ t => t
  | .CCX _ _ t => t
  | .measureX t _ _ => t

theorem length_step (mask : Nat) (i : Instr) (s : Cols) : (step mask i s).length=s.length := by
  cases i <;> simp [step]

theorem step_rel (mask row : Nat) (hm:mask.testBit row=true) (i : Instr)
    (s : Cols) (x : Nat) (ht:target i<s.length) (hr:Rel s x row) :
    Rel (step mask i s) (MeasuredCodec5.bitStep i x) row := by
  cases i with
  | X t => simpa only [step,MeasuredCodec5.bitStep,hm,if_true] using rel_xor s x row t mask ht hr
  | CX a t =>
    simpa only [step,MeasuredCodec5.bitStep,hr a] using rel_xor s x row t (get s a) ht hr
  | CCX a b t =>
    simpa only [step,MeasuredCodec5.bitStep,Nat.testBit_and,hr a,hr b] using
      rel_xor s x row t (get s a &&& get s b) ht hr
  | measureX t c0 c1 => exact rel_clear s x row t ht hr



theorem corr_rel (cs : List Correction) (s : Cols) (x row : Nat) (hr:Rel s x row) :
    (corr cs s).testBit row=corrSim cs false x := by
  induction cs with
  | nil => simp [corr,MeasuredCodec5.corrSim]
  | cons i cs ih =>
    cases i with
    | Z t =>
      change (get s t ^^^ corr cs s).testBit row=corrSim cs (false ^^ x.testBit t) x
      rw [Nat.testBit_xor,MeasuredCodec5.corrSim_xor]
      simp only [Bool.false_xor,←hr t,ih]
    | CZ a b =>
      change ((get s a &&& get s b) ^^^ corr cs s).testBit row=
        corrSim cs (false ^^ (x.testBit a && x.testBit b)) x
      rw [Nat.testBit_xor,MeasuredCodec5.corrSim_xor,Nat.testBit_and]
      simp only [Bool.false_xor,←hr a,←hr b,ih]

theorem safeStep_sound (i : Instr) (s : Cols) (x row : Nat) (ht:target i<s.length)
    (hr:Rel s x row) (hs:safeStep i s=true) : MeasuredCodec5.safeStep i x=true := by
  cases i with
  | X t => rfl
  | CX a t => rfl
  | CCX a b t => rfl
  | measureX t c0 c1 =>
    have hc:=rel_clear s x row t ht hr
    have h0:=corr_rel c0 (s.set t 0) (MeasuredCodec5.clear x t) row hc
    have h1:=corr_rel c1 (s.set t 0) (MeasuredCodec5.clear x t) row hc
    have parts: corr c0 (s.set t 0)=0 ∧ corr c1 (s.set t 0)=get s t := by
      simpa only [safeStep,Bool.and_eq_true,beq_iff_eq] using hs
    rw [parts.1] at h0
    rw [parts.2] at h1
    simp only [MeasuredCodec5.safeStep,←h0,←h1,←hr t,Nat.zero_testBit,BEq.rfl,Bool.and_self]

theorem eval_sound (mask row : Nat) (hm:mask.testBit row=true) (P : Program)
    (s : Cols) (x : Nat) (bound:∀i∈P,target i<s.length) (hr:Rel s x row)
    (hs:(eval mask P s).1=true) :
    MeasuredCodec5.safe P x=true ∧ Rel (eval mask P s).2 (bitRun P x) row := by
  induction P generalizing s x with
  | nil => exact ⟨rfl,hr⟩
  | cons i P ih =>
    have parts:safeStep i s=true ∧ (eval mask P (step mask i s)).1=true := by
      simpa only [eval,Bool.and_eq_true] using hs
    have hi:=bound i (by simp)
    have hr':=step_rel mask row hm i s x hi hr
    have hb:∀j∈P,target j<(step mask i s).length := by
      intro j hj
      rw [length_step]
      exact bound j (by simp [hj])
    have rest:=ih (step mask i s) (MeasuredCodec5.bitStep i x) hb hr' parts.2
    refine ⟨?_,rest.2⟩
    simp only [MeasuredCodec5.safe,Bool.and_eq_true]
    exact ⟨safeStep_sound i s x row hi hr parts.1,rest.1⟩



def packBits : List Bool→Nat
  | [] => 0
  | b::bs => Nat.bit b (packBits bs)

theorem pack_testBit (bs : List Bool) (r : Nat) :
    (packBits bs).testBit r=(bs[r]?).getD false := by
  induction bs generalizing r with
  | nil => simp [packBits]
  | cons b bs ih =>
    cases r with
    | zero => cases b <;> simp [packBits,Nat.bit,Nat.testBit_zero]
    | succ r => simpa only [packBits,Nat.testBit_bit_succ,List.getElem?_cons_succ] using ih r

theorem pack_rows (xs : List Nat) (q r : Nat) :
    (packBits (xs.map (fun x=>x.testBit q))).testBit r=((xs[r]?).getD 0).testBit q := by
  rw [pack_testBit,List.getElem?_map]
  cases h:xs[r]? <;> simp



end ECDSAAdd.Entrant.CodecBitSliceVerify
end

section
namespace ECDSAAdd.Entrant.WireColumns
open ECDSAAdd
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def corrections : List Correction → Nat
  | [] => 0
  | .Z a :: cs => 2^a ||| corrections cs
  | .CZ a b :: cs => 2^a ||| (2^b ||| corrections cs)
def instruction : Instr → Nat
  | .X a => 2^a
  | .CX a b => 2^a ||| 2^b
  | .CCX a b c => 2^a ||| (2^b ||| 2^c)
  | .measureX a u v => (2^a ||| corrections u) ||| corrections v
def circuit : Program → Nat
  | [] => 0
  | i :: p => instruction i ||| circuit p
theorem correction_bit (cs : List Correction) (q : Wire) :
    (corrections cs).testBit q=true ↔ q∈correctionWires cs := by
  induction cs with
  | nil => simp [corrections,correctionWires]
  | cons i cs ih =>
    cases i <;> simp [corrections,correctionWires,Nat.testBit_or,Nat.testBit_two_pow,ih] <;> grind
theorem instruction_bit (i : Instr) (q : Wire) : (instruction i).testBit q=true ↔ q∈i.wires := by
  cases i <;> simp [instruction,Instr.wires,Nat.testBit_or,Nat.testBit_two_pow,correction_bit,or_assoc] <;> grind
theorem circuit_bit (p : Program) (q : Wire) : (circuit p).testBit q=true ↔ q∈wires p := by
  induction p with
  | nil => simp [circuit,wires]
  | cons i p ih => simp [circuit,wires,Nat.testBit_or,instruction_bit,ih]
theorem range_eq (p : Program) (w : Nat) (ok : circuit p = 2^w-1) : wires p = Finset.range w := by
  ext q
  rw [←circuit_bit,ok,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Finset.mem_range]
end ECDSAAdd.Entrant.WireColumns
end

section
namespace ECDSAAdd.Entrant.ParityCodec5New
open Arithmetic Challenge RecordedQuantum Baselines
open MeasuredCodec5 (bitsOf legal local_word bitRun legalNat safe run_sim sim_safe)

def twist : Program := [.X 9,.CX 8 9]
def untwist : Program := [.CX 8 9,.X 9]
def encode : Program := twist ++ MeasuredCodec5.encode
def decode : Program := MeasuredCodec5.decode ++ untwist
abbrev legalAt := MeasuredCodec5.legalAt

def rawParity (s : BasisState) : Bool := s 1 ^^ s 3 ^^ s 5 ^^ s 7 ^^ s 9
def payloadParity (s : BasisState) : Bool :=
  s 0 ^^ s 1 ^^ s 2 ^^ s 3 ^^ s 4 ^^ s 6 ^^ s 7 ^^ s 8

theorem twist_phase (s : State) (m : List Bool) : (run twist m s).phase=s.phase := rfl

theorem twist_basis (s : State) (m : List Bool) :
    (run twist m s).basis=writeBit s.basis 9 (!s.basis 9 ^^ s.basis 8) := by
  simp [twist,run,writeBit,Function.update]

theorem twist_roundtrip (s : State) (m n : List Bool) :
    run untwist n (run twist m s)=s := by
  cases s with
  | mk ph b =>
    apply State.extensionality
    · rfl
    · funext q
      by_cases hq:q=9
      · subst q; simp [twist,untwist,run,writeBit,Function.update]
      · simp [twist,untwist,run,writeBit,Function.update,hq]

theorem twist_legal (s : State) (m : List Bool) (h : legal s.basis) :
    legal (run twist m s).basis := by
  intro i hi
  rw [twist_basis]
  interval_cases i
  · simpa [MeasuredCodec5.pair,writeBit,Function.update] using h 0 (by decide)
  · simpa [MeasuredCodec5.pair,writeBit,Function.update] using h 1 (by decide)
  · simpa [MeasuredCodec5.pair,writeBit,Function.update] using h 2 (by decide)
  · simpa [MeasuredCodec5.pair,writeBit,Function.update] using h 3 (by decide)
  · have hh:=h 4 (by decide)
    cases a:s.basis 8 <;> cases b:s.basis 9 <;>
      simp_all [MeasuredCodec5.pair,writeBit,Function.update]

theorem encode_correct (s : State) (m : List Bool) (h : legal s.basis) :
    (run encode m s).phase=s.phase ∧ (run encode m s).basis 5=false ∧
    (run encode m s).basis 9=false := by
  have hh:=MeasuredCodec5.encode_correct (run twist [] s) m (twist_legal s [] h)
  simpa only [encode,run_append,show measurementCount twist=0 from rfl,
    List.take_zero,List.drop_zero,twist_phase] using hh

theorem roundtrip (s : State) (mE mD : List Bool) (h : legal s.basis) :
    run decode mD (run encode mE s)=s := by
  simp only [encode,decode,run_append,show measurementCount twist=0 from rfl,
    List.take_zero,List.drop_zero]
  rw [MeasuredCodec5.roundtrip _ _ _ (twist_legal s [] h),twist_roundtrip]







theorem support_exact : wires encode=Finset.range 10 ∧ wires decode=Finset.range 10 := by
  simp only [encode,decode,wires_append,MeasuredCodec5.support_exact.1,MeasuredCodec5.support_exact.2]
  decide

theorem support : wires encode⊆Finset.range 10 ∧ wires decode⊆Finset.range 10 := by
  rw [support_exact.1,support_exact.2]
  exact ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩

theorem counts : toffoliCount encode=9 ∧ measurementCount encode=4 ∧
    toffoliCount decode=11 ∧ measurementCount decode=2 := by
  simp only [encode,decode,toffoliCount_append,measurementCount_append]
  simpa [twist,untwist,toffoliCount,measurementCount] using MeasuredCodec5.counts

theorem slots : gateSlots encode=144 ∧ gateSlots decode=142 := by
  rw [encode,decode,gateSlots_append,gateSlots_append,MeasuredCodec5.slots.1,MeasuredCodec5.slots.2]
  decide

theorem physical : GatePhysical encode ∧ GatePhysical decode := by
  have ht:GatePhysical twist := by simp [GatePhysical,twist,PhysicalInstr,ProperGate]
  have hu:GatePhysical untwist := by simp [GatePhysical,untwist,PhysicalInstr,ProperGate]
  exact ⟨(gatePhysical_append _ _).mpr ⟨ht,MeasuredCodec5.physical.1⟩,
    (gatePhysical_append _ _).mpr ⟨MeasuredCodec5.physical.2,hu⟩⟩

end ECDSAAdd.Entrant.ParityCodec5New
end

section
namespace ECDSAAdd.Entrant.G0CarryLoan5
open Arithmetic RecordedQuantum Challenge Baselines
attribute [local irreducible] run wires

def expose (j g : Wire) : Program := [.CX j g,.X g]
def restore (j g : Wire) : Program := [.X g,.CX j g]
def program (j g carry : Wire) (P : Program) : Program :=
  expose j g++renameProgram (Equiv.swap carry g) P++restore j g

private theorem pull_swap_clean (a b : Wire) (s : State)
    (ha : s.basis a=false) (hb : s.basis b=false) : pullState (Equiv.swap a b) s=s := by
  apply State.extensionality
  · rfl
  · funext q
    change s.basis (Equiv.swap a b q)=s.basis q
    by_cases qa : q=a
    · subst q; simp only [Equiv.swap_apply_left,ha,hb]
    by_cases qb : q=b
    · subst q; simp only [Equiv.swap_apply_right,ha,hb]
    rw [Equiv.swap_apply_of_ne_of_ne qa qb]

private theorem pull_swap_invol (a b : Wire) (s : State) :
    pullState (Equiv.swap a b) (pullState (Equiv.swap a b) s)=s := by
  apply State.extensionality
  · rfl
  · funext q
    change s.basis (Equiv.swap a b (Equiv.swap a b q))=s.basis q
    rw [Equiv.swap_apply_self]

private theorem rebind_swap_run (a b : Wire) (P : Program) (s : State) (m : List Bool)
    (ha : s.basis a=false) (hb : s.basis b=false)
    (oa : (run P m s).basis a=false) (ob : (run P m s).basis b=false) :
    run (renameProgram (Equiv.swap a b) P) m s=run P m s := by
  have eq:=ECDSAAdd.run_rename (Equiv.swap a b) (Equiv.swap a b).injective P m s
  rw [pull_swap_clean a b s ha hb,←pull_swap_clean a b (run P m s) oa ob] at eq
  have both:=congrArg (pullState (Equiv.swap a b)) eq
  simpa only [pull_swap_invol] using both

theorem first_complement (g s : Bool)
    (legal : g.toNat+2*s.toNat<3) (nonzero : g=true ∨ s=true) : g= !s := by
  cases g <;> cases s <;> simp_all

theorem run_write_outside (P : Program) (g : Wire) (off : g∉wires P)
    (s : State) (m : List Bool) (v : Bool) :
    run P m ⟨s.phase,writeBit s.basis g v⟩=
      ⟨(run P m s).phase,writeBit (run P m s).basis g v⟩ := by
  let t : State := ⟨s.phase,writeBit s.basis g v⟩
  have agrees := pool_run_agrees P (wires P) (Finset.Subset.refl _) m t s rfl (by
    intro q hq
    have ne : q≠g := fun eq => off (eq ▸ hq)
    simp only [t,writeBit,Function.update_of_ne ne])
  apply State.extensionality
  · exact agrees.1
  · funext q
    change (run P m t).basis q=writeBit (run P m s).basis g v q
    by_cases eq : q=g
    · subst q
      simpa only [t,writeBit,Function.update_self] using run_preserves_outside P m t g off
    have update : writeBit (run P m s).basis g v q=(run P m s).basis q := by
      simp only [writeBit,Function.update_of_ne eq]
    rw [update]
    by_cases used : q∈wires P
    · exact agrees.2 q used
    · have left := run_preserves_outside P m t q used
      have right := run_preserves_outside P m s q used
      have middle : t.basis q=s.basis q := by
        simp only [t,writeBit,Function.update_of_ne eq]
      exact left.trans (middle.trans right.symm)

theorem expose_run (j g : Wire) (s : State) (m : List Bool) :
    run (expose j g) m s=⟨s.phase,writeBit s.basis g (!(s.basis g ^^ s.basis j))⟩ := by
  apply State.extensionality
  · simp only [expose,run]
  · funext q
    by_cases eq : q=g
    · subst q; simp [expose,run,writeBit]
    · simp [expose,run,writeBit,eq]

theorem restore_run (j g : Wire) (ne : j≠g) (s : State) (m : List Bool) :
    run (restore j g) m s=⟨s.phase,writeBit s.basis g ((!s.basis g) ^^ s.basis j)⟩ := by
  apply State.extensionality
  · simp only [restore,run]
  · funext q
    by_cases eq : q=g
    · subst q; simp [restore,run,writeBit,ne]
    · simp [restore,run,writeBit,ne,eq]

/-- Complete-State equality for each arbitrary record tape.
Legality and the nonzero first trit are not inferred from an arbitrary frame. -/
theorem run_eq (j g carry : Wire) (P : Program) (s : State) (m : List Bool)
    (jg : j≠g) (cg : carry≠g)
    (off : g∉wires P) (keep : (run P m s).basis j=s.basis j)
    (clean : s.basis carry=false) (out : (run P m s).basis carry=false)
    (legal : (s.basis g).toNat+2*(s.basis j).toNat<3)
    (nonzero : s.basis g=true ∨ s.basis j=true) :
    run (program j g carry P) m s=run P m s := by
  have complement := first_complement (s.basis g) (s.basis j) legal nonzero
  let t : State := ⟨s.phase,writeBit s.basis g false⟩
  have start : run (expose j g) m s=t := by
    rw [expose_run,complement]
    cases bit : s.basis j <;> simp [t]
  have shifted : run P m t=
      ⟨(run P m s).phase,writeBit (run P m s).basis g false⟩ :=
    run_write_outside P g off s m false
  have tc : t.basis carry=false := by simp only [t,writeBit,Function.update_of_ne cg,clean]
  have tg : t.basis g=false := by simp only [t,writeBit,Function.update_self]
  have oc : (run P m t).basis carry=false := by
    rw [shifted]
    simp only [writeBit,Function.update_of_ne cg,out]
  have og : (run P m t).basis g=false :=
    (run_preserves_outside P m t g off).trans tg
  have rebound := rebind_swap_run carry g P t m tc tg oc og
  have finish : run (restore j g) (m.drop (measurementCount P)) (run P m t)=run P m s := by
    rw [shifted,restore_run j g jg]
    have target : (run P m s).basis g= !((run P m s).basis j) :=
      (run_preserves_outside P m s g off).trans (complement.trans (congrArg Bool.not keep.symm))
    apply State.extensionality
    · rfl
    · funext q
      by_cases eq : q=g
      · subst q
        simp only [writeBit,Function.update_self,Function.update_of_ne jg,
          Bool.not_false,Bool.true_xor,target]
      · simp only [writeBit,Function.update_of_ne eq]
  have em : measurementCount (expose j g)=0 := rfl
  have count := (renameProgram_counts (Equiv.swap carry g) P).2
  have reboundTake : run (renameProgram (Equiv.swap carry g) P)
      (m.take (measurementCount P)) t=run P m t := by
    rw [←count,run_take]
    exact rebound
  simp only [program,List.append_assoc,run_append,em,List.take_zero,List.drop_zero,
    count]
  have begin0 : run (expose j g) [] s=t := by
    rw [←run_take (expose j g) m s,em,List.take_zero] at start
    exact start
  rw [begin0,reboundTake]
  exact finish

theorem counts (j g carry : Wire) (P : Program) :
    toffoliCount (program j g carry P)=toffoliCount P ∧
      measurementCount (program j g carry P)=measurementCount P := by
  have old:=renameProgram_counts (Equiv.swap carry g) P
  simpa only [program,expose,restore,toffoliCount_append,measurementCount_append,
    toffoliCount,measurementCount,Nat.zero_add,Nat.add_zero] using old

theorem slots (j g carry : Wire) (P : Program) :
    gateSlots (program j g carry P)=gateSlots P+4 := by
  simp only [program,expose,restore,gateSlots_append,Baselines.rename_gateSlots,
    gateSlots_cons,gateSlots_nil,instructionSlots]
  omega

theorem physical (j g carry : Wire) (P : Program) (jg : j≠g) (hp : GatePhysical P) :
    GatePhysical (program j g carry P) := by
  have a : GatePhysical (expose j g) := by simp [expose,GatePhysical,PhysicalInstr,ProperGate,jg]
  have b : GatePhysical (restore j g) := by simp [restore,GatePhysical,PhysicalInstr,ProperGate,jg]
  simpa only [program,gatePhysical_append] using And.intro
    (And.intro a (gatePhysical_rename _ (Equiv.swap carry g).injective _ hp)) b

theorem support (j g carry : Wire) (P : Program) :
    wires (program j g carry P)⊆{j,g}∪(wires P).image (Equiv.swap carry g) := by
  simp [program,expose,restore,wires_append,renameProgram_support,wires,Instr.wires]

theorem avoids_carry (j g carry : Wire) (P : Program)
    (cj : carry≠j) (cg : carry≠g) (off : g∉wires P) :
    carry∉wires (program j g carry P) := by
  intro used
  rcases Finset.mem_union.mp (support j g carry P used) with h|h
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact h.elim cj cg
  · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    have same : a=g := (Equiv.swap carry g).injective (eq.trans (Equiv.swap_apply_right carry g).symm)
    exact off (same ▸ ha)

theorem support_to (j g carry : Wire) (P : Program) (S : Finset Wire)
    (old : wires P⊆S) (hj : j∈S) (hg : g∈S)
    (cj : carry≠j) (cg : carry≠g) (off : g∉wires P) :
    wires (program j g carry P)⊆S.erase carry := by
  intro q used
  have away : q≠carry := fun eq => avoids_carry j g carry P cj cg off (eq ▸ used)
  refine Finset.mem_erase.mpr ⟨away,?_⟩
  rcases Finset.mem_union.mp (support j g carry P used) with h|h
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    by_cases ac : a=carry
    · subst a; simpa only [Equiv.swap_apply_left] using hg
    have ag : a≠g := fun eq => off (eq ▸ ha)
    simpa only [Equiv.swap_apply_of_ne_of_ne ac ag] using old ha

/-- A caller can use its old full frame without unfolding the concrete program. -/
theorem pair_frame_eq (r y : List Wire) (origin : BasisState) (I V A B : Nat)
    (j g carry : Wire) (P : Program)
    (jg : j≠g) (cg : carry≠g)
    (ja : j∉r ∧ j∉y) (ga : g∉r ∧ g∉y) (ca : carry∉r ∧ carry∉y)
    (off : g∉wires P) (zero : origin carry=false)
    (legal : (origin g).toNat+2*(origin j).toNat<3)
    (nonzero : origin g=true ∨ origin j=true)
    (correct : Triple (PairFrame r y origin I V) P (PairFrame r y origin A B))
    (s : State) (m : List Bool) (input : PairFrame r y origin I V s.basis) :
    run (program j g carry P) m s=run P m s := by
  have output:=correct s m input
  have ji:=input.2.2 j ja.1 ja.2
  have gi:=input.2.2 g ga.1 ga.2
  apply run_eq j g carry P s m jg cg off
  · exact (output.2.2.2 j ja.1 ja.2).trans ji.symm
  · exact (input.2.2 carry ca.1 ca.2).trans zero
  · exact (output.2.2.2 carry ca.1 ca.2).trans zero
  · simpa only [gi,ji] using legal
  · simpa only [gi,ji] using nonzero

theorem pair_frame (r y : List Wire) (origin : BasisState) (I V A B : Nat)
    (j g carry : Wire) (P : Program)
    (jg : j≠g) (cg : carry≠g)
    (ja : j∉r ∧ j∉y) (ga : g∉r ∧ g∉y) (ca : carry∉r ∧ carry∉y)
    (off : g∉wires P) (zero : origin carry=false)
    (legal : (origin g).toNat+2*(origin j).toNat<3)
    (nonzero : origin g=true ∨ origin j=true)
    (correct : Triple (PairFrame r y origin I V) P (PairFrame r y origin A B)) :
    Triple (PairFrame r y origin I V) (program j g carry P) (PairFrame r y origin A B) := by
  intro s m input
  rw [pair_frame_eq r y origin I V A B j g carry P jg cg ja ga ca off zero legal nonzero correct s m input]
  exact correct s m input

end ECDSAAdd.Entrant.G0CarryLoan5
end

section
namespace ECDSAAdd.Entrant.Prefix1590Codec
open Arithmetic Challenge RecordedQuantum Baselines
open MeasuredCodec5 (bitsOf bitRun safe run_sim sim_safe)

def rawWords : List Nat := [2, 6, 9, 10, 18, 22, 25, 26, 34, 37, 38, 42, 66, 70, 73, 74, 82, 86, 89, 90, 98, 101, 102, 106, 130, 134, 137, 138, 146, 149, 150, 153, 154, 162, 166, 169, 170, 258, 262, 265, 266, 274, 278, 281, 282, 290, 293, 294, 298, 322, 326, 329, 330, 338, 341, 342, 345, 346, 354, 357, 358, 361, 362, 386, 390, 393, 394, 402, 405, 406, 409, 410, 418, 422, 425, 426, 514, 518, 521, 522, 530, 534, 537, 538, 546, 549, 550, 554, 578, 582, 585, 586, 594, 597, 598, 601, 602, 610, 613, 614, 617, 618, 642, 646, 649, 650, 658, 662, 665, 666, 674, 678, 681, 682]

/-- Compact payload masks, in local ports [0,1,2,3,4,6,7,8]. -/
def canonicalCodes : List Nat := [2, 4, 6, 7, 9, 10, 12, 18, 20, 23, 24, 27, 28, 29, 31, 34, 36, 38, 39, 41, 42, 44, 50, 52, 55, 56, 59, 60, 61, 66, 68, 71, 73, 74, 76, 82, 83, 84, 87, 88, 92, 95, 98, 100, 103, 105, 106, 108, 109, 114, 115, 116, 119, 120, 123, 124, 127, 130, 132, 134, 135, 137, 138, 140, 146, 148, 151, 152, 155, 156, 157, 162, 164, 166, 167, 169, 170, 172, 173, 178, 179, 180, 183, 184, 185, 188, 189, 194, 196, 199, 201, 202, 204, 205, 210, 211, 212, 215, 216, 217, 220, 221, 226, 228, 230, 231, 233, 234, 236, 242, 244, 247, 248, 252]

def rawCodeOf (b : BasisState) : Nat :=
  MeasuredCodec5.pack10 (b 0) (b 1) (b 2) (b 3) (b 4)
    (b 5) (b 6) (b 7) (b 8) (b 9)

def codeOf (b : BasisState) : Nat :=
  MeasuredCodec5.pack10 (b 0) (b 1) (b 2) (b 3) (b 4)
    (b 6) (b 7) (b 8) false false

                                                     
abbrev label := MeasuredCodec5.label

theorem rawCodeOf_lt (b : BasisState) : rawCodeOf b<1024 :=
  MeasuredCodec5.pack10_lt _ _ _ _ _ _ _ _ _ _

theorem rawCodeOf_testBit (b : BasisState) (q : Nat) (hq : q<10) :
    (rawCodeOf b).testBit q=b q := by
  rw [rawCodeOf,MeasuredCodec5.pack10_bits _ _ _ _ _ _ _ _ _ _ q hq]
  interval_cases q <;> simp [MeasuredCodec5.raw]

private theorem codeOf_congr (a b : BasisState) (h : ∀q<10,a q=b q) : codeOf a=codeOf b := by
  simp only [codeOf,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide)]






private theorem local_model (P : Program) (hs : wires P⊆Finset.range 10)
    (s : State) (m : List Bool) (hp : safe P (rawCodeOf s.basis)=true) :
    (run P m s).phase=s.phase ∧ ∀q<10,(run P m s).basis q=
      bitsOf (bitRun P (rawCodeOf s.basis)) q := by
  let x := rawCodeOf s.basis
  have agree := pool_run_agrees P (Finset.range 10) hs m s ⟨s.phase,bitsOf x⟩ rfl
    (fun q hq => (rawCodeOf_testBit s.basis q (Finset.mem_range.mp hq)).symm)
  have modeled := run_sim P m s.phase x
  rw [sim_safe P x hp m s.phase] at modeled
  refine ⟨agree.1.trans ?_,?_⟩
  · rw [modeled]
  · intro q hq
    exact (agree.2 q (Finset.mem_range.mpr hq)).trans
      (congrArg (fun t : State => t.basis q) modeled)

private theorem local_model_at (P : Program) (hs : wires P⊆Finset.range 10)
    (s : State) (m : List Bool) (x : Nat) (hx : ∀q<10,s.basis q=bitsOf x q)
    (hp : safe P x=true) :
    (run P m s).phase=s.phase ∧ ∀q<10,(run P m s).basis q=bitsOf (bitRun P x) q := by
  have agree := pool_run_agrees P (Finset.range 10) hs m s ⟨s.phase,bitsOf x⟩ rfl
    (fun q hq => hx q (Finset.mem_range.mp hq))
  have modeled := run_sim P m s.phase x
  rw [sim_safe P x hp m s.phase] at modeled
  refine ⟨agree.1.trans ?_,?_⟩
  · rw [modeled]
  · intro q hq
    exact (agree.2 q (Finset.mem_range.mpr hq)).trans
      (congrArg (fun t : State => t.basis q) modeled)

def good (x : Nat) : Prop := safe ParityCodec5New.encode x=true ∧ (bitRun ParityCodec5New.encode x).testBit 5=false ∧ (bitRun ParityCodec5New.encode x).testBit 9=false ∧ codeOf (bitsOf (bitRun ParityCodec5New.encode x))∈canonicalCodes
instance good_decidable (x : Nat) : Decidable (good x) := by unfold good; infer_instance

theorem member_block_0 : ∀ x ∈ ([2, 6, 9, 10]:List Nat), good x := by
  decide +kernel

theorem member_block_1 : ∀ x ∈ ([18, 22, 25, 26]:List Nat), good x := by
  decide +kernel

theorem member_block_2 : ∀ x ∈ ([34, 37, 38, 42]:List Nat), good x := by
  decide +kernel

theorem member_block_3 : ∀ x ∈ ([66, 70, 73, 74]:List Nat), good x := by
  decide +kernel

theorem member_block_4 : ∀ x ∈ ([82, 86, 89, 90]:List Nat), good x := by
  decide +kernel

theorem member_block_5 : ∀ x ∈ ([98, 101, 102, 106]:List Nat), good x := by
  decide +kernel

theorem member_block_6 : ∀ x ∈ ([130, 134, 137, 138]:List Nat), good x := by
  decide +kernel

theorem member_block_7 : ∀ x ∈ ([146, 149, 150, 153]:List Nat), good x := by
  decide +kernel

theorem member_block_8 : ∀ x ∈ ([154, 162, 166, 169]:List Nat), good x := by
  decide +kernel

theorem member_block_9 : ∀ x ∈ ([170, 258, 262, 265]:List Nat), good x := by
  decide +kernel

theorem member_block_10 : ∀ x ∈ ([266, 274, 278, 281]:List Nat), good x := by
  decide +kernel

theorem member_block_11 : ∀ x ∈ ([282, 290, 293, 294]:List Nat), good x := by
  decide +kernel

theorem member_block_12 : ∀ x ∈ ([298, 322, 326, 329]:List Nat), good x := by
  decide +kernel

theorem member_block_13 : ∀ x ∈ ([330, 338, 341, 342]:List Nat), good x := by
  decide +kernel

theorem member_block_14 : ∀ x ∈ ([345, 346, 354, 357]:List Nat), good x := by
  decide +kernel

theorem member_block_15 : ∀ x ∈ ([358, 361, 362, 386]:List Nat), good x := by
  decide +kernel

theorem member_block_16 : ∀ x ∈ ([390, 393, 394, 402]:List Nat), good x := by
  decide +kernel

theorem member_block_17 : ∀ x ∈ ([405, 406, 409, 410]:List Nat), good x := by
  decide +kernel

theorem member_block_18 : ∀ x ∈ ([418, 422, 425, 426]:List Nat), good x := by
  decide +kernel

theorem member_block_19 : ∀ x ∈ ([514, 518, 521, 522]:List Nat), good x := by
  decide +kernel

theorem member_block_20 : ∀ x ∈ ([530, 534, 537, 538]:List Nat), good x := by
  decide +kernel

theorem member_block_21 : ∀ x ∈ ([546, 549, 550, 554]:List Nat), good x := by
  decide +kernel

theorem member_block_22 : ∀ x ∈ ([578, 582, 585, 586]:List Nat), good x := by
  decide +kernel

theorem member_block_23 : ∀ x ∈ ([594, 597, 598, 601]:List Nat), good x := by
  decide +kernel

theorem member_block_24 : ∀ x ∈ ([602, 610, 613, 614]:List Nat), good x := by
  decide +kernel

theorem member_block_25 : ∀ x ∈ ([617, 618, 642, 646]:List Nat), good x := by
  decide +kernel

theorem member_block_26 : ∀ x ∈ ([649, 650, 658, 662]:List Nat), good x := by
  decide +kernel

theorem member_block_27 : ∀ x ∈ ([665, 666, 674, 678]:List Nat), good x := by
  decide +kernel

theorem member_block_28 : ∀ x ∈ ([681, 682]:List Nat), good x := by
  decide +kernel

theorem finite_raw_regular : ∀x<1024,x∈rawWords →
    safe ParityCodec5New.encode x=true ∧ (bitRun ParityCodec5New.encode x).testBit 5=false ∧ (bitRun ParityCodec5New.encode x).testBit 9=false ∧ codeOf (bitsOf (bitRun ParityCodec5New.encode x))∈canonicalCodes := by
  intro x _ hx
  have casesX : x∈([2, 6, 9, 10]:List Nat) ∨ x∈([18, 22, 25, 26]:List Nat) ∨ x∈([34, 37, 38, 42]:List Nat) ∨ x∈([66, 70, 73, 74]:List Nat) ∨ x∈([82, 86, 89, 90]:List Nat) ∨ x∈([98, 101, 102, 106]:List Nat) ∨ x∈([130, 134, 137, 138]:List Nat) ∨ x∈([146, 149, 150, 153]:List Nat) ∨ x∈([154, 162, 166, 169]:List Nat) ∨ x∈([170, 258, 262, 265]:List Nat) ∨ x∈([266, 274, 278, 281]:List Nat) ∨ x∈([282, 290, 293, 294]:List Nat) ∨ x∈([298, 322, 326, 329]:List Nat) ∨ x∈([330, 338, 341, 342]:List Nat) ∨ x∈([345, 346, 354, 357]:List Nat) ∨ x∈([358, 361, 362, 386]:List Nat) ∨ x∈([390, 393, 394, 402]:List Nat) ∨ x∈([405, 406, 409, 410]:List Nat) ∨ x∈([418, 422, 425, 426]:List Nat) ∨ x∈([514, 518, 521, 522]:List Nat) ∨ x∈([530, 534, 537, 538]:List Nat) ∨ x∈([546, 549, 550, 554]:List Nat) ∨ x∈([578, 582, 585, 586]:List Nat) ∨ x∈([594, 597, 598, 601]:List Nat) ∨ x∈([602, 610, 613, 614]:List Nat) ∨ x∈([617, 618, 642, 646]:List Nat) ∨ x∈([649, 650, 658, 662]:List Nat) ∨ x∈([665, 666, 674, 678]:List Nat) ∨ x∈([681, 682]:List Nat) := by
    simpa only [rawWords,List.mem_cons,List.not_mem_nil,or_false,or_assoc] using hx
  rcases casesX with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28
  · exact member_block_0 x h0
  · exact member_block_1 x h1
  · exact member_block_2 x h2
  · exact member_block_3 x h3
  · exact member_block_4 x h4
  · exact member_block_5 x h5
  · exact member_block_6 x h6
  · exact member_block_7 x h7
  · exact member_block_8 x h8
  · exact member_block_9 x h9
  · exact member_block_10 x h10
  · exact member_block_11 x h11
  · exact member_block_12 x h12
  · exact member_block_13 x h13
  · exact member_block_14 x h14
  · exact member_block_15 x h15
  · exact member_block_16 x h16
  · exact member_block_17 x h17
  · exact member_block_18 x h18
  · exact member_block_19 x h19
  · exact member_block_20 x h20
  · exact member_block_21 x h21
  · exact member_block_22 x h22
  · exact member_block_23 x h23
  · exact member_block_24 x h24
  · exact member_block_25 x h25
  · exact member_block_26 x h26
  · exact member_block_27 x h27
  · exact member_block_28 x h28

private theorem raw_to_codes (P : Program) (hs : wires P⊆Finset.range 10)
    (finite : ∀x<1024,x∈rawWords → safe P x=true ∧
      (bitRun P x).testBit 5=false ∧ (bitRun P x).testBit 9=false ∧
      codeOf (bitsOf (bitRun P x))∈canonicalCodes)
    (s : State) (m : List Bool) (member : rawCodeOf s.basis∈rawWords) :
    (run P m s).basis 5=false ∧ (run P m s).basis 9=false ∧
      codeOf (run P m s).basis∈canonicalCodes := by
  have f := finite (rawCodeOf s.basis) (rawCodeOf_lt s.basis) member
  have model := local_model P hs s m f.1
  refine ⟨(model.2 5 (by decide)).trans f.2.1,
    (model.2 9 (by decide)).trans f.2.2.1,?_⟩
  rw [codeOf_congr _ _ model.2]
  exact f.2.2.2

theorem raw_to_canonical_regular (s : State) (m : List Bool) (member : rawCodeOf s.basis∈rawWords) :
    (run ParityCodec5New.encode m s).basis 5=false ∧
    (run ParityCodec5New.encode m s).basis 9=false ∧
    codeOf (run ParityCodec5New.encode m s).basis∈canonicalCodes :=
  raw_to_codes _ ParityCodec5New.support.1 finite_raw_regular s m member

def codeAt (f : Fin 10→Wire) (b : BasisState) : Nat := codeOf (fun q => b (label f q))
                                                                                                

end ECDSAAdd.Entrant.Prefix1590Codec
end

section
namespace ECDSAAdd.Entrant.FourScratchPrefix
open Arithmetic Challenge RecordedQuantum Baselines MappedCompressed
open MeasuredCodec5 (bitsOf bitRun safe run_sim sim_safe)
open Prefix1590Codec (rawCodeOf rawCodeOf_lt rawCodeOf_testBit codeOf canonicalCodes)
/-! Canonical-history codec: reversible quadratic preprocessing and a
low-cost Boolean recovery function.  The finite kernel checks below certify phase,
workspace restoration, the 114-code restriction, and the inverse on that domain. -/
def V : Program := [
  .CX 4 2,
  .CX 4 1,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 2 8,
  .CX 2 6,
  .CX 2 0,
  .CX 1 8,
  .CX 1 6,
  .CX 1 3,
  .CX 1 2,
  .CX 1 0,
  .CX 0 8,
  .CX 0 6,
  .CX 0 2,
  .CCX 0 1 2,
  .CX 0 2,
  .CX 0 6,
  .CX 0 8,
  .CX 1 0,
  .CX 1 2,
  .CX 1 3,
  .CX 1 6,
  .CX 1 8,
  .CX 2 0,
  .CX 2 6,
  .CX 2 8,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 4 1,
  .CX 4 2,
  .CX 8 3,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 4 6,
  .CX 4 3,
  .CX 4 2,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 0 8,
  .CX 0 7,
  .CX 0 4,
  .CX 2 0,
  .CX 0 2,
  .CX 2 0,
  .CCX 0 1 2,
  .CX 2 0,
  .CX 0 2,
  .CX 2 0,
  .CX 0 4,
  .CX 0 7,
  .CX 0 8,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 3,
  .CX 4 6,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 3,
  .CX 1 4,
  .CX 1 7,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 6 4,
  .CX 6 3,
  .CX 4 2,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 5,
  .CX 1 2,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 4 2,
  .CX 6 3,
  .CX 6 4,
  .CX 8 4,
  .CX 8 2,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 4 3,
  .CX 6 4,
  .CX 4 6,
  .CX 6 4,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 3 1,
  .CX 2 4,
  .CX 2 3,
  .CX 2 1,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 9,
  .CX 1 2,
  .CX 1 3,
  .CX 2 1,
  .CX 2 3,
  .CX 2 4,
  .CX 3 1,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 6 4,
  .CX 4 6,
  .CX 6 4,
  .CX 4 3,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 2,
  .CX 8 4,
  .CX 9 5,
  .CX 5 9,
  .CX 5 8,
  .CX 5 7,
  .CX 8 4,
  .CX 7 5,
  .CX 7 3,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 6,
  .CX 4 3,
  .CX 4 1,
  .CX 3 6,
  .CX 3 2,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 2 4,
  .CX 2 3,
  .CX 2 1,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 10,
  .CX 1 2,
  .CX 1 3,
  .CX 2 1,
  .CX 2 3,
  .CX 2 4,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 3 2,
  .CX 3 6,
  .CX 4 1,
  .CX 4 3,
  .CX 4 6,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 3,
  .CX 7 5,
  .CX 8 4,
  .CX 5 7,
  .CX 5 8,
  .CX 5 9,
  .CX 9 5,
  .CX 10 5,
  .CX 9 10,
  .CX 9 5,
  .CX 9 3,
  .CX 5 10,
  .CX 5 8,
  .CX 9 5,
  .CX 5 9,
  .CX 9 5,
  .CX 8 9,
  .CX 8 7,
  .CX 5 8,
  .CX 8 5,
  .CX 5 8,
  .CX 7 5,
  .CX 7 4,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 2,
  .CX 3 6,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CCX 1 2 11,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 7 4,
  .CX 7 5,
  .CX 5 8,
  .CX 8 5,
  .CX 5 8,
  .CX 8 7,
  .CX 8 9,
  .CX 9 5,
  .CX 5 9,
  .CX 9 5,
  .CX 5 8,
  .CX 5 10,
  .CX 9 3,
  .CX 9 5,
  .CX 9 10,
  .CX 10 5,
  .CX 11 4,
  .CX 11 10,
  .CX 10 11,
  .CX 11 10,
  .CX 9 8,
  .CX 10 5,
  .CX 5 10,
  .CX 10 5,
  .CX 8 9,
  .CX 8 5,
  .CX 8 4,
  .CX 8 3,
  .CX 5 7,
  .CX 7 5,
  .CX 5 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 2,
  .CX 3 6,
  .CX 2 4,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CCX 1 2 0,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CX 2 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 5 7,
  .CX 7 5,
  .CX 5 7,
  .CX 8 3,
  .CX 8 4,
  .CX 8 5,
  .CX 8 9,
  .CX 10 5,
  .CX 5 10,
  .CX 10 5,
  .CX 9 8,
  .CX 11 10,
  .CX 10 11,
  .CX 11 10,
  .CX 11 4,
  .X 0,
  .CX 1 0,
  .CX 2 0,
  .measureX 11 [] [.CZ 1 3, .CZ 1 9, .CZ 2 3, .CZ 2 9, .CZ 3 4, .CZ 3 5, .CZ 3 7, .CZ 3 8, .CZ 3 9, .CZ 3 10, .CZ 4 9, .CZ 5 9, .CZ 7 9, .CZ 8 9, .CZ 9 10, .Z 9],
  .measureX 10 [] [.CZ 1 2, .CZ 1 3, .CZ 1 4, .CZ 1 7, .CZ 1 8, .CZ 2 4, .CZ 2 5, .CZ 2 8, .CZ 2 9, .CZ 3 4, .CZ 3 5, .CZ 3 8, .CZ 3 9, .CZ 4 5, .CZ 4 7, .CZ 4 9, .CZ 5 7, .CZ 5 8, .CZ 7 8, .CZ 7 9, .CZ 8 9, .Z 1, .Z 5, .Z 9],
  .measureX 9 [] [.CZ 1 2, .CZ 1 3, .CZ 1 4, .CZ 2 3, .CZ 2 4, .CZ 2 8, .CZ 3 8, .CZ 4 8, .Z 1, .Z 8],
  .measureX 5 [] [.CZ 1 3, .CZ 1 6, .CZ 2 3, .CZ 2 6, .CZ 3 4, .CZ 3 6, .CZ 4 6, .Z 1, .Z 2, .Z 4],
  .measureX 11 [] []
]

def clearV : Program := [
  .CX 4 2,
  .CX 4 1,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 2 8,
  .CX 2 6,
  .CX 2 0,
  .CX 1 8,
  .CX 1 6,
  .CX 1 3,
  .CX 1 2,
  .CX 1 0,
  .CX 0 8,
  .CX 0 6,
  .CX 0 2,
  .CCX 0 1 2,
  .CX 0 2,
  .CX 0 6,
  .CX 0 8,
  .CX 1 0,
  .CX 1 2,
  .CX 1 3,
  .CX 1 6,
  .CX 1 8,
  .CX 2 0,
  .CX 2 6,
  .CX 2 8,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 4 1,
  .CX 4 2,
  .CX 8 3,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 4 6,
  .CX 4 3,
  .CX 4 2,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 0 8,
  .CX 0 7,
  .CX 0 4,
  .CX 2 0,
  .CX 0 2,
  .CX 2 0,
  .CCX 0 1 2,
  .CX 2 0,
  .CX 0 2,
  .CX 2 0,
  .CX 0 4,
  .CX 0 7,
  .CX 0 8,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 3,
  .CX 4 6,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 3,
  .CX 1 4,
  .CX 1 7,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 6 4,
  .CX 6 3,
  .CX 4 2,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 5,
  .CX 1 2,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 4 2,
  .CX 6 3,
  .CX 6 4,
  .CX 8 4,
  .CX 8 2,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 4 3,
  .CX 6 4,
  .CX 4 6,
  .CX 6 4,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 3 1,
  .CX 2 4,
  .CX 2 3,
  .CX 2 1,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 9,
  .CX 1 2,
  .CX 1 3,
  .CX 2 1,
  .CX 2 3,
  .CX 2 4,
  .CX 3 1,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 6 4,
  .CX 4 6,
  .CX 6 4,
  .CX 4 3,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 2,
  .CX 8 4,
  .CX 9 5,
  .CX 5 9,
  .CX 5 8,
  .CX 5 7,
  .CX 8 4,
  .CX 7 5,
  .CX 7 3,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 6,
  .CX 4 3,
  .CX 4 1,
  .CX 3 6,
  .CX 3 2,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 2 4,
  .CX 2 3,
  .CX 2 1,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 10,
  .CX 1 2,
  .CX 1 3,
  .CX 2 1,
  .CX 2 3,
  .CX 2 4,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 3 2,
  .CX 3 6,
  .CX 4 1,
  .CX 4 3,
  .CX 4 6,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 3,
  .CX 7 5,
  .CX 8 4,
  .CX 5 7,
  .CX 5 8,
  .CX 5 9,
  .CX 9 5,
  .CX 10 5,
  .CX 9 10,
  .CX 9 5,
  .CX 9 3,
  .CX 5 10,
  .CX 5 8,
  .CX 9 5,
  .CX 5 9,
  .CX 9 5,
  .CX 8 9,
  .CX 8 7,
  .CX 5 8,
  .CX 8 5,
  .CX 5 8,
  .CX 7 5,
  .CX 7 4,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 2,
  .CX 3 6,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CCX 1 2 11,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 7 4,
  .CX 7 5,
  .CX 5 8,
  .CX 8 5,
  .CX 5 8,
  .CX 8 7,
  .CX 8 9,
  .CX 9 5,
  .CX 5 9,
  .CX 9 5,
  .CX 5 8,
  .CX 5 10,
  .CX 9 3,
  .CX 9 5,
  .CX 9 10,
  .CX 10 5,
  .X 0,
  .measureX 0 [] [.CZ 2 3, .CZ 2 8, .CZ 2 9, .CZ 3 4, .CZ 3 8, .CZ 3 9, .CZ 3 11, .CZ 4 8, .CZ 4 9, .CZ 8 11, .CZ 9 11, .Z 1, .Z 2, .Z 8, .Z 9],
  .measureX 11 [] [.CZ 1 3, .CZ 1 9, .CZ 2 3, .CZ 2 9, .CZ 3 4, .CZ 3 5, .CZ 3 7, .CZ 3 8, .CZ 3 9, .CZ 3 10, .CZ 4 9, .CZ 5 9, .CZ 7 9, .CZ 8 9, .CZ 9 10, .Z 9],
  .measureX 10 [] [.CZ 1 2, .CZ 1 3, .CZ 1 4, .CZ 1 7, .CZ 1 8, .CZ 2 4, .CZ 2 5, .CZ 2 8, .CZ 2 9, .CZ 3 4, .CZ 3 5, .CZ 3 8, .CZ 3 9, .CZ 4 5, .CZ 4 7, .CZ 4 9, .CZ 5 7, .CZ 5 8, .CZ 7 8, .CZ 7 9, .CZ 8 9, .Z 1, .Z 5, .Z 9],
  .measureX 9 [] [.CZ 1 2, .CZ 1 3, .CZ 1 4, .CZ 2 3, .CZ 2 4, .CZ 2 8, .CZ 3 8, .CZ 4 8, .Z 1, .Z 8],
  .measureX 5 [] [.CZ 1 3, .CZ 1 6, .CZ 2 3, .CZ 2 6, .CZ 3 4, .CZ 3 6, .CZ 4 6, .Z 1, .Z 2, .Z 4],
  .measureX 11 [] []
]

def invV : Program := [
  .CX 6 4,
  .CX 6 3,
  .CX 4 2,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 5,
  .CX 1 2,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 4 2,
  .CX 6 3,
  .CX 6 4,
  .CX 8 4,
  .CX 8 2,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 4 3,
  .CX 6 4,
  .CX 4 6,
  .CX 6 4,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 3 1,
  .CX 2 4,
  .CX 2 3,
  .CX 2 1,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 9,
  .CX 1 2,
  .CX 1 3,
  .CX 2 1,
  .CX 2 3,
  .CX 2 4,
  .CX 3 1,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 6 4,
  .CX 4 6,
  .CX 6 4,
  .CX 4 3,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 2,
  .CX 8 4,
  .CX 9 5,
  .CX 5 9,
  .CX 5 8,
  .CX 5 7,
  .CX 8 4,
  .CX 7 5,
  .CX 7 3,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 6,
  .CX 4 3,
  .CX 4 1,
  .CX 3 6,
  .CX 3 2,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 2 4,
  .CX 2 3,
  .CX 2 1,
  .CX 1 3,
  .CX 1 2,
  .CCX 1 2 10,
  .CX 1 2,
  .CX 1 3,
  .CX 2 1,
  .CX 2 3,
  .CX 2 4,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 3 2,
  .CX 3 6,
  .CX 4 1,
  .CX 4 3,
  .CX 4 6,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 3,
  .CX 7 5,
  .CX 8 4,
  .CX 5 7,
  .CX 5 8,
  .CX 5 9,
  .CX 9 5,
  .CX 10 5,
  .CX 9 10,
  .CX 9 5,
  .CX 9 3,
  .CX 5 10,
  .CX 5 8,
  .CX 9 5,
  .CX 5 9,
  .CX 9 5,
  .CX 8 9,
  .CX 8 7,
  .CX 5 8,
  .CX 8 5,
  .CX 5 8,
  .CX 7 5,
  .CX 7 4,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 2,
  .CX 3 6,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CCX 1 2 11,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 7 4,
  .CX 7 5,
  .CX 5 8,
  .CX 8 5,
  .CX 5 8,
  .CX 8 7,
  .CX 8 9,
  .CX 9 5,
  .CX 5 9,
  .CX 9 5,
  .CX 5 8,
  .CX 5 10,
  .CX 9 3,
  .CX 9 5,
  .CX 9 10,
  .CX 10 5,
  .CX 11 4,
  .CX 11 10,
  .CX 10 11,
  .CX 11 10,
  .CX 9 8,
  .CX 10 5,
  .CX 5 10,
  .CX 10 5,
  .CX 8 9,
  .CX 8 5,
  .CX 8 4,
  .CX 8 3,
  .CX 5 7,
  .CX 7 5,
  .CX 5 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 4 7,
  .CX 4 2,
  .CX 3 6,
  .CX 2 4,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CCX 1 2 0,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CX 2 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 7,
  .CX 8 6,
  .CX 6 8,
  .CX 8 6,
  .CX 5 7,
  .CX 7 5,
  .CX 5 7,
  .CX 8 3,
  .CX 8 4,
  .CX 8 5,
  .CX 8 9,
  .CX 10 5,
  .CX 5 10,
  .CX 10 5,
  .CX 9 8,
  .CX 11 10,
  .CX 10 11,
  .CX 11 10,
  .CX 11 4,
  .X 0,
  .CX 1 0,
  .CX 2 0,
  .measureX 11 [] [.CZ 1 3, .CZ 1 9, .CZ 2 3, .CZ 2 9, .CZ 3 4, .CZ 3 5, .CZ 3 7, .CZ 3 8, .CZ 3 9, .CZ 3 10, .CZ 4 9, .CZ 5 9, .CZ 7 9, .CZ 8 9, .CZ 9 10, .Z 9],
  .measureX 10 [] [.CZ 1 2, .CZ 1 3, .CZ 1 4, .CZ 1 7, .CZ 1 8, .CZ 2 4, .CZ 2 5, .CZ 2 8, .CZ 2 9, .CZ 3 4, .CZ 3 5, .CZ 3 8, .CZ 3 9, .CZ 4 5, .CZ 4 7, .CZ 4 9, .CZ 5 7, .CZ 5 8, .CZ 7 8, .CZ 7 9, .CZ 8 9, .Z 1, .Z 5, .Z 9],
  .measureX 9 [] [.CZ 1 2, .CZ 1 3, .CZ 1 4, .CZ 2 3, .CZ 2 4, .CZ 2 8, .CZ 3 8, .CZ 4 8, .Z 1, .Z 8],
  .measureX 5 [] [.CZ 1 3, .CZ 1 6, .CZ 2 3, .CZ 2 6, .CZ 3 4, .CZ 3 6, .CZ 4 6, .Z 1, .Z 2, .Z 4],
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 1 7,
  .CX 1 4,
  .CX 8 3,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 4 6,
  .CX 4 3,
  .CX 4 2,
  .CX 3 6,
  .CX 3 4,
  .CX 3 2,
  .CX 2 4,
  .CX 2 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 0 8,
  .CX 0 7,
  .CX 0 4,
  .CX 2 0,
  .CX 0 2,
  .CX 2 0,
  .CCX 0 1 2,
  .CX 2 0,
  .CX 0 2,
  .CX 2 0,
  .CX 0 4,
  .CX 0 7,
  .CX 0 8,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 2 1,
  .CX 2 4,
  .CX 3 2,
  .CX 3 4,
  .CX 3 6,
  .CX 4 2,
  .CX 4 3,
  .CX 4 6,
  .CX 7 6,
  .CX 6 7,
  .CX 7 6,
  .CX 8 7,
  .CX 7 8,
  .CX 8 7,
  .CX 8 3,
  .CX 4 2,
  .CX 4 1,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 2 8,
  .CX 2 6,
  .CX 2 0,
  .CX 1 8,
  .CX 1 6,
  .CX 1 3,
  .CX 1 2,
  .CX 1 0,
  .CX 0 8,
  .CX 0 6,
  .CX 0 2,
  .CCX 0 1 2,
  .CX 0 2,
  .CX 0 6,
  .CX 0 8,
  .CX 1 0,
  .CX 1 2,
  .CX 1 3,
  .CX 1 6,
  .CX 1 8,
  .CX 2 0,
  .CX 2 6,
  .CX 2 8,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 4 1,
  .CX 4 2,
  .measureX 11 [] []
]


private theorem local_model_at (P : Program) (hs : wires P⊆Finset.range 12)
    (s : State) (m : List Bool) (x : Nat) (hx : ∀q<12,s.basis q=bitsOf x q)
    (hp : safe P x=true) :
    (run P m s).phase=s.phase ∧ ∀q<12,(run P m s).basis q=bitsOf (bitRun P x) q := by
  have agree := pool_run_agrees P (Finset.range 12) hs m s ⟨s.phase,bitsOf x⟩ rfl
    (fun q hq => hx q (Finset.mem_range.mp hq))
  have modeled := run_sim P m s.phase x
  rw [sim_safe P x hp m s.phase] at modeled
  refine ⟨agree.1.trans ?_,?_⟩
  · rw [modeled]
  · intro q hq
    exact (agree.2 q (Finset.mem_range.mpr hq)).trans
      (congrArg (fun t : State => t.basis q) modeled)

def Holes (s : BasisState) : Prop := s 5=false ∧ s 9=false ∧ s 10=false ∧ s 11=false

theorem support_exact :
    wires V=Finset.range 12 ∧ wires clearV=Finset.range 12 ∧ wires invV=Finset.range 12 :=
  ⟨WireColumns.range_eq _ _ (by decide +kernel), WireColumns.range_eq _ _ (by decide +kernel),
   WireColumns.range_eq _ _ (by decide +kernel)⟩

theorem support : wires V⊆Finset.range 12 ∧ wires clearV⊆Finset.range 12 ∧
    wires invV⊆Finset.range 12 :=
  ⟨support_exact.1.le, support_exact.2.1.le, support_exact.2.2.le⟩

private theorem input_bits (s : State) (holes : Holes s.basis) :
    ∀q<12,s.basis q=bitsOf (rawCodeOf s.basis) q := by
  intro q hq
  by_cases low : q<10
  · exact (rawCodeOf_testBit s.basis q low).symm
  · have bound := rawCodeOf_lt s.basis
    have cases : q=10 ∨ q=11 := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt low) with eq | lt
      · exact Or.inl eq.symm
      · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hq) (Nat.succ_le_of_lt lt))
    rcases cases with rfl | rfl
    · exact holes.2.2.1.trans (Nat.testBit_lt_two_pow (by change rawCodeOf s.basis<1024; exact bound)).symm
    · exact holes.2.2.2.trans (Nat.testBit_lt_two_pow (by change rawCodeOf s.basis<2048; omega)).symm


set_option linter.unnecessarySimpa false
private def packedInputs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479]
private def packedOutputs : List Nat := [1, 3, 0, 147, 4, 7, 148, 464, 479, 476, 478, 155, 12, 15, 331, 473, 17, 341, 342, 340, 338, 449, 133, 134, 24, 139, 137, 138, 346, 30, 141, 142, 65, 67, 64, 211, 68, 71, 212, 400, 415, 412, 414, 219, 76, 79, 267, 409, 81, 277, 278, 276, 274, 385, 197, 198, 88, 203, 201, 202, 282, 94, 205, 207, 129, 131, 128, 19, 132, 135, 21, 336, 351, 348, 350, 27, 140, 143, 459, 345, 145, 469, 470, 468, 466, 321, 5, 6, 152, 11, 8, 10, 474, 159, 13, 14, 193, 194, 192, 83, 196, 199, 85, 272, 287, 284, 286, 91, 204, 206, 395, 281, 209, 405, 406, 404, 402, 257, 69, 70, 216, 75, 73, 74, 410, 223, 77, 78, 215, 213, 214, 403, 260, 263, 66, 208, 265, 266, 264, 411, 268, 270, 413, 217, 273, 387, 384, 386, 82, 279, 389, 390, 280, 93, 95, 92, 90, 200, 397, 399, 151, 149, 150, 467, 324, 327, 2, 144, 329, 330, 328, 475, 332, 334, 477, 153, 337, 451, 448, 450, 18, 343, 453, 454, 344, 28, 31, 29, 26, 136, 461, 463, 87, 84, 86, 275, 388, 391, 195, 80, 393, 394, 392, 283, 396, 398, 285, 89, 401, 259, 256, 258, 210, 407, 261, 262, 408, 220, 222, 221, 218, 72, 269, 271, 23, 20, 22, 339, 452, 455, 130, 16, 457, 458, 456, 347, 460, 462, 349, 25, 465, 323, 320, 322, 146, 471, 325, 326, 472, 156, 158, 157, 154, 9, 333, 335]
private def packedCanonical : List Nat := [2, 4, 6, 7, 9, 10, 12, 18, 20, 23, 24, 27, 28, 29, 31, 66, 68, 70, 71, 73, 74, 76, 82, 84, 87, 88, 91, 92, 93, 130, 132, 135, 137, 138, 140, 146, 147, 148, 151, 152, 156, 159, 194, 196, 199, 201, 202, 204, 205, 210, 211, 212, 215, 216, 219, 220, 223, 258, 260, 262, 263, 265, 266, 268, 274, 276, 279, 280, 283, 284, 285, 322, 324, 326, 327, 329, 330, 332, 333, 338, 339, 340, 343, 344, 345, 348, 349, 386, 388, 391, 393, 394, 396, 397, 402, 403, 404, 407, 408, 409, 412, 413, 450, 452, 454, 455, 457, 458, 460, 466, 468, 471, 472, 476]
private def packedInputCols : CodecBitSliceVerify.Cols := [77194726158210796949047323339125271902179989777093709359638389338608753093290, 92633671389852956338856788006950326282615987732512451231566067206330503711948, 108980789870415242751596221184647442685430573802955824978313020242741769072880, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 115790322417210952336529717160220497262186272106556906860092653394915770695680, 0, 115792089210356248762697446947946071893095522863849111501270640965525260206080, 115792089237316195417293883273301227089774477609353836086800156426807153786880, 115792089237316195423570985008687907852929702298719625575994209400481361428480, 0, 0, 0]
private def packedOutputCols : CodecBitSliceVerify.Cols := [105112887108207888637896796074297502132052085437705397731186239260267678787883, 67271227972015760195763907244379945970756659812637042064093044165065242340650, 93572995050837801997467739716002149066254803970566184644214138601368128993136, 115341536360906404779899502576747487978354537254490211650198994186870666100480, 14109658020082291145573351745910169109912721957044236139382372130126982778824, 0, 87719534263131653616506830107750507638606860195018697330062118372052335249280, 14108656431103426636295152564849561744999090671288273333202867105401292230600, 87719534277019298199594886383495134747702715031283796901093312286534747998080, 0, 0, 0]
private def packedCanonicalCols : CodecBitSliceVerify.Cols := [2721221947345700883515840173730328, 3473583778420605128065998787103405, 14678379892064442194143672504120142, 16149570448998187015951149444922480, 20125201276323126292996444932571008, 0, 20764116986478541468057888610025472, 20769187279396805747564638493474816, 20769187434139310370006797241024512, 0, 0, 0]
private def packedInput (r : Fin 256) := (packedInputs[r.val]?).getD 0
private def packedOutput (r : Fin 256) := (packedOutputs[r.val]?).getD 0
private def packedCanon (r : Fin 114) := (packedCanonical[r.val]?).getD 0

private theorem packed_rel {n : Nat} (rows : List Nat) (cs : CodecBitSliceVerify.Cols)
    (len : cs.length=12)
    (correct : ∀q : Fin 12,CodecBitSliceVerify.get cs q.val=CodecBitSliceVerify.packBits (rows.map (fun x=>x.testBit q.val)))
    (bounds : ∀r : Fin n,(rows[r.val]?).getD 0<2^12) (r : Fin n) :
    CodecBitSliceVerify.Rel cs ((rows[r.val]?).getD 0) r.val := by
  intro q
  by_cases hq:q<12
  · rw [correct ⟨q,hq⟩,CodecBitSliceVerify.pack_rows]
  · have q12:12≤q:=Nat.le_of_not_gt hq
    have qb:cs.length≤q:=by rw [len];exact q12
    have z:CodecBitSliceVerify.get cs q=0:=by simp only [CodecBitSliceVerify.get,List.getElem?_eq_none qb,Option.getD_none]
    rw [z,Nat.zero_testBit]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (bounds r) (Nat.pow_le_pow_right (by decide) q12))

private theorem packed_input_rel (r : Fin 256) : CodecBitSliceVerify.Rel packedInputCols (packedInput r) r.val :=
  packed_rel packedInputs packedInputCols (by decide +kernel) (by decide +kernel) (by decide +kernel) r
private theorem packed_output_rel (r : Fin 256) : CodecBitSliceVerify.Rel packedOutputCols (packedOutput r) r.val :=
  packed_rel packedOutputs packedOutputCols (by decide +kernel) (by decide +kernel) (by decide +kernel) r
private theorem packed_canon_rel (r : Fin 114) : CodecBitSliceVerify.Rel packedCanonicalCols (packedCanon r) r.val :=
  packed_rel packedCanonical packedCanonicalCols (by decide +kernel) (by decide +kernel) (by decide +kernel) r

private theorem packed_v_check : CodecBitSliceVerify.eval (2^256-1) V packedInputCols=(true,packedOutputCols) := by decide +kernel
private theorem packed_i_check : CodecBitSliceVerify.eval (2^256-1) invV packedOutputCols=(true,packedInputCols) := by decide +kernel
private theorem packed_c_check :
    (CodecBitSliceVerify.eval (2^114-1) V packedCanonicalCols).1=true ∧
    (CodecBitSliceVerify.eval (2^114-1) clearV packedCanonicalCols).1=true ∧
    (CodecBitSliceVerify.eval (2^114-1) V packedCanonicalCols).2=(CodecBitSliceVerify.eval (2^114-1) clearV packedCanonicalCols).2 := by decide +kernel

private theorem packed_mask256 : ∀r : Fin 256,(2^256-1).testBit r.val=true := by decide +kernel
private theorem packed_mask114 : ∀r : Fin 114,(2^114-1).testBit r.val=true := by decide +kernel

private theorem packed_v_row (r : Fin 256) : safe V (packedInput r)=true ∧ bitRun V (packedInput r)=packedOutput r := by
  have h:=CodecBitSliceVerify.eval_sound (2^256-1) r.val (packed_mask256 r) V packedInputCols (packedInput r)
    (by decide +kernel) (packed_input_rel r) (congrArg Prod.fst packed_v_check)
  refine ⟨h.1,?_⟩
  apply Nat.eq_of_testBit_eq
  intro q
  have z:=h.2 q
  rw [packed_v_check] at z
  exact z.trans (packed_output_rel r q).symm
private theorem packed_i_row (r : Fin 256) : safe invV (packedOutput r)=true ∧ bitRun invV (packedOutput r)=packedInput r := by
  have h:=CodecBitSliceVerify.eval_sound (2^256-1) r.val (packed_mask256 r) invV packedOutputCols (packedOutput r)
    (by decide +kernel) (packed_output_rel r) (congrArg Prod.fst packed_i_check)
  refine ⟨h.1,?_⟩
  apply Nat.eq_of_testBit_eq
  intro q
  have z:=h.2 q
  rw [packed_i_check] at z
  exact z.trans (packed_input_rel r q).symm
private theorem packed_c_row (r : Fin 114) : safe clearV (packedCanon r)=true ∧ bitRun clearV (packedCanon r)=bitRun V (packedCanon r) := by
  have hm : (2^114-1).testBit r.val=true := packed_mask114 r
  have a:=CodecBitSliceVerify.eval_sound (2^114-1) r.val hm V packedCanonicalCols (packedCanon r) (by decide +kernel) (packed_canon_rel r) packed_c_check.1
  have b:=CodecBitSliceVerify.eval_sound (2^114-1) r.val hm clearV packedCanonicalCols (packedCanon r) (by decide +kernel) (packed_canon_rel r) packed_c_check.2.1
  refine ⟨b.1,?_⟩
  apply Nat.eq_of_testBit_eq
  intro q
  exact (b.2 q).trans ((congrArg (fun cs : CodecBitSliceVerify.Cols=>(CodecBitSliceVerify.get cs q).testBit r.val) packed_c_check.2.2).symm.trans (a.2 q).symm)

private theorem packed_code_lt : ∀x : Fin 1024,codeOf (bitsOf x.val)<256 := by decide +kernel
private theorem packed_index_eq : ∀x : Fin 1024,x.val.testBit 5=false → x.val.testBit 9=false →
    packedInput ⟨codeOf (bitsOf x.val),packed_code_lt x⟩=x.val := by decide +kernel
private theorem packed_index (x : Fin 1024) (h5:x.val.testBit 5=false) (h9:x.val.testBit 9=false) :
    ∃r : Fin 256,packedInput r=x.val :=
  ⟨⟨codeOf (bitsOf x.val),packed_code_lt x⟩,packed_index_eq x h5 h9⟩
private theorem packed_canon_eq : ∀x : Fin 1024,x.val.testBit 5=false → x.val.testBit 9=false → codeOf (bitsOf x.val)∈canonicalCodes →
    (packedCanonical[canonicalCodes.idxOf (codeOf (bitsOf x.val))]?).getD 0=x.val := by decide +kernel
private theorem packed_canon_index (x : Fin 1024) (h5:x.val.testBit 5=false) (h9:x.val.testBit 9=false)
    (member:codeOf (bitsOf x.val)∈canonicalCodes) : ∃r : Fin 114,packedCanon r=x.val := by
  have hk:=List.idxOf_lt_length_of_mem member
  have len:canonicalCodes.length=114:=by decide +kernel
  let r : Fin 114:=⟨_,by simpa only [len] using hk⟩
  exact ⟨r,packed_canon_eq x h5 h9 member⟩
private theorem packed_output_properties : ∀r : Fin 256,Holes (bitsOf (packedOutput r)) ∧ (codeOf (bitsOf (packedInput r))∈canonicalCodes → (packedOutput r).testBit 0=false) := by
  unfold Holes
  decide +kernel

private theorem finite_strong : ∀x : Fin 1024,x.val.testBit 5=false → x.val.testBit 9=false →
    safe V x.val=true ∧ Holes (bitsOf (bitRun V x.val)) ∧
    (codeOf (bitsOf x.val)∈canonicalCodes → (bitRun V x.val).testBit 0=false) := by
  intro x h5 h9
  obtain ⟨r,hr⟩:=packed_index x h5 h9
  have hv:=packed_v_row r
  have hp:=packed_output_properties r
  rw [hr] at hv hp
  refine ⟨hv.1,?_,?_⟩
  · simpa only [hv.2] using hp.1
  · simpa only [hv.2] using hp.2
private theorem finite_inverse : ∀x : Fin 1024,x.val.testBit 5=false → x.val.testBit 9=false →
    codeOf (bitsOf x.val)∈canonicalCodes →
    safe invV (bitRun V x.val)=true ∧ bitRun invV (bitRun V x.val)=x.val := by
  intro x h5 h9 _
  obtain ⟨r,hr⟩:=packed_index x h5 h9
  have hv:=packed_v_row r
  have hi:=packed_i_row r
  rw [hr] at hv hi
  simpa only [hv.2] using hi
private theorem finite_clear : ∀x : Fin 1024,x.val.testBit 5=false → x.val.testBit 9=false →
    codeOf (bitsOf x.val)∈canonicalCodes →
    safe clearV x.val=true ∧ bitRun clearV x.val=bitRun V x.val := by
  intro x h5 h9 member
  obtain ⟨r,hr⟩:=packed_canon_index x h5 h9 member
  simpa only [hr] using packed_c_row r

private theorem codes_congr (s : State) (holes : Holes s.basis) :
    codeOf (bitsOf (rawCodeOf s.basis))=codeOf s.basis := by
  have bits := input_bits s holes
  simp only [codeOf,←bits 0 (by decide),←bits 1 (by decide),←bits 2 (by decide),
    ←bits 3 (by decide),←bits 4 (by decide),←bits 6 (by decide),←bits 7 (by decide),←bits 8 (by decide)]

theorem V_spec (s : State) (m : List Bool) (holes : Holes s.basis) :
    (run V m s).phase=s.phase ∧ Holes (run V m s).basis ∧
    (codeOf s.basis∈canonicalCodes → (run V m s).basis 0=false) := by
  let x : Fin 1024 := ⟨rawCodeOf s.basis,rawCodeOf_lt s.basis⟩
  have bits := input_bits s holes
  have f := finite_strong x ((bits 5 (by decide)).symm.trans holes.1)
    ((bits 9 (by decide)).symm.trans holes.2.1)
  have model := local_model_at V support.1 s m x.val bits f.1
  refine ⟨model.1,?_,?_⟩
  · exact ⟨(model.2 5 (by decide)).trans f.2.1.1,
      (model.2 9 (by decide)).trans f.2.1.2.1,
      (model.2 10 (by decide)).trans f.2.1.2.2.1,
      (model.2 11 (by decide)).trans f.2.1.2.2.2⟩
  · intro member
    have old : codeOf (bitsOf x.val)∈canonicalCodes := (codes_congr s holes).symm ▸ member
    exact (model.2 0 (by decide)).trans (f.2.2 old)

theorem invV_V (s : State) (m n : List Bool) (holes : Holes s.basis)
    (member : codeOf s.basis∈canonicalCodes) :
    run invV n (run V m s)=s := by
  let x : Fin 1024 := ⟨rawCodeOf s.basis,rawCodeOf_lt s.basis⟩
  have bits := input_bits s holes
  have h5 := (bits 5 (by decide)).symm.trans holes.1
  have h9 := (bits 9 (by decide)).symm.trans holes.2.1
  have f := finite_strong x h5 h9
  have old : codeOf (bitsOf x.val)∈canonicalCodes := (codes_congr s holes).symm ▸ member
  have g := finite_inverse x h5 h9 old
  have a := local_model_at V support.1 s m x.val bits f.1
  have b := local_model_at invV support.2.2 (run V m s) n (bitRun V x.val) a.2 g.1
  apply State.extensionality
  · exact b.1.trans a.1
  · funext q
    by_cases hq : q<12
    · rw [b.2 q hq,g.2]
      exact (bits q hq).symm
    · have off : q∉Finset.range 12 := fun h => hq (Finset.mem_range.mp h)
      rw [run_preserves_outside invV n (run V m s) q (fun h => off (support.2.2 h)),
        run_preserves_outside V m s q (fun h => off (support.1 h))]

theorem clearV_eq (s : State) (m n : List Bool) (holes : Holes s.basis)
    (member : codeOf s.basis∈canonicalCodes) : run clearV m s=run V n s := by
  let x : Fin 1024 := ⟨rawCodeOf s.basis,rawCodeOf_lt s.basis⟩
  have bits := input_bits s holes
  have h5 := (bits 5 (by decide)).symm.trans holes.1
  have h9 := (bits 9 (by decide)).symm.trans holes.2.1
  have old : codeOf (bitsOf x.val)∈canonicalCodes := (codes_congr s holes).symm ▸ member
  have f := finite_clear x h5 h9 old
  have a := local_model_at clearV support.2.1 s m x.val bits f.1
  have b := local_model_at V support.1 s n x.val bits (finite_strong x h5 h9).1
  apply State.extensionality
  · exact a.1.trans b.1.symm
  · funext q
    by_cases hq : q<12
    · rw [a.2 q hq,b.2 q hq,f.2]
    · have off : q∉Finset.range 12 := fun h => hq (Finset.mem_range.mp h)
      exact (run_preserves_outside clearV m s q (fun h => off (support.2.1 h))).trans
        (run_preserves_outside V n s q (fun h => off (support.1 h))).symm

theorem counts : toffoliCount V=7 ∧ toffoliCount clearV=6 ∧ toffoliCount invV=7 ∧
    measurementCount V=5 ∧ measurementCount clearV=6 ∧ measurementCount invV=5 := by
  decide +kernel

private def physicalBool : Instr → Bool
  | .X _ => true
  | .CX a b => decide (a ≠ b)
  | .CCX a b c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)
  | .measureX _ _ _ => true

private theorem physicalBool_spec (i : Instr) (h : physicalBool i = true) : PhysicalInstr (.gate i) := by
  cases i <;> simp_all [physicalBool, PhysicalInstr, ProperGate]

private theorem physical_of_all (p : Program) (h : p.all physicalBool = true) : GatePhysical p :=
  fun i hi => physicalBool_spec i ((List.all_eq_true.mp h) i hi)

theorem physical : GatePhysical V ∧ GatePhysical invV :=
  ⟨physical_of_all V (by decide +kernel), physical_of_all invV (by decide +kernel)⟩

theorem slots_le : gateSlots V ≤ 500 ∧ gateSlots invV ≤ 500 := by
  decide +kernel

end ECDSAAdd.Entrant.FourScratchPrefix
end

section
namespace ECDSAAdd.Entrant.Prefix1590Domain
open Arithmetic Secp256k1

private structure Affine where
  slope : Int
  constant : Int
  deriving DecidableEq

private def eval (f : Affine) (k : Int) : Int := f.slope*k+f.constant
private def affAdd (f g : Affine) : Affine := ⟨f.slope+g.slope,f.constant+g.constant⟩
private def affSub (f g : Affine) : Affine := ⟨f.slope-g.slope,f.constant-g.constant⟩
private def affHalf (f : Affine) : Affine := ⟨f.slope/2,f.constant/2⟩

private theorem eval_nonneg (f : Affine) (lo hi k : Int)
    (hl : lo≤k) (hh : k≤hi) (hlo : 0≤eval f lo) (hhi : 0≤eval f hi) :
    0≤eval f k := by
  by_cases hs : 0≤f.slope
  · have hm := mul_le_mul_of_nonneg_left hl hs
    dsimp only [eval] at hlo hhi ⊢
    linarith
  · have hs' : f.slope≤0 := by omega
    have hm := mul_le_mul_of_nonpos_left hh hs'
    dsimp only [eval] at hlo hhi ⊢
    linarith

private theorem eval_negative (f : Affine) (lo hi k : Int)
    (hl : lo≤k) (hh : k≤hi) (hlo : eval f lo<0) (hhi : eval f hi<0) :
    eval f k<0 := by
  by_cases hs : 0≤f.slope
  · have hm := mul_le_mul_of_nonneg_left hh hs
    dsimp only [eval] at hlo hhi ⊢
    linarith
  · have hs' : f.slope≤0 := by omega
    have hm := mul_le_mul_of_nonpos_left hl hs'
    dsimp only [eval] at hlo hhi ⊢
    linarith

private def signSafe (lo hi : Int) (f : Affine) : Prop :=
  SkywalkRails.neg (eval f lo)=SkywalkRails.neg (eval f hi)

/-- An affine sign certificate applies to every integer in its interval. -/
private theorem sign_sound (f : Affine) (lo hi k : Int)
    (hl : lo≤k) (hh : k≤hi) (safe : signSafe lo hi f) :
    SkywalkRails.neg (eval f k)=SkywalkRails.neg (eval f lo) := by
  change SkywalkRails.neg (eval f lo)=SkywalkRails.neg (eval f hi) at safe
  cases h0 : SkywalkRails.neg (eval f lo) with
  | false =>
    have hlo : ¬eval f lo<0 := by simpa only [SkywalkRails.neg,decide_eq_false_iff_not] using h0
    have hhi : ¬eval f hi<0 := by
      simpa only [SkywalkRails.neg,decide_eq_false_iff_not] using safe.symm.trans h0
    have hk := eval_nonneg f lo hi k hl hh (by omega) (by omega)
    simp only [h0,SkywalkRails.neg,decide_eq_false_iff_not]
    omega
  | true =>
    have hlo : eval f lo<0 := by simpa only [SkywalkRails.neg,decide_eq_true_eq] using h0
    have hhi : eval f hi<0 := by
      simpa only [SkywalkRails.neg,decide_eq_true_eq] using safe.symm.trans h0
    have hk := eval_negative f lo hi k hl hh hlo hhi
    simp only [h0,SkywalkRails.neg,decide_eq_true_eq]
    exact hk

private theorem eval_mod_two (f : Affine) (k : Int) (hs : f.slope%2=0) :
    eval f k%2=f.constant%2 := by
  simp [eval,Int.add_emod,Int.mul_emod,hs]

private theorem eval_half (f : Affine) (k : Int)
    (hs : f.slope%2=0) (hc : f.constant%2=0) : eval (affHalf f) k=eval f k/2 := by
  have h1 : 2*(f.slope/2)=f.slope := by omega
  have h2 : 2*(f.constant/2)=f.constant := by omega
  have equal : eval f k=2*eval (affHalf f) k := by
    dsimp only [eval,affHalf]
    calc
      f.slope*k+f.constant=(2*(f.slope/2))*k+2*(f.constant/2) := by rw [h1,h2]
      _=2*((f.slope/2)*k+f.constant/2) := by ring
  omega

private structure AffineState where
  a : Affine
  b : Affine
  g : Bool
  deriving DecidableEq

private def evalState (z : AffineState) (k : Int) : SkywalkRails.State :=
  ⟨eval z.a k,eval z.b k,z.g⟩
private def oddAff (z : AffineState) : Bool := decide (z.a.constant%2≠0)
private def evenAff (z : AffineState) : Affine := if oddAff z then z.b else z.a
private def otherAff (z : AffineState) : Affine := if oddAff z then z.a else z.b
private def halfAff (z : AffineState) : Affine := affHalf (evenAff z)
private def afterAff (lo : Int) (z : AffineState) : Affine :=
  if SkywalkRails.neg (eval (evenAff z) lo)=SkywalkRails.neg (eval (otherAff z) lo)
  then affSub (otherAff z) (halfAff z) else affAdd (otherAff z) (halfAff z)
private def nextAff (lo : Int) (z : AffineState) : AffineState :=
  ⟨halfAff z,afterAff lo z,z.g ^^ oddAff z⟩
private def codeAff (lo : Int) (z : AffineState) : Bool×Bool :=
  (z.g ^^ oddAff z,SkywalkRails.neg (eval (otherAff z) lo) ^^
    SkywalkRails.neg (eval (afterAff lo z) lo))

private def tickOK (lo hi : Int) (z : AffineState) : Prop :=
  z.a.slope%2=0 ∧ (evenAff z).slope%2=0 ∧ (evenAff z).constant%2=0 ∧
    signSafe lo hi (evenAff z) ∧ signSafe lo hi (otherAff z) ∧ signSafe lo hi (afterAff lo z)

private theorem step_sound (lo hi k : Int) (hl : lo≤k) (hh : k≤hi)
    (z : AffineState) (checked : tickOK lo hi z) :
    SkywalkRails.step (evalState z k)=
      ⟨eval (nextAff lo z).a k,eval (nextAff lo z).b k,
        (nextAff lo z).g,(codeAff lo z).2⟩ := by
  rcases checked with ⟨ha,hec,hed,hes,hos,hks⟩
  have odd_eq : SkywalkRails.odd (eval z.a k)=oddAff z := by
    simp only [SkywalkRails.odd,oddAff,eval_mod_two z.a k ha]
  have route_eq : SkywalkRails.route (eval z.a k) (eval z.b k)=
      (eval (evenAff z) k,eval (otherAff z) k) := by
    simp only [SkywalkRails.route,odd_eq]
    cases h : oddAff z <;> simp only [evenAff,otherAff,h,Bool.false_eq_true,if_false,if_true]
  have half_eq : eval (halfAff z) k=eval (evenAff z) k/2 :=
    eval_half (evenAff z) k hec hed
  have even_sign := sign_sound (evenAff z) lo hi k hl hh hes
  have other_sign := sign_sound (otherAff z) lo hi k hl hh hos
  have after_sign := sign_sound (afterAff lo z) lo hi k hl hh hks
  have after_eq : eval (afterAff lo z) k=
      if SkywalkRails.sameSign (eval (evenAff z) k) (eval (otherAff z) k)
      then eval (otherAff z) k-eval (halfAff z) k
      else eval (otherAff z) k+eval (halfAff z) k := by
    simp only [SkywalkRails.sameSign,even_sign,other_sign,decide_eq_true_eq]
    unfold afterAff
    split_ifs <;> dsimp only [eval,affSub,affAdd] <;> ring
  change SkywalkRails.step ⟨eval z.a k,eval z.b k,z.g⟩=_
  dsimp only [SkywalkRails.step]
  rw [route_eq]
  dsimp only [Prod.fst,Prod.snd]
  rw [←half_eq]
  rw [←after_eq,odd_eq,other_sign,after_sign]
  rfl

private def affineTrace (lo : Int) : Nat → AffineState → List (Bool×Bool)
  | 0, _ => []
  | n+1, z => codeAff lo z::affineTrace lo n (nextAff lo z)
private def traceOK (lo hi : Int) : Nat → AffineState → Prop
  | 0, _ => True
  | n+1, z => tickOK lo hi z ∧ traceOK lo hi n (nextAff lo z)

private instance traceOK_decidable (lo hi : Int) (n : Nat) (z : AffineState) :
    Decidable (traceOK lo hi n z) := by
  induction n generalizing z with
  | zero => exact isTrue trivial
  | succ n ih =>
    change Decidable (tickOK lo hi z ∧ traceOK lo hi n (nextAff lo z))
    haveI := ih (nextAff lo z)
    letI : Decidable (tickOK lo hi z) := by
      unfold tickOK signSafe
      infer_instance
    infer_instance

private theorem trace_sound (lo hi k : Int) (hl : lo≤k) (hh : k≤hi)
    (n : Nat) (z : AffineState) (checked : traceOK lo hi n z) :
    SkywalkTrace.trace n (evalState z k)=affineTrace lo n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have tick := step_sound lo hi k hl hh z checked.1
    have code_eq : SkywalkTrace.code (evalState z k)=codeAff lo z := by
      simp only [SkywalkTrace.code,tick]
      rfl
    have next_eq : SkywalkTrace.next (evalState z k)=evalState (nextAff lo z) k := by
      change SkywalkRails.railsOf (SkywalkRails.step (evalState z k))=_
      rw [tick]
      rfl
    simp only [SkywalkTrace.trace,affineTrace,code_eq,next_eq]
    exact congrArg (List.cons (codeAff lo z)) (ih _ checked.2)

/-- The ten interleaved raw history bits, in codec bit order. -/
def traceWord (cs : List (Bool×Bool)) : Nat :=
  MeasuredCodec5.pack10 (cs.getD 0 (false,false)).1 (cs.getD 0 (false,false)).2
    (cs.getD 1 (false,false)).1 (cs.getD 1 (false,false)).2
    (cs.getD 2 (false,false)).1 (cs.getD 2 (false,false)).2
    (cs.getD 3 (false,false)).1 (cs.getD 3 (false,false)).2
    (cs.getD 4 (false,false)).1 (cs.getD 4 (false,false)).2

private def initial (r : Nat) : AffineState :=
  ⟨⟨32,(r:Int)+(p:Int)⟩,⟨32,r⟩,false⟩

private def intervals : Nat → List (Int×Int)
  | 0 => [(1,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 1 => [(0,241233519244408740465772885434766474694312468053417841748869966683143405565),
      (241233519244408740465772885434766474694312468053417841748869966683143405566,516928969809447300998084754503071017202098145828752518033292785749593011927),
      (516928969809447300998084754503071017202098145828752518033292785749593011928,835039105076799486227675372658807027788004697107984836823011423133957942343),
      (835039105076799486227675372658807027788004697107984836823011423133957942344,1206167596222043702328864427173832373471562340267089208744349833415717027829),
      (1206167596222043702328864427173832373471562340267089208744349833415717027830,1644773994848241412266633309782498691097585009455121648287749772839614128858),
      (1644773994848241412266633309782498691097585009455121648287749772839614128859,2171101673199678664191955968912898272248812212480760575739829700148290650093),
      (2171101673199678664191955968912898272248812212480760575739829700148290650094,2814391057851435305434016996738942204766978793956541487070149611303339731602),
      (2814391057851435305434016996738942204766978793956541487070149611303339731603,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 2 => [(0,482467038488817480931545770869532949388624936106835683497739933366286811131),
      (482467038488817480931545770869532949388624936106835683497739933366286811132,1033857939618894601996169509006142034404196291657505036066585571499186023854),
      (1033857939618894601996169509006142034404196291657505036066585571499186023855,1670078210153598972455350745317614055576009394215969673646022846267915884687),
      (1670078210153598972455350745317614055576009394215969673646022846267915884688,2412335192444087404657728854347664746943124680534178417488699666831434055659),
      (2412335192444087404657728854347664746943124680534178417488699666831434055660,3289547989696482824533266619564997382195170018910243296575499545679228257717),
      (3289547989696482824533266619564997382195170018910243296575499545679228257718,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 3 => [(0,723700557733226221397318656304299424082937404160253525246609900049430216697),
      (723700557733226221397318656304299424082937404160253525246609900049430216698,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 4 => [(0,2067715879237789203992339018012284068808392583315010072133171142998372047708),
      (2067715879237789203992339018012284068808392583315010072133171142998372047709,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 5 => [(0,1206167596222043702328864427173832373471562340267089208744349833415717027829),
      (1206167596222043702328864427173832373471562340267089208744349833415717027830,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 6 => [(0,1447401115466452442794637312608598848165874808320507050493219800098860433395),
      (1447401115466452442794637312608598848165874808320507050493219800098860433396,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 7 => [(0,144740111546645244279463731260859884816587480832050705049321980009886043339),
      (144740111546645244279463731260859884816587480832050705049321980009886043340,402055865407347900776288142391277457823854113422363069581449944471905675943),
      (402055865407347900776288142391277457823854113422363069581449944471905675944,986864396908944847359979985869499214658551005673072988972649863703768477315),
      (986864396908944847359979985869499214658551005673072988972649863703768477316,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 8 => [(0,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 9 => [(0,157326208202875265521156229631369440018029870469620331575349978271615264499),
      (157326208202875265521156229631369440018029870469620331575349978271615264500,516928969809447300998084754503071017202098145828752518033292785749593011926),
      (516928969809447300998084754503071017202098145828752518033292785749593011927,952237575964771343943840337242499242214391321263491480587644605328197653549),
      (952237575964771343943840337242499242214391321263491480587644605328197653550,1206167596222043702328864427173832373471562340267089208744349833415717027829),
      (1206167596222043702328864427173832373471562340267089208744349833415717027830,2171101673199678664191955968912898272248812212480760575739829700148290650093),
      (2171101673199678664191955968912898272248812212480760575739829700148290650094,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 10 => [(0,2412335192444087404657728854347664746943124680534178417488699666831434055659),
      (2412335192444087404657728854347664746943124680534178417488699666831434055660,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 11 => [(0,278346368358933162075891790886269009262668232369328278941003807711319314114),
      (278346368358933162075891790886269009262668232369328278941003807711319314115,723700557733226221397318656304299424082937404160253525246609900049430216697),
      (723700557733226221397318656304299424082937404160253525246609900049430216698,1550786909428341902994254263509213051606294437486257554099878357248779035780),
      (1550786909428341902994254263509213051606294437486257554099878357248779035781,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 12 => [(0,2894802230932904885589274625217197696331749616641014100986439600197720866791),
      (2894802230932904885589274625217197696331749616641014100986439600197720866792,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 13 => [(0,328954798969648282453326661956499738219517001891024329657549954567922825771),
      (328954798969648282453326661956499738219517001891024329657549954567922825772,1206167596222043702328864427173832373471562340267089208744349833415717027829),
      (1206167596222043702328864427173832373471562340267089208744349833415717027830,1948424578512532134531242536203883064838677626585297952587026653979235198801),
      (1948424578512532134531242536203883064838677626585297952587026653979235198802,2584644849047236504990423772515355086010490729143762590166463928747965059634),
      (2584644849047236504990423772515355086010490729143762590166463928747965059635,3136035750177313626055047510651964171026062084694431942735309566880864272357),
      (3136035750177313626055047510651964171026062084694431942735309566880864272358,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 14 => [(0,804111730814695801552576284782554915647708226844726139162899888943811351886),
      (804111730814695801552576284782554915647708226844726139162899888943811351887,3618502788666131106986593281521497120414687020801267626233049500247151083489)]
  | 15 => [(0,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 16 => [(0,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 17 => [(0,116725896408584874418922363920048294206925387767782826652679016137004873660),
      (116725896408584874418922363920048294206925387767782826652679016137004873661,241233519244408740465772885434766474694312468053417841748869966683143405565),
      (241233519244408740465772885434766474694312468053417841748869966683143405566,374327874689599769688268270502223840042898657324269064782729258646257008636),
      (374327874689599769688268270502223840042898657324269064782729258646257008637,516928969809447300998084754503071017202098145828752518033292785749593011926),
      (516928969809447300998084754503071017202098145828752518033292785749593011927,670093109012246501293813570652129096373090189037271782635749907453176126571),
      (670093109012246501293813570652129096373090189037271782635749907453176126572,835039105076799486227675372658807027788004697107984836823011423133957942343),
      (835039105076799486227675372658807027788004697107984836823011423133957942344,1013180780826516709956246118826019193716112365824354935345253860069202303376),
      (1013180780826516709956246118826019193716112365824354935345253860069202303377,1206167596222043702328864427173832373471562340267089208744349833415717027829),
      (1206167596222043702328864427173832373471562340267089208744349833415717027830,1415935873825877389690406066682324960162268834226582984178149804444537380495),
      (1415935873825877389690406066682324960162268834226582984178149804444537380496,1644773994848241412266633309782498691097585009455121648287749772839614128858),
      (1644773994848241412266633309782498691097585009455121648287749772839614128859,1895406222634640103659644099844593729741026534705425899455406881081841043732),
      (1895406222634640103659644099844593729741026534705425899455406881081841043733,2171101673199678664191955968912898272248812212480760575739829700148290650093),
      (2171101673199678664191955968912898272248812212480760575739829700148290650094,2475817697508405494253984876830498029757417435285077849527875973853313899229),
      (2475817697508405494253984876830498029757417435285077849527875973853313899230,2814391057851435305434016996738942204766978793956541487070149611303339731602),
      (2814391057851435305434016996738942204766978793956541487070149611303339731603,3192796578234821564988170542518968047424723841883471434911514264923956838372),
      (3192796578234821564988170542518968047424723841883471434911514264923956838373,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 18 => [(0,1033857939618894601996169509006142034404196291657505036066585571499186023853),
      (1033857939618894601996169509006142034404196291657505036066585571499186023854,2412335192444087404657728854347664746943124680534178417488699666831434055659),
      (2412335192444087404657728854347664746943124680534178417488699666831434055660,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 19 => [(0,172309656603149100332694918167690339067366048609584172677764261916531003975),
      (172309656603149100332694918167690339067366048609584172677764261916531003976,723700557733226221397318656304299424082937404160253525246609900049430216697),
      (723700557733226221397318656304299424082937404160253525246609900049430216698,2010279327036739503881440711956387289119270567111815347907249722359528379715),
      (2010279327036739503881440711956387289119270567111815347907249722359528379716,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 20 => [(0,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 21 => [(0,190447515192954268788768067448499848442878264252698296117528921065639530709),
      (190447515192954268788768067448499848442878264252698296117528921065639530710,1206167596222043702328864427173832373471562340267089208744349833415717027829),
      (1206167596222043702328864427173832373471562340267089208744349833415717027830,2960593190726834542079939957608497643975653017019218966917949591111305431945),
      (2960593190726834542079939957608497643975653017019218966917949591111305431946,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 22 => [(0,556692736717866324151783581772538018525336464738656557882007615422638628228),
      (556692736717866324151783581772538018525336464738656557882007615422638628229,1447401115466452442794637312608598848165874808320507050493219800098860433395),
      (1447401115466452442794637312608598848165874808320507050493219800098860433396,3101573818856683805988508527018426103212588874972515108199756714497558071561),
      (3101573818856683805988508527018426103212588874972515108199756714497558071562,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 23 => [(0,402055865407347900776288142391277457823854113422363069581449944471905675942),
      (402055865407347900776288142391277457823854113422363069581449944471905675943,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 24 => [(0,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 25 => [(0,516928969809447300998084754503071017202098145828752518033292785749593011926),
      (516928969809447300998084754503071017202098145828752518033292785749593011927,1206167596222043702328864427173832373471562340267089208744349833415717027829),
      (1206167596222043702328864427173832373471562340267089208744349833415717027830,1489971736509583396994479586508851755464871126212286669625373323631179857906),
      (1489971736509583396994479586508851755464871126212286669625373323631179857907,2171101673199678664191955968912898272248812212480760575739829700148290650092),
      (2171101673199678664191955968912898272248812212480760575739829700148290650093,3061810051948264782834809699748959101889350556062611068351041884824512455259),
      (3061810051948264782834809699748959101889350556062611068351041884824512455260,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 26 => [(0,657909597939296564906653323912999476439034003782048659315099909135845651542),
      (657909597939296564906653323912999476439034003782048659315099909135845651543,2412335192444087404657728854347664746943124680534178417488699666831434055658),
      (2412335192444087404657728854347664746943124680534178417488699666831434055659,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 27 => [(0,124775958229866589896089423500741280014299552441423021594243086215419002878),
      (124775958229866589896089423500741280014299552441423021594243086215419002879,278346368358933162075891790886269009262668232369328278941003807711319314113),
      (278346368358933162075891790886269009262668232369328278941003807711319314114,471978624608625796563468688894108320054089611408860994726049934814845793497),
      (471978624608625796563468688894108320054089611408860994726049934814845793498,723700557733226221397318656304299424082937404160253525246609900049430216697),
      (723700557733226221397318656304299424082937404160253525246609900049430216698,1064265526078273854996056847506322682474907947294490478303838088307985612790),
      (1064265526078273854996056847506322682474907947294490478303838088307985612791,1550786909428341902994254263509213051606294437486257554099878357248779035780),
      (1550786909428341902994254263509213051606294437486257554099878357248779035781,2302683592787537977173286633695498167536619013237170307602849681975459780401),
      (2302683592787537977173286633695498167536619013237170307602849681975459780402,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 28 => [(0,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 29 => [(0,134018621802449300258762714130425819274618037807454356527149981490635225313),
      (134018621802449300258762714130425819274618037807454356527149981490635225314,328954798969648282453326661956499738219517001891024329657549954567922825770),
      (328954798969648282453326661956499738219517001891024329657549954567922825771,638559315646964312997634108503793609484944768376694286982302852984791367673),
      (638559315646964312997634108503793609484944768376694286982302852984791367674,1206167596222043702328864427173832373471562340267089208744349833415717027828),
      (1206167596222043702328864427173832373471562340267089208744349833415717027829,2584644849047236504990423772515355086010490729143762590166463928747965059634),
      (2584644849047236504990423772515355086010490729143762590166463928747965059635,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 30 => [(0,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | 31 => [(0,212853105215654770999211369501264536494981589458898095660767617661597122557),
      (212853105215654770999211369501264536494981589458898095660767617661597122558,3618502788666131106986593281521497120414687020801267626233049500247151083488)]
  | _ => []

private def tiles (last : Int) : Int → List (Int×Int) → Prop
  | first, [] => first=last+1
  | first, (a,b)::rest => a=first ∧ a≤b ∧ tiles last (b+1) rest

private instance tiles_decidable (last first : Int) (cells : List (Int×Int)) :
    Decidable (tiles last first cells) := by
  induction cells generalizing first with
  | nil => change Decidable (first=last+1); infer_instance
  | cons cell rest ih =>
    rcases cell with ⟨a,b⟩
    change Decidable (a=first ∧ a≤b ∧ tiles last (b+1) rest)
    haveI := ih (b+1)
    infer_instance

private theorem tiles_cover (last first k : Int) (cells : List (Int×Int))
    (checked : tiles last first cells) (hl : first≤k) (hh : k≤last) :
    ∃ cell∈cells,cell.1≤k ∧ k≤cell.2 := by
  induction cells generalizing first with
  | nil => change first=last+1 at checked; omega
  | cons cell rest ih =>
    rcases cell with ⟨a,b⟩
    rcases checked with ⟨rfl,hab,tail⟩
    by_cases hk : k≤b
    · exact ⟨(a,b),by simp,hl,hk⟩
    · obtain ⟨cell,member,lower,upper⟩ := ih (b+1) tail (by omega)
      exact ⟨cell,List.mem_cons_of_mem _ member,lower,upper⟩

private def firstK (r : Nat) : Int := if r=0 then 1 else 0
private def lastK (r : Nat) : Int := ((p:Int)-1-(r:Int))/32

/-- Finite arithmetic certificates; each sign/parity check covers its full interval. -/
private theorem intervals_checked : ∀r : Fin 32,
    tiles (lastK r.val) (firstK r.val) (intervals r.val) ∧
      ∀cell∈intervals r.val,
        traceOK cell.1 cell.2 5 (initial r.val) ∧
          traceWord (affineTrace cell.1 5 (initial r.val))∈Prefix1590Codec.rawWords := by
  decide +kernel

section
attribute [local irreducible] SkywalkTrace.trace SkywalkTrace.next SkywalkRails.step

private theorem traceWord_congr (a b : List (Bool×Bool))
    (same : ∀i<5,a.getD i (false,false)=b.getD i (false,false)) : traceWord a=traceWord b := by
  simp only [traceWord,same 0 (by decide),same 1 (by decide),same 2 (by decide),
    same 3 (by decide),same 4 (by decide)]

private theorem traceWord_firstFive (n : Nat) (hn : 5≤n) (r : SkywalkRails.State) :
    traceWord (SkywalkTrace.trace n r)=traceWord (SkywalkTrace.trace 5 r) := by
  apply traceWord_congr
  intro i hi
  rw [SkywalkTrace.trace_getD_code n r i (by omega) (false,false),
    SkywalkTrace.trace_getD_code 5 r i hi (false,false)]

private theorem initial_state_eq (r : Nat) (k x : Int)
    (decomposition : x=32*k+(r:Int)) :
    evalState (initial r) k=SkywalkRails.encode false false x (p:Int) := by
  apply SkywalkRails.State.ext
  · exact show 32*k+((r:Int)+(p:Int))=x+(p:Int) by omega
  · exact show 32*k+(r:Int)=x by omega
  · rfl

private theorem trace_domain_transport (a b : SkywalkRails.State) (same : a=b)
    (cs : List (Bool×Bool)) (semantic : SkywalkTrace.trace 5 a=cs)
    (member : traceWord cs∈Prefix1590Codec.rawWords) :
    traceWord (SkywalkTrace.trace 512 b)∈Prefix1590Codec.rawWords := by
  cases same
  have wordEq := (traceWord_firstFive 512 (by decide) a).trans (congrArg traceWord semantic)
  exact Eq.mp (congrArg (fun n : Nat => n∈Prefix1590Codec.rawWords) wordEq.symm) member

/-- Every canonical nonzero input has one of the exact114 raw prefix words. -/
theorem trace_raw_domain (x : Nat) (hx0 : 0<x) (hx : x<p) :
    traceWord (SkywalkTrace.trace 512 (SkywalkRails.encode false false (x:Int) (p:Int)))∈
      Prefix1590Codec.rawWords := by
  let r : Fin 32 := ⟨x%32,Nat.mod_lt _ (by decide)⟩
  let k : Int := (x/32:Nat)
  have decomposition : (x:Int)=32*k+(r.val:Int) := by dsimp only [k,r]; omega
  have lower : firstK r.val≤k := by
    unfold firstK
    split_ifs with hr
    · have xp : (0:Int)<x := by exact_mod_cast hx0
      omega
    · have kn : (0:Int)≤k := by dsimp only [k]; positivity
      exact kn
  have upper : k≤lastK r.val := by
    have xp : (x:Int)<(p:Int) := by exact_mod_cast hx
    unfold lastK
    omega
  have checked := intervals_checked r
  obtain ⟨cell,member,kl,kh⟩ := tiles_cover (lastK r.val) (firstK r.val) k
    (intervals r.val) checked.1 lower upper
  have semantic := trace_sound cell.1 cell.2 k kl kh 5 (initial r.val)
    (checked.2 cell member).1
  exact trace_domain_transport (evalState (initial r.val) k)
    (SkywalkRails.encode false false (x:Int) (p:Int))
    (initial_state_eq r.val k (x:Int) decomposition)
    (affineTrace cell.1 5 (initial r.val)) semantic (checked.2 cell member).2

end

/-- Read the same first packet from the physical raw history. -/
theorem origin_raw_domain (w : Nat → Wire) (origin : BasisState)
    (x : Nat) (hx0 : 0<x) (hx : x<p)
    (trace : skywalkTapeControls origin (skywalkSharedTape w)=
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x:Int) (p:Int))) :
    Prefix1590Codec.rawCodeOf
      (fun q => origin (MeasuredCodec5.label (History5.historyMap w 0) q))∈Prefix1590Codec.rawWords := by
  have read : Prefix1590Codec.rawCodeOf
      (fun q => origin (MeasuredCodec5.label (History5.historyMap w 0) q))=
      traceWord (skywalkTapeControls origin (skywalkSharedTape w)) := rfl
  rw [read,trace]
  exact trace_raw_domain x hx0 hx

end ECDSAAdd.Entrant.Prefix1590Domain
end

end Prefix1590Section

/-! ### OddCell -/
section OddCellSection

/-
Odd-word lifetime half-step (P1Life) and odd-word converters for ShorECDLP.
Ported from Apache-2.0 ecdsafail-lean (cryptography.consulting attribution).
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

open ECDSAAdd ECDSAAdd.Frontier

section
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum

def program (a t c z : Wire) : Program :=
  [.CX a t,.CX z c,.X c,.CCX t c z,.CX t c,.CX a c,.X c,.CX c t]

theorem correct (a t c z : Wire) (hn : [a,t,c,z].Nodup)
    (s : State) (m : List Bool) (hz : s.basis z=s.basis t) :
    run (program a t c z) m s=
      ⟨s.phase,writeBit (writeBit s.basis t (sumBit (s.basis a) (s.basis t) (s.basis c)))
        z (carryBit (s.basis a) (s.basis t) (!s.basis c))⟩ := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at hn
  obtain ⟨⟨hat,hac,haz⟩,⟨htc,htz⟩,hcz⟩:=hn
  have hta:=Ne.symm hat
  have hca:=Ne.symm hac
  have hza:=Ne.symm haz
  have hct:=Ne.symm htc
  have hzt:=Ne.symm htz
  have hzc:=Ne.symm hcz
  simp only [program,run]
  apply congrArg (State.mk s.phase)
  funext w
  by_cases ha : w=a <;> by_cases ht : w=t <;>
    by_cases hc : w=c <;> by_cases hzz : w=z <;>
    simp_all [writeBit,Function.update,sumBit,carryBit]
  all_goals cases s.basis a <;> cases s.basis t <;> cases s.basis c <;> simp_all

theorem counts (a t c z : Wire) :
    toffoliCount (program a t c z)=1 ∧ measurementCount (program a t c z)=0 := by
  constructor <;> rfl

theorem physical (a t c z : Wire) (hn : [a,t,c,z].Nodup) :
    GatePhysical (program a t c z) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at hn
  simp_all [program,GatePhysical,PhysicalInstr,ProperGate,ne_comm]






theorem equals_old (a t c z k : Wire) (hn : [a,t,c,z,k].Nodup)
    (s : State) (m : List Bool) (hz : s.basis z=s.basis t) (hk : s.basis k=false) :
    run (addInPlace [a,a] [t,z] [k] c) m s=run (program a t c z) m s := by
  have oldND : (c :: ([t,z]++[k])).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h:=List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_nil,List.count_append] at h ⊢
    omega
  have newND : [a,t,c,z].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h:=List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_nil] at h ⊢
    omega
  have dis : List.Disjoint [a,a] (c :: ([t,z]++[k])) := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true] at hn
    simp only [List.disjoint_left,List.mem_cons,List.not_mem_nil,or_false,List.mem_append]
    intro q h hq
    rcases h with rfl|rfl <;> itauto
  have old:=GuardCompression.addInPlace_readonly_correct [a,a] [t,z] [k] c oldND dis
    (by rfl) (by rfl) s m (by
      intro q hq
      have eq : q=k := List.mem_singleton.mp hq
      rw [eq]
      exact hk)
  have htz : t≠z := by
    have h:=List.nodup_iff_count.mp hn t
    intro eq; subst z
    simp only [List.count_cons,List.count_nil,beq_self_eq_true,if_true] at h
    omega
  have hzt:=Ne.symm htz
  rw [correct a t c z newND s m hz]
  have state_eta : (run (addInPlace [a,a] [t,z] [k] c) m s)=
      ⟨(run (addInPlace [a,a] [t,z] [k] c) m s).phase,(run (addInPlace [a,a] [t,z] [k] c) m s).basis⟩ := rfl
  rw [state_eta,old.1]
  apply congrArg (State.mk s.phase)
  funext q
  have value : regValue [t,z] (run (addInPlace [a,a] [t,z] [k] c) m s).basis=
      regValue [t,z] (writeBit (writeBit s.basis t (sumBit (s.basis a) (s.basis t) (s.basis c)))
        z (carryBit (s.basis a) (s.basis t) (!s.basis c))) := by
    rw [old.2.2]
    cases ha:s.basis a <;> cases ht:s.basis t <;> cases hc:s.basis c <;>
      simp [regValue,writeBit,Function.update,sumBit,carryBit,hz,ha,ht,hc,htz,hzt]
  by_cases hq : q∈[t,z]
  · exact (regValue_eq_iff _ _ _).mp value q hq
  · have qt : q≠t := by simpa only [List.mem_cons,List.mem_singleton,not_or] using (fun e=>hq (by simp [e]))
    have qz : q≠z := by intro e; exact hq (by simp [e])
    simpa [writeBit,Function.update,qt,qz] using old.2.1 q hq

def addPrefix : List Wire → List Wire → List Wire → Wire → Wire → Wire → Wire → Program
  | [],[],[],a,t,z,cin => program a t cin z
  | x::xs,y::ys,k::ks,a,t,z,cin =>
      majority x y cin k++addPrefix xs ys ks a t z k++eraseCarry x y cin k++[.CX x y,.CX cin y]
  | _,_,_,_,_,_,_ => []

theorem addPrefix_counts (x y carry : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length) :
    toffoliCount (addPrefix x y carry a t z cin)=x.length+1 ∧
    measurementCount (addPrefix x y carry a t z cin)=x.length := by
  induction x generalizing y carry cin with
  | nil =>
    have ye:y=[] := List.eq_nil_of_length_eq_zero hy
    have ce:carry=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst carry
    exact counts a t cin z
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have step:=ih ys ks k (by simpa using hy) (by simpa using hc)
        simp only [addPrefix,toffoliCount_append,measurementCount_append]
        simp only [majority,eraseCarry,toffoliCount,measurementCount] at *
        simp only [List.length_cons]
        omega

end ECDSAAdd.Entrant.CoherentTail

end

section
-- Q5 helper ShiftedTail
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic
private theorem q5_ShiftedTail_append_run (P Q : Program) (m : List Bool) (s : State) :
    run (P++Q) m s=run Q (m.drop (measurementCount P)) (run P m s) := by
  rw [run_append,run_take]

theorem shifted (x y carry : List Wire) (a t z last cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length)
    (hn : (x++[a]++y++[t,z]++carry++[last,cin]).Nodup)
    (s : State) (m : List Bool) (hz : s.basis z=s.basis t)
    (clean : ∀q∈carry++[last],s.basis q=false) :
    run (addInPlace (x++[a,a]) (y++[t,z]) (carry++[last]) cin) (false::m) s=
      run (addPrefix x y carry a t z cin) m s := by
  induction x generalizing y carry cin s m with
  | nil =>
    have ye:y=[] := List.eq_nil_of_length_eq_zero hy
    have ce:carry=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst carry
    have nd : [a,t,cin,z,last].Nodup := by
      apply List.nodup_iff_count.mpr; intro q
      have h:=List.nodup_iff_count.mp hn q
      simp only [List.nil_append,List.count_append,List.count_cons,List.count_nil] at h ⊢
      omega
    have old:=equals_old a t cin z last nd s (false::m) hz (clean last (by simp))
    simp only [List.nil_append,addPrefix]
    rw [old]
    simp only [addPrefix,program,run]
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have hy' : ys.length=xs.length := by simpa using hy
        have hc' : ks.length=xs.length := by simpa using hc
        have nd : [b,d,cin,k].Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h:=List.nodup_iff_count.mp hn q
          simp only [List.count_append,List.count_cons,List.count_nil] at h ⊢
          omega
        have nd' : (xs++[a]++ys++[t,z]++ks++[last,k]).Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h:=List.nodup_iff_count.mp hn q
          simp only [List.count_append,List.count_cons,List.count_nil] at h ⊢
          omega
        have away (q : Wire) (hq : q∈[t,z]++ks++[last]) : q≠k := by
          have ndq:=List.nodup_iff_count.mp hn q
          have pos:=List.count_pos_iff.mpr hq
          intro eq; subst q
          simp only [List.count_append,List.count_cons,List.count_nil] at ndq pos
          simp only [beq_self_eq_true,if_true] at ndq
          omega
        let mid:=run (majority b d cin k) m s
        have mid_eq := majority_correct b d cin k nd s m
        have same : run (majority b d cin k) (false::m) s=mid := by
          rw [majority_correct b d cin k nd s (false::m)]
          exact mid_eq.symm
        have hz' : mid.basis z=mid.basis t := by
          rw [show mid=run (majority b d cin k) m s from rfl,mid_eq]
          simpa [writeBit,Function.update,away z (by simp),away t (by simp)] using hz
        have clean' : ∀q∈ks++[last],mid.basis q=false := by
          intro q hq
          rw [show mid=run (majority b d cin k) m s from rfl,mid_eq]
          have ne:=away q (by simp only [List.mem_append] at hq ⊢; itauto)
          simpa [writeBit,Function.update,ne] using clean q (by simp only [List.mem_append,List.mem_cons] at hq ⊢; itauto)
        have ih':=ih ys ks k hy' hc' nd' mid m hz' clean'
        have oldM : measurementCount (addInPlace (xs++[a,a]) (ys++[t,z]) (ks++[last]) k)=xs.length+1 := by
          have h:=(addInPlace_counts (xs++[a,a]) (ys++[t,z]) (ks++[last]) k
            (by simp [hy']) (by simp [hy',hc'])).2
          simpa [hy'] using h
        have newM:measurementCount (addPrefix xs ys ks a t z k)=xs.length :=
          (addPrefix_counts xs ys ks a t z k hy' hc').2
        have shape : addInPlace ((b::xs)++[a,a]) ((d::ys)++[t,z]) ((k::ks)++[last]) cin=
            majority b d cin k++addInPlace (xs++[a,a]) (ys++[t,z]) (ks++[last]) k++
              eraseCarry b d cin k++[ECDSAAdd.Instr.CX b d,.CX cin d] := by
          cases xs <;> cases ys <;> rfl
        rw [shape]
        simp only [addPrefix,q5_ShiftedTail_append_run,measurementCount_append]
        have majM : measurementCount (majority b d cin k)=0 := rfl
        simp only [majM,Nat.zero_add,List.drop_zero,oldM,newM,List.drop_succ_cons]
        rw [same,ih']
        rfl

theorem readonly_record_independent (x y carry : List Wire) (cin : Wire)
    (hn : (cin::(y++carry)).Nodup) (hd : List.Disjoint x (cin::(y++carry)))
    (hx : x.length=y.length) (hc : carry.length+1=y.length)
    (s : State) (m n : List Bool) (clean : ∀q∈carry,s.basis q=false) :
    run (addInPlace x y carry cin) m s=run (addInPlace x y carry cin) n s := by
  have a:=GuardCompression.addInPlace_readonly_correct x y carry cin hn hd hx hc s m clean
  have b:=GuardCompression.addInPlace_readonly_correct x y carry cin hn hd hx hc s n clean
  change (⟨(run (addInPlace x y carry cin) m s).phase,(run (addInPlace x y carry cin) m s).basis⟩ : State)=
    ⟨(run (addInPlace x y carry cin) n s).phase,(run (addInPlace x y carry cin) n s).basis⟩
  rw [a.1,b.1]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases hq:q∈y
  · exact (regValue_eq_iff y _ _).mp (a.2.2.trans b.2.2.symm) q hq
  · exact (a.2.1 q hq).trans (b.2.1 q hq).symm

theorem same_records (x y carry : List Wire) (a t z last cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length)
    (hn : (x++[a]++y++[t,z]++carry++[last,cin]).Nodup)
    (s : State) (m : List Bool) (hz : s.basis z=s.basis t)
    (clean : ∀q∈carry++[last],s.basis q=false) :
    run (addInPlace (x++[a,a]) (y++[t,z]) (carry++[last]) cin) m s=
      run (addPrefix x y carry a t z cin) m s := by
  have nd : (cin::((y++[t,z])++(carry++[last]))).Nodup := by
    apply List.nodup_iff_count.mpr; intro q
    have h:=List.nodup_iff_count.mp hn q
    simp only [List.count_append,List.count_cons,List.count_nil] at h ⊢
    omega
  have hd : List.Disjoint (x++[a,a]) (cin::((y++[t,z])++(carry++[last]))) := by
    have h : List.Disjoint (x++[a]) (y++[t,z]++carry++[last,cin]) := by
      have nd' : ((x++[a])++(y++[t,z]++carry++[last,cin])).Nodup := by
        simpa only [List.append_assoc] using hn
      exact (List.nodup_append'.mp nd').2.2
    apply List.disjoint_left.mpr
    intro q hq hbad
    apply List.disjoint_left.mp h
    · simpa only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] using hq
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hbad ⊢
      itauto
  have eq:=readonly_record_independent (x++[a,a]) (y++[t,z]) (carry++[last]) cin nd hd
    (by simp [hy]) (by simp [hy,hc]) s m (false::m) clean
  exact eq.trans (shifted x y carry a t z last cin hy hc hn s m hz clean)
end ECDSAAdd.Entrant.CoherentTail

end

section
-- Q5 helper InverseTail
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum

def outputVariant (a t c z : Wire) : Program :=
  [.X a,.X c,.CX c t,.X c,.CX a c,.CX t c,.CCX t c z,.X c,.CX z c,.CX a t,.X c,.X a]

























theorem old_general (a t c z k : Wire) (hn : [a,t,c,z,k].Nodup)
    (s : State) (m : List Bool) (hk : s.basis k=false) :
    run (addInPlace [a,a] [t,z] [k] c) m s=
      ⟨s.phase,writeBit (writeBit s.basis t (sumBit (s.basis a) (s.basis t) (s.basis c)))
        z (s.basis z ^^ s.basis a ^^ carryBit (s.basis a) (s.basis t) (s.basis c))⟩ := by
  have oldND : (c :: ([t,z]++[k])).Nodup := by
    apply List.nodup_iff_count.mpr; intro q
    have h:=List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_nil,List.count_append] at h ⊢
    omega
  have dis : List.Disjoint [a,a] (c :: ([t,z]++[k])) := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true] at hn
    simp only [List.disjoint_left,List.mem_cons,List.not_mem_nil,or_false,List.mem_append]
    intro q h hq
    rcases h with rfl|rfl <;> tauto
  have old:=GuardCompression.addInPlace_readonly_correct [a,a] [t,z] [k] c oldND dis
    (by rfl) (by rfl) s m (by
      intro q hq
      have eq:q=k:=List.mem_singleton.mp hq
      rw [eq]
      exact hk)
  have htz : t≠z := by
    have h:=List.nodup_iff_count.mp hn t
    intro eq; subst z
    simp only [List.count_cons,List.count_nil,beq_self_eq_true,if_true] at h
    omega
  have hzt:=Ne.symm htz
  have eta : (run (addInPlace [a,a] [t,z] [k] c) m s)=
      ⟨(run (addInPlace [a,a] [t,z] [k] c) m s).phase,(run (addInPlace [a,a] [t,z] [k] c) m s).basis⟩ := rfl
  rw [eta,old.1]
  apply congrArg (State.mk s.phase)
  funext q
  have value : regValue [t,z] (run (addInPlace [a,a] [t,z] [k] c) m s).basis=
      regValue [t,z] (writeBit (writeBit s.basis t (sumBit (s.basis a) (s.basis t) (s.basis c)))
        z (s.basis z ^^ s.basis a ^^ carryBit (s.basis a) (s.basis t) (s.basis c))) := by
    rw [old.2.2]
    cases ha:s.basis a <;> cases ht:s.basis t <;> cases hc:s.basis c <;> cases hz:s.basis z <;>
      simp [regValue,writeBit,Function.update,sumBit,carryBit,ha,ht,hc,hz,htz,hzt]
  by_cases hq : q∈[t,z]
  · exact (regValue_eq_iff _ _ _).mp value q hq
  · have qt : q≠t := by intro e; exact hq (by simp [e])
    have qz : q≠z := by intro e; exact hq (by simp [e])
    simpa [writeBit,Function.update,qt,qz] using old.2.1 q hq























theorem outputVariant_counts (a t c z : Wire) :
    toffoliCount (outputVariant a t c z)=1 ∧ measurementCount (outputVariant a t c z)=0 := by
  constructor <;> rfl

theorem outputVariant_physical (a t c z : Wire) (hn : [a,t,c,z].Nodup) :
    GatePhysical (outputVariant a t c z) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at hn
  simp_all [outputVariant,GatePhysical,PhysicalInstr,ProperGate,ne_comm]






def addPrefixOut : List Wire → List Wire → List Wire → Wire → Wire → Wire → Wire → Program
  | [],[],[],a,t,z,cin => outputVariant a t cin z
  | x::xs,y::ys,k::ks,a,t,z,cin =>
      majority x y cin k++addPrefixOut xs ys ks a t z k++eraseCarry x y cin k++[.CX x y,.CX cin y]
  | _,_,_,_,_,_,_ => []

theorem addPrefixOut_counts (x y carry : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length) :
    toffoliCount (addPrefixOut x y carry a t z cin)=x.length+1 ∧
    measurementCount (addPrefixOut x y carry a t z cin)=x.length := by
  induction x generalizing y carry cin with
  | nil =>
    have ye:y=[] := List.eq_nil_of_length_eq_zero hy
    have ce:carry=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst carry
    exact outputVariant_counts a t cin z
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have step:=ih ys ks k (by simpa using hy) (by simpa using hc)
        simp only [addPrefixOut,toffoliCount_append,measurementCount_append]
        simp only [majority,eraseCarry,toffoliCount,measurementCount] at *
        simp only [List.length_cons]
        omega


end ECDSAAdd.Entrant.CoherentTail

end

section
-- Q5 helper OutputShift
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic
















































































































































end ECDSAAdd.Entrant.CoherentTail

end

section
-- Q5 helper SubWrapper
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic








def subPrefix (x y carry : List Wire) (a t z cin : Wire) : Program :=
  notRegister (y++[t,z])++addPrefixOut x y carry a t z cin++notRegister (y++[t,z])












































end ECDSAAdd.Entrant.CoherentTail

end

section
-- Q5 helper TailAdapters
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum ECDSAAdd.Challenge FieldRename

theorem addPrefix_natural (f : Wire → Wire) (x y carry : List Wire) (a t z cin : Wire) :
    renameProgram f (addPrefix x y carry a t z cin)=
      addPrefix (x.map f) (y.map f) (carry.map f) (f a) (f t) (f z) (f cin) := by
  induction x generalizing y carry cin with
  | nil => cases y <;> cases carry <;> rfl
  | cons b xs ih =>
    cases y with
    | nil => cases carry <;> rfl
    | cons d ys =>
      cases carry with
      | nil => rfl
      | cons k ks =>
        simp only [addPrefix,List.map_cons,rename_append,majority_natural,eraseCarry_natural,ih]
        rfl

theorem addPrefix_gateSlots (x y carry : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length) :
    gateSlots (addPrefix x y carry a t z cin)=12*x.length+8 := by
  induction x generalizing y carry cin with
  | nil =>
    have ye:y=[] := List.eq_nil_of_length_eq_zero hy
    have ce:carry=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst carry
    rfl
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have step:=ih ys ks k (by simpa using hy) (by simpa using hc)
        simp only [addPrefix,gateSlots_append,step,List.length_cons]
        simp only [majority,eraseCarry,gateSlots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,instructionSlots,List.length_cons,List.length_nil]
        omega
















theorem addPrefixOut_gateSlots (x y carry : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length) :
    gateSlots (addPrefixOut x y carry a t z cin)=12*x.length+12 := by
  induction x generalizing y carry cin with
  | nil =>
    have ye:y=[] := List.eq_nil_of_length_eq_zero hy
    have ce:carry=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst carry
    rfl
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have step:=ih ys ks k (by simpa using hy) (by simpa using hc)
        simp only [addPrefixOut,gateSlots_append,step,List.length_cons]
        simp only [majority,eraseCarry,gateSlots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,instructionSlots,List.length_cons,List.length_nil]
        omega

end ECDSAAdd.Entrant.CoherentTail

end

section
-- Q5 helper TailPhysical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum

theorem addPrefix_physical (x y carry : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length)
    (hn : (cin::(x++y++carry++[a,t,z])).Nodup) :
    GatePhysical (addPrefix x y carry a t z cin) := by
  induction x generalizing y carry cin with
  | nil =>
    have ye:y=[] := List.eq_nil_of_length_eq_zero hy
    have ce:carry=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst carry
    apply physical a t cin z
    apply List.nodup_iff_count.mpr; intro q
    have h:=List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have ht : (k::(xs++ys++ks++[a,t,z])).Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h:=List.nodup_iff_count.mp hn q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have hs : [b,d,cin,k].Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h:=List.nodup_iff_count.mp hn q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have child:=ih ys ks k (by simpa using hy) (by simpa using hc) ht
        simp only [addPrefix,gatePhysical_append]
        refine ⟨⟨⟨majority_physical _ _ _ _ hs,child⟩,eraseCarry_physical _ _ _ _⟩,?_⟩
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
          not_or,not_false_eq_true,and_true] at hs
        have hd : cin≠d := Ne.symm hs.2.1.1
        simp [GatePhysical,PhysicalInstr,ProperGate,hs.1.1,hd]

theorem addPrefix_support (x y carry : List Wire) (a t z cin : Wire) :
    ∀q∈wires (addPrefix x y carry a t z cin),q∈x++y++carry++[a,t,z,cin] := by
  induction x generalizing y carry cin with
  | nil =>
    cases y <;> cases carry <;> intro q h <;>
      simp [addPrefix,program,wires,Instr.wires] at h ⊢ <;> itauto
  | cons b xs ih =>
    cases y with
    | nil => cases carry <;> intro q h <;> simp [addPrefix,wires] at h
    | cons d ys =>
      cases carry with
      | nil => intro q h; simp [addPrefix,wires] at h
      | cons k ks =>
        intro q h
        have child:=ih ys ks k q
        simp only [addPrefix,wires_append,Finset.mem_union] at h
        rcases h with ((h|h)|h)|h
        · simp [majority,wires,Instr.wires] at h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
          itauto
        · have hq:=child h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
          itauto
        · rw [eraseCarry_wires] at h
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
          itauto
        · simp [wires,Instr.wires] at h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
          tauto

theorem addPrefixOut_physical (x y carry : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length)
    (hn : (cin::(x++y++carry++[a,t,z])).Nodup) :
    GatePhysical (addPrefixOut x y carry a t z cin) := by
  induction x generalizing y carry cin with
  | nil =>
    have ye:y=[] := List.eq_nil_of_length_eq_zero hy
    have ce:carry=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst carry
    apply outputVariant_physical a t cin z
    apply List.nodup_iff_count.mpr; intro q
    have h:=List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have ht : (k::(xs++ys++ks++[a,t,z])).Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h:=List.nodup_iff_count.mp hn q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have hs : [b,d,cin,k].Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h:=List.nodup_iff_count.mp hn q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have child:=ih ys ks k (by simpa using hy) (by simpa using hc) ht
        simp only [addPrefixOut,gatePhysical_append]
        refine ⟨⟨⟨majority_physical _ _ _ _ hs,child⟩,eraseCarry_physical _ _ _ _⟩,?_⟩
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
          not_or,not_false_eq_true,and_true] at hs
        have hd : cin≠d := Ne.symm hs.2.1.1
        simp [GatePhysical,PhysicalInstr,ProperGate,hs.1.1,hd]

theorem addPrefixOut_support (x y carry : List Wire) (a t z cin : Wire) :
    ∀q∈wires (addPrefixOut x y carry a t z cin),q∈x++y++carry++[a,t,z,cin] := by
  induction x generalizing y carry cin with
  | nil =>
    cases y <;> cases carry <;> intro q h <;>
      simp [addPrefixOut,outputVariant,wires,Instr.wires] at h ⊢ <;> itauto
  | cons b xs ih =>
    cases y with
    | nil => cases carry <;> intro q h <;> simp [addPrefixOut,wires] at h
    | cons d ys =>
      cases carry with
      | nil => intro q h; simp [addPrefixOut,wires] at h
      | cons k ks =>
        intro q h
        have child:=ih ys ks k q
        simp only [addPrefixOut,wires_append,Finset.mem_union] at h
        rcases h with ((h|h)|h)|h
        · simp [majority,wires,Instr.wires] at h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
          itauto
        · have hq:=child h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
          itauto
        · rw [eraseCarry_wires] at h
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
          itauto
        · simp [wires,Instr.wires] at h
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
          itauto

end ECDSAAdd.Entrant.CoherentTail

end

section
-- Q5 helper TailSubAdapters
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.CoherentTail
open ECDSAAdd.Arithmetic ECDSAAdd.RecordedQuantum ECDSAAdd.Challenge FieldRename







theorem subPrefix_physical (x y carry : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : carry.length=x.length)
    (hn : (cin::(x++y++carry++[a,t,z])).Nodup) :
    GatePhysical (subPrefix x y carry a t z cin) := by
  simp only [subPrefix,gatePhysical_append]
  exact ⟨⟨notRegister_physical _,addPrefixOut_physical x y carry a t z cin hy hc hn⟩,
    notRegister_physical _⟩

theorem subPrefix_support (x y carry : List Wire) (a t z cin : Wire) :
    ∀q∈wires (subPrefix x y carry a t z cin),q∈x++y++carry++[a,t,z,cin] := by
  intro q h
  simp only [subPrefix,wires_append,Finset.mem_union,notRegister_wires,List.mem_toFinset] at h
  rcases h with (h|h)|h
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢; itauto
  · exact addPrefixOut_support x y carry a t z cin q h
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢; itauto
end ECDSAAdd.Entrant.CoherentTail
end

section
namespace ECDSAAdd.Arithmetic.Q6LowerExposure
open BalancedCleanup

def expose (sign low first : Wire) : Program :=
  [.X low,.CX sign low,.CX first low]

theorem expose_correct (sign low first : Wire) (hs : sign≠low) (hf : first≠low)
    (s : State) (m : List Bool)
    (h : s.basis first=!(s.basis sign ^^ s.basis low)) :
    (run (expose sign low first) m s).phase=s.phase ∧
    (run (expose sign low first) m s).basis low=false ∧
    (∀q,q≠low→(run (expose sign low first) m s).basis q=s.basis q) := by
  refine ⟨rfl,?_,?_⟩
  · cases a : s.basis sign <;> cases b : s.basis low <;>
      simp [expose,run,writeBit,hs,hf,h,a,b]
  · intro q hq; simp [expose,run,writeBit,hq]

theorem expose_counts (sign low first : Wire) :
    toffoliCount (expose sign low first)=0 ∧
    measurementCount (expose sign low first)=0 := by constructor <;> rfl

theorem prepareCompare_low_relation (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (X : Nat) (hX : X<2^255) (s : State) (m : List Bool)
    (hr : regValue L.r s.basis=X) :
    let t := run (prepareCompare L) m s
    t.basis L.r0=!(t.basis L.sign ^^ t.basis L.lower) := by
  let v1 := run (rotateLeft L.r) m s
  let ins : Program := [ECDSAAdd.Instr.X L.r0,.CX L.sign L.r0,.CX L.lower L.r0]
  let v2 := run ins m v1
  let v3 := run (signComplement L.sign L.y) m v2
  let v4 := run (signComplement L.lower L.y) m v3
  let v5 := run [ECDSAAdd.Instr.X L.rmsb] m v4
  let v6 := run [ECDSAAdd.Instr.X L.ymsb] m v5
  have w := widths L hw
  have d := List.nodup_append'.mp (L.dataND hn)
  have dr := d.1
  have dy := (List.nodup_append'.mp d.2.1).1
  have dis := d.2.2
  have r0R : L.r0∈L.r := by simp [Layout.r,Layout.low]
  have rmR : L.rmsb∈L.r := by simp [Layout.r]
  have r0Y : L.r0∉L.y := fun h => List.disjoint_left.mp dis r0R (by simp [h])
  have away (q : Wire) (hq : q∈[L.sign,L.lower]) : q∉L.r ∧ q∉L.y := by
    have a := L.flagAway hn q (by simp only [List.mem_cons] at hq ⊢; itauto)
    exact ⟨fun h => a (by simp [h]),fun h => a (by simp [h])⟩
  have sr : L.sign≠L.r0 := fun e => (away _ (by simp)).1 (e ▸ r0R)
  have lr : L.lower≠L.r0 := fun e => (away _ (by simp)).1 (e ▸ r0R)
  have rot := (rotateLeft_spec L.r dr X (by rw [w.2.1]; omega) s m hr).2
  have low0 : v1.basis L.r0=false := by
    change (if v1.basis L.r0 then 1 else 0)+2*regValue (L.rtail++[L.rmsb]) v1.basis=2*X at rot
    cases e : v1.basis L.r0
    · rfl
    · simp [e] at rot; omega
  have rel2 : v2.basis L.r0=!(v2.basis L.sign ^^ v2.basis L.lower) := by
    cases a : v1.basis L.sign <;> cases b : v1.basis L.lower <;>
      simp [v2,ins,run,writeBit,sr,lr,low0,a,b]
  have sc := signComplement_correct L.sign L.y dy (away _ (by simp)).2 v2 m
  have lc := signComplement_correct L.lower L.y dy (away _ (by simp)).2 v3 m
  have preserve (q : Wire) (hq : q∈[L.r0,L.sign,L.lower]) : v6.basis q=v2.basis q := by
    have qy : q∉L.y := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl
      · exact r0Y
      · exact (away _ (by simp)).2
      · exact (away _ (by simp)).2
    have qm : q≠L.rmsb := by
      have cnt := List.nodup_iff_count.mp hn q
      simp only [Layout.wires] at cnt
      intro eq; subst q
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with e|e|e <;> rw [e] at cnt <;>
        simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true,List.count_nil] at cnt <;> omega
    have qym : q≠L.ymsb := fun e => qy (by simp [Layout.y,e])
    have tail : v6.basis q=v4.basis q := by simp [v6,v5,run,writeBit,qm,qym]
    exact tail.trans ((lc.2.1 q qy).trans (sc.2.1 q qy))
  have emptyRot (t : State) : run (rotateLeft L.r) (m.take 0) t=run (rotateLeft L.r) m t := by
    simpa only [(rotate_counts L.r).2.2.2] using run_take (rotateLeft L.r) m t
  have emptyS (t : State) : run (signComplement L.sign L.y) (m.take 0) t=run (signComplement L.sign L.y) m t := by
    simpa only [(signComplement_counts L.sign L.y).2] using run_take (signComplement L.sign L.y) m t
  have emptyL (t : State) : run (signComplement L.lower L.y) (m.take 0) t=run (signComplement L.lower L.y) m t := by
    simpa only [(signComplement_counts L.lower L.y).2] using run_take (signComplement L.lower L.y) m t
  have execute : run (prepareCompare L) m s=v6 := by
    simp only [prepareCompare,List.append_assoc,run_append,
      (rotate_counts L.r).2.2.2,(signComplement_counts L.sign L.y).2,
      (signComplement_counts L.lower L.y).2,measurementCount,List.drop_zero,emptyRot,emptyS,emptyL]
    rfl
  change (run (prepareCompare L) m s).basis L.r0=!
    ((run (prepareCompare L) m s).basis L.sign ^^ (run (prepareCompare L) m s).basis L.lower)
  rw [execute,preserve _ (by simp),preserve _ (by simp),preserve _ (by simp)]
  exact rel2
end ECDSAAdd.Arithmetic.Q6LowerExposure
end

section
namespace ECDSAAdd.Entrant.Q6Structural
open Arithmetic BalancedCircuit
def q6Carry (L : BalancedCircuit.Layout) : List Wire :=
  L.carry.take 254 ++ [L.lower] ++ L.carry.drop 255
end ECDSAAdd.Entrant.Q6Structural

namespace ECDSAAdd.Entrant.Q6StructuralCell
open Arithmetic BalancedCircuit Arithmetic.Q6LowerExposure
def exposure (L : BalancedCircuit.Layout) := expose L.sign L.lower L.r0
end ECDSAAdd.Entrant.Q6StructuralCell

namespace ECDSAAdd.Entrant.Q6EndpointCell
open Arithmetic Secp256k1 BalancedField MappedCompressed CompressedAllocation CompressedFieldSupport
abbrev ports := OneBankCell5.ports
abbrev ids := OneBankCell5.ids
abbrev workIds := OneBankCell5.workIds
abbrev ports_widths := OneBankCell5.ports_widths
abbrev ports_work := OneBankCell5.ports_work
abbrev ports_nodup := OneBankCell5.ports_nodup
abbrev ports_nodup_injective := OneBankCell5.ports_nodup_injective
abbrev clean_of_env_work := OneBankCell5.clean_of_env_work
def Clean (w : Nat → Wire) (origin : BasisState) : Prop :=
  ∀ q ∈ workIds.map w, origin q = false
theorem clean_work (w : Nat → Wire) (sign : Wire) (origin : BasisState)
    (h : Clean w origin) : ∀ q ∈ BalancedCircuit.work (ports w sign), origin q = false := by
  simpa only [ports_work] using h
end ECDSAAdd.Entrant.Q6EndpointCell
end

section
namespace ECDSAAdd.Entrant.Q6LifetimeResearch
open Arithmetic BalancedCircuit MappedCompressed RecordedQuantum Challenge

def move (retired host : Wire) (P : Program) : Program :=
  renameProgram (Equiv.swap retired host) P

def rawAdd (retired : Wire) (L : BalancedCircuit.Layout) : Program :=
  let ys := L.ylow
  let rs := L.low
  let cs := (Q6Structural.q6Carry L).take 255
  let a := ys.getD 0 0
  let b := rs.getD 0 0
  let c := cs.getD 0 0
  let clear := [Instr.CX L.parity b, .CX a b, .CX L.sign b]
  signComplement L.sign L.y ++ majority a b L.sign c ++ clear ++
    move retired b
      (CoherentTail.addPrefix (ys.drop 1) (rs.drop 1) (cs.drop 1)
        L.ymsb L.rmsb L.one c) ++ clear.reverse ++
    eraseCarry a b L.sign c ++ [.CX a b, .CX L.sign b] ++
    signComplement L.sign L.y

/-- Forward: after the raw shift, rmsb=lower. Only the low255 bits enter
the adder. Both CNOTs are charged, including restoration before the old tail. -/
def fold (retired : Wire) (L : BalancedCircuit.Layout) : Program :=
  [.CCX L.parity L.lower L.one, .CX L.lower L.rmsb] ++
    move retired L.rmsb
      (mappedAdd (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one) ++
    [.CX L.lower L.rmsb, .CX L.parity L.rmsb, .CX L.parity L.lower,
     .CX L.rmsb L.lower,
     .measureX L.one [] [.Z L.parity, .CZ L.parity L.rmsb]]

/-- Inverse: after its two leading CNOTs, rmsb=lower xor parity. -/
def unfoldStep (retired : Wire) (L : BalancedCircuit.Layout) : Program :=
  [.CX L.parity L.lower, .CX L.rmsb L.lower, .CCX L.parity L.lower L.one,
   .CX L.lower L.rmsb, .CX L.parity L.rmsb] ++
    move retired L.rmsb
      (mappedSub (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one) ++
    [.CX L.parity L.rmsb, .CX L.lower L.rmsb,
     .CX L.parity L.rmsb, .CX L.rmsb L.lower,
     .measureX L.one [] [.CZ L.parity L.rmsb]]

/-- A final comparator result is the final carry with a fixed complement.
Forward erases the known comparison result directly; inverse computes that
result directly. No scratch is used for the terminal carry. -/
def compareLeaf (forward : Bool) (a b cin target : Wire) : Program :=
  if forward then [.X target] ++ eraseCarry a b cin target
  else majority a b cin target ++ [.X target]

def compareChain (forward : Bool) :
    List Wire → List Wire → List Wire → Wire → Wire → Program
  | [a], [b], _, cin, target => compareLeaf forward a b cin target
  | a::a'::as, b::b'::bs, c::cs, cin, target =>
      majority a b cin c ++ compareChain forward (a'::as) (b'::bs) cs c target ++
        eraseCarry a b cin c
  | _, _, _, _, _ => []

/-- The original head computes its carry, then flips the initialized input
flag one back to zero. That clean flag hosts the retired ordinary carry in
the complete remaining chain, and is restored before the head correction. -/
def compare (retired : Wire) (forward : Bool) (L : BalancedCircuit.Layout) : Program :=
  let a := L.y.getD 0 0
  let b := L.r.getD 0 0
  let cs := (Q6Structural.q6Carry L).take 255
  let c := cs.getD 0 0
  notRegister (L.one::L.r) ++ majority a b L.one c ++ [.X L.one] ++
    move retired L.one
      (compareChain forward (L.y.drop 1) (L.r.drop 1) (cs.drop 1) c L.parity) ++
    [.X L.one] ++ eraseCarry a b L.one c ++ notRegister (L.one::L.r)

/-- The repeated top source and sign-extended output imply a quadratic
predicate for the old high data bit. Its X measurement replaces the old
affine top-carry target, with an immediate correction for every record. -/
def dependentTop (a b cin z : Wire) : Program :=
  [.measureX z [] [.CZ a b, .CZ a cin, .CZ b cin, .Z b, .Z cin],
   .CX a b, .CX cin b, .CX b z]

def addTop : List Wire → List Wire → List Wire → Wire → Program
  | [a,_], [b,z], _, cin => dependentTop a b cin z
  | a::a'::as, b::b'::bs, c::cs, cin =>
      majority a b cin c ++ addTop (a'::as) (b'::bs) cs c ++
        eraseCarry a b cin c ++ [.CX a b, .CX cin b]
  | _, _, _, _ => []

/-- Retain parity=r0 through rawSub. The complemented old r0 can be cleared
for the upper recursion and reconstructed before the head measurement.
The final two CNOTs erase parity from the reconstructed low result/source. -/
def rawSubTail (retired : Wire) (L : BalancedCircuit.Layout) : Program :=
  let xs := GuardCompression.source L
  let ys := BalancedCircuit.rawTarget L
  let cs := (Q6Structural.q6Carry L).take 255
  let a := xs.getD 0 0
  let b := ys.getD 0 0
  let c := cs.getD 0 0
  signComplement L.sign L.y ++ notRegister ys ++ majority a b L.sign c ++
    [.X b, .CX L.parity b] ++
    move retired b (addTop (xs.drop 1) (ys.drop 1) (cs.drop 1) c) ++
    [.CX L.parity b, .X b] ++ eraseCarry a b L.sign c ++
    [.CX a b, .CX L.sign b] ++ notRegister ys ++ signComplement L.sign L.y ++
    [.CX b L.parity, .CX (L.ylow.getD 0 0) L.parity, .CX L.rmsb L.one]

end ECDSAAdd.Entrant.Q6LifetimeResearch
end

section
namespace ECDSAAdd.Entrant.C4Lifetime
open Arithmetic RecordedQuantum Challenge

def eraseDependentTop (a b cin top : Wire) : Program :=
  [.measureX top [] [.CZ a b,.CZ a cin,.CZ b cin,.Z b,.Z cin]]

def dependentTop (a b cin top : Wire) : Program :=
  eraseDependentTop a b cin top ++ [.CX a b,.CX cin b,.CX b top]

theorem eraseDependentTop_correct (a b cin top : Wire)
    (nd : [a,b,cin,top].Nodup) (s : State) (m : List Bool)
    (ht : s.basis top =
      (carryBit (s.basis a) (s.basis b) (s.basis cin) ^^ s.basis b ^^ s.basis cin)) :
    run (eraseDependentTop a b cin top) m s =
      ⟨s.phase,writeBit s.basis top false⟩ := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at nd
  obtain ⟨⟨hab,hac,hat⟩,⟨hbc,hbt⟩,hct⟩ := nd
  have hta := Ne.symm hat
  have htb := Ne.symm hbt
  have htc := Ne.symm hct
  apply State.extensionality
  · cases hm : m.headD false <;>
      cases ha : s.basis a <;> cases hb : s.basis b <;> cases hc : s.basis cin <;>
      simp_all [eraseDependentTop,run,measureAndCorrect,correct,writeBit,
        Function.update,carryBit]
  · simp only [eraseDependentTop,run,measureAndCorrect,correct_basis]

theorem dependentTop_correct (a b cin top : Wire)
    (nd : [a,b,cin,top].Nodup) (s : State) (m : List Bool)
    (ht : s.basis top =
      (carryBit (s.basis a) (s.basis b) (s.basis cin) ^^ s.basis b ^^ s.basis cin)) :
    run (dependentTop a b cin top) m s =
      ⟨s.phase,writeBit
        (writeBit s.basis b (s.basis a ^^ s.basis b ^^ s.basis cin))
        top (s.basis a ^^ s.basis b ^^ s.basis cin)⟩ := by
  have erased := eraseDependentTop_correct a b cin top nd s m ht
  rw [dependentTop,run_append,run_take,erased]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at nd
  obtain ⟨⟨hab,hac,hat⟩,⟨hbc,hbt⟩,hct⟩ := nd
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hta := Ne.symm hat
  have hcb := Ne.symm hbc
  have htb := Ne.symm hbt
  have htc := Ne.symm hct
  apply State.extensionality
  · rfl
  · funext q
    by_cases qb : q=b <;> by_cases qt : q=top <;>
      cases ha : s.basis a <;> cases hb : s.basis b <;> cases hc : s.basis cin <;>
      simp_all [run,writeBit,Function.update]



































theorem dependentTop_counts (a b cin top : Wire) :
    toffoliCount (dependentTop a b cin top)=0 ∧
    measurementCount (dependentTop a b cin top)=1 ∧
    gateSlots (dependentTop a b cin top)=9 := by
  exact ⟨rfl,rfl,rfl⟩







theorem dependentTop_support (a b cin top : Wire) :
    wires (dependentTop a b cin top) ⊆ [a,b,cin,top].toFinset := by
  intro q hq
  simp [dependentTop,eraseDependentTop,wires,Instr.wires,correctionWires] at hq
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
  tauto

/-- All lower source bits are distinct from the final repeated source bit;
the final two target bits are explicit.  This is a finite recursive program. -/
def dependentAddPrefix : List Wire → List Wire → List Wire → Wire → Wire → Wire → Wire → Program
  | [],[],[],a,b,top,cin => dependentTop a b cin top
  | x::xs,y::ys,k::ks,a,b,top,cin =>
      majority x y cin k ++ dependentAddPrefix xs ys ks a b top k ++
        eraseCarry x y cin k ++ [.CX x y,.CX cin y]
  | _,_,_,_,_,_,_ => []

theorem dependentAddPrefix_counts (xs ys cs : List Wire) (a b top cin : Wire)
    (hy : ys.length=xs.length) (hc : cs.length=xs.length) :
    toffoliCount (dependentAddPrefix xs ys cs a b top cin)=xs.length ∧
    measurementCount (dependentAddPrefix xs ys cs a b top cin)=xs.length+1 := by
  induction xs generalizing ys cs cin with
  | nil =>
      have ey : ys=[] := List.eq_nil_of_length_eq_zero hy
      have ec : cs=[] := List.eq_nil_of_length_eq_zero hc
      subst ys; subst cs
      exact ⟨(dependentTop_counts a b cin top).1,(dependentTop_counts a b cin top).2.1⟩
  | cons x xs ih =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
          cases cs with
          | nil => simp at hc
          | cons k cs =>
              have h := ih ys cs k (by simpa using hy) (by simpa using hc)
              simp only [dependentAddPrefix,toffoliCount_append,measurementCount_append]
              norm_num [majority,eraseCarry,toffoliCount,measurementCount,List.length_cons] at h ⊢
              constructor <;> omega
























end ECDSAAdd.Entrant.C4Lifetime
end

section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def orMajor (a b c : Wire) : Program :=
  [.X a, .X b, .CCX a b c, .X c, .X a, .X b]


def orErase (a b c : Wire) : Program :=
  [.measureX c [] [.Z a, .Z b, .CZ a b]]


def shortConstAdd (L : Layout) (k : Nat) : Program :=
  literalConstAdd (L.low.drop 3) (L.carry.take 251)
    (L.low.getD 2 0) L.one (k/8) ++ [.X (L.low.getD 2 0)]


def p1Seed (L : Layout) : Program :=
  [.CX L.rmsb L.one, .CX (L.ylow.getD 0 0) L.parity,
   .CX L.r0 L.parity, .CX L.sign L.parity, .X L.parity]


def prepareCompare (L : Layout) : Program :=
  rotateLeft L.r ++ [.X L.r0, .CX L.lower L.r0] ++
    signComplement L.sign L.y ++ signComplement L.lower L.y ++
    [.X L.rmsb, .X L.ymsb]


def exposure (L : Layout) : Program := [.X L.lower, .CX L.r0 L.lower]


def rawAdd (retired : Wire) (L : Layout) : Program :=
  let ys := L.ylow
  let rs := L.low
  let cs := (Q6Structural.q6Carry L).take 255
  let a := ys.getD 0 0
  let b := rs.getD 0 0
  let c := cs.getD 0 0
  let clear := [.CX L.parity b, .CX a b, .X b]
  signComplement L.sign L.y ++ orMajor a b c ++ clear ++
    Q6LifetimeResearch.move retired b
      (CoherentTail.addPrefix (ys.drop 1) (rs.drop 1) (cs.drop 1)
        L.ymsb L.rmsb L.one c) ++ clear.reverse ++
    orErase a b c ++ [.CX a b, .X b] ++ signComplement L.sign L.y


def fold (retired : Wire) (L : Layout) : Program :=
  [.CCX L.parity L.lower L.one, .CX L.lower L.rmsb] ++
    Q6LifetimeResearch.move retired L.rmsb
      (mappedAdd (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one) ++
    [.CX L.lower L.rmsb, .CX L.parity L.rmsb, .X L.rmsb,
     .CX L.parity L.lower, .CX L.rmsb L.lower, .X L.lower,
     .measureX L.one [] [.CZ L.parity L.rmsb]]


def unfoldStep (retired : Wire) (L : Layout) : Program :=
  [.CX L.parity L.lower, .CX L.rmsb L.lower, .X L.lower,
   .CCX L.parity L.lower L.one, .CX L.lower L.rmsb,
   .CX L.parity L.rmsb, .X L.rmsb] ++
    Q6LifetimeResearch.move retired L.rmsb
      (mappedSub (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one) ++
    [.CX L.lower L.rmsb, .CX L.rmsb L.lower,
     .measureX L.one [] [.CZ L.parity L.rmsb]]


def compare (retired : Wire) (forward : Bool) (L : Layout) : Program :=
  let a := L.r.getD 0 0
  let b := L.y.getD 0 0
  let cs := (Q6Structural.q6Carry L).take 255
  let c := cs.getD 0 0
  let nr := notRegister (L.one::L.y)
  nr ++ majority a b L.one c ++ [.X L.one] ++
    Q6LifetimeResearch.move retired L.one
      (Q6LifetimeResearch.compareChain forward (L.r.drop 1) (L.y.drop 1)
        (cs.drop 1) c L.parity) ++
    [.X L.one] ++ eraseCarry a b L.one c ++ nr


def rawSub (retired : Wire) (L : Layout) : Program :=
  let xs := GuardCompression.source L
  let ys := BalancedCircuit.rawTarget L
  let cs := (Q6Structural.q6Carry L).take 255
  let a := xs.getD 0 0
  let b := ys.getD 0 0
  let c := cs.getD 0 0
  signComplement L.sign L.y ++ notRegister ys ++ orMajor a b c ++
    [.X b, .CX L.parity b] ++
    Q6LifetimeResearch.move retired b
      (Q6LifetimeResearch.addTop (xs.drop 1) (ys.drop 1) (cs.drop 1) c) ++
    [.CX L.parity b, .X b] ++ orErase a b c ++ [.CX a b, .X b] ++
    notRegister ys ++ signComplement L.sign L.y ++
    [.CX b L.parity, .CX (L.ylow.getD 0 0) L.parity, .CX L.sign L.parity,
     .X L.parity, .CX L.rmsb L.one]


def forward (retired : Wire) (L : Layout) : Program :=
  p1Seed L ++ rawAdd retired L ++ OneReuse.newPrepare L ++
    rotateRight (BalancedCircuit.rawTarget L) ++ fold retired L ++
    BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
    prepareCompare L ++ exposure L ++ compare retired true L ++
    (exposure L).reverse ++ (prepareCompare L).reverse ++
    Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L h.toNat) ++
    (BalancedCleanup.prepareSign L.toLayout).reverse


def inverse (retired : Wire) (L : Layout) : Program :=
  BalancedCleanup.prepareSign L.toLayout ++
    Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L (encodeWord 255 (-h))) ++
    prepareCompare L ++ exposure L ++ compare retired false L ++
    (exposure L).reverse ++ (prepareCompare L).reverse ++ BiasedInverse.unbiasView L ++
    unfoldStep retired L ++ rotateLeft (BalancedCircuit.rawTarget L) ++
    [.CX L.parity L.r0] ++ rawSub retired L


def half (retired : Wire) (divide : Bool) (w : Nat → Wire) (sign : Wire) : Program :=
  let L := Q6EndpointCell.ports w sign
  [.X sign] ++ (if divide then forward retired L else inverse retired L) ++ [.X sign]

end ECDSAAdd.Entrant.P1Life
end

section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def recodeBits (msb : Wire) : List MappedBit :=
  (List.range 255).map fun i => ⟨some msb, (2*BiasedCircuit.jh).testBit i⟩


def recodeBank (retired : Wire) (L : Layout) : List Wire :=
  (L.carry.take 254).filter (fun q => q != retired) ++ [L.one]


def recode (retired : Wire) (toOdd : Bool) (L : Layout) (reg : List Wire) : Program :=
  let low := reg.take 255
  let msb := reg.getD 255 0
  if toOdd then mappedAdd (recodeBits msb) low (recodeBank retired L) L.lower ++ [.X msb]
  else [.X msb] ++ mappedSub (recodeBits msb) low (recodeBank retired L) L.lower


def junctionStdHead (retired : Wire) (L : Layout) : Program :=
  GuardCompression.seed L ++ Q6LifetimeResearch.rawAdd retired L ++ OneReuse.newPrepare L ++
    rotateRight (rawTarget L) ++ Q6LifetimeResearch.fold retired L ++
    BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
    BalancedCleanup.prepareCompare L.toLayout ++ Q6StructuralCell.exposure L ++
    Q6LifetimeResearch.compare retired true L ++ (Q6StructuralCell.exposure L).reverse ++
    (BalancedCleanup.prepareCompare L.toLayout).reverse


def junctionOddHead (retired : Wire) (L : Layout) : Program :=
  p1Seed L ++ rawAdd retired L ++ OneReuse.newPrepare L ++ rotateRight (rawTarget L) ++
    fold retired L ++ BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
    prepareCompare L ++ exposure L ++ compare retired true L ++
    (exposure L).reverse ++ (prepareCompare L).reverse


def emitOdd (retired : Wire) (L : Layout) : Program :=
  notRegister L.low ++ Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L h.toNat) ++
    [.X L.lower] ++ signComplement L.lower L.r ++ [.CX L.rmsb L.lower]


def acceptOdd (retired : Wire) (L : Layout) : Program :=
  [.CX L.rmsb L.lower] ++ signComplement L.lower L.r ++ [.X L.lower] ++
    Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L (encodeWord 255 (-h))) ++
    notRegister L.low


def emitStandard (retired : Wire) (L : Layout) : Program :=
  notRegister L.low ++ Q6LifetimeResearch.move retired L.rmsb
    (literalConstAdd L.low (L.carry.take 254) L.lower L.one BalancedCleanup.positiveLiteral) ++
    [.X L.lower] ++ signComplement L.lower L.r ++ [.CX L.rmsb L.lower]


def junctionStdRest (retired : Wire) (L : Layout) : Program :=
  BalancedCleanup.prepareCompare L.toLayout ++ Q6StructuralCell.exposure L ++
    Q6LifetimeResearch.compare retired false L ++ (Q6StructuralCell.exposure L).reverse ++
    (BalancedCleanup.prepareCompare L.toLayout).reverse ++ BiasedInverse.unbiasView L ++
    Q6LifetimeResearch.unfoldStep retired L ++ rotateLeft (rawTarget L) ++
    [.CX L.parity L.r0] ++ Q6LifetimeResearch.rawSubTail retired L


def dstart (retired : Wire) (w : Nat → Wire) (sign : Wire) : Program :=
  let L := Q6EndpointCell.ports w sign
  [.X sign] ++ junctionStdHead retired L ++ emitOdd retired L ++
    recode retired true L L.y ++ [.X sign]


def dend (retired : Wire) (w : Nat → Wire) (sign : Wire) : Program :=
  let L := Q6EndpointCell.ports w sign
  [.X sign] ++ junctionOddHead retired L ++ emitStandard retired L ++
    recode retired false L L.y ++ [.X sign]


def mend (retired : Wire) (w : Nat → Wire) (sign : Wire) : Program :=
  let L := Q6EndpointCell.ports w sign
  [.X sign] ++ recode retired false L L.y ++ acceptOdd retired L ++
    junctionStdRest retired L ++ [.X sign]


end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Direct arithmetic/frame induction for the exact coherent-tail recursion.
The source top is read twice; only its single physical site is in the nodup list. -/
theorem coherent_prefix_correct (x y cs : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : cs.length=x.length)
    (nd : (cin::(x++[a]++y++[t,z]++cs)).Nodup)
    (s : State) (m : List Bool) (top : s.basis z=s.basis t)
    (clean : ∀ q∈cs,s.basis q=false) :
    (run (CoherentTail.addPrefix x y cs a t z cin) m s).phase=s.phase ∧
    (∀ q,q∉y++[t,z] →
      (run (CoherentTail.addPrefix x y cs a t z cin) m s).basis q=s.basis q) ∧
    regValue (y++[t,z]) (run (CoherentTail.addPrefix x y cs a t z cin) m s).basis=
      (regValue (x++[a,a]) s.basis+regValue (y++[t,z]) s.basis+
        (s.basis cin).toNat)%2^(y++[t,z]).length := by
  induction x generalizing y cs cin s m with
  | nil =>
    have ye : y=[] := List.eq_nil_of_length_eq_zero hy
    have ce : cs=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst cs
    have four : [a,t,cin,z].Nodup := by
      apply List.nodup_iff_count.mpr
      intro q
      have h := List.nodup_iff_count.mp nd q
      simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
      omega
    have tz : t≠z := by
      have h := List.nodup_iff_count.mp four t
      intro e; subst z
      simp only [List.count_cons,List.count_nil,beq_self_eq_true,if_true] at h
      omega
    rw [CoherentTail.addPrefix,CoherentTail.correct a t cin z four s m top]
    refine ⟨rfl,?_,?_⟩
    · intro q hq
      have qt : q≠t := fun e => hq (by simp [e])
      have qz : q≠z := fun e => hq (by simp [e])
      simp [writeBit,qt,qz]
    · cases ha : s.basis a <;> cases ht : s.basis t <;> cases hi : s.basis cin <;>
        simp [regValue,writeBit,sumBit,carryBit,top,ha,ht,hi,tz,Ne.symm tz]
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases cs with
      | nil => simp at hc
      | cons k ks =>
        have four : [b,d,cin,k].Nodup := by
          apply List.nodup_iff_count.mpr
          intro q
          have h := List.nodup_iff_count.mp nd q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have tailND : (k::(xs++[a]++ys++[t,z]++ks)).Nodup := by
          apply List.nodup_iff_count.mpr
          intro q
          have h := List.nodup_iff_count.mp nd q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have headAway (q : Wire) (hq : q∈[b,d,cin,k]) : q∉ys++[t,z] := by
          intro bad
          have h := List.nodup_iff_count.mp nd q
          have l := List.count_pos_iff.mpr hq
          have r := List.count_pos_iff.mpr bad
          simp only [List.count_cons,List.count_append,List.count_nil] at h l r
          omega
        have kAway (q : Wire) (hq : q∈xs++[a]++ys++[t,z]++ks) : q≠k := by
          intro e
          have h := List.nodup_iff_count.mp nd k
          have r := List.count_pos_iff.mpr (e ▸ hq)
          simp only [List.count_cons,List.count_append,List.count_nil,
            beq_self_eq_true,if_true] at h r
          omega
        have n4 := four
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
          not_or,not_false_eq_true,and_true] at n4
        obtain ⟨⟨bd,bi,bk⟩,⟨di,dk⟩,ik⟩ := n4
        let A := s.basis b
        let B := s.basis d
        let C := s.basis cin
        let K := carryBit A B C
        let u : State := ⟨s.phase,writeBit s.basis k K⟩
        have keep (q : Wire) (hq : q≠k) : u.basis q=s.basis q := by
          simp [u,writeBit,hq]
        have first (ms : List Bool) : run (majority b d cin k) ms s=u := by
          rw [majority_correct _ _ _ _ four]
          simp [u,K,A,B,C,clean k (by simp)]
        have high := ih ys ks k (by simpa using hy) (by simpa using hc) tailND u m
          (by rw [keep z (kAway z (by simp)),keep t (kAway t (by simp)),top])
          (by intro q hq; rw [keep q (kAway q (by simp [hq]))]; exact clean q (by simp [hq]))
        let v := run (CoherentTail.addPrefix xs ys ks a t z k) m u
        have va : v.basis b=A := (high.2.1 b (headAway b (by simp))).trans (keep b bk)
        have vb : v.basis d=B := (high.2.1 d (headAway d (by simp))).trans (keep d dk)
        have vi : v.basis cin=C := (high.2.1 cin (headAway cin (by simp))).trans (keep cin ik)
        have vk : v.basis k=K := by
          rw [high.2.1 k (headAway k (by simp))]
          simp [u,writeBit]
        have erase (ms : List Bool) : run (eraseCarry b d cin k) ms v=
            ⟨v.phase,writeBit v.basis k false⟩ := by
          apply eraseCarry_correct b d cin k bk dk ik v _ ms
          rw [va,vb,vi,vk]
        have last (ms : List Bool) :
            run [.CX b d,.CX cin d] ms ⟨v.phase,writeBit v.basis k false⟩=
              ⟨v.phase,writeBit (writeBit v.basis k false) d (sumBit A B C)⟩ := by
          simp only [run]
          apply congrArg (State.mk v.phase)
          funext q
          by_cases eq : q=d
          · subst q
            simp only [writeBit,Function.update_self,Function.update_of_ne (Ne.symm di),
              Function.update_of_ne bk,Function.update_of_ne dk,Function.update_of_ne ik,
              va,vb,vi,sumBit]
            cases A <;> cases B <;> cases C <;> rfl
          · simp [writeBit,Function.update,eq]
        simp only [CoherentTail.addPrefix,List.append_assoc,run_append,run_take,
          show measurementCount (majority b d cin k)=0 from rfl,List.drop_zero]
        rw [first,erase,last]
        refine ⟨high.1,?_,?_⟩
        · intro q hq
          have qd : q≠d := fun e => hq (by simp [e])
          have qt : q∉ys++[t,z] := fun h => hq (by simp [h])
          simp only [writeBit,Function.update_of_ne qd]
          by_cases qk : q=k
          · subst q; simp [writeBit,clean k (by simp)]
          · simp only [writeBit,Function.update_of_ne qk]
            exact (high.2.1 q qt).trans (keep q qk)
        · have tailKeep : regValue (ys++[t,z])
              (writeBit (writeBit v.basis k false) d (sumBit A B C))=
                regValue (ys++[t,z]) v.basis := by
            apply regValue_congr
            intro q hq
            have qd : q≠d := fun e => headAway d (by simp) (e ▸ hq)
            have qk : q≠k := fun e => headAway k (by simp) (e ▸ hq)
            simp [writeBit,qd,qk]
          have xin : regValue (xs++[a,a]) u.basis=regValue (xs++[a,a]) s.basis := by
            apply regValue_congr
            intro q hq
            apply keep q
            apply kAway q
            simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hq ⊢
            itauto
          have yin : regValue (ys++[t,z]) u.basis=regValue (ys++[t,z]) s.basis :=
            regValue_congr _ _ _ (fun q hq => keep q (kAway q (by
              simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
              itauto)))
          have uk : u.basis k=K := by simp [u,writeBit]
          change (if (writeBit (writeBit v.basis k false) d (sumBit A B C)) d
            then 1 else 0)+2*regValue (ys++[t,z])
              (writeBit (writeBit v.basis k false) d (sumBit A B C))=_
          rw [tailKeep,high.2.2,xin,yin,uk]
          simp only [writeBit,Function.update_self]
          have col := sum_value_step A B C (regValue (xs++[a,a]) s.basis)
            (regValue (ys++[t,z]) s.basis) (ys++[t,z]).length
          simpa only [List.cons_append,regValue,List.foldr_cons,Bool.toNat,
            Bool.cond_eq_ite,List.length_cons,A,B,C,K] using col

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- A single mutable word, with the complete remaining basis state fixed. -/
def WordFrame (xs : List Wire) (origin : BasisState) (v : Nat)
    (b : BasisState) : Prop :=
  regValue xs b = v ∧ ∀ q, q∉xs → b q=origin q


def CleanExcept (cs : List Wire) (retired : Wire) (b : BasisState) : Prop :=
  ∀ q∈cs, q≠retired → b q=false


/-- The retired site itself is unrestricted; its physical host is clean. -/
theorem literal_loan_reserved (xs cs : List Wire) (cin one host retired : Wire) (k : Nat)
    (nd : (host::one::cin::(xs++cs)).Nodup) (reserved : retired∉one::cin::xs)
    (len : cs.length+1=xs.length) (s : State) (m : List Bool)
    (one0 : s.basis one=false) (host0 : s.basis host=false)
    (clean : CleanExcept cs retired s.basis) :
    (run (renameProgram (Equiv.swap retired host)
      (literalConstAdd xs cs cin one k)) m s).phase=s.phase ∧
    WordFrame xs s.basis
      ((regValue xs s.basis+k+(s.basis cin).toNat)%2^xs.length)
      (run (renameProgram (Equiv.swap retired host)
        (literalConstAdd xs cs cin one k)) m s).basis := by
  let f := Equiv.swap retired host
  have hn := List.nodup_cons.mp nd
  have baseND := hn.2
  have fixed (q : Wire) (hq : q∈one::cin::xs) : f q=q := by
    have qh : q≠host := fun e => hn.1 (by
      simp only [List.mem_cons,List.mem_append] at hq ⊢; subst q; itauto)
    have qr : q≠retired := fun e => reserved (e ▸ hq)
    exact Equiv.swap_apply_of_ne_of_ne qr qh
  have fx : xs.map f=xs := by
    calc
      xs.map f=xs.map id := List.map_congr_left (fun q hq => fixed q (by simp [hq]))
      _=xs := List.map_id xs
  have fi : f cin=cin := fixed cin (by simp)
  have fo : f one=one := fixed one (by simp)
  have mapped : (one::cin::(xs++cs.map f)).Nodup := by
    have h := baseND.map f.injective
    simpa only [List.map_cons,List.map_append,fo,fi,fx] using h
  have mappedClean : ∀ q∈cs.map f,s.basis q=false := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    by_cases eq : r=retired
    · subst r; simpa only [f,Equiv.swap_apply_left] using host0
    · have rh : r≠host := fun e => hn.1 (by simp [←e,hr])
      rw [show f r=r from Equiv.swap_apply_of_ne_of_ne eq rh]
      exact clean r hr eq
  rw [FieldRename.literalConstAdd_natural,fx,fi,fo]
  have h := literalConstAdd_correct xs (cs.map f) cin one k mapped
    (by simpa using len) s m one0 mappedClean
  exact ⟨h.1,h.2.2,h.2.1⟩


end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Transport a complete word frame through an arbitrary wire permutation.
Only the target word must be fixed; logical scratch sites may move. -/
theorem rename_frame (f : Equiv.Perm Wire) (p : Program) (ys : List Wire)
    (s : State) (m : List Bool) (v : Nat)
    (fixed : ∀ q∈ys,f q=q)
    (h : (run p m (pullState f s)).phase=s.phase ∧
      WordFrame ys (pullState f s).basis v (run p m (pullState f s)).basis) :
    (run (renameProgram f p) m s).phase=s.phase ∧
      WordFrame ys s.basis v (run (renameProgram f p) m s).basis := by
  rw [←run_rename f f.injective p m s] at h
  refine ⟨h.1,?_,?_⟩
  · have same : regValue ys (pullState f (run (renameProgram f p) m s)).basis=
        regValue ys (run (renameProgram f p) m s).basis := by
      apply regValue_congr
      intro q hq
      change (run (renameProgram f p) m s).basis (f q)=
        (run (renameProgram f p) m s).basis q
      rw [fixed q hq]
    exact same.symm.trans h.2.1
  · intro q hq
    have away : f.symm q∉ys := by
      intro bad
      have eq := fixed (f.symm q) bad
      rw [f.apply_symm_apply] at eq
      exact hq (eq.symm ▸ bad)
    have e := h.2.2 (f.symm q) away
    simpa only [pullState,f.apply_symm_apply] using e


/-- Direct loan contract for the coherent recursion, retaining arbitrary
history at the retired physical site and restoring every outsider. -/
theorem coherent_loan_correct (x y cs : List Wire) (a t z cin host retired : Wire)
    (hy : y.length=x.length) (hc : cs.length=x.length)
    (nd : (host::cin::(x++[a]++y++[t,z]++cs)).Nodup)
    (member : retired∈cs) (s : State) (m : List Bool)
    (top : s.basis z=s.basis t) (host0 : s.basis host=false)
    (clean : CleanExcept cs retired s.basis) :
    (run (renameProgram (Equiv.swap retired host)
      (CoherentTail.addPrefix x y cs a t z cin)) m s).phase=s.phase ∧
    WordFrame (y++[t,z]) s.basis
      ((regValue (x++[a,a]) s.basis+regValue (y++[t,z]) s.basis+
        (s.basis cin).toNat)%2^(y++[t,z]).length)
      (run (renameProgram (Equiv.swap retired host)
        (CoherentTail.addPrefix x y cs a t z cin)) m s).basis := by
  let f := Equiv.swap retired host
  have hn := List.nodup_cons.mp nd
  have fixed (q : Wire) (hq : q∈cin::(x++[a]++y++[t,z])) : f q=q := by
    have qh : q≠host := fun e => hn.1 (by
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
      subst q; itauto)
    have qr : q≠retired := by
      intro e
      have n := List.nodup_iff_count.mp hn.2 retired
      have p := List.count_pos_iff.mpr (e ▸ hq)
      have c := List.count_pos_iff.mpr member
      simp only [List.count_cons,List.count_append,List.count_nil] at n p
      omega
    exact Equiv.swap_apply_of_ne_of_ne qr qh
  have keep (q : Wire) (hq : q∈cin::(x++[a]++y++[t,z])) :
      (pullState f s).basis q=s.basis q := by
    change s.basis (f q)=_
    rw [fixed q hq]
  have h := coherent_prefix_correct x y cs a t z cin hy hc hn.2 (pullState f s) m
    (by rw [keep z (by simp),keep t (by simp),top]) (by
      intro q hq
      change s.basis (f q)=false
      by_cases e : q=retired
      · subst q; simpa only [f,Equiv.swap_apply_left] using host0
      · have qh : q≠host := fun eq => hn.1 (by simp [←eq,hq])
        rw [show f q=q from Equiv.swap_apply_of_ne_of_ne e qh]
        exact clean q hq e)
  have rvx : regValue (x++[a,a]) (pullState f s).basis=regValue (x++[a,a]) s.basis := by
    apply regValue_congr
    intro q hq
    apply keep q
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,or_self] at hq ⊢
    itauto
  have rvy : regValue (y++[t,z]) (pullState f s).basis=regValue (y++[t,z]) s.basis := by
    apply regValue_congr
    intro q hq
    apply keep q
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
    itauto
  apply rename_frame f _ (y++[t,z]) s m _
  · intro q hq
    apply fixed q
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
    itauto
  · refine ⟨h.1,?_,h.2.1⟩
    simpa only [rvx,rvy,keep cin (by simp)] using h.2.2

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Raw complement form permits a quantum carry-in, including a full-width
source plus one. This avoids the zero carry-in restriction of mappedSub_correct. -/
def mappedResult (sub : Bool) (n a b c : Nat) : Nat :=
  if sub then 2^n-1-((a+(2^n-1-b)+c)%2^n) else (a+b+c)%2^n


def mappedProgram (sub : Bool) (bits : List MappedBit) (ys cs : List Wire)
    (cin : Wire) : Program :=
  if sub then mappedSub bits ys cs cin else mappedAdd bits ys cs cin


theorem mapped_correct (sub : Bool) (bits : List MappedBit) (ys cs : List Wire)
    (cin : Wire) (nd : (cin::(ys++cs)).Nodup)
    (src : ∀q∈mappedWires bits,q∉cin::(ys++cs))
    (hl : bits.length=ys.length) (hc : cs.length+1=ys.length)
    (s : State) (m : List Bool) (clean : ∀q∈cs,s.basis q=false) :
    (run (mappedProgram sub bits ys cs cin) m s).phase=s.phase ∧
    WordFrame ys s.basis
      (mappedResult sub ys.length (mappedValue bits s.basis)
        (regValue ys s.basis) (s.basis cin).toNat)
      (run (mappedProgram sub bits ys cs cin) m s).basis := by
  cases sub
  · have h := mappedAdd_correct bits ys cs cin nd src hl hc s m clean
    exact ⟨h.1,h.2.2,h.2.1⟩
  · have ynd := (List.nodup_append'.mp (List.nodup_cons.mp nd).2).1
    have away (q : Wire) (hq : q∈cin::cs) : q∉ys := by
      intro bad
      have h := List.nodup_iff_count.mp nd q
      have a := List.count_pos_iff.mpr hq
      have b := List.count_pos_iff.mpr bad
      simp only [List.count_cons,List.count_append] at h a
      omega
    let u : State := ⟨s.phase,fun q => if q∈ys then !s.basis q else s.basis q⟩
    have first (r : List Bool) : run (notRegister ys) r s=u :=
      notRegister_correct ys ynd s r
    have keep (q : Wire) (hq : q∉ys) : u.basis q=s.basis q := by simp [u,hq]
    have h := mappedAdd_correct bits ys cs cin nd src hl hc u m (by
      intro q hq
      exact (keep q (away q (by simp [hq]))).trans (clean q hq))
    let v := run (mappedAdd bits ys cs cin) m u
    have source : mappedValue bits u.basis=mappedValue bits s.basis := by
      apply mappedValue_congr
      intro q hq
      exact keep q (fun bad => src q hq (by simp [bad]))
    have input : regValue ys u.basis=2^ys.length-1-regValue ys s.basis := by
      rw [regValue_congr ys u.basis (fun q => !s.basis q)
        (by intro q hq; simp [u,hq]),regValue_complement]
    have output : regValue ys (fun q => if q∈ys then !v.basis q else v.basis q)=
        2^ys.length-1-regValue ys v.basis := by
      rw [regValue_congr ys _ (fun q => !v.basis q)
        (by intro q hq; simp [hq]),regValue_complement]
    simp only [mappedProgram,mappedSub,if_true,List.append_assoc,run_append,run_take,
      (notRegister_counts ys).2,List.take_zero,List.drop_zero]
    rw [first]
    change (run (notRegister ys) _ v).phase=s.phase ∧ _
    rw [notRegister_correct ys ynd]
    refine ⟨h.1,?_,?_⟩
    · rw [output,h.2.2,source,input,keep cin (away cin (by simp))]
      rfl
    · intro q hq
      simp only [hq,if_false]
      exact (h.2.1 q hq).trans (keep q hq)


/-- Loan an arbitrary internal carry to a clean data host. The retired wire
may contain arbitrary history and is restored by the complete outsider frame. -/
theorem mapped_loan (sub : Bool) (bits : List MappedBit) (ys cs : List Wire)
    (cin host retired : Wire) (nd : (host::cin::(ys++cs)).Nodup)
    (src : ∀q∈mappedWires bits,q∉host::cin::(ys++cs))
    (hl : bits.length=ys.length) (hc : cs.length+1=ys.length)
    (member : retired∈cs) (s : State) (m : List Bool)
    (host0 : s.basis host=false) (clean : CleanExcept cs retired s.basis) :
    (run (renameProgram (Equiv.swap retired host)
      (mappedProgram sub bits ys cs cin)) m s).phase=s.phase ∧
    WordFrame ys s.basis
      (mappedResult sub ys.length (mappedValue bits s.basis)
        (regValue ys s.basis) (s.basis cin).toNat)
      (run (renameProgram (Equiv.swap retired host)
        (mappedProgram sub bits ys cs cin)) m s).basis := by
  let f := Equiv.swap retired host
  have hn := List.nodup_cons.mp nd
  have fixed (q : Wire) (hq : q∈cin::ys ∨ q∈mappedWires bits) : f q=q := by
    have qh : q≠host := by
      intro e
      rcases hq with hq|hq
      · exact hn.1 (by simp only [List.mem_cons,List.mem_append] at hq ⊢; subst q; itauto)
      · exact src q hq (by simp [e])
    have qr : q≠retired := by
      intro e
      rcases hq with hq|hq
      · have h := List.nodup_iff_count.mp hn.2 retired
        have a := List.count_pos_iff.mpr (e ▸ hq)
        have b := List.count_pos_iff.mpr member
        simp only [List.count_cons,List.count_append] at h a
        omega
      · exact src q hq (by simp [e,member])
    exact Equiv.swap_apply_of_ne_of_ne qr qh
  have keep (q : Wire) (hq : q∈cin::ys ∨ q∈mappedWires bits) :
      (pullState f s).basis q=s.basis q := by
    change s.basis (f q)=s.basis q
    rw [fixed q hq]
  have h := mapped_correct sub bits ys cs cin hn.2 (by
      intro q hq bad; exact src q hq (List.mem_cons_of_mem host bad)) hl hc
    (pullState f s) m (by
      intro q hq
      change s.basis (f q)=false
      by_cases e : q=retired
      · subst q; simpa only [f,Equiv.swap_apply_left] using host0
      · have qh : q≠host := fun e => hn.1 (by simp [←e,hq])
        rw [show f q=q from Equiv.swap_apply_of_ne_of_ne e qh]
        exact clean q hq e)
  have source : mappedValue bits (pullState f s).basis=mappedValue bits s.basis :=
    mappedValue_congr _ _ _ (fun q hq => keep q (Or.inr hq))
  have word : regValue ys (pullState f s).basis=regValue ys s.basis :=
    regValue_congr _ _ _ (fun q hq => keep q (Or.inl (by simp [hq])))
  apply rename_frame f _ ys s m _
  · intro q hq; exact fixed q (Or.inl (by simp [hq]))
  · simpa only [source,word,keep cin (Or.inl (by simp))] using h

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


def foldHead_mode (oddMode sub : Bool) (p l o t : Wire) : Program :=
  if sub then
    if oddMode then [.CX p l,.CX t l,.X l,.CCX p l o,.CX l t,.CX p t,.X t]
    else [.CX p l,.CX t l,.CCX p l o,.CX l t,.CX p t]
  else [.CCX p l o,.CX l t]


def foldTail_mode (oddMode sub : Bool) (p l o t : Wire) : Program :=
  if sub then
    if oddMode then [.CX l t,.CX t l,.measureX o [] [.CZ p t]]
    else [.CX p t,.CX l t,.CX p t,.CX t l,.measureX o [] [.CZ p t]]
  else
    if oddMode then [.CX l t,.CX p t,.X t,.CX p l,.CX t l,.X l,.measureX o [] [.CZ p t]]
    else [.CX l t,.CX p t,.CX p l,.CX t l,.measureX o [] [.Z p,.CZ p t]]


def foldSelector_mode (oddMode sub P N : Bool) : Bool := if sub then P ^^ N ^^ oddMode else N


def foldTop_mode (oddMode sub P S : Bool) : Bool := if sub then S else S ^^ P ^^ oddMode


/-- Direct truth table for the preparation. Only four distinct wires occur. -/
theorem fold_head_mode (oddMode sub : Bool) (p l o t : Wire) (nd : [p,l,o,t].Nodup)
    (s : State) (m : List Bool) (one0 : s.basis o=false)
    (lower : s.basis l=if sub then false else s.basis t) :
    run (foldHead_mode oddMode sub p l o t) m s=
      ⟨s.phase,writeBit (writeBit (writeBit s.basis l
        (foldSelector_mode oddMode sub (s.basis p) (s.basis t))) o
        (s.basis p && foldSelector_mode oddMode sub (s.basis p) (s.basis t))) t false⟩ := by
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  apply State.extensionality
  · cases oddMode <;> cases sub <;> rfl
  · funext q
    by_cases qt : q=t
    · subst q
      cases oddMode <;> cases sub <;> cases hp : s.basis p <;> cases ht : s.basis t <;>
        simp_all [foldHead_mode,foldSelector_mode,run,writeBit,ne_comm]
    · by_cases qo : q=o
      · subst q
        cases oddMode <;> cases sub <;> simp_all [foldHead_mode,foldSelector_mode,run,writeBit,ne_comm]
      · by_cases ql : q=l
        · subst q
          cases oddMode <;> cases sub <;> simp_all [foldHead_mode,foldSelector_mode,run,writeBit,ne_comm]
        · cases oddMode <;> cases sub <;> simp [foldHead_mode,run,writeBit,qt,qo,ql]


/-- Both measurement repair polynomials agree with the product stored in
one. No condition is imposed on the incoming phase or record bit. -/
theorem fold_tail_mode (oddMode sub : Bool) (p l o t : Wire) (nd : [p,l,o,t].Nodup)
    (s : State) (m : List Bool) (top0 : s.basis t=false)
    (product : s.basis o=(s.basis p && s.basis l)) :
    run (foldTail_mode oddMode sub p l o t) m s=
      ⟨s.phase,writeBit (writeBit (writeBit s.basis t
        (foldTop_mode oddMode sub (s.basis p) (s.basis l))) l false) o false⟩ := by
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  apply State.extensionality
  · cases oddMode <;> cases sub <;> cases hm : m.headD false <;>
      cases hp : s.basis p <;> cases hl : s.basis l <;>
      simp_all [foldTail_mode,run,measureAndCorrect,correct,writeBit,ne_comm]
  · funext q
    by_cases qo : q=o
    · subst q
      cases oddMode <;> cases sub <;> simp [foldTail_mode,run,measureAndCorrect,writeBit]
    · by_cases ql : q=l
      · subst q
        cases oddMode <;> cases sub <;> cases hp : s.basis p <;> cases hl : s.basis l <;>
          simp_all [foldTail_mode,foldTop_mode,run,measureAndCorrect,writeBit,ne_comm]
      · by_cases qt : q=t
        · subst q
          cases oddMode <;> cases sub <;> cases hp : s.basis p <;> cases hl : s.basis l <;>
            simp_all [foldTail_mode,foldTop_mode,run,measureAndCorrect,writeBit,ne_comm]
        · cases oddMode <;> cases sub <;> simp [foldTail_mode,run,measureAndCorrect,writeBit,qo,ql,qt]
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Symbolic-width fold/unfold with an implicit repeated selector source.
The scalar sandwich is exactly the lifetime windowram in both directions. -/
theorem fold_window_mode (oddMode sub : Bool) (bits : List MappedBit) (ys cs : List Wire)
    (p l o t retired : Wire) (nd : ([p,l,o,t]++ys++cs).Nodup)
    (src : ∀q∈mappedWires bits,q=l)
    (hl : bits.length=ys.length) (hc : cs.length+1=ys.length)
    (member : retired∈cs) (s : State) (m : List Bool)
    (one0 : s.basis o=false) (lower : s.basis l=if sub then false else s.basis t)
    (clean : CleanExcept cs retired s.basis) :
    let S := foldSelector_mode oddMode sub (s.basis p) (s.basis t)
    let body := renameProgram (Equiv.swap retired t) (mappedProgram sub bits ys cs o)
    let window := foldHead_mode oddMode sub p l o t++body++foldTail_mode oddMode sub p l o t
    (run window m s).phase=s.phase ∧
    regValue ys (run window m s).basis=
      mappedResult sub ys.length (mappedValue bits (writeBit s.basis l S))
        (regValue ys s.basis) (s.basis p && S).toNat ∧
    (run window m s).basis t=foldTop_mode oddMode sub (s.basis p) S ∧
    (run window m s).basis l=false ∧ (run window m s).basis o=false ∧
    ∀q,q∉ys → q≠t → q≠l → q≠o → (run window m s).basis q=s.basis q := by
  let P := s.basis p
  let S := foldSelector_mode oddMode sub P (s.basis t)
  let u : State := ⟨s.phase,writeBit (writeBit (writeBit s.basis l S) o (P&&S)) t false⟩
  let body := renameProgram (Equiv.swap retired t) (mappedProgram sub bits ys cs o)
  have n4 : [p,l,o,t].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have ne := n4
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  have away (q : Wire) (hq : q∈[p,l,o,t]) : q∉ys++cs := by
    intro bad
    have h := List.nodup_iff_count.mp nd q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil] at h a b
    omega
  have keep (q : Wire) (ql : q≠l) (qo : q≠o) (qt : q≠t) :
      u.basis q=s.basis q := by simp [u,writeBit,ql,qo,qt]
  have dataKeep (q : Wire) (hq : q∈ys++cs) : u.basis q=s.basis q := by
    apply keep q
    all_goals intro e; exact away q (by simp [e]) hq
  have first (r : List Bool) : run (foldHead_mode oddMode sub p l o t) r s=u :=
    fold_head_mode oddMode sub p l o t n4 s r one0 lower
  have loanND : (t::o::(ys++cs)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have sourceAway : ∀q∈mappedWires bits,q∉t::o::(ys++cs) := by
    intro q hq
    have e := src q hq
    subst q
    simp only [List.mem_cons,List.mem_append,not_or]
    exact ⟨ne.2.1.2,ne.2.1.1,fun h => away l (by simp) (by simp [h]),
      fun h => away l (by simp) (by simp [h])⟩
  have h := mapped_loan sub bits ys cs o t retired loanND sourceAway hl hc member u m
    (by simp [u,writeBit]) (by
      intro q hq qr
      rw [dataKeep q (by simp [hq])]
      exact clean q hq qr)
  let v := run body m u
  have vp : v.basis p=P := (h.2.2 p (fun bad => away p (by simp) (by simp [bad]))).trans
    (keep p ne.1.1 ne.1.2.1 ne.1.2.2)
  have vl : v.basis l=S := by
    rw [h.2.2 l (fun bad => away l (by simp) (by simp [bad]))]
    simp [u,writeBit,ne_comm,ne]
  have vo : v.basis o=(P&&S) := by
    rw [h.2.2 o (fun bad => away o (by simp) (by simp [bad]))]
    simp [u,writeBit,ne_comm,ne]
  have vt : v.basis t=false := by
    rw [h.2.2 t (fun bad => away t (by simp) (by simp [bad]))]
    simp [u,writeBit]
  have last (r : List Bool) : run (foldTail_mode oddMode sub p l o t) r v=
      ⟨v.phase,writeBit (writeBit (writeBit v.basis t (foldTop_mode oddMode sub P S)) l false) o false⟩ := by
    simpa only [vp,vl] using fold_tail_mode oddMode sub p l o t n4 v r vt (by rw [vo,vp,vl])
  have first0 : measurementCount (foldHead_mode oddMode sub p l o t)=0 := by cases oddMode <;> cases sub <;> rfl
  simp only [List.append_assoc,run_append,run_take,first0,List.drop_zero]
  rw [first,last]
  refine ⟨h.1,?_,?_,?_,?_,?_⟩
  · have outKeep : regValue ys
        (writeBit (writeBit (writeBit v.basis t (foldTop_mode oddMode sub P S)) l false) o false)=
          regValue ys v.basis := by
      apply regValue_congr
      intro q hq
      have qt : q≠t := fun e => away q (by simp [e]) (by simp [hq])
      have ql : q≠l := fun e => away q (by simp [e]) (by simp [hq])
      have qo : q≠o := fun e => away q (by simp [e]) (by simp [hq])
      simp [writeBit,qt,ql,qo]
    have input := regValue_congr ys u.basis s.basis
      (fun q hq => dataKeep q (by simp [hq]))
    have source : mappedValue bits u.basis=mappedValue bits (writeBit s.basis l S) := by
      apply mappedValue_congr
      intro q hq
      rw [src q hq]
      simp [u,writeBit,ne_comm,ne]
    rw [outKeep,h.2.1,input,source]
    simp [u,writeBit,ne_comm,ne,P,S]
  · simp [writeBit,ne_comm,ne,P,S]
  · simp [writeBit,ne_comm,ne]
  · simp [writeBit]
  · intro q hq qt ql qo
    simp only [writeBit,Function.update_of_ne qt,Function.update_of_ne ql,
      Function.update_of_ne qo]
    exact (h.2.2 q hq).trans (keep q ql qo qt)
end ECDSAAdd.Entrant.DirectPass
end

section
namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


/-- Representation choices are isolated from the ripple/loan machinery.
These are interface parameters, not claims that the remaining passes are proved. -/
structure HalfEncoding where
  source : Int → Nat
  raw : Int → Nat
  folded : Int → Nat
  normalized : Int → Nat
  magnitude : Int → Nat
  output : Int → Nat
  odd : Int → Bool
  negative : Int → Bool


def standardEncoding : HalfEncoding where
  source := encodeWord 256
  raw := encodeWord 257
  folded := fun R => encodeWord 256
    (if R<0 then R-(BiasedCircuit.jh : Int)-1 else R+(BiasedCircuit.jh : Int))
  normalized := fun R => encodeWord 255 (normalizedR R)
  magnitude := fun R => encodeWord 255 (BalancedField.magnitude R)
  output := encodeWord 256
  odd := originalParity
  negative := fun R => decide (R<0)


/-- Proposed P1 boundary representation, read from the odd-word emitter.
Its pass proofs and arithmetic bridge are deliberately outside this probe. -/
def oddEncoding : HalfEncoding where
  source := encodeWord 256
  raw := encodeWord 257
  folded := fun R => encodeWord 256
    (if R<0 then R-(BiasedCircuit.jh : Int) else R+(BiasedCircuit.jh : Int))
  normalized := fun R => encodeWord 255 (BalancedField.magnitude R-h)
  magnitude := fun R => encodeWord 255 (BalancedField.magnitude R)
  output := encodeWord 256
  odd := originalParity
  negative := fun R => decide (R<0)


/-- Only data and the three named live flags may differ from the half origin. -/
def HalfOutside (L : Layout) (origin b : BasisState) : Prop :=
  ∀ q, q∉L.r → q≠L.parity → q≠L.lower → q≠L.one → b q=origin q


def LiveFlags (L : Layout) (P N O : Bool) (b : BasisState) : Prop :=
  b L.parity=P ∧ b L.lower=N ∧ b L.one=O


/-- Boundary immediately after rawAdd, before newPrepare and rotation.
The top-copy wire is part of the 257-bit raw result, not clean scratch here. -/
def AfterRaw (E : HalfEncoding) (L : Layout) (retired : Wire)
    (origin : BasisState) (T Y : Int) (b : BasisState) : Prop :=
  regValue (rawTarget L) b=E.raw T ∧ regValue L.y b=E.source Y ∧
  b L.parity=E.odd T ∧ b L.lower=false ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


/-- Boundary immediately after fold. Parity remains live for comparison. -/
def AfterFold (E : HalfEncoding) (L : Layout) (retired : Wire)
    (origin : BasisState) (T R Y : Int) (b : BasisState) : Prop :=
  regValue L.r b=E.folded R ∧ regValue L.y b=E.source Y ∧
  LiveFlags L (E.odd T) false false b ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


/-- Boundary after compare AND the exposure/prepareCompare reverse views.
This is the input to the literal unnormalize pass. -/
def AfterComparison (E : HalfEncoding) (L : Layout) (retired : Wire)
    (origin : BasisState) (R Y : Int) (b : BasisState) : Prop :=
  regValue L.low b=E.normalized R ∧ b L.rmsb=false ∧
  regValue L.y b=E.source Y ∧ LiveFlags L false (E.negative R) false b ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


/-- Boundary immediately after unnormalize, before reverse prepareSign. -/
def AfterUnnormalize (E : HalfEncoding) (L : Layout) (retired : Wire)
    (origin : BasisState) (R Y : Int) (b : BasisState) : Prop :=
  regValue L.low b=E.magnitude R ∧ b L.rmsb=false ∧
  regValue L.y b=E.source Y ∧ LiveFlags L false (E.negative R) false b ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


/-- The inverse uses these boundaries in reverse order. The comparator
computes parity rather than erasing it; the sign/view is otherwise shared. -/
def InverseComparison (E : HalfEncoding) (L : Layout) (retired : Wire)
    (origin : BasisState) (T R Y : Int) (b : BasisState) : Prop :=
  regValue L.low b=E.normalized R ∧ b L.rmsb=false ∧
  regValue L.y b=E.source Y ∧ LiveFlags L (E.odd T) (E.negative R) false b ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b

end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedField


/-- The implicit source contains only the selector wire, even though it
is repeated once per bit. No materialized constant register is required. -/
theorem lowBits_sources (L : BalancedCircuit.Layout) (q : Wire)
    (hq : q∈mappedWires (ShortBiasedFold.lowBits L)) : q=L.lower := by
  have shape : ShortBiasedFold.lowBits L=(List.range 255).map
      (fun i => ({wire:=some L.lower,flip:=BiasedCircuit.jh.testBit i} : MappedBit)) := by
    simp [ShortBiasedFold.lowBits,BiasedCircuit.biasBits,List.take_append]
  rw [shape] at hq
  simp only [mappedWires,List.flatMap_map,List.mem_flatMap] at hq
  obtain ⟨i,hi,hq⟩ := hq
  simpa using hq


theorem lowBits_value (L : BalancedCircuit.Layout) (s : BasisState)
    (ne : L.lower≠L.one) :
    mappedValue (ShortBiasedFold.lowBits L) s=
      (if s L.lower then 2^255-1-BiasedCircuit.jh else BiasedCircuit.jh) := by
  let b := writeBit s L.one false
  have same : mappedValue (ShortBiasedFold.lowBits L) b=
      mappedValue (ShortBiasedFold.lowBits L) s := by
    apply mappedValue_congr
    intro q hq
    rw [lowBits_sources L q hq]
    simp [b,writeBit,ne]
  have h := BiasedCircuit.biasBits_value L b
  rw [ShortBiasedFold.biasBits_split,mappedValue_append] at h
  simp only [mappedValue,MappedBit.value,Option.map_some,Option.getD_some,
    Bool.false_xor,mappedValue,Nat.mul_zero,Nat.add_zero] at h
  simp only [b,writeBit,Function.update_self,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at h
  rw [←same]
  simpa [BiasedCircuit.virtualBias_value,b,writeBit,ne] using h


/-- Modular add/subtract cancellation, including the source+carry=N case. -/
theorem undo_mapped_add (N a b c : Nat) (pos : 0<N) (fit : b<N)
    (bound : a+c≤N) :
    N-1-((a+(N-1-((a+b+c)%N))+c)%N)=b := by
  by_cases carry : a+b+c<N
  · rw [Nat.mod_eq_of_lt carry]
    have e : a+(N-1-(a+b+c))+c=N-1-b := by omega
    rw [e,Nat.mod_eq_of_lt (by omega)]
    omega
  · have e : a+b+c=(a+b+c-N)+N := by omega
    have small : a+b+c-N<N := by omega
    rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt small]
    have e2 : a+(N-1-(a+b+c-N))+c=(N-1-b)+N := by omega
    rw [e2,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega


/-- Splitting an encoded signed word at its sign bit, at symbolic width. -/
theorem encode_sign_split (n : Nat) (z : Int)
    (hz : -((2^n : Nat) : Int)≤z ∧ z<((2^n : Nat) : Int)) :
    encodeWord (n+1) z=encodeWord (n+1) z%2^n+2^n*(decide (z<0)).toNat := by
  have pow : 2^(n+1)=2*2^n := by rw [Nat.pow_succ,Nat.mul_comm]
  have h := BalancedFold.encode_shift (n+1) z (by
    rw [pow,Nat.cast_mul]; simp only [Nat.cast_ofNat]; omega)
  by_cases neg : z<0
  · simp only [neg,if_true] at h
    rw [pow,Nat.cast_mul] at h
    norm_num only [Nat.cast_ofNat] at h
    have lo : 2^n≤encodeWord (n+1) z := by omega
    have hi : encodeWord (n+1) z-2^n<2^n := by omega
    have e : encodeWord (n+1) z=(encodeWord (n+1) z-2^n)+2^n := by omega
    conv_rhs => rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt hi]
    simp only [neg,decide_true,Bool.toNat_true,Nat.mul_one]
    omega
  · simp only [neg,if_false] at h
    have hi : encodeWord (n+1) z<2^n := by omega
    simp only [Nat.mod_eq_of_lt hi,neg,decide_false,Bool.toNat_false,Nat.mul_zero,Nat.add_zero]


/-- Raw sign extraction on the entire signed 257-bit range. -/
theorem raw_sign_full (T : Int)
    (range : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int)) :
    encodeWord 257 T/2^256=(decide (T<0)).toNat := by
  have a := BalancedFold.encode_shift 257 T (by
    norm_num only [Nat.reducePow] at range ⊢; omega)
  by_cases sn : T<0 <;> simp [sn] at a ⊢ <;>
    norm_num only [Nat.reducePow] at a range ⊢ <;> omega

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


/-- Exact lifetime fold/unfold, with no semantic encoding assumptions. -/
theorem fold_correct_mode (oddMode sub : Bool) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) (member : retired∈L.carry.take 254)
    (s : State) (m : List Bool) (one0 : s.basis L.one=false)
    (lower : s.basis L.lower=if sub then false else s.basis L.rmsb)
    (clean : CleanExcept (L.carry.take 254) retired s.basis) :
    let S := foldSelector_mode oddMode sub (s.basis L.parity) (s.basis L.rmsb)
    let cell := if oddMode then (if sub then P1Life.unfoldStep retired L else P1Life.fold retired L)
      else (if sub then Q6LifetimeResearch.unfoldStep retired L else Q6LifetimeResearch.fold retired L)
    (run cell m s).phase=s.phase ∧
    regValue L.low (run cell m s).basis=
      mappedResult sub 255 (if S then 2^255-1-BiasedCircuit.jh else BiasedCircuit.jh)
        (regValue L.low s.basis) (s.basis L.parity && S).toNat ∧
    (run cell m s).basis L.rmsb=foldTop_mode oddMode sub (s.basis L.parity) S ∧
    (run cell m s).basis L.lower=false ∧ (run cell m s).basis L.one=false ∧
    ∀q,q∉L.low → q≠L.rmsb → q≠L.lower → q≠L.one →
      (run cell m s).basis q=s.basis q := by
  have nd : ([L.parity,L.lower,L.one,L.rmsb]++L.low++L.carry.take 254).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have lim := (List.take_sublist 254 L.carry).count_le q
    simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,
      List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have lowlen : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have len : (L.carry.take 254).length+1=L.low.length := by
    simp [List.length_take,hw.2.2,lowlen]
  have ne : L.lower≠L.one := by
    intro e
    have h := List.nodup_iff_count.mp nd L.lower
    simp only [List.count_cons,List.count_append,List.count_nil] at h
    simp [←e] at h
    omega
  have h := fold_window_mode oddMode sub (ShortBiasedFold.lowBits L) L.low
    (L.carry.take 254) L.parity L.lower L.one L.rmsb retired nd
    (lowBits_sources L) (by rw [ShortBiasedFold.lowBits_length,lowlen]) len member s m
    one0 lower clean
  have value : mappedValue (ShortBiasedFold.lowBits L)
      (writeBit s.basis L.lower (foldSelector_mode oddMode sub (s.basis L.parity) (s.basis L.rmsb)))=
      (if foldSelector_mode oddMode sub (s.basis L.parity) (s.basis L.rmsb)
        then 2^255-1-BiasedCircuit.jh else BiasedCircuit.jh) := by
    exact (lowBits_value L _ ne).trans (by simp only [writeBit,Function.update_self])
  dsimp only at h ⊢
  rw [value,lowlen] at h
  cases oddMode <;> cases sub <;>
    simpa only [P1Life.fold,P1Life.unfoldStep,Q6LifetimeResearch.fold,Q6LifetimeResearch.unfoldStep,
      Q6LifetimeResearch.move,foldHead_mode,foldTail_mode,mappedProgram,if_true,if_false,
      Bool.false_eq_true,List.append_assoc] using h
end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


def AfterShift (L : Layout) (retired : Wire) (origin : BasisState)
    (T Y : Int) (b : BasisState) : Prop :=
  regValue L.r b=encodeWord 257 T/2 ∧ regValue L.y b=encodeWord 256 Y ∧
  LiveFlags L (originalParity T) (decide (T<0)) false b ∧ b L.rmsb=decide (T<0) ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


/-- Exact newPrepare and rotation, using the generic rotation proof. -/
theorem shift_boundary_full (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (origin : BasisState) (T Y : Int)
    (ht : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int)) :
    Triple (AfterRaw standardEncoding L retired origin T Y)
      (OneReuse.newPrepare L++rotateRight (rawTarget L))
      (AfterShift L retired origin T Y) := by
  have size := BalancedCleanup.widths L.toLayout hw
  have nd : [L.one,L.lower,L.parity,L.r0,L.rmsb].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,
      List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  have shape : rawTarget L=L.r0::foldTarget L := by
    simp [rawTarget,foldTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.append_assoc]
  have away (q : Wire) (hq : q∈[L.parity,L.lower]++L.y++L.carry) : q∉rawTarget L := by
    intro bad
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    simp only [rawTarget,BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h a b
    omega
  have dataAway (q : Wire) (hq : q∈L.y++L.carry) : q≠L.lower ∧ q≠L.r0 := by
    refine ⟨?_,?_⟩
    · intro e
      exact BalancedCircuit.flagAway L hn L.lower (by simp) (by
        simp only [List.mem_append] at hq ⊢
        rcases hq with hq|hq
        · exact Or.inl (Or.inr (e ▸ hq))
        · exact Or.inr (e ▸ hq))
    · intro e
      exact away q (by simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢; itauto)
        (by simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,e])
  intro s m hs
  rcases hs with ⟨raw,ys,parity,lower,clean,frame⟩
  change s.basis L.parity=originalParity T at parity
  change regValue (rawTarget L) s.basis=encodeWord 257 T at raw
  have range := ht
  have decode : signedRegValue (rawTarget L) s.basis=T := by
    unfold signedRegValue
    rw [show (rawTarget L).length=257 by simp [rawTarget,BalancedCleanup.Layout.r,
      BalancedCleanup.Layout.low,hw.1],raw]
    exact decode_encodeWord 257 (by decide) T range
  have bit : s.basis L.r0=originalParity T := by
    apply word_parity L.r0 (foldTarget L) s.basis T
    simpa only [shape] using decode
  have sign : s.basis L.one=decide (T<0) :=
    word_sign L.r L.one s.basis T decode
  let u := run (OneReuse.newPrepare L) [] s
  have u0 : u.basis L.r0=false := by
    simp_all [u,OneReuse.newPrepare,run,writeBit,ne_comm]
  have ul : u.basis L.lower=decide (T<0) := by
    simp_all [u,OneReuse.newPrepare,run,writeBit,ne_comm]
  have keep (q : Wire) (ql : q≠L.lower) (q0 : q≠L.r0) : u.basis q=s.basis q := by
    simp [u,OneReuse.newPrepare,run,writeBit,ql,q0]
  have half : regValue (foldTarget L) s.basis=encodeWord 257 T/2 := by
    rw [shape] at raw
    change (if s.basis L.r0 then 1 else 0)+2*regValue (foldTarget L) s.basis=_ at raw
    cases e : s.basis L.r0 <;> simp only [e,Bool.false_eq_true,if_false,if_true,zero_add] at raw <;> omega
  have even : regValue (rawTarget L) u.basis=2*(encodeWord 257 T/2) := by
    rw [shape]
    change (if u.basis L.r0 then 1 else 0)+2*regValue (foldTarget L) u.basis=_
    rw [u0]
    simp only [Bool.false_eq_true,if_false,zero_add]
    congr 1
    apply Eq.trans _ half
    apply regValue_congr
    intro q hq
    exact keep q (fun e => away q (by simp [e]) (by rw [shape];simp [hq]))
      (fun e => compose_not_fold_r0 L hn (e ▸ hq))
  let v := run (rotateRight (rawTarget L)) m u
  have rot := rotateRight_spec (rawTarget L) (rawTargetND L hn)
    (2*(encodeWord 257 T/2)) (by omega) u m even
  have value : regValue (rawTarget L) v.basis=encodeWord 257 T/2 := by
    have h := rot.2
    change regValue (rawTarget L) v.basis=2*(encodeWord 257 T/2)/2 at h
    omega
  have top0 : v.basis L.one=false := by
    have bound := encodeWord_bound 257 T
    have hb := regValue_highBit L.r L.one v.basis
    change v.basis L.one=true ↔ 2^L.r.length≤regValue (rawTarget L) v.basis at hb
    rw [size.2.1,value] at hb
    cases e : v.basis L.one <;> simp_all <;> omega
  have result : regValue L.r v.basis=encodeWord 257 T/2 := by
    rw [rawTarget,regValue_append] at value
    simpa [regValue,top0] using value
  have vf (q : Wire) (hq : q∉rawTarget L) : v.basis q=u.basis q :=
    (rotate_frame (rawTarget L) u m).2.1 q hq
  have vl : v.basis L.lower=decide (T<0) := (vf _ (away _ (by simp))).trans ul
  have vp : v.basis L.parity=originalParity T :=
    (vf _ (away _ (by simp))).trans ((keep _ (by tauto) (by itauto)).trans parity)
  have msb : v.basis L.rmsb=decide (T<0) := by
    have hb := regValue_highBit L.low L.rmsb v.basis
    change v.basis L.rmsb=true ↔ 2^L.low.length≤regValue L.r v.basis at hb
    rw [size.1,result] at hb
    have rawsign := raw_sign_full T ht
    cases e : v.basis L.rmsb <;> cases neg : decide (T<0) <;>
      simp [e,neg] at hb rawsign ⊢ <;> omega
  have pre0 : measurementCount (OneReuse.newPrepare L)=0 := rfl
  simp only [run_append,run_take,pre0,List.drop_zero,List.take_zero]
  change v.phase=s.phase ∧ _
  refine ⟨rot.1.trans (by simp [u,OneReuse.newPrepare,run]),result,?_,⟨vp,vl,top0⟩,msb,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun q hq =>
      (vf q (away q (by simp [hq]))).trans
        (keep q (dataAway q (by simp [hq])).1 (dataAway q (by simp [hq])).2))).trans ys
  · intro q hq qr
    have hc := List.mem_of_mem_take hq
    rw [vf q (away q (by simp [hc])),keep q (dataAway q (by simp [hc])).1
      (dataAway q (by simp [hc])).2]
    exact clean q hq qr
  · intro q hq hp hl ho
    have qa : q∉rawTarget L := by simp [rawTarget,hq,ho]
    exact (vf q qa).trans ((keep q hl (fun e => hq (by
      simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,e]))).trans (frame q hq hp hl ho))


end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


/-- The exact fold, after the shift, produces the biased standard word. -/
theorem fold_boundary_math (oddMode : Bool) (E : HalfEncoding)
    (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (origin : BasisState) (T F Y bias : Int)
    (bound : -((2^255 : Nat) : Int)≤bias ∧ bias<((2^255 : Nat) : Int))
    (sourceCode : E.source Y=encodeWord 256 Y) (parityCode : E.odd T=originalParity T)
    (foldedCode : E.folded F=encodeWord 256 bias)
    (arithmetic : ((encodeWord 257 T/2)%2^255+
      (if decide (T<0) then 2^255-1-BiasedCircuit.jh else BiasedCircuit.jh)+
      (originalParity T&&decide (T<0)).toNat)%2^255=encodeWord 256 bias%2^255)
    (sign : foldTop_mode oddMode false (originalParity T) (decide (T<0))=decide (bias<0)) :
    Triple (AfterShift L retired origin T Y)
      (if oddMode then P1Life.fold retired L else Q6LifetimeResearch.fold retired L)
      (AfterFold E L retired origin T F Y) := by
  have len : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have away (q : Wire) (hq : q∈[L.parity]++L.y++L.carry) :
      q∉L.low ∧ q≠L.rmsb ∧ q≠L.lower ∧ q≠L.one := by
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have a := List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,List.count_nil] at a
    refine ⟨?_,?_,?_,?_⟩
    · intro bad
      have b := List.count_pos_iff.mpr bad
      simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h
      omega
    all_goals
      intro bad
      subst q
      simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil,
        beq_self_eq_true,if_true] at h a
      omega
  intro s m hs
  rcases hs with ⟨value,ys,flags,top,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  have h := fold_correct_mode oddMode false retired L hw hn member s m one (lower.trans top.symm) clean
  simp only [Bool.false_eq_true,if_false,foldSelector_mode] at h
  have low : regValue L.low s.basis=(encodeWord 257 T/2)%2^255 := by
    have a := ShortBiasedFold.reg_low_mod L.low L.rmsb s.basis
    change regValue L.r s.basis%2^L.low.length=regValue L.low s.basis at a
    rw [len,value] at a
    exact a.symm
  have outlow : regValue L.low (run ((if oddMode then P1Life.fold retired L else Q6LifetimeResearch.fold retired L)) m s).basis=
      encodeWord 256 bias%2^255 := by
    rw [h.2.1,low,parity,top]
    have a := arithmetic
    simpa only [mappedResult,Bool.false_eq_true,if_false,Nat.add_comm] using a
  have outtop : (run ((if oddMode then P1Life.fold retired L else Q6LifetimeResearch.fold retired L)) m s).basis L.rmsb=
      decide (bias<0) := by
    rw [h.2.2.1,top,parity]
    exact sign
  have split := encode_sign_split 255 bias bound
  have outvalue : regValue L.r (run ((if oddMode then P1Life.fold retired L else Q6LifetimeResearch.fold retired L)) m s).basis=
      encodeWord 256 bias := by
    change regValue (L.low++[L.rmsb]) _=_
    rw [regValue_append,len,outlow]
    simp only [regValue,List.foldr_cons,List.foldr_nil,Nat.mul_zero,Nat.add_zero]
    rw [outtop]
    simpa only [Bool.toNat,Bool.cond_eq_ite] using split.symm
  have keep (q : Wire) (hq : q∈[L.parity]++L.y++L.carry) :
      (run ((if oddMode then P1Life.fold retired L else Q6LifetimeResearch.fold retired L)) m s).basis q=s.basis q := by
    have a := away q hq
    exact h.2.2.2.2.2 q a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨h.1,?_,?_,?_,?_,?_⟩
  · exact outvalue.trans foldedCode.symm
  · exact ((regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans ys).trans sourceCode.symm
  · exact ⟨((keep _ (by simp)).trans parity).trans parityCode.symm,h.2.2.2.1,h.2.2.2.2.1⟩
  · intro q hq qr
    exact (keep q (by simp [List.mem_of_mem_take hq])).trans (clean q hq qr)
  · intro q hq hp hl ho
    have qlow : q∉L.low := fun bad => hq (by simp [BalancedCleanup.Layout.r,bad])
    have qt : q≠L.rmsb := fun e => hq (by simp [BalancedCleanup.Layout.r,e])
    exact (h.2.2.2.2.2 q qlow qt hl ho).trans (frame q hq hp hl ho)


end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


def AfterUnfold (L : Layout) (retired : Wire) (origin : BasisState)
    (T Y : Int) (b : BasisState) : Prop :=
  regValue L.r b=encodeWord 257 T/2 ∧ regValue L.y b=encodeWord 256 Y ∧
  LiveFlags L (originalParity T) false false b ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


/-- The inverse fold at the standard boundary, including exact host release. -/
theorem unfold_boundary_math (oddMode : Bool) (E : HalfEncoding)
    (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (origin : BasisState) (T F Y bias : Int)
    (range : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int))
    (bound : -((2^255 : Nat) : Int)≤bias ∧ bias<((2^255 : Nat) : Int))
    (sourceCode : E.source Y=encodeWord 256 Y) (parityCode : E.odd T=originalParity T)
    (foldedCode : E.folded F=encodeWord 256 bias)
    (arithmetic : ((encodeWord 257 T/2)%2^255+
      (if decide (T<0) then 2^255-1-BiasedCircuit.jh else BiasedCircuit.jh)+
      (originalParity T&&decide (T<0)).toNat)%2^255=encodeWord 256 bias%2^255)
    (sign : foldSelector_mode oddMode true (originalParity T) (decide (bias<0))=decide (T<0)) :
    Triple (AfterFold E L retired origin T F Y)
      (if oddMode then P1Life.unfoldStep retired L else Q6LifetimeResearch.unfoldStep retired L)
      (AfterUnfold L retired origin T Y) := by
  have len : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have away (q : Wire) (hq : q∈[L.parity]++L.y++L.carry) :
      q∉L.low ∧ q≠L.rmsb ∧ q≠L.lower ∧ q≠L.one := by
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have a := List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,List.count_nil] at a
    refine ⟨?_,?_,?_,?_⟩
    · intro bad
      have b := List.count_pos_iff.mpr bad
      simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h
      omega
    all_goals
      intro bad
      subst q
      simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil,
        beq_self_eq_true,if_true] at h a
      omega
  intro s m hs
  rcases hs with ⟨value,ys,flags,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  have value2 : regValue L.r s.basis=encodeWord 256 bias := by
    exact value.trans foldedCode
  replace parity := parity.trans parityCode
  have decode : signedRegValue L.r s.basis=bias := by
    unfold signedRegValue
    rw [(BalancedCleanup.widths L.toLayout hw).2.1,value2]
    exact decode_encodeWord 256 (by decide) bias bound
  have top := word_sign L.low L.rmsb s.basis bias decode
  have selector : foldSelector_mode oddMode true (s.basis L.parity) (s.basis L.rmsb)=decide (T<0) := by
    rw [parity,top]
    exact sign
  have h := fold_correct_mode oddMode true retired L hw hn member s m one lower clean
  simp only [if_true] at h
  rw [selector,parity] at h
  have prelow : regValue L.low s.basis=
      encodeWord 256 bias%2^255 := by
    have a := ShortBiasedFold.reg_low_mod L.low L.rmsb s.basis
    change regValue L.r s.basis%2^L.low.length=regValue L.low s.basis at a
    rw [len,value2] at a
    exact a.symm
  let C := if decide (T<0) then 2^255-1-BiasedCircuit.jh else BiasedCircuit.jh
  let K := (originalParity T&&decide (T<0)).toNat
  have cb : C+K≤2^255 := by
    dsimp only [C,K]
    cases originalParity T <;> cases decide (T<0) <;> norm_num [BiasedCircuit.jh]
  have ar := arithmetic
  have outlow : regValue L.low (run ((if oddMode then P1Life.unfoldStep retired L else Q6LifetimeResearch.unfoldStep retired L)) m s).basis=
      (encodeWord 257 T/2)%2^255 := by
    rw [h.2.1,prelow,←ar]
    change 2^255-1-((C+(2^255-1-((_+C+K)%2^255))+K)%2^255)=_
    rw [show (encodeWord 257 T/2)%2^255+C+K=C+(encodeWord 257 T/2)%2^255+K by omega]
    exact undo_mapped_add _ C _ K (Nat.two_pow_pos _) (Nat.mod_lt _ (Nat.two_pow_pos _)) cb
  have outtop : (run ((if oddMode then P1Life.unfoldStep retired L else Q6LifetimeResearch.unfoldStep retired L)) m s).basis L.rmsb=decide (T<0) :=
    h.2.2.1
  have rawsign := raw_sign_full T range
  have div : (encodeWord 257 T/2)/2^255=(decide (T<0)).toNat := by
    rw [Nat.div_div_eq_div_mul]
    exact rawsign
  have split := Nat.mod_add_div (encodeWord 257 T/2) (2^255)
  rw [div] at split
  have outvalue : regValue L.r (run ((if oddMode then P1Life.unfoldStep retired L else Q6LifetimeResearch.unfoldStep retired L)) m s).basis=
      encodeWord 257 T/2 := by
    change regValue (L.low++[L.rmsb]) _=_
    rw [regValue_append,len,outlow]
    simp only [regValue,List.foldr_cons,List.foldr_nil,Nat.mul_zero,Nat.add_zero,outtop]
    simpa only [Bool.toNat,Bool.cond_eq_ite] using split
  have keep (q : Wire) (hq : q∈[L.parity]++L.y++L.carry) :
      (run ((if oddMode then P1Life.unfoldStep retired L else Q6LifetimeResearch.unfoldStep retired L)) m s).basis q=s.basis q := by
    have a := away q hq
    exact h.2.2.2.2.2 q a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨h.1,outvalue,?_,?_,?_,?_⟩
  · exact ((regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans ys).trans sourceCode
  · exact ⟨(keep _ (by simp)).trans parity,h.2.2.2.1,h.2.2.2.2.1⟩
  · intro q hq qr
    exact (keep q (by simp [List.mem_of_mem_take hq])).trans (clean q hq qr)
  · intro q hq hp hl ho
    have qlow : q∉L.low := fun bad => hq (by simp [BalancedCleanup.Layout.r,bad])
    have qt : q≠L.rmsb := fun e => hq (by simp [BalancedCleanup.Layout.r,e])
    exact (h.2.2.2.2.2 q qlow qt hl ho).trans (frame q hq hp hl ho)


end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


/-- Reinsert parity after the inverse rotation. -/
theorem unshift_boundary_full (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (origin : BasisState) (T Y : Int)
    (ht : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int)) :
    Triple (AfterUnfold L retired origin T Y)
      (rotateLeft (rawTarget L)++[.CX L.parity L.r0])
      (AfterRaw standardEncoding L retired origin T Y) := by
  have shape : rawTarget L=L.r0::foldTarget L := by
    simp [rawTarget,foldTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.append_assoc]
  have len : (rawTarget L).length=257 := by
    simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,hw.1]
  have away (q : Wire) (hq : q∈[L.parity,L.lower]++L.y++L.carry) : q∉rawTarget L := by
    intro bad
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    simp only [rawTarget,BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h a b
    omega
  intro s m hs
  rcases hs with ⟨value,ys,flags,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  have input : regValue (rawTarget L) s.basis=encodeWord 257 T/2 := by
    rw [rawTarget,regValue_append,value]
    simp [regValue,one]
  have fit : 2*(encodeWord 257 T/2)<2^(rawTarget L).length := by
    rw [len]
    have h := encodeWord_bound 257 T
    omega
  let u := run (rotateLeft (rawTarget L)) m s
  have rot := rotateLeft_spec (rawTarget L) (rawTargetND L hn)
    (encodeWord 257 T/2) fit s m input
  have uv : regValue (rawTarget L) u.basis=2*(encodeWord 257 T/2) := rot.2
  have uf (q : Wire) (hq : q∉rawTarget L) : u.basis q=s.basis q :=
    (rotate_frame (rawTarget L) s m).2.2.2 q hq
  have up : u.basis L.parity=originalParity T := (uf _ (away _ (by simp))).trans parity
  have u0 : u.basis L.r0=false := by
    rw [shape] at uv
    change (if u.basis L.r0 then 1 else 0)+2*regValue (foldTarget L) u.basis=_ at uv
    cases e : u.basis L.r0 <;> simp [e] at uv ⊢ <;> omega
  have rawpar : encodeWord 257 T%2=(originalParity T).toNat := by
    have range := ht
    have h := signedDecode_mod_two 257 (encodeWord 257 T) (by decide)
    rw [decode_encodeWord 257 (by decide) T range] at h
    have a := originalParity_value T
    cases e : originalParity T <;> simp [e] at a ⊢ <;> omega
  let v := run [.CX L.parity L.r0] [] u
  have vk (q : Wire) (hq : q≠L.r0) : v.basis q=u.basis q := by
    simp [v,run,writeBit,hq]
  have v0 : v.basis L.r0=originalParity T := by simp [v,run,writeBit,u0,up]
  have outvalue : regValue (rawTarget L) v.basis=encodeWord 257 T := by
    have tail : regValue (foldTarget L) v.basis=regValue (foldTarget L) u.basis := by
      apply regValue_congr
      intro q hq
      exact vk q (fun e => compose_not_fold_r0 L hn (e ▸ hq))
    rw [shape] at uv ⊢
    change (if u.basis L.r0 then 1 else 0)+2*regValue (foldTarget L) u.basis=_ at uv
    change (if v.basis L.r0 then 1 else 0)+2*regValue (foldTarget L) v.basis=_
    have twice : 2*regValue (foldTarget L) u.basis=2*(encodeWord 257 T/2) := by
      simpa only [u0,Bool.false_eq_true,if_false,zero_add] using uv
    rw [v0,tail]
    rw [twice]
    simpa only [rawpar,Bool.toNat,Bool.cond_eq_ite] using Nat.mod_add_div (encodeWord 257 T) 2
  have keep (q : Wire) (hq : q∈[L.parity,L.lower]++L.y++L.carry) : v.basis q=s.basis q :=
    (vk q (fun e => away q hq (by rw [shape];simp [e]))).trans (uf q (away q hq))
  simp only [run_append,run_take]
  have last (r : List Bool) : run [.CX L.parity L.r0] r u=v := rfl
  rw [last]
  refine ⟨rot.1,outvalue,?_,?_,?_,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans ys
  · exact (keep _ (by simp)).trans parity
  · exact (keep _ (by simp)).trans lower
  · intro q hq qr
    exact (keep q (by simp [List.mem_of_mem_take hq])).trans (clean q hq qr)
  · intro q hq hp hl ho
    have qa : q∉rawTarget L := by simp [rawTarget,hq,ho]
    have q0 : q≠L.r0 := fun e => hq (by simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,e])
    exact (vk q q0).trans ((uf q qa).trans (frame q hq hp hl ho))


end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Forward consumes a known answer; inverse computes an answer into zero. -/
def compareInput (erase answer : Bool) : Bool := if erase then answer else false

def compareOutput (erase answer : Bool) : Bool := if erase then false else answer


theorem compare_leaf (erase : Bool) (a b cin target : Wire)
    (nd : [a,b,cin,target].Nodup) (s : State) (m : List Bool)
    (ready : s.basis target=compareInput erase
      (!(carryBit (s.basis a) (s.basis b) (s.basis cin)))) :
    run (Q6LifetimeResearch.compareLeaf erase a b cin target) m s=
      ⟨s.phase,writeBit s.basis target (compareOutput erase
        (!(carryBit (s.basis a) (s.basis b) (s.basis cin))))⟩ := by
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  cases erase
  · have h (r : List Bool) := majority_correct a b cin target nd s r
    simp only [compareInput,Bool.false_eq_true,if_false] at ready
    simp only [Q6LifetimeResearch.compareLeaf,Bool.false_eq_true,if_false,
      run_append,run_take,show measurementCount (majority a b cin target)=0 from rfl,
      List.drop_zero,h,run]
    apply congrArg (State.mk s.phase)
    funext q
    by_cases e : q=target
    · subst q; simp [writeBit,ready,compareOutput]
    · simp [writeBit,e]
  · let u : State := ⟨s.phase,writeBit s.basis target (!s.basis target)⟩
    have k : u.basis target=carryBit (u.basis a) (u.basis b) (u.basis cin) := by
      simp only [compareInput,if_true] at ready
      simp [u,writeBit,ne.1.2.2,ne.2.1.2,ne.2.2,ready]
    have h := eraseCarry_correct a b cin target ne.1.2.2 ne.2.1.2 ne.2.2 u k m
    simp only [Q6LifetimeResearch.compareLeaf,if_true,run_append,run_take,
      show measurementCount [.X target]=0 from rfl,List.drop_zero,List.take_zero,run]
    change run (eraseCarry a b cin target) m u=_
    rw [h]
    apply congrArg (State.mk s.phase)
    funext q
    by_cases e : q=target <;> simp [u,writeBit,e,compareOutput]


/-- One ripple column converts the numeric threshold to its high tail. -/
theorem compare_threshold (A B C : Bool) (X Y n : Nat) :
    decide (2^(n+1)≤(A.toNat+2*X)+(B.toNat+2*Y)+C.toNat)=
      decide (2^n≤X+Y+(carryBit A B C).toNat) := by
  apply decide_eq_decide.mpr
  have h := fullAdder_bit_value A B C
  have low : (sumBit A B C).toNat≤1 := by cases sumBit A B C <;> decide
  rw [Nat.pow_succ]
  omega

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Direct induction on the lifetime comparator, including both terminal
modes. Only the answer changes; every carry and outsider is restored. -/
theorem compare_chain (erase : Bool) (xs ys cs : List Wire) (cin target : Wire)
    (nd : (target::cin::(xs++ys++cs)).Nodup)
    (hl : xs.length=ys.length) (hc : cs.length+1=ys.length)
    (s : State) (m : List Bool) (clean : ∀q∈cs,s.basis q=false)
    (ready : s.basis target=compareInput erase
      (!decide (2^ys.length≤regValue xs s.basis+regValue ys s.basis+(s.basis cin).toNat))) :
    (run (Q6LifetimeResearch.compareChain erase xs ys cs cin target) m s).phase=s.phase ∧
    (∀q,q≠target → (run (Q6LifetimeResearch.compareChain erase xs ys cs cin target) m s).basis q=s.basis q) ∧
    (run (Q6LifetimeResearch.compareChain erase xs ys cs cin target) m s).basis target=
      compareOutput erase (!decide
        (2^ys.length≤regValue xs s.basis+regValue ys s.basis+(s.basis cin).toNat)) := by
  induction ys generalizing xs cs cin s m with
  | nil => simp at hc
  | cons b bs ih =>
    cases xs with
    | nil => simp at hl
    | cons a as =>
      have count := List.nodup_iff_count.mp nd
      have h4 : [a,b,cin,target].Nodup := by
        apply List.nodup_iff_count.mpr
        intro q
        have h := count q
        simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
        omega
      cases bs with
      | nil =>
        have az : as=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        have cz : cs=[] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst as cs
        have pred : (!decide (2^([b]:List Wire).length≤regValue [a] s.basis+
            regValue [b] s.basis+(s.basis cin).toNat))=
            !(carryBit (s.basis a) (s.basis b) (s.basis cin)) := by
          cases ha : s.basis a <;> cases hb : s.basis b <;> cases hi : s.basis cin <;>
            simp [regValue,carryBit,ha,hb,hi]
        rw [pred] at ready ⊢
        rw [Q6LifetimeResearch.compareChain,compare_leaf erase a b cin target h4 s m ready]
        exact ⟨rfl,fun q hq => by simp [writeBit,hq],by simp [writeBit]⟩
      | cons b' bs =>
        cases as with
        | nil => simp at hl
        | cons a' as =>
          cases cs with
          | nil => simp at hc
          | cons c cs =>
            have cAway (q : Wire) (hq : q∈target::cin::((a::a'::as)++(b::b'::bs)++cs)) : q≠c := by
              intro e
              have h := count q
              have pos := List.count_pos_iff.mpr hq
              subst q
              simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
              omega
            have targetAway (q : Wire)
                (hq : q∈cin::((a::a'::as)++(b::b'::bs)++c::cs)) : q≠target := by
              intro e
              exact (List.nodup_cons.mp nd).1 (e ▸ hq)
            have n4 : [a,b,cin,c].Nodup := by
              apply List.nodup_iff_count.mpr
              intro q
              have h := count q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
              omega
            have tailND : (target::c::((a'::as)++(b'::bs)++cs)).Nodup := by
              apply List.nodup_iff_count.mpr
              intro q
              have h := count q
              simp only [List.count_cons,List.count_append] at h ⊢
              omega
            let K := carryBit (s.basis a) (s.basis b) (s.basis cin)
            let u : State := ⟨s.phase,writeBit s.basis c K⟩
            have keep (q : Wire) (hq : q≠c) : u.basis q=s.basis q := by simp [u,writeBit,hq]
            have first0 := clean c (by simp)
            have first (r : List Bool) : run (majority a b cin c) r s=u := by
              rw [majority_correct _ _ _ _ n4]
              simp [u,K,first0]
            have ux : regValue (a'::as) u.basis=regValue (a'::as) s.basis :=
              regValue_congr _ _ _ (fun q hq => keep q (cAway q (by simp only [List.mem_cons,List.mem_append] at hq ⊢; itauto)))
            have uy : regValue (b'::bs) u.basis=regValue (b'::bs) s.basis :=
              regValue_congr _ _ _ (fun q hq => keep q (cAway q (by simp only [List.mem_cons,List.mem_append] at hq ⊢; itauto)))
            have uc : u.basis c=K := by simp [u,writeBit]
            have pred : (!decide (2^(b'::bs).length≤regValue (a'::as) u.basis+
                  regValue (b'::bs) u.basis+(u.basis c).toNat))=
                !decide (2^(b::b'::bs).length≤regValue (a::a'::as) s.basis+
                  regValue (b::b'::bs) s.basis+(s.basis cin).toNat) := by
              rw [ux,uy,uc]
              simpa only [regValue,List.foldr_cons,List.length_cons,Bool.toNat,Bool.cond_eq_ite,K] using
                congrArg Bool.not (compare_threshold (s.basis a) (s.basis b) (s.basis cin)
                  (regValue (a'::as) s.basis) (regValue (b'::bs) s.basis) (b'::bs).length).symm
            have h := ih (a'::as) cs c tailND (by simpa using hl) (by simpa using hc) u m
              (by
                intro q hq
                rw [keep q (cAway q (by simp only [List.mem_cons,List.mem_append] at hq ⊢; itauto))]
                exact clean q (by simp only [List.mem_cons,List.mem_append] at hq ⊢; itauto))
              (by rw [pred,keep target (cAway target (by simp))];exact ready)
            let v := run (Q6LifetimeResearch.compareChain erase (a'::as) (b'::bs) cs c target) m u
            have va : v.basis a=s.basis a :=
              (h.2.1 a (targetAway a (by simp))).trans (keep a (cAway a (by simp)))
            have vb : v.basis b=s.basis b :=
              (h.2.1 b (targetAway b (by simp))).trans (keep b (cAway b (by simp)))
            have vi : v.basis cin=s.basis cin :=
              (h.2.1 cin (targetAway cin (by simp))).trans (keep cin (cAway cin (by simp)))
            have vc : v.basis c=K := (h.2.1 c (targetAway c (by simp))).trans uc
            have last (r : List Bool) : run (eraseCarry a b cin c) r v=
                ⟨v.phase,writeBit v.basis c false⟩ := by
              apply eraseCarry_correct a b cin c (cAway a (by simp)) (cAway b (by simp))
                (cAway cin (by simp)) v _ r
              rw [va,vb,vi,vc]
            simp only [Q6LifetimeResearch.compareChain,List.append_assoc,run_append,run_take,
              show measurementCount (majority a b cin c)=0 from rfl,List.drop_zero]
            rw [first,last]
            refine ⟨h.1,?_,?_⟩
            · intro q hq
              by_cases e : q=c
              · subst q; simp [writeBit,first0]
              · simp only [writeBit,Function.update_of_ne e]
                exact (h.2.1 q hq).trans (keep q e)
            · change (writeBit v.basis c false) target=_
              rw [show (writeBit v.basis c false) target=v.basis target from by
                simp [writeBit,cAway target (by simp)],h.2.2,pred]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


theorem compare_loan (erase : Bool) (xs ys cs : List Wire)
    (cin target host retired : Wire) (nd : (host::target::cin::(xs++ys++cs)).Nodup)
    (hl : xs.length=ys.length) (hc : cs.length+1=ys.length) (member : retired∈cs)
    (s : State) (m : List Bool) (host0 : s.basis host=false)
    (clean : CleanExcept cs retired s.basis)
    (ready : s.basis target=compareInput erase
      (!decide (2^ys.length≤regValue xs s.basis+regValue ys s.basis+(s.basis cin).toNat))) :
    (run (renameProgram (Equiv.swap retired host)
      (Q6LifetimeResearch.compareChain erase xs ys cs cin target)) m s).phase=s.phase ∧
    (∀q,q≠target → (run (renameProgram (Equiv.swap retired host)
      (Q6LifetimeResearch.compareChain erase xs ys cs cin target)) m s).basis q=s.basis q) ∧
    (run (renameProgram (Equiv.swap retired host)
      (Q6LifetimeResearch.compareChain erase xs ys cs cin target)) m s).basis target=
      compareOutput erase (!decide
        (2^ys.length≤regValue xs s.basis+regValue ys s.basis+(s.basis cin).toNat)) := by
  let f := Equiv.swap retired host
  have hn := List.nodup_cons.mp nd
  have fixed (q : Wire) (hq : q∈target::cin::(xs++ys)) : f q=q := by
    have qh : q≠host := by
      intro e
      exact hn.1 (by simp only [List.mem_cons,List.mem_append] at hq ⊢;subst q;itauto)
    have qr : q≠retired := by
      intro e
      have h := List.nodup_iff_count.mp hn.2 retired
      have a := List.count_pos_iff.mpr (e ▸ hq)
      have b := List.count_pos_iff.mpr member
      simp only [List.count_cons,List.count_append] at h a
      omega
    exact Equiv.swap_apply_of_ne_of_ne qr qh
  have keep (q : Wire) (hq : q∈target::cin::(xs++ys)) :
      (pullState f s).basis q=s.basis q := by
    change s.basis (f q)=s.basis q
    rw [fixed q hq]
  have xval : regValue xs (pullState f s).basis=regValue xs s.basis :=
    regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))
  have yval : regValue ys (pullState f s).basis=regValue ys s.basis :=
    regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))
  have h := compare_chain erase xs ys cs cin target hn.2 hl hc (pullState f s) m
    (by
      intro q hq
      change s.basis (f q)=false
      by_cases e : q=retired
      · subst q; simpa only [f,Equiv.swap_apply_left] using host0
      · have qh : q≠host := fun e => hn.1 (by simp [←e,hq])
        rw [show f q=q from Equiv.swap_apply_of_ne_of_ne e qh]
        exact clean q hq e)
    (by rw [xval,yval,keep cin (by simp),keep target (by simp)];exact ready)
  rw [←run_rename f f.injective] at h
  refine ⟨h.1,?_,?_⟩
  · intro q hq
    have ne : f.symm q≠target := by
      intro e
      have eq := congrArg f e
      rw [f.apply_symm_apply,fixed target (by simp)] at eq
      exact hq eq
    have a := h.2.1 (f.symm q) ne
    simpa only [pullState,f.apply_symm_apply] using a
  · have a := h.2.2
    change (run _ m s).basis (f target)=_ at a
    simpa only [fixed target (by simp),xval,yval,keep cin (by simp)] using a

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


theorem compare_head (erase : Bool) (xs ys cs : List Wire)
    (a b cin c target retired : Wire)
    (nd : ([a,b,cin,c,target]++xs++ys++cs).Nodup)
    (hl : xs.length=ys.length) (hc : cs.length+1=ys.length) (member : retired∈cs)
    (s : State) (m : List Bool) (cin1 : s.basis cin=true) (first0 : s.basis c=false)
    (clean : CleanExcept cs retired s.basis)
    (ready : s.basis target=compareInput erase
      (!decide (2^(b::ys).length≤regValue (a::xs) s.basis+regValue (b::ys) s.basis+(s.basis cin).toNat))) :
    let body := renameProgram (Equiv.swap retired cin)
      (Q6LifetimeResearch.compareChain erase xs ys cs c target)
    let cell := majority a b cin c++[.X cin]++body++[.X cin]++eraseCarry a b cin c
    (run cell m s).phase=s.phase ∧
    (∀q,q≠target → (run cell m s).basis q=s.basis q) ∧
    (run cell m s).basis target=compareOutput erase
      (!decide (2^(b::ys).length≤regValue (a::xs) s.basis+regValue (b::ys) s.basis+(s.basis cin).toNat)) := by
  let body := renameProgram (Equiv.swap retired cin)
    (Q6LifetimeResearch.compareChain erase xs ys cs c target)
  have n4 : [a,b,cin,c].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have ne := n4
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  have away (q : Wire) (hq : q∈[a,b,target]++xs++ys++cs) : q≠cin ∧ q≠c := by
    have h := List.nodup_iff_count.mp nd q
    have pos := List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,List.count_nil] at h pos
    constructor <;> intro e <;> subst q <;>
      simp only [beq_self_eq_true,if_true] at h pos <;> omega
  have loanND : (cin::target::c::(xs++ys++cs)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  let K := carryBit (s.basis a) (s.basis b) (s.basis cin)
  let u : State := ⟨s.phase,writeBit s.basis c K⟩
  let w : State := ⟨s.phase,writeBit u.basis cin false⟩
  have keep (q : Wire) (qi : q≠cin) (qc : q≠c) : w.basis q=s.basis q := by
    simp [w,u,writeBit,qi,qc]
  have first (r : List Bool) : run (majority a b cin c) r s=u := by
    rw [majority_correct _ _ _ _ n4]
    simp [u,K,first0]
  have clear (r : List Bool) : run [.X cin] r u=w := by
    simp [run,u,w,writeBit,ne.2.2,cin1]
  have wx : regValue xs w.basis=regValue xs s.basis := by
    apply regValue_congr
    intro q hq
    have a := away q (by simp [hq])
    exact keep q a.1 a.2
  have wy : regValue ys w.basis=regValue ys s.basis := by
    apply regValue_congr
    intro q hq
    have a := away q (by simp [hq])
    exact keep q a.1 a.2
  have wc : w.basis c=K := by simp [w,u,writeBit,ne_comm,ne]
  have pred : (!decide (2^ys.length≤regValue xs w.basis+regValue ys w.basis+(w.basis c).toNat))=
      !decide (2^(b::ys).length≤regValue (a::xs) s.basis+regValue (b::ys) s.basis+(s.basis cin).toNat) := by
    rw [wx,wy,wc]
    simpa only [regValue,List.foldr_cons,List.length_cons,Bool.toNat,Bool.cond_eq_ite,K] using
      congrArg Bool.not (compare_threshold (s.basis a) (s.basis b) (s.basis cin)
        (regValue xs s.basis) (regValue ys s.basis) ys.length).symm
  have h := compare_loan erase xs ys cs c target cin retired loanND hl hc member w m
    (by simp [w,writeBit]) (by
      intro q hq qr
      have a := away q (by simp [hq])
      rw [keep q a.1 a.2]
      exact clean q hq qr)
    (by rw [pred,keep target (away target (by simp)).1 (away target (by simp)).2];exact ready)
  let v := run body m w
  have targetNe (q : Wire) (hq : q∈[a,b,cin,c]) : q≠target := by
    intro e
    have count := List.nodup_iff_count.mp nd target
    have pos := List.count_pos_iff.mpr (e ▸ hq)
    simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at count pos
    omega
  have va : v.basis a=s.basis a :=
    (h.2.1 a (targetNe a (by simp))).trans (keep a ne.1.2.1 ne.1.2.2)
  have vb : v.basis b=s.basis b :=
    (h.2.1 b (targetNe b (by simp))).trans (keep b ne.2.1.1 ne.2.1.2)
  have vi : v.basis cin=false := by rw [h.2.1 cin (targetNe cin (by simp))];simp [w,writeBit]
  have vc : v.basis c=K := (h.2.1 c (targetNe c (by simp))).trans wc
  let z : State := ⟨v.phase,writeBit v.basis cin true⟩
  have restore (r : List Bool) : run [.X cin] r v=z := by simp [z,run,vi]
  have last (r : List Bool) : run (eraseCarry a b cin c) r z=
      ⟨v.phase,writeBit z.basis c false⟩ := by
    apply eraseCarry_correct a b cin c ne.1.2.2 ne.2.1.2 ne.2.2 z _ r
    simp only [z,writeBit,Function.update_of_ne ne.1.2.1,
      Function.update_of_ne ne.2.1.1,Function.update_of_ne (Ne.symm ne.2.2),
      Function.update_self,va,vb,vc,K,cin1]
  simp only [List.append_assoc,run_append,run_take,
    show measurementCount (majority a b cin c)=0 from rfl,
    show measurementCount [.X cin]=0 from rfl,List.drop_zero]
  rw [first,clear,restore,last]
  refine ⟨h.1,?_,?_⟩
  · intro q hq
    by_cases qc : q=c
    · subst q; simp [writeBit,first0]
    · by_cases qi : q=cin
      · subst q; simp [z,writeBit,ne.2.2,cin1]
      · simp only [z,writeBit,Function.update_of_ne qc,Function.update_of_ne qi]
        exact (h.2.1 q hq).trans (keep q qi qc)
  · have a := away target (by simp)
    simp only [z,writeBit,Function.update_of_ne a.1,Function.update_of_ne a.2]
    rw [h.2.2,pred]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Complemented-register comparison and the initialized-head carry loan. -/
theorem compare_window (erase : Bool) (xs ys cs : List Wire)
    (a b cin c target retired : Wire)
    (nd : (target::cin::((a::xs)++(b::ys)++c::cs)).Nodup)
    (hl : xs.length=ys.length) (hc : cs.length+1=ys.length) (member : retired∈cs)
    (s : State) (m : List Bool) (cin0 : s.basis cin=false)
    (clean : CleanExcept (c::cs) retired s.basis)
    (ready : s.basis target=compareInput erase
      (decide (regValue (a::xs) s.basis<regValue (b::ys) s.basis))) :
    let pre := notRegister (cin::b::ys)
    let body := majority a b cin c++[.X cin]++renameProgram (Equiv.swap retired cin)
      (Q6LifetimeResearch.compareChain erase xs ys cs c target)++[.X cin]++eraseCarry a b cin c
    (run (pre++body++pre) m s).phase=s.phase ∧
    (∀q,q≠target → (run (pre++body++pre) m s).basis q=s.basis q) ∧
    (run (pre++body++pre) m s).basis target=compareOutput erase
      (decide (regValue (a::xs) s.basis<regValue (b::ys) s.basis)) := by
  have count := List.nodup_iff_count.mp nd
  have preND : (cin::b::ys).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := count q
    simp only [List.count_cons,List.count_append] at h ⊢
    omega
  have targetAway : target∉cin::b::ys := by
    intro bad
    have h := count target
    have p := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h p
    omega
  have otherAway (q : Wire) (hq : q∈(a::xs)++c::cs) : q∉cin::b::ys := by
    intro bad
    have h := count q
    have p := List.count_pos_iff.mpr hq
    have r := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append] at h p r
    omega
  have firstNe : c≠retired := by
    intro e
    have h := count c
    have p := List.count_pos_iff.mpr (e.symm ▸ member : c∈cs)
    simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
    omega
  let u : State := ⟨s.phase,fun q => if q∈cin::b::ys then !s.basis q else s.basis q⟩
  have first (r : List Bool) : run (notRegister (cin::b::ys)) r s=u :=
    notRegister_correct _ preND s r
  have keep (q : Wire) (hq : q∉cin::b::ys) : u.basis q=s.basis q := by simp [u,hq]
  have ux : regValue (a::xs) u.basis=regValue (a::xs) s.basis :=
    regValue_congr _ _ _ (fun q hq => keep q (otherAway q (by simp only [List.mem_cons,List.mem_append] at hq ⊢;itauto)))
  have uy : regValue (b::ys) u.basis=2^(b::ys).length-1-regValue (b::ys) s.basis := by
    rw [regValue_congr (b::ys) u.basis (fun q => !s.basis q)
      (by intro q hq;simp [u,hq]),regValue_complement]
  have ui : u.basis cin=true := by simp [u,cin0]
  have pred : (!decide (2^(b::ys).length≤regValue (a::xs) u.basis+
      regValue (b::ys) u.basis+(u.basis cin).toNat))=
      decide (regValue (a::xs) s.basis<regValue (b::ys) s.basis) := by
    rw [ux,uy,ui]
    have fit := regValue_lt (b::ys) s.basis
    have iff : (2^(b::ys).length≤regValue (a::xs) s.basis+
        (2^(b::ys).length-1-regValue (b::ys) s.basis)+1) ↔
        regValue (b::ys) s.basis≤regValue (a::xs) s.basis := by omega
    simp only [Bool.toNat_true]
    rw [←decide_not]
    exact decide_eq_decide.mpr (by omega)
  have headND : ([a,b,cin,c,target]++xs++ys++cs).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := count q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have h := compare_head erase xs ys cs a b cin c target retired headND hl hc member u m ui
    ((keep c (otherAway c (by simp))).trans (clean c (by simp) firstNe))
    (by
      intro q hq qr
      rw [keep q (otherAway q (by simp only [List.mem_cons,List.mem_append] at hq ⊢;itauto))]
      exact clean q (by simp [hq]) qr)
    (by rw [pred,keep target targetAway];exact ready)
  let core := majority a b cin c++[.X cin]++renameProgram (Equiv.swap retired cin)
    (Q6LifetimeResearch.compareChain erase xs ys cs c target)++[.X cin]++eraseCarry a b cin c
  let v := run core m u
  have zero := (notRegister_counts (cin::b::ys)).2
  have execute (p : Program) :
      run (notRegister (cin::b::ys)++p++notRegister (cin::b::ys)) m s=
        run (notRegister (cin::b::ys)) (m.drop (measurementCount p)) (run p m u) := by
    rw [run_append,run_take,run_append,run_take,measurementCount_append,zero,
      Nat.zero_add,List.drop_zero,first]
  dsimp only
  rw [execute]
  change (run (notRegister (cin::b::ys)) _ v).phase=s.phase ∧ _
  rw [notRegister_correct _ preND]
  refine ⟨h.1,?_,?_⟩
  · intro q hq
    change (if q∈cin::b::ys then !v.basis q else v.basis q)=s.basis q
    rw [h.2.1 q hq]
    by_cases e : q∈cin::b::ys <;> simp [u,e]
  · simp only [targetAway,if_false]
    rw [h.2.2,pred]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


def carryValue (constant : Bool) (cin : Wire) (b : BasisState) : Bool :=
  if constant then true else b cin


def carryMajor (constant : Bool) (a b cin k : Wire) : Program :=
  if constant then P1Life.orMajor a b k else majority a b cin k


def carryErase (constant : Bool) (a b cin k : Wire) : Program :=
  if constant then P1Life.orErase a b k else eraseCarry a b cin k


def carryStep (constant : Bool) (cin b : Wire) : Program :=
  if constant then [.X b] else [.CX cin b]


def carryClear (constant : Bool) (parity a b cin : Wire) : Program :=
  [.CX parity b,.CX a b]++carryStep constant cin b


def carrySum (constant : Bool) (a b cin : Wire) : Program :=
  [.CX a b]++carryStep constant cin b


theorem or_major_run (a b k : Wire) (nd : [a,b,k].Nodup) (s : State) (m : List Bool) :
    run (P1Life.orMajor a b k) m s=
      ⟨s.phase,writeBit s.basis k (s.basis k ^^ (s.basis a || s.basis b))⟩ := by
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  apply State.extensionality
  · rfl
  · funext q
    by_cases qa : q=a
    · subst q; simp [P1Life.orMajor,run,writeBit,ne_comm,ne]
    · by_cases qb : q=b
      · subst q; simp [P1Life.orMajor,run,writeBit,ne_comm,ne]
      · by_cases qk : q=k
        · subst q
          cases ha : s.basis a <;> cases hb : s.basis b <;> cases hk : s.basis k <;>
            simp [P1Life.orMajor,run,writeBit,ne_comm,ne,ha,hb,hk]
        · simp [P1Life.orMajor,run,writeBit,qa,qb,qk]


theorem or_erase_run (a b k : Wire) (ak : a≠k) (bk : b≠k)
    (s : State) (m : List Bool) (ready : s.basis k=(s.basis a || s.basis b)) :
    run (P1Life.orErase a b k) m s=⟨s.phase,writeBit s.basis k false⟩ := by
  apply State.extensionality
  · cases ha : s.basis a <;> cases hb : s.basis b <;> cases hm : m.headD false <;>
      simp_all [P1Life.orErase,run,measureAndCorrect,correct,writeBit]
  · simp [P1Life.orErase,run,measureAndCorrect,correct]


theorem carry_major_run (constant : Bool) (a b cin k : Wire)
    (nd : [a,b,cin,k].Nodup) (s : State) (m : List Bool) (first0 : s.basis k=false) :
    run (carryMajor constant a b cin k) m s=
      ⟨s.phase,writeBit s.basis k
        (carryBit (s.basis a) (s.basis b) (carryValue constant cin s.basis))⟩ := by
  cases constant
  · simpa [carryMajor,carryValue,first0] using majority_correct a b cin k nd s m
  · have n3 : [a,b,k].Nodup := by
      have ne := nd
      simp_all [List.nodup_cons,List.mem_cons]
    change run (P1Life.orMajor a b k) m s=_
    rw [or_major_run a b k n3]
    cases ha : s.basis a <;> cases hb : s.basis b <;>
      simp [carryValue,carryBit,first0,ha,hb]


theorem carry_erase_run (constant : Bool) (a b cin k : Wire)
    (ak : a≠k) (bk : b≠k) (ik : cin≠k) (s : State) (m : List Bool)
    (ready : s.basis k=carryBit (s.basis a) (s.basis b) (carryValue constant cin s.basis)) :
    run (carryErase constant a b cin k) m s=⟨s.phase,writeBit s.basis k false⟩ := by
  cases constant
  · exact eraseCarry_correct a b cin k ak bk ik s (by simpa [carryValue] using ready) m
  · apply or_erase_run a b k ak bk s m
    cases ha : s.basis a <;> cases hb : s.basis b <;> simpa [carryValue,carryBit,ha,hb] using ready


theorem carry_head_records (constant : Bool) (a b cin k parity : Wire) :
    measurementCount (carryMajor constant a b cin k)=0 ∧
    measurementCount (carryClear constant parity a b cin)=0 ∧
    measurementCount (carryClear constant parity a b cin).reverse=0 := by
  cases constant <;> exact ⟨rfl,rfl,rfl⟩























theorem carry_sum_run (constant : Bool) (a b cin : Wire) (nd : [a,b,cin].Nodup)
    (s : State) (m : List Bool) :
    run (carrySum constant a b cin) m s=
      ⟨s.phase,writeBit s.basis b
        (sumBit (s.basis a) (s.basis b) (carryValue constant cin s.basis))⟩ := by
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  apply State.extensionality
  · cases constant <;> rfl
  · funext q
    by_cases eq : q=b
    · subst q
      cases constant <;> cases ha : s.basis a <;> cases hb : s.basis b <;>
        cases hi : s.basis cin <;>
        simp [carrySum,carryStep,carryValue,sumBit,run,writeBit,ne_comm,ne,ha,hb,hi]
    · cases constant <;> simp [carrySum,carryStep,run,writeBit,eq]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- The literal lifetime head and its cleared-data carry loan. This is a
direct full-state arithmetic proof, with no comparison to an older program. -/
theorem raw_head_withCarry (constant : Bool) (x y cs : List Wire)
    (a b cin k parity ta t z retired : Wire)
    (hy : y.length=x.length) (hc : cs.length=x.length)
    (nd : ([parity,a,cin,b,k]++x++[ta]++y++[t,z]++cs).Nodup)
    (member : retired∈cs) (s : State) (m : List Bool)
    (parityValue : s.basis parity=(s.basis b ^^ s.basis a ^^ carryValue constant cin s.basis))
    (top : s.basis z=s.basis t) (first0 : s.basis k=false)
    (clean : CleanExcept cs retired s.basis) :
    let clear : Program := carryClear constant parity a b cin
    let body := renameProgram (Equiv.swap retired b)
      (CoherentTail.addPrefix x y cs ta t z k)
    let p := carryMajor constant a b cin k++clear++body++clear.reverse++
      carryErase constant a b cin k++carrySum constant a b cin
    (run p m s).phase=s.phase ∧
    WordFrame (b::(y++[t,z])) s.basis
      ((regValue (a::(x++[ta,ta])) s.basis+regValue (b::(y++[t,z])) s.basis+
        (carryValue constant cin s.basis).toNat)%2^(b::(y++[t,z])).length) (run p m s).basis := by
  let clear : Program := carryClear constant parity a b cin
  let body := renameProgram (Equiv.swap retired b) (CoherentTail.addPrefix x y cs ta t z k)
  have n5 : [parity,a,cin,b,k].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have n4 : [a,b,cin,k].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp n5 q
    simp only [List.count_cons,List.count_nil] at h ⊢
    omega
  have n5' := n5
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at n5'
  obtain ⟨⟨pa,pi,pb,pk⟩,⟨ai,ab,ak⟩,⟨ib,ik⟩,bk⟩ := n5'
  have headAway (q : Wire) (hq : q∈[parity,a,cin,b,k]) : q∉y++[t,z] := by
    intro bad
    have h := List.nodup_iff_count.mp nd q
    have l := List.count_pos_iff.mpr hq
    have r := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil] at h l r
    omega
  have tailAway (q : Wire) (hq : q∈x++[ta]++y++[t,z]++cs) : q≠b ∧ q≠k := by
    constructor <;> intro e
    all_goals
      have h := List.nodup_iff_count.mp nd q
      have r := List.count_pos_iff.mpr hq
      simp only [List.count_cons,List.count_append,List.count_nil] at h r
      subst q
      simp only [beq_self_eq_true,if_true] at h
      omega
  have loanND : (b::k::(x++[ta]++y++[t,z]++cs)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  let A := s.basis a
  let B := s.basis b
  let C := carryValue constant cin s.basis
  let K := carryBit A B C
  let u : State := ⟨s.phase,writeBit s.basis k K⟩
  let w : State := ⟨s.phase,writeBit u.basis b false⟩
  have uk (q : Wire) (hq : q≠k) : u.basis q=s.basis q := by simp [u,writeBit,hq]
  have wk (q : Wire) (qb : q≠b) (qk : q≠k) : w.basis q=s.basis q := by
    simp [w,u,writeBit,qb,qk]
  have first (ms : List Bool) : run (carryMajor constant a b cin k) ms s=u := by
    exact carry_major_run constant a b cin k n4 s ms first0
  have clearRun (ms : List Bool) : run clear ms u=w := by
    apply State.extensionality
    · cases constant <;> rfl
    · funext q
      by_cases eq : q=b
      · subst q
        cases constant <;> cases ha : s.basis a <;> cases hb : s.basis b <;>
          cases hi : s.basis cin <;>
          simp_all [clear,carryClear,carryStep,carryValue,run,u,w,writeBit,ne_comm]
      · cases constant <;> simp [clear,carryClear,carryStep,run,u,w,writeBit,eq]
  have wclean : CleanExcept cs retired w.basis := by
    intro q hq qr
    have away := tailAway q (by simp [hq])
    rw [wk q away.1 away.2]
    exact clean q hq qr
  have high := coherent_loan_correct x y cs ta t z k b retired hy hc loanND member w m
    (by rw [wk z (tailAway z (by simp)).1 (tailAway z (by simp)).2,
      wk t (tailAway t (by simp)).1 (tailAway t (by simp)).2,top])
    (by simp [w,writeBit]) wclean
  let v := run body m w
  have va : v.basis a=A := (high.2.2 a (headAway a (by simp))).trans (wk a ab ak)
  have vi : v.basis cin=s.basis cin := (high.2.2 cin (headAway cin (by simp))).trans (wk cin ib ik)
  have vp : v.basis parity=s.basis parity :=
    (high.2.2 parity (headAway parity (by simp))).trans (wk parity pb pk)
  have vb : v.basis b=false := by
    rw [high.2.2 b (headAway b (by simp))]
    simp [w,writeBit]
  have vk : v.basis k=K := by
    rw [high.2.2 k (headAway k (by simp))]
    simp [w,u,writeBit,Ne.symm bk]
  let v2 : State := ⟨v.phase,writeBit v.basis b B⟩
  have reverseRun (ms : List Bool) : run clear.reverse ms v=v2 := by
    apply State.extensionality
    · cases constant <;> rfl
    · funext q
      by_cases eq : q=b
      · subst q
        cases constant <;> cases ha : s.basis a <;> cases hb : s.basis b <;>
          cases hi : s.basis cin <;>
          simp_all [clear,carryClear,carryStep,carryValue,run,v2,writeBit,A,B,C,ne_comm]
      · cases constant <;> simp [clear,carryClear,carryStep,run,v2,writeBit,eq]
  have erase (ms : List Bool) : run (carryErase constant a b cin k) ms v2=
      ⟨v2.phase,writeBit v2.basis k false⟩ := by
    apply carry_erase_run constant a b cin k ak bk ik v2 ms
    simp only [v2,writeBit,Function.update_self,Function.update_of_ne ab,
      Function.update_of_ne ib,Function.update_of_ne (Ne.symm bk),va,vi,vk,K]
    cases constant <;> simp [carryValue,C,ib,vi]
  have last (ms : List Bool) :
      run (carrySum constant a b cin) ms ⟨v2.phase,writeBit v2.basis k false⟩=
        ⟨v.phase,writeBit (writeBit v.basis k false) b (sumBit A B C)⟩ := by
    apply State.extensionality
    · cases constant <;> rfl
    · funext q
      by_cases eq : q=b
      · subst q
        cases constant <;> cases ha : s.basis a <;> cases hb : s.basis b <;>
          cases hi : s.basis cin <;>
          simp_all [carrySum,carryStep,carryValue,run,v2,writeBit,A,B,C,sumBit,ne_comm]
      · cases constant <;> simp [carrySum,carryStep,run,v2,writeBit,Function.update,eq]
  have clear0 : measurementCount clear=0 := (carry_head_records constant a b cin k parity).2.1
  have rev0 : measurementCount clear.reverse=0 := (carry_head_records constant a b cin k parity).2.2
  have actual : run (carryMajor constant a b cin k++clear++body++clear.reverse++
      carryErase constant a b cin k++carrySum constant a b cin) m s=
        ⟨v.phase,writeBit (writeBit v.basis k false) b (sumBit A B C)⟩ := by
    simp only [List.append_assoc,run_append,run_take,
      show measurementCount (carryMajor constant a b cin k)=0 from (carry_head_records constant a b cin k parity).1,clear0,rev0,List.drop_zero]
    rw [first,clearRun,reverseRun,erase,last]
  change (run (carryMajor constant a b cin k++clear++body++clear.reverse++
      carryErase constant a b cin k++carrySum constant a b cin) m s).phase=s.phase ∧ _
  rw [actual]
  refine ⟨high.1,?_,?_⟩
  · have targetKeep : regValue (y++[t,z])
        (writeBit (writeBit v.basis k false) b (sumBit A B C))=regValue (y++[t,z]) v.basis := by
      apply regValue_congr
      intro q hq
      have away := tailAway q (by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢; itauto)
      simp [writeBit,away.1,away.2]
    have xin : regValue (x++[ta,ta]) w.basis=regValue (x++[ta,ta]) s.basis := by
      apply regValue_congr
      intro q hq
      have away := tailAway q (by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hq ⊢; itauto)
      exact wk q away.1 away.2
    have yin : regValue (y++[t,z]) w.basis=regValue (y++[t,z]) s.basis := by
      apply regValue_congr
      intro q hq
      have away := tailAway q (by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢; itauto)
      exact wk q away.1 away.2
    have carryIn : w.basis k=K := by simp [w,u,writeBit,Ne.symm bk]
    change (if (writeBit (writeBit v.basis k false) b (sumBit A B C)) b then 1 else 0)+
      2*regValue (y++[t,z]) (writeBit (writeBit v.basis k false) b (sumBit A B C))=_
    rw [targetKeep,high.2.1,xin,yin,carryIn]
    simp only [writeBit,Function.update_self]
    have col := sum_value_step A B C (regValue (x++[ta,ta]) s.basis)
      (regValue (y++[t,z]) s.basis) (y++[t,z]).length
    simpa only [regValue,List.foldr_cons,Bool.toNat,Bool.cond_eq_ite,List.length_cons,A,B,C,K] using col
  · intro q hq
    have qb : q≠b := fun e => hq (by simp [e])
    have qt : q∉y++[t,z] := fun h => hq (by simp [h])
    simp only [writeBit,Function.update_of_ne qb]
    by_cases qk : q=k
    · subst q; simp [writeBit,first0]
    · simp only [writeBit,Function.update_of_ne qk]
      exact (high.2.2 q qt).trans (wk q qb qk)
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


private theorem raw_split_nonempty (xs : List Wire) (h : xs≠[]) :
    xs=xs.getD 0 0::xs.drop 1 := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons a xs => rfl


theorem active_carry_shape (L : Layout) (hw : L.Widths) :
    (Q6Structural.q6Carry L).take 255=L.carry.take 254++[L.lower] := by
  simp [Q6Structural.q6Carry,List.take_append,List.take_take,List.length_take,hw.2.2]


def rawAddMode (constant : Bool) (retired : Wire) (L : Layout) : Program :=
  if constant then P1Life.rawAdd retired L else Q6LifetimeResearch.rawAdd retired L


/-- The exact final-list standard raw-add pass, specified on arbitrary words.
The only nonarithmetic input condition is the seeded parity/top coherence.
The retired site may hold arbitrary history. -/
theorem rawAdd_withCarry (constant : Bool) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (s : State) (m : List Bool)
    (parityValue : s.basis L.parity=(s.basis L.r0 ^^ s.basis (L.ylow.getD 0 0) ^^
      (s.basis L.sign ^^ carryValue constant L.sign s.basis)))
    (top : s.basis L.one=s.basis L.rmsb)
    (clean : CleanExcept ((Q6Structural.q6Carry L).take 255) retired s.basis) :
    (run (rawAddMode constant retired L) m s).phase=s.phase ∧
    WordFrame (rawTarget L) s.basis
      (((if s.basis L.sign then 2^257-1-regValue (GuardCompression.source L) s.basis
        else regValue (GuardCompression.source L) s.basis)+regValue (rawTarget L) s.basis+
        (carryValue constant L.sign s.basis).toNat)%2^257)
      (run (rawAddMode constant retired L) m s).basis := by
  let cs := (Q6Structural.q6Carry L).take 255
  let a := L.ylow.getD 0 0
  let c := cs.getD 0 0
  let x := L.ylow.drop 1
  let tail := cs.drop 1
  let S := signComplement L.sign L.y
  let clear : Program := carryClear constant L.parity a L.r0 L.sign
  let body := renameProgram (Equiv.swap retired L.r0)
    (CoherentTail.addPrefix x L.rtail tail L.ymsb L.rmsb L.one c)
  let H := carryMajor constant a L.r0 L.sign c++clear++body++clear.reverse++
    carryErase constant a L.r0 L.sign c++carrySum constant a L.r0 L.sign
  have shape : cs=L.carry.take 254++[L.lower] := active_carry_shape L hw
  have clen : cs.length=255 := by rw [shape]; simp [List.length_take,hw.2.2]
  have yl : L.ylow=a::x := raw_split_nonempty _ (by
    intro e; have h := hw.2.1; rw [e] at h; cases h)
  have cl : cs=c::tail := raw_split_nonempty _ (by intro e; rw [e] at clen; cases clen)
  have memberTail : retired∈tail := by
    dsimp only [tail]
    rw [shape,List.drop_append]
    have len : (L.carry.take 254).length=254 := by simp [List.length_take,hw.2.2]
    simp only [len,show 1-254=0 from rfl,List.drop_zero,List.mem_append,List.mem_singleton]
    exact Or.inl member
  have rawND : (L.ylow++[L.ymsb]++L.low++[L.rmsb,L.one]++cs++
      [L.sign,L.parity]).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have lim := (List.take_sublist 254 L.carry).count_le q
    rw [shape]
    simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,BalancedCleanup.Layout.y,
      List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have headND : ([L.parity,a,L.sign,L.r0,c]++x++[L.ymsb]++L.rtail++
      [L.rmsb,L.one]++tail).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp rawND q
    rw [yl,cl] at h
    simp only [BalancedCleanup.Layout.low,List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have cy : L.rtail.length=x.length := by simp [x,hw.1,hw.2.1]
  have ct : tail.length=x.length := by simp [tail,x,clen,hw.2.1]
  have nd2 : (([L.sign,L.parity]++rawTarget L++cs)++L.y).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp rawND q
    simp only [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.y,
      List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have yND : L.y.Nodup := (List.nodup_append'.mp nd2).2.1
  have notY (q : Wire) (hq : q∈[L.sign,L.parity]++rawTarget L++cs) : q∉L.y :=
    fun bad => List.disjoint_left.mp (List.nodup_append'.mp nd2).2.2 hq bad
  have signAway : L.sign∉L.y := notY _ (by simp)
  have signTarget : L.sign∉rawTarget L := by
    intro bad
    have h := List.nodup_iff_count.mp rawND L.sign
    have p := List.count_pos_iff.mpr bad
    simp only [rawTarget,BalancedCleanup.Layout.r,List.count_cons,List.count_append,
      List.count_nil,beq_self_eq_true,if_true] at h p
    omega
  have sourceAway (q : Wire) (hq : q∈L.y) : q∉rawTarget L := by
    intro bad
    exact notY q (by simp [bad]) hq
  let u := run S m s
  have first := signComplement_correct L.sign L.y yND signAway s m
  have view (q : Wire) : u.basis q=
      if q∈L.y then s.basis q ^^ s.basis L.sign else s.basis q :=
    GuardCompression.complement_bit L.sign L.y yND signAway s m q
  have keep (q : Wire) (hq : q∈[L.sign,L.parity]++rawTarget L++cs) : u.basis q=s.basis q := by
    rw [view,if_neg (notY q hq)]
  have aIn : a∈L.y := by change a∈L.ylow++[L.ymsb]; rw [yl]; simp
  have pv : u.basis L.parity=(u.basis L.r0 ^^ u.basis a ^^ carryValue constant L.sign u.basis) := by
    have sig := keep L.sign (by simp)
    simp only [carryValue,sig]
    rw [keep L.parity (by simp),keep L.r0 (by simp [rawTarget,
      BalancedCleanup.Layout.r,BalancedCleanup.Layout.low]),view a,if_pos aIn,parityValue]
    simp only [carryValue]
    cases constant <;> cases s.basis L.r0 <;> cases s.basis a <;>
      cases s.basis L.sign <;> rfl
  have topU : u.basis L.one=u.basis L.rmsb := by
    rw [keep L.one (by simp [rawTarget]),keep L.rmsb (by
      simp [rawTarget,BalancedCleanup.Layout.r]),top]
  have cNe : c≠retired := by
    intro e
    have h := List.nodup_iff_count.mp headND retired
    have r := List.count_pos_iff.mpr memberTail
    simp only [List.count_cons,List.count_append,List.count_nil] at h
    rw [e] at h
    simp only [beq_self_eq_true,if_true] at h
    omega
  have first0 : u.basis c=false := by
    rw [keep c (by simp [cl])]
    exact clean c (by change c∈cs; rw [cl]; simp) cNe
  have cleanU : CleanExcept tail retired u.basis := by
    intro q hq qr
    have mem : q∈cs := by rw [cl]; simp [hq]
    rw [keep q (by simp [mem])]
    exact clean q mem qr
  have second := raw_head_withCarry constant x L.rtail tail a L.r0 L.sign c L.parity
    L.ymsb L.rmsb L.one retired cy ct headND memberTail u m pv topU first0 cleanU
  have targetShape : (L.r0::(L.rtail++[L.rmsb,L.one]))=rawTarget L := by
    simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.append_assoc]
  have sourceShape : (a::(x++[L.ymsb,L.ymsb]))=GuardCompression.source L := by
    simp only [GuardCompression.source,BalancedCleanup.Layout.y,yl,List.cons_append,List.append_assoc,
      List.singleton_append,List.nil_append]
  change (run H m u).phase=u.phase ∧ WordFrame _ u.basis _ (run H m u).basis at second
  rw [targetShape,sourceShape] at second
  let v := run H m u
  let out := run S (m.drop (measurementCount H)) v
  have third := signComplement_correct L.sign L.y yND signAway v (m.drop (measurementCount H))
  have signV : v.basis L.sign=s.basis L.sign :=
    (second.2.2 L.sign signTarget).trans (keep L.sign (by simp))
  have outside (q : Wire) (hq : q∉rawTarget L) : out.basis q=s.basis q := by
    rw [GuardCompression.complement_bit L.sign L.y yND signAway v _ q,
      second.2.2 q hq,view q,signV]
    by_cases mem : q∈L.y <;> simp [mem]
  have targetOut : regValue (rawTarget L) out.basis=regValue (rawTarget L) v.basis :=
    regValue_congr _ _ _ (fun q hq => third.2.1 q (notY q (by simp [hq])))
  have targetIn : regValue (rawTarget L) u.basis=regValue (rawTarget L) s.basis :=
    regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))
  have sourceIn : regValue (GuardCompression.source L) u.basis=
      if s.basis L.sign then 2^(GuardCompression.source L).length-1-
        regValue (GuardCompression.source L) s.basis else regValue (GuardCompression.source L) s.basis :=
    GuardCompression.complement_read L.sign L.y (GuardCompression.source L) yND signAway
      (by intro q hq
          simp only [GuardCompression.source,BalancedCleanup.Layout.y,List.mem_append,
            List.mem_singleton] at hq ⊢
          itauto) s m
  have targetLen : (rawTarget L).length=257 := by
    simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,hw.1]
  have sourceLen : (GuardCompression.source L).length=257 := by
    simp [GuardCompression.source,BalancedCleanup.Layout.y,hw.2.1]
  have actual : run (rawAddMode constant retired L) m s=out := by
    have programShape : rawAddMode constant retired L=S++H++S := by
      cases constant <;> simp only [rawAddMode,Q6LifetimeResearch.rawAdd,P1Life.rawAdd,
        carryClear,carryMajor,carryErase,carrySum,carryStep,Bool.false_eq_true,if_true,if_false,
        Q6LifetimeResearch.move,
        BalancedCleanup.Layout.low,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero,
        S,H,clear,body,a,c,x,tail,cs,List.append_assoc] <;> rfl
    rw [programShape,List.append_assoc,run_append,run_take,(signComplement_counts L.sign L.y).2,
      List.drop_zero,run_append,run_take]
  rw [actual]
  refine ⟨third.1.trans (second.1.trans first.1),?_,outside⟩
  rw [targetOut,second.2.1,targetIn,sourceIn,targetLen,sourceLen]
  simp only [carryValue,keep L.sign (by simp)]


end ECDSAAdd.Entrant.DirectPass
end

namespace ECDSAAdd.Entrant.DirectPass
end ECDSAAdd.Entrant.DirectPass
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


/-- Full-state contract for the exact lifetime comparator in either mode. -/
theorem compare_correct_order (exchange erase : Bool) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (s : State) (m : List Bool)
    (one0 : s.basis L.one=false) (lower0 : s.basis L.lower=false)
    (clean : CleanExcept (L.carry.take 254) retired s.basis)
    (ready : s.basis L.parity=compareInput erase
      (decide (regValue (if exchange then L.r else L.y) s.basis<regValue (if exchange then L.y else L.r) s.basis))) :
    (run ((if exchange then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)) m s).phase=s.phase ∧
    (∀q,q≠L.parity → (run ((if exchange then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)) m s).basis q=s.basis q) ∧
    (run ((if exchange then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)) m s).basis L.parity=
      compareOutput erase (decide (regValue (if exchange then L.r else L.y) s.basis<regValue (if exchange then L.y else L.r) s.basis)) := by
  let A := if exchange then L.r else L.y
  let B := if exchange then L.y else L.r
  let cs := (Q6Structural.q6Carry L).take 255
  have shape : cs=L.carry.take 254++[L.lower] := active_carry_shape L hw
  have clen : cs.length=255 := by simp [shape,List.length_take,hw.2.2]
  have widths := BalancedCleanup.widths L.toLayout hw
  have alen : A.length=256 := by cases exchange <;> simp [A,widths.2.1,widths.2.2.1]
  have blen : B.length=256 := by cases exchange <;> simp [B,widths.2.1,widths.2.2.1]
  have split (xs : List Wire) (nonempty : 0<xs.length) : xs=xs.getD 0 0::xs.drop 1 := by
    cases xs with
    | nil => simp at nonempty
    | cons a as => rfl
  have xsplit := split A (by rw [alen];omega)
  have ysplit := split B (by rw [blen];omega)
  have csplit := split cs (by rw [clen];omega)
  have member' : retired∈cs.drop 1 := by
    rw [shape,List.drop_append]
    exact List.mem_append_left _ member
  have nd : (L.parity::L.one::(A++B++cs)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have lim := (List.take_sublist 254 L.carry).count_le q
    rw [shape]
    cases exchange <;> simp only [A,B,Bool.false_eq_true,if_false,if_true,
      BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h ⊢ <;> omega
  have clean' : CleanExcept cs retired s.basis := by
    intro q hq qr
    rw [shape,List.mem_append,List.mem_singleton] at hq
    rcases hq with hq|rfl
    · exact clean q hq qr
    · exact lower0
  have nd' : (L.parity::L.one::((A.getD 0 0::A.drop 1)++
      (B.getD 0 0::B.drop 1)++cs.getD 0 0::cs.drop 1)).Nodup := by
    simpa only [←xsplit,←ysplit,←csplit] using nd
  have h := compare_window erase (A.drop 1) (B.drop 1) (cs.drop 1)
    (A.getD 0 0) (B.getD 0 0) L.one (cs.getD 0 0) L.parity retired nd'
    (by simp [List.length_drop,alen,blen])
    (by simp [List.length_drop,blen,clen]) member' s m one0
    (by simpa only [←csplit] using clean')
    (by simpa only [←xsplit,←ysplit] using ready)
  have wholeR := split L.r (by rw [widths.2.1];omega)
  have wholeY := split L.y (by rw [widths.2.2.1];omega)
  cases exchange
  all_goals
    dsimp only [A,B] at xsplit ysplit h
    simpa only [P1Life.compare,Q6LifetimeResearch.compare,Q6LifetimeResearch.move,
      Bool.false_eq_true,if_false,if_true,←wholeR,←wholeY,
      List.cons_append,List.singleton_append,List.nil_append,List.append_assoc,cs] using h
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


def compareInsert (oddMode : Bool) (L : BalancedCleanup.Layout) : Program :=
  if oddMode then [.X L.r0,.CX L.lower L.r0]
  else [.X L.r0,.CX L.sign L.r0,.CX L.lower L.r0]


def comparePrepareMode (oddMode : Bool) (L : BalancedCleanup.Layout) : Program :=
  rotateLeft L.r++compareInsert oddMode L++signComplement L.sign L.y++
    signComplement L.lower L.y++[.X L.rmsb,.X L.ymsb]


def compareInsertValue (oddMode B N : Bool) : Bool := if oddMode then !N else !(B ^^ N)

def compareLeftValue (oddMode B N : Bool) (u : Int) : Int :=
  2*u+((compareInsertValue oddMode B N).toNat : Int)

def compareViewedValue (B N : Bool) (Y : Int) : Int := if B ^^ N then -Y-1 else Y


theorem prepare_compare_value_mode (oddMode : Bool) (L : BalancedCleanup.Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) (u Y : Int) (B N : Bool)
    (hu : -((2^254 : Nat) : Int)≤u ∧ u<((2^254 : Nat) : Int))
    (hy : -((2^255 : Nat) : Int)≤Y ∧ Y<((2^255 : Nat) : Int)) (s : State) (m : List Bool)
    (hR : regValue L.r s.basis=encodeWord 255 u) (hY : regValue L.y s.basis=encodeWord 256 Y)
    (hS : s.basis L.sign=B) (hL : s.basis L.lower=N) :
    let t := run (comparePrepareMode oddMode L) m s
    (regValue L.r t.basis : Int)=compareLeftValue oddMode B N u+((2^255 : Nat) : Int) ∧
    (regValue L.y t.basis : Int)=compareViewedValue B N Y+((2^255 : Nat) : Int) ∧
    ∀q,q∉L.r → q∉L.y → t.basis q=s.basis q := by
  let U := encodeWord 255 (u)
  let v1 := run (rotateLeft L.r) m s
  let ins := compareInsert oddMode L
  let v2 := run ins m v1
  let v3 := run (signComplement L.sign L.y) m v2
  let v4 := run (signComplement L.lower L.y) m v3
  let v5 := run [.X L.rmsb] m v4
  let v6 := run [.X L.ymsb] m v5
  have w := BalancedCleanup.widths L hw
  have d := List.nodup_append'.mp (L.dataND hn)
  have dr := d.1
  have dy := (List.nodup_append'.mp d.2.1).1
  have dis := d.2.2
  have away (q : Wire) (hq : q∈[L.sign,L.lower]) : q∉L.r ∧ q∉L.y := by
    have a := L.flagAway hn q (by simp only [List.mem_cons] at hq ⊢; itauto)
    exact ⟨fun h => a (by simp [h]),fun h => a (by simp [h])⟩
  have r0R : L.r0∈L.r := by simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low]
  have rmR : L.rmsb∈L.r := by simp [BalancedCleanup.Layout.r]
  have ymY : L.ymsb∈L.y := by simp [BalancedCleanup.Layout.y]
  have r0Y : L.r0∉L.y := fun h => List.disjoint_left.mp dis r0R (by simp [h])
  have rmY : L.rmsb∉L.y := fun h => List.disjoint_left.mp dis rmR (by simp [h])
  have ymR : L.ymsb∉L.r := fun h => List.disjoint_left.mp dis h (by simp [ymY])
  have sr : L.sign≠L.r0 := fun e => (away _ (by simp)).1 (e ▸ r0R)
  have lr : L.lower≠L.r0 := fun e => (away _ (by simp)).1 (e ▸ r0R)
  have rot0 := rotateLeft_spec L.r dr U (by have hu := encodeWord_bound 255 (u); rw [w.2.1]; norm_num at ⊢; omega) s m hR
  have rot := rot0.2
  have rotfr := (rotate_frame L.r s m).2.2.2
  have S1 : v1.basis L.sign=B := (rotfr _ (away _ (by simp)).1).trans hS
  have L1 : v1.basis L.lower=N := (rotfr _ (away _ (by simp)).1).trans hL
  have low0 : v1.basis L.r0=false := by
    change regValue (L.r0::(L.rtail++[L.rmsb])) v1.basis=2*U at rot
    change (if v1.basis L.r0 then 1 else 0)+2*regValue (L.rtail++[L.rmsb]) v1.basis=2*U at rot
    cases e : v1.basis L.r0
    · rfl
    · simp [e] at rot
      omega
  have tail1 : regValue (L.rtail++[L.rmsb]) v1.basis=U := by
    change (if v1.basis L.r0 then 1 else 0)+2*regValue (L.rtail++[L.rmsb]) v1.basis=2*U at rot
    rw [low0] at rot; simp only [Bool.false_eq_true,if_false,zero_add] at rot; omega
  have I2 : v2.basis L.r0=compareInsertValue oddMode B N := by
    cases oddMode <;> cases b : B <;> cases l : N <;>
      simp [v2,ins,compareInsert,compareInsertValue,run,writeBit,sr,lr,S1,L1,low0,b,l]
  have out2 (q : Wire) (hq : q≠L.r0) : v2.basis q=v1.basis q := by cases oddMode <;> simp [v2,ins,compareInsert,run,writeBit,hq]
  have S2 : v2.basis L.sign=B := (out2 _ sr).trans S1
  have L2 : v2.basis L.lower=N := (out2 _ lr).trans L1
  have tailAway : L.r0∉L.rtail++[L.rmsb] := (List.nodup_cons.mp dr).1
  have R2 : regValue L.r v2.basis=encodeWord 256 (compareLeftValue oddMode B N u) := by
    change (if v2.basis L.r0 then 1 else 0)+2*regValue (L.rtail++[L.rmsb]) v2.basis=_
    rw [regValue_congr _ _ _ (fun q hq => out2 q (fun e => tailAway (e ▸ hq))),tail1,I2]
    rw [compareLeftValue,BalancedCleanup.doubled_encoded]
    cases e : compareInsertValue oddMode B N <;> simp [U,e,Bool.toNat,Nat.add_comm]
  have Y2 : regValue L.y v2.basis=encodeWord 256 Y := by
    exact (regValue_congr _ _ _ (fun q hq => (out2 q (fun e => r0Y (e ▸ hq))).trans
      (rotfr q (fun hrq => List.disjoint_left.mp dis hrq (by simp [hq]))))).trans hY
  have cS := signComplement_correct L.sign L.y dy (away _ (by simp)).2 v2 m
  have cL := signComplement_correct L.lower L.y dy (away _ (by simp)).2 v3 m
  have L3 : v3.basis L.lower=N := (cS.2.1 _ (away _ (by simp)).2).trans L2
  have R4 : regValue L.r v4.basis=encodeWord 256 (compareLeftValue oddMode B N u) := by
    exact (regValue_congr _ _ _ (fun q hq => (cL.2.1 q
      (fun hyq => List.disjoint_left.mp dis hq (by simp [hyq]))).trans (cS.2.1 q
      (fun hyq => List.disjoint_left.mp dis hq (by simp [hyq]))))).trans R2
  have Y4 : regValue L.y v4.basis=encodeWord 256 (compareViewedValue B N Y) := by
    rw [cL.2.2,cS.2.2,L3,S2,Y2,w.2.2.1]
    have hb := encodeWord_bound 256 Y
    have comp := BalancedCleanup.complement_encoded Y
    cases B <;> cases l : N <;> simp [compareViewedValue,l] <;> omega
  have leftRange : -((2^255 : Nat) : Int)≤compareLeftValue oddMode B N u ∧
      compareLeftValue oddMode B N u<((2^255 : Nat) : Int) := by
    cases e : compareInsertValue oddMode B N <;> simp [compareLeftValue,e] <;>
      norm_num only [Nat.reducePow] at hu ⊢ <;> omega
  have sourceRange : -((2^255 : Nat) : Int)≤compareViewedValue B N Y ∧
      compareViewedValue B N Y<((2^255 : Nat) : Int) := by
    cases B <;> cases N <;> simp [compareViewedValue] <;> omega
  have decoded := And.intro
    (decode_encodeWord 256 (by decide) _ leftRange)
    (decode_encodeWord 256 (by decide) _ sourceRange)
  have bvR := BalancedCleanup.bias_value L.low L.rmsb dr v4 m
  have bvY := BalancedCleanup.bias_value L.ylow L.ymsb dy v5 m
  have Y5 : regValue L.y v5.basis=regValue L.y v4.basis :=
    regValue_congr _ _ _ (fun q hq => by simp [v5,run,writeBit,show q≠L.rmsb from fun e => rmY (e ▸ hq)])
  have R6 : regValue L.r v6.basis=regValue L.r v5.basis :=
    regValue_congr _ _ _ (fun q hq => by simp [v6,run,writeBit,show q≠L.ymsb from fun e => ymR (e ▸ hq)])
  rw [w.1] at bvR
  change (regValue L.r v5.basis : Int)=signedDecode 256 (regValue L.r v4.basis)+((2^255 : Nat) : Int) at bvR
  rw [R4,decoded.1] at bvR
  rw [hw.2.1] at bvY
  change (regValue L.y v6.basis : Int)=signedDecode 256 (regValue L.y v5.basis)+((2^255 : Nat) : Int) at bvY
  rw [Y5,Y4,decoded.2] at bvY
  have emptyRot (t : State) : run (rotateLeft L.r) (m.take 0) t=run (rotateLeft L.r) m t := by
    simpa only [(rotate_counts L.r).2.2.2] using run_take (rotateLeft L.r) m t
  have emptyS (t : State) : run (signComplement L.sign L.y) (m.take 0) t=run (signComplement L.sign L.y) m t := by
    simpa only [(signComplement_counts L.sign L.y).2] using run_take (signComplement L.sign L.y) m t
  have emptyL (t : State) : run (signComplement L.lower L.y) (m.take 0) t=run (signComplement L.lower L.y) m t := by
    simpa only [(signComplement_counts L.lower L.y).2] using run_take (signComplement L.lower L.y) m t
  have execute : run (comparePrepareMode oddMode L) m s=v6 := by
    cases oddMode <;> simp only [comparePrepareMode,compareInsert,Bool.false_eq_true,if_false,if_true,List.append_assoc,run_append,
      (rotate_counts L.r).2.2.2,(signComplement_counts L.sign L.y).2,
      (signComplement_counts L.lower L.y).2,measurementCount,List.drop_zero,emptyRot,emptyS,emptyL]
    all_goals rfl
  rw [execute]
  refine ⟨by rw [R6]; exact bvR,bvY,?_⟩
  intro q qr qy
  have nr : q≠L.r0 := fun e => qr (e ▸ r0R)
  have nm : q≠L.rmsb := fun e => qr (e ▸ rmR)
  have ny : q≠L.ymsb := fun e => qy (e ▸ ymY)
  have v56 : v6.basis q=v4.basis q := by simp [v6,v5,run,writeBit,nm,ny]
  exact v56.trans ((cL.2.1 q qy).trans ((cS.2.1 q qy).trans ((out2 q nr).trans (rotfr q qr))))


theorem prepare_compare_low_mode (oddMode : Bool) (L : BalancedCleanup.Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) (u Y : Int) (B N : Bool)
    (hu : -((2^254 : Nat) : Int)≤u ∧ u<((2^254 : Nat) : Int))
    (hy : -((2^255 : Nat) : Int)≤Y ∧ Y<((2^255 : Nat) : Int)) (s : State) (m : List Bool)
    (hR : regValue L.r s.basis=encodeWord 255 u) (hY : regValue L.y s.basis=encodeWord 256 Y)
    (hS : s.basis L.sign=B) (hL : s.basis L.lower=N) :
    (run (comparePrepareMode oddMode L) m s).basis L.r0=compareInsertValue oddMode B N := by
  have h := (prepare_compare_value_mode oddMode L hw hn u Y B N hu hy s m hR hY hS hL).1
  change (((if (run (comparePrepareMode oddMode L) m s).basis L.r0 then 1 else 0)+
    2*regValue (L.rtail++[L.rmsb]) (run (comparePrepareMode oddMode L) m s).basis : Nat) : Int)=_ at h
  cases e : compareInsertValue oddMode B N <;>
    cases bit : (run (comparePrepareMode oddMode L) m s).basis L.r0
  all_goals simp only [compareLeftValue,e,bit,Bool.toNat_false,Bool.toNat_true,
    Bool.false_eq_true,if_false,if_true,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  all_goals norm_num only [Nat.reducePow] at h
  all_goals first | rfl | omega

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


def compareExposeMode (oddMode : Bool) (L : Layout) : Program :=
  if oddMode then P1Life.exposure L else Q6StructuralCell.exposure L


def comparisonPredicate (oddMode B N : Bool) (u Y : Int) : Bool :=
  if oddMode then decide (compareLeftValue oddMode B N u<compareViewedValue B N Y)
  else decide (compareViewedValue B N Y<compareLeftValue oddMode B N u)


theorem prepare_compare_proper_mode (oddMode : Bool) (L : BalancedCleanup.Layout) (hn : L.wires.Nodup) :
    ProperProgram (comparePrepareMode oddMode L) := by
  have ndR := (List.nodup_append'.mp (L.dataND hn)).1
  have sY : L.sign∉L.y := fun h => L.flagAway hn L.sign (by simp) (by simp [h])
  have lY : L.lower∉L.y := fun h => L.flagAway hn L.lower (by simp) (by simp [h])
  have sR : L.sign∉L.r := fun h => L.flagAway hn L.sign (by simp) (by simp [h])
  have lR : L.lower∉L.r := fun h => L.flagAway hn L.lower (by simp) (by simp [h])
  have sr : L.sign≠L.r0 := fun e => sR (by simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,e])
  have lr : L.lower≠L.r0 := fun e => lR (by simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,e])
  simp only [comparePrepareMode,properProgram_append]
  refine ⟨⟨⟨⟨BalancedCleanup.rotateLeft_proper _ ndR,?_⟩,BalancedCleanup.complement_proper _ _ sY⟩,
    BalancedCleanup.complement_proper _ _ lY⟩,by simp [ProperProgram,ProperGate]⟩
  cases oddMode <;> simp [compareInsert,ProperProgram,ProperGate,sr,lr]


theorem prepare_compare_parity_free (oddMode : Bool) (L : BalancedCleanup.Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) : L.parity∉wires (comparePrepareMode oddMode L) := by
  have old := (BalancedCleanup.clifford_parity_away L hw hn).2
  intro bad
  apply old
  have subset : wires (comparePrepareMode oddMode L)⊆wires (BalancedCleanup.prepareCompare L) := by
    intro q hq
    cases oddMode <;>
      simp only [comparePrepareMode,compareInsert,BalancedCleanup.prepareCompare,Bool.false_eq_true,
        if_false,if_true,wires_append,Finset.mem_union,wires,Instr.wires,List.foldr_cons,List.foldr_nil,
        Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,or_false] at hq ⊢ <;> itauto
  exact subset bad


theorem expose_correct_mode (oddMode : Bool) (L : Layout) (sl : L.sign≠L.lower) (rl : L.r0≠L.lower)
    (s : State) (m : List Bool) (B N : Bool) (sign : s.basis L.sign=B) (lower : s.basis L.lower=N)
    (ready : s.basis L.r0=compareInsertValue oddMode B N) :
    (run (compareExposeMode oddMode L) m s).phase=s.phase ∧
    (run (compareExposeMode oddMode L) m s).basis L.lower=false ∧
    ∀q,q≠L.lower → (run (compareExposeMode oddMode L) m s).basis q=s.basis q := by
  cases oddMode
  · apply Q6LowerExposure.expose_correct L.sign L.lower L.r0 sl rl s m
    simpa [compareInsertValue,sign,lower] using ready
  · refine ⟨rfl,?_,?_⟩
    · cases B <;> cases N <;>
        simp_all [compareExposeMode,P1Life.exposure,compareInsertValue,run,writeBit]
    · intro q hq
      simp [compareExposeMode,P1Life.exposure,run,writeBit,hq]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


theorem zero_records (p : Program) (zero : measurementCount p=0)
    (s : State) (m : List Bool) : run p m s=run p [] s := by
  rw [←run_take p m s,zero,List.take_zero]


/-- Prepare the signed interval view, expose lower as a clean carry, run
the exact comparator, and undo both views. The only changed bit is parity. -/
theorem comparison_sandwich_mode (oddMode erase : Bool) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1)
    (U Y : Int) (B N : Bool)
    (hu : -((2^254 : Nat) : Int)≤U ∧ U<((2^254 : Nat) : Int))
    (hy : -((2^255 : Nat) : Int)≤Y ∧ Y<((2^255 : Nat) : Int))
    (s : State) (m : List Bool) (rv : regValue L.r s.basis=encodeWord 255 U)
    (yv : regValue L.y s.basis=encodeWord 256 Y) (sign : s.basis L.sign=B) (lower : s.basis L.lower=N)
    (one : s.basis L.one=false) (clean : CleanExcept (L.carry.take 254) retired s.basis)
    (ready : s.basis L.parity=compareInput erase (comparisonPredicate oddMode B N U Y)) :
    let front := comparePrepareMode oddMode L.toLayout++compareExposeMode oddMode L
    let cell := front++(if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)++front.reverse
    BalancedCleanup.Except L.parity (run cell m s) s ∧
    (run cell m s).basis L.parity=compareOutput erase (comparisonPredicate oddMode B N U Y) := by
  have n0 : L.toLayout.wires.Nodup := (List.nodup_append'.mp hn).2.1
  have nd : [L.sign,L.lower,L.r0,L.parity].Nodup := by
    apply List.nodup_iff_count.mpr
    intro x
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) x
    simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,
      List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  have flagsAway (x : Wire) (hx : x∈[L.parity,L.lower,L.one]++L.carry) :
      x∉L.r ∧ x∉L.y := by
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) x
    have pos := List.count_pos_iff.mpr hx
    simp only [List.count_cons,List.count_append,List.count_nil] at pos
    constructor <;> intro bad
    all_goals
      have p := List.count_pos_iff.mpr bad
      simp only [List.count_cons,List.count_append] at h
      omega
  have lowerAway (x : Wire) (hx : x∈[L.parity,L.one]++L.carry) : x≠L.lower := by
    intro e
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) x
    have p := List.count_pos_iff.mpr hx
    subst x
    simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h p
    omega
  let prep := comparePrepareMode oddMode L.toLayout
  let expose := compareExposeMode oddMode L
  let front := prep++expose
  have prepProper := prepare_compare_proper_mode oddMode L.toLayout n0
  have exposeProper : ProperProgram expose := by
    cases oddMode <;>
      simp [expose,compareExposeMode,P1Life.exposure,Q6StructuralCell.exposure,Q6LowerExposure.expose,
        ProperProgram,ProperGate,ne_comm,ne] <;> exact Ne.symm ne.2.1.1
  have proper : ProperProgram front := (properProgram_append _ _).mpr ⟨prepProper,exposeProper⟩
  have zero : measurementCount front=0 := properProgram_measurementCount front proper
  have prep0 : measurementCount prep=0 := properProgram_measurementCount prep prepProper
  have expose0 : measurementCount expose=0 := by cases oddMode <;> rfl
  have free : L.parity∉wires front := by
    have p := prepare_compare_parity_free oddMode L.toLayout hw n0
    simp only [front,wires_append,Finset.mem_union,not_or]
    refine ⟨p,?_⟩
    cases oddMode <;>
      simp [expose,compareExposeMode,P1Life.exposure,Q6StructuralCell.exposure,Q6LowerExposure.expose,
        wires,Instr.wires,ne_comm,ne] <;> exact Ne.symm ne.2.1.2
  let u := run prep [] s
  let v := run expose [] u
  have fv : run front [] s=v := by
    rw [run_append,run_take,prep0,List.drop_zero]
  have values := prepare_compare_value_mode oddMode L.toLayout hw n0 U Y B N hu hy s [] rv yv sign lower
  have relation := prepare_compare_low_mode oddMode L.toLayout hw n0 U Y B N hu hy s [] rv yv sign lower
  have signFree := L.toLayout.flagAway n0 L.sign (by simp)
  have usign : u.basis L.sign=B := (values.2.2 L.sign
    (fun bad => signFree (by simp [bad])) (fun bad => signFree (by simp [bad]))).trans sign
  have ulower : u.basis L.lower=N := (values.2.2 L.lower
    (flagsAway _ (by simp)).1 (flagsAway _ (by simp)).2).trans lower
  have exposeValue := expose_correct_mode oddMode L ne.1.1 (Ne.symm ne.2.1.1) u [] B N usign ulower relation
  have vkeep (x : Wire) (hx : x≠L.lower) : v.basis x=u.basis x := exposeValue.2.2 x hx
  have pkeep (x : Wire) (hx : x∈[L.parity,L.lower,L.one]++L.carry) : u.basis x=s.basis x :=
    values.2.2 x (flagsAway x hx).1 (flagsAway x hx).2
  have noLowerData (x : Wire) (hx : x∈L.r++L.y) : x≠L.lower := by
    intro e
    have a := flagsAway L.lower (by simp)
    rcases List.mem_append.mp hx with h|h
    · exact a.1 (e ▸ h)
    · exact a.2 (e ▸ h)
  have vr : (regValue L.r v.basis : Int)=compareLeftValue oddMode B N U+((2^255 : Nat) : Int) := by
    rw [regValue_congr L.r v.basis u.basis
      (fun x hx => vkeep x (noLowerData x (by simp [hx])))]
    exact values.1
  have vy : (regValue L.y v.basis : Int)=compareViewedValue B N Y+((2^255 : Nat) : Int) := by
    rw [regValue_congr L.y v.basis u.basis
      (fun x hx => vkeep x (noLowerData x (by simp [hx])))]
    exact values.2.1
  have pred : decide (regValue (if oddMode then L.r else L.y) v.basis<
      regValue (if oddMode then L.y else L.r) v.basis)=comparisonPredicate oddMode B N U Y := by
    cases oddMode <;> simp only [comparisonPredicate,Bool.false_eq_true,if_false,if_true] <;>
      apply decide_eq_decide.mpr <;> omega
  have cmp := compare_correct_order oddMode erase retired L hw hn member v m
    ((vkeep L.one (lowerAway _ (by simp))).trans ((pkeep _ (by simp)).trans one)) exposeValue.2.1
    (by
      intro x hx xr
      have hc := List.mem_of_mem_take hx
      rw [vkeep x (lowerAway _ (by simp [hc])),pkeep x (by simp [hc])]
      exact clean x hx xr)
    (by rw [pred,vkeep L.parity (lowerAway _ (by simp)),pkeep L.parity (by simp)];exact ready)
  let t := run ((if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)) m v
  have back (r : List Bool) := BalancedCleanup.inverse_except front proper L.parity free s t [] r
    (by rw [fv];exact ⟨cmp.1,cmp.2.1⟩)
  have execute : run (front++(if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)++front.reverse) m s=
      run front.reverse (m.drop (measurementCount ((if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)))) t := by
    rw [run_append,run_take,run_append,run_take,measurementCount_append,zero,Nat.zero_add,
      List.drop_zero,zero_records front zero,fv]
  change BalancedCleanup.Except L.parity
    (run (front++(if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)++front.reverse) m s) s ∧ _
  rw [execute]
  refine ⟨back (m.drop (measurementCount ((if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)))),?_⟩
  exact (run_preserves_outside front.reverse
    (m.drop (measurementCount ((if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)))) t L.parity
    (by rw [wires_reverse];exact free)).trans
      (cmp.2.2.trans (congrArg (compareOutput erase) pred))


end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


/-- The biased fold has already paid for normalization; prepareSign and
one high-low-word X expose the standard normalized comparison boundary. -/
theorem fold_view_values (E : HalfEncoding) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) (origin : BasisState) (T R Y : Int) (V : Nat)
    (bound : E.normalized R<2^255)
    (prepareValue : ∀(s : State)(m : List Bool),regValue L.r s.basis=E.folded R → s.basis L.lower=false →
      let u := run (BalancedCleanup.prepareSign L.toLayout) m s
      u.phase=s.phase ∧ regValue L.r u.basis=V ∧ u.basis L.lower=E.negative R ∧
      ∀q,q∉L.r → q≠L.lower → u.basis q=s.basis q)
    (flipValue : ∀(s : State)(m : List Bool),regValue L.r s.basis=V →
      regValue L.r (run (BiasedCircuit.flipBias L) m s).basis=E.normalized R) :
    Triple (AfterFold E L retired origin T R Y)
      (BalancedCleanup.prepareSign L.toLayout++BiasedCircuit.flipBias L)
      (InverseComparison E L retired origin T R Y) := by
  have width := BalancedCleanup.widths L.toLayout hw
  have dataND := List.nodup_append'.mp
    (L.toLayout.dataND (List.nodup_append'.mp hn).2.1)
  have away (x : Wire) (hx : x∈[L.parity,L.one,L.lower]++L.y++L.carry) : x∉L.r := by
    intro bad
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) x
    have p := List.count_pos_iff.mpr hx
    have r := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil] at h p
    omega
  have lowerAway (x : Wire) (hx : x∈[L.parity,L.one]++L.y++L.carry) : x≠L.lower := by
    intro e
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) x
    have p := List.count_pos_iff.mpr hx
    subst x
    simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h p
    omega
  have flipIn : L.rtail.getD 253 0∈L.r := by
    have bound : 253<L.rtail.length := by rw [hw.1];omega
    rw [List.getD_eq_getElem _ _ bound]
    simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.getElem_mem]
  intro s m hs
  rcases hs with ⟨value,ys,flags,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  let u := run (BalancedCleanup.prepareSign L.toLayout) [] s
  let v := run (BiasedCircuit.flipBias L) [] u
  have prep := prepareValue s [] value lower
  have fv := flipValue u [] prep.2.1
  have fk (x : Wire) (hx : x∉L.r) : v.basis x=u.basis x := by
    simp only [v,BiasedCircuit.flipBias,run,writeBit,
      Function.update_of_ne (show x≠L.rtail.getD 253 0 from fun e => hx (e ▸ flipIn))]
  have keep (x : Wire) (hx : x∈[L.parity,L.one]++L.y++L.carry) : v.basis x=s.basis x :=
    (fk x (away x (by simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢;itauto))).trans
      (prep.2.2.2 x (away x (by simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx ⊢;itauto))
        (lowerAway x hx))
  have top0 : v.basis L.rmsb=false := by
    have h := regValue_highBit L.low L.rmsb v.basis
    change v.basis L.rmsb=true ↔ 2^L.low.length≤regValue L.r v.basis at h
    rw [width.1,fv] at h
    have fit := bound
    cases e : v.basis L.rmsb <;> simp_all <;> omega
  have low : regValue L.low v.basis=E.normalized R := by
    have h := fv
    change regValue (L.low++[L.rmsb]) v.basis=_ at h
    rw [regValue_append] at h
    simpa [regValue,top0] using h
  have prep0 := properProgram_measurementCount _
    (BalancedCleanup.prepareSign_proper L.toLayout (List.nodup_append'.mp hn).2.1)
  have last (r : List Bool) : run (BiasedCircuit.flipBias L) r u=v := rfl
  rw [run_append,run_take,prep0,List.drop_zero,zero_records _ prep0,last]
  refine ⟨prep.1,low,top0,?_,?_,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun x hx => keep x (by simp [hx]))).trans ys
  · exact ⟨(keep _ (by simp)).trans parity,(fk _ (away _ (by simp))).trans prep.2.2.1,
      (keep _ (by simp)).trans one⟩
  · intro x hx xr
    exact (keep x (by simp [List.mem_of_mem_take hx])).trans (clean x hx xr)
  · intro x hx hp hl ho
    exact (fk x hx).trans ((prep.2.2.2 x hx hl).trans (frame x hx hp hl ho))


end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


def LowBoundary (L : Layout) (retired : Wire) (origin : BasisState)
    (v Y : Nat) (P N : Bool) (b : BasisState) : Prop :=
  regValue L.low b=v ∧ b L.rmsb=false ∧ regValue L.y b=Y ∧
  LiveFlags L P N false b ∧ CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


def WordBoundary (L : Layout) (retired : Wire) (origin : BasisState)
    (v Y : Nat) (P : Bool) (b : BasisState) : Prop :=
  regValue L.r b=v ∧ regValue L.y b=Y ∧ LiveFlags L P false false b ∧
  CleanExcept (L.carry.take 254) retired b ∧ HalfOutside L origin b


theorem low_frame_of_word (L : Layout) (hn : L.wires.Nodup) (retired : Wire)
    (origin : BasisState) (v u Y : Nat) (P N : Bool) (program : Program) (s : State) (m : List Bool)
    (input : LowBoundary L retired origin v Y P N s.basis)
    (h : (run program m s).phase=s.phase ∧ WordFrame L.low s.basis u (run program m s).basis) :
    (run program m s).phase=s.phase ∧ LowBoundary L retired origin u Y P N (run program m s).basis := by
  have away (q : Wire) (hq : q∈[L.rmsb,L.one,L.lower,L.parity]++L.y++L.carry) : q∉L.low := by
    intro bad
    have n := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at n a
    omega
  rcases input with ⟨value,host,ys,⟨parity,lower,one⟩,clean,frame⟩
  refine ⟨h.1,h.2.1,?_,?_,?_,?_,?_⟩
  · exact (h.2.2 _ (away _ (by simp))).trans host
  · exact (regValue_congr _ _ _ (fun q hq => h.2.2 q (away q (by simp [hq])))).trans ys
  · exact ⟨(h.2.2 _ (away _ (by simp))).trans parity,
      (h.2.2 _ (away _ (by simp))).trans lower,(h.2.2 _ (away _ (by simp))).trans one⟩
  · intro q hq qr
    exact (h.2.2 q (away q (by simp [List.mem_of_mem_take hq]))).trans (clean q hq qr)
  · intro q hq hp hl ho
    exact (h.2.2 q (fun bad => hq (by simp [BalancedCleanup.Layout.r,bad]))).trans (frame q hq hp hl ho)


theorem encoded_add_nat (n : Nat) (z : Int) (k : Nat) :
    (encodeWord n z+k)%2^n=encodeWord n (z+(k : Int)) := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_emod,Nat.cast_add,encodeWord_cast,Int.add_emod,Int.emod_emod]


theorem encoded_add_encoded (n : Nat) (z k : Int) :
    (encodeWord n z+encodeWord n k)%2^n=encodeWord n (z+k) := by
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_emod,Nat.cast_add,encodeWord_cast,Int.add_emod,Int.emod_emod]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


theorem comparison_boundary_mode (oddMode erase : Bool) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1)
    (origin : BasisState) (U Y : Int) (N : Bool)
    (hu : -((2^254 : Nat) : Int)≤U ∧ U<((2^254 : Nat) : Int))
    (hy : -((2^255 : Nat) : Int)≤Y ∧ Y<((2^255 : Nat) : Int)) :
    let answer := comparisonPredicate oddMode (origin L.sign) N U Y
    Triple (LowBoundary L retired origin (encodeWord 255 U) (encodeWord 256 Y) (compareInput erase answer) N)
      (comparePrepareMode oddMode L.toLayout++compareExposeMode oddMode L++
        (if oddMode then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)++
        (compareExposeMode oddMode L).reverse++(comparePrepareMode oddMode L.toLayout).reverse)
      (LowBoundary L retired origin (encodeWord 255 U) (encodeWord 256 Y) (compareOutput erase answer) N) := by
  dsimp only
  have notParity (x : Wire) (hx : x∈L.r++L.y++[L.lower,L.one]++L.carry) : x≠L.parity := by
    intro e
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) x
    have p := List.count_pos_iff.mpr hx
    subst x
    simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h p
    omega
  have signND : [L.sign,L.parity,L.lower,L.one].Nodup := by
    apply List.nodup_iff_count.mpr
    intro x
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) x
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have sn := (List.nodup_cons.mp signND).1
  have signAway : L.sign∉L.r := fun h => BalancedCircuit.flagAway L hn L.sign (by simp) (by simp [h])
  intro s m hs
  rcases hs with ⟨low,top,ys,flags,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  have value : regValue L.r s.basis=encodeWord 255 U := by
    change regValue (L.low++[L.rmsb]) s.basis=_
    rw [regValue_append,low]
    simp [regValue,top]
  have sign : s.basis L.sign=origin L.sign := frame L.sign signAway
    (fun e => sn (by simp [e])) (fun e => sn (by simp [e])) (fun e => sn (by simp [e]))
  have h := comparison_sandwich_mode oddMode erase retired L hw hn member U Y (origin L.sign) N hu hy
    s m value ys sign lower one clean parity
  simp only [List.reverse_append,List.append_assoc] at h
  simp only [List.append_assoc]
  refine ⟨h.1.1,?_,?_,?_,?_,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun x hx => h.1.2 x (notParity x (by
      simp [BalancedCleanup.Layout.r,hx])))).trans low
  · exact (h.1.2 _ (notParity _ (by simp [BalancedCleanup.Layout.r]))).trans top
  · exact (regValue_congr _ _ _ (fun x hx => h.1.2 x (notParity x (by simp [hx])))).trans ys
  · exact ⟨h.2,(h.1.2 _ (notParity _ (by simp))).trans lower,
      (h.1.2 _ (notParity _ (by simp))).trans one⟩
  · intro x hx xr
    exact (h.1.2 x (notParity x (by simp [List.mem_of_mem_take hx]))).trans (clean x hx xr)
  · intro x hx hp hl ho
    exact (h.1.2 x hp).trans (frame x hx hp hl ho)


end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Two equal high result bits, expressed entirely as a numeric predicate. -/
def Extended (n v : Nat) : Prop := v<2^n ∨ 3*2^n≤v


/-- A ripple step preserves the high-two-bit extension condition. -/
theorem extended_tail (A B C : Bool) (X Y n : Nat)
    (h : Extended (n+1) (((A.toNat+2*X)+(B.toNat+2*Y)+C.toNat)%2^(n+3))) :
    Extended n ((X+Y+(carryBit A B C).toNat)%2^(n+2)) := by
  have sum := sum_value_step A B C X Y (n+2)
  have low : (sumBit A B C).toNat≤1 := by cases sumBit A B C <;> decide
  have pow : n+2+1=n+3 := by omega
  rw [pow] at sum
  unfold Extended at h ⊢
  have step : 2^(n+1)=2*2^n := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [←sum,step] at h
  omega


/-- Direct measured dependent top. This reuses only the generic four-wire
truth table, whose conclusion is an explicit State, not another program. -/
theorem dependent_top (a t z cin : Wire) (nd : [a,t,cin,z].Nodup)
    (s : State) (m : List Bool)
    (extended : Extended 0 ((regValue [a,a] s.basis+regValue [t,z] s.basis+
      (s.basis cin).toNat)%4)) :
    run (Q6LifetimeResearch.dependentTop a t cin z) m s=
      ⟨s.phase,writeBit (writeBit s.basis t (sumBit (s.basis a) (s.basis t) (s.basis cin)))
        z (sumBit (s.basis a) (s.basis t) (s.basis cin))⟩ := by
  have relation : s.basis z=(carryBit (s.basis a) (s.basis t) (s.basis cin) ^^
      s.basis t ^^ s.basis cin) := by
    cases ha : s.basis a <;> cases ht : s.basis t <;> cases hz : s.basis z <;>
      cases hc : s.basis cin <;> simp_all [Extended,regValue,carryBit]
  simpa only [Q6LifetimeResearch.dependentTop,C4Lifetime.dependentTop,
    C4Lifetime.eraseDependentTop,List.cons_append,List.nil_append,sumBit] using
    C4Lifetime.dependentTop_correct a t cin z nd s m relation

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


theorem dependent_cons (x y cs : List Wire) (a t z b d k cin : Wire) :
    Q6LifetimeResearch.addTop ((b::x)++[a,a]) ((d::y)++[t,z]) (k::cs) cin=
      majority b d cin k++Q6LifetimeResearch.addTop (x++[a,a]) (y++[t,z]) cs k++
        eraseCarry b d cin k++[.CX b d,.CX cin d] := by
  have two (xs : List Wire) (u v : Wire) : ∃ a b bs, xs++[u,v]=a::b::bs := by
    cases xs with
    | nil => exact ⟨u,v,[],rfl⟩
    | cons a xs =>
      cases xs with
      | nil => exact ⟨a,u,[v],rfl⟩
      | cons b bs => exact ⟨a,b,bs++[u,v],rfl⟩
  obtain ⟨u,v,us,hx⟩ := two x a a
  obtain ⟨p,q,qs,hy⟩ := two y t z
  simp only [List.cons_append,hx,hy]
  rfl


/-- Numeric sign-extension justifies every measured dependent-top leaf. -/
theorem dependent_prefix_correct (x y cs : List Wire) (a t z cin : Wire)
    (hy : y.length=x.length) (hc : cs.length=x.length)
    (nd : (cin::(x++[a]++y++[t,z]++cs)).Nodup)
    (s : State) (m : List Bool)
    (extended : Extended x.length ((regValue (x++[a,a]) s.basis+
      regValue (y++[t,z]) s.basis+(s.basis cin).toNat)%2^(y++[t,z]).length))
    (clean : ∀ q∈cs,s.basis q=false) :
    (run (Q6LifetimeResearch.addTop (x++[a,a]) (y++[t,z]) cs cin) m s).phase=s.phase ∧
    (∀ q,q∉y++[t,z] →
      (run (Q6LifetimeResearch.addTop (x++[a,a]) (y++[t,z]) cs cin) m s).basis q=s.basis q) ∧
    regValue (y++[t,z]) (run (Q6LifetimeResearch.addTop (x++[a,a]) (y++[t,z]) cs cin) m s).basis=
      (regValue (x++[a,a]) s.basis+regValue (y++[t,z]) s.basis+
        (s.basis cin).toNat)%2^(y++[t,z]).length := by
  induction x generalizing y cs cin s m with
  | nil =>
    have ye : y=[] := List.eq_nil_of_length_eq_zero hy
    have ce : cs=[] := List.eq_nil_of_length_eq_zero hc
    subst y; subst cs
    have four : [a,t,cin,z].Nodup := by
      apply List.nodup_iff_count.mpr
      intro q
      have h := List.nodup_iff_count.mp nd q
      simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
      omega
    have tz : t≠z := by
      have h := List.nodup_iff_count.mp four t
      intro e; subst z
      simp only [List.count_cons,List.count_nil,beq_self_eq_true,if_true] at h
      omega
    simp only [List.nil_append]
    rw [Q6LifetimeResearch.addTop,dependent_top a t z cin four s m (by simpa using extended)]
    refine ⟨rfl,?_,?_⟩
    · intro q hq
      have qt : q≠t := fun e => hq (by simp [e])
      have qz : q≠z := fun e => hq (by simp [e])
      simp [writeBit,qt,qz]
    · cases ha : s.basis a <;> cases ht : s.basis t <;> cases hi : s.basis cin <;>
        cases hz : s.basis z <;>
        simp_all [Extended,regValue,writeBit,sumBit,carryBit,tz,Ne.symm tz]
  | cons b xs ih =>
    cases y with
    | nil => simp at hy
    | cons d ys =>
      cases cs with
      | nil => simp at hc
      | cons k ks =>
        have four : [b,d,cin,k].Nodup := by
          apply List.nodup_iff_count.mpr
          intro q
          have h := List.nodup_iff_count.mp nd q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have tailND : (k::(xs++[a]++ys++[t,z]++ks)).Nodup := by
          apply List.nodup_iff_count.mpr
          intro q
          have h := List.nodup_iff_count.mp nd q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
          omega
        have headAway (q : Wire) (hq : q∈[b,d,cin,k]) : q∉ys++[t,z] := by
          intro bad
          have h := List.nodup_iff_count.mp nd q
          have l := List.count_pos_iff.mpr hq
          have r := List.count_pos_iff.mpr bad
          simp only [List.count_cons,List.count_append,List.count_nil] at h l r
          omega
        have kAway (q : Wire) (hq : q∈xs++[a]++ys++[t,z]++ks) : q≠k := by
          intro e
          have h := List.nodup_iff_count.mp nd k
          have r := List.count_pos_iff.mpr (e ▸ hq)
          simp only [List.count_cons,List.count_append,List.count_nil,
            beq_self_eq_true,if_true] at h r
          omega
        have n4 := four
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
          not_or,not_false_eq_true,and_true] at n4
        obtain ⟨⟨bd,bi,bk⟩,⟨di,dk⟩,ik⟩ := n4
        let A := s.basis b
        let B := s.basis d
        let C := s.basis cin
        let K := carryBit A B C
        let u : State := ⟨s.phase,writeBit s.basis k K⟩
        have keep (q : Wire) (hq : q≠k) : u.basis q=s.basis q := by
          simp [u,writeBit,hq]
        have first (ms : List Bool) : run (majority b d cin k) ms s=u := by
          rw [majority_correct _ _ _ _ four]
          simp [u,K,A,B,C,clean k (by simp)]
        have sameX : regValue (xs++[a,a]) u.basis=regValue (xs++[a,a]) s.basis := by
          apply regValue_congr
          intro q hq
          apply keep q
          apply kAway q
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hq ⊢
          itauto
        have sameY : regValue (ys++[t,z]) u.basis=regValue (ys++[t,z]) s.basis :=
          regValue_congr _ _ _ (fun q hq => keep q (kAway q (by
            simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢;itauto)))
        have uk0 : u.basis k=K := by simp [u,writeBit]
        have ylen : ys.length=xs.length := by simpa using hy
        have tailExt : Extended xs.length ((regValue (xs++[a,a]) u.basis+
            regValue (ys++[t,z]) u.basis+(u.basis k).toNat)%2^(ys++[t,z]).length) := by
          rw [sameX,sameY,uk0]
          have e := extended_tail A B C (regValue (xs++[a,a]) s.basis)
            (regValue (ys++[t,z]) s.basis) xs.length (by
              simpa only [List.cons_append,regValue,List.foldr_cons,List.length_cons,
                List.length_append,List.length_cons,List.length_nil,Nat.add_zero,ylen,
                Bool.toNat,Bool.cond_eq_ite,A,B,C] using extended)
          simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,ylen,K] using e
        have high := ih ys ks k (by simpa using hy) (by simpa using hc) tailND u m tailExt
          (by intro q hq; rw [keep q (kAway q (by simp [hq]))]; exact clean q (by simp [hq]))
        let v := run (Q6LifetimeResearch.addTop (xs++[a,a]) (ys++[t,z]) ks k) m u
        have va : v.basis b=A := (high.2.1 b (headAway b (by simp))).trans (keep b bk)
        have vb : v.basis d=B := (high.2.1 d (headAway d (by simp))).trans (keep d dk)
        have vi : v.basis cin=C := (high.2.1 cin (headAway cin (by simp))).trans (keep cin ik)
        have vk : v.basis k=K := by
          rw [high.2.1 k (headAway k (by simp))]
          simp [u,writeBit]
        have erase (ms : List Bool) : run (eraseCarry b d cin k) ms v=
            ⟨v.phase,writeBit v.basis k false⟩ := by
          apply eraseCarry_correct b d cin k bk dk ik v _ ms
          rw [va,vb,vi,vk]
        have last (ms : List Bool) :
            run [.CX b d,.CX cin d] ms ⟨v.phase,writeBit v.basis k false⟩=
              ⟨v.phase,writeBit (writeBit v.basis k false) d (sumBit A B C)⟩ := by
          simp only [run]
          apply congrArg (State.mk v.phase)
          funext q
          by_cases eq : q=d
          · subst q
            simp only [writeBit,Function.update_self,Function.update_of_ne (Ne.symm di),
              Function.update_of_ne bk,Function.update_of_ne dk,Function.update_of_ne ik,
              va,vb,vi,sumBit]
            cases A <;> cases B <;> cases C <;> rfl
          · simp [writeBit,Function.update,eq]
        simp only [dependent_cons,List.append_assoc,run_append,run_take,
          show measurementCount (majority b d cin k)=0 from rfl,List.drop_zero]
        rw [first,erase,last]
        refine ⟨high.1,?_,?_⟩
        · intro q hq
          have qd : q≠d := fun e => hq (by simp [e])
          have qt : q∉ys++[t,z] := fun h => hq (by simp [h])
          simp only [writeBit,Function.update_of_ne qd]
          by_cases qk : q=k
          · subst q; simp [writeBit,clean k (by simp)]
          · simp only [writeBit,Function.update_of_ne qk]
            exact (high.2.1 q qt).trans (keep q qk)
        · have tailKeep : regValue (ys++[t,z])
              (writeBit (writeBit v.basis k false) d (sumBit A B C))=
                regValue (ys++[t,z]) v.basis := by
            apply regValue_congr
            intro q hq
            have qd : q≠d := fun e => headAway d (by simp) (e ▸ hq)
            have qk : q≠k := fun e => headAway k (by simp) (e ▸ hq)
            simp [writeBit,qd,qk]
          have xin : regValue (xs++[a,a]) u.basis=regValue (xs++[a,a]) s.basis := by
            apply regValue_congr
            intro q hq
            apply keep q
            apply kAway q
            simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hq ⊢
            itauto
          have yin : regValue (ys++[t,z]) u.basis=regValue (ys++[t,z]) s.basis :=
            regValue_congr _ _ _ (fun q hq => keep q (kAway q (by
              simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
              itauto)))
          have uk : u.basis k=K := by simp [u,writeBit]
          change (if (writeBit (writeBit v.basis k false) d (sumBit A B C)) d
            then 1 else 0)+2*regValue (ys++[t,z])
              (writeBit (writeBit v.basis k false) d (sumBit A B C))=_
          rw [tailKeep,high.2.2,xin,yin,uk]
          simp only [writeBit,Function.update_self]
          have col := sum_value_step A B C (regValue (xs++[a,a]) s.basis)
            (regValue (ys++[t,z]) s.basis) (ys++[t,z]).length
          simpa only [List.cons_append,regValue,List.foldr_cons,Bool.toNat,
            Bool.cond_eq_ite,List.length_cons,A,B,C,K] using col

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Direct loan contract for the dependent-top recursion, retaining arbitrary
history at the retired physical site and restoring every outsider. -/
theorem dependent_loan_correct (x y cs : List Wire) (a t z cin host retired : Wire)
    (hy : y.length=x.length) (hc : cs.length=x.length)
    (nd : (host::cin::(x++[a]++y++[t,z]++cs)).Nodup)
    (member : retired∈cs) (s : State) (m : List Bool)
    (extended : Extended x.length ((regValue (x++[a,a]) s.basis+
      regValue (y++[t,z]) s.basis+(s.basis cin).toNat)%2^(y++[t,z]).length))
    (host0 : s.basis host=false)
    (clean : CleanExcept cs retired s.basis) :
    (run (renameProgram (Equiv.swap retired host)
      (Q6LifetimeResearch.addTop (x++[a,a]) (y++[t,z]) cs cin)) m s).phase=s.phase ∧
    WordFrame (y++[t,z]) s.basis
      ((regValue (x++[a,a]) s.basis+regValue (y++[t,z]) s.basis+
        (s.basis cin).toNat)%2^(y++[t,z]).length)
      (run (renameProgram (Equiv.swap retired host)
        (Q6LifetimeResearch.addTop (x++[a,a]) (y++[t,z]) cs cin)) m s).basis := by
  let f := Equiv.swap retired host
  have hn := List.nodup_cons.mp nd
  have fixed (q : Wire) (hq : q∈cin::(x++[a]++y++[t,z])) : f q=q := by
    have qh : q≠host := fun e => hn.1 (by
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
      subst q; itauto)
    have qr : q≠retired := by
      intro e
      have n := List.nodup_iff_count.mp hn.2 retired
      have p := List.count_pos_iff.mpr (e ▸ hq)
      have c := List.count_pos_iff.mpr member
      simp only [List.count_cons,List.count_append,List.count_nil] at n p
      omega
    exact Equiv.swap_apply_of_ne_of_ne qr qh
  have keep (q : Wire) (hq : q∈cin::(x++[a]++y++[t,z])) :
      (pullState f s).basis q=s.basis q := by
    change s.basis (f q)=_
    rw [fixed q hq]
  have rvx : regValue (x++[a,a]) (pullState f s).basis=regValue (x++[a,a]) s.basis := by
    apply regValue_congr
    intro q hq
    apply keep q
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,or_self] at hq ⊢
    itauto
  have rvy : regValue (y++[t,z]) (pullState f s).basis=regValue (y++[t,z]) s.basis := by
    apply regValue_congr
    intro q hq
    apply keep q
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
    itauto
  have h := dependent_prefix_correct x y cs a t z cin hy hc hn.2 (pullState f s) m
    (by simpa only [rvx,rvy,keep cin (by simp)] using extended) (by
      intro q hq
      change s.basis (f q)=false
      by_cases e : q=retired
      · subst q; simpa only [f,Equiv.swap_apply_left] using host0
      · have qh : q≠host := fun eq => hn.1 (by simp [←eq,hq])
        rw [show f q=q from Equiv.swap_apply_of_ne_of_ne e qh]
        exact clean q hq e)
  apply rename_frame f _ (y++[t,z]) s m _
  · intro q hq
    apply fixed q
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
    itauto
  · refine ⟨h.1,?_,h.2.1⟩
    simpa only [rvx,rvy,keep cin (by simp)] using h.2.2

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Direct subtraction head: complemented r0 is cleared using its retained
parity, loaned, restored, and erased before the low sum is formed. -/
theorem sub_head_withCarry (constant : Bool) (x y cs : List Wire)
    (a b cin k parity ta t z retired : Wire)
    (hy : y.length=x.length) (hc : cs.length=x.length)
    (nd : ([parity,a,cin,b,k]++x++[ta]++y++[t,z]++cs).Nodup)
    (member : retired∈cs) (s : State) (m : List Bool)
    (parityValue : s.basis parity= !s.basis b)
    (extended : Extended (x.length+1) ((regValue (a::(x++[ta,ta])) s.basis+
      regValue (b::(y++[t,z])) s.basis+(carryValue constant cin s.basis).toNat)%2^(b::(y++[t,z])).length)) (first0 : s.basis k=false)
    (clean : CleanExcept cs retired s.basis) :
    let clear : Program := [.X b,.CX parity b]
    let body := renameProgram (Equiv.swap retired b)
      (Q6LifetimeResearch.addTop (x++[ta,ta]) (y++[t,z]) cs k)
    let p := carryMajor constant a b cin k++clear++body++clear.reverse++
      carryErase constant a b cin k++carrySum constant a b cin
    (run p m s).phase=s.phase ∧
    WordFrame (b::(y++[t,z])) s.basis
      ((regValue (a::(x++[ta,ta])) s.basis+regValue (b::(y++[t,z])) s.basis+
        (carryValue constant cin s.basis).toNat)%2^(b::(y++[t,z])).length) (run p m s).basis := by
  let clear : Program := [.X b,.CX parity b]
  let body := renameProgram (Equiv.swap retired b) (Q6LifetimeResearch.addTop (x++[ta,ta]) (y++[t,z]) cs k)
  have n5 : [parity,a,cin,b,k].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have n4 : [a,b,cin,k].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp n5 q
    simp only [List.count_cons,List.count_nil] at h ⊢
    omega
  have n5' := n5
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at n5'
  obtain ⟨⟨pa,pi,pb,pk⟩,⟨ai,ab,ak⟩,⟨ib,ik⟩,bk⟩ := n5'
  have headAway (q : Wire) (hq : q∈[parity,a,cin,b,k]) : q∉y++[t,z] := by
    intro bad
    have h := List.nodup_iff_count.mp nd q
    have l := List.count_pos_iff.mpr hq
    have r := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil] at h l r
    omega
  have tailAway (q : Wire) (hq : q∈x++[ta]++y++[t,z]++cs) : q≠b ∧ q≠k := by
    constructor <;> intro e
    all_goals
      have h := List.nodup_iff_count.mp nd q
      have r := List.count_pos_iff.mpr hq
      simp only [List.count_cons,List.count_append,List.count_nil] at h r
      subst q
      simp only [beq_self_eq_true,if_true] at h
      omega
  have loanND : (b::k::(x++[ta]++y++[t,z]++cs)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp nd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  let A := s.basis a
  let B := s.basis b
  let C := carryValue constant cin s.basis
  let K := carryBit A B C
  let u : State := ⟨s.phase,writeBit s.basis k K⟩
  let w : State := ⟨s.phase,writeBit u.basis b false⟩
  have uk (q : Wire) (hq : q≠k) : u.basis q=s.basis q := by simp [u,writeBit,hq]
  have wk (q : Wire) (qb : q≠b) (qk : q≠k) : w.basis q=s.basis q := by
    simp [w,u,writeBit,qb,qk]
  have first (ms : List Bool) : run (carryMajor constant a b cin k) ms s=u := by
    exact carry_major_run constant a b cin k n4 s ms first0
  have clearRun (ms : List Bool) : run clear ms u=w := by
    simp only [clear,run]
    apply congrArg (State.mk s.phase)
    funext q
    by_cases eq : q=b
    · subst q
      simp only [writeBit,Function.update_self,Function.update_of_ne pb]
      rw [uk parity pk,uk b bk,parityValue]
      cases s.basis b <;> rfl
    · simp [w,writeBit,eq]
  have wclean : CleanExcept cs retired w.basis := by
    intro q hq qr
    have away := tailAway q (by simp [hq])
    rw [wk q away.1 away.2]
    exact clean q hq qr
  have xin0 : regValue (x++[ta,ta]) w.basis=regValue (x++[ta,ta]) s.basis := by
    apply regValue_congr
    intro q hq
    have a := tailAway q (by
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hq ⊢;itauto)
    exact wk q a.1 a.2
  have yin0 : regValue (y++[t,z]) w.basis=regValue (y++[t,z]) s.basis := by
    apply regValue_congr
    intro q hq
    have a := tailAway q (by
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢;itauto)
    exact wk q a.1 a.2
  have wk0 : w.basis k=K := by simp [w,u,writeBit,Ne.symm bk]
  have ext : Extended x.length ((regValue (x++[ta,ta]) w.basis+
      regValue (y++[t,z]) w.basis+(w.basis k).toNat)%2^(y++[t,z]).length) := by
    rw [xin0,yin0,wk0]
    have e := extended_tail A B C (regValue (x++[ta,ta]) s.basis)
      (regValue (y++[t,z]) s.basis) x.length (by
        simpa only [regValue,List.foldr_cons,List.length_cons,List.length_append,
          List.length_nil,Nat.add_zero,hy,Bool.toNat,Bool.cond_eq_ite,A,B,C] using extended)
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,hy,K] using e
  have high := dependent_loan_correct x y cs ta t z k b retired hy hc loanND member w m ext
    (by simp [w,writeBit]) wclean
  let v := run body m w
  have va : v.basis a=A := (high.2.2 a (headAway a (by simp))).trans (wk a ab ak)
  have vi : v.basis cin=s.basis cin := (high.2.2 cin (headAway cin (by simp))).trans (wk cin ib ik)
  have vp : v.basis parity=s.basis parity :=
    (high.2.2 parity (headAway parity (by simp))).trans (wk parity pb pk)
  have vb : v.basis b=false := by
    rw [high.2.2 b (headAway b (by simp))]
    simp [w,writeBit]
  have vk : v.basis k=K := by
    rw [high.2.2 k (headAway k (by simp))]
    simp [w,u,writeBit,Ne.symm bk]
  let v2 : State := ⟨v.phase,writeBit v.basis b B⟩
  have reverseRun (ms : List Bool) : run clear.reverse ms v=v2 := by
    change run [.CX parity b,.X b] ms v=v2
    simp only [run]
    apply congrArg (State.mk v.phase)
    funext q
    by_cases eq : q=b
    · subst q
      simp only [writeBit,Function.update_self,Function.update_of_ne pb,vp,vb]
      rw [parityValue]
      dsimp only [B]
      cases s.basis b <;> rfl
    · simp [v2,writeBit,eq]
  have erase (ms : List Bool) : run (carryErase constant a b cin k) ms v2=
      ⟨v2.phase,writeBit v2.basis k false⟩ := by
    apply carry_erase_run constant a b cin k ak bk ik v2 ms
    simp only [v2,writeBit,Function.update_self,Function.update_of_ne ab,
      Function.update_of_ne ib,Function.update_of_ne (Ne.symm bk),va,vi,vk,K]
    cases constant <;> simp [carryValue,C,ib,vi]
  have last (ms : List Bool) :
      run (carrySum constant a b cin) ms ⟨v2.phase,writeBit v2.basis k false⟩=
        ⟨v.phase,writeBit (writeBit v.basis k false) b (sumBit A B C)⟩ := by
    have nd3 : [a,b,cin].Nodup := by
      have count := List.nodup_iff_count.mp n4
      apply List.nodup_iff_count.mpr
      intro q
      have n := count q
      simp only [List.count_cons,List.count_nil] at n ⊢
      omega
    rw [carry_sum_run constant a b cin nd3]
    apply State.extensionality
    · rfl
    · funext q
      by_cases eq : q=b
      · subst q
        cases constant <;>
          simp [v2,writeBit,carryValue,A,B,C,ab,ak,bk,ib,ik,va,vi]
      · simp [v2,writeBit,Function.update,eq]
  have clear0 : measurementCount clear=0 := rfl
  have rev0 : measurementCount clear.reverse=0 := rfl
  have actual : run (carryMajor constant a b cin k++clear++body++clear.reverse++
      carryErase constant a b cin k++carrySum constant a b cin) m s=
        ⟨v.phase,writeBit (writeBit v.basis k false) b (sumBit A B C)⟩ := by
    simp only [List.append_assoc,run_append,run_take,
      show measurementCount (carryMajor constant a b cin k)=0 from (carry_head_records constant a b cin k parity).1,clear0,rev0,List.drop_zero]
    rw [first,clearRun,reverseRun,erase,last]
  change (run (carryMajor constant a b cin k++clear++body++clear.reverse++
      carryErase constant a b cin k++carrySum constant a b cin) m s).phase=s.phase ∧ _
  rw [actual]
  refine ⟨high.1,?_,?_⟩
  · have targetKeep : regValue (y++[t,z])
        (writeBit (writeBit v.basis k false) b (sumBit A B C))=regValue (y++[t,z]) v.basis := by
      apply regValue_congr
      intro q hq
      have away := tailAway q (by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢; itauto)
      simp [writeBit,away.1,away.2]
    have xin : regValue (x++[ta,ta]) w.basis=regValue (x++[ta,ta]) s.basis := by
      apply regValue_congr
      intro q hq
      have away := tailAway q (by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_self] at hq ⊢; itauto)
      exact wk q away.1 away.2
    have yin : regValue (y++[t,z]) w.basis=regValue (y++[t,z]) s.basis := by
      apply regValue_congr
      intro q hq
      have away := tailAway q (by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢; itauto)
      exact wk q away.1 away.2
    have carryIn : w.basis k=K := by simp [w,u,writeBit,Ne.symm bk]
    change (if (writeBit (writeBit v.basis k false) b (sumBit A B C)) b then 1 else 0)+
      2*regValue (y++[t,z]) (writeBit (writeBit v.basis k false) b (sumBit A B C))=_
    rw [targetKeep,high.2.1,xin,yin,carryIn]
    simp only [writeBit,Function.update_self]
    have col := sum_value_step A B C (regValue (x++[ta,ta]) s.basis)
      (regValue (y++[t,z]) s.basis) (y++[t,z]).length
    simpa only [regValue,List.foldr_cons,Bool.toNat,Bool.cond_eq_ite,List.length_cons,A,B,C,K] using col
  · intro q hq
    have qb : q≠b := fun e => hq (by simp [e])
    have qt : q∉y++[t,z] := fun h => hq (by simp [h])
    simp only [writeBit,Function.update_of_ne qb]
    by_cases qk : q=k
    · subst q; simp [writeBit,first0]
    · simp only [writeBit,Function.update_of_ne qk]
      exact (high.2.2 q qt).trans (wk q qb qk)
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


private theorem sub_split_nonempty (xs : List Wire) (h : xs≠[]) :
    xs=xs.getD 0 0::xs.drop 1 := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons a xs => rfl


def rawSubHeadMode (constant : Bool) (retired : Wire) (L : Layout) : Program :=
  let a := L.ylow.getD 0 0
  let c := ((Q6Structural.q6Carry L).take 255).getD 0 0
  let clear : Program := [.X L.r0,.CX L.parity L.r0]
  carryMajor constant a L.r0 L.sign c++clear++
    Q6LifetimeResearch.move retired L.r0
      (Q6LifetimeResearch.addTop (L.ylow.drop 1++[L.ymsb,L.ymsb])
        (L.rtail++[L.rmsb,L.one]) (((Q6Structural.q6Carry L).take 255).drop 1) c)++
    clear.reverse++carryErase constant a L.r0 L.sign c++carrySum constant a L.r0 L.sign

/-- The emitted inner add used by raw subtraction, after both complements. -/
theorem sub_head_layout_mode (constant : Bool) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (s : State) (m : List Bool)
    (parityValue : s.basis L.parity= !s.basis L.r0)
    (extended : Extended 255 ((regValue (GuardCompression.source L) s.basis+
      regValue (rawTarget L) s.basis+(carryValue constant L.sign s.basis).toNat)%2^257))
    (clean : CleanExcept ((Q6Structural.q6Carry L).take 255) retired s.basis) :
    (run (rawSubHeadMode constant retired L) m s).phase=s.phase ∧
    WordFrame (rawTarget L) s.basis
      ((regValue (GuardCompression.source L) s.basis+regValue (rawTarget L) s.basis+
        (carryValue constant L.sign s.basis).toNat)%2^257)
      (run (rawSubHeadMode constant retired L) m s).basis := by
  let cs := (Q6Structural.q6Carry L).take 255
  let a := L.ylow.getD 0 0
  let c := cs.getD 0 0
  let x := L.ylow.drop 1
  let tail := cs.drop 1
  let clear : Program := [.X L.r0,.CX L.parity L.r0]
  let body := renameProgram (Equiv.swap retired L.r0)
    (Q6LifetimeResearch.addTop (x++[L.ymsb,L.ymsb]) (L.rtail++[L.rmsb,L.one]) tail c)
  let H := carryMajor constant a L.r0 L.sign c++clear++body++clear.reverse++
    carryErase constant a L.r0 L.sign c++carrySum constant a L.r0 L.sign
  have shape : cs=L.carry.take 254++[L.lower] := active_carry_shape L hw
  have clen : cs.length=255 := by rw [shape]; simp [List.length_take,hw.2.2]
  have yl : L.ylow=a::x := sub_split_nonempty _ (by
    intro e; have h := hw.2.1; rw [e] at h; cases h)
  have cl : cs=c::tail := sub_split_nonempty _ (by intro e; rw [e] at clen; cases clen)
  have memberTail : retired∈tail := by
    dsimp only [tail]
    rw [shape,List.drop_append]
    have len : (L.carry.take 254).length=254 := by simp [List.length_take,hw.2.2]
    simp only [len,show 1-254=0 from rfl,List.drop_zero,List.mem_append,List.mem_singleton]
    exact Or.inl member
  have rawND : (L.ylow++[L.ymsb]++L.low++[L.rmsb,L.one]++cs++
      [L.sign,L.parity]).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have lim := (List.take_sublist 254 L.carry).count_le q
    rw [shape]
    simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,BalancedCleanup.Layout.y,
      List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have headND : ([L.parity,a,L.sign,L.r0,c]++x++[L.ymsb]++L.rtail++
      [L.rmsb,L.one]++tail).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp rawND q
    rw [yl,cl] at h
    simp only [BalancedCleanup.Layout.low,List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have cy : L.rtail.length=x.length := by simp [x,hw.1,hw.2.1]
  have ct : tail.length=x.length := by simp [tail,x,clen,hw.2.1]
  have cNe : c≠retired := by
    intro e
    have h := List.nodup_iff_count.mp headND retired
    have r := List.count_pos_iff.mpr memberTail
    simp only [List.count_cons,List.count_append,List.count_nil] at h
    rw [e] at h
    simp only [beq_self_eq_true,if_true] at h
    omega
  have first0 : s.basis c=false := clean c (by change c∈cs;rw [cl];simp) cNe
  have cleanTail : CleanExcept tail retired s.basis := by
    intro q hq qr
    exact clean q (by change q∈cs;rw [cl];simp [hq]) qr
  have targetShape : (L.r0::(L.rtail++[L.rmsb,L.one]))=rawTarget L := by
    simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.append_assoc]
  have sourceShape : (a::(x++[L.ymsb,L.ymsb]))=GuardCompression.source L := by
    simp only [GuardCompression.source,BalancedCleanup.Layout.y,yl,List.cons_append,List.append_assoc,
      List.singleton_append,List.nil_append]
  have ext : Extended (x.length+1) ((regValue (a::(x++[L.ymsb,L.ymsb])) s.basis+
      regValue (L.r0::(L.rtail++[L.rmsb,L.one])) s.basis+(carryValue constant L.sign s.basis).toNat)%
        2^(L.r0::(L.rtail++[L.rmsb,L.one])).length) := by
    rw [sourceShape,targetShape]
    simpa [-Nat.reducePow,x,List.length_drop,hw.2.1,rawTarget,BalancedCleanup.Layout.r,
      BalancedCleanup.Layout.low,hw.1] using extended
  have second := sub_head_withCarry constant x L.rtail tail a L.r0 L.sign c L.parity
    L.ymsb L.rmsb L.one retired cy ct headND memberTail s m parityValue ext first0 cleanTail
  change (run H m s).phase=s.phase ∧ WordFrame _ s.basis _ (run H m s).basis at second
  rw [targetShape,sourceShape] at second
  simpa only [rawSubHeadMode,Q6LifetimeResearch.move,H,clear,body,cs,a,c,x,tail,
    rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,
    List.length_append,List.length_cons,List.length_nil,Nat.add_zero,Nat.reduceAdd,hw.1] using second
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedField


theorem complement_add_inverse (M C X T K : Nat) (pos : 0<M) (fit : X<M)
    (bound : C+K≤M) (sum : (C+X+K)%M=T) :
    (C+(M-1-T)+K)%M=M-1-X := by
  have h := undo_mapped_add M C X K pos fit bound
  rw [sum] at h
  have small := Nat.mod_lt (C+(M-1-T)+K) pos
  omega


theorem extended_complement (n v : Nat) (fit : v<2^(n+2)) (h : Extended n v) :
    Extended n (2^(n+2)-1-v) := by
  have pow : 2^(n+2)=4*2^n := by rw [Nat.pow_add];norm_num;omega
  unfold Extended at h ⊢
  rw [pow] at fit ⊢
  omega


theorem encoded_extended (n : Nat) (z : Int)
    (range : -((2^n : Nat) : Int)≤z ∧ z<((2^n : Nat) : Int)) :
    Extended n (encodeWord (n+2) z) := by
  have pow : 2^(n+2)=4*2^n := by rw [Nat.pow_add];norm_num;omega
  have h := BalancedFold.encode_shift (n+2) z (by
    rw [pow,Nat.cast_mul];simp only [Nat.cast_ofNat];omega)
  rw [pow,Nat.cast_mul] at h
  simp only [Nat.cast_ofNat] at h
  unfold Extended
  by_cases neg : z<0 <;> simp only [neg,if_true,if_false] at h <;> omega

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


def rawSubInnerMode (constant : Bool) (retired : Wire) (L : Layout) : Program :=
  notRegister (rawTarget L)++rawSubHeadMode constant retired L++notRegister (rawTarget L)

/-- Undo a known modular addition. The high-two-bit premise is numeric,
so it is independent of any execution of an older subtraction program. -/
theorem sub_inner_mode (constant : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (s : State) (m : List Bool)
    (parity : s.basis L.parity=s.basis L.r0)
    (clean : CleanExcept ((Q6Structural.q6Carry L).take 255) retired s.basis)
    (v : Nat) (fit : v<2^257) (extended : Extended 255 v)
    (bound : regValue (GuardCompression.source L) s.basis+(carryValue constant L.sign s.basis).toNat≤2^257)
    (sum : (regValue (GuardCompression.source L) s.basis+v+(carryValue constant L.sign s.basis).toNat)%2^257=
      regValue (rawTarget L) s.basis) :
    (run (rawSubInnerMode constant retired L) m s).phase=s.phase ∧
    WordFrame (rawTarget L) s.basis v (run (rawSubInnerMode constant retired L) m s).basis := by
  have len : (rawTarget L).length=257 := by
    simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,hw.1]
  have shape := active_carry_shape L hw
  have away (q : Wire) (hq : q∈[L.sign,L.parity]++L.y++(Q6Structural.q6Carry L).take 255) :
      q∉rawTarget L := by
    intro bad
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    have lim := (List.take_sublist 254 L.carry).count_le q
    rw [shape] at a
    simp only [rawTarget,BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h a b
    omega
  let u : State := ⟨s.phase,fun q => if q∈rawTarget L then !s.basis q else s.basis q⟩
  have first (r : List Bool) : run (notRegister (rawTarget L)) r s=u :=
    notRegister_correct _ (rawTargetND L hn) s r
  have keep (q : Wire) (hq : q∉rawTarget L) : u.basis q=s.basis q := by simp [u,hq]
  have source : regValue (GuardCompression.source L) u.basis=
      regValue (GuardCompression.source L) s.basis := by
    apply regValue_congr
    intro q hq
    apply keep q
    apply away q
    simp only [GuardCompression.source,BalancedCleanup.Layout.y,List.mem_append,List.mem_singleton] at hq ⊢
    itauto
  have input : regValue (rawTarget L) u.basis=2^257-1-regValue (rawTarget L) s.basis := by
    rw [regValue_congr (rawTarget L) u.basis (fun q => !s.basis q)
      (by intro q hq;simp [u,hq]),regValue_complement,len]
  have si : u.basis L.sign=s.basis L.sign := keep _ (away _ (by simp))
  have ci : carryValue constant L.sign u.basis=carryValue constant L.sign s.basis := by
    cases constant <;> simp [carryValue,si]
  have gamma := complement_add_inverse (2^257) (regValue (GuardCompression.source L) s.basis)
    v (regValue (rawTarget L) s.basis) (carryValue constant L.sign s.basis).toNat (by omega) fit bound sum
  have h := sub_head_layout_mode constant retired L hw hn member u m (by
      rw [keep L.parity (away _ (by simp)),parity]
      simp [u,rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low])
    (by
      rw [source,input,ci,gamma]
      have complement := extended_complement 255 v
      simp only [Nat.reduceAdd] at complement
      exact complement fit extended)
    (by intro q hq qr;rw [keep q (away q (by simp [hq]))];exact clean q hq qr)
  let t := run (rawSubHeadMode constant retired L) m u
  have output : regValue (rawTarget L) (fun q => if q∈rawTarget L then !t.basis q else t.basis q)=
      2^257-1-regValue (rawTarget L) t.basis := by
    rw [regValue_congr (rawTarget L) _ (fun q => !t.basis q)
      (by intro q hq;simp [hq]),regValue_complement,len]
  have execute : run (rawSubInnerMode constant retired L) m s=
      run (notRegister (rawTarget L)) (m.drop (measurementCount (rawSubHeadMode constant retired L))) t := by
    rw [rawSubInnerMode,run_append,run_take,run_append,run_take,measurementCount_append,
      (notRegister_counts (rawTarget L)).2,Nat.zero_add,List.drop_zero,first]
  rw [execute,notRegister_correct _ (rawTargetND L hn)]
  refine ⟨h.1,?_,?_⟩
  · rw [output,h.2.1,source,input,ci,gamma]
    omega
  · intro q hq
    simp only [hq,if_false]
    exact (h.2.2 q hq).trans (keep q hq)
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


def rawSubCoreMode (constant : Bool) (retired : Wire) (L : Layout) : Program :=
  signComplement L.sign L.y++rawSubInnerMode constant retired L++signComplement L.sign L.y

/-- The source view and target complement cancel directly around the
measured subtraction. Every source/control/carry outsider is restored. -/
theorem sub_core_mode (constant : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (s : State) (m : List Bool)
    (parity : s.basis L.parity=s.basis L.r0)
    (clean : CleanExcept ((Q6Structural.q6Carry L).take 255) retired s.basis)
    (v : Nat) (fit : v<2^257) (extended : Extended 255 v)
    (sum : ((if s.basis L.sign then 2^257-1-regValue (GuardCompression.source L) s.basis
      else regValue (GuardCompression.source L) s.basis)+v+
        (carryValue constant L.sign s.basis).toNat)%2^257=regValue (rawTarget L) s.basis) :
    (run (rawSubCoreMode constant retired L) m s).phase=s.phase ∧
    WordFrame (rawTarget L) s.basis v (run (rawSubCoreMode constant retired L) m s).basis := by
  let cs := (Q6Structural.q6Carry L).take 255
  let S := signComplement L.sign L.y
  have shape : cs=L.carry.take 254++[L.lower] := active_carry_shape L hw
  have nd : (([L.sign,L.parity]++rawTarget L++cs)++L.y).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have lim := (List.take_sublist 254 L.carry).count_le q
    rw [shape]
    simp only [rawTarget,BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have yND : L.y.Nodup := (List.nodup_append'.mp nd).2.1
  have notY (q : Wire) (hq : q∈[L.sign,L.parity]++rawTarget L++cs) : q∉L.y :=
    fun bad => List.disjoint_left.mp (List.nodup_append'.mp nd).2.2 hq bad
  have signAway : L.sign∉L.y := notY _ (by simp)
  have signTarget : L.sign∉rawTarget L := by
    intro bad
    have h := List.nodup_iff_count.mp nd L.sign
    have p := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h p
    omega
  let u := run S m s
  have first := signComplement_correct L.sign L.y yND signAway s m
  have view (q : Wire) : u.basis q=
      if q∈L.y then s.basis q ^^ s.basis L.sign else s.basis q :=
    GuardCompression.complement_bit L.sign L.y yND signAway s m q
  have keep (q : Wire) (hq : q∈[L.sign,L.parity]++rawTarget L++cs) : u.basis q=s.basis q := by
    rw [view,if_neg (notY q hq)]
  have targetIn : regValue (rawTarget L) u.basis=regValue (rawTarget L) s.basis :=
    regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))
  have sourceLen : (GuardCompression.source L).length=257 := by
    simp [GuardCompression.source,BalancedCleanup.Layout.y,hw.2.1]
  have sourceIn : regValue (GuardCompression.source L) u.basis=
      if s.basis L.sign then 2^257-1-regValue (GuardCompression.source L) s.basis
      else regValue (GuardCompression.source L) s.basis := by
    have h := GuardCompression.complement_read L.sign L.y (GuardCompression.source L) yND signAway
      (by intro q hq
          simp only [GuardCompression.source,BalancedCleanup.Layout.y,List.mem_append,List.mem_singleton] at hq ⊢
          itauto) s m
    simpa only [sourceLen] using h
  have sourceFit : regValue (GuardCompression.source L) s.basis<2^257 := by
    simpa only [sourceLen] using regValue_lt (GuardCompression.source L) s.basis
  have h := sub_inner_mode constant retired L hw hn member u m
    (by rw [keep L.parity (by simp),keep L.r0 (by
      simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low]),parity])
    (by intro q hq qr;rw [keep q (by simp [cs,hq])];exact clean q hq qr) v fit extended
    (by
      rw [sourceIn]
      simp only [carryValue,keep L.sign (by simp)]
      cases constant <;> cases s.basis L.sign <;> simp [-Nat.reducePow] <;> omega)
    (by rw [sourceIn,targetIn]; simpa only [carryValue,keep L.sign (by simp)] using sum)
  let t := run (rawSubInnerMode constant retired L) m u
  let out := run S (m.drop (measurementCount (rawSubInnerMode constant retired L))) t
  have last := signComplement_correct L.sign L.y yND signAway t
    (m.drop (measurementCount (rawSubInnerMode constant retired L)))
  have st : t.basis L.sign=s.basis L.sign :=
    (h.2.2 _ signTarget).trans (keep _ (by simp))
  have outside (q : Wire) (hq : q∉rawTarget L) : out.basis q=s.basis q := by
    rw [GuardCompression.complement_bit L.sign L.y yND signAway t _ q,h.2.2 q hq,view q,st]
    by_cases mem : q∈L.y <;> simp [mem]
  have output : regValue (rawTarget L) out.basis=regValue (rawTarget L) t.basis :=
    regValue_congr _ _ _ (fun q hq => last.2.1 q (notY q (by simp [hq])))
  have actual : run (rawSubCoreMode constant retired L) m s=out := by
    rw [rawSubCoreMode,List.append_assoc,run_append,run_take,(signComplement_counts L.sign L.y).2,
      List.drop_zero,run_append,run_take]
  rw [actual]
  exact ⟨last.1.trans (h.1.trans first.1),output.trans h.2.1,outside⟩
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


/-- Source sign-extension does not change its low parity bit. -/
theorem raw_source_parity (L : Layout) (hw : L.Widths) (s : BasisState) (Y : Int)
    (source : signedRegValue (GuardCompression.source L) s=Y) :
    s (L.ylow.getD 0 0)=originalParity Y := by
  cases e : L.ylow with
  | nil => have h := hw.2.1; simp [e] at h
  | cons a as =>
    apply word_parity a (as++[L.ymsb,L.ymsb]) s Y
    simpa [GuardCompression.source,BalancedCleanup.Layout.y,e,List.append_assoc] using source


/-- Lift an arbitrary full-state raw-word triple to the shared raw boundary. -/
theorem after_raw_of_word (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1)
    (origin : BasisState) (T Y : Int) (program : Program) (s : State) (m : List Bool)
    (h : (run program m s).phase=s.phase ∧
      WordFrame (rawTarget L) s.basis (encodeWord 257 T) (run program m s).basis)
    (parity : s.basis L.parity=originalParity T) (ys : regValue L.y s.basis=encodeWord 256 Y)
    (clean : CleanExcept ((Q6Structural.q6Carry L).take 255) retired s.basis)
    (frame : HalfOutside L origin s.basis) :
    (run program m s).phase=s.phase ∧ AfterRaw standardEncoding L retired origin T Y (run program m s).basis := by
  have shape := active_carry_shape L hw
  have away (q : Wire) (hq : q∈[L.parity,L.lower]++L.y++L.carry) : q∉rawTarget L := by
    intro bad
    have n := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have l := List.count_pos_iff.mpr hq
    have r := List.count_pos_iff.mpr bad
    simp only [rawTarget,BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at n l r
    omega
  have retireNeLower : L.lower≠retired := by
    intro e
    have mem : retired∈L.carry := List.mem_of_mem_take (List.mem_of_mem_drop member)
    exact BalancedCircuit.flagAway L hn L.lower (by simp) (by simp [e,mem])
  refine ⟨h.1,h.2.1,?_,?_,?_,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun q hq => h.2.2 q (away q (by simp [hq])))).trans ys
  · exact (h.2.2 L.parity (away _ (by simp))).trans parity
  · rw [h.2.2 L.lower (away _ (by simp))]
    exact clean L.lower (by rw [shape];simp) retireNeLower
  · intro q hq qr
    rw [h.2.2 q (away q (by simp [List.mem_of_mem_take hq]))]
    exact clean q (by rw [shape];simp [hq]) qr
  · intro q hq hp hl ho
    exact (h.2.2 q (by simp only [rawTarget,List.mem_append,List.mem_singleton,not_or];exact ⟨hq,ho⟩)).trans
      (frame q hq hp hl ho)


end ECDSAAdd.Entrant.DirectPass

end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


def subFinish (constant : Bool) (b a sign parity top one : Wire) : Program :=
  [.CX b parity,.CX a parity]++(if constant then [.CX sign parity,.X parity] else [])++[.CX top one]


theorem sub_finish_run (constant : Bool) (b a sign parity top one : Wire)
    (nd : [b,a,sign,parity,top,one].Nodup) (s : State) (m : List Bool)
    (ready : s.basis parity=(s.basis b ^^ s.basis a ^^ (if constant then s.basis sign ^^ true else false)))
    (coherent : s.basis one=s.basis top) :
    run (subFinish constant b a sign parity top one) m s=
      ⟨s.phase,writeBit (writeBit s.basis parity false) one false⟩ := by
  have ne := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  apply State.extensionality
  · cases constant <;> rfl
  · funext q
    by_cases qp : q=parity
    · subst q
      cases constant <;> cases hb : s.basis b <;> cases ha : s.basis a <;>
        cases hs : s.basis sign <;>
        simp_all [subFinish,run,writeBit,ne_comm]
    · by_cases qo : q=one
      · subst q
        cases constant <;> simp_all [subFinish,run,writeBit,ne_comm]
      · cases constant <;> simp [subFinish,run,writeBit,qp,qo]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


def AfterHalf (L : Layout) (retired : Wire) (origin : BasisState)
    (X Y : Int) (b : BasisState) : Prop :=
  regValue L.r b=encodeWord 256 X ∧ regValue L.y b=encodeWord 256 Y ∧
  LiveFlags L false false false b ∧ CleanExcept (L.carry.take 254) retired b ∧
  HalfOutside L origin b


theorem extended_bits (lo : List Wire) (t z : Wire) (b : BasisState)
    (extended : Extended lo.length (regValue (lo++[t,z]) b)) : b z=b t := by
  have low := regValue_lt lo b
  rw [regValue_append] at extended
  simp only [regValue] at low
  cases ht : b t <;> cases hz : b z <;>
    simp [Extended,regValue,ht,hz] at extended ⊢ <;> omega


/-- The exact raw subtraction including the final parity and top-copy
cleanup; the encoded result is centered, so no extra half premise is needed. -/
theorem rawSub_boundary_math (constant : Bool) (retired : Wire) (L : Layout)
    (hw : L.Widths) (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1)
    (origin : BasisState) (B : Bool) (X Y T : Int)
    (hx : -((2^255 : Nat) : Int)≤X ∧ X<((2^255 : Nat) : Int))
    (hy : -((2^255 : Nat) : Int)≤Y ∧ Y<((2^255 : Nat) : Int))
    (ht : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int))
    (addition : ((if B then 2^257-1-encodeWord 257 Y else encodeWord 257 Y)+encodeWord 257 X+
      (if constant then true else B).toNat)%2^257=encodeWord 257 T)
    (parityLaw : originalParity T=(originalParity X ^^ originalParity Y ^^ (if constant then B ^^ true else false)))
    (signOrigin : origin L.sign=B) :
    Triple (AfterRaw standardEncoding L retired origin T Y)
      (if constant then P1Life.rawSub retired L else Q6LifetimeResearch.rawSubTail retired L)
      (AfterHalf L retired origin X Y) := by
  have widths := BalancedCleanup.widths L.toLayout hw
  have tlen : (rawTarget L).length=257 := by
    simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,hw.1]
  have slen : (GuardCompression.source L).length=257 := by
    simp [GuardCompression.source,BalancedCleanup.Layout.y,hw.2.1]
  have shape := active_carry_shape L hw
  have y0 : L.ylow.getD 0 0∈L.y := by
    have ne : 0<L.ylow.length := by rw [hw.2.1];omega
    rw [List.getD_eq_getElem _ _ ne]
    simp [BalancedCleanup.Layout.y,List.getElem_mem]
  have flagND : [L.sign,L.parity,L.lower,L.one,L.r0,L.rmsb,L.ylow.getD 0 0].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have p := (List.count_pos_iff.mpr y0)
    have yr : ∀x,List.count x [L.ylow.getD 0 0]≤List.count x L.y := by
      intro x
      by_cases e : L.ylow.getD 0 0=x
      · rw [←e]
        simp only [List.count_cons,List.count_nil,beq_self_eq_true,if_true,Nat.add_zero]
        omega
      · simp only [List.count_cons,List.count_nil,beq_iff_eq,e,if_false,Nat.zero_add]
        exact Nat.zero_le _
    have lim := yr q
    simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,
      List.count_cons,List.count_append,List.count_nil] at h lim ⊢
    omega
  have ne := flagND
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    not_or,not_false_eq_true,and_true] at ne
  have away (q : Wire) (hq : q∈[L.sign,L.parity,L.lower]++L.y++L.carry) : q∉rawTarget L := by
    intro bad
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    simp only [rawTarget,BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at h a b
    omega
  have finishAway (q : Wire) (hq : q∈L.r++L.y++L.carry++[L.lower]) : q≠L.parity ∧ q≠L.one := by
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have p := List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,List.count_nil] at h p
    constructor <;> intro e <;> subst q <;>
      simp only [beq_self_eq_true,if_true] at h p <;> omega
  intro s m hs
  rcases hs with ⟨raw,ys,parity,lower,clean,frame⟩
  change regValue (rawTarget L) s.basis=encodeWord 257 (T) at raw
  change regValue L.y s.basis=encodeWord 256 Y at ys
  change s.basis L.parity=originalParity (T) at parity
  have yrange := hy
  have yd : signedRegValue L.y s.basis=Y := by
    unfold signedRegValue
    rw [widths.2.2.1,ys]
    exact decode_encodeWord 256 (by decide) Y yrange
  have sd : signedRegValue (GuardCompression.source L) s.basis=Y :=
    (signed_extension L.ylow L.ymsb L.ymsb s.basis rfl).trans yd
  have sc : regValue (GuardCompression.source L) s.basis=encodeWord 257 Y :=
    word_encoding _ 257 slen _ _ sd
  have trange := ht
  have td : signedRegValue (rawTarget L) s.basis=T := by
    unfold signedRegValue
    rw [tlen,raw]
    exact decode_encodeWord 257 (by decide) _ trange
  have bit : s.basis L.r0=originalParity (T) := by
    apply word_parity L.r0 (L.rtail++[L.rmsb,L.one]) s.basis _
    simpa only [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.cons_append,
      List.append_assoc,List.singleton_append] using td
  have sign : s.basis L.sign=B := (frame L.sign (fun h => away L.sign (by simp)
    (by simp [rawTarget,h])) (by itauto) (by itauto) (by itauto)).trans signOrigin
  have xrange := hx
  have h := sub_core_mode constant retired L hw hn member s m (parity.trans bit.symm)
    (by intro q hq qr;rw [shape,List.mem_append,List.mem_singleton] at hq
        rcases hq with hq|rfl
        · exact clean q hq qr
        · exact lower)
    (encodeWord 257 X) (encodeWord_bound _ _) (encoded_extended 255 X xrange)
    (by rw [sc,raw];simpa only [carryValue,sign] using addition)
  let u := run (rawSubCoreMode constant retired L) m s
  have ud : signedRegValue (rawTarget L) u.basis=X := by
    unfold signedRegValue
    rw [tlen,h.2.1]
    exact decode_encodeWord 257 (by decide) X (by omega)
  have equalTop : u.basis L.one=u.basis L.rmsb := by
    apply extended_bits L.low L.rmsb L.one u.basis
    have e : L.low++[L.rmsb,L.one]=rawTarget L := by
      simp [rawTarget,BalancedCleanup.Layout.r,List.append_assoc]
    rw [e]
    rw [widths.1,h.2.1]
    exact encoded_extended 255 X xrange
  have ur : signedRegValue L.r u.basis=X :=
    (signed_extension L.low L.rmsb L.one u.basis equalTop).symm.trans ud
  have rvalue := word_encoding L.r 256 widths.2.1 u.basis X ur
  have ub : u.basis L.r0=originalParity X := by
    apply word_parity L.r0 (L.rtail++[L.rmsb]) u.basis X
    simpa only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.cons_append] using ur
  have yp := raw_source_parity L hw s.basis Y sd
  have up : u.basis L.parity=originalParity (T) :=
    (h.2.2 _ (away _ (by simp))).trans parity
  have uy : u.basis (L.ylow.getD 0 0)=originalParity Y :=
    (h.2.2 _ (away _ (List.mem_append_left _ (List.mem_append_right _ y0)))).trans yp
  have usign : u.basis L.sign=B := (h.2.2 _ (away _ (by simp))).trans sign
  let finish := subFinish constant L.r0 (L.ylow.getD 0 0) L.sign L.parity L.rmsb L.one
  let v := run finish [] u
  have nd6 : [L.r0,L.ylow.getD 0 0,L.sign,L.parity,L.rmsb,L.one].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have n := List.nodup_iff_count.mp flagND q
    simp only [List.count_cons,List.count_nil] at n ⊢
    omega
  have ready : u.basis L.parity=(u.basis L.r0 ^^ u.basis (L.ylow.getD 0 0) ^^
      (if constant then u.basis L.sign ^^ true else false)) := by
    rw [up,ub,uy,usign]
    exact parityLaw
  have last := sub_finish_run constant L.r0 (L.ylow.getD 0 0) L.sign L.parity L.rmsb L.one nd6 u [] ready equalTop
  have vk (q : Wire) (qp : q≠L.parity) (qo : q≠L.one) : v.basis q=u.basis q := by
    change (run finish [] u).basis q=_
    rw [last]
    simp [writeBit,qp,qo]
  have vphase : v.phase=u.phase := by
    change (run finish [] u).phase=u.phase
    rw [last]
  have vp : v.basis L.parity=false := by
    change (run finish [] u).basis L.parity=_
    rw [last]
    have po : L.parity≠L.one := by itauto
    simp [writeBit,po]
  have vo : v.basis L.one=false := by
    change (run finish [] u).basis L.one=_
    rw [last]
    simp [writeBit]
  have sourceShape : GuardCompression.source L=L.ylow.getD 0 0::
      (L.ylow.drop 1++[L.ymsb,L.ymsb]) := by
    have split : L.ylow=L.ylow.getD 0 0::L.ylow.drop 1 := by
      cases e : L.ylow with
      | nil => have w := hw.2.1;simp [e] at w
      | cons a as => rfl
    simp only [GuardCompression.source,BalancedCleanup.Layout.y]
    rw [split]
    simp only [List.cons_append,List.append_assoc,List.singleton_append,List.nil_append,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero]
  have actual : (if constant then P1Life.rawSub retired L else Q6LifetimeResearch.rawSubTail retired L)=
      rawSubCoreMode constant retired L++finish := by
    cases constant <;>
      simp only [P1Life.rawSub,Q6LifetimeResearch.rawSubTail,rawSubCoreMode,rawSubInnerMode,rawSubHeadMode,
      carryMajor,carryErase,carrySum,carryStep,Bool.false_eq_true,if_false,if_true,subFinish,
      Q6LifetimeResearch.move,sourceShape,
      BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,rawTarget,List.getD_cons_zero,
      List.drop_succ_cons,List.drop_zero,List.drop_append,List.length_cons,List.length_nil,
      List.cons_append,List.singleton_append,List.nil_append,List.append_assoc,Nat.zero_sub,List.reverse_cons,List.reverse_nil,List.append_nil,finish]
  have zero : measurementCount finish=0 := by cases constant <;> rfl
  rw [actual,run_append,run_take,zero_records finish zero]
  refine ⟨vphase.trans h.1,?_,?_,?_,?_,?_⟩
  · exact (regValue_congr L.r v.basis u.basis (fun q hq =>
      vk q (finishAway q (by simp [hq])).1 (finishAway q (by simp [hq])).2)).trans rvalue
  · exact (regValue_congr _ _ _ (fun q hq => (vk q (finishAway q (by simp [hq])).1
      (finishAway q (by simp [hq])).2).trans (h.2.2 q (away q (by simp [hq]))))).trans ys
  · exact ⟨vp,(vk _ (finishAway _ (by simp)).1 (finishAway _ (by simp)).2).trans
      ((h.2.2 _ (away _ (by simp))).trans lower),vo⟩
  · intro q hq qr
    have cq := List.mem_of_mem_take hq
    exact (vk q (finishAway q (by simp [cq])).1 (finishAway q (by simp [cq])).2).trans
      ((h.2.2 q (away q (by simp [cq]))).trans (clean q hq qr))
  · intro q hq hp hl ho
    have qa : q∉rawTarget L := by simp [rawTarget,hq,ho]
    exact (vk q hp ho).trans ((h.2.2 q qa).trans (frame q hq hp hl ho))


end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedField


theorem magnitude_wide_bounds (R : Int)
    (hr : -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int)) :
    0≤magnitude R ∧ magnitude R<((2^255 : Nat) : Int) := by
  by_cases rn : R<0 <;> simp [magnitude,negative,rn] <;> omega


theorem magnitude_code_wide (R : Int)
    (hr : -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int)) :
    encodeWord 255 (magnitude R)=(magnitude R).toNat := by
  have hb := magnitude_wide_bounds R hr
  exact BalancedCleanup.encoded_nonnegative _ _ hb.1 hb.2


theorem magnitude_encoded_wide (R : Int)
    (hr : -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int)) :
    (if negative R then 2^256-1-encodeWord 256 R else encodeWord 256 R)=(magnitude R).toNat := by
  by_cases rn : R<0
  · simp only [negative,rn,decide_true,if_true,magnitude]
    rw [BalancedCleanup.complement_encoded]
    exact BalancedCleanup.encoded_nonnegative _ _ (by omega) (by norm_num; omega)
  · simp only [negative,rn,decide_false,Bool.false_eq_true,if_false,magnitude]
    exact BalancedCleanup.encoded_nonnegative _ _ (by omega) (by norm_num; omega)


theorem prepare_sign_value_wide (L : BalancedCleanup.Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (R : Int) (hr : -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int))
    (s : State) (m : List Bool) (hs : regValue L.r s.basis=encodeWord 256 R)
    (hz : s.basis L.lower=false) :
    let t := run (BalancedCleanup.prepareSign L) m s
    regValue L.r t.basis=(magnitude R).toNat ∧ t.basis L.lower=negative R ∧
    ∀q,q∉L.r → q≠L.lower → t.basis q=s.basis q := by
  have w := BalancedCleanup.widths L hw
  have decode : signedRegValue L.r s.basis=R := by
    unfold signedRegValue
    rw [w.2.1,hs]
    exact decode_encodeWord 256 (by decide) R hr
  have msb := BalancedCircuit.word_sign L.low L.rmsb s.basis R decode
  let c : State := ⟨s.phase,writeBit s.basis L.lower (s.basis L.lower ^^ s.basis L.rmsb)⟩
  have la : L.lower∉L.r := fun h => L.flagAway hn L.lower (by simp) (by simp [h])
  have nd := (List.nodup_append'.mp (L.dataND hn)).1
  have before : regValue L.r c.basis=regValue L.r s.basis :=
    regValue_congr _ _ _ (fun q hq => by simp [c,writeBit,show q≠L.lower from fun e => la (e ▸ hq)])
  have lc : c.basis L.lower=negative R := by simp [c,writeBit,hz,msb,negative]
  have body := signComplement_correct L.lower L.r nd la c m
  have first (r : List Bool) : run [.CX L.rmsb L.lower] r s=c := rfl
  simp only [BalancedCleanup.prepareSign,run_append,measurementCount,List.take_zero,List.drop_zero,first]
  refine ⟨?_,(body.2.1 L.lower la).trans lc,?_⟩
  · rw [body.2.2,before,hs,lc,w.2.1,magnitude_encoded_wide R hr]
  · intro q hq hl
    exact (body.2.1 q hq).trans (by simp [c,writeBit,hl])

end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField

/-- The inverse half starts from the ordinary centered word and prepares
its complemented magnitude and negative selector, with a clean top host. -/
theorem prepare_sign_boundary_wide (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (origin : BasisState) (R Y : Int) (hr : -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int)) :
    Triple (AfterHalf L retired origin R Y) (BalancedCleanup.prepareSign L.toLayout)
      (AfterUnnormalize standardEncoding L retired origin R Y) := by
  have n0 : L.toLayout.wires.Nodup := (List.nodup_append'.mp hn).2.1
  have widths := BalancedCleanup.widths L.toLayout hw
  have away (q : Wire) (hq : q∈[L.parity,L.one]++L.y++L.carry) : q∉L.r ∧ q≠L.lower := by
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have p := List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,List.count_nil] at p
    refine ⟨?_,?_⟩
    · intro bad
      have b := List.count_pos_iff.mpr bad
      simp only [List.count_cons,List.count_append] at h
      omega
    · intro e
      subst q
      simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
      omega
  intro s m hs
  rcases hs with ⟨value,ys,flags,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  have h := prepare_sign_value_wide L.toLayout hw n0 R hr s m value lower
  let u := run (BalancedCleanup.prepareSign L.toLayout) m s
  have top0 : u.basis L.rmsb=false := by
    have b := magnitude_wide_bounds R hr
    have c := constants
    have cast := Int.toNat_of_nonneg b.1
    have top := regValue_highBit L.low L.rmsb u.basis
    change u.basis L.rmsb=true ↔ 2^L.low.length≤regValue L.r u.basis at top
    rw [widths.1,h.1] at top
    cases e : u.basis L.rmsb <;> simp [e] at top ⊢ <;> omega
  have low : regValue L.low u.basis=encodeWord 255 (BalancedField.magnitude R) := by
    have a := h.1
    change regValue (L.low++[L.rmsb]) u.basis=_ at a
    rw [regValue_append] at a
    simpa [regValue,top0,magnitude_code_wide R hr] using a
  have keep (q : Wire) (hq : q∈[L.parity,L.one]++L.y++L.carry) : u.basis q=s.basis q :=
    h.2.2 q (away q hq).1 (away q hq).2
  refine ⟨run_no_measurement_phase _
    (properProgram_measurementCount _ (BalancedCleanup.prepareSign_proper L.toLayout n0)) s m,
    low,top0,?_,?_,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans ys
  · exact ⟨(keep _ (by simp)).trans parity,h.2.1,(keep _ (by simp)).trans one⟩
  · intro q hq qr
    exact (keep q (by simp [List.mem_of_mem_take hq])).trans (clean q hq qr)
  · intro q hq hp hl ho
    exact (h.2.2 q hq hl).trans (frame q hq hp hl ho)
end ECDSAAdd.Entrant.DirectPass
end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


/-- Undo the magnitude view after literal unnormalization. -/
theorem restore_sign_boundary_values (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (origin : BasisState) (R : Int) (Y : Nat) (P : Bool)
    (hr : -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int)) :
    Triple (LowBoundary L retired origin (encodeWord 255 (magnitude R)) Y P (negative R))
      (BalancedCleanup.prepareSign L.toLayout).reverse
      (WordBoundary L retired origin (encodeWord 256 R) Y P) := by
  have n0 : L.toLayout.wires.Nodup := (List.nodup_append'.mp hn).2.1
  have widths := BalancedCleanup.widths L.toLayout hw
  have rND : L.r.Nodup := (List.nodup_append'.mp (L.toLayout.dataND n0)).1
  have lowerAway : L.lower∉L.r := fun h => BalancedCircuit.flagAway L hn L.lower (by simp) (by simp [h])
  have away (q : Wire) (hq : q∈[L.parity,L.one]++L.y++L.carry) : q∉L.r ∧ q≠L.lower := by
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have p := List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,List.count_nil] at p
    refine ⟨?_,?_⟩
    · intro bad
      have b := List.count_pos_iff.mpr bad
      simp only [List.count_cons,List.count_append] at h
      omega
    · intro e
      subst q
      simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
      omega
  intro s m hs
  rcases hs with ⟨low,top,ys,flags,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  change s.basis L.lower=negative R at lower
  have value : regValue L.r s.basis=(BalancedField.magnitude R).toNat := by
    change regValue (L.low++[L.rmsb]) s.basis=_
    rw [regValue_append,low]
    simp [regValue,top,standardEncoding,magnitude_code_wide R hr]
  let u := run (signComplement L.lower L.r) m s
  have comp := signComplement_correct L.lower L.r rND lowerAway s m
  have uv : regValue L.r u.basis=encodeWord 256 R := by
    rw [comp.2.2,value,widths.2.1,lower]
    have mag := magnitude_encoded_wide R hr
    have fit := encodeWord_bound 256 R
    cases e : negative R <;> simp only [e,if_false,if_true,Bool.false_eq_true] at mag ⊢ <;> omega
  have ul : u.basis L.lower=negative R := (comp.2.1 _ lowerAway).trans lower
  have range := hr
  have decoded : signedRegValue L.r u.basis=R := by
    unfold signedRegValue
    rw [widths.2.1,uv]
    exact decode_encodeWord 256 (by decide) R range
  have ut : u.basis L.rmsb=negative R := word_sign L.low L.rmsb u.basis R decoded
  let v := run [.CX L.rmsb L.lower] [] u
  have vk (q : Wire) (hq : q≠L.lower) : v.basis q=u.basis q := by simp [v,run,writeBit,hq]
  have vl : v.basis L.lower=false := by simp [v,run,writeBit,ul,ut]
  have keep (q : Wire) (hq : q∈[L.parity,L.one]++L.y++L.carry) : v.basis q=s.basis q :=
    (vk q (away q hq).2).trans (comp.2.1 q (away q hq).1)
  have actual : run (BalancedCleanup.prepareSign L.toLayout).reverse m s=v := by
    simp only [BalancedCleanup.prepareSign,List.reverse_append,List.reverse_singleton,
      run_append,run_take]
    rw [BiasedInverse.complement_reverse L.lower L.r rND lowerAway]
    rfl
  rw [actual]
  refine ⟨comp.1,?_,?_,?_,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun q hq => vk q (fun e => lowerAway (e ▸ hq)))).trans uv
  · exact (regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans ys
  · exact ⟨(keep _ (by simp)).trans parity,vl,(keep _ (by simp)).trans one⟩
  · intro q hq qr
    exact (keep q (by simp [List.mem_of_mem_take hq])).trans (clean q hq qr)
  · intro q hq hp hl ho
    exact (vk q hl).trans ((comp.2.1 q hq).trans (frame q hq hp hl ho))


theorem restore_sign_boundary_wide (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (origin : BasisState) (R Y : Int) (hr : -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int)) :
    Triple (AfterUnnormalize standardEncoding L retired origin R Y)
      (BalancedCleanup.prepareSign L.toLayout).reverse (AfterHalf L retired origin R Y) := by
  exact restore_sign_boundary_values retired L hw hn origin R (encodeWord 256 Y) false hr




end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


def seedMode (constant : Bool) (L : Layout) : Program :=
  if constant then P1Life.p1Seed L else GuardCompression.seed L


def SeedFacts (constant : Bool) (L : Layout) (retired : Wire)
    (origin : BasisState) (B : Bool) (X Y : Int) (b : BasisState) : Prop :=
  b L.one=b L.rmsb ∧
  b L.parity=(b L.r0 ^^ b (L.ylow.getD 0 0) ^^ (b L.sign ^^ carryValue constant L.sign b)) ∧
  b L.sign=B ∧ signedRegValue (GuardCompression.source L) b=Y ∧
  signedRegValue (rawTarget L) b=X ∧ regValue L.y b=encodeWord 256 Y ∧
  CleanExcept ((Q6Structural.q6Carry L).take 255) retired b ∧ HalfOutside L origin b


theorem seed_prepare (constant : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (X Y : Int) (hx : -((2^255 : Nat) : Int)≤X ∧ X<((2^255 : Nat) : Int))
    (hy : -((2^255 : Nat) : Int)≤Y ∧ Y<((2^255 : Nat) : Int)) :
    Triple (AfterHalf L retired origin X Y)
      (seedMode constant L)
      (SeedFacts constant L retired origin (origin L.sign) X Y) := by
  have widths := BalancedCleanup.widths L.toLayout hw
  have dataAway (q : Wire) (hq : q∈L.r++L.y++L.carry++[L.lower,L.sign]) :
      q≠L.parity ∧ q≠L.one := by
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have p := List.count_pos_iff.mpr hq
    simp only [List.count_cons,List.count_append,List.count_nil] at h p
    constructor <;> intro e <;> subst q <;>
      simp only [beq_self_eq_true,if_true] at h p <;> omega
  have po : L.parity≠L.one := by
    intro e
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) L.one
    simp only [List.count_cons,List.count_append,List.count_nil,e,beq_self_eq_true,if_true] at h
    omega
  have y0 : L.ylow.getD 0 0∈L.y := by
    have h : 0<L.ylow.length := by rw [hw.2.1];omega
    rw [List.getD_eq_getElem _ _ h]
    simp [BalancedCleanup.Layout.y,List.getElem_mem]
  have qy := dataAway (L.ylow.getD 0 0) (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ y0)))
  have q0 := dataAway L.r0 (by simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low])
  have qt := dataAway L.rmsb (by simp [BalancedCleanup.Layout.r])
  intro s m hs
  rcases hs with ⟨value,ys,flags,clean,frame⟩
  rcases flags with ⟨parity,lower,one⟩
  let u := run (seedMode constant L) [] s
  have keep (q : Wire) (qp : q≠L.parity) (qo : q≠L.one) : u.basis q=s.basis q := by
    cases constant <;> simp [u,seedMode,GuardCompression.seed,P1Life.p1Seed,run,writeBit,qp,qo]
  have top : u.basis L.one=u.basis L.rmsb := by
    cases constant <;> simp [u,seedMode,GuardCompression.seed,P1Life.p1Seed,run,writeBit,Ne.symm po,qt.1,qt.2,one]
  have y1 : (L.ylow[0]?.getD 0)≠L.one := qy.2
  have qs := dataAway L.sign (by simp)
  have seedParity : u.basis L.parity=(u.basis L.r0 ^^ u.basis (L.ylow.getD 0 0) ^^
      (u.basis L.sign ^^ carryValue constant L.sign u.basis)) := by
    rw [keep L.r0 q0.1 q0.2,keep _ qy.1 qy.2]
    have sg := keep L.sign qs.1 qs.2
    simp only [carryValue,sg]
    cases constant <;> cases h0 : s.basis L.r0 <;>
      cases hy0 : s.basis (L.ylow.getD 0 0) <;> cases hs0 : s.basis L.sign
    all_goals
      change s.basis (L.ylow[0]?.getD 0)=_ at hy0
      simp [u,seedMode,GuardCompression.seed,P1Life.p1Seed,run,writeBit,
        po,q0.1,q0.2,qy.1,qy.2,y1,parity,qs.1,qs.2,h0,hy0,hs0,ne_comm]
  have ur : regValue L.r u.basis=encodeWord 256 X :=
    (regValue_congr _ _ _ (fun q hq => keep q (dataAway q (by simp [hq])).1
      (dataAway q (by simp [hq])).2)).trans value
  have uy : regValue L.y u.basis=encodeWord 256 Y :=
    (regValue_congr _ _ _ (fun q hq => keep q (dataAway q (by simp [hq])).1
      (dataAway q (by simp [hq])).2)).trans ys
  have rdecode : signedRegValue L.r u.basis=X := by
    unfold signedRegValue
    rw [widths.2.1,ur]
    exact decode_encodeWord 256 (by decide) X hx
  have ydecode : signedRegValue L.y u.basis=Y := by
    unfold signedRegValue
    rw [widths.2.2.1,uy]
    exact decode_encodeWord 256 (by decide) Y hy
  have target : signedRegValue (rawTarget L) u.basis=X :=
    (signed_extension L.low L.rmsb L.one u.basis top).trans rdecode
  have source : signedRegValue (GuardCompression.source L) u.basis=Y :=
    (signed_extension L.ylow L.ymsb L.ymsb u.basis rfl).trans ydecode
  have signAway : L.sign∉L.r := fun bad => BalancedCircuit.flagAway L hn L.sign (by simp) (by simp [bad])
  have signNe : L.sign≠L.parity ∧ L.sign≠L.lower ∧ L.sign≠L.one := by
    have n := scalarND L hn
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true] at n
    tauto
  have sign : u.basis L.sign=origin L.sign :=
    (keep _ signNe.1 signNe.2.2).trans (frame _ signAway signNe.1 signNe.2.1 signNe.2.2)
  have active := active_carry_shape L hw
  have carry : CleanExcept ((Q6Structural.q6Carry L).take 255) retired u.basis := by
    intro q hq qr
    rw [active,List.mem_append,List.mem_singleton] at hq
    rcases hq with hq|rfl
    · have cq := List.mem_of_mem_take hq
      rw [keep q (dataAway q (by simp [cq])).1 (dataAway q (by simp [cq])).2]
      exact clean q hq qr
    · exact (keep _ (dataAway _ (by simp)).1 (dataAway _ (by simp)).2).trans lower
  have outside : HalfOutside L origin u.basis := by
    intro q hq hp hl ho
    exact (keep q hp ho).trans (frame q hq hp hl ho)
  have zero : measurementCount (seedMode constant L)=0 := by cases constant <;> rfl
  rw [zero_records _ zero s m]
  refine ⟨?_,top,seedParity,sign,source,target,uy,carry,outside⟩
  exact run_no_measurement_phase _ zero s []


end ECDSAAdd.Entrant.DirectPass
end

section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


def OddDomain (R : Int) : Prop := -q-1≤R ∧ R≤q-1


def oddRep (x : Fp) : Int :=
  let z := centerFp x
  if z<0 then z+q else z-q-1


def oddWord (x : Fp) : Nat := encodeWord 256 (oddRep x)


def oddDecode (R : Int) : Fp := (R : Fp)+1/2


theorem p1_two_ne_zero : (2 : Fp)≠0 := by decide


theorem p1_q_field : (q : Fp)+1/2=0 := by
  have eq := congrArg (fun z : Int => (z : Fp)) constants.2.1
  have qp : (2 : Fp)*(q : Fp)+1=0 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,ZMod.natCast_self] using eq.symm
  apply (mul_left_cancel₀ p1_two_ne_zero)
  calc
    (2 : Fp)*((q : Fp)+1/2)=2*(q : Fp)+1 := by field_simp [p1_two_ne_zero]
    _=2*0 := by simpa using qp


theorem oddRep_bounds (x : Fp) : OddDomain (oddRep x) := by
  have hz := centerFp_bounds x
  unfold Centered at hz
  dsimp only [oddRep,OddDomain]
  split_ifs <;> omega


theorem oddRep_field (x : Fp) : oddDecode (oddRep x)=x := by
  have hq := p1_q_field
  dsimp only [oddDecode,oddRep]
  split_ifs
  · push_cast
    rw [add_assoc,hq,add_zero,centerFp_cast]
  · push_cast
    calc
      (centerFp x : Fp)-(q : Fp)-1+1/2=(centerFp x : Fp) := by
        field_simp [p1_two_ne_zero] at hq ⊢
        linear_combination -hq
      _=x := centerFp_cast x


theorem oddDomain_unique (R T : Int) (hr : OddDomain R) (ht : OddDomain T)
    (eq : oddDecode R=oddDecode T) : R=T := by
  have fieldEq : ((R+1 : Int) : Fp)=((T+1 : Int) : Fp) := by
    simp only [oddDecode] at eq
    push_cast
    linear_combination eq
  have u := centered_cast_unique (R+1) (T+1)
    (by unfold OddDomain at hr; unfold Centered; omega)
    (by unfold OddDomain at ht; unfold Centered; omega) fieldEq
  omega


end ECDSAAdd.Entrant.P1Life



end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


def oddViewed (s : Bool) (Y : Int) : Int := if s then -Y-1 else Y


def oddSum (s : Bool) (R Y : Int) : Int := R+oddViewed s Y+1


def oddFold (S : Int) : Int :=
  if S%2≠0 then S/2 else if S<0 then S/2+q else S/2-q-1







theorem oddSum_bounds (s : Bool) (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    -(p : Int)≤oddSum s R Y ∧ oddSum s R Y≤(p : Int)-1 := by
  have hp := constants
  unfold OddDomain at hr hy
  cases s <;> simp only [oddSum,oddViewed,Bool.false_eq_true,if_false,if_true] <;> omega


theorem oddSum_field (s : Bool) (R Y : Int) :
    (oddSum s R Y : Fp)=oddDecode R+(if s then -oddDecode Y else oddDecode Y) := by
  cases s <;> simp only [oddSum,oddViewed,oddDecode,Bool.false_eq_true,if_false,if_true]
  all_goals push_cast; field_simp [p1_two_ne_zero] <;> ring


theorem oddFold_bounds (S : Int)
    (hs : -(p : Int)≤S ∧ S≤(p : Int)-1) : OddDomain (oddFold S) := by
  have hp := constants
  unfold oddFold OddDomain
  split_ifs <;> omega


theorem oddFold_double (S : Int) :
    2*oddFold S+1=
      if S%2≠0 then S else if S<0 then S+(p : Int) else S-(p : Int) := by
  have hp := constants
  unfold oddFold
  split_ifs <;> omega


theorem oddFold_field (S : Int) : oddDecode (oddFold S)=(S : Fp)/2 := by
  have hc := congrArg (fun z : Int => (z : Fp)) (oddFold_double S)
  have twice : (2 : Fp)*(oddFold S : Fp)+1=(S : Fp) := by
    split_ifs at hc <;> simpa [Int.cast_add,Int.cast_sub,Int.cast_mul] using hc
  unfold oddDecode
  field_simp [p1_two_ne_zero]
  linear_combination twice


theorem oddFold_sign (S : Int)
    (hs : -(p : Int)≤S ∧ S≤(p : Int)-1) :
    decide (oddFold S<0)= !(decide (S<0) ^^ originalParity S) := by
  have hp := constants
  have d := oddFold_double S
  by_cases po : S%2≠0 <;> by_cases sn : S<0
  all_goals
    simp [po,sn] at d
    have sg : (oddFold S<0) ↔ (if S%2≠0 then S<0 else ¬S<0) := by
      simp [po,sn]
      omega
    simp [sg,po,sn,originalParity]

















theorem oddFold_contract (s : Bool) (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    oddFold (oddSum s R Y)=
      oddRep ((oddDecode R+(if s then -oddDecode Y else oddDecode Y))/2) := by
  apply oddDomain_unique _ _ (oddFold_bounds _ (oddSum_bounds s R Y hr hy)) (oddRep_bounds _)
  rw [oddRep_field,oddFold_field,oddSum_field]


def oddInverse (s : Bool) (F Y : Int) : Int :=
  oddRep (2*oddDecode F-(if s then -oddDecode Y else oddDecode Y))













theorem oddForward_inverse (s : Bool) (F Y : Int) (hf : OddDomain F) (hy : OddDomain Y) :
    oddFold (oddSum s (oddInverse s F Y) Y)=F := by
  apply oddDomain_unique _ _ (oddFold_bounds _ (oddSum_bounds _ _ _ (oddRep_bounds _) hy)) hf
  rw [oddFold_field,oddSum_field]
  rw [oddRep_field]
  field_simp [p1_two_ne_zero]
  ring


















end ECDSAAdd.Entrant.P1Life

end

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


def oddNormalized (F : Int) : Int := magnitude F-h


def oddComparisonLeft (F : Int) : Int :=
  2*oddNormalized F+(if F<0 then 0 else 1)


def oddComparisonY (s : Bool) (F Y : Int) : Int :=
  if s ^^ negative F then -Y-1 else Y


theorem oddMagnitude_bounds (F : Int) (hf : OddDomain F) : 0≤magnitude F ∧ magnitude F≤q := by
  unfold OddDomain at hf
  by_cases fn : F<0 <;> simp only [magnitude,negative,fn,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] <;> omega


theorem oddNormalized_bounds (F : Int) (hf : OddDomain F) :
    -h≤oddNormalized F ∧ oddNormalized F<h := by
  have hm := oddMagnitude_bounds F hf
  have hp := constants
  unfold oddNormalized
  omega















/-- Exact strict form: oddness is the measured comparator's input bit.
The canonical endpoint -q-1 and the noncanonical viewed endpoint q are retained. -/
theorem oddComparison_strict (s : Bool) (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    oddSum s R Y%2≠0 ↔
      oddComparisonLeft (oddFold (oddSum s R Y))<oddComparisonY s (oddFold (oddSum s R Y)) Y := by
  have hp := constants
  have d := oddFold_double (oddSum s R Y)
  unfold OddDomain at hr hy
  by_cases po : oddSum s R Y%2≠0 <;>
    by_cases sn : oddSum s R Y<0 <;>
    by_cases fn : oddFold (oddSum s R Y)<0 <;> cases s
  all_goals
    simp only [po,sn,Bool.false_eq_true,if_true,if_false] at d
    simp only [oddComparisonLeft,oddNormalized,magnitude,negative,oddComparisonY,
      fn,decide_true,decide_false,Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false]
    simp only [oddSum,oddViewed,Bool.false_eq_true,if_false,if_true] at d po sn fn ⊢
    omega









theorem oddComparison_parity (s : Bool) (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    originalParity (oddSum s R Y)=
      decide (oddComparisonLeft (oddFold (oddSum s R Y))<oddComparisonY s (oddFold (oddSum s R Y)) Y) :=
  decide_eq_decide.mpr (oddComparison_strict s R Y hr hy)

end ECDSAAdd.Entrant.P1Life

end

section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


/-- Lift a residue through three untouched low positions, at symbolic width. -/
theorem p1_mod_lift (M a V : Nat) (pos : 0<M) (small : a<8) :
    (a+8*V)%(8*M)=a+8*(V%M) := by
  have bound : a+8*(V%M)<8*M := by have h := Nat.mod_lt V pos; omega
  calc
    (a+8*V)%(8*M)=(a+8*(V%M)+(8*M)*(V/M))%(8*M) := by
      congr 1
      calc
        a+8*V=a+8*(V%M+M*(V/M)) := by rw [Nat.mod_add_div]
        _=a+8*(V%M)+(8*M)*(V/M) := by ring
    _=a+8*(V%M) := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]


theorem p1_short_arithmetic (n a u k : Nat) (B : Bool) (small : a<4) :
    a+4*(!B).toNat+8*((u+k+B.toNat)%2^n)=
      (a+4*B.toNat+8*u+(4+8*k))%2^(n+3) := by
  have power : 2^(n+3)=8*2^n := by rw [pow_add]; norm_num; ring
  rw [power]
  cases B
  · simp only [Bool.not_false,Bool.toNat_true,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,
      Nat.mul_one]
    rw [show a+8*u+(4+8*k)=(a+4)+8*(u+k) by ring]
    exact (p1_mod_lift (2^n) (a+4) (u+k) (Nat.two_pow_pos _) (by omega)).symm
  · simp only [Bool.not_true,Bool.toNat_true,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,
      Nat.mul_one]
    rw [show a+4+8*u+(4+8*k)=a+8*(u+k+1) by ring]
    exact (p1_mod_lift (2^n) a (u+k+1) (Nat.two_pow_pos _) (by omega)).symm


















theorem p1_h_short_constants : h.toNat%8=4 ∧ encodeWord 255 (-h)%8=4 := by
  norm_num [h,q,p,encodeWord,Int.toNat]





















end ECDSAAdd.Entrant.P1Life


end

section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


def oddBiased (F : Int) : Int :=
  if F<0 then F-(BiasedCircuit.jh : Int) else F+(BiasedCircuit.jh : Int)


theorem oddBiased_bounds (F : Int) (hf : OddDomain F) :
    -((2^255 : Nat) : Int)≤oddBiased F ∧ oddBiased F<((2^255 : Nat) : Int) ∧
    (oddBiased F<0 ↔ F<0) := by
  unfold OddDomain at hf
  by_cases fn : F<0 <;> simp [oddBiased,fn,BiasedCircuit.jh] <;>
    norm_num [q,p] at hf ⊢ <;> omega


theorem oddBiased_magnitude (F : Int) :
    magnitude (oddBiased F)=magnitude F+(BiasedCircuit.jh : Int) := by
  have sg : (oddBiased F<0) ↔ F<0 := by
    by_cases fn : F<0 <;> simp [oddBiased,fn,BiasedCircuit.jh] <;> omega
  have sf : negative (oddBiased F)=negative F := decide_eq_decide.mpr sg
  unfold magnitude
  rw [sf]
  by_cases fn : F<0 <;> simp [negative,oddBiased,fn] <;> ring


theorem oddFold_low (S : Int) (hs : -(p : Int)≤S ∧ S≤(p : Int)-1) :
    ((encodeWord 257 S/2)%2^255+
      (if decide (S<0) then 2^255-1-BiasedCircuit.jh else BiasedCircuit.jh)+
      (originalParity S && decide (S<0)).toNat)%2^255=
        encodeWord 256 (oddBiased (oddFold S))%2^255 := by
  have fb := oddFold_bounds S hs
  have bb := oddBiased_bounds _ fb
  have a := BalancedFold.encode_shift 257 S (by norm_num [p] at hs ⊢; omega)
  have b := BalancedFold.encode_shift 256 (oddBiased (oddFold S)) (by
    norm_num only [Nat.reducePow] at bb ⊢; omega)
  have par := originalParity_value S
  have half := oddFold_double S
  have sig := oddFold_sign S hs
  by_cases po : S%2=0 <;> by_cases sn : S<0 <;> by_cases fn : oddFold S<0
  all_goals
    simp [originalParity,po,sn,fn] at sig <;>
      simp [oddBiased,originalParity,po,sn,fn] at a b half ⊢ <;>
      norm_num [BiasedCircuit.jh,q,p] at a b hs par half ⊢ <;> omega
















theorem odd_bias_constant : h+(BiasedCircuit.jh : Int)=((2^254 : Nat) : Int) := by
  norm_num [h,q,p,BiasedCircuit.jh]


theorem oddBiased_flip (R : Int) (hr : OddDomain R) :
    ((magnitude (oddBiased R)).toNat+2^254)%2^255=encodeWord 255 (oddNormalized R) := by
  have hb := oddMagnitude_bounds R hr
  have nonneg : 0≤magnitude (oddBiased R) := by
    rw [oddBiased_magnitude]
    norm_num [BiasedCircuit.jh]
    omega
  have cast := Int.toNat_of_nonneg nonneg
  rw [oddBiased_magnitude] at cast
  have enc := encodeWord_cast 255 (oddNormalized R)
  have fit := encodeWord_bound 255 (oddNormalized R)
  have rel := odd_bias_constant
  unfold oddNormalized at enc fit ⊢
  rw [oddBiased_magnitude]
  norm_num only [BiasedCircuit.jh,Nat.reducePow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add] at cast enc fit rel ⊢
  omega

end ECDSAAdd.Entrant.P1Life

end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


theorem oddDomain_signed (R : Int) (hr : OddDomain R) :
    -((2^255 : Nat) : Int)≤R ∧ R<((2^255 : Nat) : Int) := by
  have hp := constants
  unfold OddDomain at hr
  omega


theorem oddSum_signed (s : Bool) (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    -((2^256 : Nat) : Int)≤oddSum s R Y ∧ oddSum s R Y<((2^256 : Nat) : Int) := by
  have hs := oddSum_bounds s R Y hr hy
  norm_num [p] at hs ⊢
  omega


theorem oddSum_parity (s : Bool) (R Y : Int) :
    originalParity (oddSum s R Y)=(originalParity R ^^ originalParity Y ^^ s ^^ true) := by
  have a := originalParity_value R
  have b := originalParity_value Y
  have c := originalParity_value (oddSum s R Y)
  cases ps : originalParity (oddSum s R Y) <;> cases s <;>
    cases pr : originalParity R <;> cases py : originalParity Y
  all_goals simp only [pr,py,ps,if_true,if_false,Bool.false_eq_true] at a b c ⊢
  all_goals simp only [oddSum,oddViewed,Bool.false_eq_true,if_false,if_true] at c
  all_goals first | rfl | omega


theorem oddSum_encoded (n : Nat) (s : Bool) (R Y : Int) :
    ((if s then 2^n-1-encodeWord n Y else encodeWord n Y)+encodeWord n R+1)%2^n=
      encodeWord n (oddSum s R Y) := by
  have fit := encodeWord_bound n Y
  have pow := Nat.two_pow_pos n
  apply Int.ofNat_inj.mp
  cases s
  · simp only [Bool.false_eq_true,if_false,oddSum,oddViewed]
    push_cast
    simp only [encodeWord_cast,Nat.cast_pow,Nat.cast_ofNat,Int.add_emod,Int.emod_emod]
    ac_rfl
  · simp only [if_true,oddSum,oddViewed]
    rw [Int.natCast_emod,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (by omega : encodeWord n Y≤2^n-1),
      Nat.cast_sub (by omega : 1≤2^n),Nat.cast_one,encodeWord_cast,encodeWord_cast,encodeWord_cast]
    have e : (((2^n : Nat) : Int)-1-Y%((2^n : Nat) : Int))+R%((2^n : Nat) : Int)+1=
        (R%((2^n : Nat) : Int)-Y%((2^n : Nat) : Int))+((2^n : Nat) : Int) := by ring
    rw [e,Int.add_emod_right]
    have h := Int.sub_emod R Y ((2^n : Nat) : Int)
    simpa only [show R+(-Y-1)+1=R-Y by ring] using h.symm

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem rawAdd_correct (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (s : State) (m : List Bool)
    (parityValue : s.basis L.parity=
      (s.basis L.r0 ^^ s.basis (L.ylow.getD 0 0) ^^ (s.basis L.sign ^^ true)))
    (top : s.basis L.one=s.basis L.rmsb)
    (clean : DirectPass.CleanExcept ((Q6Structural.q6Carry L).take 255) retired s.basis) :
    (run (rawAdd retired L) m s).phase=s.phase ∧
    DirectPass.WordFrame (rawTarget L) s.basis
      (((if s.basis L.sign then 2^257-1-regValue (GuardCompression.source L) s.basis
        else regValue (GuardCompression.source L) s.basis)+regValue (rawTarget L) s.basis+1)%2^257)
      (run (rawAdd retired L) m s).basis := by
  simpa only [DirectPass.rawAddMode,DirectPass.carryValue,if_true,Bool.toNat_true] using
    DirectPass.rawAdd_withCarry true retired L hw hn member s m parityValue top clean


theorem rawAdd_signed (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (s : State) (m : List Bool) (R Y : Int)
    (parityValue : s.basis L.parity=
      (s.basis L.r0 ^^ s.basis (L.ylow.getD 0 0) ^^ (s.basis L.sign ^^ true)))
    (top : s.basis L.one=s.basis L.rmsb)
    (source : signedRegValue (GuardCompression.source L) s.basis=Y)
    (target : signedRegValue (rawTarget L) s.basis=R)
    (clean : DirectPass.CleanExcept ((Q6Structural.q6Carry L).take 255) retired s.basis) :
    (run (rawAdd retired L) m s).phase=s.phase ∧
    DirectPass.WordFrame (rawTarget L) s.basis (encodeWord 257 (oddSum (s.basis L.sign) R Y))
      (run (rawAdd retired L) m s).basis := by
  have a := rawAdd_correct retired L hw hn member s m parityValue top clean
  have sl : (GuardCompression.source L).length=257 := by
    simp [GuardCompression.source,BalancedCleanup.Layout.y,hw.2.1]
  have tl : (rawTarget L).length=257 := by
    simp [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,hw.1]
  have sv := word_encoding (GuardCompression.source L) 257 sl s.basis Y source
  have tv := word_encoding (rawTarget L) 257 tl s.basis R target
  rw [sv,tv,oddSum_encoded] at a
  exact a

end ECDSAAdd.Entrant.P1Life

end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def OddRawReady (L : Layout) (b : BasisState) : Prop :=
  b L.one=b L.rmsb ∧
  b L.parity=(b L.r0 ^^ b (L.ylow.getD 0 0) ^^ (b L.sign ^^ true))


theorem rawAdd_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState) (B : Bool) (R Y : Int) :
    Triple (fun b => OddRawReady L b ∧ b L.sign=B ∧
      signedRegValue (GuardCompression.source L) b=Y ∧ signedRegValue (rawTarget L) b=R ∧
      regValue L.y b=encodeWord 256 Y ∧
      DirectPass.CleanExcept ((Q6Structural.q6Carry L).take 255) retired b ∧
      DirectPass.HalfOutside L origin b) (rawAdd retired L)
      (DirectPass.AfterRaw DirectPass.standardEncoding L retired origin (oddSum B R Y) Y) := by
  intro s m hs
  rcases hs with ⟨ready,sign,source,target,ys,clean,frame⟩
  have h := rawAdd_signed retired L hw hn member s m R Y ready.2 ready.1 source target clean
  rw [sign] at h
  have rt : signedRegValue (L.r0::(L.rtail++[L.rmsb,L.one])) s.basis=R := by
    simpa [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.append_assoc] using target
  have px := word_parity L.r0 _ s.basis R rt
  have py := DirectPass.raw_source_parity L hw s.basis Y source
  have pv : s.basis L.parity=originalParity (oddSum B R Y) := by
    rw [ready.2,px,py,sign]
    simpa only [Bool.xor_assoc] using (oddSum_parity B R Y).symm
  exact DirectPass.after_raw_of_word retired L hw hn member origin _ Y (rawAdd retired L) s m h pv ys clean frame

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem seed_to_raw (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    Triple (DirectPass.AfterHalf L retired origin R Y) (p1Seed L++rawAdd retired L)
      (DirectPass.AfterRaw DirectPass.standardEncoding L retired origin (oddSum (origin L.sign) R Y) Y) := by
  have prep : Triple (DirectPass.AfterHalf L retired origin R Y) (p1Seed L)
      (fun b => OddRawReady L b ∧ b L.sign=origin L.sign ∧
        signedRegValue (GuardCompression.source L) b=Y ∧ signedRegValue (rawTarget L) b=R ∧
        regValue L.y b=encodeWord 256 Y ∧
        DirectPass.CleanExcept ((Q6Structural.q6Carry L).take 255) retired b ∧ DirectPass.HalfOutside L origin b) := by
    intro s m hs
    have h := DirectPass.seed_prepare true retired L hw hn member origin R Y
      (oddDomain_signed R hr) (oddDomain_signed Y hy) s m hs
    rcases h with ⟨phase,top,pv,sign,source,target,ys,clean,frame⟩
    exact ⟨phase,⟨top,pv⟩,sign,source,target,ys,clean,frame⟩
  exact Triple.seq prep (rawAdd_boundary retired L hw hn member origin (origin L.sign) R Y)

end ECDSAAdd.Entrant.P1Life
end

section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem prepare_sign_odd (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (origin : BasisState) (R Y : Int) (hr : OddDomain R) :
    Triple (DirectPass.AfterHalf L retired origin R Y) (BalancedCleanup.prepareSign L.toLayout)
      (DirectPass.AfterUnnormalize DirectPass.oddEncoding L retired origin R Y) := by
  intro s m hs
  have h := DirectPass.prepare_sign_boundary_wide retired L hw hn origin R Y (oddDomain_signed R hr) s m hs
  rcases h with ⟨phase,low,host,ys,flags,clean,frame⟩
  exact ⟨phase,low,host,ys,flags,clean,frame⟩


theorem restore_sign_odd (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (origin : BasisState) (R Y : Int) (hr : OddDomain R) :
    Triple (DirectPass.AfterUnnormalize DirectPass.oddEncoding L retired origin R Y)
      (BalancedCleanup.prepareSign L.toLayout).reverse (DirectPass.AfterHalf L retired origin R Y) := by
  intro s m hs
  rcases hs with ⟨low,host,ys,flags,clean,frame⟩
  exact DirectPass.restore_sign_boundary_wide retired L hw hn origin R Y (oddDomain_signed R hr)
    s m ⟨low,host,ys,flags,clean,frame⟩

end ECDSAAdd.Entrant.P1Life
end

section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem forward_chunks (retired : Wire) (L : Layout) : forward retired L=
    (p1Seed L++rawAdd retired L)++
      ((OneReuse.newPrepare L++rotateRight (rawTarget L)++fold retired L)++
        ((BalancedCleanup.prepareSign L.toLayout++BiasedCircuit.flipBias L++
          prepareCompare L++exposure L++compare retired true L++
          (exposure L).reverse++(prepareCompare L).reverse)++
          (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L h.toNat)++
            (BalancedCleanup.prepareSign L.toLayout).reverse))) := by
  simp only [forward,List.append_assoc]


theorem inverse_chunks (retired : Wire) (L : Layout) : inverse retired L=
    BalancedCleanup.prepareSign L.toLayout++
      (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L (encodeWord 255 (-h)))++
        ((prepareCompare L++exposure L++compare retired false L++(exposure L).reverse++
          (prepareCompare L).reverse++BiasedInverse.unbiasView L)++
          ((unfoldStep retired L++rotateLeft (rawTarget L)++[.CX L.parity L.r0])++rawSub retired L))) := by
  simp only [inverse,List.append_assoc]

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


/-- Short literal at arbitrary width, allowing the retired name to be unused.
The low lo is untouched, cin is flipped, and every outsider is restored. -/
theorem short_literal_loan (lo xs cs : List Wire) (cin one host retired : Wire) (k : Nat)
    (nd : (host::one::((lo++cin::xs)++cs)).Nodup) (plen : lo.length=2)
    (reserved : retired∉one::(lo++cin::xs)) (len : cs.length+1=xs.length)
    (s : State) (m : List Bool) (one0 : s.basis one=false) (host0 : s.basis host=false)
    (clean : CleanExcept cs retired s.basis) :
    let body := renameProgram (Equiv.swap retired host) (literalConstAdd xs cs cin one k)
    let cell := body++[.X cin]
    (run cell m s).phase=s.phase ∧
    WordFrame (lo++cin::xs) s.basis
      ((regValue (lo++cin::xs) s.basis+(4+8*k))%2^(lo++cin::xs).length)
      (run cell m s).basis := by
  have count := List.nodup_iff_count.mp nd
  have nloan : (host::one::cin::(xs++cs)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := count q
    simp only [List.count_cons,List.count_append] at h ⊢
    omega
  have res : retired∉one::cin::xs := by
    intro bad
    apply reserved
    simp only [List.mem_cons,List.mem_append] at bad ⊢
    itauto
  have earlyAway (q : Wire) (hq : q∈lo++[cin]) : q∉xs := by
    intro bad
    have h := count q
    have a := List.count_pos_iff.mpr hq
    have b := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil] at h a
    omega
  have prefCin (q : Wire) (hq : q∈lo) : q≠cin := by
    intro e
    have h := count q
    have a := List.count_pos_iff.mpr hq
    subst q
    simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
    omega
  have h := literal_loan_reserved xs cs cin one host retired k nloan res len s m one0 host0 clean
  let body := renameProgram (Equiv.swap retired host) (literalConstAdd xs cs cin one k)
  let u := run body m s
  let t := run [.X cin] [] u
  have ui : u.basis cin=s.basis cin := h.2.2 cin (earlyAway cin (by simp))
  have tf (q : Wire) (hq : q≠cin) : t.basis q=u.basis q := by simp [t,run,writeBit,hq]
  have tv : regValue xs t.basis=regValue xs u.basis :=
    regValue_congr _ _ _ (fun q hq => tf q (fun e => earlyAway cin (by simp) (e ▸ hq)))
  have tp : regValue lo t.basis=regValue lo s.basis :=
    regValue_congr _ _ _ (fun q hq => (tf q (prefCin q hq)).trans
      (h.2.2 q (earlyAway q (by simp [hq]))))
  have ti : t.basis cin= !s.basis cin := by simp [t,run,writeBit,ui]
  have actual : run (body++[.X cin]) m s=t := by
    rw [run_append,run_take]
    rfl
  dsimp only
  rw [actual]
  refine ⟨h.1,?_,?_⟩
  · have small : regValue lo s.basis<4 := by simpa [plen] using regValue_lt lo s.basis
    have ar := P1Life.p1_short_arithmetic xs.length (regValue lo s.basis)
      (regValue xs s.basis) k (s.basis cin) small
    have out : regValue (lo++cin::xs) t.basis=
        regValue lo s.basis+4*(!s.basis cin).toNat+
          8*((regValue xs s.basis+k+(s.basis cin).toNat)%2^xs.length) := by
      rw [regValue_append,plen,tp]
      change regValue lo s.basis+4*((if t.basis cin then 1 else 0)+2*regValue xs t.basis)=_
      rw [ti,tv,h.2.1]
      simp only [Bool.toNat,Bool.cond_eq_ite]
      ring
    have inp : regValue (lo++cin::xs) s.basis=
        regValue lo s.basis+4*(s.basis cin).toNat+8*regValue xs s.basis := by
      rw [regValue_append,plen]
      change regValue lo s.basis+4*((if s.basis cin then 1 else 0)+2*regValue xs s.basis)=_
      simp only [Bool.toNat,Bool.cond_eq_ite]
      ring
    have length : (lo++cin::xs).length=xs.length+3 := by simp [plen]; omega
    rw [out,inp,length]
    exact ar
  · intro q hq
    have qi : q≠cin := fun e => hq (by simp [e])
    have qx : q∉xs := fun bad => hq (by simp [bad])
    exact (tf q qi).trans (h.2.2 q qx)

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem short_word_split (xs : List Wire) (size : 3≤xs.length) :
    xs.take 2++xs.getD 2 0::xs.drop 3=xs := by
  cases xs with
  | nil => simp at size
  | cons a as =>
    cases as with
    | nil => simp at size
    | cons b bs =>
      cases bs with
      | nil => simp at size
      | cons c cs => rfl


theorem short_correct (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (k : Nat) (val : k%8=4)
    (s : State) (m : List Bool) (one0 : s.basis L.one=false) (host0 : s.basis L.rmsb=false)
    (clean : DirectPass.CleanExcept (L.carry.take 254) retired s.basis) :
    (run (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L k)) m s).phase=s.phase ∧
    DirectPass.WordFrame L.low s.basis ((regValue L.low s.basis+k)%2^255)
      (run (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L k)) m s).basis := by
  let lo := L.low.take 2
  let xs := L.low.drop 3
  let cs := L.carry.take 251
  let cin := L.low.getD 2 0
  have len : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have split : lo++cin::xs=L.low := short_word_split L.low (by omega)
  have nd : (L.rmsb::L.one::(L.low++cs)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have lim := (List.take_sublist 251 L.carry).count_le q
    simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil,cs] at h ⊢
    omega
  have reserved : retired∉L.one::L.low := by
    intro bad
    have n := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) retired
    have a := List.count_pos_iff.mpr (List.mem_of_mem_take (List.mem_of_mem_drop member))
    have b := List.count_pos_iff.mpr bad
    simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil] at n b
    omega
  have cinmem : cin∈L.low := by rw [←split]; simp
  have ri : retired≠cin := fun e => reserved (by simp [e,cinmem])
  have hi : L.rmsb≠cin := fun e => (List.nodup_cons.mp nd).1 (by simp [e,cinmem])
  have fi : Equiv.swap retired L.rmsb cin=cin := Equiv.swap_apply_of_ne_of_ne ri.symm hi.symm
  have h := DirectPass.short_literal_loan lo xs cs cin L.one L.rmsb retired (k/8)
    (by simpa only [split] using nd) (by simp [lo,List.length_take,len])
    (by simpa only [split] using reserved) (by simp [cs,xs,List.length_take,len,hw.2.2]) s m one0 host0
    (by
      intro q hq qr
      have sub : cs=(L.carry.take 254).take 251 := by simp [cs,List.take_take]
      rw [sub] at hq
      exact clean q (List.mem_of_mem_take hq) qr)
  have scalar : 4+8*(k/8)=k := by have a := Nat.mod_add_div k 8; omega
  have program : Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L k)=
      renameProgram (Equiv.swap retired L.rmsb) (literalConstAdd xs cs cin L.one (k/8))++[.X cin] := by
    change renameProgram (Equiv.swap retired L.rmsb)
      (literalConstAdd xs cs cin L.one (k/8)++[.X cin])=_
    rw [FieldRename.rename_append]
    simp only [renameProgram,List.map_cons,List.map_nil,renameInstr,fi]
  simpa only [program,split,len,scalar] using h

end ECDSAAdd.Entrant.P1Life

end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem short_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (v u Y k : Nat) (P N : Bool) (val : k%8=4) (arithmetic : (v+k)%2^255=u) :
    Triple (DirectPass.LowBoundary L retired origin v Y P N)
      (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L k))
      (DirectPass.LowBoundary L retired origin u Y P N) := by
  intro s m input
  have h := short_correct retired L hw hn member k val s m input.2.2.2.1.2.2 input.2.1 input.2.2.2.2.1
  rw [input.1,arithmetic] at h
  exact DirectPass.low_frame_of_word L hn retired origin v u Y P N _ s m input h


theorem unnormalize_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState) (R Y : Int) :
    Triple (DirectPass.AfterComparison DirectPass.oddEncoding L retired origin R Y)
      (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L h.toNat))
      (DirectPass.AfterUnnormalize DirectPass.oddEncoding L retired origin R Y) := by
  apply short_boundary retired L hw hn member origin _ _ _ _ false (negative R) p1_h_short_constants.1
  change (encodeWord 255 (oddNormalized R)+h.toNat)%2^255=encodeWord 255 (magnitude R)
  rw [DirectPass.encoded_add_nat,Int.toNat_of_nonneg (le_of_lt constants.2.2.2.2.1)]
  congr 1
  unfold oddNormalized
  ring


theorem normalize_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState) (R Y : Int) :
    Triple (DirectPass.AfterUnnormalize DirectPass.oddEncoding L retired origin R Y)
      (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L (encodeWord 255 (-h))))
      (DirectPass.AfterComparison DirectPass.oddEncoding L retired origin R Y) := by
  apply short_boundary retired L hw hn member origin _ _ _ _ false (negative R) p1_h_short_constants.2
  change (encodeWord 255 (magnitude R)+encodeWord 255 (-h))%2^255=encodeWord 255 (oddNormalized R)
  rw [DirectPass.encoded_add_encoded]
  rfl

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


theorem flip_top_mod (lo : List Wire) (top : Wire) (nd : (lo++[top]).Nodup)
    (s : State) (m : List Bool) :
    regValue (lo++[top]) (run [.X top] m s).basis=
      (regValue (lo++[top]) s.basis+2^lo.length)%2^(lo.length+1) := by
  have away : top∉lo := fun h => List.disjoint_left.mp (List.nodup_append'.mp nd).2.2 h (by simp)
  have keep : regValue lo (run [.X top] m s).basis=regValue lo s.basis :=
    regValue_congr _ _ _ (fun q hq => by simp [run,writeBit,show q≠top from fun e => away (e ▸ hq)])
  have fit := regValue_lt lo s.basis
  have power : 2^(lo.length+1)=2*2^lo.length := by rw [pow_succ,Nat.mul_comm]
  have single (b : BasisState) : regValue [top] b=(b top).toNat := by
    simp only [regValue,List.foldr_cons,List.foldr_nil]
    cases b top <;> rfl
  have topValue : (run [.X top] m s).basis top= !s.basis top := by simp [run,writeBit]
  rw [regValue_append,regValue_append,keep,power]
  simp only [single,topValue]
  cases bit : s.basis top
  · simp only [bit,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Nat.mul_zero,Nat.mul_one,Nat.add_zero]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [bit,Bool.not_true,Bool.toNat_true,Bool.toNat_false,
      Nat.mul_zero,Nat.mul_one,Nat.add_zero]
    rw [show regValue lo s.basis+2^lo.length+2^lo.length=regValue lo s.basis+2*2^lo.length by ring,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]


theorem flip_bias_low (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) (s : State) (m : List Bool) :
    regValue L.low (run (BiasedCircuit.flipBias L) m s).basis=
      (regValue L.low s.basis+2^254)%2^255 := by
  have lowND : L.low.Nodup := by
    have n0 := (List.nodup_append'.mp hn).2.1
    exact (List.nodup_append'.mp (List.nodup_append'.mp (L.toLayout.dataND n0)).1).1
  have split := BiasedCircuit.low_split L hw
  have nd : (L.low.take 254++[L.rtail.getD 253 0]).Nodup := by rw [split]; exact lowND
  have len : (L.low.take 254).length=254 := by
    simp [List.length_take,BalancedCleanup.Layout.low,hw.1]
  have h := flip_top_mod (L.low.take 254) (L.rtail.getD 253 0) nd s m
  simpa only [len,split,BiasedCircuit.flipBias] using h


theorem flip_bias_frame (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) (s : State) (m : List Bool) :
    (run (BiasedCircuit.flipBias L) m s).phase=s.phase ∧
    WordFrame L.low s.basis ((regValue L.low s.basis+2^254)%2^255)
      (run (BiasedCircuit.flipBias L) m s).basis := by
  refine ⟨rfl,flip_bias_low L hw hn s m,?_⟩
  intro q hq
  have inside : L.rtail[253]?.getD 0∈L.low := by
    have h : L.rtail.getD 253 0∈L.low := by rw [←BiasedCircuit.low_split L hw]; simp
    exact h
  have ne : q≠L.rtail[253]?.getD 0 := fun e => hq (e ▸ inside)
  simp [BiasedCircuit.flipBias,run,writeBit,ne]

end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem fold_view (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (origin : BasisState) (T R Y : Int) (hr : OddDomain R) :
    Triple (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T R Y)
      (BalancedCleanup.prepareSign L.toLayout++BiasedCircuit.flipBias L)
      (DirectPass.InverseComparison DirectPass.oddEncoding L retired origin T R Y) := by
  have bound := oddBiased_bounds R hr
  have mb := DirectPass.magnitude_wide_bounds (oddBiased R) ⟨bound.1,bound.2.1⟩
  have vc := Int.toNat_of_nonneg mb.1
  have fit : (magnitude (oddBiased R)).toNat<2^255 := by omega
  have lowlen : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have n0 := (List.nodup_append'.mp hn).2.1
  apply DirectPass.fold_view_values DirectPass.oddEncoding retired L hw hn origin T R Y
    (magnitude (oddBiased R)).toNat (encodeWord_bound 255 (oddNormalized R))
  · intro s m value lower
    have h := DirectPass.prepare_sign_value_wide L.toLayout hw n0 (oddBiased R)
      ⟨bound.1,bound.2.1⟩ s m value lower
    have zero := properProgram_measurementCount _ (BalancedCleanup.prepareSign_proper L.toLayout n0)
    exact ⟨run_no_measurement_phase _ zero s m,h.1,
      h.2.1.trans (decide_eq_decide.mpr bound.2.2),h.2.2⟩
  · intro s m value
    have top := regValue_highBit L.low L.rmsb s.basis
    change s.basis L.rmsb=true ↔ 2^L.low.length≤regValue L.r s.basis at top
    have top0 : s.basis L.rmsb=false := by
      cases bit : s.basis L.rmsb
      · rfl
      · have bad := top.mp bit
        rw [lowlen,value] at bad
        omega
    have low : regValue L.low s.basis=(magnitude (oddBiased R)).toNat := by
      have v := value
      change regValue (L.low++[L.rmsb]) s.basis=_ at v
      rw [regValue_append] at v
      simpa [regValue,top0] using v
    have inLow : L.rtail.getD 253 0∈L.low := by
      rw [←BiasedCircuit.low_split L hw]
      simp
    have rND := (List.nodup_append'.mp (L.toLayout.dataND n0)).1
    have ne : L.rmsb≠L.rtail.getD 253 0 := by
      intro e
      exact List.disjoint_left.mp (List.nodup_append'.mp rND).2.2 (e ▸ inLow) (by simp)
    have ne' : L.rmsb≠L.rtail[253]?.getD 0 := ne
    have outtop : (run (BiasedCircuit.flipBias L) m s).basis L.rmsb=false := by
      simp [BiasedCircuit.flipBias,run,writeBit,ne',top0]
    change regValue (L.low++[L.rmsb]) (run (BiasedCircuit.flipBias L) m s).basis=_
    rw [regValue_append]
    simp only [regValue,List.foldr_cons,List.foldr_nil,outtop,Bool.false_eq_true,if_false,
      Nat.mul_zero,Nat.add_zero]
    change regValue L.low (run (BiasedCircuit.flipBias L) m s).basis=_
    rw [DirectPass.flip_bias_low L hw hn s m,low,oddBiased_flip R hr]
    rfl

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def OddComparisonFrame (L : Layout) (retired : Wire) (origin : BasisState)
    (R Y : Int) (P : Bool) : BasisState → Prop :=
  DirectPass.LowBoundary L retired origin (encodeWord 255 (oddNormalized R)) (encodeWord 256 Y) P (negative R)


theorem odd_comparison_predicate (B : Bool) (R Y : Int) :
    DirectPass.comparisonPredicate true B (negative R) (oddNormalized R) Y=
      decide (oddComparisonLeft R<oddComparisonY B R Y) := by
  have left : DirectPass.compareLeftValue true B (negative R) (oddNormalized R)=oddComparisonLeft R := by
    by_cases rn : R<0 <;>
      simp [DirectPass.compareLeftValue,DirectPass.compareInsertValue,oddComparisonLeft,negative,rn]
  simp only [DirectPass.comparisonPredicate,if_true,left]
  rfl


theorem comparison_boundary (erase : Bool) (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1)
    (origin : BasisState) (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    let answer := decide (oddComparisonLeft R<oddComparisonY (origin L.sign) R Y)
    Triple (OddComparisonFrame L retired origin R Y (DirectPass.compareInput erase answer))
      (prepareCompare L++exposure L++compare retired erase L++
        (exposure L).reverse++(prepareCompare L).reverse)
      (OddComparisonFrame L retired origin R Y (DirectPass.compareOutput erase answer)) := by
  have ur := oddNormalized_bounds R hr
  have hp := constants
  have hu : -((2^254 : Nat) : Int)≤oddNormalized R ∧ oddNormalized R<((2^254 : Nat) : Int) := by omega
  have h := DirectPass.comparison_boundary_mode true erase retired L hw hn member origin
    (oddNormalized R) Y (negative R) hu (oddDomain_signed Y hy)
  dsimp only at h ⊢
  rw [odd_comparison_predicate] at h
  simpa only [OddComparisonFrame,DirectPass.comparePrepareMode,DirectPass.compareInsert,
    DirectPass.compareExposeMode,prepareCompare,if_true] using h


theorem fold_to_comparison (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    let T := oddSum (origin L.sign) R Y
    Triple (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T (oddFold T) Y)
      (BalancedCleanup.prepareSign L.toLayout++BiasedCircuit.flipBias L++
        prepareCompare L++exposure L++compare retired true L++(exposure L).reverse++(prepareCompare L).reverse)
      (DirectPass.AfterComparison DirectPass.oddEncoding L retired origin (oddFold T) Y) := by
  let T := oddSum (origin L.sign) R Y
  have hf := oddFold_bounds T (oddSum_bounds _ R Y hr hy)
  have interval : originalParity T=decide (oddComparisonLeft (oddFold T)<oddComparisonY (origin L.sign) (oddFold T) Y) :=
    oddComparison_parity (origin L.sign) R Y hr hy
  have b := comparison_boundary true retired L hw hn member origin (oddFold T) Y hf hy
  simp only [DirectPass.compareInput,DirectPass.compareOutput,if_true,←interval] at b
  simpa only [List.append_assoc,OddComparisonFrame,DirectPass.LowBoundary,
    DirectPass.InverseComparison,DirectPass.AfterComparison,DirectPass.oddEncoding,oddNormalized,negative] using
    Triple.seq (fold_view retired L hw hn origin T (oddFold T) Y hf) b

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem unbias_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (origin : BasisState) (T R Y : Int) (hr : OddDomain R) :
    Triple (DirectPass.InverseComparison DirectPass.oddEncoding L retired origin T R Y)
      (BiasedInverse.unbiasView L)
      (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T R Y) := by
  have bound := oddBiased_bounds R hr
  have neg : negative (oddBiased R)=negative R := decide_eq_decide.mpr bound.2.2
  have arithmetic : (encodeWord 255 (oddNormalized R)+2^254)%2^255=
      encodeWord 255 (magnitude (oddBiased R)) := by
    rw [DirectPass.encoded_add_nat,oddBiased_magnitude]
    congr 1
    unfold oddNormalized
    have rel := odd_bias_constant
    omega
  have front : Triple (DirectPass.InverseComparison DirectPass.oddEncoding L retired origin T R Y)
      (BiasedCircuit.flipBias L)
      (DirectPass.LowBoundary L retired origin (encodeWord 255 (magnitude (oddBiased R)))
        (encodeWord 256 Y) (originalParity T) (negative (oddBiased R))) := by
    intro s m hs
    have input : DirectPass.LowBoundary L retired origin (encodeWord 255 (oddNormalized R))
        (encodeWord 256 Y) (originalParity T) (negative R) s.basis := hs
    have h := DirectPass.flip_bias_frame L hw hn s m
    rw [input.1,arithmetic] at h
    have out := DirectPass.low_frame_of_word L hn retired origin _ _ _ _ _ _ s m input h
    simpa only [neg] using out
  have back := DirectPass.restore_sign_boundary_values retired L hw hn origin (oddBiased R)
    (encodeWord 256 Y) (originalParity T) ⟨bound.1,bound.2.1⟩
  have cell : BiasedInverse.unbiasView L=BiasedCircuit.flipBias L++
      (BalancedCleanup.prepareSign L.toLayout).reverse := by
    have site : L.r.getD 254 0=L.rtail.getD 253 0 := by
      simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.getD,hw.1]
    simp only [BiasedInverse.unbiasView,BiasedCircuit.flipBias,site]
  rw [cell]
  exact Triple.seq front back

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem comparison_to_fold (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (T R Y : Int) (hr : OddDomain R) (hy : OddDomain Y)
    (interval : originalParity T=decide (oddComparisonLeft R<oddComparisonY (origin L.sign) R Y)) :
    Triple (DirectPass.AfterComparison DirectPass.oddEncoding L retired origin R Y)
      (prepareCompare L++exposure L++compare retired false L++(exposure L).reverse++
        (prepareCompare L).reverse++BiasedInverse.unbiasView L)
      (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T R Y) := by
  have b := comparison_boundary false retired L hw hn member origin R Y hr hy
  simp only [DirectPass.compareInput,DirectPass.compareOutput,Bool.false_eq_true,if_false,←interval] at b
  simpa only [List.append_assoc,OddComparisonFrame,DirectPass.LowBoundary,
    DirectPass.InverseComparison,DirectPass.AfterComparison,DirectPass.oddEncoding,oddNormalized,negative] using
    Triple.seq b (unbias_boundary retired L hw hn origin T R Y hr)

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem fold_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (origin : BasisState) (T Y : Int)
    (ht : -(p : Int)≤T ∧ T≤(p : Int)-1) :
    Triple (DirectPass.AfterShift L retired origin T Y) (fold retired L)
      (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T (oddFold T) Y) := by
  have bound := oddBiased_bounds (oddFold T) (oddFold_bounds T ht)
  apply DirectPass.fold_boundary_math true DirectPass.oddEncoding retired L hw hn member origin
    T (oddFold T) Y (oddBiased (oddFold T)) ⟨bound.1,bound.2.1⟩ rfl rfl rfl (oddFold_low T ht)
  have neg : decide (oddBiased (oddFold T)<0)=decide (oddFold T<0) :=
    decide_eq_decide.mpr bound.2.2
  rw [neg]
  simpa [DirectPass.foldTop_mode] using (oddFold_sign T ht).symm


theorem raw_to_fold (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (origin : BasisState) (T Y : Int)
    (ht : -(p : Int)≤T ∧ T≤(p : Int)-1) :
    Triple (DirectPass.AfterRaw DirectPass.standardEncoding L retired origin T Y)
      (OneReuse.newPrepare L++rotateRight (rawTarget L)++fold retired L)
      (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T (oddFold T) Y) := by
  have range : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int) := by
    norm_num [p] at ht ⊢
    omega
  exact Triple.seq (DirectPass.shift_boundary_full retired L hw hn origin T Y range)
    (fold_boundary retired L hw hn member origin T Y ht)

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem unfold_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (origin : BasisState) (T Y : Int)
    (ht : -(p : Int)≤T ∧ T≤(p : Int)-1) :
    Triple (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T (oddFold T) Y)
      (unfoldStep retired L) (DirectPass.AfterUnfold L retired origin T Y) := by
  have bound := oddBiased_bounds (oddFold T) (oddFold_bounds T ht)
  have range : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int) := by norm_num [p] at ht ⊢; omega
  apply DirectPass.unfold_boundary_math true DirectPass.oddEncoding retired L hw hn member origin
    T (oddFold T) Y (oddBiased (oddFold T)) range ⟨bound.1,bound.2.1⟩ rfl rfl rfl (oddFold_low T ht)
  have neg : decide (oddBiased (oddFold T)<0)=decide (oddFold T<0) := decide_eq_decide.mpr bound.2.2
  rw [neg,oddFold_sign T ht]
  simp only [DirectPass.foldSelector_mode,if_true]
  cases originalParity T <;> cases decide (T<0) <;> rfl


theorem fold_to_raw (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (origin : BasisState) (T Y : Int)
    (ht : -(p : Int)≤T ∧ T≤(p : Int)-1) :
    Triple (DirectPass.AfterFold DirectPass.oddEncoding L retired origin T (oddFold T) Y)
      (unfoldStep retired L++rotateLeft (rawTarget L)++[.CX L.parity L.r0])
      (DirectPass.AfterRaw DirectPass.standardEncoding L retired origin T Y) := by
  have range : -((2^256 : Nat) : Int)≤T ∧ T<((2^256 : Nat) : Int) := by norm_num [p] at ht ⊢; omega
  simpa only [List.append_assoc] using Triple.seq
    (unfold_boundary retired L hw hn member origin T Y ht)
    (DirectPass.unshift_boundary_full retired L hw hn origin T Y range)

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem rawSub_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (B : Bool) (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) (signOrigin : origin L.sign=B) :
    Triple (DirectPass.AfterRaw DirectPass.standardEncoding L retired origin (oddSum B R Y) Y)
      (rawSub retired L) (DirectPass.AfterHalf L retired origin R Y) := by
  apply DirectPass.rawSub_boundary_math true retired L hw hn member origin B R Y (oddSum B R Y)
    (oddDomain_signed R hr) (oddDomain_signed Y hy) (oddSum_signed B R Y hr hy)
  · simpa only [if_true,Bool.toNat_true] using oddSum_encoded 257 B R Y
  · simpa only [if_true,Bool.xor_assoc] using oddSum_parity B R Y
  · exact signOrigin

end ECDSAAdd.Entrant.P1Life

end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem forward_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) :
    Triple (DirectPass.AfterHalf L retired origin R Y) (forward retired L)
      (DirectPass.AfterHalf L retired origin (oddFold (oddSum (origin L.sign) R Y)) Y) := by
  let T := oddSum (origin L.sign) R Y
  have ht := oddSum_bounds (origin L.sign) R Y hr hy
  have hf := oddFold_bounds T ht
  have mt : retired∈L.carry.take 254 := List.mem_of_mem_drop member
  have a := seed_to_raw retired L hw hn member origin R Y hr hy
  have b := raw_to_fold retired L hw hn mt origin T Y ht
  have c := fold_to_comparison retired L hw hn member origin R Y hr hy
  have d := unnormalize_boundary retired L hw hn member origin (oddFold T) Y
  have e := restore_sign_odd retired L hw hn origin (oddFold T) Y hf
  rw [forward_chunks]
  exact Triple.seq a (Triple.seq b (Triple.seq c (Triple.seq d e)))


theorem inverse_boundary (retired : Wire) (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (member : retired∈(L.carry.take 254).drop 1) (origin : BasisState)
    (F Y : Int) (hf : OddDomain F) (hy : OddDomain Y) :
    Triple (DirectPass.AfterHalf L retired origin F Y) (inverse retired L)
      (DirectPass.AfterHalf L retired origin (oddInverse (origin L.sign) F Y) Y) := by
  let B := origin L.sign
  let R := oddInverse B F Y
  let T := oddSum B R Y
  have hr : OddDomain R := oddRep_bounds _
  have ht := oddSum_bounds B R Y hr hy
  have result : oddFold T=F := oddForward_inverse B F Y hf hy
  have interval : originalParity T=decide (oddComparisonLeft F<oddComparisonY B F Y) := by
    have h := oddComparison_parity B R Y hr hy
    rw [result] at h
    exact h
  have mt : retired∈L.carry.take 254 := List.mem_of_mem_drop member
  have a := prepare_sign_odd retired L hw hn origin F Y hf
  have b := normalize_boundary retired L hw hn member origin F Y
  have c := comparison_to_fold retired L hw hn member origin T F Y hf hy interval
  have d := fold_to_raw retired L hw hn mt origin T Y ht
  rw [result] at d
  have e := rawSub_boundary retired L hw hn member origin B R Y hr hy rfl
  rw [inverse_chunks]
  exact Triple.seq a (Triple.seq b (Triple.seq c (Triple.seq d e)))

end ECDSAAdd.Entrant.P1Life

end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


theorem kernel_frame_of_boundary (retired : Wire) (L : Layout) (X Y R : Int)
    (program : Program) (s : State) (m : List Bool)
    (rv : regValue L.r s.basis=encodeWord 256 X) (yv : regValue L.y s.basis=encodeWord 256 Y)
    (flags : LiveFlags L false false false s.basis)
    (clean : CleanExcept (L.carry.take 254) retired s.basis)
    (boundary : Triple (AfterHalf L retired s.basis X Y) program (AfterHalf L retired s.basis R Y)) :
    (run program m s).phase=s.phase ∧ WordFrame L.r s.basis (encodeWord 256 R) (run program m s).basis := by
  have input : AfterHalf L retired s.basis X Y s.basis := ⟨rv,yv,flags,clean,fun _ _ _ _ _ => rfl⟩
  have out := boundary s m input
  refine ⟨out.1,out.2.1,?_⟩
  intro q hq
  by_cases ep : q=L.parity
  · subst q
    exact out.2.2.2.1.1.trans flags.1.symm
  · by_cases el : q=L.lower
    · subst q
      exact out.2.2.2.1.2.1.trans flags.2.1.symm
    · by_cases eo : q=L.one
      · subst q
        exact out.2.2.2.1.2.2.trans flags.2.2.symm
      · exact out.2.2.2.2.2 q hq ep el eo
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def kernelResult (divide B : Bool) (R Y : Int) : Int :=
  if divide then oddFold (oddSum B R Y) else oddInverse B R Y


theorem kernel_frame (retired : Wire) (divide : Bool) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1)
    (R Y : Int) (hr : OddDomain R) (hy : OddDomain Y) (s : State) (m : List Bool)
    (rv : regValue L.r s.basis=encodeWord 256 R) (yv : regValue L.y s.basis=encodeWord 256 Y)
    (flags : DirectPass.LiveFlags L false false false s.basis)
    (clean : DirectPass.CleanExcept (L.carry.take 254) retired s.basis) :
    let cell := if divide then forward retired L else inverse retired L
    (run cell m s).phase=s.phase ∧ DirectPass.WordFrame L.r s.basis
      (encodeWord 256 (kernelResult divide (s.basis L.sign) R Y)) (run cell m s).basis := by
  have h : Triple (DirectPass.AfterHalf L retired s.basis R Y)
      (if divide then forward retired L else inverse retired L)
      (DirectPass.AfterHalf L retired s.basis (kernelResult divide (s.basis L.sign) R Y) Y) := by
    cases divide
    · simp only [kernelResult,Bool.false_eq_true,if_false]
      exact inverse_boundary retired L hw hn member s.basis R Y hr hy
    · simp only [kernelResult,if_true]
      exact forward_boundary retired L hw hn member s.basis R Y hr hy
  exact DirectPass.kernel_frame_of_boundary retired L R Y _ _ s m rv yv flags clean h


theorem kernel_field (divide B : Bool) (X Y : Fp) :
    kernelResult divide (!B) (oddRep X) (oddRep Y)=
      oddRep (if divide then (X+(if B then Y else -Y))/2
        else 2*X+(if B then -Y else Y)) := by
  cases divide
  · simp only [kernelResult,Bool.false_eq_true,if_false,oddInverse,oddRep_field]
    cases B <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;>
      congr 1 <;> ring
  · have h := oddFold_contract (!B) (oddRep X) (oddRep Y) (oddRep_bounds X) (oddRep_bounds Y)
    rw [oddRep_field,oddRep_field] at h
    cases B <;> simpa only [kernelResult,Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false] using h

end ECDSAAdd.Entrant.P1Life
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


theorem work_outside (L : Layout) (hn : L.wires.Nodup) (q : Wire) (hq : q∈work L) :
    q∉L.r ∧ q∉L.y ∧ q≠L.sign := by
  have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
  have p := List.count_pos_iff.mpr hq
  simp only [work,List.count_cons,List.count_append,List.count_nil] at p
  refine ⟨?_,?_,?_⟩
  · intro bad
    have a := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil] at h
    omega
  · intro bad
    have a := List.count_pos_iff.mpr bad
    simp only [List.count_cons,List.count_append,List.count_nil] at h
    omega
  · intro e
    subst q
    simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h
    omega


/-- Direct replacement with exactly the existing lifetime half-frame
statement and hypotheses. No older program is used to certify this half. -/
theorem half_frame_from_pair_kernel (retired : Wire) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (origin : BasisState) (clean : Q6EndpointCell.Clean w origin)
    (inputR inputY : Nat) (outputR : Bool→Nat) (outputY : Nat)
    (program bodyProgram : Program)
    (shape : program=[.X sign]++bodyProgram++[.X sign])
    (kernel : ∀(s : State)(m : List Bool),
      regValue (Q6EndpointCell.ports w sign).r s.basis=inputR →
      regValue (Q6EndpointCell.ports w sign).y s.basis=inputY →
      LiveFlags (Q6EndpointCell.ports w sign) false false false s.basis →
      CleanExcept ((Q6EndpointCell.ports w sign).carry.take 254) retired s.basis →
      (run bodyProgram m s).phase=s.phase ∧
      PairFrame (Q6EndpointCell.ports w sign).r (Q6EndpointCell.ports w sign).y s.basis
        (outputR (!s.basis sign)) outputY (run bodyProgram m s).basis) :
    Triple (PairFrame (Q6EndpointCell.ports w sign).r (Q6EndpointCell.ports w sign).y origin inputR inputY)
      program (PairFrame (Q6EndpointCell.ports w sign).r (Q6EndpointCell.ports w sign).y origin
        (outputR (origin sign)) outputY) := by
  let L := Q6EndpointCell.ports w sign
  have cl := Q6EndpointCell.clean_work w sign origin clean
  have signAway := BalancedCircuit.flagAway L hn L.sign (by simp)
  have sr : L.sign∉L.r := fun h => signAway (by simp [h])
  have sy : L.sign∉L.y := fun h => signAway (by simp [h])
  intro s m input
  let u := run [.X L.sign] [] s
  have uf (q : Wire) (hq : q≠L.sign) : u.basis q=s.basis q := by simp [u,run,writeBit,hq]
  have ug : u.basis L.sign= !origin sign := by
    simp only [u,run,writeBit,Function.update_self,input.2.2 L.sign sr sy]
    rfl
  have rv : regValue L.r u.basis=inputR :=
    (regValue_congr _ _ _ (fun q hq => uf q (fun e => sr (e ▸ hq)))).trans input.1
  have yv : regValue L.y u.basis=inputY :=
    (regValue_congr _ _ _ (fun q hq => uf q (fun e => sy (e ▸ hq)))).trans input.2.1
  have uc (q : Wire) (hq : q∈work L) : u.basis q=false := by
    have a := work_outside L hn q hq
    exact (uf q a.2.2).trans ((input.2.2 q a.1 a.2.1).trans (cl q hq))
  have flags : LiveFlags L false false false u.basis :=
    ⟨uc _ (by simp [work]),uc _ (by simp [work]),uc _ (by simp [work])⟩
  have carry : CleanExcept (L.carry.take 254) retired u.basis := by
    intro q hq qr
    exact uc q (by simp [work,List.mem_of_mem_take hq])
  have body := kernel u m rv yv flags carry
  let v := run bodyProgram m u
  let t := run [.X L.sign] [] v
  have tf (q : Wire) (hq : q≠L.sign) : t.basis q=v.basis q := by simp [t,run,writeBit,hq]
  have outside (q : Wire) (hr : q∉L.r) (hy : q∉L.y) : t.basis q=s.basis q := by
    by_cases e : q=L.sign
    · subst q
      have vs : v.basis L.sign=u.basis L.sign := body.2.2.2 L.sign sr sy
      calc
        t.basis L.sign= !v.basis L.sign := by simp [t,run,writeBit]
        _= !u.basis L.sign := congrArg Bool.not vs
        _=s.basis L.sign := by simp [u,run,writeBit]
    · exact (tf q e).trans ((body.2.2.2 q hr hy).trans (uf q e))
  have actual : run program m s=t := by
    rw [shape]
    change run ([.X L.sign]++bodyProgram++[.X L.sign]) m s=t
    rw [List.append_assoc,run_append]
    simp only [measurementCount,List.take_zero,List.drop_zero]
    rw [run_append,run_take,zero_records [.X L.sign] rfl]
  rw [actual]
  refine ⟨body.1,?_,?_,?_⟩
  · have rkeep : regValue L.r t.basis=regValue L.r v.basis :=
      regValue_congr _ _ _ (fun q hq => tf q (fun e => sr (e ▸ hq)))
    have ug' : u.basis sign= !origin sign := ug
    rw [rkeep,body.2.1,ug']
    simp only [Bool.not_not]
  · exact (regValue_congr _ _ _ (fun q hq => tf q (fun e => sy (e ▸ hq)))).trans body.2.2.1
  · intro q hr hy
    exact (outside q hr hy).trans (input.2.2 q hr hy)


theorem half_frame_from_kernel (retired : Wire) (divide : Bool) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (origin : BasisState) (clean : Q6EndpointCell.Clean w origin) (X Y : Fp) (word : Fp→Nat)
    (program bodyProgram : Program)
    (shape : program=[.X sign]++bodyProgram++[.X sign])
    (kernel : ∀(s : State)(m : List Bool),
      regValue (Q6EndpointCell.ports w sign).r s.basis=word X →
      regValue (Q6EndpointCell.ports w sign).y s.basis=word Y →
      LiveFlags (Q6EndpointCell.ports w sign) false false false s.basis →
      CleanExcept ((Q6EndpointCell.ports w sign).carry.take 254) retired s.basis →
      (run bodyProgram m s).phase=s.phase ∧
      WordFrame (Q6EndpointCell.ports w sign).r s.basis
        (word (if divide then (X+(if !s.basis sign then Y else -Y))/2
          else 2*X+(if !s.basis sign then -Y else Y))) (run bodyProgram m s).basis) :
    Triple (PairFrame (Q6EndpointCell.ports w sign).r (Q6EndpointCell.ports w sign).y origin (word X) (word Y))
      program (PairFrame (Q6EndpointCell.ports w sign).r (Q6EndpointCell.ports w sign).y origin
        (word (if divide then (X+(if origin sign then Y else -Y))/2
          else 2*X+(if origin sign then -Y else Y))) (word Y)) := by
  let L := Q6EndpointCell.ports w sign
  apply half_frame_from_pair_kernel retired w sign hn origin clean (word X) (word Y)
    (fun B => word (if divide then (X+(if B then Y else -Y))/2
      else 2*X+(if B then -Y else Y))) (word Y) program bodyProgram shape
  intro s m rv yv flags carry
  have h := kernel s m rv yv flags carry
  have dis : List.Disjoint L.r L.y := by
    have d := (List.nodup_append'.mp (L.toLayout.dataND (List.nodup_append'.mp hn).2.1)).2.2
    apply List.disjoint_left.mpr
    intro q hr hy
    exact List.disjoint_left.mp d hr (by simp [hy])
  refine ⟨h.1,h.2.1,?_,?_⟩
  · exact (regValue_congr _ _ _ (fun q hq => h.2.2 q
      (fun bad => List.disjoint_left.mp dis bad hq))).trans yv
  · intro q hr hy
    exact h.2.2 q hr
end ECDSAAdd.Entrant.DirectPass
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


/-- The record's lifetime half frame, with oddWord on both words and
exactly its original layout, retired-member and Clean hypotheses. -/
theorem half_frame (retired : Wire) (divide : Bool) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (member : retired∈((Q6EndpointCell.ports w sign).carry.take 254).drop 1)
    (origin : BasisState) (clean : Q6EndpointCell.Clean w origin) (X Y : Fp) :
    Triple (PairFrame (Q6EndpointCell.ports w sign).r (Q6EndpointCell.ports w sign).y
      origin (oddWord X) (oddWord Y)) (half retired divide w sign)
      (PairFrame (Q6EndpointCell.ports w sign).r (Q6EndpointCell.ports w sign).y origin
        (oddWord (if divide then (X+(if origin sign then Y else -Y))/2
          else 2*X+(if origin sign then -Y else Y))) (oddWord Y)) := by
  let L := Q6EndpointCell.ports w sign
  apply DirectPass.half_frame_from_kernel retired divide w sign hn origin clean X Y oddWord
    (half retired divide w sign) (if divide then forward retired L else inverse retired L) rfl
  intro s m rv yv flags carry
  have h := kernel_frame retired divide L (Q6EndpointCell.ports_widths w sign) hn member
    (oddRep X) (oddRep Y) (oddRep_bounds X) (oddRep_bounds Y) s m rv yv flags carry
  have field := kernel_field divide (!s.basis sign) X Y
  simp only [Bool.not_not] at field
  dsimp only at h
  rw [show L.sign=sign from rfl,field] at h
  exact h

end ECDSAAdd.Entrant.P1Life
end


section
namespace ECDSAAdd.Entrant.OddFullPass
open Arithmetic Secp256k1 BalancedField
def OddDomain (R : Int) : Prop := -q - 1 ≤ R ∧ R ≤ q - 1

def oddRep (x : Fp) : Int :=
  let z := centerFp x
  if z < 0 then z + q else z - q - 1

def oddWord (x : Fp) : Nat := encodeWord 256 (oddRep x)

def oddDecode (R : Int) : Fp := (R : Fp) + 1 / 2

theorem two_ne_zero : (2 : Fp) ≠ 0 := by decide

theorem q_field : (q : Fp) + 1 / 2 = 0 := by
  have eq := congrArg (fun z : Int => (z : Fp)) constants.2.1
  have qp : (2 : Fp) * (q : Fp) + 1 = 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, ZMod.natCast_self] using eq.symm
  apply mul_left_cancel₀ two_ne_zero
  calc
    (2 : Fp) * ((q : Fp) + 1 / 2) = 2 * (q : Fp) + 1 := by field_simp [two_ne_zero]
    _ = 2 * 0 := by simpa using qp

theorem oddRep_bounds (x : Fp) : OddDomain (oddRep x) := by
  have hz := centerFp_bounds x
  unfold Centered at hz
  dsimp only [oddRep, OddDomain]
  split_ifs <;> omega

theorem oddRep_field (x : Fp) : oddDecode (oddRep x) = x := by
  have hq := q_field
  dsimp only [oddDecode, oddRep]
  split_ifs
  · push_cast
    rw [add_assoc, hq, add_zero, centerFp_cast]
  · push_cast
    calc
      (centerFp x : Fp) - (q : Fp) - 1 + 1 / 2 = (centerFp x : Fp) := by
        field_simp [two_ne_zero] at hq ⊢
        linear_combination -hq
      _ = x := centerFp_cast x

theorem oddDomain_unique (R T : Int) (hr : OddDomain R) (ht : OddDomain T)
    (eq : oddDecode R = oddDecode T) : R = T := by
  have fieldEq : ((R + 1 : Int) : Fp) = ((T + 1 : Int) : Fp) := by
    simp only [oddDecode] at eq
    push_cast
    linear_combination eq
  have u := centered_cast_unique (R + 1) (T + 1)
    (by unfold OddDomain at hr; unfold Centered; omega)
    (by unfold OddDomain at ht; unfold Centered; omega) fieldEq
  omega

end ECDSAAdd.Entrant.OddFullPass

namespace ECDSAAdd.Entrant.OddFullPass.HalfConvertOdd
open Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField BalancedConvert
open OddFullPass

private theorem no_records (P : Program) (h : measurementCount P = 0) (s : State) (m n : List Bool) :
    run P m s = run P n s := by
  have h1 := run_take P m s
  have h2 := run_take P n s
  rw [h, List.take_zero] at h1 h2
  exact h1.symm.trans h2

def halfCOdd : Nat := 2 ^ 255 + 2 ^ 31 + 488

def lowCorrectionOddShort (L : BalancedConvert.Layout) : List MappedBit :=
  (List.range' 3 252).map fun i =>
    { wire := if halfCOdd.testBit i then some L.flag else none, flip := false }

def centerOdd (L : BalancedConvert.Layout) : Program :=
  [.CX (HalfConvert.lowBit L) L.flag, .CX L.flag (HalfConvert.lowBit L)] ++
    rotateRight L.word ++ [.X L.flag] ++
    mappedAdd (lowCorrectionOddShort L) (L.low.drop 3) (L.carry.take 251) L.cin ++
    [.CX L.flag L.msb, .CX L.msb L.flag]

def canonicalOdd (L : BalancedConvert.Layout) : Program :=
  [.CX L.msb L.flag, .CX L.flag L.msb] ++
    mappedSub (lowCorrectionOddShort L) (L.low.drop 3) (L.carry.take 251) L.cin ++
    [.X L.flag] ++ rotateLeft L.word ++
    [.CX L.flag (HalfConvert.lowBit L), .CX (HalfConvert.lowBit L) L.flag]

theorem lowCorrectionOddShort_length (L : BalancedConvert.Layout) :
    (lowCorrectionOddShort L).length = 252 := by
  simp [lowCorrectionOddShort]

private theorem correctionOdd_list (is : List Nat) (L : BalancedConvert.Layout) (s : BasisState) :
    mappedValue (is.map (fun i =>
      ({ wire := if halfCOdd.testBit i then some L.flag else none, flip := false } : MappedBit))) s =
    is.foldr (fun i n => (if halfCOdd.testBit i then s L.flag else false).toNat + 2 * n) 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, mappedValue, List.foldr_cons, ih]
    cases hi : halfCOdd.testBit i <;> simp [MappedBit.value, hi]

private def lowVirtualOddShort (b : Bool) : Nat :=
  (List.range' 3 252).foldr (fun i n => (if halfCOdd.testBit i then b else false).toNat + 2 * n) 0

private theorem lowVirtualOddShort_value (b : Bool) :
    lowVirtualOddShort b = if b then 268435517 else 0 := by
  cases b <;> decide

theorem lowCorrectionOddShort_value (L : BalancedConvert.Layout) (s : BasisState) :
    mappedValue (lowCorrectionOddShort L) s = if s L.flag then 268435517 else 0 := by
  rw [lowCorrectionOddShort, correctionOdd_list]
  exact lowVirtualOddShort_value _

theorem lowCorrectionOddShort_sources (L : BalancedConvert.Layout) (w : Wire)
    (hw : w ∈ mappedWires (lowCorrectionOddShort L)) : w = L.flag := by
  obtain ⟨b, hb, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  cases hf : halfCOdd.testBit i
  · simp [hf] at hw
  · simpa [hf] using hw

private theorem p_eq :
    p = 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
  norm_num [p]

private theorem q_eq :
    q = 57896044618658097711785492504343953926634992332820282019728792003954417335831 := by
  norm_num [q, p]

private theorem pow255_eq :
    (2 : Nat) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
  norm_num

private theorem pow256_eq :
    (2 : Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
  norm_num

/-- Arithmetic core of odd-word halving: `oddWord (x / 2)` is `(x / 2)` when `x` is odd,
    and `2^255 + (x / 2 + 2147484136)` when `x` is even. -/
theorem oddWord_half (x : Fp) :
    oddWord (x / 2) =
      (x.val / 2 + (if x.val % 2 = 0 then 2147484136 else 0)) % 2 ^ 255 +
        2 ^ 255 * (decide (x.val % 2 = 0)).toNat := by
  have hv : x.val < p := ZMod.val_lt x
  have hhalf := HalfConvert.half_val x
  have hp := p_eq
  have hq := q_eq
  have h255 := pow255_eq
  have h256 := pow256_eq
  unfold oddWord oddRep
  have hcenter : centerFp (x / 2) =
      if x.val % 2 = 0 then ((x.val / 2 : Nat) : Int) else ((x.val / 2 : Nat) : Int) - q := by
    unfold centerFp
    rw [hhalf]
    by_cases he : x.val % 2 = 0
    · rw [if_pos he, if_pos he]
      have hle : ((x.val / 2 : Nat) : Int) ≤ q := by omega
      simp only [hle, if_true]
    · rw [if_neg he, if_neg he]
      have hgt : ¬ (((x.val + p) / 2 : Nat) : Int) ≤ q := by omega
      simp only [hgt, if_false]
      omega
  rw [hcenter]
  by_cases he : x.val % 2 = 0
  · rw [if_pos he]
    have hnn : ¬ (((x.val / 2 : Nat) : Int) < 0) := by omega
    rw [if_neg hnn]
    have enc := BalancedFold.encode_shift 256 (((x.val / 2 : Nat) : Int) - q - 1) (by omega)
    have hneg : ((x.val / 2 : Nat) : Int) - q - 1 < 0 := by omega
    rw [if_pos hneg] at enc
    have hsmall : x.val / 2 + 2147484136 < 2 ^ 255 := by omega
    simp only [he, if_true, decide_true, Bool.toNat_true, Nat.mul_one, Nat.mod_eq_of_lt hsmall]
    omega
  · rw [if_neg he]
    have hlt : ((x.val / 2 : Nat) : Int) - q < 0 := by omega
    rw [if_pos hlt]
    have hsimp : ((x.val / 2 : Nat) : Int) - q + q = ((x.val / 2 : Nat) : Int) := by omega
    rw [hsimp]
    have enc := BalancedFold.encode_shift 256 ((x.val / 2 : Nat) : Int) (by omega)
    have hnn : ¬ (((x.val / 2 : Nat) : Int) < 0) := by omega
    rw [if_neg hnn] at enc
    have hsmall : x.val / 2 < 2 ^ 255 := by omega
    simp only [he, if_false, decide_false, Bool.toNat_false, Nat.mul_zero, Nat.add_zero,
      Nat.mod_eq_of_lt hsmall]
    omega


def convWork (L : BalancedConvert.Layout) : List Wire := L.flag :: L.cin :: L.carry.take 254

private theorem cx_swap_run (a b : Wire) (hab : a ≠ b) (s : State) (hb : s.basis b = false) :
    let t := run [.CX a b, .CX b a] [] s
    t.phase = s.phase ∧ t.basis b = s.basis a ∧ t.basis a = false ∧
    (∀ q, q ≠ a → q ≠ b → t.basis q = s.basis q) := by
  dsimp only
  simp only [run, writeBit, Function.update_apply]
  refine ⟨trivial, ?_, ?_, ?_⟩
  · simp [hab.symm, hb]
  · simp [hab, hb]
  · intro q hqa hqb; simp [hqa, hqb]

private theorem x_gate_run (w : Wire) (s : State) :
    let t := run [.X w] [] s
    t.phase = s.phase ∧ t.basis w = !s.basis w ∧ (∀ q, q ≠ w → t.basis q = s.basis q) := by
  dsimp only
  simp only [run, writeBit, Function.update_apply]
  exact ⟨trivial, by simp, fun q hq => by simp [hq]⟩

private theorem work_not_word (L : BalancedConvert.Layout) (hn : L.wires.Nodup) :
    ∀ q ∈ convWork L, q ∉ L.word := by
  intro q hq hw
  have h1 : (L.word ++ convWork L).Nodup := by
    apply List.nodup_iff_count.mpr; intro x
    have hc := List.nodup_iff_count.mp hn x
    simp only [BalancedConvert.Layout.wires, BalancedConvert.Layout.word, convWork,
      List.count_append, List.count_cons] at hc ⊢
    have htk := (List.take_sublist 254 L.carry).count_le x
    omega
  exact (List.nodup_append'.mp h1).2.2 hw hq

private theorem regValue_take3_drop3 (xs : List Wire) (h3 : 3 ≤ xs.length) (b : BasisState) :
    regValue xs b = regValue (xs.take 3) b + 8 * regValue (xs.drop 3) b := by
  have hsp : xs = xs.take 3 ++ xs.drop 3 := (List.take_append_drop 3 xs).symm
  conv_lhs => rw [hsp]
  rw [regValue_append, List.length_take, Nat.min_eq_left h3]; rfl

/-- Semantic correctness of `centerOdd`: canonical `x.val` to `oddWord (x / 2)`. -/
theorem centerOdd_correct (L : BalancedConvert.Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (x : Fp) (s : State) (m : List Bool) (hx : regValue L.word s.basis = x.val)
    (hc : ∀ q ∈ convWork L, s.basis q = false) :
    let t := run (centerOdd L) m s
    t.phase = s.phase ∧ regValue L.word t.basis = oddWord (x / 2) ∧
    (∀ q ∈ convWork L, t.basis q = false) ∧ (∀ q, q ∉ L.word → t.basis q = s.basis q) := by
  have hxv : x.val < p := ZMod.val_lt x
  have hp := p_eq
  have h255 := pow255_eq
  have hflag : s.basis L.flag = false := hc _ (by simp [convWork])
  have hcin : s.basis L.cin = false := hc _ (by simp [convWork])
  have hnd : (L.flag :: L.cin :: (L.word ++ L.carry.take 254)).Nodup := by
    apply List.nodup_iff_count.mpr; intro q
    have hc0 := List.nodup_iff_count.mp hn q
    simp only [BalancedConvert.Layout.wires, BalancedConvert.Layout.word, List.count_cons,
      List.count_append] at hc0 ⊢
    have htk := (List.take_sublist 254 L.carry).count_le q
    omega
  have hwnd : L.word.Nodup := (List.nodup_append'.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  have hlowNd0 : L.low.Nodup := (List.nodup_append'.mp (by simpa [BalancedConvert.Layout.word] using hwnd)).1
  have hflagWord : L.flag ∉ L.word := work_not_word L hn L.flag (by simp [convWork])
  have hmsbLow : L.msb ∉ L.low := by
    rw [BalancedConvert.Layout.word] at hwnd
    exact fun h => (List.nodup_append'.mp hwnd).2.2 h (by simp)
  have hfm : L.flag ≠ L.msb := fun e => hflagWord (by simp [BalancedConvert.Layout.word, e])
  rcases hlowS : L.low with _ | ⟨a, restLow⟩
  · have := hw.1; rw [hlowS] at this; contradiction
  have hlowBit : HalfConvert.lowBit L = a := by simp [HalfConvert.lowBit, hlowS]
  have hwordS : L.word = a :: (restLow ++ [L.msb]) := by simp [BalancedConvert.Layout.word, hlowS]
  have haWord : a ∈ L.word := by rw [hwordS]; simp
  have hfa : a ≠ L.flag := fun e => hflagWord (e ▸ haWord)
  have haRest : a ∉ restLow ++ [L.msb] := by
    rw [hwordS] at hwnd; exact (List.nodup_cons.mp hwnd).1
  let st1 := run [.CX a L.flag, .CX L.flag a] [] s
  let st2 := run (rotateRight L.word) [] st1
  let st2x := run [.X L.flag] [] st2
  let st3 := run (mappedAdd (lowCorrectionOddShort L) (L.low.drop 3) (L.carry.take 251) L.cin) m st2x
  let st4 := run [.CX L.flag L.msb, .CX L.msb L.flag] [] st3
  have hrun : run (centerOdd L) m s = st4 := by
    have hmc4 : measurementCount [.CX L.flag L.msb, .CX L.msb L.flag] = 0 := rfl
    simp only [centerOdd, hlowBit, List.append_assoc, run_append, run_take,
      (rotate_counts L.word).2.1, measurementCount, Nat.add_zero, List.drop_zero,
      st4, st3, st2x, st2, st1]
    rw [no_records [.CX L.flag L.msb, .CX L.msb L.flag] hmc4 _ _ []]
    rfl
  rw [hrun]
  let R := regValue (restLow ++ [L.msb]) s.basis
  have hxvSplit : x.val = (if s.basis a then 1 else 0) + 2 * R := by rw [← hx, hwordS]; rfl
  have hs1 : st1.phase = s.phase ∧ st1.basis L.flag = s.basis a ∧ st1.basis a = false ∧
      (∀ q, q ≠ a → q ≠ L.flag → st1.basis q = s.basis q) :=
    cx_swap_run a L.flag hfa s hflag
  have hv1 : regValue L.word st1.basis = 2 * R := by
    rw [hwordS]
    change (if st1.basis a then 1 else 0) + 2 * regValue (restLow ++ [L.msb]) st1.basis = 2 * R
    rw [hs1.2.2.1]
    have hrest : regValue (restLow ++ [L.msb]) st1.basis = R :=
      regValue_congr _ _ _ (fun q hq => hs1.2.2.2 q (fun e => haRest (e ▸ hq))
        (fun e => hflagWord (by rw [hwordS]; simp [e ▸ hq])))
    rw [hrest]; simp
  have hr2 := rotateRight_spec L.word hwnd (2 * R) (by omega) st1 [] hv1
  have hf2 := (rotate_frame L.word st1 []).2.1
  have hv2 : regValue L.word st2.basis = R := by
    have h := hr2.2; change regValue L.word st2.basis = 2 * R / 2 at h; omega
  have hmsb2 : st2.basis L.msb = false := by
    have hsp : regValue L.word st2.basis = regValue L.low st2.basis + 2 ^ 255 * (if st2.basis L.msb then 1 else 0) := by
      simp only [BalancedConvert.Layout.word, regValue_append, hw.1]; simp [regValue, Nat.mul_comm]
    cases hm : st2.basis L.msb
    · rfl
    · rw [hm, hv2] at hsp; simp at hsp; omega
  have hlow2 : regValue L.low st2.basis = R := by
    have hsp : regValue L.word st2.basis = regValue L.low st2.basis + 2 ^ 255 * (if st2.basis L.msb then 1 else 0) := by
      simp only [BalancedConvert.Layout.word, regValue_append, hw.1]; simp [regValue, Nat.mul_comm]
    rw [hv2, hmsb2] at hsp; simp at hsp; omega
  have hx2 := x_gate_run L.flag st2
  have hflag2x : st2x.basis L.flag = !s.basis a := by
    rw [hx2.2.1, hf2 L.flag hflagWord, hs1.2.1]
  have hlow2x : regValue L.low st2x.basis = R :=
    (regValue_congr _ _ _ (fun q hq => hx2.2.2 q (fun e => hflagWord (by simp [BalancedConvert.Layout.word, e ▸ hq])))).trans hlow2
  have hmsb2x : st2x.basis L.msb = false := (hx2.2.2 L.msb hfm.symm).trans hmsb2
  have hclean2x : ∀ q ∈ L.carry.take 251, st2x.basis q = false := by
    intro q hq
    have hq254 : q ∈ L.carry.take 254 :=
      (List.take_sublist_take_left (show 251 ≤ 254 by decide)).subset hq
    have qf : q ≠ L.flag := fun e => (List.nodup_cons.mp hnd).1 (by simp [e ▸ hq254])
    have qw : q ∉ L.word := work_not_word L hn q (by simp [convWork, hq254])
    have qa : q ≠ a := fun e => qw (e ▸ haWord)
    rw [hx2.2.2 q qf, hf2 q qw, hs1.2.2.2 q qa qf]
    exact hc q (by simp [convWork, hq254])
  have hcin2x : st2x.basis L.cin = false := by
    have cf : L.cin ≠ L.flag := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    have cw : L.cin ∉ L.word := work_not_word L hn L.cin (by simp [convWork])
    have ca : L.cin ≠ a := fun e => cw (e ▸ haWord)
    rw [hx2.2.2 _ cf, hf2 _ cw, hs1.2.2.2 _ ca cf, hcin]
  have hlowNd : (L.cin :: (L.low.drop 3 ++ L.carry.take 251)).Nodup := by
    refine (List.nodup_cons.mp hnd).2.sublist ?_
    refine List.Sublist.cons₂ _ (List.Sublist.append ?_ (List.take_sublist_take_left (by decide)))
    exact (List.drop_sublist 3 L.low).trans (by simp [BalancedConvert.Layout.word])
  have hsrcAway : ∀ q ∈ mappedWires (lowCorrectionOddShort L), q ∉ L.cin :: (L.low.drop 3 ++ L.carry.take 251) := by
    intro q hq bad
    rw [lowCorrectionOddShort_sources L q hq] at bad
    have hsub : (L.cin :: (L.low.drop 3 ++ L.carry.take 251)).Sublist (L.cin :: (L.word ++ L.carry.take 254)) :=
      List.Sublist.cons₂ _ (List.Sublist.append
        ((List.drop_sublist 3 L.low).trans (by simp [BalancedConvert.Layout.word]))
        (List.take_sublist_take_left (by decide)))
    exact (List.nodup_cons.mp hnd).1 (hsub.subset bad)
  have hp3 := mappedAdd_correct (lowCorrectionOddShort L) (L.low.drop 3) (L.carry.take 251) L.cin
    hlowNd hsrcAway (by rw [lowCorrectionOddShort_length, List.length_drop, hw.1])
    (by simp [List.length_take, List.length_drop, hw.1, hw.2])
    st2x m hclean2x
  have htake3Disj : ∀ q ∈ L.low.take 3, q ∉ L.low.drop 3 := by
    have hsp := List.take_append_drop 3 L.low
    rw [← hsp] at hlowNd0
    exact (List.nodup_append'.mp hlowNd0).2.2
  have hlo3Lt : regValue (L.low.take 3) st2x.basis < 8 := by
    have h := regValue_lt (L.low.take 3) st2x.basis
    rw [List.length_take, Nat.min_eq_left (by rw [hw.1]; omega)] at h; exact h
  have hsplit2x : R = regValue (L.low.take 3) st2x.basis + 8 * regValue (L.low.drop 3) st2x.basis := by
    rw [← hlow2x]; exact regValue_take3_drop3 L.low (by rw [hw.1]; omega) st2x.basis
  have hv3 : regValue L.low st3.basis = (if !s.basis a then 2147484136 else 0) + R := by
    rw [regValue_take3_drop3 L.low (by rw [hw.1]; omega) st3.basis]
    have hlo3Eq : regValue (L.low.take 3) st3.basis = regValue (L.low.take 3) st2x.basis :=
      regValue_congr _ _ _ (fun q hq => hp3.2.1 q (htake3Disj q hq))
    rw [hlo3Eq, hp3.2.2, lowCorrectionOddShort_value, hflag2x, hcin2x, List.length_drop, hw.1]
    have h252 : (2 : Nat) ^ 252 = 7237005577332262213973186563042994240829374041602535252466099000494570602496 := by norm_num
    cases hk : s.basis a <;> simp only [hk, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true, Bool.toNat_false, Nat.add_zero, Nat.zero_add] at hxvSplit ⊢ <;> omega
  have hflag3 : st3.basis L.flag = !s.basis a :=
    (hp3.2.1 _ (fun h => hflagWord (by simp [BalancedConvert.Layout.word, List.mem_of_mem_drop h]))).trans hflag2x
  have hmsb3 : st3.basis L.msb = false :=
    (hp3.2.1 _ (fun h => hmsbLow (List.mem_of_mem_drop h))).trans hmsb2x
  have hs4 : st4.phase = st3.phase ∧ st4.basis L.msb = st3.basis L.flag ∧ st4.basis L.flag = false ∧
      (∀ q, q ≠ L.flag → q ≠ L.msb → st4.basis q = st3.basis q) :=
    cx_swap_run L.flag L.msb hfm st3 hmsb3
  have hlow4 : regValue L.low st4.basis = regValue L.low st3.basis :=
    regValue_congr _ _ _ (fun q hq => hs4.2.2.2 q
      (fun e => hflagWord (by simp [BalancedConvert.Layout.word, e ▸ hq]))
      (fun e => hmsbLow (e ▸ hq)))
  have hframe : ∀ q, q ∉ L.word → st4.basis q = s.basis q := by
    intro q hq
    by_cases qf : q = L.flag
    · subst q; rw [hs4.2.2.1, hflag]
    · have qa : q ≠ a := fun e => hq (e ▸ haWord)
      have qm : q ≠ L.msb := fun e => hq (by simp [BalancedConvert.Layout.word, e])
      have ql : q ∉ L.low.drop 3 := fun h => hq (by simp [BalancedConvert.Layout.word, List.mem_of_mem_drop h])
      rw [hs4.2.2.2 q qf qm, hp3.2.1 q ql,
        hx2.2.2 q qf,
        hf2 q hq, hs1.2.2.2 q qa qf]
  refine ⟨hs4.1.trans (hp3.1.trans (hr2.1.trans hs1.1)), ?_,
    fun q hq => (hframe q (work_not_word L hn q hq)).trans (hc q hq), hframe⟩
  have hsp : regValue L.word st4.basis = regValue L.low st4.basis + 2 ^ 255 * (if st4.basis L.msb then 1 else 0) := by
    simp only [BalancedConvert.Layout.word, regValue_append, hw.1]; simp [regValue, Nat.mul_comm]
  rw [hsp, hlow4, hv3, hs4.2.1, hflag3, oddWord_half]
  cases hk : s.basis a
  · have he : x.val % 2 = 0 := by simp [hk] at hxvSplit; omega
    have hdiv : x.val / 2 = R := by simp [hk] at hxvSplit; omega
    simp only [hk, Bool.not_false, he, if_true, decide_true, Bool.toNat_true, Nat.mul_one, hdiv]
    have hsm : R + 2147484136 < 2 ^ 255 := by simp [hk] at hxvSplit; omega
    rw [Nat.mod_eq_of_lt hsm]; omega
  · have ho : ¬ (x.val % 2 = 0) := by simp [hk] at hxvSplit; omega
    have hdiv : x.val / 2 = R := by simp [hk] at hxvSplit; omega
    simp only [hk, Bool.not_true, ho, Bool.false_eq_true, if_false, decide_false,
      Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.zero_add, hdiv]
    have hsm : R < 2 ^ 255 := by simp [hk] at hxvSplit; omega
    rw [Nat.mod_eq_of_lt hsm]


end ECDSAAdd.Entrant.OddFullPass.HalfConvertOdd
end

end OddCellSection

/-! ### P1Certs -/
section P1CertsSection

/-
  Algebraic resource, physicality, support, and gate-slot certificates for `P1Life`
  (`forward`, `inverse`, `half`), adapted from Apache-2.0 `MainP1.lean` (`cryptography.consulting`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open ECDSAAdd ECDSAAdd.Frontier



namespace ECDSAAdd.Entrant.P1Life
end ECDSAAdd.Entrant.P1Life
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def junctionXorBits (n k msb : Nat) : List MappedBit :=
  (List.range n).map fun i => ⟨some msb,k.testBit i⟩


theorem junction_xor_sources (n k msb q : Nat)
    (hq : q∈mappedWires (junctionXorBits n k msb)) : q=msb := by
  simp only [junctionXorBits,mappedWires,List.flatMap_map,List.mem_flatMap] at hq
  obtain ⟨i,hi,hq⟩ := hq
  simpa using hq











end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_filter_length (xs : List Wire) (retired : Wire)
    (nd : xs.Nodup) (member : retired∈xs) :
    (xs.filter (fun q => q != retired)).length+1=xs.length := by
  induction xs with
  | nil => simp at member
  | cons a xs ih =>
    have hn := List.nodup_cons.mp nd
    by_cases eq : a=retired
    · subst a
      have same : xs.filter (fun q => q != retired)=xs := by
        apply List.filter_eq_self.mpr
        intro q hq
        simp only [bne_iff_ne]
        intro e
        exact hn.1 (e ▸ hq)
      simp [same]
    · have mem : retired∈xs := by simpa [Ne.symm eq] using member
      have h := ih hn.2 mem
      simp [eq,h]


theorem recode_y_shape (retired : Wire) (toOdd : Bool) (L : Layout) (hw : L.Widths) :
    recode retired toOdd L L.y=
      if toOdd then mappedAdd (junctionXorBits L.ylow.length (2*BiasedCircuit.jh) L.ymsb)
        L.ylow (recodeBank retired L) L.lower++[.X L.ymsb]
      else [.X L.ymsb]++mappedSub (junctionXorBits L.ylow.length (2*BiasedCircuit.jh) L.ymsb)
        L.ylow (recodeBank retired L) L.lower := by
  have take : L.y.take 255=L.ylow := by
    change (L.ylow++[L.ymsb]).take 255=L.ylow
    rw [←hw.2.1,List.take_left]
  have top : L.y.getD 255 0=L.ymsb := by
    change (L.ylow++[L.ymsb]).getD 255 0=L.ymsb
    rw [List.getD_append_right _ _ _ _ (by rw [hw.2.1]),hw.2.1]
    simp
  simp only [recode,take,top,hw.2.1]
  rfl


theorem recode_bank_length (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    (recodeBank retired L).length=254 := by
  have nd : (L.carry.take 254).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
    have lim := (List.take_sublist 254 L.carry).count_le q
    simp only [List.count_cons,List.count_append,List.count_nil] at h
    omega
  have h := junction_filter_length (L.carry.take 254) retired nd member
  have len : (L.carry.take 254).length=254 := by simp [List.length_take,hw.2.2]
  simp only [recodeBank,List.length_append,List.length_singleton]
  omega


theorem recode_y_nodup (retired : Wire) (L : Layout) (hn : L.wires.Nodup) :
    (L.ymsb::L.lower::(L.ylow++recodeBank retired L)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) q
  have a := (List.filter_sublist (p := fun w => w != retired) (l := L.carry.take 254)).count_le q
  have b := (List.take_sublist 254 L.carry).count_le q
  simp only [recodeBank,BalancedCleanup.Layout.y,List.count_cons,List.count_append,List.count_nil] at h ⊢
  omega


end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem p1_head_counts (a b cin c : Wire) :
    toffoliCount (majority a b cin c)=1 ∧ measurementCount (majority a b cin c)=0 ∧
    toffoliCount (eraseCarry a b cin c)=0 ∧ measurementCount (eraseCarry a b cin c)=1 ∧
    toffoliCount (orMajor a b c)=1 ∧ measurementCount (orMajor a b c)=0 ∧
    toffoliCount (orErase a b c)=0 ∧ measurementCount (orErase a b c)=1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem p1_compare_chain_counts (erase : Bool) (xs ys cs : List Wire) (cin target : Wire)
    (hl : xs.length=ys.length) (hc : cs.length+1=ys.length) :
    toffoliCount (Q6LifetimeResearch.compareChain erase xs ys cs cin target)=
      cs.length+(if erase then 0 else 1) ∧
    measurementCount (Q6LifetimeResearch.compareChain erase xs ys cs cin target)=
      cs.length+(if erase then 1 else 0) := by
  induction ys generalizing xs cs cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases xs with
    | nil => simp at hl
    | cons a as =>
      cases bs with
      | nil =>
        have az : as=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        have cz : cs=[] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst as cs
        cases erase <;>
          simp [Q6LifetimeResearch.compareChain,Q6LifetimeResearch.compareLeaf,majority,eraseCarry,
            toffoliCount,measurementCount]
      | cons b' bs =>
        cases as with
        | nil => simp at hl
        | cons a' as =>
          cases cs with
          | nil => simp at hc
          | cons c cs =>
            have step := ih (a'::as) cs c (by simpa using hl) (by simpa using hc)
            have head := p1_head_counts a b cin c
            simp only [Q6LifetimeResearch.compareChain,toffoliCount_append,measurementCount_append,
              step.1,step.2,head.1,head.2.1,head.2.2.1,head.2.2.2.1,List.length_cons]
            omega


theorem p1_add_top_counts (xs ys cs : List Wire) (cin : Wire)
    (hy : ys.length=xs.length) (hc : cs.length+2=xs.length) :
    toffoliCount (Q6LifetimeResearch.addTop xs ys cs cin)=cs.length ∧
    measurementCount (Q6LifetimeResearch.addTop xs ys cs cin)=cs.length+1 := by
  induction cs generalizing xs ys cin with
  | nil =>
    cases xs with
    | nil => simp at hc
    | cons a xs =>
      cases xs with
      | nil => simp at hc
      | cons a' as =>
        have az : as=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at hc; omega)
        subst as
        cases ys with
        | nil => simp at hy
        | cons b ys =>
          cases ys with
          | nil => simp at hy
          | cons z zs =>
            have zz : zs=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at hy; omega)
            subst zs
            exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases xs with
    | nil => simp at hc
    | cons a xs =>
      cases xs with
      | nil => simp at hc
      | cons a' as =>
        cases as with
        | nil => simp at hc
        | cons a'' as =>
          cases ys with
          | nil => simp at hy
          | cons b ys =>
            cases ys with
            | nil => simp at hy
            | cons b' bs =>
              cases bs with
              | nil => simp at hy
              | cons b'' bs =>
                have step := ih (a'::a''::as) (b'::b''::bs) c (by simpa using hy) (by simpa using hc)
                have head := p1_head_counts a b cin c
                simp only [Q6LifetimeResearch.addTop,toffoliCount_append,measurementCount_append,
                  step.1,step.2,head.1,head.2.1,head.2.2.1,head.2.2.2.1,
                  toffoliCount,measurementCount,List.length_cons]
                omega

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem p1_active_length (L : Layout) (hw : L.Widths) :
    ((Q6Structural.q6Carry L).take 255).length=255 := by
  simp [Q6Structural.q6Carry,List.length_take,hw.2.2]


theorem p1_short_counts (L : Layout) (hw : L.Widths) (k : Nat) :
    toffoliCount (shortConstAdd L k)=251 ∧ measurementCount (shortConstAdd L k)=251 := by
  have lowlen : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have h := literalConstAdd_counts (L.low.drop 3) (L.carry.take 251) (L.low.getD 2 0) L.one (k/8)
    (by simp [List.length_take,List.length_drop,hw.2.2,lowlen])
  simpa [shortConstAdd,List.length_drop,lowlen,toffoliCount,measurementCount] using h


theorem junction_fold_counts (oddMode sub : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    let cell := if oddMode then (if sub then unfoldStep retired L else fold retired L)
      else (if sub then Q6LifetimeResearch.unfoldStep retired L else Q6LifetimeResearch.fold retired L)
    toffoliCount cell=255 ∧ measurementCount cell=255 := by
  have lowlen : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have bits : (ShortBiasedFold.lowBits L).length=L.low.length := by
    rw [ShortBiasedFold.lowBits_length,lowlen]
  have carry : (L.carry.take 254).length+1=L.low.length := by simp [List.length_take,hw.2.2,lowlen]
  have a := mappedAdd_counts (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one bits carry
  have b := mappedSub_counts (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one bits carry
  rw [lowlen] at a b
  cases oddMode <;> cases sub <;>
    simp only [fold,unfoldStep,Q6LifetimeResearch.fold,Q6LifetimeResearch.unfoldStep,Bool.false_eq_true,if_false,if_true,Q6LifetimeResearch.move,
      toffoliCount_append,measurementCount_append,(renameProgram_counts _ _).1,(renameProgram_counts _ _).2,
      a.1,a.2,b.1,b.2,toffoliCount,measurementCount] <;> exact ⟨True.intro,True.intro⟩


theorem junction_raw_add_counts (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (if oddMode then rawAdd retired L else Q6LifetimeResearch.rawAdd retired L)=256 ∧ measurementCount (if oddMode then rawAdd retired L else Q6LifetimeResearch.rawAdd retired L)=255 := by
  have lowlen : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have clen := p1_active_length L hw
  have h := CoherentTail.addPrefix_counts (L.ylow.drop 1) (L.low.drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1) L.ymsb L.rmsb L.one
    (((Q6Structural.q6Carry L).take 255).getD 0 0)
    (by simp [List.length_drop,lowlen,hw.2.1]) (by simp [List.length_drop,clen,hw.2.1])
  simp only [List.length_drop,hw.2.1] at h
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true,rawAdd,Q6LifetimeResearch.rawAdd,toffoliCount_append,measurementCount_append,Q6LifetimeResearch.move,
    (renameProgram_counts _ _).1,(renameProgram_counts _ _).2,h.1,h.2,
    (signComplement_counts L.sign L.y).1,(signComplement_counts L.sign L.y).2,
    toffoliCount_reverse,measurementCount_reverse,orMajor,orErase,majority,eraseCarry,toffoliCount,measurementCount]
    exact ⟨True.intro,True.intro⟩


theorem junction_compare_counts (exchange erase : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (if exchange then compare retired erase L else Q6LifetimeResearch.compare retired erase L)=(if erase then 255 else 256) ∧
    measurementCount (if exchange then compare retired erase L else Q6LifetimeResearch.compare retired erase L)=(if erase then 256 else 255) := by
  have width := BalancedCleanup.widths L.toLayout hw
  let A := if exchange then L.r else L.y
  let B := if exchange then L.y else L.r
  have alen : A.length=256 := by cases exchange <;> simp [A,width.2.1,width.2.2.1]
  have blen : B.length=256 := by cases exchange <;> simp [B,width.2.1,width.2.2.1]
  have clen := p1_active_length L hw
  have h := p1_compare_chain_counts erase (A.drop 1) (B.drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0) L.parity
    (by simp [List.length_drop,alen,blen])
    (by simp [List.length_drop,clen,blen])
  simp only [List.length_drop,clen] at h
  cases exchange
  all_goals
    dsimp only [A,B] at h
    simp only [Bool.false_eq_true,if_false,if_true] at h
    simp only [compare,Q6LifetimeResearch.compare,Bool.false_eq_true,if_false,if_true,toffoliCount_append,measurementCount_append,Q6LifetimeResearch.move,
    (renameProgram_counts _ _).1,(renameProgram_counts _ _).2,h.1,h.2,
    (notRegister_counts (L.one::L.y)).1,(notRegister_counts (L.one::L.y)).2,
    (notRegister_counts (L.one::L.r)).1,(notRegister_counts (L.one::L.r)).2,
    majority,eraseCarry,toffoliCount,measurementCount]
    cases erase <;> norm_num


theorem junction_raw_sub_counts (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (if oddMode then rawSub retired L else Q6LifetimeResearch.rawSubTail retired L)=255 ∧ measurementCount (if oddMode then rawSub retired L else Q6LifetimeResearch.rawSubTail retired L)=256 := by
  have width := BalancedCleanup.widths L.toLayout hw
  have clen := p1_active_length L hw
  have slen : (GuardCompression.source L).length=257 := by
    simp [GuardCompression.source,BalancedCleanup.Layout.y,hw.2.1]
  have tlen : (rawTarget L).length=257 := by simp [rawTarget,width.2.1]
  have h := p1_add_top_counts ((GuardCompression.source L).drop 1) ((rawTarget L).drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0)
    (by simp [List.length_drop,slen,tlen]) (by simp [List.length_drop,slen,clen])
  simp only [List.length_drop,clen] at h
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true,rawSub,Q6LifetimeResearch.rawSubTail,toffoliCount_append,measurementCount_append,Q6LifetimeResearch.move,
    (renameProgram_counts _ _).1,(renameProgram_counts _ _).2,h.1,h.2,
    (signComplement_counts L.sign L.y).1,(signComplement_counts L.sign L.y).2,
    (notRegister_counts (rawTarget L)).1,(notRegister_counts (rawTarget L)).2,
    orMajor,orErase,majority,eraseCarry,toffoliCount,measurementCount]
    exact ⟨True.intro,True.intro⟩


theorem p1_fold_counts (sub : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    let cell := if sub then unfoldStep retired L else fold retired L
    toffoliCount cell=255 ∧ measurementCount cell=255 :=
  junction_fold_counts true sub retired L hw


theorem p1_raw_add_counts (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (rawAdd retired L)=256 ∧ measurementCount (rawAdd retired L)=255 :=
  junction_raw_add_counts true retired L hw


theorem p1_compare_counts (erase : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (compare retired erase L)=(if erase then 255 else 256) ∧
    measurementCount (compare retired erase L)=(if erase then 256 else 255) :=
  junction_compare_counts true erase retired L hw


theorem p1_raw_sub_counts (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (rawSub retired L)=255 ∧ measurementCount (rawSub retired L)=256 :=
  junction_raw_sub_counts true retired L hw

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem p1_sign_view_counts (L : Layout) :
    toffoliCount (BalancedCleanup.prepareSign L.toLayout)=0 ∧
    measurementCount (BalancedCleanup.prepareSign L.toLayout)=0 := by
  simp only [BalancedCleanup.prepareSign,toffoliCount_append,measurementCount_append,
    (signComplement_counts L.lower L.r).1,(signComplement_counts L.lower L.r).2,
    toffoliCount,measurementCount]
  exact ⟨True.intro,True.intro⟩


theorem junction_compare_view_counts (oddMode : Bool) (L : Layout) :
    toffoliCount (if oddMode then prepareCompare L else BalancedCleanup.prepareCompare L.toLayout)=0 ∧ measurementCount (if oddMode then prepareCompare L else BalancedCleanup.prepareCompare L.toLayout)=0 := by
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true,prepareCompare,BalancedCleanup.prepareCompare,toffoliCount_append,measurementCount_append,
    (rotate_counts L.r).2.2.1,(rotate_counts L.r).2.2.2,
    (signComplement_counts L.sign L.y).1,(signComplement_counts L.sign L.y).2,
    (signComplement_counts L.lower L.y).1,(signComplement_counts L.lower L.y).2,
    toffoliCount,measurementCount]
    exact ⟨True.intro,True.intro⟩


theorem p1_compare_view_counts (L : Layout) :
    toffoliCount (prepareCompare L)=0 ∧ measurementCount (prepareCompare L)=0 :=
  junction_compare_view_counts true L


theorem p1_unbias_view_counts (L : Layout) :
    toffoliCount (BiasedInverse.unbiasView L)=0 ∧ measurementCount (BiasedInverse.unbiasView L)=0 := by
  have h := p1_sign_view_counts L
  simp only [BiasedInverse.unbiasView,toffoliCount_append,measurementCount_append,
    toffoliCount_reverse,measurementCount_reverse,h.1,h.2,toffoliCount,measurementCount]
  exact ⟨True.intro,True.intro⟩


theorem forward_counts (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (forward retired L)=1017 ∧ measurementCount (forward retired L)=1017 := by
  have a := p1_raw_add_counts retired L hw
  have b := p1_fold_counts false retired L hw
  have c := p1_compare_counts true retired L hw
  have d := p1_short_counts L hw h.toNat
  have ps := p1_sign_view_counts L
  have pc := p1_compare_view_counts L
  have rot := rotate_counts (rawTarget L)
  simp only [Bool.false_eq_true,if_false,if_true] at b c
  simp only [forward,toffoliCount_append,measurementCount_append,toffoliCount_reverse,measurementCount_reverse,
    Q6LifetimeResearch.move,(renameProgram_counts _ _).1,(renameProgram_counts _ _).2,
    a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,ps.1,ps.2,pc.1,pc.2,rot.1,rot.2.1,
    p1Seed,OneReuse.newPrepare,BiasedCircuit.flipBias,exposure,toffoliCount,measurementCount]
  exact ⟨True.intro,True.intro⟩


theorem inverse_counts (retired : Wire) (L : Layout) (hw : L.Widths) :
    toffoliCount (inverse retired L)=1017 ∧ measurementCount (inverse retired L)=1017 := by
  have a := p1_short_counts L hw (encodeWord 255 (-h))
  have b := p1_compare_counts false retired L hw
  have c := p1_fold_counts true retired L hw
  have d := p1_raw_sub_counts retired L hw
  have ps := p1_sign_view_counts L
  have pc := p1_compare_view_counts L
  have ub := p1_unbias_view_counts L
  have rot := rotate_counts (rawTarget L)
  simp only [Bool.false_eq_true,if_false,if_true] at b c
  simp only [inverse,toffoliCount_append,measurementCount_append,toffoliCount_reverse,measurementCount_reverse,
    Q6LifetimeResearch.move,(renameProgram_counts _ _).1,(renameProgram_counts _ _).2,
    a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,ps.1,ps.2,pc.1,pc.2,ub.1,ub.2,rot.2.2.1,rot.2.2.2,
    exposure,toffoliCount,measurementCount]
  exact ⟨True.intro,True.intro⟩


theorem half_counts (retired : Wire) (divide : Bool) (w : Nat→Wire) (sign : Wire) :
    toffoliCount (half retired divide w sign)=1017 ∧ measurementCount (half retired divide w sign)=1017 := by
  have hw := Q6EndpointCell.ports_widths w sign
  have shape : half retired divide w sign=[.X sign]++(if divide then
      forward retired (Q6EndpointCell.ports w sign)
      else inverse retired (Q6EndpointCell.ports w sign))++[.X sign] := rfl
  rw [shape]
  cases divide
  · have hi := inverse_counts retired (Q6EndpointCell.ports w sign) hw
    simp only [Bool.false_eq_true,if_false,toffoliCount_append,measurementCount_append,hi.1,hi.2]
    exact ⟨rfl,rfl⟩
  · have hf := forward_counts retired (Q6EndpointCell.ports w sign) hw
    simp only [if_true,toffoliCount_append,measurementCount_append,hf.1,hf.2]
    exact ⟨rfl,rfl⟩

end ECDSAAdd.Entrant.P1Life

end



section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_nodup_mono (xs ys : List Wire) (nd : xs.Nodup)
    (le : ∀q,ys.count q≤xs.count q) : ys.Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have h := List.nodup_iff_count.mp nd q
  have k := le q
  omega


theorem junction_majority_support (a b cin target : Wire) :
    wires (majority a b cin target)={a,b,cin,target} := by
  ext q
  simp [majority,wires,Instr.wires]
  itauto


theorem junction_erase_support (a b cin target : Wire) :
    wires (eraseCarry a b cin target)⊆{a,b,cin,target} := by
  intro q hq
  simpa [eraseCarry,wires,Instr.wires,correctionWires,Finset.mem_insert,Finset.mem_singleton,or_assoc,or_left_comm,or_comm] using hq


theorem junction_coherent_leaf_physical (a t z cin : Wire) (nd : [a,t,z,cin].Nodup) :
    GatePhysical (CoherentTail.program a t cin z) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
    not_false_eq_true,and_true] at nd
  simp_all [CoherentTail.program,GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ne_comm]


theorem junction_coherent_physical (xs ys cs : List Wire) (a t z cin : Wire)
    (hy : ys.length=xs.length) (hc : cs.length=xs.length)
    (nd : (a::t::z::cin::(xs++ys++cs)).Nodup) :
    GatePhysical (CoherentTail.addPrefix xs ys cs a t z cin) := by
  induction xs generalizing ys cs cin with
  | nil =>
    have ye : ys=[] := List.eq_nil_of_length_eq_zero hy
    have ce : cs=[] := List.eq_nil_of_length_eq_zero hc
    subst ys cs
    exact junction_coherent_leaf_physical a t z cin nd
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        have headND : [x,y,cin,c].Nodup := by
          apply junction_nodup_mono _ _ nd
          intro q
          simp only [List.count_cons,List.count_append,List.count_nil]
          omega
        have tailND : (a::t::z::c::(xs++ys++cs)).Nodup := by
          apply junction_nodup_mono _ _ nd
          intro q
          simp only [List.count_cons,List.count_append,List.count_nil]
          omega
        have step := ih ys cs c (by simpa using hy) (by simpa using hc) tailND
        have finish : GatePhysical [.CX x y,.CX cin y] := by
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
            not_false_eq_true,and_true] at headND
          simp_all [GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ne_comm]
        simpa only [CoherentTail.addPrefix,gatePhysical_append] using
          And.intro (And.intro (And.intro (majority_physical _ _ _ _ headND) step)
            (eraseCarry_physical x y cin c)) finish


theorem junction_coherent_support (xs ys cs : List Wire) (a t z cin : Wire)
    (hy : ys.length=xs.length) (hc : cs.length=xs.length) :
    wires (CoherentTail.addPrefix xs ys cs a t z cin)⊆(a::t::z::cin::(xs++ys++cs)).toFinset := by
  induction xs generalizing ys cs cin with
  | nil =>
    have ye : ys=[] := List.eq_nil_of_length_eq_zero hy
    have ce : cs=[] := List.eq_nil_of_length_eq_zero hc
    subst ys cs
    intro q hq
    simpa [CoherentTail.addPrefix,CoherentTail.program,wires,Instr.wires,or_assoc,or_left_comm,or_comm] using hq
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        have step := ih ys cs c (by simpa using hy) (by simpa using hc)
        intro q used
        simp only [CoherentTail.addPrefix,wires_append,Finset.mem_union] at used
        simp only [List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
        rcases used with ((h|h)|h)|h
        · rw [junction_majority_support] at h
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          itauto
        · have h := step h
          simp only [List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
          itauto
        · have h := junction_erase_support x y cin c h
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          itauto
        · have h : q=cin ∨ q=y ∨ q=x := by
            simpa [wires,Instr.wires,or_assoc,or_left_comm,or_comm] using h
          itauto

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_add_top_step (a a' b b' c cin : Wire) (xs ys cs : List Wire)
    (notLast : ¬(xs=[] ∧ ys=[])) :
    Q6LifetimeResearch.addTop (a::a'::xs) (b::b'::ys) (c::cs) cin=
      majority a b cin c++Q6LifetimeResearch.addTop (a'::xs) (b'::ys) cs c++
        eraseCarry a b cin c++[.CX a b,.CX cin b] := by
  cases xs <;> cases ys <;> first | rfl | exact (notLast ⟨rfl,rfl⟩).elim


theorem junction_add_top_support (xs ys cs : List Wire) (cin : Wire) :
    wires (Q6LifetimeResearch.addTop xs ys cs cin)⊆(cin::(xs++ys++cs)).toFinset := by
  induction xs generalizing ys cs cin with
  | nil => simp [Q6LifetimeResearch.addTop,wires]
  | cons a xs ih =>
    cases xs with
    | nil => cases ys <;> simp [Q6LifetimeResearch.addTop,wires]
    | cons a' xs =>
      cases ys with
      | nil => simp [Q6LifetimeResearch.addTop,wires]
      | cons b ys =>
        cases ys with
        | nil => simp [Q6LifetimeResearch.addTop,wires]
        | cons b' ys =>
          by_cases last : xs=[] ∧ ys=[]
          · rcases last with ⟨rfl,rfl⟩
            intro q used
            simp [Q6LifetimeResearch.addTop,Q6LifetimeResearch.dependentTop,wires,Instr.wires,correctionWires] at used ⊢
            itauto
          · cases cs with
            | nil => cases xs <;> cases ys <;> simp_all [Q6LifetimeResearch.addTop,wires]
            | cons c cs =>
              have child := ih (b'::ys) cs c
              rw [junction_add_top_step a a' b b' c cin xs ys cs last]
              intro q used
              simp only [wires_append,Finset.mem_union,junction_majority_support,eraseCarry_wires] at used
              rcases used with ((head|tail)|finish)|sum
              all_goals
                simp only [List.mem_toFinset,List.mem_cons,List.mem_append]
              · simp only [Finset.mem_insert,Finset.mem_singleton] at head; itauto
              · have h := child tail
                simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at h
                itauto
              · simp only [Finset.mem_insert,Finset.mem_singleton] at finish; itauto
              · simp [wires,Instr.wires] at sum; itauto


theorem junction_add_top_physical (xs ys cs : List Wire) (cin : Wire)
    (nd : (cin::(ys++cs)).Nodup) (apart : List.Disjoint xs (cin::(ys++cs))) :
    GatePhysical (Q6LifetimeResearch.addTop xs ys cs cin) := by
  induction xs generalizing ys cs cin with
  | nil => simp [Q6LifetimeResearch.addTop,GatePhysical]
  | cons a xs ih =>
    cases xs with
    | nil => cases ys <;> simp [Q6LifetimeResearch.addTop,GatePhysical]
    | cons a' xs =>
      cases ys with
      | nil => simp [Q6LifetimeResearch.addTop,GatePhysical]
      | cons b ys =>
        cases ys with
        | nil => simp [Q6LifetimeResearch.addTop,GatePhysical]
        | cons b' ys =>
          have ab : a≠b := fun e => List.disjoint_left.mp apart List.mem_cons_self (by simp [e])
          have cb : cin≠b := by
            intro e
            have h := (List.nodup_cons.mp nd).1
            exact h (by simp [e])
          by_cases last : xs=[] ∧ ys=[]
          · rcases last with ⟨rfl,rfl⟩
            have bb : b≠b' := by
              have h := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
              intro e; exact h (by simp [e])
            simp [Q6LifetimeResearch.addTop,Q6LifetimeResearch.dependentTop,GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ab,cb,bb]
          · cases cs with
            | nil =>
              cases xs <;> cases ys <;> simp_all [Q6LifetimeResearch.addTop,GatePhysical]
            | cons c cs =>
              have localND : [a,b,cin,c].Nodup := by
                have small : [b,cin,c].Nodup := by
                  apply List.nodup_iff_count.mpr
                  intro q
                  have h := List.nodup_iff_count.mp nd q
                  simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
                  omega
                have off : a∉[b,cin,c] := by
                  intro h
                  apply List.disjoint_left.mp apart List.mem_cons_self
                  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h ⊢
                  tauto
                exact List.nodup_cons.mpr ⟨off,small⟩
              have tailND : (c::((b'::ys)++cs)).Nodup := by
                apply List.nodup_iff_count.mpr
                intro q
                have h := List.nodup_iff_count.mp nd q
                simp only [List.count_cons,List.count_append] at h ⊢
                omega
              have tailApart : List.Disjoint (a'::xs) (c::((b'::ys)++cs)) := by
                apply List.disjoint_left.mpr
                intro q hq h
                apply List.disjoint_left.mp apart (List.mem_cons_of_mem _ hq)
                simp only [List.mem_cons,List.mem_append] at h ⊢
                tauto
              rw [junction_add_top_step a a' b b' c cin xs ys cs last]
              simp only [gatePhysical_append]
              exact ⟨⟨⟨majority_physical _ _ _ _ localND,ih (b'::ys) cs c tailND tailApart⟩,
                eraseCarry_physical _ _ _ _⟩,by simp [GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ab,cb]⟩


end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_compare_chain_support (forward : Bool) (xs ys cs : List Wire)
    (cin target : Wire) :
    wires (Q6LifetimeResearch.compareChain forward xs ys cs cin target)⊆
      (target::cin::(xs++ys++cs)).toFinset := by
  induction xs generalizing ys cs cin with
  | nil => cases ys <;> simp [Q6LifetimeResearch.compareChain,wires]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [Q6LifetimeResearch.compareChain,wires]
      | cons b ys =>
        cases ys with
        | cons b' ys => simp [Q6LifetimeResearch.compareChain,wires]
        | nil =>
          cases forward <;> intro q used <;>
            simp [Q6LifetimeResearch.compareChain,Q6LifetimeResearch.compareLeaf,wires_append,junction_majority_support,
              eraseCarry_wires,wires,Instr.wires] at used ⊢ <;> itauto
    | cons a' xs =>
      cases ys with
      | nil => simp [Q6LifetimeResearch.compareChain,wires]
      | cons b ys =>
        cases ys with
        | nil => simp [Q6LifetimeResearch.compareChain,wires]
        | cons b' ys =>
          cases cs with
          | nil => simp [Q6LifetimeResearch.compareChain,wires]
          | cons c cs =>
            have child := ih (b'::ys) cs c
            intro q used
            simp only [Q6LifetimeResearch.compareChain,wires_append,Finset.mem_union,
              junction_majority_support,eraseCarry_wires] at used
            simp only [List.mem_toFinset,List.mem_cons,List.mem_append]
            rcases used with (head|tail)|finish
            · simp only [Finset.mem_insert,Finset.mem_singleton] at head
              itauto
            · have h := child tail
              simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at h
              itauto
            · simp only [Finset.mem_insert,Finset.mem_singleton] at finish
              itauto


theorem junction_compare_chain_physical (forward : Bool) (xs ys cs : List Wire)
    (cin target : Wire) (nd : (target::cin::(xs++ys++cs)).Nodup) :
    GatePhysical (Q6LifetimeResearch.compareChain forward xs ys cs cin target) := by
  induction xs generalizing ys cs cin with
  | nil => cases ys <;> simp [Q6LifetimeResearch.compareChain,GatePhysical]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [Q6LifetimeResearch.compareChain,GatePhysical]
      | cons b ys =>
        cases ys with
        | cons b' ys => simp [Q6LifetimeResearch.compareChain,GatePhysical]
        | nil =>
          have localND : [a,b,cin,target].Nodup := by
            apply List.nodup_iff_count.mpr
            intro q
            have h := List.nodup_iff_count.mp nd q
            simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
            omega
          cases forward
          · simpa only [Q6LifetimeResearch.compareChain,Q6LifetimeResearch.compareLeaf,Bool.false_eq_true,if_false,
              gatePhysical_append] using And.intro (majority_physical _ _ _ _ localND)
                (show GatePhysical [.X target] by simp [GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate])
          · simpa only [Q6LifetimeResearch.compareChain,Q6LifetimeResearch.compareLeaf,if_true,gatePhysical_append] using
              And.intro (show GatePhysical [.X target] by simp [GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate])
                (eraseCarry_physical _ _ _ _)
    | cons a' xs =>
      cases ys with
      | nil => simp [Q6LifetimeResearch.compareChain,GatePhysical]
      | cons b ys =>
        cases ys with
        | nil => simp [Q6LifetimeResearch.compareChain,GatePhysical]
        | cons b' ys =>
          cases cs with
          | nil => simp [Q6LifetimeResearch.compareChain,GatePhysical]
          | cons c cs =>
            have localND : [a,b,cin,c].Nodup := by
              apply List.nodup_iff_count.mpr
              intro q
              have h := List.nodup_iff_count.mp nd q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
              omega
            have tailND : (target::c::((a'::xs)++(b'::ys)++cs)).Nodup := by
              apply List.nodup_iff_count.mpr
              intro q
              have h := List.nodup_iff_count.mp nd q
              simp only [List.count_cons,List.count_append] at h ⊢
              omega
            simpa only [Q6LifetimeResearch.compareChain,gatePhysical_append] using
              And.intro (And.intro (majority_physical _ _ _ _ localND)
                (ih (b'::ys) cs c tailND)) (eraseCarry_physical _ _ _ _)


end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


/-- The record's named footprint, before deleting the retired carry. -/
def junctionFootprint (L : Layout) : Finset Wire :=
  (L.sign::L.parity::L.lower::L.one::(L.r++L.y++L.carry.take 254)).toFinset


theorem junction_footprint_shape (L : Layout) (hw : L.Widths) :
    junctionFootprint L=(L.sign::L.parity::L.one::
      (L.y++L.r++(Q6Structural.q6Carry L).take 255)).toFinset := by
  rw [DirectPass.active_carry_shape L hw]
  ext q
  simp only [junctionFootprint,List.mem_toFinset,List.mem_cons,List.mem_append,List.mem_singleton]
  tauto











theorem junction_retired_data_away (retired : Wire) (L : Layout) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) :
    retired∉[L.sign,L.parity,L.lower,L.one]++L.r++L.y := by
  intro bad
  have h := List.nodup_iff_count.mp (BalancedCircuit.allND L hn) retired
  have a := List.count_pos_iff.mpr (List.mem_of_mem_take member)
  have b := List.count_pos_iff.mpr bad
  simp only [List.count_cons,List.count_append,List.count_nil] at h b
  omega


theorem junction_move_support (retired host : Wire) (P : Program) (S : Finset Wire)
    (hp : wires P⊆S) (hh : host∈S) (off : host∉wires P) :
    wires (Q6LifetimeResearch.move retired host P)⊆S.erase retired := by
  rw [Q6LifetimeResearch.move,renameProgram_support]
  rintro q used
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp used
  have ah : a≠host := fun e => off (e ▸ ha)
  apply Finset.mem_erase.mpr
  constructor
  · intro e
    have back : Equiv.swap retired host host=retired := Equiv.swap_apply_right _ _
    exact ah ((Equiv.swap retired host).injective (e.trans back.symm))
  · by_cases ar : a=retired
    · simpa only [ar,Equiv.swap_apply_left] using hh
    · simpa only [Equiv.swap_apply_of_ne_of_ne ar ah] using hp ha


theorem junction_move_physical (retired host : Wire) (P : Program) (hp : GatePhysical P) :
    GatePhysical (Q6LifetimeResearch.move retired host P) :=
  gatePhysical_rename _ (Equiv.swap retired host).injective _ hp


theorem junction_reverse_physical (P : Program) (hp : GatePhysical P) : GatePhysical P.reverse := by
  intro i hi
  exact hp i (List.mem_reverse.mp hi)


theorem junction_mapped_resources (sub : Bool) (bits : List MappedBit) (xs cs : List Wire)
    (cin : Wire) (nd : (cin::(xs++cs)).Nodup)
    (away : ∀q∈mappedWires bits,q∉cin::(xs++cs)) :
    let p := if sub then mappedSub bits xs cs cin else mappedAdd bits xs cs cin
    GatePhysical p ∧ wires p⊆(cin::(mappedWires bits++xs++cs)).toFinset := by
  have phy := mappedAdd_physical bits xs cs cin nd (by
    intro b hb q hq
    exact away q (List.mem_flatMap.mpr ⟨b,hb,by simpa using hq⟩))
  have sup : wires (mappedAdd bits xs cs cin)⊆(cin::(mappedWires bits++xs++cs)).toFinset := by
    intro q hq
    have h := mappedAdd_wires_subset bits xs cs cin hq
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.mem_singleton] at h ⊢
    tauto
  cases sub
  · simp only [Bool.false_eq_true,if_false]
    exact ⟨phy,sup⟩
  · simp only [if_true]
    constructor
    · simpa only [mappedSub,gatePhysical_append] using
        And.intro (And.intro (notRegister_physical xs) phy) (notRegister_physical xs)
    · intro q hq
      simp only [mappedSub,wires_append,Finset.mem_union] at hq
      rcases hq with (h|h)|h
      · rw [notRegister_wires] at h
        simp only [List.mem_toFinset] at h
        simp [h]
      · exact sup h
      · rw [notRegister_wires] at h
        simp only [List.mem_toFinset] at h
        simp [h]

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_data_support (L : Layout) (q : Wire)
    (hq : q∈[L.sign,L.parity,L.lower,L.one]++L.r++L.y) : q∈junctionFootprint L := by
  simp only [junctionFootprint,List.mem_toFinset,List.mem_cons,List.mem_append,List.mem_singleton,
    List.not_mem_nil,or_false] at hq ⊢
  itauto


theorem junction_data_erased (retired : Wire) (L : Layout) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (q : Wire)
    (hq : q∈[L.sign,L.parity,L.lower,L.one]++L.r++L.y) : q∈(junctionFootprint L).erase retired := by
  refine Finset.mem_erase.mpr ⟨?_,junction_data_support L q hq⟩
  intro e
  exact junction_retired_data_away retired L hn member (e ▸ hq)


theorem recode_y_resources (retired : Wire) (toOdd : Bool) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    GatePhysical (recode retired toOdd L L.y) ∧
      wires (recode retired toOdd L L.y)⊆(junctionFootprint L).erase retired := by
  have nd := recode_y_nodup retired L hn
  have bits := junction_mapped_resources (!toOdd)
    (junctionXorBits L.ylow.length (2*BiasedCircuit.jh) L.ymsb) L.ylow (recodeBank retired L) L.lower
    (List.nodup_cons.mp nd).2 (by
      intro q hq
      rw [junction_xor_sources _ _ _ q hq]
      exact (List.nodup_cons.mp nd).1)
  have dat (q : Wire) (hq : q∈[L.lower,L.one,L.ymsb]++L.ylow) :
      q∈(junctionFootprint L).erase retired :=
    junction_data_erased retired L hn member q (by
      simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hq
      simp only [BalancedCleanup.Layout.y,List.mem_append,List.mem_cons,List.mem_singleton,
        List.not_mem_nil,or_false]
      tauto)
  have sup : (L.lower::(mappedWires (junctionXorBits L.ylow.length (2*BiasedCircuit.jh) L.ymsb)++
      L.ylow++recodeBank retired L)).toFinset⊆(junctionFootprint L).erase retired := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq
    rcases hq with rfl|h|h|h
    · exact dat _ (by simp)
    · rw [junction_xor_sources _ _ _ q h]
      exact dat _ (by simp)
    · exact dat q (by simp [h])
    · simp only [recodeBank,List.mem_append,List.mem_filter,List.mem_singleton,bne_iff_ne] at h
      rcases h with h|rfl
      · exact Finset.mem_erase.mpr ⟨h.2,by simp [junctionFootprint,h.1]⟩
      · exact dat _ (by simp)
  have small : GatePhysical [.X L.ymsb] ∧ wires [.X L.ymsb]⊆(junctionFootprint L).erase retired := by
    exact ⟨by simp [GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate],by
      intro q hq
      have e : q=L.ymsb := by simpa [wires,Instr.wires] using hq
      subst q
      exact dat _ (by simp)⟩
  rw [recode_y_shape retired toOdd L hw]
  cases toOdd
  all_goals
    simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at bits ⊢
    exact ⟨by simp only [gatePhysical_append]; tauto,by
      rw [wires_append,Finset.union_subset_iff]
      have h := bits.2.trans sup
      tauto⟩


theorem junction_short_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (k : Nat) :
    GatePhysical (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L k)) ∧
      wires (Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L k))⊆
        (junctionFootprint L).erase retired := by
  have len : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have split := short_word_split L.low (by omega : 3≤L.low.length)
  have nd : (L.rmsb::L.one::(L.low++L.carry.take 251)).Nodup := by
    apply junction_nodup_mono _ _ (BalancedCircuit.allND L hn)
    intro q
    have le := (List.take_sublist 251 L.carry).count_le q
    simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil]
    omega
  have smallND : (L.low.getD 2 0::(L.low.drop 3++L.carry.take 251)).Nodup := by
    apply junction_nodup_mono _ _ nd
    intro q
    conv_rhs => rw [←split]
    simp only [List.count_cons,List.count_append,List.count_nil]
    omega
  have phys : GatePhysical (shortConstAdd L k) := by
    rw [shortConstAdd,gatePhysical_append]
    exact ⟨literalAdd_physical _ _ _ _ _ smallND,by
      simp [GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate]⟩
  have cinmem : L.low.getD 2 0∈L.low := by
    have h : L.low.getD 2 0∈L.low.take 2++L.low.getD 2 0::L.low.drop 3 := by simp
    rwa [split] at h
  have sup : wires (shortConstAdd L k)⊆(L.one::(L.low++L.carry.take 251)).toFinset := by
    intro q hq
    simp only [shortConstAdd,wires_append,Finset.mem_union] at hq
    rcases hq with h|h
    · have h := literalConstAdd_wires (L.low.drop 3) (L.carry.take 251) (L.low.getD 2 0) L.one (k/8) h
      simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at h ⊢
      rcases h with rfl|rfl|h|h
      · simp
      · exact Or.inr (Or.inl cinmem)
      · exact Or.inr (Or.inl (List.mem_of_mem_drop h))
      · exact Or.inr (Or.inr h)
    · have e : q=L.low.getD 2 0 := by simpa [wires,Instr.wires] using h
      subst q
      simp only [List.mem_toFinset,List.mem_cons,List.mem_append]
      exact Or.inr (Or.inl cinmem)
  have full : (L.one::(L.low++L.carry.take 251)).toFinset⊆junctionFootprint L := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq
    rcases hq with rfl|h|h
    · simp [junctionFootprint]
    · simp [junctionFootprint,BalancedCleanup.Layout.r,h]
    · have h' : q∈L.carry.take 254 := by
        have eq : (L.carry.take 254).take 251=L.carry.take 251 := by simp [List.take_take]
        rw [←eq] at h
        exact List.mem_of_mem_take h
      simp [junctionFootprint,h']
  have off : L.rmsb∉wires (shortConstAdd L k) := fun h =>
    (List.nodup_cons.mp nd).1 (by simpa using sup h)
  exact ⟨junction_move_physical _ _ _ phys,junction_move_support _ _ _ _ (sup.trans full)
    (by simp [junctionFootprint,BalancedCleanup.Layout.r]) off⟩

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_head_split (xs : List Wire) (pos : 0<xs.length) :
    xs=xs.getD 0 0::xs.drop 1 := by
  cases xs with
  | nil => simp at pos
  | cons a xs => rfl


theorem junction_active_nodup (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) :
    (L.sign::L.parity::L.one::(L.r++L.y++(Q6Structural.q6Carry L).take 255)).Nodup := by
  apply junction_nodup_mono _ _ (BalancedCircuit.allND L hn)
  intro q
  rw [DirectPass.active_carry_shape L hw]
  have le := (List.take_sublist 254 L.carry).count_le q
  simp only [List.count_cons,List.count_append,List.count_nil]
  omega


theorem junction_low_layout_nodup (L : Layout) (hn : L.wires.Nodup) :
    (L.rmsb::L.one::L.lower::(L.low++L.carry.take 254)).Nodup := by
  apply junction_nodup_mono _ _ (BalancedCircuit.allND L hn)
  intro q
  have le := (List.take_sublist 254 L.carry).count_le q
  simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil]
  omega


theorem junction_fold_body_resources (sub : Bool) (retired : Wire) (L : Layout)
    (hn : L.wires.Nodup) :
    let p := if sub then mappedSub (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one
      else mappedAdd (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one
    GatePhysical (Q6LifetimeResearch.move retired L.rmsb p) ∧
      wires (Q6LifetimeResearch.move retired L.rmsb p)⊆(junctionFootprint L).erase retired := by
  have nd := junction_low_layout_nodup L hn
  have mnd : (L.one::(L.low++L.carry.take 254)).Nodup := by
    apply junction_nodup_mono _ _ nd
    intro q
    simp only [List.count_cons,List.count_append]
    omega
  have res := junction_mapped_resources sub (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one
    mnd (by
      intro q hq bad
      rw [DirectPass.lowBits_sources L q hq] at bad
      have count := List.nodup_iff_count.mp nd L.lower
      have mem := List.count_pos_iff.mpr bad
      simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at count mem
      omega)
  have env : (L.one::(mappedWires (ShortBiasedFold.lowBits L)++L.low++L.carry.take 254)).toFinset⊆
      junctionFootprint L := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq
    rcases hq with rfl|h|h|h
    · simp [junctionFootprint]
    · rw [DirectPass.lowBits_sources L q h]
      simp [junctionFootprint]
    · simp [junctionFootprint,BalancedCleanup.Layout.r,h]
    · simp [junctionFootprint,h]
  have off : L.rmsb∉(L.one::(mappedWires (ShortBiasedFold.lowBits L)++L.low++L.carry.take 254)).toFinset := by
    intro hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq
    have away := (List.nodup_cons.mp nd).1
    rcases hq with h|h|h|h
    · exact away (by simp [h])
    · have eq := DirectPass.lowBits_sources L L.rmsb h
      exact away (by simp [eq])
    · exact away (by simp [h])
    · exact away (by simp [h])
  exact ⟨junction_move_physical _ _ _ res.1,
    junction_move_support _ _ _ _ (res.2.trans env)
      (by simp [junctionFootprint,BalancedCleanup.Layout.r]) (fun h => off (res.2 h))⟩


theorem junction_literal_resources (retired : Wire) (L : Layout) (hn : L.wires.Nodup) (k : Nat) :
    GatePhysical (Q6LifetimeResearch.move retired L.rmsb
      (literalConstAdd L.low (L.carry.take 254) L.lower L.one k)) ∧
    wires (Q6LifetimeResearch.move retired L.rmsb
      (literalConstAdd L.low (L.carry.take 254) L.lower L.one k))⊆(junctionFootprint L).erase retired := by
  have nd := junction_low_layout_nodup L hn
  have res := literalConstAdd_wires L.low (L.carry.take 254) L.lower L.one k
  have env : (L.one::L.lower::(L.low++L.carry.take 254)).toFinset⊆junctionFootprint L := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at hq
    simp only [junctionFootprint,BalancedCleanup.Layout.r,List.mem_toFinset,List.mem_cons,List.mem_append]
    itauto
  have off : L.rmsb∉wires (literalConstAdd L.low (L.carry.take 254) L.lower L.one k) := fun h =>
    (List.nodup_cons.mp nd).1 (by simpa using res h)
  exact ⟨junction_move_physical _ _ _ (literalAdd_physical _ _ _ _ _
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2),
    junction_move_support _ _ _ _ (res.trans env)
      (by simp [junctionFootprint,BalancedCleanup.Layout.r]) off⟩

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_not_resources (retired : Wire) (L : Layout) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (xs : List Wire)
    (data : ∀q∈xs,q∈[L.sign,L.parity,L.lower,L.one]++L.r++L.y) :
    GatePhysical (notRegister xs) ∧ wires (notRegister xs)⊆(junctionFootprint L).erase retired := by
  refine ⟨notRegister_physical xs,?_⟩
  rw [notRegister_wires]
  intro q hq
  exact junction_data_erased retired L hn member q (data q (List.mem_toFinset.mp hq))


theorem junction_sign_resources (retired : Wire) (L : Layout) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (c : Wire) (xs : List Wire)
    (control : c∈[L.sign,L.parity,L.lower,L.one]++L.r++L.y)
    (data : ∀q∈xs,q∈[L.sign,L.parity,L.lower,L.one]++L.r++L.y) (away : c∉xs) :
    GatePhysical (signComplement c xs) ∧
      wires (signComplement c xs)⊆(junctionFootprint L).erase retired := by
  refine ⟨signComplement_physical c xs away,?_⟩
  intro q hq
  have h := signComplement_wires_subset c xs hq
  simp only [List.mem_toFinset,List.mem_cons] at h
  rcases h with rfl|h
  · exact junction_data_erased retired L hn member q control
  · exact junction_data_erased retired L hn member q (data q h)


theorem junction_rotate_resources (right : Bool) (retired : Wire) (L : Layout) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (xs : List Wire) (nd : xs.Nodup)
    (data : ∀q∈xs,q∈[L.sign,L.parity,L.lower,L.one]++L.r++L.y) :
    let p := if right then rotateRight xs else rotateLeft xs
    GatePhysical p ∧ wires p⊆(junctionFootprint L).erase retired := by
  have phy := rotate_physical xs nd
  have sup := rotate_wires xs
  cases right
  · simp only [Bool.false_eq_true,if_false]
    refine ⟨phy.2,?_⟩
    intro q hq
    rw [sup.2] at hq
    split_ifs at hq with small
    · simp at hq
    · exact junction_data_erased retired L hn member q (data q (List.mem_toFinset.mp hq))
  · simp only [if_true]
    refine ⟨phy.1,?_⟩
    intro q hq
    rw [sup.1] at hq
    split_ifs at hq with small
    · simp at hq
    · exact junction_data_erased retired L hn member q (data q (List.mem_toFinset.mp hq))


theorem junction_active_support (L : Layout) (hw : L.Widths) (q : Wire)
    (hq : q∈(Q6Structural.q6Carry L).take 255) : q∈junctionFootprint L := by
  rw [junction_footprint_shape L hw]
  simp [hq]

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def junctionCliffordPieces (L : Layout) : List Program :=
  [GuardCompression.seed L,p1Seed L,OneReuse.newPrepare L,[.CX L.rmsb L.lower],[.X L.lower],
   [.X L.r0,.CX L.lower L.r0],[.X L.r0,.CX L.sign L.r0,.CX L.lower L.r0],
   [.X L.rmsb,.X L.ymsb],exposure L,Q6StructuralCell.exposure L,[.CX L.parity L.r0],[.X L.sign],
   [.CX L.r0 L.parity,.CX (L.ylow.getD 0 0) L.parity,.CX L.rmsb L.one],
   [.CX L.r0 L.parity,.CX (L.ylow.getD 0 0) L.parity,.CX L.sign L.parity,.X L.parity,.CX L.rmsb L.one]]


theorem junction_small_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254)
    (P : Program) (hp : P∈junctionCliffordPieces L) :
    GatePhysical P ∧ wires P⊆(junctionFootprint L).erase retired := by
  have yp := junction_head_split L.ylow (by rw [hw.2.1]; omega)
  have nd : [L.sign,L.parity,L.lower,L.one,L.rmsb,L.ymsb,L.r0,L.ylow.getD 0 0].Nodup := by
    apply junction_nodup_mono _ _ (BalancedCircuit.allND L hn)
    intro q
    conv_rhs => rw [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,BalancedCleanup.Layout.y,yp]
    simp only [List.count_cons,List.count_append,List.count_nil]
    omega
  have yh : L.ylow.getD 0 0∈L.ylow := by
    have h : L.ylow.getD 0 0∈L.ylow.getD 0 0::L.ylow.drop 1 := by simp
    rwa [←yp] at h
  clear yp
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
    not_false_eq_true,and_true] at nd
  simp only [junctionCliffordPieces,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    constructor
    · clear hn hw member yh
      simp_all [GuardCompression.seed,p1Seed,OneReuse.newPrepare,exposure,Q6StructuralCell.exposure,
        Q6LowerExposure.expose,GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ne_comm]
    · intro q hq
      apply junction_data_erased retired L hn member q
      have ymem : q=L.ylow.getD 0 0 → q∈L.ylow := by intro e; simpa only [e] using yh
      simp [GuardCompression.seed,p1Seed,OneReuse.newPrepare,exposure,Q6StructuralCell.exposure,
        Q6LowerExposure.expose,wires,Instr.wires] at hq
      simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,BalancedCleanup.Layout.y,
        List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
      itauto


theorem junction_x_resources (retired : Wire) (L : Layout) (hn : L.wires.Nodup)
    (member : retired∈L.carry.take 254) (q : Wire)
    (data : q∈[L.sign,L.parity,L.lower,L.one]++L.r++L.y) :
    GatePhysical [.X q] ∧ wires [.X q]⊆(junctionFootprint L).erase retired := by
  refine ⟨by simp [GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate],?_⟩
  intro t ht
  have eq : t=q := by simpa [wires,Instr.wires] using ht
  subst t
  exact junction_data_erased retired L hn member q data

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


def JunctionSafe (S : Finset Wire) (P : Program) : Prop := GatePhysical P ∧ wires P⊆S


theorem junction_safe_append (S : Finset Wire) (P Q : Program) :
    JunctionSafe S (P++Q) ↔ JunctionSafe S P ∧ JunctionSafe S Q := by
  simp only [JunctionSafe,gatePhysical_append,wires_append,Finset.union_subset_iff]
  itauto


theorem junction_safe_reverse (S : Finset Wire) (P : Program) (h : JunctionSafe S P) :
    JunctionSafe S P.reverse :=
  ⟨junction_reverse_physical P h.1,by rw [wires_reverse]; exact h.2⟩


theorem junction_prepare_sign_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    JunctionSafe ((junctionFootprint L).erase retired) (BalancedCleanup.prepareSign L.toLayout) := by
  have a := junction_small_resources retired L hw hn member [.CX L.rmsb L.lower]
    (by simp [junctionCliffordPieces])
  have b := junction_sign_resources retired L hn member L.lower L.r
    (by simp) (by intro q hq; simp [hq]) (by
      intro h; exact BalancedCircuit.flagAway L hn L.lower (by simp) (by simp [h]))
  rw [BalancedCleanup.prepareSign,junction_safe_append]
  exact ⟨a,b⟩


theorem junction_prepare_compare_resources (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    JunctionSafe ((junctionFootprint L).erase retired)
      (if oddMode then prepareCompare L else BalancedCleanup.prepareCompare L.toLayout) := by
  have rnd : L.r.Nodup := by
    apply junction_nodup_mono _ _ (BalancedCircuit.allND L hn)
    intro q
    simp only [List.count_cons,List.count_append,List.count_nil]
    omega
  have rot := junction_rotate_resources false retired L hn member L.r rnd (by intro q hq; simp [hq])
  have sg := junction_sign_resources retired L hn member L.sign L.y
    (by simp) (by intro q hq; simp [hq]) (by
      intro h; exact BalancedCircuit.flagAway L hn L.sign (by simp) (by simp [h]))
  have lo := junction_sign_resources retired L hn member L.lower L.y
    (by simp) (by intro q hq; simp [hq]) (by
      intro h; exact BalancedCircuit.flagAway L hn L.lower (by simp) (by simp [h]))
  have top := junction_small_resources retired L hw hn member [.X L.rmsb,.X L.ymsb]
    (by simp [junctionCliffordPieces])
  let insert : Program := if oddMode then [.X L.r0,.CX L.lower L.r0]
    else [.X L.r0,.CX L.sign L.r0,.CX L.lower L.r0]
  have ins := junction_small_resources retired L hw hn member insert (by
    cases oddMode <;> simp [insert,junctionCliffordPieces])
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true]
    simp only [prepareCompare,BalancedCleanup.prepareCompare,junction_safe_append]
    dsimp only [insert] at ins
    simp only [Bool.false_eq_true,if_false,if_true] at ins
    exact ⟨⟨⟨⟨rot,ins⟩,sg⟩,lo⟩,top⟩


theorem junction_flip_bias_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    JunctionSafe ((junctionFootprint L).erase retired) (BiasedCircuit.flipBias L) := by
  apply junction_x_resources retired L hn member
  have bound : 253<L.rtail.length := by rw [hw.1]; omega
  have mem : L.rtail.getD 253 0∈L.rtail := by
    rw [List.getD_eq_getElem _ _ bound]
    exact List.getElem_mem _
  simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.mem_append,List.mem_cons,
    List.mem_singleton,List.not_mem_nil,or_false]
  itauto


theorem junction_unbias_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    JunctionSafe ((junctionFootprint L).erase retired) (BiasedInverse.unbiasView L) := by
  have prep := junction_prepare_sign_resources retired L hw hn member
  have rev := junction_safe_reverse _ _ prep
  have x := junction_x_resources retired L hn member (L.r.getD 254 0) (by
    have bound : 254<L.r.length := by simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,hw.1]
    have mem : L.r.getD 254 0∈L.r := by
      rw [List.getD_eq_getElem _ _ bound]
      exact List.getElem_mem _
    simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    itauto)
  rw [BiasedInverse.unbiasView,junction_safe_append]
  exact ⟨x,rev⟩


theorem junction_raw_rotate_resources (right : Bool) (retired : Wire) (L : Layout)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    JunctionSafe ((junctionFootprint L).erase retired) (if right then rotateRight (rawTarget L)
      else rotateLeft (rawTarget L)) :=
  junction_rotate_resources right retired L hn member (rawTarget L) (BalancedCircuit.rawTargetND L hn)
    (by intro q hq; simp only [rawTarget,List.mem_append,List.mem_singleton] at hq;
        simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]; itauto)

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_emit_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    JunctionSafe ((junctionFootprint L).erase retired) (emitOdd retired L) ∧
    JunctionSafe ((junctionFootprint L).erase retired) (acceptOdd retired L) ∧
    JunctionSafe ((junctionFootprint L).erase retired) (emitStandard retired L) := by
  have nt := junction_not_resources retired L hn member L.low (by
    intro q hq
    simp [BalancedCleanup.Layout.r,hq])
  have add := junction_short_resources retired L hw hn h.toNat
  have sub := junction_short_resources retired L hw hn (encodeWord 255 (-h))
  have lit := junction_literal_resources retired L hn BalancedCleanup.positiveLiteral
  have lower := junction_small_resources retired L hw hn member [.X L.lower]
    (by simp [junctionCliffordPieces])
  have top := junction_small_resources retired L hw hn member [.CX L.rmsb L.lower]
    (by simp [junctionCliffordPieces])
  have sc := junction_sign_resources retired L hn member L.lower L.r
    (by simp) (by intro q hq; simp [hq]) (by
      intro bad; exact BalancedCircuit.flagAway L hn L.lower (by simp) (by simp [bad]))
  refine ⟨?_,?_,?_⟩
  · simp only [emitOdd,junction_safe_append]
    exact ⟨⟨⟨⟨nt,add⟩,lower⟩,sc⟩,top⟩
  · simp only [acceptOdd,junction_safe_append]
    exact ⟨⟨⟨⟨top,sc⟩,lower⟩,sub⟩,nt⟩
  · simp only [emitStandard,junction_safe_append]
    exact ⟨⟨⟨⟨nt,lit⟩,lower⟩,sc⟩,top⟩

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_raw_small (oddMode sub : Bool) (a b c sign parity : Wire)
    (nd : [a,b,c,sign,parity].Nodup) :
    let H := if oddMode then orMajor a b c else majority a b sign c
    let C := if sub then [.X b,.CX parity b] else
      if oddMode then [.CX parity b,.CX a b,.X b] else [.CX parity b,.CX a b,.CX sign b]
    let E := if oddMode then orErase a b c else eraseCarry a b sign c
    let F := if oddMode then [.CX a b,.X b] else [.CX a b,.CX sign b]
    GatePhysical (H++C++C.reverse++E++F) ∧ wires (H++C++C.reverse++E++F)⊆{a,b,c,sign,parity} := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
    not_false_eq_true,and_true] at nd
  cases oddMode <;> cases sub
  all_goals
    constructor
    · simp_all [orMajor,orErase,majority,eraseCarry,GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ne_comm]
    · intro q hq
      simp [orMajor,orErase,majority,eraseCarry,wires_append,wires,Instr.wires,correctionWires] at hq ⊢
      tauto


theorem junction_raw_head_nodup (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) :
    [L.ylow.getD 0 0,L.low.getD 0 0,((Q6Structural.q6Carry L).take 255).getD 0 0,
      L.sign,L.parity].Nodup := by
  let cs := (Q6Structural.q6Carry L).take 255
  have ys := junction_head_split L.ylow (by rw [hw.2.1]; omega)
  have cslen : cs.length=255 := p1_active_length L hw
  have cp := junction_head_split cs (by rw [cslen]; omega)
  have nd := junction_active_nodup L hw hn
  change (L.sign::L.parity::L.one::(L.r++L.y++cs)).Nodup at nd
  apply junction_nodup_mono _ _ nd
  intro q
  conv_rhs => rw [BalancedCleanup.Layout.r,BalancedCleanup.Layout.y,ys,cp]
  simp only [BalancedCleanup.Layout.low,List.getD_cons_zero,List.count_cons,List.count_append,List.count_nil]
  dsimp only [cs]
  omega


theorem junction_active_head_erased (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    ((Q6Structural.q6Carry L).take 255).getD 0 0∈(junctionFootprint L).erase retired := by
  let cs := (Q6Structural.q6Carry L).take 255
  have clen : cs.length=255 := p1_active_length L hw
  have cp := junction_head_split cs (by rw [clen]; omega)
  have cmem : cs.getD 0 0∈cs := by
    have h : cs.getD 0 0∈cs.getD 0 0::cs.drop 1 := by simp
    rwa [←cp] at h
  have tail : retired∈cs.drop 1 := by
    simp only [cs,DirectPass.active_carry_shape L hw,List.drop_append,List.mem_append]
    exact Or.inl member
  have nd : cs.Nodup := by
    apply junction_nodup_mono _ _ (junction_active_nodup L hw hn)
    intro q
    simp only [List.count_cons,List.count_append,List.count_nil]
    dsimp only [cs]
    omega
  rw [cp] at nd
  refine Finset.mem_erase.mpr ⟨?_,junction_active_support L hw _ cmem⟩
  intro e
  exact (List.nodup_cons.mp nd).1 (by rw [e]; exact tail)


theorem junction_raw_leaf_envelope (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    ({L.ylow.getD 0 0,L.low.getD 0 0,((Q6Structural.q6Carry L).take 255).getD 0 0,
      L.sign,L.parity} : Finset Wire)⊆(junctionFootprint L).erase retired := by
  have yp := junction_head_split L.ylow (by rw [hw.2.1]; omega)
  have ym : L.ylow.getD 0 0∈L.ylow := by
    have h : L.ylow.getD 0 0∈L.ylow.getD 0 0::L.ylow.drop 1 := by simp
    rwa [←yp] at h
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact junction_data_erased retired L hn (List.mem_of_mem_drop member) _
      (by
        simp only [BalancedCleanup.Layout.y,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
        itauto)
  · exact junction_data_erased retired L hn (List.mem_of_mem_drop member) _
      (by simp [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low])
  · exact junction_active_head_erased retired L hw hn member
  · exact junction_data_erased retired L hn (List.mem_of_mem_drop member) _ (by simp)
  · exact junction_data_erased retired L hn (List.mem_of_mem_drop member) _ (by simp)


theorem junction_raw_add_resources (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    let p := if oddMode then rawAdd retired L else Q6LifetimeResearch.rawAdd retired L
    GatePhysical p ∧ wires p⊆(junctionFootprint L).erase retired := by
  let cs := (Q6Structural.q6Carry L).take 255
  let a := L.ylow.getD 0 0
  let b := L.low.getD 0 0
  let c := cs.getD 0 0
  have lowlen : L.low.length=255 := by simp [BalancedCleanup.Layout.low,hw.1]
  have clen : cs.length=255 := p1_active_length L hw
  have ysplit := junction_head_split L.ylow (by rw [hw.2.1]; omega)
  have csplit := junction_head_split cs (by rw [clen]; omega)
  have act := junction_active_nodup L hw hn
  change (L.sign::L.parity::L.one::(L.r++L.y++cs)).Nodup at act
  have pnd : (L.r0::L.ymsb::L.rmsb::L.one::c::(L.ylow.drop 1++L.low.drop 1++cs.drop 1)).Nodup := by
    apply junction_nodup_mono _ _ act
    intro q
    conv_rhs => rw [BalancedCleanup.Layout.r,BalancedCleanup.Layout.y,ysplit,csplit]
    simp only [c,BalancedCleanup.Layout.low,List.drop_succ_cons,List.drop_zero,
      List.count_cons,List.count_append,List.count_nil]
    omega
  have snd : [a,b,c,L.sign,L.parity].Nodup := junction_raw_head_nodup L hw hn
  let P := CoherentTail.addPrefix (L.ylow.drop 1) (L.low.drop 1) (cs.drop 1) L.ymsb L.rmsb L.one c
  have phy : GatePhysical P := junction_coherent_physical _ _ _ _ _ _ _
    (by simp [List.length_drop,lowlen,hw.2.1]) (by simp [List.length_drop,clen,hw.2.1])
    (List.nodup_cons.mp pnd).2
  have sup := junction_coherent_support (L.ylow.drop 1) (L.low.drop 1) (cs.drop 1) L.ymsb L.rmsb L.one c
    (by simp [List.length_drop,lowlen,hw.2.1]) (by simp [List.length_drop,clen,hw.2.1])
  have cmem : c∈cs := by
    have h : cs.getD 0 0∈cs.getD 0 0::cs.drop 1 := by simp
    rwa [←csplit] at h
  have env : (L.ymsb::L.rmsb::L.one::c::(L.ylow.drop 1++L.low.drop 1++cs.drop 1)).toFinset⊆
      junctionFootprint L := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq
    rcases hq with rfl|rfl|rfl|rfl|h|h|h
    · simp [junctionFootprint,BalancedCleanup.Layout.y]
    · simp [junctionFootprint,BalancedCleanup.Layout.r]
    · simp [junctionFootprint]
    · exact junction_active_support L hw c cmem
    · have h := List.mem_of_mem_drop h
      simp [junctionFootprint,BalancedCleanup.Layout.y,h]
    · have h := List.mem_of_mem_drop h
      simp [junctionFootprint,BalancedCleanup.Layout.r,h]
    · exact junction_active_support L hw q (List.mem_of_mem_drop h)
  have moved : GatePhysical (Q6LifetimeResearch.move retired L.r0 P) ∧
      wires (Q6LifetimeResearch.move retired L.r0 P)⊆(junctionFootprint L).erase retired := by
    exact ⟨junction_move_physical _ _ _ phy,junction_move_support _ _ _ _ (sup.trans env)
      (by simp [junctionFootprint,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low])
      (fun h => (List.nodup_cons.mp pnd).1 (List.mem_toFinset.mp (sup h)))⟩
  have small := junction_raw_small oddMode false a b c L.sign L.parity snd
  have leafEnv : ({a,b,c,L.sign,L.parity} : Finset Wire)⊆(junctionFootprint L).erase retired :=
    junction_raw_leaf_envelope retired L hw hn member
  have sign := junction_sign_resources retired L hn (List.mem_of_mem_drop member) L.sign L.y
    (by simp) (by intro q hq; simp [hq]) (by
      intro bad; exact BalancedCircuit.flagAway L hn L.sign (by simp) (by simp [bad]))
  have leafSupport := small.2.trans leafEnv
  have leafPhysical := small.1
  simp only [gatePhysical_append] at leafPhysical
  simp only [wires_append,Finset.union_subset_iff] at leafSupport
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true] at leafSupport leafPhysical ⊢
    simp only [rawAdd,Q6LifetimeResearch.rawAdd,gatePhysical_append,wires_append,Finset.union_subset_iff]
    have revOdd := junction_reverse_physical [.CX L.parity b,.CX a b,.X b]
    have revStd := junction_reverse_physical [.CX L.parity b,.CX a b,.CX L.sign b]
    dsimp only [P,a,b,c,cs] at moved leafSupport leafPhysical revOdd revStd
    constructor <;> tauto

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_raw_sub_resources (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    let p := if oddMode then rawSub retired L else Q6LifetimeResearch.rawSubTail retired L
    GatePhysical p ∧ wires p⊆(junctionFootprint L).erase retired := by
  let cs := (Q6Structural.q6Carry L).take 255
  let a := L.ylow.getD 0 0
  let b := L.low.getD 0 0
  let c := cs.getD 0 0
  let xs := L.ylow.drop 1++[L.ymsb,L.ymsb]
  let ys := L.rtail++[L.rmsb,L.one]
  let P := Q6LifetimeResearch.addTop xs ys (cs.drop 1) c
  have ysplit := junction_head_split L.ylow (by rw [hw.2.1]; omega)
  have clen : cs.length=255 := p1_active_length L hw
  have csplit := junction_head_split cs (by rw [clen]; omega)
  have source : GuardCompression.source L=a::xs := by
    rw [GuardCompression.source]
    change (L.ylow++[L.ymsb])++[L.ymsb]=a::xs
    conv_lhs => rw [ysplit]
    simp only [a,xs,List.cons_append,List.nil_append,List.append_assoc]
  have target : rawTarget L=b::ys := by
    simp only [rawTarget,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,b,ys,
      List.getD_cons_zero,List.cons_append,List.nil_append,List.append_assoc]
  have act := junction_active_nodup L hw hn
  change (L.sign::L.parity::L.one::(L.r++L.y++cs)).Nodup at act
  have pnd : (L.r0::(L.y++c::(ys++cs.drop 1))).Nodup := by
    apply junction_nodup_mono _ _ act
    intro q
    conv_rhs => rw [BalancedCleanup.Layout.r,csplit]
    simp only [ys,c,BalancedCleanup.Layout.low,List.count_cons,List.count_append,List.count_nil]
    omega
  have tailND : (c::(ys++cs.drop 1)).Nodup := by
    apply junction_nodup_mono _ _ pnd
    intro q
    simp only [List.count_cons,List.count_append]
    omega
  have src (q : Wire) (hq : q∈xs) : q∈L.y := by
    simp only [xs,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hq
    simp only [BalancedCleanup.Layout.y,List.mem_append,List.mem_singleton]
    rcases hq with h|h|h
    · exact Or.inl (List.mem_of_mem_drop h)
    · exact Or.inr h
    · exact Or.inr h
  have apart : xs.Disjoint (c::(ys++cs.drop 1)) := by
    apply List.disjoint_left.mpr
    intro q hx hy
    exact List.disjoint_left.mp (List.nodup_append'.mp (List.nodup_cons.mp pnd).2).2.2 (src q hx) hy
  have phy : GatePhysical P := junction_add_top_physical xs ys (cs.drop 1) c tailND apart
  have sup := junction_add_top_support xs ys (cs.drop 1) c
  have coarse : (c::(xs++ys++cs.drop 1)).toFinset⊆(L.y++c::(ys++cs.drop 1)).toFinset := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq ⊢
    have sr := src q
    tauto
  have env : (L.y++c::(ys++cs.drop 1)).toFinset⊆junctionFootprint L := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq
    rcases hq with h|h|h|h
    · exact junction_data_support L q (by simp [h])
    · subst q
      have h : c∈cs := by
        have h : cs.getD 0 0∈cs.getD 0 0::cs.drop 1 := by simp
        rwa [←csplit] at h
      exact junction_active_support L hw c h
    · apply junction_data_support L q
      simp only [ys,List.mem_append,List.mem_cons,List.mem_singleton] at h
      simp only [BalancedCleanup.Layout.r,BalancedCleanup.Layout.low,List.mem_append,List.mem_cons,
        List.mem_singleton,List.not_mem_nil,or_false]
      tauto
    · exact junction_active_support L hw q (List.mem_of_mem_drop h)
  have moved : GatePhysical (Q6LifetimeResearch.move retired L.r0 P) ∧
      wires (Q6LifetimeResearch.move retired L.r0 P)⊆(junctionFootprint L).erase retired := by
    exact ⟨junction_move_physical _ _ _ phy,junction_move_support _ _ _ _ (sup.trans (coarse.trans env))
      (by simp [junctionFootprint,BalancedCleanup.Layout.r,BalancedCleanup.Layout.low])
      (fun h => (List.nodup_cons.mp pnd).1 (List.mem_toFinset.mp (coarse (sup h))))⟩
  have small := junction_raw_small oddMode true a b c L.sign L.parity (junction_raw_head_nodup L hw hn)
  have smallSupport := small.2.trans (junction_raw_leaf_envelope retired L hw hn member)
  have smallPhysical := small.1
  simp only [gatePhysical_append] at smallPhysical
  simp only [wires_append,Finset.union_subset_iff] at smallSupport
  let cleanup : Program := if oddMode then
    [.CX L.r0 L.parity,.CX a L.parity,.CX L.sign L.parity,.X L.parity,.CX L.rmsb L.one]
    else [.CX L.r0 L.parity,.CX a L.parity,.CX L.rmsb L.one]
  have finish := junction_small_resources retired L hw hn (List.mem_of_mem_drop member) cleanup (by
    cases oddMode <;> simp [cleanup,a,junctionCliffordPieces])
  have nt := junction_not_resources retired L hn (List.mem_of_mem_drop member) (rawTarget L)
    (by intro q hq; simp only [rawTarget,List.mem_append,List.mem_singleton] at hq; simp; tauto)
  have sc := junction_sign_resources retired L hn (List.mem_of_mem_drop member) L.sign L.y
    (by simp) (by intro q hq; simp [hq]) (by
      intro bad; exact BalancedCircuit.flagAway L hn L.sign (by simp) (by simp [bad]))
  rw [target] at nt
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true] at smallSupport smallPhysical finish ⊢
    simp only [rawSub,Q6LifetimeResearch.rawSubTail,source,target,List.getD_cons_zero,
      List.drop_succ_cons,List.drop_zero,gatePhysical_append,wires_append,Finset.union_subset_iff]
    dsimp only [P,xs,ys,a,b,c,cs,cleanup] at moved smallSupport smallPhysical finish
    simp only [Bool.false_eq_true,if_false,if_true] at finish
    clear ysplit csplit source target act pnd tailND src apart phy sup coarse env small
    constructor <;> tauto

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_compare_resources (exchange erase : Bool) (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    let p := if exchange then compare retired erase L else Q6LifetimeResearch.compare retired erase L
    GatePhysical p ∧ wires p⊆(junctionFootprint L).erase retired := by
  let A := if exchange then L.r else L.y
  let B := if exchange then L.y else L.r
  let cs := (Q6Structural.q6Carry L).take 255
  let a := A.getD 0 0
  let b := B.getD 0 0
  let c := cs.getD 0 0
  have widths := BalancedCleanup.widths L.toLayout hw
  have alen : A.length=256 := by cases exchange <;> simp [A,widths.2.1,widths.2.2.1]
  have blen : B.length=256 := by cases exchange <;> simp [B,widths.2.1,widths.2.2.1]
  have clen : cs.length=255 := p1_active_length L hw
  have ap := junction_head_split A (by omega)
  have bp := junction_head_split B (by omega)
  have cp := junction_head_split cs (by omega)
  have nd : (L.one::L.parity::(A++B++cs)).Nodup := by
    apply junction_nodup_mono _ _ (junction_active_nodup L hw hn)
    intro q
    cases exchange <;> simp only [A,B,cs,Bool.false_eq_true,if_false,if_true,
      List.count_cons,List.count_append,List.count_nil] <;> omega
  have headND : [a,b,L.one,c].Nodup := by
    apply junction_nodup_mono _ _ nd
    intro q
    conv_rhs => rw [ap,bp,cp]
    simp only [a,b,c,List.count_cons,List.count_append,List.count_nil]
    omega
  have preND : (L.one::L.parity::c::(A.drop 1++B.drop 1++cs.drop 1)).Nodup := by
    apply junction_nodup_mono _ _ nd
    intro q
    conv_rhs => rw [ap,bp,cp]
    simp only [c,List.count_cons,List.count_append,List.count_nil]
    omega
  let P := Q6LifetimeResearch.compareChain erase (A.drop 1) (B.drop 1) (cs.drop 1) c L.parity
  have phy : GatePhysical P := junction_compare_chain_physical erase _ _ _ _ _ (List.nodup_cons.mp preND).2
  have sup := junction_compare_chain_support erase (A.drop 1) (B.drop 1) (cs.drop 1) c L.parity
  have adata (q : Wire) (hq : q∈A) : q∈L.r++L.y := by
    cases exchange <;> simp only [A,Bool.false_eq_true,if_false,if_true] at hq <;>
      simp only [List.mem_append] <;> tauto
  have bdata (q : Wire) (hq : q∈B) : q∈L.r++L.y := by
    cases exchange <;> simp only [B,Bool.false_eq_true,if_false,if_true] at hq <;>
      simp only [List.mem_append] <;> tauto
  have env : (L.parity::c::(A.drop 1++B.drop 1++cs.drop 1)).toFinset⊆junctionFootprint L := by
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,or_assoc] at hq
    rcases hq with rfl|rfl|h|h|h
    · simp [junctionFootprint]
    · exact (Finset.mem_erase.mp (junction_active_head_erased retired L hw hn member)).2
    · exact junction_data_support L q (by
        have h := adata q (List.mem_of_mem_drop h)
        simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h ⊢
        tauto)
    · exact junction_data_support L q (by
        have h := bdata q (List.mem_of_mem_drop h)
        simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h ⊢
        tauto)
    · exact junction_active_support L hw q (List.mem_of_mem_drop h)
  have moved : GatePhysical (Q6LifetimeResearch.move retired L.one P) ∧
      wires (Q6LifetimeResearch.move retired L.one P)⊆(junctionFootprint L).erase retired :=
    ⟨junction_move_physical _ _ _ phy,junction_move_support _ _ _ _ (sup.trans env)
      (by simp [junctionFootprint])
      (fun h => (List.nodup_cons.mp preND).1 (List.mem_toFinset.mp (sup h)))⟩
  have am : a∈A := by
    have h : a∈a::A.drop 1 := by simp
    simpa only [a,←ap] using h
  have bm : b∈B := by
    have h : b∈b::B.drop 1 := by simp
    simpa only [b,←bp] using h
  have leafenv : ({a,b,L.one,c} : Finset Wire)⊆(junctionFootprint L).erase retired := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact junction_data_erased retired L hn (List.mem_of_mem_drop member) _ (by
        have h := adata a am; simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h ⊢; tauto)
    · exact junction_data_erased retired L hn (List.mem_of_mem_drop member) _ (by
        have h := bdata b bm; simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h ⊢; tauto)
    · exact junction_data_erased retired L hn (List.mem_of_mem_drop member) _ (by simp)
    · exact junction_active_head_erased retired L hw hn member
  have maj : GatePhysical (majority a b L.one c) ∧
      wires (majority a b L.one c)⊆(junctionFootprint L).erase retired := by
    refine ⟨majority_physical _ _ _ _ headND,?_⟩
    rw [junction_majority_support]
    exact leafenv
  have ers := And.intro (eraseCarry_physical a b L.one c) ((junction_erase_support a b L.one c).trans leafenv)
  have flip := junction_x_resources retired L hn (List.mem_of_mem_drop member) L.one (by simp)
  have nr := junction_not_resources retired L hn (List.mem_of_mem_drop member) (L.one::B) (by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl|hq
    · simp
    · have h := bdata q hq
      simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h ⊢
      tauto)
  cases exchange
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true]
    simp only [compare,Q6LifetimeResearch.compare,gatePhysical_append,wires_append,Finset.union_subset_iff]
    dsimp only [A,B,P,a,b,c,cs] at moved maj ers flip nr
    simp only [Bool.false_eq_true,if_false,if_true] at moved maj ers flip nr
    constructor <;> tauto

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_fold_small (oddMode sub : Bool) (p l o t : Wire) (nd : [p,l,o,t].Nodup) :
    GatePhysical (DirectPass.foldHead_mode oddMode sub p l o t) ∧
    GatePhysical (DirectPass.foldTail_mode oddMode sub p l o t) ∧
    wires (DirectPass.foldHead_mode oddMode sub p l o t)⊆{p,l,o,t} ∧
    wires (DirectPass.foldTail_mode oddMode sub p l o t)⊆{p,l,o,t} := by
  have flat := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
    not_false_eq_true,and_true] at flat
  cases oddMode <;> cases sub
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    · simp_all [DirectPass.foldHead_mode,GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ne_comm]
    · simp_all [DirectPass.foldTail_mode,GatePhysical,RecordedQuantum.PhysicalInstr,ProperGate,ne_comm]
    · intro q hq
      simp [DirectPass.foldHead_mode,wires,Instr.wires] at hq ⊢
      itauto
    · intro q hq
      simp [DirectPass.foldTail_mode,wires,Instr.wires,correctionWires] at hq ⊢
      itauto


theorem junction_fold_resources (oddMode sub : Bool) (retired : Wire) (L : Layout)
    (hn : L.wires.Nodup) (member : retired∈L.carry.take 254) :
    let p := if oddMode then (if sub then unfoldStep retired L else fold retired L)
      else (if sub then Q6LifetimeResearch.unfoldStep retired L else Q6LifetimeResearch.fold retired L)
    GatePhysical p ∧ wires p⊆(junctionFootprint L).erase retired := by
  have nd : [L.parity,L.lower,L.one,L.rmsb].Nodup := by
    apply junction_nodup_mono _ _ (BalancedCircuit.allND L hn)
    intro q
    simp only [BalancedCleanup.Layout.r,List.count_cons,List.count_append,List.count_nil]
    omega
  have small := junction_fold_small oddMode sub L.parity L.lower L.one L.rmsb nd
  have body := junction_fold_body_resources sub retired L hn
  let H := DirectPass.foldHead_mode oddMode sub L.parity L.lower L.one L.rmsb
  let T := DirectPass.foldTail_mode oddMode sub L.parity L.lower L.one L.rmsb
  let B := Q6LifetimeResearch.move retired L.rmsb
    (if sub then mappedSub (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one
      else mappedAdd (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one)
  have shape : (if oddMode then (if sub then unfoldStep retired L else fold retired L)
      else (if sub then Q6LifetimeResearch.unfoldStep retired L else Q6LifetimeResearch.fold retired L))=
      H++B++T := by
    cases oddMode <;> cases sub <;>
      simp only [H,B,T,DirectPass.foldHead_mode,DirectPass.foldTail_mode,fold,unfoldStep,
        Q6LifetimeResearch.fold,Q6LifetimeResearch.unfoldStep,Bool.false_eq_true,if_false,if_true,
        List.cons_append,List.nil_append,List.append_assoc]
  have env : ({L.parity,L.lower,L.one,L.rmsb} : Finset Wire)⊆(junctionFootprint L).erase retired := by
    intro q hq
    apply junction_data_erased retired L hn member q
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    simp only [BalancedCleanup.Layout.r,List.mem_append,List.mem_cons,List.mem_singleton,
      List.not_mem_nil,or_false]
    itauto
  rw [shape]
  refine ⟨?_,?_⟩
  · rw [gatePhysical_append,gatePhysical_append]
    exact ⟨⟨small.1,body.1⟩,small.2.1⟩
  · rw [wires_append,wires_append,Finset.union_subset_iff,Finset.union_subset_iff]
    exact ⟨⟨small.2.2.1.trans env,body.2⟩,small.2.2.2.trans env⟩

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem junction_heads_resources (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    JunctionSafe ((junctionFootprint L).erase retired)
      (if oddMode then junctionOddHead retired L else junctionStdHead retired L) := by
  let S := (junctionFootprint L).erase retired
  have mt := List.mem_of_mem_drop member
  have ra : JunctionSafe S (if oddMode then rawAdd retired L else Q6LifetimeResearch.rawAdd retired L) :=
    junction_raw_add_resources oddMode retired L hw hn member
  have fo : JunctionSafe S (if oddMode then fold retired L else Q6LifetimeResearch.fold retired L) :=
    junction_fold_resources oddMode false retired L hn mt
  have co : JunctionSafe S (if oddMode then compare retired true L else Q6LifetimeResearch.compare retired true L) :=
    junction_compare_resources oddMode true retired L hw hn member
  have pc := junction_prepare_compare_resources oddMode retired L hw hn mt
  have pr := junction_safe_reverse _ _ pc
  have ps := junction_prepare_sign_resources retired L hw hn mt
  have fb := junction_flip_bias_resources retired L hw hn mt
  have rot := junction_raw_rotate_resources true retired L hn mt
  have seed := junction_small_resources retired L hw hn mt
    (if oddMode then p1Seed L else GuardCompression.seed L) (by
      cases oddMode <;> simp [junctionCliffordPieces])
  have prep := junction_small_resources retired L hw hn mt (OneReuse.newPrepare L)
    (by simp [junctionCliffordPieces])
  have ex := junction_small_resources retired L hw hn mt
    (if oddMode then exposure L else Q6StructuralCell.exposure L) (by
      cases oddMode <;> simp [junctionCliffordPieces])
  have er := junction_safe_reverse _ _ ex
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true] at ra fo co pc pr seed ex er ⊢
    simp only [junctionOddHead,junctionStdHead,junction_safe_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨seed,ra⟩,prep⟩,rot⟩,fo⟩,ps⟩,fb⟩,pc⟩,ex⟩,co⟩,er⟩,pr⟩


theorem junction_rest_resources (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    let p := if oddMode then
      prepareCompare L++exposure L++compare retired false L++(exposure L).reverse++
        (prepareCompare L).reverse++BiasedInverse.unbiasView L++unfoldStep retired L++
        rotateLeft (rawTarget L)++[.CX L.parity L.r0]++rawSub retired L
      else junctionStdRest retired L
    JunctionSafe ((junctionFootprint L).erase retired) p := by
  let S := (junctionFootprint L).erase retired
  have mt := List.mem_of_mem_drop member
  have su : JunctionSafe S (if oddMode then rawSub retired L else Q6LifetimeResearch.rawSubTail retired L) :=
    junction_raw_sub_resources oddMode retired L hw hn member
  have un : JunctionSafe S (if oddMode then unfoldStep retired L else Q6LifetimeResearch.unfoldStep retired L) :=
    junction_fold_resources oddMode true retired L hn mt
  have co : JunctionSafe S (if oddMode then compare retired false L else Q6LifetimeResearch.compare retired false L) :=
    junction_compare_resources oddMode false retired L hw hn member
  have pc := junction_prepare_compare_resources oddMode retired L hw hn mt
  have pr := junction_safe_reverse _ _ pc
  have ub := junction_unbias_resources retired L hw hn mt
  have rot := junction_raw_rotate_resources false retired L hn mt
  have ex := junction_small_resources retired L hw hn mt
    (if oddMode then exposure L else Q6StructuralCell.exposure L) (by
      cases oddMode <;> simp [junctionCliffordPieces])
  have er := junction_safe_reverse _ _ ex
  have parity := junction_small_resources retired L hw hn mt [.CX L.parity L.r0]
    (by simp [junctionCliffordPieces])
  cases oddMode
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true] at su un co pc pr ex er ⊢
    simp only [junctionStdRest,junction_safe_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨pc,ex⟩,co⟩,er⟩,pr⟩,ub⟩,un⟩,rot⟩,parity⟩,su⟩


theorem junction_forward_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    JunctionSafe ((junctionFootprint L).erase retired) (forward retired L) := by
  have head := junction_heads_resources true retired L hw hn member
  have lit := junction_short_resources retired L hw hn h.toNat
  have view := junction_safe_reverse _ _ (junction_prepare_sign_resources retired L hw hn (List.mem_of_mem_drop member))
  have shape : forward retired L=junctionOddHead retired L++
      Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L h.toNat)++
      (BalancedCleanup.prepareSign L.toLayout).reverse := by
    simp only [forward,junctionOddHead,List.append_assoc]
  rw [shape,junction_safe_append,junction_safe_append]
  exact ⟨⟨head,lit⟩,view⟩


theorem junction_inverse_resources (retired : Wire) (L : Layout) (hw : L.Widths)
    (hn : L.wires.Nodup) (member : retired∈(L.carry.take 254).drop 1) :
    JunctionSafe ((junctionFootprint L).erase retired) (inverse retired L) := by
  have view := junction_prepare_sign_resources retired L hw hn (List.mem_of_mem_drop member)
  have lit := junction_short_resources retired L hw hn (encodeWord 255 (-h))
  have rest := junction_rest_resources true retired L hw hn member
  have shape : inverse retired L=(BalancedCleanup.prepareSign L.toLayout++
      Q6LifetimeResearch.move retired L.rmsb (shortConstAdd L (encodeWord 255 (-h))))++
      (prepareCompare L++exposure L++compare retired false L++(exposure L).reverse++
        (prepareCompare L).reverse++BiasedInverse.unbiasView L++unfoldStep retired L++
        rotateLeft (rawTarget L)++[.CX L.parity L.r0]++rawSub retired L) := by
    simp only [inverse,List.append_assoc]
  rw [shape,junction_safe_append,junction_safe_append]
  exact ⟨⟨view,lit⟩,rest⟩

end ECDSAAdd.Entrant.P1Life
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


theorem half_resources (retired : Wire) (divide : Bool) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (member : retired∈((Q6EndpointCell.ports w sign).carry.take 254).drop 1) :
    GatePhysical (half retired divide w sign) ∧ wires (half retired divide w sign)⊆
      (junctionFootprint (Q6EndpointCell.ports w sign)).erase retired := by
  let L := Q6EndpointCell.ports w sign
  have hw := Q6EndpointCell.ports_widths w sign
  have flip := junction_small_resources retired L hw hn (List.mem_of_mem_drop member) [.X L.sign]
    (by simp [junctionCliffordPieces])
  have f := junction_forward_resources retired L hw hn member
  have i := junction_inverse_resources retired L hw hn member
  change JunctionSafe ((junctionFootprint L).erase retired) (half retired divide w sign)
  have shape : half retired divide w sign=[.X sign]++
      (if divide then forward retired L else inverse retired L)++[.X sign] := rfl
  rw [shape,junction_safe_append,junction_safe_append]
  refine ⟨⟨flip,?_⟩,flip⟩
  cases divide
  · exact i
  · exact f


theorem junction_divide_resources (oddIn : Bool) (retired : Wire) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (member : retired∈((Q6EndpointCell.ports w sign).carry.take 254).drop 1) :
    let p := if oddIn then dend retired w sign else dstart retired w sign
    GatePhysical p ∧ wires p⊆(junctionFootprint (Q6EndpointCell.ports w sign)).erase retired := by
  let L := Q6EndpointCell.ports w sign
  let S := (junctionFootprint L).erase retired
  have hw := Q6EndpointCell.ports_widths w sign
  have mt := List.mem_of_mem_drop member
  have head := junction_heads_resources oddIn retired L hw hn member
  have tails := junction_emit_resources retired L hw hn mt
  have tail : JunctionSafe S (if oddIn then emitStandard retired L else emitOdd retired L) := by
    cases oddIn
    · exact tails.1
    · exact tails.2.2
  have recoder := recode_y_resources retired (!oddIn) L hw hn mt
  have body : JunctionSafe S
      ((if oddIn then junctionOddHead retired L else junctionStdHead retired L)++
        (if oddIn then emitStandard retired L else emitOdd retired L)++recode retired (!oddIn) L L.y) := by
    rw [junction_safe_append,junction_safe_append]
    exact ⟨⟨head,tail⟩,recoder⟩
  have flip := junction_small_resources retired L hw hn mt [.X L.sign]
    (by simp [junctionCliffordPieces])
  change JunctionSafe S (if oddIn then dend retired w sign else dstart retired w sign)
  have shape : (if oddIn then dend retired w sign else dstart retired w sign)=[.X sign]++
      ((if oddIn then junctionOddHead retired L else junctionStdHead retired L)++
        (if oddIn then emitStandard retired L else emitOdd retired L)++recode retired (!oddIn) L L.y)++
      [.X sign] := by
    cases oddIn <;> simp only [dstart,dend,L,Bool.false_eq_true,if_false,if_true,
      Bool.not_false,Bool.not_true,List.append_assoc]
  rw [shape,junction_safe_append,junction_safe_append]
  exact ⟨⟨flip,body⟩,flip⟩


theorem dstart_resources (retired : Wire) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (member : retired∈((Q6EndpointCell.ports w sign).carry.take 254).drop 1) :
    GatePhysical (dstart retired w sign) ∧ wires (dstart retired w sign)⊆
      (junctionFootprint (Q6EndpointCell.ports w sign)).erase retired :=
  junction_divide_resources false retired w sign hn member


theorem dend_resources (retired : Wire) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (member : retired∈((Q6EndpointCell.ports w sign).carry.take 254).drop 1) :
    GatePhysical (dend retired w sign) ∧ wires (dend retired w sign)⊆
      (junctionFootprint (Q6EndpointCell.ports w sign)).erase retired :=
  junction_divide_resources true retired w sign hn member


theorem mend_resources (retired : Wire) (w : Nat→Wire) (sign : Wire)
    (hn : (Q6EndpointCell.ports w sign).wires.Nodup)
    (member : retired∈((Q6EndpointCell.ports w sign).carry.take 254).drop 1) :
    GatePhysical (mend retired w sign) ∧ wires (mend retired w sign)⊆
      (junctionFootprint (Q6EndpointCell.ports w sign)).erase retired := by
  let L := Q6EndpointCell.ports w sign
  have hw := Q6EndpointCell.ports_widths w sign
  have mt := List.mem_of_mem_drop member
  have tails := junction_emit_resources retired L hw hn mt
  have recoder := recode_y_resources retired false L hw hn mt
  have rest := junction_rest_resources false retired L hw hn member
  have flip := junction_small_resources retired L hw hn mt [.X L.sign]
    (by simp [junctionCliffordPieces])
  change JunctionSafe ((junctionFootprint L).erase retired) (mend retired w sign)
  have shape : mend retired w sign=[.X sign]++recode retired false L L.y++
      acceptOdd retired L++junctionStdRest retired L++[.X sign] := rfl
  rw [shape]
  simp only [junction_safe_append]
  exact ⟨⟨⟨⟨flip,recoder⟩,tails.2.1⟩,rest⟩,flip⟩

end ECDSAAdd.Entrant.P1Life

end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


/-- The same numeric blocks as the record's lifetime footprint; no
cardinality-only substitution for the actual allowed wire locations. -/
theorem junction_footprint_ports (w : Nat→Wire) (sign : Wire) :
    junctionFootprint (Q6EndpointCell.ports w sign)=
      (sign::w 768::w 1797::w 1027::(wireBlock w 2056 256++wireBlock w 770 256++
        (wireBlock w 512 253++[w 1540]))).toFinset := by
  let L := Q6EndpointCell.ports w sign
  have rs : L.r=wireBlock w 2056 256 :=
    (OneBankCell5.ports_r w sign).trans (balancedSharedPorts_r w sign)
  have ys : L.y=wireBlock w 770 256 :=
    (OneBankCell5.ports_y w sign).trans (balancedSharedPorts_y w sign)
  have cs : L.carry=wireBlock w 512 253++[w 1540,w 1541,w 1026] := rfl
  have len : (wireBlock w 512 253).length=253 := by
    simp only [wireBlock,List.length_map,List.length_range']
  have bank : (wireBlock w 512 253++[w 1540,w 1541,w 1026]).take 254=
      wireBlock w 512 253++[w 1540] := by
    rw [List.take_append,List.take_of_length_le (by rw [len]; omega),len]
    rfl
  change (sign::w 768::w 1797::w 1027::(L.r++L.y++L.carry.take 254)).toFinset=_
  rw [rs,ys,cs,bank]
























end ECDSAAdd.Entrant.P1Life


end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic Challenge Baselines


def mappedLeafSlots (b : MappedBit) : Nat :=
  (if b.wire.isSome then 2 else 1)+(if b.flip then 1 else 0)

def mappedStepSlots (b : MappedBit) : Nat :=
  (if b.wire.isSome then 12 else 4)+(if b.flip then 5 else 0)

def mappedSlots : List MappedBit → Nat
  | [] => 0
  | [b] => mappedLeafSlots b
  | b::b'::bs => mappedStepSlots b+mappedSlots (b'::bs)


theorem mapped_leaf_slots (b : MappedBit) (y cin : Wire) :
    gateSlots (mappedSum b y cin)=mappedLeafSlots b := by
  rcases b with ⟨wire,flip⟩
  cases wire <;> cases flip <;> rfl


theorem mapped_step_slots (b : MappedBit) (y cin c : Wire) :
    gateSlots (mappedMajority b y cin c)+gateSlots (mappedEraseCarry b y cin c)+
      gateSlots (mappedSum b y cin)=mappedStepSlots b := by
  rcases b with ⟨wire,flip⟩
  cases wire <;> cases flip <;> rfl


theorem mapped_add_slots (bits : List MappedBit) (ys cs : List Wire) (cin : Wire)
    (hy : ys.length=bits.length) (hc : cs.length+1=bits.length) :
    gateSlots (mappedAdd bits ys cs cin)=mappedSlots bits := by
  induction bits generalizing ys cs cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases bs with
      | nil =>
        have e : ys=[] := List.eq_nil_of_length_eq_zero (by simpa using hy)
        subst ys
        exact mapped_leaf_slots b y cin
      | cons b' bs =>
        cases ys with
        | nil => simp at hy
        | cons y' ys =>
          cases cs with
          | nil => simp at hc
          | cons c cs =>
            have step := ih (y'::ys) cs c (by simpa using hy) (by simpa using hc)
            have head := mapped_step_slots b y cin c
            simp only [mappedAdd,gateSlots_append,step,mappedSlots]
            omega


theorem mapped_sub_slots (bits : List MappedBit) (ys cs : List Wire) (cin : Wire)
    (hy : ys.length=bits.length) (hc : cs.length+1=bits.length) :
    gateSlots (mappedSub bits ys cs cin)=mappedSlots bits+2*ys.length := by
  simp only [mappedSub,gateSlots_append,notRegister_gateSlots,mapped_add_slots bits ys cs cin hy hc]
  omega


def literalSlots : Nat → Nat → Nat
  | 0,_ => 0
  | 1,k => 1+k%2
  | n+2,k => 7+5*(k%2)+literalSlots (n+1) (k/2)


theorem literal_leaf_slots (bit : Bool) (x cin : Wire) :
    gateSlots (literalConstSum bit x cin)=1+bit.toNat := by cases bit <;> rfl


theorem literal_step_slots (bit : Bool) (x cin c one : Wire) :
    gateSlots (literalConstStep bit x cin c)+gateSlots (literalConstErase bit x cin c one)=7+5*bit.toNat := by
  cases bit <;> rfl


theorem literal_slots (xs cs : List Wire) (cin one : Wire) (k : Nat)
    (hc : cs.length+1=xs.length) :
    gateSlots (literalConstAdd xs cs cin one k)=literalSlots xs.length k := by
  induction xs generalizing cs cin k with
  | nil => simp at hc
  | cons x xs ih =>
    have bit : (decide (k%2=1)).toNat=k%2 := by
      have bound := Nat.mod_lt k (by decide : 0<2)
      by_cases h : k%2=1 <;> simp [h,Bool.toNat] <;> omega
    cases xs with
    | nil => simpa only [literalConstAdd,List.length_singleton,literalSlots,bit] using
        literal_leaf_slots (decide (k%2=1)) x cin
    | cons y ys =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        have step := ih cs c (k/2) (by simpa using hc)
        have head := literal_step_slots (decide (k%2=1)) x cin c one
        simp only [literalConstAdd,gateSlots_append,step,List.length_cons,literalSlots]
        rw [bit] at head
        omega


theorem rotate_slots (xs : List Wire) :
    gateSlots (rotateRight xs)=3*(xs.length-1) ∧
    gateSlots (rotateLeft xs)=3*(xs.length-1) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      simp only [rotateRight,rotateLeft,gateSlots_append,List.length_cons] at ih ⊢
      have head : gateSlots (swapBits x y)=3 := rfl
      rw [head]
      exact ⟨by omega,by omega⟩
end ECDSAAdd.Entrant.RouteA
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic Challenge Baselines


theorem compare_chain_slots (erase : Bool) (xs ys cs : List Wire) (cin target : Wire)
    (hl : xs.length=ys.length) (hc : cs.length+1=ys.length) :
    gateSlots (Q6LifetimeResearch.compareChain erase xs ys cs cin target)=10*cs.length+(if erase then 5 else 7) := by
  induction ys generalizing xs cs cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases xs with
    | nil => simp at hl
    | cons a as =>
      cases bs with
      | nil =>
        have az : as=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        have cz : cs=[] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst as cs
        cases erase <;> rfl
      | cons b' bs =>
        cases as with
        | nil => simp at hl
        | cons a' as =>
          cases cs with
          | nil => simp at hc
          | cons c cs =>
            have step := ih (a'::as) cs c (by simpa using hl) (by simpa using hc)
            have maj : gateSlots (majority a b cin c)=6 := rfl
            have ers : gateSlots (eraseCarry a b cin c)=4 := rfl
            simp only [Q6LifetimeResearch.compareChain,gateSlots_append,step,maj,ers,List.length_cons]
            omega


theorem add_top_slots (xs ys cs : List Wire) (cin : Wire)
    (hy : ys.length=xs.length) (hc : cs.length+2=xs.length) :
    gateSlots (Q6LifetimeResearch.addTop xs ys cs cin)=12*cs.length+9 := by
  induction cs generalizing xs ys cin with
  | nil =>
    cases xs with
    | nil => simp at hc
    | cons a xs =>
      cases xs with
      | nil => simp at hc
      | cons a' as =>
        have az : as=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at hc; omega)
        subst as
        cases ys with
        | nil => simp at hy
        | cons b ys =>
          cases ys with
          | nil => simp at hy
          | cons z zs =>
            have zz : zs=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at hy; omega)
            subst zs
            rfl
  | cons c cs ih =>
    cases xs with
    | nil => simp at hc
    | cons a xs =>
      cases xs with
      | nil => simp at hc
      | cons a' as =>
        cases as with
        | nil => simp at hc
        | cons a'' as =>
          cases ys with
          | nil => simp at hy
          | cons b ys =>
            cases ys with
            | nil => simp at hy
            | cons b' bs =>
              cases bs with
              | nil => simp at hy
              | cons b'' bs =>
                have step := ih (a'::a''::as) (b'::b''::bs) c (by simpa using hy) (by simpa using hc)
                have maj : gateSlots (majority a b cin c)=6 := rfl
                have ers : gateSlots (eraseCarry a b cin c)=4 := rfl
                have tail : gateSlots [.CX a b,.CX cin b]=2 := rfl
                simp only [Q6LifetimeResearch.addTop,gateSlots_append,step,maj,ers,tail,List.length_cons]
                omega
end ECDSAAdd.Entrant.RouteA
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic


def mappedShapeSlots : List (Bool×Bool) → Nat
  | [] => 0
  | [(wire,flip)] => (if wire then 2 else 1)+(if flip then 1 else 0)
  | (wire,flip)::b::bs => (if wire then 12 else 4)+(if flip then 5 else 0)+mappedShapeSlots (b::bs)


theorem mapped_slots_shape (bits : List MappedBit) :
    mappedSlots bits=mappedShapeSlots (bits.map (fun b => (b.wire.isSome,b.flip))) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons c cs =>
      simpa only [mappedSlots,mappedShapeSlots,List.map_cons,mappedStepSlots] using
        congrArg (fun n => mappedStepSlots b+n) ih


end ECDSAAdd.Entrant.RouteA
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField Challenge Baselines
attribute [local irreducible] P1Life.half P1Life.forward P1Life.inverse P1Life.dstart P1Life.dend P1Life.mend


theorem slot_layout_lengths (L : Layout) (hw : L.Widths) :
    L.low.length=255 ∧ L.r.length=256 ∧ L.y.length=256 ∧
    (rawTarget L).length=257 ∧ ((Q6Structural.q6Carry L).take 255).length=255 := by
  have a := BalancedCleanup.widths L.toLayout hw
  exact ⟨a.1,a.2.1,a.2.2.1,by simp [rawTarget,a.2.1],P1Life.p1_active_length L hw⟩


theorem slot_views (L : Layout) (hw : L.Widths) :
    gateSlots (BalancedCleanup.prepareSign L.toLayout)=257 ∧
    gateSlots (P1Life.prepareCompare L)=1281 ∧
    gateSlots (BalancedCleanup.prepareCompare L.toLayout)=1282 ∧
    gateSlots (BiasedInverse.unbiasView L)=258 := by
  have len := slot_layout_lengths L hw
  have rot := rotate_slots L.r
  simp only [BalancedCleanup.prepareSign,P1Life.prepareCompare,BalancedCleanup.prepareCompare,
    BiasedInverse.unbiasView,gateSlots_append,reverse_gateSlots,signComplement_gateSlots,
    len.2.1,len.2.2.1,rot.2,gateSlots_cons,gateSlots_nil,instructionSlots]
  exact ⟨by first | omega | exact True.intro,by first | omega | exact True.intro,by first | omega | exact True.intro,by first | omega | exact True.intro⟩


theorem slot_fold (oddMode sub : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    gateSlots (if oddMode then (if sub then P1Life.unfoldStep retired L else P1Life.fold retired L)
      else (if sub then Q6LifetimeResearch.unfoldStep retired L else Q6LifetimeResearch.fold retired L))=
      3080+(if sub then 510+11 else if oddMode then 10 else 9) := by
  have len := slot_layout_lengths L hw
  have bl : (ShortBiasedFold.lowBits L).length=L.low.length := by rw [ShortBiasedFold.lowBits_length,len.1]
  have cl : (L.carry.take 254).length+1=(ShortBiasedFold.lowBits L).length := by
    rw [bl,len.1];simp [List.length_take,hw.2.2]
  have a := mapped_add_slots (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one bl.symm cl
  have b := mapped_sub_slots (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one bl.symm cl
  have cost : mappedSlots (ShortBiasedFold.lowBits L)=3080 := by
    rw [mapped_slots_shape]
    change mappedShapeSlots ((List.range 255).map (fun i => (true,BiasedCircuit.jh.testBit i)))=3080
    decide +kernel
  rw [cost] at a b
  cases oddMode <;> cases sub
  all_goals simp only [P1Life.fold,P1Life.unfoldStep,Q6LifetimeResearch.fold,Q6LifetimeResearch.unfoldStep,
    Bool.false_eq_true,if_false,if_true,Q6LifetimeResearch.move,rename_gateSlots,gateSlots_append,
    a,b,len.1,gateSlots_cons,gateSlots_nil,instructionSlots,List.length_cons,List.length_nil]
  all_goals first | omega | exact True.intro


theorem slot_raw_add (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    gateSlots (if oddMode then P1Life.rawAdd retired L else Q6LifetimeResearch.rawAdd retired L)=3586 := by
  have len := slot_layout_lengths L hw
  have tail := CoherentTail.addPrefix_gateSlots (L.ylow.drop 1) (L.low.drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1) L.ymsb L.rmsb L.one
    (((Q6Structural.q6Carry L).take 255).getD 0 0)
    (by simp [List.length_drop,hw.2.1,len.1]) (by simp [List.length_drop,hw.2.1,len.2.2.2.2])
  simp only [List.length_drop,hw.2.1] at tail
  cases oddMode
  all_goals simp only [Bool.false_eq_true,if_false,if_true,P1Life.rawAdd,Q6LifetimeResearch.rawAdd,
    Q6LifetimeResearch.move,rename_gateSlots,gateSlots_append,reverse_gateSlots,signComplement_gateSlots,
    len.2.2.1,tail,P1Life.orMajor,P1Life.orErase,majority,eraseCarry,
    gateSlots_cons,gateSlots_nil,instructionSlots,List.length_cons,List.length_nil]
  all_goals first | omega | exact True.intro


theorem slot_compare (exchange erase : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    gateSlots (if exchange then P1Life.compare retired erase L else Q6LifetimeResearch.compare retired erase L)=
      (if erase then 3071 else 3073) := by
  have len := slot_layout_lengths L hw
  have a := compare_chain_slots erase (L.r.drop 1) (L.y.drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0) L.parity
    (by simp [List.length_drop,len.2.1,len.2.2.1])
    (by simp [List.length_drop,len.2.2.1,len.2.2.2.2])
  have b := compare_chain_slots erase (L.y.drop 1) (L.r.drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0) L.parity
    (by simp [List.length_drop,len.2.1,len.2.2.1])
    (by simp [List.length_drop,len.2.1,len.2.2.2.2])
  simp only [List.length_drop,len.2.2.2.2] at a b
  cases exchange <;> cases erase
  all_goals simp only [Bool.false_eq_true,if_false,if_true,P1Life.compare,Q6LifetimeResearch.compare,
    Q6LifetimeResearch.move,rename_gateSlots,gateSlots_append,notRegister_gateSlots,
    List.length_cons,len.2.1,len.2.2.1,a,b,majority,eraseCarry,
    gateSlots_cons,gateSlots_nil,instructionSlots,List.length_nil]
  all_goals first | omega | exact True.intro


theorem slot_raw_sub (oddMode : Bool) (retired : Wire) (L : Layout) (hw : L.Widths) :
    gateSlots (if oddMode then P1Life.rawSub retired L else Q6LifetimeResearch.rawSubTail retired L)=
      (if oddMode then 4104 else 4102) := by
  have len := slot_layout_lengths L hw
  have sl : (GuardCompression.source L).length=257 := by simp [GuardCompression.source,len.2.2.1]
  have tail := add_top_slots ((GuardCompression.source L).drop 1) ((rawTarget L).drop 1)
    (((Q6Structural.q6Carry L).take 255).drop 1) (((Q6Structural.q6Carry L).take 255).getD 0 0)
    (by simp [List.length_drop,sl,len.2.2.2.1])
    (by simp [List.length_drop,sl,len.2.2.2.2])
  simp only [List.length_drop,len.2.2.2.2] at tail
  cases oddMode
  all_goals simp only [Bool.false_eq_true,if_false,if_true,P1Life.rawSub,Q6LifetimeResearch.rawSubTail,
    Q6LifetimeResearch.move,rename_gateSlots,gateSlots_append,signComplement_gateSlots,
    notRegister_gateSlots,len.2.2.1,len.2.2.2.1,tail,P1Life.orMajor,P1Life.orErase,majority,eraseCarry,
    gateSlots_cons,gateSlots_nil,instructionSlots,List.length_cons,List.length_nil]
  all_goals first | omega | exact True.intro
end ECDSAAdd.Entrant.RouteA
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField Challenge Baselines
attribute [local irreducible] P1Life.half P1Life.forward P1Life.inverse P1Life.dstart P1Life.dend P1Life.mend


theorem slot_short (L : Layout) (hw : L.Widths) :
    gateSlots (P1Life.shortConstAdd L h.toNat)=2989 ∧
    gateSlots (P1Life.shortConstAdd L (encodeWord 255 (-h)))=1785 := by
  have len := slot_layout_lengths L hw
  have cl : (L.carry.take 251).length+1=(L.low.drop 3).length := by
    simp [List.length_take,List.length_drop,hw.2.2,len.1]
  have a := literal_slots (L.low.drop 3) (L.carry.take 251) (L.low.getD 2 0) L.one (h.toNat/8) cl
  have b := literal_slots (L.low.drop 3) (L.carry.take 251) (L.low.getD 2 0) L.one (encodeWord 255 (-h)/8) cl
  have ca : literalSlots 252 (h.toNat/8)=2988 := by decide +kernel
  have cb : literalSlots 252 (encodeWord 255 (-h)/8)=1784 := by decide +kernel
  simp only [List.length_drop,len.1] at a b
  simp only [P1Life.shortConstAdd,gateSlots_append,a,b,ca,cb,gateSlots_cons,gateSlots_nil,instructionSlots]
  exact ⟨True.intro,True.intro⟩


theorem slot_half (retired : Wire) (divide : Bool) (w : Nat→Wire) (sign : Wire) :
    gateSlots (P1Life.half retired divide w sign)=(if divide then 16594 else 16415) := by
  let L := Q6EndpointCell.ports w sign
  have hw := Q6EndpointCell.ports_widths w sign
  have len := slot_layout_lengths L hw
  have a := slot_raw_add true retired L hw
  have b := slot_fold true false retired L hw
  have c := slot_compare true true retired L hw
  have d := slot_short L hw
  have e := slot_views L hw
  have f := slot_fold true true retired L hw
  have g := slot_compare true false retired L hw
  have i := slot_raw_sub true retired L hw
  have rt := rotate_slots (rawTarget L)
  simp only [if_true,Bool.false_eq_true,if_false] at a b c f g i
  have shape : P1Life.half retired divide w sign=[.X sign]++
    (if divide then P1Life.forward retired L else P1Life.inverse retired L)++[.X sign] := by simp only [P1Life.half]; rfl
  rw [shape]
  cases divide
  all_goals simp only [P1Life.forward,P1Life.inverse,Bool.false_eq_true,if_false,if_true,
    gateSlots_append,reverse_gateSlots,Q6LifetimeResearch.move,rename_gateSlots,
    a,b,c,d.1,d.2,e.1,e.2.1,e.2.2.2,f,g,i,rt.1,rt.2,len.2.2.2.1,
    P1Life.p1Seed,OneReuse.newPrepare,BiasedCircuit.flipBias,P1Life.exposure,
    gateSlots_cons,gateSlots_nil,instructionSlots]
  all_goals first | omega | exact True.intro



end ECDSAAdd.Entrant.RouteA
end

end P1CertsSection

/-! ### JointOdd -/
section JointOddSection

/-
Joint first-step odd-word kernels (JointOdd1588) and static/converter certificates
for P1Life and HalfConvertOdd on ShorECDLP.
Ported from Apache-2.0 ecdsafail-lean (cryptography.consulting attribution).
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

open ECDSAAdd ECDSAAdd.Frontier

section
namespace ECDSAAdd.Entrant.StairLoan
def maskOf : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x ||| maskOf xs

theorem testBit_maskOf : ∀ (l : List Nat) (q : Nat), (maskOf l).testBit q = decide (q ∈ l)
  | [], q => by simp [maskOf]
  | x :: xs, q => by
    simp only [maskOf, Nat.testBit_or, testBit_maskOf xs q, Nat.testBit_two_pow,
      List.mem_cons, Bool.decide_or]
    congr 1
    exact decide_eq_decide.mpr eq_comm
end ECDSAAdd.Entrant.StairLoan

namespace ECDSAAdd.Entrant.JointForward1588
open Arithmetic
theorem xwrap_run (G : Wire) (P : Program) (m : List Bool) (s : State) :
    run ([.X G] ++ P ++ [.X G]) m s = run [.X G] [] (run P m (run [.X G] [] s)) := by
  have xm : measurementCount [Instr.X G] = 0 := rfl
  have any (r : List Bool) (t : State) : run [Instr.X G] r t = run [Instr.X G] [] t := by
    have h := run_take [Instr.X G] r t
    rw [xm, List.take_zero] at h
    exact h.symm
  rw [run_append ([Instr.X G] ++ P) [Instr.X G], any, run_append [Instr.X G] P, xm, List.take_zero,
    List.drop_zero, measurementCount_append, xm, Nat.zero_add, run_take]
end ECDSAAdd.Entrant.JointForward1588

namespace ECDSAAdd.Entrant.EntryRetained5
open Arithmetic BalancedCircuit
theorem data_member (L : Layout) (q : Wire) (hq : q ∈ L.r ++ L.y ++ L.carry) : q ∈ L.wires := by
  simp only [Layout.wires, BalancedCleanup.Layout.wires, BalancedCleanup.Layout.r,
    BalancedCleanup.Layout.low, BalancedCleanup.Layout.y, List.mem_append, List.mem_cons, List.mem_singleton] at hq ⊢
  itauto
end ECDSAAdd.Entrant.EntryRetained5

namespace ECDSAAdd.Entrant.FirstInverse5
open Arithmetic BalancedCircuit
theorem work_no_data (L : Layout) (hn : L.wires.Nodup) (q : Wire) (hq : q ∈ work L) :
    q ∉ L.r ∧ q ∉ L.y := by
  have nd := allND L hn
  have h := List.nodup_iff_count.mp nd q
  have w := List.count_pos_iff.mpr hq
  constructor <;> intro bad <;> have b := List.count_pos_iff.mpr bad
  all_goals
    simp only [work, List.count_append, List.count_cons, List.count_nil] at w
    simp only [BalancedCleanup.Layout.r, BalancedCleanup.Layout.y, BalancedCleanup.Layout.low,
      List.count_append, List.count_cons, List.count_nil] at h b
    omega
end ECDSAAdd.Entrant.FirstInverse5
end

section
namespace ECDSAAdd.Entrant.JointOdd1588
open ECDSAAdd Arithmetic Challenge Baselines BalancedField Secp256k1 RecordedQuantum

def OddDomain (R : Int) : Prop := -q - 1 ≤ R ∧ R ≤ q - 1

def oddRep (x : Fp) : Int :=
  let z := centerFp x
  if z < 0 then z + q else z - q - 1

def oddWord (x : Fp) : Nat := encodeWord 256 (oddRep x)

def oddDecode (R : Int) : Fp := (R : Fp) + 1 / 2

theorem two_ne_zero : (2 : Fp) ≠ 0 := by decide

theorem q_field : (q : Fp) + 1 / 2 = 0 := by
  have eq := congrArg (fun z : Int => (z : Fp)) constants.2.1
  have qp : (2 : Fp) * (q : Fp) + 1 = 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, ZMod.natCast_self] using eq.symm
  apply mul_left_cancel₀ two_ne_zero
  calc
    (2 : Fp) * ((q : Fp) + 1 / 2) = 2 * (q : Fp) + 1 := by field_simp [two_ne_zero]
    _ = 2 * 0 := by simpa using qp

theorem oddRep_bounds (x : Fp) : OddDomain (oddRep x) := by
  have hz := centerFp_bounds x
  unfold Centered at hz
  dsimp only [oddRep, OddDomain]
  split_ifs <;> omega

theorem oddRep_field (x : Fp) : oddDecode (oddRep x) = x := by
  have hq := q_field
  dsimp only [oddDecode, oddRep]
  split_ifs
  · push_cast
    rw [add_assoc, hq, add_zero, centerFp_cast]
  · push_cast
    calc
      (centerFp x : Fp) - (q : Fp) - 1 + 1 / 2 = (centerFp x : Fp) := by
        field_simp [two_ne_zero] at hq ⊢
        linear_combination -hq
      _ = x := centerFp_cast x

theorem oddDomain_unique (R T : Int) (hr : OddDomain R) (ht : OddDomain T)
    (eq : oddDecode R = oddDecode T) : R = T := by
  have fieldEq : ((R + 1 : Int) : Fp) = ((T + 1 : Int) : Fp) := by
    simp only [oddDecode] at eq
    push_cast
    linear_combination eq
  have u := centered_cast_unique (R + 1) (T + 1)
    (by unfold OddDomain at hr; unfold Centered; omega)
    (by unfold OddDomain at ht; unfold Centered; omega) fieldEq
  omega

theorem oddRep_inverse (R : Int) (hr : OddDomain R) : oddRep (oddDecode R) = R :=
  oddDomain_unique _ _ (oddRep_bounds _) hr (oddRep_field _)

theorem oddRep_zero : oddRep 0 = -q - 1 := by
  apply oddDomain_unique _ _ (oddRep_bounds 0)
  · have hc := constants; unfold OddDomain; omega
  · rw [oddRep_field]
    simp only [oddDecode, Int.cast_sub, Int.cast_neg, Int.cast_one]
    have hq := q_field
    calc (0 : Fp) = -((q : Fp) + 1 / 2) := by rw [hq, neg_zero]
      _ = -(q : Fp) - 1 + 1 / 2 := by field_simp [two_ne_zero]; ring

theorem oddWord_lt (x : Fp) : oddWord x < 2 ^ 256 := by
  unfold oddWord encodeWord
  have h := oddRep_bounds x
  have hc := constants
  unfold OddDomain at h
  omega

theorem oddWord_zero_ne : oddWord 0 ≠ 0 := by
  unfold oddWord
  rw [oddRep_zero]
  norm_num [encodeWord, q, p]

theorem oddWord_injective : Function.Injective oddWord := by
  intro a b hab
  have ha := oddRep_bounds a
  have hb := oddRep_bounds b
  have hc := constants
  unfold OddDomain at ha hb
  have hrep : oddRep a = oddRep b := by
    unfold oddWord encodeWord at hab
    omega
  rw [← oddRep_field a, ← oddRep_field b, hrep]

theorem oddRep_neg (Z : Fp) (hZ : Z ≠ 0) : oddRep (-Z) = -oddRep Z - 1 := by
  have hb := oddRep_bounds Z
  unfold OddDomain at hb
  have hne : oddRep Z ≠ -q - 1 := by
    intro eq
    apply hZ
    rw [← oddRep_field Z, eq, ← oddRep_zero, oddRep_field]
  have hd : OddDomain (-oddRep Z - 1) := by unfold OddDomain; omega
  apply oddDomain_unique _ _ (oddRep_bounds _) hd
  rw [oddRep_field]
  simp only [oddDecode, Int.cast_sub, Int.cast_neg, Int.cast_one]
  have hf := oddRep_field Z
  simp only [oddDecode] at hf
  calc -Z = -((oddRep Z : Fp) + 1 / 2) := by rw [hf]
    _ = -(oddRep Z : Fp) - 1 + 1 / 2 := by field_simp [two_ne_zero]; ring

def oddHalfStep : Int := (q + 1) / 2
def oddHalfConst : Nat := oddHalfStep.toNat
def negOddHalfConst : Nat := 2 ^ 256 - oddHalfConst

def oddHalfSigned (w : Int) : Int :=
  w / 2 + if w % 2 ≠ 0 then oddHalfStep else -oddHalfStep

theorem oddHalfStep_facts :
    2 * oddHalfStep = q + 1 ∧
    oddHalfStep % 4 = 0 ∧
    oddHalfConst % 8 = 4 ∧
    negOddHalfConst % 8 = 4 ∧
    oddHalfConst < 2 ^ 255 ∧
    negOddHalfConst < 2 ^ 256 := by
  norm_num [oddHalfStep, oddHalfConst, negOddHalfConst, q, p, Int.toNat]

theorem oddHalfSigned_domain (w : Int) (hw : OddDomain w) :
    OddDomain (oddHalfSigned w) ∧
    oddDecode (oddHalfSigned w) = oddDecode w / 2 ∧
    (oddHalfSigned w < 0 ↔ w % 2 = 0) := by
  have hs := oddHalfStep_facts
  have hc := constants
  unfold OddDomain at hw ⊢
  unfold oddHalfSigned
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> omega
  · have hdouble : 2 * (w / 2 + if w % 2 ≠ 0 then oddHalfStep else -oddHalfStep) + 1 =
        if w % 2 ≠ 0 then w + (q + 1) else w - q := by
      split_ifs <;> omega
    have hq := q_field
    have hcast := congrArg (fun z : Int => (z : Fp)) hdouble
    have heq : (2 : Fp) * oddDecode (w / 2 + if w % 2 ≠ 0 then oddHalfStep else -oddHalfStep) =
        oddDecode w := by
      simp only [oddDecode]
      have h2 : (2 : Fp) * (((w / 2 + if w % 2 ≠ 0 then oddHalfStep else -oddHalfStep : Int) : Fp) + 1 / 2) =
          2 * ((w / 2 + if w % 2 ≠ 0 then oddHalfStep else -oddHalfStep : Int) : Fp) + 1 := by
        field_simp [two_ne_zero]
      rw [h2]
      have hcast' : (2 : Fp) * ((w / 2 + if w % 2 ≠ 0 then oddHalfStep else -oddHalfStep : Int) : Fp) + 1 =
          ((if w % 2 ≠ 0 then w + (q + 1) else w - q : Int) : Fp) := by
        simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using hcast
      rw [hcast']
      split_ifs
      · push_cast
        calc (w : Fp) + ((q : Fp) + 1) = (w : Fp) + 1 / 2 + ((q : Fp) + 1 / 2) := by
              field_simp [two_ne_zero]; ring
          _ = (w : Fp) + 1 / 2 := by rw [hq, add_zero]
      · push_cast
        calc (w : Fp) - (q : Fp) = (w : Fp) + 1 / 2 - ((q : Fp) + 1 / 2) := by
              field_simp [two_ne_zero]; ring
          _ = (w : Fp) + 1 / 2 := by rw [hq, sub_zero]
    apply mul_left_cancel₀ two_ne_zero
    rw [heq]
    field_simp [two_ne_zero]
  · split_ifs <;> omega

theorem oddHalfSigned_q : oddHalfSigned q = q ∧ ¬ (q < 0) ∧ q % 2 ≠ 0 := by
  have hs := oddHalfStep_facts
  have hc := constants
  unfold oddHalfSigned
  refine ⟨?_, by omega, by omega⟩
  have hodd : q % 2 ≠ 0 := by norm_num [q, p]
  rw [if_pos hodd]
  omega

theorem encodeWord_complement (z : Int) (hlo : -(2 ^ 255 : Int) ≤ z) (hhi : z < (2 ^ 255 : Int)) :
    2 ^ 256 - 1 - encodeWord 256 z = encodeWord 256 (-z - 1) := by
  unfold encodeWord
  omega

theorem encodeWord_q_eq : encodeWord 256 q = 2 ^ 256 - 1 - oddWord 0 := by
  have hc := constants
  rw [oddWord, oddRep_zero]
  have h := encodeWord_complement (-q - 1) (by omega) (by omega)
  have heq : -(-q - 1) - 1 = q := by omega
  rw [heq] at h
  exact h.symm

theorem encodeWord_testBit255 (z : Int) (hlo : -(2 ^ 255 : Int) ≤ z) (hhi : z < (2 ^ 255 : Int)) :
    (encodeWord 256 z).testBit 255 = decide (z < 0) := by
  unfold encodeWord
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  omega

theorem encodeWord_mod2 (z : Int) :
    (encodeWord 256 z % 2 = 1) ↔ z % 2 ≠ 0 := by
  unfold encodeWord
  omega

theorem encodeWord_asr (w : Int) (hlo : -(2 ^ 255 : Int) ≤ w) (hhi : w < (2 ^ 255 : Int)) :
    encodeWord 256 (w / 2) =
      encodeWord 256 w / 2 + if w < 0 then 2 ^ 255 else 0 := by
  unfold encodeWord
  split_ifs <;> omega

theorem oddHalf_mod_eq (w : Int) (hw : -q - 1 ≤ w ∧ w ≤ q) :
    (encodeWord 256 (w / 2) +
      if w % 2 ≠ 0 then oddHalfConst else negOddHalfConst) % 2 ^ 256 =
      encodeWord 256 (oddHalfSigned w) := by
  have hs := oddHalfStep_facts
  have hc := constants
  unfold oddHalfSigned encodeWord negOddHalfConst
  have h1 : (oddHalfConst : Int) = oddHalfStep := by
    unfold oddHalfConst; omega
  split_ifs <;> omega

theorem testBit_complement (n x k : Nat) (hx : x < 2 ^ n) (hk : k < n) :
    (2 ^ n - 1 - x).testBit k = !(x.testBit k) := by
  induction n generalizing x k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.testBit_zero]
      have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      cases hx2 : x % 2 with
      | zero => simp [show (2 ^ (n + 1) - 1 - x) % 2 = 1 by rw [Nat.pow_succ]; omega]
      | succ r =>
        have hr : r = 0 := by have := Nat.mod_lt x (by decide : 0 < 2); omega
        subst hr
        simp [show (2 ^ (n + 1) - 1 - x) % 2 = 0 by rw [Nat.pow_succ]; omega]
    | succ k =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 ^ (n + 1) - 1 - x) / 2 = 2 ^ n - 1 - x / 2 := by
        rw [Nat.pow_succ]; omega
      rw [hdiv]
      exact ih (x / 2) k (by rw [Nat.pow_succ] at hx; omega) (by omega)

theorem negOddHalf_bit_eq (i : Nat) (hi : 3 ≤ i) (h256 : i < 256) :
    negOddHalfConst.testBit i = !(oddHalfConst.testBit i) := by
  have hs := oddHalfStep_facts
  have hcomp : negOddHalfConst / 8 = 2 ^ 253 - 1 - oddHalfConst / 8 := by
    unfold negOddHalfConst; omega
  have shift (n : Nat) : n.testBit i = (n / 8).testBit (i - 3) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_div_two_pow]
    congr 1; omega
  rw [shift negOddHalfConst, shift oddHalfConst, hcomp]
  exact testBit_complement 253 (oddHalfConst / 8) (i - 3) (by omega) (by omega)

-- ============================================================================
-- Measurement-based equality-toggle (`eqToggle`) and copy erasure (`eraseCopy`)
-- ============================================================================

/-- For a zero literal, add the linear term on the target instead of negating the input. -/
def andChainStep (acc y a : Wire) (b : Bool) : Program :=
  if b then [.CCX acc y a] else [.CX acc a, .CCX acc y a]

def eraseAndChainStep (acc y a : Wire) (b : Bool) : Program :=
  if b then [.measureX a [] [.CZ acc y]]
  else [.measureX a [] [.Z acc, .CZ acc y]]

def andChain (acc : Wire) : List Wire → List Wire → Nat → Program
  | y :: ys, a :: anc, k => andChainStep acc y a (k % 2 = 1) ++ andChain a ys anc (k / 2)
  | _, _, _ => []

def eraseAndChain (acc : Wire) : List Wire → List Wire → Nat → Program
  | y :: ys, a :: anc, k => eraseAndChain a ys anc (k / 2) ++ eraseAndChainStep acc y a (k % 2 = 1)
  | _, _, _ => []

def eqToggle (acc : Wire) (ys anc rs : List Wire) (k : Nat) : Program :=
  andChain acc ys anc k ++ signComplement (anc.getLastD acc) rs ++ eraseAndChain acc ys anc k

def eraseCopy (j : Wire) : List Wire → List Wire → Program
  | x :: xs, y :: ys => [.measureX y [] [.CZ j x]] ++ eraseCopy j xs ys
  | _, _ => []

private theorem nodup_ne_of_count {l : List Wire} (hn : l.Nodup) {a b : Wire}
    (h : a = b → 2 ≤ l.count a) : a ≠ b := by
  intro e
  have c := List.nodup_iff_count.mp hn a
  have h2 := h e
  omega

theorem eraseAnd_single (a b t : Wire) (ha : a ≠ t) (hb : b ≠ t) (s : State) (m : List Bool)
    (ht : s.basis t = (s.basis a && s.basis b)) :
    run [.measureX t [] [.CZ a b]] m s = ⟨s.phase, writeBit s.basis t false⟩ := by
  cases hr : m.head?.getD false <;>
    simp [run, measureAndCorrect, correct, writeBit, ha, hb, ht, hr]

theorem andChainStep_run (acc y a : Wire) (b : Bool)
    (_h1 : acc ≠ y) (h2 : acc ≠ a) (h3 : y ≠ a)
    (s : State) (m : List Bool) (ha : s.basis a = false) :
    run (andChainStep acc y a b) m s =
      ⟨s.phase, writeBit s.basis a (s.basis acc && (s.basis y == b))⟩ := by
  apply State.extensionality
  · cases b <;> rfl
  · funext q
    by_cases hit : q = a
    · subst q
      cases b <;> cases hx : s.basis acc <;> cases hy : s.basis y <;>
        simp [andChainStep, run, writeBit, h2, h3, ha, hx, hy]
    · cases b <;> simp [andChainStep, run, writeBit, hit]

theorem eraseAndChainStep_run (acc y a : Wire) (b : Bool)
    (_h1 : acc ≠ y) (h2 : acc ≠ a) (h3 : y ≠ a)
    (s : State) (m : List Bool)
    (ha : s.basis a = (s.basis acc && (s.basis y == b))) :
    run (eraseAndChainStep acc y a b) m s = ⟨s.phase, writeBit s.basis a false⟩ := by
  cases b with
  | true => exact eraseAnd_single acc y a h2 h3 s m (by simpa using ha)
  | false =>
    cases hr : m.headD false <;> cases hx : s.basis acc <;> cases hy : s.basis y <;>
      simp_all [eraseAndChainStep, run, measureAndCorrect, correct, writeBit]

theorem andChain_counts (acc : Wire) (ys anc : List Wire) (k : Nat) (hl : ys.length = anc.length) :
    toffoliCount (andChain acc ys anc k) = ys.length ∧
    measurementCount (andChain acc ys anc k) = 0 := by
  induction ys generalizing acc anc k with
  | nil => cases anc <;> simp [andChain, toffoliCount, measurementCount]
  | cons y ys ih =>
    cases anc with
    | nil => simp at hl
    | cons a anc =>
      have h := ih a anc (k / 2) (by simpa using hl)
      have hs : toffoliCount (andChainStep acc y a (k % 2 = 1)) = 1 ∧
          measurementCount (andChainStep acc y a (k % 2 = 1)) = 0 := by
        cases decide (k % 2 = 1) <;> simp [andChainStep, toffoliCount, measurementCount]
      simp only [andChain, toffoliCount_append, measurementCount_append, hs.1, hs.2, h.1, h.2,
        List.length_cons]
      exact ⟨Nat.add_comm _ _, trivial⟩

theorem eraseAndChain_counts (acc : Wire) (ys anc : List Wire) (k : Nat) (hl : ys.length = anc.length) :
    toffoliCount (eraseAndChain acc ys anc k) = 0 ∧
    measurementCount (eraseAndChain acc ys anc k) = ys.length := by
  induction ys generalizing acc anc k with
  | nil => cases anc <;> simp [eraseAndChain, toffoliCount, measurementCount]
  | cons y ys ih =>
    cases anc with
    | nil => simp at hl
    | cons a anc =>
      have h := ih a anc (k / 2) (by simpa using hl)
      have hs : toffoliCount (eraseAndChainStep acc y a (k % 2 = 1)) = 0 ∧
          measurementCount (eraseAndChainStep acc y a (k % 2 = 1)) = 1 := by
        cases decide (k % 2 = 1) <;> simp [eraseAndChainStep, toffoliCount, measurementCount]
      simp only [eraseAndChain, toffoliCount_append, measurementCount_append, hs.1, hs.2, h.1, h.2,
        List.length_cons]
      exact ⟨trivial, trivial⟩

theorem andChain_slots_le (acc : Wire) (ys anc : List Wire) (k : Nat) :
    gateSlots (andChain acc ys anc k) ≤ 2 * ys.length := by
  induction ys generalizing acc anc k with
  | nil => simp [andChain]
  | cons y ys ih =>
    cases anc with
    | nil => simp [andChain]
    | cons a anc =>
      have h := ih a anc (k / 2)
      have hs : gateSlots (andChainStep acc y a (k % 2 = 1)) ≤ 2 := by
        cases decide (k % 2 = 1) <;>
          simp [andChainStep, gateSlots_cons, gateSlots_nil, instructionSlots]
      simp only [andChain, gateSlots_append, List.length_cons]
      omega

theorem eraseAndChain_slots_le (acc : Wire) (ys anc : List Wire) (k : Nat) :
    gateSlots (eraseAndChain acc ys anc k) ≤ 3 * ys.length := by
  induction ys generalizing acc anc k with
  | nil => simp [eraseAndChain]
  | cons y ys ih =>
    cases anc with
    | nil => simp [eraseAndChain]
    | cons a anc =>
      have h := ih a anc (k / 2)
      have hs : gateSlots (eraseAndChainStep acc y a (k % 2 = 1)) ≤ 3 := by
        cases decide (k % 2 = 1) <;>
          simp [eraseAndChainStep, gateSlots_cons, gateSlots_nil, instructionSlots]
      simp only [eraseAndChain, gateSlots_append, List.length_cons]
      omega

theorem andChain_wires_sub (acc : Wire) (ys anc : List Wire) (k : Nat) :
    wires (andChain acc ys anc k) ⊆ (acc :: (ys ++ anc)).toFinset := by
  induction ys generalizing acc anc k with
  | nil => simp [andChain, wires]
  | cons y ys ih =>
    cases anc with
    | nil => simp [andChain, wires]
    | cons a anc =>
      have hstep : wires (andChainStep acc y a (k % 2 = 1)) ⊆ ({acc, y, a} : Finset Wire) := by
        cases decide (k % 2 = 1) <;>
          (intro q hq; simp [andChainStep, wires, Instr.wires] at hq ⊢; tauto)
      intro q hq
      simp only [andChain, wires_append, Finset.mem_union] at hq
      rcases hq with hq | hq
      · have m := hstep hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at m
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
      · have m := ih a anc (k / 2) hq
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m ⊢; tauto

theorem eraseAndChain_wires_sub (acc : Wire) (ys anc : List Wire) (k : Nat) :
    wires (eraseAndChain acc ys anc k) ⊆ (acc :: (ys ++ anc)).toFinset := by
  induction ys generalizing acc anc k with
  | nil => simp [eraseAndChain, wires]
  | cons y ys ih =>
    cases anc with
    | nil => simp [eraseAndChain, wires]
    | cons a anc =>
      have hstep : wires (eraseAndChainStep acc y a (k % 2 = 1)) ⊆ ({acc, y, a} : Finset Wire) := by
        cases decide (k % 2 = 1) <;>
          (intro q hq; simp [eraseAndChainStep, wires, Instr.wires, correctionWires] at hq ⊢; tauto)
      intro q hq
      simp only [eraseAndChain, wires_append, Finset.mem_union] at hq
      rcases hq with hq | hq
      · have m := ih a anc (k / 2) hq
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m ⊢; tauto
      · have m := hstep hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at m
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto

private theorem nodup_head3 {acc y a : Wire} {ys anc : List Wire}
    (hn : (acc :: (y :: ys ++ a :: anc)).Nodup) :
    acc ≠ y ∧ acc ≠ a ∧ y ≠ a ∧ (a :: (ys ++ anc)).Nodup := by
  have ct := List.nodup_iff_count.mp hn
  have h1 : acc ≠ y := nodup_ne_of_count hn (by
    intro e; subst e; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true]; omega)
  have h2 : acc ≠ a := nodup_ne_of_count hn (by
    intro e; subst e; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true]; omega)
  have h3 : y ≠ a := nodup_ne_of_count hn (by
    intro e; subst e; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true]; omega)
  have hnd : (a :: (ys ++ anc)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q; have := ct q; simp only [List.count_cons, List.count_append] at this ⊢; omega
  exact ⟨h1, h2, h3, hnd⟩

theorem andChain_physical (acc : Wire) (ys anc : List Wire) (k : Nat)
    (hn : (acc :: (ys ++ anc)).Nodup) : GatePhysical (andChain acc ys anc k) := by
  induction ys generalizing acc anc k with
  | nil => simp [andChain, GatePhysical]
  | cons y ys ih =>
    cases anc with
    | nil => simp [andChain, GatePhysical]
    | cons a anc =>
      obtain ⟨h1, h2, h3, hnd⟩ := nodup_head3 hn
      have hstep : GatePhysical (andChainStep acc y a (k % 2 = 1)) := by
        cases decide (k % 2 = 1) <;>
          simp [andChainStep, GatePhysical, PhysicalInstr, ProperGate, h1, h2, h3,
            Ne.symm h1, Ne.symm h2, Ne.symm h3]
      simp only [andChain, gatePhysical_append]
      exact ⟨hstep, ih a anc (k / 2) hnd⟩

theorem eraseAndChain_physical (acc : Wire) (ys anc : List Wire) (k : Nat)
    (hn : (acc :: (ys ++ anc)).Nodup) : GatePhysical (eraseAndChain acc ys anc k) := by
  induction ys generalizing acc anc k with
  | nil => simp [eraseAndChain, GatePhysical]
  | cons y ys ih =>
    cases anc with
    | nil => simp [eraseAndChain, GatePhysical]
    | cons a anc =>
      obtain ⟨h1, h2, h3, hnd⟩ := nodup_head3 hn
      have hstep : GatePhysical (eraseAndChainStep acc y a (k % 2 = 1)) := by
        cases decide (k % 2 = 1) <;>
          simp [eraseAndChainStep, GatePhysical, PhysicalInstr, ProperGate, h1, h2, h3,
            Ne.symm h1, Ne.symm h2, Ne.symm h3]
      simp only [eraseAndChain, gatePhysical_append]
      exact ⟨ih a anc (k / 2) hnd, hstep⟩

theorem eqToggle_correct (acc : Wire) (ys anc rs : List Wire) (k : Nat)
    (hl : ys.length = anc.length)
    (hn : (acc :: (ys ++ anc ++ rs)).Nodup)
    (s : State) (m : List Bool) (hclean : ∀ q ∈ anc, s.basis q = false) :
    let out := run (eqToggle acc ys anc rs k) m s
    out.phase = s.phase ∧
    (∀ q, q ∉ rs → out.basis q = s.basis q) ∧
    regValue rs out.basis =
      if s.basis acc && decide (regValue ys s.basis = k % 2 ^ ys.length)
      then 2 ^ rs.length - 1 - regValue rs s.basis
      else regValue rs s.basis := by
  induction ys generalizing acc anc k s m with
  | nil =>
    cases anc with
    | nil =>
      have hndR : rs.Nodup := (List.nodup_cons.mp hn).2
      have haccR : acc ∉ rs := (List.nodup_cons.mp hn).1
      have hsc := signComplement_correct acc rs hndR haccR s m
      simpa only [eqToggle, andChain, eraseAndChain, List.getLastD_nil, List.nil_append,
        List.append_nil, regValue, List.foldr_nil, List.length_nil, pow_zero, Nat.mod_one,
        decide_true, Bool.and_true] using hsc
    | cons a anc => simp at hl
  | cons y ys ih =>
    cases anc with
    | nil => simp at hl
    | cons a anc =>
      have ct := List.nodup_iff_count.mp hn
      have h1 : acc ≠ y := nodup_ne_of_count hn (by
        intro e; subst e; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true]; omega)
      have h2 : acc ≠ a := nodup_ne_of_count hn (by
        intro e; subst e; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true]; omega)
      have h3 : y ≠ a := nodup_ne_of_count hn (by
        intro e; subst e; simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true]; omega)
      have hnd' : (a :: (ys ++ anc ++ rs)).Nodup := by
        apply List.nodup_iff_count.mpr
        intro q; have := ct q; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have haR : a ∉ rs := by
        intro bad; have := ct a; have pos := List.count_pos_iff.mpr bad
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
      have haccR : acc ∉ rs := by
        intro bad; have := ct acc; have pos := List.count_pos_iff.mpr bad
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
      have hyR : y ∉ rs := by
        intro bad; have := ct y; have pos := List.count_pos_iff.mpr bad
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
      have haAnc : a ∉ anc := by
        intro bad; have := ct a; have pos := List.count_pos_iff.mpr bad
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
      have haYs : a ∉ ys := by
        intro bad; have := ct a; have pos := List.count_pos_iff.mpr bad
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
      have hyl : ys.length = anc.length := by simpa using hl
      have hlast : (a :: anc).getLastD acc = anc.getLastD a := by
        cases anc <;> rfl
      have hshape : eqToggle acc (y :: ys) (a :: anc) rs k =
          andChainStep acc y a (k % 2 = 1) ++
            (eqToggle a ys anc rs (k / 2) ++ eraseAndChainStep acc y a (k % 2 = 1)) := by
        simp only [eqToggle, andChain, eraseAndChain, hlast, List.append_assoc]
      have hm1 : measurementCount (andChainStep acc y a (k % 2 = 1)) = 0 := by
        cases decide (k % 2 = 1) <;> rfl
      have hstep1 := andChainStep_run acc y a (k % 2 = 1) h1 h2 h3 s [] (hclean a (by simp))
      let st1 : State := ⟨s.phase, writeBit s.basis a (s.basis acc && (s.basis y == decide (k % 2 = 1)))⟩
      have hclean1 : ∀ q ∈ anc, st1.basis q = false := by
        intro q hq
        have hqa : q ≠ a := fun e => haAnc (e ▸ hq)
        simpa only [st1, writeBit, Function.update_of_ne hqa] using hclean q (by simp [hq])
      let mk := m.take (measurementCount (eqToggle a ys anc rs (k / 2)))
      let mt := m.drop (measurementCount (eqToggle a ys anc rs (k / 2)))
      have hmid := ih a anc (k / 2) hyl hnd' st1 mk hclean1
      let s2 := run (eqToggle a ys anc rs (k / 2)) mk st1
      have hs2_a : s2.basis a = st1.basis a := hmid.2.1 a haR
      have hs2_acc : s2.basis acc = s.basis acc :=
        (hmid.2.1 acc haccR).trans (by simp [st1, writeBit, h2])
      have hs2_y : s2.basis y = s.basis y :=
        (hmid.2.1 y hyR).trans (by simp [st1, writeBit, h3])
      have hs2_rel : s2.basis a = (s2.basis acc && (s2.basis y == decide (k % 2 = 1))) := by
        rw [hs2_a, hs2_acc, hs2_y]
        simp [st1, writeBit]
      have hstep3 := eraseAndChainStep_run acc y a (k % 2 = 1) h1 h2 h3 s2 mt hs2_rel
      have hrun : run (eqToggle acc (y :: ys) (a :: anc) rs k) m s =
          ⟨s2.phase, writeBit s2.basis a false⟩ := by
        rw [hshape, run_append, hm1, List.take_zero, List.drop_zero, hstep1, run_append]
        exact hstep3
      have hy_val : regValue ys st1.basis = regValue ys s.basis := by
        apply regValue_congr
        intro q hq
        simp [st1, writeBit, show q ≠ a from fun e => haYs (e ▸ hq)]
      have hr_val1 : regValue rs st1.basis = regValue rs s.basis := by
        apply regValue_congr
        intro q hq
        simp [st1, writeBit, show q ≠ a from fun e => haR (e ▸ hq)]
      have hr_val3 : regValue rs (writeBit s2.basis a false) = regValue rs s2.basis := by
        apply regValue_congr
        intro q hq
        simp [writeBit, show q ≠ a from fun e => haR (e ▸ hq)]
      have hcond : (st1.basis a && decide (regValue ys st1.basis = (k / 2) % 2 ^ ys.length)) =
          (s.basis acc && decide (regValue (y :: ys) s.basis = k % 2 ^ (y :: ys).length)) := by
        rw [hy_val]
        simp only [st1, writeBit, Function.update_self, Bool.and_assoc]
        congr 1
        have hbit : ((s.basis y == decide (k % 2 = 1)) &&
            decide (regValue ys s.basis = (k / 2) % 2 ^ ys.length)) =
            decide ((s.basis y).toNat + 2 * regValue ys s.basis = k % 2 ^ (ys.length + 1)) := by
          have hlt := regValue_lt ys s.basis
          have hdm : k % 2 ^ (ys.length + 1) = k % 2 + 2 * ((k / 2) % 2 ^ ys.length) := by
            rw [Nat.pow_succ']
            have h1 := Nat.div_add_mod k 2
            have h2 := Nat.div_add_mod (k / 2) (2 ^ ys.length)
            have h3 := Nat.mod_lt k (by decide : 0 < 2)
            have h4 := Nat.mod_lt (k / 2) (Nat.two_pow_pos ys.length)
            have h5 : k = (k % 2 + 2 * ((k / 2) % 2 ^ ys.length)) +
                (2 * 2 ^ ys.length) * (k / 2 / 2 ^ ys.length) := by
              have hmul : (2 * 2 ^ ys.length) * (k / 2 / 2 ^ ys.length) =
                  2 * (2 ^ ys.length * (k / 2 / 2 ^ ys.length)) := by ring
              omega
            conv_lhs => rw [h5]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          cases hyb : s.basis y <;> cases hk2 : decide (k % 2 = 1)
          all_goals
            simp only [Bool.toNat_false, Bool.toNat_true, beq_self_eq_true, Bool.true_and,
              Bool.false_and, Bool.not_true, Bool.not_false, decide_eq_true_eq,
              decide_eq_false_iff_not, show (false == true) = false from rfl,
              show (true == false) = false from rfl] at hk2 ⊢
          · apply decide_eq_decide.mpr; omega
          · apply Eq.symm; apply decide_eq_false; omega
          · apply Eq.symm; apply decide_eq_false; omega
          · apply decide_eq_decide.mpr; omega
        simpa only [regValue, List.foldr_cons, List.length_cons, Bool.toNat,
          Bool.cond_eq_ite] using hbit
      dsimp only
      rw [hrun]
      refine ⟨hmid.1, ?_, ?_⟩
      · intro q hqR
        change writeBit s2.basis a false q = s.basis q
        by_cases hqa : q = a
        · subst q; simp [writeBit, hclean a (by simp)]
        · rw [show writeBit s2.basis a false q = s2.basis q by simp [writeBit, hqa]]
          exact (hmid.2.1 q hqR).trans (by simp [st1, writeBit, hqa])
      · rw [hr_val3]
        have hm2 := hmid.2.2
        rw [hr_val1, hcond] at hm2
        exact hm2

theorem eqToggle_counts (acc : Wire) (ys anc rs : List Wire) (k : Nat) (hl : ys.length = anc.length) :
    toffoliCount (eqToggle acc ys anc rs k) = ys.length ∧
    measurementCount (eqToggle acc ys anc rs k) = ys.length := by
  have h1 := andChain_counts acc ys anc k hl
  have h2 := signComplement_counts (anc.getLastD acc) rs
  have h3 := eraseAndChain_counts acc ys anc k hl
  simp only [eqToggle, toffoliCount_append, measurementCount_append, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  omega

theorem eqToggle_slots_le (acc : Wire) (ys anc rs : List Wire) (k : Nat) :
    gateSlots (eqToggle acc ys anc rs k) ≤ 5 * ys.length + rs.length := by
  have h1 := andChain_slots_le acc ys anc k
  have h2 := signComplement_gateSlots (anc.getLastD acc) rs
  have h3 := eraseAndChain_slots_le acc ys anc k
  simp only [eqToggle, gateSlots_append, h2]
  omega

theorem eqToggle_wires_sub (acc : Wire) (ys anc rs : List Wire) (k : Nat) :
    wires (eqToggle acc ys anc rs k) ⊆ (acc :: (ys ++ anc ++ rs)).toFinset := by
  have h1 := andChain_wires_sub acc ys anc k
  have h2 := signComplement_wires_subset (anc.getLastD acc) rs
  have h3 := eraseAndChain_wires_sub acc ys anc k
  have hlast : anc.getLastD acc ∈ acc :: anc := by
    cases anc with
    | nil => simp
    | cons a as =>
      right
      have : (a :: as).getLastD acc = (a :: as).getLast (by simp) := by
        cases as <;> simp [List.getLastD]
      rw [this]
      exact List.getLast_mem _
  intro q hq
  simp only [eqToggle, wires_append, Finset.mem_union] at hq
  rcases hq with (hq | hq) | hq
  · have m := h1 hq; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m ⊢; tauto
  · have m := h2 hq
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m hlast ⊢
    rcases m with rfl | hqR
    · tauto
    · tauto
  · have m := h3 hq; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m ⊢; tauto

theorem eqToggle_physical (acc : Wire) (ys anc rs : List Wire) (k : Nat)
    (hn : (acc :: (ys ++ anc ++ rs)).Nodup) : GatePhysical (eqToggle acc ys anc rs k) := by
  have ct := List.nodup_iff_count.mp hn
  have hnd1 : (acc :: (ys ++ anc)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q; have := ct q; simp only [List.count_cons, List.count_append] at this ⊢; omega
  have hlast : anc.getLastD acc ∈ acc :: anc := by
    cases anc with
    | nil => simp
    | cons a as =>
      right
      have : (a :: as).getLastD acc = (a :: as).getLast (by simp) := by
        cases as <;> simp [List.getLastD]
      rw [this]
      exact List.getLast_mem _
  have hflagR : anc.getLastD acc ∉ rs := by
    intro bad
    have := ct (anc.getLastD acc)
    have posR := List.count_pos_iff.mpr bad
    rcases List.mem_cons.mp hlast with e | mem
    · rw [e] at this posR
      simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this
      omega
    · have posA := List.count_pos_iff.mpr mem
      simp only [List.count_cons, List.count_append] at this
      omega
  simp only [eqToggle, gatePhysical_append]
  exact ⟨⟨andChain_physical acc ys anc k hnd1, signComplement_physical _ rs hflagR⟩,
    eraseAndChain_physical acc ys anc k hnd1⟩

theorem eraseCopy_counts (j : Wire) (xs ys : List Wire) (hl : xs.length = ys.length) :
    toffoliCount (eraseCopy j xs ys) = 0 ∧ measurementCount (eraseCopy j xs ys) = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eraseCopy, toffoliCount, measurementCount]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h := ih ys (by simpa using hl)
      simp only [eraseCopy, toffoliCount_append, measurementCount_append, toffoliCount,
        measurementCount, h.1, h.2, List.length_cons]
      exact ⟨trivial, Nat.add_comm _ _⟩

theorem eraseCopy_slots (j : Wire) (xs ys : List Wire) (hl : xs.length = ys.length) :
    gateSlots (eraseCopy j xs ys) = 2 * xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eraseCopy]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have h := ih ys (by simpa using hl)
      simp only [eraseCopy, gateSlots_append, gateSlots_cons, gateSlots_nil, instructionSlots,
        h, List.length_cons, List.length_nil]
      omega

theorem eraseCopy_wires_sub (j : Wire) (xs ys : List Wire) :
    wires (eraseCopy j xs ys) ⊆ (j :: (xs ++ ys)).toFinset := by
  induction xs generalizing ys with
  | nil => simp [eraseCopy, wires]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eraseCopy, wires]
    | cons y ys =>
      intro q hq
      simp only [eraseCopy, wires_append, Finset.mem_union] at hq
      rcases hq with hq | hq
      · simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append]; tauto
      · have m := ih ys hq
        simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m ⊢; tauto

theorem eraseCopy_physical (j : Wire) (xs ys : List Wire) (hn : (j :: (xs ++ ys)).Nodup) :
    GatePhysical (eraseCopy j xs ys) := by
  induction xs generalizing ys with
  | nil => simp [eraseCopy, GatePhysical]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eraseCopy, GatePhysical]
    | cons y ys =>
      obtain ⟨hjx, hjy, hxy, _⟩ := nodup_head3 hn
      have ct := List.nodup_iff_count.mp hn
      have hnd' : (j :: (xs ++ ys)).Nodup := by
        apply List.nodup_iff_count.mpr
        intro q; have := ct q; simp only [List.count_cons, List.count_append] at this ⊢; omega
      simp only [eraseCopy, gatePhysical_append]
      exact ⟨by simp [GatePhysical, PhysicalInstr, hjx, hjy, hxy, Ne.symm hjx, Ne.symm hjy, Ne.symm hxy],
        ih ys hnd'⟩

theorem eraseCopy_correct (j : Wire) (xs ys : List Wire) (hl : xs.length = ys.length)
    (hn : (j :: (xs ++ ys)).Nodup) (s : State) (m : List Bool)
    (hval : regValue ys s.basis = if s.basis j then regValue xs s.basis else 0) :
    let out := run (eraseCopy j xs ys) m s
    out.phase = s.phase ∧
    (∀ q, q ∉ ys → out.basis q = s.basis q) ∧
    regValue ys out.basis = 0 := by
  induction xs generalizing ys s m with
  | nil =>
    cases ys with
    | nil => simp [eraseCopy, run, regValue]
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨_, hjy, hxy, _⟩ := nodup_head3 hn
      have ct := List.nodup_iff_count.mp hn
      have hy_ys : y ∉ ys := by
        intro bad; have := ct y; have pos := List.count_pos_iff.mpr bad
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
      have hy_xs : y ∉ xs := by
        intro bad; have := ct y; have pos := List.count_pos_iff.mpr bad
        simp only [List.count_cons, List.count_append, beq_self_eq_true, if_true] at this; omega
      have hnd' : (j :: (xs ++ ys)).Nodup := by
        apply List.nodup_iff_count.mpr
        intro q; have := ct q; simp only [List.count_cons, List.count_append] at this ⊢; omega
      have hval' : (if s.basis y then 1 else 0) + 2 * regValue ys s.basis =
          if s.basis j then (if s.basis x then 1 else 0) + 2 * regValue xs s.basis else 0 := hval
      have hy_bit : s.basis y = (s.basis j && s.basis x) ∧
          regValue ys s.basis = if s.basis j then regValue xs s.basis else 0 := by
        cases hjb : s.basis j <;> cases hxb : s.basis x <;> cases hyb : s.basis y <;>
          simp [hjb, hxb, hyb] at hval' ⊢ <;> omega
      have hstep1 := eraseAnd_single j x y hjy hxy s (m.take 1) hy_bit.1
      let st1 : State := ⟨s.phase, writeBit s.basis y false⟩
      have hval1 : regValue ys st1.basis = if st1.basis j then regValue xs st1.basis else 0 := by
        rw [show st1.basis j = s.basis j by simp [st1, writeBit, hjy],
          regValue_congr ys st1.basis s.basis (fun q hq => by
            simp [st1, writeBit, show q ≠ y from fun e => hy_ys (e ▸ hq)]),
          regValue_congr xs st1.basis s.basis (fun q hq => by
            simp [st1, writeBit, show q ≠ y from fun e => hy_xs (e ▸ hq)])]
        exact hy_bit.2
      have htail := ih ys (by simpa using hl) hnd' st1 (m.drop 1) hval1
      have hrun : run (eraseCopy j (x :: xs) (y :: ys)) m s = run (eraseCopy j xs ys) (m.drop 1) st1 := by
        simp only [eraseCopy, run_append, show measurementCount [.measureX y [] [.CZ j x]] = 1 from rfl,
          hstep1]
        rfl
      dsimp only
      rw [hrun]
      refine ⟨htail.1, ?_, ?_⟩
      · intro q hq
        have hqy : q ≠ y := fun e => hq (by simp [e])
        have hqys : q ∉ ys := fun e => hq (by simp [e])
        exact (htail.2.1 q hqys).trans (by simp [st1, writeBit, hqy])
      · change (if (run (eraseCopy j xs ys) (m.drop 1) st1).basis y then 1 else 0) +
            2 * regValue ys (run (eraseCopy j xs ys) (m.drop 1) st1).basis = 0
        rw [htail.2.2, htail.2.1 y hy_ys]
        simp [st1, writeBit]

end ECDSAAdd.Entrant.JointOdd1588
end

-- ============================================================================
-- Section 2A: Clean-carry half-step adder and shift/unshift kernels
-- ============================================================================
section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.JointOdd1588
open ECDSAAdd Arithmetic Challenge Baselines BalancedCircuit BalancedField Secp256k1 RecordedQuantum
open EntryRetained5

/-- Shift over a zero at the low end. Each adjacent move leaves its source clear. -/
def shiftZeroRight : List Wire → Program
  | a :: b :: bs => [.CX b a, .CX a b] ++ shiftZeroRight (b :: bs)
  | _ => []

/-- Reverse schedule, for a zero at the high end. -/
def shiftZeroLeft : List Wire → Program
  | a :: b :: bs => shiftZeroLeft (b :: bs) ++ [.CX a b, .CX b a]
  | _ => []

theorem shiftZero_counts (xs : List Wire) :
    toffoliCount (shiftZeroRight xs) = 0 ∧ measurementCount (shiftZeroRight xs) = 0 ∧
    toffoliCount (shiftZeroLeft xs) = 0 ∧ measurementCount (shiftZeroLeft xs) = 0 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons b bs =>
      simp [shiftZeroRight, shiftZeroLeft, toffoliCount_append, measurementCount_append,
        toffoliCount, measurementCount, ih]

theorem shiftZero_slots (xs : List Wire) :
    gateSlots (shiftZeroRight xs) = 2 * (xs.length - 1) ∧
    gateSlots (shiftZeroLeft xs) = 2 * (xs.length - 1) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs =>
      simp only [shiftZeroRight, shiftZeroLeft, gateSlots_append, ih.1, ih.2,
        show gateSlots [.CX a b, .CX b a] = 2 from rfl,
        show gateSlots [.CX b a, .CX a b] = 2 from rfl, List.length_cons]
      omega

theorem shiftZero_sub (xs : List Wire) :
    (shiftZeroRight xs).Sublist (rotateRight xs) ∧ (shiftZeroLeft xs).Sublist (rotateLeft xs) := by
  induction xs with
  | nil => exact ⟨.slnil, .slnil⟩
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨.slnil, .slnil⟩
    | cons b bs =>
      have f : [Instr.CX b a, .CX a b].Sublist (swapBits a b) :=
        .cons₂ _ (.cons₂ _ (.cons _ .slnil))
      have r : [Instr.CX a b, .CX b a].Sublist (swapBits a b) :=
        .cons _ (.refl _)
      exact ⟨f.append ih.1, ih.2.append r⟩

private theorem shiftSub_wires {p q : Program} (sub : p.Sublist q) : wires p ⊆ wires q := by
  induction sub with
  | slnil => exact Finset.Subset.rfl
  | cons i _ ih => exact ih.trans (Finset.subset_union_right)
  | cons₂ i _ ih => exact Finset.union_subset_union_right ih

private theorem moveRight_run (a b : Wire) (h : a ≠ b) (s : State) (m : List Bool)
    (hz : s.basis a = false) :
    run [.CX b a, .CX a b] m s = run (swapBits a b) m s ∧
      (run (swapBits a b) m s).basis b = false := by
  constructor
  · apply State.extensionality
    · rfl
    · funext q
      by_cases ha : q = a
      · subst q; cases hb : s.basis b <;> simp [swapBits,run,writeBit,h,Ne.symm h,hz,hb]
      · simp [swapBits,run,writeBit,ha]
  · cases hb : s.basis b <;> simp [swapBits,run,writeBit,h,Ne.symm h,hz,hb]

private theorem moveLeft_run (a b : Wire) (h : a ≠ b) (s : State) (m : List Bool)
    (hz : s.basis b = false) :
    run [.CX a b, .CX b a] m s = run (swapBits a b) m s ∧
      (run (swapBits a b) m s).basis a = false := by
  have first : run [Instr.CX b a] m s = s := by
    apply State.extensionality
    · rfl
    · funext q; by_cases eq : q = a <;> simp [run,writeBit,eq,hz]
  constructor
  · change _ = run ([Instr.CX b a] ++ [.CX a b, .CX b a]) m s
    rw [run_append, run_take, first]; rfl
  · cases ha : s.basis a <;> simp [swapBits,run,writeBit,h,Ne.symm h,hz,ha]

theorem shiftZeroRight_run (a : Wire) (xs : List Wire) (nd : (a :: xs).Nodup)
    (s : State) (m : List Bool) (hz : s.basis a = false) :
    run (shiftZeroRight (a :: xs)) m s = run (rotateRight (a :: xs)) m s := by
  induction xs generalizing a s with
  | nil => rfl
  | cons b bs ih =>
    have h := List.nodup_cons.mp nd
    have e := moveRight_run a b (fun eq => h.1 (by simp [eq])) s m hz
    simp only [shiftZeroRight, rotateRight, run_append, run_take]
    simp only [
      show measurementCount [Instr.CX b a, .CX a b] = 0 from rfl,
      show measurementCount (swapBits a b) = 0 from rfl, List.drop_zero]
    rw [e.1]
    exact ih b h.2 _ e.2

theorem shiftZeroLeft_run (a : Wire) (xs : List Wire) (nd : (a :: xs).Nodup)
    (s : State) (m : List Bool) (hz : s.basis (xs.getLastD a) = false) :
    run (shiftZeroLeft (a :: xs)) m s = run (rotateLeft (a :: xs)) m s ∧
      (run (rotateLeft (a :: xs)) m s).basis a = false := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,hz⟩
  | cons b bs ih =>
    have h := List.nodup_cons.mp nd
    have tail := ih b h.2 (by simpa only [show (b :: bs).getLastD a = bs.getLastD b by cases bs <;> rfl] using hz)
    have e := moveLeft_run a b (fun eq => h.1 (by simp [eq])) (run (rotateLeft (b :: bs)) m s) m tail.2
    simp only [shiftZeroLeft, rotateLeft, run_append, run_take]
    simpa only [(shiftZero_counts _).2.2.2, (rotate_counts _).2.2.2, List.drop_zero, tail.1] using e

/-- The 252 clean carry wires of `L.carry.take 254` excluding indices `4` and `248`. -/
def cleanCarries (L : Layout) : List Wire :=
  L.carry.take 4 ++ (L.carry.drop 5).take 243 ++ (L.carry.drop 249).take 5

/-- The 256 clean work wires (four scalars plus `cleanCarries L`) for `eqToggle`. -/
def eqAncillas (L : Layout) : List Wire :=
  [L.parity, L.lower, L.one, L.sign] ++ cleanCarries L

/-- The 252 mapped constant bits for bits `3..254` of `±(q+1)/2` controlled by `ctl`. -/
def oddHalfBits (ctl : Wire) : List MappedBit :=
  (List.range' 3 252).map fun i => { wire := some ctl, flip := !(oddHalfConst.testBit i) }

/-- Adds `(if L.parity then (q+1)/2 else -(q+1)/2)` mod `2^255` into `L.low` in `251 T / 251 M`,
    leaving `L.rmsb` untouched. -/
def addHalfOdd (L : Layout) : Program :=
  mappedAdd (oddHalfBits L.parity) (L.low.drop 3) ((cleanCarries L).take 251) (L.low.getD 2 0) ++
  [.X (L.low.getD 2 0)]

/-- Forward odd-word halving on `L.r`: `w ↦ oddHalfSigned w` for `-q - 1 ≤ w ≤ q` (`251 T / 251 M`). -/
def shiftHalfOdd (L : Layout) : Program :=
  [.CX L.r0 L.parity, .CX L.parity L.r0] ++
  shiftZeroRight L.r ++
  addHalfOdd L ++
  [.CX L.parity L.rmsb, .CX L.rmsb L.parity, .X L.rmsb]

/-- Inverse odd-word unhalving on `L.r`: `oddHalfSigned w ↦ w` for `-q - 1 ≤ w ≤ q` (`251 T / 251 M`). -/
def unshiftHalfOdd (L : Layout) : Program :=
  [.CX L.rmsb L.parity, .CX L.parity L.rmsb] ++
  addHalfOdd L ++
  [.X L.parity] ++
  shiftZeroLeft L.r ++
  [.CX L.parity L.r0, .CX L.r0 L.parity]

theorem cleanCarries_length (L : Layout) (hw : L.Widths) : (cleanCarries L).length = 252 := by
  have hc := hw.2.2
  simp only [cleanCarries, List.length_append, List.length_take, List.length_drop, hc]
  omega

theorem eqAncillas_length (L : Layout) (hw : L.Widths) : (eqAncillas L).length = 256 := by
  simp only [eqAncillas, List.length_append, List.length_cons, List.length_nil,
    cleanCarries_length L hw]

theorem cleanCarries_mem_take254 (L : Layout) (hw : L.Widths) (q : Wire) (hq : q ∈ cleanCarries L) :
    q ∈ L.carry.take 254 := by
  have hc := hw.2.2
  simp only [cleanCarries, List.mem_append] at hq
  rcases hq with (h | h) | h
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    simp only [List.length_take, hc] at hi
    rw [List.getElem_take]
    have hi254 : i < (L.carry.take 254).length := by simp only [List.length_take, hc]; omega
    have eq : L.carry[i] = (L.carry.take 254)[i] := (List.getElem_take (h := hi254)).symm
    rw [eq]; exact List.getElem_mem hi254
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    simp only [List.length_take, List.length_drop, hc] at hi
    rw [List.getElem_take, List.getElem_drop]
    have hi254 : 5 + i < (L.carry.take 254).length := by simp only [List.length_take, hc]; omega
    have eq : L.carry[5 + i] = (L.carry.take 254)[5 + i] := (List.getElem_take (h := hi254)).symm
    rw [eq]; exact List.getElem_mem hi254
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    simp only [List.length_take, List.length_drop, hc] at hi
    rw [List.getElem_take, List.getElem_drop]
    have hi254 : 249 + i < (L.carry.take 254).length := by simp only [List.length_take, hc]; omega
    have eq : L.carry[249 + i] = (L.carry.take 254)[249 + i] := (List.getElem_take (h := hi254)).symm
    rw [eq]; exact List.getElem_mem hi254

theorem cleanCarries_sublist (L : Layout) (hw : L.Widths) : (cleanCarries L).Sublist L.carry := by
  have _ := hw
  have hdrop (a b : Nat) : L.carry.drop a = (L.carry.drop a).take b ++ L.carry.drop (a + b) := by
    have h := (List.take_append_drop b (L.carry.drop a)).symm
    rw [List.drop_drop] at h
    exact h
  have hcarry : L.carry = L.carry.take 4 ++
      ((L.carry.drop 4).take 1 ++ ((L.carry.drop 5).take 243 ++
        ((L.carry.drop 248).take 1 ++ ((L.carry.drop 249).take 5 ++ L.carry.drop 254)))) := by
    conv_lhs =>
      rw [← List.take_append_drop 4 L.carry, hdrop 4 1, hdrop 5 243, hdrop 248 1, hdrop 249 5]
  rw [hcarry, cleanCarries, List.append_assoc]
  refine List.Sublist.append (List.Sublist.refl _) ?_
  refine List.sublist_append_of_sublist_right ?_
  refine List.Sublist.append (List.Sublist.refl _) ?_
  refine List.sublist_append_of_sublist_right ?_
  exact List.sublist_append_left _ _

def cLo (L : Layout) : Wire := L.carry.getD 4 0
def cAt (L : Layout) (i : Nat) : Wire := L.carry.getD i 0
def cHi (L : Layout) : Wire := L.carry.getD 254 0

theorem carry_nodup (L : Layout) (hn : L.wires.Nodup) : L.carry.Nodup :=
  (List.nodup_append'.mp (List.nodup_append'.mp (allND L hn)).2.1).2.1

theorem carry_not_r (L : Layout) (hn : L.wires.Nodup) (q : Wire) (hq : q ∈ L.carry) : q ∉ L.r := by
  intro hr
  have nd := allND L hn
  have h := List.nodup_iff_count.mp nd q
  have a := List.count_pos_iff.mpr hr
  have b := List.count_pos_iff.mpr hq
  simp only [List.count_append] at h
  omega

theorem y_not_carry (L : Layout) (hn : L.wires.Nodup) (q : Wire) (hq : q ∈ L.y) : q ∉ L.carry := by
  intro hc
  have nd := allND L hn
  have h := List.nodup_iff_count.mp nd q
  have a := List.count_pos_iff.mpr hc
  have b := List.count_pos_iff.mpr hq
  simp only [List.count_append] at h
  omega

theorem cleanCarries_avoid (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) :
    cLo L ∉ cleanCarries L ∧ cAt L 248 ∉ cleanCarries L ∧ cHi L ∉ cleanCarries L := by
  have hc := hw.2.2
  have nd := carry_nodup L hn
  have aux (k : Nat) (hk : k = 4 ∨ k = 248 ∨ k = 254) : L.carry.getD k 0 ∉ cleanCarries L := by
    intro hmem
    have hlt : k < L.carry.length := by rw [hc]; rcases hk with rfl | rfl | rfl <;> decide
    rw [List.getD_eq_getElem _ _ hlt] at hmem
    simp only [cleanCarries, List.mem_append] at hmem
    rcases hmem with (h | h) | h
    · obtain ⟨i, hi, eq⟩ := List.getElem_of_mem h
      simp only [List.length_take, hc] at hi
      rw [List.getElem_take] at eq
      have := (List.Nodup.getElem_inj_iff nd).mp eq
      omega
    · obtain ⟨i, hi, eq⟩ := List.getElem_of_mem h
      simp only [List.length_take, List.length_drop, hc] at hi
      rw [List.getElem_take, List.getElem_drop] at eq
      have := (List.Nodup.getElem_inj_iff nd).mp eq
      omega
    · obtain ⟨i, hi, eq⟩ := List.getElem_of_mem h
      simp only [List.length_take, List.length_drop, hc] at hi
      rw [List.getElem_take, List.getElem_drop] at eq
      have := (List.Nodup.getElem_inj_iff nd).mp eq
      omega
  exact ⟨aux 4 (Or.inl rfl), aux 248 (Or.inr (Or.inl rfl)), aux 254 (Or.inr (Or.inr rfl))⟩

theorem oddHalfBits_length (ctl : Wire) : (oddHalfBits ctl).length = 252 := by
  simp [oddHalfBits]

theorem oddHalfBits_wires (ctl : Wire) (q : Wire) (hq : q ∈ mappedWires (oddHalfBits ctl)) :
    q = ctl := by
  unfold mappedWires oddHalfBits at hq
  simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at hq
  obtain ⟨_, ⟨_, _, rfl⟩, hmem⟩ := hq
  simpa using hmem

private theorem foldr_testBit_range' (m off n : Nat) :
    (List.range' off n).foldr (fun i acc => (m.testBit i).toNat + 2 * acc) 0 =
      (m / 2 ^ off) % 2 ^ n := by
  induction n generalizing off with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons, ih (off + 1)]
    have hbit : m.testBit off = decide ((m / 2 ^ off) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hdiv : m / 2 ^ (off + 1) = (m / 2 ^ off) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hbit, hdiv, Nat.pow_succ']
    let x := m / 2 ^ off
    have h1 := Nat.div_add_mod x 2
    have h2 := Nat.div_add_mod (x / 2) (2 ^ n)
    have h3 := Nat.mod_lt x (by decide : 0 < 2)
    have h4 := Nat.mod_lt (x / 2) (Nat.two_pow_pos n)
    have hmul : (2 * 2 ^ n) * (x / 2 / 2 ^ n) = 2 * (2 ^ n * (x / 2 / 2 ^ n)) := by ring
    have h5 : x = (x % 2 + 2 * ((x / 2) % 2 ^ n)) + (2 * 2 ^ n) * (x / 2 / 2 ^ n) := by omega
    have h6 : x % (2 * 2 ^ n) = x % 2 + 2 * ((x / 2) % 2 ^ n) := by
      conv_lhs => rw [h5]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [h6]
    cases hx : decide (x % 2 = 1)
    · have hx0 : x % 2 = 0 := by simp only [decide_eq_false_iff_not] at hx; omega
      simp only [Bool.toNat_false, hx0, Nat.zero_add]; rfl
    · have hx1 : x % 2 = 1 := by simpa only [decide_eq_true_eq] using hx
      simp only [Bool.toNat_true, hx1]; rfl

theorem oddHalfBits_value (ctl : Wire) (b : BasisState) :
    mappedValue (oddHalfBits ctl) b =
      if b ctl then oddHalfConst / 8 else (negOddHalfConst / 8) % 2 ^ 252 := by
  have hs := oddHalfStep_facts
  have hmap (l : List Nat) :
      mappedValue (l.map fun i => { wire := some ctl, flip := !(oddHalfConst.testBit i) }) b =
      l.foldr (fun i acc =>
        (if b ctl then oddHalfConst.testBit i else !(oddHalfConst.testBit i)).toNat + 2 * acc) 0 := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, mappedValue, MappedBit.value, Option.map_some, Option.getD_some,
        List.foldr_cons, ih]
      cases b ctl <;> cases oddHalfConst.testBit i <;> rfl
  rw [oddHalfBits, hmap]
  cases hc : b ctl
  · simp only [Bool.false_eq_true, if_false]
    have hcongr (l : List Nat) (hl : ∀ i ∈ l, 3 ≤ i ∧ i < 256) :
        l.foldr (fun i acc => (!(oddHalfConst.testBit i)).toNat + 2 * acc) 0 =
        l.foldr (fun i acc => (negOddHalfConst.testBit i).toNat + 2 * acc) 0 := by
      induction l with
      | nil => rfl
      | cons i is ih =>
        have hi := hl i (by simp)
        simp only [List.foldr_cons, negOddHalf_bit_eq i hi.1 hi.2,
          ih (fun j hj => hl j (by simp [hj]))]
    rw [hcongr (List.range' 3 252) (fun i hi => by simp only [List.mem_range'_1] at hi; omega),
      foldr_testBit_range', show (2 : Nat) ^ 3 = 8 from rfl]
  · simp only [if_true]
    rw [foldr_testBit_range', show (2 : Nat) ^ 3 = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)

theorem regValue_testBit (rs : List Wire) (b : BasisState) (i : Nat) (hi : i < rs.length) :
    (regValue rs b).testBit i = b (rs.getD i 0) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [regValue, List.foldr_cons, List.getD_cons_zero, Nat.testBit_zero]
      cases b r <;> simp
    | succ i =>
      change (((if b r then 1 else 0) + 2 * regValue rs b)).testBit (i + 1) = b (rs.getD i 0)
      rw [Nat.testBit_succ]
      have hdiv : ((if b r then 1 else 0) + 2 * regValue rs b) / 2 = regValue rs b := by
        cases b r <;> (simp only [Bool.false_eq_true, if_false, if_true]; omega)
      rw [hdiv]
      exact ih i (by simpa using hi)

theorem regValue_update_at (rs : List Wire) (b : BasisState) (i : Nat)
    (hn : rs.Nodup) (hi : i < rs.length) (v : Bool) :
    regValue rs (writeBit b (rs.getD i 0) v) =
      regValue rs b + (if v then 2 ^ i else 0) - (if b (rs.getD i 0) then 2 ^ i else 0) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    have hnd := List.nodup_cons.mp hn
    cases i with
    | zero =>
      have hsame : regValue rs (writeBit b r v) = regValue rs b :=
        regValue_congr rs _ _ (fun q hq => by
          simp [writeBit, show q ≠ r from fun e => hnd.1 (e ▸ hq)])
      change (if writeBit b r v r then 1 else 0) + 2 * regValue rs (writeBit b r v) =
        (if b r then 1 else 0) + 2 * regValue rs b + (if v then 2 ^ 0 else 0) -
          (if b r then 2 ^ 0 else 0)
      rw [hsame, writeBit, Function.update_self, pow_zero]
      cases v <;> cases b r <;> (simp only [Bool.false_eq_true, if_true, if_false]; omega)
    | succ i =>
      have hi' : i < rs.length := by simpa using hi
      have hmem : rs.getD i 0 ∈ rs := by
        rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
      have hne : r ≠ rs.getD i 0 := fun e => hnd.1 (e ▸ hmem)
      have hsub := ih i hnd.2 hi'
      have hbound : (if b (rs.getD i 0) then 2 ^ i else 0) ≤ regValue rs b := by
        cases hb : b (rs.getD i 0)
        · simp
        · have ht := regValue_testBit rs b i hi'
          rw [hb] at ht
          have := Nat.ge_two_pow_of_testBit ht
          simpa using this
      change (if writeBit b (rs.getD i 0) v r then 1 else 0) +
          2 * regValue rs (writeBit b (rs.getD i 0) v) =
        (if b r then 1 else 0) + 2 * regValue rs b + (if v then 2 ^ (i + 1) else 0) -
          (if b (rs.getD i 0) then 2 ^ (i + 1) else 0)
      rw [hsub, writeBit, Function.update_of_ne hne, Nat.pow_succ']
      cases b r <;> cases v <;> cases hbi : b (rs.getD i 0)
      all_goals
        simp only [hbi, Bool.false_eq_true, if_true, if_false] at hbound ⊢
        omega

private theorem short_add_lift (a u k : Nat) (B : Bool) (ha : a < 4) :
    a + 4 * (!B).toNat + 8 * ((u + k + B.toNat) % 2 ^ 252) =
      (a + 4 * B.toNat + 8 * u + (4 + 8 * k)) % 2 ^ 255 := by
  have hp : 2 ^ 255 = 8 * 2 ^ 252 := by decide
  rw [hp]
  cases B
  · simp only [Bool.not_false, Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    have hlt : a + 4 + 8 * ((u + k) % 2 ^ 252) < 8 * 2 ^ 252 := by
      have := Nat.mod_lt (u + k) (Nat.two_pow_pos 252); omega
    have hEq : a + 8 * u + (4 + 8 * k) = (a + 4 + 8 * ((u + k) % 2 ^ 252)) +
        (8 * 2 ^ 252) * ((u + k) / 2 ^ 252) := by
      have := Nat.div_add_mod (u + k) (2 ^ 252); omega
    conv_rhs => rw [hEq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · simp only [Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
    have hlt : a + 8 * ((u + k + 1) % 2 ^ 252) < 8 * 2 ^ 252 := by
      have := Nat.mod_lt (u + k + 1) (Nat.two_pow_pos 252); omega
    have hEq : a + 4 + 8 * u + (4 + 8 * k) = (a + 8 * ((u + k + 1) % 2 ^ 252)) +
        (8 * 2 ^ 252) * ((u + k + 1) / 2 ^ 252) := by
      have := Nat.div_add_mod (u + k + 1) (2 ^ 252); omega
    conv_rhs => rw [hEq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem addHalfOdd_counts (L : Layout) (hw : L.Widths) :
    toffoliCount (addHalfOdd L) = 251 ∧ measurementCount (addHalfOdd L) = 251 := by
  have len := BalancedCleanup.widths L.toLayout hw
  have h1 := mappedAdd_counts (oddHalfBits L.parity) (L.low.drop 3) ((cleanCarries L).take 251) (L.low.getD 2 0)
    (by simp [oddHalfBits_length, len.1])
    (by simp [List.length_take, cleanCarries_length L hw, len.1])
  simp only [addHalfOdd, toffoliCount_append, measurementCount_append, h1.1, h1.2,
    toffoliCount, measurementCount, List.length_drop, len.1]
  exact ⟨trivial, trivial⟩

theorem addHalfOdd_slots_le (L : Layout) : gateSlots (addHalfOdd L) ≤ 4285 := by
  have h1 := mappedAdd_gateSlots_le (oddHalfBits L.parity) (L.low.drop 3) ((cleanCarries L).take 251) (L.low.getD 2 0)
  rw [oddHalfBits_length] at h1
  simp only [addHalfOdd, gateSlots_append, gateSlots_cons, gateSlots_nil, instructionSlots]
  omega

theorem addHalfOdd_wires_sub (L : Layout) (hw : L.Widths) :
    wires (addHalfOdd L) ⊆ (L.parity :: (L.r ++ cleanCarries L)).toFinset := by
  have len := BalancedCleanup.widths L.toLayout hw
  have hlow2 : L.low.getD 2 0 ∈ L.low := by
    rw [List.getD_eq_getElem _ _ (by rw [len.1]; decide)]
    exact List.getElem_mem _
  have hr2 : L.low.getD 2 0 ∈ L.r := List.mem_append_left [L.rmsb] hlow2
  have h1 := mappedAdd_wires_subset (oddHalfBits L.parity) (L.low.drop 3) ((cleanCarries L).take 251) (L.low.getD 2 0)
  intro q hq
  simp only [addHalfOdd, wires_append, Finset.mem_union] at hq
  rcases hq with hq | hq
  · have m := h1 hq
    simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at m
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases m with ((h | h) | h) | rfl
    · exact Or.inl (oddHalfBits_wires L.parity q h)
    · exact Or.inr (Or.inl (List.mem_append_left [L.rmsb] (List.mem_of_mem_drop h)))
    · exact Or.inr (Or.inr (List.mem_of_mem_take h))
    · exact Or.inr (Or.inl hr2)
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
      or_false] at hq
    subst q
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl hr2)

theorem addHalfOdd_physical (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) :
    GatePhysical (addHalfOdd L) := by
  have len := BalancedCleanup.widths L.toLayout hw
  have ndData : (L.r ++ L.carry).Nodup := by
    have nd := allND L hn
    apply List.nodup_iff_count.mpr
    intro q; have := List.nodup_iff_count.mp nd q
    simp only [List.count_append] at this ⊢; omega
  have hsubLow : (L.low.getD 2 0 :: L.low.drop 3).Sublist L.low := by
    match hlow : L.low with
    | a :: b :: c :: rest =>
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
      exact List.Sublist.cons a (List.Sublist.cons b (List.Sublist.refl _))
    | [] | [_] | [_, _] => simp [hlow] at len
  have hsubR : (L.low.getD 2 0 :: L.low.drop 3).Sublist L.r :=
    hsubLow.trans (List.sublist_append_left L.low [L.rmsb])
  have hsubC : ((cleanCarries L).take 251).Sublist L.carry :=
    (List.take_sublist 251 (cleanCarries L)).trans (cleanCarries_sublist L hw)
  have hndAdd : (L.low.getD 2 0 :: L.low.drop 3 ++ (cleanCarries L).take 251).Nodup :=
    ndData.sublist (hsubR.append hsubC)
  have hparAway : ∀ b ∈ oddHalfBits L.parity, ∀ q ∈ b.wire,
      q ∉ L.low.getD 2 0 :: L.low.drop 3 ++ (cleanCarries L).take 251 := by
    intro b hb q hq bad
    have eq : q = L.parity := by
      simp only [oddHalfBits, List.mem_map] at hb
      obtain ⟨_, _, rfl⟩ := hb; exact (Option.mem_some_iff.mp hq).symm
    subst eq
    have f := flagAway L hn L.parity (by simp)
    have hlow2 : L.low.getD 2 0 ∈ L.low := by
      rw [List.getD_eq_getElem _ _ (by rw [len.1]; decide)]; exact List.getElem_mem _
    rcases List.mem_append.mp bad with h | h
    · rcases List.mem_cons.mp h with e | h
      · exact f (by rw [e]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left [L.rmsb] hlow2)))
      · exact f (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left [L.rmsb] (List.mem_of_mem_drop h))))
    · exact f (by simp [(cleanCarries_sublist L hw).subset (List.mem_of_mem_take h)])
  simp only [addHalfOdd, gatePhysical_append]
  exact ⟨mappedAdd_physical (oddHalfBits L.parity) (L.low.drop 3) ((cleanCarries L).take 251) (L.low.getD 2 0)
    hndAdd hparAway, by simp [GatePhysical, PhysicalInstr, ProperGate]⟩

theorem addHalfOdd_correct (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (s : State) (m : List Bool) (hclean : ∀ q ∈ cleanCarries L, s.basis q = false) :
    let out := run (addHalfOdd L) m s
    out.phase = s.phase ∧
    (∀ q, q ∉ L.low → out.basis q = s.basis q) ∧
    regValue L.low out.basis =
      (regValue L.low s.basis + if s.basis L.parity then oddHalfConst else negOddHalfConst) % 2 ^ 255 := by
  have len := BalancedCleanup.widths L.toLayout hw
  have hs := oddHalfStep_facts
  match hlow : L.low with
  | r0 :: r1 :: r2 :: rest =>
    have hrest : rest.length = 252 := by have := len.1; rw [hlow] at this; simp at this; omega
    have ndData : (L.r ++ L.carry).Nodup := by
      have nd := allND L hn
      apply List.nodup_iff_count.mpr
      intro q; have := List.nodup_iff_count.mp nd q
      simp only [List.count_append] at this ⊢; omega
    have hsubLowR : L.low.Sublist L.r := List.sublist_append_left L.low [L.rmsb]
    have hndLow : (r0 :: r1 :: r2 :: rest).Nodup := by
      rw [← hlow]; exact ((List.nodup_append'.mp ndData).1).sublist hsubLowR
    have hsubC : ((cleanCarries L).take 251).Sublist L.carry :=
      (List.take_sublist 251 (cleanCarries L)).trans (cleanCarries_sublist L hw)
    have hndAdd : (r2 :: (rest ++ (cleanCarries L).take 251)).Nodup := by
      have hsub : (r2 :: rest).Sublist L.r :=
        (List.Sublist.cons r0 (List.Sublist.cons r1 (List.Sublist.refl _))).trans (hlow ▸ hsubLowR)
      exact ndData.sublist (hsub.append hsubC)
    have hparAway : ∀ q ∈ mappedWires (oddHalfBits L.parity), q ∉ r2 :: (rest ++ (cleanCarries L).take 251) := by
      intro q hq bad
      have eq := oddHalfBits_wires L.parity q hq; subst eq
      have f := flagAway L hn L.parity (by simp)
      have hmemR (u : Wire) (hu : u ∈ r0 :: r1 :: r2 :: rest) : u ∈ L.r :=
        List.mem_append_left [L.rmsb] (by rw [hlow]; exact hu)
      simp only [List.mem_cons, List.mem_append] at bad
      rcases bad with e | h | h
      · exact f (List.mem_append_left _ (List.mem_append_left _ (hmemR L.parity (by simp [e]))))
      · exact f (List.mem_append_left _ (List.mem_append_left _ (hmemR L.parity (by simp [h]))))
      · exact f (by simp [(cleanCarries_sublist L hw).subset (List.mem_of_mem_take h)])
    have hclean251 : ∀ q ∈ (cleanCarries L).take 251, s.basis q = false :=
      fun q hq => hclean q (List.mem_of_mem_take hq)
    have hma := mappedAdd_correct (oddHalfBits L.parity) rest ((cleanCarries L).take 251) r2 hndAdd hparAway
      (by rw [oddHalfBits_length, hrest]) (by simp [List.length_take, cleanCarries_length L hw, hrest]) s m hclean251
    let st1 := run (mappedAdd (oddHalfBits L.parity) rest ((cleanCarries L).take 251) r2) m s
    have hrun : run (addHalfOdd L) m s = ⟨st1.phase, writeBit st1.basis r2 (!st1.basis r2)⟩ := by
      have hm := (mappedAdd_counts (oddHalfBits L.parity) rest ((cleanCarries L).take 251) r2
        (by rw [oddHalfBits_length, hrest]) (by simp [List.length_take, cleanCarries_length L hw, hrest])).2
      simp only [addHalfOdd, hlow, List.drop_succ_cons, List.drop_zero, List.getD_cons_succ,
        List.getD_cons_zero, run_append, run_take]
      rfl
    have hr02 : r0 ≠ r2 := by
      have := List.nodup_cons.mp hndLow; intro e; exact this.1 (by simp [e])
    have hr12 : r1 ≠ r2 := by
      have := List.nodup_cons.mp (List.nodup_cons.mp hndLow).2; intro e; exact this.1 (by simp [e])
    have hr0rest : r0 ∉ rest := by
      have := List.nodup_cons.mp hndLow; intro h; exact this.1 (by simp [h])
    have hr1rest : r1 ∉ rest := by
      have := List.nodup_cons.mp (List.nodup_cons.mp hndLow).2; intro h; exact this.1 (by simp [h])
    have hr2rest : r2 ∉ rest :=
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hndLow).2).2).1
    dsimp only
    rw [hrun]
    refine ⟨hma.1, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, not_or] at hq
      have hqr2 : q ≠ r2 := hq.2.2.1
      have hqrest : q ∉ rest := hq.2.2.2
      change writeBit st1.basis r2 (!st1.basis r2) q = s.basis q
      rw [show writeBit st1.basis r2 (!st1.basis r2) q = st1.basis q by simp [writeBit, hqr2]]
      exact hma.2.1 q hqrest
    · have hs1_0 : st1.basis r0 = s.basis r0 := hma.2.1 r0 hr0rest
      have hs1_1 : st1.basis r1 = s.basis r1 := hma.2.1 r1 hr1rest
      have hs1_2 : st1.basis r2 = s.basis r2 := hma.2.1 r2 hr2rest
      have hs1_rest : regValue rest (writeBit st1.basis r2 (!st1.basis r2)) = regValue rest st1.basis :=
        regValue_congr rest _ _ (fun q hq => by simp [writeBit, show q ≠ r2 from fun e => hr2rest (e ▸ hq)])
      have hval1 : regValue rest st1.basis =
          (regValue rest s.basis + (if s.basis L.parity then oddHalfConst / 8 else (negOddHalfConst / 8) % 2 ^ 252) +
            (s.basis r2).toNat) % 2 ^ 252 := by
        rw [hma.2.2, oddHalfBits_value, hrest, Nat.add_comm (if s.basis L.parity then _ else _)]
      have hlhs : regValue (r0 :: r1 :: r2 :: rest) (writeBit st1.basis r2 (!st1.basis r2)) =
          ((s.basis r0).toNat + 2 * (s.basis r1).toNat) + 4 * (!(s.basis r2)).toNat +
            8 * regValue rest st1.basis := by
        change (if writeBit st1.basis r2 (!st1.basis r2) r0 then 1 else 0) +
          2 * ((if writeBit st1.basis r2 (!st1.basis r2) r1 then 1 else 0) +
            2 * ((if writeBit st1.basis r2 (!st1.basis r2) r2 then 1 else 0) +
              2 * regValue rest (writeBit st1.basis r2 (!st1.basis r2)))) = _
        rw [hs1_rest]
        simp only [writeBit, Function.update_of_ne hr02, Function.update_of_ne hr12,
          Function.update_self, hs1_0, hs1_1, hs1_2]
        cases s.basis r0 <;> cases s.basis r1 <;> cases s.basis r2 <;> simp <;> omega
      have hsr : regValue (r0 :: r1 :: r2 :: rest) s.basis =
          ((s.basis r0).toNat + 2 * (s.basis r1).toNat) + 4 * (s.basis r2).toNat +
            8 * regValue rest s.basis := by
        change (if s.basis r0 then 1 else 0) +
          2 * ((if s.basis r1 then 1 else 0) +
            2 * ((if s.basis r2 then 1 else 0) + 2 * regValue rest s.basis)) = _
        cases s.basis r0 <;> cases s.basis r1 <;> cases s.basis r2 <;> simp <;> omega
      have haLt : (s.basis r0).toNat + 2 * (s.basis r1).toNat < 4 := by
        cases s.basis r0 <;> cases s.basis r1 <;> decide
      change regValue (r0 :: r1 :: r2 :: rest) (writeBit st1.basis r2 (!st1.basis r2)) = _
      rw [hlhs, hval1]
      cases hp : s.basis L.parity
      · simp only [Bool.false_eq_true, if_false]
        have hnegMod : (regValue (r0 :: r1 :: r2 :: rest) s.basis + negOddHalfConst) % 2 ^ 255 =
            (regValue (r0 :: r1 :: r2 :: rest) s.basis + (4 + 8 * ((negOddHalfConst / 8) % 2 ^ 252))) % 2 ^ 255 := by
          have hmod8 : negOddHalfConst % 8 = 4 := hs.2.2.2.1
          have hdiv8 := Nat.div_add_mod negOddHalfConst 8
          have hdiv := Nat.div_add_mod (negOddHalfConst / 8) (2 ^ 252)
          have hp255 : (2 : Nat) ^ 255 = 8 * 2 ^ 252 := by decide
          have hsplit : negOddHalfConst = (4 + 8 * ((negOddHalfConst / 8) % 2 ^ 252)) +
              2 ^ 255 * ((negOddHalfConst / 8) / 2 ^ 252) := by omega
          conv_lhs => rw [hsplit, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
        rw [hnegMod, hsr]
        exact short_add_lift _ _ ((negOddHalfConst / 8) % 2 ^ 252) (s.basis r2) haLt
      · simp only [if_true]
        rw [hsr]
        conv_rhs => rw [show oddHalfConst = 4 + 8 * (oddHalfConst / 8) by decide]
        exact short_add_lift _ _ (oddHalfConst / 8) (s.basis r2) haLt
  | [] | [_] | [_, _] => have := len.1; simp [hlow] at this

end ECDSAAdd.Entrant.JointOdd1588
end

-- ============================================================================
-- Section 2B: `shiftHalfOdd`, `unshiftHalfOdd`, `paddedGD_odd`, `paddedD_odd`
-- ============================================================================
section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.JointOdd1588
open ECDSAAdd Arithmetic Challenge Baselines BalancedCircuit BalancedField Secp256k1 RecordedQuantum
open EntryRetained5 MappedCompressed

theorem rotateRight_physical (xs : List Wire) (hn : xs.Nodup) : GatePhysical (rotateRight xs) := by
  induction xs with
  | nil => simp [rotateRight, GatePhysical]
  | cons a xs ih =>
    cases xs with
    | nil => simp [rotateRight, GatePhysical]
    | cons b bs =>
      have hnd := List.nodup_cons.mp hn
      have hab : a ≠ b := fun e => hnd.1 (by simp [e])
      simp only [rotateRight, gatePhysical_append]
      exact ⟨by simp [swapBits, GatePhysical, PhysicalInstr, ProperGate, hab, Ne.symm hab],
        ih hnd.2⟩

theorem rotateLeft_physical (xs : List Wire) (hn : xs.Nodup) : GatePhysical (rotateLeft xs) := by
  induction xs with
  | nil => simp [rotateLeft, GatePhysical]
  | cons a xs ih =>
    cases xs with
    | nil => simp [rotateLeft, GatePhysical]
    | cons b bs =>
      have hnd := List.nodup_cons.mp hn
      have hab : a ≠ b := fun e => hnd.1 (by simp [e])
      simp only [rotateLeft, gatePhysical_append]
      exact ⟨ih hnd.2,
        by simp [swapBits, GatePhysical, PhysicalInstr, ProperGate, hab, Ne.symm hab]⟩

theorem r_getD_0 (L : Layout) : L.r.getD 0 0 = L.r0 := rfl

theorem r_getD_255 (L : Layout) (hw : L.Widths) : L.r.getD 255 0 = L.rmsb := by
  have hlow : L.low.length = 255 := (BalancedCleanup.widths L.toLayout hw).1
  change (L.low ++ [L.rmsb]).getD 255 0 = L.rmsb
  rw [List.getD_eq_getElem _ _ (by simp [hlow]), List.getElem_append_right (by omega)]
  simp [hlow]

theorem r_nodup (L : Layout) (hn : L.wires.Nodup) : L.r.Nodup := by
  have nd := (List.nodup_append'.mp (allND L hn)).2.1
  exact (List.nodup_append'.mp (List.nodup_append'.mp nd).1).1

theorem y_nodup (L : Layout) (hn : L.wires.Nodup) : L.y.Nodup := by
  have nd := (List.nodup_append'.mp (allND L hn)).2.1
  exact (List.nodup_append'.mp (List.nodup_append'.mp nd).1).2.1

theorem r_254_ne_rmsb (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) :
    L.r.getD 254 0 ≠ L.rmsb := by
  have len := (BalancedCleanup.widths L.toLayout hw).2.1
  have h255 := r_getD_255 L hw
  rw [← h255]
  intro e
  rw [List.getD_eq_getElem _ _ (by rw [len]; decide),
    List.getD_eq_getElem _ _ (by rw [len]; decide)] at e
  have := (List.Nodup.getElem_inj_iff (r_nodup L hn)).mp e
  omega

theorem r_mem_getD (L : Layout) (hw : L.Widths) (i : Nat) (hi : i < 256) :
    L.r.getD i 0 ∈ L.r := by
  have len := (BalancedCleanup.widths L.toLayout hw).2.1
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem shiftHalfOdd_counts (L : Layout) (hw : L.Widths) :
    toffoliCount (shiftHalfOdd L) = 251 ∧ measurementCount (shiftHalfOdd L) = 251 := by
  have hr := shiftZero_counts L.r
  have ha := addHalfOdd_counts L hw
  simp only [shiftHalfOdd, toffoliCount_append, measurementCount_append, hr.1, hr.2.1, ha.1, ha.2,
    toffoliCount, measurementCount]
  exact ⟨trivial, trivial⟩

theorem unshiftHalfOdd_counts (L : Layout) (hw : L.Widths) :
    toffoliCount (unshiftHalfOdd L) = 251 ∧ measurementCount (unshiftHalfOdd L) = 251 := by
  have hr := shiftZero_counts L.r
  have ha := addHalfOdd_counts L hw
  simp only [unshiftHalfOdd, toffoliCount_append, measurementCount_append, hr.2.2.1, hr.2.2.2,
    ha.1, ha.2, toffoliCount, measurementCount]
  exact ⟨trivial, trivial⟩

theorem shiftHalfOdd_slots_le (L : Layout) (hw : L.Widths) :
    gateSlots (shiftHalfOdd L) ≤ 4800 := by
  have len := (BalancedCleanup.widths L.toLayout hw).2.1
  have hr := (shiftZero_slots L.r).1
  rw [len] at hr
  have ha := addHalfOdd_slots_le L
  simp only [shiftHalfOdd, gateSlots_append, gateSlots_cons, gateSlots_nil, instructionSlots]
  omega

theorem unshiftHalfOdd_slots_le (L : Layout) (hw : L.Widths) :
    gateSlots (unshiftHalfOdd L) ≤ 4800 := by
  have len := (BalancedCleanup.widths L.toLayout hw).2.1
  have hr := (shiftZero_slots L.r).2
  rw [len] at hr
  have ha := addHalfOdd_slots_le L
  simp only [unshiftHalfOdd, gateSlots_append, gateSlots_cons, gateSlots_nil, instructionSlots]
  omega

theorem shiftHalfOdd_wires_sub (L : Layout) (hw : L.Widths) :
    wires (shiftHalfOdd L) ⊆ (L.parity :: (L.r ++ cleanCarries L)).toFinset := by
  have hr0 : L.r0 ∈ L.r := by rw [← r_getD_0 L]; exact r_mem_getD L hw 0 (by decide)
  have hrmsb : L.rmsb ∈ L.r := by rw [← r_getD_255 L hw]; exact r_mem_getD L hw 255 (by decide)
  have hrot := (rotate_wires L.r).1
  have ha := addHalfOdd_wires_sub L hw
  intro q hq
  simp only [shiftHalfOdd, wires_append, Finset.mem_union] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hq
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases hq with (rfl | rfl) | (rfl | rfl) <;> tauto
  · have hs := shiftSub_wires (shiftZero_sub L.r).1 hq
    rw [hrot] at hs
    split_ifs at hs
    · simp at hs
    · simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hs ⊢; tauto
  · exact ha hq
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hq
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases hq with (rfl | rfl) | ((rfl | rfl) | rfl) <;> tauto

theorem unshiftHalfOdd_wires_sub (L : Layout) (hw : L.Widths) :
    wires (unshiftHalfOdd L) ⊆ (L.parity :: (L.r ++ cleanCarries L)).toFinset := by
  have hr0 : L.r0 ∈ L.r := by rw [← r_getD_0 L]; exact r_mem_getD L hw 0 (by decide)
  have hrmsb : L.rmsb ∈ L.r := by rw [← r_getD_255 L hw]; exact r_mem_getD L hw 255 (by decide)
  have hrot := (rotate_wires L.r).2
  have ha := addHalfOdd_wires_sub L hw
  intro q hq
  simp only [unshiftHalfOdd, wires_append, Finset.mem_union] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hq
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases hq with (rfl | rfl) | (rfl | rfl) <;> tauto
  · exact ha hq
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hq
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    subst hq; exact Or.inl rfl
  · have hs := shiftSub_wires (shiftZero_sub L.r).2 hq
    rw [hrot] at hs
    split_ifs at hs
    · simp at hs
    · simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at hs ⊢; tauto
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hq
    simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
    rcases hq with (rfl | rfl) | (rfl | rfl) <;> tauto

theorem shiftHalfOdd_physical (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) :
    GatePhysical (shiftHalfOdd L) := by
  have f := flagAway L hn L.parity (by simp)
  have hr0p : L.r0 ≠ L.parity := fun e => f (by rw [← e]; simp [BalancedCleanup.Layout.r, BalancedCleanup.Layout.low])
  have hrmsbp : L.rmsb ≠ L.parity := fun e => f (by rw [← e]; simp [BalancedCleanup.Layout.r])
  simp only [shiftHalfOdd, gatePhysical_append]
  refine ⟨⟨⟨?_, (fun i hi => rotateRight_physical L.r (r_nodup L hn) i ((shiftZero_sub L.r).1.subset hi))⟩, addHalfOdd_physical L hw hn⟩, ?_⟩
  · simp [GatePhysical, PhysicalInstr, ProperGate, hr0p, Ne.symm hr0p]
  · simp [GatePhysical, PhysicalInstr, ProperGate, hrmsbp, Ne.symm hrmsbp]

theorem unshiftHalfOdd_physical (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup) :
    GatePhysical (unshiftHalfOdd L) := by
  have f := flagAway L hn L.parity (by simp)
  have hr0p : L.r0 ≠ L.parity := fun e => f (by rw [← e]; simp [BalancedCleanup.Layout.r, BalancedCleanup.Layout.low])
  have hrmsbp : L.rmsb ≠ L.parity := fun e => f (by rw [← e]; simp [BalancedCleanup.Layout.r])
  simp only [unshiftHalfOdd, gatePhysical_append]
  refine ⟨⟨⟨⟨?_, addHalfOdd_physical L hw hn⟩, ?_⟩, (fun i hi => rotateLeft_physical L.r (r_nodup L hn) i ((shiftZero_sub L.r).2.subset hi))⟩, ?_⟩
  · simp [GatePhysical, PhysicalInstr, ProperGate, hrmsbp, Ne.symm hrmsbp]
  · simp [GatePhysical, PhysicalInstr, ProperGate]
  · simp [GatePhysical, PhysicalInstr, ProperGate, hr0p, Ne.symm hr0p]

private theorem mod256_mod255 (n : Nat) : (n % 2 ^ 256) % 2 ^ 255 = n % 2 ^ 255 := by
  have hdiv := Nat.div_add_mod n (2 ^ 256)
  have hp : (2 : Nat) ^ 256 = 2 ^ 255 * 2 := by decide
  have hsplit : n = n % 2 ^ 256 + 2 ^ 255 * (2 * (n / 2 ^ 256)) := by omega
  conv_rhs => rw [hsplit]
  rw [Nat.add_mul_mod_self_left]

private theorem oddHalfSigned_neg_iff (w : Int) (hwB : -q - 1 ≤ w ∧ w ≤ q) :
    (oddHalfSigned w < 0 ↔ w % 2 = 0) ∧
    (-q - 1 ≤ oddHalfSigned w ∧ oddHalfSigned w ≤ q) := by
  by_cases hwq : w = q
  · subst hwq
    have hq := oddHalfSigned_q
    have hc := constants
    refine ⟨⟨fun h => False.elim (hq.2.1 h), fun h => False.elim (hq.2.2 h)⟩, by omega⟩
  · have hd := oddHalfSigned_domain w ⟨hwB.1, by omega⟩
    have hbd := hd.1
    unfold OddDomain at hbd
    exact ⟨hd.2.2, by omega⟩

theorem shiftHalfOdd_correct (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (w : Int) (hwB : -q - 1 ≤ w ∧ w ≤ q) (s : State) (m : List Bool)
    (hR : regValue L.r s.basis = encodeWord 256 w)
    (hP : s.basis L.parity = false)
    (hclean : ∀ c ∈ cleanCarries L, s.basis c = false) :
    let out := run (shiftHalfOdd L) m s
    out.phase = s.phase ∧
    (∀ q, q ∉ L.r → out.basis q = s.basis q) ∧
    regValue L.r out.basis = encodeWord 256 (oddHalfSigned w) := by
  have hlowLen : L.low.length = 255 := (BalancedCleanup.widths L.toLayout hw).1
  have len := (BalancedCleanup.widths L.toLayout hw).2.1
  have hc := constants
  have hndR := r_nodup L hn
  have hrmsbNotLow : L.rmsb ∉ L.low := by
    have hdis := (List.nodup_append'.mp hndR).2.2
    intro h; exact List.disjoint_left.mp hdis h (List.mem_singleton_self L.rmsb)
  have f := flagAway L hn L.parity (by simp)
  have hpNotR : L.parity ∉ L.r := fun h => f (by simp [h])
  have hpNotLow : L.parity ∉ L.low := fun h => hpNotR (List.mem_append_left [L.rmsb] h)
  have hr0p : L.r0 ≠ L.parity := fun e => hpNotR (by rw [← e]; exact r_mem_getD L hw 0 (by decide))
  have hrmsbp : L.rmsb ≠ L.parity := fun e => hpNotR (by rw [← e, ← r_getD_255 L hw]; exact r_mem_getD L hw 255 (by decide))
  have hparBit : s.basis L.r0 = decide (w % 2 ≠ 0) := by
    have ht := regValue_testBit L.r s.basis 0 (by rw [len]; decide)
    rw [r_getD_0, hR, Nat.testBit_zero] at ht
    rw [← ht]
    exact decide_eq_decide.mpr (encodeWord_mod2 w)
  -- Step 1: [.CX L.r0 L.parity, .CX L.parity L.r0]
  let st1 := run [.CX L.r0 L.parity, .CX L.parity L.r0] [] s
  have hs1_phase : st1.phase = s.phase := rfl
  have hs1_out (u : Wire) (hu1 : u ≠ L.parity) (hu2 : u ≠ L.r0) : st1.basis u = s.basis u := by
    simp [st1, run, writeBit, hu1, hu2]
  have hs1_par : st1.basis L.parity = decide (w % 2 ≠ 0) := by
    simp [st1, run, writeBit, hr0p, Ne.symm hr0p, hP, hparBit]
  have hs1_r0 : st1.basis L.r0 = false := by
    simp [st1, run, writeBit, hr0p, Ne.symm hr0p, hP]
  have hs1_R : regValue L.r st1.basis = encodeWord 256 w - (encodeWord 256 w % 2) := by
    have heq : regValue L.r st1.basis = regValue L.r (writeBit s.basis (L.r.getD 0 0) false) := by
      apply regValue_congr
      intro u hu
      by_cases hu0 : u = L.r0
      · subst u; rw [hs1_r0, r_getD_0]; simp [writeBit]
      · rw [hs1_out u (fun e => hpNotR (e ▸ hu)) hu0, r_getD_0]; simp [writeBit, hu0]
    rw [heq, regValue_update_at L.r s.basis 0 hndR (by rw [len]; decide) false, r_getD_0, hR,
      hparBit, pow_zero]
    have hm2 := encodeWord_mod2 w
    by_cases hodd : w % 2 ≠ 0
    · simp only [decide_eq_true hodd, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
      have h1 : encodeWord 256 w % 2 = 1 := hm2.mpr hodd
      omega
    · simp only [decide_eq_false hodd, Bool.false_eq_true, if_false, Nat.add_zero, Nat.sub_zero]
      have h0 : encodeWord 256 w % 2 = 0 := by
        have := Nat.mod_lt (encodeWord 256 w) (by decide : 0 < 2)
        have : encodeWord 256 w % 2 ≠ 1 := fun e => hodd (hm2.mp e)
        omega
      omega
  -- Step 2: rotateRight L.r
  let s2 := run (rotateRight L.r) [] st1
  have hrot_fr := rotate_frame L.r st1 []
  have hs2_phase : s2.phase = s.phase := hrot_fr.1
  have hs2_out (u : Wire) (hu : u ∉ L.r) : s2.basis u = st1.basis u := hrot_fr.2.1 u hu
  have hs2_R : regValue L.r s2.basis = encodeWord 256 w / 2 := by
    have heven : (encodeWord 256 w - encodeWord 256 w % 2) % 2 = 0 := by omega
    have hsp := rotateRight_spec L.r hndR (encodeWord 256 w - encodeWord 256 w % 2) heven st1 [] hs1_R
    have hdiv : (encodeWord 256 w - encodeWord 256 w % 2) / 2 = encodeWord 256 w / 2 := by omega
    rw [hdiv] at hsp
    exact hsp.2
  have hs2_255 : s2.basis L.rmsb = false := by
    have ht := regValue_testBit L.r s2.basis 255 (by rw [len]; decide)
    rw [r_getD_255 L hw, hs2_R] at ht
    have hlt : encodeWord 256 w / 2 < 2 ^ 255 := by
      unfold encodeWord; omega
    rw [Nat.testBit_lt_two_pow hlt] at ht
    exact ht.symm
  have hs2_low : regValue L.low s2.basis = encodeWord 256 w / 2 := by
    have hlt : encodeWord 256 w / 2 < 2 ^ 255 := by unfold encodeWord; omega
    have hl := regValue_low L.low L.rmsb s2.basis
    change regValue L.low s2.basis = regValue L.r s2.basis % 2 ^ L.low.length at hl
    rw [hl, hs2_R, hlowLen, Nat.mod_eq_of_lt hlt]
  -- Step 3: addHalfOdd L (252-bit low adder, leaving L.rmsb = false untouched)
  have hclean2 : ∀ c ∈ cleanCarries L, s2.basis c = false := by
    intro c hc'
    have cNotR : c ∉ L.r := carry_not_r L hn c ((cleanCarries_sublist L hw).subset hc')
    have cNeP : c ≠ L.parity := fun e => f (by rw [← e]; simp [(cleanCarries_sublist L hw).subset hc'])
    have cNe0 : c ≠ L.r0 := fun e => cNotR (by rw [e]; exact r_mem_getD L hw 0 (by decide))
    rw [hs2_out c cNotR, hs1_out c cNeP cNe0]
    exact hclean c hc'
  let s3 := run (addHalfOdd L) m s2
  have hadd := addHalfOdd_correct L hw hn s2 m hclean2
  have hs3_par : s3.basis L.parity = decide (w % 2 ≠ 0) :=
    (hadd.2.1 L.parity hpNotLow).trans ((hs2_out L.parity hpNotR).trans hs1_par)
  have hs3_rmsb : s3.basis L.rmsb = false :=
    (hadd.2.1 L.rmsb hrmsbNotLow).trans hs2_255
  have hs3_low : regValue L.low s3.basis = encodeWord 256 (oddHalfSigned w) % 2 ^ 255 := by
    have hr3 := hadd.2.2
    rw [hs2_low, hs2_out L.parity hpNotR, hs1_par] at hr3
    simp only [decide_eq_true_eq] at hr3
    have hmod := oddHalf_mod_eq w hwB
    have hasr := encodeWord_asr w (by omega) (by omega)
    rw [hr3, ← hmod, mod256_mod255, hasr]
    by_cases hneg : w < 0
    · simp only [hneg, if_true]
      have hcomm : encodeWord 256 w / 2 + 2 ^ 255 + (if w % 2 ≠ 0 then oddHalfConst else negOddHalfConst) =
          (encodeWord 256 w / 2 + (if w % 2 ≠ 0 then oddHalfConst else negOddHalfConst)) + 2 ^ 255 * 1 := by omega
      rw [hcomm, Nat.add_mul_mod_self_left]
    · simp [hneg]
  -- Step 4: [.CX L.parity L.rmsb, .CX L.rmsb L.parity, .X L.rmsb]
  have hm0_1 : measurementCount [.CX L.r0 L.parity, .CX L.parity L.r0] = 0 := rfl
  have rot_eq : run (shiftZeroRight L.r) [] st1 = s2 :=
    shiftZeroRight_run L.r0 (L.rtail ++ [L.rmsb]) hndR st1 [] hs1_r0
  have hm0_2 : measurementCount (shiftZeroRight L.r) = 0 := (shiftZero_counts L.r).2.1
  have hrun : run (shiftHalfOdd L) m s =
      run [.CX L.parity L.rmsb, .CX L.rmsb L.parity, .X L.rmsb] (m.drop (measurementCount (addHalfOdd L))) s3 := by
    simp only [shiftHalfOdd, run_append, measurementCount_append, hm0_1, hm0_2,
      Nat.zero_add, Nat.add_zero, List.take_zero, List.drop_zero, run_take]
    rw [rot_eq]
  dsimp only
  rw [hrun]
  refine ⟨hadd.1.trans hs2_phase, ?_, ?_⟩
  · intro u hu
    have huLow : u ∉ L.low := fun h => hu (List.mem_append_left [L.rmsb] h)
    have huRmsb : u ≠ L.rmsb := fun e => hu (by rw [e, ← r_getD_255 L hw]; exact r_mem_getD L hw 255 (by decide))
    by_cases hup : u = L.parity
    · subst u
      simp [run, writeBit, hrmsbp, Ne.symm hrmsbp, hs3_par, hs3_rmsb, hP]
    · change (run [.CX L.parity L.rmsb, .CX L.rmsb L.parity, .X L.rmsb] _ s3).basis u = s.basis u
      rw [show (run [.CX L.parity L.rmsb, .CX L.rmsb L.parity, .X L.rmsb] _ s3).basis u = s3.basis u by
            simp [run, writeBit, hup, huRmsb]]
      have hu0 : u ≠ L.r0 := fun e => hu (by rw [e]; exact r_mem_getD L hw 0 (by decide))
      exact (hadd.2.1 u huLow).trans ((hs2_out u hu).trans (hs1_out u hup hu0))
  · let out4 := run [.CX L.parity L.rmsb, .CX L.rmsb L.parity, .X L.rmsb] (m.drop (measurementCount (addHalfOdd L))) s3
    change regValue (L.low ++ [L.rmsb]) out4.basis = encodeWord 256 (oddHalfSigned w)
    rw [regValue_append, hlowLen]
    have hout_low : regValue L.low out4.basis = encodeWord 256 (oddHalfSigned w) % 2 ^ 255 := by
      rw [regValue_congr L.low out4.basis s3.basis (fun u hu => by
        have hup : u ≠ L.parity := fun e => hpNotLow (e ▸ hu)
        have hur : u ≠ L.rmsb := fun e => hrmsbNotLow (e ▸ hu)
        simp [out4, run, writeBit, hup, hur])]
      exact hs3_low
    have hout_rmsb : out4.basis L.rmsb = !(decide (w % 2 ≠ 0)) := by
      simp [out4, run, writeBit, hrmsbp, Ne.symm hrmsbp, hs3_par, hs3_rmsb]
    have hneg_iff := oddHalfSigned_neg_iff w hwB
    have hrmsb_neg : out4.basis L.rmsb = decide (oddHalfSigned w < 0) := by
      rw [hout_rmsb]
      by_cases hodd : w % 2 ≠ 0
      · have hnotNeg : ¬ oddHalfSigned w < 0 := fun h => hodd (hneg_iff.1.mp h)
        simp [hodd, hnotNeg]
      · have hNeg : oddHalfSigned w < 0 := hneg_iff.1.mpr (by omega)
        simp [hodd, hNeg]
    rw [hout_low]
    change encodeWord 256 (oddHalfSigned w) % 2 ^ 255 + 2 ^ 255 * ((if out4.basis L.rmsb then 1 else 0) + 2 * 0) =
      encodeWord 256 (oddHalfSigned w)
    rw [hrmsb_neg]
    have hbd := hneg_iff.2
    unfold encodeWord
    by_cases hneg : oddHalfSigned w < 0
    · simp [hneg]
      omega
    · simp [hneg]
      omega

theorem unshiftHalfOdd_correct (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (w : Int) (hwB : -q - 1 ≤ w ∧ w ≤ q) (s : State) (m : List Bool)
    (hR : regValue L.r s.basis = encodeWord 256 (oddHalfSigned w))
    (hP : s.basis L.parity = false)
    (hclean : ∀ c ∈ cleanCarries L, s.basis c = false) :
    let out := run (unshiftHalfOdd L) m s
    out.phase = s.phase ∧
    (∀ q, q ∉ L.r → out.basis q = s.basis q) ∧
    regValue L.r out.basis = encodeWord 256 w := by
  have hlowLen : L.low.length = 255 := (BalancedCleanup.widths L.toLayout hw).1
  have len := (BalancedCleanup.widths L.toLayout hw).2.1
  have hc := constants
  have hs := oddHalfStep_facts
  have hndR := r_nodup L hn
  have hrmsbNotLow : L.rmsb ∉ L.low := by
    have hdis := (List.nodup_append'.mp hndR).2.2
    intro h; exact List.disjoint_left.mp hdis h (List.mem_singleton_self L.rmsb)
  have f := flagAway L hn L.parity (by simp)
  have hpNotR : L.parity ∉ L.r := fun h => f (by simp [h])
  have hpNotLow : L.parity ∉ L.low := fun h => hpNotR (List.mem_append_left [L.rmsb] h)
  have hr0p : L.r0 ≠ L.parity := fun e => hpNotR (by rw [← e]; exact r_mem_getD L hw 0 (by decide))
  have hrmsbp : L.rmsb ≠ L.parity := fun e => hpNotR (by rw [← e, ← r_getD_255 L hw]; exact r_mem_getD L hw 255 (by decide))
  have hrmsbBit : s.basis L.rmsb = !(decide (w % 2 ≠ 0)) := by
    have ht := regValue_testBit L.r s.basis 255 (by rw [len]; decide)
    rw [r_getD_255 L hw, hR] at ht
    have hneg_iff := oddHalfSigned_neg_iff w hwB
    have hbd := hneg_iff.2
    rw [encodeWord_testBit255 _ (by omega) (by omega)] at ht
    rw [← ht]
    by_cases hodd : w % 2 ≠ 0
    · have hnotNeg : ¬ oddHalfSigned w < 0 := fun h => hodd (hneg_iff.1.mp h)
      simp [hodd, hnotNeg]
    · have hNeg : oddHalfSigned w < 0 := hneg_iff.1.mpr (by omega)
      simp [hodd, hNeg]
  -- Step 1: [.CX L.rmsb L.parity, .CX L.parity L.rmsb]
  let st1 := run [.CX L.rmsb L.parity, .CX L.parity L.rmsb] [] s
  have hs1_out (u : Wire) (hu1 : u ≠ L.parity) (hu2 : u ≠ L.rmsb) : st1.basis u = s.basis u := by
    simp [st1, run, writeBit, hu1, hu2]
  have hs1_par : st1.basis L.parity = !(decide (w % 2 ≠ 0)) := by
    simp [st1, run, writeBit, hrmsbp, Ne.symm hrmsbp, hP, hrmsbBit]
  have hs1_rmsb : st1.basis L.rmsb = false := by
    simp [st1, run, writeBit, hrmsbp, Ne.symm hrmsbp, hP]
  have hs1_low : regValue L.low st1.basis = encodeWord 256 (oddHalfSigned w) % 2 ^ 255 := by
    rw [regValue_congr L.low st1.basis s.basis (fun u hu =>
      hs1_out u (fun e => hpNotLow (e ▸ hu)) (fun e => hrmsbNotLow (e ▸ hu)))]
    have hl := regValue_low L.low L.rmsb s.basis
    change regValue L.low s.basis = regValue L.r s.basis % 2 ^ L.low.length at hl
    rw [hl, hR, hlowLen]
  have hclean1 : ∀ c ∈ cleanCarries L, st1.basis c = false := by
    intro c hc'
    have cNotR : c ∉ L.r := carry_not_r L hn c ((cleanCarries_sublist L hw).subset hc')
    have cNeP : c ≠ L.parity := fun e => f (by rw [← e]; simp [(cleanCarries_sublist L hw).subset hc'])
    have cNeRmsb : c ≠ L.rmsb := fun e => cNotR (by rw [e, ← r_getD_255 L hw]; exact r_mem_getD L hw 255 (by decide))
    exact (hs1_out c cNeP cNeRmsb).trans (hclean c hc')
  -- Step 2: addHalfOdd L (cancels oddHalf_mod_eq mod 2^255, leaving L.rmsb = false)
  let s2 := run (addHalfOdd L) m st1
  have hadd := addHalfOdd_correct L hw hn st1 m hclean1
  have hs2_par : s2.basis L.parity = !(decide (w % 2 ≠ 0)) :=
    (hadd.2.1 L.parity hpNotLow).trans hs1_par
  have hs2_rmsb : s2.basis L.rmsb = false :=
    (hadd.2.1 L.rmsb hrmsbNotLow).trans hs1_rmsb
  have hs2_low : regValue L.low s2.basis = encodeWord 256 w / 2 := by
    have hr2 := hadd.2.2
    rw [hs1_low, hs1_par] at hr2
    have hmod := oddHalf_mod_eq w hwB
    have hasr := encodeWord_asr w (by omega) (by omega)
    have hlt255 : encodeWord 256 w / 2 < 2 ^ 255 := by unfold encodeWord; omega
    have hsum : oddHalfConst + negOddHalfConst = 2 ^ 255 * 2 := by decide
    have hmid : (encodeWord 256 (oddHalfSigned w) % 2 ^ 255 +
        if !(decide (w % 2 ≠ 0)) then oddHalfConst else negOddHalfConst) % 2 ^ 255 =
        (encodeWord 256 (w / 2)) % 2 ^ 255 := by
      rw [← hmod, mod256_mod255, Nat.mod_add_mod]
      by_cases hodd : w % 2 ≠ 0
      · simp only [decide_eq_true hodd, Bool.not_true, Bool.false_eq_true, if_true, if_false]
        rw [if_pos hodd, Nat.add_assoc, hsum, Nat.add_mul_mod_self_left]
      · simp only [decide_eq_false hodd, Bool.not_false, Bool.false_eq_true, if_true, if_false]
        rw [if_neg hodd, Nat.add_assoc, Nat.add_comm negOddHalfConst, hsum, Nat.add_mul_mod_self_left]
    rw [hr2, hmid, hasr]
    by_cases hneg : w < 0
    · simp only [hneg, if_true]
      rw [show encodeWord 256 w / 2 + 2 ^ 255 = encodeWord 256 w / 2 + 2 ^ 255 * 1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt255]
    · simp only [hneg, if_false, Nat.add_zero, Nat.mod_eq_of_lt hlt255]
  have hs2_R : regValue L.r s2.basis = encodeWord 256 w / 2 := by
    change regValue (L.low ++ [L.rmsb]) s2.basis = _
    rw [regValue_append, hlowLen, hs2_low]
    change encodeWord 256 w / 2 + 2 ^ 255 * ((if s2.basis L.rmsb then 1 else 0) + 2 * 0) = _
    rw [hs2_rmsb]
    simp
  -- Step 3: [.X L.parity]
  let s3 := run [.X L.parity] [] s2
  have hs3_out (u : Wire) (hu1 : u ≠ L.parity) : s3.basis u = s2.basis u := by
    simp [s3, run, writeBit, hu1]
  have hs3_par : s3.basis L.parity = decide (w % 2 ≠ 0) := by
    simp [s3, run, writeBit, hs2_par]
  have hs3_R : regValue L.r s3.basis = encodeWord 256 w / 2 :=
    (regValue_congr L.r s3.basis s2.basis (fun u hu => hs3_out u (fun e => hpNotR (e ▸ hu)))).trans hs2_R
  -- Step 4: rotateLeft L.r
  let s4 := run (rotateLeft L.r) [] s3
  have hrot_fr := rotate_frame L.r s3 []
  have hs4_out (u : Wire) (hu : u ∉ L.r) : s4.basis u = s3.basis u := hrot_fr.2.2.2 u hu
  have hs4_par : s4.basis L.parity = decide (w % 2 ≠ 0) := (hs4_out L.parity hpNotR).trans hs3_par
  have hs4_R : regValue L.r s4.basis = 2 * (encodeWord 256 w / 2) := by
    have hfit : 2 * (encodeWord 256 w / 2) < 2 ^ L.r.length := by
      rw [len]; unfold encodeWord; omega
    exact (rotateLeft_spec L.r hndR (encodeWord 256 w / 2) hfit s3 [] hs3_R).2
  have hs4_r0 : s4.basis L.r0 = false := by
    have ht := regValue_testBit L.r s4.basis 0 (by rw [len]; decide)
    rw [r_getD_0, hs4_R, Nat.testBit_zero] at ht
    simp at ht; exact ht
  -- Step 5: [.CX L.parity L.r0, .CX L.r0 L.parity]
  have hm0_1 : measurementCount [.CX L.rmsb L.parity, .CX L.parity L.rmsb] = 0 := rfl
  have hm0_3 : measurementCount [.X L.parity] = 0 := rfl
  have high0 : s3.basis L.rmsb = false := (hs3_out _ hrmsbp).trans hs2_rmsb
  have rot_eq : run (shiftZeroLeft L.r) [] s3 = s4 :=
    (shiftZeroLeft_run L.r0 (L.rtail ++ [L.rmsb]) hndR s3 [] (by simpa using high0)).1
  have hm0_4 : measurementCount (shiftZeroLeft L.r) = 0 := (shiftZero_counts L.r).2.2.2
  have hrun : run (unshiftHalfOdd L) m s =
      run [.CX L.parity L.r0, .CX L.r0 L.parity] [] s4 := by
    have hdrop5 (r : List Bool) (t : State) :
        run [.CX L.parity L.r0, .CX L.r0 L.parity] r t =
          run [.CX L.parity L.r0, .CX L.r0 L.parity] [] t := by
      rw [← run_take _ r t]; rfl
    have hdrop4 (r : List Bool) (t : State) : run (shiftZeroLeft L.r) r t = run (shiftZeroLeft L.r) [] t := by
      rw [← run_take _ r t, hm0_4, List.take_zero]
    have hdrop3 (r : List Bool) (t : State) :
        run [.X L.parity] r t = run [.X L.parity] [] t := by
      rw [← run_take _ r t]; rfl
    simp only [unshiftHalfOdd, run_append, measurementCount_append, hm0_1, hm0_3, hm0_4,
      Nat.zero_add, Nat.add_zero, List.take_zero, List.drop_zero, run_take, hdrop5, hdrop4, hdrop3]
    rw [rot_eq]
  dsimp only
  rw [hrun]
  refine ⟨hrot_fr.2.2.1.trans hadd.1, ?_, ?_⟩
  · intro u hu
    have huLow : u ∉ L.low := fun h => hu (List.mem_append_left [L.rmsb] h)
    have hu0 : u ≠ L.r0 := fun e => hu (by rw [e]; exact r_mem_getD L hw 0 (by decide))
    have hur : u ≠ L.rmsb := fun e => hu (by rw [e, ← r_getD_255 L hw]; exact r_mem_getD L hw 255 (by decide))
    by_cases hup : u = L.parity
    · subst u
      simp [run, writeBit, hr0p, Ne.symm hr0p, hs4_par, hs4_r0, hP]
    · change (run [.CX L.parity L.r0, .CX L.r0 L.parity] [] s4).basis u = s.basis u
      rw [show (run [.CX L.parity L.r0, .CX L.r0 L.parity] [] s4).basis u = s4.basis u by
            simp [run, writeBit, hup, hu0]]
      exact (hs4_out u hu).trans ((hs3_out u hup).trans ((hadd.2.1 u huLow).trans (hs1_out u hup hur)))
  · have heq : regValue L.r (run [.CX L.parity L.r0, .CX L.r0 L.parity] [] s4).basis =
        regValue L.r (writeBit s4.basis (L.r.getD 0 0) (decide (w % 2 ≠ 0))) := by
      apply regValue_congr
      intro u hu
      have hup : u ≠ L.parity := fun e => hpNotR (e ▸ hu)
      by_cases hu0 : u = L.r0
      · subst u; rw [r_getD_0]; simp [run, writeBit, hr0p, Ne.symm hr0p, hs4_par, hs4_r0]
      · rw [r_getD_0]; simp [run, writeBit, hup, hu0]
    rw [heq, regValue_update_at L.r s4.basis 0 hndR (by rw [len]; decide) (decide (w % 2 ≠ 0)),
      r_getD_0, hs4_r0, hs4_R, pow_zero]
    have hm2 := encodeWord_mod2 w
    by_cases hodd : w % 2 ≠ 0
    · have h1 : encodeWord 256 w % 2 = 1 := hm2.mpr hodd
      simp only [decide_eq_true hodd, Bool.false_eq_true, if_true, if_false]; omega
    · have h0 : encodeWord 256 w % 2 = 0 := by
        have := Nat.mod_lt (encodeWord 256 w) (by decide : 0 < 2)
        have : encodeWord 256 w % 2 ≠ 1 := fun e => hodd (hm2.mp e)
        omega
      simp only [decide_eq_false hodd, Bool.false_eq_true, if_false]; omega

-- ============================================================================
-- 6-bit minimum-boundary filter for `oddWord 0` equality (`256 -> 250` bits)
-- ============================================================================

/-- Concrete value of `oddWord 0 = 2^256 - q - 1 = 2^255 + 2147484136`. -/
def eqOdd0Const : Nat := 2 ^ 255 + 2147484136

/-- Indices of the 250 bits needed to decide `v = oddWord 0` on `{0} ∪ oddWord Fp`:
    the 249 zero-bits of `oddWord 0` plus MSB bit 255, omitting the 6 redundant
    lower 1-bits `{3, 5, 6, 7, 8, 31}`. -/
def eqOdd0Indices : List Nat :=
  (List.range 256).filter (fun i => i == 255 || !(eqOdd0Const.testBit i))

def eqOdd0Wires (ys : List Wire) : List Wire :=
  eqOdd0Indices.map (fun i => ys.getD i 0)

def eqOdd0Anc (L : Layout) : List Wire :=
  (eqAncillas L).take 250

-- ============================================================================
-- Forward (`paddedGD_odd`) and inverse (`paddedD_odd`) odd-word joint kernels
-- ============================================================================

/-- Retain only the low zero positions of the odd-field boundary. -/
private def boundaryLows (ys : List Wire) : List Wire :=
  (eqOdd0Indices.take 249).map (fun i => ys.getD i 0)

/-- On the legal odd interval, equal opposite-polarity projections cannot occur.
    Use the sign as a Clifford control and form a 249-input all-ones test. -/
private def boundaryToggle (acc : Wire) (ys anc rs : List Wire) : Program :=
  let lows := boundaryLows ys
  let flip := signComplement (ys.getD 255 0) lows
  flip ++ eqToggle acc lows (anc.take 249) rs (2^249-1) ++ flip

def programGD_odd (L : Layout) (J B : Wire) : Program :=
  copyRegister (some J) L.r L.y ++
  [.CCX J B L.lower] ++
  signComplement L.lower L.r ++
  shiftHalfOdd L ++
  [.measureX L.lower [] [.CZ J B]] ++
  boundaryToggle B L.y (eqOdd0Anc L) L.r ++
  [.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]

def jointGD_odd (L : Layout) (J G : Wire) : Program :=
  [.X G] ++ programGD_odd L J G ++ [.X G]

def programD_odd (L : Layout) (J B : Wire) : Program :=
  [.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J] ++
  boundaryToggle B L.y (eqOdd0Anc L) L.r ++
  unshiftHalfOdd L ++
  [.CCX J B L.lower] ++
  signComplement L.lower L.r ++
  [.measureX L.lower [] [.CZ J B]] ++
  eraseCopy J L.r L.y

def jointD_odd (L : Layout) (J G : Wire) : Program :=
  [.X G] ++ programD_odd L J G ++ [.X G]

end ECDSAAdd.Entrant.JointOdd1588
end

-- ============================================================================
-- Section 3: Full specs, resources, support, physicality for `paddedGD_odd` / `paddedD_odd`
-- ============================================================================
section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.JointOdd1588
open ECDSAAdd Arithmetic Challenge Baselines BalancedCircuit BalancedField Secp256k1 RecordedQuantum
open EntryRetained5 FirstInverse5 MappedCompressed
attribute [local irreducible] run wires gateSlots shiftHalfOdd unshiftHalfOdd eqToggle eraseCopy copyRegister signComplement maskedConstant

private theorem odd_half_spec (U : Bool) (Z : Fp) :
    let z := oddRep Z
    let w := if U then -z - 1 else z
    (-q - 1 ≤ w ∧ w ≤ q) ∧
    (if U && decide (Z = 0)
     then 2 ^ 256 - 1 - encodeWord 256 (oddHalfSigned w)
     else encodeWord 256 (oddHalfSigned w)) =
      oddWord ((if U then -Z else Z) / 2) := by
  have hb := oddRep_bounds Z
  have hc := constants
  unfold OddDomain at hb
  dsimp only
  cases U
  · simp only [Bool.false_eq_true, if_false, Bool.false_and]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hd := oddHalfSigned_domain (oddRep Z) hb
    rw [oddWord, ← oddRep_inverse _ hd.1, hd.2.1, oddRep_field]
  · simp only [if_true, Bool.true_and]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases hZ : Z = 0
    · subst hZ
      simp only [decide_true, if_true, neg_zero, zero_div]
      rw [oddRep_zero, show -(-q - 1) - 1 = q by omega, oddHalfSigned_q.1, encodeWord_q_eq]
      have hlt := oddWord_lt 0
      omega
    · simp only [decide_eq_false hZ, Bool.false_eq_true, if_false]
      have hneg := oddRep_neg Z hZ
      rw [← hneg]
      have hd := oddHalfSigned_domain (oddRep (-Z)) (oddRep_bounds (-Z))
      rw [oddWord, ← oddRep_inverse _ hd.1, hd.2.1, oddRep_field]

private structure LayoutInfo (L : Layout) (J B : Wire) : Prop where
  eqND : (B :: (L.y ++ eqAncillas L ++ L.r)).Nodup
  copyND : (J :: (L.r ++ L.y)).Nodup
  jb : J ≠ B
  jl : J ≠ L.lower
  bl : B ≠ L.lower
  lr : L.lower ∉ L.r
  ly : L.lower ∉ L.y
  jy : J ∉ L.y
  jr : J ∉ L.r
  br : B ∉ L.r
  by_ : B ∉ L.y

private theorem layout_eq_nodup (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (J B : Wire) (hJ : J ∉ L.wires) (hB : B ∉ L.wires) (hJB : [J, B].Nodup) :
    LayoutInfo L J B := by
  have hjb : J ≠ B := by simpa using hJB
  have nd : (J :: B :: L.wires).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hJ, hjb], List.nodup_cons.mpr ⟨hB, hn⟩⟩
  have hndAll := allND L hn
  have hsubC := cleanCarries_sublist L hw
  have hmemW (q : Wire) (hq : q ∈ L.r ∨ q ∈ L.y ∨ q ∈ L.carry ∨ q ∈ [L.parity, L.lower, L.one, L.sign]) :
      q ∈ L.wires := by
    rcases hq with h | h | h | h
    · exact data_member L q (by simp [h])
    · exact data_member L q (by simp [h])
    · exact data_member L q (by simp [h])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [Layout.wires, BalancedCleanup.Layout.wires]
  have hct := List.nodup_iff_count.mp hndAll
  have hnd1 : (B :: (L.y ++ eqAncillas L ++ L.r)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have cA := hct q
    have cC := hsubC.count_le q
    by_cases hqB : q = B
    · subst q
      have hnot : B ∉ L.y ++ eqAncillas L ++ L.r := by
        intro bad
        simp only [eqAncillas, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at bad
        rcases bad with (h | (e | e | e | e) | h) | h
        · exact hB (hmemW B (Or.inr (Or.inl h)))
        · exact hB (hmemW B (Or.inr (Or.inr (Or.inr (by simp [e])))))
        · exact hB (hmemW B (Or.inr (Or.inr (Or.inr (by simp [e])))))
        · exact hB (hmemW B (Or.inr (Or.inr (Or.inr (by simp [e])))))
        · exact hB (hmemW B (Or.inr (Or.inr (Or.inr (by simp [e])))))
        · exact hB (hmemW B (Or.inr (Or.inr (Or.inl (hsubC.subset h)))))
        · exact hB (hmemW B (Or.inl h))
      have h0 : (L.y ++ eqAncillas L ++ L.r).count B = 0 := List.count_eq_zero.mpr hnot
      simp only [List.count_cons, beq_self_eq_true, if_true, h0]
      omega
    · have hbne : (B == q) = false := beq_false_of_ne (Ne.symm hqB)
      simp only [eqAncillas, List.count_cons, List.count_append, List.count_nil, hbne,
        Bool.false_eq_true, if_false] at cA ⊢
      omega
  have hnd2 : (J :: (L.r ++ L.y)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have cA := hct q
    by_cases hqJ : q = J
    · subst q
      have h0 : (L.r ++ L.y).count J = 0 :=
        List.count_eq_zero.mpr (fun bad => hJ (data_member L J (List.mem_append_left _ bad)))
      simp only [List.count_cons, beq_self_eq_true, if_true, h0]
      omega
    · have hjne : (J == q) = false := beq_false_of_ne (Ne.symm hqJ)
      simp only [List.count_cons, List.count_append, hjne, Bool.false_eq_true, if_false] at cA ⊢
      omega
  have fLow := flagAway L hn L.lower (by simp)
  refine ⟨hnd1, hnd2, hjb,
    fun e => hJ (hmemW J (Or.inr (Or.inr (Or.inr (by simp [e]))))),
    fun e => hB (hmemW B (Or.inr (Or.inr (Or.inr (by simp [e]))))),
    fun h => fLow (by simp [h]),
    fun h => fLow (by simp [h]),
    fun h => hJ (hmemW J (Or.inr (Or.inl h))),
    fun h => hJ (hmemW J (Or.inl h)),
    fun h => hB (hmemW B (Or.inl h)),
    fun h => hB (hmemW B (Or.inr (Or.inl h)))⟩

private theorem eqOdd0Indices_length : eqOdd0Indices.length = 250 := by decide +kernel

private theorem eqOdd0Indices_lt : ∀ i ∈ eqOdd0Indices, i < 256 := by
  have h : eqOdd0Indices.all (fun i => decide (i < 256)) = true := by decide +kernel
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

private theorem eqOdd0Wires_length (ys : List Wire) : (eqOdd0Wires ys).length = 250 := by
  simp [eqOdd0Wires, eqOdd0Indices_length]

private theorem eqOdd0Anc_length (L : Layout) (hw : L.Widths) : (eqOdd0Anc L).length = 250 := by
  simp [eqOdd0Anc, List.length_take, eqAncillas_length L hw]

private theorem eqOdd0Wires_sublist (ys : List Wire) (hlen : ys.length = 256) :
    (eqOdd0Wires ys).Sublist ys := by
  have order := (List.filter_sublist (p := fun i : Nat => i == 255 || !(eqOdd0Const.testBit i))
      (l := List.range 256)).map (fun i => ys.getD i 0)
  have allWires : (List.range 256).map (fun i => ys.getD i 0) = ys := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hy
      simp [List.getElem?_eq_getElem hy]
  rw [allWires] at order
  exact order

private theorem eqOdd0Ports_sublist (ys anc rs : List Wire) (acc : Wire)
    (hlen : ys.length = 256) :
    (acc :: (eqOdd0Wires ys ++ anc.take 250 ++ rs)).Sublist (acc :: (ys ++ anc ++ rs)) :=
  List.Sublist.cons₂ acc (((eqOdd0Wires_sublist ys hlen).append (List.take_sublist 250 anc)).append
    (List.Sublist.refl rs))

private theorem eqOdd0_nodup (L : Layout) (hw : L.Widths) (B : Wire)
    (hnd : (B :: (L.y ++ eqAncillas L ++ L.r)).Nodup) :
    (B :: (eqOdd0Wires L.y ++ eqOdd0Anc L ++ L.r)).Nodup :=
  hnd.sublist (eqOdd0Ports_sublist L.y (eqAncillas L) L.r B (BalancedCleanup.widths L.toLayout hw).2.2.1)

private theorem boundarySplit (ys : List Wire) :
    eqOdd0Wires ys = boundaryLows ys ++ [ys.getD 255 0] := by
  have e : eqOdd0Indices = eqOdd0Indices.take 249 ++ [255] := by decide +kernel
  unfold eqOdd0Wires
  conv_lhs => rw [e, List.map_append]
  rfl

private theorem boundaryLength (ys : List Wire) : (boundaryLows ys).length = 249 := by
  simp [boundaryLows, eqOdd0Indices_length]

private theorem boundarySub (acc : Wire) (ys anc rs : List Wire) :
    (acc :: (boundaryLows ys ++ anc.take 249 ++ rs)).Sublist
      (acc :: (eqOdd0Wires ys ++ anc ++ rs)) := by
  rw [boundarySplit]
  exact List.Sublist.cons₂ _ (((List.sublist_append_left _ _).append
    (List.take_sublist 249 anc)).append (List.Sublist.refl rs))

private theorem boundaryToggle_counts (acc : Wire) (ys anc rs : List Wire)
    (ha : anc.length = 250) :
    toffoliCount (boundaryToggle acc ys anc rs) = 249 ∧
      measurementCount (boundaryToggle acc ys anc rs) = 249 := by
  have hl : (boundaryLows ys).length = (anc.take 249).length := by simp [boundaryLength,ha]
  have c := eqToggle_counts acc _ _ rs (2^249-1) hl
  have f := signComplement_counts (ys.getD 255 0) (boundaryLows ys)
  simp only [boundaryToggle,toffoliCount_append,measurementCount_append,c.1,c.2,f.1,f.2,boundaryLength]
  decide

private theorem positiveChainSlots (acc : Wire) (xs anc : List Wire) (h : xs.length = anc.length) :
    gateSlots (andChain acc xs anc (2^xs.length-1)) = xs.length ∧
    gateSlots (eraseAndChain acc xs anc (2^xs.length-1)) = 2*xs.length := by
  induction xs generalizing acc anc with
  | nil => cases anc <;> simp_all [andChain,eraseAndChain,gateSlots]
  | cons x xs ih =>
    cases anc with
    | nil => simp at h
    | cons a as =>
      have ih' := ih a as (by simpa using h)
      have hp : 0 < 2^xs.length := Nat.two_pow_pos _
      have bit : (2^(xs.length+1)-1 : Nat)%2=1 := by rw [Nat.pow_succ]; omega
      have tail : (2^(xs.length+1)-1 : Nat)/2=2^xs.length-1 := by rw [Nat.pow_succ]; omega
      simp only [andChain, eraseAndChain,List.length_cons, bit, decide_true, tail,
        andChainStep,eraseAndChainStep,if_true,gateSlots_append,ih'.1,ih'.2,
        gateSlots_cons,gateSlots_nil,instructionSlots,List.length_nil,List.length_singleton]
      omega

private theorem boundaryToggle_slots (acc : Wire) (ys anc rs : List Wire) (ha : anc.length=250) :
    gateSlots (boundaryToggle acc ys anc rs) = 1245 + rs.length := by
  have c := positiveChainSlots acc (boundaryLows ys) (anc.take 249) (by simp [boundaryLength,ha])
  rw [boundaryLength] at c
  simp only [boundaryToggle,eqToggle,gateSlots_append,signComplement_gateSlots,c.1,c.2,boundaryLength]
  omega

private theorem boundaryToggle_wires (acc : Wire) (ys anc rs : List Wire) :
    wires (boundaryToggle acc ys anc rs) ⊆ (acc :: (eqOdd0Wires ys ++ anc ++ rs)).toFinset := by
  have f := signComplement_wires_subset (ys.getD 255 0) (boundaryLows ys)
  have c := eqToggle_wires_sub acc (boundaryLows ys) (anc.take 249) rs (2^249-1)
  intro w hw
  simp only [boundaryToggle,wires_append,Finset.mem_union] at hw
  have ff (hw' : w ∈ wires (signComplement (ys.getD 255 0) (boundaryLows ys))) :
      w ∈ (acc :: (eqOdd0Wires ys ++ anc ++ rs)).toFinset := by
    have h := f hw'
    simp only [boundarySplit,List.mem_toFinset,List.mem_cons,List.mem_append,List.mem_singleton] at h ⊢
    tauto
  rcases hw with (h|h)|h
  · exact ff h
  · exact List.mem_toFinset.mpr ((boundarySub acc ys anc rs).subset (List.mem_toFinset.mp (c h)))
  · exact ff h

private theorem boundaryToggle_physical (acc : Wire) (ys anc rs : List Wire)
    (hn : (acc :: (eqOdd0Wires ys ++ anc ++ rs)).Nodup) :
    GatePhysical (boundaryToggle acc ys anc rs) := by
  have old := ((List.nodup_append'.mp (List.nodup_append'.mp (List.nodup_cons.mp hn).2).1).1)
  rw [boundarySplit] at old
  have sep := (List.nodup_append'.mp old).2.2
  have f := signComplement_physical (ys.getD 255 0) (boundaryLows ys)
    (fun h => List.disjoint_left.mp sep h (by simp))
  exact (gatePhysical_append _ _).mpr ⟨(gatePhysical_append _ _).mpr
    ⟨f,eqToggle_physical _ _ _ _ _ (hn.sublist (boundarySub acc ys anc rs))⟩,f⟩

attribute [local irreducible] boundaryToggle

theorem programGD_odd_counts (L : Layout) (hw : L.Widths) (J B : Wire) :
    toffoliCount (programGD_odd L J B) = 757 ∧ measurementCount (programGD_odd L J B) = 501 := by
  have len := BalancedCleanup.widths L.toLayout hw
  have h1 := copyRegister_counts (some J) L.r L.y (len.2.1.trans len.2.2.1.symm)
  have h2 := signComplement_counts L.lower L.r
  have h3 := shiftHalfOdd_counts L hw
  have h4 := boundaryToggle_counts B L.y (eqOdd0Anc L) L.r
    (eqOdd0Anc_length L hw)
  have h5 := maskedConstant_counts J L.y (oddWord 0)
  simp only [programGD_odd, toffoliCount_append, measurementCount_append,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    eqOdd0Wires_length, len.2.1, len.2.2.1, Option.isSome_some, if_true, toffoliCount, measurementCount]
  exact ⟨trivial, trivial⟩

theorem programD_odd_counts (L : Layout) (hw : L.Widths) (J B : Wire) :
    toffoliCount (programD_odd L J B) = 501 ∧ measurementCount (programD_odd L J B) = 757 := by
  have len := BalancedCleanup.widths L.toLayout hw
  have h1 := maskedConstant_counts J L.y (oddWord 0)
  have h2 := boundaryToggle_counts B L.y (eqOdd0Anc L) L.r
    (eqOdd0Anc_length L hw)
  have h3 := unshiftHalfOdd_counts L hw
  have h4 := signComplement_counts L.lower L.r
  have h5 := eraseCopy_counts J L.r L.y (len.2.1.trans len.2.2.1.symm)
  simp only [programD_odd, toffoliCount_append, measurementCount_append,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    eqOdd0Wires_length, len.2.1, len.2.2.1, toffoliCount, measurementCount]
  exact ⟨trivial, trivial⟩

theorem jointGD_odd_counts (L : Layout) (hw : L.Widths) (J G : Wire) :
    toffoliCount (jointGD_odd L J G) = 757 ∧ measurementCount (jointGD_odd L J G) = 501 := by
  have h := programGD_odd_counts L hw J G
  simp only [jointGD_odd, toffoliCount_append, measurementCount_append, h.1, h.2,
    toffoliCount, measurementCount]
  exact ⟨trivial, trivial⟩

theorem jointD_odd_counts (L : Layout) (hw : L.Widths) (J G : Wire) :
    toffoliCount (jointD_odd L J G) = 501 ∧ measurementCount (jointD_odd L J G) = 757 := by
  have h := programD_odd_counts L hw J G
  simp only [jointD_odd, toffoliCount_append, measurementCount_append, h.1, h.2,
    toffoliCount, measurementCount]
  exact ⟨trivial, trivial⟩

theorem jointGD_odd_slots (L : Layout) (hw : L.Widths) (J G : Wire) :
    gateSlots (jointGD_odd L J G) ≤ 7111 := by
  have len := BalancedCleanup.widths L.toLayout hw
  have h1 := copyRegister_gateSlots (some J) L.r L.y
  have h2 := signComplement_gateSlots L.lower L.r
  have h3 := shiftHalfOdd_slots_le L hw
  have h4 := boundaryToggle_slots G L.y (eqOdd0Anc L) L.r (eqOdd0Anc_length L hw)
  have h5 := maskedConstant_gateSlots_le J L.y (oddWord 0)
  simp only [jointGD_odd, programGD_odd, gateSlots_append,
    gateSlots_cons, gateSlots_nil, instructionSlots, h1, h2, eqOdd0Wires_length, len.2.1, len.2.2.1,
    List.length_nil, List.length_cons, Nat.min_self] at h3 h4 h5 ⊢
  omega

theorem jointD_odd_slots (L : Layout) (hw : L.Widths) (J G : Wire) :
    gateSlots (jointD_odd L J G) ≤ 7371 := by
  have len := BalancedCleanup.widths L.toLayout hw
  have h1 := maskedConstant_gateSlots_le J L.y (oddWord 0)
  have h2 := boundaryToggle_slots G L.y (eqOdd0Anc L) L.r (eqOdd0Anc_length L hw)
  have h3 := unshiftHalfOdd_slots_le L hw
  have h4 := signComplement_gateSlots L.lower L.r
  have h5 := eraseCopy_slots J L.r L.y (len.2.1.trans len.2.2.1.symm)
  simp only [jointD_odd, programD_odd, gateSlots_append,
    gateSlots_cons, gateSlots_nil, instructionSlots, h4, h5, eqOdd0Wires_length, len.2.1, len.2.2.1,
    List.length_nil, List.length_cons] at h1 h2 h3 ⊢
  omega

theorem jointGD_odd_physical (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (J G : Wire) (hJ : J ∉ L.wires) (hG : G ∉ L.wires) (hJG : [J, G].Nodup) :
    GatePhysical (jointGD_odd L J G) := by
  have d := layout_eq_nodup L hw hn J G hJ hG hJG
  have hcp : GatePhysical (copyRegister (some J) L.r L.y) := by
    apply copyRegister_physical (some J) L.r L.y (List.nodup_cons.mp d.copyND).2
    intro c hc; have := Option.mem_some_iff.mp hc; subst this; exact d.jy
  have hccx : GatePhysical [.CCX J G L.lower] := by
    simp [GatePhysical, PhysicalInstr, ProperGate, d.jb, d.jl, d.bl,
      Ne.symm d.jb, Ne.symm d.jl, Ne.symm d.bl]
  have hmx : GatePhysical [.measureX L.lower [] [.CZ J G]] := by
    simp [GatePhysical, PhysicalInstr, d.jb, d.jl, d.bl,
      Ne.symm d.jb, Ne.symm d.jl, Ne.symm d.bl]
  have hx (q : Wire) : GatePhysical [.X q] := by simp [GatePhysical, PhysicalInstr, ProperGate]
  simp only [jointGD_odd, programGD_odd, gatePhysical_append]
  exact ⟨⟨hx G, ⟨⟨⟨⟨⟨⟨⟨⟨hcp, hccx⟩, signComplement_physical L.lower L.r d.lr⟩,
    shiftHalfOdd_physical L hw hn⟩, hmx⟩, boundaryToggle_physical G L.y (eqOdd0Anc L) L.r (eqOdd0_nodup L hw G d.eqND)⟩,
    hx J⟩, maskedConstant_physical J L.y (oddWord 0) d.jy⟩, hx J⟩⟩, hx G⟩

theorem jointD_odd_physical (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (J G : Wire) (hJ : J ∉ L.wires) (hG : G ∉ L.wires) (hJG : [J, G].Nodup) :
    GatePhysical (jointD_odd L J G) := by
  have d := layout_eq_nodup L hw hn J G hJ hG hJG
  have hccx : GatePhysical [.CCX J G L.lower] := by
    simp [GatePhysical, PhysicalInstr, ProperGate, d.jb, d.jl, d.bl,
      Ne.symm d.jb, Ne.symm d.jl, Ne.symm d.bl]
  have hmx : GatePhysical [.measureX L.lower [] [.CZ J G]] := by
    simp [GatePhysical, PhysicalInstr, d.jb, d.jl, d.bl,
      Ne.symm d.jb, Ne.symm d.jl, Ne.symm d.bl]
  have hx (q : Wire) : GatePhysical [.X q] := by simp [GatePhysical, PhysicalInstr, ProperGate]
  simp only [jointD_odd, programD_odd, gatePhysical_append]
  exact ⟨⟨hx G, ⟨⟨⟨⟨⟨⟨⟨⟨hx J, maskedConstant_physical J L.y (oddWord 0) d.jy⟩, hx J⟩,
    boundaryToggle_physical G L.y (eqOdd0Anc L) L.r (eqOdd0_nodup L hw G d.eqND)⟩,
    unshiftHalfOdd_physical L hw hn⟩, hccx⟩, signComplement_physical L.lower L.r d.lr⟩,
    hmx⟩, eraseCopy_physical J L.r L.y d.copyND⟩⟩, hx G⟩

def oddJointSites (L : Layout) (J G : Wire) : Finset Wire :=
  (L.r ++ L.y ++ cleanCarries L ++ [L.parity, L.lower, L.one, L.sign, J, G]).toFinset

theorem jointGD_odd_sites (L : Layout) (hw : L.Widths) (J G : Wire) :
    wires (jointGD_odd L J G) ⊆ oddJointSites L J G := by
  have len := BalancedCleanup.widths L.toLayout hw
  have h1 := copyRegister_wires_subset (some J) L.r L.y
  have h2 := signComplement_wires_subset L.lower L.r
  have h3 := shiftHalfOdd_wires_sub L hw
  have h4 := boundaryToggle_wires G L.y (eqOdd0Anc L) L.r
  have h5 := maskedConstant_wires_subset J L.y (oddWord 0)
  intro q hq
  simp only [jointGD_odd, programGD_odd, wires_append, Finset.mem_union] at hq
  simp only [oddJointSites, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hq with (hq | ((((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq)) | hq
  · simp [wires, Instr.wires] at hq; tauto
  · have m := h1 hq; simp only [Option.toList, List.mem_toFinset, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at m; tauto
  · simp [wires, Instr.wires] at hq; tauto
  · have m := h2 hq; simp only [List.mem_toFinset, List.mem_cons] at m; tauto
  · have m := h3 hq; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m; tauto
  · simp [wires, Instr.wires, correctionWires] at hq; tauto
  · have m := (eqOdd0Ports_sublist L.y (eqAncillas L) L.r G len.2.2.1).subset (List.mem_toFinset.mp (h4 hq))
    simp only [eqAncillas, List.mem_cons, List.mem_append] at m
    tauto
  · simp [wires, Instr.wires] at hq; tauto
  · have m := h5 hq; simp only [List.mem_toFinset, List.mem_cons] at m; tauto
  · simp [wires, Instr.wires] at hq; tauto
  · simp [wires, Instr.wires] at hq; tauto

theorem jointD_odd_sites (L : Layout) (hw : L.Widths) (J G : Wire) :
    wires (jointD_odd L J G) ⊆ oddJointSites L J G := by
  have len := BalancedCleanup.widths L.toLayout hw
  have h1 := maskedConstant_wires_subset J L.y (oddWord 0)
  have h2 := boundaryToggle_wires G L.y (eqOdd0Anc L) L.r
  have h3 := unshiftHalfOdd_wires_sub L hw
  have h4 := signComplement_wires_subset L.lower L.r
  have h5 := eraseCopy_wires_sub J L.r L.y
  intro q hq
  simp only [jointD_odd, programD_odd, wires_append, Finset.mem_union] at hq
  simp only [oddJointSites, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hq with (hq | ((((((((hq | hq) | hq) | hq) | hq) | hq) | hq) | hq) | hq)) | hq
  · simp [wires, Instr.wires] at hq; tauto
  · simp [wires, Instr.wires] at hq; tauto
  · have m := h1 hq; simp only [List.mem_toFinset, List.mem_cons] at m; tauto
  · simp [wires, Instr.wires] at hq; tauto
  · have m := (eqOdd0Ports_sublist L.y (eqAncillas L) L.r G len.2.2.1).subset (List.mem_toFinset.mp (h2 hq))
    simp only [eqAncillas, List.mem_cons, List.mem_append] at m
    tauto
  · have m := h3 hq; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m; tauto
  · simp [wires, Instr.wires] at hq; tauto
  · have m := h4 hq; simp only [List.mem_toFinset, List.mem_cons] at m; tauto
  · simp [wires, Instr.wires, correctionWires] at hq; tauto
  · have m := h5 hq; simp only [List.mem_toFinset, List.mem_cons, List.mem_append] at m; tauto
  · simp [wires, Instr.wires] at hq; tauto


private theorem xwrap_run (G : Wire) (P : Program) (m : List Bool) (s : State) :
    run ([.X G] ++ P ++ [.X G]) m s = run [.X G] [] (run P m (run [.X G] [] s)) :=
  JointForward1588.xwrap_run G P m s

private theorem run_X (q : Wire) (s : State) :
    run [.X q] [] s = ⟨s.phase, writeBit s.basis q (!s.basis q)⟩ := by
  simp [run]

private theorem masked_notJ_run (J : Wire) (ys : List Wire) (k : Nat)
    (hnd : ys.Nodup) (hJ : J ∉ ys) (hk : k < 2 ^ ys.length) (s : State) (m : List Bool) :
    let out := run ([.X J] ++ maskedConstant J ys k ++ [.X J]) m s
    out.phase = s.phase ∧
    (∀ q, q ∉ ys → out.basis q = s.basis q) ∧
    regValue ys out.basis = regValue ys s.basis ^^^ (if !s.basis J then k else 0) := by
  let a : State := ⟨s.phase, writeBit s.basis J (!s.basis J)⟩
  have ha_eq : run [.X J] [] s = a := run_X J s
  have hm := maskedConstant_correct J ys k hnd hJ hk a m
  let b := run (maskedConstant J ys k) m a
  have hrun : run ([.X J] ++ maskedConstant J ys k ++ [.X J]) m s =
      ⟨b.phase, writeBit b.basis J (!b.basis J)⟩ := by
    rw [xwrap_run, ha_eq, run_X]
  have hY : regValue ys a.basis = regValue ys s.basis :=
    regValue_congr ys _ _ (fun q hq => by simp [a, writeBit, show q ≠ J from fun e => hJ (e ▸ hq)])
  have hYout : regValue ys (writeBit b.basis J (!b.basis J)) = regValue ys b.basis :=
    regValue_congr ys _ _ (fun q hq => by simp [writeBit, show q ≠ J from fun e => hJ (e ▸ hq)])
  dsimp only
  rw [hrun]
  refine ⟨hm.1, ?_, ?_⟩
  · intro q hq
    change writeBit b.basis J (!b.basis J) q = s.basis q
    by_cases hqJ : q = J
    · subst q; rw [writeBit, Function.update_self, hm.2.1 J hJ]; simp [a, writeBit]
    · rw [writeBit, Function.update_of_ne hqJ, hm.2.1 q hq]; simp [a, writeBit, hqJ]
  · rw [hYout, hm.2.2, hY]
    simp [a, writeBit]

private theorem anc_clean_of_work (L : Layout) (hw : L.Widths) (b : BasisState)
    (hclean : ∀ q ∈ work L, b q = false) (hsign : b L.sign = false) :
    ∀ q ∈ eqAncillas L, b q = false := by
  intro q hq
  simp only [eqAncillas, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl) | hc
  · exact hclean _ (by simp [work])
  · exact hclean _ (by simp [work])
  · exact hclean _ (by simp [work])
  · exact hsign
  · exact hclean _ (by simp [work, (cleanCarries_sublist L hw).subset hc])

private theorem cond_eq_odd0 (Jv Bv : Bool) (Z : Fp) :
    (Bv && decide ((if Jv then oddWord Z else 0) = oddWord 0 % 2 ^ 256)) =
      (Jv && Bv && decide (Z = 0)) := by
  rw [Nat.mod_eq_of_lt (oddWord_lt 0)]
  cases Jv <;> cases Bv
  · simp
  · simp [oddWord_zero_ne.symm]
  · simp
  · simp only [if_true, Bool.true_and]
    exact decide_eq_decide.mpr ⟨fun h => oddWord_injective h, fun h => h ▸ rfl⟩

private theorem oddWord_zero_eq_const : oddWord 0 = eqOdd0Const := by
  unfold oddWord eqOdd0Const
  rw [oddRep_zero]
  decide +kernel

private theorem le_of_testBit_imp : ∀ (n a b : Nat), a < 2 ^ n → b < 2 ^ n →
    (∀ i < n, a.testBit i = true → b.testBit i = true) → a ≤ b
  | 0, a, b, ha, hb, _ => by omega
  | n + 1, a, b, ha, hb, h => by
    have hdiv : a / 2 ≤ b / 2 := le_of_testBit_imp n (a / 2) (b / 2)
      (by rw [Nat.pow_succ] at ha; omega) (by rw [Nat.pow_succ] at hb; omega)
      (fun i hi ha' => by
        have := h (i + 1) (by omega)
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        exact this ha')
    have h0 := h 0 (by omega)
    simp only [Nat.testBit_zero] at h0
    have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
    · omega
    · omega
    · exfalso; simp [ha1, hb0] at h0
    · omega

private theorem eq_of_testBit_lt (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ i < n, a.testBit i = b.testBit i) : a = b :=
  Nat.le_antisymm
    (le_of_testBit_imp n a b ha hb (fun i hi h1 => by rw [← h i hi]; exact h1))
    (le_of_testBit_imp n b a hb ha (fun i hi h1 => by rw [h i hi]; exact h1))

private theorem testBit_two_pow_eq : ∀ (k j : Nat), (2 ^ k).testBit j = decide (j = k)
  | 0, 0 => by decide
  | 0, j + 1 => by rw [Nat.testBit_succ]; simp
  | k + 1, 0 => by
    rw [Nat.testBit_zero, Nat.pow_succ]
    simp [show (2 ^ k * 2) % 2 = 0 by omega]
  | k + 1, j + 1 => by
    rw [Nat.testBit_succ, Nat.pow_succ, show (2 ^ k * 2) / 2 = 2 ^ k by omega,
      testBit_two_pow_eq k j]
    simp

private theorem regValue_eqOdd0_testBit (ys : List Wire) (b : BasisState)
    (hlen : ys.length = 256) (j : Nat) (hj : j < 250) :
    (regValue (eqOdd0Wires ys) b).testBit j =
      (regValue ys b).testBit (eqOdd0Indices.getD j 0) := by
  have hj' : j < (eqOdd0Wires ys).length := by rw [eqOdd0Wires_length]; exact hj
  rw [regValue_testBit (eqOdd0Wires ys) b j hj']
  have hj0 : j < eqOdd0Indices.length := by rw [eqOdd0Indices_length]; exact hj
  have hgi : (eqOdd0Wires ys).getD j 0 = ys.getD (eqOdd0Indices.getD j 0) 0 := by
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj0]
    simp [eqOdd0Wires]
  rw [hgi]
  have hlt : eqOdd0Indices.getD j 0 < ys.length := by
    rw [hlen, List.getD_eq_getElem _ _ hj0]
    exact eqOdd0Indices_lt _ (List.getElem_mem hj0)
  exact (regValue_testBit ys b _ hlt).symm

private theorem oddWord_domain_nat (Jv : Bool) (Z : Fp) :
    let v := if Jv then oddWord Z else 0
    v < 2 ^ 255 ∨ (eqOdd0Const ≤ v ∧ v < 2 ^ 256) := by
  cases Jv
  · left; norm_num
  · simp only [if_true]
    have hb := oddRep_bounds Z
    have hc := constants
    unfold OddDomain at hb
    unfold oddWord encodeWord eqOdd0Const
    have hq : q = 57896044618658097711785492504343953926634992332820282019728792003954417335831 := by
      norm_num [q, p]
    by_cases hneg : oddRep Z < 0
    · right; constructor <;> omega
    · left; omega

private theorem cond_eq_odd0_short (Jv Bv : Bool) (Z : Fp) (ys : List Wire) (b : BasisState)
    (hlen : ys.length = 256) (hY : regValue ys b = if Jv then oddWord Z else 0) :
    (Bv && decide (regValue (eqOdd0Wires ys) b = 2 ^ 249 % 2 ^ 250)) =
      (Jv && Bv && decide (Z = 0)) := by
  have hmod249 : (2 ^ 249 : Nat) % 2 ^ 250 = 2 ^ 249 := Nat.mod_eq_of_lt (by norm_num)
  rw [hmod249]
  have hiff : regValue (eqOdd0Wires ys) b = 2 ^ 249 ↔ regValue ys b = oddWord 0 := by
    constructor
    · intro hu
      have hlast : eqOdd0Indices.getD 249 0 = 255 := by decide +kernel
      have h255 : (regValue ys b).testBit 255 = true := by
        rw [← hlast, ← regValue_eqOdd0_testBit ys b hlen 249 (by decide), hu, testBit_two_pow_eq]
        decide
      have hge255 : 2 ^ 255 ≤ regValue ys b := Nat.ge_two_pow_of_testBit h255
      have hdom := oddWord_domain_nat Jv Z
      dsimp only at hdom
      rw [← hY] at hdom
      have hbounds : eqOdd0Const ≤ regValue ys b ∧ regValue ys b < 2 ^ 256 := by
        rcases hdom with hlt | hok
        · omega
        · exact hok
      have hcov : (List.range 256).all (fun i =>
          eqOdd0Const.testBit i || (eqOdd0Indices.take 249).contains i) = true := by
        decide +kernel
      have hle : regValue ys b ≤ eqOdd0Const := by
        apply le_of_testBit_imp 256 (regValue ys b) eqOdd0Const hbounds.2 (by norm_num [eqOdd0Const])
        intro i hi hvi
        cases hci : eqOdd0Const.testBit i
        · exfalso
          have hm := List.all_eq_true.mp hcov i (List.mem_range.mpr hi)
          simp only [hci, Bool.false_or] at hm
          have hmem : i ∈ eqOdd0Indices.take 249 := List.contains_iff_mem.mp hm
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
          have hj249 : j < 249 := by
            have : (eqOdd0Indices.take 249).length = 249 := by simp [List.length_take, eqOdd0Indices_length]
            omega
          have hgetD : eqOdd0Indices.getD j 0 = i := by
            have hj0 : j < eqOdd0Indices.length := by rw [eqOdd0Indices_length]; omega
            rw [List.getD_eq_getElem _ _ hj0]
            simpa [List.getElem_take] using hget
          have hzero : (regValue ys b).testBit i = false := by
            rw [← hgetD, ← regValue_eqOdd0_testBit ys b hlen j (by omega), hu, testBit_two_pow_eq]
            simp [show j ≠ 249 by omega]
          rw [hzero] at hvi
          exact Bool.false_ne_true hvi
        · rfl
      rw [oddWord_zero_eq_const]
      omega
    · intro hv
      have hu_lt : regValue (eqOdd0Wires ys) b < 2 ^ 250 := by
        have := regValue_lt (eqOdd0Wires ys) b
        rwa [eqOdd0Wires_length] at this
      have hmatch : (List.range 250).all (fun j =>
          eqOdd0Const.testBit (eqOdd0Indices.getD j 0) == decide (j = 249)) = true := by
        decide +kernel
      apply eq_of_testBit_lt 250 (regValue (eqOdd0Wires ys) b) (2 ^ 249) hu_lt (by norm_num)
      intro j hj
      rw [regValue_eqOdd0_testBit ys b hlen j hj, hv, oddWord_zero_eq_const, testBit_two_pow_eq]
      exact beq_iff_eq.mp (List.all_eq_true.mp hmatch j (List.mem_range.mpr hj))
  have hdec : decide (regValue (eqOdd0Wires ys) b = 2 ^ 249) = decide (regValue ys b = oddWord 0 % 2 ^ 256) := by
    rw [Nat.mod_eq_of_lt (oddWord_lt 0)]
    exact decide_eq_decide.mpr hiff
  rw [hdec, hY]
  exact cond_eq_odd0 Jv Bv Z

-- Replacement for `boundaryNoAlias` in OddField (frozen wave3 source). Statement byte-identical.
-- Change: .all (fun x => decide (x ∉/∈ L)) checks proved by simp only [decide_not, ← StairLoan.testBit_maskOf]; decide +kernel (and .contains via local cm), i.e. mask membership instead of List.Mem decides.
private theorem boundaryNoAlias (J : Bool) (Z : Fp) (ys : List Wire) (b : BasisState)
    (hl : ys.length=256) (word : regValue ys b = if J then oddWord Z else 0) :
    regValue (eqOdd0Wires ys) b ≠ 2^249-1 := by
  have cm : ∀ (l : List Nat) (q : Nat), l.contains q = (StairLoan.maskOf l).testBit q := fun l q => by
    rw [StairLoan.testBit_maskOf]; exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans decide_eq_true_iff.symm)
  intro bad
  have cover : (List.range 256).all (fun i =>
      !(q.toNat.testBit i) || (eqOdd0Indices.take 249).contains i) = true := by simp only [cm]; decide +kernel
  have ones : ∀ j : Fin 249, ((2^249-1 : Nat).testBit j.val) = true := by decide +kernel
  have lower : q.toNat ≤ regValue ys b := by
    apply le_of_testBit_imp 256 _ _ (by decide) (hl ▸ regValue_lt ys b)
    intro i hi hiq
    have hh := List.all_eq_true.mp cover i (List.mem_range.mpr hi)
    simp only [hiq,Bool.not_true,Bool.false_or] at hh
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp (List.contains_iff_mem.mp hh)
    have hj' : j<249 := by have := List.length_take_le 249 eqOdd0Indices; omega
    have ei : eqOdd0Indices.getD j 0 = i := by
      rw [List.getD_eq_getElem _ _ (by rw [eqOdd0Indices_length]; omega)]
      simpa [List.getElem_take] using e
    rw [← ei, ← regValue_eqOdd0_testBit ys b hl j (by omega),bad]
    exact ones ⟨j,hj'⟩
  have last : eqOdd0Indices.getD 249 0 = 255 := by decide +kernel
  have high := regValue_eqOdd0_testBit ys b hl 249 (by decide)
  rw [bad,last] at high
  have nohigh : (regValue ys b).testBit 255 = false := high.symm.trans (by decide)
  have bound := regValue_lt ys b
  rw [hl] at bound
  rw [Nat.testBit_eq_decide_div_mod_eq] at nohigh
  have small : regValue ys b < 2^255 := by simp only [decide_eq_false_iff_not] at nohigh; omega
  have bounds := oddRep_bounds Z
  unfold OddDomain at bounds
  have radius := constants
  cases J <;> simp only [Bool.false_eq_true,if_false,if_true] at word
  · omega
  · unfold oddWord encodeWord at word
    omega

private theorem boundaryToggle_correct (acc : Wire) (ys anc rs : List Wire)
    (ha : anc.length=250) (hn : (acc :: (eqOdd0Wires ys ++ anc ++ rs)).Nodup)
    (s : State) (m : List Bool) (clean : ∀ w ∈ anc, s.basis w = false)
    (noAlias : regValue (eqOdd0Wires ys) s.basis ≠ 2^249-1) :
    let out := run (boundaryToggle acc ys anc rs) m s
    out.phase = s.phase ∧ (∀ w, w ∉ rs → out.basis w = s.basis w) ∧
    regValue rs out.basis =
      if s.basis acc && decide (regValue (eqOdd0Wires ys) s.basis = 2^249 % 2^(eqOdd0Wires ys).length)
      then 2^rs.length-1-regValue rs s.basis else regValue rs s.basis := by
  let xs := boundaryLows ys
  let p := ys.getD 255 0
  let F := signComplement p xs
  let E := eqToggle acc xs (anc.take 249) rs (2^249-1)
  have hl : xs.length=249 := boundaryLength _
  have nd := List.nodup_cons.mp hn
  have pair := List.nodup_append'.mp nd.2
  have pair' := List.nodup_append'.mp pair.1
  have np : (xs ++ [p]).Nodup := boundarySplit ys ▸ pair'.1
  have sn := List.nodup_append'.mp np
  have px : p ∉ xs := fun h => List.disjoint_left.mp sn.2.2 h (by simp)
  have inOld (w : Wire) (h : w ∈ xs) : w ∈ eqOdd0Wires ys :=
    boundarySplit ys ▸ List.mem_append_left [p] h
  have po : p ∈ eqOdd0Wires ys := boundarySplit ys ▸ List.mem_append_right _ List.mem_cons_self
  have pr : p ∉ rs := fun h => List.disjoint_left.mp pair.2.2 (List.mem_append_left _ po) h
  have xr (w : Wire) (hw : w ∈ xs) : w ∉ rs :=
    fun h => List.disjoint_left.mp pair.2.2 (List.mem_append_left _ (inOld w hw)) h
  have ax : acc ∉ xs := fun h => nd.1 (List.mem_append_left _ (List.mem_append_left _ (inOld _ h)))
  let u := run F [] s
  let v := run E m u
  let t := run F (m.drop (measurementCount E)) v
  have fm : measurementCount F = 0 := (signComplement_counts _ _).2
  have ht : run (boundaryToggle acc ys anc rs) m s = t := by
    unfold boundaryToggle
    change run ((F ++ E) ++ F) m s = _
    simp only [run_append,measurementCount_append,fm,Nat.zero_add,run_take,List.take_zero,List.drop_zero]
    rfl
  have ub (w : Wire) : u.basis w = if w ∈ xs then s.basis w ^^ s.basis p else s.basis w :=
    ECDSAAdd.Frontier.GuardCompression.complement_bit p xs sn.1 px s [] w
  have uf := signComplement_correct p xs sn.1 px s []
  have vr := eqToggle_correct acc xs (anc.take 249) rs (2^249-1) (by simp [hl,ha])
    (hn.sublist (boundarySub acc ys anc rs)) u m (by
      intro w hw
      have mem := List.mem_of_mem_take hw
      have ne : w ∉ xs := fun h => List.disjoint_left.mp pair'.2.2 (inOld _ h) mem
      simpa [ub,ne] using clean w mem)
  have vp : v.basis p = s.basis p := (vr.2.1 _ pr).trans (by simp [ub,px])
  have tf := signComplement_correct p xs sn.1 px v (m.drop (measurementCount E))
  have tb (w : Wire) : t.basis w = if w ∈ xs then v.basis w ^^ v.basis p else v.basis w :=
    ECDSAAdd.Frontier.GuardCompression.complement_bit p xs sn.1 px v (m.drop (measurementCount E)) w
  have regU : regValue rs u.basis = regValue rs s.basis :=
    regValue_congr _ _ _ (fun w hw => by simp [ub,show w ∉ xs from fun h => xr _ h hw])
  have regT : regValue rs t.basis = regValue rs v.basis :=
    regValue_congr _ _ _ (fun w hw => by simp [tb,show w ∉ xs from fun h => xr _ h hw])
  have packed : regValue (eqOdd0Wires ys) s.basis = regValue xs s.basis +
      2^249 * (s.basis p).toNat := by
    rw [boundarySplit,regValue_append, boundaryLength]
    change regValue xs s.basis + 2^249 * regValue [p] s.basis = _
    cases h : s.basis p <;> simp [regValue,h]
  have lt := regValue_lt xs s.basis
  rw [hl] at lt
  have foldval : regValue xs u.basis = if s.basis p then 2^249-1-regValue xs s.basis else regValue xs s.basis := by
    simpa only [hl] using uf.2.2
  have test : (regValue xs u.basis = (2^249-1)%2^xs.length) ↔
      (regValue (eqOdd0Wires ys) s.basis = 2^249%2^(eqOdd0Wires ys).length) := by
    rw [foldval,hl,eqOdd0Wires_length]
    cases h : s.basis p <;> simp only [h,Bool.false_eq_true,if_false,if_true,Bool.toNat_false,
      Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at packed ⊢ <;> omega
  dsimp only
  rw [ht]
  refine ⟨tf.1.trans (vr.1.trans uf.1), ?_, ?_⟩
  · intro w hw
    have same : v.basis w = u.basis w := vr.2.1 w hw
    by_cases hx : w ∈ xs <;> simp [tb,hx,vp,same,ub]
  · rw [regT, vr.2.2, regU, show u.basis acc = s.basis acc by simp [ub,ax],decide_eq_decide.mpr test]

theorem programGD_odd_frame (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (J B : Wire) (hJ : J ∉ L.wires) (hB : B ∉ L.wires) (hJB : [J, B].Nodup)
    (Jv Bv : Bool) (Z : Fp) (s : State) (m : List Bool)
    (hR : regValue L.r s.basis = oddWord Z) (hY : regValue L.y s.basis = 0)
    (hclean : ∀ q ∈ work L, s.basis q = false) (hsign : s.basis L.sign = false)
    (hj : s.basis J = Jv) (hb : s.basis B = Bv) :
    let out := run (programGD_odd L J B) m s
    out.phase = s.phase ∧
    regValue L.r out.basis = oddWord ((if Jv && Bv then -Z else Z) / 2) ∧
    regValue L.y out.basis = oddWord (if Jv then Z else 0) ∧
    (∀ q, q ∉ L.r → q ∉ L.y → out.basis q = s.basis q) := by
  have len := BalancedCleanup.widths L.toLayout hw
  have hc := constants
  have d := layout_eq_nodup L hw hn J B hJ hB hJB
  have hndRY : (L.r ++ L.y).Nodup := (List.nodup_cons.mp d.copyND).2
  have hdisRY : L.r.Disjoint L.y := (List.nodup_append'.mp hndRY).2.2
  have hndR := r_nodup L hn
  have hndY := y_nodup L hn
  have hspec := odd_half_spec (Jv && Bv) Z
  let w : Int := if Jv && Bv then -oddRep Z - 1 else oddRep Z
  -- Step 1: copyRegister (some J) L.r L.y
  let st1 := run (copyRegister (some J) L.r L.y) [] s
  have hc1 := copyRegister_correct (some J) L.r L.y (len.2.1.trans len.2.2.1.symm) hndRY
    (fun c hc => by have := Option.mem_some_iff.mp hc; subst this; exact d.jy) s []
  have hs1_out (q : Wire) (hq : q ∉ L.y) : st1.basis q = s.basis q := hc1.2.1 q hq
  have hs1_R : regValue L.r st1.basis = oddWord Z :=
    (regValue_congr L.r _ _ (fun q hq => hs1_out q (List.disjoint_left.mp hdisRY hq))).trans hR
  have hs1_Y : regValue L.y st1.basis = if Jv then oddWord Z else 0 := by
    rw [hc1.2.2, hY, Nat.zero_xor, copyValue, hj, hR]
  -- Step 2: [.CCX J B L.lower]
  let s2 := run [.CCX J B L.lower] [] st1
  have hs2_out (q : Wire) (hq : q ≠ L.lower) : s2.basis q = st1.basis q := by
    simp [s2, run, writeBit, hq]
  have hs2_low : s2.basis L.lower = (Jv && Bv) := by
    have hlo0 : st1.basis L.lower = false := (hs1_out L.lower d.ly).trans (hclean _ (by simp [work]))
    simp [s2, run, writeBit, hs1_out J d.jy, hs1_out B d.by_, hj, hb, hlo0]
  have hs2_R : regValue L.r s2.basis = oddWord Z :=
    (regValue_congr L.r _ _ (fun q hq => hs2_out q (fun e => d.lr (e ▸ hq)))).trans hs1_R
  -- Step 3: signComplement L.lower L.r
  let s3 := run (signComplement L.lower L.r) [] s2
  have hc3 := signComplement_correct L.lower L.r hndR d.lr s2 []
  have hs3_out (q : Wire) (hq : q ∉ L.r) : s3.basis q = s2.basis q := hc3.2.1 q hq
  have hs3_R : regValue L.r s3.basis = encodeWord 256 w := by
    rw [hc3.2.2, len.2.1, hs2_low, hs2_R]
    have hbd := oddRep_bounds Z; unfold OddDomain at hbd
    cases hU : Jv && Bv
    · simp [w, hU, oddWord]
    · simp only [w, hU, if_true, oddWord]
      exact encodeWord_complement (oddRep Z) (by omega) (by omega)
  -- Step 4: shiftHalfOdd L
  have hparNeLow : L.parity ≠ L.lower := by
    have nd := scalarND L hn
    have ct := List.nodup_iff_count.mp nd L.parity
    intro e; rw [e] at ct; simp [List.count_cons] at ct; omega
  have hparNotR : L.parity ∉ L.r := fun h => flagAway L hn L.parity (by simp) (by simp [h])
  have hparNotY : L.parity ∉ L.y := fun h => flagAway L hn L.parity (by simp) (by simp [h])
  have hs3_par : s3.basis L.parity = false :=
    (hs3_out L.parity hparNotR).trans ((hs2_out L.parity hparNeLow).trans
      ((hs1_out L.parity hparNotY).trans (hclean _ (by simp [work]))))
  have hs3_clean : ∀ c ∈ cleanCarries L, s3.basis c = false := by
    intro c hc'
    have cm := (cleanCarries_sublist L hw).subset hc'
    have cNotR : c ∉ L.r := carry_not_r L hn c cm
    have cNotY : c ∉ L.y := fun h => y_not_carry L hn c h cm
    have cNeLow : c ≠ L.lower := fun e => flagAway L hn L.lower (by simp) (by rw [← e]; simp [cm])
    exact (hs3_out c cNotR).trans ((hs2_out c cNeLow).trans ((hs1_out c cNotY).trans
      (hclean c (by simp [work, cm]))))
  let m4 := m.take (measurementCount (shiftHalfOdd L))
  let s4 := run (shiftHalfOdd L) m4 s3
  have hc4 := shiftHalfOdd_correct L hw hn w hspec.1 s3 m4 hs3_R hs3_par hs3_clean
  have hs4_out (q : Wire) (hq : q ∉ L.r) : s4.basis q = s3.basis q := hc4.2.1 q hq
  -- Step 5: [.measureX L.lower [] [.CZ J B]]
  let m5 := (m.drop (measurementCount (shiftHalfOdd L))).take 1
  let s5 := run [.measureX L.lower [] [.CZ J B]] m5 s4
  have hs4_J : s4.basis J = Jv :=
    (hs4_out J d.jr).trans ((hs3_out J d.jr).trans ((hs2_out J d.jl).trans ((hs1_out J d.jy).trans hj)))
  have hs4_B : s4.basis B = Bv :=
    (hs4_out B d.br).trans ((hs3_out B d.br).trans ((hs2_out B d.bl).trans ((hs1_out B d.by_).trans hb)))
  have hs4_low : s4.basis L.lower = (s4.basis J && s4.basis B) := by
    rw [hs4_J, hs4_B]
    exact (hs4_out L.lower d.lr).trans ((hs3_out L.lower d.lr).trans hs2_low)
  have hs5_eq : s5 = ⟨s4.phase, writeBit s4.basis L.lower false⟩ :=
    eraseAnd_single J B L.lower d.jl d.bl s4 m5 hs4_low
  have hs5_out (q : Wire) (hqR : q ∉ L.r) (hqY : q ∉ L.y) : s5.basis q = s.basis q := by
    rw [hs5_eq]
    change writeBit s4.basis L.lower false q = s.basis q
    by_cases hql : q = L.lower
    · subst q; rw [writeBit, Function.update_self, hclean _ (by simp [work])]
    · rw [writeBit, Function.update_of_ne hql]
      exact (hs4_out q hqR).trans ((hs3_out q hqR).trans ((hs2_out q hql).trans (hs1_out q hqY)))
  have hs5_R : regValue L.r s5.basis = encodeWord 256 (oddHalfSigned w) := by
    rw [hs5_eq]
    exact (regValue_congr L.r _ s4.basis (fun q hq => by
      simp [writeBit, show q ≠ L.lower from fun e => d.lr (e ▸ hq)])).trans hc4.2.2
  have hs5_Y : regValue L.y s5.basis = if Jv then oddWord Z else 0 := by
    rw [hs5_eq]
    exact (regValue_congr L.y _ st1.basis (fun q hq => by
      have qNotR : q ∉ L.r := fun h => List.disjoint_left.mp hdisRY h hq
      have qNeL : q ≠ L.lower := fun e => d.ly (e ▸ hq)
      simp only [writeBit, Function.update_of_ne qNeL]
      exact (hs4_out q qNotR).trans ((hs3_out q qNotR).trans (hs2_out q qNeL)))).trans hs1_Y
  have hs5_anc : ∀ q ∈ eqAncillas L, s5.basis q = false := by
    apply anc_clean_of_work L hw s5.basis
    · intro q hq
      have off := work_no_data L hn q hq
      exact (hs5_out q off.1 off.2).trans (hclean q hq)
    · have sf := flagAway L hn L.sign (by simp)
      exact (hs5_out L.sign (fun h => sf (by simp [h])) (fun h => sf (by simp [h]))).trans hsign
  -- Step 6: boundaryToggle B L.y (eqOdd0Anc L) L.r
  let m6 := (m.drop (measurementCount (shiftHalfOdd L))).drop 1
  let s6 := run (boundaryToggle B L.y (eqOdd0Anc L) L.r) m6 s5
  have hs5_anc_short : ∀ q ∈ eqOdd0Anc L, s5.basis q = false :=
    fun q hq => hs5_anc q ((List.take_sublist 250 (eqAncillas L)).subset hq)
  have hc6 := boundaryToggle_correct B L.y (eqOdd0Anc L) L.r
    (eqOdd0Anc_length L hw)
    (eqOdd0_nodup L hw B d.eqND) s5 m6 hs5_anc_short
    (boundaryNoAlias Jv Z L.y s5.basis len.2.2.1 hs5_Y)
  have hs6_R : regValue L.r s6.basis = oddWord ((if Jv && Bv then -Z else Z) / 2) := by
    have h6 := hc6.2.2
    rw [hs5_out B d.br d.by_, hb, eqOdd0Wires_length, len.2.1, hs5_R,
      cond_eq_odd0_short Jv Bv Z L.y s5.basis len.2.2.1 hs5_Y] at h6
    exact h6.trans hspec.2
  have hs6_Y : regValue L.y s6.basis = if Jv then oddWord Z else 0 :=
    (regValue_congr L.y _ s5.basis (fun q hq =>
      hc6.2.1 q (fun h => List.disjoint_left.mp hdisRY h hq))).trans hs5_Y
  -- Step 7: [.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]
  have hc7 := masked_notJ_run J L.y (oddWord 0) hndY d.jy (by rw [len.2.2.1]; exact oddWord_lt 0) s6 []
  -- Combine all runs
  have hm1 : measurementCount (copyRegister (some J) L.r L.y) = 0 :=
    (copyRegister_counts (some J) L.r L.y (len.2.1.trans len.2.2.1.symm)).2
  have hm2 : measurementCount [.CCX J B L.lower] = 0 := rfl
  have hm3 : measurementCount (signComplement L.lower L.r) = 0 := (signComplement_counts L.lower L.r).2
  have hm5 : measurementCount [.measureX L.lower [] [.CZ J B]] = 1 := rfl
  have hm7 : measurementCount ([.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]) = 0 := by
    simp [measurementCount_append, (maskedConstant_counts J L.y (oddWord 0)).2, measurementCount]
  have hrun : run (programGD_odd L J B) m s =
      run ([.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]) [] s6 := by
    have hzero (P : Program) (hp : measurementCount P = 0) (r : List Bool) (t : State) :
        run P r t = run P [] t := by rw [← run_take P r t, hp, List.take_zero]
    have hshape : programGD_odd L J B =
        (((copyRegister (some J) L.r L.y ++ [.CCX J B L.lower]) ++ signComplement L.lower L.r) ++
          shiftHalfOdd L) ++ ([.measureX L.lower [] [.CZ J B]] ++
            (boundaryToggle B L.y (eqOdd0Anc L) L.r ++
              ([.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]))) := by
      simp only [programGD_odd, List.append_assoc]
    rw [hshape, run_append]
    simp only [measurementCount_append, hm1, hm2, hm3, Nat.zero_add]
    have hpre : run (((copyRegister (some J) L.r L.y ++ [.CCX J B L.lower]) ++ signComplement L.lower L.r) ++
        shiftHalfOdd L) m4 s = s4 := by
      simp only [run_append, measurementCount_append, hm1, hm2, hm3, Nat.zero_add,
        List.take_zero, List.drop_zero]
      rfl
    rw [hpre, run_append, hm5, run_append, hzero _ hm7, run_take]
  have hs2_ph : s2.phase = st1.phase := by simp [s2, run]
  dsimp only
  rw [hrun]
  refine ⟨hc7.1.trans (hc6.1.trans ((congrArg State.phase hs5_eq).trans
    (hc4.1.trans (hc3.1.trans (hs2_ph.trans hc1.1))))), ?_, ?_, ?_⟩
  · exact (regValue_congr L.r _ s6.basis (fun q hq =>
      hc7.2.1 q (List.disjoint_left.mp hdisRY hq))).trans hs6_R
  · rw [hc7.2.2, hs6_Y, hc6.2.1 J d.jr, hs5_out J d.jr d.jy, hj]
    cases Jv <;> simp
  · intro q hqR hqY
    exact (hc7.2.1 q hqY).trans ((hc6.2.1 q hqR).trans (hs5_out q hqR hqY))

theorem programD_odd_frame (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (J B : Wire) (hJ : J ∉ L.wires) (hB : B ∉ L.wires) (hJB : [J, B].Nodup)
    (Jv Bv : Bool) (Z : Fp) (s : State) (m : List Bool)
    (hR : regValue L.r s.basis = oddWord ((if Jv && Bv then -Z else Z) / 2))
    (hY : regValue L.y s.basis = oddWord (if Jv then Z else 0))
    (hclean : ∀ q ∈ work L, s.basis q = false) (hsign : s.basis L.sign = false)
    (hj : s.basis J = Jv) (hb : s.basis B = Bv) :
    let out := run (programD_odd L J B) m s
    out.phase = s.phase ∧
    regValue L.r out.basis = oddWord Z ∧
    regValue L.y out.basis = 0 ∧
    (∀ q, q ∉ L.r → q ∉ L.y → out.basis q = s.basis q) := by
  have len := BalancedCleanup.widths L.toLayout hw
  have hc := constants
  have d := layout_eq_nodup L hw hn J B hJ hB hJB
  have hndRY : (L.r ++ L.y).Nodup := (List.nodup_cons.mp d.copyND).2
  have hdisRY : L.r.Disjoint L.y := (List.nodup_append'.mp hndRY).2.2
  have hndR := r_nodup L hn
  have hndY := y_nodup L hn
  have hspec := odd_half_spec (Jv && Bv) Z
  let w : Int := if Jv && Bv then -oddRep Z - 1 else oddRep Z
  -- Step 1: [.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]
  let st1 := run ([.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]) [] s
  have hc1 := masked_notJ_run J L.y (oddWord 0) hndY d.jy (by rw [len.2.2.1]; exact oddWord_lt 0) s []
  have hs1_out (q : Wire) (hq : q ∉ L.y) : st1.basis q = s.basis q := hc1.2.1 q hq
  have hs1_R : regValue L.r st1.basis = oddWord ((if Jv && Bv then -Z else Z) / 2) :=
    (regValue_congr L.r _ _ (fun q hq => hs1_out q (List.disjoint_left.mp hdisRY hq))).trans hR
  have hs1_Y : regValue L.y st1.basis = if Jv then oddWord Z else 0 := by
    rw [hc1.2.2, hY, hj]
    cases Jv <;> simp
  have hs1_anc : ∀ q ∈ eqAncillas L, st1.basis q = false := by
    apply anc_clean_of_work L hw st1.basis
    · intro q hq
      have off := work_no_data L hn q hq
      exact (hs1_out q off.2).trans (hclean q hq)
    · have sf := flagAway L hn L.sign (by simp)
      exact (hs1_out L.sign (fun h => sf (by simp [h]))).trans hsign
  -- Step 2: boundaryToggle B L.y (eqOdd0Anc L) L.r
  let m2 := m.take (measurementCount (boundaryToggle B L.y (eqOdd0Anc L) L.r))
  let s2 := run (boundaryToggle B L.y (eqOdd0Anc L) L.r) m2 st1
  have hs1_anc_short : ∀ q ∈ eqOdd0Anc L, st1.basis q = false :=
    fun q hq => hs1_anc q ((List.take_sublist 250 (eqAncillas L)).subset hq)
  have hc2 := boundaryToggle_correct B L.y (eqOdd0Anc L) L.r
    (eqOdd0Anc_length L hw)
    (eqOdd0_nodup L hw B d.eqND) st1 m2 hs1_anc_short
    (boundaryNoAlias Jv Z L.y st1.basis len.2.2.1 hs1_Y)
  have hs2_R : regValue L.r s2.basis = encodeWord 256 (oddHalfSigned w) := by
    have h2 := hc2.2.2
    rw [hs1_out B d.by_, hb, eqOdd0Wires_length, len.2.1, hs1_R,
      cond_eq_odd0_short Jv Bv Z L.y st1.basis len.2.2.1 hs1_Y] at h2
    rw [h2, ← hspec.2]
    change (if (Jv && Bv && decide (Z = 0)) = true then
      2 ^ 256 - 1 - (if (Jv && Bv && decide (Z = 0)) = true then
        2 ^ 256 - 1 - encodeWord 256 (oddHalfSigned w) else encodeWord 256 (oddHalfSigned w))
      else (if (Jv && Bv && decide (Z = 0)) = true then
        2 ^ 256 - 1 - encodeWord 256 (oddHalfSigned w) else encodeWord 256 (oddHalfSigned w))) =
      encodeWord 256 (oddHalfSigned w)
    have hlt : encodeWord 256 (oddHalfSigned w) < 2 ^ 256 := by unfold encodeWord; omega
    cases hfl : Jv && Bv && decide (Z = 0)
    · simp only [Bool.false_eq_true, if_false]
    · simp only [if_true]; omega
  -- Step 3: unshiftHalfOdd L
  have hparNotR : L.parity ∉ L.r := fun h => flagAway L hn L.parity (by simp) (by simp [h])
  have hparNotY : L.parity ∉ L.y := fun h => flagAway L hn L.parity (by simp) (by simp [h])
  have hs2_par : s2.basis L.parity = false :=
    (hc2.2.1 L.parity hparNotR).trans ((hs1_out L.parity hparNotY).trans (hclean _ (by simp [work])))
  have hs2_clean : ∀ c ∈ cleanCarries L, s2.basis c = false := by
    intro c hc'
    have cm := (cleanCarries_sublist L hw).subset hc'
    exact (hc2.2.1 c (carry_not_r L hn c cm)).trans
      ((hs1_out c (fun h => y_not_carry L hn c h cm)).trans (hclean c (by simp [work, cm])))
  let mRest := m.drop (measurementCount (boundaryToggle B L.y (eqOdd0Anc L) L.r))
  let m3 := mRest.take (measurementCount (unshiftHalfOdd L))
  let s3 := run (unshiftHalfOdd L) m3 s2
  have hc3 := unshiftHalfOdd_correct L hw hn w hspec.1 s2 m3 hs2_R hs2_par hs2_clean
  -- Step 4: [.CCX J B L.lower]
  let s4 := run [.CCX J B L.lower] [] s3
  have hs3_out (q : Wire) (hqR : q ∉ L.r) (hqY : q ∉ L.y) : s3.basis q = s.basis q :=
    (hc3.2.1 q hqR).trans ((hc2.2.1 q hqR).trans (hs1_out q hqY))
  have hs4_out (q : Wire) (hq : q ≠ L.lower) : s4.basis q = s3.basis q := by
    simp [s4, run, writeBit, hq]
  have hs4_low : s4.basis L.lower = (Jv && Bv) := by
    have hlo0 : s3.basis L.lower = false :=
      (hs3_out L.lower d.lr d.ly).trans (hclean _ (by simp [work]))
    simp [s4, run, writeBit, hs3_out J d.jr d.jy, hs3_out B d.br d.by_, hj, hb, hlo0]
  have hs4_R : regValue L.r s4.basis = encodeWord 256 w :=
    (regValue_congr L.r _ _ (fun q hq => hs4_out q (fun e => d.lr (e ▸ hq)))).trans hc3.2.2
  -- Step 5: signComplement L.lower L.r
  let s5 := run (signComplement L.lower L.r) [] s4
  have hc5 := signComplement_correct L.lower L.r hndR d.lr s4 []
  have hs5_R : regValue L.r s5.basis = oddWord Z := by
    rw [hc5.2.2, len.2.1, hs4_low, hs4_R]
    have hbd := oddRep_bounds Z; unfold OddDomain at hbd
    cases hU : Jv && Bv
    · simp [w, hU, oddWord]
    · simp only [w, hU, if_true, oddWord]
      have h := encodeWord_complement (-oddRep Z - 1) (by omega) (by omega)
      have heq : -(-oddRep Z - 1) - 1 = oddRep Z := by omega
      rw [heq] at h
      exact h
  -- Step 6: [.measureX L.lower [] [.CZ J B]]
  let m6 := (mRest.drop (measurementCount (unshiftHalfOdd L))).take 1
  let s6 := run [.measureX L.lower [] [.CZ J B]] m6 s5
  have hs5_J : s5.basis J = Jv := (hc5.2.1 J d.jr).trans ((hs4_out J d.jl).trans ((hs3_out J d.jr d.jy).trans hj))
  have hs5_B : s5.basis B = Bv := (hc5.2.1 B d.br).trans ((hs4_out B d.bl).trans ((hs3_out B d.br d.by_).trans hb))
  have hs5_low : s5.basis L.lower = (s5.basis J && s5.basis B) := by
    rw [hs5_J, hs5_B]; exact (hc5.2.1 L.lower d.lr).trans hs4_low
  have hs6_eq : s6 = ⟨s5.phase, writeBit s5.basis L.lower false⟩ :=
    eraseAnd_single J B L.lower d.jl d.bl s5 m6 hs5_low
  have hs6_out (q : Wire) (hqR : q ∉ L.r) (hqY : q ∉ L.y) : s6.basis q = s.basis q := by
    rw [hs6_eq]
    change writeBit s5.basis L.lower false q = s.basis q
    by_cases hql : q = L.lower
    · subst q; rw [writeBit, Function.update_self, hclean _ (by simp [work])]
    · rw [writeBit, Function.update_of_ne hql]
      exact (hc5.2.1 q hqR).trans ((hs4_out q hql).trans (hs3_out q hqR hqY))
  have hs6_R : regValue L.r s6.basis = oddWord Z := by
    rw [hs6_eq]
    exact (regValue_congr L.r _ s5.basis (fun q hq => by
      simp [writeBit, show q ≠ L.lower from fun e => d.lr (e ▸ hq)])).trans hs5_R
  have hs6_Y : regValue L.y s6.basis = if s6.basis J then regValue L.r s6.basis else 0 := by
    rw [hs6_out J d.jr d.jy, hj, hs6_R, hs6_eq]
    exact (regValue_congr L.y _ st1.basis (fun q hq => by
      have qNotR : q ∉ L.r := fun h => List.disjoint_left.mp hdisRY h hq
      have qNeL : q ≠ L.lower := fun e => d.ly (e ▸ hq)
      simp only [writeBit, Function.update_of_ne qNeL]
      exact (hc5.2.1 q qNotR).trans ((hs4_out q qNeL).trans ((hc3.2.1 q qNotR).trans (hc2.2.1 q qNotR))))).trans hs1_Y
  -- Step 7: eraseCopy J L.r L.y
  let m7 := (mRest.drop (measurementCount (unshiftHalfOdd L))).drop 1
  have hc7 := eraseCopy_correct J L.r L.y (len.2.1.trans len.2.2.1.symm) d.copyND s6 m7 hs6_Y
  -- Combine all runs
  have hm1 : measurementCount ([.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]) = 0 := by
    simp [measurementCount_append, (maskedConstant_counts J L.y (oddWord 0)).2, measurementCount]
  have hm4 : measurementCount [.CCX J B L.lower] = 0 := rfl
  have hm5 : measurementCount (signComplement L.lower L.r) = 0 := (signComplement_counts L.lower L.r).2
  have hm6 : measurementCount [.measureX L.lower [] [.CZ J B]] = 1 := rfl
  have hrun : run (programD_odd L J B) m s = run (eraseCopy J L.r L.y) m7 s6 := by
    have hshape : programD_odd L J B =
        (([.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]) ++
          boundaryToggle B L.y (eqOdd0Anc L) L.r) ++
        ((unshiftHalfOdd L ++ [.CCX J B L.lower] ++ signComplement L.lower L.r) ++
          ([.measureX L.lower [] [.CZ J B]] ++ eraseCopy J L.r L.y)) := by
      simp only [programD_odd, List.append_assoc]
    rw [hshape, run_append, measurementCount_append, hm1, Nat.zero_add]
    have hpre1 : run (([.X J] ++ maskedConstant J L.y (oddWord 0) ++ [.X J]) ++
        boundaryToggle B L.y (eqOdd0Anc L) L.r) m2 s = s2 := by
      rw [run_append, hm1, List.take_zero, List.drop_zero]
    rw [hpre1, run_append]
    simp only [measurementCount_append, hm4, hm5, Nat.add_zero]
    have hpre2 : run (unshiftHalfOdd L ++ [.CCX J B L.lower] ++ signComplement L.lower L.r) m3 s2 = s5 := by
      have hz (P : Program) (hp : measurementCount P = 0) (r : List Bool) (t : State) :
          run P r t = run P [] t := by rw [← run_take P r t, hp, List.take_zero]
      rw [run_append, run_append, hz _ hm5, hz _ hm4, measurementCount_append, hm4, Nat.add_zero,
        run_take]
      have hm3t : m3.take (measurementCount (unshiftHalfOdd L)) = m3 := by
        simp only [m3, List.take_take, Nat.min_self]
      rw [hm3t]
    rw [hpre2, run_append, hm6]
  have hs4_ph : s4.phase = s3.phase := by simp [s4, run]
  dsimp only
  rw [hrun]
  refine ⟨hc7.1.trans ((congrArg State.phase hs6_eq).trans (hc5.1.trans (hs4_ph.trans (hc3.1.trans (hc2.1.trans hc1.1))))),
    ?_, hc7.2.2, ?_⟩
  · exact (regValue_congr L.r _ s6.basis (fun q hq =>
      hc7.2.1 q (List.disjoint_left.mp hdisRY hq))).trans hs6_R
  · intro q hqR hqY
    exact (hc7.2.1 q hqY).trans (hs6_out q hqR hqY)

theorem jointGD_odd_pair (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (J G : Wire) (hJ : J ∉ L.wires) (hG : G ∉ L.wires) (hJG : [J, G].Nodup)
    (origin : BasisState) (clean : ∀ q ∈ work L, origin q = false) (sign : origin L.sign = false)
    (Z : Fp) :
    Triple (PairFrame L.r L.y origin (oddWord Z) 0) (jointGD_odd L J G)
      (PairFrame L.r L.y origin
        (oddWord ((if origin J && !origin G then -Z else Z) / 2))
        (oddWord (if origin J then Z else 0))) := by
  have d := layout_eq_nodup L hw hn J G hJ hG hJG
  have sf := flagAway L hn L.sign (by simp)
  intro s m h
  let a : State := ⟨s.phase, writeBit s.basis G (!s.basis G)⟩
  have keep (q : Wire) (hq : q ≠ G) : a.basis q = s.basis q := by simp [a, writeBit, hq]
  have aR : regValue L.r a.basis = oddWord Z :=
    (regValue_congr L.r _ _ (fun q hq => keep q (fun e => d.br (e ▸ hq)))).trans h.1
  have aY : regValue L.y a.basis = 0 :=
    (regValue_congr L.y _ _ (fun q hq => keep q (fun e => d.by_ (e ▸ hq)))).trans h.2.1
  have ac : ∀ q ∈ work L, a.basis q = false := by
    intro q hq
    have off := work_no_data L hn q hq
    have qG : q ≠ G := fun e => hG (by rw [← e]; simp [Layout.wires, BalancedCleanup.Layout.wires, work] at hq ⊢; tauto)
    exact (keep q qG).trans ((h.2.2 q off.1 off.2).trans (clean q hq))
  have aSign : a.basis L.sign = false := by
    have sG : L.sign ≠ G := fun e => hG (by rw [← e]; simp [Layout.wires, BalancedCleanup.Layout.wires])
    exact (keep L.sign sG).trans ((h.2.2 L.sign (fun h => sf (by simp [h])) (fun h => sf (by simp [h]))).trans sign)
  have aJ : a.basis J = origin J := (keep J d.jb).trans (h.2.2 J d.jr d.jy)
  have aG : a.basis G = !origin G := by
    simp [a, writeBit, h.2.2 G d.br d.by_]
  have res := programGD_odd_frame L hw hn J G hJ hG hJG (origin J) (!origin G) Z a m aR aY ac aSign aJ aG
  let t := run (programGD_odd L J G) m a
  have hrun : run (jointGD_odd L J G) m s = ⟨t.phase, writeBit t.basis G (!t.basis G)⟩ := by
    rw [jointGD_odd, xwrap_run, run_X, run_X]
  rw [hrun]
  refine ⟨res.1, ?_, ?_, ?_⟩
  · exact (regValue_congr L.r _ _ (fun q hq => by
      change writeBit t.basis G (!t.basis G) q = t.basis q
      simp [writeBit, show q ≠ G from fun e => d.br (e ▸ hq)])).trans res.2.1
  · exact (regValue_congr L.y _ _ (fun q hq => by
      change writeBit t.basis G (!t.basis G) q = t.basis q
      simp [writeBit, show q ≠ G from fun e => d.by_ (e ▸ hq)])).trans res.2.2.1
  · intro q qr qy
    change writeBit t.basis G (!t.basis G) q = origin q
    by_cases hqG : q = G
    · subst q; rw [writeBit, Function.update_self, res.2.2.2 G d.br d.by_, aG, Bool.not_not]
    · rw [writeBit, Function.update_of_ne hqG, res.2.2.2 q qr qy, keep q hqG, h.2.2 q qr qy]

theorem jointD_odd_pair (L : Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (J G : Wire) (hJ : J ∉ L.wires) (hG : G ∉ L.wires) (hJG : [J, G].Nodup)
    (origin : BasisState) (clean : ∀ q ∈ work L, origin q = false) (sign : origin L.sign = false)
    (Z : Fp) :
    Triple (PairFrame L.r L.y origin
      (oddWord ((if origin J && !origin G then -Z else Z) / 2))
      (oddWord (if origin J then Z else 0))) (jointD_odd L J G)
      (PairFrame L.r L.y origin (oddWord Z) 0) := by
  have d := layout_eq_nodup L hw hn J G hJ hG hJG
  have sf := flagAway L hn L.sign (by simp)
  intro s m h
  let a : State := ⟨s.phase, writeBit s.basis G (!s.basis G)⟩
  have keep (q : Wire) (hq : q ≠ G) : a.basis q = s.basis q := by simp [a, writeBit, hq]
  have aR : regValue L.r a.basis = oddWord ((if origin J && !origin G then -Z else Z) / 2) :=
    (regValue_congr L.r _ _ (fun q hq => keep q (fun e => d.br (e ▸ hq)))).trans h.1
  have aY : regValue L.y a.basis = oddWord (if origin J then Z else 0) :=
    (regValue_congr L.y _ _ (fun q hq => keep q (fun e => d.by_ (e ▸ hq)))).trans h.2.1
  have ac : ∀ q ∈ work L, a.basis q = false := by
    intro q hq
    have off := work_no_data L hn q hq
    have qG : q ≠ G := fun e => hG (by rw [← e]; simp [Layout.wires, BalancedCleanup.Layout.wires, work] at hq ⊢; tauto)
    exact (keep q qG).trans ((h.2.2 q off.1 off.2).trans (clean q hq))
  have aSign : a.basis L.sign = false := by
    have sG : L.sign ≠ G := fun e => hG (by rw [← e]; simp [Layout.wires, BalancedCleanup.Layout.wires])
    exact (keep L.sign sG).trans ((h.2.2 L.sign (fun h => sf (by simp [h])) (fun h => sf (by simp [h]))).trans sign)
  have aJ : a.basis J = origin J := (keep J d.jb).trans (h.2.2 J d.jr d.jy)
  have aG : a.basis G = !origin G := by
    simp [a, writeBit, h.2.2 G d.br d.by_]
  have res := programD_odd_frame L hw hn J G hJ hG hJG (origin J) (!origin G) Z a m aR aY ac aSign aJ aG
  let t := run (programD_odd L J G) m a
  have hrun : run (jointD_odd L J G) m s = ⟨t.phase, writeBit t.basis G (!t.basis G)⟩ := by
    rw [jointD_odd, xwrap_run, run_X, run_X]
  rw [hrun]
  refine ⟨res.1, ?_, ?_, ?_⟩
  · exact (regValue_congr L.r _ _ (fun q hq => by
      change writeBit t.basis G (!t.basis G) q = t.basis q
      simp [writeBit, show q ≠ G from fun e => d.br (e ▸ hq)])).trans res.2.1
  · exact (regValue_congr L.y _ _ (fun q hq => by
      change writeBit t.basis G (!t.basis G) q = t.basis q
      simp [writeBit, show q ≠ G from fun e => d.by_ (e ▸ hq)])).trans res.2.2.1
  · intro q qr qy
    change writeBit t.basis G (!t.basis G) q = origin q
    by_cases hqG : q = G
    · subst q; rw [writeBit, Function.update_self, res.2.2.2 G d.br d.by_, aG, Bool.not_not]
    · rw [writeBit, Function.update_of_ne hqG, res.2.2.2 q qr qy, keep q hqG, h.2.2 q qr qy]
end ECDSAAdd.Entrant.JointOdd1588
end

-- ============================================================================
-- Section 4: `HalfConvertOdd.canonicalOdd_correct` and concrete Q2 static certs
-- ============================================================================
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OddFullPass.HalfConvertOdd
open Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField BalancedCircuit
open OddFullPass

private theorem cx_swap_run' (a b : Wire) (hne : a ≠ b) (s : State) (hb : s.basis b = false) :
    let t := run [.CX a b, .CX b a] [] s
    t.phase = s.phase ∧ t.basis b = s.basis a ∧ t.basis a = false ∧
    (∀ q, q ≠ a → q ≠ b → t.basis q = s.basis q) := by
  have h1 : run [.CX a b, .CX b a] [] s =
      ⟨s.phase, writeBit (writeBit s.basis b (s.basis b ^^ s.basis a)) a
        ((writeBit s.basis b (s.basis b ^^ s.basis a)) a ^^ (writeBit s.basis b (s.basis b ^^ s.basis a)) b)⟩ := rfl
  refine ⟨by rw [h1], ?_, ?_, ?_⟩
  · simp [h1, writeBit, hne, hne.symm, hb]
  · simp [h1, writeBit, hne, hne.symm, hb]
  · intro q qa qb; simp [h1, writeBit, qa, qb]

private theorem no_records' (P : Program) (h : measurementCount P = 0) (s : State) (m n : List Bool) :
    run P m s = run P n s := by
  induction P generalizing s m n with
  | nil => rfl
  | cons i P ih =>
    cases i with
    | measureX _ _ _ => simp [measurementCount] at h
    | X _ | CX _ _ | CCX _ _ _ =>
      simp only [measurementCount] at h
      exact ih h _ m n

private theorem x_gate_run' (a : Wire) (s : State) :
    let t := run [.X a] [] s
    t.phase = s.phase ∧ t.basis a = !s.basis a ∧ (∀ q, q ≠ a → t.basis q = s.basis q) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [run, writeBit]
  · intro q hq; simp [run, writeBit, Function.update_of_ne hq]

private theorem work_not_word' (L : BalancedConvert.Layout) (hn : L.wires.Nodup) (q : Wire)
    (hq : q ∈ convWork L) : q ∉ L.word := by
  intro hw
  have h := List.nodup_iff_count.mp hn q
  have c1 := List.count_pos_iff.mpr hw
  have c2 : 0 < List.count q (L.flag :: L.cin :: L.carry) := by
    simp only [convWork, List.mem_cons] at hq
    apply List.count_pos_iff.mpr
    rcases hq with rfl | rfl | hc
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_mem_take hc))
  simp only [BalancedConvert.Layout.wires, BalancedConvert.Layout.word, List.count_cons,
    List.count_append] at h c1 c2
  omega

private theorem regValue_take3_drop3' (xs : List Wire) (h3 : 3 ≤ xs.length) (b : BasisState) :
    regValue xs b = regValue (xs.take 3) b + 8 * regValue (xs.drop 3) b := by
  have hsp : xs = xs.take 3 ++ xs.drop 3 := (List.take_append_drop 3 xs).symm
  conv_lhs => rw [hsp]
  rw [regValue_append, List.length_take, Nat.min_eq_left h3]; rfl

/-- Semantic correctness of `canonicalOdd`: `oddWord (x / 2)` back to canonical `x.val`. -/
theorem canonicalOdd_correct (L : BalancedConvert.Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (x : Fp) (s : State) (m : List Bool) (hx : regValue L.word s.basis = oddWord (x / 2))
    (hc : ∀ q ∈ convWork L, s.basis q = false) :
    let t := run (canonicalOdd L) m s
    t.phase = s.phase ∧ regValue L.word t.basis = x.val ∧
    (∀ q ∈ convWork L, t.basis q = false) ∧ (∀ q, q ∉ L.word → t.basis q = s.basis q) := by
  have hxv : x.val < p := ZMod.val_lt x
  have hp : p = 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by
    norm_num [p]
  have h255 : (2 : Nat) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
    norm_num
  have h252 : (2 : Nat) ^ 252 = 7237005577332262213973186563042994240829374041602535252466099000494570602496 := by
    norm_num
  have hflag : s.basis L.flag = false := hc _ (by simp [convWork])
  have hcin : s.basis L.cin = false := hc _ (by simp [convWork])
  have hnd : (L.flag :: L.cin :: (L.word ++ L.carry.take 254)).Nodup := by
    apply List.nodup_iff_count.mpr; intro q
    have hc0 := List.nodup_iff_count.mp hn q
    simp only [BalancedConvert.Layout.wires, BalancedConvert.Layout.word, List.count_cons,
      List.count_append] at hc0 ⊢
    have htk := (List.take_sublist 254 L.carry).count_le q
    omega
  have hwnd : L.word.Nodup := (List.nodup_append'.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  have hlowNd0 : L.low.Nodup := (List.nodup_append'.mp (by simpa [BalancedConvert.Layout.word] using hwnd)).1
  have hflagWord : L.flag ∉ L.word := work_not_word' L hn L.flag (by simp [convWork])
  have hmsbLow : L.msb ∉ L.low := by
    rw [BalancedConvert.Layout.word] at hwnd
    exact fun h => (List.nodup_append'.mp hwnd).2.2 h (by simp)
  have hfm : L.flag ≠ L.msb := fun e => hflagWord (by simp [BalancedConvert.Layout.word, e])
  rcases hlowS : L.low with _ | ⟨a, restLow⟩
  · have := hw.1; rw [hlowS] at this; contradiction
  have hlowBit : HalfConvert.lowBit L = a := by simp [HalfConvert.lowBit, hlowS]
  have hwordS : L.word = a :: (restLow ++ [L.msb]) := by simp [BalancedConvert.Layout.word, hlowS]
  have haWord : a ∈ L.word := by rw [hwordS]; simp
  have hfa : a ≠ L.flag := fun e => hflagWord (e ▸ haWord)
  have haRest : a ∉ restLow ++ [L.msb] := by
    rw [hwordS] at hwnd; exact (List.nodup_cons.mp hwnd).1
  -- Decompose `s.basis` via `oddWord_half`
  have hsp0 : regValue L.word s.basis = regValue L.low s.basis + 2 ^ 255 * (if s.basis L.msb then 1 else 0) := by
    simp only [BalancedConvert.Layout.word, regValue_append, hw.1]; simp [regValue, Nat.mul_comm]
  have hlowLt0 : regValue L.low s.basis < 2 ^ 255 := by
    have h := regValue_lt L.low s.basis; rwa [hw.1] at h
  have hodd := oddWord_half x
  rw [hodd] at hx
  have hmsb0 : s.basis L.msb = decide (x.val % 2 = 0) := by
    have hmodlt : (x.val / 2 + (if x.val % 2 = 0 then 2147484136 else 0)) % 2 ^ 255 < 2 ^ 255 :=
      Nat.mod_lt _ (by positivity)
    cases hm : s.basis L.msb <;> cases he : decide (x.val % 2 = 0) <;>
      simp only [hm, he, Bool.false_eq_true, if_false, if_true, Bool.toNat_false, Bool.toNat_true,
        Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hsp0 hx <;> try rfl
    all_goals omega
  have hlow0 : regValue L.low s.basis = x.val / 2 + (if x.val % 2 = 0 then 2147484136 else 0) := by
    have hsm : x.val / 2 + (if x.val % 2 = 0 then 2147484136 else 0) < 2 ^ 255 := by
      split_ifs <;> omega
    rw [Nat.mod_eq_of_lt hsm] at hx
    rw [hmsb0] at hsp0
    cases he : decide (x.val % 2 = 0) <;>
      simp only [he, Bool.false_eq_true, if_false, if_true, Bool.toNat_false, Bool.toNat_true,
        Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hsp0 hx <;> omega
  let st1 := run [.CX L.msb L.flag, .CX L.flag L.msb] [] s
  let st2 := run (mappedSub (lowCorrectionOddShort L) (L.low.drop 3) (L.carry.take 251) L.cin) m st1
  let st2x := run [.X L.flag] [] st2
  let st3 := run (rotateLeft L.word) [] st2x
  let st4 := run [.CX L.flag a, .CX a L.flag] [] st3
  have hrun : run (canonicalOdd L) m s = st4 := by
    have hmcX : measurementCount [.X L.flag] = 0 := rfl
    have hmcR : measurementCount (rotateLeft L.word) = 0 := (rotate_counts L.word).2.2.2
    have hmc4 : measurementCount [.CX L.flag a, .CX a L.flag] = 0 := rfl
    simp only [canonicalOdd, hlowBit, List.append_assoc, run_append, run_take,
      measurementCount, Nat.add_zero, List.drop_zero, st4, st3, st2x, st2, st1]
    rw [no_records' [.X L.flag] hmcX _ _ [],
      no_records' (rotateLeft L.word) hmcR _ _ [],
      no_records' [.CX L.flag a, .CX a L.flag] hmc4 _ _ []]
    rfl
  rw [hrun]
  have hs1 := cx_swap_run' L.msb L.flag hfm.symm s hflag
  have hflag1 : st1.basis L.flag = decide (x.val % 2 = 0) := hs1.2.1.trans hmsb0
  have hmsb1 : st1.basis L.msb = false := hs1.2.2.1
  have hlow1 : regValue L.low st1.basis = regValue L.low s.basis :=
    regValue_congr _ _ _ (fun q hq => hs1.2.2.2 q (fun e => hmsbLow (e ▸ hq))
      (fun e => hflagWord (by simp [BalancedConvert.Layout.word, e ▸ hq])))
  have hclean1 : ∀ q ∈ L.carry.take 251, st1.basis q = false := by
    intro q hq
    have hq254 : q ∈ L.carry.take 254 :=
      (List.take_sublist_take_left (show 251 ≤ 254 by decide)).subset hq
    have qf : q ≠ L.flag := fun e => (List.nodup_cons.mp hnd).1 (by simp [e ▸ hq254])
    have qw : q ∉ L.word := work_not_word' L hn q (by simp [convWork, hq254])
    have qm : q ≠ L.msb := fun e => qw (by simp [BalancedConvert.Layout.word, e])
    rw [hs1.2.2.2 q qm qf]
    exact hc q (by simp [convWork, hq254])
  have hcin1 : st1.basis L.cin = false := by
    have cf : L.cin ≠ L.flag := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
    have cw : L.cin ∉ L.word := work_not_word' L hn L.cin (by simp [convWork])
    have cm : L.cin ≠ L.msb := fun e => cw (by simp [BalancedConvert.Layout.word, e])
    rw [hs1.2.2.2 _ cm cf, hcin]
  have hlowNd : (L.cin :: (L.low.drop 3 ++ L.carry.take 251)).Nodup := by
    refine (List.nodup_cons.mp hnd).2.sublist ?_
    refine List.Sublist.cons₂ _ (List.Sublist.append ?_ (List.take_sublist_take_left (by decide)))
    exact (List.drop_sublist 3 L.low).trans (by simp [BalancedConvert.Layout.word])
  have hsrcAway : ∀ q ∈ mappedWires (lowCorrectionOddShort L), q ∉ L.cin :: (L.low.drop 3 ++ L.carry.take 251) := by
    intro q hq bad
    rw [lowCorrectionOddShort_sources L q hq] at bad
    have hsub : (L.cin :: (L.low.drop 3 ++ L.carry.take 251)).Sublist (L.cin :: (L.word ++ L.carry.take 254)) :=
      List.Sublist.cons₂ _ (List.Sublist.append
        ((List.drop_sublist 3 L.low).trans (by simp [BalancedConvert.Layout.word]))
        (List.take_sublist_take_left (by decide)))
    exact (List.nodup_cons.mp hnd).1 (hsub.subset bad)
  have hp2 := mappedSub_correct (lowCorrectionOddShort L) (L.low.drop 3) (L.carry.take 251) L.cin
    hlowNd hsrcAway (by rw [lowCorrectionOddShort_length, List.length_drop, hw.1])
    (by simp [List.length_take, List.length_drop, hw.1, hw.2])
    st1 m hclean1 hcin1
  have htake3Disj : ∀ q ∈ L.low.take 3, q ∉ L.low.drop 3 := by
    have hsp := List.take_append_drop 3 L.low
    rw [← hsp] at hlowNd0
    exact (List.nodup_append'.mp hlowNd0).2.2
  have hlo3Lt : regValue (L.low.take 3) st1.basis < 8 := by
    have h := regValue_lt (L.low.take 3) st1.basis
    rw [List.length_take, Nat.min_eq_left (by rw [hw.1]; omega)] at h; exact h
  have hsplit1 : regValue L.low st1.basis = regValue (L.low.take 3) st1.basis + 8 * regValue (L.low.drop 3) st1.basis :=
    regValue_take3_drop3' L.low (by rw [hw.1]; omega) st1.basis
  have hv2low : regValue L.low st2.basis = x.val / 2 := by
    rw [regValue_take3_drop3' L.low (by rw [hw.1]; omega) st2.basis]
    have hlo3Eq : regValue (L.low.take 3) st2.basis = regValue (L.low.take 3) st1.basis :=
      regValue_congr _ _ _ (fun q hq => hp2.2.1 q (htake3Disj q hq))
    rw [hlo3Eq, hp2.2.2, lowCorrectionOddShort_value, hflag1, List.length_drop, hw.1]
    rw [hlow1, hlow0] at hsplit1
    by_cases he : x.val % 2 = 0
    · simp only [he, decide_true, if_true] at hsplit1 ⊢
      have hge : 268435517 ≤ regValue (L.low.drop 3) st1.basis := by omega
      have hlt : regValue (L.low.drop 3) st1.basis < 2 ^ 252 := by omega
      have hmod : (regValue (L.low.drop 3) st1.basis + 2 ^ 252 - 268435517) % 2 ^ 252 =
          regValue (L.low.drop 3) st1.basis - 268435517 := by
        have hrew : regValue (L.low.drop 3) st1.basis + 2 ^ 252 - 268435517 =
            (regValue (L.low.drop 3) st1.basis - 268435517) + 2 ^ 252 := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    · simp only [he, decide_false, Bool.false_eq_true, if_false, Nat.add_zero, Nat.sub_zero] at hsplit1 ⊢
      have hlt : regValue (L.low.drop 3) st1.basis < 2 ^ 252 := by omega
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
  have hmsb2 : st2.basis L.msb = false :=
    (hp2.2.1 _ (fun h => hmsbLow (List.mem_of_mem_drop h))).trans hmsb1
  have hflag2 : st2.basis L.flag = decide (x.val % 2 = 0) :=
    (hp2.2.1 _ (fun h => hflagWord (by simp [BalancedConvert.Layout.word, List.mem_of_mem_drop h]))).trans hflag1
  have hx2 := x_gate_run' L.flag st2
  have hflag2x : st2x.basis L.flag = !decide (x.val % 2 = 0) := hx2.2.1.trans (congrArg (! ·) hflag2)
  have hword2x : regValue L.word st2x.basis = x.val / 2 := by
    have hsp : regValue L.word st2x.basis = regValue L.low st2x.basis + 2 ^ 255 * (if st2x.basis L.msb then 1 else 0) := by
      simp only [BalancedConvert.Layout.word, regValue_append, hw.1]; simp [regValue, Nat.mul_comm]
    have hl : regValue L.low st2x.basis = regValue L.low st2.basis :=
      regValue_congr _ _ _ (fun q hq => hx2.2.2 q (fun e => hflagWord (by simp [BalancedConvert.Layout.word, e ▸ hq])))
    have hm : st2x.basis L.msb = false := (hx2.2.2 L.msb hfm.symm).trans hmsb2
    rw [hsp, hl, hv2low, hm]; simp
  have hwordLen : L.word.length = 256 := by simp [BalancedConvert.Layout.word, hw.1]
  have hr3 := rotateLeft_spec L.word hwnd (x.val / 2) (by rw [hwordLen]; omega) st2x [] hword2x
  have hf3 := (rotate_frame L.word st2x []).2.2.2
  have hv3 : regValue L.word st3.basis = 2 * (x.val / 2) := hr3.2
  have ha3 : st3.basis a = false := by
    have hsp : regValue L.word st3.basis = (if st3.basis a then 1 else 0) + 2 * regValue (restLow ++ [L.msb]) st3.basis := by
      rw [hwordS]; rfl
    rw [hv3] at hsp
    cases ha : st3.basis a <;> simp [ha] at hsp ⊢; omega
  have hflag3 : st3.basis L.flag = !decide (x.val % 2 = 0) := (hf3 L.flag hflagWord).trans hflag2x
  have hs4 := cx_swap_run' L.flag a hfa.symm st3 ha3
  have hv4 : regValue L.word st4.basis = x.val := by
    rw [hwordS]
    change (if st4.basis a then 1 else 0) + 2 * regValue (restLow ++ [L.msb]) st4.basis = x.val
    have hrest : regValue (restLow ++ [L.msb]) st4.basis = regValue (restLow ++ [L.msb]) st3.basis :=
      regValue_congr _ _ _ (fun q hq => hs4.2.2.2 q
        (fun e => hflagWord (by rw [hwordS]; simp [e ▸ hq]))
        (fun e => haRest (e ▸ hq)))
    have hsp3 : 2 * (x.val / 2) = 2 * regValue (restLow ++ [L.msb]) st3.basis := by
      have hsp : regValue L.word st3.basis = (if st3.basis a then 1 else 0) + 2 * regValue (restLow ++ [L.msb]) st3.basis := by
        rw [hwordS]; rfl
      rw [hv3, ha3] at hsp; simpa using hsp
    rw [hs4.2.1, hflag3, hrest]
    by_cases he : x.val % 2 = 0
    · simp only [he, decide_true, Bool.not_true, Bool.false_eq_true, if_false]; omega
    · simp only [he, decide_false, Bool.not_false, if_true]; omega
  have hframe : ∀ q, q ∉ L.word → st4.basis q = s.basis q := by
    intro q hq
    by_cases qf : q = L.flag
    · subst q; rw [hs4.2.2.1, hflag]
    · have qa : q ≠ a := fun e => hq (e ▸ haWord)
      have qm : q ≠ L.msb := fun e => hq (by simp [BalancedConvert.Layout.word, e])
      have ql : q ∉ L.low.drop 3 := fun h => hq (by simp [BalancedConvert.Layout.word, List.mem_of_mem_drop h])
      rw [hs4.2.2.2 q qf qa, hf3 q hq, hx2.2.2 q qf, hp2.2.1 q ql, hs1.2.2.2 q qm qf]
  exact ⟨hs4.1.trans (hr3.1.trans (hp2.1.trans hs1.1)), hv4,
    fun q hq => (hframe q (work_not_word' L hn q hq)).trans (hc q hq), hframe⟩

/-- Corollary: `canonicalOdd` maps `oddWord X` to `(2 * X).val`. -/
theorem canonicalOdd_correct_double (L : BalancedConvert.Layout) (hw : L.Widths) (hn : L.wires.Nodup)
    (X : Fp) (s : State) (m : List Bool) (hx : regValue L.word s.basis = oddWord X)
    (hc : ∀ q ∈ convWork L, s.basis q = false) :
    let t := run (canonicalOdd L) m s
    t.phase = s.phase ∧ regValue L.word t.basis = (2 * X).val ∧
    (∀ q ∈ convWork L, t.basis q = false) ∧ (∀ q, q ∉ L.word → t.basis q = s.basis q) := by
  have h2 : (2 : Fp) ≠ 0 := by decide
  have hdiv : (2 * X) / 2 = X := mul_div_cancel_left₀ X h2
  exact canonicalOdd_correct L hw hn (2 * X) s m (by rwa [hdiv]) hc

end ECDSAAdd.Entrant.OddFullPass.HalfConvertOdd
end

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.JointOdd1588
open ECDSAAdd Arithmetic Challenge Baselines BalancedCircuit BalancedField Secp256k1 RecordedQuantum
open MappedCompressed OddFullPass
attribute [local irreducible] P1Life.forward P1Life.inverse jointGD_odd jointD_odd

/-- Concrete cell layout `OneBankCell5.ports base (base 2409)` (`= CornerWire.cellLayout`). -/
abbrev p1CellLayout : BalancedCircuit.Layout := OneBankCell5.ports base (base 2409)

abbrev p1ForwardProg : Program := P1Life.forward (base 760) p1CellLayout
abbrev p1InverseProg : Program := P1Life.inverse (base 760) p1CellLayout

def P1CellWire (w : Wire) : Prop :=
  ∃ i : Nat, w = base i ∧
    ((2056 ≤ i ∧ i < 2312) ∨ (770 ≤ i ∧ i < 1026) ∨
     (512 ≤ i ∧ i < 765 ∧ i ≠ 760) ∨
     i = 1540 ∨ i = 768 ∨ i = 1797 ∨ i = 1027 ∨ i = 2409)

theorem p1CellLayout_nodup : p1CellLayout.wires.Nodup :=
  OneBankCell5.ports_nodup_injective base (base 2409) base_injective (by
    intro h; obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    have := base_injective he; have := OneBankCell5.ids_bound i hi; omega)

private theorem base760_mem_carry_mid : base 760 ∈ (p1CellLayout.carry.take 254).drop 1 := by
  have htake : p1CellLayout.carry.take 254 = wireBlock base 512 253 ++ [base 1540] := by
    have hlen : (wireBlock base 512 253).length = 253 := by simp [wireBlock]
    change (wireBlock base 512 253 ++ [base 1540, base 1541, base 1026]).take 254 = _
    rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen]; rfl
  rw [htake]
  have hdrop : (wireBlock base 512 253 ++ [base 1540]).drop 1 = wireBlock base 513 252 ++ [base 1540] := by
    rw [List.drop_append_of_le_length (by simp [wireBlock])]
    simp only [wireBlock, ← List.map_drop, List.drop_range']
  rw [hdrop]
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨760, by simp [List.mem_range'_1], rfl⟩

theorem p1Forward_counts : toffoliCount p1ForwardProg = 1017 ∧ measurementCount p1ForwardProg = 1017 :=
  P1Life.forward_counts (base 760) p1CellLayout (OneBankCell5.ports_widths base (base 2409))

theorem p1Inverse_counts : toffoliCount p1InverseProg = 1017 ∧ measurementCount p1InverseProg = 1017 :=
  P1Life.inverse_counts (base 760) p1CellLayout (OneBankCell5.ports_widths base (base 2409))

theorem p1Forward_slots : gateSlots p1ForwardProg = 16592 := by
  have h := RouteA.slot_half (base 760) true base (base 2409)
  have hs : P1Life.half (base 760) true base (base 2409) = [.X (base 2409)] ++ p1ForwardProg ++ [.X (base 2409)] := rfl
  have hx : gateSlots ([.X (base 2409)] : Program) = 1 := rfl
  rw [hs] at h
  simp only [gateSlots_append, hx, if_true] at h
  omega

theorem p1Inverse_slots : gateSlots p1InverseProg = 16413 := by
  have h := RouteA.slot_half (base 760) false base (base 2409)
  have hs : P1Life.half (base 760) false base (base 2409) = [.X (base 2409)] ++ p1InverseProg ++ [.X (base 2409)] := rfl
  have hx : gateSlots ([.X (base 2409)] : Program) = 1 := rfl
  rw [hs] at h
  simp only [gateSlots_append, hx, Bool.false_eq_true, if_false] at h
  omega

private theorem footprint_mem_ok (w : Wire)
    (hw : w ∈ (P1Life.junctionFootprint p1CellLayout).erase (base 760)) :
    P1CellWire w := by
  rw [Finset.mem_erase, P1Life.junction_footprint_ports base (base 2409)] at hw
  obtain ⟨hne, hm⟩ := hw
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append, wireBlock, List.mem_map,
    List.mem_range'_1, List.not_mem_nil, or_false, or_assoc] at hm
  rcases hm with rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | rfl
  · exact ⟨2409, rfl, by omega⟩
  · exact ⟨768, rfl, by omega⟩
  · exact ⟨1797, rfl, by omega⟩
  · exact ⟨1027, rfl, by omega⟩
  · exact ⟨k, rfl, by omega⟩
  · exact ⟨k, rfl, by omega⟩
  · have hkne : k ≠ 760 := fun e => hne (e ▸ rfl)
    exact ⟨k, rfl, by omega⟩
  · exact ⟨1540, rfl, by omega⟩

theorem p1Forward_physical : GatePhysical p1ForwardProg :=
  (P1Life.junction_forward_resources (base 760) p1CellLayout
    (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup base760_mem_carry_mid).1

theorem p1Inverse_physical : GatePhysical p1InverseProg :=
  (P1Life.junction_inverse_resources (base 760) p1CellLayout
    (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup base760_mem_carry_mid).1

theorem p1Forward_wires_ok : ∀ w ∈ wires p1ForwardProg, P1CellWire w := fun w hw =>
  footprint_mem_ok w ((P1Life.junction_forward_resources (base 760) p1CellLayout
    (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup base760_mem_carry_mid).2 hw)

theorem p1Inverse_wires_ok : ∀ w ∈ wires p1InverseProg, P1CellWire w := fun w hw =>
  footprint_mem_ok w ((P1Life.junction_inverse_resources (base 760) p1CellLayout
    (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup base760_mem_carry_mid).2 hw)

/-- Clean-Q2 odd-word endpoint converter layout (natively uses only 251 carries avoiding `760, 763..768, 1541, 1026`). -/
def convLayoutOdd : BalancedConvert.Layout where
  low := wireBlock base 2056 255
  msb := base 2311
  carry := wireBlock base 512 248 ++ [base 761, base 762, base 1540, base 1541, base 1026, base 763, base 764]
  cin := base 1027
  one := base 2409
  flag := base 1797

theorem convLayoutOdd_widths : convLayoutOdd.Widths := by
  refine ⟨by simp [convLayoutOdd, wireBlock], by simp [convLayoutOdd, wireBlock]⟩

private theorem wireBlock_nodup (s n : Nat) : (wireBlock base s n).Nodup :=
  List.Nodup.map base_injective List.nodup_range'

theorem convLayoutOdd_nodup : convLayoutOdd.wires.Nodup := by
  have h1 : (wireBlock base 512 248 ++ [base 761, base 762, base 1540, base 1541, base 1026, base 763, base 764]).Nodup := by
    refine List.nodup_append.mpr ⟨wireBlock_nodup 512 248, by decide +kernel, fun a ha b hb he => ?_⟩
    subst he
    simp only [wireBlock, List.mem_map, List.mem_range'_1] at ha
    obtain ⟨q, hq, rfl⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false, base_injective.eq_iff] at hb
    omega
  have h2 : (wireBlock base 2056 255 ++
      (wireBlock base 512 248 ++ [base 761, base 762, base 1540, base 1541, base 1026, base 763, base 764])).Nodup := by
    refine List.nodup_append.mpr ⟨wireBlock_nodup 2056 255, h1, fun a ha b hb he => ?_⟩
    subst he
    simp only [List.mem_append, wireBlock, List.mem_map, List.mem_range'_1, List.mem_cons,
      List.not_mem_nil, or_false] at ha hb
    obtain ⟨q, hq, rfl⟩ := ha
    rcases hb with ⟨r, hr, he⟩ | hb
    · have := base_injective he; omega
    · simp only [base_injective.eq_iff] at hb; omega
  have h3 : ([base 1027, base 2409, base 1797, base 2311] : List Wire).Nodup := by decide
  change ([base 1027, base 2409, base 1797, base 2311] ++ wireBlock base 2056 255 ++
      (wireBlock base 512 248 ++ [base 761, base 762, base 1540, base 1541, base 1026, base 763, base 764])).Nodup
  rw [List.append_assoc]
  refine List.nodup_append.mpr ⟨h3, h2, fun a ha b hb he => ?_⟩
  subst he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [List.mem_append, wireBlock, List.mem_map, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with ⟨r, hr, he⟩ | (⟨r, hr, he⟩ | hb)
  all_goals first
    | (have := base_injective he; omega)
    | (simp only [base_injective.eq_iff] at hb; omega)

def centerOddQ2 : Program := HalfConvertOdd.centerOdd convLayoutOdd
def canonOddQ2 : Program := HalfConvertOdd.canonicalOdd convLayoutOdd

def ConvOddWire (w : Wire) : Prop :=
  ∃ i : Nat, w = base i ∧
    ((2056 ≤ i ∧ i < 2312) ∨ (512 ≤ i ∧ i < 763 ∧ i ≠ 760) ∨
     i = 1540 ∨ i = 1797 ∨ i = 1027)

theorem centerOddQ2_counts : toffoliCount centerOddQ2 = 251 ∧ measurementCount centerOddQ2 = 251 := by
  have len := convLayoutOdd_widths
  have madd := mappedAdd_counts (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd)
    (convLayoutOdd.low.drop 3) (convLayoutOdd.carry.take 251) convLayoutOdd.cin
    (by rw [HalfConvertOdd.lowCorrectionOddShort_length, List.length_drop, len.1])
    (by simp [List.length_take, List.length_drop, len.1, len.2])
  have rot := rotate_counts convLayoutOdd.word
  simp only [centerOddQ2, HalfConvertOdd.centerOdd, toffoliCount_append, measurementCount_append,
    madd.1, madd.2, rot.1, rot.2.1, List.length_drop, len.1]
  have h1 : toffoliCount ([Instr.CX (HalfConvert.lowBit convLayoutOdd) convLayoutOdd.flag,
      Instr.CX convLayoutOdd.flag (HalfConvert.lowBit convLayoutOdd)] : Program) = 0 ∧
      measurementCount ([Instr.CX (HalfConvert.lowBit convLayoutOdd) convLayoutOdd.flag,
      Instr.CX convLayoutOdd.flag (HalfConvert.lowBit convLayoutOdd)] : Program) = 0 := ⟨rfl, rfl⟩
  have h2 : toffoliCount ([Instr.X convLayoutOdd.flag] : Program) = 0 ∧
      measurementCount ([Instr.X convLayoutOdd.flag] : Program) = 0 := ⟨rfl, rfl⟩
  have h3 : toffoliCount ([Instr.CX convLayoutOdd.flag convLayoutOdd.msb,
      Instr.CX convLayoutOdd.msb convLayoutOdd.flag] : Program) = 0 ∧
      measurementCount ([Instr.CX convLayoutOdd.flag convLayoutOdd.msb,
      Instr.CX convLayoutOdd.msb convLayoutOdd.flag] : Program) = 0 := ⟨rfl, rfl⟩
  omega

theorem canonOddQ2_counts : toffoliCount canonOddQ2 = 251 ∧ measurementCount canonOddQ2 = 251 := by
  have len := convLayoutOdd_widths
  have msub := mappedSub_counts (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd)
    (convLayoutOdd.low.drop 3) (convLayoutOdd.carry.take 251) convLayoutOdd.cin
    (by rw [HalfConvertOdd.lowCorrectionOddShort_length, List.length_drop, len.1])
    (by simp [List.length_take, List.length_drop, len.1, len.2])
  have rot := rotate_counts convLayoutOdd.word
  simp only [canonOddQ2, HalfConvertOdd.canonicalOdd, toffoliCount_append, measurementCount_append,
    msub.1, msub.2, rot.2.2.1, rot.2.2.2, List.length_drop, len.1]
  have h1 : toffoliCount ([Instr.CX convLayoutOdd.msb convLayoutOdd.flag,
      Instr.CX convLayoutOdd.flag convLayoutOdd.msb] : Program) = 0 ∧
      measurementCount ([Instr.CX convLayoutOdd.msb convLayoutOdd.flag,
      Instr.CX convLayoutOdd.flag convLayoutOdd.msb] : Program) = 0 := ⟨rfl, rfl⟩
  have h2 : toffoliCount ([Instr.X convLayoutOdd.flag] : Program) = 0 ∧
      measurementCount ([Instr.X convLayoutOdd.flag] : Program) = 0 := ⟨rfl, rfl⟩
  have h3 : toffoliCount ([Instr.CX convLayoutOdd.flag (HalfConvert.lowBit convLayoutOdd),
      Instr.CX (HalfConvert.lowBit convLayoutOdd) convLayoutOdd.flag] : Program) = 0 ∧
      measurementCount ([Instr.CX convLayoutOdd.flag (HalfConvert.lowBit convLayoutOdd),
      Instr.CX (HalfConvert.lowBit convLayoutOdd) convLayoutOdd.flag] : Program) = 0 := ⟨rfl, rfl⟩
  omega

private theorem lowCorrectionOddShort_mappedSlots_le :
    RouteA.mappedSlots (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd) ≤ 3500 := by
  rw [RouteA.mapped_slots_shape]
  have hsh : (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd).map (fun b => (b.wire.isSome, b.flip)) =
      (List.range' 3 252).map (fun i => (HalfConvertOdd.halfCOdd.testBit i, false)) := by
    unfold HalfConvertOdd.lowCorrectionOddShort
    rw [List.map_map]
    refine List.map_congr_left (fun i _ => ?_)
    cases h : HalfConvertOdd.halfCOdd.testBit i <;> simp [h]
  rw [hsh]; decide +kernel

theorem centerOddQ2_slots : gateSlots centerOddQ2 ≤ 6000 := by
  have len := convLayoutOdd_widths
  have madd := RouteA.mapped_add_slots (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd)
    (convLayoutOdd.low.drop 3) (convLayoutOdd.carry.take 251) convLayoutOdd.cin
    (by rw [HalfConvertOdd.lowCorrectionOddShort_length, List.length_drop, len.1])
    (by simp [HalfConvertOdd.lowCorrectionOddShort_length, List.length_take, len.2])
  have rot := (RouteA.rotate_slots convLayoutOdd.word).1
  have hwl : convLayoutOdd.word.length = 256 := by simp [BalancedConvert.Layout.word, len.1]
  have hms := lowCorrectionOddShort_mappedSlots_le
  simp only [centerOddQ2, HalfConvertOdd.centerOdd, gateSlots_append, madd, rot, hwl]
  have h1 : gateSlots ([Instr.CX (HalfConvert.lowBit convLayoutOdd) convLayoutOdd.flag,
      Instr.CX convLayoutOdd.flag (HalfConvert.lowBit convLayoutOdd)] : Program) = 2 := rfl
  have h2 : gateSlots ([Instr.X convLayoutOdd.flag] : Program) = 1 := rfl
  have h3 : gateSlots ([Instr.CX convLayoutOdd.flag convLayoutOdd.msb,
      Instr.CX convLayoutOdd.msb convLayoutOdd.flag] : Program) = 2 := rfl
  omega

theorem canonOddQ2_slots : gateSlots canonOddQ2 ≤ 6000 := by
  have len := convLayoutOdd_widths
  have msub := RouteA.mapped_sub_slots (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd)
    (convLayoutOdd.low.drop 3) (convLayoutOdd.carry.take 251) convLayoutOdd.cin
    (by rw [HalfConvertOdd.lowCorrectionOddShort_length, List.length_drop, len.1])
    (by simp [HalfConvertOdd.lowCorrectionOddShort_length, List.length_take, len.2])
  have rot := (RouteA.rotate_slots convLayoutOdd.word).2
  have hwl : convLayoutOdd.word.length = 256 := by simp [BalancedConvert.Layout.word, len.1]
  have hms := lowCorrectionOddShort_mappedSlots_le
  simp only [canonOddQ2, HalfConvertOdd.canonicalOdd, gateSlots_append, msub, rot, hwl, List.length_drop, len.1]
  have h1 : gateSlots ([Instr.CX convLayoutOdd.msb convLayoutOdd.flag,
      Instr.CX convLayoutOdd.flag convLayoutOdd.msb] : Program) = 2 := rfl
  have h2 : gateSlots ([Instr.X convLayoutOdd.flag] : Program) = 1 := rfl
  have h3 : gateSlots ([Instr.CX convLayoutOdd.flag (HalfConvert.lowBit convLayoutOdd),
      Instr.CX (HalfConvert.lowBit convLayoutOdd) convLayoutOdd.flag] : Program) = 2 := rfl
  omega

private theorem convOdd_short_nodup :
    (convLayoutOdd.cin :: convLayoutOdd.low.drop 3 ++ convLayoutOdd.carry.take 251).Nodup := by
  apply List.nodup_iff_count.mpr; intro q
  have hc := List.nodup_iff_count.mp convLayoutOdd_nodup q
  simp only [BalancedConvert.Layout.wires, List.count_cons, List.count_append, List.count_nil] at hc ⊢
  have h1 := (List.drop_sublist 3 convLayoutOdd.low).count_le q
  have h2 := (List.take_sublist 251 convLayoutOdd.carry).count_le q
  omega

private theorem convOdd_bits_away :
    ∀ b ∈ HalfConvertOdd.lowCorrectionOddShort convLayoutOdd, ∀ q ∈ b.wire,
      q ∉ convLayoutOdd.cin :: convLayoutOdd.low.drop 3 ++ convLayoutOdd.carry.take 251 := by
  intro b hb q hq bad
  have hqM : q ∈ mappedWires (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd) :=
    List.mem_flatMap.mpr ⟨b, hb, by cases bw : b.wire with | none => simp [bw] at hq | some w => simp [bw] at hq; subst hq; simp⟩
  rw [HalfConvertOdd.lowCorrectionOddShort_sources _ q hqM] at bad
  have hc := List.nodup_iff_count.mp convLayoutOdd_nodup convLayoutOdd.flag
  have hbad := List.count_pos_iff.mpr bad
  simp only [BalancedConvert.Layout.wires, List.count_cons, List.count_append, List.count_nil,
    beq_self_eq_true, ↓reduceIte] at hc hbad
  have h1 := (List.drop_sublist 3 convLayoutOdd.low).count_le convLayoutOdd.flag
  have h2 := (List.take_sublist 251 convLayoutOdd.carry).count_le convLayoutOdd.flag
  omega

private theorem convOdd_word_nodup : convLayoutOdd.word.Nodup := by
  apply List.nodup_iff_count.mpr; intro q
  have hc := List.nodup_iff_count.mp convLayoutOdd_nodup q
  simp only [BalancedConvert.Layout.wires, BalancedConvert.Layout.word, List.count_cons,
    List.count_append, List.count_nil] at hc ⊢
  omega

theorem centerOddQ2_physical : GatePhysical centerOddQ2 := by
  have hma := mappedAdd_physical _ _ _ _ convOdd_short_nodup convOdd_bits_away
  have hrot := (rotate_physical convLayoutOdd.word convOdd_word_nodup).1
  have hlb : HalfConvert.lowBit convLayoutOdd = base 2056 := rfl
  simp only [centerOddQ2, HalfConvertOdd.centerOdd, gatePhysical_append, hlb]
  refine ⟨⟨⟨⟨?_, hrot⟩, ?_⟩, hma⟩, ?_⟩
  · simp [GatePhysical, PhysicalInstr, ProperGate, convLayoutOdd, base]
  · simp [GatePhysical, PhysicalInstr, ProperGate]
  · simp [GatePhysical, PhysicalInstr, ProperGate, convLayoutOdd, base]

theorem canonOddQ2_physical : GatePhysical canonOddQ2 := by
  have hma := mappedAdd_physical _ _ _ _ convOdd_short_nodup convOdd_bits_away
  have hnr : GatePhysical (notRegister (convLayoutOdd.low.drop 3)) := by
    intro g hg; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; simp [PhysicalInstr, ProperGate]
  have hms : GatePhysical (mappedSub (HalfConvertOdd.lowCorrectionOddShort convLayoutOdd)
      (convLayoutOdd.low.drop 3) (convLayoutOdd.carry.take 251) convLayoutOdd.cin) := by
    simp only [mappedSub, gatePhysical_append]; exact ⟨⟨hnr, hma⟩, hnr⟩
  have hrot := (rotate_physical convLayoutOdd.word convOdd_word_nodup).2
  have hlb : HalfConvert.lowBit convLayoutOdd = base 2056 := rfl
  simp only [canonOddQ2, HalfConvertOdd.canonicalOdd, gatePhysical_append, hlb]
  refine ⟨⟨⟨⟨?_, hms⟩, ?_⟩, hrot⟩, ?_⟩
  · simp [GatePhysical, PhysicalInstr, ProperGate, convLayoutOdd, base]
  · simp [GatePhysical, PhysicalInstr, ProperGate]
  · simp [GatePhysical, PhysicalInstr, ProperGate, convLayoutOdd, base]

private theorem convOdd_carry251_eq :
    convLayoutOdd.carry.take 251 = wireBlock base 512 248 ++ [base 761, base 762, base 1540] := by
  have hlen : (wireBlock base 512 248).length = 248 := by simp [wireBlock]
  change (wireBlock base 512 248 ++ [base 761, base 762, base 1540, base 1541, base 1026, base 763, base 764]).take 251 = _
  rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen]; rfl

private theorem convOdd_mem_ok (w : Wire)
    (hw : w ∈ convLayoutOdd.word ∨ w ∈ convLayoutOdd.carry.take 251 ∨ w = convLayoutOdd.flag ∨ w = convLayoutOdd.cin) :
    ConvOddWire w := by
  rcases hw with hw | hc | rfl | rfl
  · simp only [BalancedConvert.Layout.word, convLayoutOdd, List.mem_append, wireBlock, List.mem_map,
      List.mem_range'_1, List.mem_singleton] at hw
    rcases hw with ⟨k, hk, rfl⟩ | rfl
    · exact ⟨k, rfl, by omega⟩
    · exact ⟨2311, rfl, by omega⟩
  · rw [convOdd_carry251_eq] at hc
    simp only [List.mem_append, wireBlock, List.mem_map, List.mem_range'_1, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact ⟨k, rfl, by omega⟩
    · exact ⟨761, rfl, by omega⟩
    · exact ⟨762, rfl, by omega⟩
    · exact ⟨1540, rfl, by omega⟩
  · exact ⟨1797, rfl, by omega⟩
  · exact ⟨1027, rfl, by omega⟩

theorem centerOddQ2_wires_ok : ∀ w ∈ wires centerOddQ2, ConvOddWire w := by
  intro w hw
  have len := convLayoutOdd_widths
  apply convOdd_mem_ok
  simp only [centerOddQ2, HalfConvertOdd.centerOdd, wires_append, Finset.mem_union] at hw
  rcases hw with (((h | h) | h) | h) | h
  · have hlb : HalfConvert.lowBit convLayoutOdd ∈ convLayoutOdd.word := by
      simp [BalancedConvert.Layout.word, HalfConvert.lowBit, convLayoutOdd, wireBlock, List.range'_succ]
    simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;> tauto
  · rw [(rotate_wires convLayoutOdd.word).1, if_neg (by simp [BalancedConvert.Layout.word, len.1])] at h
    exact Or.inl (List.mem_toFinset.mp h)
  · have hf : w = convLayoutOdd.flag := by simpa [wires, Instr.wires] using h
    exact Or.inr (Or.inr (Or.inl hf))
  · have hm := mappedAdd_wires_subset _ _ _ _ h
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((hsrc | hlow) | hcar) | rfl
    · exact Or.inr (Or.inr (Or.inl (HalfConvertOdd.lowCorrectionOddShort_sources _ w hsrc)))
    · exact Or.inl (by simp [BalancedConvert.Layout.word, List.mem_of_mem_drop hlow])
    · exact Or.inr (Or.inl hcar)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (by simp [BalancedConvert.Layout.word])
    · exact Or.inl (by simp [BalancedConvert.Layout.word])
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem canonOddQ2_wires_ok : ∀ w ∈ wires canonOddQ2, ConvOddWire w := by
  intro w hw
  have len := convLayoutOdd_widths
  apply convOdd_mem_ok
  simp only [canonOddQ2, HalfConvertOdd.canonicalOdd, wires_append, Finset.mem_union] at hw
  rcases hw with (((h | h) | h) | h) | h
  · simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | (rfl | rfl)
    · exact Or.inl (by simp [BalancedConvert.Layout.word])
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (by simp [BalancedConvert.Layout.word])
  · have hm := mappedSub_wires_subset _ _ _ _ h
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((hsrc | hlow) | hcar) | rfl
    · exact Or.inr (Or.inr (Or.inl (HalfConvertOdd.lowCorrectionOddShort_sources _ w hsrc)))
    · exact Or.inl (by simp [BalancedConvert.Layout.word, List.mem_of_mem_drop hlow])
    · exact Or.inr (Or.inl hcar)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have hf : w = convLayoutOdd.flag := by simpa [wires, Instr.wires] using h
    exact Or.inr (Or.inr (Or.inl hf))
  · rw [(rotate_wires convLayoutOdd.word).2, if_neg (by simp [BalancedConvert.Layout.word, len.1])] at h
    exact Or.inl (List.mem_toFinset.mp h)
  · have hlb : HalfConvert.lowBit convLayoutOdd ∈ convLayoutOdd.word := by
      simp [BalancedConvert.Layout.word, HalfConvert.lowBit, convLayoutOdd, wireBlock, List.range'_succ]
    simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | (rfl | rfl) <;> tauto

/-- Zero-gate Q2 relocation for `jointGD_odd` / `jointD_odd`: moves carries `763, 764` onto clean `516, 2410`. -/
def jointQ2Perm : Equiv.Perm Wire :=
  (Equiv.swap (base 763) (base 516)).trans (Equiv.swap (base 764) (base 2410))

def jointGD_Q2 : Program := renameProgram jointQ2Perm (jointGD_odd p1CellLayout (base 1028) (base 1))
def jointD_Q2 : Program := renameProgram jointQ2Perm (jointD_odd p1CellLayout (base 1028) (base 1))

def JointQ2Wire (w : Wire) : Prop :=
  ∃ i : Nat, w = base i ∧
    ((2056 ≤ i ∧ i < 2312) ∨ (770 ≤ i ∧ i < 1026) ∨
     (512 ≤ i ∧ i < 763 ∧ i ≠ 760) ∨
     i = 1540 ∨ i = 768 ∨ i = 1797 ∨ i = 1027 ∨
     i = 2409 ∨ i = 2410 ∨ i = 1028 ∨ i = 1)

private theorem p1CellLayout_outside (k : Nat) (hk : k = 1028 ∨ k = 1) :
    base k ∉ p1CellLayout.wires := by
  intro hm
  have h1 := (OneBankCell5.mem_ports_wires base (base 2409) (base k)).mp hm
  simp only [List.mem_cons, List.mem_map, base_injective.eq_iff] at h1
  rcases h1 with h | ⟨i, hi, rfl⟩
  · rcases hk with rfl | rfl <;> omega
  · simp only [OneBankCell5.ids, List.mem_append, List.mem_cons, List.not_mem_nil,
      List.mem_range'_1, or_false] at hi
    rcases hk with rfl | rfl <;> omega

theorem jointGD_Q2_counts : toffoliCount jointGD_Q2 = 757 ∧ measurementCount jointGD_Q2 = 501 := by
  rw [jointGD_Q2, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  exact jointGD_odd_counts p1CellLayout (OneBankCell5.ports_widths base (base 2409)) (base 1028) (base 1)

theorem jointD_Q2_counts : toffoliCount jointD_Q2 = 501 ∧ measurementCount jointD_Q2 = 757 := by
  rw [jointD_Q2, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  exact jointD_odd_counts p1CellLayout (OneBankCell5.ports_widths base (base 2409)) (base 1028) (base 1)

theorem jointGD_Q2_slots : gateSlots jointGD_Q2 ≤ 25000 := by
  rw [jointGD_Q2, rename_gateSlots]
  have h := jointGD_odd_slots p1CellLayout (OneBankCell5.ports_widths base (base 2409)) (base 1028) (base 1)
  omega

theorem jointD_Q2_slots : gateSlots jointD_Q2 ≤ 25000 := by
  rw [jointD_Q2, rename_gateSlots]
  have h := jointD_odd_slots p1CellLayout (OneBankCell5.ports_widths base (base 2409)) (base 1028) (base 1)
  omega

theorem jointGD_Q2_physical : GatePhysical jointGD_Q2 :=
  gatePhysical_rename jointQ2Perm jointQ2Perm.injective _
    (jointGD_odd_physical p1CellLayout (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup
      (base 1028) (base 1) (p1CellLayout_outside 1028 (Or.inl rfl)) (p1CellLayout_outside 1 (Or.inr rfl))
      (by decide))

theorem jointD_Q2_physical : GatePhysical jointD_Q2 :=
  gatePhysical_rename jointQ2Perm jointQ2Perm.injective _
    (jointD_odd_physical p1CellLayout (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup
      (base 1028) (base 1) (p1CellLayout_outside 1028 (Or.inl rfl)) (p1CellLayout_outside 1 (Or.inr rfl))
      (by decide))

private theorem p1_cLo_eq : cLo p1CellLayout = base 516 := by
  unfold cLo p1CellLayout OneBankCell5.ports
  simp only [wireBlock, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp : 4 < (List.range' 512 253).map base |>.length),
    List.getElem?_map, List.getElem?_range' (by decide : 4 < 253)]
  rfl

private theorem p1_c248_eq : cAt p1CellLayout 248 = base 760 := by
  unfold cAt p1CellLayout OneBankCell5.ports
  simp only [wireBlock, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp : 248 < (List.range' 512 253).map base |>.length),
    List.getElem?_map, List.getElem?_range' (by decide : 248 < 253)]
  rfl

private theorem p1_cHi_eq : cHi p1CellLayout = base 1541 := by
  unfold cHi p1CellLayout OneBankCell5.ports
  have hle : ((List.range' 512 253).map base).length ≤ 254 := by simp
  simp only [wireBlock, List.getD_eq_getElem?_getD, List.getElem?_append_right hle,
    List.length_map, List.length_range']
  rfl

private theorem jointQ2Perm_apply_of_oddJointSites (a : Wire)
    (ha : a ∈ oddJointSites p1CellLayout (base 1028) (base 1)) :
    JointQ2Wire (jointQ2Perm a) := by
  have av := cleanCarries_avoid p1CellLayout (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup
  rw [p1_cLo_eq, p1_c248_eq, p1_cHi_eq] at av
  have h516_ok : JointQ2Wire (base 516) := ⟨516, rfl, by omega⟩
  have h2410_ok : JointQ2Wire (base 2410) := ⟨2410, rfl, by omega⟩
  have ha_ne_516_2410 : a ≠ base 516 ∧ a ≠ base 2410 := by
    simp only [oddJointSites, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    have hnot (t : Nat) (ht : t = 516 ∨ t = 2410) : a ≠ base t := by
      intro he; subst he
      rcases ha with ((h | h) | h) | h | h | h | h | h | h
      · have hr : p1CellLayout.r = wireBlock base 2056 256 := (OneBankCell5.ports_r base (base 2409)).trans (balancedSharedPorts_r base (base 2409))
        rw [hr] at h; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at h
        rcases ht with rfl | rfl <;> omega
      · have hy : p1CellLayout.y = wireBlock base 770 256 := (OneBankCell5.ports_y base (base 2409)).trans (balancedSharedPorts_y base (base 2409))
        rw [hy] at h; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at h
        rcases ht with rfl | rfl <;> omega
      · rcases ht with rfl | rfl
        · exact av.1 h
        · have hsub := (cleanCarries_sublist p1CellLayout (OneBankCell5.ports_widths base (base 2409))).subset h
          simp only [p1CellLayout, OneBankCell5.ports, List.mem_append, wireBlock, List.mem_map,
            List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false, base_injective.eq_iff] at hsub
          rcases hsub with ⟨k, hk, he⟩ | hsub <;> omega
      all_goals
        simp only [p1CellLayout, OneBankCell5.ports, base_injective.eq_iff] at h
        rcases ht with rfl | rfl <;> omega
    exact ⟨hnot 516 (Or.inl rfl), hnot 2410 (Or.inr rfl)⟩
  by_cases h763 : a = base 763
  · subst h763
    have he : jointQ2Perm (base 763) = base 516 := by
      simp only [jointQ2Perm, Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [he]; exact h516_ok
  · by_cases h764 : a = base 764
    · subst h764
      have he : jointQ2Perm (base 764) = base 2410 := by
        simp only [jointQ2Perm, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (show base 764 ≠ base 763 by decide) (show base 764 ≠ base 516 by decide),
            Equiv.swap_apply_left]
      rw [he]; exact h2410_ok
    · have hfix : jointQ2Perm a = a := by
        simp only [jointQ2Perm, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne h763 ha_ne_516_2410.1,
            Equiv.swap_apply_of_ne_of_ne h764 ha_ne_516_2410.2]
      rw [hfix]
      simp only [oddJointSites, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with ((h | h) | h) | rfl | rfl | rfl | rfl | rfl | rfl
      · have hr : p1CellLayout.r = wireBlock base 2056 256 := (OneBankCell5.ports_r base (base 2409)).trans (balancedSharedPorts_r base (base 2409))
        rw [hr] at h; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; rw [List.mem_range'_1] at hk
        exact ⟨k, rfl, by omega⟩
      · have hy : p1CellLayout.y = wireBlock base 770 256 := (OneBankCell5.ports_y base (base 2409)).trans (balancedSharedPorts_y base (base 2409))
        rw [hy] at h; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; rw [List.mem_range'_1] at hk
        exact ⟨k, rfl, by omega⟩
      · have h254 := cleanCarries_mem_take254 p1CellLayout (OneBankCell5.ports_widths base (base 2409)) a h
        have htk : p1CellLayout.carry.take 254 = wireBlock base 512 253 ++ [base 1540] := by
          have hlen : (wireBlock base 512 253).length = 253 := by simp [wireBlock]
          change (wireBlock base 512 253 ++ [base 1540, base 1541, base 1026]).take 254 = _
          rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen]; rfl
        rw [htk] at h254
        simp only [List.mem_append, wireBlock, List.mem_map, List.mem_range'_1, List.mem_singleton] at h254
        rcases h254 with ⟨k, hk, rfl⟩ | rfl
        · have hk760 : k ≠ 760 := fun e => av.2.1 (e ▸ h)
          have hk763 : k ≠ 763 := fun e => h763 (e ▸ rfl)
          have hk764 : k ≠ 764 := fun e => h764 (e ▸ rfl)
          exact ⟨k, rfl, by omega⟩
        · exact ⟨1540, rfl, by omega⟩
      · exact ⟨768, rfl, by omega⟩
      · exact ⟨1797, rfl, by omega⟩
      · exact ⟨1027, rfl, by omega⟩
      · exact ⟨2409, rfl, by omega⟩
      · exact ⟨1028, rfl, by omega⟩
      · exact ⟨1, rfl, by omega⟩

theorem jointGD_Q2_wires_ok : ∀ w ∈ wires jointGD_Q2, JointQ2Wire w := by
  intro w hw
  rw [jointGD_Q2, renameProgram_support] at hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
  exact jointQ2Perm_apply_of_oddJointSites a
    (jointGD_odd_sites p1CellLayout (OneBankCell5.ports_widths base (base 2409)) (base 1028) (base 1) ha)

theorem jointD_Q2_wires_ok : ∀ w ∈ wires jointD_Q2, JointQ2Wire w := by
  intro w hw
  rw [jointD_Q2, renameProgram_support] at hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
  exact jointQ2Perm_apply_of_oddJointSites a
    (jointD_odd_sites p1CellLayout (OneBankCell5.ports_widths base (base 2409)) (base 1028) (base 1) ha)

private theorem pull_swap_clean (a b : Wire) (s : State) (ha : s.basis a = false) (hb : s.basis b = false) :
    pullState (Equiv.swap a b) s = s := by
  apply State.extensionality
  · rfl
  · funext q
    change s.basis (Equiv.swap a b q) = s.basis q
    by_cases h1 : q = a
    · subst h1; rw [Equiv.swap_apply_left, hb, ha]
    · by_cases h2 : q = b
      · subst h2; rw [Equiv.swap_apply_right, ha, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem run_rename_swap_clean (a b : Wire) (P : Program) (s : State) (m : List Bool)
    (ha : s.basis a = false) (hb : s.basis b = false)
    (oa : (run P m s).basis a = false) (ob : (run P m s).basis b = false) :
    run (renameProgram (Equiv.swap a b) P) m s = run P m s := by
  have eq := ECDSAAdd.run_rename (Equiv.swap a b) (Equiv.swap a b).injective P m s
  rw [pull_swap_clean a b s ha hb, ← pull_swap_clean a b (run P m s) oa ob] at eq
  have h := congrArg (pullState (Equiv.swap a b)) eq
  have inv (t : State) : pullState (Equiv.swap a b) (pullState (Equiv.swap a b) t) = t := by
    apply State.extensionality; · rfl
    · funext q; change t.basis (Equiv.swap a b (Equiv.swap a b q)) = t.basis q; rw [Equiv.swap_apply_self]
  simpa only [inv] using h

private theorem p1Cell_clean_mem (k : Nat) (hk : k = 763 ∨ k = 516 ∨ k = 764) :
    base k ∈ BalancedCircuit.work p1CellLayout := by
  rw [OneBankCell5.ports_work]
  apply List.mem_map.mpr; refine ⟨k, ?_, rfl⟩
  simp only [OneBankCell5.workIds, List.mem_append, List.mem_cons, List.not_mem_nil,
    List.mem_range'_1, or_false]
  rcases hk with rfl | rfl | rfl <;> omega

private theorem p1Cell_not_ry (k : Nat) (hk : k = 763 ∨ k = 516 ∨ k = 764 ∨ k = 2410) :
    base k ∉ p1CellLayout.r ∧ base k ∉ p1CellLayout.y := by
  have hr : p1CellLayout.r = wireBlock base 2056 256 :=
    (OneBankCell5.ports_r base (base 2409)).trans (balancedSharedPorts_r base (base 2409))
  have hy : p1CellLayout.y = wireBlock base 770 256 :=
    (OneBankCell5.ports_y base (base 2409)).trans (balancedSharedPorts_y base (base 2409))
  rw [hr, hy]
  constructor
  · intro hm; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at hm
    rcases hk with rfl | rfl | rfl | rfl <;> omega
  · intro hm; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at hm
    rcases hk with rfl | rfl | rfl | rfl <;> omega

theorem jointGD_Q2_pair (origin : BasisState)
    (clean : ∀ q ∈ BalancedCircuit.work p1CellLayout, origin q = false)
    (hsign : origin (base 2409) = false) (h2410 : origin (base 2410) = false) (Z : Fp) :
    Triple (PairFrame p1CellLayout.r p1CellLayout.y origin (oddWord Z) 0) jointGD_Q2
      (PairFrame p1CellLayout.r p1CellLayout.y origin
        (oddWord ((if origin (base 1028) && !origin (base 1) then -Z else Z) / 2))
        (oddWord (if origin (base 1028) then Z else 0))) := by
  have hbase := jointGD_odd_pair p1CellLayout (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup
    (base 1028) (base 1) (p1CellLayout_outside 1028 (Or.inl rfl)) (p1CellLayout_outside 1 (Or.inr rfl))
    (by decide) origin clean hsign Z
  intro s m hs
  have hout := hbase s m hs
  have hb (k : Nat) (hk : k = 763 ∨ k = 516 ∨ k = 764 ∨ k = 2410) :
      s.basis (base k) = false ∧ (run (jointGD_odd p1CellLayout (base 1028) (base 1)) m s).basis (base k) = false := by
    have nr := p1Cell_not_ry k hk
    have ho : origin (base k) = false := by
      rcases hk with rfl | rfl | rfl | rfl
      · exact clean _ (p1Cell_clean_mem 763 (Or.inl rfl))
      · exact clean _ (p1Cell_clean_mem 516 (Or.inr (Or.inl rfl)))
      · exact clean _ (p1Cell_clean_mem 764 (Or.inr (Or.inr rfl)))
      · exact h2410
    exact ⟨(hs.2.2 _ nr.1 nr.2).trans ho, (hout.2.2.2 _ nr.1 nr.2).trans ho⟩
  have hcomp : jointGD_Q2 =
      renameProgram (Equiv.swap (base 764) (base 2410))
        (renameProgram (Equiv.swap (base 763) (base 516)) (jointGD_odd p1CellLayout (base 1028) (base 1))) := by
    rw [jointGD_Q2, jointQ2Perm, ECDSAAdd.renameProgram_comp]
    rfl
  rw [hcomp]
  have h1 := run_rename_swap_clean (base 763) (base 516) (jointGD_odd p1CellLayout (base 1028) (base 1)) s m
    (hb 763 (Or.inl rfl)).1 (hb 516 (Or.inr (Or.inl rfl))).1
    (hb 763 (Or.inl rfl)).2 (hb 516 (Or.inr (Or.inl rfl))).2
  have h2 := run_rename_swap_clean (base 764) (base 2410)
    (renameProgram (Equiv.swap (base 763) (base 516)) (jointGD_odd p1CellLayout (base 1028) (base 1))) s m
    (hb 764 (Or.inr (Or.inr (Or.inl rfl)))).1 (hb 2410 (Or.inr (Or.inr (Or.inr rfl)))).1
    (h1.symm ▸ (hb 764 (Or.inr (Or.inr (Or.inl rfl)))).2)
    (h1.symm ▸ (hb 2410 (Or.inr (Or.inr (Or.inr rfl)))).2)
  rw [h2, h1]; exact hout

theorem jointD_Q2_pair (origin : BasisState)
    (clean : ∀ q ∈ BalancedCircuit.work p1CellLayout, origin q = false)
    (hsign : origin (base 2409) = false) (h2410 : origin (base 2410) = false) (Z : Fp) :
    Triple (PairFrame p1CellLayout.r p1CellLayout.y origin
      (oddWord ((if origin (base 1028) && !origin (base 1) then -Z else Z) / 2))
      (oddWord (if origin (base 1028) then Z else 0))) jointD_Q2
      (PairFrame p1CellLayout.r p1CellLayout.y origin (oddWord Z) 0) := by
  have hbase := jointD_odd_pair p1CellLayout (OneBankCell5.ports_widths base (base 2409)) p1CellLayout_nodup
    (base 1028) (base 1) (p1CellLayout_outside 1028 (Or.inl rfl)) (p1CellLayout_outside 1 (Or.inr rfl))
    (by decide) origin clean hsign Z
  intro s m hs
  have hout := hbase s m hs
  have hb (k : Nat) (hk : k = 763 ∨ k = 516 ∨ k = 764 ∨ k = 2410) :
      s.basis (base k) = false ∧ (run (jointD_odd p1CellLayout (base 1028) (base 1)) m s).basis (base k) = false := by
    have nr := p1Cell_not_ry k hk
    have ho : origin (base k) = false := by
      rcases hk with rfl | rfl | rfl | rfl
      · exact clean _ (p1Cell_clean_mem 763 (Or.inl rfl))
      · exact clean _ (p1Cell_clean_mem 516 (Or.inr (Or.inl rfl)))
      · exact clean _ (p1Cell_clean_mem 764 (Or.inr (Or.inr rfl)))
      · exact h2410
    exact ⟨(hs.2.2 _ nr.1 nr.2).trans ho, (hout.2.2.2 _ nr.1 nr.2).trans ho⟩
  have hcomp : jointD_Q2 =
      renameProgram (Equiv.swap (base 764) (base 2410))
        (renameProgram (Equiv.swap (base 763) (base 516)) (jointD_odd p1CellLayout (base 1028) (base 1))) := by
    rw [jointD_Q2, jointQ2Perm, ECDSAAdd.renameProgram_comp]
    rfl
  rw [hcomp]
  have h1 := run_rename_swap_clean (base 763) (base 516) (jointD_odd p1CellLayout (base 1028) (base 1)) s m
    (hb 763 (Or.inl rfl)).1 (hb 516 (Or.inr (Or.inl rfl))).1
    (hb 763 (Or.inl rfl)).2 (hb 516 (Or.inr (Or.inl rfl))).2
  have h2 := run_rename_swap_clean (base 764) (base 2410)
    (renameProgram (Equiv.swap (base 763) (base 516)) (jointD_odd p1CellLayout (base 1028) (base 1))) s m
    (hb 764 (Or.inr (Or.inr (Or.inl rfl)))).1 (hb 2410 (Or.inr (Or.inr (Or.inr rfl)))).1
    (h1.symm ▸ (hb 764 (Or.inr (Or.inr (Or.inl rfl)))).2)
    (h1.symm ▸ (hb 2410 (Or.inr (Or.inr (Or.inr rfl)))).2)
  rw [h2, h1]; exact hout

end ECDSAAdd.Entrant.JointOdd1588
end

end JointOddSection

/-! ### OddSegment -/
section OddSegmentSection

/-
Odd-word Skywalk field-segment replay (`P1Life` `1,017`-Toffoli half-steps,
`JointOdd1588` joint first-packet steps, `HalfConvertOdd` `251`-Toffoli endpoints,
`G0CarryLoan5` and `FourScratchWindow` retiring `base 760` and `base 768`).
Derived from public Apache-2.0 `ecdsafail-lean` for `cryptography.consulting`.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ShorECDLP.Entrant.OddSegment

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge ECDSAAdd.Baselines
open ECDSAAdd.Secp256k1 ECDSAAdd.RecordedQuantum
open ECDSAAdd.Frontier ECDSAAdd.Entrant
open BalancedCircuit BalancedField MappedCompressed CompressedFieldSupport JointOdd1588

private theorem base_ne (a b : Nat) (h : a ≠ b) : base a ≠ base b :=
  fun e => h (base_injective e)

private theorem base_pool_nodup : (skywalkPoolWires base).Nodup :=
  skywalkShared_integer_nodup base LaneA.laneLogical_config.1

private theorem packetMap0_inj : Function.Injective (History5.historyMap base 0) :=
  History5.historyMap_injective base base_pool_nodup 0 (by decide)

/-! ### 1. Wire predicates (`Avoid8`, `SegNo2400`) and shared permutations -/

/-- The eight retired/avoided logical base wires (`760, 763..768, 2312`). -/
def Avoid8 (w : Wire) : Prop :=
  (w ≠ base 765 ∧ w ≠ base 766 ∧ w ≠ base 767 ∧ w ≠ base 2312) ∧
  w ≠ base 763 ∧ w ≠ base 764 ∧ w ≠ base 760 ∧ w ≠ base 768

def segNo2400 : Finset Wire := OB5Support.segSites.erase (base 2400)

theorem base_avoid8 (k : Nat)
    (hk : k ≠ 760 ∧ k ≠ 763 ∧ k ≠ 764 ∧ k ≠ 765 ∧ k ≠ 766 ∧ k ≠ 767 ∧ k ≠ 768 ∧ k ≠ 2312) :
    Avoid8 (base k) :=
  ⟨⟨base_ne k 765 hk.2.2.2.1, base_ne k 766 hk.2.2.2.2.1,
    base_ne k 767 hk.2.2.2.2.2.1, base_ne k 2312 hk.2.2.2.2.2.2.2⟩,
   base_ne k 763 hk.2.1, base_ne k 764 hk.2.2.1,
   base_ne k 760 hk.1, base_ne k 768 hk.2.2.2.2.2.2.1⟩

theorem base_mem_segNo2400 (k : Nat)
    (hk : k < 511 ∨ (512 ≤ k ∧ k < 515) ∨ (717 ≤ k ∧ k < 769) ∨
          (770 ≤ k ∧ k < 1285) ∨ k = 1540 ∨ k = 1541 ∨
          (1543 ≤ k ∧ k < 1798) ∨ (2056 ≤ k ∧ k < 2313) ∨ k = 2409 ∨ k = 2410) :
    base k ∈ segNo2400 := by
  rw [segNo2400, Finset.mem_erase]
  refine ⟨base_ne k 2400 (by omega), ?_⟩
  apply List.mem_toFinset.mpr; apply List.mem_map.mpr
  refine ⟨k, ?_, rfl⟩
  simp only [OB5Support.segIndices, List.mem_append, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false]
  omega

/-- Logical wire invariant before `OB5.sig 511`: all indices stay inside the pre-`sig 511`
    band, avoiding `2400`, `1541`, `1026`, `511`, `1538`, `1539`, `1542`, and all of `Avoid8`. -/
def PreSigOk (w : Wire) : Prop :=
  ∃ k : Nat, w = base k ∧
    (k < 511 ∨ (512 ≤ k ∧ k < 515) ∨ (717 ≤ k ∧ k < 763 ∧ k ≠ 760) ∨
     (770 ≤ k ∧ k < 1538 ∧ k ≠ 1026) ∨ k = 1540 ∨ k = 1797 ∨
     (2056 ≤ k ∧ k < 2312) ∨ k = 2409 ∨ k = 2410)

theorem sig511_preSigOk {w : Wire} (hw : PreSigOk w) :
    OB5.sig 511 w ∈ segNo2400 ∧ Avoid8 (OB5.sig 511 w) ∧
    OB5.sig 511 w ≠ base 1541 ∧ OB5.sig 511 w ≠ base 1026 := by
  obtain ⟨k, rfl, hk⟩ := hw
  rw [OB5.sig_base 511 k (by decide)]
  split_ifs with h
  · refine ⟨base_mem_segNo2400 (3081 - k) (by omega), base_avoid8 (3081 - k) (by omega),
      base_ne (3081 - k) 1541 (by omega), base_ne (3081 - k) 1026 (by omega)⟩
  · refine ⟨base_mem_segNo2400 k (by omega), base_avoid8 k (by omega),
      base_ne k 1541 (by omega), base_ne k 1026 (by omega)⟩

theorem sig511_preSigOk_no510 {w : Wire} (hw : PreSigOk w) (h510 : w ≠ base 510) :
    OB5.sig 511 w ≠ base 510 := by
  obtain ⟨k, rfl, hk⟩ := hw
  have hk510 : k ≠ 510 := fun e => h510 (congrArg base e)
  rw [OB5.sig_base 511 k (by decide)]
  split_ifs with h <;> exact base_ne _ 510 (by omega)

/-- Permutation `borrow`: loans `base 0` to replace retired `base 768`. -/
def borrow : Equiv.Perm Wire := Equiv.swap (base 768) (base 0)

/-- The 8 payload wires of packet 0 (all non-hole wires in `History5.historyMap base 0`). -/
def payload0 (i : Fin 8) : Wire :=
  match i.val with
  | 0 => base 0
  | 1 => base 1028
  | 2 => base 1
  | 3 => base 1029
  | 4 => base 2
  | 5 => base 3
  | 6 => base 1031
  | _ => base 4

/-- Zero-gate Q2 cell permutation: binds sign `2409 ↦ g`, eff `2410 ↦ sw`,
    and relocates carry bits `764 ↦ 2409`, `763 ↦ 2410`. -/
def cellPermQ2 (g sw : Wire) : Equiv.Perm Wire :=
  ((Equiv.swap (base 764) (base 2409)).trans (Equiv.swap (base 763) (base 2410))).trans
    ((Equiv.swap g (base 764)).trans (Equiv.swap sw (base 763)))

/-- Zero-gate Q2 endpoint permutation: binds sign `2409 ↦ 510`,
    and relocates carry bits `764 ↦ 2409`, `763 ↦ 2410`. -/
def endPermQ2 : Equiv.Perm Wire :=
  ((Equiv.swap (base 764) (base 2409)).trans (Equiv.swap (base 763) (base 2410))).trans
    (Equiv.swap (base 510) (base 764))

theorem cellPermQ2_eval (g sw : Wire) (hgw : g ≠ sw)
    (hg : g ≠ base 763 ∧ g ≠ base 764 ∧ g ≠ base 2409 ∧ g ≠ base 2410)
    (hsw : sw ≠ base 763 ∧ sw ≠ base 764 ∧ sw ≠ base 2409 ∧ sw ≠ base 2410) :
    cellPermQ2 g sw (base 2409) = g ∧
    cellPermQ2 g sw (base 2410) = sw ∧
    cellPermQ2 g sw (base 764) = base 2409 ∧
    cellPermQ2 g sw (base 763) = base 2410 ∧
    cellPermQ2 g sw g = base 764 ∧
    cellPermQ2 g sw sw = base 763 ∧
    (∀ u, u ≠ g → u ≠ sw → u ≠ base 763 → u ≠ base 764 → u ≠ base 2409 → u ≠ base 2410 →
      cellPermQ2 g sw u = u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [cellPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_right (base 764) (base 2409),
        Equiv.swap_apply_of_ne_of_ne (base_ne 764 763 (by omega)) (base_ne 764 2410 (by omega)),
        Equiv.swap_apply_right g (base 764), Equiv.swap_apply_of_ne_of_ne hgw hg.1]
  · simp only [cellPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (base_ne 2410 764 (by omega)) (base_ne 2410 2409 (by omega)),
        Equiv.swap_apply_right (base 763) (base 2410),
        Equiv.swap_apply_of_ne_of_ne hg.1.symm (base_ne 763 764 (by omega)),
        Equiv.swap_apply_right sw (base 763)]
  · simp only [cellPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_left (base 764) (base 2409),
        Equiv.swap_apply_of_ne_of_ne (base_ne 2409 763 (by omega)) (base_ne 2409 2410 (by omega)),
        Equiv.swap_apply_of_ne_of_ne hg.2.2.1.symm (base_ne 2409 764 (by omega)),
        Equiv.swap_apply_of_ne_of_ne hsw.2.2.1.symm (base_ne 2409 763 (by omega))]
  · simp only [cellPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (base_ne 763 764 (by omega)) (base_ne 763 2409 (by omega)),
        Equiv.swap_apply_left (base 763) (base 2410),
        Equiv.swap_apply_of_ne_of_ne hg.2.2.2.symm (base_ne 2410 764 (by omega)),
        Equiv.swap_apply_of_ne_of_ne hsw.2.2.2.symm (base_ne 2410 763 (by omega))]
  · simp only [cellPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hg.2.1 hg.2.2.1,
        Equiv.swap_apply_of_ne_of_ne hg.1 hg.2.2.2,
        Equiv.swap_apply_left g (base 764),
        Equiv.swap_apply_of_ne_of_ne hsw.2.1.symm (base_ne 764 763 (by omega))]
  · simp only [cellPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hsw.2.1 hsw.2.2.1,
        Equiv.swap_apply_of_ne_of_ne hsw.1 hsw.2.2.2,
        Equiv.swap_apply_of_ne_of_ne hgw.symm hsw.2.1,
        Equiv.swap_apply_left sw (base 763)]
  · intro u hug hus hu763 hu764 hu2409 hu2410
    simp only [cellPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hu764 hu2409, Equiv.swap_apply_of_ne_of_ne hu763 hu2410,
        Equiv.swap_apply_of_ne_of_ne hug hu764, Equiv.swap_apply_of_ne_of_ne hus hu763]

theorem endPermQ2_eval :
    endPermQ2 (base 2409) = base 510 ∧
    endPermQ2 (base 764) = base 2409 ∧
    endPermQ2 (base 510) = base 764 ∧
    endPermQ2 (base 763) = base 2410 ∧
    endPermQ2 (base 2410) = base 763 ∧
    (∀ u, u ≠ base 510 → u ≠ base 763 → u ≠ base 764 → u ≠ base 2409 → u ≠ base 2410 →
      endPermQ2 u = u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [endPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_right (base 764) (base 2409),
        Equiv.swap_apply_of_ne_of_ne (base_ne 764 763 (by omega)) (base_ne 764 2410 (by omega)),
        Equiv.swap_apply_right (base 510) (base 764)]
  · simp only [endPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_left (base 764) (base 2409),
        Equiv.swap_apply_of_ne_of_ne (base_ne 2409 763 (by omega)) (base_ne 2409 2410 (by omega)),
        Equiv.swap_apply_of_ne_of_ne (base_ne 2409 510 (by omega)) (base_ne 2409 764 (by omega))]
  · simp only [endPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (base_ne 510 764 (by omega)) (base_ne 510 2409 (by omega)),
        Equiv.swap_apply_of_ne_of_ne (base_ne 510 763 (by omega)) (base_ne 510 2410 (by omega)),
        Equiv.swap_apply_left (base 510) (base 764)]
  · simp only [endPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (base_ne 763 764 (by omega)) (base_ne 763 2409 (by omega)),
        Equiv.swap_apply_left (base 763) (base 2410),
        Equiv.swap_apply_of_ne_of_ne (base_ne 2410 510 (by omega)) (base_ne 2410 764 (by omega))]
  · simp only [endPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (base_ne 2410 764 (by omega)) (base_ne 2410 2409 (by omega)),
        Equiv.swap_apply_right (base 763) (base 2410),
        Equiv.swap_apply_of_ne_of_ne (base_ne 763 510 (by omega)) (base_ne 763 764 (by omega))]
  · intro u hu510 hu763 hu764 hu2409 hu2410
    simp only [endPermQ2, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hu764 hu2409, Equiv.swap_apply_of_ne_of_ne hu763 hu2410,
        Equiv.swap_apply_of_ne_of_ne hu510 hu764]

/-! ### 2. `FourScratchWindow`: clears `base 0` for borrowing `base 768` (`6 + 7 = 13 T`) -/

section FourScratchWindow
open FourScratchPrefix

def fsLabel (q : Nat) : Wire :=
  if h : q < 10 then History5.historyMap base 0 ⟨q, h⟩
  else if q = 10 then base 1035 else base 1037

def fsPull (s : State) : State := ⟨s.phase, fun q => s.basis (fsLabel q)⟩
def fsPrefix : Program := renameProgram fsLabel V
def fsClear : Program := renameProgram fsLabel clearV
def fsUnprefix : Program := renameProgram fsLabel invV
def FsClean (s : State) : Prop := Holes (fsPull s).basis

theorem fsLabel_inj : ∀ a ∈ Finset.range 12, ∀ b ∈ Finset.range 12, fsLabel a = fsLabel b → a = b := by
  have finite : ∀ a b : Fin 12, fsLabel a = fsLabel b → a = b := by decide +kernel
  intro a ha b hb eq
  exact congrArg Fin.val (finite ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq)

theorem fs_supports :
    wires fsPrefix = (Finset.range 12).image fsLabel ∧
    wires fsClear = (Finset.range 12).image fsLabel ∧
    wires fsUnprefix = (Finset.range 12).image fsLabel := by
  have h := FourScratchPrefix.support_exact
  simp only [fsPrefix, fsClear, fsUnprefix, renameProgram_support, h.1, h.2.1, h.2.2, and_self]

private theorem fs_mapped_run (P : Program) (hs : wires P ⊆ Finset.range 12) (s : State) (m : List Bool) :
    (run (renameProgram fsLabel P) m s).phase = (run P m (fsPull s)).phase ∧
    ∀ q < 12, (run (renameProgram fsLabel P) m s).basis (fsLabel q) = (run P m (fsPull s)).basis q := by
  have h := run_rename_pool fsLabel (Finset.range 12) fsLabel_inj P hs m (fsPull s) s rfl (fun _ _ => rfl)
  exact ⟨h.1, fun q hq => h.2 q (Finset.mem_range.mpr hq)⟩

theorem fsPrefix_phase (s : State) (m : List Bool) (clean : FsClean s) :
    (run fsPrefix m s).phase = s.phase :=
  (fs_mapped_run V support.1 s m).1.trans (V_spec (fsPull s) m clean).1

theorem fsPrefix_clean (s : State) (m : List Bool) (clean : FsClean s) :
    FsClean (run fsPrefix m s) := by
  have h := (V_spec (fsPull s) m clean).2.1
  have mapped := (fs_mapped_run V support.1 s m).2
  exact ⟨(mapped 5 (by decide)).trans h.1, (mapped 9 (by decide)).trans h.2.1,
    (mapped 10 (by decide)).trans h.2.2.1, (mapped 11 (by decide)).trans h.2.2.2⟩

theorem fs_roundtrip (s : State) (m n : List Bool) (clean : FsClean s)
    (member : Prefix1590Codec.codeOf (fsPull s).basis ∈ Prefix1590Codec.canonicalCodes) :
    run fsUnprefix n (run fsPrefix m s) = s := by
  have a := run_rename_pool fsLabel (Finset.range 12) fsLabel_inj V support.1 m (fsPull s) s rfl (fun _ _ => rfl)
  have b := run_rename_pool fsLabel (Finset.range 12) fsLabel_inj invV support.2.2 n
    (run V m (fsPull s)) (run fsPrefix m s) a.1.symm (fun q h => (a.2 q h).symm)
  have inv := invV_V (fsPull s) m n clean member
  apply State.extensionality
  · exact b.1.trans ((congrArg State.phase inv).trans rfl)
  · funext q
    by_cases h : q ∈ (Finset.range 12).image fsLabel
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (b.2 i hi).trans (congrArg (fun u : State => u.basis i) inv)
    · exact (run_rename_pool_outside fsLabel (Finset.range 12) invV support.2.2 n
        (run fsPrefix m s) q h).trans
        (run_rename_pool_outside fsLabel (Finset.range 12) V support.1 m s q h)

theorem fsPrefix_zero (s : State) (m : List Bool) (clean : FsClean s)
    (member : Prefix1590Codec.codeOf (fsPull s).basis ∈ Prefix1590Codec.canonicalCodes) :
    (run fsPrefix m s).basis (base 0) = false :=
  ((fs_mapped_run V support.1 s m).2 0 (by decide)).trans ((V_spec (fsPull s) m clean).2.2 member)

theorem fsClear_eq (s : State) (m n : List Bool) (clean : FsClean s)
    (member : Prefix1590Codec.codeOf (fsPull s).basis ∈ Prefix1590Codec.canonicalCodes) :
    run fsClear m s = run fsPrefix n s := by
  have eq := clearV_eq (fsPull s) m n clean member
  have a := fs_mapped_run clearV support.2.1 s m
  have b := fs_mapped_run V support.1 s n
  apply State.extensionality
  · exact a.1.trans ((congrArg State.phase eq).trans b.1.symm)
  · funext q
    by_cases h : q ∈ (Finset.range 12).image fsLabel
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (a.2 i (Finset.mem_range.mp hi)).trans
        ((congrArg (fun t : State => t.basis i) eq).trans (b.2 i (Finset.mem_range.mp hi)).symm)
    · exact (run_rename_pool_outside fsLabel (Finset.range 12) clearV support.2.1 m s q h).trans
        (run_rename_pool_outside fsLabel (Finset.range 12) V support.1 n s q h).symm

private def physicalBool : Instr → Bool
  | .X _ => true
  | .CX c t => decide (c ≠ t)
  | .CCX a b t => decide (a ≠ t ∧ b ≠ t)
  | .measureX _ _ _ => true

private theorem physical_of_all (P : Program) (finite : P.all physicalBool = true) : GatePhysical P := by
  intro i hi
  have h := List.all_eq_true.mp finite i hi
  cases i <;> simp_all [physicalBool, RecordedQuantum.PhysicalInstr, ProperGate]

theorem fs_physical : GatePhysical fsPrefix ∧ GatePhysical fsClear ∧ GatePhysical fsUnprefix := by
  have h : GatePhysical V ∧ GatePhysical clearV ∧ GatePhysical invV :=
    ⟨physical_of_all V (by decide +kernel),
     physical_of_all clearV (by decide +kernel),
     physical_of_all invV (by decide +kernel)⟩
  exact ⟨gatePhysical_rename_support _ _ (fun a ha b hb eq =>
      fsLabel_inj a (support.1 ha) b (support.1 hb) eq) h.1,
    gatePhysical_rename_support _ _ (fun a ha b hb eq =>
      fsLabel_inj a (support.2.1 ha) b (support.2.1 hb) eq) h.2.1,
    gatePhysical_rename_support _ _ (fun a ha b hb eq =>
      fsLabel_inj a (support.2.2 ha) b (support.2.2 hb) eq) h.2.2⟩

theorem fs_counts :
    toffoliCount fsPrefix = 7 ∧ toffoliCount fsClear = 6 ∧ toffoliCount fsUnprefix = 7 ∧
    measurementCount fsPrefix = 5 ∧ measurementCount fsClear = 6 ∧ measurementCount fsUnprefix = 5 := by
  simpa only [fsPrefix, fsClear, fsUnprefix, renameProgram_counts] using FourScratchPrefix.counts

theorem fs_slots : gateSlots fsClear ≤ 500 ∧ gateSlots fsUnprefix ≤ 500 := by
  have h1 : gateSlots clearV ≤ 500 := by decide +kernel
  have h2 : gateSlots invV ≤ 500 := by decide +kernel
  simpa only [fsClear, fsUnprefix, rename_gateSlots] using And.intro h1 h2

theorem fs_wires_preSigOk :
    (∀ w ∈ wires fsClear, PreSigOk w ∧ w ≠ base 510) ∧
    (∀ w ∈ wires fsUnprefix, PreSigOk w ∧ w ≠ base 510) := by
  have hfin : ∀ r : Fin 12, PreSigOk (fsLabel r.val) ∧ fsLabel r.val ≠ base 510 := by
    intro r; fin_cases r
    · exact ⟨⟨0, rfl, by omega⟩, base_ne 0 510 (by omega)⟩
    · exact ⟨⟨1028, rfl, by omega⟩, base_ne 1028 510 (by omega)⟩
    · exact ⟨⟨1, rfl, by omega⟩, base_ne 1 510 (by omega)⟩
    · exact ⟨⟨1029, rfl, by omega⟩, base_ne 1029 510 (by omega)⟩
    · exact ⟨⟨2, rfl, by omega⟩, base_ne 2 510 (by omega)⟩
    · exact ⟨⟨1030, rfl, by omega⟩, base_ne 1030 510 (by omega)⟩
    · exact ⟨⟨3, rfl, by omega⟩, base_ne 3 510 (by omega)⟩
    · exact ⟨⟨1031, rfl, by omega⟩, base_ne 1031 510 (by omega)⟩
    · exact ⟨⟨4, rfl, by omega⟩, base_ne 4 510 (by omega)⟩
    · exact ⟨⟨1032, rfl, by omega⟩, base_ne 1032 510 (by omega)⟩
    · exact ⟨⟨1035, rfl, by omega⟩, base_ne 1035 510 (by omega)⟩
    · exact ⟨⟨1037, rfl, by omega⟩, base_ne 1037 510 (by omega)⟩
  constructor <;> intro w hw
  · rw [fs_supports.2.1] at hw; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    exact hfin ⟨r, Finset.mem_range.mp hr⟩
  · rw [fs_supports.2.2] at hw; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
    exact hfin ⟨r, Finset.mem_range.mp hr⟩

private theorem fs_port_split (r : Fin 12) :
    r.val = 5 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11 ∨ ∃ i : Fin 8, fsLabel r.val = payload0 i := by
  fin_cases r <;> decide +kernel

private theorem fs_clean_at (s : State) (h : FsClean s) (r : Fin 12)
    (hr : r.val = 5 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11) : s.basis (fsLabel r.val) = false := by
  rcases hr with hr | hr | hr | hr
  · exact (congrArg (fun n => s.basis (fsLabel n)) hr).trans h.1
  · exact (congrArg (fun n => s.basis (fsLabel n)) hr).trans h.2.1
  · exact (congrArg (fun n => s.basis (fsLabel n)) hr).trans h.2.2.1
  · exact (congrArg (fun n => s.basis (fsLabel n)) hr).trans h.2.2.2

private theorem fs_split_support (q : Wire) (h : q ∈ wires fsPrefix) :
    (∃ r : Fin 12, q = fsLabel r.val ∧ (r.val = 5 ∨ r.val = 9 ∨ r.val = 10 ∨ r.val = 11)) ∨
      ∃ i : Fin 8, q = payload0 i := by
  rw [fs_supports.1] at h
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
  let f : Fin 12 := ⟨r, Finset.mem_range.mp hr⟩
  rcases fs_port_split f with h | h | h | h | h
  · exact Or.inl ⟨f, rfl, Or.inl h⟩
  · exact Or.inl ⟨f, rfl, Or.inr (Or.inl h)⟩
  · exact Or.inl ⟨f, rfl, Or.inr (Or.inr (Or.inl h))⟩
  · exact Or.inl ⟨f, rfl, Or.inr (Or.inr (Or.inr h))⟩
  · exact Or.inr h

private theorem fsPrefix_768_free : base 768 ∉ wires fsPrefix := by
  rw [fs_supports.1]; decide +kernel

private theorem fs_agrees (P : Program) (free : ∀ i : Fin 8, payload0 i ∉ wires P)
    (s : State) (m : List Bool) (clean : FsClean s) :
    ∀ q ∈ wires P, (run fsPrefix m s).basis q = s.basis q := by
  intro q hq
  by_cases used : q ∈ wires fsPrefix
  · rcases fs_split_support q used with ⟨r, rfl, hr⟩ | ⟨i, rfl⟩
    · exact (fs_clean_at _ (fsPrefix_clean s m clean) r hr).trans (fs_clean_at s clean r hr).symm
    · exact False.elim (free i hq)
  · exact run_preserves_outside fsPrefix m s q used

private theorem pull_swap_clean (a b : Wire) (s : State)
    (ha : s.basis a = false) (hb : s.basis b = false) : pullState (Equiv.swap a b) s = s := by
  apply State.extensionality
  · rfl
  · funext q
    change s.basis (Equiv.swap a b q) = s.basis q
    by_cases qa : q = a
    · subst q; simp only [Equiv.swap_apply_left, ha, hb]
    by_cases qb : q = b
    · subst q; simp only [Equiv.swap_apply_right, ha, hb]
    rw [Equiv.swap_apply_of_ne_of_ne qa qb]

private theorem pull_swap_invol (a b : Wire) (s : State) :
    pullState (Equiv.swap a b) (pullState (Equiv.swap a b) s) = s := by
  apply State.extensionality
  · rfl
  · funext q
    change s.basis (Equiv.swap a b (Equiv.swap a b q)) = s.basis q
    rw [Equiv.swap_apply_self]

private theorem rebind_swap_run (a b : Wire) (P : Program) (s : State) (m : List Bool)
    (ha : s.basis a = false) (hb : s.basis b = false)
    (oa : (run P m s).basis a = false) (ob : (run P m s).basis b = false) :
    run (renameProgram (Equiv.swap a b) P) m s = run P m s := by
  have eq := ECDSAAdd.run_rename (Equiv.swap a b) (Equiv.swap a b).injective P m s
  rw [pull_swap_clean a b s ha hb, ← pull_swap_clean a b (run P m s) oa ob] at eq
  have both := congrArg (pullState (Equiv.swap a b)) eq
  simpa only [pull_swap_invol] using both

theorem fs_window_run_eq (P : Program)
    (free : ∀ i : Fin 8, payload0 i ∉ wires P) (s : State) (m : List Bool)
    (clean : FsClean s) (outClean : FsClean (run P (m.drop 6) s))
    (workIn : s.basis (base 768) = false) (workOut : (run P (m.drop 6) s).basis (base 768) = false)
    (member : Prefix1590Codec.codeOf (fsPull s).basis ∈ Prefix1590Codec.canonicalCodes) :
    run (fsClear ++ (renameProgram borrow P ++ fsUnprefix)) m s = run P (m.drop 6) s := by
  let mr := m.drop 6
  let v := run fsPrefix [] s
  let out := run P mr s
  have locality := pool_run_agrees P (wires P) (Finset.Subset.refl _) mr v s
    (fsPrefix_phase s [] clean) (fs_agrees P free s [] clean)
  have firstSame : ∀ q ∈ wires fsPrefix, out.basis q = s.basis q := by
    intro q hq
    rcases fs_split_support q hq with ⟨r, rfl, hr⟩ | ⟨i, rfl⟩
    · exact (fs_clean_at out outClean r hr).trans (fs_clean_at s clean r hr).symm
    · exact run_preserves_outside P mr s _ (free i)
  have sameV := run_local_increment fsPrefix out s [] firstSame
  have commute : run P mr v = run fsPrefix [] out := by
    apply State.extensionality
    · exact locality.1.trans (fsPrefix_phase out [] outClean).symm
    · funext q
      by_cases used : q ∈ wires P
      · exact (locality.2 q used).trans (fs_agrees P free out [] outClean q used).symm
      · rw [run_preserves_outside P mr v q used]
        by_cases hv : q ∈ wires fsPrefix
        · exact (sameV.2 q hv).symm
        · rw [run_preserves_outside fsPrefix [] out q hv,
              run_preserves_outside fsPrefix [] s q hv,
              run_preserves_outside P mr s q used]
  have vwork : v.basis (base 768) = false :=
    (run_preserves_outside fsPrefix [] s _ fsPrefix_768_free).trans workIn
  have vzero : v.basis (base 0) = false := fsPrefix_zero s [] clean member
  have owork : (run P mr v).basis (base 768) = false := by
    rw [commute]
    exact (run_preserves_outside fsPrefix [] out _ fsPrefix_768_free).trans workOut
  have ozero : (run P mr v).basis (base 0) = false :=
    (run_preserves_outside P mr v (base 0) (free 0)).trans vzero
  have rebound : run (renameProgram borrow P) mr v = run P mr v :=
    rebind_swap_run (base 768) (base 0) P v mr vwork vzero owork ozero
  have em : measurementCount fsClear = 6 := fs_counts.2.2.2.2.1
  have rm := (renameProgram_counts borrow P).2
  have pre : run fsClear (m.take (measurementCount fsClear)) s = v :=
    fsClear_eq s _ [] clean member
  have run3 : run (fsClear ++ (renameProgram borrow P ++ fsUnprefix)) m s =
      run fsUnprefix ((m.drop (measurementCount fsClear)).drop (measurementCount (renameProgram borrow P)))
        (run (renameProgram borrow P)
          ((m.drop (measurementCount fsClear)).take (measurementCount (renameProgram borrow P)))
          (run fsClear (m.take (measurementCount fsClear)) s)) := by
    rw [run_append, run_append]
  have htake : run (renameProgram borrow P) (mr.take (measurementCount P)) v = run (renameProgram borrow P) mr v := by
    have h1 := run_take (renameProgram borrow P) mr v
    rw [rm] at h1; exact h1
  rw [run3, pre, rm, em, htake, rebound, commute]
  have same : ∀ i < 12, (fsPull out).basis i = (fsPull s).basis i := fun i hi =>
    firstSame (fsLabel i) (by rw [fs_supports.1]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have codeSame : Prefix1590Codec.codeOf (fsPull out).basis = Prefix1590Codec.codeOf (fsPull s).basis := by
    unfold Prefix1590Codec.codeOf
    rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
        same 4 (by decide), same 6 (by decide), same 7 (by decide), same 8 (by decide)]
  exact fs_roundtrip out [] (mr.drop (measurementCount P)) outClean (codeSame.symm ▸ member)

end FourScratchWindow

/-! ### 3. Packet-0 `ParityCodec5New` ↔ `History5` conversion helpers -/

section Packet0Parity

def twist0 : Program := renameProgram (MeasuredCodec5.label (History5.historyMap base 0)) ParityCodec5New.twist
def untwist0 : Program := renameProgram (MeasuredCodec5.label (History5.historyMap base 0)) ParityCodec5New.untwist
def firstEncodeParity : Program := twist0 ++ History5.encode base 0
def firstDecodeParity : Program := History5.decode base 0 ++ untwist0
def toParity0 : Program := History5.decode base 0 ++ firstEncodeParity
def fromParity0 : Program := firstDecodeParity ++ History5.encode base 0

private theorem label0_inj :
    ∀ a ∈ Finset.range 10, ∀ b ∈ Finset.range 10,
      MeasuredCodec5.label (History5.historyMap base 0) a =
      MeasuredCodec5.label (History5.historyMap base 0) b → a = b := by
  intro a ha b hb eq
  have ha' : a < 10 := Finset.mem_range.mp ha
  have hb' : b < 10 := Finset.mem_range.mp hb
  simp only [MeasuredCodec5.label, dif_pos ha', dif_pos hb'] at eq
  exact congrArg Fin.val (packetMap0_inj eq)

private theorem firstEncodeParity_eq :
    firstEncodeParity = renameProgram (MeasuredCodec5.label (History5.historyMap base 0)) ParityCodec5New.encode := by
  simp only [firstEncodeParity, twist0, ParityCodec5New.encode, History5.encode, MeasuredCodec5.encodeAt,
    renameProgram, List.map_append]

private theorem firstDecodeParity_eq :
    firstDecodeParity = renameProgram (MeasuredCodec5.label (History5.historyMap base 0)) ParityCodec5New.decode := by
  simp only [firstDecodeParity, untwist0, ParityCodec5New.decode, History5.decode, MeasuredCodec5.decodeAt,
    renameProgram, List.map_append]

theorem parity0_counts :
    toffoliCount firstEncodeParity = 9 ∧ measurementCount firstEncodeParity = 4 ∧
    toffoliCount firstDecodeParity = 11 ∧ measurementCount firstDecodeParity = 2 ∧
    toffoliCount toParity0 = 20 ∧ measurementCount toParity0 = 6 ∧
    toffoliCount fromParity0 = 20 ∧ measurementCount fromParity0 = 6 := by
  have he := ParityCodec5New.counts
  have h1 : toffoliCount firstEncodeParity = 9 ∧ measurementCount firstEncodeParity = 4 := by
    rw [firstEncodeParity_eq, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]; exact ⟨he.1, he.2.1⟩
  have h2 : toffoliCount firstDecodeParity = 11 ∧ measurementCount firstDecodeParity = 2 := by
    rw [firstDecodeParity_eq, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]; exact ⟨he.2.2.1, he.2.2.2⟩
  have h3 := History5.encode_counts base 0
  have h4 := History5.decode_counts base 0
  simp only [toParity0, fromParity0, toffoliCount_append, measurementCount_append,
    h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, and_self]

theorem parity0_slots :
    gateSlots firstEncodeParity = 144 ∧ gateSlots firstDecodeParity = 142 ∧
    gateSlots toParity0 = 284 ∧ gateSlots fromParity0 = 284 := by
  have hs := ParityCodec5New.slots
  have h1 : gateSlots firstEncodeParity = 144 := by rw [firstEncodeParity_eq, rename_gateSlots]; exact hs.1
  have h2 : gateSlots firstDecodeParity = 142 := by rw [firstDecodeParity_eq, rename_gateSlots]; exact hs.2
  have h3 : gateSlots (History5.encode base 0) = 142 := by
    rw [History5.encode, MeasuredCodec5.encodeAt, rename_gateSlots]; decide +kernel
  have h4 : gateSlots (History5.decode base 0) = 140 := by
    rw [History5.decode, MeasuredCodec5.decodeAt, rename_gateSlots]; decide +kernel
  simp only [toParity0, fromParity0, gateSlots_append, h1, h2, h3, h4, and_self]

theorem parity0_physical :
    GatePhysical firstEncodeParity ∧ GatePhysical firstDecodeParity ∧
    GatePhysical toParity0 ∧ GatePhysical fromParity0 := by
  have hp := ParityCodec5New.physical
  have hsup := ParityCodec5New.support
  have h1 : GatePhysical firstEncodeParity := by
    rw [firstEncodeParity_eq]
    exact gatePhysical_rename_support _ _ (fun a ha b hb eq => label0_inj a (hsup.1 ha) b (hsup.1 hb) eq) hp.1
  have h2 : GatePhysical firstDecodeParity := by
    rw [firstDecodeParity_eq]
    exact gatePhysical_rename_support _ _ (fun a ha b hb eq => label0_inj a (hsup.2 ha) b (hsup.2 hb) eq) hp.2
  have h3 : GatePhysical (History5.encode base 0) := History5.encode_physical base base_pool_nodup 0 (by decide)
  have h4 : GatePhysical (History5.decode base 0) := History5.decode_physical base base_pool_nodup 0 (by decide)
  exact ⟨h1, h2, (gatePhysical_append _ _).mpr ⟨h4, h1⟩, (gatePhysical_append _ _).mpr ⟨h2, h3⟩⟩

theorem parity0_wires_eq :
    wires firstEncodeParity = wires (History5.encode base 0) ∧
    wires firstDecodeParity = wires (History5.encode base 0) ∧
    wires toParity0 = wires (History5.encode base 0) ∧
    wires fromParity0 = wires (History5.encode base 0) := by
  have hs := ParityCodec5New.support_exact
  have hm : wires (History5.encode base 0) = (Finset.range 10).image (MeasuredCodec5.label (History5.historyMap base 0)) := by
    rw [History5.encode, MeasuredCodec5.encodeAt, renameProgram_support]
    have hme : wires MeasuredCodec5.encode = Finset.range 10 := by decide +kernel
    rw [hme]
  have hd : wires (History5.decode base 0) = wires (History5.encode base 0) := by
    rw [History5.decode, MeasuredCodec5.decodeAt, renameProgram_support, hm]
    have hmd : wires MeasuredCodec5.decode = Finset.range 10 := by decide +kernel
    rw [hmd]
  have h1 : wires firstEncodeParity = wires (History5.encode base 0) := by
    rw [firstEncodeParity_eq, renameProgram_support, hs.1, hm]
  have h2 : wires firstDecodeParity = wires (History5.encode base 0) := by
    rw [firstDecodeParity_eq, renameProgram_support, hs.2, hm]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [toParity0, wires_append, hd, h1, Finset.union_idempotent]
  · rw [fromParity0, wires_append, h2, Finset.union_idempotent]

private theorem pull0_eq_fsPull (s : State) (q : Nat) (hq : q < 10) :
    s.basis (MeasuredCodec5.label (History5.historyMap base 0) q) = (fsPull s).basis q := by
  simp only [MeasuredCodec5.label, dif_pos hq, fsPull, fsLabel]

theorem firstEncodeParity_spec (s : State) (m : List Bool)
    (hraw : Prefix1590Codec.rawCodeOf (fun q => s.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈
      Prefix1590Codec.rawWords) :
    let t := run firstEncodeParity m s
    t.phase = s.phase ∧ t.basis (base 1030) = false ∧ t.basis (base 1032) = false ∧
    Prefix1590Codec.codeOf (fsPull t).basis ∈ Prefix1590Codec.canonicalCodes ∧
    (∀ mD, run firstDecodeParity mD t = s) ∧
    (∀ m2, run firstEncodeParity m2 s = t) := by
  let ls : State := ⟨s.phase, fun q => s.basis (MeasuredCodec5.label (History5.historyMap base 0) q)⟩
  have hreg := Prefix1590Codec.raw_to_canonical_regular ls m hraw
  have hreg2 (m2 : List Bool) := Prefix1590Codec.raw_to_canonical_regular ls m2 hraw
  have hmap := run_rename_pool (MeasuredCodec5.label (History5.historyMap base 0)) (Finset.range 10)
    label0_inj ParityCodec5New.encode ParityCodec5New.support.1 m ls s rfl (fun _ _ => rfl)
  have hleg : MeasuredCodec5.legal ls.basis := by
    have hfin : ∀ x ∈ Prefix1590Codec.rawWords, ∀ i : Fin 5,
        (x.testBit (2 * i.val)).toNat + 2 * (x.testBit (2 * i.val + 1)).toNat < 3 := by decide +kernel
    intro i hi
    have hi5 : (i : Nat) < 5 := hi
    have h0 := Prefix1590Codec.rawCodeOf_testBit ls.basis (2 * i) (show 2 * i < 10 by dsimp only [Wire] at hi5 ⊢; omega)
    have h1 := Prefix1590Codec.rawCodeOf_testBit ls.basis (2 * i + 1) (show 2 * i + 1 < 10 by dsimp only [Wire] at hi5 ⊢; omega)
    have hbits := hfin _ hraw ⟨i, hi5⟩
    dsimp only at hbits
    unfold MeasuredCodec5.pair
    change (ls.basis (2 * i)).toNat + 2 * (ls.basis (2 * i + 1)).toNat < 3
    rw [← h0, ← h1]; exact hbits
  have hph_enc := (ParityCodec5New.encode_correct ls m hleg).1
  dsimp only
  rw [firstEncodeParity_eq]
  refine ⟨hmap.1.trans hph_enc, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 := hmap.2 5 (by decide)
    exact h5.trans hreg.1
  · have h9 := hmap.2 9 (by decide)
    exact h9.trans hreg.2.1
  · have hcode : Prefix1590Codec.codeOf (fsPull (run (renameProgram (MeasuredCodec5.label (History5.historyMap base 0))
        ParityCodec5New.encode) m s)).basis = Prefix1590Codec.codeOf (run ParityCodec5New.encode m ls).basis := by
      unfold Prefix1590Codec.codeOf
      have hb (q : Nat) (hq : q < 10) :
          (fsPull (run (renameProgram (MeasuredCodec5.label (History5.historyMap base 0)) ParityCodec5New.encode) m s)).basis q =
          (run ParityCodec5New.encode m ls).basis q := by
        rw [← pull0_eq_fsPull _ q hq]; exact hmap.2 q (Finset.mem_range.mpr hq)
      rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
          hb 4 (by decide), hb 6 (by decide), hb 7 (by decide), hb 8 (by decide)]
    rw [hcode]; exact hreg.2.2
  · intro mD
    rw [firstDecodeParity_eq]
    have hmapD := run_rename_pool (MeasuredCodec5.label (History5.historyMap base 0)) (Finset.range 10)
      label0_inj ParityCodec5New.decode ParityCodec5New.support.2 mD
      (run ParityCodec5New.encode m ls)
      (run (renameProgram (MeasuredCodec5.label (History5.historyMap base 0)) ParityCodec5New.encode) m s)
      hmap.1.symm (fun q hq => (hmap.2 q hq).symm)
    have hrt := ParityCodec5New.roundtrip ls m mD hleg
    apply State.extensionality
    · exact hmapD.1.trans ((congrArg State.phase hrt).trans rfl)
    · funext q
      by_cases hq : q ∈ (Finset.range 10).image (MeasuredCodec5.label (History5.historyMap base 0))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact (hmapD.2 i hi).trans (congrArg (fun u : State => u.basis i) hrt)
      · exact (run_rename_pool_outside _ (Finset.range 10) ParityCodec5New.decode ParityCodec5New.support.2 mD _ q hq).trans
          (run_rename_pool_outside _ (Finset.range 10) ParityCodec5New.encode ParityCodec5New.support.1 m s q hq)
  · intro m2
    have hmap2 := run_rename_pool (MeasuredCodec5.label (History5.historyMap base 0)) (Finset.range 10)
      label0_inj ParityCodec5New.encode ParityCodec5New.support.1 m2 ls s rfl (fun _ _ => rfl)
    have hind : run ParityCodec5New.encode m2 ls = run ParityCodec5New.encode m ls := by
      apply State.extensionality
      · exact (ParityCodec5New.encode_correct ls m2 hleg).1.trans hph_enc.symm
      · exact run_basis_records ParityCodec5New.encode ls ls m2 m rfl
    apply State.extensionality
    · exact hmap2.1.trans ((congrArg State.phase hind).trans hmap.1.symm)
    · funext q
      by_cases hq : q ∈ (Finset.range 10).image (MeasuredCodec5.label (History5.historyMap base 0))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact (hmap2.2 i hi).trans ((congrArg (fun u : State => u.basis i) hind).trans (hmap.2 i hi).symm)
      · exact (run_rename_pool_outside _ (Finset.range 10) ParityCodec5New.encode ParityCodec5New.support.1 m2 s q hq).trans
          (run_rename_pool_outside _ (Finset.range 10) ParityCodec5New.encode ParityCodec5New.support.1 m s q hq).symm

end Packet0Parity

/-! ### 4. Odd-word segment programs (`halfOdd`, `cellOdd`, `groupsOdd`, `firstPacketOdd`, `segmentOddCore`) -/

def halfOdd (divide : Bool) : Program :=
  P1Life.half (base 760) divide base (base 2409)

def bodyOdd (divide : Bool) : Program :=
  if divide then halfOdd true ++ SW.swapBody else SW.swapBody ++ halfOdd false

def cellOdd (divide : Bool) (g sw : Wire) : Program :=
  renameProgram (cellPermQ2 g sw) (bodyOdd divide)

def rawReplayOdd (divide : Bool) : List MixedTranscriptLetter → Program
  | [] => []
  | l :: ls =>
    if divide then cellOdd true l.1.1 l.1.2 ++ rawReplayOdd true ls
    else rawReplayOdd false ls ++ cellOdd false l.1.1 l.1.2

def basePacketOdd (divide : Bool) (j : Nat) : Program :=
  History5.decode base (5 * j) ++ rawReplayOdd divide (Replay5.letters j) ++ History5.encode base (5 * j)

def packetOdd (divide : Bool) (j : Nat) : Program :=
  renameProgram (shifted (Placement5.pi j)) (basePacketOdd divide j)

def groupsOdd (divide : Bool) : Nat → Nat → Program
  | _, 0 => []
  | j, n + 1 =>
    if divide then packetOdd true j ++ groupsOdd true (j + 1) n
    else groupsOdd false (j + 1) n ++ packetOdd false j

def endPacketOdd (divide : Bool) : Program :=
  renameProgram (shifted Placement5.pi0) (renameProgram endPermQ2 (halfOdd divide))

def firstBodyOdd (divide : Bool) : Program :=
  if divide then
    jointGD_Q2 ++
      (renameProgram (Equiv.swap (base 1029) (base 2410)) SW.swapBody ++
        rawReplayOdd true OneBankReplay5.firstTailLetters)
  else
    rawReplayOdd false OneBankReplay5.firstTailLetters ++
      (renameProgram (Equiv.swap (base 1029) (base 2410)) SW.swapBody ++ jointD_Q2)

def baseFirstPacketOdd (divide : Bool) : Program :=
  if divide then
    History5.decode base 0 ++
      (G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyOdd true) ++ firstEncodeParity)
  else
    firstDecodeParity ++
      (G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyOdd false) ++ History5.encode base 0)

def firstPacketOdd (divide : Bool) : Program :=
  renameProgram (shifted (Placement5.pi 0)) (baseFirstPacketOdd divide)

def groupsEndOdd (withEnd : Bool) (nGroups : Nat) (divide : Bool) : Program :=
  if divide then
    groupsOdd true 1 nGroups ++ (if withEnd then endPacketOdd true else [])
  else
    (if withEnd then endPacketOdd false else []) ++ groupsOdd false 1 nGroups

def logicalReplayOdd (withEnd : Bool) (nGroups : Nat) (divide : Bool) : Program :=
  if divide then
    firstPacketOdd true ++
      (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups true) ++ fsUnprefix)) ++
      fromParity0
  else
    toParity0 ++
      (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups false) ++ fsUnprefix)) ++
      firstPacketOdd false

def replayOdd (withEnd : Bool) (nGroups : Nat) (divide : Bool) : Program :=
  renameProgram (OB5.sig 511) (logicalReplayOdd withEnd nGroups divide)

def centerOddPlaced : Program :=
  renameProgram (OB5.sig 511) (renameProgram (shifted Placement5.pi0) centerOddQ2)

def canonOddPlaced : Program :=
  renameProgram (OB5.sig 511) (renameProgram (shifted Placement5.pi0) canonOddQ2)

def segmentOddCore (withEnd : Bool) (nGroups : Nat) (divide : Bool) : Program :=
  if divide then
    centerOddPlaced ++ (replayOdd withEnd nGroups true ++ (HalfFieldOB5.copyN ++ canonOddPlaced))
  else
    centerOddPlaced ++ (HalfFieldOB5.copyN ++ (replayOdd withEnd nGroups false ++ canonOddPlaced))

private theorem rawCodeOf_congr (a b : BasisState) (h : ∀ q < 10, a q = b q) :
    Prefix1590Codec.rawCodeOf a = Prefix1590Codec.rawCodeOf b := by
  unfold Prefix1590Codec.rawCodeOf
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide)]

private theorem toffoliCount_nil : toffoliCount ([] : Program) = 0 := rfl
private theorem measurementCount_nil : measurementCount ([] : Program) = 0 := rfl
private theorem gateSlots_nil : gateSlots ([] : Program) = 0 := rfl
private theorem run_nil (m : List Bool) (s : State) : run ([] : Program) m s = s := rfl
private theorem wires_nil : wires ([] : Program) = ∅ := rfl
private theorem toffoliCount_X (w : Wire) : toffoliCount ([.X w] : Program) = 0 := rfl
private theorem measurementCount_X (w : Wire) : measurementCount ([.X w] : Program) = 0 := rfl
private theorem gateSlots_X (w : Wire) : gateSlots ([.X w] : Program) = 1 := rfl
private theorem wires_X (w : Wire) : wires ([.X w] : Program) = {w} := by simp [wires, Instr.wires]
private theorem gateSlots_copyGate_none (x y : Wire) : gateSlots [copyGate none x y] = 1 := rfl
private theorem gateSlots_copyGate_some (c x y : Wire) : gateSlots [copyGate (some c) x y] = 1 := rfl

private theorem renameProgram_id_of_fix (f : Wire → Wire) (P : Program)
    (hf : ∀ w ∈ wires P, f w = w) : renameProgram f P = P := by
  induction P with
  | nil => rfl
  | cons i ps ih =>
    simp only [renameProgram, List.map_cons]
    have hi : renameInstr f i = i := by
      cases i with
      | X t => simp only [renameInstr]; rw [hf t (by simp [wires, Instr.wires])]
      | CX c t => simp only [renameInstr]; rw [hf c (by simp [wires, Instr.wires]), hf t (by simp [wires, Instr.wires])]
      | CCX a b t =>
        simp only [renameInstr]
        rw [hf a (by simp [wires, Instr.wires]), hf b (by simp [wires, Instr.wires]), hf t (by simp [wires, Instr.wires])]
      | measureX t c0 c1 =>
        have hcs (cs : List Correction) (hcs : ∀ w ∈ correctionWires cs, f w = w) :
            cs.map (renameCorrection f) = cs := by
          induction cs with
          | nil => rfl
          | cons c cs ihc =>
            cases c with
            | Z w => simp only [List.map_cons, renameCorrection]
                     rw [hcs w (by simp [correctionWires]), ihc (fun u hu => hcs u (by simp [correctionWires, hu]))]
            | CZ a b => simp only [List.map_cons, renameCorrection]
                        rw [hcs a (by simp [correctionWires]), hcs b (by simp [correctionWires]),
                            ihc (fun u hu => hcs u (by simp [correctionWires, hu]))]
        simp only [renameInstr]
        rw [hf t (by simp [wires, Instr.wires]),
            hcs c0 (fun u hu => hf u (by simp [wires, Instr.wires, hu])),
            hcs c1 (fun u hu => hf u (by simp [wires, Instr.wires, hu]))]
    rw [hi]
    change i :: renameProgram f ps = i :: ps
    rw [ih (fun w hw => hf w (by simp [wires, hw]))]

private theorem halfOdd_def (divide : Bool) : halfOdd divide = P1Life.half (base 760) divide base (base 2409) := rfl

private theorem halfOdd_true : halfOdd true = [.X (base 2409)] ++ p1ForwardProg ++ [.X (base 2409)] := rfl
private theorem halfOdd_false : halfOdd false = [.X (base 2409)] ++ p1InverseProg ++ [.X (base 2409)] := rfl
private theorem restLetters_eq : Replay5.restLetters = tapeLetter 1 :: OneBankReplay5.firstTailLetters := rfl

attribute [local irreducible] run wires toffoliCount measurementCount gateSlots
  P1Life.half P1Life.forward P1Life.inverse halfOdd bodyOdd cellOdd rawReplayOdd
  basePacketOdd packetOdd groupsOdd endPacketOdd firstBodyOdd baseFirstPacketOdd
  firstPacketOdd groupsEndOdd logicalReplayOdd replayOdd centerOddPlaced canonOddPlaced
  centerOddQ2 canonOddQ2 jointGD_Q2 jointD_Q2 fsPrefix fsClear fsUnprefix
  firstEncodeParity firstDecodeParity toParity0 fromParity0 G0CarryLoan5.program

/-! ### 5. Exact resource certificates (`counts`, `slots`, `physical`, `wires`) -/

theorem centerOddPlaced_counts : toffoliCount centerOddPlaced = 251 ∧ measurementCount centerOddPlaced = 251 := by
  simpa only [centerOddPlaced, renameProgram_counts] using centerOddQ2_counts

theorem canonOddPlaced_counts : toffoliCount canonOddPlaced = 251 ∧ measurementCount canonOddPlaced = 251 := by
  simpa only [canonOddPlaced, renameProgram_counts] using canonOddQ2_counts

theorem centerOddPlaced_slots : gateSlots centerOddPlaced ≤ 6000 := by
  simpa only [centerOddPlaced, rename_gateSlots] using centerOddQ2_slots

theorem canonOddPlaced_slots : gateSlots canonOddPlaced ≤ 6000 := by
  simpa only [canonOddPlaced, rename_gateSlots] using canonOddQ2_slots

theorem centerOddPlaced_physical : GatePhysical centerOddPlaced := by
  rw [centerOddPlaced]
  exact gatePhysical_rename _ (OB5.sig_injective 511 (by decide)) _
    (gatePhysical_rename _ (shifted Placement5.pi0).injective _ centerOddQ2_physical)

theorem canonOddPlaced_physical : GatePhysical canonOddPlaced := by
  rw [canonOddPlaced]
  exact gatePhysical_rename _ (OB5.sig_injective 511 (by decide)) _
    (gatePhysical_rename _ (shifted Placement5.pi0).injective _ canonOddQ2_physical)

private theorem pi0_convOdd_preSigOk {w : Wire} (hw : ConvOddWire w) :
    PreSigOk (shifted Placement5.pi0 w) ∧ shifted Placement5.pi0 w ≠ base 510 := by
  obtain ⟨i, rfl, hi⟩ := hw
  rw [shifted_base]
  by_cases hw_reg : Placement5.workRegion i
  · have hk : i - 515 < 204 := by unfold Placement5.workRegion at hw_reg; omega
    have heq : i = Placement5.W (i - 515) := by unfold Placement5.W Placement5.workRegion at *; omega
    rw [heq, Placement5.pi0_W _ hk]
    have hb := Placement5.H_bound (i - 515) hk
    exact ⟨⟨Placement5.H (i - 515), rfl, by omega⟩, base_ne _ 510 (by omega)⟩
  · have hout : ¬Placement5.zeroRegion i := by
      intro h; rcases h with h | h
      · exact hw_reg h
      · unfold Placement5.holeRegion at h; omega
    have hnw : ¬(515 ≤ i ∧ i ≤ 718) := hw_reg
    rw [Placement5.pi0_outside i hout]
    exact ⟨⟨i, rfl, by omega⟩, base_ne i 510 (by omega)⟩

theorem endpointOddPlaced_wires :
    (∀ w ∈ wires centerOddPlaced, w ∈ segNo2400 ∧ Avoid8 w ∧ w ≠ base 2409 ∧ w ≠ base 2410 ∧ w ≠ base 510) ∧
    (∀ w ∈ wires canonOddPlaced, w ∈ segNo2400 ∧ Avoid8 w ∧ w ≠ base 2409 ∧ w ≠ base 2410 ∧ w ≠ base 510) := by
  have hstep (P : Program) (hP : ∀ u ∈ wires P, ConvOddWire u) :
      ∀ w ∈ wires (renameProgram (OB5.sig 511) (renameProgram (shifted Placement5.pi0) P)),
        w ∈ segNo2400 ∧ Avoid8 w ∧ w ≠ base 2409 ∧ w ≠ base 2410 ∧ w ≠ base 510 := by
    intro w hw
    rw [renameProgram_support, renameProgram_support] at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hp := pi0_convOdd_preSigOk (hP u hu)
    have hs := sig511_preSigOk hp.1
    have hno510 := sig511_preSigOk_no510 hp.1 hp.2
    obtain ⟨k, heq, hk⟩ := hp.1
    have hk_n24 : k ≠ 2409 ∧ k ≠ 2410 := by
      obtain ⟨i, rfl, hi⟩ := hP u hu
      rw [shifted_base] at heq
      have hke := base_injective heq
      by_cases hr : Placement5.workRegion i
      · have hk' : i - 515 < 204 := by unfold Placement5.workRegion at hr; omega
        have heqi : i = Placement5.W (i - 515) := by unfold Placement5.W Placement5.workRegion at *; omega
        rw [heqi, Placement5.pi0_W _ hk'] at hke
        have := Placement5.H_bound (i - 515) hk'; omega
      · have hout : ¬Placement5.zeroRegion i := by
          intro h; rcases h with h | h
          · exact hr h
          · unfold Placement5.holeRegion at h; omega
        rw [Placement5.pi0_outside i hout] at hke; omega
    have hne2409 : OB5.sig 511 (shifted Placement5.pi0 u) ≠ base 2409 := by
      rw [heq, OB5.sig_base 511 k (by decide)]; split_ifs <;> exact base_ne _ 2409 (by omega)
    have hne2410 : OB5.sig 511 (shifted Placement5.pi0 u) ≠ base 2410 := by
      rw [heq, OB5.sig_base 511 k (by decide)]; split_ifs <;> exact base_ne _ 2410 (by omega)
    exact ⟨hs.1, hs.2.1, hne2409, hne2410, hno510⟩
  rw [centerOddPlaced, canonOddPlaced]
  exact ⟨hstep centerOddQ2 centerOddQ2_wires_ok, hstep canonOddQ2 canonOddQ2_wires_ok⟩

private theorem swapBody_counts : toffoliCount SW.swapBody = 256 ∧ measurementCount SW.swapBody = 0 := by
  have hr : (balancedSharedPorts base (base 2409)).r.length = 256 := by simp [balancedSharedPorts_r, wireBlock]
  have hy : (balancedSharedPorts base (base 2409)).y.length = 256 := by simp [balancedSharedPorts_y, wireBlock]
  have h1 := copyRegister_counts none (balancedSharedPorts base (base 2409)).y (balancedSharedPorts base (base 2409)).r (hy.trans hr.symm)
  have h2 := copyRegister_counts (some (base 2410)) (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y (hr.trans hy.symm)
  rw [SW.swapBody, swapRegisters]
  simp only [toffoliCount_append, measurementCount_append, h1.1, h1.2, h2.1, h2.2, hr, hy,
    Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true]
  exact ⟨trivial, trivial⟩

private theorem swapBody_slots : gateSlots SW.swapBody = 768 := by
  have hr : (balancedSharedPorts base (base 2409)).r.length = 256 := by simp [balancedSharedPorts_r, wireBlock]
  have hy : (balancedSharedPorts base (base 2409)).y.length = 256 := by simp [balancedSharedPorts_y, wireBlock]
  have hcp (c : Option Wire) (xs ys : List Wire) (hl : xs.length = ys.length) :
      gateSlots (copyRegister c xs ys) = xs.length := by
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => simp only [copyRegister, gateSlots_nil, List.length_nil]
      | cons _ _ => simp at hl
    | cons x xs ih =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        have hl' : xs.length = ys.length := by simpa using hl
        have hstep := ih ys hl'
        rw [copyRegister, gateSlots_append, hstep]
        cases c with
        | none => rw [gateSlots_copyGate_none, List.length_cons]; omega
        | some w => rw [gateSlots_copyGate_some, List.length_cons]; omega
  rw [SW.swapBody, swapRegisters, gateSlots_append, gateSlots_append,
      hcp none _ _ (hy.trans hr.symm), hcp (some _) _ _ (hr.trans hy.symm), hr, hy]

private theorem swapBody_physical : GatePhysical SW.swapBody := by
  have hr : (balancedSharedPorts base (base 2409)).r = wireBlock base 2056 256 := balancedSharedPorts_r base (base 2409)
  have hy : (balancedSharedPorts base (base 2409)).y = wireBlock base 770 256 := balancedSharedPorts_y base (base 2409)
  have hnd_ry : (wireBlock base 2056 256 ++ wireBlock base 770 256).Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.map base_injective List.nodup_range',
      List.Nodup.map base_injective List.nodup_range', fun a ha b hb he => ?_⟩
    subst he; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha; obtain ⟨j, hj, he⟩ := hb; have := base_injective he; omega
  have hnd_yr : (wireBlock base 770 256 ++ wireBlock base 2056 256).Nodup :=
    (List.perm_append_comm.nodup_iff).mp hnd_ry
  have h2410_y : base 2410 ∉ wireBlock base 770 256 := by
    simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
    rintro ⟨i, hi, he⟩; omega
  rw [SW.swapBody, swapRegisters, hr, hy, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨copyRegister_physical none _ _ hnd_yr (by simp),
          copyRegister_physical (some (base 2410)) _ _ hnd_ry (fun _ hc => by cases hc; exact h2410_y)⟩,
         copyRegister_physical none _ _ hnd_yr (by simp)⟩

private theorem halfOdd_counts (divide : Bool) :
    toffoliCount (halfOdd divide) = 1017 ∧ measurementCount (halfOdd divide) = 1017 := by
  have h1 := p1Forward_counts
  have h2 := p1Inverse_counts
  cases divide
  · rw [halfOdd_false, toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append,
        toffoliCount_X, measurementCount_X, h2.1, h2.2]
    exact ⟨rfl, rfl⟩
  · rw [halfOdd_true, toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append,
        toffoliCount_X, measurementCount_X, h1.1, h1.2]
    exact ⟨rfl, rfl⟩

private theorem halfOdd_slots (divide : Bool) : gateSlots (halfOdd divide) ≤ 16600 := by
  have h1 := p1Forward_slots
  have h2 := p1Inverse_slots
  cases divide
  · rw [halfOdd_false, gateSlots_append, gateSlots_append, gateSlots_X, h2]; omega
  · rw [halfOdd_true, gateSlots_append, gateSlots_append, gateSlots_X, h1]; omega

private theorem halfOdd_physical (divide : Bool) : GatePhysical (halfOdd divide) := by
  have hx : GatePhysical ([.X (base 2409)] : Program) := fun i hi => by
    simp only [List.mem_singleton] at hi; subst hi; trivial
  cases divide
  · rw [halfOdd_false, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨hx, p1Inverse_physical⟩, hx⟩
  · rw [halfOdd_true, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨hx, p1Forward_physical⟩, hx⟩

private theorem halfOdd_wires_ok (divide : Bool) : ∀ w ∈ wires (halfOdd divide), P1CellWire w := by
  have hx : ∀ w ∈ wires ([.X (base 2409)] : Program), P1CellWire w := fun w hw => by
    rw [wires_X, Finset.mem_singleton] at hw
    subst hw; exact ⟨2409, rfl, by omega⟩
  intro w hw
  cases divide
  · rw [halfOdd_false, wires_append, wires_append] at hw
    simp only [Finset.mem_union] at hw
    rcases hw with (h | h) | h
    · exact hx w h
    · exact p1Inverse_wires_ok w h
    · exact hx w h
  · rw [halfOdd_true, wires_append, wires_append] at hw
    simp only [Finset.mem_union] at hw
    rcases hw with (h | h) | h
    · exact hx w h
    · exact p1Forward_wires_ok w h
    · exact hx w h

private theorem bodyOdd_counts (divide : Bool) :
    toffoliCount (bodyOdd divide) = 1273 ∧ measurementCount (bodyOdd divide) = 1017 := by
  have hh := halfOdd_counts divide; have hs := swapBody_counts
  cases divide <;> (rw [bodyOdd]; simp only [Bool.false_eq_true, if_false, if_true, toffoliCount_append,
    measurementCount_append, hh.1, hh.2, hs.1, hs.2]; exact ⟨trivial, trivial⟩)

private theorem bodyOdd_slots (divide : Bool) : gateSlots (bodyOdd divide) ≤ 18700 := by
  have hh := halfOdd_slots divide; have hs := swapBody_slots
  cases divide <;> (rw [bodyOdd]; simp only [Bool.false_eq_true, if_false, if_true, gateSlots_append, hs]; omega)

private theorem bodyOdd_physical (divide : Bool) : GatePhysical (bodyOdd divide) := by
  cases divide <;> (rw [bodyOdd]; simp only [Bool.false_eq_true, if_false, if_true, gatePhysical_append])
  · exact ⟨swapBody_physical, halfOdd_physical false⟩
  · exact ⟨halfOdd_physical true, swapBody_physical⟩

private theorem rawReplayOdd_counts (divide : Bool) (ls : List MixedTranscriptLetter) :
    toffoliCount (rawReplayOdd divide ls) = 1273 * ls.length ∧
    measurementCount (rawReplayOdd divide ls) = 1017 * ls.length := by
  induction ls with
  | nil => rw [rawReplayOdd, toffoliCount_nil, measurementCount_nil]; exact ⟨rfl, rfl⟩
  | cons l ls ih =>
    have hc : toffoliCount (cellOdd divide l.1.1 l.1.2) = 1273 ∧
        measurementCount (cellOdd divide l.1.1 l.1.2) = 1017 := by
      rw [cellOdd, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]; exact bodyOdd_counts divide
    rw [rawReplayOdd]
    cases divide <;> simp only [Bool.false_eq_true, if_false, if_true,
      toffoliCount_append, measurementCount_append, List.length_cons, hc.1, hc.2, ih.1, ih.2] <;> omega

private theorem rawReplayOdd_slots (divide : Bool) (ls : List MixedTranscriptLetter) :
    gateSlots (rawReplayOdd divide ls) ≤ 18700 * ls.length := by
  induction ls with
  | nil => rw [rawReplayOdd, gateSlots_nil]; exact Nat.zero_le _
  | cons l ls ih =>
    have hc : gateSlots (cellOdd divide l.1.1 l.1.2) ≤ 18700 := by
      rw [cellOdd, rename_gateSlots]; exact bodyOdd_slots divide
    rw [rawReplayOdd]
    cases divide <;> simp only [Bool.false_eq_true, if_false, if_true, gateSlots_append, List.length_cons] <;> omega

private theorem rawReplayOdd_physical (divide : Bool) (ls : List MixedTranscriptLetter) :
    GatePhysical (rawReplayOdd divide ls) := by
  induction ls with
  | nil => intro i hi; rw [rawReplayOdd] at hi; simp at hi
  | cons l ls ih =>
    have hc : GatePhysical (cellOdd divide l.1.1 l.1.2) := by
      rw [cellOdd]; exact gatePhysical_rename _ (cellPermQ2 l.1.1 l.1.2).injective _ (bodyOdd_physical divide)
    rw [rawReplayOdd]
    cases divide <;> simp only [Bool.false_eq_true, if_false, if_true, gatePhysical_append]
    · exact ⟨ih, hc⟩
    · exact ⟨hc, ih⟩

private theorem packetOdd_counts (divide : Bool) (j : Nat) :
    toffoliCount (packetOdd divide j) = 6385 ∧ measurementCount (packetOdd divide j) = 5091 := by
  rw [packetOdd, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, basePacketOdd]
  have hd := History5.decode_counts base (5 * j)
  have he := History5.encode_counts base (5 * j)
  have hr := rawReplayOdd_counts divide (Replay5.letters j)
  have hl : (Replay5.letters j).length = 5 := by simp [Replay5.letters]
  simp only [toffoliCount_append, measurementCount_append, hd.1, hd.2, he.1, he.2, hr.1, hr.2, hl]
  exact ⟨trivial, trivial⟩

private theorem packetOdd_slots (divide : Bool) (j : Nat) :
    gateSlots (packetOdd divide j) ≤ 94000 := by
  rw [packetOdd, rename_gateSlots, basePacketOdd, gateSlots_append, gateSlots_append]
  have hd : gateSlots (History5.decode base (5 * j)) = 140 := by
    rw [History5.decode, MeasuredCodec5.decodeAt, rename_gateSlots]; decide +kernel
  have he : gateSlots (History5.encode base (5 * j)) = 142 := by
    rw [History5.encode, MeasuredCodec5.encodeAt, rename_gateSlots]; decide +kernel
  have hr := rawReplayOdd_slots divide (Replay5.letters j)
  have hl : (Replay5.letters j).length = 5 := by simp [Replay5.letters]
  rw [hl] at hr; rw [hd, he]; omega

private theorem groupsOdd_counts (divide : Bool) (j n : Nat) :
    toffoliCount (groupsOdd divide j n) = 6385 * n ∧ measurementCount (groupsOdd divide j n) = 5091 * n := by
  induction n generalizing j with
  | zero => rw [groupsOdd, toffoliCount_nil, measurementCount_nil]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hp := packetOdd_counts divide j; have hr := ih (j + 1)
    rw [groupsOdd]
    cases divide <;> simp only [Bool.false_eq_true, if_false, if_true,
      toffoliCount_append, measurementCount_append, hp.1, hp.2, hr.1, hr.2] <;> omega

private theorem groupsOdd_slots (divide : Bool) (j n : Nat) :
    gateSlots (groupsOdd divide j n) ≤ 94000 * n := by
  induction n generalizing j with
  | zero => rw [groupsOdd, gateSlots_nil]
  | succ n ih =>
    have hp := packetOdd_slots divide j; have hr := ih (j + 1)
    rw [groupsOdd]
    cases divide <;> simp only [Bool.false_eq_true, if_false, if_true, gateSlots_append] <;> omega

private theorem groupsOdd_physical (divide : Bool) (j n : Nat) (hb : j + n ≤ 102) :
    GatePhysical (groupsOdd divide j n) := by
  induction n generalizing j with
  | zero => intro i hi; rw [groupsOdd] at hi; simp at hi
  | succ n ih =>
    have hp : GatePhysical (packetOdd divide j) := by
      rw [packetOdd]; apply gatePhysical_rename _ (shifted (Placement5.pi j)).injective
      rw [basePacketOdd, gatePhysical_append, gatePhysical_append]
      exact ⟨⟨History5.decode_physical base base_pool_nodup (5 * j) (by omega),
              rawReplayOdd_physical divide _⟩,
             History5.encode_physical base base_pool_nodup (5 * j) (by omega)⟩
    rw [groupsOdd]
    cases divide <;> simp only [Bool.false_eq_true, if_false, if_true, gatePhysical_append]
    · exact ⟨ih (j + 1) (by omega), hp⟩
    · exact ⟨hp, ih (j + 1) (by omega)⟩

private theorem endPacketOdd_counts (divide : Bool) :
    toffoliCount (endPacketOdd divide) = 1017 ∧ measurementCount (endPacketOdd divide) = 1017 := by
  simpa only [endPacketOdd, renameProgram_counts] using halfOdd_counts divide

private theorem endPacketOdd_slots (divide : Bool) : gateSlots (endPacketOdd divide) ≤ 16600 := by
  simpa only [endPacketOdd, rename_gateSlots] using halfOdd_slots divide

private theorem endPacketOdd_physical (divide : Bool) : GatePhysical (endPacketOdd divide) := by
  rw [endPacketOdd]
  exact gatePhysical_rename _ (shifted Placement5.pi0).injective _
    (gatePhysical_rename _ endPermQ2.injective _ (halfOdd_physical divide))

private theorem firstPacketOdd_counts (divide : Bool) :
    toffoliCount (firstPacketOdd divide) = (if divide then 4852 else 4596) ∧
    measurementCount (firstPacketOdd divide) = (if divide then 3558 else 3814) := by
  have htl : OneBankReplay5.firstTailLetters.length = 3 := OneBankReplay5.firstTailLetters_length
  have hsw := swapBody_counts
  have hd0 := History5.decode_counts base 0
  have he0 := History5.encode_counts base 0
  have hp0 := parity0_counts
  have hgd := jointGD_Q2_counts
  have hd := jointD_Q2_counts
  cases divide
  · have hr := rawReplayOdd_counts false OneBankReplay5.firstTailLetters; rw [htl] at hr
    have hg0 := G0CarryLoan5.counts (base 1028) (base 0) (base 768) (firstBodyOdd false)
    rw [firstPacketOdd, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, baseFirstPacketOdd]
    simp only [Bool.false_eq_true, if_false, toffoliCount_append, measurementCount_append,
      hg0.1, hg0.2, hp0.2.2.1, hp0.2.2.2.1, he0.1, he0.2]
    rw [firstBodyOdd]
    simp only [Bool.false_eq_true, if_false, toffoliCount_append, measurementCount_append,
      renameProgram_counts, hr.1, hr.2, hsw.1, hsw.2, hd.1, hd.2]
    exact ⟨trivial, trivial⟩
  · have hr := rawReplayOdd_counts true OneBankReplay5.firstTailLetters; rw [htl] at hr
    have hg0 := G0CarryLoan5.counts (base 1028) (base 0) (base 768) (firstBodyOdd true)
    rw [firstPacketOdd, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, baseFirstPacketOdd]
    simp only [if_true, toffoliCount_append, measurementCount_append,
      hg0.1, hg0.2, hd0.1, hd0.2, hp0.1, hp0.2.1]
    rw [firstBodyOdd]
    simp only [if_true, toffoliCount_append, measurementCount_append,
      renameProgram_counts, hr.1, hr.2, hsw.1, hsw.2, hgd.1, hgd.2]
    exact ⟨trivial, trivial⟩

private theorem firstPacketOdd_slots (divide : Bool) : gateSlots (firstPacketOdd divide) ≤ 90000 := by
  have htl : OneBankReplay5.firstTailLetters.length = 3 := OneBankReplay5.firstTailLetters_length
  have hsw := swapBody_slots
  have hps := parity0_slots
  have hd0 : gateSlots (History5.decode base 0) = 140 := by
    rw [History5.decode, MeasuredCodec5.decodeAt, rename_gateSlots]; decide +kernel
  have he0 : gateSlots (History5.encode base 0) = 142 := by
    rw [History5.encode, MeasuredCodec5.encodeAt, rename_gateSlots]; decide +kernel
  cases divide
  · have hr := rawReplayOdd_slots false OneBankReplay5.firstTailLetters; rw [htl] at hr
    have hg0 := G0CarryLoan5.slots (base 1028) (base 0) (base 768) (firstBodyOdd false)
    have hjd := jointD_Q2_slots
    rw [firstPacketOdd, rename_gateSlots, baseFirstPacketOdd]
    simp only [Bool.false_eq_true, if_false, gateSlots_append, hg0, hps.2.1, he0]
    rw [firstBodyOdd]; simp only [Bool.false_eq_true, if_false, gateSlots_append, rename_gateSlots, hsw]
    omega
  · have hr := rawReplayOdd_slots true OneBankReplay5.firstTailLetters; rw [htl] at hr
    have hg0 := G0CarryLoan5.slots (base 1028) (base 0) (base 768) (firstBodyOdd true)
    have hjg := jointGD_Q2_slots
    rw [firstPacketOdd, rename_gateSlots, baseFirstPacketOdd]
    simp only [if_true, gateSlots_append, hg0, hps.1, hd0]
    rw [firstBodyOdd]; simp only [if_true, gateSlots_append, rename_gateSlots, hsw]
    omega

private theorem firstPacketOdd_physical (divide : Bool) : GatePhysical (firstPacketOdd divide) := by
  have hsw : GatePhysical (renameProgram (Equiv.swap (base 1029) (base 2410)) SW.swapBody) :=
    gatePhysical_rename _ (Equiv.swap _ _).injective _ swapBody_physical
  have hfb : GatePhysical (firstBodyOdd divide) := by
    rw [firstBodyOdd]
    cases divide
    · simp only [Bool.false_eq_true, if_false, gatePhysical_append]
      exact ⟨rawReplayOdd_physical false _, hsw, jointD_Q2_physical⟩
    · simp only [if_true, gatePhysical_append]
      exact ⟨jointGD_Q2_physical, hsw, rawReplayOdd_physical true _⟩
  have hg0 := G0CarryLoan5.physical (base 1028) (base 0) (base 768) (firstBodyOdd divide)
    (base_ne 1028 0 (by omega)) hfb
  rw [firstPacketOdd]
  apply gatePhysical_rename _ (shifted (Placement5.pi 0)).injective
  rw [baseFirstPacketOdd]
  cases divide
  · simp only [Bool.false_eq_true, if_false, gatePhysical_append]
    exact ⟨parity0_physical.2.1, hg0, History5.encode_physical base base_pool_nodup 0 (by decide)⟩
  · simp only [if_true, gatePhysical_append]
    exact ⟨History5.decode_physical base base_pool_nodup 0 (by decide), hg0, parity0_physical.1⟩

theorem replayOdd_counts (withEnd : Bool) (nGroups : Nat) (divide : Bool) :
    toffoliCount (replayOdd withEnd nGroups divide) =
      (if divide then 4885 else 4629) + 6385 * nGroups + (if withEnd then 1017 else 0) ∧
    measurementCount (replayOdd withEnd nGroups divide) =
      (if divide then 3575 else 3831) + 5091 * nGroups + (if withEnd then 1017 else 0) := by
  have hfp := firstPacketOdd_counts divide
  have hgr := groupsOdd_counts divide 1 nGroups
  have hen := endPacketOdd_counts divide
  have hfs := fs_counts
  have hp0 := parity0_counts
  have hnil : toffoliCount ([] : Program) = 0 ∧ measurementCount ([] : Program) = 0 := ⟨toffoliCount_nil, measurementCount_nil⟩
  have hge : toffoliCount (groupsEndOdd withEnd nGroups divide) =
      6385 * nGroups + (if withEnd then 1017 else 0) ∧
      measurementCount (groupsEndOdd withEnd nGroups divide) =
      5091 * nGroups + (if withEnd then 1017 else 0) := by
    rw [groupsEndOdd]
    cases divide <;> cases withEnd <;>
      simp only [Bool.false_eq_true, if_false, if_true, toffoliCount_append, measurementCount_append,
        hgr.1, hgr.2, hen.1, hen.2, hnil.1, hnil.2] <;>
      exact ⟨by first | exact trivial | omega, by first | exact trivial | omega⟩
  rw [replayOdd, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, logicalReplayOdd]
  cases divide
  · simp only [Bool.false_eq_true, if_false] at hfp
    simp only [Bool.false_eq_true, if_false, toffoliCount_append, measurementCount_append,
      renameProgram_counts, hfp.1, hfp.2, hge.1, hge.2, hfs.2.1, hfs.2.2.1, hfs.2.2.2.2.1, hfs.2.2.2.2.2,
      hp0.2.2.2.2.1, hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2]; exact ⟨by omega, by omega⟩
  · simp only [if_true] at hfp
    simp only [if_true, toffoliCount_append, measurementCount_append,
      renameProgram_counts, hfp.1, hfp.2, hge.1, hge.2, hfs.2.1, hfs.2.2.1, hfs.2.2.2.2.1, hfs.2.2.2.2.2,
      hp0.2.2.2.2.1, hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2.1, hp0.2.2.2.2.2.2.2]; exact ⟨by omega, by omega⟩

theorem replayOdd_slots (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool) :
    gateSlots (replayOdd withEnd nGroups divide) ≤ 10000000 := by
  have hfp := firstPacketOdd_slots divide
  have hgr := groupsOdd_slots divide 1 nGroups
  have hen := endPacketOdd_slots divide
  have hfs := fs_slots
  have hps := parity0_slots
  have hnil : gateSlots ([] : Program) = 0 := gateSlots_nil
  have hge : gateSlots (groupsEndOdd withEnd nGroups divide) ≤ 94000 * nGroups + 16600 := by
    rw [groupsEndOdd]
    cases divide <;> cases withEnd <;>
      simp only [Bool.false_eq_true, if_false, if_true, gateSlots_append, hnil] <;> omega
  rw [replayOdd, rename_gateSlots, logicalReplayOdd]
  cases divide <;>
    simp only [Bool.false_eq_true, if_false, if_true, gateSlots_append, rename_gateSlots,
      hps.2.2.1, hps.2.2.2] <;> omega

theorem replayOdd_physical (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool) :
    GatePhysical (replayOdd withEnd nGroups divide) := by
  have hge : GatePhysical (groupsEndOdd withEnd nGroups divide) := by
    have hg := groupsOdd_physical divide 1 nGroups (by omega)
    have he := endPacketOdd_physical divide
    have hnil : GatePhysical ([] : Program) := fun _ h => by simp at h
    cases divide <;> cases withEnd <;>
      simp only [groupsEndOdd, Bool.false_eq_true, if_false, if_true, gatePhysical_append]
    · exact ⟨hnil, hg⟩
    · exact ⟨he, hg⟩
    · exact ⟨hg, hnil⟩
    · exact ⟨hg, he⟩
  have hbr : GatePhysical (renameProgram borrow (groupsEndOdd withEnd nGroups divide)) :=
    gatePhysical_rename borrow borrow.injective _ hge
  rw [replayOdd]
  apply gatePhysical_rename _ (OB5.sig_injective 511 (by decide))
  cases divide <;> simp only [logicalReplayOdd, Bool.false_eq_true, if_false, if_true, gatePhysical_append]
  · exact ⟨⟨parity0_physical.2.2.1, fs_physical.2.1, hbr, fs_physical.2.2⟩, firstPacketOdd_physical false⟩
  · exact ⟨⟨firstPacketOdd_physical true, fs_physical.2.1, hbr, fs_physical.2.2⟩, parity0_physical.2.2.2⟩

/-! ### 6. Wire support (`segNo2400`, `Avoid8`, `1541`/`1026`-free, `510`-free, `payload0`-free) -/

private theorem swapBody_wires_ok :
    ∀ w ∈ wires SW.swapBody, ∃ k : Nat, w = base k ∧
      ((2056 ≤ k ∧ k < 2312) ∨ (770 ≤ k ∧ k < 1026) ∨ k = 2410) := by
  intro w hw
  have hcp (c : Option Wire) (xs ys : List Wire) (q : Wire) (hq : q ∈ wires (copyRegister c xs ys)) :
      q ∈ c.toList ∨ q ∈ xs ∨ q ∈ ys := by
    have hm := List.mem_toFinset.mp (copyRegister_wires_subset c xs ys hq)
    simp only [List.mem_append] at hm; tauto
  have hr : (balancedSharedPorts base (base 2409)).r = wireBlock base 2056 256 := balancedSharedPorts_r base (base 2409)
  have hy : (balancedSharedPorts base (base 2409)).y = wireBlock base 770 256 := balancedSharedPorts_y base (base 2409)
  rw [SW.swapBody, swapRegisters, hr, hy, wires_append, wires_append] at hw
  simp only [Finset.mem_union] at hw
  rcases hw with (h | h) | h
  · rcases hcp _ _ _ w h with h | h | h
    · simp at h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; exact ⟨k, rfl, Or.inr (Or.inl (List.mem_range'_1.mp hk))⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; exact ⟨k, rfl, Or.inl (List.mem_range'_1.mp hk)⟩
  · rcases hcp _ _ _ w h with h | h | h
    · simp only [Option.toList_some, List.mem_singleton] at h; exact ⟨2410, h, Or.inr (Or.inr rfl)⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; exact ⟨k, rfl, Or.inl (List.mem_range'_1.mp hk)⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; exact ⟨k, rfl, Or.inr (Or.inl (List.mem_range'_1.mp hk))⟩
  · rcases hcp _ _ _ w h with h | h | h
    · simp at h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; exact ⟨k, rfl, Or.inr (Or.inl (List.mem_range'_1.mp hk))⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h; exact ⟨k, rfl, Or.inl (List.mem_range'_1.mp hk)⟩

private theorem bodyOdd_wires_ok (divide : Bool) :
    ∀ w ∈ wires (bodyOdd divide),
      ∃ k : Nat, w = base k ∧
        ((2056 ≤ k ∧ k < 2312) ∨ (770 ≤ k ∧ k < 1026) ∨ (512 ≤ k ∧ k < 765 ∧ k ≠ 760) ∨
         k = 1540 ∨ k = 768 ∨ k = 1797 ∨ k = 1027 ∨ k = 2409 ∨ k = 2410) := by
  intro w hw
  have hsub : w ∈ wires (halfOdd divide) ∨ w ∈ wires SW.swapBody := by
    cases divide <;> simp only [bodyOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hw <;> tauto
  rcases hsub with h | h
  · obtain ⟨k, rfl, hk⟩ := halfOdd_wires_ok divide w h; exact ⟨k, rfl, by omega⟩
  · obtain ⟨k, rfl, hk⟩ := swapBody_wires_ok w h; exact ⟨k, rfl, by omega⟩

/-- Logical pre-placement wire invariant for packet `j` (allows `515..718`, `768`,
    and packet `j`'s history `5*j..5*j+4, 1028+5*j..1028+5*j+4`; excludes `760, 763..767, 2312, 1541, 1026`). -/
private def PacketOutWire (j : Nat) (w : Wire) : Prop :=
  ∃ k : Nat, w = base k ∧
    ((5 * j ≤ k ∧ k < 5 * j + 5) ∨ (1028 + 5 * j ≤ k ∧ k < 1028 + 5 * j + 5) ∨
     (512 ≤ k ∧ k < 763 ∧ k ≠ 760) ∨ k = 768 ∨
     (770 ≤ k ∧ k < 1026) ∨ k = 1027 ∨ k = 1540 ∨ k = 1797 ∨
     (2056 ≤ k ∧ k < 2312) ∨ k = 2409 ∨ k = 2410)

private theorem cellOdd_wires_pkt (divide : Bool) (j idx : Nat) (hj : j < 102)
    (hlo : 5 * j ≤ idx) (hhi : idx < 5 * j + 5) :
    ∀ w ∈ wires (cellOdd divide (base idx) (base (1028 + idx))), PacketOutWire j w := by
  intro w hw
  rw [cellOdd, renameProgram_support] at hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨k, rfl, hk⟩ := bodyOdd_wires_ok divide u hu
  have hev := cellPermQ2_eval (base idx) (base (1028 + idx)) (base_ne idx (1028 + idx) (by omega))
    ⟨base_ne idx 763 (by omega), base_ne idx 764 (by omega), base_ne idx 2409 (by omega), base_ne idx 2410 (by omega)⟩
    ⟨base_ne (1028 + idx) 763 (by omega), base_ne (1028 + idx) 764 (by omega),
     base_ne (1028 + idx) 2409 (by omega), base_ne (1028 + idx) 2410 (by omega)⟩
  by_cases h1 : k = 2409
  · subst h1; rw [hev.1]; exact ⟨idx, rfl, by omega⟩
  by_cases h2 : k = 2410
  · subst h2; rw [hev.2.1]; exact ⟨1028 + idx, rfl, by omega⟩
  by_cases h3 : k = 764
  · subst h3; rw [hev.2.2.1]; exact ⟨2409, rfl, by omega⟩
  by_cases h4 : k = 763
  · subst h4; rw [hev.2.2.2.1]; exact ⟨2410, rfl, by omega⟩
  · rw [hev.2.2.2.2.2.2 (base k) (base_ne k idx (by omega)) (base_ne k (1028 + idx) (by omega))
      (base_ne k 763 h4) (base_ne k 764 h3) (base_ne k 2409 h1) (base_ne k 2410 h2)]
    exact ⟨k, rfl, by omega⟩

private theorem tapeLetter_pair (k : Nat) (hk : k < 512) :
    (tapeLetter k).1 = (base k, base (1028 + k)) := by
  have h := mixedTape_base_getD k hk
  simp only [tapeLetter, h]

private theorem rawReplayOdd_wires_pkt (divide : Bool) (j : Nat) (hj : j < 102)
    (ls : List MixedTranscriptLetter)
    (hl : ∀ l ∈ ls, ∃ idx, 5 * j ≤ idx ∧ idx < 5 * j + 5 ∧ l.1 = (base idx, base (1028 + idx))) :
    ∀ w ∈ wires (rawReplayOdd divide ls), PacketOutWire j w := by
  induction ls with
  | nil => intro w hw; simp [rawReplayOdd, wires] at hw
  | cons l ls ih =>
    intro w hw
    have h0 := hl l List.mem_cons_self
    have hsub : w ∈ wires (cellOdd divide l.1.1 l.1.2) ∨ w ∈ wires (rawReplayOdd divide ls) := by
      cases divide <;> simp only [rawReplayOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hw <;> tauto
    rcases hsub with h | h
    · obtain ⟨idx, hlo, hhi, heq⟩ := h0
      rw [congrArg Prod.fst heq, congrArg Prod.snd heq] at h
      exact cellOdd_wires_pkt divide j idx hj hlo hhi w h
    · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) w h

private theorem payload0_val (i : Fin 8) :
    ∃ k : Nat, payload0 i = base k ∧ (k < 5 ∨ k = 1028 ∨ k = 1029 ∨ k = 1031) := by
  fin_cases i
  · exact ⟨0, rfl, by omega⟩
  · exact ⟨1028, rfl, by omega⟩
  · exact ⟨1, rfl, by omega⟩
  · exact ⟨1029, rfl, by omega⟩
  · exact ⟨2, rfl, by omega⟩
  · exact ⟨3, rfl, by omega⟩
  · exact ⟨1031, rfl, by omega⟩
  · exact ⟨4, rfl, by omega⟩

private theorem H_ne_payload0 (k : Nat) (hk : k < 204) (i : Fin 8) :
    base (Placement5.H k) ≠ payload0 i := by
  obtain ⟨m, he, hm⟩ := payload0_val i
  rw [he]
  have hH : Placement5.H k = 1030 + 5 * (k / 2) + 2 * (k % 2) := rfl
  apply base_ne; omega

private theorem pi_pkt_ok (j : Nat) (hj : j < 102) {w : Wire} (hw : PacketOutWire j w) :
    (PreSigOk (shifted (Placement5.pi j) w) ∨ shifted (Placement5.pi j) w = base 768) ∧
    shifted (Placement5.pi j) w ≠ base 510 ∧
    (1 ≤ j → ∀ i : Fin 8, shifted (Placement5.pi j) w ≠ payload0 i) := by
  obtain ⟨k, rfl, hk⟩ := hw
  rw [shifted_base]
  by_cases hwr : Placement5.workRegion k
  · have hm : k - 515 < 204 := by unfold Placement5.workRegion at hwr; omega
    have heq : k = Placement5.W (k - 515) := by unfold Placement5.W Placement5.workRegion at *; omega
    rw [heq]
    by_cases h0 : k - 515 = 2 * j
    · rw [h0, Placement5.pi_selected_even j hj]
      refine ⟨Or.inl ⟨717, rfl, by omega⟩, base_ne 717 510 (by omega), fun _ i => ?_⟩
      obtain ⟨m, he, hmv⟩ := payload0_val i; rw [he]; exact base_ne 717 m (by omega)
    by_cases h1 : k - 515 = 2 * j + 1
    · rw [h1, Placement5.pi_selected_odd j hj]
      refine ⟨Or.inl ⟨718, rfl, by omega⟩, base_ne 718 510 (by omega), fun _ i => ?_⟩
      obtain ⟨m, he, hmv⟩ := payload0_val i; rw [he]; exact base_ne 718 m (by omega)
    · rw [Placement5.pi_other j (k - 515) hj hm h0 h1]
      have hb := Placement5.H_bound (k - 515) hm
      exact ⟨Or.inl ⟨Placement5.H (k - 515), rfl, by omega⟩, base_ne _ 510 (by omega),
        fun _ i => H_ne_payload0 (k - 515) hm i⟩
  · by_cases hhr : Placement5.holeRegion k
    · have hrec := Placement5.hole_recover k hhr
      have hk_in : 1028 + 5 * j ≤ k ∧ k < 1028 + 5 * j + 5 := by
        have hb := Placement5.H_bound (Placement5.holeIndex k) hrec.1; omega
      have hH_eq : Placement5.H (Placement5.holeIndex k) = 1030 + 5 * (Placement5.holeIndex k / 2) + 2 * (Placement5.holeIndex k % 2) := rfl
      have hidx : Placement5.holeIndex k = 2 * j ∨ Placement5.holeIndex k = 2 * j + 1 := by omega
      have hfix : Placement5.pi j k = k := by
        rw [← hrec.2]
        rcases hidx with h | h <;> rw [h]
        · exact Placement5.pi_current_even j hj
        · exact Placement5.pi_current_odd j hj
      rw [hfix]
      refine ⟨Or.inl ⟨k, rfl, by omega⟩, base_ne k 510 (by omega), fun hj1 i => ?_⟩
      obtain ⟨m, he, hmv⟩ := payload0_val i; rw [he]; exact base_ne k m (by omega)
    · have hout : ¬Placement5.zeroRegion k := fun h => h.elim hwr hhr
      have hnw : ¬(515 ≤ k ∧ k ≤ 718) := hwr
      rw [Placement5.pi_outside j k hj hout]
      refine ⟨?_, base_ne k 510 (by omega), fun hj1 i => ?_⟩
      · by_cases h768 : k = 768
        · exact Or.inr (congrArg base h768)
        · exact Or.inl ⟨k, rfl, by omega⟩
      · obtain ⟨m, he, hmv⟩ := payload0_val i; rw [he]; exact base_ne k m (by omega)

private theorem basePacketOdd_wires_pkt (divide : Bool) (j : Nat) (hj : j < 102) :
    ∀ w ∈ wires (basePacketOdd divide j), PacketOutWire j w := by
  have hcodec (P : Program) (hP : P = History5.encode base (5 * j) ∨ P = History5.decode base (5 * j))
      (w : Wire) (hw : w ∈ wires P) : PacketOutWire j w := by
    obtain ⟨r, rfl⟩ := History5.history_gate_mem base (5 * j) P hP w hw
    have hr := r.isLt
    refine ⟨History5.historyId (5 * j) r, rfl, ?_⟩
    unfold History5.historyId; split_ifs <;> omega
  intro w hw
  rw [basePacketOdd, wires_append, wires_append] at hw
  simp only [Finset.mem_union] at hw
  rcases hw with (h | h) | h
  · exact hcodec _ (Or.inr rfl) w h
  · refine rawReplayOdd_wires_pkt divide j hj (Replay5.letters j) ?_ w h
    intro l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    have ht' := List.mem_range.mp ht
    exact ⟨5 * j + t, by omega, by omega, tapeLetter_pair (5 * j + t) (by omega)⟩
  · exact hcodec _ (Or.inl rfl) w h

private theorem packetOdd_wires_ok (divide : Bool) (j : Nat) (hj1 : 1 ≤ j) (hj : j < 102) :
    ∀ w ∈ wires (packetOdd divide j),
      (PreSigOk w ∨ w = base 768) ∧ w ≠ base 510 ∧ (∀ i : Fin 8, w ≠ payload0 i) := by
  intro w hw
  rw [packetOdd, renameProgram_support] at hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  have h := pi_pkt_ok j hj (basePacketOdd_wires_pkt divide j hj u hu)
  exact ⟨h.1, h.2.1, h.2.2 hj1⟩

private theorem groupsOdd_wires_ok (divide : Bool) (j n : Nat) (hj1 : 1 ≤ j) (hb : j + n ≤ 102) :
    ∀ w ∈ wires (groupsOdd divide j n),
      (PreSigOk w ∨ w = base 768) ∧ w ≠ base 510 ∧ (∀ i : Fin 8, w ≠ payload0 i) := by
  induction n generalizing j with
  | zero => intro w hw; simp [groupsOdd, wires] at hw
  | succ n ih =>
    intro w hw
    have hsub : w ∈ wires (packetOdd divide j) ∨ w ∈ wires (groupsOdd divide (j + 1) n) := by
      cases divide <;> simp only [groupsOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hw <;> tauto
    rcases hsub with h | h
    · exact packetOdd_wires_ok divide j hj1 (by omega) w h
    · exact ih (j + 1) (by omega) (by omega) w h

private theorem endPacketOdd_wires_ok (divide : Bool) :
    ∀ w ∈ wires (endPacketOdd divide),
      (PreSigOk w ∨ w = base 768) ∧ (∀ i : Fin 8, w ≠ payload0 i) := by
  intro w hw
  rw [endPacketOdd, renameProgram_support, renameProgram_support] at hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨k, rfl, hk⟩ := halfOdd_wires_ok divide u hu
  have hev := endPermQ2_eval
  have hm : ∃ m : Nat, endPermQ2 (base k) = base m ∧
      (m = 510 ∨ (512 ≤ m ∧ m < 763 ∧ m ≠ 760) ∨ m = 768 ∨
       (770 ≤ m ∧ m < 1026) ∨ m = 1027 ∨ m = 1540 ∨ m = 1797 ∨
       (2056 ≤ m ∧ m < 2312) ∨ m = 2409 ∨ m = 2410) := by
    by_cases h1 : k = 2409
    · subst h1; exact ⟨510, hev.1, by omega⟩
    by_cases h2 : k = 764
    · subst h2; exact ⟨2409, hev.2.1, by omega⟩
    by_cases h3 : k = 763
    · subst h3; exact ⟨2410, hev.2.2.2.1, by omega⟩
    · exact ⟨k, hev.2.2.2.2.2 (base k) (base_ne k 510 (by omega)) (base_ne k 763 h3)
        (base_ne k 764 h2) (base_ne k 2409 h1) (base_ne k 2410 (by omega)), by omega⟩
  obtain ⟨m, hmeq, hm⟩ := hm
  rw [hmeq, shifted_base]
  by_cases hwr : Placement5.workRegion m
  · have hidx : m - 515 < 204 := by unfold Placement5.workRegion at hwr; omega
    have hme : m = Placement5.W (m - 515) := by unfold Placement5.W Placement5.workRegion at *; omega
    rw [hme, Placement5.pi0_W _ hidx]
    have hb := Placement5.H_bound (m - 515) hidx
    exact ⟨Or.inl ⟨Placement5.H (m - 515), rfl, by omega⟩, fun i => H_ne_payload0 (m - 515) hidx i⟩
  · have hout : ¬Placement5.zeroRegion m := by
      intro h; rcases h with h | h
      · exact hwr h
      · unfold Placement5.holeRegion at h; omega
    have hnw : ¬(515 ≤ m ∧ m ≤ 718) := hwr
    rw [Placement5.pi0_outside m hout]
    refine ⟨?_, fun i => ?_⟩
    · by_cases h768 : m = 768
      · exact Or.inr (congrArg base h768)
      · exact Or.inl ⟨m, rfl, by omega⟩
    · obtain ⟨t, he, htv⟩ := payload0_val i; rw [he]; exact base_ne m t (by omega)

theorem groupsEndOdd_wires_ok (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool) :
    ∀ w ∈ wires (groupsEndOdd withEnd nGroups divide),
      (PreSigOk w ∨ w = base 768) ∧
      (withEnd = false → w ≠ base 510) ∧
      (∀ i : Fin 8, w ≠ payload0 i) := by
  intro w hw
  have hsub : w ∈ wires (groupsOdd divide 1 nGroups) ∨ (withEnd = true ∧ w ∈ wires (endPacketOdd divide)) := by
    cases divide <;> cases withEnd <;>
      simp only [groupsEndOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union, wires,
        Finset.notMem_empty, or_false, false_or] at hw
    · exact Or.inl hw
    · rcases hw with h | h; exact Or.inr ⟨rfl, h⟩; exact Or.inl h
    · exact Or.inl hw
    · rcases hw with h | h; exact Or.inl h; exact Or.inr ⟨rfl, h⟩
  rcases hsub with h | ⟨rfl, h⟩
  · have hg := groupsOdd_wires_ok divide 1 nGroups (le_refl 1) (by omega) w h
    exact ⟨hg.1, fun _ => hg.2.1, hg.2.2⟩
  · have he := endPacketOdd_wires_ok divide w h
    exact ⟨he.1, fun hc => absurd hc (by decide), he.2⟩

private theorem borrow_groupsEndOdd_ok (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool) :
    ∀ w ∈ wires (renameProgram borrow (groupsEndOdd withEnd nGroups divide)),
      PreSigOk w ∧ (withEnd = false → w ≠ base 510) := by
  intro w hw
  rw [renameProgram_support] at hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  have h := groupsEndOdd_wires_ok withEnd nGroups hn divide u hu
  have hne0 : u ≠ base 0 := h.2.2 0
  rcases h.1 with hok | rfl
  · by_cases h768 : u = base 768
    · subst h768
      rw [borrow, Equiv.swap_apply_left]
      exact ⟨⟨0, rfl, by omega⟩, fun _ => base_ne 0 510 (by omega)⟩
    · rw [borrow, Equiv.swap_apply_of_ne_of_ne h768 hne0]
      exact ⟨hok, h.2.1⟩
  · rw [borrow, Equiv.swap_apply_left]
    exact ⟨⟨0, rfl, by omega⟩, fun _ => base_ne 0 510 (by omega)⟩

private theorem firstBodyOdd_wires_ok (divide : Bool) :
    ∀ w ∈ wires (firstBodyOdd divide), PacketOutWire 0 w ∧ w ≠ base 0 := by
  have hsw : ∀ w ∈ wires (renameProgram (Equiv.swap (base 1029) (base 2410)) SW.swapBody),
      PacketOutWire 0 w ∧ w ≠ base 0 := by
    intro w hw; rw [renameProgram_support] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨k, rfl, hk⟩ := swapBody_wires_ok u hu
    by_cases h1 : k = 2410
    · subst h1; rw [Equiv.swap_apply_right]; exact ⟨⟨1029, rfl, by omega⟩, base_ne 1029 0 (by omega)⟩
    · rw [Equiv.swap_apply_of_ne_of_ne (base_ne k 1029 (by omega)) (base_ne k 2410 h1)]
      exact ⟨⟨k, rfl, by omega⟩, base_ne k 0 (by omega)⟩
  have htl : ∀ w ∈ wires (rawReplayOdd divide OneBankReplay5.firstTailLetters),
      PacketOutWire 0 w ∧ w ≠ base 0 := by
    intro w hw
    have hl : ∀ l ∈ OneBankReplay5.firstTailLetters, ∃ idx, 2 ≤ idx ∧ idx < 5 ∧ l.1 = (base idx, base (1028 + idx)) := by
      intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht' := List.mem_range'_1.mp ht
      exact ⟨t, by omega, by omega, tapeLetter_pair t (by omega)⟩
    have hstep : ∀ ls : List MixedTranscriptLetter,
        (∀ l ∈ ls, ∃ idx, 2 ≤ idx ∧ idx < 5 ∧ l.1 = (base idx, base (1028 + idx))) →
        ∀ u ∈ wires (rawReplayOdd divide ls), PacketOutWire 0 u ∧ u ≠ base 0 := by
      intro ls; induction ls with
      | nil => intro _ u hu; simp [rawReplayOdd, wires] at hu
      | cons l ls ih =>
        intro hls u hu
        have hsub : u ∈ wires (cellOdd divide l.1.1 l.1.2) ∨ u ∈ wires (rawReplayOdd divide ls) := by
          cases divide <;> simp only [rawReplayOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hu <;> tauto
        rcases hsub with h | h
        · obtain ⟨idx, h2, h5, heq⟩ := hls l List.mem_cons_self
          rw [congrArg Prod.fst heq, congrArg Prod.snd heq] at h
          have hpkt := cellOdd_wires_pkt divide 0 idx (by decide) (by omega) (by omega) u h
          have hne0 : u ≠ base 0 := by
            rw [cellOdd, renameProgram_support] at h
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
            obtain ⟨k, rfl, hk⟩ := bodyOdd_wires_ok divide v hv
            have hev := cellPermQ2_eval (base idx) (base (1028 + idx)) (base_ne idx (1028 + idx) (by omega))
              ⟨base_ne idx 763 (by omega), base_ne idx 764 (by omega), base_ne idx 2409 (by omega), base_ne idx 2410 (by omega)⟩
              ⟨base_ne (1028 + idx) 763 (by omega), base_ne (1028 + idx) 764 (by omega),
               base_ne (1028 + idx) 2409 (by omega), base_ne (1028 + idx) 2410 (by omega)⟩
            by_cases c1 : k = 2409
            · subst c1; rw [hev.1]; exact base_ne idx 0 (by omega)
            by_cases c2 : k = 2410
            · subst c2; rw [hev.2.1]; exact base_ne (1028 + idx) 0 (by omega)
            by_cases c3 : k = 764
            · subst c3; rw [hev.2.2.1]; exact base_ne 2409 0 (by omega)
            by_cases c4 : k = 763
            · subst c4; rw [hev.2.2.2.1]; exact base_ne 2410 0 (by omega)
            · rw [hev.2.2.2.2.2.2 (base k) (base_ne k idx (by omega)) (base_ne k (1028 + idx) (by omega))
                (base_ne k 763 c4) (base_ne k 764 c3) (base_ne k 2409 c1) (base_ne k 2410 c2)]
              exact base_ne k 0 (by omega)
          exact ⟨hpkt, hne0⟩
        · exact ih (fun x hx => hls x (List.mem_cons_of_mem _ hx)) u h
    exact hstep _ hl w hw
  have hjoint (w : Wire) (hw : JointQ2Wire w) : PacketOutWire 0 w ∧ w ≠ base 0 := by
    obtain ⟨k, rfl, hk⟩ := hw
    exact ⟨⟨k, rfl, by omega⟩, base_ne k 0 (by omega)⟩
  intro w hw
  cases divide <;> simp only [firstBodyOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hw
  · rcases hw with h | (h | h)
    · exact htl w h
    · exact hsw w h
    · exact hjoint w (jointD_Q2_wires_ok w h)
  · rcases hw with h | (h | h)
    · exact hjoint w (jointGD_Q2_wires_ok w h)
    · exact hsw w h
    · exact htl w h

private theorem firstPacketOdd_wires_ok (divide : Bool) :
    ∀ w ∈ wires (firstPacketOdd divide), PreSigOk w ∧ w ≠ base 510 := by
  have hcod (P : Program) (hP : wires P = wires (History5.encode base 0)) (w : Wire) (hw : w ∈ wires P) :
      PacketOutWire 0 w := by
    rw [hP] at hw
    obtain ⟨r, rfl⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) w hw
    have hr := r.isLt; refine ⟨History5.historyId 0 r, rfl, ?_⟩
    unfold History5.historyId; split_ifs <;> omega
  have hcodD : wires (History5.decode base 0) = wires (History5.encode base 0) := by
    have hm : wires (History5.encode base 0) = (Finset.range 10).image (MeasuredCodec5.label (History5.historyMap base 0)) := by
      rw [History5.encode, MeasuredCodec5.encodeAt, renameProgram_support]
      have hme : wires MeasuredCodec5.encode = Finset.range 10 := by decide +kernel
      rw [hme]
    rw [History5.decode, MeasuredCodec5.decodeAt, renameProgram_support, hm]
    have hmd : wires MeasuredCodec5.decode = Finset.range 10 := by decide +kernel
    rw [hmd]
  have hbase_pkt (u : Wire) (hu : u ∈ wires (baseFirstPacketOdd divide)) :
      PacketOutWire 0 u ∧ u ≠ base 768 := by
    have hfb := firstBodyOdd_wires_ok divide
    have hg0_av : base 768 ∉ wires (G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyOdd divide)) :=
      G0CarryLoan5.avoids_carry (base 1028) (base 0) (base 768) (firstBodyOdd divide)
        (base_ne 768 1028 (by omega)) (base_ne 768 0 (by omega)) (fun hm => (hfb _ hm).2 rfl)
    have hg0_mem (x : Wire) (hx : x ∈ wires (G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyOdd divide))) :
        PacketOutWire 0 x := by
      have hx := G0CarryLoan5.support (base 1028) (base 0) (base 768) (firstBodyOdd divide) hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx
      · exact ⟨1028, rfl, by omega⟩
      · exact ⟨0, rfl, by omega⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hyo := hfb y hy
        by_cases h768 : y = base 768
        · subst h768; rw [Equiv.swap_apply_left]; exact ⟨0, rfl, by omega⟩
        · rw [Equiv.swap_apply_of_ne_of_ne h768 hyo.2]; exact hyo.1
    have hcod_ne768 (P : Program) (hP : wires P = wires (History5.encode base 0)) (x : Wire) (hx : x ∈ wires P) :
        x ≠ base 768 := by
      rw [hP] at hx
      obtain ⟨r, rfl⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) x hx
      have hr := r.isLt; apply base_ne; unfold History5.historyId; split_ifs <;> omega
    cases divide <;> simp only [baseFirstPacketOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hu
    · rcases hu with h | (h | h)
      · exact ⟨hcod _ parity0_wires_eq.2.1 u h, hcod_ne768 _ parity0_wires_eq.2.1 u h⟩
      · exact ⟨hg0_mem u h, fun e => hg0_av (e ▸ h)⟩
      · exact ⟨hcod _ rfl u h, hcod_ne768 _ rfl u h⟩
    · rcases hu with h | (h | h)
      · exact ⟨hcod _ hcodD u h, hcod_ne768 _ hcodD u h⟩
      · exact ⟨hg0_mem u h, fun e => hg0_av (e ▸ h)⟩
      · exact ⟨hcod _ parity0_wires_eq.1 u h, hcod_ne768 _ parity0_wires_eq.1 u h⟩
  intro w hw
  rw [firstPacketOdd, renameProgram_support] at hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  have hb := hbase_pkt u hu
  have hp := pi_pkt_ok 0 (by decide) hb.1
  refine ⟨?_, hp.2.1⟩
  rcases hp.1 with hok | h768
  · exact hok
  · exfalso
    have hfix : shifted (Placement5.pi 0) (base 768) = base 768 := by
      rw [shifted_base, Placement5.pi_outside 0 768 (by decide)]
      unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion; omega
    exact hb.2 ((shifted (Placement5.pi 0)).injective (h768.trans hfix.symm))

private theorem parity0_wires_preSigOk :
    (∀ w ∈ wires toParity0, PreSigOk w ∧ w ≠ base 510) ∧
    (∀ w ∈ wires fromParity0, PreSigOk w ∧ w ≠ base 510) := by
  have h1 (w : Wire) (hw : w ∈ wires (History5.encode base 0)) : PreSigOk w ∧ w ≠ base 510 := by
    obtain ⟨r, rfl⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) w hw
    have hr := r.isLt; refine ⟨⟨History5.historyId 0 r, rfl, ?_⟩, base_ne _ 510 ?_⟩ <;>
      (unfold History5.historyId; split_ifs <;> omega)
  exact ⟨fun w hw => h1 w (parity0_wires_eq.2.2.1 ▸ hw), fun w hw => h1 w (parity0_wires_eq.2.2.2 ▸ hw)⟩

theorem replayOdd_wires_ok (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool) :
    ∀ w ∈ wires (replayOdd withEnd nGroups divide),
      w ∈ segNo2400 ∧ Avoid8 w ∧ w ≠ base 1541 ∧ w ≠ base 1026 ∧ (withEnd = false → w ≠ base 510) := by
  intro w hw
  rw [replayOdd, renameProgram_support] at hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
  have hlog : PreSigOk u ∧ (withEnd = false → u ≠ base 510) := by
    cases divide <;> simp only [logicalReplayOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hu
    · rcases hu with (h | (h | (h | h))) | h
      · have a := parity0_wires_preSigOk.1 u h; exact ⟨a.1, fun _ => a.2⟩
      · have a := fs_wires_preSigOk.1 u h; exact ⟨a.1, fun _ => a.2⟩
      · exact borrow_groupsEndOdd_ok withEnd nGroups hn false u h
      · have a := fs_wires_preSigOk.2 u h; exact ⟨a.1, fun _ => a.2⟩
      · have a := firstPacketOdd_wires_ok false u h; exact ⟨a.1, fun _ => a.2⟩
    · rcases hu with (h | (h | (h | h))) | h
      · have a := firstPacketOdd_wires_ok true u h; exact ⟨a.1, fun _ => a.2⟩
      · have a := fs_wires_preSigOk.1 u h; exact ⟨a.1, fun _ => a.2⟩
      · exact borrow_groupsEndOdd_ok withEnd nGroups hn true u h
      · have a := fs_wires_preSigOk.2 u h; exact ⟨a.1, fun _ => a.2⟩
      · have a := parity0_wires_preSigOk.2 u h; exact ⟨a.1, fun _ => a.2⟩
  have hs := sig511_preSigOk hlog.1
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, fun hwe => sig511_preSigOk_no510 hlog.1 (hlog.2 hwe)⟩

theorem replayOdd_avoid_high (nGroups : Nat) (h1 : 1 ≤ nGroups) (hn : nGroups ≤ 101) (divide : Bool)
    (l : Nat) (hl : (5 * (nGroups + 1) ≤ l ∧ l < 512) ∨ (1028 + 5 * (nGroups + 1) ≤ l ∧ l < 1538 ∧ ¬Placement5.holeRegion l)) :
    OB5.sig 511 (base l) ∉ wires (replayOdd false nGroups divide) ∧
    OB5.sig 511 (base l) ∉ wires centerOddPlaced ∧
    OB5.sig 511 (base l) ∉ wires canonOddPlaced := by
  have hnz : ¬Placement5.zeroRegion l := by
    intro h; rcases h with h | h
    · unfold Placement5.workRegion at h; omega
    · rcases hl with ⟨_, _⟩ | ⟨_, _, hnh⟩
      · unfold Placement5.holeRegion at h; omega
      · exact hnh h
  have hpi_fix (j : Nat) (hj : j < 102) : shifted (Placement5.pi j) (base l) = base l := by
    rw [shifted_base, Placement5.pi_outside j l hj hnz]
  have hpi0_fix : shifted Placement5.pi0 (base l) = base l := by
    rw [shifted_base, Placement5.pi0_outside l hnz]
  have hnot_pkt (j : Nat) (hj : j ≤ nGroups) (u : Wire) (hu : PacketOutWire j u) : u ≠ base l := by
    obtain ⟨k, rfl, hk⟩ := hu; apply base_ne; omega
  have hnot_first : base l ∉ wires (firstPacketOdd divide) := by
    intro hm; rw [firstPacketOdd, renameProgram_support] at hm
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
    have := (shifted (Placement5.pi 0)).injective (he.trans (hpi_fix 0 (by decide)).symm); subst this
    have hfb := firstBodyOdd_wires_ok divide
    have hcod (P : Program) (hP : wires P = wires (History5.encode base 0)) (x : Wire) (hx : x ∈ wires P) : PacketOutWire 0 x := by
      rw [hP] at hx; obtain ⟨r, rfl⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) x hx
      have hr := r.isLt; refine ⟨History5.historyId 0 r, rfl, ?_⟩; unfold History5.historyId; split_ifs <;> omega
    have hcodD : wires (History5.decode base 0) = wires (History5.encode base 0) := by
      rw [History5.decode, MeasuredCodec5.decodeAt, History5.encode, MeasuredCodec5.encodeAt,
          renameProgram_support, renameProgram_support]
      have h1 : wires MeasuredCodec5.decode = wires MeasuredCodec5.encode := by decide +kernel
      rw [h1]
    have hg0 (x : Wire) (hx : x ∈ wires (G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyOdd divide))) :
        PacketOutWire 0 x := by
      have hx := G0CarryLoan5.support (base 1028) (base 0) (base 768) (firstBodyOdd divide) hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx
      · exact ⟨1028, rfl, by omega⟩
      · exact ⟨0, rfl, by omega⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have hyo := hfb y hy
        by_cases h768 : y = base 768
        · subst h768; rw [Equiv.swap_apply_left]; exact ⟨0, rfl, by omega⟩
        · rw [Equiv.swap_apply_of_ne_of_ne h768 hyo.2]; exact hyo.1
    cases divide <;> simp only [baseFirstPacketOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hu
    · rcases hu with h | (h | h)
      · exact hnot_pkt 0 (by omega) _ (hcod _ parity0_wires_eq.2.1 _ h) rfl
      · exact hnot_pkt 0 (by omega) _ (hg0 _ h) rfl
      · exact hnot_pkt 0 (by omega) _ (hcod _ rfl _ h) rfl
    · rcases hu with h | (h | h)
      · exact hnot_pkt 0 (by omega) _ (hcod _ hcodD _ h) rfl
      · exact hnot_pkt 0 (by omega) _ (hg0 _ h) rfl
      · exact hnot_pkt 0 (by omega) _ (hcod _ parity0_wires_eq.1 _ h) rfl
  have hnot_grp : ∀ m j, 1 ≤ j → j + m ≤ nGroups + 1 → base l ∉ wires (groupsOdd divide j m) := by
    intro m; induction m with
    | zero => intro _ _ _ hm; rw [groupsOdd, wires_nil] at hm; exact Finset.notMem_empty _ hm
    | succ m ih =>
      intro j hj1 hb hm
      have hsub : base l ∈ wires (packetOdd divide j) ∨ base l ∈ wires (groupsOdd divide (j + 1) m) := by
        cases divide <;> simp only [groupsOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hm <;> tauto
      rcases hsub with h | h
      · rw [packetOdd, renameProgram_support] at h
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
        have := (shifted (Placement5.pi j)).injective (he.trans (hpi_fix j (by omega)).symm); subst this
        exact hnot_pkt j (by omega) _ (basePacketOdd_wires_pkt divide j (by omega) _ hu) rfl
      · exact ih (j + 1) (by omega) (by omega) h
  have hnot_fs : base l ∉ wires fsClear ∧ base l ∉ wires fsUnprefix := by
    have hmem : ∀ w ∈ (Finset.range 12).image fsLabel, w ≠ base l := fun w hw => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
      have hr' := Finset.mem_range.mp hr
      have hval : ∃ k, fsLabel r = base k ∧ (k < 5 ∨ (1028 ≤ k ∧ k ≤ 1037)) := by
        interval_cases r
        · exact ⟨0, rfl, by omega⟩
        · exact ⟨1028, rfl, by omega⟩
        · exact ⟨1, rfl, by omega⟩
        · exact ⟨1029, rfl, by omega⟩
        · exact ⟨2, rfl, by omega⟩
        · exact ⟨1030, rfl, by omega⟩
        · exact ⟨3, rfl, by omega⟩
        · exact ⟨1031, rfl, by omega⟩
        · exact ⟨4, rfl, by omega⟩
        · exact ⟨1032, rfl, by omega⟩
        · exact ⟨1035, rfl, by omega⟩
        · exact ⟨1037, rfl, by omega⟩
      obtain ⟨k, hkeq, hk⟩ := hval
      rw [hkeq]; exact base_ne k l (by omega)
    exact ⟨fun hm => hmem _ (fs_supports.2.1 ▸ hm) rfl, fun hm => hmem _ (fs_supports.2.2 ▸ hm) rfl⟩
  have hnot_par : base l ∉ wires toParity0 ∧ base l ∉ wires fromParity0 := by
    have hmem : ∀ w ∈ wires (History5.encode base 0), w ≠ base l := fun w hw => by
      obtain ⟨r, rfl⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) w hw
      have hr := r.isLt; apply base_ne; unfold History5.historyId; split_ifs <;> omega
    exact ⟨fun hm => hmem _ (parity0_wires_eq.2.2.1 ▸ hm) rfl, fun hm => hmem _ (parity0_wires_eq.2.2.2 ▸ hm) rfl⟩
  have hnot_bor : base l ∉ wires (renameProgram borrow (groupsEndOdd false nGroups divide)) := by
    intro hm; rw [renameProgram_support] at hm
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
    have hfix : borrow (base l) = base l :=
      Equiv.swap_apply_of_ne_of_ne (base_ne l 768 (by omega)) (base_ne l 0 (by omega))
    have := borrow.injective (he.trans hfix.symm); subst this
    rw [groupsEndOdd] at hu
    cases divide <;> simp only [Bool.false_eq_true, if_false, if_true, wires_append, wires_nil,
      Finset.union_empty, Finset.empty_union] at hu <;> exact hnot_grp nGroups 1 (le_refl 1) (by omega) hu
  have hnot_conv (P : Program) (hP : ∀ u ∈ wires P, ConvOddWire u) :
      OB5.sig 511 (base l) ∉ wires (renameProgram (OB5.sig 511) (renameProgram (shifted Placement5.pi0) P)) := by
    intro hm; rw [renameProgram_support, renameProgram_support] at hm
    obtain ⟨v, hv, he1⟩ := Finset.mem_image.mp hm
    have := OB5.sig_injective 511 (by decide) he1; subst this
    obtain ⟨u, hu, he2⟩ := Finset.mem_image.mp hv
    have := (shifted Placement5.pi0).injective (he2.trans hpi0_fix.symm); subst this
    obtain ⟨k, he3, hk⟩ := hP (base l) hu; have := base_injective he3; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hm; rw [replayOdd, renameProgram_support] at hm
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
    have := OB5.sig_injective 511 (by decide) he; subst this
    cases divide <;> simp only [logicalReplayOdd, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union] at hu
    · rcases hu with (h | (h | (h | h))) | h
      · exact hnot_par.1 h
      · exact hnot_fs.1 h
      · exact hnot_bor h
      · exact hnot_fs.2 h
      · exact hnot_first h
    · rcases hu with (h | (h | (h | h))) | h
      · exact hnot_first h
      · exact hnot_fs.1 h
      · exact hnot_bor h
      · exact hnot_fs.2 h
      · exact hnot_par.2 h
  · rw [centerOddPlaced]; exact hnot_conv centerOddQ2 centerOddQ2_wires_ok
  · rw [canonOddPlaced]; exact hnot_conv canonOddQ2 canonOddQ2_wires_ok

/-! ### 7. Semantic frame theorems (`segmentOddCore_spec_full` & `segmentOddCore_spec_env`) -/

section Semantics
attribute [local irreducible] SW.swapBody renameProgram

/-- Logical history-encoded frame with arbitrary 256-bit words `(wR, wY)` on `(r, y)`. -/
def EncodedWordFrame5 (wR wY : Nat) (origin : BasisState) (s : State) : Prop :=
  ∃ raw : State, raw.phase = s.phase ∧
    PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin wR wY raw.basis ∧ s = run (History5.allEncode base 102) [] raw

/-- Placed history-encoded frame with arbitrary 256-bit words `(wR, wY)`. -/
def EncodedWordFrame (wR wY : Nat) (origin : BasisState) (s : State) : Prop :=
  EncodedWordFrame5 wR wY origin (pullState (OB5.sig 511) s)

/-- Logical history-encoded frame with packet 0 encoded under `ParityCodec5New`. -/
def allEncodeParity0 : Program :=
  History5.otherEncode base 0 102 ++ firstEncodeParity

def EncodedWordFrameParity5 (wR wY : Nat) (origin : BasisState) (s : State) : Prop :=
  ∃ raw : State, raw.phase = s.phase ∧
    PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin wR wY raw.basis ∧ s = run allEncodeParity0 [] raw

private theorem allEncodeParity0_zero_phase (s : State)
    (hraw : Prefix1590Codec.rawCodeOf (fun q => s.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈
      Prefix1590Codec.rawWords) :
    (run allEncodeParity0 [] s).phase = s.phase := by
  have hoth : ∀ n, 5 * n ≤ 512 → (run (History5.otherEncode base 0 n) [] s).phase = s.phase := by
    intro n; induction n with
    | zero => intro _; exact congrArg State.phase (run_nil [] s)
    | succ n ih =>
      intro hb; rw [History5.otherEncode]
      split_ifs with he
      · exact ih (by omega)
      · rw [run_append]; simp only [List.take_nil, List.drop_nil]
        exact (MeasuredCodec5.encodeAt_zero_phase _ (History5.historyMap_injective base base_pool_nodup (5 * n) (by omega)) _).trans
          (ih (by omega))
  have hdisj : Disjoint (wires (History5.otherEncode base 0 102)) (wires firstEncodeParity) := by
    rw [parity0_wires_eq.1]
    exact History5.otherEncode_disjoint base base_pool_nodup 102 0 (by decide) (by decide)
  have hraw' : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] s).basis
      (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈ Prefix1590Codec.rawWords := by
    have hsame : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] s).basis
        (MeasuredCodec5.label (History5.historyMap base 0) q)) =
        Prefix1590Codec.rawCodeOf (fun q => s.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) := by
      apply rawCodeOf_congr; intro q hq
      have hm : MeasuredCodec5.label (History5.historyMap base 0) q ∈ wires (History5.encode base 0) := by
        simp only [MeasuredCodec5.label, dif_pos hq]
        exact History5.history_site_mem base 0 ⟨q, hq⟩
      exact run_preserves_outside _ [] s _ (Finset.disjoint_right.mp hdisj (parity0_wires_eq.1.symm ▸ hm))
    rw [hsame]; exact hraw
  rw [allEncodeParity0, run_append]; simp only [List.take_nil, List.drop_nil]
  exact (firstEncodeParity_spec _ [] hraw').1.trans (hoth 102 (by decide))

private theorem raw0_agree_origin (wR wY : Nat) (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (raw : State)
    (hfr : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin wR wY raw.basis) :
    ∀ q : Fin 10, raw.basis (History5.historyMap base 0 q) = origin (History5.historyMap base 0 q) := by
  intro q
  have haw := History5.history_active_away base (base 2409) ctx.hn (ctx.hp _ (by simp)) 0 (by decide) q
  have hnr : History5.historyMap base 0 q ∉ (balancedSharedPorts base (base 2409)).r := fun m =>
    haw (by simp only [sharedSites, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires,
      BalancedCleanup.Layout.r, BalancedCleanup.Layout.low, List.mem_append, List.mem_cons] at m ⊢; tauto)
  have hny : History5.historyMap base 0 q ∉ (balancedSharedPorts base (base 2409)).y := fun m =>
    haw (by simp only [sharedSites, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires,
      BalancedCleanup.Layout.y, List.mem_append, List.mem_cons] at m ⊢; tauto)
  exact hfr.2.2 _ hnr hny

private theorem origin_raw_words (origin : BasisState) (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int))) :
    Prefix1590Codec.rawCodeOf (fun q => origin (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈
      Prefix1590Codec.rawWords :=
  Prefix1590Domain.origin_raw_domain base origin x hx0 hx trace

private theorem raw_words_of_pairFrame (wR wY : Nat) (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (raw : State)
    (hfr : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin wR wY raw.basis) :
    Prefix1590Codec.rawCodeOf (fun q => raw.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈
      Prefix1590Codec.rawWords := by
  have hag := raw0_agree_origin wR wY origin ctx raw hfr
  have hfun : Prefix1590Codec.rawCodeOf (fun q => raw.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) =
      Prefix1590Codec.rawCodeOf (fun q => origin (MeasuredCodec5.label (History5.historyMap base 0) q)) := by
    apply rawCodeOf_congr; intro q hq
    simp only [MeasuredCodec5.label, dif_pos hq]; exact hag ⟨q, hq⟩
  rw [hfun]; exact origin_raw_words origin x hx0 hx trace

private theorem raw_first_trit (origin : BasisState) (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int))) :
    (origin (base 0)).toNat + 2 * (origin (base 1028)).toNat < 3 ∧
    (origin (base 0) = true ∨ origin (base 1028) = true) := by
  have hmem := origin_raw_words origin x hx0 hx trace
  have hfin : ∀ v ∈ Prefix1590Codec.rawWords,
      (v.testBit 0).toNat + 2 * (v.testBit 1).toNat < 3 ∧ (v.testBit 0 = true ∨ v.testBit 1 = true) := by
    decide +kernel
  have hv := hfin _ hmem
  have hb0 := Prefix1590Codec.rawCodeOf_testBit (fun q => origin (MeasuredCodec5.label (History5.historyMap base 0) q)) 0 (by decide)
  have hb1 := Prefix1590Codec.rawCodeOf_testBit (fun q => origin (MeasuredCodec5.label (History5.historyMap base 0) q)) 1 (by decide)
  dsimp only at hb0 hb1
  have h0 : MeasuredCodec5.label (History5.historyMap base 0) 0 = base 0 := rfl
  have h1 : MeasuredCodec5.label (History5.historyMap base 0) 1 = base 1028 := rfl
  rw [h0] at hb0; rw [h1] at hb1
  rw [← hb0, ← hb1]; exact hv

private theorem raw_legal_of_pairFrame (wR wY : Nat) (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (raw : State)
    (hfr : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin wR wY raw.basis) :
    History5.RawLegal base 102 raw.basis := by
  intro j hj
  apply (MeasuredCodec5.legalAt_iff _ _).mpr
  have hsame (q : Fin 10) : raw.basis (History5.historyMap base (5 * j) q) = origin (History5.historyMap base (5 * j) q) := by
    have haw := History5.history_active_away base (base 2409) ctx.hn (ctx.hp _ (by simp)) (5 * j) (by omega) q
    have hnr : History5.historyMap base (5 * j) q ∉ (balancedSharedPorts base (base 2409)).r := fun m =>
      haw (by simp only [sharedSites, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires,
        BalancedCleanup.Layout.r, BalancedCleanup.Layout.low, List.mem_append, List.mem_cons] at m ⊢; tauto)
    have hny : History5.historyMap base (5 * j) q ∉ (balancedSharedPorts base (base 2409)).y := fun m =>
      haw (by simp only [sharedSites, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires,
        BalancedCleanup.Layout.y, List.mem_append, List.mem_cons] at m ⊢; tauto)
    exact hfr.2.2 _ hnr hny
  intro i
  rw [hsame, hsame]
  exact (MeasuredCodec5.legalAt_iff _ _).mp (ctx.legal j hj) i

private theorem allEncode_not_work (q : Nat) (hq : Placement5.workRegion q ∨ q = 768) :
    base q ∉ wires (History5.allEncode base 102) := by
  intro hm
  have hs := History5.allEncode_history_support base 102 (by decide) hm
  simp only [List.mem_toFinset, List.mem_append, wireBlock, List.mem_map, List.mem_range'_1,
    base_injective.eq_iff] at hs
  rcases hq with hq | rfl
  · unfold Placement5.workRegion at hq; rcases hs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  · rcases hs with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega

private theorem encodedWordFrame5_zero_region (wR wY : Nat) (origin : BasisState)
    (ctx : OneBankReplay5.Context origin) (s : State) (h : EncodedWordFrame5 wR wY origin s) :
    ∀ q, Placement5.zeroRegion q → s.basis (base q) = false := by
  obtain ⟨raw, _, hfr, henc⟩ := h
  intro q hq
  rcases hq with hw | hh
  · have hnr : base q ∉ (balancedSharedPorts base (base 2409)).r := by
      rw [balancedSharedPorts_r]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
      rintro ⟨i, hi, he⟩; unfold Placement5.workRegion at hw; omega
    have hny : base q ∉ (balancedSharedPorts base (base 2409)).y := by
      rw [balancedSharedPorts_y]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
      rintro ⟨i, hi, he⟩; unfold Placement5.workRegion at hw; omega
    have hzero : raw.basis (base q) = false :=
      (hfr.2.2 _ hnr hny).trans (OffsetCleanupBorrowedCaller.maskBit_zero base origin ctx.env.1 q
        (by unfold Placement5.workRegion at hw; omega) (by unfold Placement5.workRegion at hw; omega))
    rw [henc]
    exact (run_preserves_outside _ [] raw _ (allEncode_not_work q (Or.inl hw))).trans hzero
  · have hrec := Placement5.hole_recover q hh
    have hleg := raw_legal_of_pairFrame wR wY origin ctx raw hfr
    rw [henc, ← hrec.2]
    exact History5.allEncode_holes_zero base base_pool_nodup raw [] hleg (Placement5.holeIndex q) hrec.1

private theorem allEncodeParity0_holes_zero (wR wY : Nat) (origin : BasisState)
    (ctx : OneBankReplay5.Context origin) (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (s : State) (h : EncodedWordFrameParity5 wR wY origin s) :
    (∀ q, Placement5.zeroRegion q → s.basis (base q) = false) ∧
    s.basis (base 768) = false ∧
    FsClean s ∧
    Prefix1590Codec.codeOf (fsPull s).basis ∈ Prefix1590Codec.canonicalCodes := by
  obtain ⟨raw, _, hfr, henc⟩ := h
  have hraw := raw_words_of_pairFrame wR wY origin ctx x hx0 hx trace raw hfr
  have hleg := raw_legal_of_pairFrame wR wY origin ctx raw hfr
  have hdisj : Disjoint (wires (History5.otherEncode base 0 102)) (wires firstEncodeParity) := by
    rw [parity0_wires_eq.1]
    exact History5.otherEncode_disjoint base base_pool_nodup 102 0 (by decide) (by decide)
  have hraw_oth : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
      (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈ Prefix1590Codec.rawWords := by
    have hsame : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
        (MeasuredCodec5.label (History5.historyMap base 0) q)) =
        Prefix1590Codec.rawCodeOf (fun q => raw.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) := by
      apply rawCodeOf_congr; intro q hq
      have hm : MeasuredCodec5.label (History5.historyMap base 0) q ∈ wires (History5.encode base 0) := by
        simp only [MeasuredCodec5.label, dif_pos hq]; exact History5.history_site_mem base 0 ⟨q, hq⟩
      exact run_preserves_outside _ [] raw _ (Finset.disjoint_right.mp hdisj (parity0_wires_eq.1.symm ▸ hm))
    rw [hsame]; exact hraw
  have hs_eq : s = run firstEncodeParity [] (run (History5.otherEncode base 0 102) [] raw) := by
    rw [henc, allEncodeParity0, run_append]; simp only [List.take_nil, List.drop_nil]
  have hpar := firstEncodeParity_spec (run (History5.otherEncode base 0 102) [] raw) [] hraw_oth
  have hoth_sub : wires (History5.otherEncode base 0 102) ⊆ wires (History5.allEncode base 102) := by
    intro q hq
    obtain ⟨k, hk, _, hm⟩ := History5.otherEncode_member base 102 0 q hq
    have hfac := History5.allEncode_factor base base_pool_nodup 102 k (by decide) hk
    -- Direct membership via induction on `allEncode`:
    have hmem : ∀ n, k < n → q ∈ wires (History5.encode base (5 * k)) → q ∈ wires (History5.allEncode base n) := by
      intro n; induction n with
      | zero => intro hc; omega
      | succ n ih =>
        intro hkn hq'
        rw [History5.allEncode, wires_append, Finset.mem_union]
        by_cases he : k = n
        · subst he; exact Or.inr hq'
        · exact Or.inl (ih (by omega) hq')
    exact hmem 102 hk hm
  have hp0_sub : wires firstEncodeParity ⊆ wires (History5.allEncode base 102) := by
    rw [parity0_wires_eq.1]
    have hmem : ∀ n, 0 < n → ∀ q ∈ wires (History5.encode base 0), q ∈ wires (History5.allEncode base n) := by
      intro n; induction n with
      | zero => intro hc; omega
      | succ n ih =>
        intro hn q hq; rw [History5.allEncode, wires_append, Finset.mem_union]
        cases n with
        | zero => exact Or.inr hq
        | succ n => exact Or.inl (ih (by omega) q hq)
    exact hmem 102 (by decide)
  have hwork_raw (q : Nat) (hq : Placement5.workRegion q ∨ q = 768) : raw.basis (base q) = false := by
    have hnr : base q ∉ (balancedSharedPorts base (base 2409)).r := by
      rw [balancedSharedPorts_r]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
      rintro ⟨i, hi, he⟩; rcases hq with hq | rfl; unfold Placement5.workRegion at hq; omega; omega
    have hny : base q ∉ (balancedSharedPorts base (base 2409)).y := by
      rw [balancedSharedPorts_y]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
      rintro ⟨i, hi, he⟩; rcases hq with hq | rfl; unfold Placement5.workRegion at hq; omega; omega
    exact (hfr.2.2 _ hnr hny).trans (OffsetCleanupBorrowedCaller.maskBit_zero base origin ctx.env.1 q
      (by rcases hq with hq | rfl; unfold Placement5.workRegion at hq; omega; omega)
      (by rcases hq with hq | rfl; unfold Placement5.workRegion at hq; omega; omega))
  have hhole_other (k : Nat) (hk : 2 ≤ k) (hk204 : k < 204) : s.basis (base (Placement5.H k)) = false := by
    have hne0 : base (Placement5.H k) ∉ wires firstEncodeParity := by
      rw [parity0_wires_eq.1]; intro hm
      obtain ⟨r, he⟩ := History5.history_gate_mem base 0 _ (Or.inl rfl) _ hm
      have hhe := base_injective he
      have hH : Placement5.H k = 1030 + 5 * (k / 2) + 2 * (k % 2) := rfl
      have hr := r.isLt; unfold History5.historyId at hhe; split_ifs at hhe <;> omega
    have henc0 : (run (History5.allEncode base 102) [] raw).basis (base (Placement5.H k)) = false :=
      History5.allEncode_holes_zero base base_pool_nodup raw [] hleg k hk204
    rw [History5.allEncode_factor base base_pool_nodup 102 0 (by decide) (by decide),
        run_disjoint_commute (History5.otherEncode base 0 102) (History5.encode base 0)
          (History5.otherEncode_disjoint base base_pool_nodup 102 0 (by decide) (by decide))] at henc0
    have hne0' : base (Placement5.H k) ∉ wires (History5.encode base 0) := parity0_wires_eq.1 ▸ hne0
    rw [run_preserves_outside (History5.encode base 0) [] _ _ hne0'] at henc0
    rw [hs_eq, run_preserves_outside firstEncodeParity [] _ _ hne0]; exact henc0
  have hzr : ∀ q, Placement5.zeroRegion q → s.basis (base q) = false := by
    intro q hq; rcases hq with hw | hh
    · rw [hs_eq, run_preserves_outside _ [] _ _ (fun m => allEncode_not_work q (Or.inl hw) (hp0_sub m)),
          run_preserves_outside _ [] _ _ (fun m => allEncode_not_work q (Or.inl hw) (hoth_sub m))]
      exact hwork_raw q (Or.inl hw)
    · have hrec := Placement5.hole_recover q hh
      rw [← hrec.2]
      by_cases h0 : Placement5.holeIndex q = 0
      · rw [h0, hs_eq]; exact hpar.2.1
      by_cases h1 : Placement5.holeIndex q = 1
      · rw [h1, hs_eq]; exact hpar.2.2.1
      · exact hhole_other (Placement5.holeIndex q) (by omega) hrec.1
  refine ⟨hzr, ?_, ?_, ?_⟩
  · rw [hs_eq, run_preserves_outside _ [] _ _ (fun m => allEncode_not_work 768 (Or.inr rfl) (hp0_sub m)),
        run_preserves_outside _ [] _ _ (fun m => allEncode_not_work 768 (Or.inr rfl) (hoth_sub m))]
    exact hwork_raw 768 (Or.inr rfl)
  · refine ⟨hzr 1030 (Or.inr (Placement5.H_region 0 (by decide))),
            hzr 1032 (Or.inr (Placement5.H_region 1 (by decide))),
            hzr 1035 (Or.inr (Placement5.H_region 2 (by decide))),
            hzr 1037 (Or.inr (Placement5.H_region 3 (by decide)))⟩
  · rw [hs_eq]; exact hpar.2.2.2.1

private theorem toParity0_frame (wR wY : Nat) (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (s : State) (m : List Bool) (input : EncodedWordFrame5 wR wY origin s) :
    (run toParity0 m s).phase = s.phase ∧ EncodedWordFrameParity5 wR wY origin (run toParity0 m s) := by
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hleg := raw_legal_of_pairFrame wR wY origin ctx raw hfr
  have hraw := raw_words_of_pairFrame wR wY origin ctx x hx0 hx trace raw hfr
  have hdisj : Disjoint (wires (History5.otherEncode base 0 102)) (wires (History5.encode base 0)) :=
    History5.otherEncode_disjoint base base_pool_nodup 102 0 (by decide) (by decide)
  have hdisjD : Disjoint (wires (History5.otherEncode base 0 102)) (wires (History5.decode base 0)) := by
    have hd : wires (History5.decode base 0) = wires (History5.encode base 0) := by
      rw [History5.decode, MeasuredCodec5.decodeAt, History5.encode, MeasuredCodec5.encodeAt,
          renameProgram_support, renameProgram_support]
      have h1 : wires MeasuredCodec5.decode = wires MeasuredCodec5.encode := by decide +kernel
      rw [h1]
    rw [hd]; exact hdisj
  have hdisjP : Disjoint (wires (History5.otherEncode base 0 102)) (wires firstEncodeParity) := by
    rw [parity0_wires_eq.1]; exact hdisj
  have hraw_oth : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
      (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈ Prefix1590Codec.rawWords := by
    have hsame : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
        (MeasuredCodec5.label (History5.historyMap base 0) q)) =
        Prefix1590Codec.rawCodeOf (fun q => raw.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) := by
      apply rawCodeOf_congr; intro q hq
      have hm : MeasuredCodec5.label (History5.historyMap base 0) q ∈ wires (History5.encode base 0) := by
        simp only [MeasuredCodec5.label, dif_pos hq]; exact History5.history_site_mem base 0 ⟨q, hq⟩
      exact run_preserves_outside _ [] raw _ (Finset.disjoint_right.mp hdisj hm)
    rw [hsame]; exact hraw
  have hfac := History5.allEncode_factor base base_pool_nodup 102 0 (by decide) (by decide) raw
  have hact : run toParity0 m s = run allEncodeParity0 [] raw := by
    rw [toParity0, run_append, henc, hfac,
        run_disjoint_commute (History5.otherEncode base 0 102) (History5.encode base 0) hdisj [] [] raw]
    have hleg_oth : MeasuredCodec5.legalAt (History5.historyMap base 0) (run (History5.otherEncode base 0 102) [] raw).basis := by
      apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro i
      have hsame (q : Fin 10) : (run (History5.otherEncode base 0 102) [] raw).basis (History5.historyMap base 0 q) =
          raw.basis (History5.historyMap base 0 q) :=
        run_preserves_outside _ [] raw _ (Finset.disjoint_right.mp hdisj (History5.history_site_mem base 0 q))
      rw [hsame, hsame]; exact (MeasuredCodec5.legalAt_iff _ _).mp (hleg 0 (by decide)) i
    rw [show run (History5.decode base 0) _ (run (History5.encode base 0) [] (run (History5.otherEncode base 0 102) [] raw)) =
          run (History5.otherEncode base 0 102) [] raw from
        MeasuredCodec5.roundtripAt _ packetMap0_inj _ [] _ hleg_oth]
    rw [(firstEncodeParity_spec _ [] hraw_oth).2.2.2.2.2 _]
    rw [allEncodeParity0, run_append]; simp only [List.take_nil, List.drop_nil]
  rw [hact]
  have hpout := allEncodeParity0_zero_phase raw hraw
  exact ⟨hpout.trans hph, raw, hpout.symm, hfr, rfl⟩

private theorem fromParity0_frame (wR wY : Nat) (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (s : State) (m : List Bool) (input : EncodedWordFrameParity5 wR wY origin s) :
    (run fromParity0 m s).phase = s.phase ∧ EncodedWordFrame5 wR wY origin (run fromParity0 m s) := by
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hleg := raw_legal_of_pairFrame wR wY origin ctx raw hfr
  have hraw := raw_words_of_pairFrame wR wY origin ctx x hx0 hx trace raw hfr
  have hdisj : Disjoint (wires (History5.otherEncode base 0 102)) (wires (History5.encode base 0)) :=
    History5.otherEncode_disjoint base base_pool_nodup 102 0 (by decide) (by decide)
  have hraw_oth : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
      (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈ Prefix1590Codec.rawWords := by
    have hsame : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
        (MeasuredCodec5.label (History5.historyMap base 0) q)) =
        Prefix1590Codec.rawCodeOf (fun q => raw.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) := by
      apply rawCodeOf_congr; intro q hq
      have hm : MeasuredCodec5.label (History5.historyMap base 0) q ∈ wires (History5.encode base 0) := by
        simp only [MeasuredCodec5.label, dif_pos hq]; exact History5.history_site_mem base 0 ⟨q, hq⟩
      exact run_preserves_outside _ [] raw _ (Finset.disjoint_right.mp hdisj hm)
    rw [hsame]; exact hraw
  have hact : run fromParity0 m s = run (History5.allEncode base 102) [] raw := by
    rw [fromParity0, run_append, henc, allEncodeParity0, run_append]; simp only [List.take_nil, List.drop_nil]
    rw [(firstEncodeParity_spec _ [] hraw_oth).2.2.2.2.1 _]
    have hleg_oth : MeasuredCodec5.legalAt (History5.historyMap base 0) (run (History5.otherEncode base 0 102) [] raw).basis := by
      apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro i
      have hsame (q : Fin 10) : (run (History5.otherEncode base 0 102) [] raw).basis (History5.historyMap base 0 q) =
          raw.basis (History5.historyMap base 0 q) :=
        run_preserves_outside _ [] raw _ (Finset.disjoint_right.mp hdisj (History5.history_site_mem base 0 q))
      rw [hsame, hsame]; exact (MeasuredCodec5.legalAt_iff _ _).mp (hleg 0 (by decide)) i
    rw [History5.encode, MeasuredCodec5.encodeAt_independent _ packetMap0_inj _ _ [] hleg_oth,
        ← History5.encode,
        ← run_disjoint_commute (History5.otherEncode base 0 102) (History5.encode base 0) hdisj [] [] raw,
        ← History5.allEncode_factor base base_pool_nodup 102 0 (by decide) (by decide) raw]
  rw [hact]
  have hpout := History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) raw
  exact ⟨hpout.trans hph, raw, hpout.symm, hfr, rfl⟩

/-! #### Raw cell, packet, first-packet, and end-packet odd-word frames -/

private theorem swapBody_odd_frame (origin : BasisState) (wA wB : Nat)
    (hwA : wA < 2 ^ 256) (hwB : wB < 2 ^ 256) :
    Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y origin wA wB)
      SW.swapBody
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y origin
        (if origin (base 2410) then wB else wA) (if origin (base 2410) then wA else wB)) := by
  intro s m hs
  have hr : (balancedSharedPorts base (base 2409)).r.length = 256 := by simp [balancedSharedPorts_r, wireBlock]
  have hy : (balancedSharedPorts base (base 2409)).y.length = 256 := by simp [balancedSharedPorts_y, wireBlock]
  have hnd : (base 2410 :: ((balancedSharedPorts base (base 2409)).r ++ (balancedSharedPorts base (base 2409)).y)).Nodup := by
    rw [balancedSharedPorts_r, balancedSharedPorts_y]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨List.Nodup.map base_injective List.nodup_range',
      List.Nodup.map base_injective List.nodup_range', fun a ha b hb he => ?_⟩⟩
    · simp only [List.mem_append, wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
      rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩) <;> omega
    · subst he; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha; obtain ⟨j, hj, he⟩ := hb; have := base_injective he; omega
  have h2410 : s.basis (base 2410) = origin (base 2410) := by
    have hm := (List.nodup_cons.mp hnd).1; simp only [List.mem_append, not_or] at hm
    exact hs.2.2 _ hm.1 hm.2
  have hsw := swapRegisters_correct (base 2410) (balancedSharedPorts base (base 2409)).r
    (balancedSharedPorts base (base 2409)).y (hr.trans hy.symm) hnd s m
  rw [SW.swapBody]
  rw [h2410, hs.1, hs.2.1] at hsw
  refine ⟨hsw.1, hsw.2.2.1, hsw.2.2.2, fun q hqr hqy => ?_⟩
  exact (hsw.2.1 q hqr hqy).trans (hs.2.2 q hqr hqy)

private theorem oddWord_lt (X : Fp) : oddWord X < 2 ^ 256 := by
  unfold oddWord encodeWord
  have hlt : oddRep X % ((2 ^ 256 : Nat) : Int) < ((2 ^ 256 : Nat) : Int) :=
    Int.emod_lt_of_pos _ (by positivity)
  omega

private theorem cellOdd_frame (divide : Bool) (idx : Nat) (hidx : idx < 510)
    (origin : BasisState) (ctx : OneBankReplay5.Context origin) (X Y : Fp) :
    let out := if divide then skywalkPayloadCell (origin (base idx)) (origin (base (1028 + idx))) (X, Y)
               else skywalkPayloadUncell (origin (base idx)) (origin (base (1028 + idx))) (X, Y)
    Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin (oddWord X) (oddWord Y)) (cellOdd divide (base idx) (base (1028 + idx)))
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin (oddWord out.1) (oddWord out.2)) := by
  let g := base idx
  let sw := base (1028 + idx)
  let perm := cellPermQ2 g sw
  have hev := cellPermQ2_eval g sw (base_ne idx (1028 + idx) (by omega))
    ⟨base_ne idx 763 (by omega), base_ne idx 764 (by omega), base_ne idx 2409 (by omega), base_ne idx 2410 (by omega)⟩
    ⟨base_ne (1028 + idx) 763 (by omega), base_ne (1028 + idx) 764 (by omega),
     base_ne (1028 + idx) 2409 (by omega), base_ne (1028 + idx) 2410 (by omega)⟩
  have hfix_r (q : Wire) (hq : q ∈ (balancedSharedPorts base (base 2409)).r) : perm q = q := by
    rw [balancedSharedPorts_r] at hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
    exact hev.2.2.2.2.2.2 (base k) (base_ne k idx (by omega)) (base_ne k (1028 + idx) (by omega))
      (base_ne k 763 (by omega)) (base_ne k 764 (by omega)) (base_ne k 2409 (by omega)) (base_ne k 2410 (by omega))
  have hfix_y (q : Wire) (hq : q ∈ (balancedSharedPorts base (base 2409)).y) : perm q = q := by
    rw [balancedSharedPorts_y] at hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
    exact hev.2.2.2.2.2.2 (base k) (base_ne k idx (by omega)) (base_ne k (1028 + idx) (by omega))
      (base_ne k 763 (by omega)) (base_ne k 764 (by omega)) (base_ne k 2409 (by omega)) (base_ne k 2410 (by omega))
  let origin' : BasisState := fun q => origin (perm q)
  have hclean' : OneBankCell5.Clean base origin' := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    simp only [OneBankCell5.workIds, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_range'_1, or_false] at hk
    change origin (perm (base k)) = false
    by_cases h763 : k = 763
    · subst h763; rw [hev.2.2.2.1]; exact ctx.hs0
    by_cases h764 : k = 764
    · subst h764; rw [hev.2.2.1]; exact ctx.hg0
    · rw [hev.2.2.2.2.2.2 (base k) (base_ne k idx (by omega)) (base_ne k (1028 + idx) (by omega))
        (base_ne k 763 h763) (base_ne k 764 h764) (base_ne k 2409 (by omega)) (base_ne k 2410 (by omega))]
      exact OneBankCell5.clean_of_env base origin ctx.env ctx.parity _ (List.mem_map.mpr ⟨k, by
        simp only [OneBankCell5.workIds, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_range'_1, or_false]; exact hk, rfl⟩)
  have hbody (A B : Fp) :
      let out := if divide then skywalkPayloadCell (origin' (base 2409)) (origin' (base 2410)) (A, B)
                 else skywalkPayloadUncell (origin' (base 2409)) (origin' (base 2410)) (A, B)
      Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin' (oddWord A) (oddWord B)) (bodyOdd divide)
        (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
          origin' (oddWord out.1) (oddWord out.2)) := by
    have hhalf (U V : Fp) := P1Life.half_frame (base 760) divide base (base 2409) p1CellLayout_nodup
      (by
        have htake : (Q6EndpointCell.ports base (base 2409)).carry.take 254 = wireBlock base 512 253 ++ [base 1540] := by
          have hlen : (wireBlock base 512 253).length = 253 := by simp [wireBlock]
          change (wireBlock base 512 253 ++ [base 1540, base 1541, base 1026]).take 254 = _
          rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen]; rfl
        rw [htake]
        have hdrop : (wireBlock base 512 253 ++ [base 1540]).drop 1 = wireBlock base 513 252 ++ [base 1540] := by
          rw [List.drop_append_of_le_length (by simp [wireBlock])]; simp only [wireBlock, ← List.map_drop, List.drop_range']
        rw [hdrop]; exact List.mem_append_left _ (List.mem_map.mpr ⟨760, by simp [List.mem_range'_1], rfl⟩))
      origin' hclean' U V
    have hr_eq : (Q6EndpointCell.ports base (base 2409)).r = (balancedSharedPorts base (base 2409)).r :=
      OneBankCell5.ports_r base (base 2409)
    have hy_eq : (Q6EndpointCell.ports base (base 2409)).y = (balancedSharedPorts base (base 2409)).y :=
      OneBankCell5.ports_y base (base 2409)
    cases divide
    · simp only [bodyOdd, Bool.false_eq_true, if_false, skywalkPayloadUncell]
      have h1 := swapBody_odd_frame origin' (oddWord A) (oddWord B) (oddWord_lt A) (oddWord_lt B)
      cases hsw : origin' (base 2410)
      · simp only [hsw, Bool.false_eq_true, if_false] at h1 ⊢
        have h2 := hhalf A B; rw [hr_eq, hy_eq, ← halfOdd_def] at h2
        simpa only [Bool.false_eq_true, if_false] using h1.seq h2
      · simp only [hsw, if_true] at h1 ⊢
        have h2 := hhalf B A; rw [hr_eq, hy_eq, ← halfOdd_def] at h2
        simpa only [Bool.false_eq_true, if_false] using h1.seq h2
    · simp only [bodyOdd, if_true, skywalkPayloadCell]
      have h1 := hhalf A B; rw [hr_eq, hy_eq, ← halfOdd_def] at h1
      simp only [if_true] at h1
      let R' := (A + (if origin' (base 2409) then B else -B)) / 2
      have h2 := swapBody_odd_frame origin' (oddWord R') (oddWord B) (oddWord_lt R') (oddWord_lt B)
      cases hsw : origin' (base 2410)
      · simp only [hsw, Bool.false_eq_true, if_false] at h2 ⊢
        exact h1.seq h2
      · simp only [hsw, if_true] at h2 ⊢
        exact h1.seq h2
  dsimp only
  intro s m hs
  have hs' : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin' (oddWord X) (oddWord Y) (pullState perm s).basis := by
    refine ⟨?_, ?_, fun q hqr hqy => ?_⟩
    · rw [← hs.1]; exact regValue_congr _ _ _ (fun q hq => by change s.basis (perm q) = s.basis q; rw [hfix_r q hq])
    · rw [← hs.2.1]; exact regValue_congr _ _ _ (fun q hq => by change s.basis (perm q) = s.basis q; rw [hfix_y q hq])
    · change s.basis (perm q) = origin (perm q)
      have hnr : perm q ∉ (balancedSharedPorts base (base 2409)).r := fun hm =>
        hqr (by have := hfix_r (perm q) hm; exact perm.injective this.symm ▸ hm)
      have hny : perm q ∉ (balancedSharedPorts base (base 2409)).y := fun hm =>
        hqy (by have := hfix_y (perm q) hm; exact perm.injective this.symm ▸ hm)
      exact hs.2.2 (perm q) hnr hny
  have hres := hbody X Y (pullState perm s) m hs'
  have hpull_eq : pullState perm (run (cellOdd divide g sw) m s) = run (bodyOdd divide) m (pullState perm s) := by
    rw [cellOdd]; exact run_rename perm perm.injective (bodyOdd divide) m s
  have ho_g : origin' (base 2409) = origin g := hev.1 ▸ rfl
  have ho_sw : origin' (base 2410) = origin sw := hev.2.1 ▸ rfl
  rw [ho_g, ho_sw] at hres
  refine ⟨?_, ?_, ?_, fun q hqr hqy => ?_⟩
  · exact (congrArg State.phase hpull_eq).trans hres.1
  · rw [← hres.2.1]
    exact regValue_congr _ _ _ (fun q hq => by
      have := congrArg (fun st => st.basis q) hpull_eq
      change (run (cellOdd divide g sw) m s).basis (perm q) = (run (bodyOdd divide) m (pullState perm s)).basis q at this
      rw [hfix_r q hq] at this; exact this)
  · rw [← hres.2.2.1]
    exact regValue_congr _ _ _ (fun q hq => by
      have := congrArg (fun st => st.basis q) hpull_eq
      change (run (cellOdd divide g sw) m s).basis (perm q) = (run (bodyOdd divide) m (pullState perm s)).basis q at this
      rw [hfix_y q hq] at this; exact this)
  · have hpq := congrArg (fun st => st.basis (perm.symm q)) hpull_eq
    change (run (cellOdd divide g sw) m s).basis (perm (perm.symm q)) =
        (run (bodyOdd divide) m (pullState perm s)).basis (perm.symm q) at hpq
    rw [perm.apply_symm_apply] at hpq
    have hnr : perm.symm q ∉ (balancedSharedPorts base (base 2409)).r := fun hm =>
      hqr (by have := hfix_r _ hm; rw [perm.apply_symm_apply] at this; exact this.symm ▸ hm)
    have hny : perm.symm q ∉ (balancedSharedPorts base (base 2409)).y := fun hm =>
      hqy (by have := hfix_y _ hm; rw [perm.apply_symm_apply] at this; exact this.symm ▸ hm)
    have h2 := hres.2.2.2 (perm.symm q) hnr hny
    change _ = origin (perm (perm.symm q)) at h2
    rw [perm.apply_symm_apply] at h2
    exact hpq.trans h2

private theorem rawReplayOdd_frame (divide : Bool) (ls : List MixedTranscriptLetter)
    (hl : ∀ l ∈ ls, ∃ idx, idx < 510 ∧ l.1 = (base idx, base (1028 + idx)))
    (origin : BasisState) (ctx : OneBankReplay5.Context origin) (h24 : origin (base 2400) = true) (X Y : Fp) :
    let out := directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) ls) (X, Y)
    Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin (oddWord X) (oddWord Y)) (rawReplayOdd divide ls)
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin (oddWord out.1) (oddWord out.2)) := by
  induction ls generalizing X Y with
  | nil =>
    dsimp only; intro s m hs; cases divide <;> (rw [rawReplayOdd, run_nil]; exact ⟨rfl, hs⟩)
  | cons l ls ih =>
    obtain ⟨idx, hidx, heq⟩ := hl l List.mem_cons_self
    have hrest := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have h1 : l.1.1 = base idx := congrArg Prod.fst heq
    have h2 : l.1.2 = base (1028 + idx) := congrArg Prod.snd heq
    have hmb1 : mixedTranscriptBit origin (base 2400) l.1.1 l.2.1 = origin (base idx) := by
      simp only [mixedTranscriptBit, h24, if_true, h1]
    have hmb2 : mixedTranscriptBit origin (base 2400) l.1.2 l.2.2 = origin (base (1028 + idx)) := by
      simp only [mixedTranscriptBit, h24, if_true, h2]
    cases divide
    · simp only [rawReplayOdd, Bool.false_eq_true, if_false, Bool.not_false,
        directionalPayload, mixedTranscriptControls, List.map_cons, skywalkPayloadReplayInverse, hmb1, hmb2]
      have htail := ih hrest X Y
      simp only [Bool.not_false, directionalPayload, if_true] at htail
      have hcell := cellOdd_frame false idx hidx origin ctx
        (skywalkPayloadReplayInverse (mixedTranscriptControls origin (base 2400) ls) (X, Y)).1
        (skywalkPayloadReplayInverse (mixedTranscriptControls origin (base 2400) ls) (X, Y)).2
      rw [h1, h2]
      simpa only [Bool.false_eq_true, if_false, Prod.mk.eta] using htail.seq hcell
    · simp only [rawReplayOdd, if_true, Bool.not_true,
        directionalPayload, mixedTranscriptControls, List.map_cons, skywalkPayloadReplay, hmb1, hmb2]
      have hcell := cellOdd_frame true idx hidx origin ctx X Y
      rw [h1, h2]
      simp only [if_true] at hcell
      have htail := ih hrest
        (skywalkPayloadCell (origin (base idx)) (origin (base (1028 + idx))) (X, Y)).1
        (skywalkPayloadCell (origin (base idx)) (origin (base (1028 + idx))) (X, Y)).2
      simp only [Bool.not_true, directionalPayload, Bool.false_eq_true, if_false] at htail
      simpa only [Prod.mk.eta] using hcell.seq htail

private theorem triple_rename_pairFrame (P : Program) (p : Equiv.Perm Wire) (r y : List Wire)
    (origin : BasisState) (wR wY vR vY : Nat)
    (hfix_r : ∀ q ∈ r, p q = q) (hfix_y : ∀ q ∈ y, p q = q)
    (hbody : Triple (PairFrame r y (fun q => origin (p q)) wR wY) P
      (PairFrame r y (fun q => origin (p q)) vR vY)) :
    Triple (PairFrame r y origin wR wY) (renameProgram p P) (PairFrame r y origin vR vY) := by
  intro s m hs
  let origin' : BasisState := fun q => origin (p q)
  have hs' : PairFrame r y origin' wR wY (pullState p s).basis := by
    refine ⟨?_, ?_, fun q hqr hqy => ?_⟩
    · rw [← hs.1]; exact regValue_congr r _ _ (fun q hq => by change s.basis (p q) = s.basis q; rw [hfix_r q hq])
    · rw [← hs.2.1]; exact regValue_congr y _ _ (fun q hq => by change s.basis (p q) = s.basis q; rw [hfix_y q hq])
    · change s.basis (p q) = origin (p q)
      exact hs.2.2 (p q) (fun hm => hqr (by have := hfix_r (p q) hm; exact p.injective this.symm ▸ hm))
        (fun hm => hqy (by have := hfix_y (p q) hm; exact p.injective this.symm ▸ hm))
  have hres := hbody (pullState p s) m hs'
  have hpull : pullState p (run (renameProgram p P) m s) = run P m (pullState p s) :=
    run_rename p p.injective P m s
  refine ⟨(congrArg State.phase hpull).trans hres.1, ?_, ?_, fun q hqr hqy => ?_⟩
  · rw [← hres.2.1]
    exact regValue_congr r _ _ (fun q hq => by
      have hq1 : (run (renameProgram p P) m s).basis (p q) = (run P m (pullState p s)).basis q :=
        congrArg (fun st => st.basis q) hpull
      rw [hfix_r q hq] at hq1; exact hq1)
  · rw [← hres.2.2.1]
    exact regValue_congr y _ _ (fun q hq => by
      have hq1 : (run (renameProgram p P) m s).basis (p q) = (run P m (pullState p s)).basis q :=
        congrArg (fun st => st.basis q) hpull
      rw [hfix_y q hq] at hq1; exact hq1)
  · have hpq : (run (renameProgram p P) m s).basis (p (p.symm q)) = (run P m (pullState p s)).basis (p.symm q) :=
      congrArg (fun st => st.basis (p.symm q)) hpull
    rw [p.apply_symm_apply] at hpq
    have hnr : p.symm q ∉ r := fun hm => hqr (by have := hfix_r _ hm; rw [p.apply_symm_apply] at this; exact this.symm ▸ hm)
    have hny : p.symm q ∉ y := fun hm => hqy (by have := hfix_y _ hm; rw [p.apply_symm_apply] at this; exact this.symm ▸ hm)
    have h2 : (run P m (pullState p s)).basis (p.symm q) = origin (p (p.symm q)) := hres.2.2.2 (p.symm q) hnr hny
    rw [p.apply_symm_apply] at h2
    exact hpq.trans h2

private theorem swap1029_odd_frame (origin : BasisState) (A B : Fp) :
    Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin (oddWord A) (oddWord B))
      (renameProgram (Equiv.swap (base 1029) (base 2410)) SW.swapBody)
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin (oddWord (if origin (base 1029) then B else A))
        (oddWord (if origin (base 1029) then A else B))) := by
  let p := Equiv.swap (base 1029) (base 2410)
  have hfix_r (q : Wire) (hq : q ∈ (balancedSharedPorts base (base 2409)).r) : p q = q := by
    rw [balancedSharedPorts_r] at hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
    exact Equiv.swap_apply_of_ne_of_ne (base_ne k 1029 (by omega)) (base_ne k 2410 (by omega))
  have hfix_y (q : Wire) (hq : q ∈ (balancedSharedPorts base (base 2409)).y) : p q = q := by
    rw [balancedSharedPorts_y] at hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
    exact Equiv.swap_apply_of_ne_of_ne (base_ne k 1029 (by omega)) (base_ne k 2410 (by omega))
  have hres := swapBody_odd_frame (fun q => origin (p q)) (oddWord A) (oddWord B) (oddWord_lt A) (oddWord_lt B)
  have h1029 : origin (p (base 2410)) = origin (base 1029) :=
    congrArg origin (Equiv.swap_apply_right (base 1029) (base 2410))
  dsimp only at hres
  rw [h1029] at hres
  have hite1 : (if origin (base 1029) then oddWord B else oddWord A) = oddWord (if origin (base 1029) then B else A) := by
    cases origin (base 1029) <;> rfl
  have hite2 : (if origin (base 1029) then oddWord A else oddWord B) = oddWord (if origin (base 1029) then A else B) := by
    cases origin (base 1029) <;> rfl
  rw [hite1, hite2] at hres
  exact triple_rename_pairFrame SW.swapBody p _ _ origin _ _ _ _ hfix_r hfix_y hres

private theorem two_ne_zero_fp : (2 : Fp) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero] at hv
  have h2 : ((2 : Nat) : Fp).val = 2 := ZMod.val_natCast_of_lt (by decide +kernel)
  have hcast : ((2 : Nat) : Fp) = (2 : Fp) := Nat.cast_ofNat
  rw [hcast] at h2
  omega

private theorem base_mem_sharedSites (k : Nat)
    (hk : (512 ≤ k ∧ k < 765) ∨ k = 768 ∨ (770 ≤ k ∧ k < 1026) ∨ k = 1027 ∨
      k = 1540 ∨ k = 1797 ∨ (2056 ≤ k ∧ k < 2312) ∨ k = 2409) :
    base k ∈ sharedSites base (base 2409) := by
  rcases hk with h | rfl | h | rfl | rfl | rfl | h | rfl
  · rw [sharedSites]; apply List.mem_append_right
    simp only [OffsetCleanupBorrowedCaller.carry, wireBlock, List.mem_append, List.mem_map, List.mem_range'_1]
    exact Or.inl ⟨k, by omega, rfl⟩
  · simp [sharedSites, balancedSharedPorts, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires]
  · rw [sharedSites]; apply List.mem_append_left; apply List.mem_append_right
    have hy : base k ∈ (balancedSharedPorts base (base 2409)).y := by
      rw [balancedSharedPorts_y]; exact List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩
    simp only [BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires, BalancedCleanup.Layout.y,
      List.mem_append, List.mem_cons] at hy ⊢
    tauto
  · simp [sharedSites, balancedSharedPorts, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires]
  · have hc : base 1540 ∈ (balancedSharedPorts base (base 2409)).carry :=
      List.mem_map.mpr ⟨1540, by simp only [List.mem_range'_1]; omega, rfl⟩
    simp only [sharedSites, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires,
      List.mem_append, List.mem_cons] at hc ⊢
    tauto
  · simp [sharedSites, balancedSharedPorts, BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires]
  · rw [sharedSites]; apply List.mem_append_left; apply List.mem_append_right
    have hr : base k ∈ (balancedSharedPorts base (base 2409)).r := by
      rw [balancedSharedPorts_r]; exact List.mem_map.mpr ⟨k, by simp only [List.mem_range'_1]; omega, rfl⟩
    simp only [BalancedCircuit.Layout.wires, BalancedCleanup.Layout.wires, BalancedCleanup.Layout.r,
      BalancedCleanup.Layout.low, List.mem_append, List.mem_cons] at hr ⊢
    tauto
  · simp [sharedSites]

private theorem firstBodyOdd_frame (divide : Bool) (origin : BasisState)
    (ctx : OneBankReplay5.Context origin) (h24 : origin (base 2400) = true) (X Y : Fp)
    (hz : (divide = true → Y = 0) ∧ (divide = false → (Replay5.firstPayload false origin (X, Y)).2 = 0)) :
    Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin (oddWord X) (if divide then 0 else oddWord Y)) (firstBodyOdd divide)
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin (oddWord (Replay5.firstPayload divide origin (X, Y)).1)
        (if divide then oddWord (Replay5.firstPayload true origin (X, Y)).2 else 0)) := by
  have hr_eq : p1CellLayout.r = (balancedSharedPorts base (base 2409)).r := OneBankCell5.ports_r base (base 2409)
  have hy_eq : p1CellLayout.y = (balancedSharedPorts base (base 2409)).y := OneBankCell5.ports_y base (base 2409)
  have hcl : ∀ q ∈ BalancedCircuit.work p1CellLayout, origin q = false := by
    intro q hq; rw [OneBankCell5.ports_work] at hq
    exact OneBankCell5.clean_of_env base origin ctx.env ctx.parity q hq
  have hsw1 := swap1029_odd_frame origin
  have htl_ok : ∀ l ∈ OneBankReplay5.firstTailLetters, ∃ idx, idx < 510 ∧ l.1 = (base idx, base (1028 + idx)) := by
    intro l hl; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl; have ht' := List.mem_range'_1.mp ht
    exact ⟨t, by omega, tapeLetter_pair t (by omega)⟩
  have hrest_eq : Replay5.restLetters = tapeLetter 1 :: OneBankReplay5.firstTailLetters := restLetters_eq
  have ht1 := tapeLetter_pair 1 (by decide)
  have hmb_s0 : mixedTranscriptBit origin (base 2400) (base 1028) (mixedTranscriptUnitTrace.getD 0 (false, false)).2 =
      origin (base 1028) := by simp only [mixedTranscriptBit, h24, if_true]
  have hmb_g1 : mixedTranscriptBit origin (base 2400) (tapeLetter 1).1.1 (tapeLetter 1).2.1 = origin (base 1) := by
    simp only [mixedTranscriptBit, h24, if_true, congrArg Prod.fst ht1]
  have hmb_s1 : mixedTranscriptBit origin (base 2400) (tapeLetter 1).1.2 (tapeLetter 1).2.2 = origin (base 1029) := by
    simp only [mixedTranscriptBit, h24, if_true, congrArg Prod.snd ht1]
  cases divide
  · simp only [firstBodyOdd, Bool.false_eq_true, if_false]
    have htail := rawReplayOdd_frame false OneBankReplay5.firstTailLetters htl_ok origin ctx h24 X Y
    simp only [Bool.not_false, directionalPayload, if_true] at htail
    let M := skywalkPayloadReplayInverse (mixedTranscriptControls origin (base 2400) OneBankReplay5.firstTailLetters) (X, Y)
    have hsw := hsw1 M.1 M.2
    let S1 : Fp × Fp := if origin (base 1029) then (M.2, M.1) else M
    let Z : Fp := (Replay5.firstPayload false origin (X, Y)).1
    have hZ0 : (Replay5.firstPayload false origin (X, Y)).2 = 0 := hz.2 rfl
    have hS1_eq : S1 = ((if origin (base 1028) && !origin (base 1) then -Z else Z) / 2,
        if origin (base 1028) then Z else 0) := by
      have hfp : Replay5.firstPayload false origin (X, Y) =
          let V := skywalkPayloadUncell (origin (base 1)) (origin (base 1029)) M
          if origin (base 1028) then (V.2, V.1) else V := by
        simp only [Replay5.firstPayload, Bool.false_eq_true, if_false, hmb_s0, hrest_eq,
          directionalPayload, mixedTranscriptControls, List.map_cons, skywalkPayloadReplayInverse, hmb_g1, hmb_s1]
        rfl
      have hunc : skywalkPayloadUncell (origin (base 1)) (origin (base 1029)) M =
          (2 * S1.1 + (if origin (base 1) then -S1.2 else S1.2), S1.2) := by
        cases h1029 : origin (base 1029) <;> simp [skywalkPayloadUncell, S1, h1029]
      rw [hunc] at hfp
      have hZ_eq : Z = (if origin (base 1028) then (S1.2, 2 * S1.1 + (if origin (base 1) then -S1.2 else S1.2))
          else (2 * S1.1 + (if origin (base 1) then -S1.2 else S1.2), S1.2)).1 := by
        dsimp only [Z]; rw [hfp]
      have hZ0_eq : (if origin (base 1028) then (S1.2, 2 * S1.1 + (if origin (base 1) then -S1.2 else S1.2))
          else (2 * S1.1 + (if origin (base 1) then -S1.2 else S1.2), S1.2)).2 = 0 := by
        rw [← hfp]; exact hZ0
      have h2ne : (2 : Fp) ≠ 0 := two_ne_zero_fp
      cases h1028 : origin (base 1028) <;> cases h1 : origin (base 1) <;>
        simp only [h1028, h1, Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
          if_true, if_false] at hZ_eq hZ0_eq ⊢
      · apply Prod.ext
        · dsimp only; rw [hZ_eq, hZ0_eq, add_zero, mul_div_cancel_left₀ _ h2ne]
        · exact hZ0_eq
      · apply Prod.ext
        · dsimp only; rw [hZ_eq, hZ0_eq, neg_zero, add_zero, mul_div_cancel_left₀ _ h2ne]
        · exact hZ0_eq
      · apply Prod.ext
        · dsimp only
          have hmul : 2 * S1.1 = -Z := by
            have := eq_neg_of_add_eq_zero_left hZ0_eq
            rw [hZ_eq]; exact this
          rw [← hmul, mul_div_cancel_left₀ _ h2ne]
        · exact hZ_eq.symm
      · apply Prod.ext
        · dsimp only
          have hmul : 2 * S1.1 = Z := by
            have := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hZ0_eq)
            rw [hZ_eq]; exact this
          rw [← hmul, mul_div_cancel_left₀ _ h2ne]
        · exact hZ_eq.symm
    have hjd := jointD_Q2_pair origin hcl ctx.hg0 ctx.hs0 Z
    rw [hr_eq, hy_eq] at hjd
    have hsw' : Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin (oddWord M.1) (oddWord M.2))
        (renameProgram (Equiv.swap (base 1029) (base 2410)) SW.swapBody)
        (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
          origin (oddWord ((if origin (base 1028) && !origin (base 1) then -Z else Z) / 2))
          (oddWord (if origin (base 1028) then Z else 0))) := by
      have h1 : (if origin (base 1029) then M.2 else M.1) = S1.1 := by cases h : origin (base 1029) <;> simp [S1, h]
      have h2 : (if origin (base 1029) then M.1 else M.2) = S1.2 := by cases h : origin (base 1029) <;> simp [S1, h]
      rw [h1, h2, hS1_eq] at hsw; exact hsw
    exact htail.seq (hsw'.seq hjd)
  · simp only [firstBodyOdd, if_true]
    have hY0 : Y = 0 := hz.1 rfl
    have hjg := jointGD_Q2_pair origin hcl ctx.hg0 ctx.hs0 X
    rw [hr_eq, hy_eq] at hjg
    let A1 := (if origin (base 1028) && !origin (base 1) then -X else X) / 2
    let B1 := if origin (base 1028) then X else 0
    have hsw := hsw1 A1 B1
    have htail := rawReplayOdd_frame true OneBankReplay5.firstTailLetters htl_ok origin ctx h24
      (if origin (base 1029) then B1 else A1) (if origin (base 1029) then A1 else B1)
    simp only [Bool.not_true, directionalPayload, Bool.false_eq_true, if_false] at htail
    have hstep1 : skywalkPayloadCell (origin (base 1)) (origin (base 1029))
        (if origin (base 1028) then (0, X) else (X, 0)) =
        (if origin (base 1029) then B1 else A1, if origin (base 1029) then A1 else B1) := by
      cases h1028 : origin (base 1028) <;> cases h1 : origin (base 1) <;> cases h1029 : origin (base 1029) <;>
        simp only [skywalkPayloadCell, A1, B1, h1028, h1, h1029, Bool.false_eq_true, Bool.not_false,
          Bool.not_true, Bool.true_and, Bool.false_and, if_true, if_false, add_zero, zero_add, neg_zero]
    have hfp : Replay5.firstPayload true origin (X, Y) =
        skywalkPayloadReplay (mixedTranscriptControls origin (base 2400) OneBankReplay5.firstTailLetters)
          (if origin (base 1029) then B1 else A1, if origin (base 1029) then A1 else B1) := by
      rw [hY0]
      have h1 : Replay5.firstPayload true origin (X, 0) =
          skywalkPayloadReplay (mixedTranscriptControls origin (base 2400) Replay5.restLetters)
            (if origin (base 1028) then (0, X) else (X, 0)) := by
        unfold Replay5.firstPayload; dsimp only
        rw [hmb_s0, if_pos rfl, directionalPayload, if_neg (by decide)]
      have h2 : mixedTranscriptControls origin (base 2400) Replay5.restLetters =
          (origin (base 1), origin (base 1029)) ::
            mixedTranscriptControls origin (base 2400) OneBankReplay5.firstTailLetters := by
        rw [hrest_eq]; simp only [mixedTranscriptControls, List.map_cons, hmb_g1, hmb_s1]
      rw [h1, h2, skywalkPayloadReplay, hstep1]
    rw [hfp]
    exact hjg.seq (hsw.seq htail)

private theorem firstPacket_false_step (body : Program) (origin : BasisState)
    (ctx : OneBankReplay5.Context origin) (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (inR inY outR : Nat)
    (hdisj_body : Disjoint (wires (History5.otherEncode base 0 102)) (wires body))
    (hdisj0 : Disjoint (wires (History5.otherEncode base 0 102)) (wires (History5.encode base 0)))
    (hloan : Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin inR inY) body
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin outR 0))
    (s : State) (m : List Bool) (input : EncodedWordFrameParity5 inR inY origin s) :
    (run (firstDecodeParity ++ (body ++ History5.encode base 0)) m s).phase = s.phase ∧
    EncodedWordFrame5 outR 0 origin (run (firstDecodeParity ++ (body ++ History5.encode base 0)) m s) := by
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hraw := raw_words_of_pairFrame inR inY origin ctx x hx0 hx trace raw hfr
  have hraw_oth : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
      (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈ Prefix1590Codec.rawWords := by
    have hsame : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] raw).basis
        (MeasuredCodec5.label (History5.historyMap base 0) q)) =
        Prefix1590Codec.rawCodeOf (fun q => raw.basis (MeasuredCodec5.label (History5.historyMap base 0) q)) := by
      apply rawCodeOf_congr; intro q hq
      simp only [MeasuredCodec5.label, dif_pos hq]
      exact run_preserves_outside _ [] raw _ (Finset.disjoint_right.mp hdisj0 (History5.history_site_mem base 0 ⟨q, hq⟩))
    rw [hsame]; exact hraw
  let m2 := m.drop (measurementCount firstDecodeParity)
  let m2b := m2.take (measurementCount body)
  have hres := hloan raw m2b hfr
  have hlegOut := raw_legal_of_pairFrame outR 0 origin ctx (run body m2b raw) hres.2
  have hact : run (firstDecodeParity ++ (body ++ History5.encode base 0)) m s =
      run (History5.allEncode base 102) [] (run body m2b raw) := by
    rw [henc, run_append, run_append, allEncodeParity0, run_append]
    simp only [List.take_nil, List.drop_nil]
    rw [(firstEncodeParity_spec _ [] hraw_oth).2.2.2.2.1 _]
    rw [← run_disjoint_commute (History5.otherEncode base 0 102) body hdisj_body [] _ raw]
    have hleg_oth : MeasuredCodec5.legalAt (History5.historyMap base 0)
        (run (History5.otherEncode base 0 102) [] (run body m2b raw)).basis := by
      apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro i
      have hs (q : Fin 10) : (run (History5.otherEncode base 0 102) [] (run body m2b raw)).basis (History5.historyMap base 0 q) =
          (run body m2b raw).basis (History5.historyMap base 0 q) :=
        run_preserves_outside _ [] (run body m2b raw) _ (Finset.disjoint_right.mp hdisj0 (History5.history_site_mem base 0 q))
      rw [hs, hs]; exact (MeasuredCodec5.legalAt_iff _ _).mp (hlegOut 0 (by decide)) i
    rw [History5.encode, MeasuredCodec5.encodeAt_independent _ packetMap0_inj _ _ [] hleg_oth,
        ← History5.encode,
        ← run_disjoint_commute (History5.otherEncode base 0 102) (History5.encode base 0) hdisj0 [] [] (run body m2b raw),
        ← History5.allEncode_factor base base_pool_nodup 102 0 (by decide) (by decide) (run body m2b raw)]
  rw [hact]
  have hpout := History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) (run body m2b raw)
  exact ⟨hpout.trans (hres.1.trans hph), run body m2b raw, hpout.symm, hres.2, rfl⟩

private theorem firstPacket_true_step (body : Program) (origin : BasisState)
    (ctx : OneBankReplay5.Context origin) (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (inR outR outY : Nat)
    (hdisj_body : Disjoint (wires (History5.otherEncode base 0 102)) (wires body))
    (hdisj0 : Disjoint (wires (History5.otherEncode base 0 102)) (wires (History5.encode base 0)))
    (hloan : Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin inR 0) body
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin outR outY))
    (s : State) (m : List Bool) (input : EncodedWordFrame5 inR 0 origin s) :
    (run (History5.decode base 0 ++ (body ++ firstEncodeParity)) m s).phase = s.phase ∧
    EncodedWordFrameParity5 outR outY origin (run (History5.decode base 0 ++ (body ++ firstEncodeParity)) m s) := by
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hleg := raw_legal_of_pairFrame inR 0 origin ctx raw hfr
  let m2 := m.drop (measurementCount (History5.decode base 0))
  let m2b := m2.take (measurementCount body)
  have hres := hloan raw m2b hfr
  have hrawOut := raw_words_of_pairFrame outR outY origin ctx x hx0 hx trace (run body m2b raw) hres.2
  have hrawOut_oth : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] (run body m2b raw)).basis
      (MeasuredCodec5.label (History5.historyMap base 0) q)) ∈ Prefix1590Codec.rawWords := by
    have hsame : Prefix1590Codec.rawCodeOf (fun q => (run (History5.otherEncode base 0 102) [] (run body m2b raw)).basis
        (MeasuredCodec5.label (History5.historyMap base 0) q)) =
        Prefix1590Codec.rawCodeOf (fun q => (run body m2b raw).basis (MeasuredCodec5.label (History5.historyMap base 0) q)) := by
      apply rawCodeOf_congr; intro q hq
      simp only [MeasuredCodec5.label, dif_pos hq]
      exact run_preserves_outside _ [] (run body m2b raw) _ (Finset.disjoint_right.mp hdisj0 (History5.history_site_mem base 0 ⟨q, hq⟩))
    rw [hsame]; exact hrawOut
  have hact : run (History5.decode base 0 ++ (body ++ firstEncodeParity)) m s =
      run allEncodeParity0 [] (run body m2b raw) := by
    rw [henc, run_append, run_append,
        History5.allEncode_factor base base_pool_nodup 102 0 (by decide) (by decide) raw,
        run_disjoint_commute (History5.otherEncode base 0 102) (History5.encode base 0) hdisj0 [] [] raw]
    have hleg_oth : MeasuredCodec5.legalAt (History5.historyMap base 0)
        (run (History5.otherEncode base 0 102) [] raw).basis := by
      apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro i
      have hs (q : Fin 10) : (run (History5.otherEncode base 0 102) [] raw).basis (History5.historyMap base 0 q) =
          raw.basis (History5.historyMap base 0 q) :=
        run_preserves_outside _ [] raw _ (Finset.disjoint_right.mp hdisj0 (History5.history_site_mem base 0 q))
      rw [hs, hs]; exact (MeasuredCodec5.legalAt_iff _ _).mp (hleg 0 (by decide)) i
    rw [show run (History5.decode base 0) _ (run (History5.encode base 0) [] (run (History5.otherEncode base 0 102) [] raw)) =
          run (History5.otherEncode base 0 102) [] raw from
        MeasuredCodec5.roundtripAt _ packetMap0_inj _ [] _ hleg_oth]
    rw [← run_disjoint_commute (History5.otherEncode base 0 102) body hdisj_body [] _ raw]
    rw [(firstEncodeParity_spec _ [] hrawOut_oth).2.2.2.2.2 _]
    rw [allEncodeParity0, run_append]; simp only [List.take_nil, List.drop_nil]
  rw [hact]
  have hpout := allEncodeParity0_zero_phase (run body m2b raw) hrawOut
  exact ⟨hpout.trans (hres.1.trans hph), run body m2b raw, hpout.symm, hres.2, rfl⟩

private theorem firstPacketOdd_frame (divide : Bool) (origin : BasisState)
    (ctx : OneBankReplay5.Context origin) (h24 : origin (base 2400) = true)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp)
    (hz : (divide = true → Y = 0) ∧ (divide = false → (Replay5.firstPayload false origin (X, Y)).2 = 0))
    (s : State) (m : List Bool)
    (input : if divide then EncodedWordFrame5 (oddWord X) 0 origin s
             else EncodedWordFrameParity5 (oddWord X) (oddWord Y) origin s) :
    (run (firstPacketOdd divide) m s).phase = s.phase ∧
    (if divide then
        EncodedWordFrameParity5 (oddWord (Replay5.firstPayload true origin (X, Y)).1)
          (oddWord (Replay5.firstPayload true origin (X, Y)).2) origin (run (firstPacketOdd true) m s)
     else
        EncodedWordFrame5 (oddWord (Replay5.firstPayload false origin (X, Y)).1) 0 origin
          (run (firstPacketOdd false) m s)) := by
  have htrit := raw_first_trit origin x hx0 hx trace
  have hfb_w := firstBodyOdd_wires_ok divide
  have hfb_frame := firstBodyOdd_frame divide origin ctx h24 X Y hz
  have haway (k : Nat) (hk : k = 0 ∨ k = 768 ∨ k = 1028) :
      base k ∉ (balancedSharedPorts base (base 2409)).r ∧
      base k ∉ (balancedSharedPorts base (base 2409)).y := by
    rw [balancedSharedPorts_r, balancedSharedPorts_y]
    constructor <;> (simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]; rintro ⟨i, hi, he⟩; rcases hk with rfl | rfl | rfl <;> omega)
  have h768_0 : origin (base 768) = false :=
    OffsetCleanupBorrowedCaller.maskBit_zero base origin ctx.env.1 768 (by omega) (by omega)
  have hloan := G0CarryLoan5.pair_frame _ _ origin _ _ _ _ (base 1028) (base 0) (base 768)
    (firstBodyOdd divide) (base_ne 1028 0 (by omega)) (base_ne 768 0 (by omega))
    (haway 1028 (Or.inr (Or.inr rfl))) (haway 0 (Or.inl rfl)) (haway 768 (Or.inr (Or.inl rfl)))
    (fun hm => (hfb_w _ hm).2 rfl) h768_0 htrit.1 htrit.2 hfb_frame
  have hdisj_loan : Disjoint (wires (History5.otherEncode base 0 102))
      (wires (G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyOdd divide))) := by
    have hsub : wires (G0CarryLoan5.program (base 1028) (base 0) (base 768) (firstBodyOdd divide)) ⊆
        History5.groupReadSites base (base 2400) (base 2409) (base 2410) 0 := by
      intro q hq
      have hq := G0CarryLoan5.support (base 1028) (base 0) (base 768) (firstBodyOdd divide) hq
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      have hmem_k (k : Nat) (hk : (k < 5) ∨ (1028 ≤ k ∧ k < 1033) ∨
          (512 ≤ k ∧ k < 763 ∧ k ≠ 760) ∨ k = 768 ∨ (770 ≤ k ∧ k < 1026) ∨ k = 1027 ∨
          k = 1540 ∨ k = 1797 ∨ (2056 ≤ k ∧ k < 2312) ∨ k = 2409 ∨ k = 2410) :
          base k ∈ History5.groupReadSites base (base 2400) (base 2409) (base 2410) 0 := by
        by_cases hhist : k < 5 ∨ (1028 ≤ k ∧ k < 1033)
        · apply Finset.mem_union_right
          rcases hhist with h | h
          · have : History5.historyMap base 0 ⟨2 * k, by omega⟩ = base k := by
              unfold History5.historyMap History5.historyId; simp
            rw [← this]; exact History5.history_site_mem base 0 ⟨2 * k, by omega⟩
          · have : History5.historyMap base 0 ⟨2 * (k - 1028) + 1, by omega⟩ = base k := by
              unfold History5.historyMap History5.historyId; simp; congr 1; omega
            rw [← this]; exact History5.history_site_mem base 0 ⟨2 * (k - 1028) + 1, by omega⟩
        by_cases h2410 : k = 2410
        · subst h2410; simp [History5.groupReadSites]
        · apply Finset.mem_union_left; apply Finset.mem_union_left
          exact List.mem_toFinset.mpr (base_mem_sharedSites k (by omega))
      rcases hq with (rfl | rfl) | hq
      · exact hmem_k 1028 (by omega)
      · exact hmem_k 0 (by omega)
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨⟨k, rfl, hk⟩, hne0⟩ := hfb_w y hy
        by_cases h768 : k = 768
        · subst h768; rw [Equiv.swap_apply_left]; exact hmem_k 0 (by omega)
        · rw [Equiv.swap_apply_of_ne_of_ne (base_ne k 768 h768) hne0]; exact hmem_k k (by omega)
    exact History5.otherEncode_body_disjoint base (base 2400) (base 2409) (base 2410)
      ctx.hn (ctx.hp _ (by simp)) (ctx.hp _ (by simp)) (ctx.hp _ (by simp)) 102 0 (by decide) (by decide) _ hsub
  have hdisj0 : Disjoint (wires (History5.otherEncode base 0 102)) (wires (History5.encode base 0)) :=
    History5.otherEncode_disjoint base base_pool_nodup 102 0 (by decide) (by decide)
  have hbase_step :
      (run (baseFirstPacketOdd divide) m s).phase = s.phase ∧
      (if divide then
          EncodedWordFrameParity5 (oddWord (Replay5.firstPayload true origin (X, Y)).1)
            (oddWord (Replay5.firstPayload true origin (X, Y)).2) origin (run (baseFirstPacketOdd true) m s)
       else
          EncodedWordFrame5 (oddWord (Replay5.firstPayload false origin (X, Y)).1) 0 origin
            (run (baseFirstPacketOdd false) m s)) := by
    cases divide
    · simp only [Bool.false_eq_true, if_false] at input hloan ⊢
      rw [baseFirstPacketOdd, if_neg (by decide)]
      exact firstPacket_false_step _ origin ctx x hx0 hx trace _ _ _ hdisj_loan hdisj0 hloan s m input
    · simp only [if_true] at input hloan ⊢
      rw [baseFirstPacketOdd, if_pos rfl]
      exact firstPacket_true_step _ origin ctx x hx0 hx trace _ _ _ hdisj_loan hdisj0 hloan s m input
  have hzr_in : ∀ q, Placement5.zeroRegion q → s.basis (base q) = false := by
    cases divide
    · simp only [Bool.false_eq_true, if_false] at input
      exact (allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace s input).1
    · simp only [if_true] at input
      exact encodedWordFrame5_zero_region _ _ origin ctx s input
  have hzr_out : ∀ q, Placement5.zeroRegion q → (run (baseFirstPacketOdd divide) m s).basis (base q) = false := by
    cases divide
    · simp only [Bool.false_eq_true, if_false] at hbase_step
      exact encodedWordFrame5_zero_region _ _ origin ctx _ hbase_step.2
    · simp only [if_true] at hbase_step
      exact (allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace _ hbase_step.2).1
  have heq := Replay5.placed_eq (Placement5.pi 0) (baseFirstPacketOdd divide)
    (fun q hq => Placement5.pi_outside 0 q (by decide) hq) s m hzr_in hzr_out
  cases divide
  · simp only [Bool.false_eq_true, if_false] at hbase_step ⊢
    rw [firstPacketOdd, heq]; exact hbase_step
  · simp only [if_true] at hbase_step ⊢
    rw [firstPacketOdd, heq]; exact hbase_step

/-- Factor `allEncodeParity0` at any packet `j ≥ 1`. -/
private def otherEncodeParity0 (j : Nat) : Program :=
  History5.otherEncode base j 102

private theorem packetOdd_frame_parity (divide : Bool) (j : Nat) (hj1 : 1 ≤ j) (hj : j < 102)
    (origin : BasisState) (ctx : OneBankReplay5.Context origin) (h24 : origin (base 2400) = true)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp) (s : State) (m : List Bool)
    (input : EncodedWordFrameParity5 (oddWord X) (oddWord Y) origin s) :
    let out := directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters j)) (X, Y)
    (run (packetOdd divide j) m s).phase = s.phase ∧
    EncodedWordFrameParity5 (oddWord out.1) (oddWord out.2) origin (run (packetOdd divide j) m s) := by
  -- For `j ≥ 1`, `basePacketOdd divide j` is disjoint from `History5.encode base 0` and `firstEncodeParity`,
  -- so we untwist packet 0 conceptually via `allEncodeParity0 = otherEncode0 ++ firstEncodeParity`,
  -- factor `otherEncode base 0 102` at `j`, and run `basePacketOdd divide j`!
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hraw_in := raw_words_of_pairFrame _ _ origin ctx x hx0 hx trace raw hfr
  have hleg := raw_legal_of_pairFrame _ _ origin ctx raw hfr
  have hdisj0 : Disjoint (wires (History5.otherEncode base 0 102)) (wires (History5.encode base 0)) :=
    History5.otherEncode_disjoint base base_pool_nodup 102 0 (by decide) (by decide)
  have hdisj0P : Disjoint (wires (History5.otherEncode base 0 102)) (wires firstEncodeParity) := by
    rw [parity0_wires_eq.1]; exact hdisj0
  -- Construct `otherEncode0j`: all packets `k ∉ {0, j}`.
  let encOther0j : Nat → Program := fun n =>
    Nat.rec [] (fun k acc => if k = 0 ∨ k = j then acc else acc ++ History5.encode base (5 * k)) n
  have hencOther_sub : ∀ n, wires (encOther0j n) ⊆ wires (History5.otherEncode base j n) ∧
      wires (encOther0j n) ⊆ wires (History5.otherEncode base 0 n) := by
    intro n; induction n with
    | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
    | succ n ih =>
      constructor <;> intro q hq
      · change q ∈ wires (if n = 0 ∨ n = j then encOther0j n else encOther0j n ++ History5.encode base (5 * n)) at hq
        rw [History5.otherEncode]
        split_ifs at hq with h0j
        · split_ifs with hnj
          · exact ih.1 hq
          · rw [wires_append, Finset.mem_union]; exact Or.inl (ih.1 hq)
        · have hnj : n ≠ j := fun e => h0j (Or.inr e)
          rw [if_neg hnj, wires_append, Finset.mem_union]
          rw [wires_append, Finset.mem_union] at hq
          exact hq.elim (fun a => Or.inl (ih.1 a)) Or.inr
      · change q ∈ wires (if n = 0 ∨ n = j then encOther0j n else encOther0j n ++ History5.encode base (5 * n)) at hq
        rw [History5.otherEncode]
        split_ifs at hq with h0j
        · split_ifs with hn0
          · exact ih.2 hq
          · rw [wires_append, Finset.mem_union]; exact Or.inl (ih.2 hq)
        · have hn0 : n ≠ 0 := fun e => h0j (Or.inl e)
          rw [if_neg hn0, wires_append, Finset.mem_union]
          rw [wires_append, Finset.mem_union] at hq
          exact hq.elim (fun a => Or.inl (ih.2 a)) Or.inr
  have hoth_fac : ∀ n, 5 * n ≤ 512 → j < n → ∀ st : State,
      run (History5.otherEncode base 0 n) [] st =
        run (encOther0j n) [] (run (History5.encode base (5 * j)) [] st) := by
    intro n; induction n with
    | zero => intro _ hc; omega
    | succ n ih =>
      intro hb hjn st
      by_cases he : j = n
      · subst he
        have hn0 : j ≠ 0 := by omega
        have heq_enc : encOther0j j = History5.otherEncode base 0 j := by
          have haux : ∀ m, m ≤ j → encOther0j m = History5.otherEncode base 0 m := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm
              change (if m = 0 ∨ m = j then encOther0j m else encOther0j m ++ History5.encode base (5 * m)) = _
              rw [History5.otherEncode]
              have hmj : m ≠ j := by omega
              simp only [hmj, or_false]
              split_ifs <;> simp [ihm (by omega)]
          exact haux j (le_refl j)
        have hdisj_j : Disjoint (wires (History5.otherEncode base 0 j)) (wires (History5.encode base (5 * j))) := by
          have hsub : wires (History5.otherEncode base 0 j) ⊆ wires (History5.allEncode base j) := by
            intro q hq; obtain ⟨k, hk, _, hm⟩ := History5.otherEncode_member base j 0 q hq
            have hmem : ∀ m, k < m → q ∈ wires (History5.encode base (5 * k)) → q ∈ wires (History5.allEncode base m) := by
              intro m; induction m with
              | zero => intro hc; omega
              | succ m ihm =>
                intro hkm hq'; rw [History5.allEncode, wires_append, Finset.mem_union]
                by_cases he' : k = m
                · subst he'; exact Or.inr hq'
                · exact Or.inl (ihm (by omega) hq')
            exact hmem j hk hm
          exact Finset.disjoint_of_subset_left hsub (History5.allEncode_disjoint base base_pool_nodup j j (by omega) (le_refl j) (by omega))
        rw [History5.otherEncode, if_neg hn0, run_append]; simp only [List.take_nil, List.drop_nil]
        change _ = run (if j = 0 ∨ j = j then encOther0j j else encOther0j j ++ History5.encode base (5 * j)) [] _
        rw [if_pos (Or.inr rfl), heq_enc]
        exact (run_disjoint_commute (History5.otherEncode base 0 j) (History5.encode base (5 * j)) hdisj_j [] [] st).symm
      · have hjlt : j < n := by omega
        have hn0 : n ≠ 0 := by omega
        have hnj : n ≠ j := fun e => he e.symm
        rw [History5.otherEncode, if_neg hn0, run_append]; simp only [List.take_nil, List.drop_nil]
        change _ = run (if n = 0 ∨ n = j then encOther0j n else encOther0j n ++ History5.encode base (5 * n)) [] _
        rw [if_neg (by tauto), run_append]; simp only [List.take_nil, List.drop_nil]
        rw [ih (by omega) hjlt st]
  let restEnc : Program := encOther0j 102 ++ firstEncodeParity
  have hrest_sub : wires restEnc ⊆ wires (History5.otherEncode base j 102) := by
    intro q hq
    rw [wires_append, Finset.mem_union] at hq
    rcases hq with h | h
    · exact (hencOther_sub 102).1 h
    · rw [parity0_wires_eq.1] at h
      have hmem : ∀ n, 0 < n → j ≠ 0 → q ∈ wires (History5.encode base 0) → q ∈ wires (History5.otherEncode base j n) := by
        intro n; induction n with
        | zero => intro hc; omega
        | succ n ih =>
          intro hn hj0 hq'; rw [History5.otherEncode]
          cases n with
          | zero => rw [if_neg hj0.symm, wires_append, Finset.mem_union]; exact Or.inr hq'
          | succ n =>
            split_ifs
            · exact ih (by omega) hj0 hq'
            · rw [wires_append, Finset.mem_union]; exact Or.inl (ih (by omega) hj0 hq')
      exact hmem 102 (by decide) (by omega) h
  have hdisj_j : Disjoint (wires restEnc) (wires (History5.encode base (5 * j))) :=
    Finset.disjoint_of_subset_left hrest_sub (History5.otherEncode_disjoint base base_pool_nodup 102 j (by decide) hj)
  have hbody_sub : wires (rawReplayOdd divide (Replay5.letters j)) ⊆
      History5.groupReadSites base (base 2400) (base 2409) (base 2410) (5 * j) := by
    intro q hq
    have hp := rawReplayOdd_wires_pkt divide j hj (Replay5.letters j) (fun l hl => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl; have ht' := List.mem_range.mp ht
      exact ⟨5 * j + t, by omega, by omega, tapeLetter_pair (5 * j + t) (by omega)⟩) q hq
    obtain ⟨k, rfl, hk⟩ := hp
    by_cases hhist : (5 * j ≤ k ∧ k < 5 * j + 5) ∨ (1028 + 5 * j ≤ k ∧ k < 1028 + 5 * j + 5)
    · apply Finset.mem_union_right
      rcases hhist with h | h
      · have : History5.historyMap base (5 * j) ⟨2 * (k - 5 * j), by omega⟩ = base k := by
          unfold History5.historyMap History5.historyId; simp; congr 1; omega
        rw [← this]; exact History5.history_site_mem base (5 * j) _
      · have : History5.historyMap base (5 * j) ⟨2 * (k - 1028 - 5 * j) + 1, by omega⟩ = base k := by
          unfold History5.historyMap History5.historyId; simp; congr 1; omega
        rw [← this]; exact History5.history_site_mem base (5 * j) _
    by_cases h2410 : k = 2410
    · subst h2410; simp [History5.groupReadSites]
    · apply Finset.mem_union_left; apply Finset.mem_union_left
      exact List.mem_toFinset.mpr (base_mem_sharedSites k (by omega))
  have hdisj_body : Disjoint (wires restEnc) (wires (rawReplayOdd divide (Replay5.letters j))) :=
    Finset.disjoint_of_subset_left hrest_sub
      (History5.otherEncode_body_disjoint base (base 2400) (base 2409) (base 2410)
        ctx.hn (ctx.hp _ (by simp)) (ctx.hp _ (by simp)) (ctx.hp _ (by simp)) 102 j (by decide) hj _ hbody_sub)
  have hraw_frame := rawReplayOdd_frame divide (Replay5.letters j) (fun l hl => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl; have ht' := List.mem_range.mp ht
    exact ⟨5 * j + t, by omega, tapeLetter_pair (5 * j + t) (by omega)⟩) origin ctx h24 X Y
  have hfac_st (st : State) : run allEncodeParity0 [] st = run restEnc [] (run (History5.encode base (5 * j)) [] st) := by
    rw [allEncodeParity0, run_append]; simp only [List.take_nil, List.drop_nil]
    rw [hoth_fac 102 (by decide) hj st]
    rw [show restEnc = encOther0j 102 ++ firstEncodeParity from rfl, run_append]; simp only [List.take_nil, List.drop_nil]
  let m1 := m.take (measurementCount (History5.decode base (5 * j)))
  let m2 := (m.drop (measurementCount (History5.decode base (5 * j)))).take
    (measurementCount (rawReplayOdd divide (Replay5.letters j)))
  let m3 := (m.drop (measurementCount (History5.decode base (5 * j)))).drop
    (measurementCount (rawReplayOdd divide (Replay5.letters j)))
  let rawOut := run (rawReplayOdd divide (Replay5.letters j)) m2 raw
  have hres := hraw_frame raw m2 hfr
  have hrawOut := raw_words_of_pairFrame _ _ origin ctx x hx0 hx trace _ hres.2
  have hlegOut := raw_legal_of_pairFrame _ _ origin ctx _ hres.2
  have hbase_act : run (basePacketOdd divide j) m s = run allEncodeParity0 [] rawOut := by
    have htr := History5.window_transport_other base (5 * j) base_pool_nodup (by omega) restEnc
      (rawReplayOdd divide (Replay5.letters j)) hdisj_j hdisj_body raw [] [] m1 m2 m3 (hleg j hj)
    have hsplit : run (basePacketOdd divide j) m s =
        run (History5.encode base (5 * j)) m3 (run (rawReplayOdd divide (Replay5.letters j)) m2
          (run (History5.decode base (5 * j)) m1 s)) := by
      have hre : basePacketOdd divide j =
          History5.decode base (5 * j) ++ (rawReplayOdd divide (Replay5.letters j) ++ History5.encode base (5 * j)) := by
        simp [basePacketOdd, List.append_assoc]
      rw [hre, run_append, run_append]
    rw [hsplit, henc, hfac_st raw, htr,
        History5.encode, MeasuredCodec5.encodeAt_independent _ (History5.historyMap_injective base base_pool_nodup (5 * j) (by omega))
          rawOut m3 [] (hlegOut j hj),
        ← History5.encode,
        ← hfac_st rawOut]
  let out := directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters j)) (X, Y)
  have hbase_out : (run (basePacketOdd divide j) m s).phase = s.phase ∧
      EncodedWordFrameParity5 (oddWord out.1) (oddWord out.2) origin (run (basePacketOdd divide j) m s) := by
    rw [hbase_act]
    have hpout := allEncodeParity0_zero_phase rawOut hrawOut
    exact ⟨hpout.trans (hres.1.trans hph), rawOut, hpout.symm, hres.2, rfl⟩
  have heq := Replay5.placed_eq (Placement5.pi j) (basePacketOdd divide j)
    (fun q hq => Placement5.pi_outside j q hj hq) s m
    (allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace s ⟨raw, hph, hfr, henc⟩).1
    (allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace _ hbase_out.2).1
  rw [packetOdd, heq]; exact hbase_out

private theorem groupsOdd_frame_parity (divide : Bool) (j n : Nat) (hj1 : 1 ≤ j) (hb : j + n ≤ 102)
    (origin : BasisState) (ctx : OneBankReplay5.Context origin) (h24 : origin (base 2400) = true)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp) (s : State) (m : List Bool)
    (input : EncodedWordFrameParity5 (oddWord X) (oddWord Y) origin s) :
    let out := Replay5.groupsPayload divide origin j n (X, Y)
    (run (groupsOdd divide j n) m s).phase = s.phase ∧
    EncodedWordFrameParity5 (oddWord out.1) (oddWord out.2) origin (run (groupsOdd divide j n) m s) := by
  induction n generalizing j X Y s m with
  | zero =>
    dsimp only [Replay5.groupsPayload, PacketSequence.payload]
    rw [groupsOdd, run_nil]
    exact ⟨rfl, input⟩
  | succ n ih =>
    cases divide
    · simp only [groupsOdd, Bool.false_eq_true, if_false, run_append]
      have h1 := ih (j + 1) (by omega) (by omega) X Y s (m.take (measurementCount (groupsOdd false (j + 1) n))) input
      have h2 := packetOdd_frame_parity false j hj1 (by omega) origin ctx h24 x hx0 hx trace _ _ _
        (m.drop (measurementCount (groupsOdd false (j + 1) n))) h1.2
      exact ⟨h2.1.trans h1.1, by simpa only [Replay5.groupsPayload, PacketSequence.payload, Bool.false_eq_true, if_false, Prod.mk.eta] using h2.2⟩
    · simp only [groupsOdd, if_true, run_append]
      have h1 := packetOdd_frame_parity true j hj1 (by omega) origin ctx h24 x hx0 hx trace X Y s
        (m.take (measurementCount (packetOdd true j))) input
      have h2 := ih (j + 1) (by omega) (by omega) _ _ _ (m.drop (measurementCount (packetOdd true j))) h1.2
      exact ⟨h2.1.trans h1.1, by simpa only [Replay5.groupsPayload, PacketSequence.payload, if_true, Prod.mk.eta] using h2.2⟩

private theorem endPacketOdd_frame_parity (divide : Bool)
    (origin : BasisState) (ctx : OneBankReplay5.Context origin) (h24 : origin (base 2400) = true)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp) (s : State) (m : List Bool)
    (input : EncodedWordFrameParity5 (oddWord X) (oddWord Y) origin s) :
    let out := Replay5.endPayload divide origin (X, Y)
    (run (endPacketOdd divide) m s).phase = s.phase ∧
    EncodedWordFrameParity5 (oddWord out.1) (oddWord out.2) origin (run (endPacketOdd divide) m s) := by
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hev := endPermQ2_eval
  have hfix_r (q : Wire) (hq : q ∈ (balancedSharedPorts base (base 2409)).r) : endPermQ2 q = q := by
    rw [balancedSharedPorts_r] at hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
    exact hev.2.2.2.2.2 (base k) (base_ne k 510 (by omega)) (base_ne k 763 (by omega))
      (base_ne k 764 (by omega)) (base_ne k 2409 (by omega)) (base_ne k 2410 (by omega))
  have hfix_y (q : Wire) (hq : q ∈ (balancedSharedPorts base (base 2409)).y) : endPermQ2 q = q := by
    rw [balancedSharedPorts_y] at hq; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; simp only [List.mem_range'_1] at hk
    exact hev.2.2.2.2.2 (base k) (base_ne k 510 (by omega)) (base_ne k 763 (by omega))
      (base_ne k 764 (by omega)) (base_ne k 2409 (by omega)) (base_ne k 2410 (by omega))
  let origin' : BasisState := fun q => origin (endPermQ2 q)
  have hclean' : OneBankCell5.Clean base origin' := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    simp only [OneBankCell5.workIds, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_range'_1, or_false] at hk
    change origin (endPermQ2 (base k)) = false
    by_cases h763 : k = 763
    · subst h763; rw [hev.2.2.2.1]; exact ctx.hs0
    by_cases h764 : k = 764
    · subst h764; rw [hev.2.1]; exact ctx.hg0
    · rw [hev.2.2.2.2.2 (base k) (base_ne k 510 (by omega)) (base_ne k 763 h763)
        (base_ne k 764 h764) (base_ne k 2409 (by omega)) (base_ne k 2410 (by omega))]
      exact OneBankCell5.clean_of_env base origin ctx.env ctx.parity _ (List.mem_map.mpr ⟨k, by
        simp only [OneBankCell5.workIds, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_range'_1, or_false]; exact hk, rfl⟩)
  have hhalf := P1Life.half_frame (base 760) divide base (base 2409) p1CellLayout_nodup
    (by
      have htake : (Q6EndpointCell.ports base (base 2409)).carry.take 254 = wireBlock base 512 253 ++ [base 1540] := by
        have hlen : (wireBlock base 512 253).length = 253 := by simp [wireBlock]
        change (wireBlock base 512 253 ++ [base 1540, base 1541, base 1026]).take 254 = _
        rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen]; rfl
      rw [htake]
      have hdrop : (wireBlock base 512 253 ++ [base 1540]).drop 1 = wireBlock base 513 252 ++ [base 1540] := by
        rw [List.drop_append_of_le_length (by simp [wireBlock])]; simp only [wireBlock, ← List.map_drop, List.drop_range']
      rw [hdrop]; exact List.mem_append_left _ (List.mem_map.mpr ⟨760, by simp [List.mem_range'_1], rfl⟩))
    origin' hclean' X Y
  have hr_eq : (Q6EndpointCell.ports base (base 2409)).r = (balancedSharedPorts base (base 2409)).r :=
    OneBankCell5.ports_r base (base 2409)
  have hy_eq : (Q6EndpointCell.ports base (base 2409)).y = (balancedSharedPorts base (base 2409)).y :=
    OneBankCell5.ports_y base (base 2409)
  rw [hr_eq, hy_eq, ← halfOdd_def] at hhalf
  have hraw_end : Triple (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin (oddWord X) (oddWord Y)) (renameProgram endPermQ2 (halfOdd divide))
      (PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin (oddWord (Replay5.endPayload divide origin (X, Y)).1)
        (oddWord (Replay5.endPayload divide origin (X, Y)).2)) := by
    intro st m' hst
    have hst' : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
        origin' (oddWord X) (oddWord Y) (pullState endPermQ2 st).basis := by
      refine ⟨?_, ?_, fun q hqr hqy => ?_⟩
      · rw [← hst.1]; exact regValue_congr _ _ _ (fun q hq => by change st.basis (endPermQ2 q) = st.basis q; rw [hfix_r q hq])
      · rw [← hst.2.1]; exact regValue_congr _ _ _ (fun q hq => by change st.basis (endPermQ2 q) = st.basis q; rw [hfix_y q hq])
      · change st.basis (endPermQ2 q) = origin (endPermQ2 q)
        exact hst.2.2 (endPermQ2 q)
          (fun hm => hqr (by have := hfix_r (endPermQ2 q) hm; exact endPermQ2.injective this.symm ▸ hm))
          (fun hm => hqy (by have := hfix_y (endPermQ2 q) hm; exact endPermQ2.injective this.symm ▸ hm))
    have hres := hhalf (pullState endPermQ2 st) m' hst'
    have hpull : pullState endPermQ2 (run (renameProgram endPermQ2 (halfOdd divide)) m' st) =
        run (halfOdd divide) m' (pullState endPermQ2 st) :=
      run_rename endPermQ2 endPermQ2.injective (halfOdd divide) m' st
    have h510 : origin' (base 2409) = origin (base 510) := hev.1 ▸ rfl
    have hend_eq : Replay5.endPayload divide origin (X, Y) =
        (if divide then (X + (if origin (base 510) then Y else -Y)) / 2
         else 2 * X + (if origin (base 510) then -Y else Y), Y) := by
      cases divide <;> simp only [Replay5.endPayload, mixedTranscriptBit, h24, Bool.false_eq_true, if_false, if_true]
    rw [h510] at hres; rw [hend_eq]
    refine ⟨(congrArg State.phase hpull).trans hres.1, ?_, ?_, fun q hqr hqy => ?_⟩
    · exact (regValue_congr _ _ _ (fun q hq => by
        have := congrArg (fun u => u.basis q) hpull
        change (run (renameProgram endPermQ2 (halfOdd divide)) m' st).basis (endPermQ2 q) = _ at this
        rw [hfix_r q hq] at this; exact this)).trans hres.2.1
    · exact (regValue_congr _ _ _ (fun q hq => by
        have := congrArg (fun u => u.basis q) hpull
        change (run (renameProgram endPermQ2 (halfOdd divide)) m' st).basis (endPermQ2 q) = _ at this
        rw [hfix_y q hq] at this; exact this)).trans hres.2.2.1
    · have hpq := congrArg (fun u => u.basis (endPermQ2.symm q)) hpull
      change (run (renameProgram endPermQ2 (halfOdd divide)) m' st).basis (endPermQ2 (endPermQ2.symm q)) = _ at hpq
      rw [endPermQ2.apply_symm_apply] at hpq
      have hnr : endPermQ2.symm q ∉ (balancedSharedPorts base (base 2409)).r := fun hm =>
        hqr (by have := hfix_r _ hm; rw [endPermQ2.apply_symm_apply] at this; exact this.symm ▸ hm)
      have hny : endPermQ2.symm q ∉ (balancedSharedPorts base (base 2409)).y := fun hm =>
        hqy (by have := hfix_y _ hm; rw [endPermQ2.apply_symm_apply] at this; exact this.symm ▸ hm)
      have h2 := hres.2.2.2 (endPermQ2.symm q) hnr hny
      change _ = origin (endPermQ2 (endPermQ2.symm q)) at h2; rw [endPermQ2.apply_symm_apply] at h2
      exact hpq.trans h2
  have hdisj : Disjoint (wires allEncodeParity0) (wires (renameProgram endPermQ2 (halfOdd divide))) := by
    apply Finset.disjoint_left.mpr; intro q hq1 hq2
    have hsub : wires allEncodeParity0 ⊆ wires (History5.allEncode base 102) := by
      intro w hw; rw [allEncodeParity0, wires_append, Finset.mem_union] at hw
      rcases hw with h | h
      · obtain ⟨k, hk, _, hm⟩ := History5.otherEncode_member base 102 0 w h
        have hmem : ∀ n, k < n → w ∈ wires (History5.encode base (5 * k)) → w ∈ wires (History5.allEncode base n) := by
          intro n; induction n with
          | zero => intro hc; omega
          | succ n ih =>
            intro hkn hw'; rw [History5.allEncode, wires_append, Finset.mem_union]
            by_cases he : k = n; subst he; exact Or.inr hw'; exact Or.inl (ih (by omega) hw')
        exact hmem 102 hk hm
      · rw [parity0_wires_eq.1] at h
        have hmem : ∀ n, 0 < n → w ∈ wires (History5.encode base 0) → w ∈ wires (History5.allEncode base n) := by
          intro n; induction n with
          | zero => intro hc; omega
          | succ n ih =>
            intro hn hw'; rw [History5.allEncode, wires_append, Finset.mem_union]
            cases n with | zero => exact Or.inr hw' | succ n => exact Or.inl (ih (by omega) hw')
        exact hmem 102 (by decide) h
    have hm1 : ∃ i, q = base i ∧ (i < 510 ∨ (1028 ≤ i ∧ i < 1538)) := by
      have hmem : ∀ n, 5 * n ≤ 510 → q ∈ wires (History5.allEncode base n) →
          ∃ i, q = base i ∧ (i < 5 * n ∨ (1028 ≤ i ∧ i < 1028 + 5 * n)) := by
        intro n; induction n with
        | zero => intro _ hc; simp [History5.allEncode, wires] at hc
        | succ n ih =>
          intro hb hc; rw [History5.allEncode, wires_append, Finset.mem_union] at hc
          rcases hc with h | h
          · obtain ⟨i, rfl, hi⟩ := ih (by omega) h; exact ⟨i, rfl, by omega⟩
          · obtain ⟨r, rfl⟩ := History5.history_gate_mem base (5 * n) _ (Or.inl rfl) q h
            have hr := r.isLt; refine ⟨History5.historyId (5 * n) r, rfl, ?_⟩
            unfold History5.historyId; split_ifs <;> omega
      exact hmem 102 (by decide) (hsub hq1)
    rw [renameProgram_support] at hq2
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hq2
    obtain ⟨k, rfl, hk⟩ := halfOdd_wires_ok divide u hu
    obtain ⟨i, rfl, hi⟩ := hm1
    by_cases h1 : k = 2409
    · subst h1; rw [hev.1] at heq; have := base_injective heq; omega
    by_cases h2 : k = 764
    · subst h2; rw [hev.2.1] at heq; have := base_injective heq; omega
    by_cases h3 : k = 763
    · subst h3; rw [hev.2.2.2.1] at heq; have := base_injective heq; omega
    · rw [hev.2.2.2.2.2 (base k) (base_ne k 510 (by omega)) (base_ne k 763 h3)
        (base_ne k 764 h2) (base_ne k 2409 h1) (base_ne k 2410 (by omega))] at heq
      have := base_injective heq; omega
  have hres := hraw_end raw m hfr
  have hrawOut := raw_words_of_pairFrame _ _ origin ctx x hx0 hx trace _ hres.2
  have hbase_act : run (renameProgram endPermQ2 (halfOdd divide)) m s =
      run allEncodeParity0 [] (run (renameProgram endPermQ2 (halfOdd divide)) m raw) := by
    rw [henc]; exact (run_disjoint_commute allEncodeParity0 _ hdisj [] m raw).symm
  have hbase_out : (run (renameProgram endPermQ2 (halfOdd divide)) m s).phase = s.phase ∧
      EncodedWordFrameParity5 (oddWord (Replay5.endPayload divide origin (X, Y)).1)
        (oddWord (Replay5.endPayload divide origin (X, Y)).2) origin
        (run (renameProgram endPermQ2 (halfOdd divide)) m s) := by
    rw [hbase_act]
    have hpout := allEncodeParity0_zero_phase _ hrawOut
    exact ⟨hpout.trans (hres.1.trans hph), _, hpout.symm, hres.2, rfl⟩
  have heq := Replay5.placed_eq Placement5.pi0 (renameProgram endPermQ2 (halfOdd divide))
    Placement5.pi0_outside s m
    (allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace s ⟨raw, hph, hfr, henc⟩).1
    (allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace _ hbase_out.2).1
  rw [endPacketOdd, heq]; exact hbase_out

private theorem port_split_odd :
    (skywalkSharedField base).z = (balancedSharedPorts base (base 2409)).r ++ [base 2312] ∧
    (skywalkSharedField base).a = (balancedSharedPorts base (base 2409)).y ++ [base 1026] := by
  rw [skywalkShared_field_z, balancedSharedPorts_r, balancedSharedPorts_y]
  constructor
  · have split := wireBlock_append base 2056 256 1
    simpa only [show wireBlock base 2312 1 = [base 2312] from rfl, Nat.reduceAdd] using split.symm
  · have split := wireBlock_append base 770 256 1
    simpa only [show wireBlock base 1026 1 = [base 1026] from rfl, Nat.reduceAdd] using split.symm

private theorem convLayoutOdd_word : convLayoutOdd.word = (balancedSharedPorts base (base 2409)).r := by
  rw [BalancedConvert.Layout.word, balancedSharedPorts_r]
  have split := wireBlock_append base 2056 255 1
  simpa only [convLayoutOdd, show wireBlock base 2311 1 = [base 2311] from rfl, Nat.reduceAdd] using split.symm

private theorem convLayoutOdd_work_clean (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (wR wY : Nat) (raw : State)
    (hfr : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin wR wY raw.basis) :
    ∀ q ∈ OddFullPass.HalfConvertOdd.convWork convLayoutOdd, raw.basis q = false := by
  intro q hq
  have hk : ∃ k, q = base k ∧
      (k = 1797 ∨ k = 1027 ∨ (512 ≤ k ∧ k < 760) ∨ k = 761 ∨ k = 762 ∨
       k = 1540 ∨ k = 1541 ∨ k = 1026 ∨ k = 763 ∨ k = 764) := by
    simp only [OddFullPass.HalfConvertOdd.convWork, List.mem_cons] at hq
    rcases hq with rfl | rfl | htake
    · exact ⟨1797, rfl, by omega⟩
    · exact ⟨1027, rfl, by omega⟩
    · have hc := List.mem_of_mem_take htake
      simp only [convLayoutOdd, List.mem_append, wireBlock, List.mem_map, List.mem_range'_1,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨k, rfl, by omega⟩
      · exact ⟨761, rfl, by omega⟩
      · exact ⟨762, rfl, by omega⟩
      · exact ⟨1540, rfl, by omega⟩
      · exact ⟨1541, rfl, by omega⟩
      · exact ⟨1026, rfl, by omega⟩
      · exact ⟨763, rfl, by omega⟩
      · exact ⟨764, rfl, by omega⟩
  obtain ⟨k, rfl, hk⟩ := hk
  have hnr : base k ∉ (balancedSharedPorts base (base 2409)).r := by
    rw [balancedSharedPorts_r]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
    rintro ⟨i, hi, he⟩; omega
  have hny : base k ∉ (balancedSharedPorts base (base 2409)).y := by
    rw [balancedSharedPorts_y]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
    rintro ⟨i, hi, he⟩; omega
  rw [hfr.2.2 _ hnr hny]
  exact OneBankCell5.clean_of_env base origin ctx.env ctx.parity (base k) (List.mem_map.mpr ⟨k, by
    simp only [OneBankCell5.workIds, List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_range'_1, or_false]; omega, rfl⟩)

private theorem convPlaced_transport (P : Program) (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (inR outR : Nat) (s : State) (m : List Bool)
    (hdisj : Disjoint (wires (History5.allEncode base 102)) (wires P))
    (raw : State) (hph : raw.phase = (pullState (OB5.sig 511) s).phase)
    (hfr_in : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin inR 0 raw.basis)
    (henc : pullState (OB5.sig 511) s = run (History5.allEncode base 102) [] raw)
    (hstep_ph : (run P m raw).phase = raw.phase)
    (hstep_val : regValue (balancedSharedPorts base (base 2409)).r (run P m raw).basis = outR)
    (hstep_fr : ∀ q, q ∉ (balancedSharedPorts base (base 2409)).r → (run P m raw).basis q = raw.basis q) :
    let outS := run (renameProgram (OB5.sig 511) (renameProgram (shifted Placement5.pi0) P)) m s
    outS.phase = s.phase ∧
    PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin outR 0 (run P m raw).basis ∧
    pullState (OB5.sig 511) outS = run (History5.allEncode base 102) [] (run P m raw) := by
  have hpull : pullState (OB5.sig 511) (run (renameProgram (OB5.sig 511) (renameProgram (shifted Placement5.pi0) P)) m s) =
      run (renameProgram (shifted Placement5.pi0) P) m (pullState (OB5.sig 511) s) := by
    have h1 := OB5.run_rename 511 (by decide) (renameProgram (shifted Placement5.pi0) P) m (pullState (OB5.sig 511) s)
    rw [OB5.pull_invol 511 (by decide)] at h1
    rw [h1, OB5.pull_invol 511 (by decide)]
  have hpf : PairFrame (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y
      origin outR 0 (run P m raw).basis := by
    have hny_nr : ∀ q ∈ (balancedSharedPorts base (base 2409)).y, q ∉ (balancedSharedPorts base (base 2409)).r := by
      intro q hqy hqr
      rw [balancedSharedPorts_r] at hqr; rw [balancedSharedPorts_y] at hqy
      simp only [wireBlock, List.mem_map, List.mem_range'_1] at hqr hqy
      obtain ⟨i, hi, rfl⟩ := hqy; obtain ⟨j, hj, he⟩ := hqr; have := base_injective he; omega
    refine ⟨hstep_val, ?_, fun q hnr hny => (hstep_fr q hnr).trans (hfr_in.2.2 q hnr hny)⟩
    rw [← hfr_in.2.1]; exact regValue_congr _ _ _ (fun q hqy => hstep_fr q (hny_nr q hqy))
  have hact : run P m (pullState (OB5.sig 511) s) = run (History5.allEncode base 102) [] (run P m raw) := by
    rw [henc]; exact (run_disjoint_commute (History5.allEncode base 102) P hdisj [] m raw).symm
  have hword_in : EncodedWordFrame5 inR 0 origin (pullState (OB5.sig 511) s) := ⟨raw, hph, hfr_in, henc⟩
  have hword_out : EncodedWordFrame5 outR 0 origin (run P m (pullState (OB5.sig 511) s)) := by
    rw [hact]
    have hpout := History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) (run P m raw)
    exact ⟨run P m raw, hpout.symm, hpf, rfl⟩
  have hpl := Replay5.placed_eq Placement5.pi0 P Placement5.pi0_outside (pullState (OB5.sig 511) s) m
    (encodedWordFrame5_zero_region _ _ origin ctx _ hword_in)
    (encodedWordFrame5_zero_region _ _ origin ctx _ hword_out)
  refine ⟨?_, hpf, hpull.trans (hpl.trans hact)⟩
  change (pullState (OB5.sig 511) _).phase = (pullState (OB5.sig 511) s).phase
  rw [hpull, hpl, hact]
  exact (History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) _).trans (hstep_ph.trans hph)

theorem centerOddPlaced_frame (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (Y : Fp) (s : State) (m : List Bool)
    (input : FieldFrameOB5.EncodedCanonicalFrame origin Y 0 s) :
    (run centerOddPlaced m s).phase = s.phase ∧
    EncodedWordFrame (oddWord (Y / 2)) 0 origin (run centerOddPlaced m s) := by
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hsplit := port_split_odd
  rw [hsplit.1, hsplit.2, ZMod.val_zero] at hfr
  have hnarrow := balancedPair_narrow (balancedSharedPorts base (base 2409)).r
    (balancedSharedPorts base (base 2409)).y (base 2312) (base 1026) origin raw.basis Y.val 0
    (by rw [balancedSharedPorts_r, wireBlock_length]; exact lt_trans (ZMod.val_lt Y) (by decide +kernel))
    (by rw [balancedSharedPorts_y, wireBlock_length]; positivity)
    hfr ctx.parity ctx.env.2.2
  have hconv_word : convLayoutOdd.word = (balancedSharedPorts base (base 2409)).r := convLayoutOdd_word
  have hclean := convLayoutOdd_work_clean origin ctx Y.val 0 raw hnarrow
  have hc := OddFullPass.HalfConvertOdd.centerOdd_correct convLayoutOdd convLayoutOdd_widths convLayoutOdd_nodup
    Y raw m (by rw [hconv_word]; exact hnarrow.1) hclean
  have hdef_c : centerOddQ2 = OddFullPass.HalfConvertOdd.centerOdd convLayoutOdd := by rw [centerOddQ2]
  have hdisj : Disjoint (wires (History5.allEncode base 102)) (wires centerOddQ2) := by
    apply Finset.disjoint_left.mpr; intro q hq1 hq2
    have hm1 := History5.allEncode_history_support base 102 (by decide) hq1
    obtain ⟨k, rfl, hk⟩ := centerOddQ2_wires_ok q hq2
    simp only [List.mem_toFinset, List.mem_append, wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at hm1
    rcases hm1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  have htr := convPlaced_transport centerOddQ2 origin ctx Y.val (oddWord (Y / 2)) s m hdisj
    raw hph hnarrow henc (by rw [hdef_c]; exact hc.1)
    (by rw [hdef_c, ← hconv_word]; exact hc.2.1)
    (fun q hnr => by rw [hdef_c]; exact hc.2.2.2 q (by rwa [hconv_word]))
  rw [centerOddPlaced]
  refine ⟨htr.1, ?_⟩
  change EncodedWordFrame5 (oddWord (Y / 2)) 0 origin (pullState (OB5.sig 511) _)
  rw [htr.2.2]
  have hpout := History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) (run centerOddQ2 m raw)
  exact ⟨run centerOddQ2 m raw, hpout.symm, htr.2.1, rfl⟩

theorem canonOddPlaced_frame (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (X : Fp) (s : State) (m : List Bool)
    (input : EncodedWordFrame (oddWord X) 0 origin s) :
    (run canonOddPlaced m s).phase = s.phase ∧
    FieldFrameOB5.EncodedCanonicalFrame origin (2 * X) 0 (run canonOddPlaced m s) := by
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have hconv_word : convLayoutOdd.word = (balancedSharedPorts base (base 2409)).r := convLayoutOdd_word
  have hclean := convLayoutOdd_work_clean origin ctx (oddWord X) 0 raw hfr
  have hc := OddFullPass.HalfConvertOdd.canonicalOdd_correct_double convLayoutOdd convLayoutOdd_widths convLayoutOdd_nodup
    X raw m (by rw [hconv_word]; exact hfr.1) hclean
  have hdef_c : canonOddQ2 = OddFullPass.HalfConvertOdd.canonicalOdd convLayoutOdd := by rw [canonOddQ2]
  have hdisj : Disjoint (wires (History5.allEncode base 102)) (wires canonOddQ2) := by
    apply Finset.disjoint_left.mpr; intro q hq1 hq2
    have hm1 := History5.allEncode_history_support base 102 (by decide) hq1
    obtain ⟨k, rfl, hk⟩ := canonOddQ2_wires_ok q hq2
    simp only [List.mem_toFinset, List.mem_append, wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at hm1
    rcases hm1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
  have htr := convPlaced_transport canonOddQ2 origin ctx (oddWord X) (2 * X).val s m hdisj
    raw hph hfr henc (by rw [hdef_c]; exact hc.1)
    (by rw [hdef_c, ← hconv_word]; exact hc.2.1)
    (fun q hnr => by rw [hdef_c]; exact hc.2.2.2 q (by rwa [hconv_word]))
  have houtside := balancedSharedDivision_high_outside base ctx.hn
  have hwide := balancedPair_widen (balancedSharedPorts base (base 2409)).r
    (balancedSharedPorts base (base 2409)).y (base 2312) (base 1026) origin _ (2 * X).val 0 htr.2.1
    (by rw [balancedSharedPorts_r, balancedSharedPorts_y]; exact houtside.1)
    (by rw [balancedSharedPorts_r, balancedSharedPorts_y]; exact houtside.2) ctx.parity ctx.env.2.2
  have hsplit := port_split_odd
  rw [← hsplit.1, ← hsplit.2] at hwide
  rw [canonOddPlaced]
  refine ⟨htr.1, ?_⟩
  change History5.EncodedCanonicalFrame5 origin (2 * X) 0 (pullState (OB5.sig 511) _)
  rw [htr.2.2]
  have hpout := History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) (run canonOddQ2 m raw)
  exact ⟨run canonOddQ2 m raw, hpout.symm, by rw [ZMod.val_zero]; exact hwide, rfl⟩

theorem copyN_word_frame (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (A B : Nat) (s : State) (m : List Bool) (input : EncodedWordFrame A B origin s) :
    (run HalfFieldOB5.copyN m s).phase = s.phase ∧
    EncodedWordFrame A (B ^^^ A) origin (run HalfFieldOB5.copyN m s) := by
  have hsig_copy : renameProgram (OB5.sig 511) HalfFieldOB5.copyN = HalfFieldOB5.copyN := by
    have hfix (w : Wire) (hw : w ∈ wires HalfFieldOB5.copyN) : OB5.sig 511 w = w := by
      have hm := copyRegister_wires_subset none HalfField.ports.r HalfField.ports.y (by
        simpa only [HalfFieldOB5.copyN, HalfField5.copyN, HalfField.copyN] using hw)
      have pr : HalfField.ports.r = wireBlock base 2056 256 := balancedSharedPorts_r base (base 2409)
      have py : HalfField.ports.y = wireBlock base 770 256 := balancedSharedPorts_y base (base 2409)
      rw [pr, py] at hm
      simp only [Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append,
        wireBlock, List.mem_map, List.mem_range'_1] at hm
      rcases hm with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;>
        (rw [OB5.sig_base 511 k (by decide)]; rw [if_neg (by omega)])
    exact renameProgram_id_of_fix (OB5.sig 511) HalfFieldOB5.copyN hfix
  have hpull : pullState (OB5.sig 511) (run HalfFieldOB5.copyN m s) =
      run HalfFieldOB5.copyN m (pullState (OB5.sig 511) s) := by
    have h1 := OB5.run_rename 511 (by decide) HalfFieldOB5.copyN m (pullState (OB5.sig 511) s)
    rw [OB5.pull_invol 511 (by decide), hsig_copy] at h1
    rw [h1, OB5.pull_invol 511 (by decide)]
  obtain ⟨raw, hph, hfr, henc⟩ := input
  have len : HalfField.ports.r.length = HalfField.ports.y.length := by
    rw [balancedSharedPorts_r, balancedSharedPorts_y]; simp [wireBlock_length]
  obtain ⟨cph, ckeep, cval⟩ := copyRegister_correct none HalfField.ports.r HalfField.ports.y len
    (balancedSharedLayout_pairND base (base 2409) ctx.hn) (by simp) raw m
  have hpd : HalfField.ports.r.Disjoint HalfField.ports.y := by
    rw [balancedSharedPorts_r, balancedSharedPorts_y]
    intro w hw1 hw2
    simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff] at hw1 hw2
    obtain ⟨i, hi, rfl⟩ := hw1; obtain ⟨j, hj, he⟩ := hw2; have := base_injective he; omega
  have hpf : PairFrame HalfField.ports.r HalfField.ports.y origin A (B ^^^ A) (run HalfFieldOB5.copyN m raw).basis :=
    PairFrame.update_dst _ _ origin raw.basis _ A B _ hpd hfr ckeep (by simpa only [copyValue, hfr.1, hfr.2.1] using cval)
  have hdisj : Disjoint (wires (History5.allEncode base 102)) (wires HalfFieldOB5.copyN) := by
    apply Finset.disjoint_left.mpr; intro q hq1 hq2
    have hm1 := History5.allEncode_history_support base 102 (by decide) hq1
    have hm2 := copyRegister_wires_subset none HalfField.ports.r HalfField.ports.y (by
      simpa only [HalfFieldOB5.copyN, HalfField5.copyN, HalfField.copyN] using hq2)
    rw [balancedSharedPorts_r, balancedSharedPorts_y] at hm2
    simp only [Option.toList_none, List.nil_append, List.mem_toFinset, List.mem_append, wireBlock,
      List.mem_map, List.mem_range'_1, base_injective.eq_iff] at hm1 hm2
    rcases hm1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hm2 with ⟨j, hj, he⟩ | ⟨j, hj, he⟩ <;>
      (have := base_injective he; omega)
  have hact : run HalfFieldOB5.copyN m (pullState (OB5.sig 511) s) =
      run (History5.allEncode base 102) [] (run HalfFieldOB5.copyN m raw) := by
    rw [henc]; exact (run_disjoint_commute (History5.allEncode base 102) HalfFieldOB5.copyN hdisj [] m raw).symm
  refine ⟨?_, ?_⟩
  · change (pullState (OB5.sig 511) (run HalfFieldOB5.copyN m s)).phase = (pullState (OB5.sig 511) s).phase
    rw [hpull, hact]
    exact (History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) _).trans (cph.trans hph)
  · change EncodedWordFrame5 A (B ^^^ A) origin (pullState (OB5.sig 511) (run HalfFieldOB5.copyN m s))
    rw [hpull, hact]
    have hpout := History5.allEncode_zero_phase base base_pool_nodup 102 (by decide) (run HalfFieldOB5.copyN m raw)
    exact ⟨run HalfFieldOB5.copyN m raw, hpout.symm, hpf, rfl⟩

/-- Clean-ancilla guarantee for `EncodedWordFrame` at the 4 `CatFn` scratch wires `{2409, 2410, 1026, 1541}`. -/
theorem encodedWordFrame_clean (wR wY : Nat) (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (s : State) (input : EncodedWordFrame wR wY origin s) :
    s.basis (base 2409) = false ∧ s.basis (base 2410) = false ∧
    s.basis (base 1026) = false ∧ s.basis (base 1541) = false := by
  obtain ⟨raw, _, hfr, henc⟩ := input
  have hbit (k : Nat) (hk : k = 2409 ∨ k = 2410 ∨ k = 1026 ∨ k = 1541) : s.basis (base k) = origin (base k) := by
    have hsig : OB5.sig 511 (base k) = base k := by
      rw [OB5.sig_base 511 k (by decide), if_neg (by omega)]
    have hp : (pullState (OB5.sig 511) s).basis (base k) = s.basis (base k) := by
      change s.basis (OB5.sig 511 (base k)) = s.basis (base k); rw [hsig]
    have hna : base k ∉ wires (History5.allEncode base 102) := by
      intro hm
      have h1 := History5.allEncode_history_support base 102 (by decide) hm
      simp only [List.mem_toFinset, List.mem_append, wireBlock, List.mem_map, List.mem_range'_1,
        base_injective.eq_iff] at h1
      rcases h1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hk with rfl | rfl | rfl | rfl <;> omega
    have hnr : base k ∉ (balancedSharedPorts base (base 2409)).r := by
      rw [balancedSharedPorts_r]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
      rintro ⟨i, hi, he⟩; rcases hk with rfl | rfl | rfl | rfl <;> omega
    have hny : base k ∉ (balancedSharedPorts base (base 2409)).y := by
      rw [balancedSharedPorts_y]; simp only [wireBlock, List.mem_map, List.mem_range'_1, base_injective.eq_iff]
      rintro ⟨i, hi, he⟩; rcases hk with rfl | rfl | rfl | rfl <;> omega
    rw [← hp, henc, run_preserves_outside _ [] raw _ hna]
    exact hfr.2.2 _ hnr hny
  have h1541 : origin (base 1541) = false :=
    OneBankCell5.clean_of_env base origin ctx.env ctx.parity (base 1541) (List.mem_map.mpr ⟨1541, by
      simp [OneBankCell5.workIds], rfl⟩)
  exact ⟨(hbit 2409 (Or.inl rfl)).trans ctx.hg0,
         (hbit 2410 (Or.inr (Or.inl rfl))).trans ctx.hs0,
         (hbit 1026 (Or.inr (Or.inr (Or.inl rfl)))).trans ctx.env.2.2,
         (hbit 1541 (Or.inr (Or.inr (Or.inr rfl)))).trans h1541⟩

private theorem replay_window_run_eq (A mid C : Program)
    (hfree : ∀ i : Fin 8, payload0 i ∉ wires mid) (s : State) (m : List Bool)
    (clean : FsClean (run A (m.take (measurementCount A)) s))
    (outClean : FsClean (run mid (((m.drop (measurementCount A)).take
      (measurementCount (fsClear ++ (renameProgram borrow mid ++ fsUnprefix)))).drop 6)
      (run A (m.take (measurementCount A)) s)))
    (workIn : (run A (m.take (measurementCount A)) s).basis (base 768) = false)
    (workOut : (run mid (((m.drop (measurementCount A)).take
      (measurementCount (fsClear ++ (renameProgram borrow mid ++ fsUnprefix)))).drop 6)
      (run A (m.take (measurementCount A)) s)).basis (base 768) = false)
    (member : Prefix1590Codec.codeOf (fsPull (run A (m.take (measurementCount A)) s)).basis ∈ Prefix1590Codec.canonicalCodes) :
    run ((A ++ (fsClear ++ (renameProgram borrow mid ++ fsUnprefix))) ++ C) m s =
      run C ((m.drop (measurementCount A)).drop (measurementCount (fsClear ++ (renameProgram borrow mid ++ fsUnprefix))))
        (run mid (((m.drop (measurementCount A)).take
          (measurementCount (fsClear ++ (renameProgram borrow mid ++ fsUnprefix)))).drop 6)
          (run A (m.take (measurementCount A)) s)) := by
  rw [List.append_assoc, run_append, run_append]
  rw [fs_window_run_eq mid hfree (run A (m.take (measurementCount A)) s)
    ((m.drop (measurementCount A)).take (measurementCount (fsClear ++ (renameProgram borrow mid ++ fsUnprefix))))
    clean outClean workIn workOut member]

private theorem groupsEndOdd_frame_parity (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool)
    (origin : BasisState) (ctx : OneBankReplay5.Context origin) (h24o : origin (base 2400) = true)
    (x : Nat) (hx0 : 0 < x) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp) (s : State) (m' : List Bool)
    (input : EncodedWordFrameParity5 (oddWord X) (oddWord Y) origin s) :
    let out :=
      if divide then
        if withEnd then Replay5.endPayload true origin (Replay5.groupsPayload true origin 1 nGroups (X, Y))
        else Replay5.groupsPayload true origin 1 nGroups (X, Y)
      else
        Replay5.groupsPayload false origin 1 nGroups
          (if withEnd then Replay5.endPayload false origin (X, Y) else (X, Y))
    (run (groupsEndOdd withEnd nGroups divide) m' s).phase = s.phase ∧
    EncodedWordFrameParity5 (oddWord out.1) (oddWord out.2) origin (run (groupsEndOdd withEnd nGroups divide) m' s) := by
  cases divide
  · cases withEnd
    · simp only [groupsEndOdd, Bool.false_eq_true, if_false, List.nil_append]
      exact groupsOdd_frame_parity false 1 nGroups (le_refl 1) (by omega) origin ctx h24o x hx0 hx trace X Y s m' input
    · simp only [groupsEndOdd, Bool.false_eq_true, if_false, if_true, run_append]
      have he := endPacketOdd_frame_parity false origin ctx h24o x hx0 hx trace X Y s
        (m'.take (measurementCount (endPacketOdd false))) input
      have hg := groupsOdd_frame_parity false 1 nGroups (le_refl 1) (by omega) origin ctx h24o x hx0 hx trace _ _ _
        (m'.drop (measurementCount (endPacketOdd false))) he.2
      exact ⟨hg.1.trans he.1, by simpa only [Prod.mk.eta] using hg.2⟩
  · cases withEnd
    · simp only [groupsEndOdd, Bool.false_eq_true, if_false, if_true, List.append_nil]
      exact groupsOdd_frame_parity true 1 nGroups (le_refl 1) (by omega) origin ctx h24o x hx0 hx trace X Y s m' input
    · simp only [groupsEndOdd, if_true, run_append]
      have hg := groupsOdd_frame_parity true 1 nGroups (le_refl 1) (by omega) origin ctx h24o x hx0 hx trace X Y s
        (m'.take (measurementCount (groupsOdd true 1 nGroups))) input
      have he := endPacketOdd_frame_parity true origin ctx h24o x hx0 hx trace _ _ _
        (m'.drop (measurementCount (groupsOdd true 1 nGroups))) hg.2
      exact ⟨he.1.trans hg.1, by simpa only [Prod.mk.eta] using he.2⟩

private theorem logicalReplayOdd_true (withEnd : Bool) (nGroups : Nat) :
    logicalReplayOdd withEnd nGroups true =
      (firstPacketOdd true ++ (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups true) ++ fsUnprefix))) ++
        fromParity0 := by
  rw [logicalReplayOdd]; exact if_pos (rfl : (true : Bool) = true)

private theorem logicalReplayOdd_false (withEnd : Bool) (nGroups : Nat) :
    logicalReplayOdd withEnd nGroups false =
      (toParity0 ++ (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups false) ++ fsUnprefix))) ++
        firstPacketOdd false := by
  rw [logicalReplayOdd]; exact if_neg (by decide)

private theorem pullState_phase (f : Wire → Wire) (st : State) : (pullState f st).phase = st.phase := rfl

private theorem replayOdd_lift (P Q : Program) (wR wY : Nat) (origin : BasisState) (m : List Bool) (s : State)
    (hpull : pullState (OB5.sig 511) (run P m s) = run Q m (pullState (OB5.sig 511) s))
    (hstep : (run Q m (pullState (OB5.sig 511) s)).phase = (pullState (OB5.sig 511) s).phase ∧
      EncodedWordFrame5 wR wY origin (run Q m (pullState (OB5.sig 511) s))) :
    (run P m s).phase = s.phase ∧ EncodedWordFrame wR wY origin (run P m s) := by
  refine ⟨?_, ?_⟩
  · rw [← pullState_phase (OB5.sig 511) (run P m s), ← pullState_phase (OB5.sig 511) s, hpull]
    exact hstep.1
  · unfold EncodedWordFrame; rw [hpull]; exact hstep.2

/-- Public semantic specification for `replayOdd withEnd nGroups divide` on `EncodedWordFrame`. -/
theorem replayOdd_frame (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool)
    (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (x : Nat) (hx0 : 0 < x) (hx : x < p) (h24o : origin (base 2400) = true)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (Y Z : Fp)
    (hpay :
      if divide then
        (if withEnd then
            Replay5.endPayload true origin (Replay5.groupsPayload true origin 1 nGroups (Replay5.firstPayload true origin (Y / 2, 0)))
         else
            Replay5.groupsPayload true origin 1 nGroups (Replay5.firstPayload true origin (Y / 2, 0))) = (Z / 2, Z / 2)
      else
        Replay5.firstPayload false origin
          (Replay5.groupsPayload false origin 1 nGroups
            (if withEnd then Replay5.endPayload false origin (Y / 2, Y / 2) else (Y / 2, Y / 2))) = (Z / 2, 0))
    (s : State) (m : List Bool)
    (input : if divide then EncodedWordFrame (oddWord (Y / 2)) 0 origin s
             else EncodedWordFrame (oddWord (Y / 2)) (oddWord (Y / 2)) origin s) :
    (run (replayOdd withEnd nGroups divide) m s).phase = s.phase ∧
    (if divide then EncodedWordFrame (oddWord (Z / 2)) (oddWord (Z / 2)) origin (run (replayOdd withEnd nGroups true) m s)
     else EncodedWordFrame (oddWord (Z / 2)) 0 origin (run (replayOdd withEnd nGroups false) m s)) := by
  have hge_free : ∀ i : Fin 8, payload0 i ∉ wires (groupsEndOdd withEnd nGroups divide) :=
    fun i hm => (groupsEndOdd_wires_ok withEnd nGroups hn divide _ hm).2.2 i rfl
  have hpull : pullState (OB5.sig 511) (run (replayOdd withEnd nGroups divide) m s) =
      run (logicalReplayOdd withEnd nGroups divide) m (pullState (OB5.sig 511) s) := by
    have h := OB5.run_rename 511 (by decide) (logicalReplayOdd withEnd nGroups divide) m (pullState (OB5.sig 511) s)
    rw [OB5.pull_invol 511 (by decide)] at h
    rw [replayOdd, h, OB5.pull_invol 511 (by decide)]
  cases divide
  · simp only [Bool.false_eq_true, if_false] at hpay input ⊢
    have hstepA : (run (logicalReplayOdd withEnd nGroups false) m (pullState (OB5.sig 511) s)).phase =
          (pullState (OB5.sig 511) s).phase ∧
        EncodedWordFrame5 (oddWord (Z / 2)) 0 origin
          (run (logicalReplayOdd withEnd nGroups false) m (pullState (OB5.sig 511) s)) := by
      let mA := m.take (measurementCount toParity0)
      have hpA := toParity0_frame _ _ origin ctx x hx0 hx trace (pullState (OB5.sig 511) s) mA input
      let mW := (m.drop (measurementCount toParity0)).take
        (measurementCount (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups false) ++ fsUnprefix)))
      let mL := (m.drop (measurementCount toParity0)).drop
        (measurementCount (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups false) ++ fsUnprefix)))
      have hge_run := groupsEndOdd_frame_parity withEnd nGroups hn false origin ctx h24o x hx0 hx trace
        (Y / 2) (Y / 2) _ (mW.drop 6) hpA.2
      simp only [Bool.false_eq_true, if_false] at hge_run
      have hholA := allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace _ hpA.2
      have hholB := allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace _ hge_run.2
      have hwin := replay_window_run_eq toParity0 (groupsEndOdd withEnd nGroups false) (firstPacketOdd false)
        hge_free (pullState (OB5.sig 511) s) m hholA.2.2.1 hholB.2.2.1 hholA.2.1 hholB.2.1 hholA.2.2.2
      rw [logicalReplayOdd_false, hwin]
      have hlast := firstPacketOdd_frame false origin ctx h24o x hx0 hx trace _ _
        ⟨fun hc => absurd hc (by decide), fun _ => by simpa only [Prod.mk.eta] using congrArg Prod.snd hpay⟩
        _ mL hge_run.2
      refine ⟨hlast.1.trans (hge_run.1.trans hpA.1), ?_⟩
      simpa only [Bool.false_eq_true, if_false, Prod.mk.eta, hpay] using hlast.2
    exact replayOdd_lift (replayOdd withEnd nGroups false) (logicalReplayOdd withEnd nGroups false)
      (oddWord (Z / 2)) 0 origin m s hpull hstepA
  · simp only [if_true] at hpay input ⊢
    have hstepA : (run (logicalReplayOdd withEnd nGroups true) m (pullState (OB5.sig 511) s)).phase =
          (pullState (OB5.sig 511) s).phase ∧
        EncodedWordFrame5 (oddWord (Z / 2)) (oddWord (Z / 2)) origin
          (run (logicalReplayOdd withEnd nGroups true) m (pullState (OB5.sig 511) s)) := by
      have hf1 := firstPacketOdd_frame true origin ctx h24o x hx0 hx trace (Y / 2) 0
        ⟨fun _ => rfl, fun hc => absurd hc (by decide)⟩ (pullState (OB5.sig 511) s)
        (m.take (measurementCount (firstPacketOdd true))) input
      simp only [if_true] at hf1
      have hge_raw := groupsEndOdd_frame_parity withEnd nGroups hn true origin ctx h24o x hx0 hx trace
        (Replay5.firstPayload true origin (Y / 2, 0)).1 (Replay5.firstPayload true origin (Y / 2, 0)).2 _
        (((m.drop (measurementCount (firstPacketOdd true))).take
          (measurementCount (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups true) ++ fsUnprefix)))).drop 6)
        hf1.2
      have hge_run :
          (run (groupsEndOdd withEnd nGroups true)
            (((m.drop (measurementCount (firstPacketOdd true))).take
              (measurementCount (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups true) ++ fsUnprefix)))).drop 6)
            (run (firstPacketOdd true) (m.take (measurementCount (firstPacketOdd true))) (pullState (OB5.sig 511) s))).phase =
            (run (firstPacketOdd true) (m.take (measurementCount (firstPacketOdd true))) (pullState (OB5.sig 511) s)).phase ∧
          EncodedWordFrameParity5 (oddWord (Z / 2)) (oddWord (Z / 2)) origin
            (run (groupsEndOdd withEnd nGroups true)
              (((m.drop (measurementCount (firstPacketOdd true))).take
                (measurementCount (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups true) ++ fsUnprefix)))).drop 6)
              (run (firstPacketOdd true) (m.take (measurementCount (firstPacketOdd true))) (pullState (OB5.sig 511) s))) := by
        simpa only [if_true, Prod.mk.eta, hpay] using hge_raw
      have hfp0 := fromParity0_frame (oddWord (Z / 2)) (oddWord (Z / 2)) origin ctx x hx0 hx trace _
        ((m.drop (measurementCount (firstPacketOdd true))).drop
          (measurementCount (fsClear ++ (renameProgram borrow (groupsEndOdd withEnd nGroups true) ++ fsUnprefix))))
        hge_run.2
      have hholA := allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace _ hf1.2
      have hholB := allEncodeParity0_holes_zero _ _ origin ctx x hx0 hx trace _ hge_run.2
      have hwin := replay_window_run_eq (firstPacketOdd true) (groupsEndOdd withEnd nGroups true) fromParity0
        hge_free (pullState (OB5.sig 511) s) m hholA.2.2.1 hholB.2.2.1 hholA.2.1 hholB.2.1 hholA.2.2.2
      rw [logicalReplayOdd_true, hwin]
      exact ⟨hfp0.1.trans (hge_run.1.trans hf1.1), hfp0.2⟩
    exact replayOdd_lift (replayOdd withEnd nGroups true) (logicalReplayOdd withEnd nGroups true)
      (oddWord (Z / 2)) (oddWord (Z / 2)) origin m s hpull hstepA

/-- Main unified semantic specification for `segmentOddCore withEnd nGroups divide`. -/
theorem segmentOddCore_spec (withEnd : Bool) (nGroups : Nat) (hn : nGroups ≤ 101) (divide : Bool)
    (origin : BasisState) (ctx : OneBankReplay5.Context origin)
    (x : Nat) (hx0 : 0 < x) (hx : x < p) (h24o : origin (base 2400) = true)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (Y Z : Fp)
    (hpay :
      if divide then
        (if withEnd then
            Replay5.endPayload true origin (Replay5.groupsPayload true origin 1 nGroups (Replay5.firstPayload true origin (Y / 2, 0)))
         else
            Replay5.groupsPayload true origin 1 nGroups (Replay5.firstPayload true origin (Y / 2, 0))) = (Z / 2, Z / 2)
      else
        Replay5.firstPayload false origin
          (Replay5.groupsPayload false origin 1 nGroups
            (if withEnd then Replay5.endPayload false origin (Y / 2, Y / 2) else (Y / 2, Y / 2))) = (Z / 2, 0))
    (s : State) (m : List Bool) (input : FieldFrameOB5.EncodedCanonicalFrame origin Y 0 s) :
    (run (segmentOddCore withEnd nGroups divide) m s).phase = s.phase ∧
    FieldFrameOB5.EncodedCanonicalFrame origin Z 0 (run (segmentOddCore withEnd nGroups divide) m s) := by
  have h2ne : (2 : Fp) ≠ 0 := two_ne_zero_fp
  have h2mul : 2 * (Z / 2) = Z := mul_div_cancel₀ Z h2ne
  cases divide
  · have hdef : segmentOddCore withEnd nGroups false =
        centerOddPlaced ++ (HalfFieldOB5.copyN ++ (replayOdd withEnd nGroups false ++ canonOddPlaced)) := rfl
    rw [hdef, run_append, run_append, run_append]
    let m1 := m.take (measurementCount centerOddPlaced)
    let m2 := (m.drop (measurementCount centerOddPlaced)).take (measurementCount HalfFieldOB5.copyN)
    let m3 := ((m.drop (measurementCount centerOddPlaced)).drop (measurementCount HalfFieldOB5.copyN)).take
      (measurementCount (replayOdd withEnd nGroups false))
    let m4 := ((m.drop (measurementCount centerOddPlaced)).drop (measurementCount HalfFieldOB5.copyN)).drop
      (measurementCount (replayOdd withEnd nGroups false))
    have h1 := centerOddPlaced_frame origin ctx Y s m1 input
    have h2 := copyN_word_frame origin ctx (oddWord (Y / 2)) 0 _ m2 h1.2
    rw [Nat.zero_xor] at h2
    have hrep := replayOdd_frame withEnd nGroups hn false origin ctx x hx0 hx h24o trace Y Z hpay _ m3 h2.2
    simp only [Bool.false_eq_true, if_false] at hrep
    have h4 := canonOddPlaced_frame origin ctx (Z / 2) _ m4 hrep.2
    rw [h2mul] at h4
    exact ⟨h4.1.trans (hrep.1.trans (h2.1.trans h1.1)), h4.2⟩
  · have hdef : segmentOddCore withEnd nGroups true =
        centerOddPlaced ++ (replayOdd withEnd nGroups true ++ (HalfFieldOB5.copyN ++ canonOddPlaced)) := rfl
    rw [hdef, run_append, run_append, run_append]
    let m1 := m.take (measurementCount centerOddPlaced)
    let m2 := (m.drop (measurementCount centerOddPlaced)).take (measurementCount (replayOdd withEnd nGroups true))
    let m3 := ((m.drop (measurementCount centerOddPlaced)).drop (measurementCount (replayOdd withEnd nGroups true))).take
      (measurementCount HalfFieldOB5.copyN)
    let m4 := ((m.drop (measurementCount centerOddPlaced)).drop (measurementCount (replayOdd withEnd nGroups true))).drop
      (measurementCount HalfFieldOB5.copyN)
    have h1 := centerOddPlaced_frame origin ctx Y s m1 input
    have hrep := replayOdd_frame withEnd nGroups hn true origin ctx x hx0 hx h24o trace Y Z hpay _ m2 h1.2
    simp only [if_true] at hrep
    have h3 := copyN_word_frame origin ctx (oddWord (Z / 2)) (oddWord (Z / 2)) _ m3 hrep.2
    rw [Nat.xor_self] at h3
    have h4 := canonOddPlaced_frame origin ctx (Z / 2) _ m4 h3.2
    rw [h2mul] at h4
    exact ⟨h4.1.trans (h3.1.trans (hrep.1.trans h1.1)), h4.2⟩

/-- Exact state equality between two segment programs sharing the same `EncodedCanonicalFrame` output. -/
theorem encodedCanonical_state_eq (origin : BasisState) (Z : Fp) (s₁ s₂ : State)
    (h1 : FieldFrameOB5.EncodedCanonicalFrame origin Z 0 s₁)
    (h2 : FieldFrameOB5.EncodedCanonicalFrame origin Z 0 s₂)
    (hph : s₁.phase = s₂.phase) : s₁ = s₂ := by
  have hp := History5.encoded_canonical_unique origin Z 0 (pullState (OB5.sig 511) s₁) (pullState (OB5.sig 511) s₂) h1 h2 hph
  have h1' := OB5.pull_invol 511 (by decide) s₁
  have h2' := OB5.pull_invol 511 (by decide) s₂
  rw [← h1', ← h2', hp]

end Semantics

end ShorECDLP.Entrant.OddSegment

end OddSegmentSection
