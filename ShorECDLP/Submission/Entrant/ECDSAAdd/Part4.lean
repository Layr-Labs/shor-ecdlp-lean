-- Vendored from ECDSAAdd (ecdsa.fail Lean challenge), Apache-2.0, Copyright 2026 Runzhou Tao, Anirudh and ECDSAAdd contributors; 139 source modules at c3f340a (listed in MODULES.txt), concatenated. Changes: module paths, expanded notation, private-name renames.
-- The ECDSAAdd.Submission.Entrant.Main section (from HalfConvert on) is the entrant Main.lean of ECDSAAdd e941df5 (submission bfb9475d: streamed-square branch-B accumulator split, second Karatsuba level in the square leaves, C,A,B branch order), with the same transformations, except that its KFull2 section (the nested-Karatsuba leaf squares) is the KFull2 section of ECDSAAdd f30fbab (submission 562d5843: balanced diagonal sharing in the leaf squares, 362 fewer Toffolis), and the derived square count literals are lowered by 362; it replaces the a2af67c (submission 41de28b3) section. The retained Karatsuba sum words of the square are cleaned by the known-output subtractor of ECDSAAdd submission b53aedf5 (namespace SumCleanup and KRegs.scl0, 675 fewer Toffolis, same measurements), and the DiagSq leaf rows use the TrimRow first-row carry trim of that tree's base (36 fewer Toffolis and measurements).
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part1
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part2
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part3

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectForwardProof.lean
import Mathlib.Tactic
import Mathlib.Tactic.ReduceModChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
noncomputable section

set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1024
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
attribute [local irreducible] run mappedAdd hAdd kAdd kTail lowCopy rotateRight forward

private theorem block_one (w : Nat → Wire) (a : Nat) :
    wireBlock w a 1=[w a] := by simp [wireBlock,List.range']

private theorem cons_value (h : Wire) (r : List Wire) (s : BasisState) :
    regValue (h::r) s=(s h).toNat+2*regValue r s := by
  cases hb : s h <;> simp [regValue,hb]

private theorem write_value (r : List Wire) (s : BasisState) (q : Wire) (v : Bool)
    (ha : q∉r) : regValue r (writeBit s q v)=regValue r s := by
  apply regValue_congr
  intro j hj
  simp [writeBit,show j≠q from fun e => ha (e ▸ hj)]

private theorem contained (w : Nat → Wire) (a n b m : Nat)
    (lo : b≤a) (hi : a+n≤b+m) : ∀q∈wireBlock w a n,q∈wireBlock w b m := by
  intro q hq
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hq
  exact List.mem_map.mpr ⟨i,by
    simp only [List.mem_range'_1] at hi' ⊢
    omega,rfl⟩

/-- A257 and Ext258 are preserved even though the physical A view is wider. -/
def mutable (w : Nat → Wire) : List Wire :=
  wireBlock w 0 257++wireBlock w 770 258++[w 1028]

private def Stable (w : Nat → Wire) (s t : State) : Prop :=
  t.phase=s.phase ∧ ∀q,q∉mutable w → t.basis q=s.basis q

private theorem stable_trans (w : Nat → Wire) (s t u : State)
    (a : Stable w s t) (b : Stable w t u) : Stable w s u :=
  ⟨b.1.trans a.1,fun q hq => (b.2 q hq).trans (a.2 q hq)⟩

private theorem stable_target (w : Nat → Wire) (s t : State) (r : List Wire)
    (hp : t.phase=s.phase) (hf : ∀q,q∉r → t.basis q=s.basis q)
    (hr : ∀q∈r,q∈mutable w) : Stable w s t :=
  ⟨hp,fun q hq => hf q (fun h => hq (hr q h))⟩

private theorem stable_write (w : Nat → Wire) (s : State) (q : Wire) (v : Bool)
    (hq : q∈mutable w) : Stable w s ⟨s.phase,writeBit s.basis q v⟩ := by
  refine ⟨rfl,?_⟩
  intro j hj
  simp [writeBit,show j≠q from fun e => hj (e ▸ hq)]

private theorem outside_index (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (i : Nat) (hi : i < 1798) (ha : 257 ≤ i) (hb : i < 770 ∨ 1028 ≤ i)
    (hs : i ≠ 1028) : w i∉mutable w := by
  simp only [mutable,List.mem_append,List.mem_singleton,not_or]
  exact ⟨⟨block_not_mem w hn i 0 257 hi (by omega) (by omega),
    block_not_mem w hn i 770 258 hi (by omega) hb⟩,
    index_ne w hn i 1028 hi (by omega) hs⟩

private theorem bank_clean (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (s t : State) (a n : Nat) (ha : 1540≤a) (hb : a+n≤1797)
    (hc : regValue (wireBlock w 1540 257) s.basis=0) (fr : Stable w s t) :
    ∀q∈wireBlock w a n,t.basis q=false := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  rw [fr.2 _ (outside_index w hn i (by omega) (by omega) (by omega) (by omega))]
  exact (regValue_zero _ _).mp hc _ (List.mem_map.mpr
    ⟨i,by simp only [List.mem_range'_1]; omega,rfl⟩)

private theorem keep_value (r target : List Wire) (s t : BasisState)
    (hf : ∀q,q∉target → t q=s q) (sep : List.Disjoint r target) :
    regValue r t=regValue r s :=
  regValue_congr r t s (fun q hq => hf q (List.disjoint_left.mp sep hq))

private theorem clear_value (h : Wire) (r : List Wire) (s : BasisState)
    (ha : h∉r) (X : Nat) (hv : regValue (h::r) s=X) :
    regValue (h::r) (writeBit s h false)=2*(X/2) := by
  rw [cons_value,show (writeBit s h false) h=false by simp [writeBit],
    Bool.toNat_false,write_value r s h false ha]
  rw [cons_value] at hv
  cases hb : s h <;> simp only [hb,Bool.toNat_false,Bool.toNat_true] at hv <;> omega

/-- Copy prepares the complete H word from a canonical x, with full frame. -/
theorem lowCopy_prepares (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x : Nat) (hx : x<2^256) (s : State) (m : List Bool)
    (ha : regValue (wireBlock w 1 256) s.basis=0)
    (hb : regValue (wireBlock w 770 258) s.basis=x) :
    (run (lowCopy w) m s).phase=s.phase ∧
    (∀q,q∉wireBlock w 1 255 → (run (lowCopy w) m s).basis q=s.basis q) ∧
    regValue (wireBlock w 1 256) (run (lowCopy w) m s).basis=x/2 := by
  have raw := copyRegister_correct none (wireBlock w 771 255) (wireBlock w 1 255)
    (by simp [wireBlock_length]) (copy_inputs_nd w hn) (by simp) s m
  have c : (run (lowCopy w) m s).phase=s.phase ∧
      (∀q,q∉wireBlock w 1 255 → (run (lowCopy w) m s).basis q=s.basis q) ∧
      regValue (wireBlock w 1 255) (run (lowCopy w) m s).basis=
        regValue (wireBlock w 1 255) s.basis ^^^ regValue (wireBlock w 771 255) s.basis := by
    simpa only [lowCopy,copyValue] using raw
  generalize hz : run (lowCopy w) m s=z at c ⊢
  have clean := (regValue_zero _ _).mp ha
  have dst : regValue (wireBlock w 1 255) s.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    exact clean q (block_subset w 1 255 256 (by omega) q hq)
  have splitB := wireBlock_append w 770 256 2
  have val := hb
  rw [←splitB,regValue_append,wireBlock_length] at val
  have bound := regValue_lt (wireBlock w 770 256) s.basis
  rw [wireBlock_length] at bound
  have low : regValue (wireBlock w 770 256) s.basis=x := by omega
  have splitLow : w 770::wireBlock w 771 255=wireBlock w 770 256 := by
    simpa [block_one] using wireBlock_append w 770 1 255
  have bits : (if s.basis (w 770) then 1 else 0)+
      2*regValue (wireBlock w 771 255) s.basis=x := by
    rw [←splitLow] at low
    exact low
  have src : regValue (wireBlock w 771 255) s.basis=x/2 := by
    cases e : s.basis (w 770) <;> simp [e] at bits <;> omega
  have guard : s.basis (w 256)=false := clean _ (List.mem_map.mpr
    ⟨256,by simp [List.mem_range'_1],rfl⟩)
  have guardOut : z.basis (w 256)=false :=
    (c.2.1 _ (block_not_mem w hn 256 1 255 (by omega) (by omega) (by omega))).trans guard
  refine ⟨c.1,c.2.1,?_⟩
  have splitH := wireBlock_append w 1 255 1
  rw [←splitH,regValue_append]
  have value : regValue (wireBlock w 1 255) z.basis=x/2 := by
    simpa only [dst,src,Nat.zero_xor] using c.2.2
  have high : regValue (wireBlock w 256 1) z.basis=0 := by
    simp only [block_one,regValue,List.foldr_cons,List.foldr_nil,guardOut,
      Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero]
  rw [value,high,Nat.mul_zero,Nat.add_zero]
/-- Complete emitted forward state on the original canonical seed domain.
The Nat expressions are the physical word encodings of the direct first tick. -/
theorem forward_spec (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x : Nat) (hx : x<p) (s : State) (m : List Bool)
    (hin : LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) 0 x s.basis) :
    let e := s.basis (w 770)
    let z := run (forward w) m s
    z.phase=s.phase ∧
    regValue (wireBlock w 0 258) z.basis=
      2*(x/2+(if e then hConstant else 0))+(!e).toNat ∧
    regValue (wireBlock w 770 258) z.basis=
      (x/2+kConstant false e)%2^258 ∧
    z.basis (w 0)=!e ∧ z.basis (w 1028)=e ∧
    (∀q,q∉mutable w → z.basis q=s.basis q) := by
  let e := s.basis (w 770)
  generalize ha : run [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)] m s=a
  generalize hb : run (lowCopy w) m a=b
  generalize hcr : run (hAdd w false) m b=c
  generalize hd : run [.CX (w 1028) (w 770)] (m.drop 252) c=d
  generalize ht : run (rotateRight (wireBlock w 770 258)) (m.drop 252) d=t
  generalize hu : run (kAdd w false) (m.drop 252) t=u
  have full : run (forward w) m s=u := by
    simp only [forward,List.append_assoc]
    rw [run_append,run_take,
      show measurementCount [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)]=0 from rfl,
      List.drop_zero,ha]
    rw [run_append,run_take,(lowCopy_counts w).2,List.drop_zero,hb]
    rw [run_append,run_take,(hAdd_counts w false).2,hcr]
    rw [run_append,run_take,
      show measurementCount [.CX (w 1028) (w 770)]=0 from rfl,List.drop_zero,hd]
    rw [run_append,run_take,(rotate_counts (wireBlock w 770 258)).2.1,List.drop_zero,ht,hu]
  have cleanA := (regValue_zero _ _).mp hin.a
  have mem0 : w 0∈wireBlock w 0 258 := List.mem_map.mpr
    ⟨0,by simp [List.mem_range'_1],rfl⟩
  have fr := front_spec w s m (index_ne w hn 0 1028 (by omega) (by omega) (by omega))
    (cleanA _ mem0) hin.one
  rw [ha] at fr
  have ah : regValue (wireBlock w 1 256) a.basis=0 := by
    rw [fr,write_value _ _ (w 0) _ (block_not_mem w hn 0 1 256 (by omega) (by omega) (by omega)),
      write_value _ _ (w 1028) _ (block_not_mem w hn 1028 1 256 (by omega) (by omega) (by omega))]
    exact (regValue_zero _ _).mpr (fun q hq => cleanA q (contained w 1 256 0 258 (by omega) (by omega) q hq))
  have ab : regValue (wireBlock w 770 258) a.basis=x := by
    rw [fr,write_value _ _ (w 0) _ (block_not_mem w hn 0 770 258 (by omega) (by omega) (by omega)),
      write_value _ _ (w 1028) _ (block_not_mem w hn 1028 770 258 (by omega) (by omega) (by omega))]
    exact hin.b
  have ag : a.basis (w 0)=!e := by rw [fr]; simp [e,writeBit]
  have ase : a.basis (w 1028)=e := by
    rw [fr]; simp [e,writeBit,index_ne w hn 1028 0 (by omega) (by omega) (by omega)]
  have ae : a.basis (w 770)=e := by
    rw [fr]; simp [e,writeBit,index_ne w hn 770 0 (by omega) (by omega) (by omega),
      index_ne w hn 770 1028 (by omega) (by omega) (by omega)]
  have fa : Stable w s a := by
    rw [fr]
    apply stable_trans w s ⟨s.phase,writeBit s.basis (w 1028) e⟩
    · exact stable_write w s _ _ (by simp [mutable])
    · exact stable_write w _ _ _ (by
        simp only [mutable,List.mem_append,List.mem_singleton]
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨0,by simp [List.mem_range'_1],rfl⟩)))
  have xb : x<2^256 := lt_trans hx (by norm_num [p])
  have cp := lowCopy_prepares w hn x xb a m ah ab
  rw [hb] at cp
  have fb : Stable w s b := stable_trans w s a b fa (stable_target w a b _
    cp.1 cp.2.1 (fun q hq => by
      simp only [mutable,List.mem_append,List.mem_singleton]
      exact Or.inl (Or.inl (contained w 1 255 0 257 (by omega) (by omega) q hq))))
  have bs : b.basis (w 1028)=e := (cp.2.1 _ (block_not_mem w hn 1028 1 255 (by omega) (by omega) (by omega))).trans ase
  have bg : b.basis (w 0)=!e := (cp.2.1 _ (block_not_mem w hn 0 1 255 (by omega) (by omega) (by omega))).trans ag
  have be : b.basis (w 770)=e := (cp.2.1 _ (block_not_mem w hn 770 1 255 (by omega) (by omega) (by omega))).trans ae
  have bb : regValue (wireBlock w 770 258) b.basis=x :=
    (keep_value _ _ _ _ cp.2.1 (block_disjoint w hn 770 258 1 255 (by omega) (by omega) (by omega))).trans ab
  have fit : regValue (wireBlock w 1 256) b.basis+(if b.basis (w 1028) then hConstant else 0)<2^256 := by
    rw [cp.2.2,bs]
    have pp : p<2^256 := by norm_num [p]
    have hh : 2*hConstant=p+1 := by norm_num [hConstant,p]
    cases he : e <;> simp [he] <;> omega
  have hc := hAdd_word w b m (h_inputs_nd w hn) (h_sources_fresh w hn false)
    (bank_clean w hn s b 1540 252 (by omega) (by omega) hin.carry fb)
    ((fb.2 _ (outside_index w hn 1797 (by omega) (by omega) (by omega) (by omega))).trans hin.cin)
    (List.disjoint_left.mp (block_disjoint w hn 1 3 4 253 (by omega) (by omega) (by omega))) fit
  rw [hcr] at hc
  have fc : Stable w s c := stable_trans w s b c fb (stable_target w b c _
    hc.1 hc.2.1 (fun q hq => by
      simp only [mutable,List.mem_append,List.mem_singleton]
      exact Or.inl (Or.inl (contained w 4 253 0 257 (by omega) (by omega) q hq))))
  have ch : regValue (wireBlock w 1 256) c.basis=x/2+(if e then hConstant else 0) := by rw [hc.2.2,cp.2.2,bs]
  have cs : c.basis (w 1028)=e := (hc.2.1 _ (block_not_mem w hn 1028 4 253 (by omega) (by omega) (by omega))).trans bs
  have cg : c.basis (w 0)=!e := (hc.2.1 _ (block_not_mem w hn 0 4 253 (by omega) (by omega) (by omega))).trans bg
  have ce : c.basis (w 770)=e := (hc.2.1 _ (block_not_mem w hn 770 4 253 (by omega) (by omega) (by omega))).trans be
  have cb : regValue (wireBlock w 770 258) c.basis=x :=
    (keep_value _ _ _ _ hc.2.1 (block_disjoint w hn 770 258 4 253 (by omega) (by omega) (by omega))).trans bb
  have cl := clear_spec w c (m.drop 252) (ce.trans cs.symm)
  rw [hd] at cl
  have fd : Stable w s d := stable_trans w s c d fc (by
    rw [cl]
    exact stable_write w c _ _ (by
      simp only [mutable,List.mem_append,List.mem_singleton]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨770,by simp [List.mem_range'_1],rfl⟩))))
  have headB : w 770::wireBlock w 771 257=wireBlock w 770 258 := by
    simpa [block_one] using wireBlock_append w 770 1 257
  have awayB : w 770∉wireBlock w 771 257 := block_not_mem w hn 770 771 257 (by omega) (by omega) (by omega)
  have db : regValue (wireBlock w 770 258) d.basis=2*(x/2) := by
    rw [cl,←headB]
    exact clear_value _ _ _ awayB x (by rw [headB]; exact cb)
  have rr := rotateRight_spec (wireBlock w 770 258) (block_nodup w hn 770 258 (by omega))
    (2*(x/2)) (by omega) d (m.drop 252) db
  have rf := rotate_frame (wireBlock w 770 258) d (m.drop 252)
  rw [ht] at rr rf
  have ft : Stable w s t := stable_trans w s d t fd (stable_target w d t _ rf.1 rf.2.1 (by
    intro q hq; simp [mutable,hq]))
  have tb : regValue (wireBlock w 770 258) t.basis=x/2 := by simpa using rr.2
  have ts : t.basis (w 1028)=e := by
    rw [rf.2.1 _ (block_not_mem w hn 1028 770 258 (by omega) (by omega) (by omega)),cl]
    simpa [writeBit,index_ne w hn 1028 770 (by omega) (by omega) (by omega)] using cs
  have tg : t.basis (w 0)=!e := by
    rw [rf.2.1 _ (block_not_mem w hn 0 770 258 (by omega) (by omega) (by omega)),cl]
    simpa [writeBit,index_ne w hn 0 770 (by omega) (by omega) (by omega)] using cg
  have kh := kAdd_word w t (m.drop 252) (k_inputs_nd w hn) (k_sources_fresh w hn false)
    (bank_clean w hn s t 1540 256 (by omega) (by omega) hin.carry ft)
  rw [hu] at kh
  have fu : Stable w s u := stable_trans w s t u ft (stable_target w t u _ kh.1 kh.2.1 (by
    intro q hq; simp [mutable,hq]))
  have uh : regValue (wireBlock w 1 256) u.basis=x/2+(if e then hConstant else 0) := by
    rw [keep_value _ _ _ _ kh.2.1 (block_disjoint w hn 1 256 770 258 (by omega) (by omega) (by omega)),
      keep_value _ _ _ _ rf.2.1 (block_disjoint w hn 1 256 770 258 (by omega) (by omega) (by omega)),cl,
      write_value _ _ (w 770) _ (block_not_mem w hn 770 1 256 (by omega) (by omega) (by omega))]
    exact ch
  have ug : u.basis (w 0)=!e := (kh.2.1 _ (block_not_mem w hn 0 770 258 (by omega) (by omega) (by omega))).trans tg
  have us : u.basis (w 1028)=e := (kh.2.1 _ (block_not_mem w hn 1028 770 258 (by omega) (by omega) (by omega))).trans ts
  have guard : u.basis (w 257)=false := (fu.2 _ (outside_index w hn 257 (by omega) (by omega) (by omega) (by omega))).trans
    (cleanA _ (List.mem_map.mpr ⟨257,by simp [List.mem_range'_1],rfl⟩))
  have ua : regValue (wireBlock w 0 258) u.basis=2*(x/2+(if e then hConstant else 0))+(!e).toNat := by
    rw [←wireBlock_append w 0 257 1,regValue_append,block_one]
    have headA : w 0::wireBlock w 1 256=wireBlock w 0 257 := by
      simpa [block_one] using wireBlock_append w 0 1 256
    rw [←headA,cons_value,ug,uh]
    simp [regValue,guard,wireBlock_length,Nat.add_comm]
  rw [full]
  exact ⟨fu.1,ua,by simpa [tb,ts] using kh.2.2,ug,us,fu.2⟩

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstPrefixMath.lean
noncomputable section

set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstPrefixMath
open SkywalkRails Secp256k1

/-- Mathematical input parity, matching the low bit of the canonical x word. -/
def oddBit (x : Int) : Bool := decide (x%2≠0)
def hValue (prime x : Int) : Int := x/2+(if oddBit x then (prime+1)/2 else 0)
def kValue (prime x : Int) : Int := if oddBit x then (x-prime)/2 else prime+x/2

def directTick (prime x : Int) : SkywalkRails.Tick :=
  ⟨hValue prime x,kValue prime x,!(oddBit x),oddBit x⟩

/-- This is the incumbent seeded state, not the rejected alternative(2x,p). -/
def initp (x : Nat) : SkywalkRails.State :=
  SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)

private theorem split_half (prime x : Int) (hp : prime%2=1) (hx : x%2≠0) :
    (x+prime)/2=x/2+(prime+1)/2 := by omega

/-- Exact original first signed tick: strict x<prime fixes the odd sign record. -/
theorem direct_step (prime x : Int) (hp : 0<prime) (hpo : prime%2=1)
    (hx0 : 0≤x) (hx : x<prime) :
    SkywalkRails.step (SkywalkRails.encode false false x prime)=directTick prime x := by
  by_cases he : x%2=0
  · rw [SkywalkRails.step_encode_even false false x prime hx0 hp hpo he]
    simp [directTick,hValue,kValue,oddBit,he,SkywalkRails.signed,add_comm]
  · rw [SkywalkRails.step_encode_odd false false x prime hx0 hp hpo he]
    have half := split_half prime x hpo he
    simp [directTick,hValue,kValue,oddBit,he,hx,half]

/-- Canonical H and signed K ranges are stated on the whole original domain. -/
theorem direct_bounds (prime x : Int) (hp : 0<prime) (hpo : prime%2=1)
    (hx0 : 0≤x) (hx : x<prime) :
    0≤hValue prime x ∧ hValue prime x<prime ∧
    -prime<kValue prime x ∧ kValue prime x<2*prime := by
  by_cases he : x%2=0
  · simp only [hValue,kValue,oddBit,he,ne_self_iff_false,decide_false,
      Bool.false_eq_true,if_false,add_zero]
    omega
  · have half := split_half prime x hpo he
    simp only [hValue,kValue,oddBit,he,not_false_eq_true,decide_true,if_true]
    omega




private theorem prime_positive : 0<(ECDSAAdd.p : Int) := by norm_num [ECDSAAdd.p]
private theorem prime_odd : (ECDSAAdd.p : Int)%2=1 := by norm_num [ECDSAAdd.p]
private theorem prime_word_bound : (ECDSAAdd.p : Int)<(2^256 : Int) := by norm_num [ECDSAAdd.p]

/-- Closed equality against the actual incumbent secp seed/first tick. -/
theorem secp_first_step (x : Nat) (hx : x<ECDSAAdd.p) :
    SkywalkRails.step (initp x)=directTick (ECDSAAdd.p : Int) (x : Int) := by
  unfold initp
  exact direct_step _ _ prime_positive prime_odd (by omega) (by exact_mod_cast hx)

/-- H fits the n=256 output slice. K fits the native n+2 signed register;
all guard-bit/value claims still require the actual circuit frame theorem. -/
theorem secp_word_bounds (x : Nat) (hx : x<ECDSAAdd.p) :
    0≤hValue (ECDSAAdd.p : Int) (x : Int) ∧
      hValue (ECDSAAdd.p : Int) (x : Int)<(2^256 : Int) ∧
      -(2^257 : Int)<kValue (ECDSAAdd.p : Int) (x : Int) ∧
      kValue (ECDSAAdd.p : Int) (x : Int)<(2^257 : Int) := by
  have b := direct_bounds (ECDSAAdd.p : Int) (x : Int) prime_positive prime_odd
    (by omega) (by exact_mod_cast hx)
  have p := prime_word_bound
  constructor
  · exact b.1
  constructor
  · omega
  constructor <;> omega


end ECDSAAdd.Arithmetic.NativeFirstPrefixMath
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectNativeBridge.lean
noncomputable section

set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
open NativeFirstPrefixMath
attribute [local irreducible] run forward

private theorem block_one_NativeFirstDirectNativeBridge (w : Nat → Wire) (a : Nat) :
    wireBlock w a 1=[w a] := by simp [wireBlock,List.range']
private theorem cons_value_NativeFirstDirectNativeBridge (h : Wire) (r : List Wire) (s : BasisState) :
    regValue (h::r) s=(s h).toNat+2*regValue r s := by
  cases hb : s h <;> simp [regValue,hb]

/-- Actual source parity follows from the original word equality. -/
theorem source_parity (w : Nat → Wire) (s : BasisState) (x : Nat)
    (hb : regValue (wireBlock w 770 258) s=x) :
    s (w 770)=oddBit (x : Int) := by
  have split : w 770::wireBlock w 771 257=wireBlock w 770 258 := by
    simpa [block_one_NativeFirstDirectNativeBridge] using wireBlock_append w 770 1 257
  rw [←split,cons_value_NativeFirstDirectNativeBridge] at hb
  cases he : s (w 770)
  · have hi : (x : Int)%2=0 := by simp only [he,Bool.toNat_false] at hb; omega
    simp [he,oddBit,hi]
  · have hi : (x : Int)%2≠0 := by simp only [he,Bool.toNat_true] at hb; omega
    simp [he,oddBit,hi]

/-- The positive magnitude is represented by the actual unsigned H word. -/
theorem h_nat_value (x : Nat) :
    hValue (p : Int) (x : Int)=
      ((x/2+(if oddBit (x : Int) then hConstant else 0) : Nat) : Int) := by
  cases he : oddBit (x : Int) <;>
    simp [hValue,hConstant,he,Int.natCast_ediv]

private theorem decode_positive (n V : Nat) (hv : V<2^(n-1)) (hm : V<2^n) :
    signedDecode n (V%2^n)=(V : Int) := by
  rw [Nat.mod_eq_of_lt hm,signedDecode,if_pos hv]
private theorem decode_negative (n U Q : Nat) (hq : Q≤2^n)
    (hlo : 2^(n-1)≤U+(2^n-Q)) (hhi : U+(2^n-Q)<2^n) :
    signedDecode n ((U+(2^n-Q))%2^n)=(U : Int)-(Q : Int) := by
  rw [Nat.mod_eq_of_lt hhi,signedDecode,if_neg (by omega)]
  have sum : ((2^n-Q : Nat) : Int)+(Q : Int)=((2^n : Nat) : Int) := by
    exact_mod_cast Nat.sub_add_cancel hq
  rw [Nat.cast_add]
  omega
private theorem odd_difference (X P Q : Nat) (hp : 2*Q+1=P)
    (ho : (X : Int)%2≠0) :
    ((X/2 : Nat) : Int)-(Q : Int)=((X : Int)-(P : Int))/2 := by
  have hi : 2*(Q : Int)+1=(P : Int) := by exact_mod_cast hp
  simp only [Int.natCast_ediv,Nat.cast_ofNat]
  omega

/-- Arithmetic is checked on abstract scalars before specializing the modulus. -/
theorem k_decode_value (x : Nat) (hx : x<p) :
    signedDecode 258 ((x/2+kConstant false (oddBit (x : Int)))%2^258)=
      kValue (p : Int) (x : Int) := by
  have pp : p<2^256 := by norm_num [p]
  have qp : 2*((p-1)/2)+1=p := by norm_num [p]
  by_cases he : (x : Int)%2=0
  · have flag : oddBit (x : Int)=false := by simp [oddBit,he]
    have kc : kConstant false false=p := rfl
    have kv : kValue (p : Int) (x : Int)=(p : Int)+(x : Int)/2 := by simp [kValue,flag]
    rw [flag,kc,decode_positive 258 (x/2+p) (by omega) (by omega),kv]
    simp only [Nat.cast_add,Int.natCast_ediv,Nat.cast_ofNat]
    omega
  · have flag : oddBit (x : Int)=true := by simp [oddBit,he]
    have kc : kConstant false true=2^258-(p-1)/2 := rfl
    have kv : kValue (p : Int) (x : Int)=((x : Int)-(p : Int))/2 := by simp [kValue,flag]
    rw [flag,kc,decode_negative 258 (x/2) ((p-1)/2) (by omega) (by omega) (by omega),kv]
    exact odd_difference x p ((p-1)/2) qp he

private theorem first_layout (w : Nat → Wire) :
    compactSkywalkTickLayout w 0=skywalkPoolTick w 0 := by rfl
private theorem first_pre : compactSkywalkTickPreWidth 0=258 := by rfl
private theorem first_post : compactSkywalkTickPostWidth 0=258 := by rfl

private theorem first_a_retained (w : Nat → Wire) :
    (compactSkywalkTickARelease w 0).retained=wireBlock w 1 258 := by
  unfold compactSkywalkTickARelease
  rw [first_post,compactSkywalkTick_half w 0 (by omega),first_pre]
  rw [compactSkywalkSignWord_retained _ 258 (by omega) (by simp [wireBlock_length])]
  simpa only [wireBlock_length] using List.take_length (l := wireBlock w 1 258)
private theorem first_b_retained (w : Nat → Wire) :
    (compactSkywalkTickBRelease w 0).retained=wireBlock w 770 258 := by
  unfold compactSkywalkTickBRelease
  rw [first_post,compactSkywalkTick_b w 0 (by omega),first_pre]
  rw [compactSkywalkSignWord_retained _ 258 (by omega) (by simp [wireBlock_length])]
  simpa only [wireBlock_length] using List.take_length (l := wireBlock w 770 258)
private theorem clean_full (r : List Wire) (s : BasisState) :
    (compactSkywalkSignWord r r.length).Clean s := by
  simp [compactSkywalkSignWord,CompactSkywalkSignReleaseLayout.Clean]
private theorem first_clean (w : Nat → Wire) (s : BasisState) :
    (compactSkywalkTickARelease w 0).Clean s ∧
      (compactSkywalkTickBRelease w 0).Clean s := by
  have a := clean_full (wireBlock w 1 258) s
  have b := clean_full (wireBlock w 770 258) s
  simp only [wireBlock_length] at a b
  unfold compactSkywalkTickARelease compactSkywalkTickBRelease
  rw [compactSkywalkTick_half w 0 (by omega),compactSkywalkTick_b w 0 (by omega),first_pre,first_post]
  exact ⟨a,b⟩

private theorem output_zero (w : Nat → Wire) (u : BasisState) (A B : Int)
    (t : SkywalkRails.Tick) (step : SkywalkRails.step ⟨A,B,false⟩=t)
    (ha : signedRegValue (wireBlock w 1 258) u=t.h)
    (hb : signedRegValue (wireBlock w 770 258) u=t.k)
    (hg : u (w 0)=t.g) (hs : u (w 1028)=t.s)
    (previous : u (w 1797)=false) (carry : regValue (wireBlock w 1540 257) u=0) :
    CompactSkywalkTickOutput w 0 A B false u := by
  simp only [CompactSkywalkTickOutput,first_a_retained,first_b_retained,first_layout,step,
    skywalkPoolTick,skywalkPoolPreviousId,if_pos rfl]
  exact ⟨ha,hb,hg,hs,previous,carry,(first_clean w u).1,(first_clean w u).2⟩

/-- Semantic transport is proved for abstract input/output states. -/
private theorem transport_native (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x : Nat) (hx : x<p) (s z : State)
    (hin : LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) 0 x s.basis)
    (ext : s.basis (w 258)=false)
    (out : z.phase=s.phase ∧
      regValue (wireBlock w 0 258) z.basis=
        2*(x/2+(if s.basis (w 770) then hConstant else 0))+(!(s.basis (w 770))).toNat ∧
      regValue (wireBlock w 770 258) z.basis=(x/2+kConstant false (s.basis (w 770)))%2^258 ∧
      z.basis (w 0)=!(s.basis (w 770)) ∧ z.basis (w 1028)=s.basis (w 770) ∧
      (∀q,q∉mutable w → z.basis q=s.basis q)) :
    z.phase=s.phase ∧ CompactSkywalkTickOutput w 0 ((x : Int)+(p : Int))
      (x : Int) false z.basis := by
  have parity := source_parity w s.basis x hin.b
  rw [parity] at out
  let H := x/2+(if oddBit (x : Int) then hConstant else 0)
  have hp : (H : Int)=hValue (p : Int) (x : Int) := (h_nat_value x).symm
  have bound := secp_word_bounds x hx
  have hbound : H<2^256 := by omega
  have bvalue : signedRegValue (wireBlock w 770 258) z.basis=kValue (p : Int) (x : Int) := by
    rw [signedRegValue,wireBlock_length,out.2.2.1]
    exact k_decode_value x hx
  have split : w 0::wireBlock w 1 257=wireBlock w 0 258 := by
    simpa [block_one_NativeFirstDirectNativeBridge] using wireBlock_append w 0 1 257
  have packed := out.2.1
  rw [←split,cons_value_NativeFirstDirectNativeBridge,out.2.2.2.1] at packed
  have half : regValue (wireBlock w 1 257) z.basis=H := by omega
  have outside (i : Nat) (hi : i<1798) (ha : 257 ≤ i)
      (hb : i < 770 ∨ 1028 ≤ i) (hs : i ≠ 1028) : w i∉mutable w := by
    simp only [mutable,List.mem_append,List.mem_singleton,not_or]
    exact ⟨⟨block_not_mem w hn i 0 257 hi (by omega) (by omega),
      block_not_mem w hn i 770 258 hi (by omega) hb⟩,
      index_ne w hn i 1028 hi (by omega) hs⟩
  have ze : z.basis (w 258)=false :=
    (out.2.2.2.2.2 _ (outside 258 (by omega) (by omega) (by omega) (by omega))).trans ext
  have rawH : regValue (wireBlock w 1 258) z.basis=H := by
    rw [←wireBlock_append w 1 257 1,regValue_append,half,block_one_NativeFirstDirectNativeBridge]
    simp [regValue,ze]
  have avalue : signedRegValue (wireBlock w 1 258) z.basis=hValue (p : Int) (x : Int) := by
    rw [signedRegValue,wireBlock_length,rawH,signedDecode,if_pos (by omega)]
    exact hp
  have previous : z.basis (w 1797)=false :=
    (out.2.2.2.2.2 _ (outside 1797 (by omega) (by omega) (by omega) (by omega))).trans hin.cin
  have carry : regValue (wireBlock w 1540 257) z.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hi
    rw [out.2.2.2.2.2 _ (outside i (by omega) (by omega) (by omega) (by omega))]
    exact (regValue_zero _ _).mp hin.carry _ (List.mem_map.mpr ⟨i,by simp only [List.mem_range'_1]; omega,rfl⟩)
  have step : SkywalkRails.step ⟨(x : Int)+(p : Int),(x : Int),false⟩=
      directTick (p : Int) (x : Int) := by
    simpa [initp,SkywalkRails.encode,SkywalkRails.signed] using secp_first_step x hx
  exact ⟨out.1,output_zero w z.basis _ _ (directTick (p : Int) (x : Int)) step
    avalue bvalue out.2.2.2.1 out.2.2.2.2.1 previous carry⟩

/-- The existing caller's clean Ext condition is used only at this seam. -/
theorem forward_native_output (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x : Nat) (hx : x<p) (s : State) (m : List Bool)
    (hin : LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) 0 x s.basis)
    (ext : s.basis (w 258)=false) :
    (run (forward w) m s).phase=s.phase ∧
    CompactSkywalkTickOutput w 0 ((x : Int)+(p : Int)) (x : Int) false
      (run (forward w) m s).basis :=
  transport_native w hn x hx s (run (forward w) m s) hin ext (forward_spec w hn x hx s m hin)

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectTickUnique.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect

/-- Signed interpretation is injective on physical words of a fixed width. -/
theorem signed_word_unique (r : List Wire) (a b : BasisState)
    (h : signedRegValue r a=signedRegValue r b) :
    ∀q∈r,a q=b q := by
  have ha := regValue_lt r a
  have hb := regValue_lt r b
  have hm := congrArg (fun v : Int => v%((2^r.length : Nat) : Int)) h
  unfold signedRegValue at hm
  dsimp only at hm
  rw [signedDecode_emod,signedDecode_emod,←Int.natCast_emod,←Int.natCast_emod,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hm
  have hv : regValue r a=regValue r b := by exact_mod_cast hm
  exact (regValue_eq_iff r a b).mp hv

/-- Complete state uniqueness at an unshrunk integer tick boundary. Every
carry, retained transcript flag, and spectator participates in the frame. -/
theorem native_output_state_unique (L : SkywalkIntegerLayout) (s t : State)
    (phase : s.phase=t.phase)
    (half : signedRegValue L.half s.basis=signedRegValue L.half t.basis)
    (target : signedRegValue L.b s.basis=signedRegValue L.b t.basis)
    (orientation : s.basis L.a0=t.basis L.a0)
    (history : s.basis L.history=t.basis L.history)
    (previous : s.basis L.previous=t.basis L.previous)
    (carry : regValue L.carry s.basis=regValue L.carry t.basis)
    (outside : ∀q,q∉L.wires → s.basis q=t.basis q) : s=t := by
  apply congrArg₂ State.mk phase
  have hh := signed_word_unique L.half s.basis t.basis half
  have hb := signed_word_unique L.b s.basis t.basis target
  have hc := (regValue_eq_iff L.carry s.basis t.basis).mp carry
  funext q
  by_cases hq : q∈L.wires
  · simp only [SkywalkIntegerLayout.wires,List.mem_cons,List.mem_append] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|((hq|hq)|hq)
    · exact previous
    · exact history
    · exact hh L.ext (by simp [SkywalkIntegerLayout.half])
    · exact orientation
    · exact hb L.b0 (by simp [SkywalkIntegerLayout.b])
    · exact hh q (by simp [SkywalkIntegerLayout.half,hq])
    · exact hb q (by simp [SkywalkIntegerLayout.b,hq])
    · exact hc q hq
  · exact outside q hq

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectReferenceEq.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
attribute [local irreducible] run forward literalSkywalkSeed compactSkywalkTick wires

/-- The actual incumbent prefix, with its original seed and native tick. -/
def reference (w : Nat → Wire) : Program :=
  literalSkywalkSeed (literalSkywalkPoolSeed w) p++compactSkywalkTick w 0

private theorem a_inside (L : SkywalkIntegerLayout) : ∀q∈L.a,q∈L.wires := by
  intro q hq
  simp only [SkywalkIntegerLayout.a,List.mem_cons] at hq
  simp only [SkywalkIntegerLayout.wires,List.mem_cons,List.mem_append]
  tauto
private theorem b_inside (L : SkywalkIntegerLayout) : ∀q∈L.b,q∈L.wires := by
  intro q hq
  simp only [SkywalkIntegerLayout.b,List.mem_cons] at hq
  simp only [SkywalkIntegerLayout.wires,List.mem_cons,List.mem_append]
  tauto
private theorem carry_inside (L : SkywalkIntegerLayout) : ∀q∈L.carry,q∈L.wires := by
  intro q hq
  simp [SkywalkIntegerLayout.wires,hq]

private theorem first_a (w : Nat → Wire) :
    (compactSkywalkTickLayout w 0).a=wireBlock w 0 258 := by
  simpa only [compactSkywalkTickPreWidth,narrowSkywalkRouteWidth] using compactSkywalkTick_a w 0 (by omega)
private theorem first_b (w : Nat → Wire) :
    (compactSkywalkTickLayout w 0).b=wireBlock w 770 258 := by
  simpa only [compactSkywalkTickPreWidth,narrowSkywalkRouteWidth] using compactSkywalkTick_b w 0 (by omega)
private theorem first_half (w : Nat → Wire) :
    (compactSkywalkTickLayout w 0).half=wireBlock w 1 258 := by
  simpa only [compactSkywalkTickPreWidth,narrowSkywalkRouteWidth] using compactSkywalkTick_half w 0 (by omega)

private theorem retained_full (r : List Wire) (h : r.length=258) :
    (compactSkywalkSignWord r 258).retained=r := by
  rw [compactSkywalkSignWord_retained r 258 (by omega) (by omega)]
  simpa only [h] using List.take_length (l := r)
private theorem a_retained (w : Nat → Wire) :
    (compactSkywalkTickARelease w 0).retained=(compactSkywalkTickLayout w 0).half := by
  unfold compactSkywalkTickARelease
  change (compactSkywalkSignWord _ 258).retained=_
  exact retained_full _ (by rw [first_half,wireBlock_length])
private theorem b_retained (w : Nat → Wire) :
    (compactSkywalkTickBRelease w 0).retained=(compactSkywalkTickLayout w 0).b := by
  unfold compactSkywalkTickBRelease
  change (compactSkywalkSignWord _ 258).retained=_
  exact retained_full _ (by rw [first_b,wireBlock_length])

private theorem sites_inside (w : Nat → Wire) :
    prefixSites w ⊆ (compactSkywalkTickLayout w 0).wires := by
  intro q hq
  simp only [prefixSites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with ((hq|hq)|hq)|(hq|hq)
  · apply a_inside
    rw [first_a]
    exact block_subset w 0 257 258 (by omega) q hq
  · apply b_inside
    rw [first_b]
    exact hq
  · apply carry_inside
    exact block_subset w 1540 256 257 (by omega) q hq
  · subst q
    simp [SkywalkIntegerLayout.wires,compactSkywalkTickLayout,skywalkPoolPreviousId]
  · subst q
    simp [SkywalkIntegerLayout.wires,compactSkywalkTickLayout,skywalkPoolPreviousId]

private theorem output_unique (w : Nat → Wire) (x : Nat) (s t : State)
    (phase : s.phase=t.phase)
    (a : CompactSkywalkTickOutput w 0 ((x : Int)+(p : Int)) (x : Int) false s.basis)
    (b : CompactSkywalkTickOutput w 0 ((x : Int)+(p : Int)) (x : Int) false t.basis)
    (outside : ∀q,q∉(compactSkywalkTickLayout w 0).wires → s.basis q=t.basis q) : s=t := by
  simp only [CompactSkywalkTickOutput,a_retained,b_retained] at a b
  exact native_output_state_unique _ s t phase (a.1.trans b.1.symm)
    (a.2.1.trans b.2.1.symm) (a.2.2.1.trans b.2.2.1.symm)
    (a.2.2.2.1.trans b.2.2.2.1.symm) (a.2.2.2.2.1.trans b.2.2.2.2.1.symm)
    (a.2.2.2.2.2.1.trans b.2.2.2.2.2.1.symm) outside

/-- Equality of complete states, with independent old and new measurement tapes. -/
theorem forward_reference_eq (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x : Nat) (hx : x<p) (s : State) (mNew mOld : List Bool)
    (hin : LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) 0 x s.basis)
    (ext : s.basis (w 258)=false) :
    run (forward w) mNew s=run (reference w) mOld s := by
  have hp : p<2^256 := by norm_num [p]
  have seed := literalSkywalkSeed_spec (literalSkywalkPoolSeed w) 258 p x
    (literalSkywalkPoolSeed_widths w) (literalSkywalkPoolSeed_valid w hn)
    (by omega) hp (hx.trans hp) s mOld hin
  have input := seed_first_input w hn x hx s mOld hin ext
  generalize he : run (literalSkywalkSeed (literalSkywalkPoolSeed w) p) mOld s=u at seed input
  have oddp : (p : Int)%2=1 := by norm_num [p]
  have fitX : (x : Int)<(2^257 : Int) := by exact_mod_cast (show x<2^257 from by omega)
  have fitSum : (x : Int)+(p : Int)<(2^257 : Int) := by omega
  have range : 0≤(SkywalkRails.route ((x : Int)+(p : Int)) (x : Int)).1 ∧
      (SkywalkRails.route ((x : Int)+(p : Int)) (x : Int)).1<(2^257 : Int) ∧
      0≤(SkywalkRails.route ((x : Int)+(p : Int)) (x : Int)).2 ∧
      (SkywalkRails.route ((x : Int)+(p : Int)) (x : Int)).2<(2^257 : Int) := by
    unfold SkywalkRails.route
    split_ifs <;> omega
  have old := compactSkywalkTickOutput_spec w 0 (by omega) hn
    ((x : Int)+(p : Int)) (x : Int) false (by omega)
    (by change -(2^257 : Int)≤_; omega) (by change _<(2^257 : Int); omega)
    (by change -(2^257 : Int)≤_; omega) (by change _<(2^257 : Int); omega)
    u (mOld.drop 257) input
  generalize ho : run (compactSkywalkTick w 0) (mOld.drop 257) u=v at old
  have new := forward_native_output w hn x hx s mNew hin ext
  generalize hnw : run (forward w) mNew s=z at new ⊢
  have actual : run (reference w) mOld s=v := by
    rw [reference,run_append,run_take,(literalSkywalkPoolSeed_counts w p).2.1,he,ho]
  rw [actual]
  apply output_unique w x z v (new.1.trans (old.1.trans seed.1).symm) new.2 old.2
  intro q hq
  have ns : z.basis q=s.basis q := by
    have frame := run_preserves_outside (forward w) mNew s q (fun h =>
      hq (sites_inside w (List.mem_toFinset.mp ((prefix_support w).1 h))))
    rw [hnw] at frame
    exact frame
  have ts := compactSkywalkTickOutput_frame w 0 (by omega) hn u (mOld.drop 257) q hq
  rw [ho] at ts
  have qa : q∉(literalSkywalkPoolSeed w).a := by
    intro h
    apply hq
    apply a_inside
    rw [first_a]
    exact h
  have ss := literalSkywalkSeed_preserves_outsideA (literalSkywalkPoolSeed w) 258 p x
    (literalSkywalkPoolSeed_widths w) (literalSkywalkPoolSeed_valid w hn)
    (by omega) hp (hx.trans hp) s mOld hin q qa
  rw [he] at ss
  exact ns.trans (ts.trans ss).symm

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectCallerFirstStage.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
open DirectSkywalk
attribute [local irreducible] run forward reference literalSkywalkSeed skywalkSeed compactSkywalkTick

/-- All first-stage history and future-clean assertions follow from the
existing caller, not from an additional promised compressed history. -/
theorem caller_first_stage (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y : Nat) (hx0 : 0<x) (hx : x<p) (s : State) (m : List Bool)
    (hin : SkywalkArithmeticInput w x y s.basis) :
    CompactSkywalkStage w (SkywalkRails.encode false false (x:Int) (p:Int)) 1
      (run (forward w) m s).basis := by
  have pool := skywalkShared_integer_nodup w hn
  have ready := caller_ready w hn x y s.basis hin
  have stage0 := arith_seed_stage0 w hn x y hx s [] hin
  have seedEq := directSkywalkLiteralSeed_seed_eq w hn x y hx s [] hin
  rw [←seedEq] at stage0
  have compact0 := (compactSkywalkStage_zero_iff w
    (SkywalkRails.encode false false (x:Int) (p:Int)) _).mpr stage0
  have step := compactSkywalkStageStep w pool x p 0
    (by norm_num [p]) hx0 (by norm_num [p]) (by norm_num [p]) hx
    (arith_coprime x hx0 hx) (by omega)
    (run (literalSkywalkSeed (literalSkywalkPoolSeed w) p) [] s) [] compact0
  have he := forward_reference_eq w pool x hx s m [] ready.1 ready.2
  have ref : run (reference w) [] s=
      run (compactSkywalkTick w 0) [] (run (literalSkywalkSeed (literalSkywalkPoolSeed w) p) [] s) := by
    rw [reference,run_append]
    simp only [List.take_nil,List.drop_nil]
  rw [he,ref]
  exact step.2

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstKnownFrame.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Arithmetic.NativeFirstKnown
open NativeFirstDirect
attribute [local irreducible] run hAdd kAdd mappedAdd hReceiver


private theorem one_block (w : Nat → Wire) (a : Nat) : wireBlock w a 1=[w a] := by
  simp [wireBlock,List.range']

/-- This physical witness is produced by the existing clean copy. No bound on
the B value or a ghost original-x register is required. -/
theorem front_known_sum (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (s : State) (m : List Bool)
    (ha : regValue (wireBlock w 1 256) s.basis=0) :
    mappedValue (desired w) (run (inverseFront w) m s).basis=
      regValue (wireBlock w 4 253) (run (inverseFront w) m s).basis := by
  let P : Program := [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)]
  let t := run P m s
  let u := run (lowCopy w) m t
  have pm : measurementCount P=0 := rfl
  have front : run (inverseFront w) m s=u := by
    rw [inverseFront,run_append,run_take,pm,List.drop_zero]
  have flags_keep (i : Nat) (hi : i<1798)
      (sep : i≠0 ∧ i≠770 ∧ i≠1028) : t.basis (w i)=s.basis (w i) := by
    apply run_preserves_outside P m s
    have h0 := index_ne w hn i 0 hi (by omega) sep.1
    have hB := index_ne w hn i 770 hi (by omega) sep.2.1
    have hQ := index_ne w hn i 1028 hi (by omega) sep.2.2
    simp [P,wires,Instr.wires,h0,hB,hQ]
  have cleanT : regValue (wireBlock w 1 256) t.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hi
    rw [flags_keep i (by omega) (by omega)]
    exact (regValue_zero _ _).mp ha _ (List.mem_map.mpr ⟨i,by simpa only [List.mem_range'_1] using hi,rfl⟩)
  have copy := copyRegister_correct none (wireBlock w 771 255) (wireBlock w 1 255)
    (by simp [wireBlock_length]) (copy_inputs_nd w hn) (by simp) t m
  have dest0 : regValue (wireBlock w 1 255) t.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    exact (regValue_zero _ _).mp cleanT q (block_subset w 1 255 256 (by omega) q hq)
  have value : regValue (wireBlock w 1 255) u.basis=regValue (wireBlock w 771 255) t.basis := by
    simpa only [lowCopy,copyValue,dest0,Nat.zero_xor] using copy.2.2
  have outside : ∀q,q∉wireBlock w 1 255 → u.basis q=t.basis q := by
    simpa only [lowCopy] using copy.2.1
  have source : regValue (wireBlock w 771 255) u.basis=regValue (wireBlock w 771 255) t.basis := by
    apply regValue_congr
    intro q hq
    exact outside q (List.disjoint_left.mp
      (block_disjoint w hn 771 255 1 255 (by omega) (by omega) (by omega)) hq)
  have equality := value.trans source.symm
  rw [←wireBlock_append w 1 3 252,←wireBlock_append w 771 3 252,
    regValue_append,regValue_append,wireBlock_length,wireBlock_length] at equality
  have lowA := regValue_lt (wireBlock w 1 3) u.basis
  have lowB := regValue_lt (wireBlock w 771 3) u.basis
  rw [wireBlock_length] at lowA lowB
  have upper : regValue (wireBlock w 4 252) u.basis=regValue (wireBlock w 774 252) u.basis := by
    norm_num only [Nat.reducePow] at equality lowA lowB
    omega
  have top : u.basis (w 256)=false := by
    rw [outside _ (block_not_mem w hn 256 1 255 (by omega) (by omega) (by omega))]
    exact (regValue_zero _ _).mp cleanT _ (List.mem_map.mpr ⟨256,by simp [List.mem_range'_1],rfl⟩)
  have topValue : regValue (wireBlock w 256 1) u.basis=0 := by
    simp [one_block,regValue,top]
  rw [front,desired_value,←wireBlock_append w 4 252 1,regValue_append,topValue,
    Nat.mul_zero,Nat.add_zero]
  exact upper.symm

theorem hReceiver_after_forward (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (u : State) (mF mI : List Bool)
    (hc : ∀q∈wireBlock w 1540 252,u.basis q=false)
    (cin : u.basis (w 1797)=false)
    (known : mappedValue (desired w) u.basis=regValue (wireBlock w 4 253) u.basis) :
    run (hReceiver w) mI (run (hAdd w false) mF u)=u := by
  let v := run (hAdd w false) mF u
  have forward := hAdd_spec w false u mF (h_inputs_nd w hn) (h_sources_fresh w hn false) hc
  have carryAway (q : Wire) (hq : q∈wireBlock w 1540 252) : q∉wireBlock w 4 253 :=
    List.disjoint_right.mp (block_disjoint w hn 4 253 1540 252 (by omega) (by omega) (by omega)) hq
  have vc : ∀q∈wireBlock w 1540 252,v.basis q=false := by
    intro q hq
    exact (forward.2.1 q (carryAway q hq)).trans (hc q hq)
  have cancel := hAdd_cancel w u mF mI (h_inputs_nd w hn)
    (fun i => h_sources_fresh w hn i)
    (block_not_mem w hn 1028 4 253 (by omega) (by omega) (by omega)) hc cin
  have inverseSpec := mappedAdd_correct (hBits w true) (wireBlock w 4 253)
    (wireBlock w 1540 252) (w 1797) (h_inputs_nd w hn) (h_sources_fresh w hn true)
    (by simp [hBits_length,wireBlock_length]) (by simp [wireBlock_length]) v mI vc
  have sum : (mappedValue (hBits w true) v.basis+regValue (wireBlock w 4 253) v.basis+
      (v.basis (w 1797)).toNat)%2^253=regValue (wireBlock w 4 253) u.basis := by
    have value := inverseSpec.2.2
    rw [← hAdd] at value
    rw [cancel] at value
    simpa only [wireBlock_length] using value.symm
  have witness : mappedValue (desired w) v.basis=mappedValue (desired w) u.basis := by
    apply mappedValue_congr
    intro q hq
    have fresh := desired_fresh w hn q hq
    exact forward.2.1 q (fun bad => fresh (by simp [bad]))
  have ready : mappedValue (desired w) v.basis=
      (mappedValue (hBits w true) v.basis+regValue (wireBlock w 4 253) v.basis+
        (v.basis (w 1797)).toNat)%2^253 := witness.trans (known.trans sum.symm)
  rw [hReceiver_eq w hn v mI vc ready]
  exact cancel

end ECDSAAdd.Arithmetic.NativeFirstKnown
end

-- source: ECDSAAdd/Arithmetic/NativeFirstKnownInverse.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstKnown
open NativeFirstDirect
attribute [local irreducible] run mappedAdd hAdd kAdd kTail NativeFirstDirect.forward NativeFirstDirect.inverse inverse hReceiver

private theorem copy_away (w : Nat → Wire) (q : Wire)
    (hs : q∉wireBlock w 771 255) (hd : q∉wireBlock w 1 255) :
    q∉wires (lowCopy w) := by
  rw [lowCopy,copyRegister_wires none (wireBlock w 771 255) (wireBlock w 1 255)
    (by simp [wireBlock_length])]
  split_ifs
  · simp
  · simpa only [Option.toList_none,List.nil_append,List.mem_toFinset,
      List.mem_append,not_or] using And.intro hs hd

private theorem front_away (w : Nat → Wire) (q : Wire)
    (h0 : q≠w 0) (hb : q≠w 770) (he : q≠w 1028)
    (hs : q∉wireBlock w 771 255) (hd : q∉wireBlock w 1 255) :
    q∉wires (inverseFront w) := by
  have flags : q∉wires [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)] := by
    simp [wires,Instr.wires,h0,hb,he]
  rw [inverseFront,wires_append,Finset.mem_union,not_or]
  exact ⟨flags,copy_away w q hs hd⟩

private theorem middle_away (w : Nat → Wire) (q : Wire)
    (hb : q≠w 770) (he : q≠w 1028) (hr : q∉wireBlock w 770 258) :
    q∉wires (inverseMiddle w) := by
  have first : q∉wires [.CX (w 1028) (w 770)] := by
    simp [wires,Instr.wires,hb,he]
  have rot : q∉wires (rotateRight (wireBlock w 770 258)) := by
    rw [(rotate_wires (wireBlock w 770 258)).1]
    split_ifs
    · simp
    · simpa only [List.mem_toFinset] using hr
  rw [inverseMiddle,wires_append,Finset.mem_union,not_or]
  exact ⟨first,rot⟩

private theorem state_of_value_frame (r : List Wire) (s t : State)
    (hp : t.phase=s.phase) (hv : regValue r t.basis=regValue r s.basis)
    (he : ∀q,q∉r → t.basis q=s.basis q) : t=s := by
  apply congrArg₂ State.mk hp
  funext q
  by_cases hq : q∈r
  · exact (regValue_eq_iff r _ _).mp hv q hq
  · exact he q hq

private theorem copy_cancel (src dst : List Wire) (hl : src.length=dst.length)
    (hn : (src++dst).Nodup) (s : State) (m n : List Bool) :
    run (copyRegister none src dst) n (run (copyRegister none src dst) m s)=s := by
  have f := copyRegister_correct none src dst hl hn (by simp) s m
  have i := copyRegister_correct none src dst hl hn (by simp)
    (run (copyRegister none src dst) m s) n
  have srcKeep := regValue_congr src (run (copyRegister none src dst) m s).basis s.basis
    (fun q hq => f.2.1 q (List.disjoint_left.mp (List.nodup_append'.mp hn).2.2 hq))
  apply state_of_value_frame dst s _ (i.1.trans f.1)
  · rw [i.2.2,f.2.2]
    simp only [copyValue]
    rw [srcKeep,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · intro q hq; exact (i.2.1 q hq).trans (f.2.1 q hq)

private theorem rotate_reverse (r : List Wire) :
    (rotateRight r).reverse=rotateLeft r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      rw [rotateRight,rotateLeft,List.reverse_append,ih]
      rfl
private theorem rotate_proper (r : List Wire) (hn : r.Nodup) :
    ProperProgram (rotateRight r) := by
  induction r with
  | nil => simp [rotateRight,ProperProgram]
  | cons a r ih =>
    cases r with
    | nil => simp [rotateRight,ProperProgram]
    | cons b r =>
      have nd := List.nodup_cons.mp hn
      have ne : a≠b := fun h => nd.1 (by simp [h])
      exact (properProgram_append _ _).mpr
        ⟨by simp [swapBits,ProperProgram,ProperGate,ne,Ne.symm ne],ih nd.2⟩
private theorem rotate_cancel (r : List Wire) (hn : r.Nodup) (s : State) (m n : List Bool) :
    run (rotateLeft r) n (run (rotateRight r) m s)=s := by
  rw [←rotate_reverse]
  exact run_reverse_proper _ (rotate_proper r hn) s m n

private theorem front_cancel (w : Nat → Wire) (s : State) (m n : List Bool)
    (hn : (wireBlock w 771 255++wireBlock w 1 255).Nodup)
    (h0 : w 770≠w 1028) (h1 : w 1028≠w 0) :
    run (inverseBack w) n (run (inverseFront w) m s)=s := by
  let P : Program := [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)]
  have hp : ProperProgram P := by simp [P,ProperProgram,ProperGate,h0,h1]
  have c := copy_cancel (wireBlock w 771 255) (wireBlock w 1 255)
    (by simp [wireBlock_length]) hn (run P m s) m n
  have hm : measurementCount P=0 := properProgram_measurementCount P hp
  have cm := (lowCopy_counts w).2
  change run (lowCopy w++P.reverse) n (run (P++lowCopy w) m s)=s
  rw [run_append,run_take,run_append,run_take,hm,cm,List.drop_zero]
  simp only [List.drop_zero]
  rw [show run (lowCopy w) n (run (lowCopy w) m (run P m s))=run P m s from c]
  exact run_reverse_proper P hp s m n

private theorem middle_cancel (w : Nat → Wire) (s : State) (m n : List Bool)
    (hn : (wireBlock w 770 258).Nodup) (hne : w 1028≠w 770) :
    run (inverseUnmiddle w) n (run (inverseMiddle w) m s)=s := by
  rw [inverseUnmiddle,inverseMiddle,run_append,run_take,run_append,run_take,
    (rotate_counts (wireBlock w 770 258)).2.2.2,
    show measurementCount [.CX (w 1028) (w 770)]=0 from rfl,List.drop_zero]
  rw [rotate_cancel _ hn]
  exact properGate_involution (.CX (w 1028) (w 770)) hne s m n


theorem inverse_roundtrip (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x : Nat) (s : State) (mF mI : List Bool)
    (ready : LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) 0 x s.basis) :
    run (NativeFirstKnown.inverse w) mI (run (NativeFirstDirect.forward w) mF s)=s := by
  let u := run (inverseFront w) mF s
  let v := run (hAdd w false) mF u
  let z := run (inverseMiddle w) (mF.drop 252) v
  have initialCarry : regValue (wireBlock w 1540 257) s.basis=0 := ready.carry
  have clean : ∀q∈wireBlock w 1540 256,s.basis q=false := by
    intro q hq
    exact (regValue_zero _ _).mp initialCarry q
      (block_subset w 1540 256 257 (by omega) q hq)
  have aClean : regValue (wireBlock w 1 256) s.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hi
    have initialA : regValue (wireBlock w 0 258) s.basis=0 := ready.a
    exact (regValue_zero _ _).mp initialA _
      (List.mem_map.mpr ⟨i,by simp only [List.mem_range'_1]; omega,rfl⟩)
  have frontCarryAway : ∀q∈wireBlock w 1540 256,q∉wires (inverseFront w) := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    exact front_away w (w j)
      (index_ne w hn j 0 (by omega) (by omega) (by omega))
      (index_ne w hn j 770 (by omega) (by omega) (by omega))
      (index_ne w hn j 1028 (by omega) (by omega) (by omega))
      (block_not_mem w hn j 771 255 (by omega) (by omega) (by omega))
      (block_not_mem w hn j 1 255 (by omega) (by omega) (by omega))
  have uc : ∀q∈wireBlock w 1540 256,u.basis q=false := by
    intro q hq
    exact (run_preserves_outside _ mF s q (frontCarryAway q hq)).trans (clean q hq)
  have ui : u.basis (w 1797)=false := by
    apply Eq.trans (run_preserves_outside _ mF s _ ?_) ready.cin
    exact front_away w (w 1797)
      (index_ne w hn 1797 0 (by omega) (by omega) (by omega))
      (index_ne w hn 1797 770 (by omega) (by omega) (by omega))
      (index_ne w hn 1797 1028 (by omega) (by omega) (by omega))
      (block_not_mem w hn 1797 771 255 (by omega) (by omega) (by omega))
      (block_not_mem w hn 1797 1 255 (by omega) (by omega) (by omega))
  have ha := hAdd_spec w false u mF (h_inputs_nd w hn)
    (h_sources_fresh w hn false)
    (fun q hq => uc q (block_subset w 1540 252 256 (by omega) q hq))
  have vc : ∀q∈wireBlock w 1540 256,v.basis q=false := by
    intro q hq
    have away : q∉wireBlock w 4 253 :=
      List.disjoint_right.mp
        (block_disjoint w hn 4 253 1540 256 (by omega) (by omega) (by omega)) hq
    exact (ha.2.1 q away).trans (uc q hq)
  have zc : ∀q∈wireBlock w 1540 256,z.basis q=false := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    have away := middle_away w (w j)
      (index_ne w hn j 770 (by omega) (by omega) (by omega))
      (index_ne w hn j 1028 (by omega) (by omega) (by omega))
      (block_not_mem w hn j 770 258 (by omega) (by omega) (by omega))
    exact (run_preserves_outside _ _ v _ away).trans (vc _
      (List.mem_map.mpr ⟨j,by simpa only [List.mem_range'_1] using hj,rfl⟩))
  have kflag : w 1028∉w 770::wireBlock w 771 257 := by
    simp only [List.mem_cons,not_or]
    exact ⟨index_ne w hn 1028 770 (by omega) (by omega) (by omega),
      block_not_mem w hn 1028 771 257 (by omega) (by omega) (by omega)⟩
  have kc := kAdd_cancel w z (mF.drop 252) mI (k_inputs_nd w hn)
    (fun i => k_sources_fresh w hn i) kflag zc
  have mc := middle_cancel w v (mF.drop 252) (mI.drop 256)
    (block_nodup w hn 770 258 (by omega))
    (index_ne w hn 1028 770 (by omega) (by omega) (by omega))
  have hh := hReceiver_after_forward w hn u mF (mI.drop 256)
    (fun q hq => uc q (block_subset w 1540 252 256 (by omega) q hq)) ui
    (front_known_sum w hn s mF aClean)
  have fm : measurementCount (inverseFront w)=0 := by
    simp [inverseFront,measurementCount_append,measurementCount,(lowCopy_counts w).2]
  have mm : measurementCount (inverseMiddle w)=0 := by
    simp [inverseMiddle,measurementCount_append,measurementCount,(rotate_counts _).2.1]
  have um : measurementCount (inverseUnmiddle w)=0 := by
    simp [inverseUnmiddle,measurementCount_append,measurementCount,(rotate_counts _).2.2.2]
  have fr : NativeFirstDirect.forward w=
      inverseFront w++(hAdd w false++(inverseMiddle w++kAdd w false)) := by
    simp only [NativeFirstDirect.forward,inverseFront,inverseMiddle,List.append_assoc]
  have ir : NativeFirstKnown.inverse w=
      kAdd w true++(inverseUnmiddle w++(hReceiver w++inverseBack w)) := by
    simp only [NativeFirstKnown.inverse,List.append_assoc]
  have fRun : run (NativeFirstDirect.forward w) mF s=
      run (kAdd w false) (mF.drop 252) z := by
    rw [fr,run_append,run_take,fm,List.drop_zero]
    rw [run_append,run_take,(hAdd_counts w false).2]
    rw [run_append,run_take,mm,List.drop_zero]
  have iRun (t : State) : run (NativeFirstKnown.inverse w) mI t=
      run (inverseBack w) ((mI.drop 256).drop 252)
        (run (hReceiver w) (mI.drop 256)
          (run (inverseUnmiddle w) (mI.drop 256) (run (kAdd w true) mI t))) := by
    rw [ir,run_append,run_take,(kAdd_counts w true).2]
    rw [run_append,run_take,um,List.drop_zero]
    rw [run_append,run_take,(hReceiver_counts w).2]
  rw [iRun,fRun,kc,mc,hh]
  exact front_cancel w s _ _ (copy_inputs_nd w hn)
    (index_ne w hn 770 1028 (by omega) (by omega) (by omega))
    (index_ne w hn 1028 0 (by omega) (by omega) (by omega))


end ECDSAAdd.Arithmetic.NativeFirstKnown
end

-- source: ECDSAAdd/Framework/WireRenamePool.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd

private theorem pool_write_rename (f : Wire → Wire) (S : Finset Wire)
    (hf : ∀a∈S,∀b∈S,f a=f b → a=b) (a : Wire) (ha : a∈S)
    (logical physical : BasisState) (v : Bool)
    (hb : ∀q∈S,logical q=physical (f q)) :
    ∀q∈S,writeBit logical a v q=writeBit physical (f a) v (f q) := by
  intro q hq
  by_cases same : q=a
  · subst q
    simp [writeBit]
  · have different : f q≠f a := fun eq => same (hf q hq a ha eq)
    simp [writeBit,Function.update,same,different,hb q hq]

private theorem pool_correct_rename (f : Wire → Wire) (S : Finset Wire)
    (cs : List Correction) (hc : correctionWires cs⊆S) (t s : State)
    (hp : t.phase=s.phase) (hb : ∀q∈S,t.basis q=s.basis (f q)) :
    (correct cs t).phase=(correct (cs.map (renameCorrection f)) s).phase ∧
    ∀q∈S,(correct cs t).basis q=(correct (cs.map (renameCorrection f)) s).basis (f q) := by
  induction cs generalizing t s with
  | nil => exact ⟨hp,hb⟩
  | cons c cs ih =>
    have tail : correctionWires cs⊆S := by
      intro q hq
      apply hc
      cases c <;> exact Finset.mem_union_right _ hq
    cases c with
    | Z a =>
      simp only [List.map_cons,renameCorrection,correct]
      apply ih tail
      · simp only [hp,hb a (hc (by simp [correctionWires]))]
      · exact hb
    | CZ a b =>
      simp only [List.map_cons,renameCorrection,correct]
      apply ih tail
      · simp only [hp,hb a (hc (by simp [correctionWires])),
          hb b (hc (by simp [correctionWires]))]
      · exact hb

private theorem pool_run_rename (f : Wire → Wire) (S : Finset Wire)
    (hf : ∀a∈S,∀b∈S,f a=f b → a=b) (p : Program) (hw : wires p⊆S)
    (m : List Bool) (t s : State) (hp : t.phase=s.phase)
    (hb : ∀q∈S,t.basis q=s.basis (f q)) :
    (run p m t).phase=(run (renameProgram f p) m s).phase ∧
    ∀q∈S,(run p m t).basis q=(run (renameProgram f p) m s).basis (f q) := by
  induction p generalizing m t s with
  | nil => exact ⟨hp,hb⟩
  | cons i p ih =>
    have tail : wires p⊆S := fun q hq => hw (Finset.mem_union_right _ hq)
    have head : i.wires⊆S := fun q hq => hw (Finset.mem_union_left _ hq)
    cases i with
    | X a =>
      have ha : a∈S := head (by simp [Instr.wires])
      simp only [renameProgram,List.map_cons,renameInstr,run]
      apply ih tail
      · exact hp
      · rw [hb a ha]
        exact pool_write_rename f S hf a ha t.basis s.basis _ hb
    | CX a q =>
      have ha : a∈S := head (by simp [Instr.wires])
      have hq : q∈S := head (by simp [Instr.wires])
      simp only [renameProgram,List.map_cons,renameInstr,run]
      apply ih tail
      · exact hp
      · rw [hb q hq,hb a ha]
        exact pool_write_rename f S hf q hq t.basis s.basis _ hb
    | CCX a b q =>
      have ha : a∈S := head (by simp [Instr.wires])
      have hb0 : b∈S := head (by simp [Instr.wires])
      have hq : q∈S := head (by simp [Instr.wires])
      simp only [renameProgram,List.map_cons,renameInstr,run]
      apply ih tail
      · exact hp
      · rw [hb q hq,hb a ha,hb b hb0]
        exact pool_write_rename f S hf q hq t.basis s.basis _ hb
    | measureX q c0 c1 =>
      have hq : q∈S := head (by simp [Instr.wires])
      have corrections : correctionWires (if m.headD false then c1 else c0)⊆S := by
        cases outcome : m.headD false <;> simp only [outcome,Bool.false_eq_true,if_false,if_true]
        · intro a ha
          exact head (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
        · intro a ha
          exact head (Finset.mem_union_right _ ha)
      have selected : (if m.headD false then c1 else c0).map (renameCorrection f)=
          (if m.headD false then c1.map (renameCorrection f) else c0.map (renameCorrection f)) := by
        cases m.headD false <;> rfl
      have updated := pool_correct_rename f S (if m.headD false then c1 else c0) corrections
        ⟨t.phase ^^ (m.headD false && t.basis q),writeBit t.basis q false⟩
        ⟨s.phase ^^ (m.headD false && s.basis (f q)),writeBit s.basis (f q) false⟩
        (by simp only [hp,hb q hq])
        (pool_write_rename f S hf q hq t.basis s.basis false hb)
      have measured :
          (measureAndCorrect q c0 c1 (m.headD false) t).phase=
            (measureAndCorrect (f q) (c0.map (renameCorrection f))
              (c1.map (renameCorrection f)) (m.headD false) s).phase ∧
          ∀a∈S,(measureAndCorrect q c0 c1 (m.headD false) t).basis a=
            (measureAndCorrect (f q) (c0.map (renameCorrection f))
              (c1.map (renameCorrection f)) (m.headD false) s).basis (f a) := by
        simpa only [measureAndCorrect,selected] using updated
      simp only [renameProgram,List.map_cons,renameInstr,run]
      exact ih tail m.tail _ _ measured.1 measured.2

/-- Finite-support semantic relabeling. Only wires inside S must be
injectively placed and related to the logical input. Both correction lists
are covered by actual instruction support; measurement records are arbitrary. -/
theorem run_rename_pool (f : Wire → Wire) (S : Finset Wire)
    (hf : ∀a∈S,∀b∈S,f a=f b → a=b) (p : Program) (hw : wires p⊆S)
    (m : List Bool) (t s : State) (hp : t.phase=s.phase)
    (hb : ∀q∈S,t.basis q=s.basis (f q)) :
    (run (renameProgram f p) m s).phase=(run p m t).phase ∧
    ∀q∈S,(run (renameProgram f p) m s).basis (f q)=(run p m t).basis q := by
  have equality := pool_run_rename f S hf p hw m t s hp hb
  exact ⟨equality.1.symm,fun q hq => (equality.2 q hq).symm⟩

/-- Physical outsiders restore without any relation to logical ghost wires
outside S. This conclusion does not require injectivity. -/
theorem run_rename_pool_outside (f : Wire → Wire) (S : Finset Wire)
    (p : Program) (hw : wires p⊆S) (m : List Bool) (s : State)
    (q : Wire) (hq : q∉S.image f) :
    (run (renameProgram f p) m s).basis q=s.basis q := by
  apply run_preserves_outside
  intro h
  rw [renameProgram_support] at h
  obtain ⟨a,ha,equal⟩ := Finset.mem_image.mp h
  exact hq (Finset.mem_image.mpr ⟨a,hw ha,equal⟩)

end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/KnownOutputAdderPhysical.lean
noncomputable section
namespace ECDSAAdd.Arithmetic.KnownOutputAdder
open RecordedQuantum

theorem xorBit_physical (b : MappedBit) (t : Wire) (ha : ∀q∈b.wire,q≠t) :
    GatePhysical (xorBit b t) := by
  cases h : b.wire <;> cases f : b.flip <;>
    simp_all [xorBit,GatePhysical,PhysicalInstr,ProperGate]

theorem prepare_physical (b d : MappedBit) (y c : Wire) (hy : y≠c)
    (hb : ∀q∈b.wire,q≠c) (hd : ∀q∈d.wire,q≠c) : GatePhysical (prepare b d y c) := by
  simp only [prepare,gatePhysical_append]
  exact ⟨⟨by simp [GatePhysical,PhysicalInstr,ProperGate,hy],xorBit_physical b c hb⟩,xorBit_physical d c hd⟩

theorem program_physical (bits sums : List MappedBit) (ys carry : List Wire) (cin : Wire)
    (hl : bits.length=ys.length) (hs : sums.length=ys.length)
    (hc : carry.length+1=ys.length) (hn : (cin::ys++carry).Nodup)
    (hb : ∀b∈bits,∀q∈b.wire,q∉cin::ys++carry)
    (hd : ∀b∈sums,∀q∈b.wire,q∉cin::ys++carry) :
    GatePhysical (program bits ys sums carry cin) := by
  induction ys generalizing bits sums carry cin with
  | nil => simp at hc
  | cons y ys ih =>
    cases bits with
    | nil => simp at hl
    | cons b bs =>
      cases sums with
      | nil => simp at hs
      | cons d ds =>
        have sm : GatePhysical (mappedSum b y cin) := by
          apply mappedSum_physical
          · intro eq; subst cin
            exact (List.nodup_cons.mp hn).1 (by simp)
          · intro q hq eq; subst q
            exact hb b (by simp) y hq (by simp)
        cases ys with
        | nil =>
          have be : bs=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          have de : ds=[] := List.eq_nil_of_length_eq_zero (by simpa using hs)
          subst bs; subst ds
          exact sm
        | cons y' ys =>
          cases bs with
          | nil => simp at hl
          | cons b' bs =>
            cases ds with
            | nil => simp at hs
            | cons d' ds =>
              cases carry with
              | nil => simp at hc
              | cons c cs =>
                have tailnd : (c::(y'::ys)++cs).Nodup := by
                  apply List.nodup_iff_count.mpr
                  intro w
                  have h := List.nodup_iff_count.mp hn w
                  simp only [List.count_cons,List.count_append] at h ⊢
                  omega
                have tailbits : ∀z∈b'::bs,∀q∈z.wire,q∉c::(y'::ys)++cs := by
                  intro z hz q hq hm
                  apply hb z (List.mem_cons_of_mem _ hz) q hq
                  simp only [List.mem_cons,List.mem_append] at hm ⊢
                  tauto
                have tailsums : ∀z∈d'::ds,∀q∈z.wire,q∉c::(y'::ys)++cs := by
                  intro z hz q hq hm
                  apply hd z (List.mem_cons_of_mem _ hz) q hq
                  simp only [List.mem_cons,List.mem_append] at hm ⊢
                  tauto
                have py : y'≠c := by
                  intro eq; subst c
                  exact (List.nodup_cons.mp tailnd).1 (by simp)
                have pb : ∀q∈b'.wire,q≠c := by
                  intro q hq eq; subst q
                  exact hb b' (by simp) c hq (by simp)
                have pd : ∀q∈d'.wire,q≠c := by
                  intro q hq eq; subst q
                  exact hd d' (by simp) c hq (by simp)
                have pr := prepare_physical b' d' y' c py pb pd
                have tl := ih (b'::bs) (d'::ds) cs c
                  (by simpa using hl) (by simpa using hs) (by simpa using hc)
                  tailnd tailbits tailsums
                simp only [program,gatePhysical_append]
                exact ⟨⟨⟨pr,tl⟩,mappedEraseCarry_physical _ _ _ _⟩,sm⟩
end ECDSAAdd.Arithmetic.KnownOutputAdder
end

-- source: ECDSAAdd/Arithmetic/NativeFirstPhysical.lean
noncomputable section
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
open RecordedQuantum

theorem adds_physical (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) (inv : Bool) :
    GatePhysical (hAdd w inv) ∧ GatePhysical (kAdd w inv) := by
  have h : GatePhysical (hAdd w inv) := by
    apply mappedAdd_physical _ _ _ _ (h_inputs_nd w hn)
    intro b hb q hq
    apply h_sources_fresh w hn inv q
    exact List.mem_flatMap.mpr ⟨b,hb,by simpa using hq⟩
  have k : GatePhysical (mappedAdd (kBits w inv) (wireBlock w 771 257) (wireBlock w 1540 256) (w 770)) := by
    apply mappedAdd_physical _ _ _ _ (k_inputs_nd w hn)
    intro b hb q hq
    apply k_sources_fresh w hn inv q
    exact List.mem_flatMap.mpr ⟨b,hb,by simpa using hq⟩
  refine ⟨h,?_⟩
  rw [kAdd,gatePhysical_append]
  exact ⟨k,by simp [GatePhysical,PhysicalInstr,ProperGate]⟩

theorem programs_physical (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    GatePhysical (forward w) ∧ GatePhysical (inverse w) := by
  have cp : GatePhysical (lowCopy w) := copyRegister_physical none _ _ (copy_inputs_nd w hn) (by simp)
  have ro := rotate_physical (wireBlock w 770 258) (block_nodup w hn _ _ (by omega))
  have a := adds_physical w hn false
  have b := adds_physical w hn true
  have n1 := index_ne w hn 770 1028 (by omega) (by omega) (by omega)
  have n2 := index_ne w hn 1028 0 (by omega) (by omega) (by omega)
  have n3 := index_ne w hn 1028 770 (by omega) (by omega) (by omega)
  have pre : GatePhysical [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)] := by
    simp [GatePhysical,PhysicalInstr,ProperGate,n1,n2]
  have post : GatePhysical [.X (w 0),.CX (w 1028) (w 0),.CX (w 770) (w 1028)] := by
    simp [GatePhysical,PhysicalInstr,ProperGate,n1,n2]
  have mid : GatePhysical [.CX (w 1028) (w 770)] := by simp [GatePhysical,PhysicalInstr,ProperGate,n3]
  simp only [forward,inverse,gatePhysical_append]
  exact ⟨⟨⟨⟨⟨⟨pre,cp⟩,a.1⟩,mid⟩,ro.1⟩,a.2⟩,⟨⟨⟨⟨⟨b.2,ro.2⟩,mid⟩,b.1⟩,cp⟩,post⟩⟩
end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeKnownPhysical.lean
noncomputable section

namespace ECDSAAdd.Arithmetic.NativeFirstKnown
open NativeFirstDirect RecordedQuantum

 theorem hReceiver_physical (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    GatePhysical (hReceiver w) := by
  rw [hReceiver,sealedProgram_eq]
  apply KnownOutputAdder.program_physical
  · simp [hBits_length,wireBlock_length]
  · simp [desired_length,wireBlock_length]
  · simp [wireBlock_length]
  · exact h_inputs_nd w hn
  · intro b hb q hq
    apply h_sources_fresh w hn true q
    exact List.mem_flatMap.mpr ⟨b,hb,by simpa using hq⟩
  · intro b hb q hq
    apply desired_fresh w hn q
    exact List.mem_flatMap.mpr ⟨b,hb,by simpa using hq⟩

theorem inverse_physical (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    GatePhysical (inverse w) := by
  have ka := (adds_physical w hn true).2
  have hr := hReceiver_physical w hn
  have cp : GatePhysical (lowCopy w) := copyRegister_physical none _ _ (copy_inputs_nd w hn) (by simp)
  have ro := (rotate_physical (wireBlock w 770 258) (block_nodup w hn _ _ (by omega))).2
  have n1 := index_ne w hn 770 1028 (by omega) (by omega) (by omega)
  have n2 := index_ne w hn 1028 0 (by omega) (by omega) (by omega)
  have n3 := index_ne w hn 1028 770 (by omega) (by omega) (by omega)
  have post : GatePhysical [.X (w 0),.CX (w 1028) (w 0),.CX (w 770) (w 1028)] := by
    simp [GatePhysical,PhysicalInstr,ProperGate,n1,n2]
  have mid : GatePhysical [.CX (w 1028) (w 770)] := by simp [GatePhysical,PhysicalInstr,ProperGate,n3]
  simp only [inverse,inverseUnmiddle,inverseBack,gatePhysical_append]
  exact ⟨⟨⟨ka,ro,mid⟩,hr⟩,cp,post⟩

end ECDSAAdd.Arithmetic.NativeFirstKnown
end

-- source: ECDSAAdd/Arithmetic/PhysicalSupportRename.lean
noncomputable section
namespace ECDSAAdd.Arithmetic
open RecordedQuantum

theorem gatePhysical_rename_support (f : Wire → Wire) (p : Program)
    (hf : ∀ a∈wires p,∀ b∈wires p,f a=f b → a=b) (hp : GatePhysical p) :
    GatePhysical (renameProgram f p) := by
  induction p with
  | nil => simp [renameProgram,GatePhysical]
  | cons i p ih =>
    have first : PhysicalInstr (.gate i) := hp i (by simp)
    have sub : ∀ a∈i.wires,∀ b∈i.wires,f a=f b → a=b := by
      intro a ha b hb eq
      exact hf a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) eq
    have head : GatePhysical (renameProgram f [i]) := by
      cases i with
      | X t => simp [renameProgram,renameInstr,GatePhysical,PhysicalInstr,ProperGate]
      | measureX t a b => simp [renameProgram,renameInstr,GatePhysical,PhysicalInstr]
      | CX c t =>
        have ne : f c≠f t := fun eq => first (sub c (by simp [Instr.wires]) t (by simp [Instr.wires]) eq)
        simpa [renameProgram,renameInstr,GatePhysical,PhysicalInstr,ProperGate] using ne
      | CCX a b t =>
        have na : f a≠f t := fun eq => first.1 (sub a (by simp [Instr.wires]) t (by simp [Instr.wires]) eq)
        have nb : f b≠f t := fun eq => first.2 (sub b (by simp [Instr.wires]) t (by simp [Instr.wires]) eq)
        simpa [renameProgram,renameInstr,GatePhysical,PhysicalInstr,ProperGate] using And.intro na nb
    have tail := ih (fun a ha b hb eq => hf a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb) eq)
      (fun j hj => hp j (by simp [hj]))
    change GatePhysical (renameProgram f [i] ++ renameProgram f p)
    exact (gatePhysical_append _ _).mpr ⟨head,tail⟩
end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Challenge/Contract.lean
noncomputable section

/-! Protected challenge contract. Signed basis states and fixed measurement
records only; this is not a quantum-channel or hardware claim. -/
namespace ECDSAAdd.Challenge
open Secp256k1

def correctionValid : Correction → Prop
  | .Z _ => True
  | .CZ a b => a ≠ b

def instructionValid : Instr → Prop
  | .X _ => True
  | .CX c t => c ≠ t
  | .CCX a b t => a ≠ b ∧ a ≠ t ∧ b ≠ t
  | .measureX _ c₀ c₁ =>
      (∀ c ∈ c₀, correctionValid c) ∧ (∀ c ∈ c₁, correctionValid c)

/-- Static structural slots count the measurement itself and BOTH correction lists,
including the branch not taken on a particular record. -/
def instructionSlots : Instr → Nat
  | .measureX _ c₀ c₁ => 1 + c₀.length + c₁.length
  | _ => 1

def gateSlots (p : Program) : Nat := (p.map instructionSlots).sum

@[simp] theorem gateSlots_append (p q : Program) :
    gateSlots (p ++ q) = gateSlots p + gateSlots q := by
  simp [gateSlots]



end ECDSAAdd.Challenge
end

-- source: ECDSAAdd/Baselines/Normalize.lean
noncomputable section

namespace ECDSAAdd.Baselines
open Challenge

/-- Remove repeated controls without changing signed-basis execution. -/
def normalizeCorrection : Correction → Correction
  | .Z t => .Z t
  | .CZ a b => if a = b then .Z a else .CZ a b

def normalizeInstr : Instr → Instr
  | .CCX a b t => if a = b then .CX a t else .CCX a b t
  | .measureX t c₀ c₁ => .measureX t (c₀.map normalizeCorrection) (c₁.map normalizeCorrection)
  | i => i

def normalizeProgram (p : Program) : Program := p.map normalizeInstr

theorem normalizeCorrection_valid (c : Correction) :
    correctionValid (normalizeCorrection c) := by
  cases c with
  | Z t => trivial
  | CZ a b => by_cases h : a = b <;> simp [normalizeCorrection, h, correctionValid]

theorem normalizeInstr_valid (i : Instr)
    (h : RecordedQuantum.PhysicalInstr (.gate i)) :
    instructionValid (normalizeInstr i) := by
  cases i with
  | X t => trivial
  | CX c t => exact h
  | CCX a b t =>
    change a ≠ t ∧ b ≠ t at h
    by_cases hab : a = b
    · simpa [normalizeInstr, hab, instructionValid] using h.1
    · simpa [normalizeInstr, hab, instructionValid] using And.intro hab h
  | measureX t c₀ c₁ =>
    simp only [normalizeInstr, instructionValid, List.mem_map]
    constructor <;> intro c hc <;> obtain ⟨d, hd, rfl⟩ := hc
    all_goals exact normalizeCorrection_valid d

theorem normalize_correct (cs : List Correction) (s : State) :
    correct (cs.map normalizeCorrection) s = correct cs s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z t => simpa only [List.map_cons, normalizeCorrection, correct] using ih _
    | CZ a b =>
      by_cases hab : a = b
      · subst b
        simpa [normalizeCorrection, correct] using ih ⟨s.phase ^^ s.basis a, s.basis⟩
      · simpa [normalizeCorrection, hab, correct] using ih ⟨s.phase ^^ (s.basis a && s.basis b), s.basis⟩

theorem normalize_run (p : Program) (m : List Bool) (s : State) :
    run (normalizeProgram p) m s = run p m s := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t => simpa only [normalizeProgram, List.map_cons, normalizeInstr, run] using ih m _
    | CX c t => simpa only [normalizeProgram, List.map_cons, normalizeInstr, run] using ih m _
    | CCX a b t =>
      by_cases hab : a = b
      · subst b
        simpa [normalizeProgram, normalizeInstr, run] using
          ih m ⟨s.phase, writeBit s.basis t (s.basis t ^^ s.basis a)⟩
      · simpa [normalizeProgram, normalizeInstr, hab, run] using
          ih m ⟨s.phase, writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩
    | measureX t c₀ c₁ =>
      simp only [normalizeProgram, List.map_cons, normalizeInstr, run]
      change run (normalizeProgram p) m.tail _ = _
      rw [ih]
      congr 1
      simp only [measureAndCorrect]
      split <;> exact normalize_correct _ _

theorem normalize_slots (p : Program) : gateSlots (normalizeProgram p) = gateSlots p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | CCX a b t =>
      by_cases hab : a = b <;>
        simp_all [normalizeProgram, normalizeInstr, gateSlots, instructionSlots]
    | X t => simpa [normalizeProgram, normalizeInstr, gateSlots, instructionSlots] using ih
    | CX c t => simpa [normalizeProgram, normalizeInstr, gateSlots, instructionSlots] using ih
    | measureX t c₀ c₁ => simpa [normalizeProgram, normalizeInstr, gateSlots, instructionSlots] using ih

theorem normalize_measurements (p : Program) :
    measurementCount (normalizeProgram p) = measurementCount p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp_all [normalizeProgram, normalizeInstr, measurementCount]
    split <;> simp_all [measurementCount]

theorem normalize_toffoli (p : Program) :
    toffoliCount (normalizeProgram p) ≤ toffoliCount p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons i p ih =>
    cases i <;> simp_all [normalizeProgram, normalizeInstr, toffoliCount]
    split <;> simp_all [toffoliCount]
    exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem normalize_correctionWires (cs : List Correction) :
    correctionWires (cs.map normalizeCorrection) = correctionWires cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z t => simp [normalizeCorrection, correctionWires, ih]
    | CZ a b => by_cases hab : a = b <;> simp [normalizeCorrection, hab, correctionWires, ih]

theorem normalize_wires (p : Program) : wires (normalizeProgram p) = wires p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | CCX a b t => by_cases hab : a = b <;> simp_all [normalizeProgram, normalizeInstr, wires, Instr.wires]
    | measureX t c₀ c₁ =>
      simp only [normalizeProgram, List.map_cons, normalizeInstr, wires, Instr.wires,
        normalize_correctionWires]
      exact congrArg (_ ∪ ·) ih
    | X t => simpa only [normalizeProgram, List.map_cons, normalizeInstr, wires] using congrArg (_ ∪ ·) ih
    | CX c t => simpa only [normalizeProgram, List.map_cons, normalizeInstr, wires] using congrArg (_ ∪ ·) ih

theorem normalize_physical (p : Program)
    (h : ∀ i ∈ p, RecordedQuantum.PhysicalInstr (.gate i)) :
    ∀ i ∈ normalizeProgram p, instructionValid i := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact normalizeInstr_valid j (h j hj)


end ECDSAAdd.Baselines
end

-- source: ECDSAAdd/Baselines/SlotAlgebra.lean
noncomputable section

namespace ECDSAAdd.Baselines
open Challenge Arithmetic

@[simp] theorem gateSlots_nil : gateSlots [] = 0 := rfl
@[simp] theorem gateSlots_cons (i : Instr) (p : Program) :
    gateSlots (i :: p) = instructionSlots i + gateSlots p := rfl

@[simp] theorem gateSlots_flatMap {α : Type} (f : α → Program) (xs : List α) :
    gateSlots (xs.flatMap f) = (xs.map (fun x => gateSlots (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

 theorem xorConstant_gateSlots_le (r : List Wire) (k : Nat) :
    gateSlots (xorConstant r k) ≤ r.length := by
  induction r generalizing k with
  | nil => simp [xorConstant]
  | cons w ws ih =>
    simp only [xorConstant, gateSlots_append, List.length_cons]
    split <;> simp only [gateSlots_cons, gateSlots_nil, instructionSlots] <;> have := ih (k / 2) <;> omega

 theorem maskedConstant_gateSlots_le (c : Wire) (r : List Wire) (k : Nat) :
    gateSlots (maskedConstant c r k) ≤ r.length := by
  induction r generalizing k with
  | nil => simp [maskedConstant]
  | cons w ws ih =>
    simp only [maskedConstant, gateSlots_append, List.length_cons]
    split <;> simp only [gateSlots_cons, gateSlots_nil, instructionSlots] <;> have := ih (k / 2) <;> omega

@[simp] theorem copyRegister_gateSlots (c : Option Wire) (a b : List Wire) :
    gateSlots (copyRegister c a b) = min a.length b.length := by
  induction a generalizing b with
  | nil => simp [copyRegister]
  | cons a as ih =>
    cases b with
    | nil => simp [copyRegister]
    | cons b bs => cases c <;> simp [copyRegister, copyGate, gateSlots_cons, instructionSlots, ih, Nat.add_comm]

@[simp] theorem swapRegisters_gateSlots (c : Wire) (a b : List Wire) :
    gateSlots (swapRegisters c a b) = 3 * min a.length b.length := by
  simp [swapRegisters, Nat.min_comm]; omega

@[simp] theorem notRegister_gateSlots (r : List Wire) :
    gateSlots (notRegister r) = r.length := by
  induction r with
  | nil => rfl
  | cons w r ih =>
      change 1 + gateSlots (notRegister r) = r.length + 1
      omega

@[simp] theorem majority_gateSlots (a b c t : Wire) : gateSlots (majority a b c t) = 6 := rfl
@[simp] theorem eraseCarry_gateSlots (a b c t : Wire) : gateSlots (eraseCarry a b c t) = 4 := rfl
@[simp] theorem fullAdder_gateSlots (a b c o t : Wire) : gateSlots (fullAdder a b c o t) = 9 := rfl
@[simp] theorem rippleAdder_gateSlots (bs : List AddBit) (c : Wire) :
    gateSlots (rippleAdder bs c) = 13 * bs.length := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp [rippleAdder, ih]; omega

 theorem addInPlace_gateSlots_le (x y cs : List Wire) (c : Wire) :
    gateSlots (addInPlace x y cs c) ≤ 12 * x.length := by
  induction x, y, cs, c using addInPlace.induct with
  | case1 a a' as b b' bs d ds c ih =>
      simp only [addInPlace, gateSlots_append, majority_gateSlots, eraseCarry_gateSlots,
        gateSlots_cons, gateSlots_nil, instructionSlots, List.length_cons] at *
      omega
  | case2 a b cs c => simp [addInPlace, gateSlots_cons, instructionSlots]
  | case3 x y cs c h => simp [addInPlace]

 theorem subInPlace_gateSlots_le (x y cs : List Wire) (c : Wire) :
    gateSlots (subInPlace x y cs c) ≤ 12 * x.length + 2 * y.length := by
  have h := addInPlace_gateSlots_le x y cs c
  simp only [subInPlace, gateSlots_append, notRegister_gateSlots]; omega

@[simp] theorem eraseMask_gateSlots (c : Wire) (a b : List Wire) :
    gateSlots (eraseMask c a b) = 2 * min a.length b.length := by
  induction a generalizing b with
  | nil => simp [eraseMask]
  | cons a as ih =>
    cases b with
    | nil => simp [eraseMask]
    | cons b bs => simp [eraseMask, gateSlots_cons, instructionSlots, ih]; omega

 theorem compareChain_gateSlots_le (ctrl : Option Wire) (x y cs : List Wire) (c t : Wire) :
    gateSlots (compareChain ctrl x y cs c t) ≤ 10 * x.length + 2 := by
  induction x generalizing y cs c with
  | nil => cases y <;> cases cs <;> cases ctrl <;> simp [compareChain, flipBelow, gateSlots_cons, instructionSlots]
  | cons a as ih =>
    cases y with
    | nil => simp [compareChain]
    | cons b bs =>
      cases cs with
      | nil => simp [compareChain]
      | cons d ds =>
        have h := ih bs ds d
        simp only [compareChain, gateSlots_append, majority_gateSlots, eraseCarry_gateSlots, List.length_cons]
        omega

 theorem compareLt_gateSlots_le (ctrl : Option Wire) (x y cs : List Wire) (c t : Wire) :
    gateSlots (compareLt ctrl x y cs c t) ≤ 10 * x.length + 2 * y.length + 4 := by
  have h := compareChain_gateSlots_le ctrl x y cs c t
  simp only [compareLt, gateSlots_append, notRegister_gateSlots, List.length_cons]; omega







end ECDSAAdd.Baselines
end

-- source: ECDSAAdd/Baselines/SlotMapped.lean
noncomputable section

namespace ECDSAAdd.Baselines
open Arithmetic Challenge

@[simp] theorem rename_gateSlots (f : Wire → Wire) (p : Program) :
    gateSlots (renameProgram f p) = gateSlots p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simpa only [renameProgram, List.map_cons, renameInstr, gateSlots_cons,
      instructionSlots, List.length_map] using congrArg (_ + ·) ih

theorem mappedBit_gateSlots_le (b : MappedBit) (y c t : Wire) :
    gateSlots (mappedMajority b y c t) ≤ 8 ∧
    gateSlots (mappedEraseCarry b y c t) ≤ 6 ∧
    gateSlots (mappedSum b y c) ≤ 3 := by
  cases b with
  | mk w f => cases w <;> cases f <;>
      simp [mappedMajority, mappedEraseCarry, mappedSum, borrowMajority, eraseBorrow,
        gateSlots_cons, instructionSlots]

theorem mappedAdd_gateSlots_le (xs : List MappedBit) (ys cs : List Wire) (c : Wire) :
    gateSlots (mappedAdd xs ys cs c) ≤ 17*xs.length := by
  induction xs, ys, cs, c using mappedAdd.induct with
  | case1 b b' bs y y' ys d ds c ih =>
    simp only [List.length_cons] at ih
    have h := mappedBit_gateSlots_le b y c d
    simp only [mappedAdd, gateSlots_append, List.length_cons]
    omega
  | case2 b y cs c =>
    have h := (mappedBit_gateSlots_le b y c c).2.2
    simpa only [mappedAdd, List.length_singleton] using h.trans (by decide : 3 ≤ 17)
  | case3 xs ys cs c h => simp [mappedAdd]

theorem mappedConst_gateSlots_le (ctrl : Option Wire) (ys cs : List Wire) (c k : Nat) :
    gateSlots (mappedConstAdd ctrl ys cs c k) ≤ 17*ys.length := by
  simpa only [mappedConstAdd, mappedConstant_length] using
    mappedAdd_gateSlots_le (mappedConstant ctrl ys.length k) ys cs c

theorem eraseLt_gateSlots_le (xs ys cs : List Wire) (c t : Wire) :
    gateSlots (eraseLtChain xs ys cs c t) ≤ 14*xs.length := by
  induction xs, ys, cs, c, t using eraseLtChain.induct with
  | case1 a a' as b b' bs d ds c t ih =>
    simp only [List.length_cons] at ih
    simp only [eraseLtChain, gateSlots_append, borrowMajority, eraseBorrow, majority_gateSlots,
      eraseCarry_gateSlots, gateSlots_cons, gateSlots_nil, instructionSlots, List.length_cons]
    omega
  | case2 a b cs c t => simp [eraseLtChain, eraseBorrow, gateSlots_cons, instructionSlots]
  | case3 xs ys cs c t h => simp [eraseLtChain]

end ECDSAAdd.Baselines
end

-- source: ECDSAAdd/Baselines/SlotSignedInteger.lean
noncomputable section

namespace ECDSAAdd.Baselines
open Arithmetic Challenge

theorem signComplement_gateSlots (q : Wire) (xs : List Wire) :
    gateSlots (signComplement q xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [signComplement, List.map_cons, gateSlots_cons,
      instructionSlots, List.length_cons] at *; omega

theorem signedWord_gateSlots_le (q : Wire) (xs ys cs : List Wire) :
    gateSlots (signedAdd q xs ys cs) ≤ 14*xs.length ∧
    gateSlots (signedSub q xs ys cs) ≤ 14*xs.length+2*ys.length := by
  have h := addInPlace_gateSlots_le xs ys cs q
  simp only [signedAdd, signedSub, gateSlots_append, signComplement_gateSlots,
    notRegister_gateSlots]; omega

theorem signedRecord_gateSlots_le (sx sy q : Wire) (xs ys cs : List Wire) :
    gateSlots (signedRecord sx sy q xs ys cs) ≤ 14*xs.length+6 ∧
    gateSlots (signedUnrecord sx sy q xs ys cs) ≤ 14*xs.length+2*ys.length+6 := by
  have h := signedWord_gateSlots_le q xs ys cs
  simp only [signedRecord, signedUnrecord, skywalkSignToggle, gateSlots_append,
    gateSlots_cons, gateSlots_nil, instructionSlots]; omega

theorem narrowRecord_gateSlots_le (L : NarrowSignedRecordLayout) (n : Nat) :
    gateSlots (narrowSignedRecord L n) ≤ 14*L.x.length+L.y.length+6 ∧
    gateSlots (narrowSignedUnrecord L n) ≤ 14*L.x.length+3*L.y.length+6 := by
  have h := signedRecord_gateSlots_le L.sx L.sy L.q (L.x.take n) (L.y.take n) (L.carry.take (n-1))
  simp only [List.length_take] at h
  simp only [narrowSignedRecord,narrowSignedUnrecord,gateSlots_append,
    signComplement_gateSlots,List.length_drop]
  omega

theorem narrowTick_gateSlots_le (L : SkywalkIntegerLayout) (n : Nat) :
    gateSlots (narrowSkywalkTick L n) ≤ 3*L.ah.length+14*L.half.length+3*L.b.length+26 ∧
    gateSlots (narrowSkywalkUntick L n) ≤ 3*L.ah.length+14*L.half.length+3*L.b.length+26 := by
  have h := narrowRecord_gateSlots_le (narrowSkywalkRecordLayout L n) n
  have hx : (narrowSkywalkRecordLayout L n).x.length ≤ L.half.length+1 := by
    simp only [narrowSkywalkRecordLayout,NarrowSignedRecordLayout.x,NarrowSignedRecordLayout.xp,
      List.length_append,List.length_take,List.length_drop,List.length_singleton]; omega
  have hy : (narrowSkywalkRecordLayout L n).y.length ≤ L.b.length+1 := by
    simp only [narrowSkywalkRecordLayout,NarrowSignedRecordLayout.y,NarrowSignedRecordLayout.yp,
      List.length_append,List.length_take,List.length_drop,List.length_singleton]; omega
  have hm := Nat.min_le_left L.ah.length L.bh.length
  simp only [narrowSkywalkTick,narrowSkywalkUntick,skywalkRoute,skywalkSignedHalf,
    gateSlots_append,swapRegisters_gateSlots,gateSlots_cons,gateSlots_nil,instructionSlots]
  omega

end ECDSAAdd.Baselines
end

-- source: ECDSAAdd/Baselines/SlotNativeFirst.lean
noncomputable section

namespace ECDSAAdd.Baselines
open Arithmetic Challenge

theorem rotate_gateSlots_le (xs : List Wire) :
    gateSlots (rotateRight xs) ≤ 3*xs.length ∧ gateSlots (rotateLeft xs) ≤ 3*xs.length := by
  induction xs using List.twoStepInduction with
  | nil => simp [rotateRight,rotateLeft]
  | singleton x => simp [rotateRight,rotateLeft]
  | cons_cons x y xs ih ih' =>
    have ht := ih' y
    simp only [rotateRight,rotateLeft,gateSlots_append,swapBits,gateSlots_cons,
      gateSlots_nil,instructionSlots,List.length_cons] at *
    omega

theorem knownXor_gateSlots_le (b : MappedBit) (t : Wire) :
    gateSlots (KnownOutputAdder.xorBit b t) ≤ 2 := by
  cases b with
  | mk w f => cases w <;> cases f <;>
      simp [KnownOutputAdder.xorBit,gateSlots_cons,instructionSlots]

theorem knownAdder_gateSlots_le (xs ds : List MappedBit) (ys cs : List Wire) (c : Wire) :
    gateSlots (KnownOutputAdder.program xs ys ds cs c) ≤ 14*xs.length := by
  induction xs, ys, ds, cs, c using KnownOutputAdder.program.induct with
  | case1 b b' bs y y' ys d d' ds t ts c ih =>
    have h := mappedBit_gateSlots_le b y c t
    have h1 := knownXor_gateSlots_le b' t
    have h2 := knownXor_gateSlots_le d' t
    simp only [KnownOutputAdder.program,KnownOutputAdder.prepare,gateSlots_append,
      gateSlots_cons,gateSlots_nil,instructionSlots,List.length_cons] at *
    omega
  | case2 b y d cs c =>
    have h := (mappedBit_gateSlots_le b y c c).2.2
    simpa only [KnownOutputAdder.program,List.length_singleton] using h.trans (by decide : 3 ≤ 14)
  | case3 xs ys ds cs c h => simp [KnownOutputAdder.program]

theorem nativeFirst_gateSlots_le (w : Nat → Wire) :
    gateSlots (NativeFirstDirect.forward w) ≤ 10000 ∧
    gateSlots (NativeFirstKnown.inverse w) ≤ 10000 := by
  have hh := mappedAdd_gateSlots_le (NativeFirstDirect.hBits w false)
    (wireBlock w 4 253) (wireBlock w 1540 252) (w 1797)
  have hk (b : Bool) := mappedAdd_gateSlots_le (NativeFirstDirect.kBits w b)
    (wireBlock w 771 257) (wireBlock w 1540 256) (w 770)
  have hr := rotate_gateSlots_le (wireBlock w 770 258)
  have hn := knownAdder_gateSlots_le (NativeFirstDirect.hBits w true) (NativeFirstKnown.desired w)
    (wireBlock w 4 253) (wireBlock w 1540 252) (w 1797)
  simp only [NativeFirstDirect.hBits_length,NativeFirstDirect.kBits_length,wireBlock_length] at hh hk hn hr
  have hkf := hk false
  have hkt := hk true
  simp only [NativeFirstDirect.forward,NativeFirstKnown.inverse,NativeFirstKnown.hReceiver,
    sealedProgram_eq,NativeFirstDirect.hAdd,NativeFirstDirect.kAdd,NativeFirstDirect.lowCopy,
    NativeFirstDirect.inverseUnmiddle,NativeFirstDirect.inverseBack,gateSlots_append,
    copyRegister_gateSlots,wireBlock_length,gateSlots_cons,gateSlots_nil,instructionSlots]
  omega

end ECDSAAdd.Baselines
end

-- Public ecdsa.fail source ECDSAAdd.Arithmetic.ComparePhysical at a2af67c.
noncomputable section

namespace ECDSAAdd.Arithmetic
open RecordedQuantum

theorem flipBelow_physical (control : Option Wire) (top t : Wire)
    (ht : top ≠ t) (hc : ∀ c ∈ control, c ≠ t) : GatePhysical (flipBelow control top t) := by
  cases control with
  | none => simp [flipBelow,GatePhysical,PhysicalInstr,ProperGate,ht]
  | some c => simp [flipBelow,GatePhysical,PhysicalInstr,ProperGate,ht,hc c rfl]

theorem compareChain_physical (control : Option Wire) (x y carry : List Wire) (cin t : Wire)
    (hn : (t :: cin :: x ++ y ++ carry).Nodup)
    (hc : ∀ c ∈ control, c ≠ t) : GatePhysical (compareChain control x y carry cin t) := by
  induction x generalizing y carry cin with
  | nil =>
    cases y with
    | cons b ys => simp [compareChain,GatePhysical]
    | nil =>
      cases carry with
      | cons k ks => simp [compareChain,GatePhysical]
      | nil =>
        apply flipBelow_physical control cin t _ hc
        have ht : t ≠ cin := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
        exact Ne.symm ht
  | cons a xs ih =>
    cases y with
    | nil => simp [compareChain,GatePhysical]
    | cons b ys =>
      cases carry with
      | nil => simp [compareChain,GatePhysical]
      | cons k ks =>
        have hs : [a,b,cin,k].Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h := List.nodup_iff_count.mp hn q
          simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢; omega
        have ht : (t :: k :: xs ++ ys ++ ks).Nodup := by
          apply List.nodup_iff_count.mpr; intro q
          have h := List.nodup_iff_count.mp hn q
          simp only [List.count_cons,List.count_append] at h ⊢; omega
        simp only [compareChain,gatePhysical_append]
        exact ⟨⟨majority_physical _ _ _ _ hs,ih ys ks k ht⟩,eraseCarry_physical _ _ _ _⟩

theorem compareLt_physical (control : Option Wire) (x y carry : List Wire) (cin t : Wire)
    (hn : (t :: cin :: x ++ y ++ carry).Nodup)
    (hc : ∀ c ∈ control, c ≠ t) : GatePhysical (compareLt control x y carry cin t) := by
  simp only [compareLt,gatePhysical_append]
  exact ⟨⟨notRegister_physical _,compareChain_physical _ _ _ _ _ _ hn hc⟩,notRegister_physical _⟩


end ECDSAAdd.Arithmetic
-- ===== Measured five-trit codec =====
section

/-! A phase-corrected measured encoder and decoder for five legal trits.
The finite safety predicate checks each measurement correction on the actual
running bitmask, then lifts that check to every phase and record tape. -/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Frontier.MeasuredCodec5
open Arithmetic Challenge RecordedQuantum Baselines
def encode : Program := [
  .CX 5 4,
  .CX 4 5,
  .CX 4 3,
  .CX 3 4,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 4 1,
  .CX 1 4,
  .CX 4 1,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .X 0,
  .X 1,
  .CCX 0 1 2,
  .X 0,
  .X 1,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .CX 4 1,
  .CX 1 4,
  .CX 4 1,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 3 4,
  .CX 4 3,
  .CX 4 5,
  .CX 5 4,
  .CX 4 1,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 1 3,
  .CX 1 0,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 0 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .X 0,
  .CCX 0 1 2,
  .X 0,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 0 2,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 0,
  .CX 1 3,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 4 1,
  .CX 3 2,
  .CX 2 5,
  .CX 2 1,
  .CX 1 5,
  .CX 1 2,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .X 0,
  .X 1,
  .CCX 0 1 2,
  .X 0,
  .X 1,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .CX 1 2,
  .CX 1 5,
  .CX 2 1,
  .CX 2 5,
  .CX 3 2,
  .CX 2 3,
  .CX 4 3,
  .X 3,
  .CX 3 0,
  .CX 3 1,
  .measureX 3 [] [.CZ 4 2],
  .CX 0 2,
  .CX 1 2,
  .X 2,
  .CX 0 4,
  .CX 0 5,
  .CX 1 5,
  .X 5,
  .CX 0 2,
  .CX 2 0,
  .CX 0 2,
  .CX 1 2,
  .CX 2 1,
  .CX 1 2,
  .CX 3 4,
  .CX 4 3,
  .CX 3 4,
  .CX 4 5,
  .CX 5 4,
  .CX 4 5,
  .CX 6 8,
  .CCX 6 8 5,
  .CX 7 9,
  .CCX 5 9 7,
  .CX 7 9,
  .CX 5 9,
  .CX 5 6,
  .measureX 5 [] [.CZ 8 9],
  .CX 0 7,
  .CCX 6 7 0,
  .CX 0 7,
  .CX 3 8,
  .CCX 6 8 3,
  .CX 3 8,
  .CX 4 9,
  .CCX 6 9 4,
  .CX 4 9,
  .CX 6 0,
  .CX 6 3,
  .CX 6 4,
  .CCX 0 3 5,
  .measureX 6 [] [.CZ 5 4],
  .measureX 5 [] [.CZ 0 3],
  .CX 6 9,
  .CX 9 6,
  .CX 6 9]
def decode : Program := [
  .CX 6 9,
  .CX 9 6,
  .CX 6 9,
  .CCX 0 3 5,
  .CCX 5 4 6,
  .measureX 5 [] [.CZ 0 3],
  .CX 6 0,
  .CX 6 3,
  .CX 6 4,
  .CX 0 7,
  .CCX 6 7 0,
  .CX 0 7,
  .CX 3 8,
  .CCX 6 8 3,
  .CX 3 8,
  .CX 4 9,
  .CCX 6 9 4,
  .CX 4 9,
  .CCX 8 9 5,
  .CX 5 6,
  .CX 5 9,
  .CX 7 9,
  .CCX 5 9 7,
  .CX 7 9,
  .measureX 5 [] [.CZ 6 8],
  .CX 6 8,
  .CX 0 1,
  .CX 1 0,
  .CX 0 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 2,
  .CX 3 5,
  .CX 5 3,
  .CX 3 5,
  .CX 4 5,
  .CX 5 4,
  .CX 4 5,
  .CX 0 2,
  .CX 1 2,
  .X 2,
  .CX 0 4,
  .CX 0 5,
  .CX 1 5,
  .X 5,
  .CCX 4 2 3,
  .CX 3 0,
  .CX 3 1,
  .X 3,
  .CX 4 3,
  .CX 2 3,
  .CX 3 2,
  .CX 2 5,
  .CX 2 1,
  .CX 1 5,
  .CX 1 2,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .X 0,
  .X 1,
  .CCX 0 1 2,
  .X 0,
  .X 1,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .CX 1 2,
  .CX 1 5,
  .CX 2 1,
  .CX 2 5,
  .CX 3 2,
  .CX 4 1,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 1 3,
  .CX 1 0,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 0 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .X 0,
  .CCX 0 1 2,
  .X 0,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 0 2,
  .CX 2 1,
  .CX 1 2,
  .CX 2 1,
  .CX 1 0,
  .CX 1 3,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 4 3,
  .CX 3 4,
  .CX 4 3,
  .CX 4 1,
  .CX 5 4,
  .CX 4 5,
  .CX 4 3,
  .CX 3 4,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 4 1,
  .CX 1 4,
  .CX 4 1,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .X 0,
  .X 1,
  .CCX 0 1 2,
  .X 0,
  .X 1,
  .CX 3 0,
  .CX 0 3,
  .CX 3 0,
  .CX 4 1,
  .CX 1 4,
  .CX 4 1,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 3 4,
  .CX 4 3,
  .CX 4 5,
  .CX 5 4]
def pair (a b : Wire) (s : BasisState) : Nat := (s a).toNat+2*(s b).toNat

def legal (s : BasisState) : Prop := ∀i<5,pair (2*i) (2*i+1) s<3

theorem support_exact : wires encode=Finset.range 10 ∧ wires decode=Finset.range 10 := by decide

theorem support : wires encode⊆Finset.range 10 ∧ wires decode⊆Finset.range 10 := by decide

private def physicalBool : Instr→Bool
  | .X _ => true
  | .CX a b => decide (a≠b)
  | .CCX a b c => decide (a≠b ∧ a≠c ∧ b≠c)
  | .measureX _ _ _ => true

private theorem physicalBool_spec (i : Instr) (h : physicalBool i=true) : PhysicalInstr (.gate i) := by
  cases i <;> simp_all [physicalBool,PhysicalInstr,ProperGate]

private theorem physical_of_all (p : Program) (h : p.all physicalBool=true) : GatePhysical p := by
  intro i hi
  exact physicalBool_spec i ((List.all_eq_true.mp h) i hi)

theorem physical : GatePhysical encode ∧ GatePhysical decode :=
  ⟨physical_of_all encode (by decide),physical_of_all decode (by decide)⟩

theorem counts : toffoliCount encode=9 ∧ measurementCount encode=4 ∧
    toffoliCount decode=11 ∧ measurementCount decode=2 := by decide

theorem slots : gateSlots encode=142 ∧ gateSlots decode=140 := by decide

/-- Bitmask view of a basis state. -/
def bitsOf (x : Nat) : BasisState := fun q => x.testBit q

theorem bitsOf_flip (x t : Nat) : bitsOf (x ^^^ 2^t) = writeBit (bitsOf x) t (!x.testBit t) := by
  funext q
  by_cases h : q = t
  · subst h
    simp [bitsOf, writeBit, Nat.testBit_xor]
  · simp [bitsOf, writeBit, Function.update_of_ne h, Nat.testBit_xor, Ne.symm h]

theorem bitsOf_keep (x t : Nat) : writeBit (bitsOf x) t (x.testBit t) = bitsOf x := by
  funext q
  by_cases h : q = t
  · subst h; simp [bitsOf, writeBit]
  · simp [writeBit, Function.update_of_ne h]

def clear (x t : Nat) : Nat := if x.testBit t then x ^^^ 2^t else x

theorem bitsOf_clear (x t : Nat) : bitsOf (clear x t)=writeBit (bitsOf x) t false := by
  unfold clear
  cases h : x.testBit t
  · simpa only [h,Bool.false_eq_true,if_false] using (bitsOf_keep x t).symm
  · simpa only [h,if_true,Bool.not_true] using bitsOf_flip x t

def corrSim : List Correction → Bool → Nat → Bool
  | [], ph, _ => ph
  | .Z t::cs, ph, x => corrSim cs (ph ^^ x.testBit t) x
  | .CZ a b::cs, ph, x => corrSim cs (ph ^^ (x.testBit a && x.testBit b)) x

def sim : Program → List Bool → Bool → Nat → Bool × Nat
  | [], _, ph, x => (ph,x)
  | .X t::p, m, ph, x => sim p m ph (x ^^^ 2^t)
  | .CX c t::p, m, ph, x => sim p m ph (if x.testBit c then x ^^^ 2^t else x)
  | .CCX a b t::p, m, ph, x => sim p m ph (if x.testBit a && x.testBit b then x ^^^ 2^t else x)
  | .measureX t cs0 cs1::p, m, ph, x => sim p m.tail
      (corrSim (if m.headD false then cs1 else cs0) (ph ^^ (m.headD false && x.testBit t)) (clear x t))
      (clear x t)

theorem correct_sim (cs : List Correction) (ph : Bool) (x : Nat) :
    correct cs ⟨ph,bitsOf x⟩=⟨corrSim cs ph x,bitsOf x⟩ := by
  induction cs generalizing ph with
  | nil => rfl
  | cons c cs ih => cases c <;> simp only [correct,corrSim,bitsOf] <;> exact ih _

theorem run_sim (p : Program) (m : List Bool) (ph : Bool) (x : Nat) :
    run p m ⟨ph,bitsOf x⟩=⟨(sim p m ph x).1,bitsOf (sim p m ph x).2⟩ := by
  induction p generalizing x m ph with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t =>
      simp only [run,sim]
      rw [show (!bitsOf x t) = !x.testBit t from rfl,←bitsOf_flip]
      exact ih _ _ _
    | CX c t =>
      simp only [run,sim]
      cases hc : x.testBit c
      · rw [show (bitsOf x t ^^ bitsOf x c)=x.testBit t by simp [bitsOf,hc],bitsOf_keep]
        simpa only [hc,Bool.false_eq_true,if_false] using ih m ph x
      · rw [show (bitsOf x t ^^ bitsOf x c)=!x.testBit t by simp [bitsOf,hc],←bitsOf_flip]
        simpa only [hc,if_true] using ih m ph (x ^^^ 2^t)
    | CCX a b t =>
      simp only [run,sim]
      cases hc : (x.testBit a && x.testBit b)
      · rw [show (bitsOf x t ^^ (bitsOf x a && bitsOf x b))=x.testBit t by simp [bitsOf,hc],bitsOf_keep]
        simpa only [hc,Bool.false_eq_true,if_false] using ih m ph x
      · rw [show (bitsOf x t ^^ (bitsOf x a && bitsOf x b))= !x.testBit t by simp [bitsOf,hc],←bitsOf_flip]
        simpa only [hc,if_true] using ih m ph (x ^^^ 2^t)
    | measureX t cs0 cs1 =>
      simp only [run,sim,measureAndCorrect]
      rw [←bitsOf_clear,correct_sim]
      exact ih _ _ _

def pack10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Nat :=
  b0.toNat+2*b1.toNat+4*b2.toNat+8*b3.toNat+16*b4.toNat+32*b5.toNat+64*b6.toNat+
    128*b7.toNat+256*b8.toNat+512*b9.toNat

def raw (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : BasisState := fun q =>
  if q=0 then b0 else if q=1 then b1 else if q=2 then b2 else if q=3 then b3 else
  if q=4 then b4 else if q=5 then b5 else if q=6 then b6 else if q=7 then b7 else
  if q=8 then b8 else if q=9 then b9 else false

theorem pack10_bits : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, ∀ q<10,
    (pack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).testBit q=raw b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 q := by
  decide +kernel

theorem pack10_lt : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    pack10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9<1024 := by
  decide +kernel

def legalNat (x : Nat) : Bool :=
  !(x.testBit 0 && x.testBit 1) && !(x.testBit 2 && x.testBit 3) && !(x.testBit 4 && x.testBit 5) &&
    !(x.testBit 6 && x.testBit 7) && !(x.testBit 8 && x.testBit 9)

def bitStep : Instr → Nat → Nat
  | .X t, x => x ^^^ 2^t
  | .CX c t, x => if x.testBit c then x ^^^ 2^t else x
  | .CCX a b t, x => if x.testBit a && x.testBit b then x ^^^ 2^t else x
  | .measureX t _ _, x => clear x t

def bitRun : Program → Nat → Nat
  | [], x => x
  | i::p, x => bitRun p (bitStep i x)

def safeStep : Instr → Nat → Bool
  | .measureX t c0 c1, x =>
      (corrSim c0 false (clear x t)==false) && (corrSim c1 false (clear x t)==x.testBit t)
  | _, _ => true

def safe : Program → Nat → Bool
  | [], _ => true
  | i::p, x => safeStep i x && safe p (bitStep i x)

theorem corrSim_xor (cs : List Correction) (ph : Bool) (x : Nat) :
    corrSim cs ph x=(ph ^^ corrSim cs false x) := by
  induction cs generalizing ph with
  | nil => simp [corrSim]
  | cons c cs ih =>
    cases c <;> simp only [corrSim] <;>
      rw [ih,ih (false ^^ _)] <;> simp [Bool.xor_assoc]

theorem sim_safe (p : Program) (x : Nat) (h : safe p x=true) (m : List Bool) (ph : Bool) :
    sim p m ph x=(ph,bitRun p x) := by
  induction p generalizing x m ph with
  | nil => rfl
  | cons i p ih =>
    have hh : safeStep i x=true ∧ safe p (bitStep i x)=true := by
      simpa only [safe,Bool.and_eq_true] using h
    cases i with
    | X t => exact ih _ hh.2 _ _
    | CX c t => exact ih _ hh.2 _ _
    | CCX a b t => exact ih _ hh.2 _ _
    | measureX t c0 c1 =>
      have hs : corrSim c0 false (clear x t)=false ∧ corrSim c1 false (clear x t)=x.testBit t := by
        simpa only [safeStep,Bool.and_eq_true,beq_iff_eq] using hh.1
      have neutral : corrSim (if m.headD false then c1 else c0)
          (ph ^^ (m.headD false && x.testBit t)) (clear x t)=ph := by
        cases hm : m.headD false
        · simp only [hm,Bool.false_eq_true,if_false,Bool.false_and,Bool.xor_false]
          rw [corrSim_xor,hs.1]; simp
        · simp only [hm,if_true,Bool.true_and]
          rw [corrSim_xor,hs.2]; simp [Bool.xor_assoc]
      simp only [sim,neutral]
      exact ih _ hh.2 _ _

theorem finite_encode : ∀ x<1024, legalNat x=true →
    safe encode x=true ∧ (bitRun encode x).testBit 5=false ∧ (bitRun encode x).testBit 9=false := by
  decide +kernel

theorem finite_decode : ∀ x<1024, legalNat x=true →
    safe decode (bitRun encode x)=true ∧ bitRun decode (bitRun encode x)=x := by
  decide +kernel
private theorem pair_false (a b : Bool) (h : a.toNat+2*b.toNat<3) : (a && b)=false := by
  cases a <;> cases b <;> simp_all

theorem local_word (s : State) (h : legal s.basis) :
    ∃ x, x<1024 ∧ legalNat x=true ∧ ∀q∈Finset.range 10,s.basis q=bitsOf x q := by
  let x := pack10 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4)
      (s.basis 5) (s.basis 6) (s.basis 7) (s.basis 8) (s.basis 9)
  have tb (q : Nat) (hq : q<10) : x.testBit q=s.basis q := by
    rw [show x=pack10 (s.basis 0) (s.basis 1) (s.basis 2) (s.basis 3) (s.basis 4)
      (s.basis 5) (s.basis 6) (s.basis 7) (s.basis 8) (s.basis 9) from rfl,
      pack10_bits _ _ _ _ _ _ _ _ _ _ q hq]
    interval_cases q <;> simp [raw]
  have l0 := pair_false _ _ (h 0 (by decide))
  have l1 := pair_false _ _ (h 1 (by decide))
  have l2 := pair_false _ _ (h 2 (by decide))
  have l3 := pair_false _ _ (h 3 (by decide))
  have l4 := pair_false _ _ (h 4 (by decide))
  refine ⟨x,pack10_lt _ _ _ _ _ _ _ _ _ _,?_,fun q hq => (tb q (Finset.mem_range.mp hq)).symm⟩
  simp only [legalNat,tb 0 (by decide),tb 1 (by decide),tb 2 (by decide),tb 3 (by decide),
    tb 4 (by decide),tb 5 (by decide),tb 6 (by decide),tb 7 (by decide),tb 8 (by decide),
    tb 9 (by decide),l0,l1,l2,l3,l4,Bool.not_false,Bool.and_true]

theorem encode_correct (s : State) (m : List Bool) (h : legal s.basis) :
    (run encode m s).phase=s.phase ∧ (run encode m s).basis 5=false ∧ (run encode m s).basis 9=false := by
  obtain ⟨x,hx,lx,hb⟩ := local_word s h
  have agree := pool_run_agrees encode (Finset.range 10) support.1 m s ⟨s.phase,bitsOf x⟩ rfl hb
  have finite := finite_encode x hx lx
  have modeled := run_sim encode m s.phase x
  rw [sim_safe encode x finite.1 m s.phase] at modeled
  refine ⟨agree.1.trans ?_,(agree.2 5 (by decide)).trans ?_,(agree.2 9 (by decide)).trans ?_⟩
  · rw [modeled]
  · rw [modeled]; exact finite.2.1
  · rw [modeled]; exact finite.2.2


theorem roundtrip (s : State) (mE mD : List Bool) (h : legal s.basis) :
    run decode mD (run encode mE s)=s := by
  obtain ⟨x,hx,lx,hb⟩ := local_word s h
  let t : State := ⟨s.phase,bitsOf x⟩
  have pp := pool_run_agrees encode (Finset.range 10) support.1 mE s t rfl hb
  have dd := pool_run_agrees decode (Finset.range 10) support.2 mD
    (run encode mE s) (run encode mE t) pp.1 pp.2
  have localInv : run decode mD (run encode mE t)=t := by
    have fe := finite_encode x hx lx
    have fd := finite_decode x hx lx
    dsimp only [t]
    rw [run_sim,sim_safe encode x fe.1,run_sim,sim_safe decode _ fd.1,fd.2]
  apply State.extensionality
  · have hp := congrArg State.phase localInv
    exact dd.1.trans hp
  · funext q
    by_cases hq : q∈Finset.range 10
    · exact (dd.2 q hq).trans ((congrArg (fun st : State => st.basis q) localInv).trans (hb q hq).symm)
    · exact (run_preserves_outside decode mD (run encode mE s) q (fun h => hq (support.2 h))).trans
        (run_preserves_outside encode mE s q (fun h => hq (support.1 h)))
/-- Only the ten declared local ports are mapped. -/
def label (f : Fin 10→Wire) (q : Wire) : Wire := if h:q<10 then f ⟨q,h⟩ else q

def encodeAt (f : Fin 10→Wire) : Program := renameProgram (label f) encode
def decodeAt (f : Fin 10→Wire) : Program := renameProgram (label f) decode
def legalAt (f : Fin 10→Wire) (s : BasisState) : Prop := legal (fun q => s (label f q))

private theorem label_inj (f : Fin 10→Wire) (hf : Function.Injective f) :
    ∀a∈Finset.range 10,∀b∈Finset.range 10,label f a=label f b → a=b := by
  intro a ha b hb e
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  have eq : f ⟨a,ha'⟩=f ⟨b,hb'⟩ := by simpa only [label,dif_pos ha',dif_pos hb'] using e
  exact congrArg Fin.val (hf eq)

private theorem label_image (f : Fin 10→Wire) :
    (Finset.range 10).image (label f)=Finset.univ.image f := by
  ext q
  simp only [Finset.mem_image,Finset.mem_range,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,hi⟩,by simpa only [label,dif_pos hi] using e⟩
  · rintro ⟨i,e⟩
    exact ⟨i.val,i.isLt,by simpa only [label,dif_pos i.isLt] using e⟩

theorem supportAt_exact (f : Fin 10→Wire) :
    wires (encodeAt f)=Finset.univ.image f ∧ wires (decodeAt f)=Finset.univ.image f := by
  simp only [encodeAt,decodeAt,renameProgram_support,support_exact.1,support_exact.2,label_image]
  exact ⟨trivial,trivial⟩

theorem supportAt (f : Fin 10→Wire) :
    wires (encodeAt f)⊆Finset.univ.image f ∧ wires (decodeAt f)⊆Finset.univ.image f := by
  rw [(supportAt_exact f).1,(supportAt_exact f).2]
  exact ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩

theorem site_mem (f : Fin 10→Wire) (i : Fin 10) : f i∈wires (encodeAt f) := by
  rw [(supportAt_exact f).1]
  exact Finset.mem_image_of_mem f (Finset.mem_univ i)

theorem countsAt (f : Fin 10→Wire) : toffoliCount (encodeAt f)=9 ∧ measurementCount (encodeAt f)=4 ∧
    toffoliCount (decodeAt f)=11 ∧ measurementCount (decodeAt f)=2 := by
  simpa only [encodeAt,decodeAt,(renameProgram_counts (label f) encode).1,
    (renameProgram_counts (label f) encode).2,(renameProgram_counts (label f) decode).1,
    (renameProgram_counts (label f) decode).2] using counts

theorem slotsAt (f : Fin 10→Wire) : gateSlots (encodeAt f)=142 ∧ gateSlots (decodeAt f)=140 := by
  simpa only [encodeAt,decodeAt,rename_gateSlots] using slots

theorem physicalAt (f : Fin 10→Wire) (hf : Function.Injective f) :
    GatePhysical (encodeAt f) ∧ GatePhysical (decodeAt f) := by
  exact ⟨gatePhysical_rename_support _ _
    (fun a ha b hb e => label_inj f hf a (support.1 ha) b (support.1 hb) e) physical.1,
    gatePhysical_rename_support _ _
    (fun a ha b hb e => label_inj f hf a (support.2 ha) b (support.2 hb) e) physical.2⟩

theorem encodeAt_correct (f : Fin 10→Wire) (hf : Function.Injective f)
    (s : State) (m : List Bool) (h : legalAt f s.basis) :
    (run (encodeAt f) m s).phase=s.phase ∧
    (run (encodeAt f) m s).basis (f 5)=false ∧ (run (encodeAt f) m s).basis (f 9)=false := by
  let t : State := ⟨s.phase,fun q => s.basis (label f q)⟩
  have localResult := encode_correct t m h
  have placed := run_rename_pool (label f) (Finset.range 10) (label_inj f hf) encode
    support.1 m t s rfl (fun _ _ => rfl)
  refine ⟨placed.1.trans localResult.1,?_,?_⟩
  · have e := (placed.2 5 (by decide)).trans localResult.2.1
    simpa only [label,dif_pos (show 5<10 by decide)] using e
  · have e := (placed.2 9 (by decide)).trans localResult.2.2
    simpa only [label,dif_pos (show 9<10 by decide)] using e

theorem legalAt_iff (f : Fin 10→Wire) (s : BasisState) : legalAt f s ↔
    ∀i : Fin 5,(s (f ⟨2*i.val,by omega⟩) && s (f ⟨2*i.val+1,by omega⟩))=false := by
  have key (a b : Bool) : a.toNat+2*b.toNat<3 ↔ (a&&b)=false := by cases a <;> cases b <;> decide
  constructor
  · intro h i
    apply (key _ _).mp
    simpa only [pair,label,dif_pos (show 2*i.val<10 by omega),
      dif_pos (show 2*i.val+1<10 by omega)] using h i.val i.isLt
  · intro h
    change ∀i<5,pair (2*i) (2*i+1) (fun q => s (label f q))<3
    intro i hi
    have hb0 : 2*i<10 := Nat.mul_lt_mul_of_pos_left hi (by decide : 0<2)
    have hle : 2*i+2≤10 := by
      simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hi)
    have hb1 : 2*i+1<10 := Nat.lt_of_lt_of_le (Nat.lt_succ_self (2*i+1)) hle
    have k := (key _ _).mpr (h ⟨i,hi⟩)
    simpa only [pair,label,dif_pos hb0,dif_pos hb1] using k

theorem encodeAt_phase (f : Fin 10→Wire) (hf : Function.Injective f)
    (s : State) (m : List Bool) (h : legalAt f s.basis) : (run (encodeAt f) m s).phase=s.phase :=
  (encodeAt_correct f hf s m h).1

theorem encodeAt_independent (f : Fin 10→Wire) (hf : Function.Injective f)
    (s : State) (m n : List Bool) (h : legalAt f s.basis) :
    run (encodeAt f) m s=run (encodeAt f) n s := by
  apply State.extensionality
  · exact (encodeAt_phase f hf s m h).trans (encodeAt_phase f hf s n h).symm
  · exact run_basis_records _ s s m n rfl

theorem roundtripAt (f : Fin 10→Wire) (hf : Function.Injective f)
    (s : State) (mE mD : List Bool) (h : legalAt f s.basis) :
    run (decodeAt f) mD (run (encodeAt f) mE s)=s := by
  let t : State := ⟨s.phase,fun q => s.basis (label f q)⟩
  have pe := run_rename_pool (label f) (Finset.range 10) (label_inj f hf) encode
    support.1 mE t s rfl (fun _ _ => rfl)
  have pd := run_rename_pool (label f) (Finset.range 10) (label_inj f hf) decode
    support.2 mD (run encode mE t) (run (encodeAt f) mE s) pe.1.symm
    (fun q hq => (pe.2 q hq).symm)
  have inv := roundtrip t mE mD h
  apply State.extensionality
  · have hp := congrArg State.phase inv
    exact pd.1.trans hp
  · funext q
    by_cases hq : q∈Finset.univ.image f
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      have eq := (pd.2 i.val (Finset.mem_range.mpr i.isLt)).trans
        (congrArg (fun st : State => st.basis i.val) inv)
      simpa only [t,label,dif_pos i.isLt] using eq
    · exact (run_preserves_outside (decodeAt f) mD (run (encodeAt f) mE s) q
        (fun used => hq ((supportAt f).2 used))).trans
        (run_preserves_outside (encodeAt f) mE s q (fun used => hq ((supportAt f).1 used)))

end ECDSAAdd.Frontier.MeasuredCodec5

end

-- ===== ECDSAAdd.Submission.Entrant.History5 =====
section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Frontier.History5
open Arithmetic Secp256k1
attribute [local irreducible] run wires toffoliCount measurementCount

def historyId (start : Nat) (q : Fin 10) : Nat :=
  if q.val%2=0 then start+q.val/2 else 1028+start+q.val/2

def historyMap (w : Nat → Wire) (start : Nat) : Fin 10 → Wire := fun q => w (historyId start q)

theorem historyId_region (start : Nat) (hs : start+5≤512) (q : Fin 10) :
    historyId start q<512 ∨ (1028≤historyId start q ∧ historyId start q<1540) := by
  have hq := q.isLt
  unfold historyId
  split <;> omega

theorem historyId_bound (start : Nat) (hs : start+5≤512) (q : Fin 10) : historyId start q<1798 := by
  have h := historyId_region start hs q
  omega

theorem historyMap_injective (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (start : Nat) (hs : start+5≤512) : Function.Injective (historyMap w start) := by
  intro a b eq
  have ids := skywalkPool_index_inj w hn _ _
    (historyId_bound start hs a) (historyId_bound start hs b) eq
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  unfold historyId at ids
  split_ifs at ids <;> omega





def encode (w : Nat → Wire) (start : Nat) : Program := MeasuredCodec5.encodeAt (historyMap w start)
def decode (w : Nat → Wire) (start : Nat) : Program := MeasuredCodec5.decodeAt (historyMap w start)

theorem encode_counts (w : Nat → Wire) (start : Nat) :
    toffoliCount (encode w start)=9 ∧ measurementCount (encode w start)=4 := by
  have h := MeasuredCodec5.countsAt (historyMap w start)
  exact ⟨h.1,h.2.1⟩

theorem decode_counts (w : Nat → Wire) (start : Nat) :
    toffoliCount (decode w start)=11 ∧ measurementCount (decode w start)=2 := by
  have h := MeasuredCodec5.countsAt (historyMap w start)
  exact h.2.2

theorem encode_phase (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (start : Nat) (hs : start+5≤512) (s : State) (m : List Bool)
    (legal : MeasuredCodec5.legalAt (historyMap w start) s.basis) :
    (run (encode w start) m s).phase=s.phase :=
  MeasuredCodec5.encodeAt_phase _ (historyMap_injective w hn start hs) s m legal






theorem encode_physical (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (start : Nat) (hs : start+5≤512) : GatePhysical (encode w start) :=
  (MeasuredCodec5.physicalAt _ (historyMap_injective w hn start hs)).1

theorem decode_physical (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (start : Nat) (hs : start+5≤512) : GatePhysical (decode w start) :=
  (MeasuredCodec5.physicalAt _ (historyMap_injective w hn start hs)).2

theorem codec_slots (w : Nat → Wire) (start : Nat) :
    Challenge.gateSlots (encode w start)=142 ∧ Challenge.gateSlots (decode w start)=140 :=
  MeasuredCodec5.slotsAt _

theorem history_gate_mem (w : Nat → Wire) (start : Nat) (p : Program)
    (hp : p=encode w start ∨ p=decode w start) (q : Wire) (hq : q∈wires p) :
    ∃i:Fin 10,q=historyMap w start i := by
  have sub := MeasuredCodec5.supportAt (historyMap w start)
  have member : q∈Finset.univ.image (historyMap w start) := by
    rcases hp with rfl|rfl
    · exact sub.1 hq
    · exact sub.2 hq
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp member
  exact ⟨i,eq.symm⟩

theorem history_site_mem (w : Nat → Wire) (start : Nat) (q : Fin 10) :
    historyMap w start q∈wires (encode w start) := MeasuredCodec5.site_mem _ q

end ECDSAAdd.Frontier.History5

end


namespace ECDSAAdd.Frontier
private instance instNeZeroNatP : NeZero ECDSAAdd.p := ⟨by decide⟩
end ECDSAAdd.Frontier
namespace ECDSAAdd.Arithmetic.MappedCompressed.LaneA
open Arithmetic MappedCompressed
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem lane_logical_shared_nodup : (skywalkSharedWires base).Nodup := by
  apply List.Nodup.map_on
  · intro a _ b _ eq; exact base_injective eq
  · exact List.nodup_range'

private theorem lane_logical_scalar_outside (i : Nat) (hi : 2314 ≤ i) :
    base i ∉ skywalkSharedWires base := by
  intro member
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp member
  simp only [List.mem_range'_1] at hj
  have same := base_injective eq
  omega

private theorem lane_logical_selectors_outside :
    ∀ q∈[base 2400,base 2409,base 2410],q∉skywalkSharedWires base := by
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  all_goals exact lane_logical_scalar_outside _ (by omega)

private theorem arith_mem (w : Nat → Wire) (start len j : Nat)
    (hlo : start ≤ j) (hhi : j < start+len) : w j ∈ wireBlock w start len :=
  List.mem_map.mpr ⟨j, by simp only [List.mem_range'_1]; omega, rfl⟩

/-- Fixed logical template layout; only pure labels are checked here.
The actual recorded tape, not its numerical contents, supplies the layout. -/
private theorem lane_logical_mixed_layout :
    MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base) := by
  have scalar : [base 2400,base 2409,base 2410].Nodup := by simp [base]
  have disjoint : [base 2400,base 2409,base 2410].Disjoint (skywalkSharedWires base) :=
    List.disjoint_left.mpr (fun q hq => lane_logical_selectors_outside q hq)
  have hall := List.nodup_append'.mpr ⟨scalar,lane_logical_shared_nodup,disjoint⟩
  have unused : skywalkSharedUnused base⊆skywalkSharedWires base := by
    intro q hq
    simp only [skywalkSharedUnused,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals exact arith_mem base 0 2314 _ (by omega) (by omega)
  apply mixedTranscriptTape_layout
  intro r hr
  have pair := (List.nodup_cons.mp (skywalkShared_tape_layout base lane_logical_shared_nodup
    (base 2400) (lane_logical_selectors_outside _ (by simp)) r hr)).2
  have sub : (r.2::r.1::(skywalkSharedField base).wires)⊆skywalkSharedWires base := by
    intro q hq
    rcases List.mem_cons.mp hq with eq|hq
    · subst q; exact (retained_tape_subset_shared base r hr).2
    rcases List.mem_cons.mp hq with eq|hq
    · subst q; exact (retained_tape_subset_shared base r hr).1
    · exact retained_field_subset_shared base hq
  constructor
  · exact lane_logical_shared_nodup
  · apply List.nodup_iff_count.mpr
    intro q
    have hh := List.nodup_iff_count.mp hall q
    have hp := List.nodup_iff_count.mp pair q
    have hle : (r.2::r.1::(skywalkSharedField base).wires).count q≤
        (skywalkSharedWires base).count q := by
      by_cases hm : q∈r.2::r.1::(skywalkSharedField base).wires
      · have positive := List.count_pos_iff.mpr (sub hm); omega
      · rw [List.count_eq_zero.mpr hm]; omega
    simp only [List.count_append,List.count_cons,List.count_nil] at hh hp hle ⊢
    omega
  · exact fun h => lane_logical_selectors_outside _ (by simp) (fusedSharedSites_subset base h)
  · exact fun h => lane_logical_selectors_outside _ (by simp) (unused h)
  · exact fun h => lane_logical_selectors_outside _ (by simp) (unused h)

theorem laneLogical_config :
    (skywalkSharedWires base).Nodup ∧
    (∀q∈[base 2400,base 2409,base 2410],q∉skywalkSharedWires base) ∧
    MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base) :=
  ⟨lane_logical_shared_nodup,lane_logical_selectors_outside,lane_logical_mixed_layout⟩

end
end ECDSAAdd.Arithmetic.MappedCompressed.LaneA
-- ===== ForwardSignRepair =====

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Frontier.W
open Arithmetic

/-- Replace the final routed sign pair with an X measurement and correction. -/
def signRepair (a b g t : Wire) : Program :=
  [.CX a b, .measureX a [] [.CZ g b], .CX b a, .CX a b, .CX t b, .CX t a]

theorem signRepair_counts (a b g t : Wire) :
    toffoliCount (signRepair a b g t) = 0 ∧
    measurementCount (signRepair a b g t) = 1 := by
  simp [signRepair, toffoliCount, measurementCount]

/-- The two inputs encode at most one negative rail; the routed odd bit
provides the sign of the routed second rail. -/
theorem signRepair_eq (a b g c t : Wire)
    (hab : a ≠ b) (hag : a ≠ g) (hat : a ≠ t)
    (hbg : b ≠ g) (hbt : b ≠ t) (hct : c ≠ t)
    (hca : c ≠ a) (hcb : c ≠ b) (hgt : g ≠ t)
    (s : State) (m : List Bool) (neg : Bool)
    (ha : s.basis a = (s.basis g && neg))
    (hb : s.basis b = (!s.basis g && neg))
    (ht : s.basis t = if s.basis c then s.basis a else s.basis b) :
    run (signRepair a b g t) m s = run (swapRegisters c [a] [b]) [] s := by
  have hba := hab.symm
  have hga := hag.symm
  have hgb := hbg.symm
  have hta := hat.symm
  have htb := hbt.symm
  have htc := hct.symm
  have hac := hca.symm
  have hbc := hcb.symm
  have htg := hgt.symm
  apply State.extensionality
  · cases hg : s.basis g <;> cases hn : neg <;> cases hc : s.basis c <;>
      cases hm : m.headD false <;>
      simp_all [signRepair, swapRegisters, copyRegister, copyGate, run, measureAndCorrect,
        correct, writeBit]
  · funext q
    by_cases hqa : q = a
    · subst q
      cases hg : s.basis g <;> cases hn : neg <;> cases hc : s.basis c <;>
        cases hm : m.headD false <;>
        simp_all [signRepair, swapRegisters, copyRegister, copyGate, run, measureAndCorrect,
          correct, writeBit]
    · by_cases hqb : q = b
      · subst q
        cases hg : s.basis g <;> cases hn : neg <;> cases hc : s.basis c <;>
          cases hm : m.headD false <;>
          simp_all [signRepair, swapRegisters, copyRegister, copyGate, run, measureAndCorrect,
            correct, writeBit]
      · cases hm : m.headD false <;>
          simp_all [signRepair, swapRegisters, copyRegister, copyGate, run, measureAndCorrect,
            correct, writeBit]


/-- A register-wide controlled swap can be factored into the lower bank
and its independent final pair. -/
theorem swap_last_eq (c a b : Wire) (xs ys : List Wire)
    (hlen : xs.length = ys.length)
    (hnd : (c::a::b::(xs++ys)).Nodup) (s : State) :
    run (swapRegisters c (xs++[a]) (ys++[b])) [] s =
      run (swapRegisters c [a] [b]) [] (run (swapRegisters c xs ys) [] s) := by
  have hfull : (c::((xs++[a])++(ys++[b]))).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp hnd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have hlow : (c::(xs++ys)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp hnd q
    simp only [List.count_cons,List.count_append] at h ⊢
    omega
  have hpair : (c::([a]++[b])).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp hnd q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have away (q : Wire) (hq : q = c ∨ q = a ∨ q = b) : q ∉ xs ∧ q ∉ ys := by
    constructor <;> intro hm
    all_goals
      have h := List.nodup_iff_count.mp hnd q
      have hp := List.count_pos_iff.mpr hm
      simp only [List.count_cons,List.count_append] at h
      rcases hq with rfl|rfl|rfl <;> simp only [beq_self_eq_true,if_true] at h <;> omega
  let t := run (swapRegisters c xs ys) [] s
  let u := run (swapRegisters c [a] [b]) [] t
  let v := run (swapRegisters c (xs++[a]) (ys++[b])) [] s
  have low := swapRegisters_correct c xs ys hlen hlow s []
  have pair := swapRegisters_correct c [a] [b] (by simp) hpair t []
  have full := swapRegisters_correct c (xs++[a]) (ys++[b]) (by simp [hlen]) hfull s []
  have tc : t.basis c = s.basis c := low.2.1 c (away c (by simp)).1 (away c (by simp)).2
  have ta : t.basis a = s.basis a := low.2.1 a (away a (by simp)).1 (away a (by simp)).2
  have tb : t.basis b = s.basis b := low.2.1 b (away b (by simp)).1 (away b (by simp)).2
  have lx : regValue xs t.basis = if s.basis c then regValue ys s.basis else regValue xs s.basis := low.2.2.1
  have ly : regValue ys t.basis = if s.basis c then regValue xs s.basis else regValue ys s.basis := low.2.2.2
  have ux : regValue xs u.basis = regValue xs t.basis := by
    apply regValue_congr
    intro q hq
    apply pair.2.1 q
    · intro he
      have e : q = a := by simpa using he
      exact (away a (by simp)).1 (e ▸ hq)
    · intro he
      have e : q = b := by simpa using he
      exact (away b (by simp)).1 (e ▸ hq)
  have uy : regValue ys u.basis = regValue ys t.basis := by
    apply regValue_congr
    intro q hq
    apply pair.2.1 q
    · intro he
      have e : q = a := by simpa using he
      exact (away a (by simp)).2 (e ▸ hq)
    · intro he
      have e : q = b := by simpa using he
      exact (away b (by simp)).2 (e ▸ hq)
  have ra : regValue [a] t.basis = regValue [a] s.basis := by
    apply regValue_congr
    intro q hq
    have e : q = a := by simpa using hq
    subst q
    exact ta
  have rb : regValue [b] t.basis = regValue [b] s.basis := by
    apply regValue_congr
    intro q hq
    have e : q = b := by simpa using hq
    subst q
    exact tb
  have ua : regValue [a] u.basis = if s.basis c then regValue [b] s.basis else regValue [a] s.basis := by
    have h : regValue [a] u.basis = if t.basis c then regValue [b] t.basis else regValue [a] t.basis := pair.2.2.1
    rw [tc,ra,rb] at h
    exact h
  have ub : regValue [b] u.basis = if s.basis c then regValue [a] s.basis else regValue [b] s.basis := by
    have h : regValue [b] u.basis = if t.basis c then regValue [a] t.basis else regValue [b] t.basis := pair.2.2.2
    rw [tc,ra,rb] at h
    exact h
  have vuA : regValue (xs++[a]) v.basis = regValue (xs++[a]) u.basis := by
    rw [full.2.2.1]
    simp only [regValue_append,ux,lx,ua]
    cases hc : s.basis c <;> simp [hc,regValue_append,hlen]
  have vuB : regValue (ys++[b]) v.basis = regValue (ys++[b]) u.basis := by
    rw [full.2.2.2]
    simp only [regValue_append,uy,ly,ub]
    cases hc : s.basis c <;> simp [hc,regValue_append,hlen]
  apply State.extensionality
  · exact full.1.trans (pair.1.trans low.1).symm
  · funext q
    by_cases hx : q ∈ xs++[a]
    · exact (regValue_eq_iff _ _ _).mp vuA q hx
    by_cases hy : q ∈ ys++[b]
    · exact (regValue_eq_iff _ _ _).mp vuB q hy
    have hxa : q∉xs := fun h => hx (List.mem_append_left _ h)
    have hya : q∉ys := fun h => hy (List.mem_append_left _ h)
    have hqa : q∉[a] := fun h => hx (List.mem_append_right _ h)
    have hqb : q∉[b] := fun h => hy (List.mem_append_right _ h)
    exact (full.2.1 q hx hy).trans ((pair.2.1 q hqa hqb).trans (low.2.1 q hxa hya)).symm


private theorem fwd_take_last (r : List Wire) (n : Nat) (hn : 0 < n) (hle : n ≤ r.length) :
    r.take (n-1)++[r.getD (n-1) 0]=r.take n := by
  have hidx : n-1<r.length := by omega
  have he : n=(n-1)+1 := by omega
  conv_rhs => rw [he]
  rw [List.getD_eq_getElem _ _ hidx,List.take_add_one,List.getElem?_eq_getElem hidx]
  rfl

/-- If a signed rail fits one fewer bit, its last two bits agree. -/
theorem fitted_sign (head sign : Wire) (mid : List Wire) (bits : BasisState) (A : Int)
    (hm : 0 < mid.length)
    (hval : signedRegValue ((head::mid)++[sign]) bits = A)
    (hmin : -((2^((head::mid).length-1):Nat):Int) ≤ A)
    (hmax : A < ((2^((head::mid).length-1):Nat):Int)) :
    bits sign = bits (mid.getD (mid.length-1) 0) := by
  have fit := narrow_signed_prefix (head::mid) [sign] bits A (by simp) hval hmin hmax
  have spl : mid.take (mid.length-1)++[mid.getD (mid.length-1) 0] = mid := by
    simpa using fwd_take_last mid mid.length hm (Nat.le_refl _)
  have eq : (head::mid.take (mid.length-1))++[mid.getD (mid.length-1) 0] = head::mid := by
    simp only [List.cons_append,spl]
  have sg := signedRegValue_sign (head::mid.take (mid.length-1))
    (mid.getD (mid.length-1) 0) bits
  rw [eq,fit.1] at sg
  exact (fit.2 sign (by simp)).trans sg.symm


/-- Read the last bit of the routed low bank. -/
theorem swapped_last (c : Wire) (xs ys : List Wire)
    (hlen : xs.length = ys.length) (hpos : 0 < xs.length)
    (hnd : (c::(xs++ys)).Nodup) (s : State) :
    (run (swapRegisters c xs ys) [] s).basis (ys.getD (ys.length-1) 0) =
      if s.basis c then s.basis (xs.getD (xs.length-1) 0)
      else s.basis (ys.getD (ys.length-1) 0) := by
  let t := run (swapRegisters c xs ys) [] s
  let j := xs.length-1
  have hi : j < xs.length := by dsimp [j]; omega
  have hj : j < ys.length := by omega
  have out := (swapRegisters_correct c xs ys hlen hnd s []).2.2.2
  have h1 := regValue_bit ys j 0 t.basis hj
  have h2 := regValue_bit xs j 0 s.basis hi
  have h3 := regValue_bit ys j 0 s.basis hj
  change regValue ys t.basis = _ at out
  rw [out] at h1
  dsimp only [j] at h1 h2 h3
  change t.basis (ys.getD (ys.length-1) 0) = _
  rw [← hlen]
  have inj (a b : Bool) : a.toNat = b.toNat → a = b := by
    cases a <;> cases b <;> simp [Bool.toNat]
  cases hc : s.basis c
  · simp only [hc,Bool.false_eq_true,if_false] at h1 ⊢
    exact inj _ _ (h1.trans h3.symm)
  · simp only [hc,if_true] at h1 ⊢
    exact inj _ _ (h1.trans h2.symm)


def repairedSwap (L : SkywalkIntegerLayout) : Program :=
  swapRegisters L.a0 L.aMid L.bMid ++
    signRepair L.aSign L.bSign L.previous (L.bMid.getD (L.bMid.length-1) 0)

def repairedRoute (L : SkywalkIntegerLayout) : Program :=
  repairedSwap L ++ [.CX L.a0 L.b0]

theorem repair_member_getD (r : List Wire) (i : Nat) (hi : i < r.length) : r.getD i 0 ∈ r := by
  induction r generalizing i with
  | nil => simp at hi
  | cons a r ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem _ (ih i (by simpa using hi))

/-- On a compact encoded rail, the routed lower sign supplies the final pair. -/
theorem repairedSwap_eq (L : SkywalkIntegerLayout) (hv : L.Valid)
    (hpos : 0 < L.aMid.length) (s : State) (m : List Bool) (neg : Bool)
    (ha : s.basis L.aSign = (s.basis L.previous && neg))
    (hb : s.basis L.bSign = (!s.basis L.previous && neg))
    (hf : (if s.basis L.a0 then s.basis (L.aMid.getD (L.aMid.length-1) 0)
      else s.basis (L.bMid.getD (L.bMid.length-1) 0)) =
      (if s.basis L.a0 then s.basis L.aSign else s.basis L.bSign)) :
    run (repairedSwap L) m s = run (swapRegisters L.a0 L.ah L.bh) [] s := by
  let t := L.bMid.getD (L.bMid.length-1) 0
  have ht : t ∈ L.bMid := repair_member_getD _ _ (by have h := hv.mids; omega)
  have hn : (L.previous::L.a0::L.aSign::L.bSign::(L.aMid++L.bMid)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp hv.nodup q
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,SkywalkIntegerLayout.bh,
      List.count_cons,List.count_append,List.count_nil] at h ⊢
    omega
  have h5 : [L.aSign,L.bSign,L.previous,L.a0,t].Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
    by_cases eq : q = t
    · subst q
      have hp := List.count_pos_iff.mpr ht
      simp only [beq_self_eq_true,if_true] at h ⊢
      omega
    · simp only [beq_iff_eq] at h ⊢
      have hne : t ≠ q := Ne.symm eq
      simp only [hne,if_false]
      omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at h5
  have ab : L.aSign ≠ L.bSign := by tauto
  have ag : L.aSign ≠ L.previous := by tauto
  have hat : L.aSign ≠ t := by tauto
  have bg : L.bSign ≠ L.previous := by tauto
  have bt : L.bSign ≠ t := by tauto
  have ct : L.a0 ≠ t := by tauto
  have ca : L.a0 ≠ L.aSign := by tauto
  have cb : L.a0 ≠ L.bSign := by tauto
  have gt : L.previous ≠ t := by tauto
  have hl : (L.a0::(L.aMid++L.bMid)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_append] at h ⊢
    omega
  have hs : (L.a0::L.aSign::L.bSign::(L.aMid++L.bMid)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp hn q
    simp only [List.count_cons,List.count_append] at h ⊢
    omega
  have away (q : Wire) (hq : q = L.a0 ∨ q = L.aSign ∨ q = L.bSign ∨ q = L.previous) :
      q ∉ L.aMid ∧ q ∉ L.bMid := by
    constructor <;> intro hm
    all_goals
      have h := List.nodup_iff_count.mp hn q
      have hp := List.count_pos_iff.mpr hm
      simp only [List.count_cons,List.count_append] at h
      rcases hq with rfl|rfl|rfl|rfl <;> simp only [beq_self_eq_true,if_true] at h <;> omega
  let v := run (swapRegisters L.a0 L.aMid L.bMid) [] s
  have low := swapRegisters_correct L.a0 L.aMid L.bMid hv.mids hl s []
  have keep (q : Wire) (hq : q = L.a0 ∨ q = L.aSign ∨ q = L.bSign ∨ q = L.previous) :
      v.basis q = s.basis q := by
    exact low.2.1 q (away q hq).1 (away q hq).2
  have bit := swapped_last L.a0 L.aMid L.bMid hv.mids hpos hl s
  have hbit : v.basis t = if v.basis L.a0 then v.basis L.aSign else v.basis L.bSign := by
    rw [keep L.a0 (by simp),keep L.aSign (by simp),keep L.bSign (by simp)]
    change (run (swapRegisters L.a0 L.aMid L.bMid) [] s).basis _ = _
    rw [bit]
    exact hf
  have pair := signRepair_eq L.aSign L.bSign L.previous L.a0 t ab ag hat bg bt ct ca cb gt v m neg
    (by rw [keep L.aSign (by simp),keep L.previous (by simp)]; exact ha)
    (by rw [keep L.bSign (by simp),keep L.previous (by simp)]; exact hb) hbit
  have split := swap_last_eq L.a0 L.aSign L.bSign L.aMid L.bMid hv.mids hs s
  have hm := (swapRegisters_resources L.a0 L.aMid L.bMid hv.mids hl).2.1
  rw [repairedSwap,run_append,hm,List.take_zero,List.drop_zero,pair]
  simpa only [SkywalkIntegerLayout.ah,SkywalkIntegerLayout.bh] using split.symm


theorem repair_mid_nodup (L : SkywalkIntegerLayout) (hv : L.Valid) :
    (L.a0::(L.aMid++L.bMid)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have h := List.nodup_iff_count.mp hv.nodup q
  simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,SkywalkIntegerLayout.bh,
    List.count_cons,List.count_append,List.count_nil] at h ⊢
  omega

theorem repairedRoute_counts (L : SkywalkIntegerLayout) (hv : L.Valid) :
    toffoliCount (repairedRoute L) = L.aMid.length ∧ measurementCount (repairedRoute L) = 1 := by
  have h := swapRegisters_resources L.a0 L.aMid L.bMid hv.mids (repair_mid_nodup L hv)
  have hrepair := signRepair_counts L.aSign L.bSign L.previous (L.bMid.getD (L.bMid.length-1) 0)
  simp only [repairedRoute,repairedSwap,toffoliCount_append,measurementCount_append,
    h.1,h.2.1,hrepair.1,hrepair.2,toffoliCount,measurementCount, Nat.add_zero, Nat.zero_add]
  exact ⟨trivial,trivial⟩

theorem repairedRoute_eq (L : SkywalkIntegerLayout) (hv : L.Valid)
    (hpos : 0 < L.aMid.length) (s : State) (m : List Bool) (neg : Bool)
    (ha : s.basis L.aSign = (s.basis L.previous && neg))
    (hb : s.basis L.bSign = (!s.basis L.previous && neg))
    (hf : (if s.basis L.a0 then s.basis (L.aMid.getD (L.aMid.length-1) 0)
      else s.basis (L.bMid.getD (L.bMid.length-1) 0)) =
      (if s.basis L.a0 then s.basis L.aSign else s.basis L.bSign)) :
    run (repairedRoute L) m s = run (skywalkRoute L.a0 L.b0 L.ah L.bh) [] s := by
  have low := swapRegisters_resources L.a0 L.aMid L.bMid hv.mids (repair_mid_nodup L hv)
  have orig := skywalkRoute_counts L.a0 L.b0 L.ah L.bh (L.high_lengths hv) (L.route_nodup hv)
  have full : measurementCount (swapRegisters L.a0 L.ah L.bh)=0 := by
    have nd : (L.a0::(L.ah++L.bh)).Nodup := by
      apply List.nodup_iff_count.mpr
      intro q
      have h := List.nodup_iff_count.mp (L.route_nodup hv) q
      simp only [List.count_cons] at h ⊢
      omega
    exact (swapRegisters_resources L.a0 L.ah L.bh (L.high_lengths hv) nd).2.1
  have mr : measurementCount (repairedSwap L) = 1 := by
    simp [repairedSwap,measurementCount_append,low.2.1,(signRepair_counts _ _ _ _).2]
  have eq := repairedSwap_eq L hv hpos s (m.take 1) neg ha hb hf
  rw [repairedRoute,skywalkRoute,run_append,run_append,mr,full,List.take_zero,List.drop_zero,eq]
  rfl

/-- All replacement wires belong to the original local tick layout. -/
theorem repairedRoute_support (L : SkywalkIntegerLayout) (hv : L.Valid)
    (hpos : 0 < L.aMid.length) : wires (repairedRoute L) ⊆ L.wires.toFinset := by
  have tmem : L.bMid.getD (L.bMid.length-1) 0 ∈ L.bMid :=
    repair_member_getD _ _ (by have h := hv.mids; omega)
  have lo : wires (swapRegisters L.a0 L.aMid L.bMid) ⊆ L.wires.toFinset := by
    intro q hq
    have h := swapRegisters_wires L.a0 L.aMid L.bMid hv.mids hq
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,SkywalkIntegerLayout.bh,
      List.mem_toFinset,List.mem_cons,List.mem_append] at h ⊢
    tauto
  have rep : wires (signRepair L.aSign L.bSign L.previous (L.bMid.getD (L.bMid.length-1) 0)) ⊆
      L.wires.toFinset := by
    intro q hq
    simp only [signRepair,wires,Instr.wires,correctionWires,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,or_false] at hq
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,SkywalkIntegerLayout.bh,
      List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
    have tail : q = L.bMid.getD (L.bMid.length-1) 0 → q ∈ L.bMid := by
      intro e
      rw [e]
      exact tmem
    tauto
  have cx : wires [.CX L.a0 L.b0] ⊆ L.wires.toFinset := by
    intro q hq
    simp only [wires,Instr.wires,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.notMem_empty,or_false] at hq
    simp only [SkywalkIntegerLayout.wires,List.mem_toFinset,List.mem_cons,List.mem_append]
    tauto
  simp only [repairedRoute,repairedSwap,wires_append,Finset.union_subset_iff]
  exact ⟨⟨lo,rep⟩,cx⟩

end ECDSAAdd.Frontier.W
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Frontier.W
open Arithmetic Secp256k1 MappedCompressed RecordedQuantum Challenge Baselines
end ECDSAAdd.Frontier.W
end
section
-- ===== BundleReverseCarry =====


set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
namespace ECDSAAdd.Frontier.W.ReverseCarry
open ECDSAAdd ECDSAAdd.Arithmetic

def receiverAdd : List Wire → List Wire → List Wire → Wire → Program
  | a :: (x :: xs), b :: (y :: ys), c :: cs, cin =>
      if xs = [] ∧ ys = [] then
        eraseCarry a b cin y ++ [.CX x y, .CX a b, .CX cin b]
      else
        majority a b cin c ++ receiverAdd (x :: xs) (y :: ys) cs c ++
          eraseCarry a b cin c ++ [.CX a b, .CX cin b]
  | [a], [b], _, cin => [.CX a b, .CX cin b]
  | _, _, _, _ => []

theorem topReceiver_correct (a b c k y x : Wire) (s : State) (m : List Bool)
    (hnd : [a,b,c,k,y,x].Nodup) (hk : s.basis k = false)
    (hy : s.basis y = carryBit (s.basis a) (s.basis b) (s.basis c)) :
    run (eraseCarry a b c y ++ [.CX x y]) m s =
      run (majority a b c k ++ [.CX x y, .CX k y] ++ eraseCarry a b c k) m s := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hab,hac,hak,hay,hax⟩,⟨hbc,hbk,hby,hbx⟩,
    ⟨hck,hcy,hcx⟩,⟨hky,hkx⟩,hyx⟩ := hnd
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hka := Ne.symm hak
  have hya := Ne.symm hay
  have hxa := Ne.symm hax
  have hcb := Ne.symm hbc
  have hkb := Ne.symm hbk
  have hyb := Ne.symm hby
  have hxb := Ne.symm hbx
  have hkc := Ne.symm hck
  have hyc := Ne.symm hcy
  have hxc := Ne.symm hcx
  have hyk := Ne.symm hky
  have hxk := Ne.symm hkx
  have hxy := Ne.symm hyx
  cases hm : m.headD false <;>
    simp only [eraseCarry, majority, run_append, run_take, run, measurementCount, List.drop_zero,
      List.take_zero, measureAndCorrect, correct, writeBit, Function.update] <;>
    apply State.extensionality <;> simp_all [carryBit, Function.update, correct, measureAndCorrect, writeBit, run] <;>
    try (funext q; by_cases qa : q=a <;> by_cases qb : q=b <;>
      by_cases qc : q=c <;> by_cases qk : q=k <;> by_cases qy : q=y <;>
      by_cases qx : q=x <;> simp_all [carryBit, Function.update, correct, measureAndCorrect, writeBit, run]) <;>
    cases s.basis a <;> cases s.basis b <;> cases s.basis c <;>
    cases s.basis x <;> simp_all [carryBit, Function.update, correct, measureAndCorrect, writeBit, run]
  all_goals cases m <;> simp_all [List.take, measurementCount, correct, measureAndCorrect, Function.update]
  all_goals cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> simp_all

theorem two_carry (a b c k y x : Wire) (s : State) (m : List Bool)
    (hnd : [a,b,c,k,y,x].Nodup) (hk : s.basis k = false)
    (hs : (run (addInPlace [a,x] [b,y] [k] c) m s).basis y = s.basis x) :
    s.basis y = carryBit (s.basis a) (s.basis b) (s.basis c) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hab,hac,hak,hay,hax⟩,⟨hbc,hbk,hby,hbx⟩,
    ⟨hck,hcy,hcx⟩,⟨hky,hkx⟩,hyx⟩ := hnd
  have hba := Ne.symm hab
  have hca := Ne.symm hac
  have hka := Ne.symm hak
  have hya := Ne.symm hay
  have hxa := Ne.symm hax
  have hcb := Ne.symm hbc
  have hkb := Ne.symm hbk
  have hyb := Ne.symm hby
  have hxb := Ne.symm hbx
  have hkc := Ne.symm hck
  have hyc := Ne.symm hcy
  have hxc := Ne.symm hcx
  have hyk := Ne.symm hky
  have hxk := Ne.symm hkx
  have hxy := Ne.symm hyx
  cases m <;> simp_all [addInPlace, majority, eraseCarry, run_append, run_take, run,
      measurementCount, measureAndCorrect, correct, writeBit, Function.update, carryBit]
  all_goals cases hA : s.basis a <;> cases hB : s.basis b <;> cases hC : s.basis c <;>
    cases hX : s.basis x <;> cases hY : s.basis y <;> simp_all

theorem two_receiver (a b c k y x : Wire) (s : State) (m : List Bool)
    (hnd : [a,b,c,k,y,x].Nodup) (hk : s.basis k = false)
    (hs : (run (addInPlace [a,x] [b,y] [k] c) m s).basis y = s.basis x) :
    run (receiverAdd [a,x] [b,y] [k] c) m s =
      run (addInPlace [a,x] [b,y] [k] c) m s := by
  have hy := two_carry a b c k y x s m hnd hk hs
  have h := topReceiver_correct a b c k y x s m hnd hk hy
  change run ((eraseCarry a b c y ++ [.CX x y]) ++ [.CX a b, .CX c b]) m s =
    run ((majority a b c k ++ [.CX x y, .CX k y] ++ eraseCarry a b c k) ++
      [.CX a b, .CX c b]) m s
  have hr : measurementCount (eraseCarry a b c y ++ [.CX x y]) = 1 := by
    simp [eraseCarry,measurementCount_append,measurementCount]
  have ho : measurementCount (majority a b c k ++ [.CX x y, .CX k y] ++ eraseCarry a b c k) = 1 := by
    simp [majority,eraseCarry,measurementCount_append,measurementCount]
  calc
    _ = run [.CX a b, .CX c b] (m.drop 1) (run (eraseCarry a b c y ++ [.CX x y]) m s) := by
      rw [run_append, run_take, hr]
    _ = run [.CX a b, .CX c b] (m.drop 1)
      (run (majority a b c k ++ [.CX x y, .CX k y] ++ eraseCarry a b c k) m s) := by rw [h]
    _ = _ := by
      symm
      rw [run_append, run_take, ho]

theorem receiverAdd_counts (x y carry : List Wire) (cin : Wire)
    (hx : x.length = y.length) (hc : carry.length + 1 = y.length) :
    toffoliCount (receiverAdd x y carry cin) = y.length - 2 ∧
    measurementCount (receiverAdd x y carry cin) = y.length - 1 := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases bs with
      | nil =>
        have ha : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
        have hk : carry = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst as; subst carry
        simp [receiverAdd,toffoliCount,measurementCount]
      | cons y ys =>
        cases as with
        | nil => simp at hx
        | cons x xs =>
          cases carry with
          | nil => simp at hc
          | cons k ks =>
            cases ys with
            | nil =>
              have ha : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
              have hk : ks = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
              subst xs; subst ks
              simp [receiverAdd,eraseCarry,toffoliCount,measurementCount]
            | cons z zs =>
              have hrec := ih (x::xs) ks k (by simpa using hx) (by simpa using hc)
              simp only [receiverAdd, List.cons_ne_nil, and_false, if_false,
                toffoliCount_append, measurementCount_append, hrec.1, hrec.2]
              simp [majority,eraseCarry,toffoliCount,measurementCount]; omega

theorem receiver_eq (xlo ylo carry : List Wire) (sx sy cin : Wire)
    (hnd : (cin :: ((xlo ++ [sx]) ++ (ylo ++ [sy]) ++ carry)).Nodup)
    (hx : xlo.length = ylo.length) (hc : carry.length = ylo.length)
    (s : State) (m : List Bool) (hclean : ∀ w ∈ carry, s.basis w = false)
    (hs : (run (addInPlace (xlo ++ [sx]) (ylo ++ [sy]) carry cin) m s).basis sy = s.basis sx) :
    run (receiverAdd (xlo ++ [sx]) (ylo ++ [sy]) carry cin) m s =
      run (addInPlace (xlo ++ [sx]) (ylo ++ [sy]) carry cin) m s := by
  induction ylo generalizing xlo carry cin s m with
  | nil =>
    have xz : xlo = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
    have cz : carry = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
    subst xlo; subst carry
    rfl
  | cons b bs ih =>
    cases xlo with
    | nil => simp at hx
    | cons a as =>
      cases carry with
      | nil => simp at hc
      | cons k ks =>
        have h6 : [a,b,cin,k,sx,sy].Nodup := by
          apply List.nodup_iff_count.mpr
          intro q
          have h := List.nodup_iff_count.mp hnd q
          simp only [List.count_cons, List.count_append, List.count_nil] at h ⊢
          omega
        have h4 : [a,b,cin,k].Nodup := by
          have h := h6
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            not_or, not_false_eq_true, and_true] at h ⊢
          tauto
        have hk : s.basis k = false := hclean k (by simp)
        cases bs with
        | nil =>
          have az : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
          have kz : ks = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
          subst as; subst ks
          have h6' : [a,b,cin,k,sy,sx].Nodup := by
            have h := h6
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              not_or, not_false_eq_true, and_true] at h ⊢
            tauto
          simpa using two_receiver a b cin k sy sx s m h6' hk hs
        | cons b' bs' =>
          cases as with
          | nil => simp at hx
          | cons a' as' =>
              have hnd' : (k :: (((a'::as') ++ [sx]) ++ ((b' :: bs') ++ [sy]) ++ ks)).Nodup := by
                apply List.nodup_iff_count.mpr
                intro q
                have h := List.nodup_iff_count.mp hnd q
                simp only [List.count_cons, List.count_append, List.count_nil] at h ⊢
                omega
              let t : State := ⟨s.phase, writeBit s.basis k
                (carryBit (s.basis a) (s.basis b) (s.basis cin))⟩
              have first (r : List Bool) : run (majority a b cin k) r s = t := by
                rw [majority_correct _ _ _ _ h4]
                simp [t,hk]
              have sxk : sx ≠ k := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                  not_or, not_false_eq_true, and_true] at h6
                tauto
              have clean' : ∀ w ∈ ks, t.basis w = false := by
                intro w hw
                have wk : w ≠ k := by
                  intro he
                  subst w
                  have h := List.nodup_cons.mp hnd'
                  exact h.1 (by simp [hw])
                simpa [t,writeBit,wk] using hclean w (by simp [hw])
              have hsy : sy ∉ wires (eraseCarry a b cin k ++ [.CX a b, .CX cin b]) := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
                  not_or, not_false_eq_true, and_true] at h6
                simp [wires_append,eraseCarry,wires,Instr.wires,correctionWires]
                tauto
              have mt : measurementCount (majority a b cin k) = 0 := rfl
              have horig : run (addInPlace ((a::a'::as') ++ [sx]) ((b::b'::bs') ++ [sy]) (k::ks) cin) m s =
                  run (eraseCarry a b cin k ++ [.CX a b, .CX cin b])
                    (m.drop (measurementCount (addInPlace ((a'::as') ++ [sx]) ((b'::bs') ++ [sy]) ks k)))
                    (run (addInPlace ((a'::as') ++ [sx]) ((b'::bs') ++ [sy]) ks k) m t) := by
                simp only [List.cons_append,addInPlace,List.append_assoc,run_append,run_take,
                  mt,List.drop_zero,first]
              have innerSign : (run (addInPlace ((a'::as') ++ [sx]) ((b'::bs') ++ [sy]) ks k) m t).basis sy = t.basis sx := by
                rw [horig] at hs
                rw [run_preserves_outside _ _ _ sy hsy] at hs
                simpa [t,writeBit,sxk] using hs
              have eq := ih (a'::as') ks k hnd' (by simpa using hx) (by simpa using hc) t m clean' innerSign
              have cnt := receiverAdd_counts ((a'::as') ++ [sx]) ((b'::bs') ++ [sy]) ks k (by simpa using hx) (by simpa using hc)
              have oldcnt := addInPlace_counts ((a'::as') ++ [sx]) ((b'::bs') ++ [sy]) ks k (by simpa using hx) (by simpa using hc)
              simp only [List.cons_append] at cnt oldcnt eq
              rw [horig]
              simp only [List.cons_append,receiverAdd,List.append_eq_nil_iff, List.cons_ne_nil,
                and_false, false_and, if_false,List.append_assoc,run_append,run_take,
                mt,List.drop_zero,first]
              rw [cnt.2,oldcnt.2,eq]
theorem complement_run (q : Wire) (x : List Wire) (hq : q∉x)
    (s : State) (m : List Bool) :
    run (signComplement q x) m s = if s.basis q then run (notRegister x) m s else s := by
  induction x generalizing s with
  | nil => cases s.basis q <;> rfl
  | cons a x ih =>
    have hqa : q≠a := fun h => hq (by simp [h])
    have hqt : q∉x := fun h => hq (List.mem_cons_of_mem _ h)
    simp only [signComplement,List.map_cons,run]
    change run (signComplement q x) m
      ⟨s.phase,writeBit s.basis a (s.basis a ^^ s.basis q)⟩ = _
    rw [ih hqt]
    cases hs : s.basis q <;> simp [hs,writeBit,hqa,notRegister,run]

theorem complement_bit (q : Wire) (x : List Wire) (hn : x.Nodup) (hq : q∉x)
    (s : State) (m : List Bool) (w : Wire) (hw : w∈x) :
    (run (signComplement q x) m s).basis w = (s.basis w ^^ s.basis q) := by
  rw [complement_run q x hq]
  cases h : s.basis q <;> simp [h,notRegister_correct x hn,hw]

def receiverSub (q : Wire) (x y carry : List Wire) : Program :=
  notRegister y ++ signComplement q x ++ receiverAdd x y carry q ++
    signComplement q x ++ notRegister y

theorem receiverSub_eq (xlo ylo carry : List Wire) (sx sy q : Wire)
    (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (hx : xlo.length=ylo.length) (hc : carry.length=ylo.length)
    (s : State) (m : List Bool) (hclean : ∀ w∈carry,s.basis w=false)
    (hsign : (run (signedSub q (xlo++[sx]) (ylo++[sy]) carry) m s).basis sy =
      !(s.basis sx ^^ s.basis q)) :
    run (receiverSub q (xlo++[sx]) (ylo++[sy]) carry) m s =
      run (signedSub q (xlo++[sx]) (ylo++[sy]) carry) m s := by
  let x := xlo++[sx]
  let y := ylo++[sy]
  have hq := (List.nodup_cons.mp hn).1
  have hrest : ((x++y)++carry).Nodup := by
    simpa only [x,y,List.append_assoc] using (List.nodup_cons.mp hn).2
  obtain ⟨hxy,hcn,hxyc⟩ := List.nodup_append'.mp hrest
  obtain ⟨hxn,hyn,hxyd⟩ := List.nodup_append'.mp hxy
  change q∉x++y++carry at hq
  have qx : q∉x := fun h => hq (by simp [h])
  have qy : q∉y := fun h => hq (by simp [h])
  have sxin : sx∈x := by simp [x]
  have syin : sy∈y := by simp [y]
  have sxy : sx∉y := fun h => List.disjoint_left.mp hxyd sxin h
  have syx : sy∉x := fun h => List.disjoint_left.mp hxyd h syin
  let v := run (notRegister y) m s
  let t := run (signComplement q x) m v
  let u := run (addInPlace x y carry q) m t
  have tsx : t.basis sx = (s.basis sx ^^ s.basis q) := by
    rw [show t.basis sx = (v.basis sx ^^ v.basis q) from complement_bit q x hxn qx v m sx sxin]
    simp [v,notRegister_correct y hyn,sxy,qy]
  have clean : ∀ w∈carry,t.basis w=false := by
    intro w hw
    have wx : w∉x := fun h => List.disjoint_left.mp hxyc (List.mem_append_left y h) hw
    have wy : w∉y := fun h => List.disjoint_left.mp hxyc (List.mem_append_right x h) hw
    have hv := (signComplement_correct q x hxn qx v m).2.1 w wx
    rw [show t.basis w = _ from hv]
    simpa [v,notRegister_correct y hyn,wy] using hclean w hw
  have suffix (r : List Bool) : (run (signComplement q x ++ notRegister y) r u).basis sy = !u.basis sy := by
    have hc0 := (signComplement_counts q x).2
    rw [run_append,run_take,hc0,List.drop_zero,notRegister_correct y hyn]
    simp [syin,(signComplement_correct q x hxn qx u r).2.1 sy syx]
  have hc0 := (signComplement_counts q x).2
  have hn0 := (notRegister_counts y).2
  have v0 : run (notRegister y) [] s = v := by
    simpa [hn0,v] using (run_take (notRegister y) m s)
  have t0 : run (signComplement q x) [] v = t := by
    simpa [hc0,t] using (run_take (signComplement q x) m v)
  have original : run (signedSub q x y carry) m s =
      run (signComplement q x ++ notRegister y) (m.drop (measurementCount (addInPlace x y carry q))) u := by
    simp only [signedSub,signedAdd,List.append_assoc,run_append,run_take,
      measurementCount_append,hc0,hn0,Nat.zero_add,Nat.add_zero,List.drop_zero,
      List.take_zero,v0,t0,u]
  have high : u.basis sy = t.basis sx := by
    change (run (signedSub q x y carry) m s).basis sy = _ at hsign
    rw [original,suffix _] at hsign
    have hu : u.basis sy = (s.basis sx ^^ s.basis q) := by simpa using hsign
    exact hu.trans tsx.symm
  have eq := receiver_eq xlo ylo carry sx sy q hn hx hc t m clean (by simpa [x,y,u] using high)
  have oldcount := (addInPlace_counts x y carry q (by simpa [x,y] using hx)
    (by simpa [y] using hc)).2
  have newcount := (receiverAdd_counts x y carry q (by simpa [x,y] using hx)
    (by simpa [y] using hc)).2
  change run (receiverAdd x y carry q) m t = u at eq
  change run (receiverSub q x y carry) m s = run (signedSub q x y carry) m s
  rw [original]
  simp only [receiverSub,List.append_assoc,run_append,run_take,measurementCount_append,
    hc0,hn0,Nat.zero_add,Nat.add_zero,List.drop_zero,List.take_zero,v0,t0]
  rw [newcount, ← oldcount, eq]

def receiverUnrecord (sx sy q : Wire) (x y carry : List Wire) : Program :=
  skywalkSignToggle sx sy q ++ receiverSub q x y carry ++ skywalkSignToggle sx sy q

theorem receiverUnrecord_roundtrip (xlo ylo carry : List Wire) (sx sy q : Wire)
    (hn : (q::((xlo++[sx])++(ylo++[sy])++carry)).Nodup)
    (hx : xlo.length=ylo.length) (hc : carry.length=ylo.length)
    (s : State) (m1 m2 : List Bool) (hq : s.basis q=false)
    (hcarry : regValue carry s.basis=0) :
    run (receiverUnrecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m2
      (run (signedRecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) m1 s) = s := by
  let x := xlo++[sx]
  let y := ylo++[sy]
  let f := run (signedRecord sx sy q x y carry) m1 s
  let t := run (skywalkSignToggle sx sy q) m2 f
  let z := run (signedSub q x y carry) m2 t
  have hqout := (List.nodup_cons.mp hn).1
  have sxq : sx≠q := by intro h; apply hqout; simp [←h]
  have syq : sy≠q := by intro h; apply hqout; simp [←h]
  have qc : ∀ w∈carry, w≠q := by
    intro w hw h; subst w; apply hqout; simp [hw]
  have record := signedRecord_spec xlo ylo sx sy q carry hn
    (by simpa using hx) (by simpa using hc)
    (signedRegValue x s.basis) (signedRegValue y s.basis) s m1
    ⟨hq,rfl,rfl,hcarry⟩
  have fc : regValue carry f.basis=0 := record.2.2.2.2
  have hist : f.basis q = (s.basis sy ^^ f.basis sy) :=
    signedRecord_history xlo ylo sx sy q carry hn (by simpa using hx)
      (by simpa using hc) s m1 hq hcarry
  have fsx : f.basis sx = s.basis sx :=
    signedRecord_source_restored xlo ylo sx sy q carry hn (by simpa using hx)
      (by simpa using hc) s m1 hq hcarry sx (by simp)
  have clean : ∀ w∈carry,t.basis w=false := by
    intro w hw
    rw [show t = ⟨f.phase,writeBit f.basis q ((!f.basis q) ^^ f.basis sx ^^ f.basis sy)⟩ from
      skywalkSignToggle_correct sx sy q sxq syq f m2]
    simpa [writeBit,qc w hw] using (regValue_zero _ _).mp fc w hw
  have tsx : t.basis sx=s.basis sx := by
    simp [t,skywalkSignToggle_correct sx sy q sxq syq,writeBit,sxq,fsx]
  have tq : t.basis q = !(s.basis sx ^^ s.basis sy) := by
    simp only [t,skywalkSignToggle_correct sx sy q sxq syq,writeBit,Function.update_self,fsx,hist]
    cases s.basis sx <;> cases s.basis sy <;> cases f.basis sy <;> rfl
  have toggle0 := (skywalkSignToggle_counts sx sy q).2
  have oldRound := signedRecord_roundtrip xlo ylo sx sy q carry hn
    (by simpa using hx) (by simpa using hc) s m1 m2 hq hcarry
  have zout : z.basis sy=s.basis sy := by
    have round : run (skywalkSignToggle sx sy q)
        (m2.drop (measurementCount (signedSub q x y carry))) z=s := by
      simpa only [signedUnrecord,List.append_assoc,run_append,run_take,
        measurementCount_append,toggle0,Nat.zero_add,List.drop_zero,f,t,z] using oldRound
    have h := congrArg (fun a : State => a.basis sy) round
    simpa [skywalkSignToggle_correct sx sy q sxq syq,writeBit,syq] using h
  have sign : z.basis sy = !(t.basis sx ^^ t.basis q) := by
    rw [zout,tsx,tq]
    cases s.basis sx <;> cases s.basis sy <;> rfl
  have eq := receiverSub_eq xlo ylo carry sx sy q hn hx hc t m2 clean (by simpa [x,y,z] using sign)
  have subcount := (signedWord_counts q x y carry (by simpa [x,y] using hx)
    (by simpa [y] using hc)).2.2.2
  have reccount : measurementCount (receiverSub q x y carry) = y.length-1 := by
    have addcount := (receiverAdd_counts x y carry q (by simpa [x,y] using hx)
      (by simpa [y] using hc)).2
    simp [receiverSub,measurementCount_append,(notRegister_counts y).2,
      (signComplement_counts q x).2,addcount]
  have t0 : run (skywalkSignToggle sx sy q) [] f=t := by
    simpa [toggle0,t] using (run_take (skywalkSignToggle sx sy q) m2 f)
  change run (receiverSub q x y carry) m2 t = run (signedSub q x y carry) m2 t at eq
  change run (receiverUnrecord sx sy q x y carry) m2 f = s
  calc
    _ = run (signedUnrecord sx sy q x y carry) m2 f := by
      simp only [receiverUnrecord,signedUnrecord,List.append_assoc,run_append,run_take,
        measurementCount_append,toggle0,Nat.zero_add,List.drop_zero,List.take_zero,t0]
      rw [reccount,subcount,eq]
    _ = s := oldRound

def narrowReceiver (L : NarrowSignedRecordLayout) (n : Nat) : Program :=
  signComplement L.q (L.y.drop n) ++
    receiverUnrecord L.sx L.sy L.q (L.x.take n) (L.y.take n) (L.carry.take (n-1))

theorem narrowReceiver_roundtrip (L : NarrowSignedRecordLayout) (n : Nat)
    (hw : L.Widths n) (hn : L.wires.Nodup) (s : State) (m1 m2 : List Bool)
    (hq : s.basis L.q=false) (hc : regValue L.carry s.basis=0) :
    run (narrowReceiver L n) m2 (run (narrowSignedRecord L n) m1 s)=s := by
  have hv := L.views n hw
  have hcarry : regValue L.carryLow s.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro a ha
    exact (regValue_zero _ _).mp hc a (List.mem_append_left _ ha)
  have hm := signComplement_counts L.q L.yhigh
  simp only [narrowSignedRecord,narrowReceiver,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2]
  rw [run_append,run_append,hm.2]
  simp only [List.take_zero,List.drop_zero]
  rw [narrow_fanout_twice L.q L.yhigh (L.high_nodup hn) (L.q_high hn)]
  apply receiverUnrecord_roundtrip L.xlo L.ylo L.carryLow L.sx L.sy L.q
    (L.short_nodup hn) _ _ s _ m2 hq hcarry
  · have h := hw.x.trans hw.y.symm
    simp [NarrowSignedRecordLayout.xp,NarrowSignedRecordLayout.yp] at h
    exact h
  · have h := hw.carry.trans hw.y.symm
    simp [NarrowSignedRecordLayout.yp] at h
    omega

theorem receiverAdd_support (x y carry : List Wire) (cin : Wire)
    (hx : x.length=y.length) (hc : carry.length+1=y.length) :
    wires (receiverAdd x y carry cin) ⊆ (cin::(x++y++carry)).toFinset := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases bs with
      | nil =>
        have ha : as=[] := List.eq_nil_of_length_eq_zero (by simpa using hx)
        have hk : carry=[] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst as; subst carry
        simp [receiverAdd,wires,Instr.wires]
      | cons y ys =>
        cases as with
        | nil => simp at hx
        | cons x xs =>
          cases carry with
          | nil => simp at hc
          | cons k ks =>
            cases ys with
            | nil =>
              have ha : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using hx)
              have hk : ks=[] := List.eq_nil_of_length_eq_zero (by simpa using hc)
              subst xs; subst ks
              intro w hw
              simp [receiverAdd,wires_append,eraseCarry_wires,wires,Instr.wires] at hw ⊢
              tauto
            | cons z zs =>
              have hrec := ih (x::xs) ks k (by simpa using hx) (by simpa using hc)
              have hm : wires (majority a b cin k) = {a,b,cin,k} := by
                ext w; simp [majority,wires,Instr.wires]; tauto
              intro w hw
              simp only [receiverAdd,List.cons_ne_nil,and_false,if_false,wires_append,
                hm,eraseCarry_wires,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
                List.mem_toFinset,List.mem_cons,List.mem_append] at hw ⊢
              have hsub : w ∈ wires (receiverAdd (x::xs) (y::z::zs) ks k) →
                  w=k ∨ w∈x::xs ∨ w∈y::z::zs ∨ w∈ks := by
                intro h
                have h' := hrec h
                simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at h' ⊢
                tauto
              simp only [wires,Instr.wires,Finset.mem_union,Finset.mem_insert,
                Finset.mem_singleton,Finset.notMem_empty,or_false] at hw
              simp only [List.mem_cons] at hsub
              tauto

end ECDSAAdd.Frontier.W.ReverseCarry

end
section
-- ===== BundleReverseCarryTick =====

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
namespace ECDSAAdd.Frontier.W.ReverseCarry
open ECDSAAdd ECDSAAdd.Arithmetic

def receiverUntick (L : SkywalkIntegerLayout) (n : Nat) : Program :=
  [.CX L.previous L.a0] ++ narrowReceiver (narrowSkywalkRecordLayout L n) n ++
    skywalkSignedHalf L.aSign L.ext ++ [.CX L.a0 L.b0] ++ swapRegisters L.a0 L.ah L.bh

private theorem prefix_no_measure (p q : Program) (hp : measurementCount p=0)
    (s : State) (m : List Bool) : run (p++q) m s=run q m (run p m s) := by
  have hr := run_take p m s
  rw [hp,List.take_zero] at hr
  rw [run_append,hp,List.take_zero,List.drop_zero,hr]

private theorem suffix_no_measure (p q : Program) (hq : measurementCount q=0)
    (s : State) (m : List Bool) : run (p++q) m s=run q m (run p m s) := by
  rw [run_append,run_take]
  have h1 := run_take q (m.drop (measurementCount p)) (run p m s)
  have h2 := run_take q m (run p m s)
  rw [hq,List.take_zero] at h1 h2
  exact h1.symm.trans h2

private theorem route_aux_frame (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (q : Wire)
    (hq : q∈L.previous::L.history::L.ext::L.carry) :
    (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s).basis q=s.basis q := by
  have hn : ((L.previous::L.history::L.ext::L.carry)++
      (L.a0::L.b0::(L.ah++L.bh))).Nodup := by
    apply List.nodup_iff_count.mpr
    intro w
    have hh := List.nodup_iff_count.mp hv.nodup w
    simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh ⊢
    omega
  have hd := (List.nodup_append'.mp hn).2.2
  apply run_preserves_outside
  intro hm
  have hh := skywalkRoute_wires_subset L.a0 L.b0 L.ah L.bh (L.high_lengths hv) hm
  exact List.disjoint_left.mp hd hq (List.mem_toFinset.mp hh)

private theorem half_aux_frame (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (q : Wire)
    (hq : q∈L.previous::L.history::L.a0::(L.b++L.carry)) :
    (run (skywalkSignedHalf L.aSign L.ext) m s).basis q=s.basis q := by
  have hne : q≠L.ext := by
    intro he
    subst q
    have hh := List.nodup_iff_count.mp hv.nodup L.ext
    have hp := List.count_pos_iff.mpr hq
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.b,
      List.count_cons,List.count_append] at hh hp
    simp only [beq_self_eq_true,if_true] at hh
    omega
  exact (skywalkSignedHalf_frame L.aSign L.ext s m).2 q hne

private theorem ext_outside_high (L : SkywalkIntegerLayout) (hv : L.Valid) :
    L.ext∉L.ah := by
  intro hm
  have hh := List.nodup_iff_count.mp hv.nodup L.ext
  have hp := List.count_pos_iff.mpr hm
  simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh
  simp only [beq_self_eq_true,if_true] at hh
  omega

private theorem ext_sign_ne (L : SkywalkIntegerLayout) (hv : L.Valid) : L.aSign≠L.ext := by
  intro he
  exact ext_outside_high L hv (by simp [SkywalkIntegerLayout.ah,←he])

private theorem previous_low_ne (L : SkywalkIntegerLayout) (hv : L.Valid) : L.previous≠L.a0 := by
  intro he
  have hh := List.nodup_iff_count.mp hv.nodup L.previous
  simp only [SkywalkIntegerLayout.wires,List.count_cons,List.count_append] at hh
  simp [he] at hh

private theorem tick_run (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat) (s : State) (m : List Bool) :
    run (narrowSkywalkTick L n) m s=
      run [.CX L.previous L.a0] m
        (run (narrowSignedRecord (narrowSkywalkRecordLayout L n) n) m
          (run (skywalkSignedHalf L.aSign L.ext) m
            (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m s))) := by
  have hr := (skywalkRoute_counts L.a0 L.b0 L.ah L.bh
    (L.high_lengths hv) (L.route_nodup hv)).2
  have hh := (skywalkSignedHalf_counts L.aSign L.ext).2
  simp only [narrowSkywalkTick,List.append_assoc]
  rw [prefix_no_measure _ _ hr,prefix_no_measure _ _ hh,
    suffix_no_measure _ _ (by rfl : measurementCount [.CX L.previous L.a0]=0)]


/-- Full-State equality of independently measured wide and retained-prefix
records. High target sign extension is an actual Clifford fanout. -/
private theorem swap_twice (c : Wire) (a b : List Wire) (hl : a.length=b.length)
    (hn : (c::(a++b)).Nodup) (s : State) (m₁ m₂ : List Bool) :
    run (swapRegisters c a b) m₂ (run (swapRegisters c a b) m₁ s)=s := by
  let t := run (swapRegisters c a b) m₁ s
  let v := run (swapRegisters c a b) m₂ t
  obtain ⟨p1,e1,a1,b1⟩ := swapRegisters_correct c a b hl hn s m₁
  obtain ⟨p2,e2,a2,b2⟩ := swapRegisters_correct c a b hl hn t m₂
  have hc : t.basis c=s.basis c := e1 c
    (fun h => (List.nodup_cons.mp hn).1 (by simp [h]))
    (fun h => (List.nodup_cons.mp hn).1 (by simp [h]))
  have ha : regValue a v.basis=regValue a s.basis := by
    rw [a2,hc,a1,b1]
    cases s.basis c <;> rfl
  have hb : regValue b v.basis=regValue b s.basis := by
    rw [b2,hc,a1,b1]
    cases s.basis c <;> rfl
  apply congrArg₂ State.mk
  · exact p2.trans p1
  · funext q
    by_cases hqa : q∈a
    · exact (regValue_eq_iff _ _ _).mp ha q hqa
    by_cases hqb : q∈b
    · exact (regValue_eq_iff _ _ _).mp hb q hqb
    exact (e2 q hqa hqb).trans (e1 q hqa hqb)

private theorem cx_twice (c t : Wire) (hct : c≠t) (s : State) (m₁ m₂ : List Bool) :
    run [.CX c t] m₂ (run [.CX c t] m₁ s)=s := by
  apply congrArg (State.mk s.phase)
  funext q
  by_cases hq : q=t
  · subst q
    cases hc : s.basis c <;> cases ht : s.basis t <;>
      simp [run,writeBit,hct,hc,ht]
  · simp [run,writeBit,hq]

private theorem route_roundtrip (L : SkywalkIntegerLayout) (hv : L.Valid)
    (s : State) (m₁ m₂ : List Bool) :
    run ([.CX L.a0 L.b0]++swapRegisters L.a0 L.ah L.bh) m₂
      (run (skywalkRoute L.a0 L.b0 L.ah L.bh) m₁ s)=s := by
  have hl := L.high_lengths hv
  have hn : (L.a0::(L.ah++L.bh)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have hh := List.nodup_iff_count.mp (L.route_nodup hv) q
    simp only [List.count_cons] at hh ⊢
    omega
  have hne : L.a0≠L.b0 := fun h => (List.nodup_cons.mp (L.route_nodup hv)).1 (by simp [h])
  have hm := (swapRegisters_resources L.a0 L.ah L.bh hl hn).2.1
  rw [skywalkRoute,prefix_no_measure _ _ hm,
    prefix_no_measure _ _ (by rfl : measurementCount [.CX L.a0 L.b0]=0)]
  rw [cx_twice L.a0 L.b0 hne]
  exact swap_twice L.a0 L.ah L.bh hl hn s m₁ m₂

private theorem untick_run (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat) (s : State) (m : List Bool) :
    run (receiverUntick L n) m s=
      run ([.CX L.a0 L.b0]++swapRegisters L.a0 L.ah L.bh) m
        (run (skywalkSignedHalf L.aSign L.ext) m
          (run (narrowReceiver (narrowSkywalkRecordLayout L n) n) m
            (run [.CX L.previous L.a0] m s))) := by
  have hl := L.high_lengths hv
  have hn : (L.a0::(L.ah++L.bh)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have hh := List.nodup_iff_count.mp (L.route_nodup hv) q
    simp only [List.count_cons] at hh ⊢
    omega
  have hs := (swapRegisters_resources L.a0 L.ah L.bh hl hn).2.1
  have hh := (skywalkSignedHalf_counts L.aSign L.ext).2
  have ht : measurementCount (skywalkSignedHalf L.aSign L.ext++
      ([.CX L.a0 L.b0]++swapRegisters L.a0 L.ah L.bh))=0 := by
    simp [measurementCount_append,hh,hs,measurementCount]
  simp only [receiverUntick,List.append_assoc]
  rw [prefix_no_measure _ _ (by rfl : measurementCount [.CX L.previous L.a0]=0),
    suffix_no_measure _ _ ht,prefix_no_measure _ _ hh]

/-- The separately emitted inverse restores the entire physical State with
independent measurement streams. Only the history/carry clean premises are
needed for reversal; signed parity/extension premises are for interpretation. -/
theorem receiverTick_roundtrip (L : SkywalkIntegerLayout) (hv : L.Valid) (n : Nat)
    (hn : 0 < n) (hle : n ≤ L.half.length) (s : State) (m₁ m₂ : List Bool) (hq : s.basis L.history=false)
    (hk : regValue L.carry s.basis=0) :
    run (receiverUntick L n) m₂ (run (narrowSkywalkTick L n) m₁ s)=s := by
  let t := run (skywalkRoute L.a0 L.b0 L.ah L.bh) m₁ s
  let u := run (skywalkSignedHalf L.aSign L.ext) m₁ t
  have tq : t.basis L.history=false :=
    (route_aux_frame L hv s m₁ L.history (by simp)).trans hq
  have tk : regValue L.carry t.basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) hk
    intro q hq
    exact route_aux_frame L hv s m₁ q (by simp [hq])
  have uq : u.basis L.history=false :=
    (half_aux_frame L hv t m₁ L.history (by simp)).trans tq
  have uk : regValue L.carry u.basis=0 := by
    apply Eq.trans (regValue_congr _ _ _ ?_) tk
    intro q hq
    exact half_aux_frame L hv t m₁ q (by simp [hq])
  have hvv := narrowSkywalkRecord_views L hv n hn hle
  have hr := narrowReceiver_roundtrip (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle)
    (narrowSkywalkRecord_nodup L hv n hn hle) u m₁ m₂
    (by simpa only [narrowSkywalkRecordLayout] using uq)
    (by simpa only [hvv.2.2] using uk)
  have hh : run (skywalkSignedHalf L.aSign L.ext) m₂ u=t := by
    simpa only [skywalkSignedHalf,run] using
      skywalkSignedHalf_twice L.aSign L.ext (ext_sign_ne L hv) t m₁
  rw [tick_run L hv n s m₁,untick_run L hv n _ m₂,
    cx_twice L.previous L.a0 (previous_low_ne L hv)]
  change run ([.CX L.a0 L.b0]++swapRegisters L.a0 L.ah L.bh) m₂
    (run (skywalkSignedHalf L.aSign L.ext) m₂
      (run (narrowReceiver (narrowSkywalkRecordLayout L n) n) m₂
        (run (narrowSignedRecord (narrowSkywalkRecordLayout L n) n) m₁ u)))=s
  rw [hr,hh]
  exact route_roundtrip L hv s m₁ m₂



attribute [local irreducible] compactSkywalkTick

end ECDSAAdd.Frontier.W.ReverseCarry

end
section
-- ===== BundleReverseCarryPhysical =====

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Frontier.W.ReverseCarry
open ECDSAAdd ECDSAAdd.Arithmetic RecordedQuantum

theorem receiverAdd_physical (x y carry : List Wire) (cin : Wire)
    (hn : (cin :: x ++ y ++ carry).Nodup) : GatePhysical (receiverAdd x y carry cin) := by
  induction x generalizing y carry cin with
  | nil => simp [receiverAdd,GatePhysical]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases y with
      | nil => simp [receiverAdd,GatePhysical]
      | cons b ys =>
        cases ys with
        | cons b' ys => simp [receiverAdd,GatePhysical]
        | nil =>
          have hab : a ≠ b := by
            intro e; subst b
            have h := List.nodup_iff_count.mp hn a
            simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h
            omega
          have hcb : cin ≠ b := by
            intro e; subst cin
            have h := List.nodup_iff_count.mp hn b
            simp only [List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h
            omega
          simp [receiverAdd,GatePhysical,PhysicalInstr,ProperGate,hab,hcb]
    | cons a' xs =>
      cases y with
      | nil => simp [receiverAdd,GatePhysical]
      | cons b ys =>
        cases ys with
        | nil => simp [receiverAdd,GatePhysical]
        | cons b' ys =>
          cases carry with
          | nil => simp [receiverAdd,GatePhysical]
          | cons k ks =>
            have hs : [a,b,cin,k].Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢; omega
            have ht : (k :: (a'::xs) ++ (b'::ys) ++ ks).Nodup := by
              apply List.nodup_iff_count.mpr; intro q
              have h := List.nodup_iff_count.mp hn q
              simp only [List.count_cons,List.count_append] at h ⊢; omega
            have htail := ih (b'::ys) ks k ht
            by_cases h : xs=[] ∧ ys=[]
            · have hsix : [a,b,cin,k,a',b'].Nodup := by
                apply List.nodup_iff_count.mpr; intro q
                have h' := List.nodup_iff_count.mp hn q
                simp only [List.count_cons,List.count_append,List.count_nil] at h' ⊢
                omega
              simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
                not_or,not_false_eq_true,and_true] at hsix
              simp only [receiverAdd,h.1,h.2,true_and,if_true,gatePhysical_append]
              refine ⟨eraseCarry_physical _ _ _ _,?_⟩
              simp [GatePhysical,PhysicalInstr,ProperGate,hsix.1.1,
                Ne.symm hsix.2.1.1,hsix.2.2.2.2]
            · simp only [receiverAdd,h,if_false,gatePhysical_append]
              refine ⟨⟨⟨majority_physical _ _ _ _ hs,htail⟩,eraseCarry_physical _ _ _ _⟩,?_⟩
              simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
                not_or,not_false_eq_true,and_true] at hs
              have hcb : cin ≠ b := Ne.symm hs.2.1.1
              simp [GatePhysical,PhysicalInstr,ProperGate,hs.1.1,hcb]

theorem receiverSub_physical (q : Wire) (x y carry : List Wire)
    (hn : (q::x++y++carry).Nodup) : GatePhysical (receiverSub q x y carry) := by
  have away : q∉x := fun hx => (List.nodup_cons.mp hn).1 (by simp [hx])
  have fan := signComplement_physical q x away
  have add := receiverAdd_physical x y carry q hn
  have nots := notRegister_physical y
  simp only [receiverSub,gatePhysical_append]
  exact ⟨⟨⟨⟨nots,fan⟩,add⟩,fan⟩,nots⟩

theorem narrowReceiver_physical (L : NarrowSignedRecordLayout) (n : Nat)
    (hw : L.Widths n) (hn : L.wires.Nodup) : GatePhysical (narrowReceiver L n) := by
  have view := L.views n hw
  have nd := L.short_nodup hn
  have sx : L.sx≠L.q := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (by simp [NarrowSignedRecordLayout.xp,←eq])
  have sy : L.sy≠L.q := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (by simp [NarrowSignedRecordLayout.yp,←eq])
  have toggle : GatePhysical (skywalkSignToggle L.sx L.sy L.q) := by
    simp [skywalkSignToggle,GatePhysical,PhysicalInstr,ProperGate,sx,sy]
  have a := receiverSub_physical L.q L.xp L.yp L.carryLow nd
  have f := signComplement_physical L.q L.yhigh (L.q_high hn)
  simp only [narrowReceiver,receiverUnrecord,view.1,view.2.1,view.2.2.1,view.2.2.2,gatePhysical_append]
  exact ⟨f,⟨toggle,a⟩,toggle⟩

theorem receiverUntick_physical (L : SkywalkIntegerLayout) (n : Nat) (hv : L.Valid)
    (hn : 0<n) (hle : n≤L.half.length) : GatePhysical (receiverUntick L n) := by
  have route := L.route_nodup hv
  have swnd : (L.a0::L.ah++L.bh).Nodup := by
    apply List.nodup_iff_count.mpr; intro q
    have h := List.nodup_iff_count.mp route q
    simp only [List.count_cons,List.count_append] at h ⊢; omega
  have ab : L.a0≠L.b0 := by
    intro eq; exact (List.nodup_cons.mp route).1 (by simp [eq])
  have se : L.aSign≠L.ext := by
    intro eq
    have h := List.nodup_iff_count.mp hv.nodup L.ext
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,eq,
      List.count_cons,List.count_append,List.count_nil,beq_self_eq_true,if_true] at h
    omega
  have pa : L.previous≠L.a0 := by
    intro eq
    exact (List.nodup_cons.mp hv.nodup).1 (by simp [eq])
  have sw := swapRegisters_physical L.a0 L.ah L.bh swnd
  have cx : GatePhysical [.CX L.a0 L.b0] := by simp [GatePhysical,PhysicalInstr,ProperGate,ab]
  have half : GatePhysical (skywalkSignedHalf L.aSign L.ext) := by
    simp [skywalkSignedHalf,GatePhysical,PhysicalInstr,ProperGate,se]
  have prev : GatePhysical [.CX L.previous L.a0] := by simp [GatePhysical,PhysicalInstr,ProperGate,pa]
  have recs := narrowReceiver_physical (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle) (narrowSkywalkRecord_nodup L hv n hn hle)
  simp only [receiverUntick,gatePhysical_append]
  exact ⟨⟨⟨⟨prev,recs⟩,half⟩,cx⟩,sw⟩

end ECDSAAdd.Frontier.W.ReverseCarry

end
section
-- ===== BundleReverseCarryResources =====

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ECDSAAdd.Frontier.W.ReverseCarry
open ECDSAAdd ECDSAAdd.Arithmetic

theorem receiverSub_counts (q : Wire) (x y carry : List Wire)
    (hx : x.length=y.length) (hc : carry.length+1=y.length) :
    toffoliCount (receiverSub q x y carry)=y.length-2 ∧
    measurementCount (receiverSub q x y carry)=y.length-1 := by
  have a := receiverAdd_counts x y carry q hx hc
  have f := signComplement_counts q x
  have n := notRegister_counts y
  simp [receiverSub,toffoliCount_append,measurementCount_append,a.1,a.2,f.1,f.2,n.1,n.2]

theorem narrowReceiver_counts (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n) :
    toffoliCount (narrowReceiver L n)=n-2 ∧ measurementCount (narrowReceiver L n)=n-1 := by
  have v := L.views n hw
  have c := receiverSub_counts L.q L.xp L.yp L.carryLow
    (hw.x.trans hw.y.symm) (hw.carry.trans hw.y.symm)
  have f := signComplement_counts L.q L.yhigh
  have t := skywalkSignToggle_counts L.sx L.sy L.q
  simp [narrowReceiver,receiverUnrecord,v.1,v.2.1,v.2.2.1,v.2.2.2,
    toffoliCount_append,measurementCount_append,c.1,c.2,f.1,f.2,t.1,t.2,hw.y]

theorem receiverUnrecord_support (xlo ylo carry : List Wire) (sx sy q : Wire)
    (hx : (xlo++[sx]).length=(ylo++[sy]).length)
    (hc : carry.length+1=(ylo++[sy]).length) :
    wires (receiverUnrecord sx sy q (xlo++[sx]) (ylo++[sy]) carry) ⊆
      (q::((xlo++[sx])++(ylo++[sy])++carry)).toFinset := by
  let x := xlo++[sx]
  let y := ylo++[sy]
  have a := receiverAdd_support x y carry q hx hc
  have f := signComplement_wires_subset q x
  change wires (receiverUnrecord sx sy q x y carry) ⊆ (q::(x++y++carry)).toFinset
  intro w hw
  simp only [receiverUnrecord,receiverSub,wires_append,Finset.mem_union,
    skywalkSignToggle_wires,notRegister_wires] at hw
  have add (h : w ∈ wires (receiverAdd x y carry q)) := a h
  have fan (h : w ∈ wires (signComplement q x)) := f h
  simp only [List.mem_toFinset,List.mem_cons,List.mem_append] at hw ⊢ add fan
  simp only [x,y,List.mem_append,List.mem_singleton] at *
  tauto

theorem narrowReceiver_support (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n) :
    wires (narrowReceiver L n)⊆L.wires.toFinset := by
  have v := L.views n hw
  have h := receiverUnrecord_support L.xlo L.ylo L.carryLow L.sx L.sy L.q
    (hw.x.trans hw.y.symm) (hw.carry.trans hw.y.symm)
  change wires (receiverUnrecord L.sx L.sy L.q L.xp L.yp L.carryLow) ⊆
    (L.q::(L.xp++L.yp++L.carryLow)).toFinset at h
  have hf := signComplement_wires_subset L.q L.yhigh
  have small : (L.q::(L.xp++L.yp++L.carryLow)).toFinset⊆L.wires.toFinset := by
    intro a ha
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,NarrowSignedRecordLayout.wires,
      NarrowSignedRecordLayout.x,NarrowSignedRecordLayout.y,NarrowSignedRecordLayout.carry] at ha ⊢
    tauto
  have high : (L.q::L.yhigh).toFinset⊆L.wires.toFinset := by
    intro a ha
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,NarrowSignedRecordLayout.wires,
      NarrowSignedRecordLayout.x,NarrowSignedRecordLayout.y,NarrowSignedRecordLayout.carry] at ha ⊢
    tauto
  simp only [narrowReceiver,v.1,v.2.1,v.2.2.1,v.2.2.2,wires_append,Finset.union_subset_iff]
  exact ⟨hf.trans high,h.trans small⟩

theorem receiverUntick_counts (L : SkywalkIntegerLayout) (n : Nat) (hv : L.Valid)
    (hn : 0<n) (hle : n≤L.half.length) :
    toffoliCount (receiverUntick L n)=L.ah.length+(n-2) ∧
    measurementCount (receiverUntick L n)=n-1 := by
  have hl := L.high_lengths hv
  have nd : (L.a0::(L.ah++L.bh)).Nodup := by
    apply List.nodup_iff_count.mpr
    intro q
    have h := List.nodup_iff_count.mp (L.route_nodup hv) q
    simp only [List.count_cons] at h ⊢
    omega
  have sw := swapRegisters_resources L.a0 L.ah L.bh hl nd
  have half := skywalkSignedHalf_counts L.aSign L.ext
  have recs := narrowReceiver_counts (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle)
  simp [receiverUntick,toffoliCount_append,measurementCount_append,
    toffoliCount,measurementCount,sw.1,sw.2.1,half.1,half.2,recs.1,recs.2]
  omega

theorem receiverUntick_support (L : SkywalkIntegerLayout) (n : Nat) (hv : L.Valid)
    (hn : 0<n) (hle : n≤L.half.length) : wires (receiverUntick L n) ⊆ L.wires.toFinset := by
  have hl := L.high_lengths hv
  have hswap : wires (swapRegisters L.a0 L.ah L.bh)⊆L.wires.toFinset := by
    intro q hq
    have h := swapRegisters_wires L.a0 L.ah L.bh hl hq
    simp only [SkywalkIntegerLayout.wires,List.mem_toFinset,List.mem_cons,List.mem_append] at h ⊢
    tauto
  have hhalf : wires (skywalkSignedHalf L.aSign L.ext)⊆L.wires.toFinset := by
    rw [skywalkSignedHalf_wires]
    intro q hq
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · simp [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah]
    · simp [SkywalkIntegerLayout.wires]
  have hword := narrowReceiver_support (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle)
  have vv := narrowSkywalkRecord_views L hv n hn hle
  have hsigned : wires (narrowReceiver (narrowSkywalkRecordLayout L n) n) ⊆
        (L.history::(L.half++L.b++L.carry)).toFinset := by
    simpa only [NarrowSignedRecordLayout.wires,vv.1,vv.2.1,vv.2.2] using hword
  have hown : (L.history::(L.half++L.b++L.carry)).toFinset⊆L.wires.toFinset := by
    intro q hq
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.half,SkywalkIntegerLayout.b,
      List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hq ⊢
    tauto
  have hprevious : wires [.CX L.previous L.a0]⊆L.wires.toFinset := by
    simp [SkywalkIntegerLayout.wires,wires,Instr.wires]
  have hlow : wires [.CX L.a0 L.b0]⊆L.wires.toFinset := by
    intro q hq
    simp only [wires,Instr.wires,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.notMem_empty,or_false] at hq
    simp only [SkywalkIntegerLayout.wires,List.mem_toFinset,List.mem_cons,List.mem_append]
    tauto
  simp only [receiverUntick,wires_append,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨hprevious,hsigned.trans hown⟩,hhalf⟩,hlow⟩,hswap⟩

end ECDSAAdd.Frontier.W.ReverseCarry

end
section
-- ===== BundleReverseCarrySlots =====

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ECDSAAdd.Frontier.W.ReverseCarry
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Challenge ECDSAAdd.Baselines

theorem receiverAdd_slots (x y carry : List Wire) (cin : Wire)
    (hx : x.length=y.length) (hc : carry.length+1=y.length) :
    gateSlots (receiverAdd x y carry cin) ≤ gateSlots (addInPlace x y carry cin) := by
  induction y generalizing x carry cin with
  | nil => simp at hc
  | cons b bs ih =>
    cases x with
    | nil => simp at hx
    | cons a as =>
      cases bs with
      | nil =>
        have ha : as=[] := List.eq_nil_of_length_eq_zero (by simpa using hx)
        have hk : carry=[] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst as; subst carry
        simp [receiverAdd,addInPlace]
      | cons y ys =>
        cases as with
        | nil => simp at hx
        | cons x xs =>
          cases carry with
          | nil => simp at hc
          | cons k ks =>
            cases ys with
            | nil =>
              have ha : xs=[] := List.eq_nil_of_length_eq_zero (by simpa using hx)
              have hk : ks=[] := List.eq_nil_of_length_eq_zero (by simpa using hc)
              subst xs; subst ks
              simp [receiverAdd,addInPlace,gateSlots_append,gateSlots_cons,gateSlots_nil,
                instructionSlots,majority_gateSlots,eraseCarry_gateSlots]
            | cons z zs =>
              have hrec := ih (x::xs) ks k (by simpa using hx) (by simpa using hc)
              simp only [receiverAdd,List.cons_ne_nil,and_false,if_false,addInPlace,
                gateSlots_append,majority_gateSlots,eraseCarry_gateSlots,gateSlots_cons,
                gateSlots_nil,instructionSlots]
              omega

theorem receiverSub_slots (q : Wire) (x y carry : List Wire)
    (hx : x.length=y.length) (hc : carry.length+1=y.length) :
    gateSlots (receiverSub q x y carry) ≤ gateSlots (signedSub q x y carry) := by
  have h := receiverAdd_slots x y carry q hx hc
  simp only [receiverSub,signedSub,signedAdd,gateSlots_append]
  omega

theorem narrowReceiver_slots (L : NarrowSignedRecordLayout) (n : Nat) (hw : L.Widths n) :
    gateSlots (narrowReceiver L n) ≤ gateSlots (narrowSignedUnrecord L n) := by
  have v := L.views n hw
  have h := receiverSub_slots L.q L.xp L.yp L.carryLow
    (hw.x.trans hw.y.symm) (hw.carry.trans hw.y.symm)
  simp only [narrowReceiver,narrowSignedUnrecord,receiverUnrecord,signedUnrecord,
    v.1,v.2.1,v.2.2.1,v.2.2.2,gateSlots_append]
  omega

theorem receiverUntick_slots (L : SkywalkIntegerLayout) (n : Nat) (hv : L.Valid)
    (hn : 0<n) (hle : n≤L.half.length) :
    gateSlots (receiverUntick L n) ≤ gateSlots (narrowSkywalkUntick L n) := by
  have h := narrowReceiver_slots (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle)
  simp only [receiverUntick,narrowSkywalkUntick,gateSlots_append]
  omega

end ECDSAAdd.Frontier.W.ReverseCarry
end
-- ===== ECDSAAdd.Submission.Entrant.OBSigma5 =====
section

/-! Late-sign placement, adapted from accepted submission12159df8-70b5-4718-9aef-847528abd574,
commit b2d461e7c85fef3e9360d1c5bfbb237687ee2578 (OBSigma/OBInteger).
The integer programs use the local five-trit codec. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Frontier.OB5
open Arithmetic MappedCompressed Secp256k1 History5

def sig (i : Nat) (q : Wire) : Wire :=
  if (1301 ≤ q ∧ q ≤ 1044+i) ∨ (2069 ≤ q+i ∧ q ≤ 1812) then 3113-q else q

def sigNat (i q : Nat) : Nat :=
  if (1301 ≤ q ∧ q ≤ 1044+i) ∨ (2069 ≤ q+i ∧ q ≤ 1812) then 3113-q else q

theorem sig_nat (i : Nat) (q : Wire) : sig i q = sigNat i q := rfl

theorem sig_invol (i : Nat) (hi : i ≤ 511) (q : Wire) : sig i (sig i q) = q := by
  show sigNat i (sigNat i q) = (q : Nat)
  unfold sigNat
  split_ifs <;> omega

theorem sig_injective (i : Nat) (hi : i ≤ 511) : Function.Injective (sig i) := by
  intro a b h
  rw [← sig_invol i hi a, ← sig_invol i hi b, h]

theorem sig_zero (q : Wire) : sig 0 q = q := by
  show sigNat 0 q = (q : Nat)
  unfold sigNat
  split_ifs <;> omega

theorem sig_base (k l : Nat) (hk : k ≤ 511) : sig k (base l) =
    base (if (1285 ≤ l ∧ l ≤ 1028+k) ∨ (2053 ≤ l+k ∧ l ≤ 1796) then 3081-l else l) := by
  show sigNat k (l+16) =
    ((if (1285 ≤ l ∧ l ≤ 1028+k) ∨ (2053 ≤ l+k ∧ l ≤ 1796) then 3081-l else l) + 16 : Nat)
  unfold sigNat
  split_ifs <;> omega

/-- Consecutive placements differ only on the two exchanged sites of tick `i`. -/
theorem sigNat_step (i : Nat) (hi : i ≤ 511) (q : Nat) :
    sigNat (i-1) q = sigNat i q ∨
    (257 ≤ i ∧ (sigNat (i-1) q = 1044+i ∨ sigNat (i-1) q = 2069-i) ∧
      (sigNat i q = 1044+i ∨ sigNat i q = 2069-i)) := by
  unfold sigNat
  split_ifs <;> omega

theorem pull_invol (i : Nat) (hi : i ≤ 511) (s : State) :
    pullState (sig i) (pullState (sig i) s) = s := by
  apply State.extensionality
  · rfl
  · funext q
    show s.basis (sig i (sig i q)) = s.basis q
    rw [sig_invol i hi]

/-- A block renamed by `sig i` acts on the placed state as the block on the
logical state. -/
theorem run_rename (i : Nat) (hi : i ≤ 511) (P : Program) (m : List Bool) (t : State) :
    run (renameProgram (sig i) P) m (pullState (sig i) t) =
      pullState (sig i) (run P m t) := by
  have h := ECDSAAdd.run_rename (sig i) (sig_injective i hi) P m (pullState (sig i) t)
  rw [pull_invol i hi t] at h
  rw [← h, pull_invol i hi]

/-- The placement change before tick `i` is gate-free when its two sites are clean. -/
theorem pull_step (i : Nat) (hi : i ≤ 511) (t : State)
    (h1 : t.basis (base (1028+i)) = false) (h2 : 257 ≤ i → t.basis (base (2053-i)) = false) :
    pullState (sig (i-1)) t = pullState (sig i) t := by
  apply State.extensionality
  · rfl
  · funext q
    show t.basis (sig (i-1) q) = t.basis (sig i q)
    have b1 : base (1028+i) = 1044+i := by show 1028+i+16 = 1044+i; omega
    have b2 : base (2053-i) = 2069-i := by show 2053-i+16 = 2069-i; omega
    rw [b1] at h1
    rw [b2] at h2
    rw [sig_nat, sig_nat]
    rcases sigNat_step i hi q with e | ⟨big, e1, e2⟩
    · rw [e]
    · have z2 := h2 big
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2] <;> simp only [h1, z2]


end ECDSAAdd.Frontier.OB5

end


