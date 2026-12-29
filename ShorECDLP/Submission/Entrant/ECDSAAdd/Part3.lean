-- Vendored from ECDSAAdd (ecdsa.fail Lean challenge), Apache-2.0, Copyright 2026 Runzhou Tao, Anirudh and ECDSAAdd contributors; 156 source modules at c3f340a (listed in MODULES.txt), concatenated. Changes: module paths, expanded notation, private-name renames.
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part1
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part2
import Mathlib.Tactic

-- source: ECDSAAdd/Arithmetic/PointSquarePhysical.lean
noncomputable section
namespace ECDSAAdd.Arithmetic
open RecordedQuantum

theorem gatePhysical_rename (f : Wire → Wire) (hf : Function.Injective f)
    (p : Program) (hp : GatePhysical p) : GatePhysical (renameProgram f p) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have h := hp j hj
  cases j <;> simp_all [renameInstr,PhysicalInstr,ProperGate, hf.eq_iff]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactWalkPhysical.lean
noncomputable section
namespace ECDSAAdd.Arithmetic
open RecordedQuantum

theorem signComplement_physical (q : Wire) (xs : List Wire) (hq : q ∉ xs) :
    GatePhysical (signComplement q xs) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact fun he => hq (he ▸ hx)

theorem signedWords_physical (q : Wire) (x y carry : List Wire)
    (hn : (q::x++y++carry).Nodup) :
    GatePhysical (signedAdd q x y carry) ∧ GatePhysical (signedSub q x y carry) := by
  have away : q ∉ x := fun hx => (List.nodup_cons.mp hn).1 (by simp [hx])
  have fan := signComplement_physical q x away
  have add := addInPlace_physical x y carry q hn
  have nots := notRegister_physical y
  have h : GatePhysical (signedAdd q x y carry) := by
    simpa only [signedAdd,gatePhysical_append] using And.intro (And.intro fan add) fan
  exact ⟨h,by simpa only [signedSub,gatePhysical_append] using And.intro (And.intro nots h) nots⟩

theorem narrowRecords_physical (L : NarrowSignedRecordLayout) (n : Nat)
    (hw : L.Widths n) (hn : L.wires.Nodup) :
    GatePhysical (narrowSignedRecord L n) ∧ GatePhysical (narrowSignedUnrecord L n) := by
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
  have a := signedWords_physical L.q L.xp L.yp L.carryLow nd
  have f := signComplement_physical L.q L.yhigh (L.q_high hn)
  simp only [narrowSignedRecord,narrowSignedUnrecord,signedRecord,signedUnrecord,
    view.1,view.2.1,view.2.2.1,view.2.2.2,gatePhysical_append]
  exact ⟨⟨⟨⟨toggle,a.1⟩,toggle⟩,f⟩,⟨f,⟨toggle,a.2⟩,toggle⟩⟩

theorem narrowTicks_physical (L : SkywalkIntegerLayout) (n : Nat) (hv : L.Valid)
    (hn : 0<n) (hle : n≤L.half.length) :
    GatePhysical (narrowSkywalkTick L n) ∧ GatePhysical (narrowSkywalkUntick L n) := by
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
  have recs := narrowRecords_physical (narrowSkywalkRecordLayout L n) n
    (narrowSkywalkRecord_widths L hv n hn hle) (narrowSkywalkRecord_nodup L hv n hn hle)
  simp only [narrowSkywalkTick,narrowSkywalkUntick,skywalkRoute,gatePhysical_append]
  exact ⟨⟨⟨⟨⟨sw,cx⟩,half⟩,recs.1⟩,prev⟩,⟨⟨⟨⟨prev,recs.2⟩,half⟩,cx⟩,sw⟩⟩

theorem compactSigns_physical (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid) :
    GatePhysical (compactSkywalkSignRelease L) ∧ GatePhysical (compactSkywalkSignExpand L) :=
  ⟨signComplement_physical L.sign L.released (L.signAway hv),
   signComplement_physical L.sign L.released (L.signAway hv)⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/MappedCompressedAllocationSites.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic.MappedCompressed

def base (q : Nat) : Wire := q+16
theorem base_injective : Function.Injective base := by
  intro a b h
  change a+16=b+16 at h
  exact Nat.add_right_cancel h
theorem base_pool_nodup : (skywalkPoolWires base).Nodup := by
  apply List.Nodup.map_on
  · intro a _ b _ h; exact base_injective h
  · exact List.nodup_range'

end ECDSAAdd.Arithmetic.MappedCompressed
end

-- source: ECDSAAdd/Math/SkywalkTerminationBudget.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.SkywalkNat

/-- A terminal logical state is padded by genuine identity transitions. -/
theorem iter_fixed_of_u_zero (z : State) (i : Nat) (hz : z.u=0) :
    step^[i] z=z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [step,hz,if_true]

/-- Strict value widths lose one unit of total exponent at a nonterminal step.
The small-source odd branch exchanges the two exponent witnesses. No sampled
width, bitLength estimate, or product-only rounding is used. -/
theorem step_exponent_budget (z : State) (a b : Nat)
    (hu0 : 0<z.u) (hv0 : 0<z.v) (hu : z.u<2^a) (hv : z.v<2^b) :
    ∃ a' b', a'+b'+1=a+b ∧ (step z).u<2^a' ∧ (step z).v<2^b' := by
  cases a with
  | zero => simp only [pow_zero] at hu; omega
  | succ a =>
    cases b with
    | zero => simp only [pow_zero] at hv; omega
    | succ b =>
      have ua : z.u<2^a*2 := by simpa only [pow_succ] using hu
      have vb : z.v<2^b*2 := by simpa only [pow_succ] using hv
      have uh : z.u/2<2^a := by omega
      have ud : (z.u-z.v)/2<2^a := by omega
      have vd : (z.v-z.u)/2<2^b := by omega
      have hz : z.u≠0 := by omega
      by_cases he : z.u%2=0
      · refine ⟨a,b+1,by omega,?_,?_⟩
        · simpa only [step,if_neg hz,if_pos he] using uh
        · simpa only [step,if_neg hz,if_pos he] using hv
      · by_cases hle : z.v≤z.u
        · refine ⟨a,b+1,by omega,?_,?_⟩
          · simpa only [step,if_neg hz,if_neg he,if_pos hle] using ud
          · simpa only [step,if_neg hz,if_neg he,if_pos hle] using hv
        · refine ⟨b,a+1,by omega,?_,?_⟩
          · simpa only [step,if_neg hz,if_neg he,if_neg hle] using vd
          · simpa only [step,if_neg hz,if_neg he,if_neg hle] using hu

private theorem budget_aux : ∀ k a b (z : State), a+b=k →
    0<z.v → z.v%2=1 → z.u<2^a → z.v<2^b →
      (step^[k-1] z).u=0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b z hab hv0 hvodd hu hv
    by_cases hz : z.u=0
    · rw [iter_fixed_of_u_zero z (k-1) hz]
      exact hz
    · have hu0 : 0<z.u := Nat.pos_of_ne_zero hz
      obtain ⟨a',b',hnext,hu',hv'⟩ := step_exponent_budget z a b hu0 hv0 hu hv
      have lower : a'+b'<k := by omega
      have valid := step_v_odd_pos z hv0 hvodd
      have tail := ih (a'+b') lower a' b' (step z) rfl
        valid.1 valid.2 hu' hv'
      have huExp : 0<a := by
        by_contra h
        have ha : a=0 := by omega
        rw [ha,pow_zero] at hu
        omega
      have hvExp : 0<b := by
        by_contra h
        have hb : b=0 := by omega
        rw [hb,pow_zero] at hv
        omega
      have rounds : k-1=(a'+b'-1)+1 := by omega
      rw [rounds,Function.iterate_succ_apply]
      exact tail

/-- Positive odd v and two strict width witnesses give a+b−1 rounds,
including initially terminal states and every terminal padding suffix. -/
theorem iter_u_zero_budget (z : State) (a b : Nat) (hv0 : 0<z.v)
    (hvodd : z.v%2=1) (hu : z.u<2^a) (hv : z.v<2^b) :
    (step^[a+b-1] z).u=0 :=
  budget_aux (a+b) a b z rfl hv0 hvodd hu hv

attribute [local irreducible] Nat.iterate

/-- Exact all-input termination, one round stronger than the product bound.
The unchanged coprimality/odd-positive hypotheses identify terminal v=1. -/
theorem terminates_2n_sub_one (p x n : Nat) (hp0 : 0<p) (_hx0 : 0<x)
    (hpodd : p%2=1) (hp : p<2^n) (hx : x<2^n) (hc : x.Coprime p) :
    (step^[2*n-1] (init x p)).u=0 ∧ (step^[2*n-1] (init x p)).v=1 := by
  have hu := iter_u_zero_budget (init x p) n n hp0 hpodd hx hp
  have index : n+n-1=2*n-1 := by omega
  rw [index] at hu
  have valid := iter_valid (2*n-1) (init x p) hp0 hpodd
  have hg : (step^[2*n-1] (init x p)).u.gcd (step^[2*n-1] (init x p)).v=1 :=
    valid.2.2.trans hc
  rw [hu,Nat.gcd_zero_left] at hg
  exact ⟨hu,hg⟩


/-- Complete256-bit canonical range: the state before round512 is terminal. -/
theorem terminates_511 (p x : Nat) (hp0 : 0<p) (hx0 : 0<x)
    (hpodd : p%2=1) (hp : p<2^256) (hx : x<p) (hc : x.Coprime p) :
    (step^[511] (init x p)).u=0 ∧ (step^[511] (init x p)).v=1 := by
  simpa only [Nat.reduceMul,Nat.reduceSub] using
    (terminates_2n_sub_one p x 256 hp0 hx0 hpodd hp (hx.trans hp) hc)


end ECDSAAdd.SkywalkNat
end

-- source: ECDSAAdd/Framework/CertifiedProgram.lean
noncomputable section

namespace ECDSAAdd

/-- Kernel-sealed executable packaging, with its original code certified in
the result type. No proof proposition or evaluator result is assumed. -/
noncomputable def certifiedProgram (P : Program) : {Q : Program // Q=P} :=
  Classical.choice ⟨⟨P,rfl⟩⟩

noncomputable def sealedProgram (P : Program) : Program := (certifiedProgram P).val

theorem sealedProgram_eq (P : Program) : sealedProgram P=P :=
  (certifiedProgram P).property

theorem sealedProgram_run (P : Program) (m : List Bool) (s : State) :
    run (sealedProgram P) m s=run P m s :=
  congrArg (fun Q : Program => run Q m s) (sealedProgram_eq P)

theorem sealedProgram_cost (P : Program) :
    toffoliCount (sealedProgram P)=toffoliCount P ∧
    measurementCount (sealedProgram P)=measurementCount P ∧
    wires (sealedProgram P)=wires P := by
  rw [sealedProgram_eq]
  exact ⟨rfl,rfl,rfl⟩

end ECDSAAdd
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectProgram.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace ECDSAAdd.Arithmetic.NativeFirstDirect
open Secp256k1

def hConstant : Nat := (p+1)/2
def kConstant (inverse odd : Bool) : Nat :=
  if inverse then if odd then (p-1)/2 else 2^258-p
  else if odd then 2^258-(p-1)/2 else p

def hBits (w : Nat → Wire) (inverse : Bool) : List MappedBit :=
  (List.range 253).map (fun j =>
    if (if inverse then 2^256-hConstant else hConstant).testBit (j+3)
    then {wire:=some (w 1028),flip:=false} else {wire:=none,flip:=false})

def kBits (w : Nat → Wire) (inverse : Bool) : List MappedBit :=
  (List.range 257).map (fun j =>
    let a := (kConstant inverse false).testBit (j+1)
    let b := (kConstant inverse true).testBit (j+1)
    if a=b then {wire:=none,flip:=a}
    else {wire:=some (w 1028),flip:=a})

def hAdd (w : Nat → Wire) (inverse : Bool) : Program :=
  mappedAdd (hBits w inverse) (wireBlock w 4 253) (wireBlock w 1540 252) (w 1797)

def kAdd (w : Nat → Wire) (inverse : Bool) : Program :=
  mappedAdd (kBits w inverse) (wireBlock w 771 257) (wireBlock w 1540 256) (w 770)++
    [.X (w 770)]

def lowCopy (w : Nat → Wire) : Program :=
  copyRegister none (wireBlock w 771 255) (wireBlock w 1 255)

def forward (w : Nat → Wire) : Program :=
  [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)]++
  lowCopy w++hAdd w false++[.CX (w 1028) (w 770)]++
  rotateRight (wireBlock w 770 258)++kAdd w false

def inverse (w : Nat → Wire) : Program :=
  kAdd w true++rotateLeft (wireBlock w 770 258)++
  [.CX (w 1028) (w 770)]++hAdd w true++lowCopy w++
  [.X (w 0),.CX (w 1028) (w 0),.CX (w 770) (w 1028)]

theorem hBits_length (w : Nat → Wire) (inverse : Bool) :
    (hBits w inverse).length=253 := by simp [hBits]
theorem kBits_length (w : Nat → Wire) (inverse : Bool) :
    (kBits w inverse).length=257 := by simp [kBits]

theorem hAdd_counts (w : Nat → Wire) (inverse : Bool) :
    toffoliCount (hAdd w inverse)=252 ∧ measurementCount (hAdd w inverse)=252 := by
  have h := mappedAdd_counts (hBits w inverse) (wireBlock w 4 253)
    (wireBlock w 1540 252) (w 1797)
    (by simp [hBits_length,wireBlock_length]) (by simp [wireBlock_length])
  simpa [hAdd,wireBlock_length] using h

theorem kAdd_counts (w : Nat → Wire) (inverse : Bool) :
    toffoliCount (kAdd w inverse)=256 ∧ measurementCount (kAdd w inverse)=256 := by
  have h := mappedAdd_counts (kBits w inverse) (wireBlock w 771 257)
    (wireBlock w 1540 256) (w 770)
    (by simp [kBits_length,wireBlock_length]) (by simp [wireBlock_length])
  simp only [wireBlock_length] at h
  simp [kAdd,toffoliCount_append,measurementCount_append,h.1,h.2,toffoliCount,measurementCount]

theorem lowCopy_counts (w : Nat → Wire) :
    toffoliCount (lowCopy w)=0 ∧ measurementCount (lowCopy w)=0 := by
  have h := copyRegister_counts none (wireBlock w 771 255) (wireBlock w 1 255)
    (by simp [wireBlock_length])
  simpa [lowCopy] using h

theorem forward_counts (w : Nat → Wire) :
    toffoliCount (forward w)=508 ∧ measurementCount (forward w)=508 := by
  have h := hAdd_counts w false
  have k := kAdd_counts w false
  have c := lowCopy_counts w
  have r := rotate_counts (wireBlock w 770 258)
  have ht1 : toffoliCount [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)] = 0 := rfl
  have hm1 : measurementCount [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)] = 0 := rfl
  have ht2 : toffoliCount [.CX (w 1028) (w 770)] = 0 := rfl
  have hm2 : measurementCount [.CX (w 1028) (w 770)] = 0 := rfl
  simp only [forward, toffoliCount_append, measurementCount_append, h.1, h.2, k.1, k.2,
    c.1, c.2, r.1, r.2.1, ht1, hm1, ht2, hm2]
  exact ⟨trivial, trivial⟩


end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectLayout.lean
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect

theorem index_ne (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (i j : Nat) (hi : i<1798) (hj : j<1798) (hne : i≠j) : w i≠w j := by
  intro h
  exact hne (skywalkPool_index_inj w hn i j hi hj h)

theorem block_not_mem (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (i a n : Nat) (hi : i<1798) (ha : a+n≤1798)
    (sep : i < a ∨ a + n ≤ i) : w i ∉ wireBlock w a n := by
  intro h
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  simp only [List.mem_range'_1] at hj
  have eq := skywalkPool_index_inj w hn i j hi (by omega) he.symm
  omega

theorem block_nodup (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (a n : Nat) (ha : a+n≤1798) : (wireBlock w a n).Nodup := by
  apply List.Nodup.map_on
  · intro i hi j hj he
    simp only [List.mem_range'_1] at hi hj
    exact skywalkPool_index_inj w hn i j (by omega) (by omega) he
  · exact List.nodup_range'

theorem block_disjoint (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (a n b m : Nat) (ha : a+n≤1798) (hb : b+m≤1798)
    (sep : a+n≤b ∨ b+m≤a) :
    List.Disjoint (wireBlock w a n) (wireBlock w b m) := by
  apply List.disjoint_left.mpr
  intro q hq hk
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
  obtain ⟨j,hj,hf⟩ := List.mem_map.mp hk
  simp only [List.mem_range'_1] at hi hj
  have eq := skywalkPool_index_inj w hn i j (by omega) (by omega) (he.trans hf.symm)
  omega

theorem block_subset (w : Nat → Wire) (a n m : Nat) (h : n≤m) :
    ∀q∈wireBlock w a n,q∈wireBlock w a m := by
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
  apply List.mem_map.mpr
  refine ⟨i,?_,he⟩
  simp only [List.mem_range'_1] at hi ⊢
  omega

private theorem two_ranges_nd (a n b m : Nat) (sep : a+n≤b) :
    (List.range' a n++List.range' b m).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_range',List.nodup_range',?_⟩
  apply List.disjoint_left.mpr
  intro q hq hk
  simp only [List.mem_range'_1] at hq hk
  omega

private theorem map_pool_nd (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (ids : List Nat) (hi : ∀i∈ids,i<1798) (hd : ids.Nodup) : (ids.map w).Nodup := by
  apply List.Nodup.map_on
  · intro i him j hjm he
    exact skywalkPool_index_inj w hn i j (hi i him) (hi j hjm) he
  · exact hd

theorem h_inputs_nd (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    (w 1797::(wireBlock w 4 253++wireBlock w 1540 252)).Nodup := by
  have hd : (1797::(List.range' 4 253++List.range' 1540 252)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,two_ranges_nd 4 253 1540 252 (by omega)⟩
    intro h
    simp only [List.mem_append,List.mem_range'_1] at h
    omega
  have a := map_pool_nd w hn _ (by
    intro i hi
    simp only [List.mem_cons,List.mem_append,List.mem_range'_1] at hi
    omega) hd
  simpa only [List.map_cons,List.map_append,wireBlock] using a

theorem k_inputs_nd (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    (w 770::(wireBlock w 771 257++wireBlock w 1540 256)).Nodup := by
  have hd : (770::(List.range' 771 257++List.range' 1540 256)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,two_ranges_nd 771 257 1540 256 (by omega)⟩
    intro h
    simp only [List.mem_append,List.mem_range'_1] at h
    omega
  have a := map_pool_nd w hn _ (by
    intro i hi
    simp only [List.mem_cons,List.mem_append,List.mem_range'_1] at hi
    omega) hd
  simpa only [List.map_cons,List.map_append,wireBlock] using a

private theorem flag_choice_wire (flag q : Wire) (bit : Bool)
    (hq : q∈(if bit then ({wire:=some flag,flip:=false} : MappedBit)
      else {wire:=none,flip:=false}).wire.toList) : q=flag := by
  cases bit <;> simp_all

theorem hBits_wire (w : Nat → Wire) (inverse : Bool) (q : Wire)
    (hq : q∈mappedWires (hBits w inverse)) : q=w 1028 := by
  obtain ⟨bit,hbit,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨j,_hj,rfl⟩ := List.mem_map.mp hbit
  exact flag_choice_wire (w 1028) q
    ((if inverse then 2^256-hConstant else hConstant).testBit (j+3)) hq

theorem kBits_wire (w : Nat → Wire) (inverse : Bool) (q : Wire)
    (hq : q∈mappedWires (kBits w inverse)) : q=w 1028 := by
  obtain ⟨bit,hbit,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨j,_hj,rfl⟩ := List.mem_map.mp hbit
  dsimp only at hq
  split at hq <;> simp_all

theorem h_sources_fresh (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (inverse : Bool) : ∀q∈mappedWires (hBits w inverse),
      q∉w 1797::(wireBlock w 4 253++wireBlock w 1540 252) := by
  intro q hq
  rw [hBits_wire w inverse q hq]
  simp only [List.mem_cons,List.mem_append,not_or]
  exact ⟨index_ne w hn 1028 1797 (by omega) (by omega) (by omega),
    block_not_mem w hn 1028 4 253 (by omega) (by omega) (by omega),
    block_not_mem w hn 1028 1540 252 (by omega) (by omega) (by omega)⟩

theorem k_sources_fresh (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (inverse : Bool) : ∀q∈mappedWires (kBits w inverse),
      q∉w 770::(wireBlock w 771 257++wireBlock w 1540 256) := by
  intro q hq
  rw [kBits_wire w inverse q hq]
  simp only [List.mem_cons,List.mem_append,not_or]
  exact ⟨index_ne w hn 1028 770 (by omega) (by omega) (by omega),
    block_not_mem w hn 1028 771 257 (by omega) (by omega) (by omega),
    block_not_mem w hn 1028 1540 256 (by omega) (by omega) (by omega)⟩

theorem copy_inputs_nd (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    (wireBlock w 771 255++wireBlock w 1 255).Nodup := by
  exact List.nodup_append'.mpr ⟨block_nodup w hn _ _ (by omega),
    block_nodup w hn _ _ (by omega),block_disjoint w hn _ _ _ _ (by omega) (by omega) (by omega)⟩

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectSupport.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
attribute [local irreducible] mappedAdd hAdd kAdd lowCopy forward inverse wires

/-- All actual quantum sites, including retained sign and carry-in. -/
def prefixSites (w : Nat → Wire) : List Wire :=
  wireBlock w 0 257 ++ wireBlock w 770 258 ++ wireBlock w 1540 256 ++
    [w 1028,w 1797]

private theorem block_inside (w : Nat → Wire) (a n : Nat)
    (ha : a+n≤257 ∨ (770≤a ∧ a+n≤1028) ∨ (1540≤a ∧ a+n≤1796)) :
    ∀q∈wireBlock w a n,q∈prefixSites w := by
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  have mem (b m : Nat) (hb : b ≤ i ∧ i < b+m) : q∈wireBlock w b m := by
    apply List.mem_map.mpr
    exact ⟨i,by simpa only [List.mem_range'_1] using hb,he⟩
  simp only [prefixSites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  rcases ha with h|h|h
  · exact Or.inl (Or.inl (Or.inl (mem 0 257 (by omega))))
  · exact Or.inl (Or.inl (Or.inr (mem 770 258 (by omega))))
  · exact Or.inl (Or.inr (mem 1540 256 (by omega)))

private theorem scalar_inside (w : Nat → Wire) (i : Nat)
    (hi : i=0 ∨ i=770 ∨ i=1028 ∨ i=1797) : w i∈prefixSites w := by
  rcases hi with rfl|rfl|rfl|rfl
  · exact block_inside w 0 257 (by omega) _ (by simp [wireBlock,List.range'])
  · exact block_inside w 770 258 (by omega) _ (by simp [wireBlock,List.range'])
  · simp [prefixSites]
  · simp [prefixSites]

private theorem h_support (w : Nat → Wire) (inv : Bool) :
    wires (hAdd w inv) ⊆ (prefixSites w).toFinset := by
  rw [hAdd]
  apply Finset.Subset.trans (mappedAdd_wires_subset (hBits w inv)
    (wireBlock w 4 253) (wireBlock w 1540 252) (w 1797))
  intro q hq
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
  rcases hq with ((hq|hq)|hq)|hq
  · rw [hBits_wire w inv q hq]
    exact scalar_inside w 1028 (by omega)
  · exact block_inside w 4 253 (by omega) q hq
  · exact block_inside w 1540 252 (by omega) q hq
  · subst q; exact scalar_inside w 1797 (by omega)

private theorem k_support (w : Nat → Wire) (inv : Bool) :
    wires (kAdd w inv) ⊆ (prefixSites w).toFinset := by
  intro q hq
  simp only [kAdd,wires_append,Finset.mem_union] at hq
  rcases hq with hq|hq
  · have h := mappedAdd_wires_subset (kBits w inv) (wireBlock w 771 257)
      (wireBlock w 1540 256) (w 770) hq
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    apply List.mem_toFinset.mpr
    rcases h with ((h|h)|h)|h
    · rw [kBits_wire w inv q h]; exact scalar_inside w 1028 (by omega)
    · exact block_inside w 771 257 (by omega) q h
    · exact block_inside w 1540 256 (by omega) q h
    · subst q; exact scalar_inside w 770 (by omega)
  · have eq : q=w 770 := by simpa [wires,Instr.wires] using hq
    subst q; exact List.mem_toFinset.mpr (scalar_inside w 770 (by omega))

private theorem copy_support (w : Nat → Wire) :
    wires (lowCopy w) ⊆ (prefixSites w).toFinset := by
  have hn : wireBlock w 771 255 ≠ [] := by
    intro h
    have hl := wireBlock_length w 771 255
    rw [h] at hl
    simp at hl
  rw [lowCopy,copyRegister_wires none _ _ (by simp [wireBlock_length])]
  simp only [List.isEmpty_iff,hn,if_false,Option.toList_none,List.nil_append]
  intro q hq
  simp only [List.mem_toFinset,List.mem_append] at hq
  apply List.mem_toFinset.mpr
  rcases hq with hq|hq
  · exact block_inside w 771 255 (by omega) q hq
  · exact block_inside w 1 255 (by omega) q hq

theorem prefix_support (w : Nat → Wire) :
    wires (forward w) ⊆ (prefixSites w).toFinset ∧
    wires (inverse w) ⊆ (prefixSites w).toFinset := by
  have hr := rotate_wires (wireBlock w 770 258)
  simp only [wireBlock_length,show ¬(258<2) by omega,if_false] at hr
  have rR : wires (rotateRight (wireBlock w 770 258)) ⊆ (prefixSites w).toFinset := by
    intro q hq
    rw [hr.1] at hq
    exact List.mem_toFinset.mpr (block_inside w 770 258 (by omega) q (List.mem_toFinset.mp hq))
  have rL : wires (rotateLeft (wireBlock w 770 258)) ⊆ (prefixSites w).toFinset := by
    intro q hq
    rw [hr.2] at hq
    exact List.mem_toFinset.mpr (block_inside w 770 258 (by omega) q (List.mem_toFinset.mp hq))
  have h0 := List.mem_toFinset.mpr (scalar_inside w 0 (by omega))
  have hB := List.mem_toFinset.mpr (scalar_inside w 770 (by omega))
  have hS := List.mem_toFinset.mpr (scalar_inside w 1028 (by omega))
  constructor <;> intro q hq
  · simp only [forward,wires_append,Finset.mem_union] at hq
    rcases hq with ((((hq|hq)|hq)|hq)|hq)|hq
    · simp [wires,Instr.wires] at hq
      rcases hq with rfl|rfl|rfl <;> assumption
    · exact copy_support w hq
    · exact h_support w false hq
    · simp [wires,Instr.wires] at hq
      rcases hq with rfl|rfl <;> assumption
    · exact rR hq
    · exact k_support w false hq
  · simp only [inverse,wires_append,Finset.mem_union] at hq
    rcases hq with ((((hq|hq)|hq)|hq)|hq)|hq
    · exact k_support w true hq
    · exact rL hq
    · simp [wires,Instr.wires] at hq
      rcases hq with rfl|rfl <;> assumption
    · exact h_support w true hq
    · exact copy_support w hq
    · simp [wires,Instr.wires] at hq
      rcases hq with rfl|rfl|rfl <;> assumption


end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/KnownOutputAdder.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Arithmetic.KnownOutputAdder

def boolValue : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*boolValue bs

def sumBits : List MappedBit → List Wire → Bool → BasisState → List Bool
  | b::bs,y::ys,c,s =>
      sumBit (b.value s) (s y) c :: sumBits bs ys (carryBit (b.value s) (s y) c) s
  | _,_,_,_ => []

theorem sumBits_length (bits : List MappedBit) (ys : List Wire) (c : Bool)
    (s : BasisState) (hl : bits.length=ys.length) :
    (sumBits bits ys c s).length=ys.length := by
  induction ys generalizing bits c with
  | nil => simp [sumBits]
  | cons y ys ih =>
    cases bits with
    | nil => simp at hl
    | cons b bs => simp [sumBits,ih bs _ (by simpa using hl)]

theorem sumBits_value (bits : List MappedBit) (ys : List Wire) (c : Bool)
    (s : BasisState) (hl : bits.length=ys.length) :
    boolValue (sumBits bits ys c s)=
      (mappedValue bits s+regValue ys s+c.toNat)%2^ys.length := by
  induction ys generalizing bits c with
  | nil =>
    have h : bits=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [h,sumBits,boolValue,mappedValue,regValue,Nat.mod_one]
  | cons y ys ih =>
    cases bits with
    | nil => simp at hl
    | cons b bs =>
      rw [sumBits,boolValue,ih bs _ (by simpa using hl)]
      simpa only [mappedValue,regValue,List.length_cons,List.foldr_cons,
        Bool.toNat,Bool.cond_eq_ite] using
        sum_value_step (b.value s) (s y) c (mappedValue bs s) (regValue ys s) ys.length

theorem boolValue_injective (xs ys : List Bool) (hl : xs.length=ys.length)
    (hv : boolValue xs=boolValue ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys=[] := List.eq_nil_of_length_eq_zero (by simpa using hl.symm)
    simp [h]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [boolValue] at hv
      have bits : x=y := by
        cases x <;> cases y <;> simp only [Bool.toNat_false,Bool.toNat_true] at hv ⊢
        all_goals first | rfl | omega
      subst y
      have tails : boolValue xs=boolValue ys := by omega
      exact congrArg (List.cons x) (ih ys (by simpa using hl) tails)

theorem mapped_boolValue (bits : List MappedBit) (s : BasisState) :
    boolValue (bits.map (fun b => b.value s))=mappedValue bits s := by
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [boolValue,mappedValue,ih]

def Ready (bits sums : List MappedBit) (ys : List Wire) (c : Bool) (s : BasisState) : Prop :=
  sums.map (fun b => b.value s)=sumBits bits ys c s

theorem ready_of_value (bits sums : List MappedBit) (ys : List Wire) (c : Bool)
    (s : BasisState) (hl : bits.length=ys.length) (hs : sums.length=ys.length)
    (hv : mappedValue sums s=(mappedValue bits s+regValue ys s+c.toNat)%2^ys.length) :
    Ready bits sums ys c s := by
  apply boolValue_injective
  · simp [hs,sumBits_length bits ys c s hl]
  · rw [mapped_boolValue,hv,sumBits_value bits ys c s hl]

def xorBit (b : MappedBit) (target : Wire) : Program :=
  (match b.wire with | none => [] | some a => [.CX a target])++
    (if b.flip then [.X target] else [])

def prepare (b desired : MappedBit) (nextTarget carry : Wire) : Program :=
  [.CX nextTarget carry]++xorBit b carry++xorBit desired carry

/-- Same full bank as the ordinary adder. Its carry producers are replaced
by affine reads of a disjoint, immutable complete sum witness. -/
def program : List MappedBit → List Wire → List MappedBit → List Wire → Wire → Program
  | b::b'::bs,y::y'::ys,d::d'::ds,c::cs,cin =>
      prepare b' d' y' c++program (b'::bs) (y'::ys) (d'::ds) cs c++
        mappedEraseCarry b y cin c++mappedSum b y cin
  | [b],[y],[_],_,cin => mappedSum b y cin
  | _,_,_,_,_ => []

theorem xorBit_counts (b : MappedBit) (target : Wire) :
    toffoliCount (xorBit b target)=0 ∧ measurementCount (xorBit b target)=0 := by
  cases hw : b.wire <;> cases hf : b.flip <;>
    simp [xorBit,hw,hf,toffoliCount,measurementCount]

theorem prepare_counts (b d : MappedBit) (y c : Wire) :
    toffoliCount (prepare b d y c)=0 ∧ measurementCount (prepare b d y c)=0 := by
  have h := xorBit_counts b c
  have k := xorBit_counts d c
  simp [prepare,toffoliCount_append,measurementCount_append,h.1,h.2,k.1,k.2,
    toffoliCount,measurementCount]

theorem program_counts (bits sums : List MappedBit) (ys carry : List Wire) (cin : Wire)
    (hl : bits.length=ys.length) (hs : sums.length=ys.length)
    (hc : carry.length+1=ys.length) :
    toffoliCount (program bits ys sums carry cin)=0 ∧
    measurementCount (program bits ys sums carry cin)=ys.length-1 := by
  induction ys generalizing bits sums carry cin with
  | nil => simp at hc
  | cons y ys ih =>
    cases bits with
    | nil => simp at hl
    | cons b bs =>
      cases sums with
      | nil => simp at hs
      | cons d ds =>
        cases ys with
        | nil =>
          have hb : bs=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          have hd : ds=[] := List.eq_nil_of_length_eq_zero (by simpa using hs)
          subst bs; subst ds
          have h := mappedBit_counts b y cin cin
          simpa [program] using And.intro h.2.2.2.2.1 h.2.2.2.2.2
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
                have h := prepare_counts b' d' y' c
                have t := ih (b'::bs) (d'::ds) cs c
                  (by simpa using hl) (by simpa using hs) (by simpa using hc)
                have k := mappedBit_counts b y cin c
                simp only [program,toffoliCount_append,measurementCount_append,h.1,h.2,
                  t.1,t.2,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2]
                simp

theorem xorBit_correct (b : MappedBit) (target : Wire)
    (ha : ∀q∈b.wire,q≠target) (s : State) (m : List Bool) :
    run (xorBit b target) m s=
      ⟨s.phase,writeBit s.basis target (s.basis target ^^ b.value s.basis)⟩ := by
  cases hw : b.wire with
  | none =>
    cases hf : b.flip <;> simp only [xorBit,hw,hf,if_false,if_true,
      Bool.false_eq_true,List.nil_append,run]
    all_goals
      apply congrArg (State.mk s.phase)
      funext q
      by_cases hq : q=target <;>
        simp [writeBit,MappedBit.value,hw,hf,hq]
  | some a =>
    have ne : a≠target := ha a (by simp [hw])
    cases hf : b.flip <;> simp only [xorBit,hw,hf,if_false,if_true,
      Bool.false_eq_true,List.cons_append,List.nil_append,run]
    all_goals
      apply congrArg (State.mk s.phase)
      funext q
      by_cases hq : q=target
      · subst q
        cases hb : s.basis target <;> cases hx : s.basis a <;>
          simp [writeBit,MappedBit.value,hw,hf,ne,hb,hx]
      · simp [writeBit,hq]


theorem prepare_correct (b d : MappedBit) (y c : Wire)
    (hy : y≠c) (hb : ∀q∈b.wire,q≠c) (hd : ∀q∈d.wire,q≠c)
    (s : State) (m : List Bool) :
    run (prepare b d y c) m s=
      ⟨s.phase,writeBit s.basis c
        (((s.basis c ^^ s.basis y) ^^ b.value s.basis) ^^ d.value s.basis)⟩ := by
  let u : State := ⟨s.phase,writeBit s.basis c (s.basis c ^^ s.basis y)⟩
  let v : State := ⟨s.phase,writeBit u.basis c (u.basis c ^^ b.value u.basis)⟩
  have bu : b.value u.basis=b.value s.basis := by
    apply mappedBit_value_congr
    intro q hq
    simp [u,writeBit,hb q hq]
  have dv : d.value v.basis=d.value s.basis := by
    apply mappedBit_value_congr
    intro q hq
    simp [v,u,writeBit,hd q hq]
  have bc := xorBit_counts b c
  have dc := xorBit_counts d c
  rw [prepare]
  simp only [List.append_assoc,run_append,measurementCount,bc.2,
    dc.2,List.take_zero,List.drop_zero,run]
  change run (xorBit d c) m (run (xorBit b c) [] u)=_
  rw [xorBit_correct b c hb u []]
  change run (xorBit d c) m v=_
  rw [xorBit_correct d c hd v m,dv]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases hq : q=c
  · subst q
    simp only [v,State.basis,writeBit,Function.update_self]
    rw [bu]
    simp [u,writeBit]
  · simp [v,u,writeBit,hq]

private theorem head_source_mem (b : MappedBit) (bs : List MappedBit)
    (q : Wire) (hq : q∈b.wire) : q∈mappedWires (b::bs) := by
  cases hw : b.wire with
  | none => simp [hw] at hq
  | some a =>
    have eq : a=q := by simpa [hw] using hq
    subst a
    simp [mappedWires,hw]

private theorem tail_source_mem (b : MappedBit) (bs : List MappedBit)
    (q : Wire) (hq : q∈mappedWires bs) : q∈mappedWires (b::bs) := by
  exact List.mem_append_right _ hq

theorem sumBits_congr (bits : List MappedBit) (ys : List Wire) (c : Bool)
    (s t : BasisState) (hs : ∀q∈mappedWires bits,s q=t q)
    (hy : ∀q∈ys,s q=t q) : sumBits bits ys c s=sumBits bits ys c t := by
  induction bits generalizing ys c with
  | nil => rfl
  | cons b bs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have bit : b.value s=b.value t := mappedBit_value_congr b s t
        (fun q hq => hs q (head_source_mem b bs q hq))
      simp only [sumBits,bit,hy y (by simp)]
      exact congrArg (List.cons _) (ih ys _
        (fun q hq => hs q (tail_source_mem b bs q hq))
        (fun q hq => hy q (by simp [hq])))

theorem ready_congr (bits sums : List MappedBit) (ys : List Wire) (c : Bool)
    (s t : BasisState) (hs : ∀q∈mappedWires bits,s q=t q)
    (hw : ∀q∈mappedWires sums,s q=t q) (hy : ∀q∈ys,s q=t q)
    (h : Ready bits sums ys c s) : Ready bits sums ys c t := by
  have vals : sums.map (fun b => b.value s)=sums.map (fun b => b.value t) := by
    apply List.map_congr_left
    intro b hb
    apply mappedBit_value_congr
    intro q hq
    apply hw q
    change q∈sums.flatMap (fun b => b.wire.toList)
    apply List.mem_flatMap.mpr
    exact ⟨b,hb,by simpa using hq⟩
  unfold Ready at h ⊢
  rw [←vals,←sumBits_congr bits ys c s t hs hy]
  exact h

/-- Exact program transport on the known-sum subspace. The ordinary mapped
adder remains unrestricted; only this receiver carries the additional premise. -/
theorem program_eq_mappedAdd (bits sums : List MappedBit) (ys carry : List Wire)
    (cin : Wire) (hn : (cin::(ys++carry)).Nodup)
    (ha : ∀q∈mappedWires bits,q∉cin::(ys++carry))
    (hw : ∀q∈mappedWires sums,q∉cin::(ys++carry))
    (hl : bits.length=ys.length) (hs : sums.length=ys.length)
    (hc : carry.length+1=ys.length) (s : State) (m : List Bool)
    (hclean : ∀q∈carry,s.basis q=false)
    (ready : Ready bits sums ys (s.basis cin) s.basis) :
    run (program bits ys sums carry cin) m s=run (mappedAdd bits ys carry cin) m s := by
  induction ys generalizing bits sums carry cin s m with
  | nil => simp at hc
  | cons y ys ih =>
    cases bits with
    | nil => simp at hl
    | cons b bs =>
      cases sums with
      | nil => simp at hs
      | cons d ds =>
        cases ys with
        | nil =>
          have hb : bs=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          have hd : ds=[] := List.eq_nil_of_length_eq_zero (by simpa using hs)
          subst bs; subst ds
          rfl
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
                have cnt := List.nodup_iff_count.mp hn
                have yc : y≠c := by
                  intro bad; have h := cnt c; subst y
                  simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
                  omega
                have yc' : y'≠c := by
                  intro bad; have h := cnt c; subst y'
                  simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
                  omega
                have cc : cin≠c := by
                  intro bad; have h := cnt c; subst cin
                  simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h
                  omega
                have ctail : c∉y'::ys := by
                  intro bad; have h := cnt c; have pos := List.count_pos_iff.mpr bad
                  simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
                  omega
                have ccs : c∉cs := by
                  intro bad; have h := cnt c; have pos := List.count_pos_iff.mpr bad
                  simp only [List.count_cons,List.count_append,beq_self_eq_true,if_true] at h pos
                  omega
                have three : [y,cin,c].Nodup := by
                  apply List.nodup_iff_count.mpr
                  intro q; have h := cnt q
                  simp only [List.count_cons,List.count_append,List.count_nil] at h ⊢
                  omega
                have nd : (c::((y'::ys)++cs)).Nodup := by
                  apply List.nodup_iff_count.mpr
                  intro q; have h := cnt q
                  simp only [List.count_cons,List.count_append] at h ⊢
                  omega
                have source : ∀q∈mappedWires (b'::bs),q∉c::((y'::ys)++cs) := by
                  intro q hq bad
                  exact ha q (tail_source_mem b _ q hq)
                    (by simp only [List.mem_cons,List.mem_append] at bad ⊢; tauto)
                have witness : ∀q∈mappedWires (d'::ds),q∉c::((y'::ys)++cs) := by
                  intro q hq bad
                  exact hw q (tail_source_mem d _ q hq)
                    (by simp only [List.mem_cons,List.mem_append] at bad ⊢; tauto)
                have sourceC (q : Wire) (hq : q∈mappedWires (b::b'::bs)) : q≠c := by
                  intro bad; exact ha q hq (by simp [bad])
                have witnessC (q : Wire) (hq : q∈mappedWires (d::d'::ds)) : q≠c := by
                  intro bad; exact hw q hq (by simp [bad])
                let K := carryBit (b.value s.basis) (s.basis y) (s.basis cin)
                let u : State := ⟨s.phase,writeBit s.basis c K⟩
                have clean0 : s.basis c=false := hclean c (by simp)
                have rt : Ready (b'::bs) (d'::ds) (y'::ys) K s.basis := by
                  exact (List.cons.inj ready).2
                have next : d'.value s.basis=sumBit (b'.value s.basis) (s.basis y') K := by
                  exact (List.cons.inj rt).1
                have affine : ((s.basis y' ^^ b'.value s.basis) ^^ d'.value s.basis)=K := by
                  rw [next]
                  cases b'.value s.basis <;> cases s.basis y' <;> cases K <;> decide
                have pre (mm : List Bool) : run (prepare b' d' y' c) mm s=u := by
                  rw [prepare_correct b' d' y' c yc'
                    (fun q hq => sourceC q (tail_source_mem b _ q (head_source_mem b' bs q hq)))
                    (fun q hq => witnessC q (tail_source_mem d _ q (head_source_mem d' ds q hq))) s mm]
                  simp [u,clean0,affine]
                have old (mm : List Bool) : run (mappedMajority b y cin c) mm s=u := by
                  rw [mappedMajority_correct b y cin c three]
                  · simp [u,K,clean0]
                  · intro q hq bad
                    exact ha q (head_source_mem b _ q hq)
                      (by simp only [List.mem_cons,List.mem_append] at bad ⊢; tauto)
                have keep (q : Wire) (hne : q≠c) : u.basis q=s.basis q := by
                  simp [u,writeBit,hne]
                have uc : u.basis c=K := by simp [u,writeBit]
                have tailReady : Ready (b'::bs) (d'::ds) (y'::ys) (u.basis c) u.basis := by
                  rw [uc]
                  apply ready_congr _ _ _ _ s.basis u.basis _ _ _ rt
                  · intro q hq
                    exact (keep q (sourceC q (tail_source_mem b _ q hq))).symm
                  · intro q hq
                    exact (keep q (witnessC q (tail_source_mem d _ q hq))).symm
                  · intro q hq
                    exact (keep q (fun bad => ctail (bad ▸ hq))).symm
                have clean : ∀q∈cs,u.basis q=false := by
                  intro q hq
                  rw [keep q (fun bad => ccs (bad ▸ hq))]
                  exact hclean q (by simp [hq])
                have tail (mm : List Bool) := ih (b'::bs) (d'::ds) cs c nd source witness
                  (by simpa using hl) (by simpa using hs) (by simpa using hc) u mm clean tailReady
                have pc := prepare_counts b' d' y' c
                have oc := mappedBit_counts b y cin c
                have nc := program_counts (b'::bs) (d'::ds) (y'::ys) cs c
                  (by simpa using hl) (by simpa using hs) (by simpa using hc)
                have mc := mappedAdd_counts (b'::bs) (y'::ys) cs c
                  (by simpa using hl) (by simpa using hc)
                rw [program,mappedAdd]
                simp only [List.append_assoc,run_append,run_take,pc.2,oc.2.1,
                  nc.2,mc.2,List.take_zero,List.drop_zero]
                rw [pre,old,tail]


theorem xorBit_support (b : MappedBit) (target : Wire) :
    wires (xorBit b target)⊆(b.wire.toList++[target]).toFinset := by
  intro q hq
  cases hw : b.wire <;> cases hf : b.flip <;>
    simp [xorBit,hw,hf,wires,Instr.wires] at hq ⊢
  all_goals tauto

theorem prepare_support (b d : MappedBit) (y c : Wire) :
    wires (prepare b d y c)⊆(b.wire.toList++d.wire.toList++[y,c]).toFinset := by
  intro q hq
  simp only [prepare,wires_append,Finset.mem_union] at hq
  rcases hq with (hq|hq)|hq
  · have h : q=y ∨ q=c := by simpa [wires,Instr.wires] using hq
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  · have h := xorBit_support b c hq
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  · have h := xorBit_support d c hq
    simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto

theorem program_support (bits sums : List MappedBit) (ys carry : List Wire) (cin : Wire) :
    wires (program bits ys sums carry cin)⊆
      (mappedWires bits++mappedWires sums++ys++carry++[cin]).toFinset := by
  induction ys generalizing bits sums carry cin with
  | nil => cases bits <;> cases sums <;> simp [program,wires]
  | cons y ys ih =>
    cases bits with
    | nil => simp [program,wires]
    | cons b bs =>
      cases sums with
      | nil => simp [program,wires]
      | cons d ds =>
        cases ys with
        | nil =>
          cases bs with
          | nil =>
            cases ds with
            | nil =>
              apply Finset.Subset.trans (mappedBit_wires b y cin cin).2.2
              intro q hq
              simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,
                or_false,mappedWires,List.flatMap_cons,List.flatMap_nil] at hq ⊢
              tauto
            | cons d' ds => simp [program,wires]
          | cons b' bs => simp [program,wires]
        | cons y' ys =>
          cases bs with
          | nil => simp [program,wires]
          | cons b' bs =>
            cases ds with
            | nil => simp [program,wires]
            | cons d' ds =>
              cases carry with
              | nil => simp [program,wires]
              | cons c cs =>
                intro q hq
                simp only [program,wires_append,Finset.mem_union] at hq
                have p := prepare_support b' d' y' c
                have r := ih (b'::bs) (d'::ds) cs c
                have e := (mappedBit_wires b y cin c).2.1
                have z := (mappedBit_wires b y cin c).2.2
                rcases hq with ((hq|hq)|hq)|hq
                · have h := p hq
                  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,
                    or_false,mappedWires,List.flatMap_cons] at h ⊢
                  tauto
                · have h := r hq
                  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,
                    or_false,mappedWires,List.flatMap_cons] at h ⊢
                  tauto
                · have h := e hq
                  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,
                    or_false,mappedWires,List.flatMap_cons] at h ⊢
                  tauto
                · have h := z hq
                  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,
                    or_false,mappedWires,List.flatMap_cons] at h ⊢
                  tauto

end ECDSAAdd.Arithmetic.KnownOutputAdder
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectValues.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect

def hScalar (inverse odd : Bool) : Nat :=
  (List.range 253).foldr (fun j acc =>
    (if (if inverse then 2^256-hConstant else hConstant).testBit (j+3)
      then odd else false).toNat+2*acc) 0

def kScalar (inverse odd : Bool) : Nat :=
  (List.range 257).foldr (fun j acc =>
    (if odd then (kConstant inverse true).testBit (j+1)
      else (kConstant inverse false).testBit (j+1)).toNat+2*acc) 0

/-- Fixed modulus bit constants are reduced by the Lean kernel, without external evaluation. -/
theorem hScalar_value (inverse odd : Bool) :
    hScalar inverse odd=if odd then
      (if inverse then 2^256-hConstant else hConstant)/8 else 0 := by
  cases inverse <;> cases odd <;> decide

theorem kScalar_value (inverse odd : Bool) :
    kScalar inverse odd=kConstant inverse odd/2 := by
  cases inverse <;> cases odd <;> decide

private theorem h_list_value (is : List Nat) (flag : Wire) (inverse : Bool)
    (s : BasisState) :
    mappedValue (is.map (fun j =>
      if (if inverse then 2^256-hConstant else hConstant).testBit (j+3)
      then ({wire:=some flag,flip:=false} : MappedBit)
      else {wire:=none,flip:=false})) s=
      is.foldr (fun j acc =>
        (if (if inverse then 2^256-hConstant else hConstant).testBit (j+3)
          then s flag else false).toNat+2*acc) 0 := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    simp only [List.map_cons,mappedValue,List.foldr_cons]
    rw [ih]
    cases h : (if inverse then 2^256-hConstant else hConstant).testBit (j+3) <;>
      simp [h,MappedBit.value]

private theorem selected_bit_value (flag : Wire) (a b : Bool) (s : BasisState) :
    (if a=b then ({wire:=none,flip:=a} : MappedBit)
      else {wire:=some flag,flip:=a}).value s=if s flag then b else a := by
  cases a <;> cases b <;> cases hf : s flag <;> simp [MappedBit.value,hf]

private theorem k_list_value (is : List Nat) (flag : Wire) (inverse : Bool)
    (s : BasisState) :
    mappedValue (is.map (fun j =>
      let a := (kConstant inverse false).testBit (j+1)
      let b := (kConstant inverse true).testBit (j+1)
      if a=b then ({wire:=none,flip:=a} : MappedBit)
      else {wire:=some flag,flip:=a})) s=
      is.foldr (fun j acc =>
        (if s flag then (kConstant inverse true).testBit (j+1)
          else (kConstant inverse false).testBit (j+1)).toNat+2*acc) 0 := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    simp only [List.map_cons,mappedValue,List.foldr_cons]
    rw [ih,selected_bit_value]

theorem hBits_value (w : Nat → Wire) (inverse : Bool) (s : BasisState) :
    mappedValue (hBits w inverse) s=if s (w 1028) then
      (if inverse then 2^256-hConstant else hConstant)/8 else 0 := by
  rw [hBits,h_list_value]
  exact hScalar_value inverse (s (w 1028))

theorem kBits_value (w : Nat → Wire) (inverse : Bool) (s : BasisState) :
    mappedValue (kBits w inverse) s=kConstant inverse (s (w 1028))/2 := by
  rw [kBits,k_list_value]
  exact kScalar_value inverse (s (w 1028))

theorem hConstant_low_zero : hConstant%8=0 := by decide
theorem kConstant_low_one (inverse odd : Bool) : kConstant inverse odd%2=1 := by
  cases inverse <;> cases odd <;> decide

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectAddProof.lean
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
attribute [local irreducible] mappedAdd run

/-- Actual H emission, all records and incoming phases; carry cleaning follows
from the complete outside-target frame. -/
theorem hAdd_spec (w : Nat → Wire) (inverse : Bool) (s : State) (m : List Bool)
    (hn : (w 1797::(wireBlock w 4 253++wireBlock w 1540 252)).Nodup)
    (hs : ∀q∈mappedWires (hBits w inverse),
      q∉w 1797::(wireBlock w 4 253++wireBlock w 1540 252))
    (hc : ∀q∈wireBlock w 1540 252,s.basis q=false) :
    (run (hAdd w inverse) m s).phase=s.phase ∧
    (∀q,q∉wireBlock w 4 253 → (run (hAdd w inverse) m s).basis q=s.basis q) ∧
    regValue (wireBlock w 4 253) (run (hAdd w inverse) m s).basis=
      ((if s.basis (w 1028) then (if inverse then 2^256-hConstant else hConstant)/8 else 0)+
        regValue (wireBlock w 4 253) s.basis+(s.basis (w 1797)).toNat)%2^253 := by
  have a := mappedAdd_correct (hBits w inverse) (wireBlock w 4 253)
    (wireBlock w 1540 252) (w 1797) hn hs
    (by simp [hBits_length,wireBlock_length]) (by simp [wireBlock_length]) s m hc
  simpa only [hAdd,hBits_value,wireBlock_length] using a

def kTail (w : Nat → Wire) (inverse : Bool) : Program :=
  mappedAdd (kBits w inverse) (wireBlock w 771 257) (wireBlock w 1540 256) (w 770)

/-- The head is an immutable carry-in for the actual emitted K tail. -/
theorem kTail_spec (w : Nat → Wire) (inverse : Bool) (s : State) (m : List Bool)
    (hn : (w 770::(wireBlock w 771 257++wireBlock w 1540 256)).Nodup)
    (hs : ∀q∈mappedWires (kBits w inverse),
      q∉w 770::(wireBlock w 771 257++wireBlock w 1540 256))
    (hc : ∀q∈wireBlock w 1540 256,s.basis q=false) :
    (run (kTail w inverse) m s).phase=s.phase ∧
    (∀q,q∉wireBlock w 771 257 → (run (kTail w inverse) m s).basis q=s.basis q) ∧
    regValue (wireBlock w 771 257) (run (kTail w inverse) m s).basis=
      (kConstant inverse (s.basis (w 1028))/2+
        regValue (wireBlock w 771 257) s.basis+(s.basis (w 770)).toNat)%2^257 := by
  have a := mappedAdd_correct (kBits w inverse) (wireBlock w 771 257)
    (wireBlock w 1540 256) (w 770) hn hs
    (by simp [kBits_length,wireBlock_length]) (by simp [wireBlock_length]) s m hc
  simpa only [kTail,kBits_value,wireBlock_length] using a

theorem kAdd_run (w : Nat → Wire) (inverse : Bool) (s : State) (m : List Bool) :
    run (kAdd w inverse) m s=
      let u := run (kTail w inverse) (m.take (measurementCount (kTail w inverse))) s
      ⟨u.phase,writeBit u.basis (w 770) (!(u.basis (w 770)))⟩ := by
  rw [kAdd,run_append]
  simp only [run,kTail]


end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectInverseProof.lean
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
attribute [local irreducible] mappedAdd run hAdd kAdd kTail

private theorem state_of_value_frame (r : List Wire) (s t : State)
    (hp : t.phase=s.phase) (hv : regValue r t.basis=regValue r s.basis)
    (he : ∀q,q∉r → t.basis q=s.basis q) : t=s := by
  apply congrArg₂ State.mk hp
  funext q
  by_cases hq : q∈r
  · exact (regValue_eq_iff r _ _).mp hv q hq
  · exact he q hq

private theorem mod_add_cancel (a b x M : Nat) (_hM : 0<M)
    (hab : (a+b)%M=0) (hx : x<M) : (b+(a+x)%M)%M=x := by
  have normalize : (b+(a+x)%M)%M=(b+(a+x))%M := by
    simp only [Nat.add_mod,Nat.mod_mod]
  rw [normalize]
  have rearrange : b+(a+x)=a+b+x := by omega
  rw [rearrange,Nat.add_mod,hab,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hx]

private theorem cons_value (h : Wire) (r : List Wire) (s : BasisState) :
    regValue (h::r) s=(s h).toNat+2*regValue r s := by
  cases hb : s h <;> simp [regValue,hb]
private theorem low_one_mod (C T : Nat) (b : Bool) (hc : C%2=1) :
    (!b).toNat+2*((C/2+T+b.toNat)%2^257)=(b.toNat+2*T+C)%2^258 := by
  have split := Nat.mod_add_div C 2
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.not_false,
    Bool.not_true,Nat.add_zero] <;> omega
private theorem toggle_head_value (h : Wire) (r : List Wire) (s : BasisState)
    (ha : h∉r) :
    regValue (h::r) (writeBit s h (!(s h)))=(!s h).toNat+2*regValue r s := by
  have head : (writeBit s h (!(s h))) h=!(s h) := by simp [writeBit]
  have tail : regValue r (writeBit s h (!(s h)))=regValue r s := by
    apply regValue_congr
    intro q hq
    have ne : q≠h := by intro e; subst q; exact ha hq
    simp [writeBit,ne]
  rw [cons_value,head,tail]

theorem hAdd_cancel (w : Nat → Wire) (s : State) (mF mI : List Bool)
    (hn : (w 1797::(wireBlock w 4 253++wireBlock w 1540 252)).Nodup)
    (hs : ∀i q,q∈mappedWires (hBits w i) →
      q∉w 1797::(wireBlock w 4 253++wireBlock w 1540 252))
    (flag : w 1028∉wireBlock w 4 253)
    (hc : ∀q∈wireBlock w 1540 252,s.basis q=false)
    (cin : s.basis (w 1797)=false) :
    run (hAdd w true) mI (run (hAdd w false) mF s)=s := by
  obtain ⟨t, ht⟩ : ∃ x, run (hAdd w false) mF s = x := ⟨_, rfl⟩
  have f := hAdd_spec w false s mF hn (hs false) hc
  rw [ht] at f ⊢
  have away (q : Wire) (hq : q∈wireBlock w 1540 252) : q∉wireBlock w 4 253 := by
    exact List.disjoint_right.mp (List.nodup_append'.mp (List.nodup_cons.mp hn).2).2.2 hq
  have caway := (List.nodup_cons.mp hn).1
  have tclean : ∀q∈wireBlock w 1540 252,t.basis q=false := by
    intro q hq; exact (f.2.1 q (away q hq)).trans (hc q hq)
  have i := hAdd_spec w true t mI hn (hs true) tclean
  have tf : t.basis (w 1028)=s.basis (w 1028) := f.2.1 _ flag
  have tc : t.basis (w 1797)=false :=
    (f.2.1 _ (fun h => caway (List.mem_append_left _ h))).trans cin
  have sum : ((if s.basis (w 1028) then (2^256-hConstant)/8 else 0)+
      (if s.basis (w 1028) then hConstant/8 else 0))%2^253=0 := by
    cases s.basis (w 1028) <;> decide
  apply state_of_value_frame (wireBlock w 4 253) s _ (i.1.trans f.1)
  · rw [i.2.2,tf,tc,f.2.2,cin]
    simp only [Bool.toNat_false,Nat.add_zero,if_false]
    apply mod_add_cancel _ _ _ _ (by positivity)
      (by simpa [Nat.add_comm] using sum)
    simpa only [wireBlock_length] using regValue_lt (wireBlock w 4 253) s.basis
  · intro q hq; exact (i.2.1 q hq).trans (f.2.1 q hq)

/-- Full K word, including the delayed low-bit flip. -/
theorem kAdd_spec (w : Nat → Wire) (inv : Bool) (s : State) (m : List Bool)
    (hn : (w 770::(wireBlock w 771 257++wireBlock w 1540 256)).Nodup)
    (hs : ∀q∈mappedWires (kBits w inv),
      q∉w 770::(wireBlock w 771 257++wireBlock w 1540 256))
    (hc : ∀q∈wireBlock w 1540 256,s.basis q=false) :
    (run (kAdd w inv) m s).phase=s.phase ∧
    (∀q,q∉w 770::wireBlock w 771 257 →
      (run (kAdd w inv) m s).basis q=s.basis q) ∧
    regValue (w 770::wireBlock w 771 257) (run (kAdd w inv) m s).basis=
      (kConstant inv (s.basis (w 1028))+
        regValue (w 770::wireBlock w 771 257) s.basis)%2^258 := by
  have a := kTail_spec w inv s (m.take (measurementCount (kTail w inv))) hn hs hc
  generalize ht : run (kTail w inv) (m.take (measurementCount (kTail w inv))) s=t at a
  have hRun : run (kAdd w inv) m s=
      (⟨t.phase,writeBit t.basis (w 770) (!(t.basis (w 770)))⟩ : State) := by
    rw [kAdd_run,ht]
  have headAway : w 770∉wireBlock w 771 257 := by
    intro h; exact (List.nodup_cons.mp hn).1 (List.mem_append_left _ h)
  have head : t.basis (w 770)=s.basis (w 770) := a.2.1 _ headAway
  rw [hRun]
  dsimp only
  refine ⟨a.1,?_,?_⟩
  · intro q hq
    have parts : q≠w 770 ∧ q∉wireBlock w 771 257 := by
      simpa only [List.mem_cons,not_or] using hq
    have ne := parts.1
    have nt := parts.2
    simpa [writeBit,ne] using a.2.1 q nt
  · rw [toggle_head_value (w 770) (wireBlock w 771 257) t.basis headAway,head,
      a.2.2,cons_value]
    have parity := kConstant_low_one inv (s.basis (w 1028))
    exact (low_one_mod (kConstant inv (s.basis (w 1028)))
      (regValue (wireBlock w 771 257) s.basis) (s.basis (w 770)) parity).trans
        (congrArg (fun z : Nat => z%2^258) (Nat.add_comm _ _))

theorem kAdd_cancel (w : Nat → Wire) (s : State) (mF mI : List Bool)
    (hn : (w 770::(wireBlock w 771 257++wireBlock w 1540 256)).Nodup)
    (hs : ∀i q,q∈mappedWires (kBits w i) →
      q∉w 770::(wireBlock w 771 257++wireBlock w 1540 256))
    (flag : w 1028∉w 770::wireBlock w 771 257)
    (hc : ∀q∈wireBlock w 1540 256,s.basis q=false) :
    run (kAdd w true) mI (run (kAdd w false) mF s)=s := by
  obtain ⟨t, ht⟩ : ∃ x, run (kAdd w false) mF s = x := ⟨_, rfl⟩
  have f := kAdd_spec w false s mF hn (hs false) hc
  rw [ht] at f ⊢
  have away (q : Wire) (hq : q∈wireBlock w 1540 256) :
      q∉w 770::wireBlock w 771 257 := by
    have ne : q≠w 770 := by
      intro h; exact (List.nodup_cons.mp hn).1 (List.mem_append_right _ (h ▸ hq))
    have nt := List.disjoint_right.mp
      (List.nodup_append'.mp (List.nodup_cons.mp hn).2).2.2 hq
    simp [ne,nt]
  have tclean : ∀q∈wireBlock w 1540 256,t.basis q=false := by
    intro q hq; exact (f.2.1 q (away q hq)).trans (hc q hq)
  have i := kAdd_spec w true t mI hn (hs true) tclean
  have tf : t.basis (w 1028)=s.basis (w 1028) := f.2.1 _ flag
  have sum : (kConstant false (s.basis (w 1028))+
      kConstant true (s.basis (w 1028)))%2^258=0 := by
    cases s.basis (w 1028) <;> decide
  apply state_of_value_frame (w 770::wireBlock w 771 257) s _ (i.1.trans f.1)
  · rw [i.2.2,tf,f.2.2]
    apply mod_add_cancel _ _ _ _ (by positivity) sum
    have bound := regValue_lt (w 770::wireBlock w 771 257) s.basis
    simpa only [List.length_cons,wireBlock_length] using bound
  · intro q hq; exact (i.2.1 q hq).trans (f.2.1 q hq)


def inverseFront (w : Nat → Wire) : Program :=
  [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)]++lowCopy w
def inverseBack (w : Nat → Wire) : Program :=
  lowCopy w++[.X (w 0),.CX (w 1028) (w 0),.CX (w 770) (w 1028)]
def inverseMiddle (w : Nat → Wire) : Program :=
  [.CX (w 1028) (w 770)]++rotateRight (wireBlock w 770 258)
def inverseUnmiddle (w : Nat → Wire) : Program :=
  rotateLeft (wireBlock w 770 258)++[.CX (w 1028) (w 770)]



end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstKnownProgram.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Arithmetic.NativeFirstKnown
open NativeFirstDirect
attribute [local irreducible] KnownOutputAdder.program mappedAdd wires run
  NativeFirstDirect.inverse NativeFirstDirect.forward inverseUnmiddle inverseBack

def desired (w : Nat → Wire) : List MappedBit :=
  mappedRead (wireBlock w 774 252) false++[{wire:=none,flip:=false}]

def hReceiver (w : Nat → Wire) : Program :=
  sealedProgram (KnownOutputAdder.program (hBits w true) (wireBlock w 4 253) (desired w)
    (wireBlock w 1540 252) (w 1797))

/-- Specialized clean-caller inverse; the unrestricted inverse is unchanged. -/
def inverse (w : Nat → Wire) : Program :=
  kAdd w true++inverseUnmiddle w++hReceiver w++inverseBack w

attribute [local irreducible] inverse

theorem desired_length (w : Nat → Wire) : (desired w).length=253 := by
  simp [desired,mappedRead,wireBlock_length]

theorem desired_value (w : Nat → Wire) (s : BasisState) :
    mappedValue (desired w) s=regValue (wireBlock w 774 252) s := by
  simp [desired,mappedValue_append,mappedRead_value,mappedValue,MappedBit.value]

theorem desired_wires (w : Nat → Wire) :
    mappedWires (desired w)=wireBlock w 774 252 := by
  simp only [desired,mappedWires,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    Option.toList_none,List.nil_append,List.append_nil]
  exact mappedRead_wires _ false

theorem desired_fresh (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    ∀q∈mappedWires (desired w),q∉w 1797::(wireBlock w 4 253++wireBlock w 1540 252) := by
  intro q hq
  rw [desired_wires] at hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  simp only [List.mem_cons,List.mem_append,not_or]
  exact ⟨index_ne w hn i 1797 (by omega) (by omega) (by omega),
    block_not_mem w hn i 4 253 (by omega) (by omega) (by omega),
    block_not_mem w hn i 1540 252 (by omega) (by omega) (by omega)⟩

theorem hReceiver_counts (w : Nat → Wire) :
    toffoliCount (hReceiver w)=0 ∧ measurementCount (hReceiver w)=252 := by
  have h := KnownOutputAdder.program_counts (hBits w true) (desired w)
    (wireBlock w 4 253) (wireBlock w 1540 252) (w 1797)
    (by simp [hBits_length,wireBlock_length])
    (by simp [desired_length,wireBlock_length]) (by simp [wireBlock_length])
  simpa only [hReceiver,sealedProgram_eq,wireBlock_length] using h

theorem inverse_counts (w : Nat → Wire) :
    toffoliCount (inverse w)=256 ∧ measurementCount (inverse w)=508 := by
  have k := kAdd_counts w true
  have h := hReceiver_counts w
  have c := lowCopy_counts w
  have r := rotate_counts (wireBlock w 770 258)
  simp [inverse,inverseUnmiddle,inverseBack,toffoliCount_append,measurementCount_append,
    k.1,k.2,h.1,h.2,c.1,c.2,r.2.2.1,r.2.2.2,toffoliCount,measurementCount]

theorem hReceiver_eq (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (s : State) (m : List Bool) (hc : ∀q∈wireBlock w 1540 252,s.basis q=false)
    (known : mappedValue (desired w) s.basis=
      (mappedValue (hBits w true) s.basis+regValue (wireBlock w 4 253) s.basis+
        (s.basis (w 1797)).toNat)%2^253) :
    run (hReceiver w) m s=run (hAdd w true) m s := by
  rw [hReceiver,sealedProgram_run]
  apply KnownOutputAdder.program_eq_mappedAdd _ _ _ _ _ (h_inputs_nd w hn)
    (h_sources_fresh w hn true) (desired_fresh w hn)
    (by simp [hBits_length,wireBlock_length])
    (by simp [desired_length,wireBlock_length]) (by simp [wireBlock_length]) s m hc
  exact KnownOutputAdder.ready_of_value _ _ _ _ _
    (by simp [hBits_length,wireBlock_length])
    (by simp [desired_length,wireBlock_length]) (by simpa [wireBlock_length] using known)

attribute [local irreducible] hAdd kAdd lowCopy rotateLeft rotateRight hReceiver

private theorem block_inside (w : Nat → Wire) (a n : Nat)
    (ha : a+n≤257 ∨ (770≤a ∧ a+n≤1028) ∨ (1540≤a ∧ a+n≤1796)) :
    ∀q∈wireBlock w a n,q∈prefixSites w := by
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  have mem (b m : Nat) (hb : b ≤ i ∧ i < b+m) : q∈wireBlock w b m := by
    exact List.mem_map.mpr ⟨i,by simpa only [List.mem_range'_1] using hb,he⟩
  simp only [prefixSites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  rcases ha with h|h|h
  · exact Or.inl (Or.inl (Or.inl (mem 0 257 (by omega))))
  · exact Or.inl (Or.inl (Or.inr (mem 770 258 (by omega))))
  · exact Or.inl (Or.inr (mem 1540 256 (by omega)))

theorem hReceiver_support (w : Nat → Wire) :
    wires (hReceiver w)⊆(prefixSites w).toFinset := by
  intro q hq
  rw [hReceiver,(sealedProgram_cost _).2.2] at hq
  have h := KnownOutputAdder.program_support (hBits w true) (desired w)
    (wireBlock w 4 253) (wireBlock w 1540 252) (w 1797) hq
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  rcases h with (((h|h)|h)|h)|h
  · rw [hBits_wire w true q h]
    simp only [prefixSites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inr (Or.inl True.intro)
  · rw [desired_wires] at h
    exact block_inside w 774 252 (by omega) q h
  · exact block_inside w 4 253 (by omega) q h
  · exact block_inside w 1540 252 (by omega) q h
  · subst q
    simp only [prefixSites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inr (Or.inr True.intro)

theorem inverse_support (w : Nat → Wire) :
    wires (inverse w)⊆(prefixSites w).toFinset := by
  have old := (prefix_support w).2
  have hK : wires (kAdd w true)⊆wires (NativeFirstDirect.inverse w) := by
    intro q hq
    simp only [NativeFirstDirect.inverse,wires_append,Finset.mem_union]
    tauto
  have hU : wires (inverseUnmiddle w)⊆wires (NativeFirstDirect.inverse w) := by
    intro q hq
    simp only [inverseUnmiddle,wires_append,Finset.mem_union] at hq
    simp only [NativeFirstDirect.inverse,wires_append,Finset.mem_union]
    tauto
  have hB : wires (inverseBack w)⊆wires (NativeFirstDirect.inverse w) := by
    intro q hq
    simp only [inverseBack,wires_append,Finset.mem_union] at hq
    simp only [NativeFirstDirect.inverse,wires_append,Finset.mem_union]
    tauto
  intro q hq
  simp only [inverse,wires_append,Finset.mem_union] at hq
  rcases hq with ((hq|hq)|hq)|hq
  · exact old (hK hq)
  · exact old (hU hq)
  · exact hReceiver_support w hq
  · exact old (hB hq)

end ECDSAAdd.Arithmetic.NativeFirstKnown
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectSeedInput.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
attribute [local irreducible] run literalSkywalkSeed

private theorem positive_read (r : List Wire) (s : BasisState) (x : Nat)
    (hv : regValue r s=x) (fit : x<2^(r.length-1)) : signedRegValue r s=(x : Int) := by
  unfold signedRegValue signedDecode
  rw [hv,if_pos fit]

/-- The old emitted seed meets the unchanged first native tick contract.
The extension zero comes from the existing caller workspace invariant. -/
theorem seed_first_input (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x : Nat) (hx : x<p) (s : State) (m : List Bool)
    (hin : LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) 0 x s.basis)
    (ext : s.basis (w 258)=false) :
    SkywalkIntegerInput (compactSkywalkTickLayout w 0)
      ((x : Int)+(p : Int)) (x : Int) false
      (run (literalSkywalkSeed (literalSkywalkPoolSeed w) p) m s).basis := by
  have hp : p<2^256 := by norm_num [p]
  have post := literalSkywalkSeed_spec (literalSkywalkPoolSeed w) 258 p x
    (literalSkywalkPoolSeed_widths w) (literalSkywalkPoolSeed_valid w hn)
    (by omega) hp (hx.trans hp) s m hin
  generalize ht : run (literalSkywalkSeed (literalSkywalkPoolSeed w) p) m s=t at post ⊢
  have p2 : 2^257=2*2^256 := by rw [show 257=256+1 from rfl,pow_succ]; omega
  have sumfit : p+x<2^257 := by rw [p2]; omega
  have xfit : x<2^257 := by rw [p2]; omega
  have ar : (compactSkywalkTickLayout w 0).a=wireBlock w 0 258 := by
    simpa only [compactSkywalkTickPreWidth,narrowSkywalkRouteWidth] using compactSkywalkTick_a w 0 (by omega)
  have br : (compactSkywalkTickLayout w 0).b=wireBlock w 770 258 := by
    simpa only [compactSkywalkTickPreWidth,narrowSkywalkRouteWidth] using compactSkywalkTick_b w 0 (by omega)
  have av : signedRegValue (wireBlock w 0 258) t.basis=((x : Int)+(p : Int)) := by
    have h := positive_read (wireBlock w 0 258) t.basis (p+x) post.2.a
      (by simpa only [wireBlock_length,Nat.reduceSub] using sumfit)
    simpa only [Nat.cast_add,add_comm] using h
  have bv := positive_read (wireBlock w 770 258) t.basis x post.2.b
    (by simpa only [wireBlock_length,Nat.reduceSub] using xfit)
  have keep := literalSkywalkSeed_preserves_outsideA (literalSkywalkPoolSeed w) 258 p x
    (literalSkywalkPoolSeed_widths w) (literalSkywalkPoolSeed_valid w hn)
    (by omega) hp (hx.trans hp) s m hin (w 258)
    (block_not_mem w hn 258 0 258 (by omega) (by omega) (by omega))
  rw [ht] at keep
  unfold SkywalkIntegerInput
  rw [ar,br]
  refine ⟨av,bv,?_,?_,?_,?_⟩
  · exact post.2.cin
  · exact keep.trans ext
  · exact post.2.one
  · exact post.2.carry

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectCallerInput.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect

private theorem block_away_shared (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (i a n : Nat) (hi : i<2314) (ha : a+n ≤ 2314)
    (sep : i<a ∨ a+n ≤ i) : w i ∉ wireBlock w a n := by
  intro h
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  simp only [List.mem_range'_1] at hj
  have eq := skywalkShared_index_inj w hn j i (by omega) hi he
  omega

private theorem clean_bit (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y i : Nat) (bits : BasisState) (hin : SkywalkArithmeticInput w x y bits)
    (hi : i<2314) (hx : i<770 ∨ 1026 ≤ i) (hy : i<2056 ∨ 2312 ≤ i) : bits (w i)=false := by
  apply hin.2.2 (w i)
  · exact List.mem_map.mpr ⟨i,by simp only [List.mem_range'_1]; omega,rfl⟩
  · exact block_away_shared w hn i 770 256 hi (by omega) hx
  · exact block_away_shared w hn i 2056 256 hi (by omega) hy

private theorem clean_word (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y a n : Nat) (bits : BasisState) (hin : SkywalkArithmeticInput w x y bits)
    (ha : a+n ≤ 2314) (hx : a+n ≤ 770 ∨ 1026 ≤ a) (hy : a+n ≤ 2056 ∨ 2312 ≤ a) :
    regValue (wireBlock w a n) bits=0 := by
  apply (regValue_zero _ _).mpr
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  exact clean_bit w hn x y i bits hin (by omega) (by omega) (by omega)

/-- Readiness is derived from the full caller's existing workspace contract.
No new restriction is imposed on the divisor, numerator, or control. -/
theorem caller_ready (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y : Nat) (bits : BasisState) (hin : SkywalkArithmeticInput w x y bits) :
    LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) 0 x bits ∧ bits (w 258)=false := by
  have bz := clean_word w hn x y 1026 2 bits hin (by omega) (by omega) (by omega)
  have bv : regValue (wireBlock w 770 258) bits=x := by
    rw [←wireBlock_append w 770 256 2,regValue_append,bz,Nat.mul_zero,Nat.add_zero]
    exact hin.1
  refine ⟨?_,clean_bit w hn x y 258 bits hin (by omega) (by omega) (by omega)⟩
  refine ⟨clean_word w hn x y 0 258 bits hin (by omega) (by omega) (by omega),bv,
    clean_word w hn x y 1540 257 bits hin (by omega) (by omega) (by omega),?_,?_,?_⟩
  · exact clean_bit w hn x y 1797 bits hin (by omega) (by omega) (by omega)
  · exact clean_bit w hn x y 1028 bits hin (by omega) (by omega) (by omega)
  · exact clean_bit w hn x y 1797 bits hin (by omega) (by omega) (by omega)

end ECDSAAdd.Arithmetic.NativeFirstDirect
end

-- source: ECDSAAdd/Arithmetic/NativeFirstDirectWordProof.lean
noncomputable section

set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Arithmetic.NativeFirstDirect
attribute [local irreducible] mappedAdd run hAdd kTail kAdd

private theorem block_one (w : Nat → Wire) (a : Nat) :
    wireBlock w a 1=[w a] := by simp [wireBlock,List.range']

private theorem cons_value_NativeFirstDirectWordProof (h : Wire) (r : List Wire) (s : BasisState) :
    regValue (h::r) s=(s h).toNat+2*regValue r s := by
  cases hb : s h <;> simp [regValue,hb]

private theorem low_one_mod_NativeFirstDirectWordProof (C T : Nat) (b : Bool) (hc : C%2=1) :
    (!b).toNat+2*((C/2+T+b.toNat)%2^257)=(b.toNat+2*T+C)%2^258 := by
  have split := Nat.mod_add_div C 2
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.not_false,
    Bool.not_true,Nat.add_zero] <;> omega

/-- Abstract basis-state proof: no embedded gate program is normalized. -/
private theorem toggle_head_value_NativeFirstDirectWordProof (h : Wire) (r : List Wire) (s : BasisState)
    (ha : h∉r) :
    regValue (h::r) (writeBit s h (!(s h)))=(!s h).toNat+2*regValue r s := by
  have head : (writeBit s h (!(s h))) h=!(s h) := by simp [writeBit]
  have tail : regValue r (writeBit s h (!(s h)))=regValue r s := by
    apply regValue_congr
    intro q hq
    have ne : q≠h := by intro e; subst q; exact ha hq
    simp [writeBit,ne]
  rw [cons_value_NativeFirstDirectWordProof,head,tail]

/-- A high-slice addition, including preservation of the untouched low slice. -/
private theorem high_value (lo hi : List Wire) (s t : BasisState) (C : Nat)
    (low : regValue lo t=regValue lo s)
    (high : regValue hi t=(C+regValue hi s)%2^hi.length)
    (fit : regValue (lo++hi) s+2^lo.length*C<2^(lo.length+hi.length)) :
    regValue (lo++hi) t=regValue (lo++hi) s+2^lo.length*C := by
  have pos : 0<2^lo.length := Nat.two_pow_pos _
  have bound : C+regValue hi s<2^hi.length := by
    rw [regValue_append,Nat.pow_add] at fit
    nlinarith
  rw [regValue_append,low,high,Nat.mod_eq_of_lt bound,regValue_append]
  ring

/-- Actual H word arithmetic, phase, and full frame for every independent tape.
The three untouched low H bits cannot carry when the fixed increment is /8. -/
theorem hAdd_word (w : Nat → Wire) (s : State) (m : List Bool)
    (hn : (w 1797::(wireBlock w 4 253++wireBlock w 1540 252)).Nodup)
    (hs : ∀q∈mappedWires (hBits w false),
      q∉w 1797::(wireBlock w 4 253++wireBlock w 1540 252))
    (hc : ∀q∈wireBlock w 1540 252,s.basis q=false)
    (hcin : s.basis (w 1797)=false)
    (hl : ∀q∈wireBlock w 1 3,q∉wireBlock w 4 253)
    (fit : regValue (wireBlock w 1 256) s.basis+
      (if s.basis (w 1028) then hConstant else 0)<2^256) :
    (run (hAdd w false) m s).phase=s.phase ∧
    (∀q,q∉wireBlock w 4 253 → (run (hAdd w false) m s).basis q=s.basis q) ∧
    regValue (wireBlock w 1 256) (run (hAdd w false) m s).basis=
      regValue (wireBlock w 1 256) s.basis+
        (if s.basis (w 1028) then hConstant else 0) := by
  have a := hAdd_spec w false s m hn hs hc
  refine ⟨a.1,a.2.1,?_⟩
  have low := regValue_congr (wireBlock w 1 3) _ s.basis
    (fun q hq => a.2.1 q (hl q hq))
  have high : regValue (wireBlock w 4 253) (run (hAdd w false) m s).basis=
      ((if s.basis (w 1028) then hConstant/8 else 0)+
        regValue (wireBlock w 4 253) s.basis)%2^253 := by
    simpa [hcin] using a.2.2
  have mult : 8*(if s.basis (w 1028) then hConstant/8 else 0)=
      (if s.basis (w 1028) then hConstant else 0) := by
    cases s.basis (w 1028) <;> simp
    have z := hConstant_low_zero
    omega
  have split := wireBlock_append w 1 3 253
  have f : regValue (wireBlock w 1 3++wireBlock w 4 253) s.basis+
      2^(wireBlock w 1 3).length*(if s.basis (w 1028) then hConstant/8 else 0)<
      2^((wireBlock w 1 3).length+(wireBlock w 4 253).length) := by
    simpa [wireBlock_length,split,mult] using fit
  have out := high_value (wireBlock w 1 3) (wireBlock w 4 253) s.basis
    (run (hAdd w false) m s).basis _ low
    (by simpa [wireBlock_length] using high) f
  simpa [wireBlock_length,split,mult] using out

/-- Full K word: the retained head is the tail carry-in, then the final X
implements the low-one constant. All other wires and incoming phase return. -/
theorem kAdd_word (w : Nat → Wire) (s : State) (m : List Bool)
    (hn : (w 770::(wireBlock w 771 257++wireBlock w 1540 256)).Nodup)
    (hs : ∀q∈mappedWires (kBits w false),
      q∉w 770::(wireBlock w 771 257++wireBlock w 1540 256))
    (hc : ∀q∈wireBlock w 1540 256,s.basis q=false) :
    (run (kAdd w false) m s).phase=s.phase ∧
    (∀q,q∉wireBlock w 770 258 → (run (kAdd w false) m s).basis q=s.basis q) ∧
    regValue (wireBlock w 770 258) (run (kAdd w false) m s).basis=
      (regValue (wireBlock w 770 258) s.basis+
        kConstant false (s.basis (w 1028)))%2^258 := by
  obtain ⟨u, hu⟩ : ∃ x, run (kTail w false) (m.take (measurementCount (kTail w false))) s = x := ⟨_, rfl⟩
  have a := kTail_spec w false s (m.take (measurementCount (kTail w false))) hn hs hc
  rw [hu] at a
  have hb : w 770∉wireBlock w 771 257 := by
    intro h
    exact (List.nodup_cons.mp hn).1 (List.mem_append_left _ h)
  have head : u.basis (w 770)=s.basis (w 770) := a.2.1 _ hb
  have split : w 770::wireBlock w 771 257=wireBlock w 770 258 := by
    simpa [block_one] using wireBlock_append w 770 1 257
  rw [kAdd_run, hu]
  refine ⟨a.1,?_,?_⟩
  · intro q hq
    have hq0 : q≠w 770 := by intro e; subst q; exact hq (by rw [←split]; simp)
    have hqt : q∉wireBlock w 771 257 := by intro h; exact hq (by rw [←split]; simp [h])
    simpa [writeBit,hq0] using a.2.1 q hqt
  · rw [←split,toggle_head_value_NativeFirstDirectWordProof (w 770) (wireBlock w 771 257) u.basis hb,head]
    have value := a.2.2
    change regValue (wireBlock w 771 257) u.basis=_ at value
    rw [value,cons_value_NativeFirstDirectWordProof]
    have parity := kConstant_low_one false (s.basis (w 1028))
    exact low_one_mod_NativeFirstDirectWordProof _ _ _ parity

/-- The actual three Clifford gates set both coherent transcript bits. -/
theorem front_spec (w : Nat → Wire) (s : State) (m : List Bool)
    (hne : w 0≠w 1028) (ha : s.basis (w 0)=false)
    (hs : s.basis (w 1028)=false) :
    run [.CX (w 770) (w 1028),.CX (w 1028) (w 0),.X (w 0)] m s=
      ⟨s.phase,writeBit (writeBit s.basis (w 1028) (s.basis (w 770)))
        (w 0) (!(s.basis (w 770)))⟩ := by
  simp only [run]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases hq : q=w 0
  · subst q
    simp [run,writeBit,ha,hs,hne,Ne.symm hne]
  by_cases ht : q=w 1028
  · subst q
    simp [run,writeBit,ha,hs,hne,Ne.symm hne]
  simp [run,writeBit,ha,hs,hne,Ne.symm hne,hq,ht]

/-- The low-bit clear is coherent and preserves every other bit and phase. -/
theorem clear_spec (w : Nat → Wire) (s : State) (m : List Bool)
    (h : s.basis (w 770)=s.basis (w 1028)) :
    run [.CX (w 1028) (w 770)] m s=
      ⟨s.phase,writeBit s.basis (w 770) false⟩ := by
  simp only [run,h,Bool.xor_self]

end ECDSAAdd.Arithmetic.NativeFirstDirect
end
