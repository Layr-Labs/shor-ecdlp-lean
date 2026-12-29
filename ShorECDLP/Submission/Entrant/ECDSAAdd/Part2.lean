-- Vendored from ECDSAAdd (ecdsa.fail Lean challenge), Apache-2.0, Copyright 2026 Runzhou Tao, Anirudh and ECDSAAdd contributors; 346 source modules at c3f340a (listed in MODULES.txt), concatenated. Changes: module paths, expanded notation, private-name renames.
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic

-- source: ECDSAAdd/Math/SquareReduction.lean
noncomputable section

namespace ECDSAAdd.Arithmetic.SquareReduction

def c : Nat := 2^32 + 977
end ECDSAAdd.Arithmetic.SquareReduction
end

-- source: ECDSAAdd/Arithmetic/MeasuredCanonicalModProof.lean
noncomputable section

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout

theorem extended_value (L : MeasuredCanonicalModLayout) (n : Nat) (hw : L.Widths n)
    (s : BasisState) : regValue L.extended s=regValue L.out s+2^n*(s L.high).toNat := by
  rw [extended,regValue_append,hw.out]
  simp [regValue,Bool.toNat,Bool.cond_eq_ite]

theorem extended_decode (L : MeasuredCanonicalModLayout) (n : Nat) (hw : L.Widths n)
    (s : BasisState) (V : Nat) (hv : regValue L.extended s=V) :
    regValue L.out s=V%2^n ∧ s L.high=decide (2^n≤V) := by
  have bound : regValue L.out s<2^n := by simpa [hw.out] using regValue_lt L.out s
  rw [L.extended_value n hw] at hv
  cases hh : s L.high
  · simp only [hh,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at hv
    subst V
    simp [Nat.mod_eq_of_lt bound,show ¬2^n≤regValue L.out s by omega]
  · simp only [hh,Bool.toNat_true,Nat.mul_one] at hv
    rw [←hv,Nat.add_mod_right,Nat.mod_eq_of_lt bound]
    simp

end ECDSAAdd.Arithmetic.MeasuredCanonicalModLayout
end

-- source: ECDSAAdd/Arithmetic/MeasuredGateSupport.lean
noncomputable section

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Arithmetic

theorem mappedConstAdd_wires_subset (control : Option Wire) (ys carry : List Wire)
    (cin : Wire) (k : Nat) :
    wires (mappedConstAdd control ys carry cin k)⊆(control.toList++ys++carry++[cin]).toFinset := by
  apply (mappedAdd_wires_subset _ _ _ _).trans
  intro q hq
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
  have hc : q∈mappedWires (mappedConstant control ys.length k) → q∈control.toList := by
    intro h
    simpa using mappedConstant_wires control ys.length k q h
  tauto

theorem borrowPair_wires_subset (x y cin target : Wire) :
    wires (borrowMajority x y cin target)⊆[x,y,cin,target].toFinset ∧
    wires (eraseBorrow x y cin target)⊆[x,y,cin,target].toFinset := by
  constructor <;> intro q hq <;>
    simp [borrowMajority,eraseBorrow,majority,eraseCarry,wires,Instr.wires,correctionWires] at hq ⊢ <;> tauto

theorem eraseLtChain_wires_subset (xs ys carry : List Wire) (cin target : Wire) :
    wires (eraseLtChain xs ys carry cin target)⊆(xs++ys++carry++[cin,target]).toFinset := by
  induction xs generalizing ys carry cin with
  | nil => simp [eraseLtChain,wires]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eraseLtChain,wires]
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          apply (borrowPair_wires_subset x y cin target).2.trans
          intro q hq
          simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq ⊢
          tauto
        | cons y' ys => simp [eraseLtChain,wires]
      | cons x' xs =>
        cases ys with
        | nil => simp [eraseLtChain,wires]
        | cons y' ys =>
          cases carry with
          | nil => simp [eraseLtChain,wires]
          | cons c cs =>
            have head := borrowPair_wires_subset x y cin c
            have tail := ih (y'::ys) cs c
            intro q hq
            rw [eraseLtChain] at hq
            simp only [wires_append,Finset.mem_union] at hq
            rcases hq with (hq|hq)|hq
            · have h := head.1 hq
              simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
              tauto
            · have h := tail hq
              simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
              tauto
            · have h := head.2 hq
              simp only [List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
              tauto

theorem copyRegister_wires_subset (control : Option Wire) (src dst : List Wire) :
    wires (copyRegister control src dst)⊆(control.toList++src++dst).toFinset := by
  induction src generalizing dst with
  | nil => simp [copyRegister,wires]
  | cons x xs ih =>
    cases dst with
    | nil => simp [copyRegister,wires]
    | cons y ys =>
      intro q hq
      simp only [copyRegister,wires_append,Finset.mem_union] at hq
      rcases hq with head|tail
      · cases control <;> simp [copyGate,wires,Instr.wires] at head ⊢ <;> tauto
      · have h := ih ys tail
        simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at h ⊢
        tauto

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/LiteralSkywalkSeedLayout.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Bank-free seed allocation. Orientation is a boundary observation and
may coincide with Cin; distinctness applies only to physically touched roles. -/
structure LiteralSkywalkSeedLayout where
  a : List Wire
  b : List Wire
  carry : List Wire
  cin : Wire
  one : Wire
  orientation : Wire

namespace LiteralSkywalkSeedLayout

def usedWires (L : LiteralSkywalkSeedLayout) : List Wire :=
  L.one::L.cin::(L.a++L.b++L.carry)

structure Widths (L : LiteralSkywalkSeedLayout) (w : Nat) : Prop where
  a : L.a.length=w
  b : L.b.length=w
  carry : L.carry.length+1=w

structure Valid (L : LiteralSkywalkSeedLayout) : Prop where
  touched : L.usedWires.Nodup
  orientationAway : L.orientation∉L.a

theorem literalND (L : LiteralSkywalkSeedLayout) (hn : L.Valid) :
    (L.one::L.cin::(L.a++L.carry)).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have h := List.nodup_iff_count.mp hn.touched q
  simp only [usedWires,List.count_cons,List.count_append] at h ⊢
  omega

theorem copyND (L : LiteralSkywalkSeedLayout) (hn : L.Valid) :
    (L.b++L.a).Nodup := by
  apply List.nodup_iff_count.mpr
  intro q
  have h := List.nodup_iff_count.mp hn.touched q
  simp only [usedWires,List.count_cons,List.count_append] at h ⊢
  omega

theorem outsideA (L : LiteralSkywalkSeedLayout) (hn : L.Valid) (q : Wire)
    (hq : q∈[L.one,L.cin]++L.b++L.carry) : q∉L.a := by
  intro ha
  have h := List.nodup_iff_count.mp hn.touched q
  have hp := List.count_pos_iff.mpr hq
  have hd := List.count_pos_iff.mpr ha
  simp only [usedWires,List.count_cons,List.count_append,List.count_nil] at h hp
  omega

end LiteralSkywalkSeedLayout

structure LiteralSkywalkSeedValues (L : LiteralSkywalkSeedLayout) (A B : Nat)
    (s : BasisState) : Prop where
  a : regValue L.a s=A
  b : regValue L.b s=B
  carry : regValue L.carry s=0
  cin : s L.cin=false
  one : s L.one=false
  orientation : s L.orientation=false

def literalSkywalkSeed (L : LiteralSkywalkSeedLayout) (p : Nat) : Program :=
  copyRegister none L.b L.a++literalConstAdd L.a L.carry L.cin L.one p

/-- Forward literal subtraction and XOR cleanup use fresh measurement records. -/
def literalSkywalkUnseed (L : LiteralSkywalkSeedLayout) (p : Nat) : Program :=
  literalConstAdd L.a L.carry L.cin L.one (2^L.a.length-p)++copyRegister none L.b L.a

theorem literalSkywalkSeed_counts (L : LiteralSkywalkSeedLayout) (w p : Nat)
    (hw : L.Widths w) :
    toffoliCount (literalSkywalkSeed L p)=w-1 ∧
    measurementCount (literalSkywalkSeed L p)=w-1 ∧
    toffoliCount (literalSkywalkUnseed L p)=w-1 ∧
    measurementCount (literalSkywalkUnseed L p)=w-1 := by
  have c := copyRegister_counts none L.b L.a (hw.b.trans hw.a.symm)
  have a := literalConstAdd_counts L.a L.carry L.cin L.one p (hw.carry.trans hw.a.symm)
  have u := literalConstAdd_counts L.a L.carry L.cin L.one (2^L.a.length-p)
    (hw.carry.trans hw.a.symm)
  simp only [literalSkywalkSeed,literalSkywalkUnseed,toffoliCount_append,measurementCount_append]
  rw [c.1,c.2,a.1,a.2,u.1,u.2]
  simp [hw.a]

/-- Allocation support omits a materialized constant bank and counts Cin once. -/
theorem literalSkywalkSeed_support (L : LiteralSkywalkSeedLayout) (w p : Nat)
    (hw : L.Widths w) :
    wires (literalSkywalkSeed L p) ⊆ L.usedWires.toFinset ∧
    wires (literalSkywalkUnseed L p) ⊆ L.usedWires.toFinset := by
  have c := copyRegister_wires none L.b L.a (hw.b.trans hw.a.symm)
  have a := literalConstAdd_wires L.a L.carry L.cin L.one p
  have u := literalConstAdd_wires L.a L.carry L.cin L.one (2^L.a.length-p)
  have cs : wires (copyRegister none L.b L.a) ⊆ L.usedWires.toFinset := by
    intro q hq
    rw [c] at hq
    split_ifs at hq with he
    · simp at hq
    · simp only [Option.toList_none,List.nil_append,List.mem_toFinset,List.mem_append] at hq
      simp only [LiteralSkywalkSeedLayout.usedWires,List.mem_toFinset,
        List.mem_cons,List.mem_append]
      tauto
  have lift : ∀k,wires (literalConstAdd L.a L.carry L.cin L.one k) ⊆ L.usedWires.toFinset := by
    intro k q hq
    have h := literalConstAdd_wires L.a L.carry L.cin L.one k hq
    simp only [LiteralSkywalkSeedLayout.usedWires,List.mem_toFinset,
      List.mem_cons,List.mem_append] at h ⊢
    tauto
  constructor <;> intro q hq
  · simp only [literalSkywalkSeed,wires_append,Finset.mem_union] at hq
    exact hq.elim (fun h => cs h) (fun h => (lift p) h)
  · simp only [literalSkywalkUnseed,wires_append,Finset.mem_union] at hq
    exact hq.elim (fun h => (lift _) h) (fun h => cs h)

theorem literalSkywalkSeed_frame (L : LiteralSkywalkSeedLayout) (w p : Nat)
    (hw : L.Widths w) (s : State) (m : List Bool) (q : Wire) (hq : q∉L.usedWires) :
    (run (literalSkywalkSeed L p) m s).basis q=s.basis q ∧
    (run (literalSkywalkUnseed L p) m s).basis q=s.basis q := by
  have hs := literalSkywalkSeed_support L w p hw
  constructor
  · exact run_preserves_outside _ m s q (fun h => hq (List.mem_toFinset.mp (hs.1 h)))
  · exact run_preserves_outside _ m s q (fun h => hq (List.mem_toFinset.mp (hs.2 h)))

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/LiteralSkywalkSeedProof.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- The copy restores every touched role outside its target word. -/
theorem literalSkywalkSeed_copy_stage (L : LiteralSkywalkSeedLayout) (hn : L.Valid)
    (hw : L.b.length=L.a.length) (A B : Nat) :
    Triple (LiteralSkywalkSeedValues L A B) (copyRegister none L.b L.a)
      (LiteralSkywalkSeedValues L (A ^^^ B) B) := by
  intro s m hin
  have h := copyRegister_correct none L.b L.a hw (L.copyND hn) (by simp) s m
  have keep (r : List Wire) (hr : r⊆[L.one,L.cin]++L.b++L.carry) :
      regValue r (run (copyRegister none L.b L.a) m s).basis=regValue r s.basis := by
    apply regValue_congr
    intro q hq
    exact h.2.1 q (L.outsideA hn q (hr hq))
  refine ⟨h.1,?_,(keep _ (by intro q hq; simp [hq])).trans hin.b,
    (keep _ (by intro q hq; simp [hq])).trans hin.carry,
    (h.2.1 _ (L.outsideA hn _ (by simp))).trans hin.cin,
    (h.2.1 _ (L.outsideA hn _ (by simp))).trans hin.one,
    (h.2.1 _ hn.orientationAway).trans hin.orientation⟩
  simpa only [hin.a,hin.b,copyValue] using h.2.2

/-- Exact forward literal arithmetic for every input word and record stream. -/
theorem literalSkywalkSeed_add_stage (L : LiteralSkywalkSeedLayout) (hn : L.Valid)
    (hc : L.carry.length+1=L.a.length) (A B k : Nat) :
    Triple (LiteralSkywalkSeedValues L A B) (literalConstAdd L.a L.carry L.cin L.one k)
      (LiteralSkywalkSeedValues L ((A+k)%2^L.a.length) B) := by
  intro s m hin
  have h := literalConstAdd_correct L.a L.carry L.cin L.one k (L.literalND hn) hc
    s m hin.one ((regValue_zero _ _).mp hin.carry)
  have keep (r : List Wire) (hr : r⊆[L.one,L.cin]++L.b++L.carry) :
      regValue r (run (literalConstAdd L.a L.carry L.cin L.one k) m s).basis=
        regValue r s.basis := by
    apply regValue_congr
    intro q hq
    exact h.2.1 q (L.outsideA hn q (hr hq))
  refine ⟨h.1,?_,(keep _ (by intro q hq; simp [hq])).trans hin.b,
    (keep _ (by intro q hq; simp [hq])).trans hin.carry,
    (h.2.1 _ (L.outsideA hn _ (by simp))).trans hin.cin,
    (h.2.1 _ (L.outsideA hn _ (by simp))).trans hin.one,
    (h.2.1 _ hn.orientationAway).trans hin.orientation⟩
  simpa only [hin.a,hin.cin,Bool.toNat_false,Nat.add_zero] using h.2.2

theorem literalSkywalkSeed_small_bounds (w p x : Nat) (hw : 2≤w)
    (hp : p<2^(w-2)) (hx : x<2^(w-2)) :
    p<2^w ∧ x<2^w ∧ p+x<2^(w-1) ∧ p+x<2^w := by
  have he : 2^(w-1)=2^(w-2)*2 := by
    rw [show w-1=(w-2)+1 by omega,pow_succ]
  have hm : 2^(w-1)≤2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : p+x<2^(w-1) := by rw [he]; omega
  exact ⟨by omega,by omega,hs,hs.trans_le hm⟩

/-- Positive exact seed, clean One/carry/Cin/orientation, unrestricted phase. -/
theorem literalSkywalkSeed_spec (L : LiteralSkywalkSeedLayout) (w p x : Nat)
    (hw : L.Widths w) (hn : L.Valid) (hw2 : 2≤w)
    (hp : p<2^(w-2)) (hx : x<2^(w-2)) :
    Triple (LiteralSkywalkSeedValues L 0 x) (literalSkywalkSeed L p)
      (LiteralSkywalkSeedValues L (p+x) x) := by
  have hb := literalSkywalkSeed_small_bounds w p x hw2 hp hx
  have c := literalSkywalkSeed_copy_stage L hn (hw.b.trans hw.a.symm) 0 x
  simp only [Nat.zero_xor] at c
  have a := literalSkywalkSeed_add_stage L hn (hw.carry.trans hw.a.symm) x x p
  rw [hw.a,Nat.add_comm x p,Nat.mod_eq_of_lt hb.2.2.2] at a
  exact c.seq a


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/LiteralSkywalkSeedState.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic




/-- The seed restores every site outside A, including all its touched scratch. -/
theorem literalSkywalkSeed_preserves_outsideA (L : LiteralSkywalkSeedLayout) (w p x : Nat)
    (hw : L.Widths w) (hn : L.Valid) (hw2 : 2≤w)
    (hp : p<2^(w-2)) (hx : x<2^(w-2)) (s : State) (m : List Bool)
    (hin : LiteralSkywalkSeedValues L 0 x s.basis) (q : Wire) (hqa : q∉L.a) :
    (run (literalSkywalkSeed L p) m s).basis q=s.basis q := by
  obtain ⟨_,hout⟩ := literalSkywalkSeed_spec L w p x hw hn hw2 hp hx s m hin
  by_cases he : q=L.one
  · subst q
    exact hout.one.trans hin.one.symm
  by_cases he : q=L.cin
  · subst q
    exact hout.cin.trans hin.cin.symm
  by_cases hqb : q∈L.b
  · exact (regValue_eq_iff _ _ _).mp (hout.b.trans hin.b.symm) q hqb
  by_cases hqc : q∈L.carry
  · exact (regValue_eq_iff _ _ _).mp (hout.carry.trans hin.carry.symm) q hqc
  have hu : q∉L.usedWires := by
    simp only [LiteralSkywalkSeedLayout.usedWires,List.mem_cons,List.mem_append]
    tauto
  exact (literalSkywalkSeed_frame L w p hw s m q hu).1


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/LiteralSkywalkSeedPool.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Cin loans the initial orientation; One loans the first future history bit. -/
def literalSkywalkPoolSeed (w : Nat → Wire) : LiteralSkywalkSeedLayout :=
  { a:=wireBlock w 0 258,b:=wireBlock w 770 258,carry:=wireBlock w 1540 257,
    cin:=w 1797,one:=w 1028,orientation:=w 1797 }

private def poolSeedIds : List Nat :=
  [1028,1797]++List.range' 0 258++List.range' 770 258++List.range' 1540 257
private theorem poolSeedIdsND : poolSeedIds.Nodup := by
  have ab : (List.range' 0 258++List.range' 770 258).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_range',List.nodup_range',?_⟩
    apply List.disjoint_left.mpr
    intro j hj hk
    simp only [List.mem_range'_1] at hj hk
    omega
  have abc : (List.range' 0 258++List.range' 770 258++List.range' 1540 257).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨ab,List.nodup_range',?_⟩
    apply List.disjoint_left.mpr
    intro j hj hk
    simp only [List.mem_append,List.mem_range'_1] at hj hk
    omega
  have all : (1028::1797::(List.range' 0 258++List.range' 770 258++
      List.range' 1540 257)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,abc⟩⟩
    · simp only [List.mem_cons,List.mem_append,List.mem_range'_1]
      omega
    · simp only [List.mem_append,List.mem_range'_1]
      omega
  simpa only [poolSeedIds,List.cons_append,List.nil_append] using all
private theorem poolSeedIdsBound (j : Nat) (hj : j∈poolSeedIds) : j<1798 := by
  simp only [poolSeedIds,List.mem_append,List.mem_cons,List.not_mem_nil,
    List.mem_range'_1,or_false] at hj
  omega
private theorem poolSeedUsed (w : Nat → Wire) :
    (literalSkywalkPoolSeed w).usedWires=poolSeedIds.map w := by
  simp [literalSkywalkPoolSeed,LiteralSkywalkSeedLayout.usedWires,poolSeedIds,wireBlock]

theorem literalSkywalkPoolSeed_widths (w : Nat → Wire) :
    (literalSkywalkPoolSeed w).Widths 258 := by
  constructor <;> simp [literalSkywalkPoolSeed,wireBlock]

theorem literalSkywalkPoolSeed_valid (w : Nat → Wire)
    (hn : (skywalkPoolWires w).Nodup) : (literalSkywalkPoolSeed w).Valid := by
  have mapped : (poolSeedIds.map w).Nodup := by
    apply List.Nodup.map_on
    · intro i hi j hj he
      exact skywalkPool_index_inj w hn i j (poolSeedIdsBound i hi) (poolSeedIdsBound j hj) he
    · exact poolSeedIdsND
  have touched : (literalSkywalkPoolSeed w).usedWires.Nodup := by
    rw [poolSeedUsed]
    exact mapped
  refine ⟨touched,?_⟩
  have cinAway := (List.nodup_cons.mp (List.nodup_cons.mp touched).2).1
  intro hq
  apply cinAway
  change (literalSkywalkPoolSeed w).cin∈(literalSkywalkPoolSeed w).a at hq
  exact List.mem_append_left _ (List.mem_append_left _ hq)

theorem literalSkywalkPoolSeed_counts (w : Nat → Wire) (p : Nat) :
    toffoliCount (literalSkywalkSeed (literalSkywalkPoolSeed w) p)=257 ∧
    measurementCount (literalSkywalkSeed (literalSkywalkPoolSeed w) p)=257 ∧
    toffoliCount (literalSkywalkUnseed (literalSkywalkPoolSeed w) p)=257 ∧
    measurementCount (literalSkywalkUnseed (literalSkywalkPoolSeed w) p)=257 :=
  literalSkywalkSeed_counts _ 258 p (literalSkywalkPoolSeed_widths w)



end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkSignReleaseProgram.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- The retained sign belongs to the physical prefix. Released high sites
are distinct from every retained site and may subsequently be loaned. -/
structure CompactSkywalkSignReleaseLayout where
  low : List Wire
  sign : Wire
  released : List Wire

namespace CompactSkywalkSignReleaseLayout

def retained (L : CompactSkywalkSignReleaseLayout) : List Wire := L.low++[L.sign]
def expanded (L : CompactSkywalkSignReleaseLayout) : List Wire := L.retained++L.released
def Valid (L : CompactSkywalkSignReleaseLayout) : Prop := L.expanded.Nodup
def Copies (L : CompactSkywalkSignReleaseLayout) (s : BasisState) : Prop :=
  ∀q ∈ L.released,s q = s L.sign
def Clean (L : CompactSkywalkSignReleaseLayout) (s : BasisState) : Prop :=
  ∀q ∈ L.released,s q = false

def cleared (L : CompactSkywalkSignReleaseLayout) (s : BasisState) : BasisState :=
  fun q => if q ∈ L.released then false else s q
/-- Virtual sign-extension interface while high sites are physically clean. -/
def reconstructed (L : CompactSkywalkSignReleaseLayout) (s : BasisState) : BasisState :=
  fun q => if q ∈ L.released then s L.sign else s q

theorem releasedND (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid) : L.released.Nodup :=
  (List.nodup_append'.mp hv).2.1

theorem signAway (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid) : L.sign ∉ L.released := by
  have h := (List.nodup_append'.mp hv).2.2
  exact List.disjoint_left.mp h (by simp [retained])

theorem retainedAway (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid)
    (q : Wire) (hq : q ∈ L.retained) : q ∉ L.released :=
  List.disjoint_left.mp (List.nodup_append'.mp hv).2.2 hq

end CompactSkywalkSignReleaseLayout

/-- One emitted CX per redundant sign copy; there are no carry instructions. -/
def compactSkywalkSignRelease (L : CompactSkywalkSignReleaseLayout) : Program :=
  signComplement L.sign L.released
/-- The same independently emitted Clifford fanout reconstructs clean high sites. -/
def compactSkywalkSignExpand (L : CompactSkywalkSignReleaseLayout) : Program :=
  signComplement L.sign L.released

theorem compactSkywalkSignRelease_run (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid)
    (s : State) (m : List Bool) :
    run (compactSkywalkSignRelease L) m s = 
      ⟨s.phase,fun q => if q ∈ L.released then s.basis q ^^ s.basis L.sign else s.basis q⟩ :=
  narrow_fanout_correct L.sign L.released (L.releasedND hv) (L.signAway hv) s m

theorem compactSkywalkSignRelease_correct (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (hc : L.Copies s.basis) :
    run (compactSkywalkSignRelease L) m s = ⟨s.phase,L.cleared s.basis⟩ := by
  rw [compactSkywalkSignRelease_run L hv s m]
  apply congrArg (State.mk s.phase)
  funext q
  by_cases hq : q ∈ L.released
  · simp only [CompactSkywalkSignReleaseLayout.cleared,if_pos hq,hc q hq]
    cases s.basis L.sign <;> rfl
  · simp [CompactSkywalkSignReleaseLayout.cleared,hq]


/-- Arbitrary incoming phase and arbitrary record lists are preserved. -/
theorem compactSkywalkSignRelease_phase_frame (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid)
    (s : State) (m : List Bool) :
    (run (compactSkywalkSignRelease L) m s).phase = s.phase ∧
    (∀q,q ∉ L.released → (run (compactSkywalkSignRelease L) m s).basis q = s.basis q) ∧
    (run (compactSkywalkSignExpand L) m s).phase = s.phase ∧
    (∀q,q ∉ L.released → (run (compactSkywalkSignExpand L) m s).basis q = s.basis q) := by
  have h := signComplement_correct L.sign L.released (L.releasedND hv) (L.signAway hv) s m
  exact ⟨h.1,h.2.1,h.1,h.2.1⟩

theorem compactSkywalkSignRelease_clean (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (hc : L.Copies s.basis) :
    L.Clean (run (compactSkywalkSignRelease L) m s).basis := by
  rw [compactSkywalkSignRelease_correct L hv s m hc]
  intro q hq
  simp [CompactSkywalkSignReleaseLayout.cleared,hq]


/-- Both physical direction orders are exact State inverses, even before
restricting to the sign-copy/clean-bank boundary predicates. -/
theorem compactSkywalkSignRelease_roundtrip (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid)
    (s : State) (m1 m2 : List Bool) :
    run (compactSkywalkSignExpand L) m2 (run (compactSkywalkSignRelease L) m1 s) = s ∧
    run (compactSkywalkSignRelease L) m2 (run (compactSkywalkSignExpand L) m1 s) = s := by
  have h := narrow_fanout_twice L.sign L.released (L.releasedND hv) (L.signAway hv) s m1 m2
  exact ⟨h,h⟩

theorem compactSkywalkSignRelease_counts (L : CompactSkywalkSignReleaseLayout) :
    toffoliCount (compactSkywalkSignRelease L) = 0 ∧ measurementCount (compactSkywalkSignRelease L) = 0 ∧
    toffoliCount (compactSkywalkSignExpand L) = 0 ∧ measurementCount (compactSkywalkSignExpand L) = 0 := by
  have h := signComplement_counts L.sign L.released
  exact ⟨h.1,h.2,h.1,h.2⟩

theorem compactSkywalkSignRelease_support (L : CompactSkywalkSignReleaseLayout) :
    wires (compactSkywalkSignRelease L) ⊆ (L.sign::L.released).toFinset ∧
    wires (compactSkywalkSignExpand L) ⊆ (L.sign::L.released).toFinset := by
  have h := signComplement_wires_subset L.sign L.released
  exact ⟨h,h⟩


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkSignReleaseMath.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Exact signed padding identity, including the negative endpoint. -/
theorem compactSkywalkSignRelease_expanded_value (L : CompactSkywalkSignReleaseLayout)
    (s : BasisState) (hc : L.Copies s) :
    signedRegValue L.expanded s = signedRegValue L.retained s := by
  apply narrow_signed_extend L.retained L.released s (signedRegValue L.retained s)
    (by simp [CompactSkywalkSignReleaseLayout.retained]) rfl
  intro q hq
  exact (hc q hq).trans (signedRegValue_sign L.low L.sign s)

/-- A proved strict signed fit supplies every physical high sign copy. -/
theorem compactSkywalkSignRelease_copies_of_fit (L : CompactSkywalkSignReleaseLayout)
    (s : BasisState) (A : Int) (ha : signedRegValue L.expanded s = A)
    (ha0 : -((2^(L.retained.length-1):Nat):Int) ≤ A)
    (ha1 : A < ((2^(L.retained.length-1):Nat):Int)) : L.Copies s := by
  have hp := narrow_signed_prefix L.retained L.released s A
    (by simp [CompactSkywalkSignReleaseLayout.retained]) ha ha0 ha1
  have hs := signedRegValue_sign L.low L.sign s
  change s L.sign = SkywalkRails.neg (signedRegValue L.retained s) at hs
  rw [hp.1] at hs
  intro q hq
  exact (hp.2 q hq).trans hs.symm

private theorem retained_congr (L : CompactSkywalkSignReleaseLayout) (s t : BasisState)
    (he : ∀q ∈ L.retained,t q = s q) : signedRegValue L.retained t = signedRegValue L.retained s := by
  unfold signedRegValue
  rw [regValue_congr L.retained t s he]

/-- Clearing the physical tail preserves the retained signed value. The old
expanded word must subsequently be interpreted through reconstruction. -/
theorem compactSkywalkSignRelease_signed (L : CompactSkywalkSignReleaseLayout) (hv : L.Valid)
    (s : State) (m : List Bool) (hc : L.Copies s.basis) :
    signedRegValue L.retained (run (compactSkywalkSignRelease L) m s).basis = 
      signedRegValue L.expanded s.basis := by
  have h := (compactSkywalkSignRelease_phase_frame L hv s m).2.1
  have hp := retained_congr L s.basis (run (compactSkywalkSignRelease L) m s).basis
    (fun q hq => h q (L.retainedAway hv q hq))
  exact hp.trans (compactSkywalkSignRelease_expanded_value L s.basis hc).symm

/-- Virtual high sign extension depends only on the current retained word,
so released sites may carry other data between certified clean boundaries. -/
theorem compactSkywalkSignRelease_virtual_signed (L : CompactSkywalkSignReleaseLayout)
    (hv : L.Valid) (s : BasisState) :
    signedRegValue L.expanded (L.reconstructed s) = signedRegValue L.retained s := by
  have hc : L.Copies (L.reconstructed s) := by
    intro q hq
    simp [CompactSkywalkSignReleaseLayout.reconstructed,hq,L.signAway hv]
  have hp := retained_congr L s (L.reconstructed s) (by
    intro q hq
    simp [CompactSkywalkSignReleaseLayout.reconstructed,L.retainedAway hv q hq])
  exact (compactSkywalkSignRelease_expanded_value L (L.reconstructed s) hc).trans hp


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkSignReleaseViews.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Physical take/drop allocation: the omitted tail is really cleared by CX. -/
def compactSkywalkSignWord (r : List Wire) (n : Nat) : CompactSkywalkSignReleaseLayout :=
  {low:=r.take (n-1),sign:=r.getD (n-1) 0,released:=r.drop n}

theorem compactSkywalkSignWord_retained (r : List Wire) (n : Nat)
    (hn : 0 < n) (hle : n ≤ r.length) : (compactSkywalkSignWord r n).retained = r.take n := by
  have hidx : n-1 < r.length := by omega
  have he : n = (n-1)+1 := by omega
  change r.take (n-1)++[r.getD (n-1) 0] = r.take n
  conv_rhs => rw [he]
  rw [List.getD_eq_getElem _ _ hidx,List.take_add_one,List.getElem?_eq_getElem hidx]
  rfl

theorem compactSkywalkSignWord_expanded (r : List Wire) (n : Nat)
    (hn : 0 < n) (hle : n ≤ r.length) : (compactSkywalkSignWord r n).expanded = r := by
  rw [CompactSkywalkSignReleaseLayout.expanded,compactSkywalkSignWord_retained r n hn hle]
  exact List.take_append_drop n r

theorem compactSkywalkSignWord_valid (r : List Wire) (n : Nat)
    (hn : 0 < n) (hle : n ≤ r.length) (hr : r.Nodup) : (compactSkywalkSignWord r n).Valid := by
  change (compactSkywalkSignWord r n).expanded.Nodup
  rw [compactSkywalkSignWord_expanded r n hn hle]
  exact hr

theorem compactSkywalkSignWord_lengths (r : List Wire) (n : Nat)
    (hn : 0 < n) (hle : n ≤ r.length) :
    (compactSkywalkSignWord r n).retained.length = n ∧
    (compactSkywalkSignWord r n).released.length = r.length-n := by
  rw [compactSkywalkSignWord_retained r n hn hle]
  simp [compactSkywalkSignWord,Nat.min_eq_left hle]

/-- A strict signed fit proves the required redundant copies, without sampling. -/
theorem compactSkywalkSignWord_copies (r : List Wire) (n : Nat)
    (hn : 0 < n) (hle : n ≤ r.length) (s : BasisState) (A : Int)
    (ha : signedRegValue r s = A)
    (ha0 : -((2^(n-1):Nat):Int) ≤ A) (ha1 : A < ((2^(n-1):Nat):Int)) :
    (compactSkywalkSignWord r n).Copies s := by
  apply compactSkywalkSignRelease_copies_of_fit (compactSkywalkSignWord r n) s A
  · simpa only [compactSkywalkSignWord_expanded r n hn hle] using ha
  · simpa only [(compactSkywalkSignWord_lengths r n hn hle).1] using ha0
  · simpa only [(compactSkywalkSignWord_lengths r n hn hle).1] using ha1

/-- Certified physical compaction: signed prefix, clean omitted sites,
and complete outsider frame, with arbitrary phase and record stream. -/
theorem compactSkywalkSignWord_release (r : List Wire) (n : Nat)
    (hn : 0 < n) (hle : n ≤ r.length) (hr : r.Nodup) (s : State) (m : List Bool) (A : Int)
    (ha : signedRegValue r s.basis = A)
    (ha0 : -((2^(n-1):Nat):Int) ≤ A) (ha1 : A < ((2^(n-1):Nat):Int)) :
    (run (compactSkywalkSignRelease (compactSkywalkSignWord r n)) m s).phase = s.phase ∧
    signedRegValue (r.take n) (run (compactSkywalkSignRelease (compactSkywalkSignWord r n)) m s).basis = A ∧
    (∀q ∈ r.drop n,(run (compactSkywalkSignRelease (compactSkywalkSignWord r n)) m s).basis q = false) ∧
    (∀q,q ∉ r.drop n → (run (compactSkywalkSignRelease (compactSkywalkSignWord r n)) m s).basis q = s.basis q) := by
  have hv := compactSkywalkSignWord_valid r n hn hle hr
  have hc := compactSkywalkSignWord_copies r n hn hle s.basis A ha ha0 ha1
  have hp := compactSkywalkSignRelease_phase_frame (compactSkywalkSignWord r n) hv s m
  have hs := compactSkywalkSignRelease_signed (compactSkywalkSignWord r n) hv s m hc
  rw [compactSkywalkSignWord_retained r n hn hle,compactSkywalkSignWord_expanded r n hn hle,ha] at hs
  exact ⟨hp.1,hs,compactSkywalkSignRelease_clean _ hv s m hc,hp.2.1⟩


/-- No carry or any other external allocation occurs in either actual program. -/
theorem compactSkywalkSignWord_support (r : List Wire) (n : Nat)
    (hn : 0 < n) (hle : n ≤ r.length) :
    wires (compactSkywalkSignRelease (compactSkywalkSignWord r n)) ⊆ r.toFinset ∧
    wires (compactSkywalkSignExpand (compactSkywalkSignWord r n)) ⊆ r.toFinset := by
  have hs := compactSkywalkSignRelease_support (compactSkywalkSignWord r n)
  have sub : ((compactSkywalkSignWord r n).sign::(compactSkywalkSignWord r n).released).toFinset⊆r.toFinset := by
    intro q hq
    apply List.mem_toFinset.mpr
    rw [←compactSkywalkSignWord_expanded r n hn hle]
    simp only [CompactSkywalkSignReleaseLayout.expanded]
    rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with he|he
    · exact List.mem_append_left _ (by simp [CompactSkywalkSignReleaseLayout.retained,he])
    · exact List.mem_append_right _ he
  exact ⟨hs.1.trans sub,hs.2.trans sub⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkSignReleasePool.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

def compactSkywalkSignPoolA (w : Nat → Wire) (i : Nat) : CompactSkywalkSignReleaseLayout :=
  compactSkywalkSignWord (skywalkPoolA w i) (narrowSkywalkRouteWidth i)
def compactSkywalkSignPoolB (w : Nat → Wire) (i : Nat) : CompactSkywalkSignReleaseLayout :=
  compactSkywalkSignWord (skywalkPoolB w) (narrowSkywalkRouteWidth i)

def compactSkywalkSignPoolRelease (w : Nat → Wire) (i : Nat) : Program :=
  compactSkywalkSignRelease (compactSkywalkSignPoolA w i)++
    compactSkywalkSignRelease (compactSkywalkSignPoolB w i)

private theorem blockND (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (start count : Nat) (hb : start+count ≤ 1798) : (wireBlock w start count).Nodup := by
  apply List.Nodup.map_on
  · intro i hi j hj he
    simp only [List.mem_range'_1] at hi hj
    exact skywalkPool_index_inj w hn i j (by omega) (by omega) he
  · exact List.nodup_range'

theorem compactSkywalkSignPool_wordsND (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) :
    (skywalkPoolA w i).Nodup ∧ (skywalkPoolB w).Nodup :=
  ⟨blockND w hn i 258 (by omega),blockND w hn 770 258 (by decide)⟩

theorem compactSkywalkSignPool_valid (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) :
    (compactSkywalkSignPoolA w i).Valid ∧ (compactSkywalkSignPoolB w i).Valid := by
  have hw := narrowSkywalkRouteWidth_bounds i hi
  have nd := compactSkywalkSignPool_wordsND w i hi hn
  exact ⟨compactSkywalkSignWord_valid _ _ (by omega)
    (by simpa [skywalkPoolA,wireBlock] using hw.2.1) nd.1,
    compactSkywalkSignWord_valid _ _ (by omega)
    (by simpa [skywalkPoolB,wireBlock] using hw.2.1) nd.2⟩

theorem compactSkywalkSignPool_wordsDisjoint (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) : (skywalkPoolA w i).Disjoint (skywalkPoolB w) := by
  apply List.disjoint_left.mpr
  intro q ha hb
  simp only [skywalkPoolA,skywalkPoolB,wireBlock,List.mem_map,List.mem_range'_1] at ha hb
  obtain ⟨a,ha,hea⟩ := ha
  obtain ⟨b,hb,heb⟩ := hb
  have he := skywalkPool_index_inj w hn a b (by omega) (by omega) (hea.trans heb.symm)
  omega

/-- The exact universal route bound supplies both physical sign-copy banks
for every complete valid nonzero coprime input and every one of the512 stages. -/
theorem compactSkywalkSignPool_stage_copies (w : Nat → Wire) (x p i : Nat)
    (hp0 : 0 < p) (hx0 : 0 < x) (hpo : p%2 = 1) (hp : p < 2^256)
    (hx : x < p) (hc : x.Coprime p) (hi : i < 512) (s : BasisState)
    (hin : SkywalkIntegerStage w (SkywalkRails.encode false false (x:Int) (p:Int)) i s) :
    (compactSkywalkSignPoolA w i).Copies s ∧ (compactSkywalkSignPoolB w i).Copies s := by
  have fit := narrowSkywalkRoute_iter_fit x p i hp0 hx0 hpo hp hx hc hi
  have hw := narrowSkywalkRouteWidth_bounds i hi
  exact ⟨compactSkywalkSignWord_copies _ _ (by omega)
    (by simpa [skywalkPoolA,wireBlock] using hw.2.1) s _ hin.1 fit.1 fit.2.1,
    compactSkywalkSignWord_copies _ _ (by omega)
    (by simpa [skywalkPoolB,wireBlock] using hw.2.1) s _ hin.2.1 fit.2.2.1 fit.2.2.2⟩



/-- All measurement streams are immaterial to these Clifford prefixes. -/

theorem compactSkywalkSign_no_measure_append (p q : Program) (hp : measurementCount p = 0)
    (s : State) (m : List Bool) : run (p++q) m s = run q m (run p m s) := by
  have h := run_take p m s
  rw [hp,List.take_zero] at h
  rw [run_append,hp,List.take_zero,List.drop_zero,h]


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkSignReleasePair.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private theorem word_subviews (r : List Wire) (n : Nat) (hn : 0 < n) (hle : n ≤ r.length) :
    (compactSkywalkSignWord r n).retained⊆r ∧
    (compactSkywalkSignWord r n).released⊆r ∧ (compactSkywalkSignWord r n).sign ∈ r := by
  have he := compactSkywalkSignWord_expanded r n hn hle
  refine ⟨?_,?_,?_⟩
  · intro q hq
    rw [←he]
    exact List.mem_append_left _ hq
  · intro q hq
    rw [←he]
    exact List.mem_append_right _ hq
  · have hs : (compactSkywalkSignWord r n).sign ∈ (compactSkywalkSignWord r n).retained := by
      simp [CompactSkywalkSignReleaseLayout.retained]
    have hx : (compactSkywalkSignWord r n).sign ∈ (compactSkywalkSignWord r n).expanded :=
      List.mem_append_left _ hs
    simpa only [he] using hx

private theorem same_signed (r : List Wire) (s t : BasisState)
    (he : ∀q ∈ r,t q = s q) : signedRegValue r t = signedRegValue r s := by
  unfold signedRegValue
  rw [regValue_congr r t s he]

/-- The emitted two-bank release really frees both physical tails, preserves
both exact signed prefix values and every outsider, and changes no phase. -/
theorem compactSkywalkSignPool_release_correct (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (s : State) (m : List Bool)
    (hcA : (compactSkywalkSignPoolA w i).Copies s.basis)
    (hcB : (compactSkywalkSignPoolB w i).Copies s.basis) :
    (run (compactSkywalkSignPoolRelease w i) m s).phase = s.phase ∧
    (compactSkywalkSignPoolA w i).Clean (run (compactSkywalkSignPoolRelease w i) m s).basis ∧
    (compactSkywalkSignPoolB w i).Clean (run (compactSkywalkSignPoolRelease w i) m s).basis ∧
    signedRegValue (compactSkywalkSignPoolA w i).retained
      (run (compactSkywalkSignPoolRelease w i) m s).basis = signedRegValue (skywalkPoolA w i) s.basis ∧
    signedRegValue (compactSkywalkSignPoolB w i).retained
      (run (compactSkywalkSignPoolRelease w i) m s).basis = signedRegValue (skywalkPoolB w) s.basis ∧
    (∀q,q ∉ skywalkPoolA w i → q ∉ skywalkPoolB w →
      (run (compactSkywalkSignPoolRelease w i) m s).basis q = s.basis q) := by
  let A := compactSkywalkSignPoolA w i
  let B := compactSkywalkSignPoolB w i
  let u := run (compactSkywalkSignRelease A) m s
  let v := run (compactSkywalkSignRelease B) m u
  have hv := compactSkywalkSignPool_valid w i hi hn
  have hw := narrowSkywalkRouteWidth_bounds i hi
  have la : narrowSkywalkRouteWidth i ≤ (skywalkPoolA w i).length := by
    simpa [skywalkPoolA,wireBlock] using hw.2.1
  have lb : narrowSkywalkRouteWidth i ≤ (skywalkPoolB w).length := by
    simpa [skywalkPoolB,wireBlock] using hw.2.1
  have av := word_subviews (skywalkPoolA w i) (narrowSkywalkRouteWidth i) (by omega) la
  have bv := word_subviews (skywalkPoolB w) (narrowSkywalkRouteWidth i) (by omega) lb
  have sa := (compactSkywalkSignWord_support (skywalkPoolA w i)
    (narrowSkywalkRouteWidth i) (by omega) la).1
  have sb := (compactSkywalkSignWord_support (skywalkPoolB w)
    (narrowSkywalkRouteWidth i) (by omega) lb).1
  have hd := compactSkywalkSignPool_wordsDisjoint w i hi hn
  have ub : ∀q ∈ skywalkPoolB w,u.basis q = s.basis q := by
    intro q hq
    exact run_preserves_outside _ m s q (fun hs =>
      List.disjoint_left.mp hd (List.mem_toFinset.mp (sa hs)) hq)
  have va : ∀q ∈ skywalkPoolA w i,v.basis q = u.basis q := by
    intro q hq
    exact run_preserves_outside _ m u q (fun hs =>
      List.disjoint_left.mp hd hq (List.mem_toFinset.mp (sb hs)))
  have uCopiesB : B.Copies u.basis := by
    intro q hq
    rw [ub q (bv.2.1 hq),ub B.sign bv.2.2]
    exact hcB q hq
  have uCleanA := compactSkywalkSignRelease_clean A hv.1 s m hcA
  have vCleanA : A.Clean v.basis := by
    intro q hq
    exact (va q (av.2.1 hq)).trans (uCleanA q hq)
  have vCleanB := compactSkywalkSignRelease_clean B hv.2 u m uCopiesB
  have aValue := (same_signed A.retained u.basis v.basis
    (fun q hq => va q (av.1 hq))).trans
      (compactSkywalkSignRelease_signed A hv.1 s m hcA)
  have bValue := (compactSkywalkSignRelease_signed B hv.2 u m uCopiesB).trans
    (same_signed B.expanded s.basis u.basis (by
      intro q hq
      have he := compactSkywalkSignWord_expanded (skywalkPoolB w)
        (narrowSkywalkRouteWidth i) (by omega) lb
      change q ∈ (compactSkywalkSignWord (skywalkPoolB w) (narrowSkywalkRouteWidth i)).expanded at hq
      rw [he] at hq
      exact ub q hq))
  have ar : A.expanded = skywalkPoolA w i := compactSkywalkSignWord_expanded _ _ (by omega) la
  have br : B.expanded = skywalkPoolB w := compactSkywalkSignWord_expanded _ _ (by omega) lb
  rw [ar] at aValue
  rw [br] at bValue
  have ca := compactSkywalkSignRelease_counts A
  have actual : run (compactSkywalkSignPoolRelease w i) m s = v :=
    compactSkywalkSign_no_measure_append _ _ ca.2.1 s m
  rw [actual]
  have pa := (compactSkywalkSignRelease_phase_frame A hv.1 s m).1
  have pb := (compactSkywalkSignRelease_phase_frame B hv.2 u m).1
  refine ⟨pb.trans pa,vCleanA,vCleanB,aValue,bValue,?_⟩
  intro q hqa hqb
  have ua := run_preserves_outside (compactSkywalkSignRelease A) m s q
    (fun h => hqa (List.mem_toFinset.mp (sa h)))
  exact (run_preserves_outside (compactSkywalkSignRelease B) m u q
    (fun h => hqb (List.mem_toFinset.mp (sb h)))).trans ua


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkTickLayout.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

def compactSkywalkTickPreWidth (i : Nat) : Nat := narrowSkywalkRouteWidth i
def compactSkywalkTickPostWidth (i : Nat) : Nat := narrowSkywalkWidth i

/-- All arithmetic ports are the current physical prefix, with a fresh clean
extension. No omitted 258-bit sign copies are reconstructed for this tick. -/
def compactSkywalkTickLayout (w : Nat → Wire) (i : Nat) : SkywalkIntegerLayout :=
  let n := compactSkywalkTickPreWidth i
  { a0:=w i,b0:=w 770,ext:=w (i+n),history:=w (1028+i),
    previous:=w (skywalkPoolPreviousId i),aSign:=w (i+n-1),bSign:=w (770+n-1),
    aMid:=wireBlock w (i+1) (n-2),bMid:=wireBlock w 771 (n-2),
    carry:=wireBlock w 1540 (n-1) }

theorem compactSkywalkTick_width_bounds (i : Nat) (hi : i < 512) :
    3 ≤ compactSkywalkTickPreWidth i ∧ 2 ≤ compactSkywalkTickPostWidth i ∧
    compactSkywalkTickPostWidth i ≤ compactSkywalkTickPreWidth i ∧
    compactSkywalkTickPreWidth i ≤ 258 ∧
    compactSkywalkTickPreWidth i ≤ 514-i ∧
    compactSkywalkTickPostWidth i = compactSkywalkTickPreWidth (i+1) := by
  have a := narrowSkywalkRouteWidth_bounds i hi
  have b := narrowSkywalkWidth_bounds i hi
  unfold compactSkywalkTickPreWidth compactSkywalkTickPostWidth
    narrowSkywalkRouteWidth narrowSkywalkWidth at *
  omega

private theorem blockLast (w : Nat → Wire) (start count : Nat) (hc : 0 < count) :
    wireBlock w start (count-1)++[w (start+count-1)] = wireBlock w start count := by
  have h := wireBlock_append w start (count-1) 1
  have one : wireBlock w (start+(count-1)) 1 = [w (start+(count-1))] := by
    simp [wireBlock,List.range']
  rw [one] at h
  simpa only [show start+(count-1) = start+count-1 by omega,
    show count-1+1 = count by omega] using h

theorem compactSkywalkTick_ah (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkTickLayout w i).ah = wireBlock w (i+1) (compactSkywalkTickPreWidth i-1) := by
  have hb := compactSkywalkTick_width_bounds i hi
  have h := blockLast w (i+1) (compactSkywalkTickPreWidth i-1) (by omega)
  change wireBlock w (i+1) (compactSkywalkTickPreWidth i-2)++
    [w (i+compactSkywalkTickPreWidth i-1)] = _
  simpa only [show (compactSkywalkTickPreWidth i-1)-1 = compactSkywalkTickPreWidth i-2 by omega,
    show (i+1)+(compactSkywalkTickPreWidth i-1)-1 = i+compactSkywalkTickPreWidth i-1 by omega] using h

theorem compactSkywalkTick_bh (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkTickLayout w i).bh = wireBlock w 771 (compactSkywalkTickPreWidth i-1) := by
  have hb := compactSkywalkTick_width_bounds i hi
  have h := blockLast w 771 (compactSkywalkTickPreWidth i-1) (by omega)
  change wireBlock w 771 (compactSkywalkTickPreWidth i-2)++
    [w (770+compactSkywalkTickPreWidth i-1)] = _
  simpa only [show (compactSkywalkTickPreWidth i-1)-1 = compactSkywalkTickPreWidth i-2 by omega,
    show 771+(compactSkywalkTickPreWidth i-1)-1 = 770+compactSkywalkTickPreWidth i-1 by omega] using h

private theorem blockFirst (w : Nat → Wire) (start count : Nat) (hc : 0 < count) :
    w start::wireBlock w (start+1) (count-1) = wireBlock w start count := by
  have h := wireBlock_append w start 1 (count-1)
  have one : wireBlock w start 1 = [w start] := by simp [wireBlock,List.range']
  rw [one] at h
  simpa only [show 1+(count-1) = count by omega,List.singleton_append] using h

theorem compactSkywalkTick_a (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkTickLayout w i).a = wireBlock w i (compactSkywalkTickPreWidth i) := by
  have hb := compactSkywalkTick_width_bounds i hi
  rw [SkywalkIntegerLayout.a,compactSkywalkTick_ah w i hi]
  exact blockFirst w i _ (by omega)

theorem compactSkywalkTick_b (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkTickLayout w i).b = wireBlock w 770 (compactSkywalkTickPreWidth i) := by
  have hb := compactSkywalkTick_width_bounds i hi
  rw [SkywalkIntegerLayout.b,compactSkywalkTick_bh w i hi]
  exact blockFirst w 770 _ (by omega)

theorem compactSkywalkTick_half (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkTickLayout w i).half = wireBlock w (i+1) (compactSkywalkTickPreWidth i) := by
  have hb := compactSkywalkTick_width_bounds i hi
  rw [SkywalkIntegerLayout.half,compactSkywalkTick_ah w i hi]
  change wireBlock w (i+1) (compactSkywalkTickPreWidth i-1)++
    [w (i+compactSkywalkTickPreWidth i)] = _
  have h := blockLast w (i+1) (compactSkywalkTickPreWidth i) (by omega)
  simpa only [show (i+1)+compactSkywalkTickPreWidth i-1 = i+compactSkywalkTickPreWidth i by omega] using h

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkTickValidation.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private def compactTickControls (i : Nat) : List Nat :=
  [skywalkPoolPreviousId i,1028+i,i+compactSkywalkTickPreWidth i,i,770]
private def compactTickBlocks (i : Nat) : List Nat :=
  List.range' (i+1) (compactSkywalkTickPreWidth i-1)++
    List.range' 771 (compactSkywalkTickPreWidth i-1)++
    List.range' 1540 (compactSkywalkTickPreWidth i-1)
private def compactTickIds (i : Nat) : List Nat := compactTickControls i++compactTickBlocks i

private theorem compactTickIdsND (i : Nat) (hi : i < 512) : (compactTickIds i).Nodup := by
  have hn := compactSkywalkTick_width_bounds i hi
  have a : (List.range' (i+1) (compactSkywalkTickPreWidth i-1)++
      List.range' 771 (compactSkywalkTickPreWidth i-1)).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_range',List.nodup_range',?_⟩
    apply List.disjoint_left.mpr
    intro j hj hk
    simp only [List.mem_range'_1] at hj hk
    omega
  have b : (compactTickBlocks i).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨a,List.nodup_range',?_⟩
    apply List.disjoint_left.mpr
    intro j hj hk
    simp only [List.mem_append,List.mem_range'_1] at hj hk
    omega
  have c : (compactTickControls i).Nodup := by
    by_cases hz : i = 0
    · subst i
      norm_num [compactTickControls,skywalkPoolPreviousId,compactSkywalkTickPreWidth,
        narrowSkywalkRouteWidth]
    · simp [compactTickControls,skywalkPoolPreviousId,hz]
      omega
  apply List.nodup_append'.mpr
  refine ⟨c,b,?_⟩
  apply List.disjoint_left.mpr
  intro j hj hk
  simp only [compactTickControls,List.mem_cons,List.not_mem_nil,or_false] at hj
  simp only [compactTickBlocks,List.mem_append,List.mem_range'_1] at hk
  by_cases hz : i = 0
  · simp only [skywalkPoolPreviousId,if_pos hz] at hj
    omega
  · simp only [skywalkPoolPreviousId,if_neg hz] at hj
    omega

private theorem compactTickIdsBound (i j : Nat) (hi : i < 512)
    (hj : j ∈ compactTickIds i) : j < 1798 := by
  have hn := compactSkywalkTick_width_bounds i hi
  simp only [compactTickIds,compactTickControls,compactTickBlocks,List.mem_append,
    List.mem_cons,List.not_mem_nil,List.mem_range'_1,or_false] at hj
  by_cases hz : i = 0
  · simp only [skywalkPoolPreviousId,if_pos hz] at hj
    omega
  · simp only [skywalkPoolPreviousId,if_neg hz] at hj
    omega

private theorem compactTickWires (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkTickLayout w i).wires = (compactTickIds i).map w := by
  change w (skywalkPoolPreviousId i)::w (1028+i)::w (i+compactSkywalkTickPreWidth i)::
    w i::w 770::((compactSkywalkTickLayout w i).ah++(compactSkywalkTickLayout w i).bh++
      wireBlock w 1540 (compactSkywalkTickPreWidth i-1)) = _
  rw [compactSkywalkTick_ah w i hi,compactSkywalkTick_bh w i hi]
  simp [compactTickIds,compactTickControls,compactTickBlocks,wireBlock,List.map_append]

/-- The actual variable-width local tick has no aliases under pool injectivity. -/
theorem compactSkywalkTick_valid (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) : (compactSkywalkTickLayout w i).Valid := by
  constructor
  · simp [compactSkywalkTickLayout,wireBlock]
  · rw [compactSkywalkTick_ah w i hi]
    simp [compactSkywalkTickLayout,wireBlock]
  · rw [compactTickWires w i hi]
    apply List.Nodup.map_on
    · intro a ha b hb he
      exact skywalkPool_index_inj w hn a b (compactTickIdsBound i a hi ha)
        (compactTickIdsBound i b hi hb) he
    · exact compactTickIdsND i hi

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkTickProgram.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

def compactSkywalkTickARelease (w : Nat → Wire) (i : Nat) : CompactSkywalkSignReleaseLayout :=
  compactSkywalkSignWord (compactSkywalkTickLayout w i).half (compactSkywalkTickPostWidth i)
def compactSkywalkTickBRelease (w : Nat → Wire) (i : Nat) : CompactSkywalkSignReleaseLayout :=
  compactSkywalkSignWord (compactSkywalkTickLayout w i).b (compactSkywalkTickPostWidth i)
def compactSkywalkTickCleanup (w : Nat → Wire) (i : Nat) : Program :=
  compactSkywalkSignRelease (compactSkywalkTickARelease w i)++
    compactSkywalkSignRelease (compactSkywalkTickBRelease w i)

/-- Actual compact route/record on local prefixes, followed only by CX release
of the post-boundary sign tails. No full258 reconstruction is emitted. -/
def compactSkywalkTick (w : Nat → Wire) (i : Nat) : Program :=
  narrowSkywalkTick (compactSkywalkTickLayout w i) (compactSkywalkTickPostWidth i)++
    compactSkywalkTickCleanup w i

attribute [local irreducible] narrowSkywalkTick compactSkywalkSignRelease

private theorem recordWordsND (L : SkywalkIntegerLayout) (hv : L.Valid) :
    L.half.Nodup ∧ L.b.Nodup ∧ L.half.Disjoint L.b := by
  have h := (List.nodup_cons.mp (L.record_nodup hv)).2
  exact List.nodup_append'.mp (List.nodup_append'.mp h).1

theorem compactSkywalkTick_release_valid (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) :
    (compactSkywalkTickARelease w i).Valid ∧ (compactSkywalkTickBRelease w i).Valid := by
  have h := compactSkywalkTick_width_bounds i hi
  have nd := recordWordsND _ (compactSkywalkTick_valid w i hi hn)
  refine ⟨compactSkywalkSignWord_valid _ _ (by omega) ?_ nd.1,
    compactSkywalkSignWord_valid _ _ (by omega) ?_ nd.2.1⟩
  · rw [compactSkywalkTick_half w i hi,wireBlock_length]
    exact h.2.2.1
  · rw [compactSkywalkTick_b w i hi,wireBlock_length]
    exact h.2.2.1

theorem compactSkywalkTick_words_disjoint (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) :
    (compactSkywalkTickLayout w i).half.Disjoint (compactSkywalkTickLayout w i).b :=
  (recordWordsND _ (compactSkywalkTick_valid w i hi hn)).2.2

theorem compactSkywalkTick_cleanup_counts (w : Nat → Wire) (i : Nat) :
    toffoliCount (compactSkywalkTickCleanup w i) = 0 ∧
    measurementCount (compactSkywalkTickCleanup w i) = 0 := by
  have a := compactSkywalkSignRelease_counts (compactSkywalkTickARelease w i)
  have b := compactSkywalkSignRelease_counts (compactSkywalkTickBRelease w i)
  rw [compactSkywalkTickCleanup,toffoliCount_append,measurementCount_append,a.1,a.2.1,b.1,b.2.1]
  exact ⟨rfl,rfl⟩

theorem compactSkywalkTick_cleanup_support (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    wires (compactSkywalkTickCleanup w i) ⊆ (compactSkywalkTickLayout w i).wires.toFinset := by
  have h := compactSkywalkTick_width_bounds i hi
  have a := (compactSkywalkSignWord_support (compactSkywalkTickLayout w i).half
    (compactSkywalkTickPostWidth i) (by omega) (by
      rw [compactSkywalkTick_half w i hi,wireBlock_length]; exact h.2.2.1)).1
  have b := (compactSkywalkSignWord_support (compactSkywalkTickLayout w i).b
    (compactSkywalkTickPostWidth i) (by omega) (by
      rw [compactSkywalkTick_b w i hi,wireBlock_length]; exact h.2.2.1)).1
  intro q hq
  simp only [compactSkywalkTickCleanup,wires_append,Finset.mem_union] at hq
  rcases hq with hq|hq
  · have ha := List.mem_toFinset.mp (a hq)
    simp only [SkywalkIntegerLayout.half,SkywalkIntegerLayout.wires,List.mem_toFinset,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha ⊢
    tauto
  · have hb := List.mem_toFinset.mp (b hq)
    simp only [SkywalkIntegerLayout.b,SkywalkIntegerLayout.wires,List.mem_toFinset,
      List.mem_append,List.mem_cons] at hb ⊢
    tauto

theorem compactSkywalkTick_support (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) :
    wires (compactSkywalkTick w i) ⊆ (compactSkywalkTickLayout w i).wires.toFinset := by
  have h := compactSkywalkTick_width_bounds i hi
  have n := (narrowSkywalkTick_wires_subset _ (compactSkywalkTick_valid w i hi hn)
    (compactSkywalkTickPostWidth i) (by omega) (by
      rw [compactSkywalkTick_half w i hi,wireBlock_length]; exact h.2.2.1)).1
  have c := compactSkywalkTick_cleanup_support w i hi
  rw [compactSkywalkTick,wires_append,Finset.union_subset_iff]
  exact ⟨n,c⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkTickProof.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private theorem record_fit (H A B : Int) (ha0 : -H ≤ A) (ha1 : A < H)
    (hb0 : -H ≤ B) (hb1 : B < H) :
    -H ≤ signedRecordValue A B ∧ signedRecordValue A B < H := by
  by_cases ha : A < 0 <;> by_cases hb : B < 0 <;>
    simp [signedRecordValue,signedRecordControl,signedIntegerValue,SkywalkRails.neg,ha,hb] <;> omega

/-- Cancellation keeps both post-tick rails inside the strict record interval. -/
theorem compactSkywalkTick_step_fit (A B : Int) (G : Bool) (H : Int)
    (hp : (A+B)%2 = 1)
    (ha0 : -H ≤ (SkywalkRails.route A B).1/2) (ha1 : (SkywalkRails.route A B).1/2 < H)
    (hb0 : -H ≤ (SkywalkRails.route A B).2) (hb1 : (SkywalkRails.route A B).2 < H) :
    -H ≤ (SkywalkRails.step ⟨A,B,G⟩).h ∧ (SkywalkRails.step ⟨A,B,G⟩).h < H ∧
    -H ≤ (SkywalkRails.step ⟨A,B,G⟩).k ∧ (SkywalkRails.step ⟨A,B,G⟩).k < H := by
  have he := SkywalkRails.route_even A B hp
  have hs : SkywalkRails.sameSign ((SkywalkRails.route A B).1/2) (SkywalkRails.route A B).2 =
      SkywalkRails.sameSign (SkywalkRails.route A B).1 (SkywalkRails.route A B).2 := by
    unfold SkywalkRails.sameSign
    rw [SkywalkRails.neg_half _ he]
  have hk := record_fit H ((SkywalkRails.route A B).1/2) (SkywalkRails.route A B).2 ha0 ha1 hb0 hb1
  rw [signedRecordValue_rails,hs] at hk
  exact ⟨ha0,ha1,hk.1,hk.2⟩

/-- The native tick already uses only the actual local prefixes. Every input
fit obligation is the same universally proved post-route envelope. -/
theorem compactSkywalkTick_native_spec (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (A B : Int) (G : Bool) (hp : (A+B)%2 = 1)
    (ha0 : -((2^(compactSkywalkTickPostWidth i-1):Nat):Int) ≤ (SkywalkRails.route A B).1/2)
    (ha1 : (SkywalkRails.route A B).1/2 < ((2^(compactSkywalkTickPostWidth i-1):Nat):Int))
    (hb0 : -((2^(compactSkywalkTickPostWidth i-1):Nat):Int) ≤ (SkywalkRails.route A B).2)
    (hb1 : (SkywalkRails.route A B).2 < ((2^(compactSkywalkTickPostWidth i-1):Nat):Int)) :
    Triple (SkywalkIntegerInput (compactSkywalkTickLayout w i) A B G)
      (narrowSkywalkTick (compactSkywalkTickLayout w i) (compactSkywalkTickPostWidth i))
      (SkywalkIntegerOutput (compactSkywalkTickLayout w i) A B G) := by
  have h := compactSkywalkTick_width_bounds i hi
  exact narrowSkywalkTick_spec _ (compactSkywalkTick_valid w i hi hn) _ (by omega)
    (by rw [compactSkywalkTick_half w i hi,wireBlock_length]; exact h.2.2.1)
    A B G hp ha0 ha1 hb0 hb1

/-- The actual locally emitted native result supplies both sign-release
premises; no post-tick sign-copy oracle is assumed. -/
theorem compactSkywalkTick_native_copies (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (A B : Int) (G : Bool) (hp : (A+B)%2 = 1)
    (ha0 : -((2^(compactSkywalkTickPostWidth i-1):Nat):Int) ≤ (SkywalkRails.route A B).1/2)
    (ha1 : (SkywalkRails.route A B).1/2 < ((2^(compactSkywalkTickPostWidth i-1):Nat):Int))
    (hb0 : -((2^(compactSkywalkTickPostWidth i-1):Nat):Int) ≤ (SkywalkRails.route A B).2)
    (hb1 : (SkywalkRails.route A B).2 < ((2^(compactSkywalkTickPostWidth i-1):Nat):Int))
    (s : State) (m : List Bool)
    (hin : SkywalkIntegerInput (compactSkywalkTickLayout w i) A B G s.basis) :
    let t := run (narrowSkywalkTick (compactSkywalkTickLayout w i) (compactSkywalkTickPostWidth i)) m s
    (compactSkywalkTickARelease w i).Copies t.basis ∧
    (compactSkywalkTickBRelease w i).Copies t.basis := by
  dsimp only
  have h := compactSkywalkTick_width_bounds i hi
  have fit := compactSkywalkTick_step_fit A B G _ hp ha0 ha1 hb0 hb1
  have out := (compactSkywalkTick_native_spec w i hi hn A B G hp ha0 ha1 hb0 hb1 s m hin).2
  exact ⟨compactSkywalkSignWord_copies _ _ (by omega)
    (by rw [compactSkywalkTick_half w i hi,wireBlock_length]; exact h.2.2.1) _ _
      out.1 fit.1 fit.2.1,
    compactSkywalkSignWord_copies _ _ (by omega)
    (by rw [compactSkywalkTick_b w i hi,wireBlock_length]; exact h.2.2.1) _ _
      out.2.1 fit.2.2.1 fit.2.2.2⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkTickEntry.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private theorem block_prefix_CompactSkywalkTickEntry (w : Nat → Wire) (start len n : Nat) (hn : n ≤ len) :
    (wireBlock w start len).take n=wireBlock w start n := by
  have h := wireBlock_append w start n (len-n)
  have e : n+(len-n)=len := by omega
  rw [e] at h
  rw [←h]
  have take : (wireBlock w start n ++ wireBlock w (start+n) (len-n)).take
      (wireBlock w start n).length = wireBlock w start n := List.take_left
  simpa only [wireBlock_length] using take

private theorem entry_views (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkSignPoolA w i).retained=(compactSkywalkTickLayout w i).a ∧
    (compactSkywalkSignPoolB w i).retained=(compactSkywalkTickLayout w i).b := by
  have hw := compactSkywalkTick_width_bounds i hi
  have na : narrowSkywalkRouteWidth i ≤ (skywalkPoolA w i).length := by
    simpa only [skywalkPoolA,wireBlock_length] using hw.2.2.2.1
  have nb : narrowSkywalkRouteWidth i ≤ (skywalkPoolB w).length := by
    simpa only [skywalkPoolB,wireBlock_length] using hw.2.2.2.1
  have hpos : 0 < narrowSkywalkRouteWidth i := by
    change 0 < compactSkywalkTickPreWidth i
    omega
  have va := compactSkywalkSignWord_retained (skywalkPoolA w i) (narrowSkywalkRouteWidth i)
    hpos na
  have vb := compactSkywalkSignWord_retained (skywalkPoolB w) (narrowSkywalkRouteWidth i)
    hpos nb
  constructor
  · change (compactSkywalkSignWord (skywalkPoolA w i) (narrowSkywalkRouteWidth i)).retained=_
    rw [va,skywalkPoolA,compactSkywalkTick_a w i hi]
    exact block_prefix_CompactSkywalkTickEntry w i 258 _ hw.2.2.2.1
  · change (compactSkywalkSignWord (skywalkPoolB w) (narrowSkywalkRouteWidth i)).retained=_
    rw [vb,skywalkPoolB,compactSkywalkTick_b w i hi]
    exact block_prefix_CompactSkywalkTickEntry w 770 258 _ hw.2.2.2.1

private theorem index_away (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (i j : Nat) (hi : i < 512) (hj : j < 1798)
    (ha : j < i ∨ i+258 ≤ j) (hb : j < 770 ∨ 1028 ≤ j) :
    w j∉skywalkPoolA w i ∧ w j∉skywalkPoolB w := by
  constructor <;> intro hq
  · obtain ⟨k,hk,he⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hk
    have e := skywalkPool_index_inj w hn k j (by omega) hj he
    omega
  · obtain ⟨k,hk,he⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hk
    have e := skywalkPool_index_inj w hn k j (by omega) hj he
    omega

private theorem extension_in_release (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hsmall : compactSkywalkTickPreWidth i < 258) :
    w (i+compactSkywalkTickPreWidth i)∈(compactSkywalkSignPoolA w i).released := by
  have hw := compactSkywalkTick_width_bounds i hi
  change w (i+compactSkywalkTickPreWidth i)∈
    (wireBlock w i 258).drop (compactSkywalkTickPreWidth i)
  have h := wireBlock_append w i (compactSkywalkTickPreWidth i)
    (258-compactSkywalkTickPreWidth i)
  rw [show compactSkywalkTickPreWidth i+(258-compactSkywalkTickPreWidth i)=258 by omega] at h
  rw [←h]
  have drop : (wireBlock w i (compactSkywalkTickPreWidth i) ++
      wireBlock w (i+compactSkywalkTickPreWidth i) (258-compactSkywalkTickPreWidth i)).drop
      (wireBlock w i (compactSkywalkTickPreWidth i)).length =
      wireBlock w (i+compactSkywalkTickPreWidth i) (258-compactSkywalkTickPreWidth i) := List.drop_left
  simp only [wireBlock_length] at drop
  rw [drop]
  apply List.mem_map.mpr
  exact ⟨i+compactSkywalkTickPreWidth i,by simp only [List.mem_range'_1]; omega,rfl⟩

/-- Every zero required by the local tick comes from actual release or
the old fresh-extension/work frame. There is no new clean-work oracle. -/
theorem compactSkywalkTickEntry_from_stage (w : Nat → Wire)
    (hn : (skywalkPoolWires w).Nodup) (x p i : Nat)
    (hp0 : 0 < p) (hx0 : 0 < x) (hpo : p%2=1) (hp : p < 2^256)
    (hx : x < p) (hc : x.Coprime p) (hi : i < 512) (s : State) (m : List Bool)
    (hin : SkywalkIntegerStage w (SkywalkRails.encode false false (x:Int) (p:Int)) i s.basis) :
    let r := SkywalkTrace.next^[i] (SkywalkRails.encode false false (x:Int) (p:Int))
    let t := run (compactSkywalkSignPoolRelease w i) m s
    t.phase=s.phase ∧ SkywalkIntegerInput (compactSkywalkTickLayout w i) r.a r.b r.g t.basis := by
  dsimp only
  generalize ht : run (compactSkywalkSignPoolRelease w i) m s=t
  have copies := compactSkywalkSignPool_stage_copies w x p i hp0 hx0 hpo hp hx hc hi s.basis hin
  have release := compactSkywalkSignPool_release_correct w i hi hn s m copies.1 copies.2
  rw [ht] at release
  obtain ⟨phase,cleanA,cleanB,valA,valB,frame⟩ := release
  have views := entry_views w i hi
  rw [views.1] at valA
  rw [views.2] at valB
  have keep (j : Nat) (hj : j < 1798) (ha : j < i ∨ i+258 ≤ j)
      (hb : j < 770 ∨ 1028 ≤ j) : t.basis (w j)=s.basis (w j) := by
    have away := index_away w hn i j hi hj ha hb
    exact frame _ away.1 away.2
  have prev := keep (skywalkPoolPreviousId i) (by
    unfold skywalkPoolPreviousId; split_ifs <;> omega) (by
    unfold skywalkPoolPreviousId; split_ifs <;> omega) (by
    unfold skywalkPoolPreviousId; split_ifs <;> omega)
  have fresh := hin.2.2.2.2.1 i (Nat.le_refl i) hi
  refine ⟨phase,valA.trans hin.1,valB.trans hin.2.1,?_,?_,?_,?_⟩
  · change t.basis (w (skywalkPoolPreviousId i))=_
    exact prev.trans hin.2.2.1
  · change t.basis (w (i+compactSkywalkTickPreWidth i))=false
    have width := (compactSkywalkTick_width_bounds i hi).2.2.2.1
    by_cases hfull : compactSkywalkTickPreWidth i=258
    · rw [hfull,keep (i+258) (by omega) (by omega) (by omega)]
      exact fresh.1
    · exact cleanA _ (extension_in_release w i hi (by omega))
  · change t.basis (w (1028+i))=false
    exact (keep (1028+i) (by omega) (by omega) (by omega)).trans fresh.2
  · apply (regValue_zero _ _).mpr
    intro q hq
    change q∈wireBlock w 1540 (compactSkywalkTickPreWidth i-1) at hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    have width := (compactSkywalkTick_width_bounds i hi).2.2.2.1
    have before := (regValue_zero _ _).mp hin.2.2.2.2.2.1 (w j) (by
      apply List.mem_map.mpr
      exact ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩)
    exact (keep j (by omega) (by omega) (by omega)).trans before

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkTickOutputCleanup.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private theorem subviews (r : List Wire) (n : Nat) (hn : 0 < n) (hle : n ≤ r.length) :
    (compactSkywalkSignWord r n).retained ⊆ r ∧
    (compactSkywalkSignWord r n).released ⊆ r ∧ (compactSkywalkSignWord r n).sign ∈ r := by
  have he := compactSkywalkSignWord_expanded r n hn hle
  refine ⟨?_,?_,?_⟩
  · intro q hq
    rw [←he]
    exact List.mem_append_left _ hq
  · intro q hq
    rw [←he]
    exact List.mem_append_right _ hq
  · have hs : (compactSkywalkSignWord r n).sign ∈ (compactSkywalkSignWord r n).retained := by
      simp [CompactSkywalkSignReleaseLayout.retained]
    have hx : (compactSkywalkSignWord r n).sign ∈ (compactSkywalkSignWord r n).expanded :=
      List.mem_append_left _ hs
    simpa only [he] using hx

private theorem same_signed_CompactSkywalkTickOutputCleanup (r : List Wire) (s t : BasisState)
    (he : ∀q ∈ r,t q = s q) : signedRegValue r t = signedRegValue r s := by
  unfold signedRegValue
  rw [regValue_congr r t s he]

/-- These are actual two-bank CX instructions, with both clean tails and
retained signed values proved from the native result's sign-copy predicates. -/
theorem compactSkywalkTickOutput_cleanup_correct (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (s : State) (m : List Bool)
    (hcA : (compactSkywalkTickARelease w i).Copies s.basis)
    (hcB : (compactSkywalkTickBRelease w i).Copies s.basis) :
    (run (compactSkywalkTickCleanup w i) m s).phase = s.phase ∧
    (compactSkywalkTickARelease w i).Clean (run (compactSkywalkTickCleanup w i) m s).basis ∧
    (compactSkywalkTickBRelease w i).Clean (run (compactSkywalkTickCleanup w i) m s).basis ∧
    signedRegValue (compactSkywalkTickARelease w i).retained
      (run (compactSkywalkTickCleanup w i) m s).basis =
        signedRegValue (compactSkywalkTickLayout w i).half s.basis ∧
    signedRegValue (compactSkywalkTickBRelease w i).retained
      (run (compactSkywalkTickCleanup w i) m s).basis =
        signedRegValue (compactSkywalkTickLayout w i).b s.basis ∧
    (∀q,q ∉ (compactSkywalkTickLayout w i).half → q ∉ (compactSkywalkTickLayout w i).b →
      (run (compactSkywalkTickCleanup w i) m s).basis q = s.basis q) := by
  let L := compactSkywalkTickLayout w i
  let A := compactSkywalkTickARelease w i
  let B := compactSkywalkTickBRelease w i
  let u := run (compactSkywalkSignRelease A) m s
  let v := run (compactSkywalkSignRelease B) m u
  have hv := compactSkywalkTick_release_valid w i hi hn
  have hw := compactSkywalkTick_width_bounds i hi
  have la : compactSkywalkTickPostWidth i ≤ L.half.length := by
    rw [compactSkywalkTick_half w i hi,wireBlock_length]
    exact hw.2.2.1
  have lb : compactSkywalkTickPostWidth i ≤ L.b.length := by
    rw [compactSkywalkTick_b w i hi,wireBlock_length]
    exact hw.2.2.1
  have av := subviews L.half (compactSkywalkTickPostWidth i) (by omega) la
  have bv := subviews L.b (compactSkywalkTickPostWidth i) (by omega) lb
  have sa := (compactSkywalkSignWord_support L.half (compactSkywalkTickPostWidth i) (by omega) la).1
  have sb := (compactSkywalkSignWord_support L.b (compactSkywalkTickPostWidth i) (by omega) lb).1
  have hd := compactSkywalkTick_words_disjoint w i hi hn
  have ub : ∀q ∈ L.b,u.basis q = s.basis q := by
    intro q hq
    exact run_preserves_outside _ m s q (fun h =>
      List.disjoint_left.mp hd (List.mem_toFinset.mp (sa h)) hq)
  have va : ∀q ∈ L.half,v.basis q = u.basis q := by
    intro q hq
    exact run_preserves_outside _ m u q (fun h =>
      List.disjoint_left.mp hd hq (List.mem_toFinset.mp (sb h)))
  have uCopiesB : B.Copies u.basis := by
    intro q hq
    have keepQ : u.basis q = s.basis q := ub q (bv.2.1 hq)
    have keepS : u.basis B.sign = s.basis B.sign := ub B.sign bv.2.2
    rw [keepQ,keepS]
    exact hcB q hq
  have uCleanA := compactSkywalkSignRelease_clean A hv.1 s m hcA
  have vCleanA : A.Clean v.basis := by
    intro q hq
    exact (va q (av.2.1 hq)).trans (uCleanA q hq)
  have vCleanB := compactSkywalkSignRelease_clean B hv.2 u m uCopiesB
  have aValue := (same_signed_CompactSkywalkTickOutputCleanup A.retained u.basis v.basis
    (fun q hq => va q (av.1 hq))).trans (compactSkywalkSignRelease_signed A hv.1 s m hcA)
  have bValue := (compactSkywalkSignRelease_signed B hv.2 u m uCopiesB).trans
    (same_signed_CompactSkywalkTickOutputCleanup B.expanded s.basis u.basis (by
      intro q hq
      have he : B.expanded = L.b := compactSkywalkSignWord_expanded _ _ (by omega) lb
      rw [he] at hq
      exact ub q hq))
  have ar : A.expanded = L.half := compactSkywalkSignWord_expanded _ _ (by omega) la
  have br : B.expanded = L.b := compactSkywalkSignWord_expanded _ _ (by omega) lb
  rw [ar] at aValue
  rw [br] at bValue
  have ca := compactSkywalkSignRelease_counts A
  have actual : run (compactSkywalkTickCleanup w i) m s = v :=
    compactSkywalkSign_no_measure_append _ _ ca.2.1 s m
  rw [actual]
  have pa := (compactSkywalkSignRelease_phase_frame A hv.1 s m).1
  have pb := (compactSkywalkSignRelease_phase_frame B hv.2 u m).1
  refine ⟨pb.trans pa,vCleanA,vCleanB,aValue,bValue,?_⟩
  intro q hqa hqb
  have ua := run_preserves_outside (compactSkywalkSignRelease A) m s q
    (fun h => hqa (List.mem_toFinset.mp (sa h)))
  exact (run_preserves_outside (compactSkywalkSignRelease B) m u q
    (fun h => hqb (List.mem_toFinset.mp (sb h)))).trans ua

/-- Orientation, sign-history, previous control and every local carry are
outside the two mutable words, by the physical local-layout distinctness. -/
theorem compactSkywalkTickOutput_metadataAway (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (q : Wire)
    (hq : q ∈ [(compactSkywalkTickLayout w i).a0,(compactSkywalkTickLayout w i).history,
      (compactSkywalkTickLayout w i).previous]++(compactSkywalkTickLayout w i).carry) :
    q ∉ (compactSkywalkTickLayout w i).half ∧ q ∉ (compactSkywalkTickLayout w i).b := by
  have h := List.nodup_iff_count.mp (compactSkywalkTick_valid w i hi hn).nodup q
  have hp := List.count_pos_iff.mpr hq
  constructor <;> intro hd <;> have hv := List.count_pos_iff.mpr hd
  all_goals
    simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.half,SkywalkIntegerLayout.b,
      List.count_append,List.count_cons,List.count_nil] at h hp hv
    omega

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkTickOutputSpec.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- The post-boundary integer words are physically retained prefixes.
History is still the actual emitted orientation/sign history, not recomputed data. -/
def CompactSkywalkTickOutput (w : Nat → Wire) (i : Nat) (A B : Int) (G : Bool)
    (s : BasisState) : Prop :=
  let L := compactSkywalkTickLayout w i
  let t := SkywalkRails.step ⟨A,B,G⟩
  signedRegValue (compactSkywalkTickARelease w i).retained s = t.h ∧
  signedRegValue (compactSkywalkTickBRelease w i).retained s = t.k ∧
  s L.a0 = t.g ∧ s L.history = t.s ∧ s L.previous = G ∧ regValue L.carry s = 0 ∧
  (compactSkywalkTickARelease w i).Clean s ∧ (compactSkywalkTickBRelease w i).Clean s

/-- The cleanup suffix has zero measurements, so its stream can be chosen
independently of the native tick's consumed prefix. -/
theorem compactSkywalkTickOutput_run (w : Nat → Wire) (i : Nat) (s : State) (m : List Bool) :
    run (compactSkywalkTick w i) m s =
      run (compactSkywalkTickCleanup w i) m
        (run (narrowSkywalkTick (compactSkywalkTickLayout w i) (compactSkywalkTickPostWidth i)) m s) := by
  rw [compactSkywalkTick,run_append,run_take]
  have hz := (compactSkywalkTick_cleanup_counts w i).2
  have h1 := run_take (compactSkywalkTickCleanup w i)
    (m.drop (measurementCount
      (narrowSkywalkTick (compactSkywalkTickLayout w i) (compactSkywalkTickPostWidth i))))
    (run (narrowSkywalkTick (compactSkywalkTickLayout w i) (compactSkywalkTickPostWidth i)) m s)
  have h2 := run_take (compactSkywalkTickCleanup w i) m
    (run (narrowSkywalkTick (compactSkywalkTickLayout w i) (compactSkywalkTickPostWidth i)) m s)
  rw [hz,List.take_zero] at h1 h2
  exact h1.symm.trans h2

/-- Full actual compact-tick semantics. Copies for both cleanup banks are
proved from the native result; no sign-copy premise is added to the input. -/
theorem compactSkywalkTickOutput_spec (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (A B : Int) (G : Bool) (hp : (A+B)%2 = 1)
    (ha0 : -((2^(compactSkywalkTickPostWidth i-1):Nat):Int) ≤ (SkywalkRails.route A B).1/2)
    (ha1 : (SkywalkRails.route A B).1/2 < ((2^(compactSkywalkTickPostWidth i-1):Nat):Int))
    (hb0 : -((2^(compactSkywalkTickPostWidth i-1):Nat):Int) ≤ (SkywalkRails.route A B).2)
    (hb1 : (SkywalkRails.route A B).2 < ((2^(compactSkywalkTickPostWidth i-1):Nat):Int)) :
    Triple (SkywalkIntegerInput (compactSkywalkTickLayout w i) A B G)
      (compactSkywalkTick w i) (CompactSkywalkTickOutput w i A B G) := by
  intro s m hin
  let L := compactSkywalkTickLayout w i
  let t := run (narrowSkywalkTick L (compactSkywalkTickPostWidth i)) m s
  let u := run (compactSkywalkTickCleanup w i) m t
  have native := compactSkywalkTick_native_spec w i hi hn A B G hp ha0 ha1 hb0 hb1 s m hin
  have copies := compactSkywalkTick_native_copies w i hi hn A B G hp ha0 ha1 hb0 hb1 s m hin
  have cleanup := compactSkywalkTickOutput_cleanup_correct w i hi hn t m copies.1 copies.2
  have keep : ∀q,q ∈ [L.a0,L.history,L.previous]++L.carry → u.basis q = t.basis q := by
    intro q hq
    have away := compactSkywalkTickOutput_metadataAway w i hi hn q hq
    exact cleanup.2.2.2.2.2 q away.1 away.2
  have carry : regValue L.carry u.basis = 0 := by
    apply Eq.trans (regValue_congr L.carry u.basis t.basis ?_) native.2.2.2.2.2.2
    intro q hq
    exact keep q (by simp [hq])
  have actual : run (compactSkywalkTick w i) m s = u := compactSkywalkTickOutput_run w i s m
  rw [actual]
  refine ⟨cleanup.1.trans native.1,cleanup.2.2.2.1.trans native.2.1,
    cleanup.2.2.2.2.1.trans native.2.2.1,
    (keep L.a0 (by simp)).trans native.2.2.2.1,
    (keep L.history (by simp)).trans native.2.2.2.2.1,
    (keep L.previous (by simp)).trans native.2.2.2.2.2.1,
    carry,cleanup.2.1,cleanup.2.2.1⟩

/-- Complete outsider frame for the actual compact program, independent of
input values and measurement outcomes. -/
theorem compactSkywalkTickOutput_frame (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (s : State) (m : List Bool) (q : Wire)
    (hq : q ∉ (compactSkywalkTickLayout w i).wires) :
    (run (compactSkywalkTick w i) m s).basis q = s.basis q :=
  run_preserves_outside _ m s q (fun h =>
    hq (List.mem_toFinset.mp (compactSkywalkTick_support w i hi hn h)))

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageViews.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Mathematical full-word interpretation. This is a basis function, not an
emitted sign-expansion program or an allocated high-copy register. -/
def compactSkywalkStageVirtual (w : Nat → Wire) (i : Nat) (s : BasisState) : BasisState :=
  let A := compactSkywalkSignPoolA w i
  let B := compactSkywalkSignPoolB w i
  fun q => if q ∈ A.released then s A.sign else if q ∈ B.released then s B.sign else s q

def CompactSkywalkStage (w : Nat → Wire) (r : SkywalkRails.State) (i : Nat)
    (s : BasisState) : Prop :=
  SkywalkIntegerStage w r i (compactSkywalkStageVirtual w i s) ∧
  (compactSkywalkSignPoolA w i).Clean s ∧ (compactSkywalkSignPoolB w i).Clean s

theorem compactSkywalkStage_width (i : Nat) (hi : i ≤ 512) :
    2 ≤ narrowSkywalkRouteWidth i ∧ narrowSkywalkRouteWidth i ≤ 258 := by
  unfold narrowSkywalkRouteWidth
  omega

private theorem blockND_CompactSkywalkStageViews (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (start count : Nat) (hb : start+count ≤ 1798) : (wireBlock w start count).Nodup := by
  apply List.Nodup.map_on
  · intro i hi j hj he
    simp only [List.mem_range'_1] at hi hj
    exact skywalkPool_index_inj w hn i j (by omega) (by omega) he
  · exact List.nodup_range'

theorem compactSkywalkStage_valid (w : Nat → Wire) (i : Nat) (hi : i ≤ 512)
    (hn : (skywalkPoolWires w).Nodup) :
    (compactSkywalkSignPoolA w i).Valid ∧ (compactSkywalkSignPoolB w i).Valid := by
  have h := compactSkywalkStage_width i hi
  exact ⟨compactSkywalkSignWord_valid _ _ (by omega)
    (by simpa only [skywalkPoolA,wireBlock_length] using h.2)
    (blockND_CompactSkywalkStageViews w hn i 258 (by omega)),
    compactSkywalkSignWord_valid _ _ (by omega)
    (by simpa only [skywalkPoolB,wireBlock_length] using h.2)
    (blockND_CompactSkywalkStageViews w hn 770 258 (by decide))⟩

theorem compactSkywalkStage_expanded (w : Nat → Wire) (i : Nat) (hi : i ≤ 512) :
    (compactSkywalkSignPoolA w i).expanded = skywalkPoolA w i ∧
    (compactSkywalkSignPoolB w i).expanded = skywalkPoolB w := by
  have h := compactSkywalkStage_width i hi
  exact ⟨compactSkywalkSignWord_expanded _ _ (by omega)
    (by simpa only [skywalkPoolA,wireBlock_length] using h.2),
    compactSkywalkSignWord_expanded _ _ (by omega)
    (by simpa only [skywalkPoolB,wireBlock_length] using h.2)⟩

theorem compactSkywalkStage_words_disjoint (w : Nat → Wire) (i : Nat) (hi : i ≤ 512)
    (hn : (skywalkPoolWires w).Nodup) : (skywalkPoolA w i).Disjoint (skywalkPoolB w) := by
  apply List.disjoint_left.mpr
  intro q ha hb
  simp only [skywalkPoolA,skywalkPoolB,wireBlock,List.mem_map,List.mem_range'_1] at ha hb
  obtain ⟨a,ha,hea⟩ := ha
  obtain ⟨b,hb,heb⟩ := hb
  have he := skywalkPool_index_inj w hn a b (by omega) (by omega) (hea.trans heb.symm)
  omega

/-- Outside the two physically released banks the virtual basis is unchanged. -/
theorem compactSkywalkStage_virtual_outside (w : Nat → Wire) (i : Nat) (s : BasisState)
    (q : Wire) (ha : q ∉ (compactSkywalkSignPoolA w i).released)
    (hb : q ∉ (compactSkywalkSignPoolB w i).released) :
    compactSkywalkStageVirtual w i s q = s q := by
  simp [compactSkywalkStageVirtual,ha,hb]

theorem compactSkywalkStage_zero_tails (w : Nat → Wire) :
    (compactSkywalkSignPoolA w 0).released = [] ∧
    (compactSkywalkSignPoolB w 0).released = [] := by
  constructor
  · change (wireBlock w 0 258).drop 258 = []
    have h : (wireBlock w 0 258).drop (wireBlock w 0 258).length = [] := List.drop_length
    simpa only [wireBlock_length] using h
  · change (wireBlock w 770 258).drop 258 = []
    have h : (wireBlock w 770 258).drop (wireBlock w 770 258).length = [] := List.drop_length
    simpa only [wireBlock_length] using h

theorem compactSkywalkStage_zero_virtual (w : Nat → Wire) (s : BasisState) :
    compactSkywalkStageVirtual w 0 s = s := by
  funext q
  simp [compactSkywalkStageVirtual,(compactSkywalkStage_zero_tails w).1,
    (compactSkywalkStage_zero_tails w).2]

/-- The existing seed-stage predicate is exactly the initial compact stage. -/
theorem compactSkywalkStage_zero_iff (w : Nat → Wire) (r : SkywalkRails.State) (s : BasisState) :
    CompactSkywalkStage w r 0 s ↔ SkywalkIntegerStage w r 0 s := by
  simp [CompactSkywalkStage,compactSkywalkStage_zero_virtual,
    CompactSkywalkSignReleaseLayout.Clean,(compactSkywalkStage_zero_tails w).1,
    (compactSkywalkStage_zero_tails w).2]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageVirtual.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private theorem signed_congr (r : List Wire) (s t : BasisState)
    (he : ∀q∈r,s q=t q) : signedRegValue r s=signedRegValue r t := by
  unfold signedRegValue
  rw [regValue_congr r s t he]

private theorem parts (w : Nat → Wire) (i : Nat) (hi : i ≤ 512) :
    (compactSkywalkSignPoolA w i).released ⊆ skywalkPoolA w i ∧
    (compactSkywalkSignPoolB w i).released ⊆ skywalkPoolB w ∧
    (compactSkywalkSignPoolA w i).sign ∈ skywalkPoolA w i ∧
    (compactSkywalkSignPoolB w i).sign ∈ skywalkPoolB w := by
  have he := compactSkywalkStage_expanded w i hi
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq; rw [←he.1]; exact List.mem_append_right _ hq
  · intro q hq; rw [←he.2]; exact List.mem_append_right _ hq
  · have hs : (compactSkywalkSignPoolA w i).sign ∈ (compactSkywalkSignPoolA w i).expanded :=
      List.mem_append_left _ (by simp [CompactSkywalkSignReleaseLayout.retained])
    simpa only [he.1] using hs
  · have hs : (compactSkywalkSignPoolB w i).sign ∈ (compactSkywalkSignPoolB w i).expanded :=
      List.mem_append_left _ (by simp [CompactSkywalkSignReleaseLayout.retained])
    simpa only [he.2] using hs

theorem compactSkywalkStage_virtual_signs (w : Nat → Wire) (i : Nat) (hi : i ≤ 512)
    (hn : (skywalkPoolWires w).Nodup) (s : BasisState) :
    compactSkywalkStageVirtual w i s (compactSkywalkSignPoolA w i).sign =
      s (compactSkywalkSignPoolA w i).sign ∧
    compactSkywalkStageVirtual w i s (compactSkywalkSignPoolB w i).sign =
      s (compactSkywalkSignPoolB w i).sign := by
  have hv := compactSkywalkStage_valid w i hi hn
  have hd := compactSkywalkStage_words_disjoint w i hi hn
  have hp := parts w i hi
  constructor
  · apply compactSkywalkStage_virtual_outside
    · exact (compactSkywalkSignPoolA w i).signAway hv.1
    · intro hq
      exact List.disjoint_left.mp hd hp.2.2.1 (hp.2.1 hq)
  · apply compactSkywalkStage_virtual_outside
    · intro hq
      exact List.disjoint_left.mp hd (hp.1 hq) hp.2.2.2
    · exact (compactSkywalkSignPoolB w i).signAway hv.2

theorem compactSkywalkStage_virtual_copies (w : Nat → Wire) (i : Nat) (hi : i ≤ 512)
    (hn : (skywalkPoolWires w).Nodup) (s : BasisState) :
    (compactSkywalkSignPoolA w i).Copies (compactSkywalkStageVirtual w i s) ∧
    (compactSkywalkSignPoolB w i).Copies (compactSkywalkStageVirtual w i s) := by
  have hs := compactSkywalkStage_virtual_signs w i hi hn s
  have hd := compactSkywalkStage_words_disjoint w i hi hn
  have hp := parts w i hi
  constructor
  · intro q hq
    rw [hs.1]
    simp [compactSkywalkStageVirtual,hq]
  · intro q hq
    have ha : q ∉ (compactSkywalkSignPoolA w i).released := by
      intro hm
      exact List.disjoint_left.mp hd (hp.1 hm) (hp.2.1 hq)
    rw [hs.2]
    simp [compactSkywalkStageVirtual,ha,hq]

/-- Virtual full reads are exactly the current physical retained signed reads. -/
theorem compactSkywalkStage_virtual_values (w : Nat → Wire) (i : Nat) (hi : i ≤ 512)
    (hn : (skywalkPoolWires w).Nodup) (s : BasisState) :
    signedRegValue (skywalkPoolA w i) (compactSkywalkStageVirtual w i s) =
      signedRegValue (compactSkywalkSignPoolA w i).retained s ∧
    signedRegValue (skywalkPoolB w) (compactSkywalkStageVirtual w i s) =
      signedRegValue (compactSkywalkSignPoolB w i).retained s := by
  have hv := compactSkywalkStage_valid w i hi hn
  have he := compactSkywalkStage_expanded w i hi
  have hd := compactSkywalkStage_words_disjoint w i hi hn
  have hp := parts w i hi
  constructor
  · rw [←he.1]
    apply Eq.trans (signed_congr _ _ _ ?_)
      (compactSkywalkSignRelease_virtual_signed _ hv.1 s)
    intro q hq
    have hb : q ∉ (compactSkywalkSignPoolB w i).released := by
      intro hm
      rw [he.1] at hq
      exact List.disjoint_left.mp hd hq (hp.2.1 hm)
    simp [compactSkywalkStageVirtual,CompactSkywalkSignReleaseLayout.reconstructed,hb]
  · rw [←he.2]
    apply Eq.trans (signed_congr _ _ _ ?_)
      (compactSkywalkSignRelease_virtual_signed _ hv.2 s)
    intro q hq
    have ha : q ∉ (compactSkywalkSignPoolA w i).released := by
      intro hm
      rw [he.2] at hq
      exact List.disjoint_left.mp hd (hp.1 hm) hq
    simp [compactSkywalkStageVirtual,CompactSkywalkSignReleaseLayout.reconstructed,ha]

/-- Mathematical reconstruction followed by ghost release is exactly the
physical state. This equivalence emits no expansion in the compact circuit. -/
theorem compactSkywalkStage_release_virtual (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (s : State) (m : List Bool)
    (hcA : (compactSkywalkSignPoolA w i).Clean s.basis)
    (hcB : (compactSkywalkSignPoolB w i).Clean s.basis) :
    run (compactSkywalkSignPoolRelease w i) m
      ⟨s.phase,compactSkywalkStageVirtual w i s.basis⟩ = s := by
  let v : State := ⟨s.phase,compactSkywalkStageVirtual w i s.basis⟩
  let A := compactSkywalkSignPoolA w i
  let B := compactSkywalkSignPoolB w i
  let u := run (compactSkywalkSignRelease A) m v
  let t := run (compactSkywalkSignRelease B) m u
  have hv := compactSkywalkSignPool_valid w i hi hn
  have copies := compactSkywalkStage_virtual_copies w i (by omega) hn s.basis
  have h := compactSkywalkSignPool_release_correct w i hi hn v m copies.1 copies.2
  have ca := compactSkywalkSignRelease_counts A
  have actual : run (compactSkywalkSignPoolRelease w i) m v = t :=
    compactSkywalkSign_no_measure_append _ _ ca.2.1 v m
  rw [actual] at h
  change run (compactSkywalkSignPoolRelease w i) m v = s
  rw [actual]
  apply congrArg₂ State.mk
  · exact h.1
  · funext q
    by_cases ha : q ∈ A.released
    · exact (h.2.1 q ha).trans (hcA q ha).symm
    by_cases hb : q ∈ B.released
    · exact (h.2.2.1 q hb).trans (hcB q hb).symm
    have a := (compactSkywalkSignRelease_phase_frame A hv.1 v m).2.1 q ha
    have b := (compactSkywalkSignRelease_phase_frame B hv.2 u m).2.1 q hb
    exact (b.trans a).trans (compactSkywalkStage_virtual_outside w i s.basis q ha hb)

/-- Every local tick input is obtained from the compact-stage predicate by
verified ghost release. No extra clean extension or work oracle is introduced. -/
theorem compactSkywalkStage_local_input (w : Nat → Wire)
    (hn : (skywalkPoolWires w).Nodup) (x p i : Nat)
    (hp0 : 0 < p) (hx0 : 0 < x) (hpo : p%2 = 1) (hp : p < 2^256)
    (hx : x < p) (hc : x.Coprime p) (hi : i < 512) (s : State)
    (hin : CompactSkywalkStage w (SkywalkRails.encode false false (x:Int) (p:Int)) i s.basis) :
    let r := SkywalkTrace.next^[i] (SkywalkRails.encode false false (x:Int) (p:Int))
    SkywalkIntegerInput (compactSkywalkTickLayout w i) r.a r.b r.g s.basis := by
  have entry := compactSkywalkTickEntry_from_stage w hn x p i hp0 hx0 hpo hp hx hc hi
    ⟨s.phase,compactSkywalkStageVirtual w i s.basis⟩ [] hin.1
  have eq := compactSkywalkStage_release_virtual w i hi hn s [] hin.2.1 hin.2.2
  rw [eq] at entry
  exact entry.2

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageFrame.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private theorem block_away (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (start len j : Nat) (hb : start+len ≤ 1798) (hj : j < 1798)
    (ha : j < start ∨ start+len ≤ j) : w j ∉ wireBlock w start len := by
  intro hm
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hm
  simp only [List.mem_range'_1] at hk
  have e := skywalkPool_index_inj w hn k j (by omega) hj he
  omega

/-- Raw tape, future extension sites and the complete carry bank are not
changed by mathematical sign reconstruction. -/
theorem compactSkywalkStage_virtual_index (w : Nat → Wire) (i : Nat) (hi : i ≤ 512)
    (hn : (skywalkPoolWires w).Nodup) (s : BasisState) (j : Nat) (hj : j < 1798)
    (ha : j < i ∨ i+258 ≤ j) (hb : j < 770 ∨ 1028 ≤ j) :
    compactSkywalkStageVirtual w i s (w j) = s (w j) := by
  have ea := compactSkywalkStage_expanded w i hi
  apply compactSkywalkStage_virtual_outside
  · intro hm
    have hw : w j ∈ skywalkPoolA w i := by rw [←ea.1]; exact List.mem_append_right _ hm
    exact block_away w hn i 258 j (by omega) hj ha hw
  · intro hm
    have hw : w j ∈ skywalkPoolB w := by rw [←ea.2]; exact List.mem_append_right _ hm
    exact block_away w hn 770 258 j (by decide) hj hb hw

/-- An index interval exclusion checks the actual local native/cleanup support. -/
theorem compactSkywalkStage_tick_away (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (j : Nat) (hj : j < 1798)
    (hp : j ≠ skywalkPoolPreviousId i) (hh : j ≠ 1028+i)
    (he : j ≠ i+compactSkywalkTickPreWidth i) (hi0 : j ≠ i) (hb0 : j ≠ 770)
    (ha : j < i+1 ∨ i+compactSkywalkTickPreWidth i ≤ j)
    (hb : j < 771 ∨ 770+compactSkywalkTickPreWidth i ≤ j)
    (hc : j < 1540 ∨ 1540+(compactSkywalkTickPreWidth i-1) ≤ j) :
    w j ∉ (compactSkywalkTickLayout w i).wires := by
  have width := compactSkywalkTick_width_bounds i hi
  have distinct (k : Nat) (hk : k < 1798) (hne : j ≠ k) : w j ≠ w k := by
    intro e
    exact hne (skywalkPool_index_inj w hn j k hj hk e)
  have pa := distinct _ (by unfold skywalkPoolPreviousId; split_ifs <;> omega) hp
  have ph := distinct _ (by omega) hh
  have pe := distinct _ (by omega) he
  have pi := distinct _ (by omega) hi0
  have pb := distinct _ (by decide) hb0
  have aa := block_away w hn (i+1) (compactSkywalkTickPreWidth i-1) j (by omega) hj (by omega)
  have ab := block_away w hn 771 (compactSkywalkTickPreWidth i-1) j (by omega) hj (by omega)
  have ac := block_away w hn 1540 (compactSkywalkTickPreWidth i-1) j (by omega) hj hc
  simp only [SkywalkIntegerLayout.wires,compactSkywalkTick_ah w i hi,
    compactSkywalkTick_bh w i hi,List.mem_cons,List.mem_append]
  simp only [compactSkywalkTickLayout]
  tauto

theorem compactSkywalkStage_tick_keep (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (j : Nat) (hj : j < 1798)
    (hp : j ≠ skywalkPoolPreviousId i) (hh : j ≠ 1028+i)
    (he : j ≠ i+compactSkywalkTickPreWidth i) (hi0 : j ≠ i) (hb0 : j ≠ 770)
    (ha : j < i+1 ∨ i+compactSkywalkTickPreWidth i ≤ j)
    (hb : j < 771 ∨ 770+compactSkywalkTickPreWidth i ≤ j)
    (hc : j < 1540 ∨ 1540+(compactSkywalkTickPreWidth i-1) ≤ j)
    (s : State) (m : List Bool) :
    (run (compactSkywalkTick w i) m s).basis (w j) = s.basis (w j) :=
  compactSkywalkTickOutput_frame w i hi hn s m _
    (compactSkywalkStage_tick_away w i hi hn j hj hp hh he hi0 hb0 ha hb hc)

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageFields.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Physical form of the compact invariant. Only the current signed reads
are shortened; all stored controls and fresh/work bits remain explicit. -/
def CompactSkywalkStageFields (w : Nat → Wire) (r : SkywalkRails.State) (i : Nat)
    (s : BasisState) : Prop :=
  let ri := SkywalkTrace.next^[i] r
  signedRegValue (compactSkywalkSignPoolA w i).retained s=ri.a ∧
  signedRegValue (compactSkywalkSignPoolB w i).retained s=ri.b ∧
  s (w (skywalkPoolPreviousId i))=ri.g ∧
  (∀j,j < i → s (w j)=(SkywalkTrace.code (SkywalkTrace.next^[j] r)).1 ∧
    s (w (1028+j))=(SkywalkTrace.code (SkywalkTrace.next^[j] r)).2) ∧
  (∀j,i ≤ j → j < 512 → s (w (j+258))=false ∧ s (w (1028+j))=false) ∧
  regValue (wireBlock w 1540 257) s=0 ∧ s (w 1797)=false ∧
  (compactSkywalkSignPoolA w i).Clean s ∧ (compactSkywalkSignPoolB w i).Clean s

private theorem metadata_reads (w : Nat → Wire) (r : SkywalkRails.State) (i : Nat)
    (hi : i ≤ 512) (hn : (skywalkPoolWires w).Nodup) (s : BasisState) :
    SkywalkIntegerStage w r i (compactSkywalkStageVirtual w i s) ↔
      signedRegValue (compactSkywalkSignPoolA w i).retained s=(SkywalkTrace.next^[i] r).a ∧
      signedRegValue (compactSkywalkSignPoolB w i).retained s=(SkywalkTrace.next^[i] r).b ∧
      s (w (skywalkPoolPreviousId i))=(SkywalkTrace.next^[i] r).g ∧
      (∀j,j < i → s (w j)=(SkywalkTrace.code (SkywalkTrace.next^[j] r)).1 ∧
        s (w (1028+j))=(SkywalkTrace.code (SkywalkTrace.next^[j] r)).2) ∧
      (∀j,i ≤ j → j < 512 → s (w (j+258))=false ∧ s (w (1028+j))=false) ∧
      regValue (wireBlock w 1540 257) s=0 ∧ s (w 1797)=false := by
  have values := compactSkywalkStage_virtual_values w i hi hn s
  have keep (j : Nat) (hj : j < 1798) (ha : j < i ∨ i+258 ≤ j)
      (hb : j < 770 ∨ 1028 ≤ j) := compactSkywalkStage_virtual_index w i hi hn s j hj ha hb
  have prev := keep (skywalkPoolPreviousId i) (by
    unfold skywalkPoolPreviousId; split_ifs <;> omega) (by
    unfold skywalkPoolPreviousId; split_ifs <;> omega) (by
    unfold skywalkPoolPreviousId; split_ifs <;> omega)
  have initial := keep 1797 (by omega) (by omega) (by omega)
  have carry : regValue (wireBlock w 1540 257) (compactSkywalkStageVirtual w i s)=
      regValue (wireBlock w 1540 257) s := by
    apply regValue_congr
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    exact keep j (by omega) (by omega) (by omega)
  have oldG (j : Nat) (hj : j < i) := keep j (by omega) (by omega) (by omega)
  have oldS (j : Nat) (hj : j < i) := keep (1028+j) (by omega) (by omega) (by omega)
  have freshE (j : Nat) (hj : i ≤ j) (h512 : j < 512) :=
    keep (j+258) (by omega) (by omega) (by omega)
  have freshS (j : Nat) (hj : i ≤ j) (h512 : j < 512) :=
    keep (1028+j) (by omega) (by omega) (by omega)
  unfold SkywalkIntegerStage
  rw [values.1,values.2,prev,carry,initial]
  constructor
  · intro h
    refine ⟨h.1,h.2.1,h.2.2.1,?_,?_,h.2.2.2.2.2⟩
    · intro j hj
      have t := h.2.2.2.1 j hj
      simpa only [oldG j hj,oldS j hj] using t
    · intro j hj hk
      have t := h.2.2.2.2.1 j hj hk
      simpa only [freshE j hj hk,freshS j hj hk] using t
  · intro h
    refine ⟨h.1,h.2.1,h.2.2.1,?_,?_,h.2.2.2.2.2⟩
    · intro j hj
      rw [oldG j hj,oldS j hj]
      exact h.2.2.2.1 j hj
    · intro j hj hk
      rw [freshE j hj hk,freshS j hj hk]
      exact h.2.2.2.2.1 j hj hk

/-- Equivalence introduces no predicate about unseen high qubits. The
mathematical virtual view is exactly the physical prefix/clean-tail assertion. -/
theorem compactSkywalkStage_fields_iff (w : Nat → Wire) (r : SkywalkRails.State)
    (i : Nat) (hi : i ≤ 512) (hn : (skywalkPoolWires w).Nodup) (s : BasisState) :
    CompactSkywalkStage w r i s ↔ CompactSkywalkStageFields w r i s := by
  unfold CompactSkywalkStage CompactSkywalkStageFields
  rw [metadata_reads w r i hi hn s]
  constructor
  · rintro ⟨⟨ha,hb,hg,hpast,hfuture,hcarry,horient⟩,hcleanA,hcleanB⟩
    exact ⟨ha,hb,hg,hpast,hfuture,hcarry,horient,hcleanA,hcleanB⟩
  · rintro ⟨ha,hb,hg,hpast,hfuture,hcarry,horient,hcleanA,hcleanB⟩
    exact ⟨⟨ha,hb,hg,hpast,hfuture,hcarry,horient⟩,hcleanA,hcleanB⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageMetadata.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Past G records strictly before the predecessor site lie outside the
actual native and cleanup instruction support. -/
theorem compactSkywalkStageMetadata_pastG (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (j : Nat) (hj : j+1 < i)
    (s : State) (m : List Bool) :
    (run (compactSkywalkTick w i) m s).basis (w j) = s.basis (w j) := by
  have width := compactSkywalkTick_width_bounds i hi
  have hp : j ≠ skywalkPoolPreviousId i := by
    unfold skywalkPoolPreviousId
    split_ifs <;> omega
  exact compactSkywalkStage_tick_keep w i hi hn j (by omega) hp
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) s m

theorem compactSkywalkStageMetadata_pastS (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (j : Nat) (hj : j < i)
    (s : State) (m : List Bool) :
    (run (compactSkywalkTick w i) m s).basis (w (1028+j)) = s.basis (w (1028+j)) := by
  have width := compactSkywalkTick_width_bounds i hi
  have hp : 1028+j ≠ skywalkPoolPreviousId i := by
    unfold skywalkPoolPreviousId
    split_ifs <;> omega
  exact compactSkywalkStage_tick_keep w i hi hn (1028+j) (by omega) hp
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) s m

/-- Future extensions of the original full-width words remain untouched;
the compact physical A prefix ends no later than site 514. -/
theorem compactSkywalkStageMetadata_futureExtension (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (j : Nat) (hj0 : i+1 ≤ j) (hj : j < 512)
    (s : State) (m : List Bool) :
    (run (compactSkywalkTick w i) m s).basis (w (j+258)) = s.basis (w (j+258)) := by
  have width := compactSkywalkTick_width_bounds i hi
  have hp : j+258 ≠ skywalkPoolPreviousId i := by
    unfold skywalkPoolPreviousId
    split_ifs <;> omega
  exact compactSkywalkStage_tick_keep w i hi hn (j+258) (by omega) hp
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) s m

theorem compactSkywalkStageMetadata_futureS (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (j : Nat) (hj0 : i+1 ≤ j) (hj : j < 512)
    (s : State) (m : List Bool) :
    (run (compactSkywalkTick w i) m s).basis (w (1028+j)) = s.basis (w (1028+j)) := by
  have width := compactSkywalkTick_width_bounds i hi
  have hp : 1028+j ≠ skywalkPoolPreviousId i := by
    unfold skywalkPoolPreviousId
    split_ifs <;> omega
  exact compactSkywalkStage_tick_keep w i hi hn (1028+j) (by omega) hp
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) s m

/-- The unused suffix of the original carry bank is a frame, with no
cleanliness premise on those untouched bits. -/
theorem compactSkywalkStageMetadata_carryTail (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (j : Nat)
    (hj0 : 1540+(compactSkywalkTickPreWidth i-1) ≤ j) (hj : j < 1797)
    (s : State) (m : List Bool) :
    (run (compactSkywalkTick w i) m s).basis (w j) = s.basis (w j) := by
  have width := compactSkywalkTick_width_bounds i hi
  have hp : j ≠ skywalkPoolPreviousId i := by
    unfold skywalkPoolPreviousId
    split_ifs <;> omega
  exact compactSkywalkStage_tick_keep w i hi hn j (by omega) hp
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) s m

theorem compactSkywalkStageMetadata_orientation (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (hi0 : 0 < i) (s : State) (m : List Bool) :
    (run (compactSkywalkTick w i) m s).basis (w 1797) = s.basis (w 1797) := by
  have width := compactSkywalkTick_width_bounds i hi
  have hp : 1797 ≠ skywalkPoolPreviousId i := by
    unfold skywalkPoolPreviousId
    split_ifs <;> omega
  exact compactSkywalkStage_tick_keep w i hi hn 1797 (by decide) hp
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) s m


/-- The predecessor is preserved by the native output contract, including
the special initial orientation site. -/
theorem compactSkywalkStageMetadata_previous (w : Nat → Wire) (i : Nat)
    (A B : Int) (G : Bool) (before out : BasisState)
    (hin : SkywalkIntegerInput (compactSkywalkTickLayout w i) A B G before)
    (hout : CompactSkywalkTickOutput w i A B G out) :
    out (w (skywalkPoolPreviousId i)) = before (w (skywalkPoolPreviousId i)) :=
  hout.2.2.2.2.1.trans hin.2.2.1.symm

theorem compactSkywalkStageMetadata_previousG (w : Nat → Wire) (i : Nat) (hi0 : 0 < i)
    (A B : Int) (G : Bool) (before out : BasisState)
    (hin : SkywalkIntegerInput (compactSkywalkTickLayout w i) A B G before)
    (hout : CompactSkywalkTickOutput w i A B G out) :
    out (w (i-1)) = before (w (i-1)) := by
  have h := compactSkywalkStageMetadata_previous w i A B G before out hin hout
  simpa only [skywalkPoolPreviousId,if_neg (by omega : i ≠ 0)] using h

theorem compactSkywalkStageMetadata_orientation_zero (w : Nat → Wire)
    (A B : Int) (G : Bool) (before out : BasisState)
    (hin : SkywalkIntegerInput (compactSkywalkTickLayout w 0) A B G before)
    (hout : CompactSkywalkTickOutput w 0 A B G out) :
    out (w 1797) = before (w 1797) := by
  simpa only [skywalkPoolPreviousId,if_pos rfl] using
    (compactSkywalkStageMetadata_previous w 0 A B G before out hin hout)

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageStepGeometry.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

private theorem blockPrefix (w : Nat → Wire) (start len n : Nat) (hn : n ≤ len) :
    (wireBlock w start len).take n = wireBlock w start n := by
  have h := wireBlock_append w start n (len-n)
  rw [show n+(len-n) = len by omega] at h
  rw [←h]
  have ht : (wireBlock w start n++wireBlock w (start+n) (len-n)).take
    (wireBlock w start n).length = wireBlock w start n := List.take_left
  simpa only [wireBlock_length] using ht

private theorem blockDrop (w : Nat → Wire) (start len n : Nat) (hn : n ≤ len) :
    (wireBlock w start len).drop n = wireBlock w (start+n) (len-n) := by
  have h := wireBlock_append w start n (len-n)
  rw [show n+(len-n) = len by omega] at h
  rw [←h]
  have ht : (wireBlock w start n++wireBlock w (start+n) (len-n)).drop
    (wireBlock w start n).length = wireBlock w (start+n) (len-n) := List.drop_left
  simpa only [wireBlock_length] using ht

/-- Next retained words are precisely the physically computed output prefixes. -/
theorem compactSkywalkStageStep_retained (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkSignPoolA w (i+1)).retained = (compactSkywalkTickARelease w i).retained ∧
    (compactSkywalkSignPoolB w (i+1)).retained = (compactSkywalkTickBRelease w i).retained := by
  have h := compactSkywalkTick_width_bounds i hi
  have a := compactSkywalkStage_width (i+1) (by omega)
  have e : narrowSkywalkRouteWidth (i+1) = compactSkywalkTickPostWidth i := h.2.2.2.2.2.symm
  have pos : 0 < compactSkywalkTickPostWidth i := by omega
  have nextA := compactSkywalkSignWord_retained (skywalkPoolA w (i+1))
    (narrowSkywalkRouteWidth (i+1)) (by omega) (by simpa only [skywalkPoolA,wireBlock_length] using a.2)
  have nextB := compactSkywalkSignWord_retained (skywalkPoolB w)
    (narrowSkywalkRouteWidth (i+1)) (by omega) (by simpa only [skywalkPoolB,wireBlock_length] using a.2)
  have curA := compactSkywalkSignWord_retained (compactSkywalkTickLayout w i).half
    (compactSkywalkTickPostWidth i) pos (by
      rw [compactSkywalkTick_half w i hi,wireBlock_length]; exact h.2.2.1)
  have curB := compactSkywalkSignWord_retained (compactSkywalkTickLayout w i).b
    (compactSkywalkTickPostWidth i) pos (by
      rw [compactSkywalkTick_b w i hi,wireBlock_length]; exact h.2.2.1)
  constructor
  · change (compactSkywalkSignWord _ _).retained = (compactSkywalkSignWord _ _).retained
    rw [nextA,curA,e,compactSkywalkTick_half w i hi,skywalkPoolA]
    rw [blockPrefix w (i+1) 258 _ (by omega),blockPrefix w (i+1) _ _ h.2.2.1]
  · change (compactSkywalkSignWord _ _).retained = (compactSkywalkSignWord _ _).retained
    rw [nextB,curB,e,compactSkywalkTick_b w i hi,skywalkPoolB]
    rw [blockPrefix w 770 258 _ (by omega),blockPrefix w 770 _ _ h.2.2.1]

/-- Current cleanup tails and next full-word tails are concrete intervals. -/
theorem compactSkywalkStageStep_tail_views (w : Nat → Wire) (i : Nat) (hi : i < 512) :
    (compactSkywalkTickARelease w i).released =
      wireBlock w (i+1+compactSkywalkTickPostWidth i)
        (compactSkywalkTickPreWidth i-compactSkywalkTickPostWidth i) ∧
    (compactSkywalkTickBRelease w i).released =
      wireBlock w (770+compactSkywalkTickPostWidth i)
        (compactSkywalkTickPreWidth i-compactSkywalkTickPostWidth i) ∧
    (compactSkywalkSignPoolA w (i+1)).released =
      wireBlock w (i+1+compactSkywalkTickPostWidth i) (258-compactSkywalkTickPostWidth i) ∧
    (compactSkywalkSignPoolB w (i+1)).released =
      wireBlock w (770+compactSkywalkTickPostWidth i) (258-compactSkywalkTickPostWidth i) ∧
    (compactSkywalkSignPoolA w i).released =
      wireBlock w (i+compactSkywalkTickPreWidth i) (258-compactSkywalkTickPreWidth i) ∧
    (compactSkywalkSignPoolB w i).released =
      wireBlock w (770+compactSkywalkTickPreWidth i) (258-compactSkywalkTickPreWidth i) := by
  have h := compactSkywalkTick_width_bounds i hi
  have e : narrowSkywalkRouteWidth (i+1) = compactSkywalkTickPostWidth i := h.2.2.2.2.2.symm
  simp only [compactSkywalkTickARelease,compactSkywalkTickBRelease,compactSkywalkSignPoolA,
    compactSkywalkSignPoolB,compactSkywalkSignWord,compactSkywalkTick_half w i hi,
    compactSkywalkTick_b w i hi,skywalkPoolA,skywalkPoolB,e]
  change (wireBlock w (i+1) (compactSkywalkTickPreWidth i)).drop (compactSkywalkTickPostWidth i) = _ ∧
    (wireBlock w 770 (compactSkywalkTickPreWidth i)).drop (compactSkywalkTickPostWidth i) = _ ∧
    (wireBlock w (i+1) 258).drop (compactSkywalkTickPostWidth i) = _ ∧
    (wireBlock w 770 258).drop (compactSkywalkTickPostWidth i) = _ ∧
    (wireBlock w i 258).drop (compactSkywalkTickPreWidth i) = _ ∧
    (wireBlock w 770 258).drop (compactSkywalkTickPreWidth i) = _
  exact ⟨blockDrop _ _ _ _ h.2.2.1,blockDrop _ _ _ _ h.2.2.1,
    blockDrop _ _ _ _ (by omega),blockDrop _ _ _ _ (by omega),
    blockDrop _ _ _ _ h.2.2.2.1,blockDrop _ _ _ _ h.2.2.2.1⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageStepTails.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Both next full-word tails are clean: the native local tail is cleared by
actual CX, the previously omitted suffix is a frame, and A's new last site is fresh. -/
theorem compactSkywalkStageStep_clean_tails (w : Nat → Wire) (i : Nat) (hi : i < 512)
    (hn : (skywalkPoolWires w).Nodup) (r : SkywalkRails.State) (s : State) (m : List Bool)
    (hin : CompactSkywalkStageFields w r i s.basis) (A B : Int) (G : Bool)
    (hout : CompactSkywalkTickOutput w i A B G (run (compactSkywalkTick w i) m s).basis) :
    (compactSkywalkSignPoolA w (i+1)).Clean (run (compactSkywalkTick w i) m s).basis ∧
    (compactSkywalkSignPoolB w (i+1)).Clean (run (compactSkywalkTick w i) m s).basis := by
  rcases hin with ⟨ha,hb,hprev,hpast,hfuture,hcarry,horient,oldA,oldB⟩
  have width := compactSkywalkTick_width_bounds i hi
  have tv := compactSkywalkStageStep_tail_views w i hi
  have nowA := hout.2.2.2.2.2.2.1
  have nowB := hout.2.2.2.2.2.2.2
  have keepA (j : Nat) (hj0 : i+compactSkywalkTickPreWidth i+1 ≤ j) (hj1 : j ≤ i+258) :
      (run (compactSkywalkTick w i) m s).basis (w j) = s.basis (w j) := by
    have hp : j ≠ skywalkPoolPreviousId i := by
      unfold skywalkPoolPreviousId; split_ifs <;> omega
    exact compactSkywalkStage_tick_keep w i hi hn j (by omega) hp
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) s m
  have keepB (j : Nat) (hj0 : 770+compactSkywalkTickPreWidth i ≤ j) (hj1 : j < 1028) :
      (run (compactSkywalkTick w i) m s).basis (w j) = s.basis (w j) := by
    have hp : j ≠ skywalkPoolPreviousId i := by
      unfold skywalkPoolPreviousId; split_ifs <;> omega
    exact compactSkywalkStage_tick_keep w i hi hn j (by omega) hp
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) s m
  constructor
  · intro q hq
    rw [tv.2.2.1] at hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    by_cases current : j < i+1+compactSkywalkTickPreWidth i
    · apply nowA
      rw [tv.1]
      apply List.mem_map.mpr
      exact ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩
    · rw [keepA j (by omega) (by omega)]
      by_cases last : j = i+258
      · subst j
        exact (hfuture i (Nat.le_refl i) hi).1
      · apply oldA
        rw [tv.2.2.2.2.1]
        apply List.mem_map.mpr
        exact ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩
  · intro q hq
    rw [tv.2.2.2.1] at hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    by_cases current : j < 770+compactSkywalkTickPreWidth i
    · apply nowB
      rw [tv.2.1]
      apply List.mem_map.mpr
      exact ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩
    · rw [keepB j (by omega) (by omega)]
      apply oldB
      rw [tv.2.2.2.2.2]
      apply List.mem_map.mpr
      exact ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/CompactSkywalkStageStepProof.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Actual compact physical stage advancement. Every old tape/work/fresh
field is transported, while both next full-word tails are proved clean. -/
theorem compactSkywalkStageStep (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (x p i : Nat) (hp0 : 0 < p) (hx0 : 0 < x) (hpo : p%2 = 1)
    (hp : p < 2^256) (hx : x < p) (hc : x.Coprime p) (hi : i < 512) :
    Triple (CompactSkywalkStage w (SkywalkRails.encode false false (x:Int) (p:Int)) i)
      (compactSkywalkTick w i)
      (CompactSkywalkStage w (SkywalkRails.encode false false (x:Int) (p:Int)) (i+1)) := by
  intro s m hin
  let r := SkywalkRails.encode false false (x:Int) (p:Int)
  let ri := SkywalkTrace.next^[i] r
  let t := SkywalkRails.step ri
  let out := run (compactSkywalkTick w i) m s
  have fields := (compactSkywalkStage_fields_iff w r i (by omega) hn s.basis).mp hin
  rcases fields with ⟨readA,readB,prev,past,future,carry,orient,cleanA,cleanB⟩
  have input := compactSkywalkStage_local_input w hn x p i hp0 hx0 hpo hp hx hc hi s hin
  have fit := narrowSkywalk_iter_fit x p i hp0 hx0 hpo hp hx hc hi
  have result := compactSkywalkTickOutput_spec w i hi hn ri.a ri.b ri.g
    fit.1 fit.2.1 fit.2.2.1 fit.2.2.2.1 fit.2.2.2.2 s m input
  have ho : CompactSkywalkTickOutput w i ri.a ri.b ri.g out.basis := result.2
  have tails := compactSkywalkStageStep_clean_tails w i hi hn r s m
    ⟨readA,readB,prev,past,future,carry,orient,cleanA,cleanB⟩ ri.a ri.b ri.g ho
  have views := compactSkywalkStageStep_retained w i hi
  have hnext : SkywalkTrace.next^[i+1] r = SkywalkRails.railsOf t := by
    rw [Function.iterate_succ_apply']
    rfl
  refine ⟨result.1,(compactSkywalkStage_fields_iff w r (i+1) (by omega) hn out.basis).mpr ?_⟩
  change CompactSkywalkStageFields w r (i+1) out.basis
  unfold CompactSkywalkStageFields
  rw [hnext]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,tails.1,tails.2⟩
  · rw [views.1]
    exact ho.1
  · rw [views.2]
    exact ho.2.1
  · change out.basis (w (skywalkPoolPreviousId (i+1))) = t.g
    rw [skywalkPoolPreviousId,if_neg (by omega : i+1 ≠ 0)]
    simpa only [Nat.add_sub_cancel] using ho.2.2.1
  · intro j hj
    by_cases now : j = i
    · subst j
      exact ⟨ho.2.2.1,ho.2.2.2.1⟩
    · have old : j < i := by omega
      have history := past j old
      have keepG : out.basis (w j) = s.basis (w j) := by
        by_cases last : j+1 = i
        · have hkeep := compactSkywalkStageMetadata_previousG w i (by omega)
            ri.a ri.b ri.g s.basis out.basis input ho
          have he : i-1 = j := by omega
          simpa only [he] using hkeep
        · exact compactSkywalkStageMetadata_pastG w i hi hn j (by omega) s m
      have keepS := compactSkywalkStageMetadata_pastS w i hi hn j old s m
      exact ⟨keepG.trans history.1,keepS.trans history.2⟩
  · intro j hj hj512
    have before := future j (by omega) hj512
    exact ⟨(compactSkywalkStageMetadata_futureExtension w i hi hn j hj hj512 s m).trans before.1,
      (compactSkywalkStageMetadata_futureS w i hi hn j hj hj512 s m).trans before.2⟩
  · apply (regValue_zero _ _).mpr
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    by_cases used : j < 1540+(compactSkywalkTickPreWidth i-1)
    · have carryClean := (regValue_zero _ _).mp ho.2.2.2.2.2.1
      apply carryClean
      change w j ∈ wireBlock w 1540 (compactSkywalkTickPreWidth i-1)
      exact List.mem_map.mpr ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩
    · have keep := compactSkywalkStageMetadata_carryTail w i hi hn j (by omega) (by omega) s m
      apply keep.trans
      exact (regValue_zero _ _).mp carry (w j)
        (List.mem_map.mpr ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩)
  · by_cases zero : i = 0
    · subst i
      exact (compactSkywalkStageMetadata_orientation_zero w ri.a ri.b ri.g
        s.basis out.basis input ho).trans orient
    · exact (compactSkywalkStageMetadata_orientation w i hi hn (by omega) s m).trans orient

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/DirectSkywalkInput.lean
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace ECDSAAdd.Arithmetic.DirectSkywalk
open Secp256k1
attribute [local irreducible] skywalkSeed skywalkUnseed run

theorem arith_coprime (x : Nat) (hx0 : 0 < x) (hx : x < p) : x.Coprime p := by
  apply Nat.Coprime.symm
  apply p_prime.coprime_iff_not_dvd.mpr
  intro hd
  exact (Nat.not_le_of_lt hx) (Nat.le_of_dvd hx0 hd)

theorem arith_modulus_bound : p < 2^256 := by norm_num [p]

theorem arith_mem (w : Nat → Wire) (start len j : Nat)
    (hlo : start ≤ j) (hhi : j < start+len) : w j∈wireBlock w start len := by
  apply List.mem_map.mpr
  exact ⟨j,by simp only [List.mem_range'_1]; omega,rfl⟩

theorem arith_block_away (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (i start len : Nat) (hi : i < 2314) (hb : start+len ≤ 2314)
    (ha : i < start ∨ start+len ≤ i) : w i∉wireBlock w start len := by
  intro hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
  simp only [List.mem_range'_1] at hj
  have hh := skywalkShared_index_inj w hn j i (by omega) hi he
  omega

theorem arith_input_bit (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y : Nat) (s : BasisState) (h : SkywalkArithmeticInput w x y s)
    (i : Nat) (hi : i < 2314) (hx : i < 770 ∨ 1026 ≤ i) (hy : i < 2056 ∨ 2312 ≤ i) :
    s (w i)=false :=
  h.2.2 _ (arith_mem w 0 2314 i (by omega) hi)
    (arith_block_away w hn i 770 256 hi (by omega) hx)
    (arith_block_away w hn i 2056 256 hi (by omega) hy)

theorem arith_input_zero (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y start len : Nat) (s : BasisState) (h : SkywalkArithmeticInput w x y s)
    (hb : start+len ≤ 2314) (hx : start+len ≤ 770 ∨ 1026 ≤ start)
    (hy : start+len ≤ 2056 ∨ 2312 ≤ start) : regValue (wireBlock w start len) s=0 := by
  apply (regValue_zero _ _).mpr
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  exact arith_input_bit w hn x y s h i (by omega) (by omega) (by omega)

theorem arith_seed_outside (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (i : Nat) (hi : i < 2314) (ha : 258 ≤ i)
    (hb : i < 770 ∨ 1028 ≤ i) (hc : i < 1798 ∨ 2056 ≤ i)
    (hd : i < 1540 ∨ 1797 ≤ i) (hcin : i≠2313) :
    w i∉(skywalkSharedSeed w).usedWires := by
  have hA := arith_block_away w hn i 0 258 hi (by omega) (by omega)
  have hB := arith_block_away w hn i 770 258 hi (by omega) hb
  have hC := arith_block_away w hn i 1798 258 hi (by omega) hc
  have hD := arith_block_away w hn i 1540 257 hi (by omega) hd
  have hI : w i≠w 2313 := by
    intro he
    exact hcin (skywalkShared_index_inj w hn i 2313 hi (by omega) he)
  intro hm
  change w i∈w 2313::(wireBlock w 0 258++wireBlock w 770 258++
    wireBlock w 1798 258++wireBlock w 1540 257) at hm
  rcases List.mem_cons.mp hm with he|hr
  · exact hI he
  · simp only [List.mem_append,or_assoc] at hr
    rcases hr with he|he|he|he
    · exact hA he
    · exact hB he
    · exact hC he
    · exact hD he

theorem arith_seed_input (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y : Nat) (s : BasisState) (h : SkywalkArithmeticInput w x y s) :
    SkywalkSeedValues (skywalkSharedSeed w) 0 x 0 s := by
  have hpad := arith_input_zero w hn x y 1026 2 s h (by omega) (by omega) (by omega)
  have hp := wireBlock_append w 770 256 2
  have hb : regValue (wireBlock w 770 258) s=x := by
    rw [←hp,regValue_append]
    change regValue (skywalkArithmeticDivisor w) s+2^256*regValue (wireBlock w 1026 2) s=x
    rw [h.1,hpad]
    omega
  refine ⟨arith_input_zero w hn x y 0 258 s h (by omega) (by omega) (by omega),hb,
    arith_input_zero w hn x y 1798 258 s h (by omega) (by omega) (by omega),
    arith_input_zero w hn x y 1540 257 s h (by omega) (by omega) (by omega),
    arith_input_bit w hn x y s h 2313 (by omega) (by omega) (by omega),
    arith_input_bit w hn x y s h 1797 (by omega) (by omega) (by omega)⟩

set_option exponentiation.threshold 258 in
theorem arith_seed_stage0 (w : Nat → Wire) (hn : (skywalkSharedWires w).Nodup)
    (x y : Nat) (hx : x < p) (s : State) (m : List Bool)
    (h : SkywalkArithmeticInput w x y s.basis) :
    SkywalkIntegerStage w (SkywalkRails.encode false false (x : Int) (p : Int)) 0
      (run (skywalkSeed (skywalkSharedSeed w) p) m s).basis := by
  generalize hs : run (skywalkSeed (skywalkSharedSeed w) p) m s=t
  have hp : p < 2^256 := by norm_num [p]
  have hw := skywalkShared_seed_widths w
  have htFull := skywalkSeed_spec _ 258 p x hw (skywalkShared_seed_nodup w hn)
    (by omega) hp (hx.trans hp) s m (arith_seed_input w hn x y s.basis h)
  rw [hs] at htFull
  have ht := htFull.2
  have hsum : p+x < 2^257 := by
    have hxp0 := hx.trans hp
    change _ < 2^(256+1)
    rw [pow_succ]
    omega
  have hxp : x < 2^257 := by
    have hxp0 := hx.trans hp
    change _ < 2^(256+1)
    rw [pow_succ]
    omega
  have ha : signedRegValue (skywalkPoolA w 0) t.basis=(x:Int)+(p:Int) := by
    change signedDecode 258 (regValue (skywalkSharedSeed w).a t.basis)=_
    rw [ht.a]
    simp only [signedDecode,if_pos hsum]
    omega
  have hb : signedRegValue (skywalkPoolB w) t.basis=(x:Int) := by
    change signedDecode 258 (regValue (skywalkSharedSeed w).b t.basis)=_
    rw [ht.b]
    simp only [signedDecode,if_pos hxp]
  unfold SkywalkIntegerStage
  rw [Function.iterate_zero_apply]
  change signedRegValue (skywalkPoolA w 0) t.basis=(x:Int)+(p:Int) ∧
    signedRegValue (skywalkPoolB w) t.basis=(x:Int) ∧ t.basis (w 1797)=false ∧ _
  refine ⟨ha,hb,ht.orientation,?_,?_,ht.carry,ht.orientation⟩
  · intro j hj; omega
  · intro j hj hjmax
    have keep (i : Nat) (hi : i=j+258 ∨ i=1028+j) :
        t.basis (w i)=false := by
      have hout := arith_seed_outside w hn i (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have hk := (skywalkSeed_frame _ 258 p hw s m _ hout).1
      rw [hs] at hk
      exact hk.trans (arith_input_bit w hn x y s.basis h i (by omega) (by omega) (by omega))
    exact ⟨keep _ (Or.inl rfl),keep _ (Or.inr rfl)⟩

attribute [local irreducible] SkywalkTrace.next Nat.iterate

end ECDSAAdd.Arithmetic.DirectSkywalk
end

-- source: ECDSAAdd/Arithmetic/LiteralSkywalkSeedSharedBridgeSupport.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Canonical shared seed values transfer without materializing any constant.
The initial orientation supplies clean Cin and the first history site supplies One. -/
theorem literalSkywalkSeedSharedBridge_values (w : Nat → Wire) (A B C : Nat)
    (s : BasisState) (hin : SkywalkSeedValues (skywalkSharedSeed w) A B C s)
    (hOne : s (w 1028)=false) :
    LiteralSkywalkSeedValues (literalSkywalkPoolSeed w) A B s :=
  ⟨hin.a,hin.b,hin.carry,hin.orientation,hOne,hin.orientation⟩

/-- Register-value restoration plus the checked executable frame gives a
complete outsider-of-A frame, including the old constant bank and Cin. -/
private theorem old_values_outsideA (L : SkywalkSeedLayout) (A A' B C : Nat)
    (s t : BasisState) (hin : SkywalkSeedValues L A B C s)
    (hout : SkywalkSeedValues L A' B C t)
    (hf : ∀q,q∉L.usedWires → t q=s q) : ∀q,q∉L.a → t q=s q := by
  intro q hqa
  by_cases he : q=L.cin
  · subst q
    exact hout.cin.trans hin.cin.symm
  by_cases hqb : q∈L.b
  · exact (regValue_eq_iff _ _ _).mp (hout.b.trans hin.b.symm) q hqb
  by_cases hqc : q∈L.constant
  · exact (regValue_eq_iff _ _ _).mp (hout.constant.trans hin.constant.symm) q hqc
  by_cases hqd : q∈L.carry
  · exact (regValue_eq_iff _ _ _).mp (hout.carry.trans hin.carry.symm) q hqd
  apply hf q
  simp only [SkywalkSeedLayout.usedWires,List.mem_cons,List.mem_append]
  tauto

/-- Actual old seed instructions preserve all sites outside A on canonical inputs. -/
theorem literalSkywalkSeedSharedBridge_oldSeed_outsideA (w : Nat → Wire) (p x : Nat)
    (hn : (skywalkSharedWires w).Nodup) (hp : p<2^256) (hx : x<2^256)
    (s : State) (m : List Bool) (hin : SkywalkSeedValues (skywalkSharedSeed w) 0 x 0 s.basis) :
    ∀q,q∉(skywalkSharedSeed w).a →
      (run (skywalkSeed (skywalkSharedSeed w) p) m s).basis q=s.basis q := by
  have hw := skywalkShared_seed_widths w
  have hl := skywalkShared_seed_nodup w hn
  have h := (skywalkSeed_spec (skywalkSharedSeed w) 258 p x hw hl
    (by decide) hp hx s m hin).2
  exact old_values_outsideA _ 0 (p+x) x 0 _ _ hin h
    (fun q hq => (skywalkSeed_frame (skywalkSharedSeed w) 258 p hw s m q hq).1)


/-- Equality of the mutable word and the full outsider frame determines State. -/
private theorem same_word_state (a : List Wire) (s t u : State) (V : Nat)
    (htp : t.phase=s.phase) (hup : u.phase=s.phase)
    (htv : regValue a t.basis=V) (huv : regValue a u.basis=V)
    (htf : ∀q,q∉a → t.basis q=s.basis q)
    (huf : ∀q,q∉a → u.basis q=s.basis q) : t=u := by
  apply congrArg₂ State.mk
  · exact htp.trans hup.symm
  · funext q
    by_cases hq : q∈a
    · exact (regValue_eq_iff _ _ _).mp (htv.trans huv.symm) q hq
    · exact (htf q hq).trans (huf q hq).symm

/-- A reusable exact State comparison for the actual seed emissions. -/
theorem literalSkywalkSeedSharedBridge_state_eq (a : List Wire) (s t u : State) (V : Nat)
    (htp : t.phase=s.phase) (hup : u.phase=s.phase)
    (htv : regValue a t.basis=V) (huv : regValue a u.basis=V)
    (htf : ∀q,q∉a → t.basis q=s.basis q)
    (huf : ∀q,q∉a → u.basis q=s.basis q) : t=u :=
  same_word_state a s t u V htp hup htv huv htf huf

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/LiteralSkywalkSeedSharedBridge.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic

/-- Bank-free and original seed emissions have identical full State outputs.
Their measurement records are arbitrary and need not agree. -/
theorem literalSkywalkSeedSharedBridge_seed_eq (w : Nat → Wire) (p x : Nat)
    (hn : (skywalkSharedWires w).Nodup) (hp : p<2^256) (hx : x<2^256)
    (s : State) (mNew mOld : List Bool)
    (hin : SkywalkSeedValues (skywalkSharedSeed w) 0 x 0 s.basis)
    (hOne : s.basis (w 1028)=false) :
    run (literalSkywalkSeed (literalSkywalkPoolSeed w) p) mNew s=
      run (skywalkSeed (skywalkSharedSeed w) p) mOld s := by
  have nInput := literalSkywalkSeedSharedBridge_values w 0 x 0 s.basis hin hOne
  have nv := literalSkywalkPoolSeed_valid w (skywalkShared_integer_nodup w hn)
  have nw := literalSkywalkPoolSeed_widths w
  have ow := skywalkShared_seed_widths w
  have ov := skywalkShared_seed_nodup w hn
  have n := literalSkywalkSeed_spec (literalSkywalkPoolSeed w) 258 p x nw nv
    (by decide) hp hx s mNew nInput
  have o := skywalkSeed_spec (skywalkSharedSeed w) 258 p x ow ov
    (by decide) hp hx s mOld hin
  exact literalSkywalkSeedSharedBridge_state_eq (skywalkSharedSeed w).a s _ _ (p+x)
    n.1 o.1 n.2.a o.2.a
    (literalSkywalkSeed_preserves_outsideA (literalSkywalkPoolSeed w) 258 p x nw nv
      (by decide) hp hx s mNew nInput)
    (literalSkywalkSeedSharedBridge_oldSeed_outsideA w p x hn hp hx s mOld hin)




end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/DirectSkywalkLiteralSeedBridge.lean
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace ECDSAAdd.Arithmetic
open Secp256k1 DirectSkywalk



/-- The loaned One is already clean in the original arithmetic input. -/
theorem directSkywalkLiteralSeed_seed_eq (w : Nat → Wire)
    (hn : (skywalkSharedWires w).Nodup) (x y : Nat) (hx : x<p)
    (s : State) (m : List Bool) (hin : SkywalkArithmeticInput w x y s.basis) :
    run (literalSkywalkSeed (literalSkywalkPoolSeed w) p) m s=
      run (skywalkSeed (skywalkSharedSeed w) p) m s :=
  literalSkywalkSeedSharedBridge_seed_eq w p x hn arith_modulus_bound
    (hx.trans arith_modulus_bound) s m m (arith_seed_input w hn x y s.basis hin)
    (arith_input_bit w hn x y s.basis hin 1028 (by omega) (by omega) (by omega))


end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/TranscriptCodec3.lean
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Arithmetic.TranscriptCodec3

-- Pinned incumbent codec, including its measurement phase correction.
def pack : Program := [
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
  .X 1,
  .X 0,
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
  .CX 4 5,
  .CX 4 2,
  .CX 4 0,
  .CX 3 5,
  .CX 3 4,
  .CX 3 2,
  .CX 3 0,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CX 0 5,
  .CX 0 4,
  .CX 0 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CCX 0 1 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 0 2,
  .CX 0 4,
  .CX 0 5,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 3 0,
  .CX 3 2,
  .CX 3 4,
  .CX 3 5,
  .CX 4 0,
  .CX 4 2,
  .CX 4 5,
  .CX 4 2,
  .CX 3 4,
  .CX 3 2,
  .CX 3 0,
  .CX 2 1,
  .CX 1 4,
  .CX 1 2,
  .CX 0 3,
  .CX 0 1,
  .X 0,
  .X 1,
  .CCX 0 1 2,
  .X 1,
  .X 0,
  .CX 0 1,
  .CX 0 3,
  .CX 1 2,
  .CX 1 4,
  .CX 2 1,
  .CX 3 0,
  .CX 3 2,
  .CX 3 4,
  .CX 4 2,
  .CX 3 1,
  .CX 3 2,
  .measureX 3 [] [.CZ 1 0]
]

def unpack : Program := [
  .CX 3 2,
  .CX 3 1,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 1 3,
  .CX 1 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CCX 0 1 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 1 2,
  .CX 1 3,
  .CX 3 2,
  .CX 2 3,
  .CX 3 2,
  .CX 3 1,
  .CX 3 2,
  .CX 4 2,
  .CX 3 4,
  .CX 3 2,
  .CX 3 0,
  .CX 2 1,
  .CX 1 4,
  .CX 1 2,
  .CX 0 3,
  .CX 0 1,
  .X 0,
  .X 1,
  .CCX 0 1 2,
  .X 1,
  .X 0,
  .CX 0 1,
  .CX 0 3,
  .CX 1 2,
  .CX 1 4,
  .CX 2 1,
  .CX 3 0,
  .CX 3 2,
  .CX 3 4,
  .CX 4 2,
  .CX 4 5,
  .CX 4 2,
  .CX 4 0,
  .CX 3 5,
  .CX 3 4,
  .CX 3 2,
  .CX 3 0,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CX 0 5,
  .CX 0 4,
  .CX 0 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CCX 0 1 2,
  .CX 1 0,
  .CX 0 1,
  .CX 1 0,
  .CX 0 2,
  .CX 0 4,
  .CX 0 5,
  .CX 3 1,
  .CX 1 3,
  .CX 3 1,
  .CX 4 2,
  .CX 2 4,
  .CX 4 2,
  .CX 3 0,
  .CX 3 2,
  .CX 3 4,
  .CX 3 5,
  .CX 4 0,
  .CX 4 2,
  .CX 4 5,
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
  .X 1,
  .X 0,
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
  .CX 5 4
]

def raw (a b c d e f : Bool) : BasisState := fun q =>
  if q=0 then a else if q=1 then b else if q=2 then c else
    if q=3 then d else if q=4 then e else if q=5 then f else false

def legal (s : BasisState) : Prop :=
  (s 0 && s 1)=false ∧ (s 2 && s 3)=false ∧ (s 4 && s 5)=false

def kernel : Program := pack ++ unpack

theorem counts : toffoliCount pack=3 ∧ measurementCount pack=1 ∧
    toffoliCount unpack=4 ∧ measurementCount unpack=0 := by decide

theorem support : wires pack=Finset.range 6 ∧ wires unpack=Finset.range 6 := by decide

-- Finite kernel theorem, covering all legal words, measurement outcomes,
-- missing/default measurement records, and both incoming phases.
theorem finite_interface : ∀ (a b c d e f ph : Bool) (record : Option Bool),
    legal (raw a b c d e f) →
    (run pack record.toList ⟨ph,raw a b c d e f⟩).phase=ph ∧
    (run pack record.toList ⟨ph,raw a b c d e f⟩).basis 3=false ∧
    (run kernel record.toList ⟨ph,raw a b c d e f⟩).phase=ph ∧
    ∀ q : Fin 6, (run kernel record.toList ⟨ph,raw a b c d e f⟩).basis q=
      raw a b c d e f q := by unfold legal; decide

attribute [local irreducible] run pack unpack kernel

private theorem records (p : Program) (hm : measurementCount p=1)
    (m : List Bool) (s : State) : run p m s=run p m.head?.toList s := by
  rw [← run_take p m s,hm]
  cases m <;> rfl

theorem fixed_correct (s : State) (m : List Bool) (h : legal s.basis) :
    (run pack m s).phase=s.phase ∧ (run pack m s).basis 3=false ∧
    run kernel m s=s := by
  let t : State := ⟨s.phase,raw (s.basis 0) (s.basis 1) (s.basis 2)
    (s.basis 3) (s.basis 4) (s.basis 5)⟩
  have hb : ∀ q∈Finset.range 6,s.basis q=t.basis q := by
    intro q hq
    have hq6 := Finset.mem_range.mp hq
    interval_cases q <;> simp [t,raw]
  have ht : legal t.basis := by simpa [t,legal,raw] using h
  have finite := finite_interface (s.basis 0) (s.basis 1) (s.basis 2)
    (s.basis 3) (s.basis 4) (s.basis 5) s.phase m.head? ht
  have hs : wires kernel=Finset.range 6 := by
    simp only [kernel,wires_append,support.1,support.2,Finset.union_self]
  have hc : measurementCount kernel=1 := by
    simp only [kernel,measurementCount_append,counts.2.1,counts.2.2.2,Nat.add_zero]
  have pp := pool_run_agrees pack (Finset.range 6) (by rw [support.1]) m s t rfl hb
  have kk := pool_run_agrees kernel (Finset.range 6) (by rw [hs]) m s t rfl hb
  have pk : run pack m t=run pack m.head?.toList t := records pack counts.2.1 m t
  have rk : run kernel m t=run kernel m.head?.toList t := records kernel hc m t
  refine ⟨pp.1.trans ?_,(pp.2 3 (by decide)).trans ?_,?_⟩
  · rw [pk]; exact finite.1
  · rw [pk]; exact finite.2.1
  · have ph : (run kernel m s).phase=s.phase := by
      rw [kk.1,rk]; exact finite.2.2.1
    have bits : (run kernel m s).basis=s.basis := by
      funext q
      by_cases hq : q<6
      · have kq := kk.2 q (Finset.mem_range.mpr hq)
        rw [rk] at kq
        exact kq.trans ((finite.2.2.2 ⟨q,hq⟩).trans (hb q (Finset.mem_range.mpr hq)).symm)
      · apply run_preserves_outside
        rw [hs]; simpa using hq
    exact State.extensionality _ _ ph bits

/-- Relabeling this six-site component also preserves the caller's phase.
An injective map forbids silent aliases between raw transcript sites. -/
theorem placed_roundtrip (f : Wire → Wire) (hf : Function.Injective f)
    (s : State) (m : List Bool) (h : legal (pullState f s).basis) :
    (run (renameProgram f pack) m s).phase=s.phase ∧
    (run (renameProgram f pack) m s).basis (f 3)=false ∧
    pullState f (run (renameProgram f kernel) m s)=pullState f s := by
  have hc := fixed_correct (pullState f s) m h
  have hp := run_rename f hf pack m s
  have hk := run_rename f hf kernel m s
  refine ⟨?_,?_,hk.trans hc.2.2⟩
  · exact (congrArg State.phase hp).trans hc.1
  · exact (congrArg (fun st : State => st.basis 3) hp).trans hc.2.1

/-- Full caller state, including every unrelated register, is restored.
This is stronger than equality of only the six transcript bits. -/
theorem placed_state (f : Wire → Wire) (hf : Function.Injective f)
    (s : State) (m : List Bool) (h : legal (pullState f s).basis) :
    run (renameProgram f kernel) m s=s := by
  have hc := (placed_roundtrip f hf s m h).2.2
  apply State.extensionality
  · simpa only [pullState] using congrArg State.phase hc
  · funext q
    by_cases hq : q∈wires (renameProgram f kernel)
    · rw [renameProgram_support] at hq
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      simpa only [pullState] using congrArg (fun st : State => st.basis j) hc
    · exact run_preserves_outside _ _ _ q hq

end ECDSAAdd.Arithmetic.TranscriptCodec3
end

-- source: ECDSAAdd/Arithmetic/CompressedSkywalkLayout.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

theorem skywalkRecordedSymbol_legal (x p j : Nat) (hp0 : 0 < p) (hpo : p%2=1) :
    let c := SkywalkTrace.code (SkywalkTrace.next^[j]
      (SkywalkRails.encode false false (x:Int) (p:Int)))
    (c.1 && c.2)=false := by
  dsimp only
  let z := SkywalkNat.step^[j] (SkywalkNat.init x p)
  have hc := SkywalkTrace.iter_code_classified j false false (SkywalkNat.init x p) hp0 hpo
  dsimp only [SkywalkNat.init] at hc
  have hg : (SkywalkTrace.code (SkywalkTrace.next^[j]
      (SkywalkRails.encode false false (x:Int) (p:Int)))).1=decide (z.u%2=0) := hc.1
  rw [hg]
  by_cases he : z.u%2=0
  · have hs := hc.2.1 he
    simp only [hs,Bool.and_false]
  · simp only [he,decide_false,Bool.false_and]

end ECDSAAdd.Arithmetic
end

-- source: ECDSAAdd/Arithmetic/DisjointPrograms.lean
noncomputable section

namespace ECDSAAdd.Arithmetic

def phaseShift (d : Bool) (s : State) : State := ⟨s.phase ^^ d,s.basis⟩

private theorem xor_reorder (a b c : Bool) : ((a ^^ b) ^^ c)=((a ^^ c) ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem correct_phaseShift (cs : List Correction) (d : Bool) (s : State) :
    correct cs (phaseShift d s)=phaseShift d (correct cs s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z q =>
      simp only [correct,phaseShift]
      rw [xor_reorder]
      exact ih ⟨s.phase ^^ s.basis q,s.basis⟩
    | CZ a b =>
      simp only [correct,phaseShift]
      rw [xor_reorder]
      exact ih ⟨s.phase ^^ (s.basis a && s.basis b),s.basis⟩

theorem measure_phaseShift (q : Wire) (c0 c1 : List Correction)
    (d m : Bool) (s : State) :
    measureAndCorrect q c0 c1 m (phaseShift d s)=
      phaseShift d (measureAndCorrect q c0 c1 m s) := by
  unfold measureAndCorrect
  change correct _ ⟨(s.phase ^^ d) ^^ (m && s.basis q),writeBit s.basis q false⟩=_
  rw [xor_reorder]
  exact correct_phaseShift (if m then c1 else c0) d
    ⟨s.phase ^^ (m && s.basis q),writeBit s.basis q false⟩

theorem run_phaseShift (p : Program) (m : List Bool) (d : Bool) (s : State) :
    run p m (phaseShift d s)=phaseShift d (run p m s) := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X q =>
      simpa only [run,phaseShift] using ih m ⟨s.phase,writeBit s.basis q (!s.basis q)⟩
    | CX a q =>
      simpa only [run,phaseShift] using ih m ⟨s.phase,writeBit s.basis q (s.basis q ^^ s.basis a)⟩
    | CCX a b q =>
      simpa only [run,phaseShift] using ih m
        ⟨s.phase,writeBit s.basis q (s.basis q ^^ (s.basis a && s.basis b))⟩
    | measureX q c0 c1 =>
      simp only [run]
      rw [measure_phaseShift]
      exact ih m.tail (measureAndCorrect q c0 c1 (m.headD false) s)

/-- Basis behavior is independent of the supplied measurement outcomes.
Outcome dependence is confined to the separately tracked phase. -/
theorem run_basis_records (p : Program) (s t : State) (m n : List Bool)
    (hb : s.basis=t.basis) : (run p m s).basis=(run p n t).basis := by
  induction p generalizing s t m n with
  | nil => exact hb
  | cons i p ih =>
    cases i <;> simp only [run]
    all_goals apply ih
    all_goals first
      | simp only [hb]
      | simp only [measureAndCorrect,correct_basis,hb]

/-- Local basis agreement preserves the circuit's phase increment, even when
the surrounding caller states have different incoming phases. -/
theorem run_local_increment (p : Program) (s t : State) (m : List Bool)
    (hb : ∀ q∈wires p,s.basis q=t.basis q) :
    ((run p m s).phase ^^ s.phase)=((run p m t).phase ^^ t.phase) ∧
    ∀ q∈wires p,(run p m s).basis q=(run p m t).basis q := by
  let d := s.phase ^^ t.phase
  let u := phaseShift d t
  have ph : s.phase=u.phase := by
    change s.phase=(t.phase ^^ (s.phase ^^ t.phase))
    cases s.phase <;> cases t.phase <;> rfl
  have hbits : ∀ q∈wires p,s.basis q=u.basis q := hb
  have hr := pool_run_agrees p (wires p) (Finset.Subset.refl _) m s u ph hbits
  have hu : run p m u=phaseShift d (run p m t) := run_phaseShift p m d t
  rw [hu] at hr
  have hp : (run p m s).phase=((run p m t).phase ^^ (s.phase ^^ t.phase)) := hr.1
  refine ⟨?_,hr.2⟩
  rw [hp]
  cases s.phase <;> cases t.phase <;> cases (run p m t).phase <;> rfl

private theorem phase_commutation (a b c d e : Bool)
    (h1 : (a ^^ b)=(c ^^ d)) (h2 : (e ^^ c)=(b ^^ d)) : a=e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

/-- Disjoint gate supports commute, including their measurement corrections.
Each block retains its own independent record list. -/
theorem run_disjoint_commute (p q : Program) (hd : Disjoint (wires p) (wires q))
    (mp mq : List Bool) (s : State) :
    run p mp (run q mq s)=run q mq (run p mp s) := by
  have pRead : ∀ a∈wires p,(run q mq s).basis a=s.basis a := by
    intro a ha
    apply run_preserves_outside
    exact fun hq => Finset.disjoint_left.mp hd ha hq
  have qRead : ∀ a∈wires q,(run p mp s).basis a=s.basis a := by
    intro a ha
    apply run_preserves_outside
    exact fun hp => Finset.disjoint_left.mp hd hp ha
  have hp := run_local_increment p (run q mq s) s mp pRead
  have hq := run_local_increment q (run p mp s) s mq qRead
  apply State.extensionality
  · exact phase_commutation _ _ _ _ _ hp.1 hq.1
  · funext a
    by_cases ha : a∈wires p
    · have away : a∉wires q := fun hh => Finset.disjoint_left.mp hd ha hh
      exact (hp.2 a ha).trans (run_preserves_outside q mq (run p mp s) a away).symm
    · rw [run_preserves_outside p mp (run q mq s) a ha]
      by_cases hb : a∈wires q
      · exact (hq.2 a hb).symm
      · rw [run_preserves_outside q mq (run p mp s) a hb,
          run_preserves_outside q mq s a hb,
          run_preserves_outside p mp s a ha]

end ECDSAAdd.Arithmetic
end

