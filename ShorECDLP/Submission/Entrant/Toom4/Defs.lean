/-
Ported from public Apache-2.0 `ecdsafail-lean` (`ECDSAAdd/Submission/Entrant/MainT4.lean`,
derived from dadon `64ac5eb0`, jungjipdo `8e2ce1db`, ercumentyildirim `786ace0d`,
kaankolcu `49924f52`, and Toom-4 square proofs) into `ShorECDLP.Submission.Entrant.Toom4`
for `cryptography.consulting`.
-/
import ShorECDLP.Submission.Entrant.ECDSAAdd.Part2

set_option Elab.async false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option autoImplicit false

section
-- W4_Toom4_Square (program text: Toom-4 square core, flip0 variant dropped)
set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.W4_Toom4_Square

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic

/-! ## Section 1: Pure Functional `Pool`, Slices, and Basic Register Operations -/

abbrev Pool := List Wire

def alloc (n : Nat) (pool : Pool) : List Wire × Pool :=
  (pool.take n, pool.drop n)

def alloc1 (pool : Pool) : Wire × Pool :=
  match pool with
  | w :: rest => (w, rest)
  | [] => (0, [])

def alloc2 (pool : Pool) : Wire × Wire × Pool :=
  let (w0, p1) := alloc1 pool
  let (w1, p2) := alloc1 p1
  (w0, w1, p2)

def alloc3 (pool : Pool) : Wire × Wire × Wire × Pool :=
  let (w0, p1) := alloc1 pool
  let (w1, p2) := alloc1 p1
  let (w2, p3) := alloc1 p2
  (w0, w1, w2, p3)

def alloc5 (pool : Pool) : Wire × Wire × Wire × Wire × Wire × Pool :=
  let (w0, p1) := alloc1 pool
  let (w1, p2) := alloc1 p1
  let (w2, p3) := alloc1 p2
  let (w3, p4) := alloc1 p3
  let (w4, p5) := alloc1 p4
  (w0, w1, w2, w3, w4, p5)

def release (ws : List Wire) (pool : Pool) : Pool :=
  ws.reverse ++ pool

def release1 (w : Wire) (pool : Pool) : Pool :=
  w :: pool

def slice (ws : List Wire) (lo hi : Nat) : List Wire :=
  (ws.drop lo).take (hi - lo)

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

def grow (reg : List Wire) (d : Nat) (pool : Pool) : List Wire × Pool :=
  if d = 0 then (reg, pool)
  else
    let (ws, p') := alloc d pool
    (reg ++ ws, p')

def shrinkTop (reg : List Wire) (d : Nat) (pool : Pool) : List Wire × Pool :=
  if d = 0 then (reg, pool)
  else
    let k := reg.length - d
    (reg.take k, release (reg.drop k) pool)

def rshiftRelease (reg : List Wire) (k : Nat) (pool : Pool) : List Wire × Pool :=
  (reg.drop k, release (reg.take k) pool)

def lshiftAlloc (reg : List Wire) (k : Nat) (pool : Pool) : List Wire × Pool :=
  let (zs, p') := alloc k pool
  (zs ++ reg, p')

/-! ## Section 2: Gidney Adder/Subtractor, Variable-Bank KBC, and Out-of-Place Add / AbsDiff -/

/-- Exact Gidney in-place adder (`B := (B + A + cin) mod 2^n`, optional `cout ^= carry_out`).
    Purely structurally recursive on `B`, `O(n)` with right-nested `++`. -/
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
          let aOpt := A.head?
          let aRest := A.tail
          let fwd : Program :=
            match aOpt, cin with
            | some a, none    => [.CCX a b co]
            | some a, some ci => [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a]
            | none,   some ci => [.CCX ci b co]
            | none,   none    => []
          let bwd : Program :=
            match aOpt, cin with
            | some a, none    => [.measureX co [] [.CZ a b], .CX a b]
            | some a, some ci => [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b]
            | none,   some ci => [.measureX co [] [.CZ ci b], .CX ci b]
            | none,   none    => []
          fwd ++ addGidney aRest (b' :: bs) cs (some co) cout ++ bwd

def subGidney (A B carries : List Wire) (cin cout : Option Wire) : Program :=
  notReg B ++ addGidney A B carries cin cout ++ notReg B

def optWires : List (Option Wire) → List Wire
  | [] => []
  | none :: ws => optWires ws
  | some w :: ws => w :: optWires ws

def addGidneyOptFwd (aOpt cin : Option Wire) (b co : Wire) : Program :=
  match aOpt, cin with
  | some a, none    => [.CCX a b co]
  | some a, some ci => [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a]
  | none,   some ci => [.CCX ci b co]
  | none,   none    => []

def addGidneyOptBwd (aOpt cin : Option Wire) (b co : Wire) : Program :=
  match aOpt, cin with
  | some a, none    => [.measureX co [] [.CZ a b], .CX a b]
  | some a, some ci => [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b]
  | none,   some ci => [.measureX co [] [.CZ ci b], .CX ci b]
  | none,   none    => []

def addGidneyOpt (A : List (Option Wire)) (B carries : List Wire) (cin cout : Option Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let aOpt := (A.head?).join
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
          addGidneyOptFwd (A.head?).join cin b co ++
          addGidneyOpt A.tail (b' :: bs) cs (some co) cout ++
          addGidneyOptBwd (A.head?).join cin b co

def subGidneyOpt (A : List (Option Wire)) (B carries : List Wire) (cin cout : Option Wire) : Program :=
  notReg B ++ addGidneyOpt A B carries cin cout ++ notReg B

def v33OptWires (u2 u3 u4 u5 neg : Wire) : List (Option Wire) :=
  [some u5, none, none, none, some u4, none,
   some u3, some u3, some u3, some u3, some u2] ++ List.replicate 22 (some neg)

structure BankEntry where
  pos : Nat
  bsz : Nat
  kc  : Wire
  deriving Repr, DecidableEq

structure RevBank where
  pos    : Nat
  bsz    : Nat
  bcin   : Option Wire
  bcout  : Option Wire
  isKept : Bool

def addKBCAux : Nat → List Wire → List Wire → Nat → Option Wire → Option Wire → Pool →
    Program × List BankEntry × Pool
  | 0, _, _, _, _, _, pool => ([], [], pool)
  | fuel + 1, A, B, pos, curCin, cout, pool =>
      let n := B.length
      if pos ≥ n then ([], [], pool)
      else
        let av := pool.length
        let rem := n - pos
        if rem - 1 ≤ av then
          let (cs, p1) := alloc (rem - 1) pool
          let prg := addGidney (slice A pos n) (slice B pos n) cs curCin cout
          let p2 := release cs p1
          (prg, [], p2)
        else
          let bsz := av
          let (kc, p1) := alloc1 pool
          let (cs, p2) := alloc (bsz - 1) p1
          let prg := addGidney (slice A pos (pos + bsz)) (slice B pos (pos + bsz)) cs curCin (some kc)
          let p3 := release cs p2
          let (restP, restK, p4) := addKBCAux fuel A B (pos + bsz) (some kc) cout p3
          (prg ++ restP, ⟨pos, bsz, kc⟩ :: restK, p4)

def addKBC (A B : List Wire) (cin cout : Option Wire) (pool : Pool) :
    Program × List BankEntry × Pool :=
  addKBCAux B.length A B 0 cin cout pool

def buildRevBanks (n : Nat) (curPos : Nat) (curCin cout : Option Wire) :
    List BankEntry → List RevBank
  | [] =>
      if curPos < n then [⟨curPos, n - curPos, curCin, cout, false⟩] else []
  | e :: es =>
      ⟨curPos, e.bsz, curCin, some e.kc, true⟩ ::
        buildRevBanks n (curPos + e.bsz) (some e.kc) cout es

def addKBCRevLoop (A B : List Wire) : List RevBank → Pool → Program × Pool
  | [], pool => ([], pool)
  | bk :: bks, pool =>
      let (cs, p1) := alloc (bk.bsz - 1) pool
      let prg := subGidney (slice A bk.pos (bk.pos + bk.bsz)) (slice B bk.pos (bk.pos + bk.bsz))
        cs bk.bcin bk.bcout
      let p2 := release cs p1
      let p3 :=
        if bk.isKept then
          match bk.bcout with
          | some kc => release1 kc p2
          | none => p2
        else p2
      let (restP, p4) := addKBCRevLoop A B bks p3
      (prg ++ restP, p4)

def addKBCRev (A B : List Wire) (kept : List BankEntry) (cin cout : Option Wire) (pool : Pool) :
    Program × Pool :=
  let banks := buildRevBanks B.length 0 cin cout kept
  addKBCRevLoop A B banks.reverse pool

def subKBC (A B : List Wire) (cin cout : Option Wire) (pool : Pool) :
    Program × List BankEntry × Pool :=
  let (prg, kept, p') := addKBC A B cin cout pool
  (notReg B ++ prg ++ notReg B, kept, p')

def subKBCRev (A B : List Wire) (kept : List BankEntry) (cin cout : Option Wire) (pool : Pool) :
    Program × Pool :=
  let (prg, p') := addKBCRev A B kept cin cout pool
  (notReg B ++ prg ++ notReg B, p')

def rsubKBC (src dst : List Wire) (pool : Pool) : Program × List BankEntry × Pool :=
  let (w1, p1) := alloc1 pool
  let (prg, kept, p2) := addKBC src dst (some w1) none p1
  let p3 := release1 w1 p2
  (notReg dst ++ [.X w1] ++ prg ++ [.X w1], kept, p3)

def rsubKBCRev (src dst : List Wire) (kept : List BankEntry) (pool : Pool) : Program × Pool :=
  let (w1, p1) := alloc1 pool
  let (prg, p2) := addKBCRev src dst kept (some w1) none p1
  let p3 := release1 w1 p2
  ([.X w1] ++ prg ++ [.X w1] ++ notReg dst, p3)

/-- Out-of-place adder carry loop (`Z[1..lz-1]`). -/
def addOopCarries (A B Z : List Wire) (cin : Option Wire) : Program :=
  match Z with
  | _ :: z' :: zs =>
      let step : Program :=
        match A.head?, B.head?, cin with
        | some a, some b, none    => [.CCX a b z']
        | some a, some b, some ci => [.CX ci a, .CX ci b, .CCX a b z', .CX ci z', .CX ci a, .CX ci b]
        | some a, none,   some ci => [.CCX a ci z']
        | none,   some b, some ci => [.CCX b ci z']
        | _,      _,      _       => []
      step ++ addOopCarries A.tail B.tail (z' :: zs) (some z')
  | _ => []

def addOutOfPlace (A B Z : List Wire) : Program :=
  addOopCarries A B Z none ++ copyReg A Z ++ copyReg B Z

/-- Out-of-place addition when the first input is known to be odd.
    The first carry copies the second input bit. All later carries use the usual circuit. -/
def addOddOutOfPlace (A B Z : List Wire) : Program :=
  match A, B, Z with
  | a :: as, b :: bs, z :: t :: zs =>
      .CX b t :: (addOopCarries as bs (t :: zs) (some t) ++
        copyReg (a :: as) (z :: t :: zs) ++ copyReg (b :: bs) (z :: t :: zs))
  | _, _, _ => addOutOfPlace A B Z

theorem run_addOddOutOfPlace (one : Wire) (as B Z : List Wire)
    (m : List Bool) (s : State) (high : s.basis one = true) :
    run (addOddOutOfPlace (one :: as) B Z) m s =
      run (addOutOfPlace (one :: as) B Z) m s := by
  cases B with
  | nil => rfl
  | cons b bs =>
    cases Z with
    | nil => rfl
    | cons z zs =>
      cases zs with
      | nil => rfl
      | cons t ts =>
        change run (.CX b t :: _) m s = run (.CCX one b t :: _) m s
        simp only [run, high, Bool.true_and]
        rfl

/-- `0-T` reverse carry measurement loop for `uncomputeAddOop0T`. -/
def uncompOopCarries (A B Z : List Wire) (cin : Option Wire) : Program :=
  match Z with
  | _ :: z' :: zs =>
      let unstep : Program :=
        match A.head?, B.head?, cin with
        | some a, some b, none    => [.measureX z' [] [.CZ a b]]
        | some a, some b, some ci => [.measureX z' [] [.CZ a b, .CZ a ci, .CZ b ci]]
        | some a, none,   some ci => [.measureX z' [] [.CZ a ci]]
        | none,   some b, some ci => [.measureX z' [] [.CZ b ci]]
        | _,      _,      _       => []
      uncompOopCarries A.tail B.tail (z' :: zs) (some z') ++ unstep
  | _ => []

def uncomputeAddOop0T (A B Z : List Wire) : Program :=
  copyReg A Z ++ copyReg B Z ++ uncompOopCarries A B Z none

def addShiftedOop (A B : List Wire) (shiftB : Nat) (Z : List Wire) : Program :=
  copyReg (A.take shiftB) (Z.take shiftB) ++ addOutOfPlace (A.drop shiftB) B (Z.drop shiftB)

def uncomputeAddShiftedOop0T (A B : List Wire) (shiftB : Nat) (Z : List Wire) : Program :=
  uncomputeAddOop0T (A.drop shiftB) B (Z.drop shiftB) ++ copyReg (A.take shiftB) (Z.take shiftB)

/-- Shared borrow loop for `absDiffOop` and `oddAbsDiffHalf`. -/
def borrowChainFwd (A B D : List Wire) (sgn : Wire) (bin : Option Wire) : Program :=
  match D with
  | [] => []
  | d :: ds =>
      let bOut := match ds with | d' :: _ => d' | [] => sgn
      let aOpt := A.head?
      let bOpt := B.head?
      let pre : Program := match aOpt with | some a => [.X a] | none => []
      let body : Program :=
        match aOpt, bOpt, bin with
        | some a, some b, none    => [.CCX a b bOut]
        | some a, some b, some bi => [.CX bi a, .CX bi b, .CCX a b bOut, .CX bi bOut, .CX bi a, .CX bi b]
        | some a, none,   some bi => [.CCX a bi bOut]
        | none,   some b, none    => [.CX b bOut]
        | none,   some b, some bi => [.CX b bOut, .CX bi bOut, .CCX b bi bOut]
        | _,      _,      _       => []
      let post : Program := match aOpt with | some a => [.X a] | none => []
      pre ++ body ++ post ++ borrowChainFwd A.tail B.tail ds sgn (match ds with | d' :: _ => some d' | [] => none)

def borrowChainRev0T (A B D : List Wire) (sgn : Wire) (bin : Option Wire) : Program :=
  match D with
  | [] => []
  | _ :: ds =>
      let bOut := match ds with | d' :: _ => d' | [] => sgn
      let aOpt := A.head?
      let bOpt := B.head?
      let c1 : List Correction :=
        match aOpt, bOpt, bin with
        | some a, some b, none    => [.Z b, .CZ a b]
        | some a, some b, some bi => [.Z b, .CZ a b, .Z bi, .CZ a bi, .CZ b bi]
        | some a, none,   some bi => [.Z bi, .CZ a bi]
        | none,   some b, none    => [.Z b]
        | none,   some b, some bi => [.Z b, .Z bi, .CZ b bi]
        | _,      _,      _       => []
      borrowChainRev0T A.tail B.tail ds sgn (match ds with | d' :: _ => some d' | [] => none) ++
        [.measureX bOut [] c1]

def absDiffNegCarryFwd (D Z : List Wire) (kin : Wire) : Program :=
  match D, Z with
  | d :: ds, _ :: z' :: zs =>
      [.X d, .CCX kin d z', .X d] ++ absDiffNegCarryFwd ds (z' :: zs) z'
  | _, _ => []

def absDiffNegCarryRev0T (D Z : List Wire) (kin : Wire) : Program :=
  match D, Z with
  | d :: ds, _ :: z' :: zs =>
      absDiffNegCarryRev0T ds (z' :: zs) z' ++ [.measureX z' [] [.Z kin, .CZ kin d]]
  | _, _ => []

def absDiffXorFinal (D Z : List Wire) (sgn : Wire) (isFirst : Bool) : Program :=
  match D, Z with
  | d :: ds, z :: zs =>
      (if isFirst then [.CX d z] else [.CX d z, .CX sgn z]) ++ absDiffXorFinal ds zs sgn false
  | _, _ => []

def absDiffOop (A B Z : List Wire) (sgn : Wire) (pool : Pool) : Program × List Wire × Pool :=
  let m := max A.length B.length
  let (D, p1) := alloc m pool
  let prg :=
    borrowChainFwd A B D sgn none ++
    copyReg A D ++ copyReg B D ++
    absDiffNegCarryFwd D Z sgn ++
    absDiffXorFinal D Z sgn true
  (prg, D, p1)

def uncomputeAbsDiffOop0T (A B Z : List Wire) (sgn : Wire) (D : List Wire) (pool : Pool) :
    Program × Pool :=
  let prg :=
    absDiffXorFinal D Z sgn true ++
    absDiffNegCarryRev0T D Z sgn ++
    copyReg A D ++ copyReg B D ++
    borrowChainRev0T A B D sgn none
  (prg, release D pool)

/-- `0-T`-shift odd absolute difference `(g_m2_r, sgn_m2)` for `(|u0 - 2*u1| >> 1)` (`u0` odd). -/
def oddAbsDiffHalfMake (u0Hi u1 dst : List Wire) (sgn : Wire) : Program :=
  borrowChainFwd u0Hi u1 dst sgn none ++ copyReg u0Hi dst ++ copyReg u1 dst ++ fanOut sgn dst

def oddAbsDiffHalfClear (u0Hi u1 dst : List Wire) (sgn : Wire) : Program :=
  fanOut sgn dst ++ copyReg u0Hi dst ++ copyReg u1 dst ++ borrowChainRev0T u0Hi u1 dst sgn none

/-! ## Section 3: `1 T/bit` Exact In-Place Divisions `div3`, `div9`, `div15` (`2^k ± 1`) -/

def exactDiv2kp1BankAux (Qprev Aseg carries : List Wire) (cin cout : Option Wire) : Program :=
  match Aseg, Qprev with
  | [], _ => []
  | [a], qp :: _ =>
      let base : Program :=
        [.CX qp a] ++ (match cin with | some ci => [.CX ci a] | none => [])
      let carryOut : Program :=
        match cout, cin with
        | none,    _       => []
        | some co, none    => [.CCX a qp co]
        | some co, some ci => [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]
      base ++ carryOut
  | a :: a' :: as, qp :: qps =>
      match carries with
      | [] => []
      | co :: cs =>
          let fwd : Program :=
            [.CX qp a] ++ (match cin with | some ci => [.CX ci a] | none => []) ++
            match cin with
            | none    => [.CCX a qp co]
            | some ci => [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]
          let bwd : Program :=
            match cin with
            | none    => [.measureX co [] [.CZ a qp]]
            | some ci => [.measureX co [] [.CZ a qp, .CZ a ci, .CZ qp ci]]
          fwd ++ exactDiv2kp1BankAux qps (a' :: as) cs (some co) cout ++ bwd
  | _, [] => []

def exactDiv2kp1Bank (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire) : Program :=
  exactDiv2kp1BankAux (A.drop (lo - k)) (slice A lo hi) carries cin cout

def exactMul2kp1BankAux (Qprev Aseg carries : List Wire) (cin cout : Option Wire) : Program :=
  match Aseg, Qprev with
  | [], _ => []
  | [a], qp :: _ =>
      let fwd : Program :=
        match cout, cin with
        | none,    _       => []
        | some co, none    => [.CCX a qp co]
        | some co, some ci => [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]
      let bwd : Program :=
        [.CX qp a] ++ (match cin with | some ci => [.CX ci a] | none => [])
      fwd ++ bwd
  | a :: a' :: as, qp :: qps =>
      match carries with
      | [] => []
      | co :: cs =>
          let fwd : Program :=
            match cin with
            | none    => [.CCX a qp co]
            | some ci => [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]
          let bwd : Program :=
            (match cin with
             | none    => [.measureX co [] [.CZ a qp]]
             | some ci => [.measureX co [] [.CZ a qp, .CZ a ci, .CZ qp ci]]) ++
            [.CX qp a] ++ (match cin with | some ci => [.CX ci a] | none => [])
          fwd ++ exactMul2kp1BankAux qps (a' :: as) cs (some co) cout ++ bwd
  | _, [] => []

def exactMul2kp1Bank (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire) : Program :=
  exactMul2kp1BankAux (A.drop (lo - k)) (slice A lo hi) carries cin cout

def exactDiv2kp1KBCAux : Nat → List Wire → Nat → Nat → Option Wire → Pool →
    Program × List BankEntry × Pool
  | 0, _, _, _, _, pool => ([], [], pool)
  | fuel + 1, A, k, pos, curCin, pool =>
      let W := A.length
      if pos ≥ W then ([], [], pool)
      else
        let av := pool.length
        let rem := W - pos
        if rem - 1 ≤ av then
          let (cs, p1) := alloc (rem - 1) pool
          let prg := exactDiv2kp1Bank A k pos W cs curCin none
          (prg, [], release cs p1)
        else
          let bsz := av
          let (kc, p1) := alloc1 pool
          let (cs, p2) := alloc (bsz - 1) p1
          let prg := exactDiv2kp1Bank A k pos (pos + bsz) cs curCin (some kc)
          let p3 := release cs p2
          let (restP, restK, p4) := exactDiv2kp1KBCAux fuel A k (pos + bsz) (some kc) p3
          (prg ++ restP, ⟨pos, bsz, kc⟩ :: restK, p4)

def exactDiv2kp1KBC (A : List Wire) (k : Nat) (pool : Pool) :
    Program × List BankEntry × Pool :=
  exactDiv2kp1KBCAux A.length A k k none pool

def exactMul2kp1KBCLoop (A : List Wire) (k : Nat) : List RevBank → Pool → Program × Pool
  | [], pool => ([], pool)
  | bk :: bks, pool =>
      let (cs, p1) := alloc (bk.bsz - 1) pool
      let prg := exactMul2kp1Bank A k bk.pos (bk.pos + bk.bsz) cs bk.bcin bk.bcout
      let p2 := release cs p1
      let p3 :=
        if bk.isKept then
          match bk.bcout with
          | some kc => release1 kc p2
          | none => p2
        else p2
      let (restP, p4) := exactMul2kp1KBCLoop A k bks p3
      (prg ++ restP, p4)

def exactMul2kp1KBC (A : List Wire) (k : Nat) (kept : List BankEntry) (pool : Pool) :
    Program × Pool :=
  let banks := buildRevBanks A.length k none none kept
  exactMul2kp1KBCLoop A k banks.reverse pool

def exactDiv3KBC (A : List Wire) (pool : Pool) := exactDiv2kp1KBC A 1 pool
def exactMul3KBC (A : List Wire) (kept : List BankEntry) (pool : Pool) := exactMul2kp1KBC A 1 kept pool
def exactDiv9KBC (A : List Wire) (pool : Pool) := exactDiv2kp1KBC A 3 pool
def exactMul9KBC (A : List Wire) (kept : List BankEntry) (pool : Pool) := exactMul2kp1KBC A 3 kept pool

def carryStep2km1 (a : Wire) (qpOpt cin : Option Wire) (co : Wire) : Program :=
  match qpOpt, cin with
  | none,    none    => [.CX a co]
  | none,    some ci => [.CX a co, .CX ci co, .CCX a ci co]
  | some qp, none    => [.CX a co, .CCX a qp co]
  | some qp, some ci =>
      [.CX qp a, .CX qp ci, .CCX a ci co, .CX qp a, .CX qp ci, .CX a co, .CX ci co, .CX qp co]

def carryMeas2km1 (a : Wire) (qpOpt cin : Option Wire) (co : Wire) : Program :=
  match qpOpt, cin with
  | none,    none    => [.measureX co [] [.Z a]]
  | none,    some ci => [.measureX co [] [.Z a, .Z ci, .CZ a ci]]
  | some qp, none    => [.measureX co [] [.Z a, .CZ a qp]]
  | some qp, some ci => [.measureX co [] [.Z a, .Z ci, .CZ a ci, .CZ a qp, .CZ ci qp]]

def exactDiv2km1BankAux (Qopts : List (Option Wire)) (Aseg carries : List Wire)
    (cin cout : Option Wire) : Program :=
  match Aseg, Qopts with
  | [], _ => []
  | [a], qpOpt :: _ =>
      let upd : Program :=
        (match qpOpt with | some qp => [.CX qp a] | none => []) ++
        (match cin with | some ci => [.CX ci a] | none => [])
      let coP : Program :=
        match cout with
        | some co => carryStep2km1 a qpOpt cin co
        | none => []
      upd ++ coP
  | a :: a' :: as, qpOpt :: qps =>
      match carries with
      | [] => []
      | co :: cs =>
          let upd : Program :=
            (match qpOpt with | some qp => [.CX qp a] | none => []) ++
            (match cin with | some ci => [.CX ci a] | none => [])
          let fwd := upd ++ carryStep2km1 a qpOpt cin co
          let bwd := carryMeas2km1 a qpOpt cin co
          fwd ++ exactDiv2km1BankAux qps (a' :: as) cs (some co) cout ++ bwd
  | _, [] => []

def qopts2km1 (A : List Wire) (k lo : Nat) : List (Option Wire) :=
  if lo < k then
    List.replicate (k - lo) none ++ A.map some
  else
    (A.drop (lo - k)).map some

def exactDiv2km1Bank (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire) : Program :=
  exactDiv2km1BankAux (qopts2km1 A k lo) (slice A lo hi) carries cin cout

def exactMul2km1BankAux (Qopts : List (Option Wire)) (Aseg carries : List Wire)
    (cin cout : Option Wire) : Program :=
  match Aseg, Qopts with
  | [], _ => []
  | [a], qpOpt :: _ =>
      let fwd : Program :=
        match cout with
        | some co => carryStep2km1 a qpOpt cin co
        | none => []
      let bwd : Program :=
        (match qpOpt with | some qp => [.CX qp a] | none => []) ++
        (match cin with | some ci => [.CX ci a] | none => [])
      fwd ++ bwd
  | a :: a' :: as, qpOpt :: qps =>
      match carries with
      | [] => []
      | co :: cs =>
          let fwd := carryStep2km1 a qpOpt cin co
          let bwd :=
            carryMeas2km1 a qpOpt cin co ++
            (match qpOpt with | some qp => [.CX qp a] | none => []) ++
            (match cin with | some ci => [.CX ci a] | none => [])
          fwd ++ exactMul2km1BankAux qps (a' :: as) cs (some co) cout ++ bwd
  | _, [] => []

def exactMul2km1Bank (A : List Wire) (k lo hi : Nat) (carries : List Wire)
    (cin cout : Option Wire) : Program :=
  exactMul2km1BankAux (qopts2km1 A k lo) (slice A lo hi) carries cin cout

def exactDiv2km1KBCAux : Nat → List Wire → Nat → Nat → Option Wire → Pool →
    Program × List BankEntry × Pool
  | 0, _, _, _, _, pool => ([], [], pool)
  | fuel + 1, A, k, pos, curCin, pool =>
      let W := A.length
      if pos ≥ W then ([], [], pool)
      else
        let av := pool.length
        let rem := W - pos
        if rem - 1 ≤ av then
          let (cs, p1) := alloc (rem - 1) pool
          let prg := exactDiv2km1Bank A k pos W cs curCin none
          (prg, [], release cs p1)
        else
          let bsz := av
          let (kc, p1) := alloc1 pool
          let (cs, p2) := alloc (bsz - 1) p1
          let prg := exactDiv2km1Bank A k pos (pos + bsz) cs curCin (some kc)
          let p3 := release cs p2
          let (restP, restK, p4) := exactDiv2km1KBCAux fuel A k (pos + bsz) (some kc) p3
          (prg ++ restP, ⟨pos, bsz, kc⟩ :: restK, p4)

def exactDiv2km1KBC (A : List Wire) (k : Nat) (pool : Pool) :
    Program × List BankEntry × Pool :=
  exactDiv2km1KBCAux A.length A k 0 none pool

def exactMul2km1KBCLoop (A : List Wire) (k : Nat) : List RevBank → Pool → Program × Pool
  | [], pool => ([], pool)
  | bk :: bks, pool =>
      let (cs, p1) := alloc (bk.bsz - 1) pool
      let prg := exactMul2km1Bank A k bk.pos (bk.pos + bk.bsz) cs bk.bcin bk.bcout
      let p2 := release cs p1
      let p3 :=
        if bk.isKept then
          match bk.bcout with
          | some kc => release1 kc p2
          | none => p2
        else p2
      let (restP, p4) := exactMul2km1KBCLoop A k bks p3
      (prg ++ restP, p4)

def exactMul2km1KBC (A : List Wire) (k : Nat) (kept : List BankEntry) (pool : Pool) :
    Program × Pool :=
  let banks := buildRevBanks A.length 0 none none kept
  exactMul2km1KBCLoop A k banks.reverse pool

def exactDiv15KBC (A : List Wire) (pool : Pool) := exactDiv2km1KBC A 4 pool
def exactMul15KBC (A : List Wire) (kept : List BankEntry) (pool : Pool) := exactMul2km1KBC A 4 kept pool

/-! ## Section 4: Direct `0-liveT` Signed Triangular Square (Even & Odd-Leaf + `rawClearAt`) -/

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

def rawMakeRows : List Wire → List Wire → Pool → Program × Pool
  | [], _, pool => ([], pool)
  | [xLast], dstSlice, pool =>
      match dstSlice with
      | dTop :: _ => ([.CX xLast dTop], pool)
      | [] => ([], pool)
  | ci :: rest, dstSlice, pool =>
      let k := rest.length
      let row := dstSlice.take (k + 1)
      let rowLo := row.take k
      let rowTop := (row.drop k).headD 0
      let (cs, p1) := alloc (k - 1) pool
      let pRow :=
        xorWhenFalse ci rowLo ++
        addGidney rest rowLo cs (some ci) (some rowTop) ++
        xorWhenFalse ci row
      let p2 := release cs p1
      let (pRest, p3) := rawMakeRows rest (dstSlice.drop 2) p2
      (pRow ++ pRest, p3)

def rawMakeSquare (xs dstFrom1 : List Wire) (pool : Pool) : Program × Pool :=
  match xs with
  | c0 :: rest0 =>
      let k0 := rest0.length
      let row0 := dstFrom1.take (k0 + 1)
      let pre := row0InitLoop c0 rest0 (row0.take k0)
      let (pRow0, p1) :=
        if k0 = 1 then
          match row0 with
          | w0 :: w1 :: _ => (pre ++ [.CX w0 w1, .X w0], pool)
          | _ => (pre, pool)
        else
          let (cs, p1') := alloc (k0 - 2) pool
          let w0 := row0.headD 0
          let rowMid := (row0.drop 1).take (k0 - 1)
          let rLast := (row0.drop k0).headD 0
          let body := row0AndChain w0 rowMid rLast cs ++ [.X w0]
          (pre ++ body, release cs p1')
      let (pRest, p2) := rawMakeRows rest0 (dstFrom1.drop 2) p1
      (pRow0 ++ pRest, p2)
  | [] => ([], pool)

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

def rawClearRows : List Wire → List Wire → Pool → Program × Pool
  | [], _, pool => ([], pool)
  | [xLast], dstSlice, pool =>
      match dstSlice with
      | dTop :: _ => ([.CX xLast dTop], pool)
      | [] => ([], pool)
  | ci :: rest, dstSlice, pool =>
      let (pUpper, p1) := rawClearRows rest (dstSlice.drop 2) pool
      let k := rest.length
      let row := dstSlice.take (k + 1)
      let rowLo := row.take k
      let (cs, p2) := alloc (k - 1) p1
      let pRow :=
        xorWhenFalse ci row ++
        notReg rowLo ++
        clearRowInner rest row cs ci ++
        xorWhenFalse ci rowLo
      (pUpper ++ pRow, release cs p2)

def row0ClearMeasAcc (c0 : Wire) : List Wire → List Wire → List Wire → Program → Program
  | r :: rs, w :: ws, wNext :: wns, acc =>
      row0ClearMeasAcc c0 rs ws wns (.measureX wNext [] [.Z w, .CZ w r, .CZ w c0] :: acc)
  | _, _, _, acc => acc

def rawClearSquare (xs dstFrom1 : List Wire) (pool : Pool) : Program × Pool :=
  match xs with
  | c0 :: rest0 =>
      let (pUpper, p1) := rawClearRows rest0 (dstFrom1.drop 2) pool
      let k0 := rest0.length
      let row0 := dstFrom1.take (k0 + 1)
      let w0 := row0.headD 0
      let w1 := (row0.drop 1).headD 0
      let r0 := rest0.headD 0
      let pRow0 :=
        [.X w0] ++
        row0InitLoop c0 rest0 (row0.take k0) ++
        row0ClearMeasAcc c0 (rest0.drop 1) ((row0.drop 1).take (k0 - 1)) (row0.drop 2) [] ++
        [.CX r0 w1, .X w1, .CX c0 w1]
      (pUpper ++ pRow0, p1)
  | [] => ([], pool)

def signedDiagSub (xs dst : List Wire) (pool : Pool) : Program × Pool :=
  let n := xs.length
  let x0 := xs.headD 0
  let d0 := dst.headD 0
  let (mask, p1) := alloc (n - 1) pool
  let src := xs.drop 1 ++ mask
  let (cs, p2) := alloc (2 * n - 2) p1
  let prg :=
    [.CX x0 d0] ++
    copyReg (xs.take (n - 1)) mask ++ notReg mask ++
    subGidney src (dst.drop 1) cs (some x0) none ++
    notReg mask ++ copyReg (xs.take (n - 1)) mask
  let p3 := release cs p2
  (prg, release mask p3)

def signedDiagAdd (xs dst : List Wire) (pool : Pool) : Program × Pool :=
  let n := xs.length
  let x0 := xs.headD 0
  let d0 := dst.headD 0
  let (mask, p1) := alloc (n - 1) pool
  let src := xs.drop 1 ++ mask
  let (cs, p2) := alloc (2 * n - 2) p1
  let prg :=
    copyReg (xs.take (n - 1)) mask ++ notReg mask ++
    addGidney src (dst.drop 1) cs (some x0) none ++
    notReg mask ++ copyReg (xs.take (n - 1)) mask ++
    [.CX x0 d0]
  let p3 := release cs p2
  (prg, release mask p3)

def directSquareMake (xs dst : List Wire) (odd : Bool) (pool : Pool) : Program × Pool :=
  if !odd then
    let (p1, pool1) := rawMakeSquare xs (dst.drop 1) pool
    let (p2, pool2) := signedDiagSub xs dst pool1
    (p1 ++ p2, pool2)
  else
    let m := xs.length
    if dst.length = 2 * m + 2 then
      let (p1, pool1) := rawMakeSquare xs (dst.drop 3) pool
      let (cs, pool2) := alloc (m - 1) pool1
      let rLo := xs.take (m - 1)
      let p2 := notReg rLo ++ subGidney rLo (dst.drop (2 + m)) cs none none ++ notReg rLo ++ [.X (dst.headD 0)]
      (p1 ++ p2, release cs pool2)
    else
      let (p1, pool1) := rawMakeSquare xs dst pool
      let (cs, pool2) := alloc (m - 1) pool1
      let rLo := xs.take (m - 1)
      let p2 := notReg rLo ++ subGidney rLo (dst.drop (m - 1)) cs none none ++ notReg rLo
      (p1 ++ p2, release cs pool2)

def directSquareClear (xs dst : List Wire) (odd : Bool) (pool : Pool) : Program × Pool :=
  if !odd then
    let (p1, pool1) := signedDiagAdd xs dst pool
    let (p2, pool2) := rawClearSquare xs (dst.drop 1) pool1
    (p1 ++ p2, pool2)
  else
    let m := xs.length
    if dst.length = 2 * m + 2 then
      let (cs, pool1) := alloc (m - 1) pool
      let rLo := xs.take (m - 1)
      let p1 := [.X (dst.headD 0)] ++ notReg rLo ++ addGidney rLo (dst.drop (2 + m)) cs none none ++ notReg rLo
      let pool2 := release cs pool1
      let (p2, pool3) := rawClearSquare xs (dst.drop 3) pool2
      (p1 ++ p2, pool3)
    else
      let (cs, pool1) := alloc (m - 1) pool
      let rLo := xs.take (m - 1)
      let p1 := notReg rLo ++ addGidney rLo (dst.drop (m - 1)) cs none none ++ notReg rLo
      let pool2 := release cs pool1
      let (p2, pool3) := rawClearSquare xs dst pool2
      (p1 ++ p2, pool3)

/-! ## Section 5: `AND`-Chain, `dec1_kbank`, `add/sub_flag_const_k`, `sub_flag_c_256`, `qprogTqCtrl` -/

def cuccaroMaj (c b a : Wire) : Program :=
  [.CX a b, .CX a c, .CCX c b a]

def cuccaroMajInv (c b a : Wire) : Program :=
  [.CCX c b a, .CX a c, .CX a b]

def cuccaroGUma (G c b a : Wire) : Program :=
  [.CCX c b a, .CCX G c b, .CX a c, .CX a b]

def cuccaroAddCtrlAux (G : Wire) (A B : List Wire) (cin : Wire) (cout : Option Wire) : Program :=
  match A, B with
  | [a], [b] =>
      cuccaroMaj cin b a ++
      (match cout with | some co => [.CCX G a co] | none => []) ++
      cuccaroGUma G cin b a
  | a :: as, b :: bs =>
      cuccaroMaj cin b a ++
      cuccaroAddCtrlAux G as bs a cout ++
      cuccaroGUma G cin b a
  | _, _ => []

def cuccaroAddCtrl (G : Wire) (A B : List Wire) (cin : Wire) (cout : Option Wire) : Program :=
  cuccaroAddCtrlAux G A B cin cout

def cuccaroLtCtrlAux (G : Wire) (B A : List Wire) (cin target : Wire) : Program :=
  match B, A with
  | [b], [a] =>
      cuccaroMaj cin b a ++ [.CCX G a target] ++ cuccaroMajInv cin b a
  | b :: bs, a :: as =>
      cuccaroMaj cin b a ++ cuccaroLtCtrlAux G bs as a target ++ cuccaroMajInv cin b a
  | _, _ => []

def cuccaroLtCtrl (G : Wire) (B A : List Wire) (cin target : Wire) : Program :=
  notReg B ++ cuccaroLtCtrlAux G B A cin target ++ notReg B

def gidneyAddCtrlTop (G : Wire) (A B cs : List Wire) (cin high : Wire) : Program :=
  match A, B, cs with
  | [a], [b], co :: _ =>
      [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b,
       .CCX G co high,
       .CX a cin, .CCX G cin b, .CX a cin,
       .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]]
  | a :: a' :: as', b :: b' :: bs', co :: cs' =>
      [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
      gidneyAddCtrlTop G (a' :: as') (b' :: bs') cs' co high ++
      [.CX a cin, .CCX G cin b, .CX a cin,
       .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin, .CZ G a, .CZ G cin]]
  | _, _, _ => []

def gidneyLtCtrlTop (G : Wire) (B A cs : List Wire) (cin target : Wire) : Program :=
  match B, A, cs with
  | [b], [a], co :: _ =>
      [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b,
       .CCX G co target,
       .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]]
  | b :: b' :: bs', a :: a' :: as', co :: cs' =>
      [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
      gidneyLtCtrlTop G (b' :: bs') (a' :: as') cs' co target ++
      [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]]
  | _, _, _ => []

def cuccaroAddCtrlHybrid (G : Wire) (A B cs : List Wire) (cin high : Wire) : Program :=
  match A, B with
  | a :: as, b :: bs =>
      if (a :: as).length ≤ cs.length then
        gidneyAddCtrlTop G (a :: as) (b :: bs) cs cin high
      else
        cuccaroMaj cin b a ++ cuccaroAddCtrlHybrid G as bs cs a high ++ cuccaroGUma G cin b a
  | _, _ => []

def cuccaroLtCtrlHybridAux (G : Wire) (B A cs : List Wire) (cin target : Wire) : Program :=
  match B, A with
  | b :: bs, a :: as =>
      if (b :: bs).length ≤ cs.length then
        gidneyLtCtrlTop G (b :: bs) (a :: as) cs cin target
      else
        cuccaroMaj cin b a ++ cuccaroLtCtrlHybridAux G bs as cs a target ++ cuccaroMajInv cin b a
  | _, _ => []

def cuccaroLtCtrlHybrid (G : Wire) (B A cs : List Wire) (cin target : Wire) : Program :=
  notReg B ++ cuccaroLtCtrlHybridAux G B A cs cin target ++ notReg B

def cuccaroAddCtrlHybrid0 (G : Wire) (A B cs : List Wire) (c0 high : Wire) : Program :=
  match A, B with
  | a0 :: as, b0 :: bs =>
      [.CCX a0 b0 c0] ++ cuccaroAddCtrlHybrid G as bs cs c0 high ++
      [.measureX c0 [] [.CZ a0 b0], .CCX G a0 b0]
  | _, _ => []

def cuccaroLtCtrlHybrid0 (G : Wire) (B A cs : List Wire) (c0 target : Wire) : Program :=
  match B, A with
  | b0 :: bs, a0 :: as =>
      notReg (b0 :: bs) ++ [.CCX a0 b0 c0] ++
      cuccaroLtCtrlHybridAux G bs as cs c0 target ++
      [.measureX c0 [] [.CZ a0 b0]] ++ notReg (b0 :: bs)
  | _, _ => []

def andChainFlatAux (prev : Wire) (rest ts : List Wire) (target : Wire) : Program :=
  match rest with
  | [] => []
  | [b] => [.CCX prev b target]
  | b :: bs =>
      match ts with
      | [] => []
      | co :: ts' =>
          [.CCX prev b co] ++ andChainFlatAux co bs ts' target ++ [.measureX co [] [.CZ prev b]]

def andChainFlat (bits : List Wire) (target : Wire) (pool : Pool) : Program × Pool :=
  match bits with
  | [] => ([.X target], pool)
  | [b0] => ([.CX b0 target], pool)
  | b0 :: rest =>
      let (ts, p1) := alloc (bits.length - 2) pool
      let prg := andChainFlatAux b0 rest ts target
      (prg, release ts p1)

inductive AndChainState where
  | flat (bits : List Wire)
  | oneLvl (blocks : List (List Wire × Wire)) (newCur : List Wire)
  | clean (bits : List Wire)

def sumRangeCov (av : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRangeCov av k + (av - k + 1)

def andChain1LvlLoop : Nat → List Wire → Nat → List (List Wire × Wire) → List Wire → Pool →
    Program × List (List Wire × Wire) × List Wire × Pool
  | 0, _, _, blocks, newCur, pool => ([], blocks, newCur, pool)
  | fuel + 1, bits, pos, blocks, newCur, pool =>
      let n := bits.length
      if pos ≥ n then ([], blocks, newCur, pool)
      else
        let rem := n - pos
        let curAv := pool.length
        if newCur.length + rem - 2 ≤ curAv then
          ([], blocks, newCur ++ bits.drop pos, pool)
        else
          let bsz := min rem (curAv + 1)
          let (outW, p1) := alloc1 pool
          let blk := slice bits pos (pos + bsz)
          let (pBlk, p2) := andChainFlat blk outW p1
          let (pRest, blks', cur', p3) :=
            andChain1LvlLoop fuel bits (pos + bsz) (blocks ++ [(blk, outW)]) (newCur ++ [outW]) p2
          (pBlk ++ pRest, blks', cur', p3)

def andChainUnblocksLoop : List (List Wire × Wire) → Pool → Program × Pool
  | [], pool => ([], pool)
  | (blk, outW) :: rest, pool =>
      let (p1, pool1) := andChainFlat blk outW pool
      let pool2 := release1 outW pool1
      let (p2, pool3) := andChainUnblocksLoop rest pool2
      (p1 ++ p2, pool3)

def andChainKbankUnblocks (st : AndChainState) (pool : Pool) : Program × Pool :=
  match st with
  | .flat _ | .clean _ => ([], pool)
  | .oneLvl blocks _ => andChainUnblocksLoop blocks.reverse pool

def andChainKbankAux : Nat → List Wire → Wire → Pool → Program × AndChainState × Pool
  | 0, bits, _, pool => ([], .clean bits, pool)
  | fuel + 1, bits, target, pool =>
      let n := bits.length
      let av := pool.length
      if n - 2 ≤ av then
        let (p, p') := andChainFlat bits target pool
        (p, .flat bits, p')
      else
        let kMax := (av + 2) / 2
        let maxCov := sumRangeCov av kMax
        if kMax ≥ 1 && n ≤ maxCov + (av + 2 - 2 * kMax) then
          let (pBlks, blocks, newCur, p1) := andChain1LvlLoop n bits 0 [] [] pool
          let (pFin, p2) := andChainFlat newCur target p1
          (pBlks ++ pFin, .oneLvl blocks newCur, p2)
        else
          let mid := n / 2
          let (mb, p1) := alloc1 pool
          let (pL, stL, p2) := andChainKbankAux fuel (bits.take mid) mb p1
          let (pLU, p3) := andChainKbankUnblocks stL p2
          let (pR, stR, p4) := andChainKbankAux fuel (mb :: bits.drop mid) target p3
          let (pRU, p5) := andChainKbankUnblocks stR p4
          let (pL2, stL2, p6) := andChainKbankAux fuel (bits.take mid) mb p5
          let (pL2U, p7) := andChainKbankUnblocks stL2 p6
          (pL ++ pLU ++ pR ++ pRU ++ pL2 ++ pL2U, .clean bits, release1 mb p7)

def andChainKbank (bits : List Wire) (target : Wire) (pool : Pool) :
    Program × AndChainState × Pool :=
  andChainKbankAux (bits.length + 1) bits target pool

def andChainKbankRev (st : AndChainState) (target : Wire) (pool : Pool) : Program × Pool :=
  match st with
  | .flat bits => andChainFlat bits target pool
  | .oneLvl blocks newCur =>
      let (p1, p1Pool) := andChainFlat newCur target pool
      let (p2, p2Pool) := andChainUnblocksLoop blocks.reverse p1Pool
      (p1 ++ p2, p2Pool)
  | .clean bits =>
      let (p1, st1, p1Pool) := andChainKbank bits target pool
      let (p2, p2Pool) := andChainKbankUnblocks st1 p1Pool
      (p1 ++ p2, p2Pool)

def dec1BankFwdAux (reg cs : List Wire) (bin : Wire) (bout : Option Wire) : Program :=
  match reg with
  | [] => match bout with | some bo => [.CX bin bo] | none => []
  | [r] =>
      (match bout with | some bo => [.X r, .CCX bin r bo, .X r] | none => []) ++ [.CX bin r]
  | r :: r' :: rs =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.X r, .CCX bin r co, .X r, .CX bin r] ++
          dec1BankFwdAux (r' :: rs) cs' co bout ++
          [.measureX co [] [.CZ bin r]]

def dec1BankFwd (reg : List Wire) (bin : Wire) (bout : Option Wire) (pool : Pool) :
    Program × Pool :=
  let m := reg.length
  if m ≤ 1 then (dec1BankFwdAux reg [] bin bout, pool)
  else
    let (cs, p1) := alloc (m - 1) pool
    (dec1BankFwdAux reg cs bin bout, release cs p1)

def uncompDec1BoutAux (reg cs : List Wire) (bin bout : Wire) : Program :=
  match reg with
  | [] => [.CX bin bout]
  | [r] => [.CCX bin r bout]
  | r :: r' :: rs =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.CCX bin r co] ++ uncompDec1BoutAux (r' :: rs) cs' co bout ++ [.measureX co [] [.CZ bin r]]

def uncompDec1Bout (reg : List Wire) (bin bout : Wire) (pool : Pool) : Program × Pool :=
  let m := reg.length
  if m ≤ 1 then (uncompDec1BoutAux reg [] bin bout, pool)
  else
    let (cs, p1) := alloc (m - 1) pool
    (uncompDec1BoutAux reg cs bin bout, release cs p1)

/-- Clear a saved bank borrow when it equals the incoming borrow AND every output bit. -/
def eraseDecBorrowAux (reg cs : List Wire) (bin bout : Wire) : Program :=
  match reg with
  | [] => [.CX bin bout]
  | [r] => [.measureX bout [] [.CZ bin r]]
  | r :: r' :: rs =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.CCX bin r co] ++ eraseDecBorrowAux (r' :: rs) cs' co bout ++ [.measureX co [] [.CZ bin r]]

def eraseDecBorrow (reg : List Wire) (bin bout : Wire) (pool : Pool) : Program × Pool :=
  let m := reg.length
  if m ≤ 1 then (eraseDecBorrowAux reg [] bin bout, pool)
  else
    let (cs, p1) := alloc (m - 1) pool
    (eraseDecBorrowAux reg cs bin bout, release cs p1)

def uncompDec1BoutKbank (reg : List Wire) (bin bout : Wire) (pool : Pool) : Program × Pool :=
  let (p1, st, p1Pool) := andChainKbank (bin :: reg) bout pool
  let (p2, p2Pool) := andChainKbankUnblocks st p1Pool
  (p1 ++ p2, p2Pool)

structure Dec1Bank where
  pos : Nat
  bsz : Nat
  bin : Wire
  kb  : Wire

def dec1Kbank1LvlFwd : Nat → List Wire → Nat → Wire → Option Wire → Pool →
    Program × List Dec1Bank × Pool
  | 0, _, _, _, _, pool => ([], [], pool)
  | fuel + 1, reg, pos, curB, bout, pool =>
      let n := reg.length
      if pos ≥ n then ([], [], pool)
      else
        let av := pool.length
        let rem := n - pos
        if rem - 1 ≤ av then
          let (p, p') := dec1BankFwd (slice reg pos n) curB bout pool
          (p, [], p')
        else
          let bsz := min av (rem - av)
          let (kb, p1) := alloc1 pool
          let (p, p2) := dec1BankFwd (slice reg pos (pos + bsz)) curB (some kb) p1
          let (restP, restB, p3) := dec1Kbank1LvlFwd fuel reg (pos + bsz) kb bout p2
          (p ++ restP, ⟨pos, bsz, curB, kb⟩ :: restB, p3)

def dec1Kbank1LvlRev (reg : List Wire) : List Dec1Bank → Pool → Program × Pool
  | [], pool => ([], pool)
  | bk :: bks, pool =>
      let (p1, pool1) := eraseDecBorrow (slice reg bk.pos (bk.pos + bk.bsz)) bk.bin bk.kb pool
      let pool2 := release1 bk.kb pool1
      let (p2, pool3) := dec1Kbank1LvlRev reg bks pool2
      (p1 ++ p2, pool3)

def dec1KbankAux : Nat → List Wire → Wire → Option Wire → Pool → Program × Pool
  | 0, _, _, _, pool => ([], pool)
  | fuel + 1, reg, binW, boutW, pool =>
      let n := reg.length
      let av := pool.length
      if n - 1 ≤ av then
        dec1BankFwd reg binW boutW pool
      else
        let max1Lvl := av * (av + 1) / 2 - 1
        if n > max1Lvl then
          let av2 := av - 1
          let kMax2 := (av2 + 2) / 2
          let maxAnd2 := sumRangeCov av2 kMax2 + (av2 + 2 - 2 * kMax2) - 1
          let maxDec2 := av2 * (av2 + 1) / 2 - 1
          let mid :=
            if n ≤ maxAnd2 + maxDec2 then max 1 (n - maxDec2)
            else min (max 2 maxAnd2) (n / 2)
          let (mb, p1) := alloc1 pool
          let (pA, p2) := dec1KbankAux fuel (reg.take mid) binW (some mb) p1
          let (pB, p3) := dec1KbankAux fuel (reg.drop mid) mb boutW p2
          let (pU, p4) := uncompDec1BoutKbank (reg.take mid) binW mb p3
          (pA ++ pB ++ pU, release1 mb p4)
        else
          let (pFwd, banks, p1) := dec1Kbank1LvlFwd n reg 0 binW boutW pool
          let (pRev, p2) := dec1Kbank1LvlRev reg banks.reverse p1
          (pFwd ++ pRev, p2)

def dec1Kbank (reg : List Wire) (binW : Wire) (boutW : Option Wire) (pool : Pool) :
    Program × Pool :=
  dec1KbankAux (reg.length + 1) reg binW boutW pool

def addFlagConstKAux (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin cout : Option Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let bit := constVal % 2 == 1
      match cout with
      | none =>
          (if bit then [.CX flag b] else []) ++
          (match cin with | some ci => [.CX ci b] | none => [])
      | some co =>
          if bit then
            match cin with
            | none    => [.CCX flag b co, .CX flag b]
            | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX flag b]
          else
            match cin with
            | none    => []
            | some ci => [.CCX ci b co, .CX ci b]
  | b :: b' :: bs =>
      match cs with
      | [] => []
      | co :: cs' =>
          let bit := constVal % 2 == 1
          let fwd : Program :=
            if bit then
              match cin with
              | none    => [.CCX flag b co]
              | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag]
            else
              match cin with
              | none    => []
              | some ci => [.CCX ci b co]
          let bwd : Program :=
            if bit then
              match cin with
              | none    => [.measureX co [] [.CZ flag b], .CX flag b]
              | some ci => [.CX ci co, .measureX co [] [.CZ flag b, .CZ ci b], .CX flag b]
            else
              match cin with
              | none    => []
              | some ci => [.measureX co [] [.CZ ci b], .CX ci b]
          fwd ++ addFlagConstKAux flag (constVal / 2) (b' :: bs) cs' (some co) cout ++ bwd

def addFlagConstK (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Option Wire) : Program :=
  addFlagConstKAux flag constVal B cs none cout

def subFlagConstK (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Option Wire) : Program :=
  notReg B ++ addFlagConstK flag constVal B cs cout ++ notReg B

def carryOutFlagConstKAux (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (cout : Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let bit := constVal % 2 == 1
      if bit then
        match cin with
        | none    => [.CCX flag b cout]
        | some ci => [.CX ci flag, .CX ci b, .CCX flag b cout, .CX ci cout, .CX ci flag, .CX ci b]
      else
        match cin with
        | none    => []
        | some ci => [.CCX ci b cout]
  | b :: b' :: bs =>
      match cs with
      | [] => []
      | co :: cs' =>
          let bit := constVal % 2 == 1
          let fwd : Program :=
            if bit then
              match cin with
              | none    => [.CCX flag b co]
              | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b]
            else
              match cin with
              | none    => []
              | some ci => [.CCX ci b co]
          let bwd : Program :=
            if bit then
              match cin with
              | none    => [.measureX co [] [.CZ flag b]]
              | some ci => [.measureX co [] [.CZ flag b, .CZ flag ci, .CZ b ci]]
            else
              match cin with
              | none    => []
              | some ci => [.measureX co [] [.CZ ci b]]
          fwd ++ carryOutFlagConstKAux flag (constVal / 2) (b' :: bs) cs' (some co) cout ++ bwd

def carryOutFlagConstK (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Wire) : Program :=
  carryOutFlagConstKAux flag constVal B cs none cout

structure Bank22 where
  pos   : Nat
  bsz   : Nat
  bin   : Wire
  kb    : Wire
  isMid : Bool

def banks22FwdLoop : Nat → List Wire → Nat → Wire → Wire → Pool → Program × List Bank22 × Pool
  | 0, _, _, _, _, pool => ([], [], pool)
  | fuel + 1, B, pos, curB, bw32, pool =>
      if pos ≥ 32 then ([], [], pool)
      else
        let av := pool.length
        let rem := 32 - pos
        if rem - 1 ≤ av then
          let (p, p') := dec1BankFwd (slice B pos 32) curB (some bw32) pool
          (p, [⟨pos, rem, curB, bw32, false⟩], p')
        else
          let bsz := av
          let (kb, p1) := alloc1 pool
          let (p, p2) := dec1BankFwd (slice B pos (pos + bsz)) curB (some kb) p1
          let (restP, restB, p3) := banks22FwdLoop fuel B (pos + bsz) kb bw32 p2
          (p ++ restP, ⟨pos, bsz, curB, kb, true⟩ :: restB, p3)

def banks22RevLoop (B : List Wire) : List Bank22 → Pool → Program × Pool
  | [], pool => ([], pool)
  | bk :: bks, pool =>
      let (p1, pool1) := uncompDec1Bout (slice B bk.pos (bk.pos + bk.bsz)) bk.bin bk.kb pool
      let pool2 := if bk.isMid then release1 bk.kb pool1 else pool1
      let (p2, pool3) := banks22RevLoop B bks pool2
      (p1 ++ p2, pool3)

/-- `B -= flag·secpC (mod 2^256)`: 11-bit constant step (`977 < 2^11`) + 21-bit borrow bank
    (`banks22FwdLoop 21 B 11`, a single bank once 20 wires are free) + `dec1Kbank` on bits 33..255. -/
def subFlagC256 (flag : Wire) (B : List Wire) (pool : Pool) : Program × Pool :=
  let (bw10, bw32, bw33, p1) := alloc3 pool
  let (cs10, p2) := alloc 10 p1
  let pStep1 := subFlagConstK flag 977 (slice B 0 11) cs10 (some bw10)
  let p3 := release cs10 p2
  let (pStep2, banks22, p4) := banks22FwdLoop 21 B 11 bw10 bw32 p3
  let b32 := (B.drop 32).headD 0
  let pStep3 : Program :=
    [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag]
  let (pStep4, p6) := dec1Kbank (slice B 33 256) bw33 none p4
  let pStep5 : Program := [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]]
  let (pStep6, p8) := banks22RevLoop B banks22.reverse p6
  let (cs10d, p9) := alloc 10 p8
  let pStep7 := carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10
  let p10 := release cs10d p9
  let p11 := release [bw33, bw32, bw10] p10
  (pStep1 ++ pStep2 ++ pStep3 ++ pStep4 ++ pStep5 ++ pStep6 ++ pStep7, p11)

def qprogTqCtrl (G : Wire) (Wlo out : List Wire) (pool : Pool) : Program × Pool :=
  let (high, c0, p1) := alloc2 pool
  let pA := notReg out ++ cuccaroAddCtrlHybrid0 G Wlo out p1 c0 high
  let p2 := release1 c0 p1
  let pB : Program := [.X high]
  let (pC, p3) := subFlagC256 high out p2
  let pD : Program := [.X high]
  let (c0b, p4) := alloc1 p3
  let pE := cuccaroLtCtrlHybrid0 G out Wlo p4 c0b high
  let p5 := release [c0b, high] p4
  (pA ++ pB ++ pC ++ pD ++ pE, p5)

/-! ## Section 6: Peak `toggleLoGeBody` & Fused `bHi + norm` (`fusedBhiNormFwd/Rev`) -/

def c9Fwd (z : Bool) (r cin co : Wire) : Program :=
  if z then [.CCX r cin co] else [.CX r co, .CX cin co, .CCX r cin co]

def c9Bwd (z : Bool) (r cin co : Wire) : Program :=
  if z then [.measureX co [] [.CZ r cin]] else [.measureX co [] [.Z r, .Z cin, .CZ r cin]]

def carry977Peak (constVal : Nat) (regTail csTail : List Wire) (cin c10 : Wire) (body : Program) : Program :=
  match regTail with
  | [] => body
  | [rLast] => c9Fwd (constVal % 2 == 0) rLast cin c10 ++ body ++ c9Bwd (constVal % 2 == 0) rLast cin c10
  | r :: rs =>
      match csTail with
      | [] => []
      | co :: cs' =>
          c9Fwd (constVal % 2 == 0) r cin co ++
          carry977Peak (constVal / 2) rs cs' co c10 body ++
          c9Bwd (constVal % 2 == 0) r cin co

def toggleLoGeBody (Wlo : List Wire) (loGe : Wire) (pool : Pool) : Program × Pool :=
  let w32 := (Wlo.drop 32).headD 0
  let r0 := (slice Wlo 0 10).headD 0
  let (c10, p1) := alloc1 pool
  let (cs8, p2) := alloc 8 p1
  let (pAnd, p3) := andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe p2
  let body := [.X w32] ++ pAnd ++ [.X w32]
  let prg := carry977Peak (977 / 2) (slice Wlo 0 10).tail cs8 r0 c10 body
  (prg, release1 c10 (release cs8 p3))

structure FusedNormState where
  f    : Wire
  loGe : Wire
  stHi : AndChainState
  c32  : Wire
  c10  : Wire
  kc   : Wire

/-- Fused `bHi`-fold + `W_lo ≥ p` normalization. The two wide adders are split at bit 10
    (`977 < 2^10`) and at bit 49; the split carries `c10`, `kc` stay live (in `FusedNormState`)
    until `fusedBhiNormRev` clears them as borrows, so the peak is ≤ 22 temporaries. -/
def fusedBhiNormFwd (Wlo : List Wire) (bHi : Wire) (pool : Pool) :
    Program × FusedNormState × Pool :=
  let (f, loGe, p1) := alloc2 pool
  let w32 := (Wlo.drop 32).headD 0
  let p1g : Program := [.CX w32 loGe]
  let (pLo, p2) := toggleLoGeBody Wlo loGe p1
  let (pHi, stHi, p3) := andChainKbank (loGe :: slice Wlo 33 256) f p2
  let (c32, p4) := alloc1 p3
  let pSubTop : Program := fanOut f (slice Wlo 33 256) ++ [.CX f w32]
  let (c10, p4a) := alloc1 p4
  let (cs9, p4b) := alloc 9 p4a
  let pLo10 := addFlagConstK f 977 (slice Wlo 0 10) cs9 (some c10)
  let p4c := release cs9 p4b
  let (cs21, p4d) := alloc 21 p4c
  let pLo22 := addGidney [] (slice Wlo 10 32) cs21 (some c10) (some c32)
  let p5 := release cs21 p4d
  let pLo977 : Program := [.CX bHi f] ++ (pLo10 ++ pLo22) ++ [.CX bHi f]
  let (c32b, p5a) := alloc1 p5
  let (kc, p5b) := alloc1 p5a
  let (cs16, p5c) := alloc 16 p5b
  let pHiA := addGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some kc)
  let p5d := release cs16 p5c
  let (cs15, p5e) := alloc 15 p5d
  let pHiB := addGidney [] (slice Wlo 49 65) cs15 (some kc) none
  let p5f := release cs15 p5e
  let pHi33 : Program :=
    [.CCX bHi c32 c32b, .CX c32b c32, .CX c32 w32, .CX c32b c32] ++
    (pHiA ++ pHiB) ++
    [.measureX c32b [] [.CZ bHi c32]]
  let p6 := release1 c32b p5f
  (p1g ++ pLo ++ pHi ++ pSubTop ++ pLo977 ++ pHi33, ⟨f, loGe, stHi, c32, c10, kc⟩, p6)

def fusedBhiNormRev (Wlo : List Wire) (bHi : Wire) (st : FusedNormState) (pool : Pool) :
    Program × Pool :=
  let w32 := (Wlo.drop 32).headD 0
  let (c32b, p0a) := alloc1 pool
  let (cs15, p0b) := alloc 15 p0a
  let pHiBR := subGidney [] (slice Wlo 49 65) cs15 (some st.kc) none
  let p0c := release cs15 p0b
  let (cs16, p0d) := alloc 16 p0c
  let pHiAR := subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)
  let p0e := release cs16 p0d
  let pHi33R : Program :=
    [.CCX bHi st.c32 c32b] ++ (pHiBR ++ pHiAR) ++
    [.CX c32b st.c32, .CX st.c32 w32, .CX c32b st.c32,
     .measureX c32b [] [.CZ bHi st.c32]]
  let p1 := release1 st.kc (release1 c32b p0e)
  let (cs21, p1a) := alloc 21 p1
  let pLo22R := subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)
  let p1b := release cs21 p1a
  let (cs9, p1c) := alloc 9 p1b
  let pLo10R := subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)
  let p1d := release cs9 p1c
  let pLo977R : Program := [.CX bHi st.f] ++ (pLo22R ++ pLo10R) ++ [.CX bHi st.f]
  let p2 := release1 st.c32 (release1 st.c10 p1d)
  let pAddTop : Program := [.CX st.f w32] ++ fanOut st.f (slice Wlo 33 256)
  let (pHiR, p3) := andChainKbankRev st.stHi st.f p2
  let (pLoR, p4) := toggleLoGeBody Wlo st.loGe p3
  (pHi33R ++ pLo977R ++ pAddTop ++ pHiR ++ pLoR ++ [.CX w32 st.loGe],
    release [st.f, st.loGe] p4)

/-! ## Section 7: Complete 6-Stage `7-Reg BZ Toom-4 (b = 64)` Core (`coreO24_Toom4`) -/

structure LeafRegs where
  r0Hi : List Wire  -- len 125
  r1   : List Wire  -- len 132
  r2   : List Wire  -- len 130
  r3   : List Wire  -- len 136
  r4   : List Wire  -- len 135
  r5   : List Wire  -- len 136
  r6Hi : List Wire  -- len 126

structure Toom4LeafProgs where
  evalMake   : Program
  leafR1Make : Program
  leafR2Make : Program
  leafR5Make : Program
  leafR3Make : Program
  leafR4Make : Program
  leafR6Make : Program
  leafR0Make : Program

def toom4LeavesMake (M : List Wire) (pool : Pool) : Program × Toom4LeafProgs × LeafRegs × Pool :=
  let y0r := slice M 0 63
  let y1  := slice M 63 127
  let y2  := slice M 127 191
  let y3  := slice M 191 255
  let (one, p0) := alloc1 pool
  let y0 := one :: y0r
  -- 1 & 2: t0 = y0 + y2, t1 = y1 + y3 -> r1 = (t0 + t1)^2, r2 = |t0 - t1|^2
  let (t0, p1) := alloc 65 p0
  let (t1, p2) := alloc 65 p1
  let (gP1, p3) := alloc 66 p2
  let eA := [.X one] ++ addOddOutOfPlace y0 y2 t0 ++ addOutOfPlace y1 y3 t1 ++ addOutOfPlace t0 t1 gP1
  let (r1, p4) := alloc 132 p3
  let (pR1, p5) := directSquareMake gP1 r1 false p4
  let eB1 := uncomputeAddOop0T t0 t1 gP1
  let p6 := release gP1 p5
  let (gM1, p7) := alloc 65 p6
  let (sgnM1, p8) := alloc1 p7
  let (eB2, dM1, p9) := absDiffOop t0 t1 gM1 sgnM1 p8
  let (r2, p10) := alloc 130 p9
  let (pR2, p11) := directSquareMake gM1 r2 false p10
  let (eC1, p12) := uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p11
  let p13 := release gM1 (release1 sgnM1 p12)
  let eC2 := uncomputeAddOop0T y1 y3 t1 ++ uncomputeAddOop0T y0 y2 t0
  let p14 := release t0 (release t1 p13)
  -- 3: r5 = g_{1/2}^2
  let (v0, p15) := alloc 67 p14
  let (v1, p16) := alloc 67 p15
  let (gHalf, p17) := alloc 68 p16
  let eD := addShiftedOop y2 y0 2 v0 ++ addShiftedOop y3 y1 2 v1 ++ addShiftedOop v1 v0 1 gHalf
  let (r5, p18) := alloc 136 p17
  let (pR5, p19) := directSquareMake gHalf r5 false p18
  let eE :=
    uncomputeAddShiftedOop0T v1 v0 1 gHalf ++
    uncomputeAddShiftedOop0T y3 y1 2 v1 ++
    uncomputeAddShiftedOop0T y2 y0 2 v0
  let p20 := release v0 (release v1 (release gHalf p19))
  -- 4 & 5: u0 = y0 + 4*y2 (odd), u1 = y1 + 4*y3 -> r3 (odd), r4 (odd)
  let (u0, p21) := alloc 67 p20
  let (u1, p22) := alloc 67 p21
  let (gP2r, p23) := alloc 67 p22
  let eF := addShiftedOop y0 y2 2 u0 ++ addShiftedOop y1 y3 2 u1 ++ addOutOfPlace u0.tail u1 gP2r
  let (r3, p24) := alloc 136 p23
  let (pR3, p25) := directSquareMake gP2r r3 true p24
  let eG1 := uncomputeAddOop0T u0.tail u1 gP2r
  let p26 := release gP2r p25
  let (gM2r, p27) := alloc 67 p26
  let (sgnM2, p28) := alloc1 p27
  let eG2 := oddAbsDiffHalfMake u0.tail u1 gM2r sgnM2
  let (r4Full, p29) := alloc 136 p28
  let (pR4, p30) := directSquareMake gM2r r4Full true p29
  let r4 := r4Full.take 135
  let p31 := release1 ((r4Full.drop 135).headD 0) p30
  let eH :=
    oddAbsDiffHalfClear u0.tail u1 gM2r sgnM2 ++
    uncomputeAddShiftedOop0T y1 y3 2 u1 ++
    uncomputeAddShiftedOop0T y0 y2 2 u0 ++ [.X one]
  let p32 := release1 one (release u0 (release u1 (release gM2r (release1 sgnM2 p31))))
  -- 6: r6 = y3^2 (release r6[0], r6[1])
  let (r6Full, p33) := alloc 128 p32
  let (pR6a, p34) := directSquareMake y3 r6Full false p33
  let r6_0 := r6Full.headD 0
  let r6_1 := (r6Full.drop 1).headD 0
  let pR6 := pR6a ++ [.CX (y3.headD 0) r6_0]
  let p35 := release1 r6_1 (release1 r6_0 p34)
  let r6Hi := r6Full.drop 2
  -- 7: r0 = y0^2 (odd, stripped 125 wires)
  let (r0Hi, p36) := alloc 125 p35
  let (pR0, p37) := directSquareMake y0r r0Hi true p36
  let fullProg :=
    eA ++ pR1 ++ eB1 ++ eB2 ++ pR2 ++ eC1 ++ eC2 ++
    eD ++ pR5 ++ eE ++ eF ++ pR3 ++ eG1 ++ eG2 ++ pR4 ++ eH ++ pR6 ++ pR0
  let evalMake := eA ++ eB1 ++ eB2 ++ eC1 ++ eC2 ++ eD ++ eE ++ eF ++ eG1 ++ eG2 ++ eH
  (fullProg, ⟨evalMake, pR1, pR2, pR5, pR3, pR4, pR6, pR0⟩,
   ⟨r0Hi, r1, r2, r3, r4, r5, r6Hi⟩, p37)

structure InterpKept where
  k01 : List BankEntry
  k02 : List BankEntry
  k03 : List BankEntry
  k04 : List BankEntry
  k05 : List BankEntry
  k06 : List BankEntry
  k07 : List BankEntry
  k08 : List BankEntry
  k09 : List BankEntry
  k10 : List BankEntry
  k11 : List BankEntry
  k12 : List BankEntry
  k13 : List BankEntry
  k14 : List BankEntry
  k15 : List BankEntry
  k16 : List BankEntry
  k17 : List BankEntry
  k18 : List BankEntry
  k19 : List BankEntry
  k20 : List BankEntry
  k21 : List BankEntry
  k22 : List BankEntry
  k23 : List BankEntry

structure InterpRegs where
  r0Hi : List Wire  -- 125
  c1Hi : List Wire  -- r4, 128
  c2   : List Wire  -- r1, 130
  c3   : List Wire  -- r2, 130
  c4   : List Wire  -- r3, 130
  c5Hi : List Wire  -- r5, 128
  r6Hi : List Wire  -- 126

def toom4InterpFwd (y3_0 : Wire) (L : LeafRegs) (pool : Pool) :
    Program × InterpRegs × InterpKept × Pool :=
  let r0Hi := L.r0Hi; let r6Hi := L.r6Hi
  -- Op01: r2 = (r1 - r2) >> 1
  let (r2, p1) := grow L.r2 2 pool
  let (p01, k01, p2) := rsubKBC L.r1 r2 p1
  let (r2, p3) := rshiftRelease r2 1 p2
  -- Op02: r1 = r1 - r2
  let (p02, k02, p4) := subKBC r2 L.r1 none none p3
  let (r1, p5) := shrinkTop L.r1 1 p4
  -- Op03: r4 = (r3 - r4) >> 2
  let (r4, p6) := grow L.r4 1 p5
  let (p03, k03, p7) := rsubKBC L.r3 r4 p6
  let (r4, p8) := rshiftRelease r4 2 p7
  -- Op04: r3 = r3 - (r4 << 1)
  let (p04, k04, p9) := subKBC r4 L.r3.tail none none p8
  let (r3, p10) := shrinkTop L.r3 1 p9
  -- Op05: r1 = r1 - r6
  let (z1, p11) := alloc1 p10
  let (p05, k05, p12) := subKBC (y3_0 :: z1 :: r6Hi) r1 none none p11
  let p13 := release1 z1 p12
  -- Op06: r3 = r3 - (r6 << 6)
  let (z1b, p14) := alloc1 p13
  let (p06, k06, p15) := subKBC (y3_0 :: z1b :: r6Hi) (r3.drop 6) none none p14
  let p16 := release1 z1b p15
  let (r3, p17) := shrinkTop r3 1 p16
  -- Op07: r3 = r3 - r1
  let (p07, k07, p18) := subKBC r1 r3 none none p17
  -- Op08: r1 = r1 - r0
  let (w1, z1c, z2c, p19) := alloc3 p18
  let (p08b, k08, p20) := subKBC (w1 :: z1c :: z2c :: r0Hi) r1 none none p19
  let p08 := [.X w1] ++ p08b ++ [.X w1]
  let p21 := release [w1, z1c, z2c] p20
  -- Op09: r3 = r3 // 3
  let (p09, k09, p22) := exactDiv3KBC r3 p21
  let (r3, p23) := shrinkTop r3 1 p22
  -- Op10: r3 = (r3 - r1) >> 2
  let (p10g, k10, p24) := subKBC r1 r3 none none p23
  let (r3, p25) := rshiftRelease r3 2 p24
  let (r3, p26) := shrinkTop r3 1 p25
  -- Op11: r1 = r1 - r3
  let (p11g, k11, p27) := subKBC r3 r1 none none p26
  let (r1, p28) := shrinkTop r1 1 p27
  -- Op12: r5 = (r5 - r6) >> 1
  let (z1d, p29) := alloc1 p28
  let (p12g, k12, p30) := subKBC (y3_0 :: z1d :: r6Hi) L.r5 none none p29
  let p31 := release1 z1d p30
  let (r5, p32) := rshiftRelease L.r5 1 p31
  -- Op13: r5 = r5 - (r3 << 1)
  let (p13g, k13, p33) := subKBC r3 (r5.drop 1) none none p32
  -- Op14: r5 = r5 - (r1 << 3)
  let (p14g, k14, p34) := subKBC r1 (r5.drop 3) none none p33
  -- Op15: r5 = r5 - (r0 << 5)
  let (w1b, z1e, z2e, p35) := alloc3 p34
  let (p15b, k15, p36) := subKBC (w1b :: z1e :: z2e :: r0Hi) (r5.drop 5) none none p35
  let p15g := [.X w1b] ++ p15b ++ [.X w1b]
  let p37 := release [w1b, z1e, z2e] p36
  let (r5, p38) := shrinkTop r5 1 p37
  -- Op16: r4 = r4 + r5
  let (r4, p39) := grow r4 1 p38
  let (p16g, k16, p40) := addKBC r5 r4 none none p39
  -- Op17: r5 = (r5 << 1) - r4
  let (r5, p41) := lshiftAlloc r5 1 p40
  let (p17g, k17, p42) := subKBC r4 r5 none none p41
  -- Op18: r5 = r5 // 15 (signed) + zero top 4 sign-extended bits
  let (p18a, k18, p43) := exactDiv15KBC r5 p42
  let r5_130 := (r5.drop 130).headD 0
  let p18g := p18a ++ fanOut r5_130 (slice r5 131 135)
  let (r5, p44) := shrinkTop r5 4 p43
  -- Op19: r4 = r4 - (r2 << 3)
  let (p19g, k19, p45) := subKBC r2 (r4.drop 3) none none p44
  let (r4, p46) := shrinkTop r4 1 p45
  -- Op20: r4 = r4 // 9
  let (p20g, k20, p47) := exactDiv9KBC r4 p46
  let (r4, p48) := shrinkTop r4 4 p47
  -- Op21: r2 = r2 - r4
  let (p21g, k21, p49) := subKBC r4 r2 none none p48
  let (r2, p50) := shrinkTop r2 1 p49
  -- Op22: r4 = (r4 + r5) >> 1 (c1 even => release low 2 bits + top 1 bit)
  let (r4, p51) := grow r4 1 p50
  let (p22g, k22, p52) := addKBC r5 r4 none none p51
  let (r4, p53) := rshiftRelease r4 2 p52
  let (r4, p54) := shrinkTop r4 1 p53
  -- Op23: r5 = c1 - r5 = c5 (even => release low 1 bit + top 2 bits)
  let (z0, p55) := alloc1 p54
  let (p23g, k23, p56) := rsubKBC (z0 :: r4) r5 p55
  let p57 := release1 z0 p56
  let (r5, p58) := rshiftRelease r5 1 p57
  let (r5, p59) := shrinkTop r5 2 p58
  let prg :=
    p01 ++ p02 ++ p03 ++ p04 ++ p05 ++ p06 ++ p07 ++ p08 ++ p09 ++ p10g ++ p11g ++ p12g ++
    p13g ++ p14g ++ p15g ++ p16g ++ p17g ++ p18g ++ p19g ++ p20g ++ p21g ++ p22g ++ p23g
  (prg, ⟨r0Hi, r4, r1, r2, r3, r5, r6Hi⟩,
   ⟨k01, k02, k03, k04, k05, k06, k07, k08, k09, k10, k11, k12,
    k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23⟩, p59)

structure CascadeState where
  k1   : Wire
  kc2  : List BankEntry
  kc3  : List BankEntry
  kc4  : List BankEntry
  kc5  : List BankEntry
  kc6  : List BankEntry
  c6_0 : Wire
  c6_1 : Wire
  c6   : List Wire

def toom4CascadeFwd (y3_0 : Wire) (I : InterpRegs) (pool : Pool) :
    Program × CascadeState × Pool :=
  let (k1, p0) := alloc1 pool
  let (cs62, p0a) := alloc 62 p0
  let p1 := addGidney (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)
  let pool1 := release cs62 p0a
  let (p2, kc2, pool2) := addKBC (slice I.c1Hi 63 128) I.c2 (some k1) none pool1
  let (p3, kc3, pool3) := addKBC (slice I.c2 64 130) I.c3 none none pool2
  let (p4, kc4, pool4) := addKBC (slice I.c3 64 130) I.c4 none none pool3
  let (p5, kc5, pool5) := addKBC (slice I.c4 65 130) I.c5Hi none none pool4
  let (c6_0, c6_1, pool6) := alloc2 pool5
  let c6 := c6_0 :: c6_1 :: I.r6Hi
  let (p6, kc6, pool7) := addKBC (slice I.c5Hi 63 128) c6 none none pool6
  (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ [.CX y3_0 c6_0] ++ p6,
   ⟨k1, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩, pool7)

def buildBs5_1 (b1 b2 b4 s0 c0 : Wire) : Program :=
  [.CX b1 b2, .CX b1 b4, .CCX b2 b4 c0, .CX b1 c0, .CX b1 b4, .CX b2 s0, .CX b4 s0, .CX b1 b2]
def buildBs5_2 (s0 b5 b3 c1 bs0 : Wire) : Program :=
  [.X b3, .CX s0 b5, .CX s0 b3, .CCX b5 b3 c1, .CX s0 c1, .CX s0 b3, .CX s0 b5,
   .CX s0 bs0, .CX b5 bs0, .CX b3 bs0, .X b3]
def buildBs5_3 (c0 c1 bs1 bs2 : Wire) : Program :=
  [.CCX c0 c1 bs2, .CX c0 bs1, .CX c1 bs1]
def buildBs5 (b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1 : Wire) : Program :=
  buildBs5_1 b1 b2 b4 s0 c0 ++ buildBs5_2 s0 b5 b3 c1 bs0 ++ buildBs5_3 c0 c1 bs1 bs2

def unbuildBs5_3 (c0 c1 bs1 bs2 : Wire) : Program :=
  [.CX c1 bs1, .CX c0 bs1, .measureX bs2 [] [.CZ c0 c1]]
def unbuildBs5_2 (s0 b5 b3 c1 bs0 : Wire) : Program :=
  [.X b3, .CX b3 bs0, .CX b5 bs0, .CX s0 bs0, .measureX c1 [] [.CZ s0 b5, .CZ s0 b3, .CZ b5 b3], .X b3]
def unbuildBs5_1 (b1 b2 b4 s0 c0 : Wire) : Program :=
  [.CX b4 s0, .CX b2 s0, .CX b1 s0, .measureX c0 [] [.CZ b1 b2, .CZ b1 b4, .CZ b2 b4]]
def unbuildBs5_0T (b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1 : Wire) : Program :=
  unbuildBs5_3 c0 c1 bs1 bs2 ++ unbuildBs5_2 s0 b5 b3 c1 bs0 ++ unbuildBs5_1 b1 b2 b4 s0 c0

structure SPosV2State where
  bs0 : Wire
  bs1 : Wire
  bs2 : Wire
  s0  : Wire
  c0  : Wire
  c1  : Wire
  u   : List Wire
  v   : List Wire
  wHi : List Wire
  sp  : List Wire

def buildSPosV2 (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (pool : Pool) :
    Program × SPosV2State × Pool :=
  let (bs0, bs1, bs2, p1) := alloc3 pool
  let (s0, c0, c1, p2) := alloc3 p1
  let (u, p3) := alloc 5 p2
  let (v, p4) := alloc 6 p3
  let (wHi, p5) := alloc 6 p4
  let (sp, p6) := alloc 10 p5
  let x := slice H 246 250
  let yz := slice H 250 256
  let z := slice H 252 256
  let w := slice v 0 4 ++ wHi
  let pBs := buildBs5 b1 b2 b3 b4 b5 bs0 bs1 bs2 s0 c0 c1
  let pU := addOutOfPlace x [bs0, bs1, bs2] u
  let pV := addOutOfPlace u z v
  let pW := addOutOfPlace yz (slice v 4 6) wHi
  let pSp := notReg w ++ addOutOfPlace w yz sp ++ notReg w ++ notReg sp
  (pBs ++ pU ++ pV ++ pW ++ pSp, ⟨bs0, bs1, bs2, s0, c0, c1, u, v, wHi, sp⟩, p6)

def unbuildSPosV2_0T (H : List Wire) (b1 b2 b3 b4 b5 : Wire) (st : SPosV2State) (pool : Pool) :
    Program × Pool :=
  let x := slice H 246 250
  let yz := slice H 250 256
  let z := slice H 252 256
  let w := slice st.v 0 4 ++ st.wHi
  let pSpR := notReg st.sp ++ notReg w ++ uncomputeAddOop0T w yz st.sp ++ notReg w
  let pWR := uncomputeAddOop0T yz (slice st.v 4 6) st.wHi
  let pVR := uncomputeAddOop0T st.u z st.v
  let pUR := uncomputeAddOop0T x [st.bs0, st.bs1, st.bs2] st.u
  let pBsR := unbuildBs5_0T b1 b2 b3 b4 b5 st.bs0 st.bs1 st.bs2 st.s0 st.c0 st.c1
  let p1 := release st.sp pool
  let p2 := release st.wHi p1
  let p3 := release st.v p2
  let p4 := release st.u p3
  let p5 := release [st.s0, st.c0, st.c1] p4
  let p6 := release [st.bs0, st.bs1, st.bs2] p5
  (pSpR ++ pWR ++ pVR ++ pUR ++ pBsR, p6)

def buildU (u1 u2 u3 u4 u5 : Wire) (pool : Pool) : Program × List Wire × Pool :=
  let (U, p1) := alloc 3 pool
  let (cs2, p2) := alloc 2 p1
  let prg :=
    [.CX u1 (U.headD 0)] ++
    addGidney [u2] U cs2 none none ++ addGidney [u4] U cs2 none none ++
    addGidney [u5] U cs2 none none ++ subGidney [u3] U cs2 none none
  (prg, U, release cs2 p2)

def unbuildU (u1 u2 u3 u4 u5 : Wire) (U : List Wire) (pool : Pool) : Program × Pool :=
  let (cs2, p1) := alloc 2 pool
  let prg :=
    addGidney [u3] U cs2 none none ++ subGidney [u5] U cs2 none none ++
    subGidney [u4] U cs2 none none ++ subGidney [u2] U cs2 none none ++
    [.CX u1 (U.headD 0)]
  (prg, release U (release cs2 p1))

def carryOut3Bit (U W3 : List Wire) (cs2 : List Wire) (cout : Wire) : Program :=
  match U, W3, cs2 with
  | [u0, u1, u2], [w0, w1, w2], [c0, c1] =>
      [.CCX u0 w0 c0,
       .CX c0 u1, .CX c0 w1, .CCX u1 w1 c1, .CX c0 c1, .CX c0 u1, .CX c0 w1,
       .CX c1 u2, .CX c1 w2, .CCX u2 w2 cout, .CX c1 cout, .CX c1 u2, .CX c1 w2,
       .measureX c1 [] [.CZ u1 w1, .CZ u1 c0, .CZ w1 c0],
       .measureX c0 [] [.CZ u0 w0]]
  | _, _, _ => []

structure PropBank where
  pos    : Nat
  bsz    : Nat
  bcin   : Wire
  bcout  : Wire
  isKept : Bool

def propKbcLoop : Nat → List Wire → Nat → Wire → Wire → Pool →
    Program × List PropBank × Nat × Wire × Pool
  | 0, _, propPos, curC, _, pool => ([], [], propPos, curC, pool)
  | n + 1, Wlo, propPos, curC, bHi, pool =>
      let rem := 256 - propPos
      let av := pool.length
      if rem - 1 ≤ av then
        let (cs, p1) := alloc (rem - 1) pool
        let prg := addGidney [] (slice Wlo propPos 256) cs (some curC) (some bHi)
        (prg, [⟨propPos, rem, curC, bHi, false⟩], 256, curC, release cs p1)
      else
        let bsz := av
        let (kc, p1) := alloc1 pool
        let (cs, p2) := alloc (bsz - 1) p1
        let prg := addGidney [] (slice Wlo propPos (propPos + bsz)) cs (some curC) (some kc)
        let p3 := release cs p2
        let (restP, restB, finPos, finC, p4) := propKbcLoop n Wlo (propPos + bsz) kc bHi p3
        (prg ++ restP, ⟨propPos, bsz, curC, kc, true⟩ :: restB, finPos, finC, p4)

def propKbcRevLoop (Wlo : List Wire) : List PropBank → Pool → Program × Pool
  | [], pool => ([], pool)
  | bk :: bks, pool =>
      let (cs, p1) := alloc (bk.bsz - 1) pool
      let prg := subGidney [] (slice Wlo bk.pos (bk.pos + bk.bsz)) cs (some bk.bcin) (some bk.bcout)
      let p2 := release cs p1
      let p3 := if bk.isKept then release1 bk.bcout p2 else p2
      let (restP, p4) := propKbcRevLoop Wlo bks p3
      (prg ++ restP, p4)

structure FoldState where
  W_hi253    : List Wire
  W_lo       : List Wire
  H          : List Wire
  Q          : List Wire
  w0         : Wire
  w1_l       : Wire
  w2_l       : Wire
  b1         : Wire
  b2         : Wire
  b3         : Wire
  b4         : Wire
  b5         : Wire
  kf1        : List BankEntry
  kf2        : List BankEntry
  kf3        : List BankEntry
  kf4        : List BankEntry
  kf5        : List BankEntry
  c22p       : Wire
  kF2        : Wire
  q32        : Wire
  u1         : Wire
  u2         : Wire
  u3         : Wire
  u4         : Wire
  u5         : Wire
  bHi        : Wire
  u66        : Wire
  propBanks  : Nat
  kPropBanks : List PropBank
  propPos    : Nat
  curPropC   : Wire
  normSt     : FusedNormState

def toom4FoldFwd (I : InterpRegs) (C : CascadeState) (propBanks : Nat) (_keepBlocks : Bool)
    (pool : Pool) : Program × FoldState × Pool :=
  let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  let (b1, p1) := alloc1 pool
  let (pf1, kf1, p2) := addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p1
  let (b2, p3) := alloc1 p2
  let (pf2, kf2, p4) := addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p3
  let (b3, p5) := alloc1 p4
  let (pf3, kf3, p6) := subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p5
  let (b4, p7) := alloc1 p6
  let (pf4, kf4, p8) := addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p7
  let (w0, w1l, w2l, p9) := alloc3 p8
  let Wlo := w0 :: w1l :: w2l :: Whi
  let (b5, p10) := alloc1 p9
  let (pf5, kf5, p11) := addKBC (slice H 0 256) (slice Wlo 0 256) none (some b5) p10
  -- Step F2 v2 (0-T OOP SPos + ~b3 fusion -> Q_new = Q_true + 1, foldDelta = secpC)
  let (pSpB, stSp, p12) := buildSPosV2 H b1 b2 b3 b4 b5 p11
  let (c22p, p13) := alloc1 p12
  -- split at bit 234 (`sp` is 10 bits): the split carry `kF2` stays live until the reverse pass
  let (kF2, p13a) := alloc1 p13
  let (cs9a, p13b) := alloc 9 p13a
  let pAddSpLo := addGidney stSp.sp (slice H 224 234) cs9a none (some kF2)
  let p13c := release cs9a p13b
  let (cs11a, p14) := alloc 11 p13c
  let pAddSpHi := addGidney [] (slice H 234 246) cs11a (some kF2) (some c22p)
  let pAddSp := pAddSpLo ++ pAddSpHi
  let p15 := release cs11a p14
  let (pSpU, p16) := unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p15
  let (q32, p17) := alloc1 p16
  let Q := slice H 224 256 ++ [q32]
  let (cs10, p18) := alloc 10 p17
  let pQhi := addGidney [c22p] (slice Q 22 33) cs10 none none
  let p21 := release cs10 p18
  -- Step F3a
  let (u1, u2, u3, u4, u5, p23) := alloc5 p21
  let (bHi, u66, p24) := alloc2 p23
  let (cs33, p25) := alloc 33 p24
  let cs32a := cs33.take 32
  let (neg, p26) := alloc1 p25
  let pu1 := addGidney Q (slice Wlo 32 66) cs33 none (some u1)
  let pu2 := addGidney Q (slice Wlo 10 43) cs32a none (some u2)
  let pu3 := subGidney Q (slice Wlo 6 39)  cs32a none (some u3)
  let pu4 := addGidney Q (slice Wlo 4 37)  cs32a none (some u4)
  let pu5 := addGidney Q (slice Wlo 0 33)  cs32a none (some u5)
  let pPre := [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2]
  let pAddV := addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32a none (some u66)
  let pPost := [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]]
  let p27 := release cs33 (release1 neg p26)
  -- Step F3b (pos=66)
  let (pProp1, kPropBanks, propPos, curPropC, p34) := propKbcLoop propBanks Wlo 66 u66 bHi p27
  let (pProp2, p35) :=
    if propPos < 256 then
      let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
      (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
    else ([], p34)
  -- Step F4 (Fused bHi + normalizeWloModP)
  let (pNorm, normSt, p44) := fusedBhiNormFwd Wlo bHi p35
  let prg :=
    pf1 ++ pf2 ++ pf3 ++ pf4 ++ [.X w0] ++ pf5 ++
    pSpB ++ pAddSp ++ pSpU ++ pQhi ++
    pu1 ++ pu2 ++ pu3 ++ pu4 ++ pu5 ++ pPre ++ pAddV ++ pPost ++
    pProp1 ++ pProp2 ++ pNorm
  (prg,
   ⟨Whi, Wlo, H, Q, w0, w1l, w2l, b1, b2, b3, b4, b5, kf1, kf2, kf3, kf4, kf5,
    c22p, kF2, q32, u1, u2, u3, u4, u5, bHi, u66, propBanks, kPropBanks, propPos, curPropC, normSt⟩,
   p44)

def toom4FoldRev (F : FoldState) (pool : Pool) : Program × Pool :=
  let Wlo := F.W_lo; let Whi := F.W_hi253; let H := F.H; let Q := F.Q
  -- Step F4 rev (Fused bHi + normalizeWloModP)
  let (pNormR, p5) := fusedBhiNormRev Wlo F.bHi F.normSt pool
  -- Step F3b rev
  let (pDec, p8a) :=
    if F.propPos < 256 then dec1Kbank (slice Wlo F.propPos 256) F.curPropC (some F.bHi) p5
    else ([], p5)
  let (pBkR, p9) := propKbcRevLoop Wlo F.kPropBanks.reverse p8a
  -- Step F3a rev
  let (cs33, p10) := alloc 33 p9
  let cs32a := cs33.take 32
  let (neg, p11) := alloc1 p10
  let pPreR := [.X F.u2, .CCX F.u2 F.u3 neg, .X F.u2, .CX F.u3 F.u2]
  let pSubV := subGidneyOpt (v33OptWires F.u2 F.u3 F.u4 F.u5 neg) (slice Wlo 33 66) cs32a none (some F.u66)
  let pPostR := [.CX F.u3 F.u2, .CX neg F.u66, .CX F.u1 F.u66, .measureX neg [] [.Z F.u3, .CZ F.u2 F.u3]]
  let pu5R := subGidney Q (slice Wlo 0 33)  cs32a none (some F.u5)
  let pu4R := subGidney Q (slice Wlo 4 37)  cs32a none (some F.u4)
  let pu3R := addGidney Q (slice Wlo 6 39)  cs32a none (some F.u3)
  let pu2R := subGidney Q (slice Wlo 10 43) cs32a none (some F.u2)
  let pu1R := subGidney Q (slice Wlo 32 66) cs33 none (some F.u1)
  let p19 := release [F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] (release cs33 (release1 neg p11))
  -- Step F2 v2 rev
  let (cs10, p22) := alloc 10 p19
  let pQhiR := subGidney [F.c22p] (slice Q 22 33) cs10 none none
  let p23 := release1 F.q32 (release cs10 p22)
  let (pSpB, stSp, p24) := buildSPosV2 H F.b1 F.b2 F.b3 F.b4 F.b5 p23
  let (cs11b, p24a) := alloc 11 p24
  let pSubSpHi := subGidney [] (slice H 234 246) cs11b (some F.kF2) (some F.c22p)
  let p24b := release cs11b p24a
  let (cs9b, p25) := alloc 9 p24b
  let pSubSpLo := subGidney stSp.sp (slice H 224 234) cs9b none (some F.kF2)
  let pSubSp := pSubSpHi ++ pSubSpLo
  let p26 := release1 F.c22p (release1 F.kF2 (release cs9b p25))
  let (pSpU, p27) := unbuildSPosV2_0T H F.b1 F.b2 F.b3 F.b4 F.b5 stSp p26
  -- Step F1 rev
  let (pf5R, p28) := addKBCRev (slice H 0 256) (slice Wlo 0 256) F.kf5 none (some F.b5) p27
  let p29 := release [F.w0, F.w1_l, F.w2_l] (release1 F.b5 p28)
  let (pf4R, p30) := addKBCRev (slice H 0 252) (slice Whi 1 253) F.kf4 none (some F.b4) p29
  let p31 := release1 F.b4 p30
  let (pf3R, p32) := subKBCRev (slice H 0 250) (slice Whi 3 253) F.kf3 none (some F.b3) p31
  let p33 := release1 F.b3 p32
  let (pf2R, p34) := addKBCRev (slice H 0 246) (slice Whi 7 253) F.kf2 none (some F.b2) p33
  let p35 := release1 F.b2 p34
  let (pf1R, p36) := addKBCRev (slice H 0 224) (slice Whi 29 253) F.kf1 none (some F.b1) p35
  let p37 := release1 F.b1 p36
  let prg :=
    pNormR ++ pDec ++ pBkR ++
    pPreR ++ pSubV ++ pPostR ++ pu5R ++ pu4R ++ pu3R ++ pu2R ++ pu1R ++
    pQhiR ++ pSpB ++ pSubSp ++ pSpU ++
    pf5R ++ [.X F.w0] ++ pf4R ++ pf3R ++ pf2R ++ pf1R
  (prg, p37)

def toom4CascadeRev (y3_0 : Wire) (I : InterpRegs) (C : CascadeState) (pool : Pool) :
    Program × Pool :=
  let (p6, pool1) := addKBCRev (slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
  let pool2 := release [C.c6_0, C.c6_1] pool1
  let (p5, pool3) := addKBCRev (slice I.c4 65 130) I.c5Hi C.kc5 none none pool2
  let (p4, pool4) := addKBCRev (slice I.c3 64 130) I.c4 C.kc4 none none pool3
  let (p3, pool5) := addKBCRev (slice I.c2 64 130) I.c3 C.kc3 none none pool4
  let (p2, pool6) := addKBCRev (slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
  let (cs62, pool6a) := alloc 62 pool6
  let p1 := subGidney (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some C.k1)
  let pool7 := release1 C.k1 (release cs62 pool6a)
  (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4 ++ p3 ++ p2 ++ p1, pool7)

def toom4InterpRev (y3_0 : Wire) (I : InterpRegs) (K : InterpKept) (pool : Pool) :
    Program × LeafRegs × Pool :=
  let r0Hi := I.r0Hi; let r6Hi := I.r6Hi
  let r4 := I.c1Hi; let r1 := I.c2; let r2 := I.c3; let r3 := I.c4; let r5 := I.c5Hi
  -- Op23 rev
  let (r5, p1) := grow r5 2 pool
  let (r5, p2) := lshiftAlloc r5 1 p1
  let (z0, p3) := alloc1 p2
  let (p23g, p4) := rsubKBCRev (z0 :: r4) r5 K.k23 p3
  let p5 := release1 z0 p4
  -- Op22 rev
  let (r4, p6) := grow r4 1 p5
  let (r4, p7) := lshiftAlloc r4 2 p6
  let (p22g, p8) := addKBCRev r5 r4 K.k22 none none p7
  let (r4, p9) := shrinkTop r4 1 p8
  -- Op21 rev
  let (r2, p10) := grow r2 1 p9
  let (p21g, p11) := subKBCRev r4 r2 K.k21 none none p10
  -- Op20 rev
  let (r4, p12) := grow r4 4 p11
  let (p20g, p13) := exactMul9KBC r4 K.k20 p12
  -- Op19 rev
  let (r4, p14) := grow r4 1 p13
  let (p19g, p15) := subKBCRev r2 (r4.drop 3) K.k19 none none p14
  -- Op18 rev
  let (r5, p16) := grow r5 4 p15
  let r5_130 := (r5.drop 130).headD 0
  let p18a := fanOut r5_130 (slice r5 131 135)
  let (p18b, p17) := exactMul15KBC r5 K.k18 p16
  -- Op17 rev
  let (p17g, p18) := subKBCRev r4 r5 K.k17 none none p17
  let (r5, p19) := rshiftRelease r5 1 p18
  -- Op16 rev
  let (p16g, p20) := addKBCRev r5 r4 K.k16 none none p19
  let (r4, p21) := shrinkTop r4 1 p20
  -- Op15 rev
  let (r5, p22) := grow r5 1 p21
  let (w1, z1, z2, p23p) := alloc3 p22
  let (p15b, p24) := subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5.drop 5) K.k15 none none p23p
  let p15g := [.X w1] ++ p15b ++ [.X w1]
  let p25 := release [w1, z1, z2] p24
  -- Op14, Op13, Op12 rev
  let (p14g, p26) := subKBCRev r1 (r5.drop 3) K.k14 none none p25
  let (p13g, p27) := subKBCRev r3 (r5.drop 1) K.k13 none none p26
  let (r5, p28) := lshiftAlloc r5 1 p27
  let (z1b, p29) := alloc1 p28
  let (p12g, p30) := subKBCRev (y3_0 :: z1b :: r6Hi) r5 K.k12 none none p29
  let p31 := release1 z1b p30
  -- Op11, Op10, Op09 rev
  let (r1, p32) := grow r1 1 p31
  let (p11g, p33) := subKBCRev r3 r1 K.k11 none none p32
  let (r3, p34) := grow r3 1 p33
  let (r3, p35) := lshiftAlloc r3 2 p34
  let (p10g, p36) := subKBCRev r1 r3 K.k10 none none p35
  let (r3, p37) := grow r3 1 p36
  let (p09g, p38) := exactMul3KBC r3 K.k09 p37
  -- Op08, Op07, Op06, Op05 rev
  let (w1b, z1c, z2c, p39) := alloc3 p38
  let (p08b, p40) := subKBCRev (w1b :: z1c :: z2c :: r0Hi) r1 K.k08 none none p39
  let p08g := [.X w1b] ++ p08b ++ [.X w1b]
  let p41 := release [w1b, z1c, z2c] p40
  let (p07g, p42) := subKBCRev r1 r3 K.k07 none none p41
  let (r3, p43) := grow r3 1 p42
  let (z1d, p44) := alloc1 p43
  let (p06g, p45) := subKBCRev (y3_0 :: z1d :: r6Hi) (r3.drop 6) K.k06 none none p44
  let p46 := release1 z1d p45
  let (z1e, p47) := alloc1 p46
  let (p05g, p48) := subKBCRev (y3_0 :: z1e :: r6Hi) r1 K.k05 none none p47
  let p49 := release1 z1e p48
  -- Op04, Op03, Op02, Op01 rev
  let (r3, p50) := grow r3 1 p49
  let (p04g, p51) := subKBCRev r4 r3.tail K.k04 none none p50
  let (r4, p52) := lshiftAlloc r4 2 p51
  let (p03g, p53) := rsubKBCRev r3 r4 K.k03 p52
  let (r4, p54) := shrinkTop r4 1 p53
  let (r1, p55) := grow r1 1 p54
  let (p02g, p56) := subKBCRev r2 r1 K.k02 none none p55
  let (r2, p57) := lshiftAlloc r2 1 p56
  let (p01g, p58) := rsubKBCRev r1 r2 K.k01 p57
  let (r2, p59) := shrinkTop r2 2 p58
  let prg :=
    p23g ++ p22g ++ p21g ++ p20g ++ p19g ++ p18a ++ p18b ++ p17g ++ p16g ++
    p15g ++ p14g ++ p13g ++ p12g ++ p11g ++ p10g ++ p09g ++ p08g ++
    p07g ++ p06g ++ p05g ++ p04g ++ p03g ++ p02g ++ p01g
  (prg, ⟨r0Hi, r1, r2, r3, r4, r5, r6Hi⟩, p59)

structure Toom4ClearProgs where
  leafR0Clear : Program
  leafR6Clear : Program
  evalClear   : Program
  leafR4Clear : Program
  leafR3Clear : Program
  leafR5Clear : Program
  leafR2Clear : Program
  leafR1Clear : Program

def toom4LeavesClear (M : List Wire) (L : LeafRegs) (pool : Pool) : Program × Toom4ClearProgs × Pool :=
  let y0r := slice M 0 63
  let y1  := slice M 63 127
  let y2  := slice M 127 191
  let y3  := slice M 191 255
  -- 7: Clear r0 (odd)
  let (pR0, p1) := directSquareClear y0r L.r0Hi true pool
  let p2 := release L.r0Hi p1
  -- 6: Clear r6
  let (r6_0, r6_1, p3) := alloc2 p2
  let r6Full := r6_0 :: r6_1 :: L.r6Hi
  let (pR6b, p4) := directSquareClear y3 r6Full false p3
  let pR6 := [.CX (y3.headD 0) r6_0] ++ pR6b
  let p5 := release r6Full p4
  -- Re-materialize `one` for eval_clear
  let (one, p6) := alloc1 p5
  let y0 := one :: y0r
  -- 5 & 4: Clear r4, r3
  let (u0, p7) := alloc 67 p6
  let (u1, p8) := alloc 67 p7
  let (gM2r, p9) := alloc 67 p8
  let (sgnM2, p10) := alloc1 p9
  let e1 :=
    [.X one] ++ addShiftedOop y0 y2 2 u0 ++ addShiftedOop y1 y3 2 u1 ++
    oddAbsDiffHalfMake u0.tail u1 gM2r sgnM2
  let (r4Top, p11) := alloc1 p10
  let r4Full := L.r4 ++ [r4Top]
  let (pR4, p12) := directSquareClear gM2r r4Full true p11
  let p13 := release r4Full p12
  let e2a := oddAbsDiffHalfClear u0.tail u1 gM2r sgnM2
  let p14 := release gM2r (release1 sgnM2 p13)
  let (gP2r, p15) := alloc 67 p14
  let e2b := addOutOfPlace u0.tail u1 gP2r
  let (pR3, p16) := directSquareClear gP2r L.r3 true p15
  let p17 := release L.r3 p16
  let e3 :=
    uncomputeAddOop0T u0.tail u1 gP2r ++
    uncomputeAddShiftedOop0T y1 y3 2 u1 ++
    uncomputeAddShiftedOop0T y0 y2 2 u0
  let p18 := release u0 (release u1 (release gP2r p17))
  -- 3: Clear r5
  let (v0, p19) := alloc 67 p18
  let (v1, p20) := alloc 67 p19
  let (gHalf, p21) := alloc 68 p20
  let e4 := addShiftedOop y2 y0 2 v0 ++ addShiftedOop y3 y1 2 v1 ++ addShiftedOop v1 v0 1 gHalf
  let (pR5, p22) := directSquareClear gHalf L.r5 false p21
  let p23 := release L.r5 p22
  let e5 :=
    uncomputeAddShiftedOop0T v1 v0 1 gHalf ++
    uncomputeAddShiftedOop0T y3 y1 2 v1 ++
    uncomputeAddShiftedOop0T y2 y0 2 v0
  let p24 := release v0 (release v1 (release gHalf p23))
  -- 2 & 1: Clear r2, r1
  let (t0, p25) := alloc 65 p24
  let (t1, p26) := alloc 65 p25
  let (gM1, p27) := alloc 65 p26
  let (sgnM1, p28) := alloc1 p27
  let (e6b, dM1, p29) := absDiffOop t0 t1 gM1 sgnM1 p28
  let e6 := addOddOutOfPlace y0 y2 t0 ++ addOutOfPlace y1 y3 t1 ++ e6b
  let (pR2, p30) := directSquareClear gM1 L.r2 false p29
  let p31 := release L.r2 p30
  let (e7a, p32) := uncomputeAbsDiffOop0T t0 t1 gM1 sgnM1 dM1 p31
  let p33 := release gM1 (release1 sgnM1 p32)
  let (gP1, p34) := alloc 66 p33
  let e7b := addOutOfPlace t0 t1 gP1
  let (pR1, p35) := directSquareClear gP1 L.r1 false p34
  let p36 := release L.r1 p35
  let e8 :=
    uncomputeAddOop0T t0 t1 gP1 ++
    uncomputeAddOop0T y1 y3 t1 ++
    uncomputeAddOop0T y0 y2 t0 ++ [.X one]
  let p37 := release1 one (release t0 (release t1 (release gP1 p36)))
  let fullProg :=
    pR0 ++ pR6 ++ e1 ++ pR4 ++ e2a ++ e2b ++ pR3 ++ e3 ++
    e4 ++ pR5 ++ e5 ++ e6 ++ pR2 ++ e7a ++ e7b ++ pR1 ++ e8
  let evalClear := e1 ++ e2a ++ e2b ++ e3 ++ e4 ++ e5 ++ e6 ++ e7a ++ e7b ++ e8
  (fullProg, ⟨pR0, pR6, evalClear, pR4, pR3, pR5, pR2, pR1⟩, p37)

structure Toom4CoreParts where
  leavesMake : Toom4LeafProgs
  leavesMakeFull : Program
  interpFwd  : Program
  cascadeFwd : Program
  foldFwd    : Program
  qprogTq    : Program
  foldRev    : Program
  cascadeRev : Program
  interpRev  : Program
  leavesClear : Toom4ClearProgs
  leavesClearFull : Program
  finalPool  : Pool

/-- Builds the complete `coreO24_Toom4` circuit in exact Python emission order
    (returning both per-stage pieces and final pool). -/
def buildToom4CoreParts (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat := 5) (keepBlocks : Bool := true) : Toom4CoreParts :=
  let y3_0 := (M.drop 191).headD 0
  let (leavesMakeFull, leafProgs, leafRegs, p37) := toom4LeavesMake M pool
  let (pInterpF, iRegs, iKept, p38) := toom4InterpFwd y3_0 leafRegs p37
  let (pCascF, cSt, p39) := toom4CascadeFwd y3_0 iRegs p38
  let (pFoldF, fSt, p40) := toom4FoldFwd iRegs cSt propBanks keepBlocks p39
  let (pQp, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (pFoldR, p42) := toom4FoldRev fSt p41
  let (pCascR, p43) := toom4CascadeRev y3_0 iRegs cSt p42
  let (pInterpR, leafRegsBack, p44) := toom4InterpRev y3_0 iRegs iKept p43
  let (leavesClearFull, clearProgs, p45) := toom4LeavesClear M leafRegsBack p44
  ⟨leafProgs, leavesMakeFull,
   pInterpF, pCascF, pFoldF, pQp, pFoldR, pCascR, pInterpR,
   clearProgs, leavesClearFull, p45⟩

def buildToom4Core (out M : List Wire) (G : Wire) (pool : Pool)
    (propBanks : Nat := 5) (keepBlocks : Bool := true) : Program × Pool :=
  let pts := buildToom4CoreParts out M G pool propBanks keepBlocks
  (pts.leavesMakeFull ++ pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
    pts.foldRev ++ pts.cascadeRev ++ pts.interpRev ++ pts.leavesClearFull,
   pts.finalPool)


/-! ## Section 2: Zero-Sorry Quantum `measureX` Carry-Peeling Lemmas (`2·maj ≡ 2xy + 2xz + 2yz mod 4`) -/

/-- Boolean 3-input majority (`(a && b) ^^ (a && c) ^^ (b && c)`). -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) ^^ (a && c) ^^ (b && c)

/-- Arithmetic form of `2·maj(x, y, z) ≡ 2xy + 2xz + 2yz (mod 4)` (cubic `4xyz` vanishes mod 4!). -/
theorem two_mul_maj_mod_four (x y z : Bool) :
    (2 * (maj3 x y z).toNat) % 4 =
      (2 * ((x && y).toNat + (x && z).toNat + (y && z).toNat)) % 4 := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Exact carry-bit equation: `x + y + z = (x ^^ y ^^ z) + 2 * maj3 x y z`. -/
theorem fullAdder_arith (x y z : Bool) :
    x.toNat + y.toNat + z.toNat = (x ^^ y ^^ z).toNat + 2 * (maj3 x y z).toNat := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Exact `2^k - 1` (`div15`) carry/borrow bit formula matching `carryStep2km1` / `carryMeas2km1`:
    `b_{i+1} = a ⊕ qp ⊕ ci ⊕ ((a ⊕ qp) && (ci ⊕ qp))` (for `qp, ci` present). -/
def carry2km1Bit (a : Bool) (qp ci : Option Bool) : Bool :=
  match qp, ci with
  | none,    none    => a
  | none,    some c  => a ^^ c ^^ (a && c)
  | some q,  none    => a ^^ (a && q)
  | some q,  some c  => a ^^ c ^^ q ^^ ((a ^^ q) && (c ^^ q))

/-- Phase-cancellation identity for `carry2km1Bit` matching `carryMeas2km1`:
    for all `(a, qp, ci)`, the degree-≤2 `Z`/`CZ` polynomial equals `carry2km1Bit a qp ci` over `GF(2)`! -/
theorem carry2km1_phase_cancel (a q c : Bool) :
    carry2km1Bit a (some q) (some c) =
      (a ^^ c ^^ (a && c) ^^ (a && q) ^^ (c && q)) := by
  cases a <;> cases q <;> cases c <;> rfl

/-- Exact `ECDSAAdd.run` lemma for `0-T` 2-input AND measurement uncomputation. -/
theorem measureX_and_peel (a b co : Wire) (ha : a ≠ co) (hb : b ≠ co)
    (s : State) (m : List Bool) (hco : s.basis co = (s.basis a && s.basis b)) :
    run [.measureX co [] [.CZ a b]] m s = ⟨s.phase, writeBit s.basis co false⟩ := by
  simp only [run, measureAndCorrect]
  cases m.headD false
  · simp [correct]
  · simp only [↓reduceIte, correct, Bool.true_and, writeBit,
      Function.update_of_ne ha, Function.update_of_ne hb, hco]
    apply State.extensionality
    · cases s.phase <;> cases s.basis a <;> cases s.basis b <;> rfl
    · rfl

/-- Exact `ECDSAAdd.run` lemma for `0-T` 3-input `maj3` measurement uncomputation
    (`2·maj ≡ 2ab + 2ac + 2bc mod 4` -> phase invariant for ALL measurement outcomes `m`!). -/
theorem measureX_maj_peel (a b ci co : Wire) (ha : a ≠ co) (hb : b ≠ co) (hc : ci ≠ co)
    (s : State) (m : List Bool) (hco : s.basis co = maj3 (s.basis a) (s.basis b) (s.basis ci)) :
    run [.measureX co [] [.CZ a b, .CZ a ci, .CZ b ci]] m s =
      ⟨s.phase, writeBit s.basis co false⟩ := by
  simp only [run, measureAndCorrect]
  cases m.headD false
  · simp [correct]
  · simp only [↓reduceIte, correct, Bool.true_and, writeBit,
      Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc, hco, maj3]
    apply State.extensionality
    · cases s.phase <;> cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
    · rfl

/-- Exact `ECDSAAdd.run` lemma for ALL 4 cases of `carryMeas2km1` (`div15` borrow uncomputation). -/
theorem measureX_carry2km1_peel (a : Wire) (qpOpt cin : Option Wire) (co : Wire)
    (ha : a ≠ co) (hqp : ∀ q, qpOpt = some q → q ≠ co) (hci : ∀ c, cin = some c → c ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = carry2km1Bit (s.basis a) (qpOpt.map s.basis) (cin.map s.basis)) :
    run (carryMeas2km1 a qpOpt cin co) m s = ⟨s.phase, writeBit s.basis co false⟩ := by
  cases qpOpt with
  | none =>
    cases cin with
    | none =>
      simp only [carryMeas2km1, run, measureAndCorrect]
      cases m.headD false
      · simp [correct]
      · simp only [↓reduceIte, correct, Bool.true_and, writeBit, Function.update_of_ne ha]
        simp only [Option.map_none, carry2km1Bit] at hco
        rw [hco]
        apply State.extensionality
        · cases s.phase <;> cases s.basis a <;> rfl
        · rfl
    | some ci =>
      have hc : ci ≠ co := hci ci rfl
      simp only [carryMeas2km1, run, measureAndCorrect]
      cases m.headD false
      · simp [correct]
      · simp only [↓reduceIte, correct, Bool.true_and, writeBit,
          Function.update_of_ne ha, Function.update_of_ne hc]
        simp only [Option.map_none, Option.map_some, carry2km1Bit] at hco
        rw [hco]
        apply State.extensionality
        · cases s.phase <;> cases s.basis a <;> cases s.basis ci <;> rfl
        · rfl
  | some qp =>
    have hq : qp ≠ co := hqp qp rfl
    cases cin with
    | none =>
      simp only [carryMeas2km1, run, measureAndCorrect]
      cases m.headD false
      · simp [correct]
      · simp only [↓reduceIte, correct, Bool.true_and, writeBit,
          Function.update_of_ne ha, Function.update_of_ne hq]
        simp only [Option.map_none, Option.map_some, carry2km1Bit] at hco
        rw [hco]
        apply State.extensionality
        · cases s.phase <;> cases s.basis a <;> cases s.basis qp <;> rfl
        · rfl
    | some ci =>
      have hc : ci ≠ co := hci ci rfl
      simp only [carryMeas2km1, run, measureAndCorrect]
      cases m.headD false
      · simp [correct]
      · simp only [↓reduceIte, correct, Bool.true_and, writeBit,
          Function.update_of_ne ha, Function.update_of_ne hq, Function.update_of_ne hc]
        simp only [Option.map_some, carry2km1Bit] at hco
        rw [hco]
        apply State.extensionality
        · cases s.phase <;> cases s.basis a <;> cases s.basis qp <;> cases s.basis ci <;> rfl
        · rfl

/-! ## Section 3: Zero-Sorry Leaf Hoare Specs (`exactDiv2kp1Bank`, `exactDiv2km1Bank`) & Algebraic Identities -/

/-- Helper: single `div_{2^k+1}` forward step (`exactDiv3` / `exactDiv9`). -/
theorem div2kp1_step_run (a qp co : Wire) (cin : Option Wire)
    (haq : a ≠ qp) (hac : a ≠ co) (hqc : qp ≠ co)
    (hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ qp ∧ c ≠ co)
    (s : State) (m : List Bool) :
    let baseP : Program := [.CX qp a] ++ (match cin with | some ci => [.CX ci a] | none => [])
    let coP : Program :=
      match cin with
      | none    => [.CCX a qp co]
      | some ci => [.CX ci a, .CX ci qp, .CCX a qp co, .CX ci co, .CX ci a, .CX ci qp]
    let cinVal := match cin with | some ci => s.basis ci | none => false
    let aNew := s.basis a ^^ s.basis qp ^^ cinVal
    let carryBit := maj3 aNew (s.basis qp) cinVal
    run (baseP ++ coP) m s =
      ⟨s.phase, writeBit (writeBit s.basis a aNew) co (s.basis co ^^ carryBit)⟩ := by
  cases cin with
  | none =>
    simp only [List.append_nil, List.cons_append, List.nil_append, run, writeBit, maj3,
      Function.update_self, Function.update_of_ne haq.symm, Function.update_of_ne hac.symm,
      Function.update_of_ne hqc.symm]
    apply State.extensionality
    · rfl
    · funext w
      by_cases hw1 : w = co
      · subst hw1
        simp only [Function.update_self, Function.update_of_ne hac.symm]
        cases s.basis a <;> cases s.basis qp <;> cases s.basis w <;> rfl
      · by_cases hw2 : w = a
        · subst hw2
          simp only [Function.update_of_ne hw1, Function.update_self, Bool.xor_false]
        · simp only [Function.update_of_ne hw1, Function.update_of_ne hw2]
  | some ci =>
    obtain ⟨hca, hcq, hcc⟩ := hci ci rfl
    simp only [List.cons_append, List.nil_append, run, writeBit, maj3,
      Function.update_self,
      Function.update_of_ne haq, Function.update_of_ne haq.symm,
      Function.update_of_ne hac, Function.update_of_ne hac.symm,
      Function.update_of_ne hqc, Function.update_of_ne hqc.symm,
      Function.update_of_ne hca, Function.update_of_ne hca.symm,
      Function.update_of_ne hcq, Function.update_of_ne hcq.symm,
      Function.update_of_ne hcc, Function.update_of_ne hcc.symm]
    apply State.extensionality
    · rfl
    · funext w
      by_cases hw1 : w = co
      · subst hw1
        simp only [Function.update_self, Function.update_of_ne hac.symm,
          Function.update_of_ne hqc.symm, Function.update_of_ne hcc.symm]
        cases s.basis a <;> cases s.basis qp <;> cases s.basis ci <;> cases s.basis w <;> rfl
      · by_cases hw2 : w = a
        · subst hw2
          simp only [Function.update_self, Function.update_of_ne hw1,
            Function.update_of_ne haq, Function.update_of_ne hca.symm]
          cases s.basis w <;> cases s.basis qp <;> cases s.basis ci <;> rfl
        · by_cases hw3 : w = qp
          · subst hw3
            simp only [Function.update_self, Function.update_of_ne hw1, Function.update_of_ne hw2]
            cases s.basis w <;> cases s.basis ci <;> rfl
          · simp only [Function.update_of_ne hw1, Function.update_of_ne hw2,
              Function.update_of_ne hw3]

/-- Pure `Nat` arithmetic specification of `exact_div_{2^k + 1}` (`div3` at `k=1`, `div9` at `k=3`):
    if `q` satisfies `a_i = (q_i + q_{i-k} + c_i) % 2` and `c_{i+1} = maj(q_i, q_{i-k}, c_i)`
    for `i = k .. W-1` with `q_i = a_i` for `i < k`, then `(2^k + 1) * q = a + 2^W * c_W`! -/
theorem exactDiv2kp1_step_arith (k W : Nat) (a q c : Nat → Bool)
    (hlo : ∀ i < k, q i = a i)
    (hck : c k = false)
    (hstep : ∀ i, k ≤ i → i < W →
      q i = (a i ^^ q (i - k) ^^ c i) ∧
      c (i + 1) = maj3 (q i) (q (i - k)) (c i)) :
    ∀ n, k ≤ n → n ≤ W →
      (∑ i ∈ Finset.range n, (q i).toNat * 2 ^ i) +
      (∑ i ∈ Finset.range (n - k), (q i).toNat * 2 ^ (i + k)) =
      (∑ i ∈ Finset.range n, (a i).toNat * 2 ^ i) + (c n).toNat * 2 ^ n := by
  intro n hkn hnW
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [hck]
  | succ m ih =>
    by_cases hmk : m < k
    · have heq : m + 1 = k := by omega
      subst heq
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, hck, Bool.toNat_false, zero_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hlo i (Finset.mem_range.mp hi)]
    · have hkm : k ≤ m := by omega
      have ihm := ih hkm (by omega)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hidx : m - k + k = m := by omega
      rw [hidx]
      obtain ⟨hqm, hcm⟩ := hstep m hkm (by omega)
      have hfa := fullAdder_arith (q m) (q (m - k)) (c m)
      have hxor : (q m ^^ q (m - k) ^^ c m) = a m := by
        rw [hqm]; cases a m <;> cases q (m - k) <;> cases c m <;> rfl
      rw [hxor, ← hcm] at hfa
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow]
      have hmul := congrArg (fun t => t * 2 ^ m) hfa
      linarith

/-- Exact `div3` (`k=1`) & `div9` (`k=3`) corollary: when `2^k + 1 ∣ A` and `A < 2^W`,
    the unique solution `q < 2^W` satisfies `(2^k + 1) * q ≡ A [MOD 2^W]` and exact equality when `c W = false`. -/
theorem exactDiv2kp1_mod_eq (k W A Q : Nat) (hk : 1 ≤ k) (hQ : Q < 2 ^ W) (hc : Nat)
    (heq : (2 ^ k + 1) * Q = A + hc * 2 ^ W) (hdiv : (2 ^ k + 1) ∣ A) (hA : A < 2 ^ W) :
    Q = A / (2 ^ k + 1) := by
  have hpos : 0 < 2 ^ k + 1 := by positivity
  obtain ⟨q0, hq0⟩ := hdiv
  have hmod : ((2 ^ k + 1) * Q) % 2 ^ W = ((2 ^ k + 1) * q0) % 2 ^ W := by
    rw [heq, hq0, Nat.add_mul_mod_self_right]
  have hcop : Nat.Coprime (2 ^ k + 1) (2 ^ W) := by
    apply Nat.Coprime.pow_right
    have hodd : (2 ^ k + 1) % 2 = 1 := by
      cases k with
      | zero => omega
      | succ k' =>
        have : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
        omega
    rw [Nat.coprime_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  have hq0_lt : q0 < 2 ^ W := by
    have : (2 ^ k + 1) * q0 < (2 ^ k + 1) * 2 ^ W := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hcong : Q ≡ q0 [MOD 2 ^ W] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
  have hQq0 : Q = q0 := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hQ, Nat.mod_eq_of_lt hq0_lt] at hcong
    exact hcong
  rw [hQq0, hq0, Nat.mul_div_cancel_left _ hpos]

/-- Exact `div15` (`k = 4`, signed two's complement mod `2^W`) step arithmetic:
    At each bit `i`: `q_i = a_i ⊕ q_{i-k} ⊕ b_i`, and `b_{i+1} = carry2km1Bit q_i q_{i-k} b_i`.
    Notice `q_i + b_{i+1}*2` satisfies `(2^k - 1) * q ≡ a (mod 2^W)`! -/
theorem carry2km1_step_arith (a q b : Bool) :
    let qbit := a ^^ q ^^ b
    let bnext := carry2km1Bit qbit (some q) (some b)
    (q.toNat : Int) - (qbit.toNat : Int) - (b.toNat : Int) + 2 * (bnext.toNat : Int) = (a.toNat : Int) := by
  cases a <;> cases q <;> cases b <;> decide

/-- Exact `ECDSAAdd.run` lemma for ALL 4 cases of `carryStep2km1` (`exactDiv15` forward carry/borrow step). -/
theorem carryStep2km1_run (a : Wire) (qpOpt cin : Option Wire) (co : Wire)
    (ha : a ≠ co)
    (hqp : ∀ q, qpOpt = some q → q ≠ a ∧ q ≠ co)
    (hci : ∀ c, cin = some c → c ≠ a ∧ c ≠ co ∧ (∀ q, qpOpt = some q → c ≠ q))
    (s : State) (m : List Bool) :
    run (carryStep2km1 a qpOpt cin co) m s =
      ⟨s.phase, writeBit s.basis co
        (s.basis co ^^ carry2km1Bit (s.basis a) (qpOpt.map s.basis) (cin.map s.basis))⟩ := by
  cases qpOpt with
  | none =>
    cases cin with
    | none =>
      simp only [carryStep2km1, carry2km1Bit, Option.map_none, run, writeBit]
    | some ci =>
      obtain ⟨hca, hcc, _⟩ := hci ci rfl
      simp only [carryStep2km1, carry2km1Bit, Option.map_none, Option.map_some, run, writeBit,
        Function.update_self, Function.update_of_ne ha, Function.update_of_ne hcc]
      apply State.extensionality
      · rfl
      · funext w
        by_cases hw : w = co
        · subst hw
          simp only [Function.update_self]
          cases s.basis a <;> cases s.basis ci <;> cases s.basis w <;> rfl
        · simp only [Function.update_of_ne hw]
  | some qp =>
    obtain ⟨hqa, hqc⟩ := hqp qp rfl
    cases cin with
    | none =>
      simp only [carryStep2km1, carry2km1Bit, Option.map_none, Option.map_some, run, writeBit,
        Function.update_self, Function.update_of_ne ha, Function.update_of_ne hqc]
      apply State.extensionality
      · rfl
      · funext w
        by_cases hw : w = co
        · subst hw
          simp only [Function.update_self]
          cases s.basis a <;> cases s.basis qp <;> cases s.basis w <;> rfl
        · simp only [Function.update_of_ne hw]
    | some ci =>
      obtain ⟨hca, hcc, hcq0⟩ := hci ci rfl
      have hcq : ci ≠ qp := hcq0 qp rfl
      simp only [carryStep2km1, carry2km1Bit, Option.map_some, run, writeBit,
        Function.update_self,
        Function.update_of_ne ha, Function.update_of_ne ha.symm,
        Function.update_of_ne hqa, Function.update_of_ne hqa.symm,
        Function.update_of_ne hqc, Function.update_of_ne hqc.symm,
        Function.update_of_ne hca, Function.update_of_ne hca.symm,
        Function.update_of_ne hcc, Function.update_of_ne hcc.symm,
        Function.update_of_ne hcq, Function.update_of_ne hcq.symm]
      apply State.extensionality
      · rfl
      · funext w
        by_cases hw : w = co
        · subst hw
          simp only [Function.update_self, Function.update_of_ne ha.symm,
            Function.update_of_ne hqa.symm, Function.update_of_ne hqc.symm,
            Function.update_of_ne hca.symm, Function.update_of_ne hcc.symm,
            Function.update_of_ne hcq.symm]
          cases s.basis a <;> cases s.basis qp <;> cases s.basis ci <;> cases s.basis w <;> rfl
        · by_cases hw2 : w = a
          · subst hw2
            simp only [Function.update_self, Function.update_of_ne hw,
              Function.update_of_ne hqa.symm, Function.update_of_ne hca.symm]
            cases s.basis w <;> cases s.basis qp <;> rfl
          · by_cases hw3 : w = ci
            · subst hw3
              simp only [Function.update_self, Function.update_of_ne hw, Function.update_of_ne hw2]
              cases s.basis w <;> cases s.basis qp <;> rfl
            · simp only [Function.update_of_ne hw, Function.update_of_ne hw2,
                Function.update_of_ne hw3]

theorem carry2km1_step_arith_lo (a b : Bool) :
    let qbit := a ^^ b;
    let bnext := carry2km1Bit qbit none (some b);
    -(qbit.toNat : Int) - (b.toNat : Int) + 2 * (bnext.toNat : Int) = (a.toNat : Int) := by
  cases a <;> cases b <;> decide

/-- Exact signed two's complement `(2^k - 1)` division theorem (`k = 4` gives `15` for `Op18`!):
    if `15 * q ≡ a (mod 2^W)` (in `Int`), then `(2^k - 1) * Q ≡ A (mod 2^W)` uniquely determines `Q mod 2^W`! -/
theorem exactDiv2km1_step_arith (k W : Nat) (hk : 1 ≤ k) (a q b : Nat → Bool)
    (hb0 : b 0 = false)
    (hstep : ∀ i < W,
      let qp : Option Bool := if i < k then none else some (q (i - k))
      let qprev : Bool := if i < k then false else q (i - k)
      q i = (a i ^^ qprev ^^ b i) ∧
      b (i + 1) = carry2km1Bit (q i) qp (some (b i))) :
    ∀ n ≤ W,
      (∑ i ∈ Finset.range (n - k), ((q i).toNat : Int) * (2 : Int) ^ (i + k)) -
      (∑ i ∈ Finset.range n, ((q i).toNat : Int) * (2 : Int) ^ i) +
      ((b n).toNat : Int) * (2 : Int) ^ n =
      (∑ i ∈ Finset.range n, ((a i).toNat : Int) * (2 : Int) ^ i) := by
  intro n hnW
  induction n with
  | zero => simp [hb0]
  | succ m ih =>
    have ihm := ih (by omega)
    obtain ⟨hqm, hbm⟩ := hstep m (by omega)
    by_cases hmk : m < k
    · have hsub1 : m - k = 0 := by omega
      have hsub2 : m + 1 - k = 0 := by omega
      simp only [hmk, ↓reduceIte, Bool.xor_false] at hqm hbm
      rw [hsub1] at ihm
      rw [hsub2]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hl := carry2km1_step_arith_lo (a m) (b m)
      dsimp only at hl
      rw [← hqm, ← hbm] at hl
      have hpow : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by ring
      rw [hpow]
      have hmul := congrArg (fun t => t * (2 : Int) ^ m) hl
      linarith
    · have hsub : m + 1 - k = (m - k) + 1 := by omega
      simp only [hmk, ↓reduceIte] at hqm hbm
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hidx : m - k + k = m := by omega
      rw [hidx]
      have hl := carry2km1_step_arith (a m) (q (m - k)) (b m)
      dsimp only at hl
      rw [← hqm, ← hbm] at hl
      have hpow : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by ring
      rw [hpow]
      have hmul := congrArg (fun t => t * (2 : Int) ^ m) hl
      linarith

/-- Odd-Leaf Identity (`(2*r + 1)^2 = 4*(r^2 + r) + 1`) & exact bridge to `signedDiagValue r m`:
    shows `rawMake(r)` minus ONLY the `(m - 1)`-bit top complement `2^m * (~r[0..m-2])` equals `r^2 + r`! -/
theorem oddLeaf_arith (r : Nat) : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by
  ring

theorem oddLeaf_signedDiag_identity (r m : Nat) (hm : 1 ≤ m) :
    r ^ 2 + signedDiagValue r m =
      (r ^ 2 + r) + (2 ^ (m - 1) - 1 - r % 2 ^ (m - 1)) * 2 ^ m := by
  have hm0 : m ≠ 0 := by omega
  simp only [signedDiagValue, hm0, ↓reduceIte]
  ring

theorem oddLeaf_even_sq_add (r : Nat) : 2 ∣ (r ^ 2 + r) := by
  have h : r ^ 2 + r = r * (r + 1) := by ring
  rw [h]
  exact Nat.even_mul_succ_self r |>.two_dvd

/-- **Complete 23-Op Bodrato-Zanoni Toom-4 (`div3 + div9 + div15`) Polynomial Identity** over `Int`:
    Proves that for ALL integers `y0, y1, y2, y3, B`, the exact 7 evaluations `{0, +1, -1, +2, -2, +1/2, ∞}`
    followed by our exact 23 interpolation operations (`Op01..Op23`, using `÷ 3`, `÷ 9`, and signed `÷ 15`)
    recover `(c0, c1, c2, c3, c4, c5, c6)` with `∑ c_i B^i = (y0 + y1 B + y2 B^2 + y3 B^3)^2`! -/
theorem toom4_poly_identity (y0 y1 y2 y3 B : Int) :
    let c0 := y0 ^ 2
    let c1 := 2 * y0 * y1
    let c2 := y1 ^ 2 + 2 * y0 * y2
    let c3 := 2 * y0 * y3 + 2 * y1 * y2
    let c4 := y2 ^ 2 + 2 * y1 * y3
    let c5 := 2 * y2 * y3
    let c6 := y3 ^ 2
    -- 7 Bodrato-Zanoni evaluations (squared):
    let r0 := y0 ^ 2
    let r1 := (y0 + y1 + y2 + y3) ^ 2
    let r2 := (y0 - y1 + y2 - y3) ^ 2
    let r3 := (y0 + 2 * y1 + 4 * y2 + 8 * y3) ^ 2
    let r4 := (y0 - 2 * y1 + 4 * y2 - 8 * y3) ^ 2
    let r5 := (8 * y0 + 4 * y1 + 2 * y2 + y3) ^ 2
    let r6 := y3 ^ 2
    -- Exact 23-op interpolation equations (expressing divisions as exact multiplications!):
    (r1 - r2 = 2 * (c1 + c3 + c5)) ∧
    (r1 - (c1 + c3 + c5) = c0 + c2 + c4 + c6) ∧
    (r3 - r4 = 4 * (c1 + 4 * c3 + 16 * c5)) ∧
    (r3 - 2 * (c1 + 4 * c3 + 16 * c5) = c0 + 4 * c2 + 16 * c4 + 64 * c6) ∧
    -- Op05..Op11 (even block via single div3):
    ((c0 + 4 * c2 + 16 * c4) - (c0 + c2 + c4) = 3 * (c2 + 5 * c4)) ∧
    ((c2 + 5 * c4) - (c2 + c4) = 4 * c4) ∧
    ((c2 + c4) - c4 = c2) ∧
    -- Op12..Op15 (extract 16c1 + 4c3 + c5 from r5):
    (r5 - r6 = 2 * (32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5)) ∧
    ((32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5) - 2 * c4 - 8 * c2 - 32 * c0 =
      16 * c1 + 4 * c3 + c5) ∧
    -- Op16..Op23 (novel div9 + signed div15 odd block!):
    ((c1 + 4 * c3 + 16 * c5) + (16 * c1 + 4 * c3 + c5) = 17 * c1 + 8 * c3 + 17 * c5) ∧
    (2 * (16 * c1 + 4 * c3 + c5) - (17 * c1 + 8 * c3 + 17 * c5) = 15 * (c1 - c5)) ∧
    ((17 * c1 + 8 * c3 + 17 * c5) - 8 * (c1 + c3 + c5) = 9 * (c1 + c5)) ∧
    ((c1 + c3 + c5) - (c1 + c5) = c3) ∧
    ((c1 + c5) + (c1 - c5) = 2 * c1) ∧
    (c1 - (c1 - c5) = c5) ∧
    -- Polynomial reconstruction:
    (c0 + c1 * B + c2 * B ^ 2 + c3 * B ^ 3 + c4 * B ^ 4 + c5 * B ^ 5 + c6 * B ^ 6 =
      (y0 + y1 * B + y2 * B ^ 2 + y3 * B ^ 3) ^ 2) := by
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Secp256k1 modular fold identity: `2^256 ≡ 2^32 + 977 (mod p)`. -/
theorem secp256k1_two_pow_256_eq : (2 ^ 256 : Nat) = p + (2 ^ 32 + 977) := by
  norm_num [p]

theorem secp256k1_fold_mod_p (Wlo H : Nat) :
    (Wlo + 2 ^ 256 * H) % p = (Wlo + (2 ^ 32 + 977) * H) % p := by
  have hp : (2 ^ 256 : Nat) = p + (2 ^ 32 + 977) := secp256k1_two_pow_256_eq
  rw [hp, Nat.add_mul, ← Nat.add_assoc, Nat.add_right_comm Wlo (p * H),
    Nat.mul_comm p H, Nat.add_mul_mod_self_right]

/-- All-1s `W_lo ≥ p` threshold equivalence (`p = 2^256 - 2^32 - 977` has 223 consecutive `1`-bits at `33..255`!):
    For any 256-bit `W < 2^256`, `p ≤ W` iff `W[33..255]` are all `1` AND `(W[32] = 1 ∨ W[0..31] + 977 ≥ 2^32)`! -/
theorem all1s_ge_p_iff (W : Nat) (hW : W < 2 ^ 256) :
    p ≤ W ↔
      (W / 2 ^ 33 = 2 ^ 223 - 1) ∧
      ((W / 2 ^ 32) % 2 = 1 ∨ W % 2 ^ 32 + 977 ≥ 2 ^ 32) := by
  have hp : p = (2 ^ 223 - 1) * 2 ^ 33 + (2 ^ 32 - 977) := by norm_num [p]
  have hdiv : W = (W / 2 ^ 33) * 2 ^ 33 + W % 2 ^ 33 := by
    have := Nat.div_add_mod W (2 ^ 33); linarith
  have hmod : W % 2 ^ 33 = ((W / 2 ^ 32) % 2) * 2 ^ 32 + W % 2 ^ 32 := by
    have h1 : 2 ^ 33 = 2 ^ 32 * 2 := by norm_num
    have h2 : W % (2 ^ 32 * 2) = W % 2 ^ 32 + 2 ^ 32 * ((W / 2 ^ 32) % 2) := Nat.mod_mul
    rw [h1, h2]; ring
  have hq : W / 2 ^ 33 ≤ 2 ^ 223 - 1 := by
    have h256 : 2 ^ 256 = 2 ^ 223 * 2 ^ 33 := by norm_num
    omega
  have hr : W % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt W (by norm_num)
  have hb32 : (W / 2 ^ 32) % 2 ≤ 1 := by omega
  omega

/-- Single `G`-controlled comparator collapse (`-255 T` in `qprogTqCtrl`):
    `(out < (if G then Wlo else 0)) ↔ (G = true ∧ out < Wlo)`. -/
theorem eraseLtChain_ctrl_iff (G : Bool) (out Wlo : Nat) :
    (out < if G then Wlo else 0) ↔ (G = true ∧ out < Wlo) := by
  cases G <;> simp


end ECDSAAdd.Entrant.W4_Toom4_Square
end

section
-- Section: W4_Toom4_Pool

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `W4_Toom4_Pool`: Pool Invariants, `Nodup`/`Perm` Algebra, `regValue` Helpers, and Universal `measureX` Peel Lemmas

Zero `sorry`, zero `decide +kernel`, zero `native_decide`, strict `-DwarningAsError=true -s 6144` clean.
Explicit collision-free namespace `ECDSAAdd.Entrant.W4_Toom4_Sem`.
Covers ALL 9 distinct `measureX` correction templates appearing across Sections 2–6 of `W4_Toom4_Square.lean`.
-/

namespace ECDSAAdd.Entrant.W4_Toom4_Sem

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic W4_Toom4_Square

/-! ## Section 1: Core Predicates & Wire/Option Helpers -/

/-- Every wire in `ws` is clean (`false`) in basis state `b`. -/
def AllZero (ws : List Wire) (b : BasisState) : Prop :=
  ∀ w ∈ ws, b w = false

/-- Lift an optional wire to a 0- or 1-element list for `Nodup` / frame assertions. -/
def optL (o : Option Wire) : List Wire :=
  match o with
  | none   => []
  | some w => [w]

/-- Read an optional wire as a `Bool` (`none ↦ false`). -/
def optBit (o : Option Wire) (b : BasisState) : Bool :=
  match o with
  | none   => false
  | some w => b w

/-- Read an optional wire as a `Nat` (`0` or `1`). -/
def optVal (o : Option Wire) (b : BasisState) : Nat :=
  (optBit o b).toNat

/-- Wires held by a KBC `List BankEntry`. -/
def keptWires (kept : List BankEntry) : List Wire :=
  kept.map BankEntry.kc

/-- Exact maximum register width coverable by `av` clean pool wires in KBC banking. -/
def kbcCap (av : Nat) : Nat :=
  av * (av + 1) / 2 + 1

/-- Structural layout invariant for KBC bank entries covering `[lo, hi)` ending with `avAfter` pool wires. -/
def KbcLayout : Nat → Nat → Nat → List BankEntry → Prop
  | lo, hi, avAfter, [] => lo < hi ∧ hi - lo - 1 ≤ avAfter
  | lo, hi, avAfter, e :: es =>
      e.pos = lo ∧ 1 ≤ e.bsz ∧ lo + e.bsz < hi ∧
      e.bsz - 1 ≤ avAfter + es.length ∧
      KbcLayout (lo + e.bsz) hi avAfter es

/-- Boolean parity of the `Z`/`CZ` correction polynomial `cs` on basis state `b`. -/
def corrEval : List Correction → BasisState → Bool
  | [], _ => false
  | .Z t :: cs, b => b t ^^ corrEval cs b
  | .CZ x y :: cs, b => (b x && b y) ^^ corrEval cs b

@[simp] theorem optL_none : optL none = [] := rfl
@[simp] theorem optL_some (w : Wire) : optL (some w) = [w] := rfl
@[simp] theorem optBit_none (b : BasisState) : optBit none b = false := rfl
@[simp] theorem optBit_some (w : Wire) (b : BasisState) : optBit (some w) b = b w := rfl
@[simp] theorem optVal_none (b : BasisState) : optVal none b = 0 := rfl
@[simp] theorem optVal_some (w : Wire) (b : BasisState) : optVal (some w) b = (b w).toNat := rfl

theorem optVal_le_one (o : Option Wire) (b : BasisState) : optVal o b ≤ 1 := by
  cases o with
  | none => simp [optVal]
  | some w => cases hv : b w <;> simp [optVal, hv]

theorem optBit_congr (o : Option Wire) (b1 b2 : BasisState)
    (h : ∀ w ∈ optL o, b1 w = b2 w) : optBit o b1 = optBit o b2 := by
  cases o with
  | none => rfl
  | some w => exact h w (by simp)

theorem optVal_congr (o : Option Wire) (b1 b2 : BasisState)
    (h : ∀ w ∈ optL o, b1 w = b2 w) : optVal o b1 = optVal o b2 := by
  simp only [optVal, optBit_congr o b1 b2 h]

@[simp] theorem keptWires_nil : keptWires [] = [] := rfl
@[simp] theorem keptWires_cons (e : BankEntry) (es : List BankEntry) :
    keptWires (e :: es) = e.kc :: keptWires es := rfl
@[simp] theorem keptWires_length (kept : List BankEntry) :
    (keptWires kept).length = kept.length := List.length_map _

theorem kbcCap_zero : kbcCap 0 = 1 := rfl
theorem kbcCap_step (av : Nat) (h : 1 ≤ av) : kbcCap av = av + kbcCap (av - 1) := by
  unfold kbcCap
  cases av with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by ring
    rw [h1, Nat.mul_add_div (by omega)]
    omega

theorem KbcLayout.mono {lo hi av1 av2 : Nat} {kept : List BankEntry}
    (h : KbcLayout lo hi av1 kept) (hle : av1 ≤ av2) : KbcLayout lo hi av2 kept := by
  induction kept generalizing lo with
  | nil =>
    simp only [KbcLayout] at h ⊢
    exact ⟨h.1, by omega⟩
  | cons e es ih =>
    obtain ⟨hpos, hbsz, hlt, hcap, hrest⟩ := h
    exact ⟨hpos, hbsz, hlt, by omega, ih hrest⟩

theorem KbcLayout.bounds {lo hi av : Nat} {kept : List BankEntry}
    (h : KbcLayout lo hi av kept) :
    lo < hi ∧ ∀ e ∈ kept, lo ≤ e.pos ∧ 1 ≤ e.bsz ∧ e.pos + e.bsz < hi := by
  induction kept generalizing lo with
  | nil => exact ⟨h.1, fun _ hm => by simp at hm⟩
  | cons e es ih =>
    obtain ⟨hpos, hbsz, hlt, _, hrest⟩ := h
    obtain ⟨_, hmem⟩ := ih hrest
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by omega, hbsz, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hmem x hx
      exact ⟨by omega, h2, h3⟩

/-! ## Section 2: `writeBit`, `Nodup`, `List.count`, `List.Perm`, and `AllZero` Lemmas -/

@[simp] theorem writeBit_self (b : BasisState) (w : Wire) (v : Bool) :
    writeBit b w v w = v := by
  unfold writeBit; exact Function.update_self w v b

theorem writeBit_of_ne (b : BasisState) {w q : Wire} (v : Bool) (h : q ≠ w) :
    writeBit b w v q = b q := by
  unfold writeBit; exact Function.update_of_ne h v b

theorem writeBit_same (b : BasisState) (w : Wire) (v1 v2 : Bool) :
    writeBit (writeBit b w v1) w v2 = writeBit b w v2 := by
  funext q
  by_cases h : q = w
  · subst h; simp
  · simp [writeBit_of_ne _ _ h]

theorem writeBit_comm (b : BasisState) {w1 w2 : Wire} (v1 v2 : Bool) (h : w1 ≠ w2) :
    writeBit (writeBit b w1 v1) w2 v2 = writeBit (writeBit b w2 v2) w1 v1 := by
  funext q
  by_cases h1 : q = w1
  · subst h1; simp [writeBit_of_ne _ _ h]
  · by_cases h2 : q = w2
    · subst h2; simp [writeBit_of_ne _ _ h.symm]
    · simp [writeBit_of_ne _ _ h1, writeBit_of_ne _ _ h2]

theorem writeBit_id (b : BasisState) (w : Wire) : writeBit b w (b w) = b := by
  funext q
  by_cases h : q = w
  · subst h; simp
  · simp [writeBit_of_ne _ _ h]

theorem nodup_of_count_le {l1 l2 : List Wire} (h : l1.Nodup)
    (hle : ∀ w, l2.count w ≤ l1.count w) : l2.Nodup :=
  List.nodup_iff_count.mpr (fun w => Nat.le_trans (hle w) (List.nodup_iff_count.mp h w))

theorem ne_of_nodup_count {l : List Wire} {a b : Wire} (h : l.Nodup)
    (hle : ∀ w, ([a, b] : List Wire).count w ≤ l.count w) : a ≠ b := by
  have hnd := nodup_of_count_le h hle
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  exact hnd.1

theorem not_mem_of_nodup_count {l sub : List Wire} {a : Wire} (h : l.Nodup)
    (hle : ∀ w, (a :: sub).count w ≤ l.count w) : a ∉ sub := by
  have hnd := nodup_of_count_le h hle
  exact (List.nodup_cons.mp hnd).1

theorem not_mem_of_nodup_append_left {l1 l2 : List Wire} (h : (l1 ++ l2).Nodup)
    {w : Wire} (hw : w ∈ l1) : w ∉ l2 := by
  intro hw2
  have hc := List.nodup_iff_count.mp h w
  have h1 : 0 < l1.count w := List.count_pos_iff.mpr hw
  have h2 : 0 < l2.count w := List.count_pos_iff.mpr hw2
  rw [List.count_append] at hc
  omega

theorem not_mem_of_nodup_append_right {l1 l2 : List Wire} (h : (l1 ++ l2).Nodup)
    {w : Wire} (hw : w ∈ l2) : w ∉ l1 :=
  fun hw1 => not_mem_of_nodup_append_left h hw1 hw

theorem count_cons_eq (a : Wire) (l : List Wire) (w : Wire) :
    (a :: l).count w = l.count w + (if a == w then 1 else 0) :=
  List.count_cons ..

theorem count_take_add_drop (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w + (l.drop k).count w = l.count w := by
  rw [← List.count_append, List.take_append_drop]

theorem count_take_le (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w ≤ l.count w := by
  have := count_take_add_drop l k w; omega

theorem count_drop_le (l : List Wire) (k : Nat) (w : Wire) :
    (l.drop k).count w ≤ l.count w := by
  have := count_take_add_drop l k w; omega

theorem count_tail_le (l : List Wire) (w : Wire) :
    l.tail.count w ≤ l.count w := by
  cases l with
  | nil => simp
  | cons x xs => simp only [List.tail_cons, count_cons_eq]; omega

theorem count_slice_le (l : List Wire) (lo hi : Nat) (w : Wire) :
    (slice l lo hi).count w ≤ l.count w := by
  unfold slice
  exact Nat.le_trans (count_take_le (l.drop lo) (hi - lo) w) (count_drop_le l lo w)

theorem count_slice_split (l : List Wire) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) (w : Wire) :
    (slice l lo mid).count w + (slice l mid hi).count w = (slice l lo hi).count w := by
  unfold slice
  have hsplit : (l.drop lo).take (hi - lo) =
      (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) := by
    have hdrop : l.drop mid = (l.drop lo).drop (mid - lo) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop]
    have hlen : hi - lo = (mid - lo) + (hi - mid) := by omega
    rw [hlen, List.take_add]
  rw [hsplit, List.count_append]

theorem count_headD_add_tail {l : List Wire} (hl : 0 < l.length) (w : Wire) :
    [l.headD 0].count w + l.tail.count w = l.count w := by
  cases l with
  | nil => simp at hl
  | cons x xs => simp [List.headD, count_cons_eq, Nat.add_comm]

theorem count_drop_headD_split {l : List Wire} {k : Nat} (hk : k < l.length) (w : Wire) :
    (l.take k).count w + [(l.drop k).headD 0].count w + (l.drop (k + 1)).count w = l.count w := by
  have h1 := count_take_add_drop l k w
  have hd_pos : 0 < (l.drop k).length := by simp; omega
  have h2 := count_headD_add_tail hd_pos w
  have htail : (l.drop k).tail = l.drop (k + 1) := by
    rw [← List.drop_one, List.drop_drop, Nat.add_comm]
  rw [htail] at h2
  omega

theorem AllZero.nil (b : BasisState) : AllZero [] b :=
  fun _ h => by simp at h

theorem AllZero.cons {w : Wire} {ws : List Wire} {b : BasisState}
    (hw : b w = false) (hws : AllZero ws b) : AllZero (w :: ws) b := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hw
  · exact hws q hq

theorem AllZero.append {l1 l2 : List Wire} {b : BasisState}
    (h1 : AllZero l1 b) (h2 : AllZero l2 b) : AllZero (l1 ++ l2) b := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact h1 q hq
  · exact h2 q hq

theorem AllZero.of_perm {l1 l2 : List Wire} {b : BasisState}
    (hp : List.Perm l1 l2) (h : AllZero l2 b) : AllZero l1 b :=
  fun q hq => h q (hp.subset hq)

theorem AllZero.of_subset {l1 l2 : List Wire} {b : BasisState}
    (hsub : ∀ w ∈ l1, w ∈ l2) (h : AllZero l2 b) : AllZero l1 b :=
  fun q hq => h q (hsub q hq)

theorem AllZero.congr {ws : List Wire} {b1 b2 : BasisState}
    (h : ∀ w ∈ ws, b2 w = b1 w) (h0 : AllZero ws b1) : AllZero ws b2 :=
  fun q hq => (h q hq).trans (h0 q hq)

theorem AllZero.of_count_le {l1 l2 : List Wire} {b : BasisState}
    (hle : ∀ w, l1.count w ≤ l2.count w) (h : AllZero l2 b) : AllZero l1 b := by
  intro q hq
  have hpos : 0 < l1.count q := List.count_pos_iff.mpr hq
  exact h q (List.count_pos_iff.mp (Nat.lt_of_lt_of_le hpos (hle q)))

theorem allZero_iff_regValue_zero (ws : List Wire) (b : BasisState) :
    AllZero ws b ↔ regValue ws b = 0 :=
  (regValue_zero ws b).symm

/-! ## Section 3: `slice` and `regValue` Arithmetic Lemmas -/

theorem slice_length (l : List Wire) (lo hi : Nat) :
    (slice l lo hi).length = min (l.length - lo) (hi - lo) := by
  simp [slice, List.length_take, List.length_drop, Nat.min_comm]

theorem slice_length_of_le (l : List Wire) (lo hi : Nat) (h : hi ≤ l.length) :
    (slice l lo hi).length = hi - lo := by
  rw [slice_length]; omega

theorem slice_eq_drop (l : List Wire) (lo hi : Nat) (h : l.length ≤ hi) :
    slice l lo hi = l.drop lo := by
  unfold slice
  exact List.take_of_length_le (by simp; omega)

theorem slice_split (l : List Wire) (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    slice l lo hi = slice l lo mid ++ slice l mid hi := by
  unfold slice
  have hdrop : l.drop mid = (l.drop lo).drop (mid - lo) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop]
  have hlen : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hlen, List.take_add]

theorem slice_zero_length (l : List Wire) : slice l 0 l.length = l := by
  simp [slice]

theorem regValue_nil_eq (b : BasisState) : regValue [] b = 0 := rfl

theorem regValue_cons_eq (w : Wire) (ws : List Wire) (b : BasisState) :
    regValue (w :: ws) b = (b w).toNat + 2 * regValue ws b := by
  change (if b w then 1 else 0) + 2 * regValue ws b = (b w).toNat + 2 * regValue ws b
  cases b w <;> rfl

theorem regValue_singleton_eq (w : Wire) (b : BasisState) :
    regValue [w] b = (b w).toNat := by
  rw [regValue_cons_eq, regValue_nil_eq]; omega

theorem regValue_append_eq (l1 l2 : List Wire) (b : BasisState) :
    regValue (l1 ++ l2) b = regValue l1 b + 2 ^ l1.length * regValue l2 b := by
  induction l1 with
  | nil => simp [regValue_nil_eq]
  | cons w ws ih =>
    simp only [List.cons_append, List.length_cons, regValue_cons_eq, ih, Nat.pow_succ]
    ring

theorem regValue_take_eq (r : List Wire) (n : Nat) (b : BasisState) :
    regValue (r.take n) b = regValue r b % 2 ^ n := by
  by_cases h : n ≤ r.length
  · have hsplit : r = r.take n ++ r.drop n := (List.take_append_drop n r).symm
    conv_rhs => rw [hsplit, regValue_append_eq]
    have hlen : (r.take n).length = n := by simp [h]
    rw [hlen, Nat.add_mul_mod_self_left]
    exact (Nat.mod_eq_of_lt (by simpa [hlen] using regValue_lt (r.take n) b)).symm
  · have hgt : r.length ≤ n := by omega
    rw [List.take_of_length_le hgt]
    have hlt : regValue r b < 2 ^ n :=
      Nat.lt_of_lt_of_le (regValue_lt r b) (Nat.pow_le_pow_right (by omega) hgt)
    exact (Nat.mod_eq_of_lt hlt).symm

theorem regValue_drop_eq (r : List Wire) (n : Nat) (b : BasisState) :
    regValue (r.drop n) b = regValue r b / 2 ^ n := by
  by_cases h : n ≤ r.length
  · have hsplit : r = r.take n ++ r.drop n := (List.take_append_drop n r).symm
    conv_rhs => rw [hsplit, regValue_append_eq]
    have hlen : (r.take n).length = n := by simp [h]
    have hlt : regValue (r.take n) b < 2 ^ n := by simpa [hlen] using regValue_lt (r.take n) b
    rw [hlen, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have hgt : r.length ≤ n := by omega
    rw [List.drop_eq_nil_of_le hgt, regValue_nil_eq]
    have hlt : regValue r b < 2 ^ n :=
      Nat.lt_of_lt_of_le (regValue_lt r b) (Nat.pow_le_pow_right (by omega) hgt)
    exact (Nat.div_eq_of_lt hlt).symm

theorem regValue_slice_eq (r : List Wire) (lo hi : Nat) (b : BasisState) :
    regValue (slice r lo hi) b = (regValue r b / 2 ^ lo) % 2 ^ (hi - lo) := by
  unfold slice
  rw [regValue_take_eq, regValue_drop_eq]

theorem regValue_tail_eq (r : List Wire) (b : BasisState) :
    regValue r.tail b = regValue r b / 2 := by
  cases r with
  | nil => simp [regValue]
  | cons w ws =>
    rw [List.tail_cons, regValue_cons_eq]
    cases b w
    · simp
    · simp; omega

theorem regValue_headD_tail {r : List Wire} (hr : 0 < r.length) (b : BasisState) :
    regValue r b = (b (r.headD 0)).toNat + 2 * regValue r.tail b := by
  cases r with
  | nil => simp at hr
  | cons w ws => exact regValue_cons_eq w ws b

theorem regValue_getElem_toNat (r : List Wire) (i : Nat) (hi : i < r.length) (b : BasisState) :
    (b r[i]).toNat = (regValue r b / 2 ^ i) % 2 := by
  have h := regValue_bit r i 0 b hi
  rw [List.getD_eq_getElem r 0 hi] at h
  exact h

theorem regValue_getElem_eq (r : List Wire) (i : Nat) (hi : i < r.length) (b : BasisState) :
    b r[i] = decide ((regValue r b / 2 ^ i) % 2 = 1) := by
  have h := regValue_getElem_toNat r i hi b
  cases hv : b r[i] <;> simp [hv] at h ⊢ <;> omega

theorem regValue_eq_of_bits {r : List Wire} {b : BasisState} {v : Nat} (hv : v < 2 ^ r.length)
    (hbits : ∀ i (hi : i < r.length), (b r[i]).toNat = (v / 2 ^ i) % 2) :
    regValue r b = v := by
  induction r generalizing v with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hv
    have : v = 0 := by omega
    subst this; rfl
  | cons w ws ih =>
    rw [regValue_cons_eq]
    have h0 := hbits 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.pow_zero, Nat.div_one] at h0
    have hlt : v / 2 < 2 ^ ws.length := by
      simp only [List.length_cons, Nat.pow_succ] at hv; omega
    have hrest : regValue ws b = v / 2 := ih hlt (fun i hi => by
      have hi' := hbits (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2,
        ← Nat.div_div_eq_div_mul] at hi'
      exact hi')
    rw [h0, hrest]
    omega

theorem regValue_eq_iff_getElem (r : List Wire) (b1 b2 : BasisState) :
    regValue r b1 = regValue r b2 ↔ ∀ i (hi : i < r.length), b1 r[i] = b2 r[i] := by
  rw [regValue_eq_iff]
  constructor
  · intro h i hi; exact h r[i] (List.getElem_mem hi)
  · intro h w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact h i hi

/-! ## Section 4: Pool Operations (`alloc`, `release`, `grow`, `shrinkTop`, `rshiftRelease`, `lshiftAlloc`) -/

theorem alloc_perm (n : Nat) (pool : Pool) (hn : n ≤ pool.length) :
    (alloc n pool).1.length = n ∧
    (alloc n pool).2.length = pool.length - n ∧
    List.Perm ((alloc n pool).1 ++ (alloc n pool).2) pool := by
  refine ⟨?_, ?_, ?_⟩
  · simp [alloc, hn]
  · simp [alloc]
  · simp [alloc, List.take_append_drop]

theorem alloc1_perm (pool : Pool) (hn : 1 ≤ pool.length) :
    (alloc1 pool).2.length = pool.length - 1 ∧
    List.Perm ((alloc1 pool).1 :: (alloc1 pool).2) pool := by
  cases pool with
  | nil => simp at hn
  | cons w rest => exact ⟨by simp [alloc1], List.Perm.refl _⟩

theorem alloc2_perm (pool : Pool) (hn : 2 ≤ pool.length) :
    (alloc2 pool).2.2.length = pool.length - 2 ∧
    List.Perm [(alloc2 pool).1, (alloc2 pool).2.1] ((alloc2 pool).1 :: [(alloc2 pool).2.1]) ∧
    List.Perm ((alloc2 pool).1 :: (alloc2 pool).2.1 :: (alloc2 pool).2.2) pool := by
  rcases pool with _ | ⟨w0, _ | ⟨w1, rest⟩⟩ <;> try (simp at hn; done)
  exact ⟨by simp [alloc2, alloc1], List.Perm.refl _, List.Perm.refl _⟩

theorem alloc3_perm (pool : Pool) (hn : 3 ≤ pool.length) :
    (alloc3 pool).2.2.2.length = pool.length - 3 ∧
    List.Perm ((alloc3 pool).1 :: (alloc3 pool).2.1 :: (alloc3 pool).2.2.1 :: (alloc3 pool).2.2.2) pool := by
  rcases pool with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, rest⟩⟩⟩ <;> try (simp at hn; done)
  exact ⟨by simp [alloc3, alloc1], List.Perm.refl _⟩

theorem alloc5_perm (pool : Pool) (hn : 5 ≤ pool.length) :
    (alloc5 pool).2.2.2.2.2.length = pool.length - 5 ∧
    List.Perm
      ((alloc5 pool).1 :: (alloc5 pool).2.1 :: (alloc5 pool).2.2.1 ::
       (alloc5 pool).2.2.2.1 :: (alloc5 pool).2.2.2.2.1 :: (alloc5 pool).2.2.2.2.2) pool := by
  rcases pool with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, rest⟩⟩⟩⟩⟩ <;> try (simp at hn; done)
  exact ⟨by simp [alloc5, alloc1], List.Perm.refl _⟩

theorem release_perm (ws : List Wire) (pool : Pool) :
    (release ws pool).length = ws.length + pool.length ∧
    List.Perm (release ws pool) (ws ++ pool) := by
  refine ⟨by simp [release], ?_⟩
  exact (List.reverse_perm ws).append_right pool

theorem release1_perm (w : Wire) (pool : Pool) :
    (release1 w pool).length = pool.length + 1 ∧
    List.Perm (release1 w pool) (w :: pool) :=
  ⟨by simp [release1], List.Perm.refl _⟩

theorem grow_perm (reg : List Wire) (d : Nat) (pool : Pool) (hd : d ≤ pool.length) :
    (grow reg d pool).1.length = reg.length + d ∧
    (grow reg d pool).2.length = pool.length - d ∧
    List.Perm ((grow reg d pool).1 ++ (grow reg d pool).2) (reg ++ pool) := by
  unfold grow
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := alloc_perm d pool hd
    refine ⟨by simp [h1], h2, ?_⟩
    rw [List.append_assoc]
    exact h3.append_left reg

theorem regValue_grow_zero (reg : List Wire) (d : Nat) (pool : Pool)
    (b : BasisState) (hpool : AllZero pool b) :
    regValue (grow reg d pool).1 b = regValue reg b := by
  unfold grow
  by_cases h0 : d = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, alloc, regValue_append_eq]
    have hzero : regValue (pool.take d) b = 0 :=
      (regValue_zero _ _).mpr (fun w hw => hpool w (List.mem_of_mem_take hw))
    rw [hzero, Nat.mul_zero, Nat.add_zero]

theorem shrinkTop_perm (reg : List Wire) (d : Nat) (pool : Pool) (hd : d ≤ reg.length) :
    (shrinkTop reg d pool).1.length = reg.length - d ∧
    (shrinkTop reg d pool).2.length = pool.length + d ∧
    List.Perm ((shrinkTop reg d pool).1 ++ (shrinkTop reg d pool).2) (reg ++ pool) := by
  unfold shrinkTop
  by_cases h0 : d = 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    refine ⟨by simp, by simp [release]; omega, ?_⟩
    have hr := (release_perm (reg.drop (reg.length - d)) pool).2
    have h1 := hr.append_left (reg.take (reg.length - d))
    rw [← List.append_assoc, List.take_append_drop] at h1
    exact h1

theorem regValue_shrinkTop (reg : List Wire) (d : Nat) (pool : Pool) (hd : d ≤ reg.length)
    (b : BasisState) (hhi : regValue reg b < 2 ^ (reg.length - d)) :
    regValue (shrinkTop reg d pool).1 b = regValue reg b ∧
    AllZero (reg.drop (reg.length - d)) b := by
  unfold shrinkTop
  by_cases h0 : d = 0
  · subst h0
    simp [AllZero.nil]
  · simp only [h0, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [regValue_take_eq, Nat.mod_eq_of_lt hhi]
    · rw [allZero_iff_regValue_zero, regValue_drop_eq]
      exact Nat.div_eq_of_lt hhi

theorem rshiftRelease_perm (reg : List Wire) (k : Nat) (pool : Pool) (hk : k ≤ reg.length) :
    (rshiftRelease reg k pool).1.length = reg.length - k ∧
    (rshiftRelease reg k pool).2.length = pool.length + k ∧
    List.Perm ((rshiftRelease reg k pool).1 ++ (rshiftRelease reg k pool).2) (reg ++ pool) := by
  unfold rshiftRelease
  refine ⟨by simp, by simp [release, hk]; omega, ?_⟩
  have h1 := (release_perm (reg.take k) pool).2.append_left (reg.drop k)
  have h2 : List.Perm (reg.drop k ++ (reg.take k ++ pool)) ((reg.take k ++ reg.drop k) ++ pool) := by
    rw [← List.append_assoc]
    exact (List.perm_append_comm).append_right pool
  rw [List.take_append_drop] at h2
  exact h1.trans h2

theorem regValue_rshiftRelease (reg : List Wire) (k : Nat) (pool : Pool)
    (b : BasisState) (hlo : regValue reg b % 2 ^ k = 0) :
    regValue (rshiftRelease reg k pool).1 b = regValue reg b / 2 ^ k ∧
    AllZero (reg.take k) b := by
  unfold rshiftRelease
  exact ⟨regValue_drop_eq reg k b, by rw [allZero_iff_regValue_zero, regValue_take_eq, hlo]⟩

theorem lshiftAlloc_perm (reg : List Wire) (k : Nat) (pool : Pool) (hk : k ≤ pool.length) :
    (lshiftAlloc reg k pool).1.length = reg.length + k ∧
    (lshiftAlloc reg k pool).2.length = pool.length - k ∧
    List.Perm ((lshiftAlloc reg k pool).1 ++ (lshiftAlloc reg k pool).2) (reg ++ pool) := by
  unfold lshiftAlloc
  obtain ⟨h1, h2, h3⟩ := alloc_perm k pool hk
  refine ⟨by simp [h1]; omega, h2, ?_⟩
  have hmid : List.Perm (((alloc k pool).1 ++ reg) ++ (alloc k pool).2)
      (reg ++ ((alloc k pool).1 ++ (alloc k pool).2)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  exact hmid.trans (h3.append_left reg)

theorem regValue_lshiftAlloc_zero (reg : List Wire) (k : Nat) (pool : Pool) (hk : k ≤ pool.length)
    (b : BasisState) (hpool : AllZero pool b) :
    regValue (lshiftAlloc reg k pool).1 b = 2 ^ k * regValue reg b := by
  unfold lshiftAlloc
  simp only [alloc, regValue_append_eq]
  have hzero : regValue (pool.take k) b = 0 :=
    (regValue_zero _ _).mpr (fun w hw => hpool w (List.mem_of_mem_take hw))
  have hlen : (pool.take k).length = k := by simp [hk]
  rw [hzero, hlen, Nat.zero_add]

/-! ## Section 5: Single-Gate `run` Lemmas and Universal `measureX` Peel Lemmas -/

@[simp] theorem run_nil (s : State) (m : List Bool) : run [] m s = s := rfl

theorem run_X (t : Wire) (s : State) (m : List Bool) :
    run [.X t] m s = ⟨s.phase, writeBit s.basis t (!s.basis t)⟩ := rfl

theorem run_CX (c t : Wire) (s : State) (m : List Bool) :
    run [.CX c t] m s = ⟨s.phase, writeBit s.basis t (s.basis t ^^ s.basis c)⟩ := rfl

theorem run_CCX (a b t : Wire) (s : State) (m : List Bool) :
    run [.CCX a b t] m s =
      ⟨s.phase, writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩ := rfl

theorem correct_eq_corrEval (cs : List Correction) (s : State) :
    correct cs s = ⟨s.phase ^^ corrEval cs s.basis, s.basis⟩ := by
  induction cs generalizing s with
  | nil =>
    cases s; simp [correct, corrEval]
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [correct, corrEval]
      rw [ih]
      simp only [Bool.xor_assoc]
    | CZ x y =>
      simp only [correct, corrEval]
      rw [ih]
      simp only [Bool.xor_assoc]

/-- **Universal `0-T` `measureX` Uncomputation Peel Lemma**:
    For ANY correction list `cs` whose parity on the zeroed state equals `s.basis co`,
    measuring `co` in the X-basis clears `co` to `false` with exact phase preservation for EVERY tape `m`! -/
theorem measureX_peel (co : Wire) (cs : List Correction) (s : State) (m : List Bool)
    (hco : s.basis co = corrEval cs (writeBit s.basis co false)) :
    run [.measureX co [] cs] m s = ⟨s.phase, writeBit s.basis co false⟩ := by
  simp only [run, measureAndCorrect]
  cases m.headD false
  · simp [correct]
  · simp only [↓reduceIte, Bool.true_and, correct_eq_corrEval, ← hco,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Shape 1: `[.measureX co [] []]` when `co = false` (`borrowChainRev0T` vacuous step). -/
theorem measureX_zero_peel (co : Wire) (s : State) (m : List Bool)
    (hco : s.basis co = false) :
    run [.measureX co [] []] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [] s m (by simp [corrEval, hco])

/-- Shape 2: `[.measureX co [] [.Z a]]` when `co = a` (`borrowChainRev0T`, `carryMeas2km1`). -/
theorem measureX_Z_peel (a co : Wire) (ha : a ≠ co) (s : State) (m : List Bool)
    (hco : s.basis co = s.basis a) :
    run [.measureX co [] [.Z a]] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.Z a] s m (by simp [corrEval, writeBit_of_ne _ _ ha, hco])

/-- Shape 3: `[.measureX co [] [.CZ a b]]` when `co = a && b`
    (`addGidney`, `uncompOopCarries`, `exactDiv2kp1`, `row0AndChain`, `andChainFlat`, `dec1BankFwd`,
     `uncompDec1Bout`, `addFlagConstK`, `carryOutFlagConstK`, `carry977Loop`, `carryOut3Bit`). -/
theorem measureX_and_peel' (a b co : Wire) (ha : a ≠ co) (hb : b ≠ co)
    (s : State) (m : List Bool) (hco : s.basis co = (s.basis a && s.basis b)) :
    run [.measureX co [] [.CZ a b]] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.CZ a b] s m (by
    simp [corrEval, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, hco])

/-- Shape 4: `[.measureX co [] [.Z a, .CZ a b]]` when `co = a && !b` (`absDiffNegCarryRev0T`, `carryMeas2km1`). -/
theorem measureX_andNot_peel (a b co : Wire) (ha : a ≠ co) (hb : b ≠ co)
    (s : State) (m : List Bool) (hco : s.basis co = (s.basis a && !s.basis b)) :
    run [.measureX co [] [.Z a, .CZ a b]] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.Z a, .CZ a b] s m (by
    simp only [corrEval, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, hco]
    cases s.basis a <;> cases s.basis b <;> rfl)

/-- Shape 5: `[.measureX co [] [.Z b, .CZ a b]]` when `co = !a && b` (`borrowChainRev0T`). -/
theorem measureX_notAnd_peel (a b co : Wire) (ha : a ≠ co) (hb : b ≠ co)
    (s : State) (m : List Bool) (hco : s.basis co = (!s.basis a && s.basis b)) :
    run [.measureX co [] [.Z b, .CZ a b]] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.Z b, .CZ a b] s m (by
    simp only [corrEval, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, hco]
    cases s.basis a <;> cases s.basis b <;> rfl)

/-- Shape 6: `[.measureX co [] [.Z a, .Z b, .CZ a b]]` when `co = a || b`
    (`borrowChainRev0T`, `carryMeas2km1`, `carry977Loop`). -/
theorem measureX_or_peel (a b co : Wire) (ha : a ≠ co) (hb : b ≠ co)
    (s : State) (m : List Bool) (hco : s.basis co = (s.basis a || s.basis b)) :
    run [.measureX co [] [.Z a, .Z b, .CZ a b]] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.Z a, .Z b, .CZ a b] s m (by
    simp only [corrEval, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, hco]
    cases s.basis a <;> cases s.basis b <;> rfl)

/-- Shape 7: `[.measureX co [] [.CZ a b, .CZ ci b]]` when `co = (a ^^ ci) && b`
    (Gidney uncompute in `addGidney`, `clearRowInner`, `addFlagConstK`). -/
theorem measureX_xor_and_peel (a b ci co : Wire) (ha : a ≠ co) (hb : b ≠ co) (hc : ci ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = ((s.basis a ^^ s.basis ci) && s.basis b)) :
    run [.measureX co [] [.CZ a b, .CZ ci b]] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.CZ a b, .CZ ci b] s m (by
    simp only [corrEval, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, writeBit_of_ne _ _ hc, hco]
    cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl)

/-- Shape 8: `[.measureX co [] [.CZ a b, .CZ a ci, .CZ b ci]]` when `co = maj3 a b ci`
    (`uncompOopCarries`, `exactDiv2kp1`, `clearRowInner`, `carryOutFlagConstK`, `carryOut3Bit`). -/
theorem measureX_maj_peel' (a b ci co : Wire) (ha : a ≠ co) (hb : b ≠ co) (hc : ci ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = maj3 (s.basis a) (s.basis b) (s.basis ci)) :
    run [.measureX co [] [.CZ a b, .CZ a ci, .CZ b ci]] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.CZ a b, .CZ a ci, .CZ b ci] s m (by
    simp only [corrEval, maj3, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, writeBit_of_ne _ _ hc, hco]
    cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl)

/-- Shape 9: `[.measureX co [] [.Z b, .CZ a b, .Z bi, .CZ a bi, .CZ b bi]]` when `co = maj3 (!a) b bi`
    (`borrowChainRev0T`). -/
theorem measureX_borrow_peel (a b bi co : Wire) (ha : a ≠ co) (hb : b ≠ co) (hbi : bi ≠ co)
    (s : State) (m : List Bool)
    (hco : s.basis co = maj3 (!s.basis a) (s.basis b) (s.basis bi)) :
    run [.measureX co [] [.Z b, .CZ a b, .Z bi, .CZ a bi, .CZ b bi]] m s =
      ⟨s.phase, writeBit s.basis co false⟩ :=
  measureX_peel co [.Z b, .CZ a b, .Z bi, .CZ a bi, .CZ b bi] s m (by
    simp only [corrEval, maj3, writeBit_of_ne _ _ ha, writeBit_of_ne _ _ hb, writeBit_of_ne _ _ hbi, hco]
    cases s.basis a <;> cases s.basis b <;> cases s.basis bi <;> rfl)

/-- Shape 10: `[.measureX wNext [] [.Z w, .CZ w r, .CZ w c0]]` when `wNext = w && !(r ^^ c0)`
    (`row0ClearMeasAcc`). -/
theorem measureX_row0_peel (w r c0 wNext : Wire)
    (hw : w ≠ wNext) (hr : r ≠ wNext) (hc : c0 ≠ wNext)
    (s : State) (m : List Bool)
    (hco : s.basis wNext = (s.basis w && !(s.basis r ^^ s.basis c0))) :
    run [.measureX wNext [] [.Z w, .CZ w r, .CZ w c0]] m s =
      ⟨s.phase, writeBit s.basis wNext false⟩ :=
  measureX_peel wNext [.Z w, .CZ w r, .CZ w c0] s m (by
    simp only [corrEval, writeBit_of_ne _ _ hw, writeBit_of_ne _ _ hr, writeBit_of_ne _ _ hc, hco]
    cases s.basis w <;> cases s.basis r <;> cases s.basis c0 <;> rfl)

end ECDSAAdd.Entrant.W4_Toom4_Sem
end


section
-- Section: W4_Toom4_Arith7

/-!
# `W4_Toom4_Arith7`: Pure `Nat`/`Int` Arithmetic, Range Bounds, Exact Divisibilities & Fold Identities for Toom-4 Section 7

Zero gate unfolding, zero `sorry`, zero `decide +kernel`, strict `-s 6144 -DwarningAsError=true`.
Every `omega` runs in a clean local context free of large-modulus `/` or `%` hypotheses,
keeping total compile + kernel replay under `~5s`.
-/

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 200000
set_option exponentiation.threshold 512
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Toom4_Arith7

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant.W4_Toom4_Square

/-- Secp256k1 reduction constant `C = 2^32 + 977 = 2^256 - p`. -/
abbrev secpC : Nat := 2 ^ 32 + 977

theorem secpC_add_p : p + secpC = 2 ^ 256 := secp256k1_two_pow_256_eq.symm
theorem secpC_decomp : (secpC : Int) = 2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1 := by norm_num [secpC]
theorem secpC_lt_2_33 : secpC < 2 ^ 33 := by norm_num [secpC]
theorem secpC_succ_lt_2_33 : secpC + 1 < 2 ^ 33 := by norm_num [secpC]
theorem secpC_sq_lt_2_65 : secpC * secpC < 2 ^ 65 := by norm_num [secpC]
theorem secpC_mul_succ_lt_2_65 : secpC * (secpC + 1) < 2 ^ 65 := by norm_num [secpC]
theorem secpC_sq_add_lt_2_65 : secpC * secpC + secpC < 2 ^ 65 := by norm_num [secpC]
theorem secpC_mul_succ_add_c_lt_2_65 : secpC * (secpC + 1) + secpC < 2 ^ 65 := by norm_num [secpC]
theorem two_65_lt_p : 2 ^ 65 < p := by norm_num [p]
theorem two_256_lt_two_p : 2 ^ 256 < 2 * p := by norm_num [p]
theorem p_pos : 0 < p := by norm_num [p]

private theorem mul_self_lt_of_lt {a b : Nat} (h : a < b) : a * a < b * b :=
  Nat.mul_lt_mul_of_lt_of_lt h h

private theorem div_mod_eq (a b : Nat) : a = a % b + (a / b) * b := by
  rw [Nat.mul_comm]; exact (Nat.mod_add_div a b).symm

private theorem div_lt_of_lt_mul {a b c : Nat} (hb : 0 < b) (h : a < c * b) : a / b < c :=
  (Nat.div_lt_iff_lt_mul hb).mpr h

private theorem div_le_one_of_lt {a b : Nat} (hb : 0 < b) (h : a < 2 * b) : a / b ≤ 1 :=
  Nat.lt_succ_iff.mp (div_lt_of_lt_mul hb h)

private theorem add_lt_of_le_lt {a b A B C : Nat} (ha : a ≤ A) (hb : b < B) (h : A + B ≤ C) :
    a + b < C := by
  omega

private theorem sub_pow2_div_mod2 {N i d : Nat} (hi : i < N) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ i) :
    ((2 ^ N - d) / 2 ^ i) % 2 = 1 := by
  have h1 : 1 ≤ N - i := by omega
  have hpow : 2 ^ N = 2 ^ (N - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
  have h2pow : 2 ≤ 2 ^ (N - i) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N - i) := Nat.pow_le_pow_right (by decide) h1
  have hsplit : 2 ^ N - d = (2 ^ i - d) + (2 ^ (N - i) - 1) * 2 ^ i := by
    have hle1 : d ≤ 2 ^ i := le_of_lt hd2
    have hle2 : 1 ≤ 2 ^ (N - i) := by omega
    have hle3 : d ≤ 2 ^ N := le_trans hle1 (by rw [hpow]; exact Nat.le_mul_of_pos_left _ (by omega))
    have hpowZ : (2 : Int) ^ N = (2 : Int) ^ (N - i) * (2 : Int) ^ i := by exact_mod_cast hpow
    zify [hle1, hle2, hle3]
    rw [hpowZ]; ring
  rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
    Nat.div_eq_of_lt (show 2 ^ i - d < 2 ^ i by omega), Nat.zero_add]
  have heven : 2 ^ (N - i) % 2 = 0 := by
    have : 2 ^ (N - i) = 2 * 2 ^ (N - i - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [this]; exact Nat.mul_mod_right 2 _
  have hpos : 1 ≤ 2 ^ (N - i) := by omega
  generalize 2 ^ (N - i) = P at heven hpos
  omega

/-! ## Section 1: Limb Decomposition & Stage 1 (`Leaves`) Bounds -/

private theorem odd_limb_comb (M a b c d q1 q2 : Nat)
    (d1 : M = a + q1 * 2 ^ 63) (d2 : q1 = b + q2 * 2 ^ 64) (d3 : q2 = c + d * 2 ^ 64) :
    2 * M + 1 = (2 * a + 1) + b * 2 ^ 64 + c * 2 ^ 128 + d * 2 ^ 192 := by
  rw [d1, d2, d3]; ring

theorem odd_limb_decomp (M : Nat) (hM : M < 2 ^ 255) :
    let y0r := M % 2 ^ 63
    let y1  := (M / 2 ^ 63) % 2 ^ 64
    let y2  := (M / 2 ^ 127) % 2 ^ 64
    let y3  := M / 2 ^ 191
    let y0  := 2 * y0r + 1
    y0r < 2 ^ 63 ∧ y0 < 2 ^ 64 ∧ y1 < 2 ^ 64 ∧ y2 < 2 ^ 64 ∧ y3 < 2 ^ 64 ∧
    2 * M + 1 = y0 + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192 := by
  dsimp only
  have h0 : M % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  have h1 : (M / 2 ^ 63) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have h2 : (M / 2 ^ 127) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have h3 : M / 2 ^ 191 < 2 ^ 64 :=
    div_lt_of_lt_mul (by positivity) (by rw [show 2 ^ 64 * 2 ^ 191 = 2 ^ 255 by norm_num]; exact hM)
  have d1 : M = M % 2 ^ 63 + (M / 2 ^ 63) * 2 ^ 63 := div_mod_eq M (2 ^ 63)
  have d2 : M / 2 ^ 63 = (M / 2 ^ 63) % 2 ^ 64 + (M / 2 ^ 127) * 2 ^ 64 := by
    have := div_mod_eq (M / 2 ^ 63) (2 ^ 64)
    rwa [Nat.div_div_eq_div_mul, show 2 ^ 63 * 2 ^ 64 = 2 ^ 127 by norm_num] at this
  have d3 : M / 2 ^ 127 = (M / 2 ^ 127) % 2 ^ 64 + (M / 2 ^ 191) * 2 ^ 64 := by
    have := div_mod_eq (M / 2 ^ 127) (2 ^ 64)
    rwa [Nat.div_div_eq_div_mul, show 2 ^ 127 * 2 ^ 64 = 2 ^ 191 by norm_num] at this
  have hy0 : 2 * (M % 2 ^ 63) + 1 < 2 ^ 64 := by
    have : ∀ a : Nat, a < 2 ^ 63 → 2 * a + 1 < 2 ^ 64 := fun _ _ => by omega
    exact this _ h0
  exact ⟨h0, hy0, h1, h2, h3, odd_limb_comb M _ _ _ _ _ _ d1 d2 d3⟩

theorem leaf_r0_props (y0r : Nat) (hy0r : y0r < 2 ^ 63) :
    let y0 := 2 * y0r + 1
    let r0 := y0 * y0
    let r0Hi := (y0r * y0r + y0r) / 2
    r0Hi < 2 ^ 125 ∧ r0 = 1 + 8 * r0Hi ∧ r0 < 2 ^ 128 := by
  dsimp only
  have hev : 2 ∣ (y0r * y0r + y0r) := by
    have := oddLeaf_even_sq_add y0r
    rwa [pow_two] at this
  obtain ⟨q, hq⟩ := hev
  have hdiv : (y0r * y0r + y0r) / 2 = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by decide)
  have hsq : (2 * y0r + 1) * (2 * y0r + 1) = 1 + 8 * q := by
    calc (2 * y0r + 1) * (2 * y0r + 1) = 1 + 4 * (y0r * y0r + y0r) := by ring
      _ = 1 + 4 * (2 * q) := by rw [hq]
      _ = 1 + 8 * q := by ring
  have hlt : (2 * y0r + 1) * (2 * y0r + 1) < 2 ^ 128 :=
    lt_of_lt_of_le (mul_self_lt_of_lt (show 2 * y0r + 1 < 2 ^ 64 by omega)) (by norm_num)
  have hq_lt : q < 2 ^ 125 := by
    have : 1 + 8 * q < 2 ^ 128 := by rw [← hsq]; exact hlt
    omega
  rw [hdiv]
  exact ⟨hq_lt, hsq, hlt⟩

theorem leaf_r6_props (y3 : Nat) (hy3 : y3 < 2 ^ 64) :
    let r6 := y3 * y3
    let r6Hi := r6 / 4
    r6 < 2 ^ 128 ∧ r6Hi < 2 ^ 126 ∧ r6 % 2 = y3 % 2 ∧ (r6 / 2) % 2 = 0 ∧
    r6 = y3 % 2 + 4 * r6Hi := by
  dsimp only
  have hsq_lt : y3 * y3 < 2 ^ 128 := lt_of_lt_of_le (mul_self_lt_of_lt hy3) (by norm_num)
  have hdiv_lt : y3 * y3 / 4 < 2 ^ 126 :=
    div_lt_of_lt_mul (by decide) (by rw [show 2 ^ 126 * 4 = 2 ^ 128 by norm_num]; exact hsq_lt)
  have hd : y3 = y3 % 2 + (y3 / 2) * 2 := div_mod_eq y3 2
  rcases Nat.mod_two_eq_zero_or_one y3 with h0 | h1
  · have hy : y3 = 2 * (y3 / 2) := by rw [h0] at hd; omega
    have hsq : y3 * y3 = 4 * ((y3 / 2) * (y3 / 2)) := by
      have : y3 * y3 = (2 * (y3 / 2)) * (2 * (y3 / 2)) := by rw [← hy]
      rw [this]; ring
    rw [hsq, h0]
    refine ⟨by rw [← hsq]; exact hsq_lt, by rw [← hsq]; exact hdiv_lt, by omega, ?_, ?_⟩
    · have : 4 * (y3 / 2 * (y3 / 2)) / 2 = 2 * (y3 / 2 * (y3 / 2)) := by omega
      rw [this]; exact Nat.mul_mod_right 2 _
    · rw [Nat.mul_div_cancel_left _ (by decide)]; omega
  · have hy : y3 = 2 * (y3 / 2) + 1 := by rw [h1] at hd; omega
    have hsq : y3 * y3 = 4 * ((y3 / 2) * (y3 / 2) + y3 / 2) + 1 := by
      have : y3 * y3 = (2 * (y3 / 2) + 1) * (2 * (y3 / 2) + 1) := by rw [← hy]
      rw [this]; ring
    rw [hsq, h1]
    refine ⟨by rw [← hsq]; exact hsq_lt, by rw [← hsq]; exact hdiv_lt, by omega, ?_, ?_⟩
    · have : (4 * (y3 / 2 * (y3 / 2) + y3 / 2) + 1) / 2 = 2 * (y3 / 2 * (y3 / 2) + y3 / 2) := by omega
      rw [this]; exact Nat.mul_mod_right 2 _
    · have : (4 * (y3 / 2 * (y3 / 2) + y3 / 2) + 1) / 4 = y3 / 2 * (y3 / 2) + y3 / 2 := by omega
      rw [this]; omega

private theorem natAbs_odd_sub_even (a b : Nat) :
    Int.natAbs (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) % 2 = 1 := by
  by_cases h : 2 * b ≤ 2 * a + 1
  · have : Int.natAbs (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) = 2 * a + 1 - 2 * b := by omega
    rw [this]; omega
  · have : Int.natAbs (((2 * a + 1 : Nat) : Int) - 2 * (b : Int)) = 2 * b - (2 * a + 1) := by omega
    rw [this]; omega

private theorem natAbs_sub_lt_of_lt {a b B : Nat} (ha : a < B) (hb : b < B) :
    Int.natAbs ((a : Int) - (b : Int)) < B := by
  omega

theorem leaf_eval_bounds (y0r y1 y2 y3 : Nat)
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64) :
    let y0 := 2 * y0r + 1
    let t0 := y0 + y2
    let t1 := y1 + y3
    let gP1 := t0 + t1
    let gM1 := Int.natAbs ((t0 : Int) - t1)
    let v0 := y2 + 4 * y0
    let v1 := y3 + 4 * y1
    let gHalf := v1 + 2 * v0
    let u0 := y0 + 4 * y2
    let u0Hi := y0r + 2 * y2
    let u1 := y1 + 4 * y3
    let gP2r := u0Hi + u1
    let gM2r := (Int.natAbs ((u0 : Int) - 2 * u1) - 1) / 2
    t0 < 2 ^ 65 ∧ t1 < 2 ^ 65 ∧ gP1 < 2 ^ 66 ∧ gP1 * gP1 < 2 ^ 132 ∧
    gM1 < 2 ^ 65 ∧ gM1 * gM1 < 2 ^ 130 ∧
    v0 < 2 ^ 67 ∧ v1 < 2 ^ 67 ∧ gHalf < 2 ^ 68 ∧ gHalf = 8 * y0 + 4 * y1 + 2 * y2 + y3 ∧
    gHalf * gHalf < 2 ^ 136 ∧
    u0 < 2 ^ 67 ∧ u0 = 2 * u0Hi + 1 ∧ u0Hi < 2 ^ 66 ∧ u1 < 2 ^ 67 ∧
    gP2r < 2 ^ 67 ∧ 2 * gP2r + 1 = y0 + 2 * y1 + 4 * y2 + 8 * y3 ∧
    (2 * gP2r + 1) * (2 * gP2r + 1) < 2 ^ 136 ∧
    gM2r < 2 ^ 67 ∧ 2 * gM2r + 1 = Int.natAbs ((u0 : Int) - 2 * u1) ∧
    (2 * gM2r + 1) * (2 * gM2r + 1) < 2 ^ 135 := by
  dsimp only
  have hy0 : 2 * y0r + 1 < 2 ^ 64 := by omega
  have hgP1 : (2 * y0r + 1 + y2) + (y1 + y3) < 2 ^ 66 := by omega
  have hgP1_sq : ((2 * y0r + 1 + y2) + (y1 + y3)) * ((2 * y0r + 1 + y2) + (y1 + y3)) < 2 ^ 132 :=
    lt_of_lt_of_le (mul_self_lt_of_lt hgP1) (by norm_num)
  have hgM1 : Int.natAbs ((2 * y0r + 1 + y2 : Nat) - (y1 + y3 : Nat) : Int) < 2 ^ 65 :=
    natAbs_sub_lt_of_lt (by omega) (by omega)
  have hgM1_sq : Int.natAbs ((2 * y0r + 1 + y2 : Nat) - (y1 + y3 : Nat) : Int) *
      Int.natAbs ((2 * y0r + 1 + y2 : Nat) - (y1 + y3 : Nat) : Int) < 2 ^ 130 :=
    lt_of_lt_of_le (mul_self_lt_of_lt hgM1) (by norm_num)
  have hgHalf : (y3 + 4 * y1) + 2 * (y2 + 4 * (2 * y0r + 1)) < 2 ^ 68 := by omega
  have hgHalf_sq : ((y3 + 4 * y1) + 2 * (y2 + 4 * (2 * y0r + 1))) *
      ((y3 + 4 * y1) + 2 * (y2 + 4 * (2 * y0r + 1))) < 2 ^ 136 :=
    lt_of_lt_of_le (mul_self_lt_of_lt hgHalf) (by norm_num)
  have h2gP2 : 2 * (y0r + 2 * y2 + (y1 + 4 * y3)) + 1 < 2 ^ 68 := by omega
  have hr3_sq : (2 * (y0r + 2 * y2 + (y1 + 4 * y3)) + 1) *
      (2 * (y0r + 2 * y2 + (y1 + 4 * y3)) + 1) < 2 ^ 136 :=
    lt_of_lt_of_le (mul_self_lt_of_lt h2gP2) (by norm_num)
  have hodd_abs : Int.natAbs (((2 * y0r + 1 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int)) % 2 = 1 := by
    have hrew : (2 * y0r + 1 + 4 * y2 : Nat) = 2 * (y0r + 2 * y2) + 1 := by omega
    rw [hrew]
    exact natAbs_odd_sub_even (y0r + 2 * y2) (y1 + 4 * y3)
  have habs_lt : Int.natAbs (((2 * y0r + 1 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int)) < 10 * 2 ^ 64 := by
    have hcast : 2 * ((y1 + 4 * y3 : Nat) : Int) = ((2 * (y1 + 4 * y3) : Nat) : Int) := by push_cast; ring
    rw [hcast]
    exact natAbs_sub_lt_of_lt (by omega) (by omega)
  have hA_props : ∀ A : Nat, A % 2 = 1 → A < 10 * 2 ^ 64 →
      (A - 1) / 2 < 2 ^ 67 ∧ 2 * ((A - 1) / 2) + 1 = A ∧
      (2 * ((A - 1) / 2) + 1) * (2 * ((A - 1) / 2) + 1) < 2 ^ 135 := by
    intro A hodd hlt
    have h2 : 2 * ((A - 1) / 2) + 1 = A := by omega
    have hlt67 : (A - 1) / 2 < 2 ^ 67 := by omega
    have hsq : (2 * ((A - 1) / 2) + 1) * (2 * ((A - 1) / 2) + 1) < 2 ^ 135 := by
      rw [h2]; exact lt_of_lt_of_le (mul_self_lt_of_lt hlt) (by norm_num)
    exact ⟨hlt67, h2, hsq⟩
  obtain ⟨hgM2r, h2gM2r, hr4_lt⟩ := hA_props _ hodd_abs habs_lt
  exact ⟨by omega, by omega, hgP1, hgP1_sq, hgM1, hgM1_sq,
    by omega, by omega, hgHalf, by omega, hgHalf_sq,
    by omega, by omega, by omega, by omega,
    by omega, by omega, hr3_sq,
    hgM2r, h2gM2r, hr4_lt⟩

theorem natAbs_sq_eq (a b : Int) : ((Int.natAbs (a - b) * Int.natAbs (a - b) : Nat) : Int) = (a - b) ^ 2 := by
  push_cast
  rw [abs_mul_abs_self, sq]

/-! ## Section 2: Stage 2 (`Interp` 23 Operations) Exact Values, Divisibilities, Bounds & Sign Extension -/

def c0Of (y0 : Nat) : Nat := y0 * y0
def c1Of (y0 y1 : Nat) : Nat := 2 * (y0 * y1)
def c2Of (y0 y1 y2 : Nat) : Nat := y1 * y1 + 2 * (y0 * y2)
def c3Of (y0 y1 y2 y3 : Nat) : Nat := 2 * (y0 * y3) + 2 * (y1 * y2)
def c4Of (y1 y2 y3 : Nat) : Nat := y2 * y2 + 2 * (y1 * y3)
def c5Of (y2 y3 : Nat) : Nat := 2 * (y2 * y3)
def c6Of (y3 : Nat) : Nat := y3 * y3

theorem coeff_bounds (y0 y1 y2 y3 : Nat)
    (h0 : y0 < 2 ^ 64) (h1 : y1 < 2 ^ 64) (h2 : y2 < 2 ^ 64) (h3 : y3 < 2 ^ 64) :
    c0Of y0 < 2 ^ 128 ∧
    c1Of y0 y1 < 2 ^ 129 ∧
    c2Of y0 y1 y2 < 3 * 2 ^ 128 ∧
    c3Of y0 y1 y2 y3 < 2 ^ 130 ∧
    c4Of y1 y2 y3 < 3 * 2 ^ 128 ∧
    c5Of y2 y3 < 2 ^ 129 ∧
    c6Of y3 < 2 ^ 128 := by
  unfold c0Of c1Of c2Of c3Of c4Of c5Of c6Of
  have h00 : y0 * y0 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h0 h0) (by norm_num)
  have h01 : y0 * y1 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h0 h1) (by norm_num)
  have h02 : y0 * y2 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h0 h2) (by norm_num)
  have h03 : y0 * y3 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h0 h3) (by norm_num)
  have h11 : y1 * y1 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h1) (by norm_num)
  have h12 : y1 * y2 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) (by norm_num)
  have h13 : y1 * y3 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h3) (by norm_num)
  have h22 : y2 * y2 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h2 h2) (by norm_num)
  have h23 : y2 * y3 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h2 h3) (by norm_num)
  have h33 : y3 * y3 < 2 ^ 128 := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h3 h3) (by norm_num)
  exact ⟨h00, by omega, by omega, by omega, by omega, by omega, h33⟩

private theorem interp_ops_unsigned_core
    (c0 c1 c2 c3 c4 c5 c6 r1 r2 r3 r4 r5 : Nat)
    (hc0 : c0 < 2 ^ 128) (hc1 : c1 < 2 ^ 129) (hc2 : c2 < 3 * 2 ^ 128)
    (hc3 : c3 < 2 ^ 130) (hc4 : c4 < 3 * 2 ^ 128) (hc5 : c5 < 2 ^ 129) (hc6 : c6 < 2 ^ 128)
    (hOp1 : r1 = r2 + 2 * (c1 + c3 + c5))
    (hOp2 : r1 = (c1 + c3 + c5) + (c0 + c2 + c4 + c6))
    (hOp3 : r3 = r4 + 4 * (c1 + 4 * c3 + 16 * c5))
    (hOp4 : r3 = 2 * (c1 + 4 * c3 + 16 * c5) + (c0 + 4 * c2 + 16 * c4 + 64 * c6))
    (hOp12 : r5 = c6 + 2 * (32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5)) :
    (r2 ≤ r1 ∧ r1 - r2 = 2 * (c1 + c3 + c5) ∧ c1 + c3 + c5 < 2 ^ 131) ∧
    (c1 + c3 + c5 ≤ r1 ∧ r1 - (c1 + c3 + c5) = c0 + c2 + c4 + c6 ∧ c0 + c2 + c4 + c6 < 2 ^ 131) ∧
    (r4 ≤ r3 ∧ r3 - r4 = 4 * (c1 + 4 * c3 + 16 * c5) ∧ c1 + 4 * c3 + 16 * c5 < 2 ^ 134) ∧
    (2 * (c1 + 4 * c3 + 16 * c5) ≤ r3 ∧
     r3 - 2 * (c1 + 4 * c3 + 16 * c5) = c0 + 4 * c2 + 16 * c4 + 64 * c6 ∧
     c0 + 4 * c2 + 16 * c4 + 64 * c6 < 2 ^ 135) ∧
    (c0 + c2 + c4 < 2 ^ 131 ∧
     c0 + 4 * c2 + 16 * c4 < 2 ^ 134 ∧
     (c0 + 4 * c2 + 16 * c4) - (c0 + c2 + c4) = 3 * (c2 + 5 * c4) ∧
     3 * (c2 + 5 * c4) < 2 ^ 134 ∧
     c2 + 5 * c4 < 2 ^ 133 ∧
     (c2 + 5 * c4) - (c2 + c4) = 4 * c4 ∧
     4 * c4 < 2 ^ 132 ∧
     c4 < 2 ^ 130 ∧
     c2 < 2 ^ 130) ∧
    (c6 ≤ r5 ∧
     r5 - c6 = 2 * (32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5) ∧
     32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5 < 2 ^ 135 ∧
     16 * c1 + 4 * c3 + c5 < 2 ^ 134) ∧
    ((c1 + 4 * c3 + 16 * c5) + (16 * c1 + 4 * c3 + c5) = 17 * c1 + 8 * c3 + 17 * c5 ∧
     17 * c1 + 8 * c3 + 17 * c5 < 2 ^ 135 ∧
     8 * (c1 + c3 + c5) ≤ 17 * c1 + 8 * c3 + 17 * c5 ∧
     (17 * c1 + 8 * c3 + 17 * c5) - 8 * (c1 + c3 + c5) = 9 * (c1 + c5) ∧
     9 * (c1 + c5) < 2 ^ 134 ∧
     c1 + c5 < 2 ^ 130 ∧
     c3 < 2 ^ 130) := by
  have b1 : c1 + c3 + c5 < 2 ^ 131 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc2 hc4 hc6; omega
  have b2 : c0 + c2 + c4 + c6 < 2 ^ 131 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc1 hc3 hc5; omega
  have b3 : c1 + 4 * c3 + 16 * c5 < 2 ^ 134 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc2 hc4 hc6; omega
  have b4 : c0 + 4 * c2 + 16 * c4 + 64 * c6 < 2 ^ 135 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc1 hc3 hc5; omega
  have b5 : c0 + c2 + c4 < 2 ^ 131 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc1 hc3 hc5 hc6; omega
  have b6 : c0 + 4 * c2 + 16 * c4 < 2 ^ 134 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc1 hc3 hc5 hc6; omega
  have b7 : 3 * (c2 + 5 * c4) < 2 ^ 134 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc1 hc3 hc5 hc6; omega
  have b8 : c2 + 5 * c4 < 2 ^ 133 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc1 hc3 hc5 hc6; omega
  have b9 : 4 * c4 < 2 ^ 132 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc1 hc2 hc3 hc5 hc6; omega
  have b10 : c4 < 2 ^ 130 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc1 hc2 hc3 hc5 hc6; omega
  have b11 : c2 < 2 ^ 130 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc1 hc3 hc4 hc5 hc6; omega
  have b12 : 32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5 < 2 ^ 135 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc6; omega
  have b13 : 16 * c1 + 4 * c3 + c5 < 2 ^ 134 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc2 hc4 hc6; omega
  have b14 : 17 * c1 + 8 * c3 + 17 * c5 < 2 ^ 135 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc2 hc4 hc6; omega
  have b15 : 9 * (c1 + c5) < 2 ^ 134 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc2 hc3 hc4 hc6; omega
  have b16 : c1 + c5 < 2 ^ 130 := by clear hOp1 hOp2 hOp3 hOp4 hOp12 hc0 hc2 hc3 hc4 hc6; omega
  have e7 : c0 + 4 * c2 + 16 * c4 = (c0 + c2 + c4) + 3 * (c2 + 5 * c4) := by ring
  have e10 : c2 + 5 * c4 = (c2 + c4) + 4 * c4 := by ring
  have e19 : 17 * c1 + 8 * c3 + 17 * c5 = 8 * (c1 + c3 + c5) + 9 * (c1 + c5) := by ring
  exact ⟨⟨by rw [hOp1]; exact Nat.le_add_right _ _, by rw [hOp1, Nat.add_sub_cancel_left], b1⟩,
    ⟨by rw [hOp2]; exact Nat.le_add_right _ _, by rw [hOp2, Nat.add_sub_cancel_left], b2⟩,
    ⟨by rw [hOp3]; exact Nat.le_add_right _ _, by rw [hOp3, Nat.add_sub_cancel_left], b3⟩,
    ⟨by rw [hOp4]; exact Nat.le_add_right _ _, by rw [hOp4, Nat.add_sub_cancel_left], b4⟩,
    ⟨b5, b6, by rw [e7, Nat.add_sub_cancel_left], b7, b8, by rw [e10, Nat.add_sub_cancel_left], b9, b10, b11⟩,
    ⟨by rw [hOp12]; exact Nat.le_add_right _ _, by rw [hOp12, Nat.add_sub_cancel_left], b12, b13⟩,
    ⟨by ring, b14, by rw [e19]; exact Nat.le_add_right _ _, by rw [e19, Nat.add_sub_cancel_left], b15, b16, hc3⟩⟩

theorem interp_ops_unsigned (y0 y1 y2 y3 : Nat)
    (h0 : y0 < 2 ^ 64) (h1 : y1 < 2 ^ 64) (h2 : y2 < 2 ^ 64) (h3 : y3 < 2 ^ 64) :
    let c0 := c0Of y0
    let c1 := c1Of y0 y1
    let c2 := c2Of y0 y1 y2
    let c3 := c3Of y0 y1 y2 y3
    let c4 := c4Of y1 y2 y3
    let c5 := c5Of y2 y3
    let c6 := c6Of y3
    let r1 := (y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3)
    let r2 := Int.natAbs (((y0 + y2 : Nat) : Int) - ((y1 + y3 : Nat) : Int)) *
              Int.natAbs (((y0 + y2 : Nat) : Int) - ((y1 + y3 : Nat) : Int))
    let r3 := (y0 + 2 * y1 + 4 * y2 + 8 * y3) * (y0 + 2 * y1 + 4 * y2 + 8 * y3)
    let r4 := Int.natAbs (((y0 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int)) *
              Int.natAbs (((y0 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int))
    let r5 := (8 * y0 + 4 * y1 + 2 * y2 + y3) * (8 * y0 + 4 * y1 + 2 * y2 + y3)
    (r2 ≤ r1 ∧ r1 - r2 = 2 * (c1 + c3 + c5) ∧ c1 + c3 + c5 < 2 ^ 131) ∧
    (c1 + c3 + c5 ≤ r1 ∧ r1 - (c1 + c3 + c5) = c0 + c2 + c4 + c6 ∧ c0 + c2 + c4 + c6 < 2 ^ 131) ∧
    (r4 ≤ r3 ∧ r3 - r4 = 4 * (c1 + 4 * c3 + 16 * c5) ∧ c1 + 4 * c3 + 16 * c5 < 2 ^ 134) ∧
    (2 * (c1 + 4 * c3 + 16 * c5) ≤ r3 ∧
     r3 - 2 * (c1 + 4 * c3 + 16 * c5) = c0 + 4 * c2 + 16 * c4 + 64 * c6 ∧
     c0 + 4 * c2 + 16 * c4 + 64 * c6 < 2 ^ 135) ∧
    (c0 + c2 + c4 < 2 ^ 131 ∧
     c0 + 4 * c2 + 16 * c4 < 2 ^ 134 ∧
     (c0 + 4 * c2 + 16 * c4) - (c0 + c2 + c4) = 3 * (c2 + 5 * c4) ∧
     3 * (c2 + 5 * c4) < 2 ^ 134 ∧
     c2 + 5 * c4 < 2 ^ 133 ∧
     (c2 + 5 * c4) - (c2 + c4) = 4 * c4 ∧
     4 * c4 < 2 ^ 132 ∧
     c4 < 2 ^ 130 ∧
     c2 < 2 ^ 130) ∧
    (c6 ≤ r5 ∧
     r5 - c6 = 2 * (32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5) ∧
     32 * c0 + 16 * c1 + 8 * c2 + 4 * c3 + 2 * c4 + c5 < 2 ^ 135 ∧
     16 * c1 + 4 * c3 + c5 < 2 ^ 134) ∧
    ((c1 + 4 * c3 + 16 * c5) + (16 * c1 + 4 * c3 + c5) = 17 * c1 + 8 * c3 + 17 * c5 ∧
     17 * c1 + 8 * c3 + 17 * c5 < 2 ^ 135 ∧
     8 * (c1 + c3 + c5) ≤ 17 * c1 + 8 * c3 + 17 * c5 ∧
     (17 * c1 + 8 * c3 + 17 * c5) - 8 * (c1 + c3 + c5) = 9 * (c1 + c5) ∧
     9 * (c1 + c5) < 2 ^ 134 ∧
     c1 + c5 < 2 ^ 130 ∧
     c3 < 2 ^ 130) := by
  dsimp only
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := coeff_bounds y0 y1 y2 y3 h0 h1 h2 h3
  have hOp1 : (y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) =
      Int.natAbs (((y0 + y2 : Nat) : Int) - ((y1 + y3 : Nat) : Int)) *
        Int.natAbs (((y0 + y2 : Nat) : Int) - ((y1 + y3 : Nat) : Int)) +
      2 * (c1Of y0 y1 + c3Of y0 y1 y2 y3 + c5Of y2 y3) := by
    zify; rw [abs_mul_abs_self]; unfold c1Of c3Of c5Of; push_cast; ring
  have hOp2 : (y0 + y1 + y2 + y3) * (y0 + y1 + y2 + y3) =
      (c1Of y0 y1 + c3Of y0 y1 y2 y3 + c5Of y2 y3) +
      (c0Of y0 + c2Of y0 y1 y2 + c4Of y1 y2 y3 + c6Of y3) := by
    unfold c0Of c1Of c2Of c3Of c4Of c5Of c6Of; ring
  have hOp3 : (y0 + 2 * y1 + 4 * y2 + 8 * y3) * (y0 + 2 * y1 + 4 * y2 + 8 * y3) =
      Int.natAbs (((y0 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int)) *
        Int.natAbs (((y0 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int)) +
      4 * (c1Of y0 y1 + 4 * c3Of y0 y1 y2 y3 + 16 * c5Of y2 y3) := by
    zify; rw [abs_mul_abs_self]; unfold c1Of c3Of c5Of; push_cast; ring
  have hOp4 : (y0 + 2 * y1 + 4 * y2 + 8 * y3) * (y0 + 2 * y1 + 4 * y2 + 8 * y3) =
      2 * (c1Of y0 y1 + 4 * c3Of y0 y1 y2 y3 + 16 * c5Of y2 y3) +
      (c0Of y0 + 4 * c2Of y0 y1 y2 + 16 * c4Of y1 y2 y3 + 64 * c6Of y3) := by
    unfold c0Of c1Of c2Of c3Of c4Of c5Of c6Of; ring
  have hOp12 : (8 * y0 + 4 * y1 + 2 * y2 + y3) * (8 * y0 + 4 * y1 + 2 * y2 + y3) =
      c6Of y3 + 2 * (32 * c0Of y0 + 16 * c1Of y0 y1 + 8 * c2Of y0 y1 y2 +
        4 * c3Of y0 y1 y2 y3 + 2 * c4Of y1 y2 y3 + c5Of y2 y3) := by
    unfold c0Of c1Of c2Of c3Of c4Of c5Of c6Of; ring
  exact interp_ops_unsigned_core _ _ _ _ _ _ _ _ _ _ _ _
    hc0 hc1 hc2 hc3 hc4 hc5 hc6 hOp1 hOp2 hOp3 hOp4 hOp12

theorem mod_two_pow_mul15_unique (W q1 q2 : Nat)
    (h1 : q1 < 2 ^ W) (h2 : q2 < 2 ^ W)
    (heq : (15 * q1) % 2 ^ W = (15 * q2) % 2 ^ W) : q1 = q2 := by
  have hcop : Nat.Coprime 15 (2 ^ W) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
  have hcong : q1 ≡ q2 [MOD 2 ^ W] := Nat.ModEq.cancel_left_of_coprime hcop.symm heq
  rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcong
  exact hcong

private theorem interp_ops_signed_core
    (c1 c3 c5 p01 p23 : Nat)
    (hc1 : c1 < 2 ^ 129) (hc3 : c3 < 2 ^ 130) (hc5 : c5 < 2 ^ 129)
    (hc1_def : c1 = 2 * p01) (hc5_def : c5 = 2 * p23) :
    let vA := 16 * c1 + 4 * c3 + c5
    let vB := 17 * c1 + 8 * c3 + 17 * c5
    let r5_17 := (2 ^ 135 + 2 * vA - vB) % 2 ^ 135
    let q15_135 := if c5 ≤ c1 then c1 - c5 else 2 ^ 135 - (c5 - c1)
    let q15_131 := if c5 ≤ c1 then c1 - c5 else 2 ^ 131 - (c5 - c1)
    q15_135 < 2 ^ 135 ∧
    (15 * q15_135) % 2 ^ 135 = r5_17 ∧
    (q15_135 / 2 ^ 130) % 2 = (if c5 ≤ c1 then 0 else 1) ∧
    (∀ i, 131 ≤ i → i < 135 → (q15_135 / 2 ^ i) % 2 = (q15_135 / 2 ^ 130) % 2) ∧
    q15_135 % 2 ^ 131 = q15_131 ∧
    q15_131 < 2 ^ 131 ∧
    (q15_131 / 2 ^ 130) % 2 = (if c5 ≤ c1 then 0 else 1) ∧
    q15_135 = q15_131 + (if c5 ≤ c1 then 0 else 15 * 2 ^ 131) ∧
    ((c1 + c5) + q15_131) % 2 ^ 131 = 4 * p01 ∧
    p01 < 2 ^ 128 ∧
    (2 ^ 131 + 2 * p01 - q15_131) % 2 ^ 131 = 2 * p23 ∧
    p23 < 2 ^ 128 := by
  dsimp only
  have hp01 : p01 < 2 ^ 128 := by omega
  have hp23 : p23 < 2 ^ 128 := by omega
  by_cases hle : c5 ≤ c1
  · simp only [hle, ↓reduceIte]
    -- Pure linear facts FIRST (zero `/` or `%` in context!)
    have hdiff : c1 - c5 < 2 ^ 129 := by omega
    have hlt130 : c1 - c5 < 2 ^ 130 := by omega
    have hlt131 : c1 - c5 < 2 ^ 131 := by omega
    have hlt135 : c1 - c5 < 2 ^ 135 := by omega
    have hlin1 : 2 ^ 135 + 2 * (16 * c1 + 4 * c3 + c5) - (17 * c1 + 8 * c3 + 17 * c5) =
        15 * (c1 - c5) + 2 ^ 135 := by omega
    have hlin2 : c1 + c5 + (c1 - c5) = 4 * p01 := by omega
    have hlin3 : 4 * p01 < 2 ^ 131 := by omega
    have hlin4 : 2 ^ 131 + 2 * p01 - (c1 - c5) = 2 * p23 + 2 ^ 131 := by omega
    have hlin5 : 2 * p23 < 2 ^ 131 := by omega
    -- Now mod/div facts (no more `omega`!)
    have hr5_eq : (15 * (c1 - c5)) % 2 ^ 135 =
        (2 ^ 135 + 2 * (16 * c1 + 4 * c3 + c5) - (17 * c1 + 8 * c3 + 17 * c5)) % 2 ^ 135 := by
      rw [hlin1, Nat.add_mod_right]
    have hdiv130 : (c1 - c5) / 2 ^ 130 = 0 := Nat.div_eq_of_lt hlt130
    refine ⟨hlt135, hr5_eq, by rw [hdiv130], ?_, Nat.mod_eq_of_lt hlt131,
      hlt131, by rw [hdiv130], (Nat.add_zero _).symm,
      by rw [hlin2, Nat.mod_eq_of_lt hlin3], hp01,
      by rw [hlin4, Nat.add_mod_right, Nat.mod_eq_of_lt hlin5], hp23⟩
    intro i hi1 _
    have hpow : 2 ^ 129 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hi1)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hdiff hpow), hdiv130]
  · simp only [hle, ↓reduceIte]
    -- Pure linear facts FIRST (zero `/` or `%` in context!)
    have hd1 : 1 ≤ c5 - c1 := by omega
    have hd2 : c5 - c1 < 2 ^ 129 := by omega
    have hd130 : c5 - c1 < 2 ^ 130 := by omega
    have hlt135 : 2 ^ 135 - (c5 - c1) < 2 ^ 135 := by omega
    have hlt131 : 2 ^ 131 - (c5 - c1) < 2 ^ 131 := by omega
    have hsplit131 : 2 ^ 135 - (c5 - c1) = (2 ^ 131 - (c5 - c1)) + 15 * 2 ^ 131 := by omega
    have hlhs : 15 * (2 ^ 135 - (c5 - c1)) = (2 ^ 135 - 15 * (c5 - c1)) + 2 ^ 135 * 14 := by omega
    have hrhs : 2 ^ 135 + 2 * (16 * c1 + 4 * c3 + c5) - (17 * c1 + 8 * c3 + 17 * c5) =
        2 ^ 135 - 15 * (c5 - c1) := by omega
    have hlin2 : c1 + c5 + (2 ^ 131 - (c5 - c1)) = 4 * p01 + 2 ^ 131 := by omega
    have hlin3 : 4 * p01 < 2 ^ 131 := by omega
    have hlin4 : 2 ^ 131 + 2 * p01 - (2 ^ 131 - (c5 - c1)) = 2 * p23 := by omega
    have hlin5 : 2 * p23 < 2 ^ 131 := by omega
    -- Now mod/div facts (zero `omega`!)
    have hr5_eq : (15 * (2 ^ 135 - (c5 - c1))) % 2 ^ 135 =
        (2 ^ 135 + 2 * (16 * c1 + 4 * c3 + c5) - (17 * c1 + 8 * c3 + 17 * c5)) % 2 ^ 135 := by
      rw [hlhs, hrhs, Nat.add_mul_mod_self_left]
    have hb130_135 : ((2 ^ 135 - (c5 - c1)) / 2 ^ 130) % 2 = 1 :=
      sub_pow2_div_mod2 (by decide) hd1 hd130
    have hb130_131 : ((2 ^ 131 - (c5 - c1)) / 2 ^ 130) % 2 = 1 :=
      sub_pow2_div_mod2 (by decide) hd1 hd130
    have hmod131 : (2 ^ 135 - (c5 - c1)) % 2 ^ 131 = 2 ^ 131 - (c5 - c1) := by
      rw [hsplit131, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt131]
    refine ⟨hlt135, hr5_eq, hb130_135, ?_, hmod131, hlt131, hb130_131, hsplit131,
      by rw [hlin2, Nat.add_mod_right, Nat.mod_eq_of_lt hlin3], hp01,
      by rw [hlin4, Nat.mod_eq_of_lt hlin5], hp23⟩
    intro i hi1 hi2
    have hd_i : c5 - c1 < 2 ^ i := lt_of_lt_of_le hd2 (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hi1))
    rw [sub_pow2_div_mod2 hi2 hd1 hd_i, hb130_135]

theorem interp_ops_signed (y0 y1 y2 y3 : Nat)
    (h0 : y0 < 2 ^ 64) (h1 : y1 < 2 ^ 64) (h2 : y2 < 2 ^ 64) (h3 : y3 < 2 ^ 64) :
    let c1 := c1Of y0 y1
    let c3 := c3Of y0 y1 y2 y3
    let c5 := c5Of y2 y3
    let vA := 16 * c1 + 4 * c3 + c5
    let vB := 17 * c1 + 8 * c3 + 17 * c5
    let r5_17 := (2 ^ 135 + 2 * vA - vB) % 2 ^ 135
    let q15_135 := if c5 ≤ c1 then c1 - c5 else 2 ^ 135 - (c5 - c1)
    let q15_131 := if c5 ≤ c1 then c1 - c5 else 2 ^ 131 - (c5 - c1)
    q15_135 < 2 ^ 135 ∧
    (15 * q15_135) % 2 ^ 135 = r5_17 ∧
    (q15_135 / 2 ^ 130) % 2 = (if c5 ≤ c1 then 0 else 1) ∧
    (∀ i, 131 ≤ i → i < 135 → (q15_135 / 2 ^ i) % 2 = (q15_135 / 2 ^ 130) % 2) ∧
    q15_135 % 2 ^ 131 = q15_131 ∧
    q15_131 < 2 ^ 131 ∧
    (q15_131 / 2 ^ 130) % 2 = (if c5 ≤ c1 then 0 else 1) ∧
    q15_135 = q15_131 + (if c5 ≤ c1 then 0 else 15 * 2 ^ 131) ∧
    ((c1 + c5) + q15_131) % 2 ^ 131 = 4 * (y0 * y1) ∧
    y0 * y1 < 2 ^ 128 ∧
    (2 ^ 131 + 2 * (y0 * y1) - q15_131) % 2 ^ 131 = 2 * (y2 * y3) ∧
    y2 * y3 < 2 ^ 128 := by
  obtain ⟨_, hc1, _, hc3, _, hc5, _⟩ := coeff_bounds y0 y1 y2 y3 h0 h1 h2 h3
  exact interp_ops_signed_core _ _ _ (y0 * y1) (y2 * y3) hc1 hc3 hc5 rfl rfl

/-! ## Section 3: Stage 3 (`Cascade`) Bounds & `1 + 8 * Whi + 2^256 * H = (2 * M + 1)^2` -/

private theorem whi_bound {m0 m1 m2 m3 : Nat}
    (h0 : m0 < 2 ^ 62) (h1 : m1 < 2 ^ 63) (h2 : m2 < 2 ^ 64) (h3 : m3 < 2 ^ 64) :
    m0 + m1 * 2 ^ 62 + m2 * 2 ^ 125 + m3 * 2 ^ 189 < 2 ^ 253 := by
  omega

private theorem h_bound {m4 m5 m6 : Nat}
    (h4 : m4 < 2 ^ 65) (h5 : m5 < 2 ^ 63) (h6 : m6 < 2 ^ 128) :
    m4 + m5 * 2 ^ 65 + m6 * 2 ^ 128 < 2 ^ 256 := by
  omega

private theorem cascade_telescope
    (r0Hi c1Hi c2 c3 c4 c5Hi c6 : Nat)
    (r0_m r0_d k1 k1_m k1_d k2 k2_m k2_d k3 k3_m k3_d k4 k4_m k4_d k5 k5_m k5_d k6 : Nat)
    (hd0 : r0Hi = r0_m + r0_d * 2 ^ 62)
    (hk1 : k1 = c1Hi + r0_d) (hd1 : k1 = k1_m + k1_d * 2 ^ 63)
    (hk2 : k2 = c2 + k1_d) (hd2 : k2 = k2_m + k2_d * 2 ^ 64)
    (hk3 : k3 = c3 + k2_d) (hd3 : k3 = k3_m + k3_d * 2 ^ 64)
    (hk4 : k4 = c4 + k3_d) (hd4 : k4 = k4_m + k4_d * 2 ^ 65)
    (hk5 : k5 = c5Hi + k4_d) (hd5 : k5 = k5_m + k5_d * 2 ^ 63)
    (hk6 : k6 = c6 + k5_d) :
    1 + 8 * (r0_m + k1_m * 2 ^ 62 + k2_m * 2 ^ 125 + k3_m * 2 ^ 189) +
      2 ^ 256 * (k4_m + k5_m * 2 ^ 65 + k6 * 2 ^ 128) =
    (1 + 8 * r0Hi) + (2 * c1Hi) * 2 ^ 64 + c2 * 2 ^ 128 + c3 * 2 ^ 192 +
      c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by
  symm
  calc (1 + 8 * r0Hi) + (2 * c1Hi) * 2 ^ 64 + c2 * 2 ^ 128 + c3 * 2 ^ 192 +
        c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384
      = 1 + 8 * r0_m + 2 * (c1Hi + r0_d) * 2 ^ 64 + c2 * 2 ^ 128 + c3 * 2 ^ 192 +
        c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by rw [hd0]; ring
    _ = 1 + 8 * r0_m + 2 * (k1_m + k1_d * 2 ^ 63) * 2 ^ 64 + c2 * 2 ^ 128 + c3 * 2 ^ 192 +
        c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by rw [← hk1, hd1]
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + (c2 + k1_d) * 2 ^ 128 + c3 * 2 ^ 192 +
        c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by ring
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + (k2_m + k2_d * 2 ^ 64) * 2 ^ 128 + c3 * 2 ^ 192 +
        c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by rw [← hk2, hd2]
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + (c3 + k2_d) * 2 ^ 192 +
        c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by ring
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + (k3_m + k3_d * 2 ^ 64) * 2 ^ 192 +
        c4 * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by rw [← hk3, hd3]
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + k3_m * 2 ^ 192 +
        (c4 + k3_d) * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by ring
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + k3_m * 2 ^ 192 +
        (k4_m + k4_d * 2 ^ 65) * 2 ^ 256 + (2 * c5Hi) * 2 ^ 320 + c6 * 2 ^ 384 := by rw [← hk4, hd4]
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + k3_m * 2 ^ 192 +
        k4_m * 2 ^ 256 + 2 * (c5Hi + k4_d) * 2 ^ 320 + c6 * 2 ^ 384 := by ring
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + k3_m * 2 ^ 192 +
        k4_m * 2 ^ 256 + 2 * (k5_m + k5_d * 2 ^ 63) * 2 ^ 320 + c6 * 2 ^ 384 := by rw [← hk5, hd5]
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + k3_m * 2 ^ 192 +
        k4_m * 2 ^ 256 + k5_m * 2 ^ 321 + (c6 + k5_d) * 2 ^ 384 := by ring
    _ = 1 + 8 * r0_m + k1_m * 2 ^ 65 + k2_m * 2 ^ 128 + k3_m * 2 ^ 192 +
        k4_m * 2 ^ 256 + k5_m * 2 ^ 321 + k6 * 2 ^ 384 := by rw [← hk6]
    _ = 1 + 8 * (r0_m + k1_m * 2 ^ 62 + k2_m * 2 ^ 125 + k3_m * 2 ^ 189) +
        2 ^ 256 * (k4_m + k5_m * 2 ^ 65 + k6 * 2 ^ 128) := by ring

theorem cascade_exact {y0r y1 y2 y3 r0Hi k1 k2 k3 k4 k5 k6 Whi H : Nat}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (hr0Hi : r0Hi = (y0r * y0r + y0r) / 2)
    (hk1_def : k1 = (2 * y0r + 1) * y1 + r0Hi / 2 ^ 62)
    (hk2_def : k2 = c2Of (2 * y0r + 1) y1 y2 + k1 / 2 ^ 63)
    (hk3_def : k3 = c3Of (2 * y0r + 1) y1 y2 y3 + k2 / 2 ^ 64)
    (hk4_def : k4 = c4Of y1 y2 y3 + k3 / 2 ^ 64)
    (hk5_def : k5 = y2 * y3 + k4 / 2 ^ 65)
    (hk6_def : k6 = c6Of y3 + k5 / 2 ^ 63)
    (hWhi_def : Whi = r0Hi % 2 ^ 62 + k1 % 2 ^ 63 * 2 ^ 62 +
                      k2 % 2 ^ 64 * 2 ^ 125 + k3 % 2 ^ 64 * 2 ^ 189)
    (hH_def : H = k4 % 2 ^ 65 + k5 % 2 ^ 63 * 2 ^ 65 + k6 * 2 ^ 128) :
    k1 < 2 ^ 128 ∧ k2 < 2 ^ 130 ∧ k3 < 2 ^ 130 ∧ k4 < 2 ^ 130 ∧ k5 < 2 ^ 128 ∧ k6 < 2 ^ 128 ∧
    Whi < 2 ^ 253 ∧ H < 2 ^ 256 ∧
    1 + 8 * Whi + 2 ^ 256 * H =
      ((2 * y0r + 1) + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192) *
      ((2 * y0r + 1) + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192) := by
  have hy0 : 2 * y0r + 1 ≤ 2 ^ 64 - 1 := by omega
  have hy1' : y1 ≤ 2 ^ 64 - 1 := by omega
  have hy2' : y2 ≤ 2 ^ 64 - 1 := by omega
  have hy3' : y3 ≤ 2 ^ 64 - 1 := by omega
  have hmul : ∀ a b, a ≤ 2 ^ 64 - 1 → b ≤ 2 ^ 64 - 1 → a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    fun _ _ ha hb => Nat.mul_le_mul ha hb
  have hy01 : (2 * y0r + 1) * y1 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := hmul _ _ hy0 hy1'
  have hy23 : y2 * y3 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := hmul _ _ hy2' hy3'
  have hc2_t : c2Of (2 * y0r + 1) y1 y2 ≤ 3 * ((2 ^ 64 - 1) * (2 ^ 64 - 1)) := by
    have a := hmul y1 y1 hy1' hy1'; have b := hmul _ y2 hy0 hy2'; unfold c2Of; omega
  have hc3_t : c3Of (2 * y0r + 1) y1 y2 y3 ≤ 4 * ((2 ^ 64 - 1) * (2 ^ 64 - 1)) := by
    have a := hmul _ y3 hy0 hy3'; have b := hmul y1 y2 hy1' hy2'; unfold c3Of; omega
  have hc4_t : c4Of y1 y2 y3 ≤ 3 * ((2 ^ 64 - 1) * (2 ^ 64 - 1)) := by
    have a := hmul y2 y2 hy2' hy2'; have b := hmul y1 y3 hy1' hy3'; unfold c4Of; omega
  have hc6_t : c6Of y3 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := hmul y3 y3 hy3' hy3'
  obtain ⟨hr0Hi_lt, hr0_eq, _⟩ := leaf_r0_props y0r hy0r
  rw [← hr0Hi] at hr0Hi_lt hr0_eq
  have hpoly : (1 + 8 * r0Hi) + (2 * ((2 * y0r + 1) * y1)) * 2 ^ 64 +
      c2Of (2 * y0r + 1) y1 y2 * 2 ^ 128 + c3Of (2 * y0r + 1) y1 y2 y3 * 2 ^ 192 +
      c4Of y1 y2 y3 * 2 ^ 256 + (2 * (y2 * y3)) * 2 ^ 320 + c6Of y3 * 2 ^ 384 =
      (2 * y0r + 1 + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192) *
      (2 * y0r + 1 + y1 * 2 ^ 64 + y2 * 2 ^ 128 + y3 * 2 ^ 192) := by
    rw [← hr0_eq]; unfold c2Of c3Of c4Of c6Of; ring
  have hr0_div : r0Hi / 2 ^ 62 < 2 ^ 63 :=
    div_lt_of_lt_mul (by positivity) (by rw [show 2 ^ 63 * 2 ^ 62 = 2 ^ 125 by norm_num]; exact hr0Hi_lt)
  have hk1 : k1 < 2 ^ 128 := by rw [hk1_def]; exact add_lt_of_le_lt hy01 hr0_div (by norm_num)
  have hk1_div : k1 / 2 ^ 63 < 2 ^ 65 :=
    div_lt_of_lt_mul (by positivity) (by rw [show 2 ^ 65 * 2 ^ 63 = 2 ^ 128 by norm_num]; exact hk1)
  have hk2_tight : k2 < 3 * 2 ^ 128 := by
    rw [hk2_def]
    exact add_lt_of_le_lt hc2_t hk1_div (by norm_num : 3 * ((2 ^ 64 - 1) * (2 ^ 64 - 1)) + 2 ^ 65 ≤ 3 * 2 ^ 128)
  have hk2 : k2 < 2 ^ 130 := lt_trans hk2_tight (by norm_num)
  have hk2_div : k2 / 2 ^ 64 < 3 * 2 ^ 64 :=
    div_lt_of_lt_mul (by positivity) (by rw [show 3 * 2 ^ 64 * 2 ^ 64 = 3 * 2 ^ 128 by norm_num]; exact hk2_tight)
  have hk3_tight : k3 < 4 * 2 ^ 128 - 4 * 2 ^ 64 := by
    rw [hk3_def]
    exact add_lt_of_le_lt hc3_t hk2_div
      (by norm_num : 4 * ((2 ^ 64 - 1) * (2 ^ 64 - 1)) + 3 * 2 ^ 64 ≤ 4 * 2 ^ 128 - 4 * 2 ^ 64)
  have hk3 : k3 < 2 ^ 130 := lt_trans hk3_tight (by norm_num)
  have hk3_div : k3 / 2 ^ 64 < 4 * 2 ^ 64 - 4 :=
    div_lt_of_lt_mul (by positivity) (by rw [show (4 * 2 ^ 64 - 4) * 2 ^ 64 = 4 * 2 ^ 128 - 4 * 2 ^ 64 by norm_num]; exact hk3_tight)
  have hk4_tight : k4 < 3 * 2 ^ 128 - 2 ^ 65 := by
    rw [hk4_def]
    exact add_lt_of_le_lt hc4_t hk3_div
      (by norm_num : 3 * ((2 ^ 64 - 1) * (2 ^ 64 - 1)) + (4 * 2 ^ 64 - 4) ≤ 3 * 2 ^ 128 - 2 ^ 65)
  have hk4 : k4 < 2 ^ 130 := lt_trans hk4_tight (by norm_num)
  have hk4_div : k4 / 2 ^ 65 < 3 * 2 ^ 63 - 1 :=
    div_lt_of_lt_mul (by positivity) (by rw [show (3 * 2 ^ 63 - 1) * 2 ^ 65 = 3 * 2 ^ 128 - 2 ^ 65 by norm_num]; exact hk4_tight)
  have hk5_tight : k5 < 2 ^ 128 - 2 ^ 63 := by
    rw [hk5_def]
    exact add_lt_of_le_lt hy23 hk4_div
      (by norm_num : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (3 * 2 ^ 63 - 1) ≤ 2 ^ 128 - 2 ^ 63)
  have hk5 : k5 < 2 ^ 128 := lt_trans hk5_tight (by norm_num)
  have hk5_div : k5 / 2 ^ 63 < 2 ^ 65 - 1 :=
    div_lt_of_lt_mul (by positivity) (by rw [show (2 ^ 65 - 1) * 2 ^ 63 = 2 ^ 128 - 2 ^ 63 by norm_num]; exact hk5_tight)
  have hk6 : k6 < 2 ^ 128 := by
    rw [hk6_def]
    exact add_lt_of_le_lt hc6_t hk5_div (by norm_num : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 65 - 1) ≤ 2 ^ 128)
  have hWhi : Whi < 2 ^ 253 := by
    rw [hWhi_def]
    exact whi_bound (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  have hH : H < 2 ^ 256 := by
    rw [hH_def]
    exact h_bound (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hk6
  refine ⟨hk1, hk2, hk3, hk4, hk5, hk6, hWhi, hH, ?_⟩
  rw [hWhi_def, hH_def, ← hpoly]
  exact cascade_telescope r0Hi ((2 * y0r + 1) * y1) _ _ _ (y2 * y3) _
    (r0Hi % 2 ^ 62) (r0Hi / 2 ^ 62) k1 (k1 % 2 ^ 63) (k1 / 2 ^ 63)
    k2 (k2 % 2 ^ 64) (k2 / 2 ^ 64) k3 (k3 % 2 ^ 64) (k3 / 2 ^ 64)
    k4 (k4 % 2 ^ 65) (k4 / 2 ^ 65) k5 (k5 % 2 ^ 63) (k5 / 2 ^ 63) k6
    (div_mod_eq _ _) hk1_def (div_mod_eq _ _) hk2_def (div_mod_eq _ _) hk3_def (div_mod_eq _ _)
    hk4_def (div_mod_eq _ _) hk5_def (div_mod_eq _ _) hk6_def

/-! ## Section 4: Stage 4 (`Fold` F1–F4) Exact Arithmetic & Modular Congruence -/

private theorem mod_add_mul_lt {r q k m : Nat} (hr : r < 2 ^ k) (hq : q < 2 ^ m) :
    r + q * 2 ^ k < 2 ^ (k + m) := by
  have h1 : (q + 1) * 2 ^ k ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul_right _ hq
  have h2 : 2 ^ m * 2 ^ k = 2 ^ (k + m) := by rw [Nat.pow_add, Nat.mul_comm]
  rw [Nat.add_mul, Nat.one_mul, h2] at h1
  omega

private theorem slice_add_step (W A k m N : Nat) (hkm : k + m = N) (hW : W < 2 ^ N) (hA : A < 2 ^ m) :
    let t := W / 2 ^ k + A
    let b := t / 2 ^ m
    let W' := W % 2 ^ k + (t % 2 ^ m) * 2 ^ k
    b ≤ 1 ∧ W' < 2 ^ N ∧ W + A * 2 ^ k = W' + b * 2 ^ N := by
  subst hkm
  dsimp only
  have hpow : 2 ^ (k + m) = 2 ^ m * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have hdivW : W / 2 ^ k < 2 ^ m := div_lt_of_lt_mul (by positivity) (by rw [← hpow]; exact hW)
  have hsum : W / 2 ^ k + A < 2 * 2 ^ m := by
    have : ∀ x y B : Nat, x < B → y < B → x + y < 2 * B := fun _ _ _ _ _ => by omega
    exact this _ _ _ hdivW hA
  have hb : (W / 2 ^ k + A) / 2 ^ m ≤ 1 := div_le_one_of_lt (by positivity) hsum
  have hW' : W % 2 ^ k + (W / 2 ^ k + A) % 2 ^ m * 2 ^ k < 2 ^ (k + m) :=
    mod_add_mul_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  have heq : W + A * 2 ^ k =
      (W % 2 ^ k + (W / 2 ^ k + A) % 2 ^ m * 2 ^ k) + (W / 2 ^ k + A) / 2 ^ m * 2 ^ (k + m) := by
    have hWsplit : W = W % 2 ^ k + W / 2 ^ k * 2 ^ k := div_mod_eq W (2 ^ k)
    have htsplit : W / 2 ^ k + A = (W / 2 ^ k + A) % 2 ^ m + (W / 2 ^ k + A) / 2 ^ m * 2 ^ m :=
      div_mod_eq _ (2 ^ m)
    rw [hpow]
    calc W + A * 2 ^ k
        = (W % 2 ^ k + W / 2 ^ k * 2 ^ k) + A * 2 ^ k := by conv_lhs => rw [hWsplit]
      _ = W % 2 ^ k + (W / 2 ^ k + A) * 2 ^ k := by ring
      _ = W % 2 ^ k + ((W / 2 ^ k + A) % 2 ^ m + (W / 2 ^ k + A) / 2 ^ m * 2 ^ m) * 2 ^ k := by
            conv_lhs => rw [htsplit]
      _ = (W % 2 ^ k + (W / 2 ^ k + A) % 2 ^ m * 2 ^ k) +
          (W / 2 ^ k + A) / 2 ^ m * (2 ^ m * 2 ^ k) := by ring
  exact ⟨hb, hW', heq⟩

private theorem sub_mod_int_eq {q A M : Nat} (hq : q < M) (hA : A < M) :
    (q : Int) - (A : Int) = (((M + q - A) % M : Nat) : Int) - ((if q < A then 1 else 0 : Nat) : Int) * (M : Int) := by
  by_cases hlt : q < A
  · rw [if_pos hlt]
    have hmod : (M + q - A) % M = M + q - A := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hle : A ≤ M + q := by omega
    zify [hle]; ring
  · rw [if_neg hlt]
    have hle : A ≤ q := Nat.le_of_not_lt hlt
    have hmod : (M + q - A) % M = q - A := by
      have : M + q - A = (q - A) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    zify [hle]; ring

private theorem slice_sub_step (W A k m N : Nat) (hkm : k + m = N) (hW : W < 2 ^ N) (hA : A < 2 ^ m) :
    let b : Nat := if W / 2 ^ k < A then 1 else 0
    let W' := W % 2 ^ k + ((2 ^ m + W / 2 ^ k - A) % 2 ^ m) * 2 ^ k
    b ≤ 1 ∧ W' < 2 ^ N ∧
    (W : Int) - (A : Int) * (2 ^ k : Int) = (W' : Int) - (b : Int) * (2 ^ N : Int) := by
  subst hkm
  dsimp only
  have hpow : 2 ^ (k + m) = 2 ^ m * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have hdivW : W / 2 ^ k < 2 ^ m := div_lt_of_lt_mul (by positivity) (by rw [← hpow]; exact hW)
  have hWsplit : W = W % 2 ^ k + W / 2 ^ k * 2 ^ k := div_mod_eq W (2 ^ k)
  have hW' : W % 2 ^ k + (2 ^ m + W / 2 ^ k - A) % 2 ^ m * 2 ^ k < 2 ^ (k + m) :=
    mod_add_mul_lt (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  refine ⟨by split_ifs <;> decide, hW', ?_⟩
  have hsub := sub_mod_int_eq hdivW hA
  have hWsplitZ : (W : Int) = (W % 2 ^ k : Nat) + (W / 2 ^ k : Nat) * (2 ^ k : Int) := by
    exact_mod_cast hWsplit
  have hpowZ : (2 ^ (k + m) : Int) = (2 ^ m : Int) * (2 ^ k : Int) := by exact_mod_cast hpow
  have hcastW' : ((W % 2 ^ k + (2 ^ m + W / 2 ^ k - A) % 2 ^ m * 2 ^ k : Nat) : Int) =
      (W % 2 ^ k : Nat) + (((2 ^ m + W / 2 ^ k - A) % 2 ^ m : Nat) : Int) * (2 ^ k : Int) := by
    push_cast; rfl
  rw [hcastW']
  calc (W : Int) - (A : Int) * 2 ^ k
      = ((W % 2 ^ k : Nat) + (W / 2 ^ k : Nat) * 2 ^ k) - (A : Int) * 2 ^ k := by
          conv_lhs => rw [hWsplitZ]
    _ = (W % 2 ^ k : Nat) + ((W / 2 ^ k : Nat) - (A : Int)) * 2 ^ k := by ring
    _ = (W % 2 ^ k : Nat) + ((((2 ^ m + W / 2 ^ k - A) % 2 ^ m : Nat) : Int) -
          ((if W / 2 ^ k < A then 1 else 0 : Nat) : Int) * (2 ^ m : Int)) * 2 ^ k := by
          rw [hsub]; push_cast; rfl
    _ = (W % 2 ^ k : Nat) + (((2 ^ m + W / 2 ^ k - A) % 2 ^ m : Nat) : Int) * 2 ^ k -
          ((if W / 2 ^ k < A then 1 else 0 : Nat) : Int) * ((2 ^ m : Int) * 2 ^ k) := by ring
    _ = (W % 2 ^ k : Nat) + (((2 ^ m + W / 2 ^ k - A) % 2 ^ m : Nat) : Int) * 2 ^ k -
          ((if W / 2 ^ k < A then 1 else 0 : Nat) : Int) * 2 ^ (k + m) := by rw [← hpowZ]

private theorem fold_F1_comb
    (Whi H w1 w2 w3 w4 Wlo_s b1 b2 b3 b4 b5 h224m h224d h246m h246d h250m h250d h252m h252d : Int)
    (z1 : Whi + h224m * 2 ^ 29 = w1 + b1 * 2 ^ 253)
    (z2 : w1 + h246m * 2 ^ 7 = w2 + b2 * 2 ^ 253)
    (z3 : w2 - h250m * 2 ^ 3 = w3 - b3 * 2 ^ 253)
    (z4 : w3 + h252m * 2 = w4 + b4 * 2 ^ 253)
    (z5 : 1 + 8 * w4 + H = Wlo_s + b5 * 2 ^ 256)
    (zH224 : H = h224m + h224d * 2 ^ 224)
    (zH246 : H = h246m + h246d * 2 ^ 246)
    (zH250 : H = h250m + h250d * 2 ^ 250)
    (zH252 : H = h252m + h252d * 2 ^ 252) :
    1 + 8 * Whi + (2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1) * H =
      Wlo_s + 2 ^ 256 * (h224d + h246d - h250d + h252d + b1 + b2 + b4 + b5 - b3) := by
  have q1 : 8 * Whi = 8 * w1 + b1 * 2 ^ 256 - h224m * 2 ^ 32 := by
    have := congrArg (8 * ·) z1; linear_combination this
  have q2 : 8 * w1 = 8 * w2 + b2 * 2 ^ 256 - h246m * 2 ^ 10 := by
    have := congrArg (8 * ·) z2; linear_combination this
  have q3 : 8 * w2 = 8 * w3 - b3 * 2 ^ 256 + h250m * 2 ^ 6 := by
    have := congrArg (8 * ·) z3; linear_combination this
  have q4 : 8 * w3 = 8 * w4 + b4 * 2 ^ 256 - h252m * 2 ^ 4 := by
    have := congrArg (8 * ·) z4; linear_combination this
  have hS : (2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1) * H =
      2 ^ 32 * (h224m + h224d * 2 ^ 224) + 2 ^ 10 * (h246m + h246d * 2 ^ 246) -
      2 ^ 6 * (h250m + h250d * 2 ^ 250) + 2 ^ 4 * (h252m + h252d * 2 ^ 252) + H := by
    rw [← zH224, ← zH246, ← zH250, ← zH252]; ring
  rw [q1, q2, q3, q4, hS]
  linear_combination z5

private theorem fold_F1_qbounds {Whi H W : Nat} {Q : Int}
    (hWhi : Whi < 2 ^ 253) (hH : H < 2 ^ 256) (hW : W < 2 ^ 256)
    (hQeq : ((1 + 8 * Whi + secpC * H : Nat) : Int) = (W : Int) + 2 ^ 256 * Q) :
    0 ≤ Q ∧ Q ≤ secpC := by
  have hbound : 1 + 8 * Whi + secpC * H < (secpC + 1) * 2 ^ 256 := by
    have : secpC * H ≤ secpC * (2 ^ 256 - 1) := Nat.mul_le_mul_left secpC (Nat.le_sub_one_of_lt hH)
    unfold secpC at *; omega
  have hboundZ : ((1 + 8 * Whi + secpC * H : Nat) : Int) < ((secpC : Int) + 1) * 2 ^ 256 := by
    exact_mod_cast hbound
  have hWltZ : (W : Int) < 2 ^ 256 := by exact_mod_cast hW
  omega

private theorem div256_le_one {w4 H : Nat} (hw4 : w4 < 2 ^ 253) (hH : H < 2 ^ 256) :
    (1 + 8 * w4 + H) / 2 ^ 256 ≤ 1 :=
  div_le_one_of_lt (by positivity) (by omega)

private theorem cast_add_mul_pow {a b d e k n : Nat} (h : a + b * 2 ^ k = d + e * 2 ^ n) :
    (a : Int) + (b : Int) * (2 : Int) ^ k = (d : Int) + (e : Int) * (2 : Int) ^ n := by
  have := congrArg (Nat.cast (R := Int)) h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this

private theorem cast_div_mod_pow (a k : Nat) :
    (a : Int) = ((a % 2 ^ k : Nat) : Int) + ((a / 2 ^ k : Nat) : Int) * (2 : Int) ^ k := by
  have := congrArg (Nat.cast (R := Int)) (div_mod_eq a (2 ^ k))
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this

private theorem cast_f1_step5 {w4 H Wlo b5 : Nat} (h : 1 + 8 * w4 + H = Wlo + b5 * 2 ^ 256) :
    (1 : Int) + 8 * (w4 : Int) + (H : Int) = (Wlo : Int) + (b5 : Int) * (2 : Int) ^ 256 := by
  have := congrArg (Nat.cast (R := Int)) h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using this

private theorem cast_f3_step5 {w4 Q w5 u5 : Nat} (h : w4 + Q = w5 + u5 * 2 ^ 66) :
    (w4 : Int) + (Q : Int) = (w5 : Int) + (u5 : Int) * (2 : Int) ^ 66 := by
  have := congrArg (Nat.cast (R := Int)) h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this

theorem fold_F1_exact {Whi H w1 w2 w3 w4 Wlo_s b1 b2 b3 b4 b5 : Nat}
    (hWhi : Whi < 2 ^ 253) (hH : H < 2 ^ 256)
    (hb1_def : b1 = (Whi / 2 ^ 29 + H % 2 ^ 224) / 2 ^ 224)
    (hw1_def : w1 = Whi % 2 ^ 29 + (Whi / 2 ^ 29 + H % 2 ^ 224) % 2 ^ 224 * 2 ^ 29)
    (hb2_def : b2 = (w1 / 2 ^ 7 + H % 2 ^ 246) / 2 ^ 246)
    (hw2_def : w2 = w1 % 2 ^ 7 + (w1 / 2 ^ 7 + H % 2 ^ 246) % 2 ^ 246 * 2 ^ 7)
    (hb3_def : b3 = if w2 / 2 ^ 3 < H % 2 ^ 250 then 1 else 0)
    (hw3_def : w3 = w2 % 2 ^ 3 + (2 ^ 250 + w2 / 2 ^ 3 - H % 2 ^ 250) % 2 ^ 250 * 2 ^ 3)
    (hb4_def : b4 = (w3 / 2 + H % 2 ^ 252) / 2 ^ 252)
    (hw4_def : w4 = w3 % 2 + (w3 / 2 + H % 2 ^ 252) % 2 ^ 252 * 2)
    (hb5_def : b5 = (1 + 8 * w4 + H) / 2 ^ 256)
    (hWlo_def : Wlo_s = (1 + 8 * w4 + H) % 2 ^ 256) :
    let Q_int : Int := ((H / 2 ^ 224 : Nat) : Int) + ((H / 2 ^ 246 : Nat) : Int) -
                       ((H / 2 ^ 250 : Nat) : Int) + ((H / 2 ^ 252 : Nat) : Int) +
                       (b1 : Int) + b2 + b4 + b5 - b3
    b1 ≤ 1 ∧ b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1 ∧ b5 ≤ 1 ∧
    w1 < 2 ^ 253 ∧ w2 < 2 ^ 253 ∧ w3 < 2 ^ 253 ∧ w4 < 2 ^ 253 ∧ Wlo_s < 2 ^ 256 ∧
    ((1 + 8 * Whi + secpC * H : Nat) : Int) = (Wlo_s : Int) + (2 ^ 256 : Int) * Q_int ∧
    0 ≤ Q_int ∧ Q_int ≤ (secpC : Int) := by
  intro Q_int
  obtain ⟨hb1, hw1, heq1⟩ := slice_add_step Whi (H % 2 ^ 224) 29 224 253 rfl hWhi (Nat.mod_lt _ (by positivity))
  rw [← hb1_def] at hb1 heq1; rw [← hw1_def] at hw1 heq1
  obtain ⟨hb2, hw2, heq2⟩ := slice_add_step w1 (H % 2 ^ 246) 7 246 253 rfl hw1 (Nat.mod_lt _ (by positivity))
  rw [← hb2_def] at hb2 heq2; rw [← hw2_def] at hw2 heq2
  obtain ⟨hb3, hw3, heq3⟩ := slice_sub_step w2 (H % 2 ^ 250) 3 250 253 rfl hw2 (Nat.mod_lt _ (by positivity))
  rw [← hb3_def] at hb3 heq3; rw [← hw3_def] at hw3 heq3
  obtain ⟨hb4, hw4, heq4⟩ := slice_add_step w3 (H % 2 ^ 252) 1 252 253 rfl hw3 (Nat.mod_lt _ (by positivity))
  simp only [Nat.pow_one] at hb4 hw4 heq4
  rw [← hb4_def] at hb4 heq4; rw [← hw4_def] at hw4 heq4
  have hb5 : b5 ≤ 1 := by rw [hb5_def]; exact div256_le_one hw4 hH
  have hWlo_s : Wlo_s < 2 ^ 256 := by rw [hWlo_def]; exact Nat.mod_lt _ (by positivity)
  have heq5 : 1 + 8 * w4 + H = Wlo_s + b5 * 2 ^ 256 := by
    rw [hWlo_def, hb5_def]; exact div_mod_eq (1 + 8 * w4 + H) (2 ^ 256)
  have hEq : ((1 + 8 * Whi + secpC * H : Nat) : Int) = (Wlo_s : Int) + (2 ^ 256 : Int) * Q_int := by
    have hL : ((1 + 8 * Whi + secpC * H : Nat) : Int) =
        1 + 8 * (Whi : Int) + (2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1) * (H : Int) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul, secpC_decomp]
      norm_num
    rw [hL]
    have z4 : (w3 : Int) + ((H % 2 ^ 252 : Nat) : Int) * 2 = (w4 : Int) + (b4 : Int) * 2 ^ 253 := by
      have := congrArg (Nat.cast (R := Int)) heq4
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    exact fold_F1_comb Whi H w1 w2 w3 w4 Wlo_s b1 b2 b3 b4 b5
      ((H % 2 ^ 224 : Nat) : Int) ((H / 2 ^ 224 : Nat) : Int)
      ((H % 2 ^ 246 : Nat) : Int) ((H / 2 ^ 246 : Nat) : Int)
      ((H % 2 ^ 250 : Nat) : Int) ((H / 2 ^ 250 : Nat) : Int)
      ((H % 2 ^ 252 : Nat) : Int) ((H / 2 ^ 252 : Nat) : Int)
      (cast_add_mul_pow heq1) (cast_add_mul_pow heq2) heq3
      z4 (cast_f1_step5 heq5)
      (cast_div_mod_pow H 224) (cast_div_mod_pow H 246)
      (cast_div_mod_pow H 250) (cast_div_mod_pow H 252)
  obtain ⟨hQ0, hQ1⟩ := fold_F1_qbounds hWhi hH hWlo_s hEq
  exact ⟨hb1, hb2, hb3, hb4, hb5, hw1, hw2, hw3, hw4, hWlo_s, hEq, hQ0, hQ1⟩

private theorem fold_F2_core (h224 h246 h250 h252 b1 b2 b3 b4 b5 hLo : Nat)
    (hh246 : h246 < 2 ^ 10) (hh250 : h250 = h246 / 16) (hh252 : h252 = h246 / 64)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (hhLo : hLo < 2 ^ 22) (hHdiv : h224 = hLo + h246 * 2 ^ 22)
    (hQnonneg : 0 ≤ (h224 : Int) + (h246 : Int) - (h250 : Int) + (h252 : Int) +
                    (b1 : Int) + b2 + b4 + b5 - b3) :
    let bs := b1 + b2 + b4 + b5
    let sp := h246 - h250 + h252 + bs
    let c22p := (hLo + sp) / 2 ^ 22
    let hMid := (hLo + sp) % 2 ^ 22
    let c22m := if hMid < b3 then 1 else 0
    let hFin := (2 ^ 22 + hMid - b3) % 2 ^ 22
    let qHi := h246 + c22p - c22m
    let Q : Nat := hFin + qHi * 2 ^ 22
    bs ≤ 4 ∧ h250 ≤ h246 ∧ sp < 2 ^ 10 ∧
    c22p ≤ 1 ∧ c22m ≤ 1 ∧
    h246 + c22p < 2 ^ 11 ∧ c22m ≤ h246 + c22p ∧
    (Q : Int) = (h224 : Int) + (h246 : Int) - (h250 : Int) + (h252 : Int) +
                (b1 : Int) + b2 + b4 + b5 - b3 := by
  intro bs sp c22p hMid c22m hFin qHi Q
  have h250_le : h250 ≤ h246 := by rw [hh250]; exact Nat.div_le_self _ _
  have hsp_lt : sp < 2 ^ 10 := by
    change h246 - h250 + h252 + (b1 + b2 + b4 + b5) < 2 ^ 10
    rw [hh250, hh252]; omega
  have hsum_lt : hLo + sp < 2 * 2 ^ 22 := by
    have : ∀ x y : Nat, x < 2 ^ 22 → y < 2 ^ 10 → x + y < 2 * 2 ^ 22 := fun _ _ _ _ => by omega
    exact this _ _ hhLo hsp_lt
  have hc22p : c22p ≤ 1 := div_le_one_of_lt (by positivity) hsum_lt
  have hhMid : hMid < 2 ^ 22 := Nat.mod_lt _ (by positivity)
  have hc22m : c22m ≤ 1 := by change (if hMid < b3 then 1 else 0) ≤ 1; split_ifs <;> decide
  have hhFin : hFin < 2 ^ 22 := Nat.mod_lt _ (by positivity)
  have h1 : hLo + sp = hMid + c22p * 2 ^ 22 := div_mod_eq (hLo + sp) (2 ^ 22)
  have h2 : (hMid : Int) - (b3 : Int) = (hFin : Int) - (c22m : Int) * 2 ^ 22 := by
    have := sub_mod_int_eq hhMid (show b3 < 2 ^ 22 by omega)
    exact_mod_cast this
  have hspZ : (sp : Int) = (h246 : Int) - h250 + h252 + b1 + b2 + b4 + b5 := by
    change ((h246 - h250 + h252 + (b1 + b2 + b4 + b5) : Nat) : Int) = _
    zify [h250_le]; ring
  have hQ_comb :
      (hFin : Int) + ((h246 : Int) + c22p - c22m) * 2 ^ 22 =
      (h224 : Int) + h246 - h250 + h252 + b1 + b2 + b4 + b5 - b3 := by
    have h1Z : (hLo : Int) + sp = hMid + c22p * 2 ^ 22 := by exact_mod_cast h1
    have hHZ : (h224 : Int) = hLo + h246 * 2 ^ 22 := by exact_mod_cast hHdiv
    have hcomb : ∀ a b c d e f g h i j k l m n o : Int,
        a = j + b * 2 ^ 22 → k = b - c + d + e + f + h + i → j + k = m + l * 2 ^ 22 →
        m - g = o - n * 2 ^ 22 → o + (b + l - n) * 2 ^ 22 = a + b - c + d + e + f + h + i - g := by
      intro a b c d e f g h i j k l m n o h1 h2 h3 h4
      linear_combination -h1 + h2 - h3 - h4
    exact hcomb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hHZ hspZ h1Z h2
  have hqHi_lt : h246 + c22p < 2 ^ 11 := by
    have : ∀ x y : Nat, x < 2 ^ 10 → y ≤ 1 → x + y < 2 ^ 11 := fun _ _ _ _ => by omega
    exact this _ _ hh246 hc22p
  have hqHi_nonneg : c22m ≤ h246 + c22p := by
    have : ∀ (f a c : Nat) (Qv : Int), f < 2 ^ 22 → 0 ≤ Qv → (f : Int) + ((a : Int) - c) * 2 ^ 22 = Qv → c ≤ a := by
      intros; omega
    exact this hFin (h246 + c22p) c22m _ hhFin hQnonneg (by push_cast; exact hQ_comb)
  refine ⟨by change b1 + b2 + b4 + b5 ≤ 4; omega, h250_le, hsp_lt, hc22p, hc22m, hqHi_lt, hqHi_nonneg, ?_⟩
  change ((hFin + (h246 + c22p - c22m) * 2 ^ 22 : Nat) : Int) = _
  zify [hqHi_nonneg]; exact hQ_comb

theorem fold_F2_exact (H b1 b2 b3 b4 b5 : Nat)
    (hH : H < 2 ^ 256) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (hQnonneg : 0 ≤ ((H / 2 ^ 224 : Nat) : Int) + ((H / 2 ^ 246 : Nat) : Int) -
                    ((H / 2 ^ 250 : Nat) : Int) + ((H / 2 ^ 252 : Nat) : Int) +
                    (b1 : Int) + b2 + b4 + b5 - b3) :
    let bs := b1 + b2 + b4 + b5
    let sp := H / 2 ^ 246 - H / 2 ^ 250 + H / 2 ^ 252 + bs
    let hLo := (H / 2 ^ 224) % 2 ^ 22
    let t1 := hLo + sp
    let c22p := t1 / 2 ^ 22
    let hMid := t1 % 2 ^ 22
    let c22m := if hMid < b3 then 1 else 0
    let hFin := (2 ^ 22 + hMid - b3) % 2 ^ 22
    let qHi := H / 2 ^ 246 + c22p - c22m
    let Q : Nat := hFin + qHi * 2 ^ 22
    bs ≤ 4 ∧ H / 2 ^ 250 ≤ H / 2 ^ 246 ∧ sp < 2 ^ 10 ∧
    c22p ≤ 1 ∧ c22m ≤ 1 ∧
    H / 2 ^ 246 + c22p < 2 ^ 11 ∧ c22m ≤ H / 2 ^ 246 + c22p ∧
    (Q : Int) = ((H / 2 ^ 224 : Nat) : Int) + ((H / 2 ^ 246 : Nat) : Int) -
                ((H / 2 ^ 250 : Nat) : Int) + ((H / 2 ^ 252 : Nat) : Int) +
                (b1 : Int) + b2 + b4 + b5 - b3 := by
  dsimp only
  have hh246 : H / 2 ^ 246 < 2 ^ 10 :=
    div_lt_of_lt_mul (by positivity) (by rw [show 2 ^ 10 * 2 ^ 246 = 2 ^ 256 by norm_num]; exact hH)
  have hh250 : H / 2 ^ 250 = (H / 2 ^ 246) / 16 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have hh252 : H / 2 ^ 252 = (H / 2 ^ 246) / 64 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have hHdiv : H / 2 ^ 224 = (H / 2 ^ 224) % 2 ^ 22 + (H / 2 ^ 246) * 2 ^ 22 := by
    have := div_mod_eq (H / 2 ^ 224) (2 ^ 22)
    rwa [Nat.div_div_eq_div_mul, show 2 ^ 224 * 2 ^ 22 = 2 ^ 246 by norm_num] at this
  exact fold_F2_core _ _ _ _ b1 b2 b3 b4 b5 _ hh246 hh250 hh252 hb1 hb2 hb3 hb4 hb5
    (Nat.mod_lt _ (by positivity)) hHdiv hQnonneg

private theorem fold_F3_comb
    (w0 Q w1 w2 w3 w4 w5 u1 u2 u3 u4 u5 : Int)
    (z1 : w0 + Q * 2 ^ 32 = w1 + u1 * 2 ^ 66)
    (z2 : w1 + Q * 2 ^ 10 = w2 + u2 * 2 ^ 66)
    (z3 : w2 - Q * 2 ^ 6 = w3 - u3 * 2 ^ 66)
    (z4 : w3 + Q * 2 ^ 4 = w4 + u4 * 2 ^ 66)
    (z5 : w4 + Q = w5 + u5 * 2 ^ 66) :
    w0 + (2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1) * Q = w5 + 2 ^ 66 * (u1 + u2 + u4 + u5 - u3) := by
  linear_combination z1 + z2 + z3 + z4 + z5

private theorem fold_F3_ustep {Q w0 w5 u1 u2 u3 u4 u5 : Nat}
    (hCQ : secpC * Q < 2 ^ 65) (hw0 : w0 < 2 ^ 66) (hw5 : w5 < 2 ^ 66)
    (h1 : u1 ≤ 1) (h2 : u2 ≤ 1) (h3 : u3 ≤ 1) (h4 : u4 ≤ 1) (h5 : u5 ≤ 1)
    (hZ : ((w0 + secpC * Q : Nat) : Int) = (w5 : Int) + 2 ^ 66 * ((u1 : Int) + u2 + u4 + u5 - u3)) :
    u1 + u2 + u4 + u5 ≤ 4 ∧ u3 ≤ u1 + u2 + u4 + u5 ∧ u1 + u2 + u4 + u5 - u3 ≤ 1 ∧
    w0 + secpC * Q = w5 + 2 ^ 66 * (u1 + u2 + u4 + u5 - u3) := by
  have hCQZ : ((secpC * Q : Nat) : Int) < 2 ^ 65 := by exact_mod_cast hCQ
  have hw0Z : (w0 : Int) < 2 ^ 66 := by exact_mod_cast hw0
  have hw5Z : (w5 : Int) < 2 ^ 66 := by exact_mod_cast hw5
  refine ⟨by omega, by omega, by omega, ?_⟩
  have : ((w0 + secpC * Q : Nat) : Int) = ((w5 + 2 ^ 66 * (u1 + u2 + u4 + u5 - u3) : Nat) : Int) := by
    rw [hZ]; zify [show u3 ≤ u1 + u2 + u4 + u5 by omega]
  exact_mod_cast this

private theorem fold_F3_bhi_imp {Wlo_s Q W2 b : Nat}
    (hW : Wlo_s < 2 ^ 256) (hQ : Q ≤ secpC + 1) (hCQ : secpC * Q < 2 ^ 65)
    (heq : Wlo_s + secpC * Q = W2 + 2 ^ 256 * b) (hb1 : b = 1) :
    W2 < 2 ^ 65 ∧ W2 % 2 ^ 66 = W2 ∧ W2 + secpC < 2 ^ 65 ∧ W2 + secpC < p := by
  subst hb1
  have hlt : W2 < secpC * Q := by omega
  have hlt65 : W2 < 2 ^ 65 := lt_trans hlt hCQ
  have hadd65 : W2 + secpC < 2 ^ 65 := by
    have h1 : secpC * Q ≤ secpC * (secpC + 1) := Nat.mul_le_mul_left secpC hQ
    have h2 := secpC_mul_succ_add_c_lt_2_65
    omega
  exact ⟨hlt65, Nat.mod_eq_of_lt (lt_trans hlt65 (by norm_num)), hadd65, lt_trans hadd65 two_65_lt_p⟩

private theorem fold_F3_wlo3_lt {Wlo_s Q W2 b : Nat}
    (hW : Wlo_s < 2 ^ 256) (hQ : Q ≤ secpC + 1) (hCQ : secpC * Q < 2 ^ 65)
    (hb : b ≤ 1) (hW2 : W2 < 2 ^ 256) (heq : Wlo_s + secpC * Q = W2 + 2 ^ 256 * b) :
    W2 + b * secpC < 2 ^ 256 := by
  by_cases hb1 : b = 1
  · have h := fold_F3_bhi_imp hW hQ hCQ heq hb1
    rw [hb1, Nat.one_mul]
    exact lt_trans h.2.2.1 (by norm_num)
  · have hb0 : b = 0 := by omega
    rw [hb0, Nat.zero_mul, Nat.add_zero]
    exact hW2

private theorem fold_F3_tail {Wlo_s Q w5 U : Nat}
    (hW : Wlo_s < 2 ^ 256) (hQ : Q ≤ secpC + 1) (hCQ : secpC * Q < 2 ^ 65)
    (hw5 : w5 < 2 ^ 66) (hU : U ≤ 1)
    (hEq66 : Wlo_s % 2 ^ 66 + secpC * Q = w5 + 2 ^ 66 * U) :
    let mid := Wlo_s / 2 ^ 66 + U
    let bHi := mid / 2 ^ 190
    let Wlo_s2 := w5 + (mid % 2 ^ 190) * 2 ^ 66
    let Wlo_s3 := Wlo_s2 + bHi * secpC
    Wlo_s + secpC * Q = Wlo_s2 + 2 ^ 256 * bHi ∧
    bHi ≤ 1 ∧ Wlo_s2 < 2 ^ 256 ∧
    (bHi = 1 → Wlo_s2 < 2 ^ 65 ∧ Wlo_s2 % 2 ^ 66 = Wlo_s2 ∧ Wlo_s2 + secpC < 2 ^ 65 ∧ Wlo_s2 + secpC < p) ∧
    Wlo_s3 < 2 ^ 256 ∧
    Wlo_s3 % p = (Wlo_s + secpC * Q) % p := by
  dsimp only
  have hWdiv : Wlo_s / 2 ^ 66 < 2 ^ 190 :=
    div_lt_of_lt_mul (by positivity) (by rw [show 2 ^ 190 * 2 ^ 66 = 2 ^ 256 by norm_num]; exact hW)
  have hmid_lt : Wlo_s / 2 ^ 66 + U < 2 * 2 ^ 190 := by
    have : ∀ x u : Nat, x < 2 ^ 190 → u ≤ 1 → x + u < 2 * 2 ^ 190 := fun _ _ _ _ => by omega
    exact this _ _ hWdiv hU
  have hbHi : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 ≤ 1 := div_le_one_of_lt (by positivity) hmid_lt
  have hWlo_s2 : w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 < 2 ^ 256 :=
    mod_add_mul_lt hw5 (Nat.mod_lt _ (by positivity))
  have hEq256 : Wlo_s + secpC * Q =
      (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) + 2 ^ 256 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by
    have hWs := div_mod_eq Wlo_s (2 ^ 66)
    have hms := div_mod_eq (Wlo_s / 2 ^ 66 + U) (2 ^ 190)
    have h256 : 2 ^ 66 * 2 ^ 190 = 2 ^ 256 := by norm_num
    calc Wlo_s + secpC * Q
        = (Wlo_s % 2 ^ 66 + (Wlo_s / 2 ^ 66) * 2 ^ 66) + secpC * Q := by conv_lhs => rw [hWs]
      _ = (Wlo_s % 2 ^ 66 + secpC * Q) + (Wlo_s / 2 ^ 66) * 2 ^ 66 := by ring
      _ = (w5 + 2 ^ 66 * U) + (Wlo_s / 2 ^ 66) * 2 ^ 66 := by rw [hEq66]
      _ = w5 + (Wlo_s / 2 ^ 66 + U) * 2 ^ 66 := by ring
      _ = w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190 + ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) * 2 ^ 190) * 2 ^ 66 := by
            conv_lhs => rw [hms]
      _ = (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) +
          (2 ^ 66 * 2 ^ 190) * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by ring
      _ = (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) +
          2 ^ 256 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by rw [h256]
  have hmodp : ∀ (W2 b : Nat), Wlo_s + secpC * Q = W2 + 2 ^ 256 * b →
      (W2 + b * secpC) % p = (Wlo_s + secpC * Q) % p := by
    intro W2 b heq
    rw [heq, secp256k1_fold_mod_p, Nat.mul_comm secpC b]
  exact ⟨hEq256, hbHi, hWlo_s2, fold_F3_bhi_imp hW hQ hCQ hEq256,
    fold_F3_wlo3_lt hW hQ hCQ hbHi hWlo_s2 hEq256, hmodp _ _ hEq256⟩

theorem fold_F3_exact {Wlo_s Q w1 w2 w3 w4 w5 u1 u2 u3 u4 u5 U bHi Wlo_s2 Wlo_s3 : Nat}
    (hW : Wlo_s < 2 ^ 256) (hQ : Q ≤ secpC + 1)
    (hu1_def : u1 = (Wlo_s % 2 ^ 66 / 2 ^ 32 + Q) / 2 ^ 34)
    (hw1_def : w1 = Wlo_s % 2 ^ 66 % 2 ^ 32 + (Wlo_s % 2 ^ 66 / 2 ^ 32 + Q) % 2 ^ 34 * 2 ^ 32)
    (hu2_def : u2 = (w1 / 2 ^ 10 + Q) / 2 ^ 56)
    (hw2_def : w2 = w1 % 2 ^ 10 + (w1 / 2 ^ 10 + Q) % 2 ^ 56 * 2 ^ 10)
    (hu3_def : u3 = if w2 / 2 ^ 6 < Q then 1 else 0)
    (hw3_def : w3 = w2 % 2 ^ 6 + (2 ^ 60 + w2 / 2 ^ 6 - Q) % 2 ^ 60 * 2 ^ 6)
    (hu4_def : u4 = (w3 / 2 ^ 4 + Q) / 2 ^ 62)
    (hw4_def : w4 = w3 % 2 ^ 4 + (w3 / 2 ^ 4 + Q) % 2 ^ 62 * 2 ^ 4)
    (hu5_def : u5 = (w4 + Q) / 2 ^ 66)
    (hw5_def : w5 = (w4 + Q) % 2 ^ 66)
    (hU_def : U = u1 + u2 + u4 + u5 - u3)
    (hbHi_def : bHi = (Wlo_s / 2 ^ 66 + U) / 2 ^ 190)
    (hWlo2_def : Wlo_s2 = w5 + (Wlo_s / 2 ^ 66 + U) % 2 ^ 190 * 2 ^ 66)
    (hWlo3_def : Wlo_s3 = Wlo_s2 + bHi * secpC) :
    u1 ≤ 1 ∧ u2 ≤ 1 ∧ u3 ≤ 1 ∧ u4 ≤ 1 ∧ u5 ≤ 1 ∧
    u1 + u2 + u4 + u5 ≤ 4 ∧ u3 ≤ u1 + u2 + u4 + u5 ∧ U ≤ 1 ∧
    w5 < 2 ^ 66 ∧
    Wlo_s % 2 ^ 66 + secpC * Q = w5 + 2 ^ 66 * U ∧
    Wlo_s + secpC * Q = Wlo_s2 + 2 ^ 256 * bHi ∧
    bHi ≤ 1 ∧ Wlo_s2 < 2 ^ 256 ∧
    (bHi = 1 → Wlo_s2 < 2 ^ 65 ∧ Wlo_s2 % 2 ^ 66 = Wlo_s2 ∧ Wlo_s2 + secpC < 2 ^ 65 ∧ Wlo_s2 + secpC < p) ∧
    Wlo_s3 < 2 ^ 256 ∧
    Wlo_s3 % p = (Wlo_s + secpC * Q) % p := by
  have hQ_lt : Q < 2 ^ 33 := lt_of_le_of_lt hQ secpC_succ_lt_2_33
  have hCQ : secpC * Q < 2 ^ 65 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left secpC hQ) secpC_mul_succ_lt_2_65
  have hw0 : Wlo_s % 2 ^ 66 < 2 ^ 66 := Nat.mod_lt _ (by positivity)
  obtain ⟨hu1, hw1, heq1⟩ := slice_add_step (Wlo_s % 2 ^ 66) Q 32 34 66 rfl hw0 (lt_trans hQ_lt (by norm_num))
  rw [← hu1_def] at hu1 heq1; rw [← hw1_def] at hw1 heq1
  obtain ⟨hu2, hw2, heq2⟩ := slice_add_step w1 Q 10 56 66 rfl hw1 (lt_trans hQ_lt (by norm_num))
  rw [← hu2_def] at hu2 heq2; rw [← hw2_def] at hw2 heq2
  obtain ⟨hu3, hw3, heq3⟩ := slice_sub_step w2 Q 6 60 66 rfl hw2 (lt_trans hQ_lt (by norm_num))
  rw [← hu3_def] at hu3 heq3; rw [← hw3_def] at hw3 heq3
  obtain ⟨hu4, hw4, heq4⟩ := slice_add_step w3 Q 4 62 66 rfl hw3 (lt_trans hQ_lt (by norm_num))
  rw [← hu4_def] at hu4 heq4; rw [← hw4_def] at hw4 heq4
  have hu5 : u5 ≤ 1 := by
    rw [hu5_def]
    exact div_le_one_of_lt (by positivity) (by
      have : ∀ x y : Nat, x < 2 ^ 66 → y < 2 ^ 33 → x + y < 2 * 2 ^ 66 := fun _ _ _ _ => by omega
      exact this w4 Q hw4 hQ_lt)
  have hw5 : w5 < 2 ^ 66 := by rw [hw5_def]; exact Nat.mod_lt _ (by positivity)
  have heq5 : w4 + Q = w5 + u5 * 2 ^ 66 := by rw [hw5_def, hu5_def]; exact div_mod_eq (w4 + Q) (2 ^ 66)
  have hEq66_int : ((Wlo_s % 2 ^ 66 + secpC * Q : Nat) : Int) =
      (w5 : Int) + 2 ^ 66 * ((u1 : Int) + u2 + u4 + u5 - u3) := by
    have hL : ((Wlo_s % 2 ^ 66 + secpC * Q : Nat) : Int) =
        ((Wlo_s % 2 ^ 66 : Nat) : Int) + (2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1) * (Q : Int) := by
      rw [Nat.cast_add, Nat.cast_mul, secpC_decomp]
    rw [hL]
    exact fold_F3_comb ((Wlo_s % 2 ^ 66 : Nat) : Int) Q w1 w2 w3 w4 w5 u1 u2 u3 u4 u5
      (cast_add_mul_pow heq1) (cast_add_mul_pow heq2) heq3
      (cast_add_mul_pow heq4) (cast_f3_step5 heq5)
  obtain ⟨hsum4, hu3_le, hU_le, hEq66⟩ := fold_F3_ustep hCQ hw0 hw5 hu1 hu2 hu3 hu4 hu5 hEq66_int
  rw [← hU_def] at hU_le hEq66
  obtain ⟨hEq256, hbHi, hWlo_s2, hbHi_imp, hWlo_s3, hmodp⟩ :=
    fold_F3_tail hW hQ hCQ hw5 hU_le hEq66
  rw [← hbHi_def] at hEq256 hbHi hbHi_imp hWlo_s3 hmodp
  rw [← hWlo2_def] at hEq256 hWlo_s2 hbHi_imp hWlo_s3 hmodp
  rw [← hWlo3_def] at hWlo_s3 hmodp
  exact ⟨hu1, hu2, hu3, hu4, hu5, hsum4, hu3_le, hU_le, hw5, hEq66,
    hEq256, hbHi, hWlo_s2, hbHi_imp, hWlo_s3, hmodp⟩

theorem fold_F4_norm_eq_mod (W : Nat) (hW : W < 2 ^ 256) :
    (if p ≤ W then W - p else W) = W % p := by
  have h2p := two_256_lt_two_p
  by_cases hle : p ≤ W
  · rw [if_pos hle]
    have hsub : W - p < p := by omega
    have heq : W = (W - p) + p := (Nat.sub_add_cancel hle).symm
    conv_rhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  · rw [if_neg hle]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_not_ge hle)).symm

theorem fold_end_to_end_mod_p (Whi H Wlo_s Q Wlo_s2 bHi : Nat)
    (h1 : 1 + 8 * Whi + secpC * H = Wlo_s + 2 ^ 256 * Q)
    (h2 : Wlo_s + secpC * Q = Wlo_s2 + 2 ^ 256 * bHi)
    (h3 : Wlo_s2 + bHi * secpC < 2 ^ 256) :
    (if p ≤ Wlo_s2 + bHi * secpC then Wlo_s2 + bHi * secpC - p else Wlo_s2 + bHi * secpC) =
      (1 + 8 * Whi + 2 ^ 256 * H) % p := by
  rw [fold_F4_norm_eq_mod _ h3]
  have hp1 : (1 + 8 * Whi + 2 ^ 256 * H) % p = (1 + 8 * Whi + secpC * H) % p :=
    secp256k1_fold_mod_p (1 + 8 * Whi) H
  have hp2 : (Wlo_s + 2 ^ 256 * Q) % p = (Wlo_s + secpC * Q) % p :=
    secp256k1_fold_mod_p Wlo_s Q
  have hp3 : (Wlo_s2 + 2 ^ 256 * bHi) % p = (Wlo_s2 + secpC * bHi) % p :=
    secp256k1_fold_mod_p Wlo_s2 bHi
  rw [hp1, h1, hp2, h2, hp3, Nat.mul_comm secpC bHi]

/-! ## Section 5: `qprogTqCtrl` Pure Arithmetic & `normalizeWloModP` Subtraction Arithmetic -/

private theorem qprog_false (X P C M : Nat) (hPC : P + C = M) (hX : X < P) :
    (M + (M - 1 - X) % M - C) % M = P - 1 - (X + P) % P := by
  have hxBar_lt : M - 1 - X < M := by omega
  have hsub : M + (M - 1 - X) - C = (P - 1 - X) + M := by omega
  have hp1X : P - 1 - X < M := by omega
  rw [Nat.mod_eq_of_lt hxBar_lt, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hp1X,
    Nat.add_mod_right, Nat.mod_eq_of_lt hX]

private theorem qprog_true_lt (X W P C M : Nat) (hPC : P + C = M) (hX : X < P) (hW : W < P) (hlt : X < W) :
    M ≤ M - 1 - X + W ∧ (M + (M - 1 - X + W) % M) % M = P - 1 - (X + P - W) % P ∧
    (M + (M - 1 - X + W) % M) % M < W := by
  have hge : M ≤ M - 1 - X + W := by omega
  have h1 : M - 1 - X + W = (W - X - 1) + M := by omega
  have h2 : W - X - 1 < M := by omega
  have h3 : X + P - W < P := by omega
  have h4 : W - X - 1 = P - 1 - (X + P - W) := by omega
  have h5 : W - X - 1 < W := by omega
  have hout : (M + (M - 1 - X + W) % M) % M = W - X - 1 := by
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
  rw [hout, Nat.mod_eq_of_lt h3]
  exact ⟨hge, h4, h5⟩

private theorem qprog_true_ge (X W P C M : Nat) (hPC : P + C = M) (hX : X < P) (hW : W < P) (hlt : ¬ (X < W)) :
    ¬ (M ≤ M - 1 - X + W) ∧ (M + (M - 1 - X + W) % M - C) % M = P - 1 - (X + P - W) % P ∧
    ¬ ((M + (M - 1 - X + W) % M - C) % M < W) := by
  have hnge : ¬ (M ≤ M - 1 - X + W) := by omega
  have h1 : M - 1 - X + W < M := by omega
  have h2 : M + (M - 1 - X + W) - C = (P - 1 - (X - W)) + M := by omega
  have h3 : P - 1 - (X - W) < M := by omega
  have h4 : X + P - W = (X - W) + P := by omega
  have h5 : X - W < P := by omega
  have h6 : ¬ (P - 1 - (X - W) < W) := by omega
  have hout : (M + (M - 1 - X + W) % M - C) % M = P - 1 - (X - W) := by
    rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt h3]
  rw [hout, h4, Nat.add_mod_right, Nat.mod_eq_of_lt h5]
  exact ⟨hnge, rfl, h6⟩

private theorem qprogTqCtrl_arith_core (X W P C M : Nat) (G : Bool)
    (hPC : P + C = M) (hX : X < P) (hW : W < P) :
    let xBar := M - 1 - X
    let sum := xBar + (if G then W else 0)
    let out1 := sum % M
    let high : Bool := G && decide (M ≤ xBar + W)
    let flag : Bool := !high
    let out2 := (M + out1 - (if flag then C else 0)) % M
    high = (G && decide (X < W)) ∧
    out2 = P - 1 - ((X + P - (if G then W else 0)) % P) ∧
    (G && decide (out2 < W)) = high := by
  intro xBar sum out1 high flag out2
  cases G
  · have hhigh : high = false := rfl
    have hflag : flag = true := rfl
    have hout2 : out2 = (M + (M - 1 - X) % M - C) % M := by
      change (M + (M - 1 - X + 0) % M - C) % M = _
      rw [Nat.add_zero]
    rw [hhigh, hout2]
    exact ⟨rfl, by simpa using qprog_false X P C M hPC hX, rfl⟩
  · by_cases hlt : X < W
    · obtain ⟨hge, heq, hltW⟩ := qprog_true_lt X W P C M hPC hX hW hlt
      have hhigh : high = true := by change (true && decide (M ≤ M - 1 - X + W)) = true; simp [hge]
      have hflag : flag = false := by change (!high) = false; rw [hhigh]; rfl
      have hout2 : out2 = (M + (M - 1 - X + W) % M) % M := by
        change (M + (M - 1 - X + W) % M - (if flag then C else 0)) % M = _
        rw [hflag]; simp
      rw [hhigh, hout2]
      exact ⟨by simp [hlt], by simpa using heq, by simp only [Bool.true_and, decide_eq_true hltW]⟩
    · obtain ⟨hnge, heq, hnltW⟩ := qprog_true_ge X W P C M hPC hX hW hlt
      have hhigh : high = false := by change (true && decide (M ≤ M - 1 - X + W)) = false; simp [hnge]
      have hflag : flag = true := by change (!high) = true; rw [hhigh]; rfl
      have hout2 : out2 = (M + (M - 1 - X + W) % M - C) % M := by
        change (M + (M - 1 - X + W) % M - (if flag then C else 0)) % M = _
        rw [hflag]; simp
      rw [hhigh, hout2]
      exact ⟨by simp [hlt], by simpa using heq, by simp only [Bool.true_and, decide_eq_false hnltW]⟩

theorem qprogTqCtrl_arith (X W : Nat) (G : Bool) (hX : X < p) (hW : W < p) :
    let xBar := 2 ^ 256 - 1 - X
    let sum := xBar + (if G then W else 0)
    let out1 := sum % 2 ^ 256
    let high : Bool := G && decide (2 ^ 256 ≤ xBar + W)
    let flag : Bool := !high
    let out2 := (2 ^ 256 + out1 - (if flag then secpC else 0)) % 2 ^ 256
    high = (G && decide (X < W)) ∧
    out2 = p - 1 - ((X + p - (if G then W else 0)) % p) ∧
    (G && decide (out2 < W)) = high :=
  qprogTqCtrl_arith_core X W p secpC (2 ^ 256) G secpC_add_p hX hW

private theorem norm_sub_ge_core {P D W lo : Nat}
    (hp : P = D + (2 ^ 32 - 977))
    (hW : W = lo + D) (hlo : lo < 2 ^ 33) (hle : P ≤ W) :
    ((lo + 2 ^ 32) % 2 ^ 33 + 977) % 2 ^ 33 = W - P := by
  have hmod_add : ((lo + 2 ^ 32) % 2 ^ 33 + 977) % 2 ^ 33 = (lo + (2 ^ 32 + 977)) % 2 ^ 33 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hWsub : W - P = lo - (2 ^ 32 - 977) := by omega
  have hwrap : lo + (2 ^ 32 + 977) = (lo - (2 ^ 32 - 977)) + 2 ^ 33 := by omega
  have hlt : lo - (2 ^ 32 - 977) < 2 ^ 33 := by omega
  rw [hmod_add, hWsub, hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem normalizeWloModP_sub_arith (W : Nat) (hW : W < 2 ^ 256) :
    let f : Bool := decide (p ≤ W)
    let lo33 := W % 2 ^ 33
    let hi223 := W / 2 ^ 33
    let hi223' := if f then 2 ^ 223 - 1 - hi223 else hi223
    let lo33_flip := if f then (lo33 + 2 ^ 32) % 2 ^ 33 else lo33
    let lo33' := (lo33_flip + (if f then 977 else 0)) % 2 ^ 33
    lo33' + hi223' * 2 ^ 33 = if p ≤ W then W - p else W := by
  dsimp only
  have hp : p = (2 ^ 223 - 1) * 2 ^ 33 + (2 ^ 32 - 977) := by norm_num [p]
  have hWsplit : W = W % 2 ^ 33 + (W / 2 ^ 33) * 2 ^ 33 := div_mod_eq W (2 ^ 33)
  have hlo_lt : W % 2 ^ 33 < 2 ^ 33 := Nat.mod_lt W (by positivity)
  by_cases hle : p ≤ W
  · simp only [hle, decide_true, ↓reduceIte]
    have hhi : W / 2 ^ 33 = 2 ^ 223 - 1 := ((all1s_ge_p_iff W hW).mp hle).1
    rw [hhi, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    rw [hhi] at hWsplit
    exact norm_sub_ge_core hp hWsplit hlo_lt hle
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [Nat.mod_eq_of_lt hlo_lt]
    exact hWsplit.symm

private theorem norm_rev_ge_core {P D W lo : Nat}
    (hp : P = D + (2 ^ 32 - 977))
    (hW : W = lo + D) (hlo : lo < 2 ^ 33) (hle : P ≤ W) :
    W - P < 2 ^ 33 ∧ ((2 ^ 33 + (W - P) - 977) % 2 ^ 33 + 2 ^ 32) % 2 ^ 33 = lo := by
  have hW'_lt : W - P < 2 ^ 33 := by omega
  have h1 : 2 ^ 33 + (W - P) - 977 + 2 ^ 32 = lo + 2 ^ 33 := by omega
  refine ⟨hW'_lt, ?_⟩
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlo]

theorem normalizeWloModP_rev_arith (W : Nat) (hW : W < 2 ^ 256) :
    let f : Bool := decide (p ≤ W)
    let W' := if p ≤ W then W - p else W
    let lo33 := W' % 2 ^ 33
    let hi223 := W' / 2 ^ 33
    let lo33_sub := (2 ^ 33 + lo33 - (if f then 977 else 0)) % 2 ^ 33
    let lo33_back := if f then (lo33_sub + 2 ^ 32) % 2 ^ 33 else lo33_sub
    let hi223_back := if f then 2 ^ 223 - 1 - hi223 else hi223
    lo33_back + hi223_back * 2 ^ 33 = W := by
  dsimp only
  have hp : p = (2 ^ 223 - 1) * 2 ^ 33 + (2 ^ 32 - 977) := by norm_num [p]
  have hWsplit : W = W % 2 ^ 33 + (W / 2 ^ 33) * 2 ^ 33 := div_mod_eq W (2 ^ 33)
  have hlo_lt : W % 2 ^ 33 < 2 ^ 33 := Nat.mod_lt W (by positivity)
  by_cases hle : p ≤ W
  · simp only [hle, decide_true, ↓reduceIte]
    have hhi : W / 2 ^ 33 = 2 ^ 223 - 1 := ((all1s_ge_p_iff W hW).mp hle).1
    rw [hhi] at hWsplit
    obtain ⟨hW'_lt, hback⟩ := norm_rev_ge_core hp hWsplit hlo_lt hle
    rw [Nat.div_eq_of_lt hW'_lt, Nat.mod_eq_of_lt hW'_lt, Nat.sub_zero, hback]
    exact hWsplit.symm
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlo_lt]
    exact hWsplit.symm

theorem lo32_add_977_ge_iff (W : Nat) :
    2 ^ 32 ≤ W % 2 ^ 32 + 977 ↔
      (W / 2 ^ 10) % 2 ^ 22 = 2 ^ 22 - 1 ∧ 2 ^ 10 ≤ W % 2 ^ 10 + 977 := by
  have hsplit : W % 2 ^ 32 = W % 2 ^ 10 + ((W / 2 ^ 10) % 2 ^ 22) * 2 ^ 10 := by
    have h1 := div_mod_eq (W % 2 ^ 32) (2 ^ 10)
    have h2 : (W % 2 ^ 32) % 2 ^ 10 = W % 2 ^ 10 := by
      rw [show 2 ^ 32 = 2 ^ 10 * 2 ^ 22 by norm_num, Nat.mod_mul_right_mod]
    have h3 : (W % 2 ^ 32) / 2 ^ 10 = (W / 2 ^ 10) % 2 ^ 22 := by
      rw [show 2 ^ 32 = 2 ^ 22 * 2 ^ 10 by norm_num, Nat.mod_mul_left_div_self]
    rw [h2, h3] at h1
    exact h1
  rw [hsplit]
  have hcore : ∀ a b : Nat, a < 2 ^ 10 → b < 2 ^ 22 →
      (2 ^ 32 ≤ a + b * 2 ^ 10 + 977 ↔ b = 2 ^ 22 - 1 ∧ 2 ^ 10 ≤ a + 977) := by
    intros; omega
  exact hcore _ _ (Nat.mod_lt W (by positivity)) (Nat.mod_lt _ (by positivity))

/-! ## Section 6: Step F2 v2, Fused `bHi + norm` (33-bit), and 1-Shot `subFlagC256` Arithmetic -/

theorem fold_F2_v2_arith (H b1 b2 b3 b4 b5 : Nat)
    (hH : H < 2 ^ 256) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1) :
    let h246 : Nat := H / 2 ^ 246
    let x : Nat := h246 % 16
    let yz : Nat := h246 / 16
    let z : Nat := h246 / 64
    let bs : Nat := b1 + b2 + b4 + b5 + (1 - b3)
    let u : Nat := (x + bs) % 32
    let v : Nat := (u + z) % 64
    let w_hi : Nat := (yz + v / 16) % 64
    let w : Nat := v % 16 + 16 * w_hi
    let sp : Nat := (2 ^ 10 + w - yz) % 2 ^ 10
    let hLo : Nat := (H / 2 ^ 224) % 2 ^ 22
    let t1 : Nat := hLo + sp
    let c22p : Nat := t1 / 2 ^ 22
    let hFin : Nat := t1 % 2 ^ 22
    let qHi : Nat := h246 + c22p
    let Q : Nat := hFin + qHi * 2 ^ 22
    bs ≤ 5 ∧
    x + bs < 32 ∧
    u + z < 64 ∧
    sp < 2 ^ 10 ∧
    (sp : Int) = (h246 : Int) - (yz : Int) + (z : Int) + (b1 : Int) + b2 + b4 + b5 + 1 - b3 ∧
    c22p ≤ 1 ∧
    qHi < 2 ^ 11 ∧
    (Q : Int) = ((H / 2 ^ 224 : Nat) : Int) + ((H / 2 ^ 246 : Nat) : Int) -
                ((H / 2 ^ 250 : Nat) : Int) + ((H / 2 ^ 252 : Nat) : Int) +
                (b1 : Int) + b2 + b4 + b5 - b3 + 1 := by
  dsimp only
  have hh246 : H / 2 ^ 246 < 1024 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hh250 : H / 2 ^ 250 = (H / 2 ^ 246) / 16 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have hh252 : H / 2 ^ 252 = (H / 2 ^ 246) / 64 := by rw [Nat.div_div_eq_div_mul]; norm_num
  have hHdiv : H / 2 ^ 224 = (H / 2 ^ 224) % 2 ^ 22 + (H / 2 ^ 246) * 2 ^ 22 := by
    have := div_mod_eq (H / 2 ^ 224) (2 ^ 22)
    rwa [Nat.div_div_eq_div_mul, show 2 ^ 224 * 2 ^ 22 = 2 ^ 246 by norm_num] at this
  have hhLo : (H / 2 ^ 224) % 2 ^ 22 < 2 ^ 22 := Nat.mod_lt _ (by positivity)
  rw [hh250, hh252, hHdiv]
  generalize H / 2 ^ 246 = h246 at hh246 ⊢
  generalize (H / 2 ^ 224) % 2 ^ 22 = hLo at hhLo ⊢
  clear hH hh250 hh252 hHdiv H
  have hu_lt : h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3)) < 32 := by omega
  have hu_eq : (h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3))) % 32 =
      h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3)) := Nat.mod_eq_of_lt hu_lt
  have hv_lt : (h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3))) % 32 + h246 / 64 < 64 := by omega
  set s := h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3)) + h246 / 64
  have hv_eq : ((h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3))) % 32 + h246 / 64) % 64 = s := by
    rw [hu_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hsp_eq : (2 ^ 10 + (((h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3))) % 32 + h246 / 64) % 64 % 16 +
      16 * ((h246 / 16 + ((h246 % 16 + (b1 + b2 + b4 + b5 + (1 - b3))) % 32 + h246 / 64) % 64 / 16) % 64)) -
      h246 / 16) % 2 ^ 10 =
      h246 - h246 / 16 + h246 / 64 + (b1 + b2 + b4 + b5 + (1 - b3)) := by
    rw [hv_eq]
    by_cases hwrap : h246 / 16 + s / 16 < 64
    · rw [Nat.mod_eq_of_lt hwrap]
      have h2 : s % 16 + 16 * (h246 / 16 + s / 16) = 16 * (h246 / 16) + s := by omega
      rw [h2]
      have h4 : 16 * (h246 / 16) + s - h246 / 16 < 2 ^ 10 := by omega
      have h5 : 2 ^ 10 + (16 * (h246 / 16) + s) - h246 / 16 = (16 * (h246 / 16) + s - h246 / 16) + 2 ^ 10 := by omega
      rw [h5, Nat.add_mod_right, Nat.mod_eq_of_lt h4]; omega
    · have hmod : (h246 / 16 + s / 16) % 64 = h246 / 16 + s / 16 - 64 := by omega
      rw [hmod]
      have h2 : 2 ^ 10 + (s % 16 + 16 * (h246 / 16 + s / 16 - 64)) - h246 / 16 = 16 * (h246 / 16) + s - h246 / 16 := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨by omega, hu_lt, hv_lt, by rw [hsp_eq]; omega, by rw [hsp_eq]; omega,
    by rw [hsp_eq]; omega, by rw [hsp_eq]; omega, ?_⟩
  rw [hsp_eq]
  have hdm := div_mod_eq (hLo + (h246 - h246 / 16 + h246 / 64 + (b1 + b2 + b4 + b5 + (1 - b3)))) (2 ^ 22)
  omega

theorem fusedBhiNorm33_arith (W : Nat) (bHi : Bool)
    (hW : W < 2 ^ 256) (hBhi : bHi = true → W + secpC < 2 ^ 65) :
    let f : Bool := decide (p ≤ W)
    let red : Bool := f ^^ bHi
    let lo32 : Nat := W % 2 ^ 32
    let lo32' : Nat := (lo32 + (if red then 977 else 0)) % 2 ^ 32
    let c32 : Bool := decide (2 ^ 32 ≤ lo32 + (if red then 977 else 0))
    let w32 : Bool := decide ((W / 2 ^ 32) % 2 = 1)
    let hi223 : Nat := W / 2 ^ 33
    let hi223' : Nat := if f then 2 ^ 223 - 1 - hi223 else hi223
    let w32_1 : Bool := w32 ^^ f ^^ (c32 && !bHi)
    let mid33_in : Nat := w32_1.toNat + 2 * (hi223' % 2 ^ 32)
    let mid33_out : Nat := (mid33_in + bHi.toNat + (bHi && c32).toNat) % 2 ^ 33
    let top191 : Nat := hi223' / 2 ^ 32
    let W_out : Nat := lo32' + 2 ^ 32 * mid33_out + 2 ^ 65 * top191
    (bHi && f) = false ∧
    W_out = (W + bHi.toNat * secpC) % p := by
  dsimp only
  have hp : p = (2 ^ 223 - 1) * 2 ^ 33 + (2 ^ 32 - 977) := by norm_num [p]
  have hp2 : p + secpC = 2 ^ 256 := secpC_add_p
  have h256 : 2 ^ 256 < 2 * p := two_256_lt_two_p
  have h65 : 2 ^ 65 < p := two_65_lt_p
  have hsecp : secpC = 2 ^ 32 + 977 := rfl
  have hW33 : W = W % 2 ^ 32 + 2 ^ 32 * (W / 2 ^ 32 % 2) + 2 ^ 33 * (W / 2 ^ 33) := by
    have h1 := div_mod_eq W (2 ^ 32)
    have h2 := div_mod_eq (W / 2 ^ 32) 2
    have h3 : (W / 2 ^ 32) / 2 = W / 2 ^ 33 := by rw [Nat.div_div_eq_div_mul]; norm_num
    rw [h3] at h2; omega
  have hw_eq : (decide (W / 2 ^ 32 % 2 = 1)).toNat = W / 2 ^ 32 % 2 := by
    by_cases h : W / 2 ^ 32 % 2 = 1
    · rw [decide_eq_true h, h]; rfl
    · rw [decide_eq_false h, Bool.toNat_false]; omega
  cases bHi
  · simp only [Bool.false_and, Bool.not_false, Bool.and_true, Bool.xor_false, Bool.toNat_false,
      Nat.add_zero, Nat.zero_mul, true_and]
    by_cases hle : p ≤ W
    · simp only [hle, decide_true, ↓reduceIte, Bool.xor_true]
      have hhi223 : W / 2 ^ 33 = 2 ^ 223 - 1 := by omega
      rw [hhi223, Nat.sub_self, Nat.zero_mod, Nat.zero_div, Nat.mul_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
      have hW_mod : W % p = W - p := by
        have h1 : W = (W - p) + p := by omega
        conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hW_mod]
      have hbit_lt : ((!decide (W / 2 ^ 32 % 2 = 1)) ^^ decide (2 ^ 32 ≤ W % 2 ^ 32 + 977)).toNat < 2 ^ 33 := by
        cases decide (W / 2 ^ 32 % 2 = 1) <;> cases decide (2 ^ 32 ≤ W % 2 ^ 32 + 977) <;> decide
      simp only [Nat.add_zero]
      rw [Nat.mod_eq_of_lt hbit_lt]
      by_cases hw : W / 2 ^ 32 % 2 = 1 <;> by_cases hc : 2 ^ 32 ≤ W % 2 ^ 32 + 977 <;>
        simp only [hw, hc, decide_true, decide_false, Bool.not_true, Bool.not_false,
          Bool.xor_true, Bool.xor_false, Bool.toNat_true, Bool.toNat_false] <;> omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Nat.add_zero]
      have hW_mod : W % p = W := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hle)
      rw [hW_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
      have hc0 : decide (2 ^ 32 ≤ W % 2 ^ 32) = false := decide_eq_false (by omega)
      rw [hc0, Bool.xor_false, hw_eq]
      have hmid_lt : W / 2 ^ 32 % 2 + 2 * (W / 2 ^ 33 % 2 ^ 32) < 2 ^ 33 := by omega
      rw [Nat.mod_eq_of_lt hmid_lt]
      have hhi_split := div_mod_eq (W / 2 ^ 33) (2 ^ 32)
      omega
  · have hWadd65 : W + secpC < 2 ^ 65 := hBhi rfl
    have hW65 : W < 2 ^ 65 := by omega
    have hnf : ¬ (p ≤ W) := by omega
    simp only [hnf, decide_false, Bool.and_false, Bool.false_xor, Bool.not_true, Bool.and_false,
      Bool.xor_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.toNat_true, Nat.one_mul, true_and]
    have htop0 : W / 2 ^ 33 / 2 ^ 32 = 0 := by
      rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt (by omega)
    rw [htop0, Nat.mul_zero, Nat.add_zero]
    have hhi32 : W / 2 ^ 33 % 2 ^ 32 = W / 2 ^ 33 := Nat.mod_eq_of_lt (by omega)
    rw [hhi32, hw_eq]
    have hc_eq : (decide (2 ^ 32 ≤ W % 2 ^ 32 + 977)).toNat = (W % 2 ^ 32 + 977) / 2 ^ 32 := by
      by_cases h : 2 ^ 32 ≤ W % 2 ^ 32 + 977
      · rw [decide_eq_true h, Bool.toNat_true]; omega
      · rw [decide_eq_false h, Bool.toNat_false]; omega
    rw [hc_eq]
    have hmid_lt : W / 2 ^ 32 % 2 + 2 * (W / 2 ^ 33) + 1 + (W % 2 ^ 32 + 977) / 2 ^ 32 < 2 ^ 33 := by omega
    rw [Nat.mod_eq_of_lt hmid_lt]
    have hW_add_lt : W + secpC < p := lt_trans hWadd65 h65
    rw [Nat.mod_eq_of_lt hW_add_lt]; omega

theorem sub256_32_arith (L32 H : Nat) (b32 flag : Bool)
    (hL : L32 < 2 ^ 32) (hH : H < 2 ^ 223) :
    let bw32 : Bool := decide (L32 < if flag then 977 else 0)
    let L32' := (2 ^ 32 + L32 - (if flag then 977 else 0)) % 2 ^ 32
    let b32' : Bool := b32 ^^ (flag ^^ bw32)
    let bw33 : Bool := (((flag ^^ bw32) && !b32) ^^ bw32)
    let H' := (2 ^ 223 + H - bw33.toNat) % 2 ^ 223
    L32' + 2 ^ 32 * b32'.toNat + 2 ^ 33 * H' =
      (2 ^ 256 + (L32 + 2 ^ 32 * b32.toNat + 2 ^ 33 * H) - (if flag then secpC else 0)) % 2 ^ 256 := by
  dsimp only
  have : secpC = 2 ^ 32 + 977 := rfl
  rw [this]
  cases flag <;> cases b32 <;> by_cases hlt : L32 < 977 <;> simp [hlt] <;> omega

theorem carry_back32 (L32 : Nat) (flag : Bool) (hL : L32 < 2 ^ 32) :
    decide (2 ^ 32 ≤ (2 ^ 32 + L32 - (if flag then 977 else 0)) % 2 ^ 32 + (if flag then 977 else 0)) =
      decide (L32 < if flag then 977 else 0) := by
  cases flag <;> by_cases h : L32 < 977 <;> simp [h] <;> omega

theorem fold_end_to_end_v2_mod_p (Whi H Wlo_s Q Wlo_s2 bHi : Nat)
    (h1 : 1 + 8 * Whi + secpC * H = Wlo_s + 2 ^ 256 * Q)
    (h2 : Wlo_s + secpC * (Q + 1) = Wlo_s2 + 2 ^ 256 * bHi) :
    (Wlo_s2 + bHi * secpC) % p = (1 + 8 * Whi + 2 ^ 256 * H + secpC) % p := by
  have hp1 : (1 + 8 * Whi + 2 ^ 256 * H + secpC) % p = (1 + 8 * Whi + secpC * H + secpC) % p := by
    have h := secp256k1_fold_mod_p (1 + 8 * Whi + secpC) H
    rw [show 1 + 8 * Whi + 2 ^ 256 * H + secpC = (1 + 8 * Whi + secpC) + 2 ^ 256 * H by ring,
        show 1 + 8 * Whi + secpC * H + secpC = (1 + 8 * Whi + secpC) + secpC * H by ring]
    exact h
  have hp2 : (Wlo_s + 2 ^ 256 * Q + secpC) % p = (Wlo_s + secpC * (Q + 1)) % p := by
    have h := secp256k1_fold_mod_p (Wlo_s + secpC) Q
    rw [show Wlo_s + 2 ^ 256 * Q + secpC = (Wlo_s + secpC) + 2 ^ 256 * Q by ring,
        show Wlo_s + secpC * (Q + 1) = (Wlo_s + secpC) + secpC * Q by ring]
    exact h
  have hp3 : (Wlo_s2 + 2 ^ 256 * bHi) % p = (Wlo_s2 + secpC * bHi) % p :=
    secp256k1_fold_mod_p Wlo_s2 bHi
  rw [hp1, h1, hp2, h2, hp3, Nat.mul_comm secpC bHi]

end ECDSAAdd.Entrant.W4_Toom4_Arith7
end

