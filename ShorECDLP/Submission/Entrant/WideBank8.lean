import ShorECDLP.Submission.Entrant.Prefix

/-! ### Consolidated from `ParityBank.lean` -/
section
/-! Parity-derived one-hot preparation, following the construction described in public Yukon submission 614eec20-ddf3-45e9-9fc1-e733b9dc098e. The proof below derives each level from the inherited level_partial invariant. -/
namespace ShorECDLP.Entrant.ParityBank
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration MeasuredClear
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def xorScan (hotN : Nat → Wire) (offset : Nat) (target : Wire) : Nat → Circuit
  | 0 => []
  | m+1 => xorScan hotN offset target m ++ [.CX (hotN (m+offset)) target]

theorem xorScan_frame (hotN : Nat → Wire) (offset : Nat) (target w : Wire) (m : Nat)
    (s : BasisState) (hw : w≠target) :
    Classical.run (xorScan hotN offset target m) s w=s w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [xorScan,Classical.run_append]
    simpa [Classical.run,Classical.applyGate,upd,hw] using ih

theorem cx_target (c t : Wire) (s : BasisState) :
    Classical.run [.CX c t] s t=Bool.xor (s t) (s c) := by
  simp [Classical.run,Classical.applyGate,upd]

theorem xorScan_value (hotN : Nat → Wire) (offset : Nat) (target : Wire)
    (m a : Nat) (b : Bool) (s : BasisState)
    (hd : ∀ i,i<m → hotN (i+offset)≠target)
    (hv : ∀ i,i<m → s (hotN (i+offset))=(decide (i=a) && b)) :
    Classical.run (xorScan hotN offset target m) s target =
      Bool.xor (s target) (decide (a<m) && b) := by
  induction m with
  | zero => simp [xorScan,Classical.run]
  | succ m ih =>
    have hi := ih (fun i h => hd i (by omega)) (fun i h => hv i (by omega))
    have hc := xorScan_frame hotN offset target (hotN (m+offset)) m s (hd m (by omega))
    rw [xorScan,Classical.run_append]
    rw [cx_target,hi,hc,hv m (by omega)]
    by_cases ha : a<m
    · have hm : m≠a := by omega
      have ha' : a<m+1 := by omega
      simp [ha,hm,ha']
    · by_cases hm : m=a
      · have ha' : a<m+1 := by omega
        simp [ha,hm,ha']
      · have ha' : ¬a<m+1 := by omega
        simp [ha,hm,ha']

theorem xorScan_tCount (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) :
    ShorECDLP.tCount (xorScan hotN offset target m)=0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [xorScan,ShorECDLP.tCount_append,ih]
    simp [ShorECDLP.tCount,ShorECDLP.tCost]

theorem xorScan_length (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) :
    (xorScan hotN offset target m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [xorScan,ih]


def prefixCells (bitsN hotN : Nat → Wire) (j : Nat) : List SplitCell :=
  (List.range (2^j-1)).map fun i => ⟨bitsN j,hotN i,hotN (i+2^j)⟩

def parityLevel (bitsN hotN : Nat → Wire) (j : Nat) : Circuit :=
  splitNetwork (prefixCells bitsN hotN j) ++
    [.CX (bitsN j) (hotN ((2^j-1)+2^j))] ++
    xorScan hotN (2^j) (hotN ((2^j-1)+2^j)) (2^j-1) ++
    [.CX (hotN ((2^j-1)+2^j)) (hotN (2^j-1))]

theorem old_level_last (bitsN hotN : Nat → Wire) (j : Nat) :
    splitNetwork (hotLevelN bitsN hotN j) = splitNetwork (prefixCells bitsN hotN j) ++
      [Gate.CCX (bitsN j) (hotN (2^j-1)) (hotN ((2^j-1)+2^j)),
       Gate.CX (hotN ((2^j-1)+2^j)) (hotN (2^j-1))] := by
  have hp : 0<(2:Nat)^j := by positivity
  have he : 2^j=(2^j-1)+1 := by omega
  unfold hotLevelN
  conv_lhs => rw [he,List.range_succ,List.map_append,splitNetwork_append]
  simp only [List.map_cons,List.map_nil,splitNetwork,List.append_nil,←he]
  rfl

theorem parityLevel_eq (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (j : Nat) (hj : j<b) (a : Nat) (ha : a<2^j) (t : BasisState)
    (ht : ∀ x,x<2^b → t (hotN x)=decide (x=a)) :
    Classical.run (parityLevel bitsN hotN j) t = Classical.run (splitNetwork (hotLevelN bitsN hotN j)) t := by
  have hp : 0<(2:Nat)^j := by positivity
  let m := 2^j-1
  have hm : m<2^j := by dsimp [m]; omega
  have hm' : m+1=2^j := by dsimp [m]; omega
  have hmb : m<2^b := by have := pow_level_lt hj m hm; omega
  have hcb : m+2^j<2^b := pow_level_lt hj m hm
  let target := hotN (m+2^j)
  let parent := hotN m
  let bit := bitsN j
  let u := Classical.run (splitNetwork (prefixCells bitsN hotN j)) t
  let v := Classical.run [.CX bit target] u
  let q := Classical.run (xorScan hotN (2^j) target m) v
  let z := Classical.run [.CCX bit parent target] u
  have hpart := level_partial b bitsN hotN hL j hj a ha t ht m (by omega)
  change (∀ x,x<2^b → u (hotN x)=_) ∧ _ at hpart
  have hubit : u bit=t bit := hpart.2.1 bit (fun x hx => hL.disj j x hj hx)
  have huparent : u parent=decide (m=a) := by
    have h := hpart.1 m hmb
    simpa only [if_neg (show ¬m<m by omega),if_neg (show ¬(2^j≤m ∧ m<2^j+m) by omega)] using h
  have hutarget : u target=false := by
    have h := hpart.1 (m+2^j) hcb
    have h0 : ¬m+2^j<m := by omega
    have h1 : ¬(2^j≤m+2^j ∧ m+2^j<2^j+m) := by omega
    have h2 : ¬m+2^j=a := by omega
    simpa only [if_neg h0,if_neg h1,decide_eq_false h2] using h
  have hparentne : parent≠target := by
    intro he
    have h := hL.inj m (m+2^j) hmb hcb he
    omega
  have hctrl (i : Nat) (hi : i<m) : hotN (i+2^j)≠target := by
    intro he
    have hib := pow_level_lt hj i (by omega : i<2^j)
    have h := hL.inj (i+2^j) (m+2^j) hib hcb he
    omega
  have hchildren (i : Nat) (hi : i<m) : v (hotN (i+2^j))=(decide (i=a) && t bit) := by
    have hib := pow_level_lt hj i (by omega : i<2^j)
    have h := hpart.1 (i+2^j) hib
    have h0 : ¬i+2^j<m := by omega
    have h1 : 2^j ≤ i+2^j ∧ i+2^j<2^j+m := by omega
    have hsub : i+2^j-2^j=i := by omega
    rw [if_neg h0,if_pos h1,hsub] at h
    have he : v (hotN (i+2^j))=u (hotN (i+2^j)) := by
      simp [v,Classical.run,Classical.applyGate,upd,hctrl i hi]
    exact he.trans h
  have hvtarget : v target=t bit := by
    change Classical.run [.CX bit target] u target=t bit
    simp [cx_target,hubit,hutarget]
  have hqtarget : q target=(t bit && decide (m=a)) := by
    have h := xorScan_value hotN (2^j) target m a (t bit) v hctrl hchildren
    change q target=_ at h
    rw [hvtarget] at h
    rw [h]
    by_cases he : m=a
    · have hnot : ¬a<m := by omega
      simp [he,hnot]
    · have hlt : a<m := by omega
      simp [he,hlt]
  have hqz : q=z := by
    funext w
    by_cases hw : w=target
    · subst w
      rw [hqtarget]
      have hz : z target=Bool.xor (u target) (u bit && u parent) := by
        simp [z,Classical.run,Classical.applyGate,upd]
      rw [hz,hutarget,hubit,huparent]
      simp
    · have hq : q w=v w := xorScan_frame hotN (2^j) target w m v hw
      rw [hq]
      simp [v,z,Classical.run,Classical.applyGate,upd,hw]
  have hn : Classical.run (parityLevel bitsN hotN j) t=Classical.run [.CX target parent] q := by
    simp only [parityLevel,Classical.run_append]
    rfl
  have ho : Classical.run (splitNetwork (hotLevelN bitsN hotN j)) t=Classical.run [.CX target parent] z := by
    rw [old_level_last,Classical.run_append]
    rfl
  rw [hn,ho,hqz]


def parityNet (bitsN hotN : Nat → Wire) : Nat → Circuit
  | 0 => []
  | J+1 => parityNet bitsN hotN J ++ parityLevel bitsN hotN J

theorem parityNet_eq (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (t : BasisState) (ht : ∀ x,x<2^b → t (hotN x)=decide (x=0)) :
    ∀ J,J≤b → Classical.run (parityNet bitsN hotN J) t=Classical.run (splitNetwork (hotNetN bitsN hotN J)) t := by
  intro J
  induction J with
  | zero => intro _; rfl
  | succ J ih =>
    intro hJ
    have hi := ih (by omega)
    rw [parityNet,Classical.run_append,hi,hotNetN,splitNetwork_append,Classical.run_append]
    exact parityLevel_eq b bitsN hotN hL J (by omega) (addrN bitsN t J) (addrN_lt bitsN t J)
      _ (net_run b bitsN hotN hL t ht J (by omega)).1

theorem parityLevel_tCount (bitsN hotN : Nat → Wire) (j : Nat) :
    ShorECDLP.tCount (parityLevel bitsN hotN j)=7*(2^j-1) := by
  simp only [parityLevel,ShorECDLP.tCount_append,splitNetwork_tCount,prefixCells,
    List.length_map,List.length_range,xorScan_tCount]
  simp [ShorECDLP.tCount,ShorECDLP.tCost]

theorem parityLevel_length (bitsN hotN : Nat → Wire) (j : Nat) :
    (parityLevel bitsN hotN j).length=3*(2^j-1)+2 := by
  simp only [parityLevel,List.length_append,splitNetwork_length,prefixCells,
    List.length_map,List.length_range,xorScan_length,List.length_cons,List.length_nil]
  omega

theorem parityNet_tCount (bitsN hotN : Nat → Wire) (J : Nat) :
    ShorECDLP.tCount (parityNet bitsN hotN J)+7*J+7=7*2^J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [parityNet,ShorECDLP.tCount_append,parityLevel_tCount,pow_succ]
    have hp : 0<(2:Nat)^J := by positivity
    omega

theorem parityNet_length (bitsN hotN : Nat → Wire) (J : Nat) :
    (parityNet bitsN hotN J).length+J+3=3*2^J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [parityNet,List.length_append,parityLevel_length,pow_succ]
    have hp : 0<(2:Nat)^J := by positivity
    omega

theorem xorScan_hp (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) :
    Classical.HPFree (xorScan hotN offset target m) := by
  induction m with
  | zero => simp [xorScan]
  | succ m ih => simp [xorScan,ih]

theorem parityLevel_hp (bitsN hotN : Nat → Wire) (j : Nat) : Classical.HPFree (parityLevel bitsN hotN j) := by
  simp [parityLevel,splitNetwork_hp,xorScan_hp]

theorem parityNet_hp (bitsN hotN : Nat → Wire) (J : Nat) : Classical.HPFree (parityNet bitsN hotN J) := by
  induction J with
  | zero => simp [parityNet]
  | succ J ih => simp [parityNet,ih,parityLevel_hp]

theorem cx_frame (c target w : Wire) (s : BasisState) (hw : w≠target) :
    Classical.run [.CX c target] s w=s w := by
  simp [Classical.run,Classical.applyGate,upd,hw]

theorem parityLevel_frame (b : Nat) (bitsN hotN : Nat → Wire) (j : Nat) (hj : j<b)
    (s : BasisState) (w : Wire) (hw : ∀ x,x<2^b → w≠hotN x) :
    Classical.run (parityLevel bitsN hotN j) s w=s w := by
  have hp : 0<(2:Nat)^j := by positivity
  have hm : 2^j-1<2^j := by omega
  have hchild := pow_level_lt hj (2^j-1) hm
  have hparent : 2^j-1<2^b := by omega
  simp only [parityLevel,Classical.run_append]
  rw [cx_frame _ _ _ _ (hw _ hparent),xorScan_frame _ _ _ _ _ _ (hw _ hchild),cx_frame _ _ _ _ (hw _ hchild)]
  apply splitNetwork_frame
  intro c hc
  simp only [prefixCells,List.mem_map,List.mem_range] at hc
  obtain ⟨i,hi,rfl⟩ := hc
  have hic := pow_level_lt hj i (by omega : i<2^j)
  have hip : i<2^b := by omega
  exact ⟨hw i hip,hw (i+2^j) hic⟩

theorem parityNet_frame (b : Nat) (bitsN hotN : Nat → Wire) (J : Nat) (hJ : J≤b)
    (s : BasisState) (w : Wire) (hw : ∀ x,x<2^b → w≠hotN x) :
    Classical.run (parityNet bitsN hotN J) s w=s w := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [parityNet,Classical.run_append,parityLevel_frame b bitsN hotN J (by omega) _ w hw]
    exact ih (by omega)


theorem xorScan_wellFormed (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat)
    (hd : ∀ i,i<m → hotN (i+offset)≠target) : CircuitWellFormed (xorScan hotN offset target m) := by
  induction m with
  | zero => simp [xorScan,CircuitWellFormed]
  | succ m ih =>
    rw [xorScan,circuitWellFormed_append]
    exact ⟨ih (fun i hi => hd i (by omega)),by simp [CircuitWellFormed,Gate.WellFormed,hd m (by omega)]⟩

theorem parityLevel_wellFormed (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (j : Nat) (hj : j<b) : CircuitWellFormed (parityLevel bitsN hotN j) := by
  have hp : 0<(2:Nat)^j := by positivity
  let m := 2^j-1
  have hm : m<2^j := by dsimp [m]; omega
  have hchild := pow_level_lt hj m hm
  have hparent : m<2^b := by omega
  have hprefix : ∀ c∈prefixCells bitsN hotN j,c.Physical := by
    intro c hc
    simp only [prefixCells,List.mem_map,List.mem_range] at hc
    obtain ⟨i,hi,rfl⟩ := hc
    have hic := pow_level_lt hj i (by omega : i<2^j)
    have hip : i<2^b := by omega
    exact ⟨hL.disj j i hj hip,hL.disj j (i+2^j) hj hic,fun he => by
      have h := hL.inj i (i+2^j) hip hic he
      omega⟩
  have hpc : hotN m≠hotN (m+2^j) := by
    intro he
    have h := hL.inj m (m+2^j) hparent hchild he
    omega
  have hxor : ∀ i,i<m → hotN (i+2^j)≠hotN (m+2^j) := by
    intro i hi he
    have hic := pow_level_lt hj i (by omega : i<2^j)
    have h := hL.inj (i+2^j) (m+2^j) hic hchild he
    omega
  simp only [parityLevel,circuitWellFormed_append]
  exact ⟨⟨⟨splitNetwork_wellFormed _ hprefix,
    by simpa [CircuitWellFormed,Gate.WellFormed] using hL.disj j (m+2^j) hj hchild⟩,
    xorScan_wellFormed hotN (2^j) (hotN (m+2^j)) m hxor⟩,
    by simpa [CircuitWellFormed,Gate.WellFormed] using Ne.symm hpc⟩

theorem parityNet_wellFormed (b : Nat) (bitsN hotN : Nat → Wire) (hL : HotLayout b bitsN hotN)
    (J : Nat) (hJ : J≤b) : CircuitWellFormed (parityNet bitsN hotN J) := by
  induction J with
  | zero => simp [parityNet,CircuitWellFormed]
  | succ J ih =>
    rw [parityNet,circuitWellFormed_append]
    exact ⟨ih (by omega),parityLevel_wellFormed b bitsN hotN hL J (by omega)⟩

theorem cx_within (c target : Wire) (S : List Wire) (hc : c∈S) (ht : target∈S) :
    circuitWires [.CX c target] ⊆ S := by
  intro w hw
  simp [circuitWires,gateWires] at hw
  rcases hw with rfl | rfl
  · exact hc
  · exact ht

theorem xorScan_within (hotN : Nat → Wire) (offset : Nat) (target : Wire) (m : Nat) (S : List Wire)
    (hc : ∀ i,i<m → hotN (i+offset)∈S) (ht : target∈S) :
    circuitWires (xorScan hotN offset target m) ⊆ S := by
  induction m with
  | zero => simp [xorScan,circuitWires]
  | succ m ih =>
    rw [xorScan,circuitWires_append]
    exact List.append_subset.mpr ⟨ih (fun i hi => hc i (by omega)),cx_within _ _ S (hc m (by omega)) ht⟩

theorem parityLevel_within (b : Nat) (bitsN hotN : Nat → Wire) (j : Nat) (hj : j<b) (S : List Wire)
    (hb : ∀ i,i<b → bitsN i∈S) (hh : ∀ x,x<2^b → hotN x∈S) :
    circuitWires (parityLevel bitsN hotN j) ⊆ S := by
  have hp : 0<(2:Nat)^j := by positivity
  let m := 2^j-1
  have hm : m<2^j := by dsimp [m]; omega
  have hchild := pow_level_lt hj m hm
  have hparent : m<2^b := by omega
  have hprefix : circuitWires (splitNetwork (prefixCells bitsN hotN j)) ⊆ S := by
    apply splitNetwork_within
    intro c hc
    simp only [prefixCells,List.mem_map,List.mem_range] at hc
    obtain ⟨i,hi,rfl⟩ := hc
    have hic := pow_level_lt hj i (by omega : i<2^j)
    have hip : i<2^b := by omega
    exact ⟨hb j hj,hh i hip,hh (i+2^j) hic⟩
  simp only [parityLevel,circuitWires_append,List.append_subset]
  exact ⟨⟨⟨hprefix,cx_within _ _ S (hb j hj) (hh _ hchild)⟩,
    xorScan_within hotN (2^j) (hotN (m+2^j)) m S
      (fun i hi => hh _ (pow_level_lt hj i (by omega))) (hh _ hchild)⟩,
    cx_within _ _ S (hh _ hchild) (hh _ hparent)⟩

theorem parityNet_within (b : Nat) (bitsN hotN : Nat → Wire) (J : Nat) (hJ : J≤b) (S : List Wire)
    (hb : ∀ i,i<b → bitsN i∈S) (hh : ∀ x,x<2^b → hotN x∈S) :
    circuitWires (parityNet bitsN hotN J) ⊆ S := by
  induction J with
  | zero => simp [parityNet,circuitWires]
  | succ J ih =>
    rw [parityNet,circuitWires_append]
    exact List.append_subset.mpr ⟨ih (by omega),parityLevel_within b bitsN hotN J (by omega) S hb hh⟩

end
end ShorECDLP.Entrant.ParityBank
end

/-! ### Consolidated from `Bank9.lean` -/
section
/-! Nine-bit instance of the recycled measured-clear bank.

The shipped `MeasuredClear` bank is instantiated at seven low address bits (128 unary wires,
127 split cells). For a measured clear over a `k`-bit address it costs
`(2^7 - 1) + (2^(k-7) - 1)` CCX. This file instantiates the same generic split network
(`hotNetN`, `net_run`, `HotLayout`) at nine low bits (512 unary wires, 511 cells), costing
`(2^9 - 2) + (2^(k-9) - 1)` CCX after specializing the known-one first split. Every declaration is the seven-bit one with the bank
width changed; the generic network, phase lookup and record machinery are shared. -/

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000











/-- Nat-indexed views of the nine low address wires and the 512 unary wires. -/
def lowN9 (low : Fin 9 → Wire) (j : Nat) : Wire := if h : j < 9 then low ⟨j, h⟩ else low 0

def hotNat9 (hot : Fin 512 → Wire) (x : Nat) : Wire := if h : x < 512 then hot ⟨x, h⟩ else hot 0

/-- The low-address bank: nine address bits split into 512 unary wires. -/
def hotNetwork9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) : List SplitCell :=
  hotNetN (lowN9 low) (hotNat9 hot) 9

def slowHotPrepare9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) : Circuit :=
  [.X (hot 0)] ++ splitNetwork (hotNetwork9 low hot)

def hotPrepare9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) : Circuit :=
  [.X (hot 0)] ++ ParityBank.parityNet (lowN9 low) (hotNat9 hot) 9

def hotAddress9 (low : Fin 9 → Wire) (s : BasisState) : Nat := addrN (lowN9 low) s 9

def HotClean9 (hot : Fin 512 → Wire) (s : BasisState) : Prop := ∀ i, s (hot i) = false

theorem hotNetwork_length9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    (hotNetwork9 low hot).length = 511 := by
  simp [hotNetwork9, hotNetN_length]

theorem hotLayout_of9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    HotLayout 9 (lowN9 low) (hotNat9 hot) := by
  constructor
  · intro x y hx hy he
    have hx' : x < 512 := by simpa using hx
    have hy' : y < 512 := by simpa using hy
    simp only [hotNat9, hx', hy', dite_true] at he
    exact congrArg Fin.val (hi he)
  · intro j x hj hx
    have hx' : x < 512 := by simpa using hx
    simp only [lowN9, hotNat9, hj, hx', dite_true]
    exact hd _ _

theorem mem_hotNetwork9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (c : SplitCell)
    (hc : c ∈ hotNetwork9 low hot) :
    ∃ j : Fin 9, ∃ x y : Fin 512, c = ⟨low j, hot x, hot y⟩ ∧ x ≠ y := by
  obtain ⟨j, i, hj, hi, rfl⟩ := mem_hotNetN _ _ 9 c hc
  have h2 : i + 2^j < 2^9 := pow_level_lt hj i hi
  have h2' : i + 2^j < 512 := by simpa using h2
  have h1 : i < 512 := by omega
  refine ⟨⟨j, hj⟩, ⟨i, h1⟩, ⟨i + 2^j, h2'⟩, ?_, ?_⟩
  · simp [lowN9, hotNat9, hj, h1, h2']
  · intro he
    have := congrArg Fin.val he
    have hp : 0 < 2^j := by positivity
    simp at this

theorem hotNetwork_physical9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    ∀ c ∈ hotNetwork9 low hot, c.Physical := by
  intro c hc
  obtain ⟨j, x, y, rfl, hxy⟩ := mem_hotNetwork9 low hot c hc
  exact ⟨hd j x, hd j y, fun he => hxy (hi he)⟩

theorem hotStart9 (hot : Fin 512 → Wire) (hi : Function.Injective hot)
    (s : BasisState) (hs : HotClean9 hot s) :
    ∀ x, x < 2^9 → Classical.run [.X (hot 0)] s (hotNat9 hot x) = decide (x = 0) := by
  intro x hx
  have hx' : x < 512 := by simpa using hx
  simp only [hotNat9, hx', dite_true]
  by_cases h0 : x = 0
  · subst h0
    simp [Classical.run, Classical.applyGate, upd, hs 0]
  · have hne : hot ⟨x, hx'⟩ ≠ hot 0 := fun he => h0 (congrArg Fin.val (hi he))
    simp [Classical.run, Classical.applyGate, upd, hne, hs ⟨x, hx'⟩, h0]

theorem hotPrepare_eq9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j,low i≠hot j)
    (s : BasisState) (hs : HotClean9 hot s) :
    Classical.run (hotPrepare9 low hot) s=Classical.run (slowHotPrepare9 low hot) s := by
  rw [hotPrepare9,slowHotPrepare9,Classical.run_append,Classical.run_append,hotNetwork9]
  exact ParityBank.parityNet_eq 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hd)
    _ (hotStart9 hot hi s hs) 9 le_rfl

theorem hotNetwork_ready9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean9 hot s) :
    NetworkReady (hotNetwork9 low hot) (Classical.run [.X (hot 0)] s) :=
  (net_run 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hd) _ (hotStart9 hot hi s hs) 9 le_rfl).2.2

theorem hotPrepare_marker9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean9 hot s) (i : Fin 512) :
    Classical.run (hotPrepare9 low hot) s (hot i) = decide (i.val = hotAddress9 low s) := by
  have h := (net_run 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hd) _ (hotStart9 hot hi s hs) 9 le_rfl).1
    i.val (by simp)
  have hhot : hotNat9 hot i.val = hot i := by simp [hotNat9, i.isLt]
  rw [hhot] at h
  rw [hotPrepare_eq9 low hot hi hd s hs, slowHotPrepare9, Classical.run_append, hotNetwork9, h, hotAddress9]
  congr 2
  apply addrN_congr
  intro j hj
  have hj' : j < 9 := hj
  simp only [lowN9, hj', dite_true]
  have hne : low ⟨j, hj'⟩ ≠ hot 0 := hd _ _
  simp [Classical.run, Classical.applyGate, upd, hne]

theorem hotPrepare_frame9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (s : BasisState) (w : Wire) (hw : ∀ i,w≠hot i) :
    Classical.run (hotPrepare9 low hot) s w=s w := by
  rw [hotPrepare9,Classical.run_append,ParityBank.parityNet_frame 9 _ _ 9 le_rfl _ w (by
    intro x hx
    have hx' : x<512 := by simpa using hx
    simpa only [hotNat9,hx',dite_true] using hw ⟨x,hx'⟩)]
  simp [Classical.run,Classical.applyGate,upd,hw]

theorem hotAddress_bound9 (low : Fin 9 → Wire) (s : BasisState) : hotAddress9 low s < 512 := by
  have h := addrN_lt (lowN9 low) s 9
  simpa [hotAddress9] using h

attribute [irreducible] hotNetwork9

def phasePorts9 {n base : Nat} (hot : Fin 512 → Wire)
    (items : List (ClearPort n × Fin base)) : List (RecordPort n base) :=
  items.flatMap fun item => List.ofFn fun i : Fin 512 =>
    ⟨fun h => item.1.ref (512 * h + i.val), item.1.value, item.2, hot i⟩

def logicalPorts9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (hot : Fin 512 → Wire) : List (RecordPort n 2) :=
  phasePorts9 hot (data.zip (outcomes.map boolRecord))

def hotBank9 (hot : Fin 512 → Wire) : List Wire := List.ofFn hot

def fixupSource9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (hotPrepare9 low hot) .done).seq
    ((phaseLookupSource (logicalPorts9 data outcomes hot) scratch read boolHistory
      tree root paths (hotBank9 hot)).seq
      ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done)))

def fixupProgram9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) :
    Straight n base (base + recordMeasurements (recordUnaryOps tree root paths) + 511) :=
  (literalProgram (hotPrepare9 low hot)).append
    ((literalProgram ((hotBank9 hot).map Gate.H)).append
      ((recordLookupProgram (phasePorts9 hot (data.zip refs)) scratch
        (recordUnaryOps tree root paths) base (Nat.le_refl base)).append
        ((literalProgram (Circuit.adjoint ((hotBank9 hot).map Gate.H))).append
          (castFinish (by simp [hotNetwork_length9])
            ((eraseNetwork n (hotNetwork9 low hot)
              (base + recordMeasurements (recordUnaryOps tree root paths))).append
              (literalProgram [.X (hot 0)]))))))

theorem phasePorts_targets9 {n base : Nat} (hot : Fin 512 → Wire)
    (items : List (ClearPort n × Fin base)) :
    ∀ p ∈ phasePorts9 hot items, p.target ∈ hotBank9 hot := by
  intro p hp
  obtain ⟨item, _, hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem hotPrepare_hp9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    Classical.HPFree (hotPrepare9 low hot) := by
  simp [hotPrepare9, ParityBank.parityNet_hp]

def fixupFactor9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root : Wire) (s : BasisState) : ℂ :=
  phaseLookupFactor (logicalPorts9 data outcomes hot) read boolHistory tree root
    (Classical.run (hotPrepare9 low hot) s)

theorem fixupSource_coherent9 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot)
    (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank9 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths)
    (hshot : scratch ∉ hotBank9 hot) :
    CoherentlyImplementsOn (fixupSource9 data outcomes read low hot tree root scratch paths)
      (basisIdeal id (fixupFactor9 data outcomes read low hot tree root))
      (fun s => HotClean9 hot s ∧ Clean paths s) := by
  have hp := phasePorts_targets9 hot (data.zip (outcomes.map boolRecord))
  have htarget : ∀ p ∈ logicalPorts9 data outcomes hot, scratch ≠ p.target := by
    intro p hpp he
    exact hshot (he.symm ▸ hp p hpp)
  have hq := phaseLookup_coherent (logicalPorts9 data outcomes hot) scratch read boolHistory
    tree root paths (hotBank9 hot) hl (List.nodup_ofFn.mpr hi) hbank hs hp htarget
  have hpre := (CoherentlyImplementsOn.unitary (hotPrepare9 low hot)
    (fun s => HotClean9 hot s ∧ Clean paths s)).seq hq (by
      intro s hvalid
      rw [run_ket_agrees_classical _ _ (hotPrepare_hp9 low hot)]
      apply supportedOn_ket
      intro w hw
      rw [hotPrepare_frame9 low hot s w (by
        intro i he
        exact List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) (by simp [hw]))]
      exact hvalid.2 w hw)
  have hn := eraseNetwork_coherent (hotNetwork9 low hot) (hotNetwork_physical9 low hot hi hdlow)
  have hpost := hn.seq (CoherentlyImplementsOn.unitary [.X (hot 0)] (fun _ => True)) (by
    intro s hvalid v hv
    trivial)
  have htotal := hpre.seq hpost (by
    intro s hvalid
    simp only [LinearMap.comp_apply]
    rw [run_ket_agrees_classical _ _ (hotPrepare_hp9 low hot), basisIdeal_ket]
    apply supported_smul_state
    apply supportedOn_ket
    exact ⟨Classical.run [.X (hot 0)] s, hotNetwork_ready9 low hot hi hdlow s hvalid.1,
      by rw [hotPrepare_eq9 low hot hi hdlow s hvalid.1]; rfl⟩)
  rw [fixupSource9, ← adaptive_seq_assoc]
  apply htotal.congrIdeal
  intro s hvalid
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [run_ket_agrees_classical _ _ (hotPrepare_hp9 low hot), basisIdeal_ket]
  simp only [map_smul, id_eq]
  rw [run_ket_agrees_classical _ _ (inverseNetwork_hp (hotNetwork9 low hot))]
  rw [hotPrepare_eq9 low hot hi hdlow s hvalid.1, slowHotPrepare9, Classical.run_append,
    inverseNetwork_correct (hotNetwork9 low hot) (hotNetwork_physical9 low hot hi hdlow) _
      (hotNetwork_ready9 low hot hi hdlow s hvalid.1),
    run_ket_agrees_classical _ _ (by simp), classical_x_twice]
  simp only [basisIdeal_ket, id_eq]
  rw [fixupFactor9, hotPrepare_eq9 low hot hi hdlow s hvalid.1, slowHotPrepare9, Classical.run_append]

theorem phasePorts_block9 (p : ClearPort n) (m : Bool) (hot : Fin 512 → Wire)
    (read : ConstantBit n → Bool) (row root : Nat) (s : BasisState) (selected : Fin 512)
    (hm : ∀ i, s (hot i) = decide (i = selected)) :
    xorPhase root (recordTargets (phasePorts9 hot ([(p, boolRecord m)])) row read boolHistory) s =
      if m && (s root && decide (read (p.ref (512 * row + selected.val)) = p.value)) then (-1 : ℂ) else 1 := by
  rw [xorPhase_recordTargets]
  simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_ofFn,
    List.prod_ofFn, Function.comp_def]
  rw [Finset.prod_eq_single selected]
  · rw [hm selected]
    cases hm0 : m <;> cases hr : s root <;>
      by_cases hrd : read (p.ref (12128 * row + selected.val)) = p.value <;>
      simp [boolHistory, boolRecord]
  · intro i _ hi
    rw [hm i]
    simp [hi]
  · simp

theorem logicalPorts_cons9 (p : ClearPort n) (ps : List (ClearPort n)) (m : Bool)
    (ms : List Bool) (hot : Fin 512 → Wire) :
    logicalPorts9 (p :: ps) (m :: ms) hot = phasePorts9 hot ([(p, boolRecord m)]) ++ logicalPorts9 ps ms hot := by
  simp only [logicalPorts9, List.map_cons, List.zip_cons_cons, phasePorts9, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem phasePorts_cons9 {n base : Nat} (hot : Fin 512 → Wire)
    (item : ClearPort n × Fin base) (items : List (ClearPort n × Fin base)) :
    phasePorts9 hot (item :: items) = phasePorts9 hot ([item]) ++ phasePorts9 hot items := by
  simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem phasePorts_resolve9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 512 → Wire) (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) :
    recordLeafCircuit (phasePorts9 hot (data.zip refs)) scratch row control read saved =
      recordLeafCircuit (logicalPorts9 data (refs.map saved) hot) scratch row control read boolHistory := by
  induction data generalizing refs with
  | nil => rfl
  | cons p ps ih =>
    cases refs with
    | nil => rfl
    | cons r rs =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [phasePorts_cons9, logicalPorts_cons9, recordLeafCircuit_append, recordLeafCircuit_append]
      rw [ih rs]
      congr 1
      simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.append_nil, recordLeafCircuit]
      apply flatMap_ofFn_congr
      intro i
      cases hm : saved r <;> simp [boolRecord, boolHistory]

theorem recordSource_resolve9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 512 → Wire) (scratch : Wire) (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (ops : List RecordLookupOp) :
    recordLookupSource (phasePorts9 hot (data.zip refs)) scratch read saved ops =
      recordLookupSource (logicalPorts9 data (refs.map saved) hot) scratch read boolHistory ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs => simp only [recordLookupSource, ih]
    | leaf row control => simp only [recordLookupSource, phasePorts_resolve9, ih]
    | erase a b t => simp only [recordLookupSource, ih]

theorem fixupProgram_run9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (read : ConstantBit n → Bool) (low : Fin 9 → Wire) (hot : Fin 512 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (history : Fin base → Bool) :
    ((fixupProgram9 data refs low hot tree root scratch paths).instantiate read history).run =
      (fixupSource9 data (refs.map history) read low hot tree root scratch paths).run := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork9 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).run =
      ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done)).run := by
    rw [append_run_fixed _ _ _ _ _ (fun h => literalProgram_run [.X (hot 0)] read h),
      AdaptiveCircuit.run_seq, eraseNetwork_source, ← AdaptiveCircuit.run_seq]
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank9 hot).map Gate.H))).append
        (castFinish (f := cursor + 511) (by simp [hotNetwork_length9])
          ((eraseNetwork n (hotNetwork9 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).run =
      (AdaptiveCircuit.unitary (Circuit.adjoint ((hotBank9 hot).map Gate.H))
        ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done))).run := by
    rw [literalProgram_append_run]
    apply unitary_run_congr
    rw [castFinish_instantiate, hpost]
  have hsource : fixupSource9 data (refs.map history) read low hot tree root scratch paths =
      .unitary (hotPrepare9 low hot) (.unitary ((hotBank9 hot).map Gate.H)
        ((recordLookupSource (logicalPorts9 data (refs.map history) hot) scratch read boolHistory
          (recordUnaryOps tree root paths)).seq
          (.unitary (Circuit.adjoint ((hotBank9 hot).map Gate.H))
            ((eraseNetworkSource (hotNetwork9 low hot)).seq (.unitary [.X (hot 0)] .done))))) := by
    simp only [fixupSource9, phaseLookupSource, adaptive_seq_assoc, AdaptiveCircuit.seq]
  rw [hsource, fixupProgram9, literalProgram_append_run]
  apply unitary_run_congr
  rw [literalProgram_append_run]
  apply unitary_run_congr
  rw [append_run_fixed _ _ _ _ _ (fun h => htail _ h),
    AdaptiveCircuit.run_seq, recordLookup_run]
  have hh : historyPrefix (Nat.le_refl base) history = history := rfl
  rw [hh, recordSource_resolve9, ← AdaptiveCircuit.run_seq]

theorem hotPrepare_tCount9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    ShorECDLP.tCount (hotPrepare9 low hot)=3514 := by
  have h := ParityBank.parityNet_tCount (lowN9 low) (hotNat9 hot) 9
  rw [hotPrepare9,ShorECDLP.tCount_append]
  change 0+ShorECDLP.tCount (ParityBank.parityNet (lowN9 low) (hotNat9 hot) 9)=3514
  norm_num at h
  omega

theorem hotPrepare_length9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) :
    (hotPrepare9 low hot).length=1525 := by
  have h := ParityBank.parityNet_length (lowN9 low) (hotNat9 hot) 9
  rw [hotPrepare9,List.length_append]
  simp only [List.length_cons,List.length_nil]
  norm_num at h
  omega

theorem phasePorts_length9 {n base : Nat} (hot : Fin 512 → Wire) (items : List (ClearPort n × Fin base)) :
    (phasePorts9 hot items).length = 512 * items.length := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    rw [phasePorts_cons9, List.length_append, ih]
    simp only [phasePorts9, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.length_ofFn, List.length_nil, List.length_cons]
    omega

theorem fixupProgram_tCount9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths)
    (read : ConstantBit n → Bool) (history : Fin base → Bool) :
    ((fixupProgram9 data refs low hot tree root scratch paths).instantiate read history).tCount =
      7 * tree.internalNodes + 3514 := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork9 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).tCount = 0 := by
    rw [append_tCount_fixed _ _ _ _ _ (fun h => literalProgram_tCount [.X (hot 0)] read h), eraseNetwork_tCount]
    rfl
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank9 hot).map Gate.H))).append
        (castFinish (f := cursor + 511) (by simp [hotNetwork_length9])
          ((eraseNetwork n (hotNetwork9 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).tCount = 0 := by
    rw [literalProgram_append_tCount, castFinish_instantiate, hpost, ShorECDLP.tCount_adjoint, hadamards_tCount]
  simp only [fixupProgram9, literalProgram_append_tCount]
  rw [append_tCount_fixed _ _ _ _ _ (fun h => htail _ h), recordLookup_tCount,
    (recordUnary_counts tree root paths hl 0).2.1, hotPrepare_tCount9, hadamards_tCount]
  omega

theorem fixupProgram_slots9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths) :
    (fixupProgram9 data refs low hot tree root scratch paths).gateSlots =
      2048 * min data.length refs.length * tree.leaves + 10 * tree.internalNodes + 4594 := by
  simp only [fixupProgram9, Straight.gateSlots_append, literalProgram_slots, castFinish_gateSlots]
  rw [recordLookup_slots, (recordUnary_counts tree root paths hl _).2.2, eraseNetwork_slots]
  simp only [phasePorts_length9, List.length_zip, hotPrepare_length9, hotBank9,
    List.length_ofFn, List.length_map, Circuit.adjoint, List.length_reverse,
    hotNetwork_length9, List.length_cons, List.length_nil]
  ring



theorem hotNetwork_within9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) :
    ∀ c ∈ hotNetwork9 low hot, c.bit ∈ S ∧ c.parent ∈ S ∧ c.child ∈ S := by
  intro c hc
  obtain ⟨j, x, y, rfl, _⟩ := mem_hotNetwork9 low hot c hc
  exact ⟨hl _, hh _, hh _⟩

theorem hotPrepare_within9 (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) : circuitWires (hotPrepare9 low hot) ⊆ S := by
  rw [hotPrepare9, circuitWires_append]
  exact List.append_subset.mpr ⟨by simpa [circuitWires, gateWires] using hh 0,
    ParityBank.parityNet_within 9 (lowN9 low) (hotNat9 hot) 9 le_rfl S
      (by intro j hj; simpa [lowN9,hj] using hl ⟨j,hj⟩)
      (by
        intro x hx
        have hx' : x<512 := by simpa using hx
        simpa [hotNat9,hx'] using hh ⟨x,hx'⟩)⟩

theorem fixupProgram_within9 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths S : List Wire)
    (hr : root ∈ S) (hs : scratch ∈ S) (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S)
    (hi : tree.indexWires ⊆ S) (ha : paths ⊆ S) :
    NaiveChallenge.straightWires (fixupProgram9 data refs low hot tree root scratch paths) ⊆ S := by
  have hb : hotBank9 hot ⊆ S := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hh i
  unfold fixupProgram9
  apply static_within_append
  · rw [literal_static]
    exact hotPrepare_within9 low hot S hl hh
  · apply static_within_append
    · rw [literal_static, hadamards_wires]
      exact hb
    · apply static_within_append
      · rw [recordLookup_static]
        apply recordWireList_within
        exact recordUnary_within _ scratch tree root paths S hr hs hi ha
          (fun p hp => hb (phasePorts_targets9 hot _ p hp))
      · apply static_within_append
        · rw [literal_static, hadamards_adjoint_wires]
          intro w hw
          exact hb (List.mem_reverse.mp hw)
        · rw [static_cast]
          apply static_within_append (eraseNetwork_within n _ _ S (hotNetwork_within9 low hot S hl hh))
          rw [literal_static]
          simpa [circuitWires, gateWires] using hh 0

/-- The generic row reference is exactly the physical little-endian address. -/
theorem splitAddress_value9 (low : Fin 9 → Wire) (high : List Wire) (s : BasisState) :
    512 * (tableAddressTree high 0 1).routeLabel s + hotAddress9 low s =
      tableAddressValue ([lowN9 low 0, lowN9 low 1, lowN9 low 2, lowN9 low 3, lowN9 low 4, lowN9 low 5,
        lowN9 low 6, lowN9 low 7, lowN9 low 8] ++ high) s := by
  simp only [tableAddressTree_route, zero_add, one_mul, List.cons_append, List.nil_append,
    tableAddressValue, hotAddress9, addrN]
  ring

end
end ShorECDLP.Entrant.MeasuredClear

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem fixupProgram_wellFormed9 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank9 hot) :
    (fixupProgram9 data refs low hot tree root scratch paths).WellFormed := by
  have hp := hotNetwork_physical9 low hot hi hdlow
  have hH (ws : List Wire) : CircuitWellFormed (ws.map Gate.H) := by
    intro g hg; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg; trivial
  unfold fixupProgram9
  apply straight_append_wellFormed
  · apply literalProgram_wellFormed
    rw [hotPrepare9,circuitWellFormed_append]
    exact ⟨by simp [CircuitWellFormed,Gate.WellFormed],ParityBank.parityNet_wellFormed 9 (lowN9 low) (hotNat9 hot) (hotLayout_of9 low hot hi hdlow) 9 le_rfl⟩
  · apply straight_append_wellFormed
    · exact literalProgram_wellFormed _ (hH _)
    · apply straight_append_wellFormed
      · apply recordLookupProgram_wellFormed
        apply recordUnary_physical _ _ _ _ _ hl
        intro row c hc
        refine ⟨?_,?_⟩
        · intro he; apply hs; subst c; simp only [List.mem_cons,List.mem_append] at hc ⊢; tauto
        · intro p hpm he
          exact hshot (he.symm ▸ phasePorts_targets9 hot _ p hpm)
      · apply straight_append_wellFormed
        · exact literalProgram_wellFormed _ ((circuitWellFormed_adjoint _).mpr (hH _))
        · rw [castFinish_wellFormed]
          exact straight_append_wellFormed _ _ (eraseNetwork_wellFormed n _ hp _)
            (literalProgram_wellFormed _ (by simp [CircuitWellFormed,Gate.WellFormed]))


open AndGadget in
 theorem fixupProgram_residue9 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 9 → Wire) (hot : Fin 512 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) :
    residue (fixupProgram9 data refs low hot tree root scratch paths) = 0 := by
  unfold fixupProgram9
  rw [residue_append,residue_literal_HPFree _ (hotPrepare_hp9 low hot)]
  simp only [residue_append,residue_literal,residue_cast,eraseNetwork_residue,
    recordLookup_residue _ _ _ _ _ (recordUnary_phaseFree tree root paths),Nat.zero_add]
  simp [List.map_map,Function.comp_def,primitivePhaseCost,Circuit.adjoint,List.map_reverse,Gate.adjoint]

end
end ShorECDLP.Entrant.MeasuredClear
end

/-! ### Consolidated from `PoolHost.lean` -/

/-! ### Consolidated from `TightSupport.lean` -/

/-! ### Consolidated from `WideBank8.lean` -/
section
/-! Balanced eight-bit bank for the sixteen-bit clears of the wide (seventeen-bit) window rows.

Every masked clear of a wide row is a recycled measured clear over the sixteen address bits
`855..869, 871`. The shipped bank splits them seven low / nine high, costing
`(2^7 - 1) + (2^9 - 1) = 638` CCX per clear. This file instantiates the generic split network at
eight low bits (256 unary wires, 255 cells) with an eight-wire high tree, costing `254 + 255 = 502` after specializing the known-one first split.

The 256 hot wires are the first 256 cleared targets (`headD + i`), and the phase scratch is the
ninth wire `14840` of the old clear path bank, which the eight-level tree no longer uses. The
scratch is only a dirty ancilla of `mixedCircuit`, so it need not be a cleared target.

Everything bank-independent (site geometry, swap networks, select code, frame, sign) is imported;
only the declarations whose definitions contain the clear are re-instantiated below. -/

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Nat-indexed views of the eight low address wires and the 256 unary wires. -/
def lowN8 (low : Fin 8 → Wire) (j : Nat) : Wire := if h : j < 8 then low ⟨j, h⟩ else low 0

def hotNat8 (hot : Fin 256 → Wire) (x : Nat) : Wire := if h : x < 256 then hot ⟨x, h⟩ else hot 0

/-- The low-address bank: eight address bits split into 256 unary wires. -/
def hotNetwork8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) : List SplitCell :=
  hotNetN (lowN8 low) (hotNat8 hot) 8

def slowHotPrepare8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) : Circuit :=
  [.X (hot 0)] ++ splitNetwork (hotNetwork8 low hot)

def hotPrepare8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) : Circuit :=
  [.X (hot 0)] ++ ParityBank.parityNet (lowN8 low) (hotNat8 hot) 8

def hotAddress8 (low : Fin 8 → Wire) (s : BasisState) : Nat := addrN (lowN8 low) s 8

def HotClean8 (hot : Fin 256 → Wire) (s : BasisState) : Prop := ∀ i, s (hot i) = false

theorem hotNetwork_length8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    (hotNetwork8 low hot).length = 255 := by
  simp [hotNetwork8, hotNetN_length]

theorem hotLayout_of8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    HotLayout 8 (lowN8 low) (hotNat8 hot) := by
  constructor
  · intro x y hx hy he
    have hx' : x < 256 := by simpa using hx
    have hy' : y < 256 := by simpa using hy
    simp only [hotNat8, hx', hy', dite_true] at he
    exact congrArg Fin.val (hi he)
  · intro j x hj hx
    have hx' : x < 256 := by simpa using hx
    simp only [lowN8, hotNat8, hj, hx', dite_true]
    exact hd _ _

theorem mem_hotNetwork8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (c : SplitCell)
    (hc : c ∈ hotNetwork8 low hot) :
    ∃ j : Fin 8, ∃ x y : Fin 256, c = ⟨low j, hot x, hot y⟩ ∧ x ≠ y := by
  obtain ⟨j, i, hj, hi, rfl⟩ := mem_hotNetN _ _ 8 c hc
  have h2 : i + 2^j < 2^8 := pow_level_lt hj i hi
  have h2' : i + 2^j < 256 := by simpa using h2
  have h1 : i < 256 := by omega
  refine ⟨⟨j, hj⟩, ⟨i, h1⟩, ⟨i + 2^j, h2'⟩, ?_, ?_⟩
  · simp [lowN8, hotNat8, hj, h1, h2']
  · intro he
    have := congrArg Fin.val he
    have hp : 0 < 2^j := by positivity
    simp at this

theorem hotNetwork_physical8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j) :
    ∀ c ∈ hotNetwork8 low hot, c.Physical := by
  intro c hc
  obtain ⟨j, x, y, rfl, hxy⟩ := mem_hotNetwork8 low hot c hc
  exact ⟨hd j x, hd j y, fun he => hxy (hi he)⟩

theorem hotStart8 (hot : Fin 256 → Wire) (hi : Function.Injective hot)
    (s : BasisState) (hs : HotClean8 hot s) :
    ∀ x, x < 2^8 → Classical.run [.X (hot 0)] s (hotNat8 hot x) = decide (x = 0) := by
  intro x hx
  have hx' : x < 256 := by simpa using hx
  simp only [hotNat8, hx', dite_true]
  by_cases h0 : x = 0
  · subst h0
    simp [Classical.run, Classical.applyGate, upd, hs 0]
  · have hne : hot ⟨x, hx'⟩ ≠ hot 0 := fun he => h0 (congrArg Fin.val (hi he))
    simp [Classical.run, Classical.applyGate, upd, hne, hs ⟨x, hx'⟩, h0]

theorem hotPrepare_eq8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j,low i≠hot j)
    (s : BasisState) (hs : HotClean8 hot s) :
    Classical.run (hotPrepare8 low hot) s=Classical.run (slowHotPrepare8 low hot) s := by
  rw [hotPrepare8,slowHotPrepare8,Classical.run_append,Classical.run_append,hotNetwork8]
  exact ParityBank.parityNet_eq 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hd)
    _ (hotStart8 hot hi s hs) 8 le_rfl

theorem hotNetwork_ready8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean8 hot s) :
    NetworkReady (hotNetwork8 low hot) (Classical.run [.X (hot 0)] s) :=
  (net_run 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hd) _ (hotStart8 hot hi s hs) 8 le_rfl).2.2

theorem hotPrepare_marker8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (hi : Function.Injective hot) (hd : ∀ i j, low i ≠ hot j)
    (s : BasisState) (hs : HotClean8 hot s) (i : Fin 256) :
    Classical.run (hotPrepare8 low hot) s (hot i) = decide (i.val = hotAddress8 low s) := by
  have h := (net_run 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hd) _ (hotStart8 hot hi s hs) 8 le_rfl).1
    i.val (by simp)
  have hhot : hotNat8 hot i.val = hot i := by simp [hotNat8, i.isLt]
  rw [hhot] at h
  rw [hotPrepare_eq8 low hot hi hd s hs, slowHotPrepare8, Classical.run_append, hotNetwork8, h, hotAddress8]
  congr 2
  apply addrN_congr
  intro j hj
  have hj' : j < 8 := hj
  simp only [lowN8, hj', dite_true]
  have hne : low ⟨j, hj'⟩ ≠ hot 0 := hd _ _
  simp [Classical.run, Classical.applyGate, upd, hne]

theorem hotPrepare_frame8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (s : BasisState) (w : Wire) (hw : ∀ i,w≠hot i) :
    Classical.run (hotPrepare8 low hot) s w=s w := by
  rw [hotPrepare8,Classical.run_append,ParityBank.parityNet_frame 8 _ _ 8 le_rfl _ w (by
    intro x hx
    have hx' : x<256 := by simpa using hx
    simpa only [hotNat8,hx',dite_true] using hw ⟨x,hx'⟩)]
  simp [Classical.run,Classical.applyGate,upd,hw]

theorem hotAddress_bound8 (low : Fin 8 → Wire) (s : BasisState) : hotAddress8 low s < 256 := by
  have h := addrN_lt (lowN8 low) s 8
  simpa [hotAddress8] using h

attribute [irreducible] hotNetwork8

def phasePorts8 {n base : Nat} (hot : Fin 256 → Wire)
    (items : List (ClearPort n × Fin base)) : List (RecordPort n base) :=
  items.flatMap fun item => List.ofFn fun i : Fin 256 =>
    ⟨fun h => item.1.ref (256 * h + i.val), item.1.value, item.2, hot i⟩

def logicalPorts8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (hot : Fin 256 → Wire) : List (RecordPort n 2) :=
  phasePorts8 hot (data.zip (outcomes.map boolRecord))

def hotBank8 (hot : Fin 256 → Wire) : List Wire := List.ofFn hot

def fixupSource8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) : AdaptiveCircuit :=
  (AdaptiveCircuit.unitary (hotPrepare8 low hot) .done).seq
    ((phaseLookupSource (logicalPorts8 data outcomes hot) scratch read boolHistory
      tree root paths (hotBank8 hot)).seq
      ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done)))

def fixupProgram8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) :
    Straight n base (base + recordMeasurements (recordUnaryOps tree root paths) + 255) :=
  (literalProgram (hotPrepare8 low hot)).append
    ((literalProgram ((hotBank8 hot).map Gate.H)).append
      ((recordLookupProgram (phasePorts8 hot (data.zip refs)) scratch
        (recordUnaryOps tree root paths) base (Nat.le_refl base)).append
        ((literalProgram (Circuit.adjoint ((hotBank8 hot).map Gate.H))).append
          (castFinish (by simp [hotNetwork_length8])
            ((eraseNetwork n (hotNetwork8 low hot)
              (base + recordMeasurements (recordUnaryOps tree root paths))).append
              (literalProgram [.X (hot 0)]))))))

theorem phasePorts_targets8 {n base : Nat} (hot : Fin 256 → Wire)
    (items : List (ClearPort n × Fin base)) :
    ∀ p ∈ phasePorts8 hot items, p.target ∈ hotBank8 hot := by
  intro p hp
  obtain ⟨item, _, hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem hotPrepare_hp8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    Classical.HPFree (hotPrepare8 low hot) := by
  simp [hotPrepare8, ParityBank.parityNet_hp]

def fixupFactor8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (s : BasisState) : ℂ :=
  phaseLookupFactor (logicalPorts8 data outcomes hot) read boolHistory tree root
    (Classical.run (hotPrepare8 low hot) s)

theorem fixupSource_coherent8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot)
    (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank8 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths)
    (hshot : scratch ∉ hotBank8 hot) :
    CoherentlyImplementsOn (fixupSource8 data outcomes read low hot tree root scratch paths)
      (basisIdeal id (fixupFactor8 data outcomes read low hot tree root))
      (fun s => HotClean8 hot s ∧ Clean paths s) := by
  have hp := phasePorts_targets8 hot (data.zip (outcomes.map boolRecord))
  have htarget : ∀ p ∈ logicalPorts8 data outcomes hot, scratch ≠ p.target := by
    intro p hpp he
    exact hshot (he.symm ▸ hp p hpp)
  have hq := phaseLookup_coherent (logicalPorts8 data outcomes hot) scratch read boolHistory
    tree root paths (hotBank8 hot) hl (List.nodup_ofFn.mpr hi) hbank hs hp htarget
  have hpre := (CoherentlyImplementsOn.unitary (hotPrepare8 low hot)
    (fun s => HotClean8 hot s ∧ Clean paths s)).seq hq (by
      intro s hvalid
      rw [run_ket_agrees_classical _ _ (hotPrepare_hp8 low hot)]
      apply supportedOn_ket
      intro w hw
      rw [hotPrepare_frame8 low hot s w (by
        intro i he
        exact List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) (by simp [hw]))]
      exact hvalid.2 w hw)
  have hn := eraseNetwork_coherent (hotNetwork8 low hot) (hotNetwork_physical8 low hot hi hdlow)
  have hpost := hn.seq (CoherentlyImplementsOn.unitary [.X (hot 0)] (fun _ => True)) (by
    intro s hvalid v hv
    trivial)
  have htotal := hpre.seq hpost (by
    intro s hvalid
    simp only [LinearMap.comp_apply]
    rw [run_ket_agrees_classical _ _ (hotPrepare_hp8 low hot), basisIdeal_ket]
    apply supported_smul_state
    apply supportedOn_ket
    exact ⟨Classical.run [.X (hot 0)] s, hotNetwork_ready8 low hot hi hdlow s hvalid.1,
      by rw [hotPrepare_eq8 low hot hi hdlow s hvalid.1]; rfl⟩)
  rw [fixupSource8, ← adaptive_seq_assoc]
  apply htotal.congrIdeal
  intro s hvalid
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  rw [run_ket_agrees_classical _ _ (hotPrepare_hp8 low hot), basisIdeal_ket]
  simp only [map_smul, id_eq]
  rw [run_ket_agrees_classical _ _ (inverseNetwork_hp (hotNetwork8 low hot))]
  rw [hotPrepare_eq8 low hot hi hdlow s hvalid.1, slowHotPrepare8, Classical.run_append,
    inverseNetwork_correct (hotNetwork8 low hot) (hotNetwork_physical8 low hot hi hdlow) _
      (hotNetwork_ready8 low hot hi hdlow s hvalid.1),
    run_ket_agrees_classical _ _ (by simp), classical_x_twice]
  simp only [basisIdeal_ket, id_eq]
  rw [fixupFactor8, hotPrepare_eq8 low hot hi hdlow s hvalid.1, slowHotPrepare8, Classical.run_append]

theorem phasePorts_block8 (p : ClearPort n) (m : Bool) (hot : Fin 256 → Wire)
    (read : ConstantBit n → Bool) (row root : Nat) (s : BasisState) (selected : Fin 256)
    (hm : ∀ i, s (hot i) = decide (i = selected)) :
    xorPhase root (recordTargets (phasePorts8 hot ([(p, boolRecord m)])) row read boolHistory) s =
      if m && (s root && decide (read (p.ref (256 * row + selected.val)) = p.value)) then (-1 : ℂ) else 1 := by
  rw [xorPhase_recordTargets]
  simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_ofFn,
    List.prod_ofFn, Function.comp_def]
  rw [Finset.prod_eq_single selected]
  · rw [hm selected]
    cases hm0 : m <;> cases hr : s root <;>
      by_cases hrd : read (p.ref (256 * row + selected.val)) = p.value <;>
      simp [boolHistory, boolRecord]
  · intro i _ hi
    rw [hm i]
    simp [hi]
  · simp

theorem logicalPorts_cons8 (p : ClearPort n) (ps : List (ClearPort n)) (m : Bool)
    (ms : List Bool) (hot : Fin 256 → Wire) :
    logicalPorts8 (p :: ps) (m :: ms) hot = phasePorts8 hot ([(p, boolRecord m)]) ++ logicalPorts8 ps ms hot := by
  simp only [logicalPorts8, List.map_cons, List.zip_cons_cons, phasePorts8, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem phaseFactor_loaded8 {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (hot : Fin 256 → Wire) (tree : UnaryActionTree) (root : Wire)
    (original prepared : BasisState) (selected : Fin 256)
    (hm : ∀ i, prepared (hot i) = decide (i = selected))
    (hw : ∀ p ∈ data, original p.target =
      (prepared root && decide (read (p.ref (256 * tree.routeLabel prepared + selected.val)) = p.value))) :
    phaseLookupFactor (logicalPorts8 data outcomes hot) read boolHistory tree root prepared =
      registerXPhase (data.map ClearPort.target) outcomes original := by
  unfold phaseLookupFactor
  induction data generalizing outcomes with
  | nil =>
    simp only [logicalPorts8, List.zip_nil_left, phasePorts8, List.flatMap_nil]
    simp [recordTargets, xorPhase, registerXPhase]
  | cons p ps ih =>
    cases outcomes with
    | nil =>
      simp only [logicalPorts8, List.map_nil, List.zip_nil_right, phasePorts8, List.flatMap_nil]
      simp [recordTargets, xorPhase, registerXPhase]
    | cons m ms =>
      rw [logicalPorts_cons8, recordTargets_append, xorPhase_append, phasePorts_block8 p m hot read _ root prepared selected hm,
        ih ms (fun q hq => hw q (by simp [hq]))]
      simp only [List.map_cons, registerXPhase, hw p (by simp)]

theorem phasePorts_cons8 {n base : Nat} (hot : Fin 256 → Wire)
    (item : ClearPort n × Fin base) (items : List (ClearPort n × Fin base)) :
    phasePorts8 hot (item :: items) = phasePorts8 hot ([item]) ++ phasePorts8 hot items := by
  simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem phasePorts_resolve8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 256 → Wire) (scratch row control : Nat) (read : ConstantBit n → Bool) (saved : Fin base → Bool) :
    recordLeafCircuit (phasePorts8 hot (data.zip refs)) scratch row control read saved =
      recordLeafCircuit (logicalPorts8 data (refs.map saved) hot) scratch row control read boolHistory := by
  induction data generalizing refs with
  | nil => rfl
  | cons p ps ih =>
    cases refs with
    | nil => rfl
    | cons r rs =>
      simp only [List.zip_cons_cons, List.map_cons]
      rw [phasePorts_cons8, logicalPorts_cons8, recordLeafCircuit_append, recordLeafCircuit_append]
      rw [ih rs]
      congr 1
      simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.append_nil, recordLeafCircuit]
      apply flatMap_ofFn_congr
      intro i
      cases hm : saved r <;> simp [boolRecord, boolHistory]

theorem recordSource_resolve8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (hot : Fin 256 → Wire) (scratch : Wire) (read : ConstantBit n → Bool) (saved : Fin base → Bool)
    (ops : List RecordLookupOp) :
    recordLookupSource (phasePorts8 hot (data.zip refs)) scratch read saved ops =
      recordLookupSource (logicalPorts8 data (refs.map saved) hot) scratch read boolHistory ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | gates gs => simp only [recordLookupSource, ih]
    | leaf row control => simp only [recordLookupSource, phasePorts_resolve8, ih]
    | erase a b t => simp only [recordLookupSource, ih]

theorem fixupProgram_run8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) (history : Fin base → Bool) :
    ((fixupProgram8 data refs low hot tree root scratch paths).instantiate read history).run =
      (fixupSource8 data (refs.map history) read low hot tree root scratch paths).run := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork8 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).run =
      ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done)).run := by
    rw [append_run_fixed _ _ _ _ _ (fun h => literalProgram_run [.X (hot 0)] read h),
      AdaptiveCircuit.run_seq, eraseNetwork_source, ← AdaptiveCircuit.run_seq]
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank8 hot).map Gate.H))).append
        (castFinish (f := cursor + 255) (by simp [hotNetwork_length8])
          ((eraseNetwork n (hotNetwork8 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).run =
      (AdaptiveCircuit.unitary (Circuit.adjoint ((hotBank8 hot).map Gate.H))
        ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done))).run := by
    rw [literalProgram_append_run]
    apply unitary_run_congr
    rw [castFinish_instantiate, hpost]
  have hsource : fixupSource8 data (refs.map history) read low hot tree root scratch paths =
      .unitary (hotPrepare8 low hot) (.unitary ((hotBank8 hot).map Gate.H)
        ((recordLookupSource (logicalPorts8 data (refs.map history) hot) scratch read boolHistory
          (recordUnaryOps tree root paths)).seq
          (.unitary (Circuit.adjoint ((hotBank8 hot).map Gate.H))
            ((eraseNetworkSource (hotNetwork8 low hot)).seq (.unitary [.X (hot 0)] .done))))) := by
    simp only [fixupSource8, phaseLookupSource, adaptive_seq_assoc, AdaptiveCircuit.seq]
  rw [hsource, fixupProgram8, literalProgram_append_run]
  apply unitary_run_congr
  rw [literalProgram_append_run]
  apply unitary_run_congr
  rw [append_run_fixed _ _ _ _ _ (fun h => htail _ h),
    AdaptiveCircuit.run_seq, recordLookup_run]
  have hh : historyPrefix (Nat.le_refl base) history = history := rfl
  rw [hh, recordSource_resolve8, ← AdaptiveCircuit.run_seq]

theorem hotPrepare_tCount8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    ShorECDLP.tCount (hotPrepare8 low hot)=1729 := by
  have h := ParityBank.parityNet_tCount (lowN8 low) (hotNat8 hot) 8
  rw [hotPrepare8,ShorECDLP.tCount_append]
  change 0+ShorECDLP.tCount (ParityBank.parityNet (lowN8 low) (hotNat8 hot) 8)=1729
  norm_num at h
  omega

theorem hotPrepare_length8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) :
    (hotPrepare8 low hot).length=758 := by
  have h := ParityBank.parityNet_length (lowN8 low) (hotNat8 hot) 8
  rw [hotPrepare8,List.length_append]
  simp only [List.length_cons,List.length_nil]
  norm_num at h
  omega

theorem phasePorts_length8 {n base : Nat} (hot : Fin 256 → Wire) (items : List (ClearPort n × Fin base)) :
    (phasePorts8 hot items).length = 256 * items.length := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    rw [phasePorts_cons8, List.length_append, ih]
    simp only [phasePorts8, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.length_ofFn, List.length_nil, List.length_cons]
    omega

theorem fixupProgram_tCount8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths)
    (read : ConstantBit n → Bool) (history : Fin base → Bool) :
    ((fixupProgram8 data refs low hot tree root scratch paths).instantiate read history).tCount =
      7 * tree.internalNodes + 1729 := by
  have hpost (cursor : Nat) (h : Fin cursor → Bool) :
      (((eraseNetwork n (hotNetwork8 low hot) cursor).append
        (literalProgram [.X (hot 0)])).instantiate read h).tCount = 0 := by
    rw [append_tCount_fixed _ _ _ _ _ (fun h => literalProgram_tCount [.X (hot 0)] read h), eraseNetwork_tCount]
    rfl
  have htail (cursor : Nat) (h : Fin cursor → Bool) :
      (((literalProgram (Circuit.adjoint ((hotBank8 hot).map Gate.H))).append
        (castFinish (f := cursor + 255) (by simp [hotNetwork_length8])
          ((eraseNetwork n (hotNetwork8 low hot) cursor).append
            (literalProgram [.X (hot 0)])))).instantiate read h).tCount = 0 := by
    rw [literalProgram_append_tCount, castFinish_instantiate, hpost, ShorECDLP.tCount_adjoint, hadamards_tCount]
  simp only [fixupProgram8, literalProgram_append_tCount]
  rw [append_tCount_fixed _ _ _ _ _ (fun h => htail _ h), recordLookup_tCount,
    (recordUnary_counts tree root paths hl 0).2.1, hotPrepare_tCount8, hadamards_tCount]
  omega

theorem fixupProgram_slots8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths : List Wire) (hl : tree.Layout root paths) :
    (fixupProgram8 data refs low hot tree root scratch paths).gateSlots =
      1024 * min data.length refs.length * tree.leaves + 10 * tree.internalNodes + 2291 := by
  simp only [fixupProgram8, Straight.gateSlots_append, literalProgram_slots, castFinish_gateSlots]
  rw [recordLookup_slots, (recordUnary_counts tree root paths hl _).2.2, eraseNetwork_slots]
  simp only [phasePorts_length8, List.length_zip, hotPrepare_length8, hotBank8,
    List.length_ofFn, List.length_map, Circuit.adjoint, List.length_reverse,
    hotNetwork_length8, List.length_cons, List.length_nil]
  ring


theorem hotNetwork_within8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) :
    ∀ c ∈ hotNetwork8 low hot, c.bit ∈ S ∧ c.parent ∈ S ∧ c.child ∈ S := by
  intro c hc
  obtain ⟨j, x, y, rfl, _⟩ := mem_hotNetwork8 low hot c hc
  exact ⟨hl _, hh _, hh _⟩

theorem hotPrepare_within8 (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (S : List Wire)
    (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S) : circuitWires (hotPrepare8 low hot) ⊆ S := by
  rw [hotPrepare8, circuitWires_append]
  exact List.append_subset.mpr ⟨by simpa [circuitWires, gateWires] using hh 0,
    ParityBank.parityNet_within 8 (lowN8 low) (hotNat8 hot) 8 le_rfl S
      (by intro j hj; simpa [lowN8,hj] using hl ⟨j,hj⟩)
      (by
        intro x hx
        have hx' : x<256 := by simpa using hx
        simpa [hotNat8,hx'] using hh ⟨x,hx'⟩)⟩

theorem fixupProgram_within8 {n base : Nat} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree)
    (root scratch : Wire) (paths S : List Wire)
    (hr : root ∈ S) (hs : scratch ∈ S) (hl : ∀ i, low i ∈ S) (hh : ∀ i, hot i ∈ S)
    (hi : tree.indexWires ⊆ S) (ha : paths ⊆ S) :
    NaiveChallenge.straightWires (fixupProgram8 data refs low hot tree root scratch paths) ⊆ S := by
  have hb : hotBank8 hot ⊆ S := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hh i
  unfold fixupProgram8
  apply static_within_append
  · rw [literal_static]
    exact hotPrepare_within8 low hot S hl hh
  · apply static_within_append
    · rw [literal_static, hadamards_wires]
      exact hb
    · apply static_within_append
      · rw [recordLookup_static]
        apply recordWireList_within
        exact recordUnary_within _ scratch tree root paths S hr hs hi ha
          (fun p hp => hb (phasePorts_targets8 hot _ p hp))
      · apply static_within_append
        · rw [literal_static, hadamards_adjoint_wires]
          intro w hw
          exact hb (List.mem_reverse.mp hw)
        · rw [static_cast]
          apply static_within_append (eraseNetwork_within n _ _ S (hotNetwork_within8 low hot S hl hh))
          rw [literal_static]
          simpa [circuitWires, gateWires] using hh 0

/-- The generic row reference is exactly the physical little-endian address. -/
theorem splitAddress_value8 (low : Fin 8 → Wire) (high : List Wire) (s : BasisState) :
    256 * (tableAddressTree high 0 1).routeLabel s + hotAddress8 low s =
      tableAddressValue ([lowN8 low 0, lowN8 low 1, lowN8 low 2, lowN8 low 3, lowN8 low 4, lowN8 low 5,
        lowN8 low 6, lowN8 low 7] ++ high) s := by
  simp only [tableAddressTree_route, zero_add, one_mul, List.cons_append, List.nil_append,
    tableAddressValue, hotAddress8, addrN]
  ring



end
end ShorECDLP.Entrant.MeasuredClear

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem fixupProgram_wellFormed8 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire)
    (hl : tree.Layout root paths) (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hs : scratch ∉ root :: tree.indexWires.dedup ++ paths) (hshot : scratch ∉ hotBank8 hot) :
    (fixupProgram8 data refs low hot tree root scratch paths).WellFormed := by
  have hp := hotNetwork_physical8 low hot hi hdlow
  have hH (ws : List Wire) : CircuitWellFormed (ws.map Gate.H) := by
    intro g hg; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hg; trivial
  unfold fixupProgram8
  apply straight_append_wellFormed
  · apply literalProgram_wellFormed
    rw [hotPrepare8,circuitWellFormed_append]
    exact ⟨by simp [CircuitWellFormed,Gate.WellFormed],ParityBank.parityNet_wellFormed 8 (lowN8 low) (hotNat8 hot) (hotLayout_of8 low hot hi hdlow) 8 le_rfl⟩
  · apply straight_append_wellFormed
    · exact literalProgram_wellFormed _ (hH _)
    · apply straight_append_wellFormed
      · apply recordLookupProgram_wellFormed
        apply recordUnary_physical _ _ _ _ _ hl
        intro row c hc
        refine ⟨?_,?_⟩
        · intro he; apply hs; subst c; simp only [List.mem_cons,List.mem_append] at hc ⊢; tauto
        · intro p hpm he
          exact hshot (he.symm ▸ phasePorts_targets8 hot _ p hpm)
      · apply straight_append_wellFormed
        · exact literalProgram_wellFormed _ ((circuitWellFormed_adjoint _).mpr (hH _))
        · rw [castFinish_wellFormed]
          exact straight_append_wellFormed _ _ (eraseNetwork_wellFormed n _ hp _)
            (literalProgram_wellFormed _ (by simp [CircuitWellFormed,Gate.WellFormed]))


open AndGadget in
 theorem fixupProgram_residue8 {n base} (data : List (ClearPort n)) (refs : List (Fin base))
    (low : Fin 8 → Wire) (hot : Fin 256 → Wire) (tree : UnaryActionTree) (root scratch : Wire) (paths : List Wire) :
    residue (fixupProgram8 data refs low hot tree root scratch paths) = 0 := by
  unfold fixupProgram8
  rw [residue_append,residue_literal_HPFree _ (hotPrepare_hp8 low hot)]
  simp only [residue_append,residue_literal,residue_cast,eraseNetwork_residue,
    recordLookup_residue _ _ _ _ _ (recordUnary_phaseFree tree root paths),Nat.zero_add]
  simp [List.map_map,Function.comp_def,primitivePhaseCost,Circuit.adjoint,List.map_reverse,Gate.adjoint]



end
end ShorECDLP.Entrant.MeasuredClear

/-! ### Deferred phase fixups: generic measurement lemma and fixup-factor algebra -/

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem fixupFactor8_append {n : Nat} (d1 d2 : List (ClearPort n)) (o1 o2 : List Bool)
    (h : o1.length = d1.length) (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (s : BasisState) :
    fixupFactor8 (d1 ++ d2) (o1 ++ o2) read low hot tree root s =
      fixupFactor8 d1 o1 read low hot tree root s * fixupFactor8 d2 o2 read low hot tree root s := by
  have hz : (d1 ++ d2).zip ((o1 ++ o2).map boolRecord) = d1.zip (o1.map boolRecord) ++ d2.zip (o2.map boolRecord) := by
    rw [List.map_append]
    exact List.zip_append (by simp [h])
  simp only [fixupFactor8, phaseLookupFactor, logicalPorts8, hz, phasePorts8, List.flatMap_append,
    recordTargets_append, xorPhase_append]

/-- A deferred clear's phase, evaluated at a later state whose root and address agree. -/
theorem fixupFactor8_loaded {n : Nat} (data : List (ClearPort n)) (outcomes : List Bool)
    (read : ConstantBit n → Bool) (low : Fin 8 → Wire) (hot : Fin 256 → Wire)
    (tree : UnaryActionTree) (root : Wire) (paths : List Wire)
    (hi : Function.Injective hot) (hdlow : ∀ i j, low i ≠ hot j)
    (hbank : (hotBank8 hot).Disjoint (root :: tree.indexWires.dedup ++ paths))
    (t u : BasisState) (hhot : HotClean8 hot t)
    (hw : ∀ p ∈ data, u p.target =
      (t root && decide (read (p.ref (256 * tree.routeLabel t + hotAddress8 low t)) = p.value))) :
    fixupFactor8 data outcomes read low hot tree root t =
      registerXPhase (data.map ClearPort.target) outcomes u := by
  let prepared := Classical.run (hotPrepare8 low hot) t
  have hframe (w : Wire) (hw : w ∈ root :: tree.indexWires.dedup ++ paths) : prepared w = t w :=
    hotPrepare_frame8 low hot t w (by
      intro i he
      exact List.disjoint_left.mp hbank (List.mem_ofFn.mpr ⟨i, he.symm⟩) hw)
  have hroute : tree.routeLabel prepared = tree.routeLabel t := by
    apply tree.routeLabel_congr prepared t
    intro w hw
    exact hframe w (by simp [hw])
  let selected : Fin 256 := ⟨hotAddress8 low t, hotAddress_bound8 low t⟩
  apply phaseFactor_loaded8 data outcomes read hot tree root u prepared selected
  · intro i
    simpa only [Fin.ext_iff] using hotPrepare_marker8 low hot hi hdlow t hhot i
  · intro p hp
    rw [hframe root (by simp), hroute]
    exact hw p hp

end
end ShorECDLP.Entrant.MeasuredClear

/-! ### The eight-bit clear on a sixteen-bit window bank -/


/-! ### The deferred tail of a fast site on the eight-bit bank -/



section
namespace ShorECDLP.Entrant.WideBank8.Fast16
open AndGadget WEXCredit Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration WEX WEXUnlookup
open ECDSAAdd.Arithmetic ECDSAAdd.Secp256k1
open ECDSAAdd.ShorPort
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

/-! ### Controlled swap layers -/

/-- Pairwise controlled swaps of two aligned registers. -/
def swapLayer (c : Wire) : List Wire → List Wire → ECDSAAdd.Program
  | a :: as, b :: bs => cswap c a b ++ swapLayer c as bs
  | _, _ => []

theorem swapLayer_meas (c : Wire) : ∀ as bs : List Wire, ECDSAAdd.measurementCount (swapLayer c as bs) = 0
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.measurementCount_append, swapLayer_meas c as bs]
    rfl

theorem swapLayer_toff (c : Wire) : ∀ as bs : List Wire,
    ECDSAAdd.toffoliCount (swapLayer c as bs) = min as.length bs.length
  | [], _ => by simp [swapLayer, ECDSAAdd.toffoliCount]
  | _ :: _, [] => by simp [swapLayer, ECDSAAdd.toffoliCount]
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.toffoliCount_append, swapLayer_toff c as bs]
    have h1 : ECDSAAdd.toffoliCount (cswap c a b) = 1 := rfl
    simp only [List.length_cons]
    omega

theorem swapLayer_slots (c : Wire) : ∀ as bs : List Wire,
    ECDSAAdd.Challenge.gateSlots (swapLayer c as bs) = 3 * min as.length bs.length
  | [], _ => by simp [swapLayer, ECDSAAdd.Challenge.gateSlots]
  | _ :: _, [] => by simp [swapLayer, ECDSAAdd.Challenge.gateSlots]
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.Challenge.gateSlots_append, swapLayer_slots c as bs]
    have h3 : ECDSAAdd.Challenge.gateSlots (cswap c a b) = 3 := rfl
    simp only [List.length_cons]
    omega

theorem swapLayer_wires (c : Wire) : ∀ as bs : List Wire,
    ECDSAAdd.wires (swapLayer c as bs) ⊆ (c :: as ++ bs).toFinset
  | [], _ => by simp [swapLayer, ECDSAAdd.wires]
  | _ :: _, [] => by simp [swapLayer, ECDSAAdd.wires]
  | a :: as, b :: bs => by
    rw [swapLayer, ECDSAAdd.wires_append]
    apply Finset.union_subset
    · have hw3 : ECDSAAdd.wires (cswap c a b) = [c,a,b].toFinset := by
        ext w; simp [cswap, ECDSAAdd.wires, ECDSAAdd.Instr.wires]; tauto
      rw [hw3]
      intro w hw
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw
      simp only [List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append]
      rcases hw with rfl | rfl | rfl <;> simp
    · intro w hw
      have h := swapLayer_wires c as bs hw
      simp only [List.cons_append, List.mem_toFinset, List.mem_cons, List.mem_append] at h ⊢
      rcases h with h | h | h <;> simp [h]

theorem swapLayer_valid (c : Wire) : ∀ as bs : List Wire, c ∉ as ++ bs → (as ++ bs).Nodup →
    ∀ i ∈ swapLayer c as bs, ECDSAAdd.Challenge.instructionValid i
  | [], _, _, _ => by simp [swapLayer]
  | _ :: _, [], _, _ => by simp [swapLayer]
  | a :: as, b :: bs, hc, hn => by
    have hca : c ≠ a := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun h => hc (by simp [h])
    have hc' : c ∉ as ++ bs := fun h => hc (by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at h ⊢; tauto)
    have hn1 := List.nodup_cons.mp (by simpa only [List.cons_append] using hn)
    have hab : a ≠ b := fun h => hn1.1 (by simp [h])
    have hn' : (as ++ bs).Nodup := hn1.2.sublist ((List.sublist_cons_self b bs).append_left as)
    intro i hi
    rw [swapLayer, List.mem_append] at hi
    rcases hi with hi | hi
    · simp only [cswap, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact Ne.symm hab
      · exact ⟨hca, hcb, hab⟩
      · exact Ne.symm hab
    · exact swapLayer_valid c as bs hc' hn' i hi

/-- Both registers of a layer are permuted in place; wires outside are untouched. -/
theorem swapLayer_run (c : Wire) : ∀ (as bs : List Wire), c ∉ as ++ bs → (as ++ bs).Nodup →
    as.length = bs.length → ∀ (s : ECDSAAdd.State) (m : List Bool),
    (ECDSAAdd.run (swapLayer c as bs) m s).phase = s.phase ∧
    (∀ w, w ∉ as → w ∉ bs → (ECDSAAdd.run (swapLayer c as bs) m s).basis w = s.basis w) ∧
    (∀ i (ha : i < as.length) (hb : i < bs.length),
      (ECDSAAdd.run (swapLayer c as bs) m s).basis (getElem as i ha) =
        (if s.basis c then s.basis (getElem bs i hb) else s.basis (getElem as i ha)) ∧
      (ECDSAAdd.run (swapLayer c as bs) m s).basis (getElem bs i hb) =
        (if s.basis c then s.basis (getElem as i ha) else s.basis (getElem bs i hb)))
  | [], bs, _, _, _, s, m => by
    refine ⟨rfl, fun _ _ _ => rfl, ?_⟩
    intro i ha
    simp at ha
  | a :: as, [], _, _, hl, _, _ => by simp at hl
  | a :: as, b :: bs, hc, hn, hl, s, m => by
    have hca : c ≠ a := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun h => hc (by simp [h])
    have hc' : c ∉ as ++ bs := fun h => hc (by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at h ⊢; tauto)
    have hn1 := List.nodup_cons.mp (by simpa only [List.cons_append] using hn)
    have hab : a ≠ b := fun h => hn1.1 (by simp [h])
    have ha_as : a ∉ as := fun h => hn1.1 (by simp [h])
    have ha_bs : a ∉ bs := fun h => hn1.1 (by simp [h])
    have hn2 := List.nodup_cons.mp (List.nodup_append_comm.mp hn1.2)
    have hb_bs : b ∉ bs := fun h => hn2.1 (by simp [h])
    have hb_as : b ∉ as := fun h => hn2.1 (by simp [h])
    have hn' : (as ++ bs).Nodup := hn1.2.sublist ((List.sublist_cons_self b bs).append_left as)
    have hl' : as.length = bs.length := by simpa using hl
    have hnd : [c, a, b].Nodup := by simp [hca, hcb, hab]
    rw [swapLayer, ECDSAAdd.run_append]
    have hm0 : ECDSAAdd.measurementCount (cswap c a b) = 0 := rfl
    rw [hm0, List.take_zero, List.drop_zero]
    obtain ⟨hp, hf, hA, hB⟩ := cswap_correct c a b hnd s List.nil
    obtain ⟨ihp, ihf, ihz⟩ := swapLayer_run c as bs hc' hn' hl' (ECDSAAdd.run (cswap c a b) List.nil s) m
    refine ⟨ihp.trans hp, ?_, ?_⟩
    · intro w hw1 hw2
      have hwa : w ≠ a := fun h => hw1 (by simp [h])
      have hwb : w ≠ b := fun h => hw2 (by simp [h])
      rw [ihf w (fun h => hw1 (by simp [h])) (fun h => hw2 (by simp [h])), hf w hwa hwb]
    · intro i ha hb
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [ihf a ha_as ha_bs, ihf b hb_as hb_bs, hA, hB]
        exact ⟨rfl, rfl⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hja : j < as.length := by simpa using ha
        have hjb : j < bs.length := by simpa using hb
        obtain ⟨h1, h2⟩ := ihz j hja hjb
        have hma : getElem as j hja ∈ as := List.getElem_mem hja
        have hmb : getElem bs j hjb ∈ bs := List.getElem_mem hjb
        rw [h1, h2, hf c hca hcb, hf (getElem as j hja) (fun h => ha_as (h ▸ hma)) (fun h => hb_as (h ▸ hma)),
          hf (getElem bs j hjb) (fun h => ha_bs (h ▸ hmb)) (fun h => hb_bs (h ▸ hmb))]
        exact ⟨rfl, rfl⟩

/-! ### Fast sites -/



/-! ### The compiled fast block -/




end
end ShorECDLP.Entrant.WideBank8.Fast16
end
/-! ### Semantics of the fast load -/

/-! ### The garbage clear and the fast block simulation -/


/-! ### Resources of one fast site on the pool bank, against the unit it replaces -/


/-! ### Fused fast sites on the eight-bit bank -/



/-! ### A pair of adjacent units with one fused clear

The second unit's clear also repays the first unit's clear: the first register is still measured
and reset at its old position, but only one phase fixup runs, after the second prefix. -/















/-! ### Tight support of the re-balanced wide window -/




/-! # Deferred garbage fixups on the narrow (width-15) rows

Each narrow fast site measures its garbage register at once (the register is reset for reuse) but
repays that measurement's phase inside the site clear after the arithmetic: the clear's fixup carries
the garbage ports as well as its own. The measurement, the arithmetic and the fused fixup are proved
as one unit (`tail_sim7`); the deferred phase is read from the guard and the address at fixup time,
which the arithmetic leaves unchanged. -/


/-! ### The deferred tail of a narrow fast site -/


/-! ### Fused narrow fast sites -/


/-! ### Narrow rows with fused fast sites -/



/-! ### Narrow rows: a pair of adjacent units with one fused clear -/


/-! ### The narrow body with fused fast sites -/

end
