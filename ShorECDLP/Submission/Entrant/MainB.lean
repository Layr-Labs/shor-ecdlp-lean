import ShorECDLP.Submission.Entrant.MainA
import ShorECDLP.Submission.Entrant.StackBase

namespace ShorECDLP.Entrant.MeasuredClear
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
noncomputable section
set_option maxHeartbeats 4000000

/-- Static legality of a record-aware lookup operation. -/
def RecordPhysical {n base} (ports : List (RecordPort n base)) (scratch : Wire) : RecordLookupOp → Prop
  | .gates gs => CircuitWellFormed gs
  | .leaf _ control => control ≠ scratch ∧ ∀ p ∈ ports, scratch ≠ p.target
  | .erase a b _ => a ≠ b

theorem recordLeaf_wellFormed {n base} (ports : List (RecordPort n base)) (scratch row control start : Nat)
    (hb : base ≤ start) (hc : control ≠ scratch) (ht : ∀ p ∈ ports, scratch ≠ p.target) :
    (recordLeaf ports scratch row control start hb).WellFormed := by
  induction ports with
  | nil => trivial
  | cons p ps ih =>
    apply straight_append_wellFormed
    · simpa [mixedCX,Straight.WellFormed,TemplateGate.WellFormed,Gate.WellFormed] using
        (And.intro hc (And.intro (ht p (by simp)) (And.intro hc (And.intro (ht p (by simp)) True.intro))))
    · exact ih (fun q hq => ht q (by simp [hq]))

theorem recordLookupProgram_wellFormed {n base} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (hp : ∀ op ∈ ops, RecordPhysical ports scratch op)
    (start : Nat) (hb : base ≤ start) : (recordLookupProgram ports scratch ops start hb).WellFormed := by
  induction ops generalizing start with
  | nil => trivial
  | cons op ops ih =>
    have ho := hp op (by simp)
    have ht := ih (fun o hm => hp o (by simp [hm]))
    cases op with
    | gates gs => exact straight_append_wellFormed _ _ (literalProgram_wellFormed gs ho) (ht start hb)
    | leaf row control =>
      exact straight_append_wellFormed _ _
        (recordLeaf_wellFormed ports scratch row control start hb ho.1 ho.2) (ht start hb)
    | erase a b t =>
      rw [recordLookupProgram,castFinish_wellFormed]
      exact straight_append_wellFormed _ _ (andEraseProgram_wellFormed n start a b t ho)
        (ht (start+1) (by omega))

theorem recordUnary_physical {n base} (ports : List (RecordPort n base)) (scratch : Wire)
    (tree : UnaryActionTree) (q : Wire) (paths : List Wire) (hl : tree.Layout q paths)
    (hleaf : ∀ l c, c ∈ q::paths → RecordPhysical ports scratch (.leaf l c)) :
    ∀ op ∈ recordUnaryOps tree q paths, RecordPhysical ports scratch op := by
  induction hl with
  | leaf l q paths hn => simpa only [recordUnaryOps,List.forall_mem_singleton] using hleaf l q (by simp)
  | node bit q path zero one rest hn hz ho ihz iho =>
    have hhead := (List.nodup_cons.mp hn).1
    have hcross := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.2
    have hbit : bit ∈ (UnaryActionTree.node bit zero one).indexWires.dedup := by simp [UnaryActionTree.indexWires]
    have hqb : q ≠ bit := by intro he; apply hhead; rw [he]; simp [hbit]
    have hqp : q ≠ path := by intro he; apply hhead; rw [he]; simp
    have hbp : bit ≠ path := by intro he; exact hcross bit hbit path (by simp) he
    have hleaf' : ∀ l c, c ∈ path::rest → RecordPhysical ports scratch (.leaf l c) :=
      fun l c hc => hleaf l c (by simp [hc])
    have hx := ihz hleaf'
    have hy := iho hleaf'
    have hc : RecordPhysical ports scratch (.gates (computeZeroAnd q bit path)) := by
      simp [RecordPhysical,computeZeroAnd,CircuitWellFormed,Gate.WellFormed,hqb,hqp,hbp]
    have hcx : RecordPhysical ports scratch (.gates [.CX q path]) := by
      simp [RecordPhysical,CircuitWellFormed,Gate.WellFormed,hqp]
    have hxb : RecordPhysical ports scratch (.gates [.X bit]) := by
      simp [RecordPhysical,CircuitWellFormed,Gate.WellFormed]
    simp only [recordUnaryOps,List.forall_mem_append,List.forall_mem_cons,List.mem_nil_iff,false_implies]
    exact ⟨⟨⟨⟨⟨hc,fun _ => trivial⟩,hx⟩,⟨hcx,fun _ => trivial⟩⟩,hy⟩,hcx,hxb,hqb,hxb,fun _ => trivial⟩

theorem eraseNetwork_wellFormed (n : Nat) (cs : List SplitCell) (hp : ∀ c ∈ cs, c.Physical) (start : Nat) :
    (eraseNetwork n cs start).WellFormed := by
  induction cs generalizing start with
  | nil => trivial
  | cons c cs ih =>
    rw [eraseNetwork,castFinish_wellFormed]
    exact straight_append_wellFormed _ _ (ih (fun d hd => hp d (by simp [hd])) start)
      (eraseSplit_wellFormed n _ c.bit c.parent c.child (hp c (by simp)).1 (hp c (by simp)).2.2)


open AndGadget in
 theorem eraseNetwork_residue (n : Nat) (cs : List SplitCell) (start : Nat) :
    residue (eraseNetwork n cs start) = 0 := by
  induction cs generalizing start with
  | nil => rfl
  | cons c cs ih =>
    simp [eraseNetwork,residue_cast,residue_append,ih,eraseSplit,residue,primitivePhaseCost]

open AndGadget in
 theorem recordLeaf_residue {n base} (ports : List (RecordPort n base)) (scratch row control start : Nat) (hb : base ≤ start) :
    residue (recordLeaf ports scratch row control start hb) = 0 := by
  induction ports with
  | nil => rfl
  | cons p ps ih => simp [recordLeaf,residue_append,mixedCX,residue,tCost,ih]

open AndGadget in
 theorem recordLookup_residue {n base} (ports : List (RecordPort n base)) (scratch : Wire)
    (ops : List RecordLookupOp) (start : Nat) (hb : base ≤ start)
    (hp : ∀ gs, .gates gs ∈ ops → (gs.map primitivePhaseCost).sum = 0) :
    residue (recordLookupProgram ports scratch ops start hb) = 0 := by
  induction ops generalizing start with
  | nil => rfl
  | cons op ops ih =>
    have ht := ih (hp := fun gs hgs => hp gs (by simp [hgs]))
    cases op with
    | gates gs => simp [recordLookupProgram,residue_append,residue_literal,hp gs (by simp),ht]
    | leaf row c => simp [recordLookupProgram,residue_append,recordLeaf_residue,ht]
    | erase a b t => simp [recordLookupProgram,residue_cast,residue_append,ht]

open AndGadget in
 theorem recordUnary_phaseFree (tree : UnaryActionTree) (root : Wire) (paths : List Wire) :
    ∀ gs, .gates gs ∈ recordUnaryOps tree root paths → (gs.map primitivePhaseCost).sum = 0 := by
  induction tree generalizing root paths with
  | leaf row => simp [recordUnaryOps]
  | node bit zero one ihz iho =>
    cases paths with
    | nil => simp [recordUnaryOps]
    | cons path rest =>
      intro gs hg
      simp only [recordUnaryOps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with (((hg | hg) | hg) | hg) | hg
      · cases hg; simp [computeZeroAnd,primitivePhaseCost]
      · exact ihz path rest gs hg
      · cases hg; simp [primitivePhaseCost]
      · exact iho path rest gs hg
      · rcases hg with hg | hg | hg | hg
        · cases hg; simp [primitivePhaseCost]
        · cases hg; simp [primitivePhaseCost]
        · cases hg
        · cases hg; simp [primitivePhaseCost]


end
end ShorECDLP.Entrant.MeasuredClear

namespace ShorECDLP.Entrant.WEXUnlookup
open Quantum Challenge Paper2607_13816 Paper2607_13816.ChallengeMigration
open ShorECDLP.Entrant.MeasuredClear ShorECDLP.Entrant.WEX
noncomputable section

@[simp] theorem portMask_cons {n} (read : ConstantBit n → Bool) (p : LookupPort n) (ps : List (LookupPort n)) (a : Nat) :
    portMask read (p::ps) a = if read (p.ref a) = p.value then p.target :: portMask read ps a else portMask read ps a := by
  by_cases h : read (p.ref a) = p.value <;> simp [portMask,portTargets,tableBitsMask,h]

end
end ShorECDLP.Entrant.WEXUnlookup
