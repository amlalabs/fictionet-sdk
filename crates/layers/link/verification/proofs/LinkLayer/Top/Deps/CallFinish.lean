import LinkLayer.Lemmas.Nd.Bridge.Base.ClockConst
import LinkLayer.Top.Deps.CallStart
import LinkLayer.Top.Deps.SilentAtRuns

/-! # The end of a call: what it did after its start (`CallStart`) gives `TopRel` again -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerProgress
open LinkLayerForm (LinkCrossed)

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s s' : lm.State} {q q1 q' : _root_.Link.Calls.State}

/-- The end of a call at `now`: it started at `now1`, did `es`, and leaves `TopRel`. -/
theorem finish_call {l es es1 : List _root_.Link.Calls.Ev} {now now1 : U64} {h xs : LinkCrossed}
    (rel : TopRelBody c s l h q) (start : CallStart c s q now1 q1 es1)
    (clock : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (runs : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q')
    (below : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs)
    (above : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove linkReading h xs)
    (up : List.Forall₂ linkReading.up (Machines.Calls.ups xs) (es.flatMap (_root_.Link.Calls.rfc c).up))
    (down : List.Forall₂ linkReading.down (Machines.Calls.downs xs) (es.flatMap (_root_.Link.Calls.rfc c).down))
    (times : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)
    (inv : StateInv c s' q') (solicit : SolicitAtInv s') (capacity : ResolutionCapacity s')
    (clean : CleanAt c { s with now := now1 } q1 now1.val → CleanAt c s' q' now1.val)
    (undeferred : ∀ t, Machines.Calls.Ev.deferred t ∉ xs := by
      intro t member
      simp [deferred_not_mem_pulled, deferred_not_mem_answer] at member) :
    ∃ all last, FinishTopRelPost c s s' l q now h xs q' all last := by
  refine finish_topRel rel.runs rel.kept rel.inv (LinkLayerState.runs_append start.runs runs)
    (by rwa [List.flatMap_append, start.below_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.above_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.up_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.down_nil, List.nil_append])
    (fun e member => ?_) inv solicit capacity ((LinkLayerNdBridge.runs_clock_const runs times (by rw [start.arp])).trans clock)
    (fun settled => ?_) (start.puts.append es) rel.quiet rel.ns_late rel.quiet_next undeferred
  · rw [← clock]
    exact (List.mem_append.mp member).elim (fun first => .inr (start.silent e first).time_eq) (times e)
  · rw [← clock] at settled ⊢
    exact (clean (start.clean settled)).settled

end LinkLayerTop
