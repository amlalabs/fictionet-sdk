import LinkLayer.Top.Deps.CallFinish
import LinkLayer.Top.Deps.Crossed
import LinkLayer.Top.Deps.PlanUnsent
import LinkLayer.Top.Deps.PrepareRuns

/-! # What a call did, and what crossed

One shape for `prepare`, `emit` and `unsent`: the events after the start of the call, with what crossed the link meanwhile.
It gives the relation of the link to its log again (`CallRan.finish`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect
open LinkLayerForm (LinkCrossed)

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s s' : lm.State}
  {q q1 q' : _root_.Link.Calls.State} {now : U64} {es : List _root_.Link.Calls.Ev} {h : LinkCrossed}

/-- From `before` and the reading's state `q1` a call did `es`, while `xs` crossed after `h`. -/
structure CallRan (c : _root_.Link.Calls.Config) (h xs : LinkCrossed) (before : lm.State) (q1 : _root_.Link.Calls.State)
    (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q'
  below : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs
  above : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove linkReading h xs
  up : List.Forall₂ linkReading.up (Machines.Calls.ups xs) (es.flatMap (_root_.Link.Calls.rfc c).up)
  down : List.Forall₂ linkReading.down (Machines.Calls.downs xs) (es.flatMap (_root_.Link.Calls.rfc c).down)
  times : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some before.now.val
  inv : StateInv c s' q'
  solicit_at : SolicitAtInv s'
  clean : CleanAt c before q1 before.now.val → CleanAt c s' q' before.now.val
  undeferred : ∀ t, Machines.Calls.Ev.deferred t ∉ xs

theorem Quietly.ran {before : lm.State} (went : Quietly c before q1 s' es q') (timed : SolicitAtInv before) :
    CallRan c h [] before q1 s' es q' where
  runs := went.runs
  below := List.flatMap_eq_nil_iff.mpr fun e there => (went.silent e there).below_nil
  above := List.flatMap_eq_nil_iff.mpr fun e there => (went.silent e there).above_nil
  up := by rw [List.flatMap_eq_nil_iff.mpr fun e there => (went.silent e there).up_nil]; exact .nil
  down := by rw [List.flatMap_eq_nil_iff.mpr fun e there => (went.silent e there).down_nil]; exact .nil
  times e there := (went.silent e there).time_eq
  inv := went.inv
  solicit_at := went.solicit_at timed
  clean := went.clean
  undeferred _ := List.not_mem_nil

theorem EmitRun.ran {out out' : Slice U8} (went : EmitRun c s now q1 out s' out' es q')
    (requested : fictionet_interface_frames.Device) :
    CallRan c h [.down (.unit requested out'.val)] s q1 s' es q' where
  runs := went.runs
  below := by simpa [Machines.Calls.tookBelow] using went.below_nil
  above := by simpa [Machines.Calls.tookAbove] using went.above_nil
  up := by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, went.up_nil]
  down := by rw [went.down_eq]; simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, linkReading]
  times := went.time_ok
  inv := went.inv
  solicit_at := went.solicit_at
  clean := went.clean
  undeferred := by simp

theorem UnsentPlanned.ran {f : fictionet_interface_datagrams.SendRefusal} (went : UnsentPlanned c s now q1 f s' es q')
    (requested : fictionet_interface_frames.Device) : CallRan c h [.down (.request requested), .unsent f] s q1 s' es q' where
  runs := went.refused.runs
  below := by rw [went.refused.below_eq]; simp [Machines.Calls.tookBelow, linkReading]
  above := by simpa [Machines.Calls.tookAbove] using went.refused.above_nil
  up := by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, went.refused.up_nil]
  down := by rw [went.refused.down_eq]; simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, linkReading]
  times := went.refused.time_ok
  inv := went.inv
  solicit_at := went.solicit_at
  clean := went.clean
  undeferred := by simp

theorem advancedLink_clock (s : lm.State) (now : U64) :
    (advancedLink s now).now.val = max s.now.val (min now.val (U64.max - 1)) :=
  (advancedNow_val s.now now).trans (Nat.max_comm _ _)

/-- A call at `now` leaves the link in its relation to the log. -/
theorem CallRan.finish {xs : LinkCrossed} {l es1 : List _root_.Link.Calls.Ev}
    (ran : CallRan c h xs (advancedLink s now) q1 s' es q')
    (rel : TopRelBody c s l h q) (start : CallStart c s q (advancedLink s now).now q1 es1) (cap : ResolutionCapacity s') :
    ∃ all last, FinishTopRelPost c s s' l q now h xs q' all last :=
  finish_call rel start (advancedLink_clock s now) ran.runs ran.below ran.above ran.up ran.down ran.times ran.inv
    ran.solicit_at cap ran.clean ran.undeferred

end LinkLayerTop
