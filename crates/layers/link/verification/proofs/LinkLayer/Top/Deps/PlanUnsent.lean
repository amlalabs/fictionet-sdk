import LinkLayer.Effect.Unsent
import LinkLayer.Step.Driven.Plan.Pulled
import LinkLayer.Top.Deps.PlanEmits

/-! # The frame planned is refused

`unsent` at the clock of a plan (`PlanAt`): the solicitation of an address test is refused and counted as not sent; any other
frame is planned again and dropped, and the reading counts it as sent (`plan_unsent`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect LinkDriven

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
  {now : U64} {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

/-- What `unsent` did for the refusal `f` of the frame planned. -/
structure UnsentPlanned (c : _root_.Link.Calls.Config) (s : lm.State) (now : U64) (q : _root_.Link.Calls.State)
    (f : fictionet_interface_datagrams.SendRefusal) (s' : lm.State) (es : List _root_.Link.Calls.Ev)
    (q' : _root_.Link.Calls.State) : Prop where
  run : lm.layer.unsent s now f = ok s'
  refused : UnsentRunOfEmitRunPost c q q' s.now.val f es
  inv : StateInv c s' q'
  solicit_at : SolicitAtInv s'
  clean : CleanAt c s q s.now.val → CleanAt c s' q' s.now.val

/-- A frame planned that tests no address is planned again and written where nothing reads it. -/
theorem plan_dropped (inv : StateInv c s q) (timed : SolicitAtInv s) (cap : ResolutionCapacity s)
    (held : min now.val (U64.max - 1) ≤ s.now.val) (plan : PlanAt AlmostRest s hd) (none_ : ¬ TestGoes s)
    (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ z out s' out' es q', Replanned c s z q hd ∧ out.length = hd.len.val ∧ lm.layer.unsent s now f = ok s' ∧
      EmitRun c z s.now q out s' out' es q' ∧ FramesNotDad c es := by
  obtain ⟨z, prepared, again, timedZ⟩ := plan_again inv cap (solicit_due_of_inv timed) plan (Nat.min_le_left s.now.val _)
  obtain ⟨scratch, size, dropped⟩ := drop_unsent_writes (lm := lm) (plan_short again.inv again.plan)
  obtain ⟨s', _, es, q', went, other⟩ := plan_emits again.inv (timedZ timed)
    (by rw [again.clock]; exact Nat.min_le_left _ _) (again.plan.mono again.plan.rest.almost) size
  refine ⟨z, scratch, s', _, es, q', again, size, unsent_effect.mpr ?_, went, other fun ⟨due, at_, ready, inside⟩ =>
    none_ ⟨again.due due, at_, by rwa [again.tests, again.clock] at ready, again.own_len ▸ inside⟩⟩
  rw [advancedLink_at held]
  refine .dropped (fun due => ?_) (by rw [dropped prepared, went.run, Std.bind_ok]; rfl)
  obtain ⟨at_, ready⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  exact ⟨at_, ready.run, fun inside => none_ ⟨due, at_, ready.run, inside⟩⟩

theorem plan_unsent (inv : StateInv c s q) (timed : SolicitAtInv s) (cap : ResolutionCapacity s)
    (held : min now.val (U64.max - 1) ≤ s.now.val) (plan : PlanAt AlmostRest s hd)
    (f : fictionet_interface_datagrams.SendRefusal) : ∃ s' es q', UnsentPlanned c s now q f s' es q' := by
  by_cases test : TestGoes s
  · obtain ⟨due, _, ready, inside⟩ := test
    obtain ⟨s', es, q', went⟩ := dad_unsent_spec inv timed now held due _ ready inside f
    exact ⟨s', es, q', went.run,
      { runs := went.runs, below_eq := went.below_eq, above_nil := went.above_nil, up_nil := went.up_nil
        down_eq := went.down_eq, time_ok := fun e member => .inr (went.times e member) },
      went.inv, went.solicit_at, went.clean⟩
  · obtain ⟨z, _, s', _, es, q', again, -, run, went, notTest⟩ := plan_dropped inv timed cap held plan test f
    obtain ⟨es', refused⟩ := unsent_run_of_emit_run went.runs went.below_nil went.above_nil went.up_nil went.down_eq
      went.time_ok notTest f
    refine ⟨s', es', q', run, by rwa [again.clock] at refused, went.inv, went.solicit_at, fun clean => ?_⟩
    rw [← again.clock]
    exact went.clean (cleanAt_of_not_overdue again.inv le_rfl clean.1 (again.clock ▸ clean.2.1))

end LinkLayerTop
