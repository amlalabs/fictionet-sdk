import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage

/-! # The public neighbour call on a reached state

The model moves by Link events alone: time passes to the stack's clock, and `directLearn4` there. On bare IP
there is none. No side of the Link is crossed, so IP, TCP and UDP stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem linkClock_stage (base : PublicBase p) :
    base.linkClock.Stage = (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium).Stage :=
  LinkStagedClockLaws.cast_stage (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium)
    base.linkRel.symm

/-- A list that shows Link events alone shows nothing else. -/
private theorem only_steps {β : Type} (f : PublicObservation p → Option β) (no : ∀ e, f (.linkStep e) = none)
    (events : List LinkConfigEv) : (events.map (PublicObservation.linkStep (p := p))).filterMap f = [] := by
  rw [List.filterMap_map, List.filterMap_eq_nil_iff]; exact fun e _ => no e

/-- Link events alone: the model with them added. -/
private theorem follows_link (model : PublicModel p) (target : U64) (events : List LinkConfigEv) :
    model.Follows (events.map .linkStep) { model with linkTarget := target, linkLog := model.linkLog ++ events } := by
  have all : PublicObservation.linkSteps (events.map (PublicObservation.linkStep (p := p))) = events := by
    unfold PublicObservation.linkSteps
    rw [List.filterMap_map]
    exact List.filterMap_some
  constructor <;> first
    | exact IpOwedPoint.GoesOn.refl _
    | rfl
    | rw [all]
    | (symm; refine (congrArg _ (only_steps _ (fun _ => rfl) events)).trans (List.append_nil _))

/-- `learnNeighbour4` moves a reached state to a reached state. -/
theorem PublicCall.learnNeighbour4_steps {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {address : U32} {link : Std.Array U8 6#usize} {next : Stack p.R p.MB}
      (ran : Stack.learn_neighbour4 before.ifaceState.stack address link = ok next) :
    (PublicCall.learnNeighbour4 (p := p) (before := before) address link next ran : PublicCall p before
    (before.withStack next)).Steps model := by
  have lower := reached.lower.lower
  have ready := reached.lower.ready
  have whole := callNow_eq_of_le_max_instant_ms reached.lower.maxTime
  have wide := stack_learn_neighbour4_unlimited ran
  have frame := stack_learn_neighbour4_frame ran
  obtain ⟨target, early, stage, ip, clock⟩ : ∃ target, target.val ≤ before.ifaceState.stack.last_now.val ∧
      model.base.linkClock.Stage (unlimitedStack before.ifaceState.stack).link target model.linkLog model.linkEvents ∧
      IpNativeUnifiedRel model.base.ipCfg [] [] [] publicInitialSix model.base.ipStart
        before.ifaceState.stack.ip model.ipLog model.ipEvents ∧
      before.ifaceState.stack.ip.host.now.val ≤ Machines.callTime before.ifaceState.stack.last_now := by
    rcases lower with ⟨stage, early, ip, clock⟩ | ⟨rel, ip, clock⟩
    · exact ⟨_, by rw [whole.2] at early; exact early, stage, ip, clock⟩
    · exact ⟨_, ready.linkClock, model.base.linkClock.of_rel rel, ip, clock⟩
  rw [linkClock_stage] at stage
  obtain ⟨later, events, inTime, after⟩ := stack_learn_neighbour4_stage stage early whole.1 wide
  rw [← linkClock_stage] at after
  refine ⟨{ model with linkTarget := later, linkLog := model.linkLog ++ events }, events.map .linkStep,
    ?_, ?_⟩
  · have none_ : ∀ {β : Type} (f : PublicObservation p → Option β), (∀ e, f (.linkStep e) = none) →
        (events.map (PublicObservation.linkStep (p := p))).filterMap f = [] := fun f no => only_steps f no events
    constructor
    case follows => exact follows_link model later events
    case device => exact none_ _ fun _ => rfl
    case ipSteps => exact ⟨[], rfl, .none (follows_link model later events) rfl rfl rfl List.prefix_rfl⟩
    case frames =>
      exact (congrArg linkDeviceFrames (none_ _ fun _ => rfl)).trans (none_ _ fun _ => rfl).symm
    case bypass => intro _ found; obtain ⟨_, _, other⟩ := List.mem_map.mp found; cases other
    case read =>
      intro frame found
      rw [show PublicObservation.framesRead _ = [] from none_ _ fun _ => rfl] at found
      cases found
    case overLimit =>
      intro frame found
      rw [show PublicObservation.framesOverLimit _ = [] from none_ _ fun _ => rfl] at found
      cases found
  · generalize next.link.neighbours = rows, next.link.neighbours_used = used,
      next.link.neighbour_hint = hint at frame
    subst frame
    exact { reached with
      lower := { reached.lower with
        lower := .inl ⟨after, by rw [whole.2]; exact inTime, ip, clock⟩
        ready := ⟨ready.linkDue, ready.linkClock, ready.ipClock⟩
        sources := { reached.lower.sources with }
        installed := reached.lower.installed.of_same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ }
      tcp := reached.tcp
      udp := { reached.udp with }
      crossed := { reached.crossed with
        lower := { reached.crossed.lower with
          lower := model.base.link.m₁.kept (model.base.linkClock.at_target after) } } }

#print axioms PublicCall.learnNeighbour4_steps

end StackGlue.Poll
