import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.LimitKept
import StackProofs.Top.Glue.PollPublicLearnNeighbourModel
import StackProofs.Top.Glue.PollNetTraceReceiveLimitArp
import StackProofs.Top.Glue.PollLinkCallClock

/-! # The public neighbour call, for the Link of any medium

The Link's relation may stand at an earlier clock than the stack's. The call reads the stack's, so
time passes first, with no call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerForm LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {U : Type} {above : Upper U} {u u' : U}

variable {R MB : Usize} {before after : Stack R MB} {address : U32} {mac : Std.Array U8 6#usize}

/-- The call reads no receive limit. -/
theorem stack_learn_neighbour4_unlimited (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    Stack.learn_neighbour4 above { before with link := unboundedReceive before.link } u address mac =
      ok ({ after with link := unboundedReceive after.link }, u') := by
  obtain ⟨merged, link, ip, learned, told, heard, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  exact StackEffect.learn_neighbour4_of (s := { before with link := unboundedReceive before.link })
    (unbounded_receive_learn_neighbour learned).1 told heard

/-- The call writes the ARP table, its used count and its hint, tells IP that it may send, and writes no other
field, whatever is in the table. -/
theorem stack_learn_neighbour4_frame (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    after = { before with
      link := { before.link with
        neighbours := after.link.neighbours
        neighbours_used := after.link.neighbours_used
        neighbour_hint := after.link.neighbour_hint }
      ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } } := by
  obtain ⟨merged, link, ip, learned, told, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  have kept := ((LinkEffect.learn_effect LinkLayerState.Mem _ _ _ _ _ _ _ _).mp learned).frame
  obtain rfl := Library.ok_inj ((IpEffect.ip_unblocked_effect (StackEffect.stackMem R MB) before.ip).symm.trans told)
  exact congrArg (fun link => { before with link, ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } })
    kept

/-- The call tells IP and the transports that they may send what they were told to wait for, as the stack does
after an ARP packet Link took (`Stack::link_took`). -/
theorem stack_learn_neighbour4_told (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    (StackDriven.Prepare.ipLayer R MB).unblocked before.ip = ok after.ip ∧ above.unblocked u = ok u' := by
  obtain ⟨merged, link, ip, learned, told, heard, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  exact ⟨told, heard⟩

/-- What the call adds to Link's log. On bare IP nothing. On Ethernet first the passing of time to the stack's clock;
then the pair, taught at that clock, when the call changed Link, and nothing more when it did not. -/
def LearnShown (medium : Medium) (before after : Stack R MB) (address : U32) (mac : Std.Array U8 6#usize)
    (events : List LinkConfigEv) : Prop :=
  match medium with
  | .Ip => events = []
  | .Ethernet => ∃ own : List _root_.Link.Calls.Ev,
      (OnlyTime before.last_now.val own ∧ .tick before.last_now.val ∈ own) ∧
      (after.link = before.link ∧ events = own.map .normal ∨
        after.link ≠ before.link ∧ events = own.map .normal ++ [.directLearn4 address mac before.last_now])

theorem LearnShown.of_taught {events : List LinkConfigEv} {own : List _root_.Link.Calls.Ev}
    (time : OnlyTime before.last_now.val own ∧ .tick before.last_now.val ∈ own)
    (taught : after.link = before.link ∧ events = [] ∨
      after.link ≠ before.link ∧ events = [.directLearn4 address mac before.last_now]) :
    LearnShown .Ethernet before after address mac (own.map .normal ++ events) := by
  rcases taught with ⟨same, rfl⟩ | ⟨other, rfl⟩
  · exact ⟨own, time, .inl ⟨same, List.append_nil _⟩⟩
  · exact ⟨own, time, .inr ⟨other, rfl⟩⟩

/-- The call moves the Link's history by the events `LearnShown` names, which cross no side. -/
theorem stack_learn_neighbour4_stage {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : Medium} {target : U64}
    {l : List LinkConfigEv} {h : LinkCrossed} {ahead : Prop}
    (stage : (configuredLinkStagedClockLaws R MB cfg mtu medium ahead).Stage before.link target l h)
    (on : before.link.medium = medium) (early : target.val ≤ before.last_now.val) (cap : before.last_now.val < U64.max)
    (ran : Stack.learn_neighbour4 above before u address mac = ok (after, u')) :
    ∃ events, LearnShown medium before after address mac events ∧
      (configuredLinkStagedClockLaws R MB cfg mtu medium ahead).Stage after.link (linkCallClock before) (l ++ events) h := by
  have limit : after.link.receive_limit = before.link.receive_limit :=
    let ⟨_, _, _, learned, _, _, same⟩ := StackEffect.learn_neighbour4_ran ran
    same ▸ LinkLayerTop.learn_keeps_receive_limit learned
  cases medium with
  | Ip =>
    obtain ⟨clock, _, rel⟩ := stack_learn_neighbour4_bareIp stage.1.1 ran
    exact ⟨[], rfl, ⟨by rw [List.append_nil]; exact rel, clock.trans (linkCallClock_ip on).symm⟩, limit.trans stage.2⟩
  | Ethernet =>
    obtain ⟨_, learned⟩ := stack_learn_neighbour4_call ran
    rw [linkCallClock_ethernet on]
    by_cases six : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet six] at stage ⊢
      obtain ⟨_, time, now_⟩ := stage.1.1.later early
      obtain ⟨events, shown, rel⟩ := stack_learn_neighbour4_linkClockRel now_ ran
      exact ⟨_, .of_taught time shown, ⟨by rw [← List.append_assoc]; exact rel,
        stage.1.2.taught learned⟩, limit.trans stage.2⟩
    · rw [configuredLinkStage_disabledV6 six] at stage ⊢
      obtain ⟨_, time, now_⟩ := stage.1.1.later early cap
      obtain ⟨events, shown, rel⟩ := stack_learn_neighbour4_disabledV6ClockRel now_ ran
      exact ⟨_, .of_taught time shown, ⟨by rw [← List.append_assoc]; exact rel,
        stage.1.2.taught learned⟩, limit.trans stage.2⟩

#print axioms stack_learn_neighbour4_unlimited
#print axioms stack_learn_neighbour4_frame
#print axioms stack_learn_neighbour4_told
#print axioms stack_learn_neighbour4_stage

end StackGlue.Poll
