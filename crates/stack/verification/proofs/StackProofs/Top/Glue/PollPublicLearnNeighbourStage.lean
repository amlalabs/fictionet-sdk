import StackProofs.Effect.InterfaceSettings
import LinkLayer.Top.ArpReads
import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import StackProofs.Top.Glue.PollConfiguredEvolvingLinkLaws
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Setters.LearnStep
import LinkLayer.Top.Form.SettingAt
import LinkLayer.Top.LimitKept
import StackProofs.Top.Glue.PollPublicLearnNeighbourModel
import LinkLayer.Top.ReceiveLimit
import StackProofs.Top.Glue.PollLinkCallClock

/-! # The public neighbour call, for the Link of any medium

The Link's relation may stand at an earlier clock than the stack's. The call reads the stack's, so
time passes first, with no call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open LinkLayerForm LinkLayerState

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {U : Type} {above : Upper U} {u u' : U}

variable {im : IpMemory} {before after : stackOn! lm im} {address : U32} {mac : Std.Array U8 6#usize}

/-- The call reads no receive limit. -/
theorem stack_learn_neighbour4_unlimited (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    Stack.learn_neighbour4 lm.mem im.mem above
        { before with link := LinkLayerTop.limited core.num.Usize.MAX before.link } u address mac =
      ok ({ after with link := LinkLayerTop.limited core.num.Usize.MAX after.link }, u') := by
  obtain ⟨merged, link, ip, learned, told, heard, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  simpa only [LinkLayerTop.limited_due, LinkLayerTop.limited_arp_due] using StackEffect.learn_neighbour4_of
    (s := { before with link := LinkLayerTop.limited core.num.Usize.MAX before.link })
    (link := LinkLayerTop.limited core.num.Usize.MAX link)
    ((LinkLayerTop.learn_any_receive_limit ..).trans (by rw [learned, bind_tc_ok])) told heard

/-- The call writes the ARP table, its used count, its hint and its next work, notes when Link is next due, tells IP
that it may send, and writes no other field, whatever is in the table. -/
theorem stack_learn_neighbour4_frame (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    after = { before with
      link := { before.link with
        neighbours := after.link.neighbours
        neighbours_used := after.link.neighbours_used
        neighbour_hint := after.link.neighbour_hint
        arp_due := after.link.arp_due }
      link_due := after.link_due
      ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } } := by
  obtain ⟨merged, link, ip, learned, told, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  have kept := learn_neighbour4_frame learned
  obtain rfl := Library.ok_inj ((IpEffect.ip_unblocked_effect (StackEffect.stackMem im) before.ip).symm.trans told)
  exact congrArg (fun kept => { before with
    link := kept, link_due := if link.due < link.arp_due then link.due else link.arp_due
    ip := { before.ip with deferred_at := core.num.U64.MAX, retry := none } }) kept

/-- After the call the stack's time for Link is the earlier of Link's two. -/
theorem stack_learn_neighbour4_due (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    after.link_due.val = min after.link.due.val after.link.arp_due.val := by
  obtain ⟨_, _, _, -, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  dsimp only
  split <;> scalar_tac

/-- The call tells IP and the transports that they may send what they were told to wait for, as the stack does
after an ARP packet Link took (`Stack::link_took`). -/
theorem stack_learn_neighbour4_told (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    (StackDriven.Prepare.ipLayer im).unblocked before.ip = ok after.ip ∧ above.unblocked u = ok u' := by
  obtain ⟨merged, link, ip, learned, told, heard, rfl⟩ := StackEffect.learn_neighbour4_ran ran
  exact ⟨told, heard⟩

/-- The interface's call tells the sockets the same. -/
theorem interface_learn_neighbour4_told {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {i next : ifaceOn! lm im} {address : U32}
    {link : Std.Array U8 6#usize}
    (ran : iface.settings.InterfaceOf.learn_neighbour4 lm.mem im.mem tcp udp i ss address link = ok (next, told)) :
    sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss = ok told :=
  let ⟨_, took, _⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
  (stack_learn_neighbour4_told took).2

/-- The teaching and its silent displacement, after time passed to the actual stack clock. -/
def LearnShownWithForget (medium : Medium) (before after : stackOn! lm im) (address : U32) (mac : Std.Array U8 6#usize)
    (events : List LinkConfigEv) : Prop :=
  match medium with
  | .Ip => events = []
  | .Ethernet => ∃ own : List _root_.Link.Calls.Ev,
      (OnlyTime before.last_now.val own ∧ .tick before.last_now.val ∈ own) ∧
      (after.link = before.link ∧ events = own.map .normal ∨
        after.link ≠ before.link ∧ ∃ forgot : List _root_.Link.Calls.Ev,
          events = (own.map .normal ++ [.directLearn4 address mac before.last_now]) ++ forgot.map .normal ∧
          (∀ e ∈ forgot, ArpForgetShown { after.link with now := before.last_now } e))

/-- Every event of teaching is a normal Link event or the pair named by the program. -/
theorem LearnShownWithForget.event {medium : Medium} {e : LinkConfigEv} {events : List LinkConfigEv}
    (shown : LearnShownWithForget medium before after address mac events) (member : e ∈ events) :
    (∃ event, e = .normal event) ∨ e = .directLearn4 address mac before.last_now := by
  have normal {events : List _root_.Link.Calls.Ev} (here : e ∈ events.map LinkConfigEv.normal) :
      (∃ event, e = .normal event) ∨ e = .directLearn4 address mac before.last_now := by
    obtain ⟨event, _, equality⟩ := List.mem_map.mp here
    exact .inl ⟨event, equality.symm⟩
  cases medium with
  | Ip => rw [show events = [] from shown] at member; cases member
  | Ethernet =>
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩⟩ := shown
    · exact normal member
    · rcases List.mem_append.mp member with early | later
      · exact (List.mem_append.mp early).elim normal (fun taught => .inr (List.mem_singleton.mp taught))
      · exact normal later

/-- Teaching logs only settings, at the clock of the stack. -/
theorem LearnShownWithForget.settingAt {medium : Medium} {events : List LinkConfigEv} {time : Nat}
    (shown : LearnShownWithForget medium before after address mac events)
    (clock : medium = .Ethernet → time = before.last_now.val) : ∀ e ∈ events, SettingAt time e := by
  cases medium with
  | Ip => obtain rfl := shown; exact fun _ no => nomatch no
  | Ethernet =>
    rw [clock rfl]
    obtain ⟨own, ⟨just, _⟩, ⟨_, rfl⟩ | ⟨_, forgot, rfl, lost⟩⟩ := shown
    · exact onlyTime_settings just
    · intro e member
      rcases List.mem_append.mp member with earlier | erased
      · rcases List.mem_append.mp earlier with timed | taught
        · exact onlyTime_settings just e timed
        · exact List.mem_singleton.mp taught ▸ trivial
      · obtain ⟨forget, occurred, rfl⟩ := List.mem_map.mp erased
        obtain ⟨entry, _, _, rfl⟩ := lost forget occurred
        exact .inr (.inr (.inl ⟨entry.1, entry.2, rfl⟩))

theorem LearnShownWithForget.of_taught {events : List LinkConfigEv} {own : List _root_.Link.Calls.Ev}
    (time : OnlyTime before.last_now.val own ∧ .tick before.last_now.val ∈ own)
    (taught : after.link = before.link ∧ events = [] ∨
      after.link ≠ before.link ∧ ∃ forgot : List _root_.Link.Calls.Ev,
        events = [.directLearn4 address mac before.last_now] ++ forgot.map .normal ∧
        ∀ e ∈ forgot, ArpForgetShown { after.link with now := before.last_now } e) :
    LearnShownWithForget .Ethernet before after address mac (own.map .normal ++ events) := by
  rcases taught with ⟨same, rfl⟩ | ⟨other, forgot, rfl, lost⟩
  · exact ⟨own, time, .inl ⟨same, List.append_nil _⟩⟩
  · exact ⟨own, time, .inr ⟨other, forgot, (List.append_assoc _ _ _).symm, lost⟩⟩

/-- The returned stage uses the history that records the taught pair and each actual loss. -/
theorem stack_learn_neighbour4_stage_with_forget {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : Medium}
    {target : U64} {l : List LinkConfigEv} {h : LinkCrossed} {ahead : Prop}
    (stage : (configuredLinkStagedClockLaws lm im cfg mtu medium ahead).Stage before.link target l h)
    (on : before.link.medium = medium) (early : target.val ≤ before.last_now.val) (cap : before.last_now.val < U64.max)
    (pairs : medium = .Ethernet → LinkArpTableHeld cfg { before.link with now := target } l)
    (ran : Stack.learn_neighbour4 lm.mem im.mem above before u address mac = ok (after, u')) :
    ∃ events, LearnShownWithForget medium before after address mac events ∧
      (configuredLinkStagedClockLaws lm im cfg mtu medium ahead).Stage after.link (linkCallClock before) (l ++ events) h ∧
      (medium = .Ethernet →
        LinkArpTableHeld cfg { after.link with now := linkCallClock before } (l ++ events)) ∧
      (medium = .Ethernet → LinkArpRequestsRecorded cfg { before.link with now := target } l →
        LinkArpRequestsRecorded cfg { after.link with now := linkCallClock before } (l ++ events)) := by
  have limit : after.link.receive_limit = before.link.receive_limit :=
    let ⟨_, _, _, learned, _, _, same⟩ := StackEffect.learn_neighbour4_ran ran
    same ▸ LinkLayerTop.learn_keeps_receive_limit learned
  cases medium with
  | Ip =>
    obtain ⟨clock, rel⟩ := stack_learn_neighbour4_bareIp stage.1.1 ran
    refine ⟨[], rfl, ⟨?_, limit.trans stage.2⟩,
      (fun ethernet => by cases ethernet), fun ethernet => by cases ethernet⟩
    change BareIpLogRel ahead cfg after.link (l ++ []) h ∧ after.link.now = linkCallClock before
    rw [List.append_nil]
    exact ⟨rel, clock.trans (linkCallClock_ip on).symm⟩
  | Ethernet =>
    rw [linkCallClock_ethernet on]
    by_cases six : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet six] at stage ⊢
      obtain ⟨_, time, now_, clockTable⟩ := stage.1.later_with_arp_table early cap
      obtain ⟨events, shown, rel, held, taughtRequests⟩ := stack_learn_neighbour4_with_forget now_
        (now_.learn_step_with_forget cap (clockTable (pairs rfl)) address mac) ran
      refine ⟨_, .of_taught time shown, ⟨?_, limit.trans stage.2⟩, ?_, ?_⟩
      · rw [← List.append_assoc]
        exact rel
      · intro _
        rw [← List.append_assoc]
        exact held
      · intro _ requests
        rw [← List.append_assoc]
        exact taughtRequests (requests.after_time rfl time.1 now_.choose_spec.at_target.runs)
    · rw [configuredLinkStage_disabledV6 six] at stage ⊢
      obtain ⟨_, time, now_, clockTable⟩ := stage.1.later_with_arp_table early cap
      obtain ⟨events, shown, rel, held, taughtRequests⟩ := stack_learn_neighbour4_with_forget now_
        (now_.learn_step_with_forget (clockTable (pairs rfl)) address mac) ran
      refine ⟨_, .of_taught time shown, ⟨?_, limit.trans stage.2⟩, ?_, ?_⟩
      · rw [← List.append_assoc]
        exact rel
      · intro _
        rw [← List.append_assoc]
        exact held
      · intro _ requests
        rw [← List.append_assoc]
        exact taughtRequests (requests.after_time rfl time.1 now_.at_target.choose_spec.runs)

#print axioms stack_learn_neighbour4_stage_with_forget

#print axioms stack_learn_neighbour4_unlimited
#print axioms stack_learn_neighbour4_frame
#print axioms stack_learn_neighbour4_due
#print axioms stack_learn_neighbour4_told

end StackGlue.Poll
