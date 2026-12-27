import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderRead
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderReceive
import StackProofs.Top.Glue.PollPublicPollJoinSingle
import StackProofs.Top.Glue.PollNetTraceIpRecorded
import StackProofs.Top.Glue.PollNetTraceStepPollQuiet
import StackProofs.Top.Glue.PollNetTraceSaw

/-! # A public call shows every device call it made

The laws of the native steps hold for every network, so also for the one on the recording
device. There one poll gives the events of the model and, in the list it leaves, every
device call of the same native run. It is the step the native code of the call made (`PublicCall.Saw`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open private eventFrame physical_of_events from StackProofs.Top.Glue.PollNetTraceDeviceReplayCall

variable {p : PublicProfile}

/-- Every public call has its list of device calls, each on the device the one before left.
This asks for no law and no reached state. -/
theorem PublicCall.deviceOrder {before after : p.State} (call : PublicCall p before after) :
    ∃ entries calls, call.DeviceOrder entries ∧ PublicDeviceOrder p.driver before.dev entries calls after.dev := by
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, entries, calls, order, _, all⟩ := poll_recorded ran
    have again := all []
    rw [List.nil_append] at again
    exact ⟨entries, calls, again, order⟩
  | pollEgress _ _ _ ran =>
    obtain ⟨_, entries, calls, order, _, all⟩ := poll_egress_recorded ran
    have again := all []
    rw [List.nil_append] at again
    exact ⟨entries, calls, again, order⟩
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨_, entries, calls, order, _, all⟩ := poll_ingress_single_recorded ran
    have again := all []
    rw [List.nil_append] at again
    exact ⟨entries, calls, again, order⟩
  | _ => exact ⟨[], [], rfl, .done _⟩

private abbrev rowPlain (row : PublicStepRow p.recording) : PublicStepRow p := ⟨row.step, row.before.plain, row.after.plain⟩

private theorem rows_plain {rows : List (PublicStepRow p.recording)} {m next : PublicModel p.recording}
    {seen : List (PublicObservation p.recording)} (made : PublicStepRows p.recording rows m seen next) :
    PublicStepRows p (rows.map rowPlain) m.plain (seen.map PublicObservation.plain) next.plain := by
  induction made with
  | @done m _ _ follows unread placed =>
    exact .done (PublicModel.Follows.plain (start := m.plain) follows) (unread.plain) placed
  | @step row _ m _ _ _ _ follows made stands unread placed _ ih =>
    rw [List.map_append, List.map_append]
    refine .step (row := rowPlain row) (PublicModel.Follows.plain (start := m.plain) follows)
      (PublicModel.Follows.plain (start := row.before.plain) made)
      ⟨fun turn is_ => ?_, fun turn is_ => ?_, stands.alone,
        fun none_ => congrArg PublicModel.plain (stands.still none_)⟩
      (unread.imp_right fun unread => by rw [← List.map_append]; exact unread.plain) placed ih
    · obtain ⟨⟨dev, entries⟩, start⟩ := stands.starts turn is_
      exact ⟨dev, PublicReached.plain (p := p) (state := ⟨turn.iface, dev, turn.sockets⟩) (entries := entries) start⟩
    · obtain ⟨synced, clock, link, ⟨dev, entries⟩, finish⟩ := stands.transport turn is_
      exact ⟨synced, clock, link, dev,
        PublicReached.plain (p := p) (state := ⟨turn.nextIface, dev, turn.nextSockets⟩) (entries := entries) finish⟩

/-- What the steps did on the recording device they did on the device itself. -/
private theorem steps_plain {rows : List (PublicStepRow p.recording)} {m : PublicModel p}
    {next : PublicModel p.recording} {seen : List (PublicObservation p.recording)}
    (made : PublicStepsMade p.recording rows m.recording seen next) :
    PublicStepsMade p (rows.map rowPlain) m (seen.map PublicObservation.plain) next.plain := by
  have same : (rows.map rowPlain).map (·.step) = rows.map (·.step) := by rw [List.map_map]; rfl
  obtain ⟨place, sent, order, all⟩ := made.ends.sent
  refine ⟨by rw [same]; exact made.ran, rows_plain made.models, by rw [same]; exact made.ends.units, made.ends.ended,
    made.ends.accepted, place, fun {k id wire} here => ?_, order, ?_⟩
  · obtain ⟨row, read, step, ended, accepted, units⟩ := sent here
    refine ⟨rowPlain row, by rw [List.getElem?_map, read]; rfl, step, ended, accepted, ?_⟩
    rw [← List.map_take, List.map_map]; exact units
  · intro index row turn calls read is_ unit given
    rw [List.getElem?_map] at read
    obtain ⟨row', read', rfl⟩ := Option.map_eq_some_iff.mp read
    exact all read' is_ unit given

open PublicObservation in
private theorem valid_plain {before after : p.State} {one two : List (PublicDeviceEntry p.D)}
    {call : PublicCall p before after}
    {again : PublicCall p.recording (PublicProfile.withEntries before one) (PublicProfile.withEntries after two)}
    {m : PublicModel p} {next : PublicModel p.recording} {seen : List (PublicObservation p.recording)}
    (valid : again.Valid p.recording m.recording next seen) {events : List (PublicDeviceEvent p.D)}
    (device : call.DeviceCalls events) (same : PublicObservation.device (seen.map PublicObservation.plain) = events)
    (polls : ∀ steps, again.IpSteps steps → call.IpSteps steps) :
    call.Valid p m next.plain (seen.map PublicObservation.plain) where
  follows := valid.follows.plain
  device := same ▸ device
  ipSteps := by
    obtain ⟨rows, listed, made⟩ := valid.ipSteps
    exact ⟨rows.map rowPlain, by rw [List.map_map]; exact polls _ listed, steps_plain made⟩
  frames := by rw [plain_links, plain_deviceLinkFrames]; exact valid.frames
  bypass := by
    intro op here
    obtain ⟨o, mem, is⟩ := List.mem_map.mp here
    cases o with
    | transmitted write =>
      cases write with
      | fromIp op => exact valid.bypass op mem
      | throughLink _ => exact nomatch is
    | _ => exact nomatch is
  read := by rw [plain_framesRead]; exact valid.read
  overLimit := by rw [plain_framesOverLimit]; exact valid.overLimit

/-- A poll that was quiet on the recording device was quiet on the device itself. -/
private theorem quiet_plain {before after : p.State} {one two : List (PublicDeviceEntry p.D)}
    {seen : List (PublicObservation p.recording)} {prior : List PublicUdpSend} {told : Prop}
    (quiet : PublicPollQuiet (PublicProfile.withEntries before one) (PublicProfile.withEntries after two) seen prior
      told) : PublicPollQuiet before after (seen.map PublicObservation.plain) prior told where
  changed := quiet.changed
  addressing := quiet.addressing
  noIpSetting := by rw [PublicObservation.plain_ipSteps]; exact quiet.noIpSetting
  linkNormal := by rw [PublicObservation.plain_linkSteps]; exact quiet.linkNormal
  commitOfRoutes ch here := by
    rw [PublicObservation.plain_ipSteps] at here
    obtain ⟨changed, timed, m, configured, reached, rest⟩ := quiet.commitOfRoutes ch here
    let state : p.State := ⟨timed.ifaceState, timed.dev.1, timed.sockets⟩
    exact ⟨changed, state, m.plain, configured, PublicReached.plain (entries := timed.dev.2) reached, rest⟩
  noUserCall := by rw [PublicObservation.plain_tcps]; exact quiet.noUserCall
  noSend := by rw [PublicObservation.plain_udps]; exact quiet.noSend
  udpCrossed := by rw [PublicObservation.plain_udps]; exact quiet.udpCrossed
  noUdpCall := by rw [PublicObservation.plain_udps]; exact quiet.noUdpCall
  heard h := quiet.heard (h.imp_right fun loud silent => loud ⟨by rw [PublicObservation.plain_tcps]; exact silent.taken,
    by rw [PublicObservation.plain_tcps]; exact silent.reports, by rw [PublicObservation.plain_udps]; exact silent.udp⟩)

/-- What the recording device refused, the device itself refused. -/
private theorem refused_plain {before after : p.State} {whole : List (PublicDeviceEntry p.D)} {call : PublicCall p before after}
    {recorded : PublicCall p.recording (PublicProfile.withEntries before []) (PublicProfile.withEntries after whole)}
    (order : call.DeviceOrder whole) : recorded.Refused → call.Refused :=
  fun ⟨_, _, _, run, refused⟩ =>
    let ⟨_, own, list, native, same⟩ := run.entries
    ⟨whole, own, order, (show whole = _ from list) ▸ native, mt same refused⟩

/-- The step of a poll of the recording device, seen on the device itself, is one the poll there made. -/
private theorem saw_plain {before after : p.State} {one two : List (PublicDeviceEntry p.D)}
    {call : PublicCall p before after} (polls : call.isPoll = true) {m : PublicModel p}
    {next : PublicModel p.recording} {seen : List (PublicObservation p.recording)}
    (kept : PublicPollKept (PublicProfile.withEntries before one) (PublicProfile.withEntries after two) seen
      m.recording call.Tells)
    (timed : PublicOnClock (p := p.recording) after.ifaceState.stack m.recording next after.ifaceState.stack.last_now)
    (rests : call.sendsFrames = true → LinkRestsOnRecord call.Refused (PublicProfile.withEntries after two) next) :
    call.Saw m next.plain (seen.map PublicObservation.plain) :=
  .poll call polls m _ _ ⟨quiet_plain kept.toPublicPollQuiet,
    by rw [PublicObservation.plain_tcps]; exact kept.tcpReports,
    by rw [PublicObservation.plain_udps]; exact kept.udpErrors,
    by rw [PublicObservation.plain_tcpSteps, PublicObservation.plain_tcps, PublicObservation.plain_ipSteps,
        PublicObservation.plain_linkSteps]; exact kept.placed,
    by rw [PublicObservation.plain_tcpSteps]; exact kept.texts⟩ ⟨timed.time, timed.link, timed.ip, timed.tcp⟩ rests

theorem PublicCall.poll_ordered {before next : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, next.toTuple)) : ∃ model seen entries calls,
    (PublicCall.poll (p := p) (before := before) timestamp answer next ran).Saw m model seen ∧
      (PublicCall.poll (p := p) (before := before) timestamp answer next ran).Ordered m model seen entries calls ∧
      PublicReached p next model := by
  obtain ⟨_, whole, _, _, _, all⟩ := poll_recorded ran
  have again := all []
  rw [List.nil_append] at again
  obtain ⟨model, seen, valid, there, quiet, timedTcp, rests⟩ := PublicCall.poll_shows (reached.recording [])
    (next := PublicProfile.withEntries next whole) again
  obtain ⟨_, frames, writes, prepared', rx, tx, events⟩ := valid.device
  obtain ⟨input, _, _, _, prepared, _⟩ := (public_poll_run_iff p.driver p.tcp p.udp before next timestamp answer).1 ran
  obtain ⟨_, _, _, _, over⟩ := poll_before_egress_recorded prepared
  obtain rfl := Library.ok_inj (prepared'.symm.trans (over []))
  obtain ⟨rxNative, rxEntries, rxList, rxOrder⟩ := rx.entries before.ifaceState.stack.link.receive_limit
  obtain ⟨txNative, txEntries, calls, txList, txOrder, shown, times, none_⟩ := tx.entries
  have list : whole = rxEntries ++ txEntries := by
    change whole = _ ++ txEntries at txList
    change _ = [] ++ rxEntries at rxList
    rw [txList, rxList, List.nil_append]
  have seenDevice : PublicObservation.device (seen.map PublicObservation.plain) =
      frames.map .received ++ (writes.map DeviceTransmitFrame.plain).map .transmitted := by
    rw [PublicObservation.plain_device, events, List.map_append, List.map_map, List.map_map, List.map_map]
    rfl
  have validPlain := valid_plain (call := .poll timestamp answer next ran) valid
    ⟨input, frames, writes.map DeviceTransmitFrame.plain, prepared, rxNative, txNative, rfl⟩ seenDevice fun _ there => by
      obtain ⟨_, own, _⟩ := poll_steps ran
      exact (own.recorded []).one there ▸ own
  obtain ⟨tick, timed, _, _, advance, _, _, path⟩ :=
    pollBeforeEgress_first_socket_phase p.driver p.tcp p.udp prepared
  have time : input.now = tick := by cases path <;> rfl
  refine ⟨model.plain, _, whole,
    frames.map (.received input.now before.ifaceState.stack.link.receive_limit) ++ [.nothing input.now] ++ calls,
    saw_plain rfl quiet timedTcp fun _ no => (rests no).imp_right (.imp_left (refused_plain again)), ⟨validPlain, again, ?_, ?_, ?_, ?_, ?_⟩, there.plain⟩
  · rw [list]; exact rxOrder.append txOrder
  · exact (list ▸ rxOrder.append txOrder : PublicDeviceOrder _ _ whole _ _).run
  · rw [List.filterMap_append, List.filterMap_append, shown, physical_of_events validPlain, seenDevice, List.map_append]
    simp only [List.filterMap_map, List.map_map]
    rw [show (PublicDeviceCall.frame ∘ PublicDeviceCall.received input.now
        before.ifaceState.stack.link.receive_limit : Slice U8 → Option (PublicPhysicalFrame p.D)) =
        some ∘ (eventFrame before.ifaceState.stack.link.receive_limit ∘ .received) from rfl,
      List.filterMap_eq_map, show [PublicDeviceCall.nothing (D := p.D) input.now].filterMap PublicDeviceCall.frame = []
        from rfl, List.append_nil]
    rfl
  · intro call here
    refine ⟨timed, ?_⟩
    have : call.now = input.now := by
      rcases List.mem_append.mp here with here | here
      · rcases List.mem_append.mp here with here | here
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; rfl
        · rw [List.mem_singleton.mp here]; rfl
      · exact times call here
    rw [this, time]; exact advance
  · intro now limit frame here
    rcases List.mem_append.mp here with here | here
    · rcases List.mem_append.mp here with here | here
      · obtain ⟨_, _, same⟩ := List.mem_map.mp here
        cases same; rfl
      · cases List.mem_singleton.mp here
    · exact (none_ _ _ _ here).elim

theorem PublicCall.pollEgress_ordered {before next : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) : ∃ model seen entries calls,
    (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran).Saw m model seen ∧
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer next ran).Ordered m model seen entries calls ∧
      PublicReached p next model := by
  obtain ⟨_, whole, _, _, _, all⟩ := poll_egress_recorded ran
  have again := all []
  rw [List.nil_append] at again
  obtain ⟨model, seen, valid, there, quiet, timedTcp, rests⟩ := PublicCall.pollEgress_shows (reached.recording [])
    (next := PublicProfile.withEntries next whole) again
  obtain ⟨eff, timed, writes, advance, tx, events⟩ := valid.device
  obtain ⟨txNative, entries, calls, list, order, shown, times, none_⟩ := tx.entries
  obtain rfl : whole = entries := list
  have seenDevice : PublicObservation.device (seen.map PublicObservation.plain) =
      (writes.map DeviceTransmitFrame.plain).map .transmitted := by
    rw [PublicObservation.plain_device, events, List.map_map, List.map_map]
    rfl
  have validPlain := valid_plain (call := .pollEgress timestamp answer next ran) valid
    ⟨eff, timed, writes.map DeviceTransmitFrame.plain, advance, txNative, rfl⟩ seenDevice fun _ there => by
      obtain ⟨_, own, _⟩ := poll_egress_steps ran
      exact (own.recorded []).one there ▸ own
  refine ⟨model.plain, _, whole, calls, saw_plain rfl quiet timedTcp fun _ no => (rests no).imp_right (.imp_left (refused_plain again)), ⟨validPlain, again, order, order.run, ?_,
    fun call here => ⟨timed, by rw [times call here]; exact advance⟩, fun _ _ _ here => (none_ _ _ _ here).elim⟩,
    there.plain⟩
  rw [shown, physical_of_events validPlain, seenDevice]
  simp only [List.map_map]
  rfl

theorem PublicCall.pollIngressSingle_ordered {before next : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, next.toTuple)) : ∃ model seen entries calls,
    (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).Saw m model seen ∧
      (PublicCall.pollIngressSingle (p := p) (before := before) timestamp answer next ran).Ordered m model seen entries
      calls ∧ PublicReached p next model := by
  obtain ⟨_, whole, _, _, _, all⟩ := poll_ingress_single_recorded ran
  have again := all []
  rw [List.nil_append] at again
  obtain ⟨model, seen, valid, there, quiet, timedTcp⟩ := PublicCall.pollIngressSingle_shows (reached.recording [])
    (next := PublicProfile.withEntries next whole) again
  obtain ⟨eff, timed, _, _, _, ready', frame, native', events⟩ := valid.device
  obtain ⟨_, _, cfg, acquiring, active, ready, _, native⟩ := ingress_single_run_iff.1 ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native'.advance.symm.trans native.advance)
  have from_ : ready'.dev = (before.dev, []) := native'.device
  obtain rfl := native'.receive.same_frame native.receive (by rw [from_, native.device])
  obtain ⟨entries, list, order⟩ := native'.receive.entries before.ifaceState.stack.link.receive_limit
  rw [from_] at list order
  obtain rfl : whole = entries := list
  have seenDevice : PublicObservation.device (seen.map PublicObservation.plain) = frame.toList.map .received := by
    rw [PublicObservation.plain_device, events, List.map_map]
    rfl
  have validPlain := valid_plain (call := .pollIngressSingle timestamp answer next ran) valid
    ⟨eff, timed, cfg, acquiring, active, ready, frame, native, rfl⟩ seenDevice fun _ there => by
      obtain ⟨_, own, _⟩ := poll_ingress_single_steps ran
      exact (own.recorded []).one there ▸ own
  refine ⟨model.plain, _, whole, _, saw_plain rfl quiet timedTcp nofun, ⟨validPlain, again, order, order.run, ?_, ?_, ?_⟩,
    there.plain⟩
  · rw [physical_of_events validPlain, seenDevice]
    cases frame <;> rfl
  · intro call here
    refine ⟨timed, ?_⟩
    cases frame <;> (rw [List.mem_singleton.mp here]; exact native.advance)
  · intro _ _ _ here
    cases frame with
    | none => cases List.mem_singleton.mp here
    | some _ => cases List.mem_singleton.mp here; rfl

/-- A step of a call that takes no device goes with no device call. -/
private theorem ordered_untouched {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (none_ : ∀ now, ¬ call.DeviceTime now) (order : call.DeviceOrder [])
    (valid : call.Valid p m next seen) : call.Ordered m next seen [] [] := by
  obtain ⟨calls, receipt⟩ := valid.deviceReceipt
  obtain ⟨rfl, same⟩ := receipt.untouched none_
  exact ⟨valid, order, same ▸ .done _, receipt⟩

/-- Every public call: the step its native code made, with every device call of its native run, in order.
`others` is the law of a call that takes no device. -/
theorem PublicCall.saw_ordered {before after : p.State} (call : PublicCall p before after) {m : PublicModel p}
    (reached : PublicReached p before m) (others : (∀ now, ¬ call.DeviceTime now) → call.StepsSaw m) :
    ∃ next seen entries calls, call.Saw m next seen ∧ call.Ordered m next seen entries calls ∧
      PublicReached p after next := by
  have untouched (none_ : ∀ now, ¬ call.DeviceTime now) (order : call.DeviceOrder []) :
      ∃ next seen entries calls, call.Saw m next seen ∧ call.Ordered m next seen entries calls ∧
        PublicReached p after next :=
    let ⟨next, seen, saw, valid, there⟩ := others none_
    ⟨next, seen, [], [], saw, ordered_untouched none_ order valid, there⟩
  cases call with
  | poll _ _ _ ran => exact PublicCall.poll_ordered reached ran
  | pollEgress _ _ _ ran => exact PublicCall.pollEgress_ordered reached ran
  | pollIngressSingle _ _ _ ran => exact PublicCall.pollIngressSingle_ordered reached ran
  | _ => exact untouched (fun _ no => no) rfl

/-- The same with a step that is not said to be the one the code made: `others` need not say it. -/
theorem PublicCall.ordered {before after : p.State} (call : PublicCall p before after) {m : PublicModel p}
    (reached : PublicReached p before m) (others : (∀ now, ¬ call.DeviceTime now) → call.Steps m) :
    ∃ next seen entries calls, call.Ordered m next seen entries calls ∧ PublicReached p after next := by
  by_cases none_ : (∀ now, ¬ call.DeviceTime now) ∧ call.DeviceOrder []
  · obtain ⟨next, seen, valid, there⟩ := others none_.1
    exact ⟨next, seen, [], [], ordered_untouched none_.1 none_.2 valid, there⟩
  cases call with
  | poll _ _ _ ran => exact
    let ⟨next, seen, entries, calls, _, ordered, there⟩ := PublicCall.poll_ordered reached ran
    ⟨next, seen, entries, calls, ordered, there⟩
  | pollEgress _ _ _ ran => exact
    let ⟨next, seen, entries, calls, _, ordered, there⟩ := PublicCall.pollEgress_ordered reached ran
    ⟨next, seen, entries, calls, ordered, there⟩
  | pollIngressSingle _ _ _ ran =>
    exact
    let ⟨next, seen, entries, calls, _, ordered, there⟩ := PublicCall.pollIngressSingle_ordered reached ran
    ⟨next, seen, entries, calls, ordered, there⟩
  | _ => exact (none_ ⟨fun _ no => no, rfl⟩).elim

#print axioms PublicCall.deviceOrder
#print axioms PublicCall.saw_ordered
#print axioms PublicCall.ordered

end StackGlue.Poll
