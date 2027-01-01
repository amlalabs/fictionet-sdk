import StackProofs.Top.Glue.PollAsksBound
import StackProofs.Top.Glue.PollAsksPoll

/-! # A public call asks for no more than the longest frame of the interface

The list is the one the native code of the call leaves on the recording device
(`PublicCall.DeviceOrder`). Only `poll` and `poll_egress` ask for room, and only in their egress loop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

private theorem poll_asks_bound (reached : PublicReached p before m) {timestamp : fictionet_core.Time} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) : ∃ entries, AskedAtMost m.base.frameMost entries ∧
      (PublicCall.poll (p := p) (before := before) timestamp answer after ran).DeviceOrder entries := by
  obtain ⟨input, mid, changed, swept, prepared, loop, sweep, result, sameIface, sameDev⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp before after timestamp answer).1 ran
  obtain ⟨_, next, _, _, saw, ⟨synced, _⟩, _⟩ := public_poll_before_egress_ran (public_poll_step_laws p) prepared reached
  have medium : input.isIp = isIpMediumBool input.state.ifaceState.stack.link.medium := by
    obtain ⟨kept, selected, _⟩ := pollBeforeEgress_medium_and_isIp prepared
    rw [kept]; exact selected
  obtain ⟨more, _, _, bound, looped⟩ := saw.there.loop_asks synced medium loop
  rw [saw.follows.base] at bound
  obtain ⟨entries, _, _, _, entered⟩ := poll_before_egress_recorded prepared
  have first := entered []
  rw [List.nil_append] at first
  obtain ⟨_, trace, _⟩ := poll_before_egress_observes_rx (recordingDevice p.driver) p.tcp p.udp first
  obtain ⟨_, rx, list, order⟩ := trace.entries 0#usize
  obtain rfl : entries = rx := list
  have none_ : AskedAtMost m.base.frameMost entries := fun ask here => by
    rw [order.asks, List.filterMap_append, List.filterMap_map] at here
    rcases List.mem_append.mp here with here | here
    · obtain ⟨_, _, no⟩ := List.mem_filterMap.mp here; cases no
    · cases here
  exact ⟨entries ++ more, none_.append bound,
    (public_poll_run_iff (recordingDevice p.driver) p.tcp p.udp (before.recorded []) (after.recorded (entries ++ more))
      timestamp answer).2 ⟨input.recorded entries, mid.recorded (entries ++ more), changed, swept, first,
        looped entries, sweep, result, sameIface, congrArg (·, entries ++ more) sameDev⟩⟩

private theorem poll_egress_asks_bound (reached : PublicReached p before m) {timestamp : fictionet_core.Time}
    {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : ∃ entries, AskedAtMost m.base.frameMost entries ∧
      (PublicCall.pollEgress (p := p) (before := before) timestamp answer after ran).DeviceOrder entries := by
  obtain ⟨eff, timed, cfg, synced_, isIp, entry, mid, changed, swept, run⟩ :=
    (standalone_egress_run_iff p.driver p.tcp p.udp).1 ran
  obtain ⟨_, next, _, _, saw, ⟨synced, _⟩, _⟩ := public_standalone_egress_entered (public_poll_step_laws p) reached run
  obtain ⟨entries, _, _, bound, looped⟩ := saw.there.loop_asks synced (public_is_ip_medium run.medium) run.loop
  rw [saw.follows.base] at bound
  have again := looped []
  rw [List.nil_append] at again
  exact ⟨entries, bound, (standalone_egress_run_iff (recordingDevice p.driver) p.tcp p.udp (start := before.recorded [])
    (out := after.recorded entries)).2 ⟨eff, timed, cfg, synced_, isIp, entry.recorded [], mid.recorded entries, changed,
      swept, run.advance, run.routes, run.entered, congrArg (·, []) run.device, run.medium, again, run.sweep, run.answer,
      by rw [run.final]⟩⟩

/-- **No public call asks its device for more than the longest frame of the interface.** -/
theorem PublicCall.DeviceOrder.asked (reached : PublicReached p before m) {call : PublicCall p before after}
    {entries : List (PublicDeviceEntry p.D)} (order : call.DeviceOrder entries) :
    AskedAtMost m.base.frameMost entries := by
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨_, bound, own⟩ := poll_asks_bound reached ran
    exact order.unique own ▸ bound
  | pollEgress _ _ _ ran =>
    obtain ⟨_, bound, own⟩ := poll_egress_asks_bound reached ran
    exact order.unique own ▸ bound
  | pollIngressSingle timestamp answer _ ran =>
    obtain ⟨_, _, _, _, _, _, frame, entries', _, native, own⟩ := poll_ingress_single_asks ran 0#usize
    obtain rfl := order.unique (call := .pollIngressSingle timestamp answer _ ran) own
    intro ask here
    rw [native.asks] at here
    cases frame <;> cases here
  | _ => cases order; exact .nil

#print axioms PublicCall.DeviceOrder.asked

end StackGlue.Poll
