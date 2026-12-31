import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Glue.PollAskedFor
import StackProofs.Top.Glue.PollAsksCall
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollReturnsTcpTablePolls
import StackProofs.Top.Glue.PollRxDeviceTraceUnique

/-! # What the refused lengths of a step are of

Only `poll` and `poll_egress` ask for room, in their egress loop, and the call read its frames before that. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

/-- **Each refused length of a step** is of a frame `AskedFor` tells of, in the call as it runs over the recording
device. -/
theorem refused_asked_for (reached : PublicReached p before m) {call : PublicCall p before after} {step : Step}
    (shown : RunStepOf call step) :
    ∀ len ∈ step.refused, AskedFor p.recording (PublicProfile.withEntries before []) m.recording step.read len := by
  obtain ⟨entries, calls, order, native, read, -, refused⟩ := shown.run
  suffices asked : AllAskedFor p.recording (PublicProfile.withEntries before []) m.recording step.read entries by
    intro len here
    rw [refused] at here
    obtain ⟨made, inside, is⟩ := List.mem_filterMap.mp here
    cases made with
    | noRoom now len =>
      cases is
      exact asked (now, len) (by rw [native.asks]; exact List.mem_filterMap.mpr ⟨_, inside, rfl⟩)
    | _ => cases is
  have start := reached.recording []
  cases call with
  | poll timestamp answer _ ran =>
    obtain ⟨input, frames, _, _, sends, prepared, trace, rxOrder, sendOrder, _, _, own⟩ :=
      PublicCall.poll_asks ran 0#usize
    obtain rfl := order.unique own
    have given (frame) (here : frame ∈ frames) : frame.val ∈ step.read := by
      rw [read, (deviceLists_unique native (rxOrder.append sendOrder)).1]
      exact List.mem_filterMap.mpr ⟨.received input.now 0#usize frame, by simp [here], rfl⟩
    obtain ⟨input', mid, _, _, prepared', loop, _, _, _, last⟩ :=
      (public_poll_run_iff (recordingDevice p.driver) p.tcp p.udp (before.recorded []) _ timestamp answer).1 own
    obtain ⟨_, _, _, _, entered⟩ := poll_before_egress_recorded prepared
    obtain rfl := Library.ok_inj ((entered []).symm.trans prepared')
    obtain ⟨_, next, _, _, saw, ⟨synced, _⟩, _⟩ :=
      public_poll_before_egress_ran (public_poll_step_laws p.recording) prepared' start
    obtain ⟨frames', trace', took⟩ := saw.device
    obtain ⟨plain, _, list, rxOrder'⟩ := trace'.entries 0#usize
    obtain ⟨rfl, -⟩ := plain.unique trace
    obtain ⟨_, _, -, polled, -⟩ := poll_before_egress_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries
      start.lower.maxTime start.lower.timeRead prepared'
    have held := (polled.numbers p.storage.tcpLayer).holders
    have point : LoopPoint p.recording (PublicProfile.withEntries before []) m.recording step.read _ next :=
      ⟨synced, ⟨_, _, { saw with
        device := fun frame here => by
          rw [took] at here
          obtain ⟨_, inside, same⟩ := List.mem_map.mp here
          cases same; exact given frame inside
        quiet := saw.quiet.tells fun _ => trivial }⟩,
        ⟨held.back, held.forth, held.count⟩⟩
    have done := point.loop (fun ask here => ?_) (by
      obtain ⟨kept, selected, _⟩ := pollBeforeEgress_medium_and_isIp prepared
      exact selected.trans (congrArg _ kept.symm)) loop
    · rw [last] at done; exact done
    · rw [list, List.nil_append, rxOrder'.asks] at here
      simp [List.filterMap_append, List.filterMap_map] at here
  | pollEgress timestamp answer _ ran =>
    obtain ⟨_, _, _, _, _, entry, mid, _, _, run⟩ := (standalone_egress_run_iff (recordingDevice p.driver) p.tcp p.udp
      (start := PublicProfile.withEntries before []) (out := PublicProfile.withEntries after entries)).1 order
    obtain ⟨_, next, _, _, saw, ⟨synced, _⟩, _⟩ :=
      public_standalone_egress_entered (public_poll_step_laws p.recording) start run
    have held := ((start.egress_entered_polled run).1.numbers p.storage.tcpLayer).holders
    have point : LoopPoint p.recording (PublicProfile.withEntries before []) m.recording step.read entry next :=
      ⟨synced, ⟨_, _, { saw with
        device := fun frame here => by rw [saw.device.1] at here; cases here
        quiet := saw.quiet.tells fun _ => trivial }⟩,
        ⟨held.back, held.forth, held.count⟩⟩
    have done := point.loop (fun ask here => by rw [run.device] at here; cases here)
      (public_is_ip_medium run.medium) run.loop
    have last := congrArg (·.dev) run.final
    rw [← last] at done
    exact done
  | pollIngressSingle timestamp answer _ ran =>
    obtain ⟨_, _, _, _, _, _, frame, _, _, single, own⟩ := PublicCall.pollIngressSingle_asks ran 0#usize
    obtain rfl := order.unique own
    intro ask here
    rw [single.asks] at here
    cases frame <;> cases here
  | _ => cases order; exact fun _ here => nomatch here

#print axioms refused_asked_for

end StackAccept
