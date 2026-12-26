import StackProofs.Top.Accept.FinalStands

/-! # OPEN: three arms of `Late` in a poll in which the device refused a frame

NOT PROVED. `CallRan.lateRefused` (`LateRefused.lean`) is the field `late` of `PollDoes` for such a poll, by the arms of `Late`.
These are the arms it does not prove, each an arm as the text has it:

* `link_late`: FALSE AS TYPED. `recordsSeen` never holds Link's `deferred`, since the stack does not tell Link that the
  device refused a frame, and without it `NdLate` counts a solicitation that was due and could not go. The arm is to be stated
  for records that end such a poll with `deferred`; what later polls then ask of that record is not proved.
* `time_wait_over`: waits for the proofs of `Tcp::run_timers`. The poll calls it when the device refused a frame
  of Link or IP, so that TIME-WAIT ends then too (`tcp_ends_device_full.rs`).
* `user_timeout_over`: waits for the same proofs, and is FALSE OF THE CODE: a listener's half-open
  connection past its user timeout stays open while the device is full.

Nothing else is in this file. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {crossed : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
  {nm : fictionet_interface_streams.tcp.TcpName}

theorem link_late (c : CallRan codeOffsets s n call m next seen crossed calls items g r step)
    (sending : sends step.call = true) (refused : step.refused ≠ []) :
    ¬ LinkNow s (r.and (recordsSeen seen items)) fun q => NdLate s step.noRoom q (msOf step.now) := sorry

theorem time_wait_over (c : CallRan codeOffsets s n call m next seen crossed calls items g r step)
    (sending : sends step.call = true) (refused : step.refused ≠ []) :
    ¬ ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ timeWait c.agreed (proj (entries log)) = true ∧
        twAnchor c.agreed (proj (entries log)) + 2 * mslMs + 2 ≤ msOf step.now := sorry

theorem user_timeout_over (c : CallRan codeOffsets s n call m next seen crossed calls items g r step)
    (sending : sends step.call = true) (refused : step.refused ≠ []) :
    ¬ ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧
        userTimeoutExpiredAt c.agreed (entries log) (msOf step.now - 2) = true := sorry

end StackAccept.FinalOpen
