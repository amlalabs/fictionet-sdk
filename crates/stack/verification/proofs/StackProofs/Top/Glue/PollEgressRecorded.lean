import StackProofs.Top.Glue.PollEgressEnd
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderRecord

/-! # A state of the egress loop with the list of the recording device -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

/-- The state with this list beside the device. -/
abbrev EgressState.recorded (state : State) (entries : List (PublicDeviceEntry D)) :
    EgressState lm im (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr :=
  ⟨state.ifaceState, (state.dev, entries), state.sockets⟩

/-- What a round leaves, with this list beside the device. -/
abbrev EgressAdvance.recorded (entries : List (PublicDeviceEntry D)) : EgressAdvance State →
    EgressAdvance (EgressState lm im (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr)
  | .next state changed => .next (state.recorded entries) changed
  | .stop state changed ended => .stop (state.recorded entries) changed ended

/-- The device a round leaves. -/
abbrev EgressAdvance.dev : EgressAdvance State → D
  | .next state _ | .stop state _ _ => state.dev

/-- The end of a phase is settled the same way with a list beside the device. -/
theorem EgressEnd.settle_recorded {mid out : State} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
    (run : ended.settle tcp udp mid marked = ok (answer, out)) (l : List (PublicDeviceEntry D)) :
    ended.settle tcp udp (mid.recorded l) marked = ok (answer, out.recorded l) := by
  cases ended with
  | again => cases Library.ok_inj run; rfl
  | full | quiet =>
    obtain ⟨_, ran, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    simp only [EgressEnd.settle, EgressState.recorded, ran, Std.bind_ok]
  | spent =>
    obtain ⟨⟨⟨_, goes⟩, _, _⟩, quiet, run⟩ := Library.bind_ok_inv run
    cases goes with
    | true =>
      cases Library.ok_inj run
      simp only [EgressEnd.settle, EgressState.recorded, quiet, Std.bind_ok, ↓reduceIte]
    | false =>
      obtain ⟨_, full, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      simp only [EgressEnd.settle, EgressState.recorded, quiet, full, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

end StackGlue.Poll
