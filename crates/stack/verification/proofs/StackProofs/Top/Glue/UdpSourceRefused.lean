import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.UdpStackHolds
import UdpLayer.Top.BootstrapSend

/-! # Whether the source of a datagram is refused when it is sent

0.0.0.0, named under the socket's permission, goes to the limited broadcast address alone
(RFC 1122 3.2.1.3 (a)). Any other source goes when the stack holds it (`udpStackHolds`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Whether the stack refuses the source and the check `ends` of a datagram to `remote`, from a socket
with the permission `bootstrap`. -/
def udpSourceRefused {R MB : Usize} (st : stackOn! lm R MB) (bootstrap : Bootstrap)
    (remote : addresses.Address) (ends : addresses.Address × SourceCheck) : Result Bool :=
  match ends.2 with
  | .Unspecified => do
    let boots ← bootstrap_send bootstrap ends.1 remote
    ok (¬ boots)
  | _ => sockets.udp_calls.unheld lm.mem st ends.1

variable {R MB : Usize} {st : stackOn! lm R MB} {bootstrap : Bootstrap}
  {remote : addresses.Address} {ends : addresses.Address × SourceCheck}

/-- A source that is not 0.0.0.0 under the permission is judged by the stack's addresses. -/
theorem udpSourceRefused_named (named : ends.2 ≠ .Unspecified) :
    udpSourceRefused st bootstrap remote ends = sockets.udp_calls.unheld lm.mem st ends.1 := by
  unfold udpSourceRefused
  split
  · rename_i zero; exact absurd zero named
  · rfl

/-- 0.0.0.0 under the permission is judged by the remote. -/
theorem udpSourceRefused_zero (zero : ends.2 = .Unspecified) :
    udpSourceRefused st bootstrap remote ends = ok (!UdpLayerRfc.bootSendOf bootstrap ends.1 remote) := by
  simp [udpSourceRefused, zero, UdpLayerRfc.bootstrap_send_eq]

theorem udpSource_goes (named : ends.2 ≠ .Unspecified) (holds : udpStackHolds st ends.1 = true) :
    udpSourceRefused st bootstrap remote ends = ok false :=
  (udpSourceRefused_named named).trans (unheld_of_udpStackHolds holds)

/-- A source that goes is held, or is 0.0.0.0 under the permission. -/
theorem udpSource_held (goes : udpSourceRefused st bootstrap remote ends = ok false) :
    ends.2 = .Unspecified ∨ udpStackHolds st ends.1 = true := by
  by_cases zero : ends.2 = .Unspecified
  · exact .inl zero
  · exact .inr (udpStackHolds_of_unheld ((udpSourceRefused_named zero).symm.trans goes))

/-- 0.0.0.0 goes to the limited broadcast address alone, under the permission. -/
theorem udpSource_boots (goes : udpSourceRefused st bootstrap remote ends = ok false) (zero : ends.2 = .Unspecified) :
    UdpLayerRfc.bootSendOf bootstrap ends.1 remote = true := by
  simpa using Library.ok_inj ((udpSourceRefused_zero zero).symm.trans goes)

theorem udpSourceRefused_returns (source : ∃ u, sockets.udp_calls.unheld lm.mem st ends.1 = ok u) :
    ∃ refused, udpSourceRefused st bootstrap remote ends = ok refused := by
  by_cases zero : ends.2 = .Unspecified
  · exact ⟨_, udpSourceRefused_zero zero⟩
  · exact source.imp fun _ judged => (udpSourceRefused_named zero).trans judged

end StackGlue.Poll
