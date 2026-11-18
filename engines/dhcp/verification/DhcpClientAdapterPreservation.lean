import DhcpClientObligations
import DhcpEngineSpec.AdapterPreservation

/-! # The adapter theorems for the translated client

`DhcpEngineSpec.AdapterPreservation.client_receive_preserves`,
`client_receive_refused` and
`client_send_preserves` instantiated for the translated client (`engine
enc c`, the Rust client with the capacities of `c`). Their `supported`
premise comes from `ClientConfig.Fits` (`engine_supports`), and their
`admitted` premise from the adapter itself (a received message is the
reading of a deliverable payload, `receive_sound`) and the machine domain
of the counters, which is all that remains as a premise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

open DhcpEngineSpec (ClientTransition)
open DhcpEngineSpec.AdapterPreservation (clientReceive clientEncode)

/-- A payload the translated adapter accepts takes an allowed engine
transition on the message it decodes, from a reachable state whose
counters are within the machine domain. -/
theorem engine_receive_preserves {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) {c : DhcpEngineSpec.ClientConfig}
    (sound : c.Sound)
    (fits : c.Fits) {r st payload observation after}
    (reachable : (engine enc c).Reachable c r st)
    (within : ∀ m, SpecWithin ((engine enc c).view st) (.receive m))
    (enabled : ∀ m, (engine enc c).receive payload = some m →
      ∃ o t, ClientTransition c r ((engine enc c).view st) (.receive m) o t)
    (result : clientReceive (engine enc c) r st payload = some (observation, after)) :
    ∃ m w o, DhcpEngineSpec.Interface.Deliverable payload w ∧
      DhcpEngineSpec.Interface.ofWire w = some m ∧ observation = some o ∧
      ClientTransition c r ((engine enc c).view st) (.receive m) o
        ((engine enc c).view after) :=
  DhcpEngineSpec.AdapterPreservation.client_receive_preserves (client_obligations hcodec c) sound
    (engine_supports sound fits) reachable
    (fun m hm => ⟨within m, payload, (client_obligations hcodec c).receiveSound payload m hm⟩)
    enabled
    result

/-- The other side: a payload the translated adapter accepts whose message
has no allowed transition, from a reachable state whose counters are
within the machine domain, is refused by the engine (no observation), and
the state the client stands for is unchanged. -/
theorem engine_receive_refused {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) {c : DhcpEngineSpec.ClientConfig}
    (sound : c.Sound)
    (fits : c.Fits) {r st payload observation after}
    (reachable : (engine enc c).Reachable c r st)
    (within : ∀ m, SpecWithin ((engine enc c).view st) (.receive m))
    (disabled : ∀ m, (engine enc c).receive payload = some m →
      ¬ ∃ o t, ClientTransition c r ((engine enc c).view st) (.receive m) o t)
    (result : clientReceive (engine enc c) r st payload = some (observation, after)) :
    ∃ m w, DhcpEngineSpec.Interface.Deliverable payload w ∧
      DhcpEngineSpec.Interface.ofWire w = some m ∧ observation = none ∧
      (engine enc c).view after = (engine enc c).view st :=
  DhcpEngineSpec.AdapterPreservation.client_receive_refused (client_obligations hcodec c) sound
    (engine_supports sound fits) reachable
    (fun m hm => ⟨within m, payload, (client_obligations hcodec c).receiveSound payload m hm⟩)
    disabled
    result

/-- A datagram the translated adapter sends after a drain comes from the
drained send, from a reachable state whose counters are within the
machine domain. -/
theorem engine_send_preserves {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) {c : DhcpEngineSpec.ClientConfig}
    (sound : c.Sound)
    (fits : c.Fits) {r st datagram} (reachable : (engine enc c).Reachable c r st)
    (within : SpecWithin ((engine enc c).view st) .drain)
    (enabled : ∃ o t, ClientTransition c r ((engine enc c).view st) .drain o t)
    (emitted : clientEncode (engine enc c) ((engine enc c).step r st .drain).1 = some datagram) :
    ∃ x, ClientTransition c r ((engine enc c).view st) .drain (.output (some (.send x)))
      ((engine enc c).view ((engine enc c).step r st .drain).2) ∧
      DhcpEngineSpec.Interface.ClientDatagram x.message x.dest datagram :=
  DhcpEngineSpec.AdapterPreservation.client_send_preserves (client_obligations hcodec c) sound
    (engine_supports sound fits) reachable ⟨within, trivial⟩ enabled emitted

end DhcpClient

#print axioms DhcpClient.engine_receive_preserves
#print axioms DhcpClient.engine_receive_refused
#print axioms DhcpClient.engine_send_preserves
