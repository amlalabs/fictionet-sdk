import DhcpClientObligations
import DhcpEngineSpec.AdapterPreservation
import DhcpClientWitness

/-! # The adapter theorems for the translated client

`DhcpEngineSpec.AdapterPreservation.client_receive_preserves`,
`client_command_refused` and
`client_send_preserves` instantiated for the translated client (`engine
enc c`, the Rust client with the capacities of `c`). Their `supported`
premise comes from `ClientConfig.Fits` (`engine_supports`), and their
`admitted` premise from the adapter itself (a received message is the
reading of a deliverable payload, `receive_sound`) and the machine domain
of the counters, which is all that remains as a premise. A receive and a
drain are enabled at every reachable state, so neither theorem has an
enabled premise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

open DhcpEngineSpec (ClientTransition)
open DhcpEngineSpec.AdapterPreservation (clientReceive clientEncode)

/-- A payload the translated adapter accepts, at a reachable state whose
counters are within the machine domain, is taken by the engine: an
observation, and an allowed transition on the message it decodes. -/
theorem engine_receive_preserves {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) {c : DhcpEngineSpec.ClientConfig}
    (sound : c.Sound)
    (fits : c.Fits) {r st payload observation after}
    (reachable : (engine enc c).Reachable c r st)
    (within : ∀ m, SpecWithin ((engine enc c).view st) (.receive m))
    (result : clientReceive (engine enc c) r st payload = some (observation, after)) :
    ∃ m w o, DhcpEngineSpec.Interface.Deliverable payload w ∧
      DhcpEngineSpec.Interface.ofWire w = some m ∧ observation = some o ∧
      ClientTransition c r ((engine enc c).view st) (.receive m) o
        ((engine enc c).view after) :=
  DhcpEngineSpec.AdapterPreservation.client_receive_preserves (client_obligations hcodec c) sound
    (engine_supports sound fits) reachable
    (fun m hm => ⟨within m, payload, (client_obligations hcodec c).receiveSound payload m hm⟩)
    result

/-- The refusal side, for the actions the spec refuses: a command whose
data fits, at a reachable state within the machine domain, with no
allowed transition, is refused by the engine (no observation), the state
the client stands for is unchanged, and the state after it is reachable. -/
theorem engine_command_refused {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) {c : DhcpEngineSpec.ClientConfig}
    (sound : c.Sound)
    (fits : c.Fits) {r st} {k : DhcpEngineSpec.ClientCommand}
    (reachable : (engine enc c).Reachable c r st)
    (within : SpecWithin ((engine enc c).view st) (.command k))
    (fitsCommand : (DhcpEngineSpec.ClientAction.command k).Fits c)
    (disabled : ¬ ∃ o t, ClientTransition c r ((engine enc c).view st) (.command k) o t) :
    ((engine enc c).step r st (.command k)).1 = none ∧
      (engine enc c).view ((engine enc c).step r st (.command k)).2 = (engine enc c).view st ∧
      (engine enc c).Reachable c r ((engine enc c).step r st (.command k)).2 :=
  DhcpEngineSpec.AdapterPreservation.client_command_refused (client_obligations hcodec c) sound
    (engine_supports sound fits) reachable ⟨within, fitsCommand⟩ disabled

/-- A datagram the translated adapter sends after a drain comes from the
drained send, from a reachable state whose counters are within the
machine domain. -/
theorem engine_send_preserves {dec : Dhcp.Interface.Decoder} {enc : Dhcp.Interface.Encoder}
    (hcodec : Dhcp.Interface.CodecObligations dec enc) {c : DhcpEngineSpec.ClientConfig}
    (sound : c.Sound)
    (fits : c.Fits) {r st datagram} (reachable : (engine enc c).Reachable c r st)
    (within : SpecWithin ((engine enc c).view st) .drain)
    (emitted : clientEncode (engine enc c) ((engine enc c).step r st .drain).1 = some datagram) :
    ∃ x, ClientTransition c r ((engine enc c).view st) .drain (.output (some (.send x)))
      ((engine enc c).view ((engine enc c).step r st .drain).2) ∧
      DhcpEngineSpec.Interface.ClientDatagram x.message x.dest datagram :=
  DhcpEngineSpec.AdapterPreservation.client_send_preserves (client_obligations hcodec c) sound
    (engine_supports sound fits) reachable ⟨within, trivial⟩ emitted

/-- `engine_command_refused` has instances: with the model encoder and
the example configuration, at the released, STOPPED client that witness
run 7 reaches from the client's start, `command renewEarly` meets every
premise (`Witness.renew_refused`), so it is refused, the view stays
`w13`, and the state after the refusal is reachable. -/
theorem engine_command_refused_instance :
    ∃ st, (engine Dhcp.Interface.modelEncoder DhcpEngineSpec.Satisfiable.exampleClient).Reachable
        DhcpEngineSpec.Satisfiable.exampleClient DhcpEngineSpec.Satisfiable.exampleEntropy st ∧
      (engine Dhcp.Interface.modelEncoder DhcpEngineSpec.Satisfiable.exampleClient).view st =
        Witness.w13 ∧
      ((engine Dhcp.Interface.modelEncoder DhcpEngineSpec.Satisfiable.exampleClient).step
        DhcpEngineSpec.Satisfiable.exampleEntropy st (.command .renewEarly)).1 = none ∧
      (engine Dhcp.Interface.modelEncoder DhcpEngineSpec.Satisfiable.exampleClient).view
        ((engine Dhcp.Interface.modelEncoder DhcpEngineSpec.Satisfiable.exampleClient).step
          DhcpEngineSpec.Satisfiable.exampleEntropy st (.command .renewEarly)).2 = Witness.w13 ∧
      (engine Dhcp.Interface.modelEncoder DhcpEngineSpec.Satisfiable.exampleClient).Reachable
        DhcpEngineSpec.Satisfiable.exampleClient DhcpEngineSpec.Satisfiable.exampleEntropy
        ((engine Dhcp.Interface.modelEncoder DhcpEngineSpec.Satisfiable.exampleClient).step
          DhcpEngineSpec.Satisfiable.exampleEntropy st (.command .renewEarly)).2 := by
  obtain ⟨s13, hreach13, hv13, hadm, hdis, -, -, -⟩ :=
    Witness.renew_refused Dhcp.Interface.modelEncoder
  have h := engine_command_refused DhcpEngineSpec.Satisfiable.codec_obligations
    DhcpEngineSpec.Satisfiable.exampleClient_sound Examples.example_fits hreach13 hadm.1 hadm.2
    (fun ⟨o, t, ht⟩ => hdis o t (hv13 ▸ ht))
  exact ⟨some s13, hreach13, hv13, h.1, h.2.1.trans hv13, h.2.2⟩

end DhcpClient

#print axioms DhcpClient.engine_receive_preserves
#print axioms DhcpClient.engine_command_refused
#print axioms DhcpClient.engine_send_preserves
#print axioms DhcpClient.engine_command_refused_instance
