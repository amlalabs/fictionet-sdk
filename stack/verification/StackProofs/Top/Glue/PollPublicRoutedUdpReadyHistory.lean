import StackProofs.Top.Glue.PollPublicRoutedUdpReadySend

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- A packet's existing acceptance supplies its encoding, while the native
configuration supplies the actual source, source check and current fit. -/
theorem RetainedSendOf.current_ordinary_acceptance
    {cfg : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {packet : Udp.Host.PendingSend}
    (queued : RetainedSendOf cfg ports boots pay m packet)
    (nonzero : (toAddress m.local).zero = false)
    (localAddress : toAddress m.local ∈ hostAddressesOf cfg)
    (source : Udp.Host.sendSource (sendFactsOf cfg ports boots packet.request) packet.request =
      some (toAddress m.local))
    (fits : Udp.Host.SendFits (sendFactsOf cfg ports boots packet.request) packet.request) :
    packet.ended = false ∧ ∃ out,
      Udp.Host.SendAllowed (sendFactsOf cfg ports boots packet.request)
        packet.request (.sent out packet.reportedSource) := by
  obtain ⟨acceptedFacts, _, accepted, _, sameWire⟩ := queued.accepted.accepted
  obtain ⟨group, fresh⟩ : (toAddress m.local).groupAddress = false ∧ packet.taken.ended = false := by
    rcases accepted.originSpec with ⟨_, _, zero, _⟩ | ⟨_, group, fresh⟩
    · rw [nonzero] at zero
      cases zero
    · exact ⟨group, fresh⟩
  obtain ⟨out, allowed, _⟩ :=
    current_rfc_replay_ordinaryCurrent_send accepted sameWire nonzero group fresh localAddress source rfl fits
  exact ⟨fresh, out, by rw [show packet.reportedSource = some (toAddress m.local) from queued.reported]; exact allowed⟩

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

#print axioms RetainedSendOf.current_ordinary_acceptance
end StackGlue.Poll
