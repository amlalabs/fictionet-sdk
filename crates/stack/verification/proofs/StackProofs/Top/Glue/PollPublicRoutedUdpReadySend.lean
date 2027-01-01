import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative

/-! Retain the exact returned ordinary UDP queue after a public send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The existing UDP enqueue event for the exact ready packet. -/
def nativeReadyTake (facts : Udp.Host.Facts) (c : Cfg)
    (q : RunWithConfig) (packet : Udp.Host.PendingSend) : RetainedUdpEvent :=
  .configured (.pull (.base (.ordinary
    (.take ((effectiveConfigFacts facts c q.live).sendFacts q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request packet.reportedSource packet.slot))))

/-- Native enqueue evidence determines the next model state without assuming a
run extension or identifying the public socket action with a UDP layer call. -/
theorem nativeReadyTake_step {facts : Udp.Host.Facts} {c : Cfg}
    {q : RunWithConfig} {packet : Udp.Host.PendingSend}
    (agrees : q.res.agrees) (ready : packet.resolution = .ready) (fresh : packet.ended = false)
    (allowed : ∃ out, Udp.Host.SendAllowed ((effectiveConfigFacts facts c q.live).sendFacts
      q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request (.sent out packet.reportedSource))
    (room : q.res.udp.sockets.Holds packet.slot
      (Udp.Host.paddedOptionLen packet.request.destination.isV4 packet.request.options.length + packet.request.data.length)) :
    RetainedUdpEvent.step facts c q (nativeReadyTake facts c q packet)
      { q with res := { udp := { q.res.udp with sending := q.res.udp.sending ++ [packet.taken] },
                        pending := q.res.pending ++ [packet] } } := by
  have exactPacket : packet = ⟨packet.request, packet.reportedSource, packet.slot, .ready, false⟩ := by
    cases packet
    simp_all
  have exactTaken : packet.taken = ⟨packet.request, packet.reportedSource, packet.slot, false⟩ := by
    cases packet
    simp_all [Udp.Host.PendingSend.taken]
  exact ⟨rfl, agrees, by
    change (q.res.pending ++ [packet]).map Udp.Host.PendingSend.taken =
      q.res.udp.sending ++ [packet.taken]
    rw [List.map_append, agrees]
    rfl,
    rfl, Udp.Host.runStep_take_iff.mpr ⟨allowed, room, rfl, by rw [exactTaken], rfl, rfl, rfl⟩,
    by change q.res.pending ++ [packet] = _; rw [← exactPacket]⟩

end StackGlue.Poll
