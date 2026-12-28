import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative
import UdpLayer.Lemmas.Sim.Bind

/-! # Ordinary ready UDP send behind a queued cold wildcard: the full state

Carries `ColdWildcardTableState` over a successful public
`UdpSockets.send_slice` of an ordinary ready packet. The caller gives the
enqueue's `rfc/udp` run and history and the state that run reaches
(`UdpReadyEnqueueReadback`); the table, queue, and tag facts come from the
native call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The state after the enqueue of one exact packet: pending and sending gain
it at the end and every other part is as it was. -/
structure UdpReadyEnqueueReadback (q q' : RunWithConfig) (packet : Udp.Host.PendingSend) : Prop where
  live : q'.live = q.live
  ports : q'.res.udp.host.ports = q.res.udp.host.ports
  bootstrap : q'.res.udp.host.bootstrap = q.res.udp.host.bootstrap
  held : q'.res.udp.host.held = q.res.udp.host.held
  sent : q'.res.udp.host.sent = q.res.udp.host.sent
  errors : q'.res.udp.errors = q.res.udp.errors
  ephemeralBinds : q'.res.udp.ephemeralBinds = q.res.udp.ephemeralBinds
  sending : q'.res.udp.sending = q.res.udp.sending ++ [packet.taken]
  pending : q'.res.pending = q.res.pending ++ [packet]

/-- The reached state is the old one with `packet` queued last. -/
theorem UdpReadyEnqueueReadback.eq {q q' : RunWithConfig} {packet : Udp.Host.PendingSend}
    (r : UdpReadyEnqueueReadback q q' packet) :
    q' = { q with res := { udp := { q.res.udp with sending := q.res.udp.sending ++ [packet.taken] },
                           pending := q.res.pending ++ [packet] } } := by
  obtain ⟨⟨⟨⟨_, _, _, _⟩, _, _, _⟩, _⟩, _⟩ := q
  obtain ⟨⟨⟨⟨_, _, _, _⟩, _, _, _⟩, _⟩, _⟩ := q'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := r
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rfl

theorem pendingAtRow_append_one (i slot : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (packet : Udp.Host.PendingSend) :
    pendingAtRow i (tagged ++ [(slot, packet)]) =
      if i = slot then pendingAtRow i tagged ++ [packet] else pendingAtRow i tagged := by
  simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  by_cases h : i = slot
  · simp [h]
  · simp [h, Ne.symm h]

#print axioms UdpReadyEnqueueReadback.eq
end StackGlue.Poll
