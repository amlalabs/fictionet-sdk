import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import UdpLayer.Top.ReceiveOldest

/-! # Each socket's ring holds what waits on its port, with every accepted SEND

The state with the public sends has the layer's `PortQueues`, so the layer's facts of a RECEIVE and of the count and
the octets a socket reports hold of it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : Udp UM U P Rows Addr}
  {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
  {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
  {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}

theorem PublicSourceBody.port_queues (body : PublicSourceBody mem c s q ups n tagged entries lookups refusal) :
    PortQueues mem c s.rows n (handlePort ups) q.udp.host where
  count := body.count
  socket i sock inside row := ⟨(body.fifo i sock inside row).handle, (body.fifo i sock inside row).rx⟩
  empty i inside row := (body.emptyRow i inside row).2
  far := body.far
  apart i j si sj hi hj ri rj pi pj ne alike :=
    body.apart i j si sj hi hj ri rj pi pj ne
      (by rw [alike]; exact ⟨rfl, .inr (.inr rfl), .inr (.inr rfl), .inr (.inr rfl)⟩)
  onPort d there none_ := by
    obtain ⟨_, sock, bound, named⟩ := (body.ports _).mp (body.heldPorts d there)
    have zero := congrArg Udp.Host.ReceivePort.port (named.symm.trans none_)
    exact bound.bound (UScalar.eq_of_val_eq zero)

#print axioms PublicSourceBody.port_queues

end StackGlue.Poll
