import StackProofs.Top.Glue.PollPublicUdpCheckedBindQueue
import StackProofs.Top.Glue.PollReturnsUdpReceive
import UdpLayer.Top.BoundPort

/-! # What `status` tells of a UDP socket just bound -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem row_place {table : p.UdpTable} {handle : sockets.UdpHandle} {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Ok slot)) : slot.val = handle.row.val := by
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨_, _, found, place, _⟩⟩ := udpSockets_lookup p.storage.udpEntries table handle
  · cases Library.ok_inj (refused.symm.trans selected)
  · cases Library.ok_inj (found.symm.trans selected)
    exact place

/-- After a bind that was taken, `status` tells an open socket, on the port asked for or one the layer drew,
never 0, and on the address asked for. -/
theorem udp_bind_status {table : p.UdpTable} {after : p.State} {last : PublicModel p} {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {found : Usize} (left : PublicReached p after last)
    (ran : sockets.udp_calls.UdpSockets.bind p.udp table handle endpoint = ok (.Ok (), after.sockets.udp))
    (names : sockets.udp.UdpSockets.row_of p.udp after.sockets.udp handle = ok (.Ok found)) :
    ∃ status, sockets.udp_calls.UdpSockets.status p.udp after.sockets.udp handle = ok (.Ok status) ∧
      status.is_open = true ∧ status.endpoint.port ≠ 0#u16 ∧
      (endpoint.port ≠ 0#u16 → status.endpoint.port = endpoint.port) ∧ status.endpoint.address = endpoint.address := by
  obtain ⟨slot, _, port, lookup, _, _, run⟩ := (udpSockets_checked_bind_of_run ran).bound_at
  obtain ⟨bound, now, onPort, boundAddress⟩ := UdpLayerTop.bind_at_leaves _ p.storage.udpLayer.rows run
  obtain ⟨nonzero, named, -⟩ := UdpLayerTop.bind_at_port _ run
  have there : ∀ {s : Usize}, sockets.udp.UdpSockets.row_of p.udp after.sockets.udp handle = ok (.Ok s) → s = slot :=
    fun selected => UScalar.eq_of_val_eq ((row_place selected).trans (row_place lookup).symm)
  obtain ⟨answer, told, observed⟩ :=
    udpSockets_status_returns p.storage.udpEntries p.storage.udpLayer left.udpQueuesRead handle
  cases observed with
  | stale refused => cases Library.ok_inj (refused.symm.trans names)
  | missing s selected noRow =>
    cases there selected
    cases Library.ok_inj (noRow.symm.trans now)
  | socket s _ r _ _ _ _ _ _ _ _ at_ =>
    cases there at_.selected
    cases Library.ok_inj (at_.rowAt.symm.trans now)
    refine ⟨_, told, ?_, ?_, fun asked => ?_, boundAddress⟩
    · exact bne_iff_ne.mpr (by rw [onPort]; exact nonzero)
    · exact fun zero => nonzero (onPort.symm.trans zero)
    · exact onPort.trans (named asked)

#print axioms udp_bind_status

end StackGlue.Poll
