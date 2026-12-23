import StackProofs.Top.Glue.PollPublicUdpCheckedBindQueue
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # What `status` tells of a UDP socket just bound -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

/-- The port a bind answers is not 0, and it is the one asked for when one was. -/
private theorem bound_port {X M P R AD : Type} (mem : memory.Memory X M P R AD) {before after : Udp X M P R AD}
    {slot : Usize} {request : BindRequest} {port : ReceivePort}
    (ran : Udp.bind_at mem before slot request = ok (.Bound port, after)) :
    port.port ≠ 0#u16 ∧ (request.port ≠ 0#u16 → port.port = request.port) := by
  have wrote : ∀ {s s' : Udp X M P R AD} {req : BindRequest}, BindRowRun mem s slot req (.Bound port) s' →
      port.port ≠ 0#u16 ∧ port.port = req.port := by
    intro s s' req run
    cases run with
    | wrote _ bind _ =>
      have nonzero : req.port ≠ 0#u16 := fun zero => by cases (socket_bind_zero zero bind).1
      have same := BindOutcome.Bound.inj
        (Prod.mk.inj (Library.ok_inj (bind.symm.trans (socket_bind_bound _ _ _ _ _ req nonzero)))).1
      rw [same]
      exact ⟨nonzero, rfl⟩
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | named _ _ _ _ _ write => exact ⟨(wrote write).1, fun _ => (wrote write).2⟩
  | drawn _ _ _ zero _ _ write => exact ⟨(wrote write).1, fun named => absurd zero named⟩

variable {p : PublicProfile}

private theorem row_place {table : p.UdpTable} {handle : sockets.UdpHandle} {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Ok slot)) : slot.val = handle.row.val := by
  obtain ⟨_, _, ⟨refused, _⟩ | ⟨_, _, found, place, _⟩⟩ := udpSockets_lookup p.storage.udpEntries table handle
  · cases Library.ok_inj (refused.symm.trans selected)
  · cases Library.ok_inj (found.symm.trans selected)
    exact place

/-- After a bind that was taken, `status` tells an open socket, on the port asked for or one the layer drew,
never 0, and on the address asked for. -/
theorem udp_bind_status {before after : p.State} {m last : PublicModel p} {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {found : Usize} (reached : PublicReached p before m)
    (left : PublicReached p after last)
    (ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok (.Ok (), after.sockets.udp))
    (names : sockets.udp.UdpSockets.row_of p.udp after.sockets.udp handle = ok (.Ok found)) :
    ∃ status, sockets.udp_calls.UdpSockets.status p.udp after.sockets.udp handle = ok (.Ok status) ∧
      status.is_open = true ∧ status.endpoint.port ≠ 0#u16 ∧
      (endpoint.port ≠ 0#u16 → status.endpoint.port = endpoint.port) ∧ status.endpoint.address = endpoint.address := by
  obtain ⟨slot, row, port, lookup, read, _, run⟩ := (udpSockets_checked_bind_of_run ran).bound_at
  obtain ⟨_, _, _, state⟩ := reached.udp.carrier.rows
  obtain ⟨_, _, _, view⟩ := (reached.udpQueuesRead slot row read).2
  have rows := p.storage.udpLayer.rows
  obtain ⟨_, bound, _, _, now, same, boundPort, boundAddress, _⟩ :=
    udp_bind_at_selected_queue_rechecked _ (UdpLayerRfc.Lawful.of_chain p.storage.udpLayer.metas)
      ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨rows.1, rows.2.1⟩, rows.2.2.1, rows.2.2.2⟩ read view
      state.body.config.addresses run
  obtain ⟨nonzero, named⟩ := bound_port _ run
  have onPort : bound.port = port.port := by rw [boundPort, same]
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
