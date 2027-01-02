import RfcFormUdp
import UdpLayer.Inv.Sim

/-! # The sockets of the layer and those of the RFC's run

`Tied` says that the table of the layer has the sockets by which `rfc/udp` judges it, place by place: the size of their
queues, the ports they are bound to, and how many datagrams wait in each. So a run has no choice left of the socket it
says a datagram waits in (`waits_where_queued`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `socket`, at the place `i` of the table, is as the run `q` has it. -/
structure PlaceTied (q : Udp.Host.Run) (i : Nat) (socket : Socket M P) : Prop where
  /-- Each of its queues has the size the run has for it, and it is bound to the port the run has. -/
  memory : ∃ size, q.sockets[i]? =
      some { toQueueSize := size, port := if socket.port = 0#u16 then none else some (portOfSock socket) } ∧
    ∀ queue ∈ [socket.rx, socket.tx],
      HasSize mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst queue size
  /-- As many datagrams wait to be sent in it as the run has for it. -/
  waiting : socket.tx.len.val = q.sending.countP (·.slot = i)

/-- The table `rows` has the sockets of `q`, and no others. -/
structure Tied (rows : R) (q : Udp.Host.Run) : Prop where
  socket : ∀ {i : Usize} {socket}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some socket) →
    PlaceTied mem q i.val socket
  none : ∀ {i : Usize}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none → q.sockets[i.val]? = none

variable {mem}

/-- A send taken waits in the one socket whose queue grew. -/
theorem waits_where_queued {rows rows' : R} {q q' : Udp.Host.Run} {sent : Udp.Host.Taken} (before : Tied mem rows q)
    (after : Tied mem rows' q') (taken : q'.sending = q.sending ++ [sent]) {i : Usize} {old new : Socket M P}
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some old))
    (now : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some new)) :
    sent.slot = i.val ↔ old.tx.len.val < new.tx.len.val := by
  rw [(before.socket was).waiting, (after.socket now).waiting, taken, List.countP_append]
  by_cases here : sent.slot = i.val <;> simp [here]

/-- A run that has a socket of 9,000 octets where the queues have 1,500 is not that of the layer. -/
theorem wrong_octets_refuted {rows : R} {q : Udp.Host.Run} {i : Usize} {socket : Socket M P} {list : Slice U8}
    (is : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some socket))
    (read : mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref socket.rx.payload = ok list) (short : list.length = 1500)
    (said : (q.sockets[i.val]?).map (·.octets) = some 9000) : ¬ Tied mem rows q := by
  intro tied
  obtain ⟨size, at_, both⟩ := (tied.socket is).memory
  obtain ⟨_, list', _, read', _, long⟩ := both socket.rx (by simp)
  obtain rfl := Library.ok_inj (read.symm.trans read')
  simp_all

/-- Nor is one that has room for one datagram where the queues have room for 8, and so would take a refusal of each send
behind a waiting one. -/
theorem wrong_places_refuted {rows : R} {q : Udp.Host.Run} {i : Usize} {socket : Socket M P} {places : Slice Meta}
    (is : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some socket))
    (read : mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref socket.rx.meta = ok places) (many : places.length = 8)
    (said : (q.sockets[i.val]?).map (·.datagrams) = some 1) : ¬ Tied mem rows q := by
  intro tied
  obtain ⟨size, at_, both⟩ := (tied.socket is).memory
  obtain ⟨places', _, read', _, length, _⟩ := both socket.rx (by simp)
  obtain rfl := Library.ok_inj (read.symm.trans read')
  simp_all

end UdpLayerTop
