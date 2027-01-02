import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.CallItems
import StackProofs.Top.Accept.CrossedUdp
import StackProofs.Top.Accept.ReadsUdpStatusName
import StackProofs.Top.Accept.RecordsOfRun
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.UdpCallItems
import StackProofs.Top.Accept.UdpSocketThere
import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Glue.PollNetTraceStepUdpRecv
import StackProofs.Top.Glue.PollPublicReachedSettingsRows
import StackProofs.Top.Glue.PollUdpPublicSourceQueues
import UdpLayer.Top.ReceiveTells

/-! # The oldest datagram of a socket's queue is one that a RECEIVE may give

It is the one that `recv` would take now, by the record of that call.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket p.U p.P}
  {back : Option (Socket p.U p.P) → p.Rows} {d : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}

/-- The octets a RECEIVE left in the buffer are those of the datagram it took. -/
theorem received_octets {rx' : Queue p.U p.P} {run run' : Slice U8}
    {copied : fictionet_interface_datagrams_with_ports.Held Usize}
    (record : UdpReceiveRecord p.udp.fictionet_layer_udpmemoryMemoryInst slot row rx' d pay run run' copied) :
    run'.val.take copied.datagram.data.val = udpReadOctets pay.val d :=
  UdpLayerRfc.octs_inj (congrArg (·.datagram.data) record.held)

/-- The octets behind them are the IP options stored with it. -/
theorem received_options {rx' : Queue p.U p.P} {run run' : Slice U8}
    {copied : fictionet_interface_datagrams_with_ports.Held Usize}
    (record : UdpReceiveRecord p.udp.fictionet_layer_udpmemoryMemoryInst slot row rx' d pay run run' copied) :
    (run'.val.drop copied.datagram.data.val).take copied.options.val = UdpLayerTop.optionsHeld pay.val d :=
  UdpLayerRfc.octs_inj (congrArg (·.options) record.held)

theorem receivable_head (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (head : UdpHeadFound p.udp before.sockets.udp handle slot row back d rest met pay) :
    ReceivableDatagram s r slot (udpReadOctets pay.val d) (UdpLayerTop.optionsHeld pay.val d) (udpReadPeer d) := by
  obtain ⟨_, _, popped, ran, -⟩ := head.recv
  obtain ⟨run, run', copied, record, -⟩ :=
    (stands.reached.udp.carrier.rows.received p.storage.udpLayer head popped).recorded
  obtain ⟨_, _, saw, valid, there⟩ := PublicCall.udpRecv_steps (minted := minted) stands.reached
    (StackEffect.udp_view_recv _ ▸ ran)
  have takes : UdpRecvTaken p.udp before.sockets.udp handle _ := ⟨_, _, _, _, _, _, _, _, _, _, _, head, record, rfl⟩
  rcases saw.cases rfl with ⟨_, _, -, none_, -⟩ | ⟨_, _, no, _⟩ | ⟨_, taken, rfl, rfl⟩ | no | no
  · exact (none_ _ takes).elim
  · exact no.elim
  · obtain rfl := UdpRecvTaken.unique taken takes
    have holds := stands.holds.follows valid.follows
    have kept := crossed_udp there (stands.records.step valid (.of_ran _ _)) holds.udpFacts holds.udpStart
    rw [show ordinaryIn (r.and _).udpLog = ordinaryIn r.udpLog ++ ordinaryIn _ from List.filterMap_append] at kept
    obtain ⟨src, port, dst, data⟩ := UdpLayerTop.receive_tells record.tells
    refine ⟨_, _, copied, ?_, rfl, src, port, congrArg some dst, data, kept⟩
    rw [← received_octets record, ← received_options record]
    exact udpCalls_receive ..
  · exact no.elim
  · exact no.elim

/-- Such a socket is bound, and the program knows its slot. -/
theorem udp_head_bound (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64)
    (head : UdpHeadFound p.udp before.sockets.udp handle slot row back d rest met pay) :
    ∃ port, g.port handle = some (slot, port) := by
  obtain ⟨_, _, at_⟩ := udp_socket_there stands.reached head.rowOf
  cases Library.ok_inj (at_.rowAt.symm.trans head.read)
  obtain ⟨_, _, state, _⟩ := stands.reached.udp.aligned
  obtain ⟨-, _, _, _, ring⟩ := state.body.port_queues.socket slot row
    (udp_row_inside p.storage.udpLayer.rows state.body.count head.read) head.read
  have bound : row.port ≠ 0#u16 := fun free => by
    cases ring.unbound free
    cases (view_det head.view ring.view).1
  have known := names.held handle (stands.program.udp_held minted at_) slot at_.place
  simp only [udpNames, udpNameAt, head.read, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at known
  cases here : g.port handle with
  | none => rw [here] at known; exact (bound known.2).elim
  | some at' => exact ⟨at'.2, by rw [stands.program.udp_slot minted at_ here]⟩

/-- A queue that is not empty has an oldest datagram, and the reads find it. -/
theorem udp_head_found (reached : PublicReached p before m) {entry : sockets.UdpEntry}
    (at_ : UdpSocketAt p.udp before.sockets.udp handle slot entry row) (waits : row.rx.len ≠ 0#usize) :
    ∃ back d rest met pay, UdpHeadFound p.udp before.sockets.udp handle slot row back d rest met pay := by
  obtain ⟨_, back, read, access⟩ := p.storage.udpLayer.rows.1 before.sockets.udp.udp.rows slot
  cases Library.ok_inj (read.symm.trans at_.rowAt)
  obtain ⟨⟨queue, _, _, view, kinds⟩, _⟩ := reached.udpQueuesRead slot row at_.rowAt
  cases queue with
  | nil => exact (waits (UScalar.eq_of_val_eq view.len)).elim
  | cons d rest => exact ⟨back, d, rest, _, _, at_.selected, at_.rowAt, access, view, kinds d List.mem_cons_self⟩

#print axioms received_octets
#print axioms received_options
#print axioms receivable_head
#print axioms udp_head_bound
#print axioms udp_head_found

end StackAccept
