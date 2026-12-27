import StackProofs.Top.Glue.PollPublicPollJoinUdpArrive
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.SocketUdpArrival
import UdpLayer.Top.NoReceiver

/-! # What the sockets answer about a datagram that is for none of them

A UDP datagram for a port that no socket is bound to is refused by UDP, and one of a protocol that is neither TCP nor
UDP by the socket set. Both refusals hold the datagram. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- UDP refuses a datagram that its rules accept, that may draw an ICMP error and whose port no row is bound to. -/
theorem PublicSourceState.arrive_unclaimed {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {s : fictionet_layer_udp.Udp UM U P Rows Addr} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws mem) (layerFacts : LayerFactsOf c₀ facts₀)
    (state : PublicSourceState mem c₀ facts₀ n s l h q tagged entries lookups refusal) (now : U64) {proto : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (own : dg.specific ≠ .Acquiring)
    (evidence : Udp.Host.udpArrivalEvidence (.Upward (.Transport proto dg)))
    {ctx : Udp.RecvCtx} (at_ : (Udp.Host.udpArrivalOf dg).ctx {} = some ctx) {d : Udp.Delivered}
    (accepted : Udp.Receive ctx (Udp.Host.udpArrivalOf dg).bytes (.accept d))
    (single : ¬ Udp.Host.IcmpErrorForbidden (Udp.Host.udpArrivalOf dg) ctx.addrs)
    (free : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some row) →
      row.port ≠ 0#u16 → row.port.val ≠ d.dstPort) :
    ∃ next, (StackHeadlineJoin.udpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      ok (.Refused { datagram := dg }, next) := by
  obtain ⟨a, next, _, _, run, quiet, sim⟩ := state.arrive_returns storage layerFacts now evidence
  obtain rfl := arrive_refuses (now := now) (UdpLayerRfc.Lawful.of_chain storage.metas) (UdpLayerRfc.Lawful.of_chain storage.payload)
    (udpRowsOkOfLawful storage.rows) state.body.config.cfg_ok.min_receive_buffer sim own evidence at_ accepted
    (fun p member => by
      obtain ⟨i, row, bound, rfl⟩ := (state.body.ports p).mp member
      exact free i row bound.row bound.bound) single quiet
  exact ⟨next, run⟩

variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
  (before : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (now : U64) {proto : U8}
  {dg : fictionet_interface_datagrams.Datagram (Slice U8)}

/-- The socket set gives IP UDP's refusal. -/
theorem socket_arrive_unclaimed (isUdp : proto = fictionet_layer_udp.PROTOCOL) {next}
    (refused : (StackHeadlineJoin.udpTakes udp.fictionet_layer_udpmemoryMemoryInst).arrive before.udp.udp now
      (.Upward (.Transport proto dg)) = ok (.Refused { datagram := dg }, next)) :
    (socketUpper tcp udp).arrive before now (.Upward (.Transport proto dg)) =
      ok (some (.Refused { datagram := dg }), { before with udp := { before.udp with udp := next } }) :=
  StackGlue.socket_arrive_udp_eq tcp udp before now _ _ next (by rw [isUdp]; rfl) refused

/-- The socket set refuses a datagram of another protocol itself. -/
theorem socket_arrive_neither (notUdp : proto ≠ fictionet_layer_udp.PROTOCOL) (notTcp : proto ≠ fictionet_layer_tcp.PROTOCOL) :
    (socketUpper tcp udp).arrive before now (.Upward (.Transport proto dg)) =
      ok (some (.Neither (.Upward (.Transport proto dg))), before) := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now _ = _
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive
  simp [fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol,
    fictionet_interface_datagrams.upward_protocol, notUdp, notTcp]

#print axioms PublicSourceState.arrive_unclaimed
#print axioms socket_arrive_unclaimed
#print axioms socket_arrive_neither

end StackGlue.Poll
