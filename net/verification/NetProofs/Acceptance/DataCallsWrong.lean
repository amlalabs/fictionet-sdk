import NetProofs.Acceptance.ReadsThrough
import NetProofs.Lemmas.Calls.Views
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRuns
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollReturnsWhole

/-! # Wrong data calls do not meet the statement

* `queuesNothing`: `send_to` answers Ok and queues nothing.
* `keepsDatagram`: `recv_from` gives the datagram and leaves it in the queue.
* `hidesSender`: `recv_from` tells port 0 for the port a datagram came from.
* `keepsOctets`: `recv` gives the octets and leaves them, so a program reads them again.
* `blankBuffer`: `recv` tells how many octets came and leaves the program's buffer as it was.
* `allSent`: `send` answers that it queued everything, whatever the stack said.
* `neverEnds`: `recv` answers "nothing yet" when the connection is over.
* `portLost`: a datagram to `(address, port)` goes to port 0.
* `swallows`: reading a listener through `listener_mut` changes its options.
* `stuck`: reading a stream through `tcp_mut` never returns.

The sockets are real: two UDP sockets that exchange a datagram, and a connection that is opened, used
and closed, both on networks the constructors make. `data_calls_real_use` has those runs. No theorem here refutes
a TCP `send` that answers as the stack does and queues nothing; the native run does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpQueue
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

abbrev UdpSocket := fictionet_net.net.handles.UdpSocket
/-- Net's kind of UDP socket. -/
private abbrev plainUdp : BoundUdp UdpSocket := fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesBoundUdp

/-- The addresses as the program has them. -/
private def named : Names sockets.udp.UdpTo := ⟨ok⟩

def queuesNothing : DataCalls := { nativeData with sendTo := fun _ _ _ _ _ n _ _ _ => ok (.Ok (), n) }

def keepsDatagram : DataCalls :=
  { nativeData with recvFrom := fun p _ bound n socket out => do
      let h ← bound.privateUdpInst.handle socket ()
      let (answer, _, filled) ← sockets.udp_calls.UdpSockets.recv_slice p.udp n.sockets.udp h out
      ok (told udpRecvRefused id answer, n, filled) }

def hidesSender : DataCalls :=
  { nativeData with recvFrom := fun p _ bound n socket out => do
      let h ← bound.privateUdpInst.handle socket ()
      let (answer, udp, filled) ← sockets.udp_calls.UdpSockets.recv_slice p.udp n.sockets.udp h out
      ok (told udpRecvRefused (fun got => (got.1, { got.2 with remote := { got.2.remote with port := 0#u16 } })) answer,
        withUdp n udp, filled) }

def keepsOctets : DataCalls :=
  { nativeData with recv := fun p n stream out => do
      let (answer, _, filled) ← sockets.tcp_data.TcpSockets.recv_slice p.tcp n.sockets.tcp stream.h out
      ok (told recvRefused id answer, n, filled) }

def blankBuffer : DataCalls :=
  { nativeData with recv := fun p n stream out => do
      let (answer, tcp, _) ← sockets.tcp_data.TcpSockets.recv_slice p.tcp n.sockets.tcp stream.h out
      ok (told recvRefused id answer, withTcp n tcp, out) }

def allSent : DataCalls :=
  { nativeData with send := fun p n stream data => do
      let (_, tcp) ← sockets.tcp_data.TcpSockets.send_slice p.tcp n.sockets.tcp stream.h data
      ok (.Ok data.len, withTcp n tcp) }

def neverEnds : DataCalls :=
  { nativeData with recv := fun p n stream out => do
      let (answer, tcp, filled) ← sockets.tcp_data.TcpSockets.recv_slice p.tcp n.sockets.tcp stream.h out
      ok (match answer with | .Ok count => .Ok count | .Err _ => .Ok 0#usize, withTcp n tcp, filled) }

def portLost : DataCalls :=
  { nativeData with ofPair := fun into (address, _) => nativeData.ofPair into (address, 0#u16) }

def swallows : ReadsThrough :=
  { nativeReads with listener := fun p _ read n listener => do
      let (got, n, _) ← nativeReads.listener p read n listener
      ok (got, n, { listening := { listener.listening with
        options := { listener.listening.options with nagle_enabled := !listener.listening.options.nagle_enabled } } }) }

def stuck : ReadsThrough := { nativeReads with stream := fun _ _ _ _ _ => div }

/-! ## The datagrams -/

private abbrev Lo := OwnedLoopbackNet

private def keys : fictionet_layer_link.Sources := ⟨⟨Array.repeat 32#usize 0#u8⟩, ⟨Array.repeat 32#usize 0#u8⟩⟩
private def key : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8
private def blank : Slice U8 := Slice.from (List.replicate 6 0#u8) (by scalar_tac)

/-- Two UDP sockets on ports 1 and 2, and "hello" from one to the other. -/
private theorem some_exchange : ∃ (iface0 : Lo.Iface) (ss : Lo.Sockets),
    Nonempty (PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)) ∧
      ∃ e : OwnedLoopbackExchange 1#u16 2#u16 TcpLoopback.hello blank iface0 ss, e.count.val = 6 := by
  obtain ⟨iface0, ss, start, e, _, _, _, _, _, count, _⟩ :=
    owned_loopback_exchange_runs keys ⟨key⟩ ⟨0#i64⟩ 0#u32 key key 1#u16 2#u16 (by decide) (by decide) (by decide)
      TcpLoopback.hello blank (by decide) (by decide) (by decide)
  exact ⟨iface0, ss, ⟨start⟩, e, count.trans rfl⟩

private theorem handle_ (h : sockets.UdpHandle) :
    fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesPrivateUdp.handle { h } () = ok h := udp_socket_handle _

private abbrev netOf (iface : Lo.Iface) (sockets : Lo.Sockets) : NetOf Lo := { iface := { core := iface }, sockets }

theorem keepsDatagram_refuted : ¬ DataCallsMeet keepsDatagram := by
  intro meets
  obtain ⟨_, _, _, e, _⟩ := some_exchange
  have run := meets.2.recvFrom Lo plainUdp (netOf e.iface3 e.delivered) ⟨e.handleB⟩ e.handleB blank (udp_socket_handle _)
  simp only [keepsDatagram, handle_, Std.bind_ok, e.recvB, Std.uncurry_apply_pair] at run
  have kept : e.delivered.udp = e.taken := congrArg (·.sockets.udp) (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
  have again := e.recvB
  rw [kept, e.againB] at again
  cases (Prod.mk.inj (Result.ok_injective again)).1

theorem hidesSender_refuted : ¬ DataCallsMeet hidesSender := by
  intro meets
  obtain ⟨_, _, _, e, _⟩ := some_exchange
  have run := meets.2.recvFrom Lo plainUdp (netOf e.iface3 e.delivered) ⟨e.handleB⟩ e.handleB blank (udp_socket_handle _)
  simp only [hidesSender, handle_, Std.bind_ok, e.recvB, Std.uncurry_apply_pair, told] at run
  have got := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective run)).1
  have port := congrArg (·.2.remote.port) got
  change 0#u16 = 1#u16 at port
  exact absurd port (by decide)

theorem queuesNothing_refuted : ¬ DataCallsMeet queuesNothing := by
  intro meets
  obtain ⟨iface0, ss, ⟨start⟩, e, _⟩ := some_exchange
  let to_ : sockets.udp.UdpTo := ⟨⟨.V4 bareIpLoopbackOctets, 2#u16⟩, none⟩
  have run := meets.2.sendTo Lo plainUdp named (netOf e.iface1 { e.added₂ with udp := e.bound₂ }) ⟨e.handleA⟩ e.handleA
    TcpLoopback.hello to_ (udp_socket_handle _)
  simp only [queuesNothing, named, Std.bind_ok, e.send, to_, Std.uncurry_apply_pair] at run
  have kept : e.bound₂ = e.queued := congrArg (·.sockets.udp) (Prod.mk.inj (Result.ok_injective run)).2
  -- The state before the send is reached, so its queue can be read, and the send makes it longer.
  let calls : PublicTrace Lo (OwnedLoopbackExchange.initial iface0 ss)
      ⟨e.iface1, ⟨[], none⟩, { e.added₂ with udp := e.bound₂ }⟩ :=
    .cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.setIpAddrs) <|
    .cons (.addUdp (.Ok e.handleA) e.added₁ e.addA) <|
    .cons (.addUdp (.Ok e.handleB) e.added₂ e.addB) <|
    .cons (.bindUdp e.handleA e.mintedA { address := none, port := 1#u16 } (.Ok ()) e.bound₁ e.bindA) <|
    .cons (.bindUdp e.handleB e.mintedB { address := none, port := 2#u16 } (.Ok ()) e.bound₂ e.bindB) <| .nil _
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  obtain ⟨model, reached, _⟩ := calls.tablesKept reached (start.tablesKept reached)
  have storage := Lo.storage.udpLayer
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨slot, row, entry, loc, sc, tx', input, push, wrote⟩ :=
    udpSockets_send_slice_pushed storage Lo.storage.udpEntries e.send
  have inside : slot.val < model.base.udpRows.val := by
    by_contra past
    cases Library.ok_inj (input.rowAt.symm.trans
      (laws.past _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
  obtain ⟨_, _, _, st⟩ := reached.udp.carrier.rows
  obtain ⟨_, _, _, queue⟩ := (st.body.fifo slot row inside input.rowAt).tx
  obtain ⟨_, _, _, pushed, _⟩ := udpQueue_push_pushed storage queue.view push
  have same : row.tx = tx' := by
    have now := wrote.written
    rw [← kept, input.rowAt] at now
    exact congrArg (·.tx) (Option.some.inj (Result.ok_injective now))
  have longer := pushed.after.len
  rw [← same, pushed.before.len, List.length_append] at longer
  simp at longer

/-! ## The octets -/

/-- A connection on a network with two TCP rows: opened, used, closed, its octets read at the end. -/
private theorem some_connection : ∃ (iface0 : Lo.Iface) (ss : Lo.Sockets),
    Nonempty (PublicNetStart Lo (TcpLoopback.rest iface0 ss)) ∧
      ∃ (server client : sockets.TcpHandle) (iface1 : Lo.Iface) (s₁ : Lo.Sockets)
        (e : TcpLoopback.UnreadEnd server client TcpLoopback.hello blank iface1 s₁),
        Nonempty (PublicTrace Lo (TcpLoopback.rest iface0 ss) (TcpLoopback.rest iface1 s₁)) ∧
        TcpLoopback.Reads e.filled TcpLoopback.hello blank := by
  obtain ⟨iface0, ss, start, o, listener, open_, rearm, e, _, _, _, _, _, last, facts, _⟩ :=
    TcpLoopback.tcp_loopback_full_runs keys ⟨key⟩ 0#u32 key 1#u16 2#u16 (by decide) (by decide) (by decide) blank blank
      (by decide) (by decide)
  exact ⟨iface0, ss, ⟨start⟩, o.server, o.client, e.iface5, e.s₅, last,
    ⟨TcpLoopback.join o.calls (TcpLoopback.join (rearm.calls _) e.calls)⟩, facts.filled⟩

theorem keepsOctets_refuted : ¬ DataCallsMeet keepsOctets := by
  intro meets
  obtain ⟨_, _, _, server, _, _, _, e, _, _⟩ := some_connection
  have run := meets.1.recv Lo (netOf e.iface9 e.s₉) ⟨server⟩ blank
  simp only [keepsOctets, e.read, Std.bind_ok, Std.uncurry_apply_pair] at run
  have kept : e.s₉.tcp = e.drained := congrArg (·.sockets.tcp) (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
  have again := e.read
  rw [kept, e.again] at again
  cases (Prod.mk.inj (Result.ok_injective again)).1

theorem blankBuffer_refuted : ¬ DataCallsMeet blankBuffer := by
  intro meets
  obtain ⟨_, _, _, server, _, _, _, e, _, filled⟩ := some_connection
  have run := meets.1.recv Lo (netOf e.iface9 e.s₉) ⟨server⟩ blank
  simp only [blankBuffer, e.read, Std.bind_ok, Std.uncurry_apply_pair] at run
  have same : blank = e.filled := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2
  rw [TcpLoopback.Reads, ← same] at filled
  exact absurd filled (by decide)

theorem neverEnds_refuted : ¬ DataCallsMeet neverEnds := by
  intro meets
  obtain ⟨_, _, _, server, _, _, _, e, _, _⟩ := some_connection
  have run := meets.1.recv Lo (netOf e.iface9 { e.s₉ with tcp := e.drained }) ⟨server⟩ blank
  simp only [neverEnds, e.again, Std.bind_ok, Std.uncurry_apply_pair] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem allSent_refuted : ¬ DataCallsMeet allSent := by
  intro meets
  obtain ⟨_, _, _, server, _, _, _, e, _, _⟩ := some_connection
  have run := meets.1.send Lo (netOf e.iface9 e.reuse.reused) ⟨server⟩ TcpLoopback.hello
  simp only [allSent, e.reuse.stale.send, Std.bind_ok, Std.uncurry_apply_pair] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem portLost_refuted : ¬ DataCallsMeet portLost := by
  intro meets
  let into : core.convert.Into fictionet_net.wire.IpAddress fictionet_net.wire.IpAddress := ⟨ok⟩
  let address : fictionet_net.wire.IpAddress := .Ipv4 ⟨Array.repeat 4#usize 1#u8⟩
  have zero := meets.2.ofPair into address 0#u16
  have one_ := meets.2.ofPair into address 1#u16
  have same : portLost.ofPair into (address, 0#u16) = portLost.ofPair into (address, 1#u16) := rfl
  rw [zero, one_] at same
  simp only [showing, into, Std.bind_ok] at same
  have port := congrArg (·.remote.port) (Result.ok_injective same)
  exact absurd port (by simp [stackEndpoint])

/-! ## The reads through a view that can write -/

private def plain : sockets.tcp.TcpOptions := TcpLoopback.listenerOptions

theorem swallows_refuted : ¬ ReadsThroughMeet swallows := by
  intro meets
  obtain ⟨_, _, _, e, _⟩ := some_exchange
  let waiter : TcpListener := { listening := { row := none, «local» := ⟨none, 80#u16⟩, options := plain } }
  have run := (meets.waiting Lo (netOf e.iface3 e.delivered) waiter rfl).1
  simp only [swallows] at run
  obtain ⟨⟨got, n, _⟩, _, last⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at last
  have kept := congrArg (·.listening.options.nagle_enabled) (Prod.mk.inj (Prod.mk.inj (Result.ok_injective last)).2).2
  simp [waiter] at kept

theorem stuck_refuted : ¬ ReadsThroughMeet stuck := by
  intro meets
  obtain ⟨_, _, _, server, _, _, _, e, _, _⟩ := some_connection
  have run := meets.tcpStatus Lo (netOf e.iface9 e.s₉) ⟨server⟩
  simp only [stuck, lentBy, showing, e.statusClosed, Std.bind_ok] at run
  simp at run

/-! ## A real use -/

/-- Networks the constructors make, and public calls on them: one UDP socket sends to another, which
reads the datagram once; and a peer that reads the octets of a connection, once, and then hears that it
is over. Each is the stack's side of a clause above. -/
theorem data_calls_real_use :
    (∃ (iface0 : Lo.Iface) (ss : Lo.Sockets), Nonempty (PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)) ∧
      ∃ e : OwnedLoopbackExchange 1#u16 2#u16 TcpLoopback.hello blank iface0 ss,
        sockets.udp_calls.UdpSockets.send_slice Lo.udp e.bound₂ e.iface1.stack e.handleA TcpLoopback.hello
          ⟨⟨.V4 bareIpLoopbackOctets, 2#u16⟩, none⟩ = ok (.Ok (), e.queued) ∧ e.count.val = 6) ∧
    ∃ (iface0 : Lo.Iface) (ss : Lo.Sockets), Nonempty (PublicNetStart Lo (TcpLoopback.rest iface0 ss)) ∧
      ∃ (server client : sockets.TcpHandle) (iface1 : Lo.Iface) (s₁ : Lo.Sockets)
        (e : TcpLoopback.UnreadEnd server client TcpLoopback.hello blank iface1 s₁),
        Nonempty (PublicTrace Lo (TcpLoopback.rest iface0 ss) (TcpLoopback.rest iface1 s₁)) ∧
        sockets.tcp_data.TcpSockets.recv_slice Lo.tcp e.s₉.tcp server blank = ok (.Ok e.count, e.drained, e.filled) ∧
        sockets.tcp_data.TcpSockets.recv_slice Lo.tcp e.drained server blank = ok (.Err .Finished, e.drained, blank) := by
  constructor
  · obtain ⟨iface0, ss, start, e, count⟩ := some_exchange
    exact ⟨iface0, ss, start, e, e.send, count⟩
  · obtain ⟨iface0, ss, start, server, client, iface1, s₁, e, calls, _⟩ := some_connection
    exact ⟨iface0, ss, start, server, client, iface1, s₁, e, calls, e.read, e.again⟩

#print axioms queuesNothing_refuted
#print axioms keepsDatagram_refuted
#print axioms hidesSender_refuted
#print axioms keepsOctets_refuted
#print axioms blankBuffer_refuted
#print axioms allSent_refuted
#print axioms neverEnds_refuted
#print axioms portLost_refuted
#print axioms swallows_refuted
#print axioms stuck_refuted
#print axioms data_calls_real_use

end NetAccept
