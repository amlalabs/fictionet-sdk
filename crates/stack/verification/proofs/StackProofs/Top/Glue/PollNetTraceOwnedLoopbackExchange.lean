import StackProofs.Lemmas.SampleRoom

import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceLoopbackDevice
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Top.Glue.PollBareIpLoopbackOwnedSend
import StackProofs.Top.Glue.PollStandardOwnedPublicBind
import StackProofs.Top.Glue.ClockedSocketsSelf
import StackProofs.Lemmas.StandardMessages

/-! # A public trace over owned storage: one datagram from socket to socket

The owned counterpart of the borrowed exchange. The sockets own their vectors, the device is a
bare-IP loopback, and the constructors leave TCP without a device MTU, which the word of the address sets.
`owned_loopback_exchange_runs` gives the constructors' runs and thirteen public calls, each with
its native run and its answer. Neither socket has anything to read before a poll, the first poll
writes one IPv4 frame with the datagram in it, the second takes that frame and writes none, and
the second socket reads the octets sent, once, with the sender's address and port. The first
socket reads nothing. `owned_loopback_exchange_device` says what every replay of those calls shows
of the device: that one frame, written and then read. No law of a call is used. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open FictionetSpec.Ip
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- Owned storage over the bare-IP loopback. -/
abbrev OwnedLoopbackNet : PublicProfile := .owned 7172#usize standardMessages bareIpLoopbackDevice .Off

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev metaRead := (vecUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev payloadRead := (vecUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst

private theorem recv_run {s s' : AppVecSockets} {h : sockets.UdpHandle} {out filled : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : ownedUdpRecv s h out = ok (answer, s', filled)) :
    ∃ next, sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp s.udp h out = ok (answer, next, filled) ∧
      s' = { s with udp := next } := by
  unfold ownedUdpRecv at ran
  rw [StackEffect.socket_set_udp_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨_, next, _⟩, run, done⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj done
  exact ⟨next, run, rfl⟩

private theorem recv_same {s : AppVecSockets} {h : sockets.UdpHandle} {out filled : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : ownedUdpRecv s h out = ok (answer, s, filled)) :
    sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp s.udp h out = ok (answer, s.udp, filled) := by
  obtain ⟨next, run, same_⟩ := recv_run ran
  obtain rfl : next = s.udp := (congrArg sockets.SocketSet.udp same_).symm
  exact run

/-- The public calls of one exchange, in order, each with its native run. The sockets of `handleA` and
`handleB` are the two the set gave out. `pkt` is the frame on the loopback between the two polls. -/
structure OwnedLoopbackExchange (portA portB : U16) (data out : Slice U8) (iface0 : OwnedLoopbackNet.Iface)
    (ss : OwnedLoopbackNet.Sockets) where
  (iface1 iface2 iface3 : OwnedLoopbackNet.Iface)
  (added₁ added₂ bound₁ bound₂ told emitted delivered : OwnedLoopbackNet.Sockets)
  (queued taken : OwnedLoopbackNet.UdpTable)
  (handleA handleB : sockets.UdpHandle)
  mintedA : handleA.tag ≠ 0#u64
  mintedB : handleB.tag ≠ 0#u64
  (pkt filled : Slice U8)
  count : Usize
  addA : sockets.SocketSet.add_udp OwnedLoopbackNet.tcp OwnedLoopbackNet.udp ss = ok (.Ok handleA, added₁)
  addB : sockets.SocketSet.add_udp OwnedLoopbackNet.tcp OwnedLoopbackNet.udp added₁ = ok (.Ok handleB, added₂)
  /-- The interface has no address yet. -/
  bindA : iface.InterfaceOf.bind_udp OwnedLoopbackNet.link.mem OwnedLoopbackNet.tcp OwnedLoopbackNet.udp iface0 added₂ handleA ⟨none, portA⟩ = ok (.Ok (), bound₁)
  bindB : iface.InterfaceOf.bind_udp OwnedLoopbackNet.link.mem OwnedLoopbackNet.tcp OwnedLoopbackNet.udp iface0 bound₁ handleB ⟨none, portB⟩ = ok (.Ok (), bound₂)
  setIpAddrs : iface.InterfaceOf.set_ip_addrs OwnedLoopbackNet.link.mem OwnedLoopbackNet.tcp OwnedLoopbackNet.udp iface0 bareIpLoopbackCidrs bound₂ =
    ok (true, iface1, told)
  send : sockets.udp_calls.UdpSockets.send_slice OwnedLoopbackNet.udp OwnedLoopbackNet.link.mem told.udp iface1 handleA data
    ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)
  /-- Before a poll neither socket has anything to read. -/
  earlyA : sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp queued handleA out =
    ok (.Err .WouldBlock, queued, out)
  earlyB : sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp queued handleB out =
    ok (.Err .WouldBlock, queued, out)
  firstPoll : iface.InterfaceOf.poll OwnedLoopbackNet.link.mem OwnedLoopbackNet.driver OwnedLoopbackNet.tcp OwnedLoopbackNet.udp iface1
    iface1.now ⟨[], none⟩ { told with udp := queued } = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, emitted)
  secondPoll : iface.InterfaceOf.poll OwnedLoopbackNet.link.mem OwnedLoopbackNet.driver OwnedLoopbackNet.tcp OwnedLoopbackNet.udp iface2
    iface2.now ⟨[pkt], none⟩ emitted = ok (.SocketStateChanged, iface3, ⟨[], none⟩, delivered)
  /-- The sender does not read its own datagram. -/
  lateA : sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp delivered.udp handleA out =
    ok (.Err .WouldBlock, delivered.udp, out)
  recvB : sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp delivered.udp handleB out =
    ok (.Ok (count, ⟨⟨.V4 bareIpLoopbackOctets, portA⟩, some (.V4 bareIpLoopbackOctets)⟩), taken,
      filled)
  /-- It is read once. -/
  againB : sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp taken handleB out =
    ok (.Err .WouldBlock, taken, out)

namespace OwnedLoopbackExchange

variable {portA portB : U16} {data out : Slice U8} {iface0 : OwnedLoopbackNet.Iface} {ss : OwnedLoopbackNet.Sockets}

/-- The state the constructors made. -/
abbrev initial (iface0 : OwnedLoopbackNet.Iface) (ss : OwnedLoopbackNet.Sockets) : OwnedLoopbackNet.State :=
  ⟨iface0, ⟨[], none⟩, ss⟩

variable (e : OwnedLoopbackExchange portA portB data out iface0 ss)

/-- The state at the end: the device is empty. -/
abbrev final : OwnedLoopbackNet.State := ⟨e.iface3, ⟨[], none⟩, { e.delivered with udp := e.taken }⟩

/-- The two sockets are bound while the interface has no address. -/
def bind {last : OwnedLoopbackNet.State} (rest : PublicTrace OwnedLoopbackNet ⟨iface0, ⟨[], none⟩, e.bound₂⟩ last) :
    PublicTrace OwnedLoopbackNet (initial iface0 ss) last :=
  .cons (.addUdp (.Ok e.handleA) e.added₁ e.addA) <|
  .cons (.addUdp (.Ok e.handleB) e.added₂ e.addB) <|
  .cons (.bindUdp e.handleA e.mintedA ⟨none, portA⟩ (.Ok ()) e.bound₁ e.bindA) <|
  .cons (.bindUdp e.handleB e.mintedB ⟨none, portB⟩ (.Ok ()) e.bound₂ e.bindB) rest

/-- The setup, up to the send: the sockets are told of the address. -/
def setUp {last : OwnedLoopbackNet.State} (rest : PublicTrace OwnedLoopbackNet ⟨e.iface1, ⟨[], none⟩, e.told⟩ last) :
    PublicTrace OwnedLoopbackNet (initial iface0 ss) last :=
  e.bind <| .cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.told e.setIpAddrs) rest

/-- The whole exchange: the setup, the send, two reads that find nothing, the two polls and the reads
after them. -/
def calls : PublicTrace OwnedLoopbackNet (initial iface0 ss) e.final := e.setUp <|
  .cons (.udpSendSlice e.handleA e.mintedA data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ (.Ok ()) e.queued
    (StackEffect.udp_view_send_slice _ ▸ e.send)) <|
  .cons (.udpRecvSlice e.handleA e.mintedA out (.Err .WouldBlock) e.queued out
    (StackEffect.udp_view_recv_slice _ ▸ e.earlyA)) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out (.Err .WouldBlock) e.queued out
    (StackEffect.udp_view_recv_slice _ ▸ e.earlyB)) <|
  .cons (.poll e.iface1.now .SocketStateChanged ⟨e.iface2, ⟨[e.pkt], none⟩, e.emitted⟩ e.firstPoll) <|
  .cons (.poll e.iface2.now .SocketStateChanged ⟨e.iface3, ⟨[], none⟩, e.delivered⟩ e.secondPoll) <|
  .cons (.udpRecvSlice e.handleA e.mintedA out (.Err .WouldBlock) e.delivered.udp out
    (StackEffect.udp_view_recv_slice _ ▸ e.lateA)) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out
    (.Ok (e.count, ⟨⟨.V4 bareIpLoopbackOctets, portA⟩, some (.V4 bareIpLoopbackOctets)⟩)) e.taken
    e.filled (StackEffect.udp_view_recv_slice _ ▸ e.recvB)) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out (.Err .WouldBlock) e.taken out
    (StackEffect.udp_view_recv_slice _ ▸ e.againB)) <| .nil _

end OwnedLoopbackExchange

/-- A handle the two adds gave out carries a tag. -/
private theorem pair_minted {id : U32} {tcpKey udpKey : Std.Array U8 32#usize} {mtu : U32} {ss s₁ s₂ : AppVecSockets}
    {a b : sockets.UdpHandle} (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b) : a.tag ≠ 0#u64 ∧ b.tag ≠ 0#u64 := by
  obtain ⟨_, _, _, _, table⟩ := standard_owned_udp_pair_occupied start pair
  obtain ⟨entries, read, _, _, rows⟩ := table.backing
  have same_ : entries = s₂.udp.entries.slice := (Library.ok_inj read).symm
  subst same_
  have first := rows 0#usize { sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := .Named } (by decide)
    (by rw [slice_getElem?_eq_val, pair.entries]; rfl)
  have second := rows 1#usize { sockets.UdpEntry.EMPTY with tag := b.tag, generation := 1#u32, state := .Named } (by decide)
    (by rw [slice_getElem?_eq_val, pair.entries]; rfl)
  exact ⟨first.2.2, second.2.2⟩

/-- A socket with one datagram in its receive queue reads it, and then finds nothing. -/
private theorem read_once (ss : AppVecSockets) (h : sockets.UdpHandle) (idx : Usize)
    (row : Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)) (m : Meta) (met : Slice Meta) (pay out : Slice U8)
    (handle : sockets.udp.UdpSockets.row_of udpMemory ss.udp h = ok (.Ok idx))
    (read : ss.udp.udp.rows.slice.val[idx.val]? = some row)
    (view : UdpQueue.View metaRead payloadRead row.rx [m] met pay)
    (optionless : ∃ src check, m.entry = .Datagram src check 0#usize)
    (fits : (UdpQueue.octetsOf pay.val m).length ≤ out.length) :
    ∃ (count : Usize) (next : AppVecSockets) (filled : Slice U8),
      ownedUdpRecv ss h out = ok (.Ok (count, ⟨⟨m.remote, m.port⟩, some m.local⟩), next, filled) ∧
      count.val = (UdpQueue.octetsOf pay.val m).length ∧
      filled.val.take count.val = UdpQueue.octetsOf pay.val m ∧
      ownedUdpRecv next h out = ok (.Err .WouldBlock, next, out) := by
  obtain ⟨count, q, filled, run, length, bytes, rest⟩ :=
    owned_udp_recv_consumes ss h idx row m [] met pay out handle read view optionless fits
  refine ⟨count, _, filled, run, length, by rw [bytes, length, List.take_left' rfl], ?_⟩
  refine owned_udp_recv_empty _ h idx { row with rx := q } out handle ?_ ?_
  · have within : idx.val < ss.udp.udp.rows.slice.val.length := (List.getElem?_eq_some_iff.mp read).1
    change (ss.udp.udp.rows.slice.set_opt idx (some { row with rx := q })).val[idx.val]? = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some]
    simp [within]
  · exact UScalar.eq_of_val_eq rest.len

/-- A network with owned sockets is constructed and runs the whole exchange, for any keys, any two
ports and any data that fits. The frame between the polls is one IPv4 datagram with the UDP datagram in
it, the reader gets the octets sent, and its count is their number. -/
theorem owned_loopback_exchange_runs (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize) (portA portB : U16)
    (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (distinctPorts : portA ≠ portB)
    (data out : Slice U8) (fits : data.length ≤ 1452)
    (outFits : data.length ≤ out.length) :
    ∃ (iface0 : OwnedLoopbackNet.Iface) (ss : OwnedLoopbackNet.Sockets)
      (start : PublicNetStart OwnedLoopbackNet (OwnedLoopbackExchange.initial iface0 ss))
      (e : OwnedLoopbackExchange portA portB data out iface0 ss) (d : Ipv4Datagram),
      start.now = stamp ∧ start.id = id ∧ start.tcpKey = tcpKey ∧
      e.handleA ≠ e.handleB ∧ e.count.val = data.length ∧ e.filled.val.take e.count.val = data.val ∧
      e.pkt.length = 28 + data.length ∧ Ipv4Encodes d (octs e.pkt.val) ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧ d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.protocol.toNat = 17 ∧ d.payload = octs (e.pkt.val.drop 20) ∧
      Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩ d.payload := by
  obtain ⟨fresh, s, next, ss, s₁, s₂, s₃, s₄, told, queued, emitted, delivered, a, b, _, _, sender, receiver, _, m, _, met,
    _, pay, frame, packet, make, gives, addresses, picked, reaches, short, ready, ready', start, pair, bindA, bindB, sent, first,
    wire, _, second, got⟩ := bare_ip_loopback_owned_exchange StackEffect.sampleOwned_room sources ports ipv4Ids stamp id tcpKey udpKey portA portB
      nonzeroA nonzeroB distinctPorts data fits 0#u32
  obtain ⟨total, _, filled, read, counted, octets, again⟩ := read_once delivered b 1#usize receiver m met pay out
    ((got.lookup b).trans sent.lookupB) (by rw [got.rows]; rfl) got.view got.entry (by rw [got.octets]; exact outFits)
  rw [got.loc, got.remote, got.fromPort] at read
  rw [got.octets] at counted octets
  obtain ⟨_, tcp, udp, makeTcp, makeUdp, made, _⟩ := start.before_sync
  obtain ⟨mintedA, mintedB⟩ := pair_minted start pair
  obtain ⟨publicA, publicB⟩ := standard_owned_udp_pair_public_bind start pair nonzeroA nonzeroB distinctPorts
    (bare_ip_loopback_unaddressed make) bindA bindB
  obtain ⟨_, _, rfl⟩ := ownedUdpBind_run bindA
  obtain ⟨_, _, rfl⟩ := ownedUdpBind_run bindB
  obtain ⟨table, send, rfl⟩ := ownedUdpSend_run (sent.send _ _ s addresses picked reaches short)
  obtain ⟨taken, recvB, rfl⟩ := recv_run read
  exact ⟨fresh, ss,
    { address := none, linkSources := sources, ports, ipv4Ids, device := ⟨[], none⟩, now := stamp
      linkArenas := _, fresh
      receiveLimit := fresh.stack.link.receive_limit, id, tcpCfg := _, tcpArenas := _, tcpKey, cookieKey := none
      tcpFresh := tcp, tcpHost := tcp, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _, udp, udpEntries := _
      caps := _, ifaceNew := make, limited := interface_set_receive_limit _ _, tcpNew := makeTcp, installed := rfl
      udpNew := makeUdp, socketsNew := made },
    { iface1 := s, iface2 := next, iface3 := next, added₁ := s₁, added₂ := s₂, bound₁ := _, bound₂ := _, told, emitted
      delivered, queued := table, taken, handleA := a, handleB := b, mintedA, mintedB, pkt := frame, filled, count := total
      addA := pair.first, addB := pair.second, bindA := publicA, bindB := publicB
      setIpAddrs := set_ip_addrs_first gives sent.idle.generation ready.generation (sent.tells.sized _)
      send, earlyA := recv_same (sent.early out).1, earlyB := recv_same (sent.early out).2
      firstPoll := ready.now.symm ▸ first, secondPoll := ready'.now.symm ▸ second
      lateA := recv_same (owned_udp_recv_empty delivered a 0#usize sender out ((got.lookup a).trans sent.lookupA)
        (by rw [got.rows]; rfl) got.silent)
      recvB, againB := recv_same again },
    packet, rfl, rfl, rfl, pair.distinct, counted, octets, wire.length, wire.framing, wire.src, wire.dst, wire.proto,
    wire.payload, wire.udp⟩

/-! The device in every replay -/

/-- Every replay of the exchange shows the same of the device: one frame, written and then read. -/
theorem owned_loopback_exchange_device {portA portB : U16} {data out : Slice U8} {iface0 : OwnedLoopbackNet.Iface}
    {ss : OwnedLoopbackNet.Sockets} (e : OwnedLoopbackExchange portA portB data out iface0 ss)
    {start last : PublicModel OwnedLoopbackNet}
    {seen : List (PublicObservation OwnedLoopbackNet)} (replay : PublicReplay OwnedLoopbackNet e.calls start last seen) :
    ∃ write : DeviceTransmitFrame BareIpLoopbackState, write.operation.emitted = e.pkt ∧
      PublicObservation.device seen = [.transmitted write, .received e.pkt] := by
  iterate 8
    obtain ⟨_, _, rest, quiet⟩ := replay_quiet replay fun _ => rfl
    rw [quiet]; clear quiet replay; rename' rest => replay
  obtain ⟨_, _, _, first, rest, shown⟩ := replay_cons replay
  obtain ⟨_, _, _, second, last, shown'⟩ := replay_cons rest
  obtain ⟨_, _, last, quiet₁⟩ := replay_quiet last fun _ => rfl
  obtain ⟨_, _, last, quiet₂⟩ := replay_quiet last fun _ => rfl
  obtain ⟨_, _, last, quiet₃⟩ := replay_quiet last fun _ => rfl
  obtain ⟨_, _, _, _, read₁, sent₁, shown₁⟩ := first.device
  obtain ⟨_, _, _, _, read₂, sent₂, shown₂⟩ := second.device
  obtain ⟨write, wrote, rfl, rfl, rfl, rfl⟩ := loopback_frame_shown read₁ sent₁ read₂ sent₂
  exact ⟨write, wrote, by rw [shown, shown', shown₁, shown₂, quiet₁, quiet₂, quiet₃, replay_nil last]; rfl⟩

#print axioms owned_loopback_exchange_runs
#print axioms owned_loopback_exchange_device

end StackGlue.Poll
