import StackProofs.Lemmas.SampleRoom

import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceLoopbackDevice
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeCold
import StackProofs.Top.Glue.PollToldSockets
import StackProofs.Top.Glue.PollUdpSizesUnread

/-! # A public trace that a network really runs: one datagram from socket to socket

Borrowed storage, a bare-IP loopback device, two UDP sockets. `loopback_exchange_runs` gives
the constructors' runs and thirteen public calls, each with its native run and its answer: the
datagram sent on the first socket is read on the second, octet for octet, with the ports and
addresses of the sender. The device is empty at the end and the reader has nothing more to
read. So the premises of `public_net_trace_correspondence` hold for a network whose polls do
send and deliver. `loopback_exchange_device` says what every replay of those calls shows of the
device: the one frame, written by the first poll and read by the second. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Borrowed storage over the bare-IP loopback. -/
abbrev LoopbackNet : PublicProfile := .borrowed IpMemory.owned bareIpLoopbackDevice .Off

local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private theorem bind_run {s s' : AppBorrowSockets} {h : sockets.UdpHandle} {port : U16}
    {answer : core.result.Result Unit sockets.udp.BindError} (ran : borrowedUdpBind s h port = ok (answer, s')) :
    ∃ next, sockets.udp_calls.UdpSockets.bind LoopbackNet.udp s.udp h { address := none, port } = ok (answer, next) ∧
      s' = { s with udp := next } := by
  unfold borrowedUdpBind at ran
  rw [StackEffect.socket_set_udp_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨_, next⟩, run, done⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj done
  exact ⟨next, run, rfl⟩

private theorem send_run {s s' : AppBorrowSockets} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {i : ifaceOn! LoopbackNet.link LoopbackNet.ip}
    (ran : borrowedUdpSend s i h data to_ = ok (answer, s')) :
    ∃ next, sockets.udp_calls.UdpSockets.send_slice LoopbackNet.udp LoopbackNet.link.mem LoopbackNet.ip.mem s.udp i h data to_ = ok (answer, next) ∧
      s' = { s with udp := next } := by
  unfold borrowedUdpSend at ran
  rw [StackEffect.socket_set_udp_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨_, next⟩, run, done⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj done
  exact ⟨next, run, rfl⟩

private theorem recv_run {s s' : AppBorrowSockets} {h : sockets.UdpHandle} {out filled : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : borrowedUdpRecv s h out = ok (answer, s', filled)) :
    ∃ next, sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp s.udp h out = ok (answer, next, filled) ∧
      s' = { s with udp := next } := by
  unfold borrowedUdpRecv at ran
  rw [StackEffect.socket_set_udp_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨_, next, _⟩, run, done⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj done
  exact ⟨next, run, rfl⟩

private theorem recv_same {s : AppBorrowSockets} {h : sockets.UdpHandle} {out filled : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : borrowedUdpRecv s h out = ok (answer, s, filled)) :
    sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp s.udp h out = ok (answer, s.udp, filled) := by
  obtain ⟨next, run, same_⟩ := recv_run ran
  obtain rfl : next = s.udp := (congrArg sockets.SocketSet.udp same_).symm
  exact run

/-- The public calls of one exchange, in order, each with its native run. The sockets of `handleA` and
`handleB` are the two the set gave out. `pkt` is the frame on the loopback between the two polls. -/
structure LoopbackExchange (portA portB : U16) (data out : Slice U8) (iface0 : LoopbackNet.Iface)
    (ss : LoopbackNet.Sockets) where
  (iface1 iface2 iface3 : LoopbackNet.Iface)
  (added₁ added₂ bound₁ bound₂ told emitted delivered : LoopbackNet.Sockets)
  (queued taken : LoopbackNet.UdpTable)
  (handleA handleB : sockets.UdpHandle)
  mintedA : handleA.tag ≠ 0#u64
  mintedB : handleB.tag ≠ 0#u64
  (pkt filled : Slice U8)
  count : Usize
  addA : sockets.SocketSet.add_udp LoopbackNet.tcp LoopbackNet.udp ss sampleUdpBuffers = ok (.Ok handleA, added₁)
  addB : sockets.SocketSet.add_udp LoopbackNet.tcp LoopbackNet.udp added₁ sampleUdpBuffers = ok (.Ok handleB, added₂)
  /-- The interface has no address yet. -/
  bindA : iface.InterfaceOf.bind_udp LoopbackNet.link.mem LoopbackNet.ip.mem LoopbackNet.tcp LoopbackNet.udp iface0 added₂ handleA ⟨none, portA⟩ = ok (.Ok (), bound₁)
  bindB : iface.InterfaceOf.bind_udp LoopbackNet.link.mem LoopbackNet.ip.mem LoopbackNet.tcp LoopbackNet.udp iface0 bound₁ handleB ⟨none, portB⟩ = ok (.Ok (), bound₂)
  setIpAddrs : iface.InterfaceOf.set_ip_addrs LoopbackNet.link.mem LoopbackNet.ip.mem LoopbackNet.tcp LoopbackNet.udp iface0 bareIpLoopbackCidrs bound₂ =
    ok (true, iface1, told)
  send : sockets.udp_calls.UdpSockets.send_slice LoopbackNet.udp LoopbackNet.link.mem LoopbackNet.ip.mem told.udp iface1 handleA data
    ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)
  /-- Before a poll neither socket has anything to read. -/
  earlyA : sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp queued handleA out =
    ok (.Err .WouldBlock, queued, out)
  earlyB : sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp queued handleB out =
    ok (.Err .WouldBlock, queued, out)
  firstPoll : iface.InterfaceOf.poll LoopbackNet.link.mem LoopbackNet.ip.mem LoopbackNet.driver LoopbackNet.tcp LoopbackNet.udp iface1 iface1.now ⟨[], none⟩
    { told with udp := queued } = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, emitted)
  secondPoll : iface.InterfaceOf.poll LoopbackNet.link.mem LoopbackNet.ip.mem LoopbackNet.driver LoopbackNet.tcp LoopbackNet.udp iface2 iface2.now
    ⟨[pkt], none⟩ emitted = ok (.SocketStateChanged, iface3, ⟨[], none⟩, delivered)
  /-- The sender does not read its own datagram. -/
  lateA : sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp delivered.udp handleA out =
    ok (.Err .WouldBlock, delivered.udp, out)
  recvB : sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp delivered.udp handleB out =
    ok (.Ok (count, ⟨⟨.V4 borrowedBareIpLoopbackOctets, portA⟩, some (.V4 borrowedBareIpLoopbackOctets)⟩), taken,
      filled)
  /-- It is read once. -/
  againB : sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp taken handleB out =
    ok (.Err .WouldBlock, taken, out)

namespace LoopbackExchange

variable {portA portB : U16} {data out : Slice U8} {iface0 : LoopbackNet.Iface} {ss : LoopbackNet.Sockets}

/-- The state the constructors made. -/
abbrev initial (iface0 : LoopbackNet.Iface) (ss : LoopbackNet.Sockets) : LoopbackNet.State := ⟨iface0, ⟨[], none⟩, ss⟩

variable (e : LoopbackExchange portA portB data out iface0 ss)

/-- The state at the end: the device is empty. -/
abbrev final : LoopbackNet.State := ⟨e.iface3, ⟨[], none⟩, { e.delivered with udp := e.taken }⟩

/-- The setup, up to the send: the sockets are bound while the interface has no address. -/
def setUp {last : LoopbackNet.State} (rest : PublicTrace LoopbackNet ⟨e.iface1, ⟨[], none⟩, e.told⟩ last) :
    PublicTrace LoopbackNet (initial iface0 ss) last :=
  .cons (.addUdp _ (.Ok e.handleA) e.added₁ e.addA) <|
  .cons (.addUdp _ (.Ok e.handleB) e.added₂ e.addB) <|
  .cons (.bindUdp e.handleA e.mintedA ⟨none, portA⟩ (.Ok ()) e.bound₁ e.bindA) <|
  .cons (.bindUdp e.handleB e.mintedB ⟨none, portB⟩ (.Ok ()) e.bound₂ e.bindB) <|
  .cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.told e.setIpAddrs) rest

/-- The whole exchange: the setup, the send, two reads that find nothing, the two polls and the reads
after them. -/
def calls : PublicTrace LoopbackNet (initial iface0 ss) e.final := e.setUp <|
  .cons (.udpSendSlice e.handleA e.mintedA data ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, none⟩ (.Ok ()) e.queued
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
    (.Ok (e.count, ⟨⟨.V4 borrowedBareIpLoopbackOctets, portA⟩, some (.V4 borrowedBareIpLoopbackOctets)⟩)) e.taken
    e.filled (StackEffect.udp_view_recv_slice _ ▸ e.recvB)) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out (.Err .WouldBlock) e.taken out
    (StackEffect.udp_view_recv_slice _ ▸ e.againB)) <| .nil _

end LoopbackExchange

/-- A network is constructed and runs the whole exchange, for any keys, any two ports and any data that
fits. The frame between the polls is one IPv4 datagram with the UDP datagram in it, the reader gets the
octets sent, and its count is their number. -/
theorem loopback_exchange_runs (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize) (portA portB : U16)
    (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (distinctPorts : portA ≠ portB)
    (data out : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452)
    (outFits : data.length ≤ out.length) :
    ∃ (iface0 : LoopbackNet.Iface) (ss : LoopbackNet.Sockets)
      (_ : PublicNetStart LoopbackNet (LoopbackExchange.initial iface0 ss))
      (e : LoopbackExchange portA portB data out iface0 ss) (udpOut : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram),
      e.handleA ≠ e.handleB ∧ e.count.val = data.length ∧ e.filled.val.take e.count.val = data.val ∧
      FictionetSpec.Ip.Ipv4Encodes d (wire e.pkt.val) ∧ d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧ d.header.protocol.toNat = 17 ∧
      d.payload = wire udpOut.val ∧
      Udp.Encodes
        { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val) (wire borrowedBareIpLoopbackOctets.val)
            (by decide) (by decide) }
        ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val) := by
  obtain ⟨iface0, iface1, iface2, iface3, tcpHost, udpState, ss, s₁, s₂, s₃, s₄, told, queued, s₆, s₇, s₈, hA, hB, pkt,
    udpOut, buf, count, d, cfg, start, pair, tells, send, addresses, picked, reaches, earlyA, earlyB, poll1, _, encodes, src, dst,
    proto, payload, _, _, udpEncodes, poll2, lateA, _, got, total, octets, _, againB⟩ :=
    standard_borrowed_cold_udp_bare_ip_loopback_exchange StackEffect.sampleOwned_room StackEffect.sampleIp_room sources ports ipv4Ids stamp id tcpKey udpKey portA portB nonzeroA
      nonzeroB distinctPorts data out nonempty fits outFits
  have cold {table : LoopbackNet.UdpTable} {rows} (same : table.udp = { ss.udp.udp with rows })
      (each : ∀ row ∈ rows.val, UdpLayerTop.Unsourced row) : UnsourcedTable LoopbackNet.udp table :=
    ⟨by rw [same]; exact start.udpAddresses, by rw [same]; exact start.udpSource4,
      by rw [same]; exact start.udpSource6, by rw [same]; exact rows_unsourced rfl rfl rfl rfl each⟩
  have quiet : UdpLayerTop.Unsourced concreteEmptySocket := ⟨rfl, rfl, rfl, rfl⟩
  have cold₂ : UnsourcedTable LoopbackNet.udp s₂.udp :=
    cold (rows := concreteUdpArenas.rows) (by rw [pair.udp₂, ← start.udpRows]; rfl)
      (List.forall_mem_cons.mpr ⟨quiet, List.forall_mem_singleton.mpr quiet⟩)
  have cold₃ : UnsourcedTable LoopbackNet.udp s₃.udp :=
    cold pair.udp₃ (List.forall_mem_cons.mpr ⟨⟨rfl, rfl, rfl, rfl⟩, List.forall_mem_singleton.mpr quiet⟩)
  have fresh : s₄.config_gen = 0#u64 := (congrArg sockets.SocketSet.config_gen pair.rest).trans start.configGen
  have marked : StackConfigGenMarked iface1.stack.config_gen := by
    obtain ⟨_, kept, off⟩ := has_aux_flag_aux_gen_set iface1.stack.config_gen false
    exact ⟨cfg.configGenNz, Library.ok_inj (cfg.configGenNoAux.symm.trans kept) ▸ off⟩
  have unaddressed := bare_ip_loopback_unaddressed cfg.ifaceNew
  obtain ⟨u₃, bindA, rfl⟩ := bind_run pair.bindA
  obtain ⟨u₄, bindB, rfl⟩ := bind_run pair.bindB
  obtain ⟨u₅, sent, rfl⟩ := send_run (send _ iface1 addresses picked reaches (loopback_send_fits cfg.sizesEq fits))
  obtain ⟨u₈, recvB, rfl⟩ := recv_run got
  refine ⟨iface0, ss,
    { address := none, linkSources := sources, ports, ipv4Ids, device := ⟨[], none⟩, now := stamp
      linkArenas := _, ipArenas := _, packetBytes := 1500#usize, waiting := StackEffect.sampleIp_waiting
      fresh := iface0, receiveLimit := iface0.stack.link.receive_limit, id, tcpCfg := concreteTcpCfg, tcpArenas := concreteTcpArenas
      tcpKey, cookieKey := none, tcpFresh := tcpHost, tcpHost, tcpEntries := Slice.new _, udpCfg := concreteUdpCfg
      udpHost := coldBorrowedUdpHost udpKey, udpArenas := coldBorrowedUdpArenas, udp := udpState
      udpEntries := concreteUdpEntries, ifaceNew := cfg.ifaceNew
      limited := interface_set_receive_limit _ _
      tcpNew := start.tcpNew, installed := rfl, udpNew := start.udpNew, socketsNew := start.sockNew },
    { iface1, iface2, iface3, added₁ := s₁, added₂ := s₂, told, emitted := s₆, delivered := s₇
      bound₁ := { s₂ with udp := sized u₃ iface0.stack.sizes }, bound₂ := { s₂ with udp := sized u₄ iface0.stack.sizes }
      queued := u₅, taken := u₈, handleA := hA, handleB := hB, mintedA := pair.mintedA, mintedB := pair.mintedB, pkt
      filled := buf, count, addA := pair.addA, addB := pair.addB
      bindA := bind_udp_unsourced (borrowUdpLayerRfcLawfulMeta .Off) rfl (fun _ _ => rfl) unaddressed cold₂ nonzeroA bindA
      bindB := bind_udp_unsourced (next := sized _ iface0.stack.sizes) (borrowUdpLayerRfcLawfulMeta .Off) rfl
        (fun _ _ => rfl) unaddressed (cold₃.sized _) nonzeroB (bind_sized _ nonzeroB bindB)
      setIpAddrs := set_ip_addrs_first cfg.ifaceSetIpAddrs fresh marked (tells.sized _)
      send := sent, earlyA := recv_same earlyA, earlyB := recv_same earlyB, firstPoll := poll1, secondPoll := poll2
      lateA := recv_same lateA, recvB, againB := recv_same againB },
    udpOut, d, pair.distinct, total, octets, encodes, src, dst, proto, payload, udpEncodes⟩

/-! The device in every replay -/

/-- Every replay of the exchange shows the same of the device: one frame, written and then read. -/
theorem loopback_exchange_device {portA portB : U16} {data out : Slice U8} {iface0 : LoopbackNet.Iface}
    {ss : LoopbackNet.Sockets} (e : LoopbackExchange portA portB data out iface0 ss) {start last : PublicModel LoopbackNet}
    {seen : List (PublicObservation LoopbackNet)} (replay : PublicReplay LoopbackNet e.calls start last seen) :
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

#print axioms loopback_exchange_runs
#print axioms loopback_exchange_device

end StackGlue.Poll
