import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeCold

/-! # A public trace that a network really runs: one datagram from socket to socket

Borrowed storage, a bare-IP loopback device, two UDP sockets. `loopback_exchange_runs` gives
the constructors' runs and thirteen public calls, each with its native run and its answer: the
datagram sent on the first socket is read on the second, octet for octet, with the ports and
addresses of the sender. The device is empty at the end and the reader has nothing more to
read. So the premises of `public_net_trace_correspondence` hold for a network whose polls do
send and deliver. `loopback_exchange_device` says what every replay of those calls shows of the
device: the one frame, written by the first poll and read by the second. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Borrowed storage over the bare-IP loopback. -/
abbrev LoopbackNet : PublicProfile := .borrowed 7172#usize 6000#usize bareIpLoopbackDevice .Off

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
    {answer : core.result.Result Unit sockets.udp.UdpSendError} {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : borrowedUdpSend s st h data to_ = ok (answer, s')) :
    ∃ next, sockets.udp_calls.UdpSockets.send_slice LoopbackNet.udp s.udp st h data to_ = ok (answer, next) ∧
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
  (added₁ added₂ emitted delivered : LoopbackNet.Sockets)
  (bound₁ bound₂ queued taken : LoopbackNet.UdpTable)
  (handleA handleB : sockets.UdpHandle)
  mintedA : handleA.tag ≠ 0#u64
  mintedB : handleB.tag ≠ 0#u64
  (pkt filled : Slice U8)
  count : Usize
  setIpAddrs : iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = ok (true, iface1)
  addA : sockets.SocketSet.add_udp LoopbackNet.tcp LoopbackNet.udp ss = ok (.Ok handleA, added₁)
  addB : sockets.SocketSet.add_udp LoopbackNet.tcp LoopbackNet.udp added₁ = ok (.Ok handleB, added₂)
  bindA : sockets.udp_calls.UdpSockets.bind LoopbackNet.udp added₂.udp handleA { address := none, port := portA } =
    ok (.Ok (), bound₁)
  bindB : sockets.udp_calls.UdpSockets.bind LoopbackNet.udp bound₁ handleB { address := none, port := portB } =
    ok (.Ok (), bound₂)
  send : sockets.udp_calls.UdpSockets.send_slice LoopbackNet.udp bound₂ iface1.stack handleA data
    ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, some (.V4 (Array.repeat 4#usize 0#u8))⟩ = ok (.Ok (), queued)
  /-- Before a poll neither socket has anything to read. -/
  earlyA : sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp queued handleA out =
    ok (.Err .WouldBlock, queued, out)
  earlyB : sockets.udp_calls.UdpSockets.recv_slice LoopbackNet.udp queued handleB out =
    ok (.Err .WouldBlock, queued, out)
  firstPoll : iface.InterfaceOf.poll LoopbackNet.driver LoopbackNet.tcp LoopbackNet.udp iface1 iface1.now ⟨[], none⟩
    { added₂ with udp := queued } = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, emitted)
  secondPoll : iface.InterfaceOf.poll LoopbackNet.driver LoopbackNet.tcp LoopbackNet.udp iface2 iface2.now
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

/-- The whole exchange: the setup, the send, two reads that find nothing, the two polls and the reads
after them. -/
def calls : PublicTrace LoopbackNet (initial iface0 ss) e.final :=
  .cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.setIpAddrs) <|
  .cons (.addUdp (.Ok e.handleA) e.added₁ e.addA) <|
  .cons (.addUdp (.Ok e.handleB) e.added₂ e.addB) <|
  .cons (.bindUdp e.handleA e.mintedA { address := none, port := portA } (.Ok ()) e.bound₁ e.bindA) <|
  .cons (.bindUdp e.handleB e.mintedB { address := none, port := portB } (.Ok ()) e.bound₂ e.bindB) <|
  .cons (.udpSendSlice e.handleA e.mintedA data ⟨⟨.V4 borrowedBareIpLoopbackOctets, portB⟩, some (.V4 (Array.repeat 4#usize 0#u8))⟩ (.Ok ()) e.queued
    e.send) <|
  .cons (.udpRecvSlice e.handleA e.mintedA out (.Err .WouldBlock) e.queued out e.earlyA) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out (.Err .WouldBlock) e.queued out e.earlyB) <|
  .cons (.poll e.iface1.now .SocketStateChanged ⟨e.iface2, ⟨[e.pkt], none⟩, e.emitted⟩ e.firstPoll) <|
  .cons (.poll e.iface2.now .SocketStateChanged ⟨e.iface3, ⟨[], none⟩, e.delivered⟩ e.secondPoll) <|
  .cons (.udpRecvSlice e.handleA e.mintedA out (.Err .WouldBlock) e.delivered.udp out e.lateA) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out
    (.Ok (e.count, ⟨⟨.V4 borrowedBareIpLoopbackOctets, portA⟩, some (.V4 borrowedBareIpLoopbackOctets)⟩)) e.taken
    e.filled e.recvB) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out (.Err .WouldBlock) e.taken out e.againB) <| .nil _

end LoopbackExchange

/-- A network is constructed and runs the whole exchange, for any keys, any two ports and any data that
fits. The frame between the polls is one IPv4 datagram with the UDP datagram in it, the reader gets the
octets sent, and its count is their number. -/
theorem loopback_exchange_runs (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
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
  obtain ⟨iface0, iface1, iface2, iface3, tcpHost, udpState, ss, s₁, s₂, s₃, s₄, s₅, _, s₆, s₇, s₈, hA, hB, _, _, pkt,
    udpOut, buf, count, d, made, configured, start, _, _, _, _, _, _, _, _, _, _, addA, addB, distinct, boundA, boundB, _,
    queued, _, _, earlyA, earlyB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, poll1, _, encodes, src, dst, proto, payload, _,
    _, udpEncodes, poll2, lateA, _, got, total, octets, _, againB⟩ :=
    standard_borrowed_cold_udp_bare_ip_loopback_exchange sources ports stamp id tcpKey udpKey portA portB nonzeroA
      nonzeroB distinctPorts data out nonempty fits outFits
  obtain ⟨mintedA, mintedB⟩ : hA.tag ≠ 0#u64 ∧ hB.tag ≠ 0#u64 := by
    obtain ⟨a, b, t₁, t₂, _, _, _, _, _, _, _, add₁, add₂, _, _, _, _, _, _, first, second, _⟩ :=
      standard_borrowed_cold_udp_pair_send_without_poll start portA portB nonzeroA nonzeroB distinctPorts
        borrowedBareIpLoopbackOctets (by rw [borrowedBareIpLoopbackOctets_from_be_bytes]; decide) data out nonempty fits
    cases Library.ok_inj (add₁.symm.trans addA)
    cases Library.ok_inj (add₂.symm.trans addB)
    exact ⟨first, second⟩
  obtain ⟨u₃, bindA, rfl⟩ := bind_run boundA
  obtain ⟨u₄, bindB, rfl⟩ := bind_run boundB
  obtain ⟨hSrc1, short⟩ : iface1.stack.sources.1 ≠ 0#u32 ∧ data.length ≤ (udpLimits iface1.stack).1.val := by
    obtain ⟨f0, f1, cfg⟩ := bare_ip_loopback_configured sources ports stamp
    obtain rfl := Option.some.inj (Prod.mk.inj (Library.ok_inj (cfg.ifaceNew.symm.trans made))).1
    obtain rfl := (Prod.mk.inj (Library.ok_inj (cfg.ifaceSetIpAddrs.symm.trans configured))).2
    exact ⟨by rw [cfg.sourcesEq]; decide, loopback_send_fits cfg.sizesEq fits⟩
  obtain ⟨u₅, send, rfl⟩ := send_run (queued _ _ iface1.stack hSrc1 short)
  obtain ⟨u₈, recvB, rfl⟩ := recv_run got
  refine ⟨iface0, ss,
    { address := none, linkSources := sources, ports, device := ⟨[], none⟩, now := stamp, fresh := iface0
      receiveLimit := iface0.stack.link.receive_limit, id, tcpCfg := concreteTcpCfg, tcpArenas := concreteTcpArenas
      tcpKey, cookieKey := none, tcpFresh := tcpHost, tcpHost, tcpEntries := Slice.new _, udpCfg := concreteUdpCfg
      udpHost := coldBorrowedUdpHost udpKey, udpArenas := coldBorrowedUdpArenas, udp := udpState
      udpEntries := concreteUdpEntries, caps := concreteCapacities, ifaceNew := made, limited := StackEffect.set_receive_limit_kept _, iface := rfl
      tcpNew := start.tcpNew, installed := rfl, udpNew := start.udpNew, socketsNew := start.sockNew },
    { iface1, iface2, iface3, added₁ := s₁, added₂ := s₂, emitted := s₆, delivered := s₇, bound₁ := u₃, bound₂ := u₄
      queued := u₅, taken := u₈, handleA := hA, handleB := hB, mintedA, mintedB, pkt, filled := buf, count
      setIpAddrs := configured, addA, addB, bindA, bindB, send, earlyA := recv_same earlyA
      earlyB := recv_same earlyB, firstPoll := poll1, secondPoll := poll2, lateA := recv_same lateA, recvB
      againB := recv_same againB },
    udpOut, d, distinct, total, octets, encodes, src, dst, proto, payload, udpEncodes⟩

/-! The device in every replay -/

private theorem loopback_sent {now : time.Instant} {dev done : BareIpLoopbackState}
    {frames : List (GrantFrameOp BareIpLoopbackState)} (trace : TxGrantTrace bareIpLoopbackDevice now dev frames done) :
    done.queue = dev.queue ++ frames.map GrantFrameOp.emitted := by
  induction trace with
  | nil => simp
  | denied transmit unavailable _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    rw [ih]
  | @sent dev done sent len buf emitted written back frames transmit enough emittedLen writeback send _ ih =>
    have exact_ := bareIpLoopbackStorage.exactSlice dev now len buf back transmit
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    cases Library.ok_inj send
    have same_ : emitted.length = buf.length := by
      rw [exact_, grantUsedPrefix_length]; exact congrArg UScalar.val emittedLen
    rw [ih, writeback, grantWriteback_eq_self same_]
    simp

private theorem loopback_read {now : time.Instant} {dev done : BareIpLoopbackState} {frames : List (Slice U8)}
    (trace : RxDeviceTrace bareIpLoopbackDevice now dev frames done) : frames = dev.queue ∧ done.queue = [] := by
  induction trace with
  | @none d d₁ recvNone =>
    obtain ⟨empty, rfl⟩ := Prod.mk.inj (Library.ok_inj recvNone)
    exact ⟨(List.head?_eq_none_iff.mp empty).symm, List.head?_eq_none_iff.mp empty⟩
  | @frame d d₁ d₂ d₃ frame rest recvSome rel _ ih =>
    obtain ⟨head, rfl⟩ := Prod.mk.inj (Library.ok_inj recvSome)
    cases Library.ok_inj rel
    obtain ⟨tail, queued⟩ := List.head?_eq_some_iff.mp head
    exact ⟨by rw [ih.1, queued]; rfl, ih.2⟩

private theorem replay_cons {p : PublicProfile} {a b c : p.State} {call : PublicCall p a b} {rest : PublicTrace p b c}
    {start last : PublicModel p} {seen : List (PublicObservation p)}
    (replay : PublicReplay p (.cons call rest) start last seen) :
    ∃ next head tail, call.Valid p start next head ∧ PublicReplay p rest next last tail ∧ seen = head ++ tail := by
  cases replay with
  | cons step continued => exact ⟨_, _, _, step, continued, rfl⟩

private theorem replay_nil {p : PublicProfile} {a : p.State} {start last : PublicModel p}
    {seen : List (PublicObservation p)} (replay : PublicReplay p (.nil a) start last seen) : seen = [] := by
  cases replay; rfl

private theorem device_append {p : PublicProfile} (a b : List (PublicObservation p)) :
    PublicObservation.device (a ++ b) = PublicObservation.device a ++ PublicObservation.device b :=
  List.filterMap_append

/-- A call that takes no device shows none. -/
private theorem quiet_device {p : PublicProfile} {a b : p.State} {call : PublicCall p a b} {start last : PublicModel p}
    {seen : List (PublicObservation p)} (valid : call.Valid p start last seen)
    (takesNone : ∀ events, call.DeviceCalls events = (events = [])) :
    PublicObservation.device seen = [] := (takesNone _).mp valid.device

/-- Every replay of the exchange shows the same of the device: one frame, written and then read. -/
theorem loopback_exchange_device {portA portB : U16} {data out : Slice U8} {iface0 : LoopbackNet.Iface}
    {ss : LoopbackNet.Sockets} (e : LoopbackExchange portA portB data out iface0 ss) {start last : PublicModel LoopbackNet}
    {seen : List (PublicObservation LoopbackNet)} (replay : PublicReplay LoopbackNet e.calls start last seen) :
    ∃ write : DeviceTransmitFrame BareIpLoopbackState, write.operation.emitted = e.pkt ∧
      PublicObservation.device seen = [.transmitted write, .received e.pkt] := by
  obtain ⟨_, _, _, quiet0, rest0, rfl⟩ := replay_cons replay
  obtain ⟨_, _, _, quiet1, rest1, rfl⟩ := replay_cons rest0
  obtain ⟨_, _, _, quiet2, rest2, rfl⟩ := replay_cons rest1
  obtain ⟨_, _, _, quiet3, rest3, rfl⟩ := replay_cons rest2
  obtain ⟨_, _, _, quiet4, rest4, rfl⟩ := replay_cons rest3
  obtain ⟨_, _, _, quiet5, rest5, rfl⟩ := replay_cons rest4
  obtain ⟨_, _, _, quiet6, rest6, rfl⟩ := replay_cons rest5
  obtain ⟨_, _, _, quiet7, rest7, rfl⟩ := replay_cons rest6
  obtain ⟨_, _, _, first, rest8, rfl⟩ := replay_cons rest7
  obtain ⟨_, _, _, second, rest9, rfl⟩ := replay_cons rest8
  obtain ⟨_, _, _, quiet10, rest10, rfl⟩ := replay_cons rest9
  obtain ⟨_, _, _, quiet11, rest11, rfl⟩ := replay_cons rest10
  obtain ⟨_, _, _, quiet12, rest12, rfl⟩ := replay_cons rest11
  obtain rfl := replay_nil rest12
  obtain ⟨_, frames₁, writes₁, _, read₁, sent₁, shown₁⟩ := first.device
  obtain ⟨_, frames₂, writes₂, _, read₂, sent₂, shown₂⟩ := second.device
  obtain ⟨rfl, empty₁⟩ := loopback_read read₁
  obtain ⟨rfl, empty₂⟩ := loopback_read read₂
  have one := loopback_sent sent₁
  have none_ := loopback_sent sent₂
  rw [empty₁, List.nil_append] at one
  rw [empty₂, List.nil_append] at none_
  obtain rfl : writes₂ = [] := List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp none_.symm)
  obtain ⟨op, ops, wrote⟩ := List.map_eq_singleton_iff.mp one.symm
  obtain ⟨write, rfl, rfl⟩ := List.map_eq_singleton_iff.mp ops
  refine ⟨write, wrote, ?_⟩
  simp only [device_append]
  have none0 := quiet_device quiet0 (fun _ => rfl)
  have none1 := quiet_device quiet1 (fun _ => rfl)
  have none2 := quiet_device quiet2 (fun _ => rfl)
  have none3 := quiet_device quiet3 (fun _ => rfl)
  have none4 := quiet_device quiet4 (fun _ => rfl)
  have none5 := quiet_device quiet5 (fun _ => rfl)
  have none6 := quiet_device quiet6 (fun _ => rfl)
  have none7 := quiet_device quiet7 (fun _ => rfl)
  have none10 := quiet_device quiet10 (fun _ => rfl)
  have none11 := quiet_device quiet11 (fun _ => rfl)
  have none12 := quiet_device quiet12 (fun _ => rfl)
  rw [shown₁, shown₂, none0, none1, none2, none3, none4, none5, none6, none7, none10, none11, none12]
  rfl

#print axioms loopback_exchange_runs
#print axioms loopback_exchange_device

end StackGlue.Poll
