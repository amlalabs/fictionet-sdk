import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceLoopbackReplay
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceConcreteProfile
import StackProofs.Top.Glue.PollBareIpLoopbackOwnedSend
import StackProofs.Top.Glue.ClockedSocketsSelf

/-! # A public trace over owned storage: one datagram from socket to socket

The owned counterpart of the borrowed exchange. The sockets own their vectors, the device is a
bare-IP loopback, and the constructors leave TCP without a device MTU, which the first poll sets.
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
abbrev OwnedLoopbackNet : PublicProfile := .owned 7172#usize 6000#usize bareIpLoopbackDevice .Off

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
  (added₁ added₂ emitted delivered : OwnedLoopbackNet.Sockets)
  (bound₁ bound₂ queued taken : OwnedLoopbackNet.UdpTable)
  (handleA handleB : sockets.UdpHandle)
  mintedA : handleA.tag ≠ 0#u64
  mintedB : handleB.tag ≠ 0#u64
  (pkt filled : Slice U8)
  count : Usize
  setIpAddrs : iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = ok (true, iface1)
  addA : sockets.SocketSet.add_udp OwnedLoopbackNet.tcp OwnedLoopbackNet.udp ss = ok (.Ok handleA, added₁)
  addB : sockets.SocketSet.add_udp OwnedLoopbackNet.tcp OwnedLoopbackNet.udp added₁ = ok (.Ok handleB, added₂)
  bindA : sockets.udp_calls.UdpSockets.bind OwnedLoopbackNet.udp added₂.udp handleA { address := none, port := portA } =
    ok (.Ok (), bound₁)
  bindB : sockets.udp_calls.UdpSockets.bind OwnedLoopbackNet.udp bound₁ handleB { address := none, port := portB } =
    ok (.Ok (), bound₂)
  send : sockets.udp_calls.UdpSockets.send_slice OwnedLoopbackNet.udp bound₂ iface1.stack handleA data
    ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)
  /-- Before a poll neither socket has anything to read. -/
  earlyA : sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp queued handleA out =
    ok (.Err .WouldBlock, queued, out)
  earlyB : sockets.udp_calls.UdpSockets.recv_slice OwnedLoopbackNet.udp queued handleB out =
    ok (.Err .WouldBlock, queued, out)
  firstPoll : iface.InterfaceOf.poll OwnedLoopbackNet.driver OwnedLoopbackNet.tcp OwnedLoopbackNet.udp iface1
    iface1.now ⟨[], none⟩ { added₂ with udp := queued } = ok (.SocketStateChanged, iface2, ⟨[pkt], none⟩, emitted)
  secondPoll : iface.InterfaceOf.poll OwnedLoopbackNet.driver OwnedLoopbackNet.tcp OwnedLoopbackNet.udp iface2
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

/-- The whole exchange: the setup, the send, two reads that find nothing, the two polls and the reads
after them. -/
def calls : PublicTrace OwnedLoopbackNet (initial iface0 ss) e.final :=
  .cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.setIpAddrs) <|
  .cons (.addUdp (.Ok e.handleA) e.added₁ e.addA) <|
  .cons (.addUdp (.Ok e.handleB) e.added₂ e.addB) <|
  .cons (.bindUdp e.handleA e.mintedA { address := none, port := portA } (.Ok ()) e.bound₁ e.bindA) <|
  .cons (.bindUdp e.handleB e.mintedB { address := none, port := portB } (.Ok ()) e.bound₂ e.bindB) <|
  .cons (.udpSendSlice e.handleA e.mintedA data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ (.Ok ()) e.queued
    e.send) <|
  .cons (.udpRecvSlice e.handleA e.mintedA out (.Err .WouldBlock) e.queued out e.earlyA) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out (.Err .WouldBlock) e.queued out e.earlyB) <|
  .cons (.poll e.iface1.now .SocketStateChanged ⟨e.iface2, ⟨[e.pkt], none⟩, e.emitted⟩ e.firstPoll) <|
  .cons (.poll e.iface2.now .SocketStateChanged ⟨e.iface3, ⟨[], none⟩, e.delivered⟩ e.secondPoll) <|
  .cons (.udpRecvSlice e.handleA e.mintedA out (.Err .WouldBlock) e.delivered.udp out e.lateA) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out
    (.Ok (e.count, ⟨⟨.V4 bareIpLoopbackOctets, portA⟩, some (.V4 bareIpLoopbackOctets)⟩)) e.taken
    e.filled e.recvB) <|
  .cons (.udpRecvSlice e.handleB e.mintedB out (.Err .WouldBlock) e.taken out e.againB) <| .nil _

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

private theorem frame_fits_usize (frame : Slice U8) : frame.len ≤ core.num.Usize.MAX := by
  change frame.len.val ≤ Usize.max
  have bound := frame.len.hBounds
  scalar_tac

private theorem sync_link_due_after_ip {R MB : Usize} (s : Stack R MB) (ip : StackEffect.StackIp R MB)
    (turn : layer.Turn) (fixed : Stack.sync_link_due s = ok s) :
    Stack.sync_link_due { s with ip, turn } = ok { s with ip, turn } := by
  rw [StackEffect.sync_link_due_eq] at fixed ⊢
  by_cases early : s.link.due < s.link.arp_due
  all_goals
    simp only [early, ↓reduceIte] at fixed ⊢
    exact congrArg (fun st : Stack R MB => ok { st with ip, turn }) (Result.ok_injective fixed)

/-- A network with owned sockets is constructed and runs the whole exchange, for any keys, any two
ports and any data that fits. The frame between the polls is one IPv4 datagram with the UDP datagram in
it, the reader gets the octets sent, and its count is their number. -/
theorem owned_loopback_exchange_runs (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize) (portA portB : U16)
    (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16) (distinctPorts : portA ≠ portB)
    (data out : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452)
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
  obtain ⟨fresh, s, ss, s₁, s₂, s₃, s₄, queued, synced, a, b, rowA, rowB, m, met, pay, _, make, configured, _, _, source,
    limits, medium, start, pair, bindA, bindB, send, addresses, picked, missing, sync, rows, _, _, _,
    _, _, kept, _, _, atA, atB, rxA, _, emptySendB, loc, remote, toPort, len, ⟨packetLen, _, entry, packetLength, _, _, _⟩, view, _, _, _, _, now, unchanged, _,
    _, _, pollRun, turn, lower, _, tcpIdle, due, input, _, next, sent, final, sender, frame, packet, sentStep, sentRows,
    drained, sentRx, sentEntries, finalUdp, finalGen, _, nextFrame, poll₁, frameLength, framing, ihl, _, _, mf, offset, proto,
    src, dst, payload, _, udpWire, ⟨d, ipTake, ipPacket, startBound, endBound, endpoints, _, unicastSrc, specificDst, _, _,
      readied, poll₂, observe⟩, noDeferred, scratch, _, scratchLength, emit, _⟩ :=
    bare_ip_loopback_owned_send_and_sync sources ports ipv4Ids stamp id tcpKey udpKey portA portB nonzeroA nonzeroB distinctPorts
      data nonempty fits 0#u32
  -- The queue of the receiver after the second poll, read off from the same calls.
  have destination : core.num.U32.from_be_bytes bareIpLoopbackOctets ≠ 0#u32 := by
    unfold bareIpLoopbackOctets
    rw [AddressOctets.u32_from_to]
    decide
  obtain ⟨_, _, _, aRow, bRow, m₀, met₀, pay₀, _, bindA', bindB', send', rowsQ, _, _, view₀, loc₀, remote₀,
    _, _, _, _, _, emptyA, _, _, _, lookupA, lookupB, wildA, wildB, outbound, _, idle, count, remoteA, spaceB⟩ :=
    standard_owned_udp_pair_send start pair portA portB nonzeroA nonzeroB distinctPorts bareIpLoopbackOctets bareIpLoopbackOctets
      destination data nonempty fits
  obtain rfl := (Prod.mk.inj (Library.ok_inj (bindA.symm.trans bindA'))).2
  obtain rfl := (Prod.mk.inj (Library.ok_inj (bindB.symm.trans bindB'))).2
  have short := loopback_send_fits limits fits
  obtain rfl := (Prod.mk.inj (Library.ok_inj
    ((send _ _ s.stack addresses picked short).symm.trans (send' _ _ s.stack addresses picked short)))).2
  have bootOff : facade.has_aux_flag queued.config_gen = ok false := by
    rw [idle.generation]
    simp [facade.has_aux_flag, aux_gen_bit_ok, lift]
  obtain ⟨_, rowA', rowB', _, sync', rows', _, keptQ, _, _, _, rxB, _, _, _, frameA, frameB, native, _, _, reports,
    syncedCount, syncedTcp⟩ :=
    bare_ip_loopback_sync_sockets_slow s (clockedSockets queued s.stack.last_now) aRow bRow m₀ met₀ pay₀ source limits rowsQ
      idle.tcpDeferred idle.udpDeferred bootOff wildA wildB (by assumption) view₀ portA 0#u8 none .Want
      outbound loc₀ bareIpLoopbackOctets remote₀
  obtain rfl := Library.ok_inj (sync.symm.trans sync')
  obtain ⟨rfl, rfl⟩ : rowA = rowA' ∧ rowB = rowB' := by simpa using rows.symm.trans rows'
  have noError : synced.udp.udp.send_error = none := (congrArg Udp.send_error native).trans idle.udpError
  have names : synced.udp.count ≠ 0#usize := by rw [syncedCount, count]; decide
  have mLen : m.len.val = data.length := congrArg UScalar.val len
  obtain ⟨_, sender', _, emit', sentRows', _, _, senderRow, sentUdp, _⟩ :=
    bare_ip_loopback_udp_emit { synced.udp.udp with chosen := 0#usize } rowA rowB m met pay scratch packetLen
      s.stack.last_now rows rfl view ((congrArg (resolved · _ _) loc).trans (bare_ip_loopback_own_resolved _ _))
      portA none .Want entry remote (by omega) (by omega) (by omega)
  obtain rfl := (Prod.mk.inj (Library.ok_inj (emit.symm.trans emit'))).1
  rw [finalUdp] at sentRows' sentUdp
  obtain rfl : sender = sender' := by simpa using sentRows.symm.trans sentRows'
  -- The first poll again, for what it leaves of TCP.
  have waiting : sockets.udp.UdpSockets.waiting udpMemory synced.udp = ok true :=
    bare_ip_loopback_udp_waiting synced rowA rowB rows names (by
      change 0 < rowA.tx.len.val
      simp [view.len])
  have quietStep := bare_ip_loopback_empty_udp_step next sent stamp ⟨[frame], none⟩ sender rowB
    sentRows drained emptySendB (by rw [sentUdp]; exact noDeferred) (by rw [sentUdp])
  have egress := bare_ip_loopback_egress_sends_one s next { synced with udp_quiet := false }
    sent stamp frame lower turn tcpIdle due input noError waiting sentStep quietStep
    (bare_ip_loopback_empty_udp_wake sentRows drained emptySendB)
  have complete := bare_ip_loopback_finish_sent s next { synced with udp_quiet := false }
    sent stamp frame (by change synced.tcp.pending = false; rw [syncedTcp]; exact idle.tcpFacade.1)
    (by change synced.tcp.room_given = false; rw [syncedTcp]; exact idle.tcpFacade.2) egress
  have finalTcp := congrArg sockets.SocketSet.tcp
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Library.ok_inj (poll₁.symm.trans (pollRun.trans complete)))).2).2).2
  -- The second poll again.
  obtain ⟨_, _, make', configured', _, _, _, _, _, _, _, _, _, _, _, noNotices, _, sixCurrent, _, _, _, receiveLimit,
    dueCurrent⟩ := bare_ip_loopback_interface_configure sources ports ipv4Ids stamp
  obtain rfl := Option.some.inj (Prod.mk.inj (Library.ok_inj (make.symm.trans make'))).1
  obtain rfl := (Prod.mk.inj (Library.ok_inj (configured.symm.trans configured'))).2
  have space : OwnedUdpReceiveSpace rowB := by
    rw [frameB]
    exact ⟨spaceB.start, spaceB.empty, spaceB.tail, spaceB.entries, spaceB.payload, spaceB.remote⟩
  obtain ⟨received, receiver, m₁, met₁, pay₁, takeUdp, udpAfter, deliveredRows, receiverRow, view₁, loc₁, remote₁, port₁,
    ⟨check₁, entry₁⟩, octets₁⟩ :=
    bare_ip_loopback_take_udp final.udp.udp sender rowB d frame data portA portB (by rw [finalUdp]; exact sentRows)
      (by rw [senderRow]; exact atA) atB distinctPorts nonzeroB (by rw [senderRow, frameA]) (by rw [frameB])
      (by rw [senderRow, frameA]; exact remoteA) space fits ipPacket startBound endBound (by omega) endpoints
      specificDst unicastSrc (payload ▸ udpWire)
  have nextLower : BareIpLoopbackLowerIdle next.stack := by rw [nextFrame]; exact { lower with }
  have prePull2 := bare_ip_loopback_pull_after_receive next final sender rowB
    (by rw [finalUdp]; exact sentRows) drained emptySendB
    (by rw [finalUdp, sentUdp]; exact noError)
    (by rw [finalTcp]; exact reports.trans idle.tcpReports)
    (by rw [nextFrame]; exact noNotices) nextLower.linkLater (by rw [nextFrame]; exact sixCurrent)
  have arrived := bare_ip_loopback_deliver_udp next.stack { final with udp_quiet := true } frame packet d received framing ihl
    (by
      rw [nextFrame]
      change frame.len ≤ s.stack.link.receive_limit
      rw [receiveLimit]
      exact frame_fits_usize frame)
    (by rw [nextFrame]; exact sync_link_due_after_ip s.stack _ .First dueCurrent)
    (by rw [nextFrame]; exact lower.routes4Empty) ipTake specificDst takeUdp
  have finalClocked : clockedSockets final next.stack.last_now = final :=
    clockedSockets_self final (by rw [finalTcp, nextFrame])
  have nextPoll := bare_ip_loopback_poll_after_send next final { final with udp_quiet := true } _ next.stack stamp frame true
    (by rw [nextFrame]; exact now) (by rw [nextFrame]; exact unchanged) (by rw [nextFrame]; exact medium) finalGen
    (by rw [finalClocked]; exact prePull2) arrived
  have pulled := bare_ip_loopback_pull_after_receive next
    { final with udp := { final.udp with udp := received }, udp_quiet := true } sender receiver deliveredRows drained
    (by rw [receiverRow]; exact emptySendB)
    (by change received.send_error = none; rw [udpAfter, finalUdp, sentUdp]; exact noError)
    (by change final.tcp.host.reports_owed = false; rw [finalTcp]; exact reports.trans idle.tcpReports)
    (by rw [nextFrame]; exact noNotices) nextLower.linkLater (by rw [nextFrame]; exact sixCurrent)
  have finished := bare_ip_loopback_finish_after_receive next
    { final with udp := { final.udp with udp := received }, udp_quiet := true } stamp nextLower (by rw [nextFrame])
    (by change OwnedTcpIdle final.tcp.host; rw [finalTcp]; exact tcpIdle)
    (by change final.tcp.due_at = 0#u64; rw [finalTcp]; exact due) (by change final.tcp.input = false; rw [finalTcp])
    (by change final.tcp.pending = false; rw [finalTcp]; change synced.tcp.pending = false; rw [syncedTcp]
        exact idle.tcpFacade.1)
    (by change final.tcp.room_given = false; rw [finalTcp]; change synced.tcp.room_given = false; rw [syncedTcp]
        exact idle.tcpFacade.2)
  simp only [pulled, Std.bind_ok, Std.uncurry_apply_pair] at nextPoll
  have readiedUdp := congrArg sockets.SocketSet.udp
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Library.ok_inj (poll₂.symm.trans (nextPoll.trans finished)))).2).2).2
  change readied.udp = { final.udp with udp := received } at readiedUdp
  have entries : readied.udp.entries = queued.udp.entries := by
    rw [readiedUdp]
    change final.udp.entries = _
    rw [finalUdp]
    exact sentEntries.trans keptQ
  obtain ⟨total, after, filled, got, counted, octets, again⟩ :=
    read_once readied b 1#usize receiver m₁ met₁ pay₁ out
      (by unfold sockets.udp.UdpSockets.row_of at lookupB ⊢; rw [entries]; exact lookupB)
      (by rw [readiedUdp]; change received.rows.slice.val[(1#usize : Usize).val]? = _; rw [deliveredRows]; rfl)
      view₁ ⟨_, check₁, entry₁⟩ (by rw [octets₁]; exact outFits)
  rw [loc₁, remote₁, port₁] at got
  rw [octets₁] at counted octets
  -- The start and the thirteen calls.
  obtain ⟨_, tcp, udp, makeTcp, makeUdp, made, _⟩ := start.before_sync
  obtain ⟨mintedA, mintedB⟩ := pair_minted start pair
  have clock₂ : next.now = stamp := by rw [nextFrame]; exact now
  obtain ⟨u₃, ranA, rfl⟩ := ownedUdpBind_run bindA
  obtain ⟨u₄, ranB, rfl⟩ := ownedUdpBind_run bindB
  obtain ⟨u₅, ranSend, rfl⟩ := ownedUdpSend_run (send _ _ s.stack addresses picked short)
  obtain ⟨u₈, recvB, rfl⟩ := recv_run got
  exact ⟨fresh, ss,
    { address := none, linkSources := sources, ports, ipv4Ids, device := ⟨[], none⟩, now := stamp, fresh
      receiveLimit := fresh.stack.link.receive_limit, id, tcpCfg := _, tcpArenas := _, tcpKey, cookieKey := none
      tcpFresh := tcp, tcpHost := tcp, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _, udp, udpEntries := _
      caps := _, ifaceNew := make, limited := StackEffect.set_receive_limit_kept _, iface := rfl, tcpNew := makeTcp, installed := rfl
      udpNew := makeUdp, socketsNew := made },
    { iface1 := s, iface2 := next, iface3 := next, added₁ := s₁, added₂ := s₂, emitted := final, delivered := readied
      bound₁ := u₃, bound₂ := u₄, queued := u₅, taken := u₈, handleA := a, handleB := b, mintedA, mintedB, pkt := frame
      filled, count := total, setIpAddrs := configured, addA := pair.first, addB := pair.second, bindA := ranA
      bindB := ranB, send := ranSend, earlyA := recv_same (missing out).1, earlyB := recv_same (missing out).2
      firstPoll := now ▸ poll₁, secondPoll := clock₂ ▸ poll₂, lateA := recv_same (observe out outFits).2, recvB
      againB := recv_same again },
    packet, rfl, rfl, rfl, pair.distinct, counted, octets, frameLength, framing, src, dst,
    proto.trans (by unfold PROTOCOL; rfl), payload, udpWire⟩

/-! The device in every replay -/

/-- Every replay of the exchange shows the same of the device: one frame, written and then read. -/
theorem owned_loopback_exchange_device {portA portB : U16} {data out : Slice U8} {iface0 : OwnedLoopbackNet.Iface}
    {ss : OwnedLoopbackNet.Sockets} (e : OwnedLoopbackExchange portA portB data out iface0 ss)
    {start last : PublicModel OwnedLoopbackNet}
    {seen : List (PublicObservation OwnedLoopbackNet)} (replay : PublicReplay OwnedLoopbackNet e.calls start last seen) :
    ∃ write : DeviceTransmitFrame BareIpLoopbackState, write.operation.emitted = e.pkt ∧
      PublicObservation.device seen = [.transmitted write, .received e.pkt] := by
  obtain ⟨_, _, _, quiet0, rest0, rfl⟩ := replay.cons_inv
  obtain ⟨_, _, _, quiet1, rest1, rfl⟩ := rest0.cons_inv
  obtain ⟨_, _, _, quiet2, rest2, rfl⟩ := rest1.cons_inv
  obtain ⟨_, _, _, quiet3, rest3, rfl⟩ := rest2.cons_inv
  obtain ⟨_, _, _, quiet4, rest4, rfl⟩ := rest3.cons_inv
  obtain ⟨_, _, _, quiet5, rest5, rfl⟩ := rest4.cons_inv
  obtain ⟨_, _, _, quiet6, rest6, rfl⟩ := rest5.cons_inv
  obtain ⟨_, _, _, quiet7, rest7, rfl⟩ := rest6.cons_inv
  obtain ⟨_, _, _, first, rest8, rfl⟩ := rest7.cons_inv
  obtain ⟨_, _, _, second, rest9, rfl⟩ := rest8.cons_inv
  obtain ⟨_, _, _, quiet10, rest10, rfl⟩ := rest9.cons_inv
  obtain ⟨_, _, _, quiet11, rest11, rfl⟩ := rest10.cons_inv
  obtain ⟨_, _, _, quiet12, rest12, rfl⟩ := rest11.cons_inv
  obtain rfl := rest12.nil_inv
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
  simp only [PublicObservation.device_append]
  have none0 := quiet0.quiet_device (fun _ => rfl)
  have none1 := quiet1.quiet_device (fun _ => rfl)
  have none2 := quiet2.quiet_device (fun _ => rfl)
  have none3 := quiet3.quiet_device (fun _ => rfl)
  have none4 := quiet4.quiet_device (fun _ => rfl)
  have none5 := quiet5.quiet_device (fun _ => rfl)
  have none6 := quiet6.quiet_device (fun _ => rfl)
  have none7 := quiet7.quiet_device (fun _ => rfl)
  have none10 := quiet10.quiet_device (fun _ => rfl)
  have none11 := quiet11.quiet_device (fun _ => rfl)
  have none12 := quiet12.quiet_device (fun _ => rfl)
  rw [shown₁, shown₂, none0, none1, none2, none3, none4, none5, none6, none7, none10, none11, none12]
  rfl

#print axioms owned_loopback_exchange_runs
#print axioms owned_loopback_exchange_device

end StackGlue.Poll
