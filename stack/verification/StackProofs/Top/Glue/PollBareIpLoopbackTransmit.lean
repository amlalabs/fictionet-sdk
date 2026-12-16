import StackProofs.Top.Glue.PollBareIpLoopbackIpv4Wrap
import StackProofs.Top.Glue.PollTurnLending
import UdpLayer.Lemmas.Rfc.RangeMut

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec UdpLayerRfc FictionetSpec.Ip
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev octets := core.num.U32.to_be_bytes bareIpLoopbackCidr.address
private abbrev localIp := addresses.Address.V4 octets

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem set_suffix {buf suffix : Slice U8} (sameLength : 20 + suffix.length = buf.length) :
    (buf.setSlice! 20 suffix.val).val = buf.val.take 20 ++ suffix.val := by
  rw [Slice.setSlice!_val]
  have size : 20 + suffix.val.length = buf.val.length := sameLength
  have used : min suffix.val.length (buf.val.length - 20) = suffix.val.length := by omega
  simp only [List.setSlice!, used, List.take_length, size, List.drop_length, List.append_nil]

private theorem whole_prefix (buf : Slice U8) (total : Usize) (full : buf.len = total) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) buf
      { «end» := total } = ok (buf, fun frame => buf.setSlice! 0 frame.val) := by
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  have size : total.val = buf.val.length := congrArg UScalar.val full.symm
  rw [ite_eq_left (le_of_eq size)]
  congr 1
  apply Prod.ext
  · apply Slice.ext
    simp [List.slice, size]
  · rfl

private theorem whole_writeback (buf frame : Slice U8) (full : frame.length = buf.length) :
    buf.setSlice! 0 frame.val = frame := by
  apply Slice.ext
  rw [Slice.setSlice!_val]
  have size : frame.val.length = buf.val.length := full
  simp [List.setSlice!, size]

/-- The selected bare-IP UDP egress step serializes the exact datagram into
the actual device's transmit slice and queues the resulting IPv4 frame for
receive. It consumes exactly the first row's queued entry. -/
theorem bare_ip_loopback_udp_step_sent
    (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (stamp : time.Instant)
    (a b : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8) (len total : Usize)
    (ready : BareIpLoopbackIpv4Ready s.stack.ip.host)
    (plan : tx.Stack.prepare_udp_ip mem s.stack ss.udp.udp =
      ok (.Emit ⟨20#usize, total, (bareIpLoopbackUdpHeader len none .Want).requested⟩,
        { s.stack with turn := .Second }, { ss.udp.udp with chosen := 0#usize }))
    (rows : ss.udp.udp.rows.slice.val = [a, b]) (view : UdpQueue.View metaRead payloadRead a.tx [m] met pay)
    (source : ss.udp.udp.source4 = bareIpLoopbackCidr.address)
    (srcPort : U16) (held : m.entry = .Outbound srcPort .Held 0#u8 none .Want)
    (localAddr : m.local = .V4 (Array.repeat 4#usize 0#u8)) (remote : m.remote = localIp)
    (length : len.val = 8 + m.len.val) (fits : len.val ≤ 1480) (frameSize : total.val = 20 + len.val) :
    ∃ (next : iface.InterfaceOf R0 MB0) (out : AppVecSockets) (a' : Row) (frame : Slice U8) (packet : Ipv4Datagram),
      iface.egress.InterfaceOf.udp_step true bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
        s stamp ⟨[], none⟩ ss = ok (.Sent, next, ⟨[frame], none⟩, out) ∧
      out.udp.udp.rows.slice.val = [a', b] ∧ a'.tx.len = 0#usize ∧ a'.rx = a.rx ∧ a' = { a with tx := a'.tx } ∧
      out.udp.entries = ss.udp.entries ∧ out.config_gen = ss.config_gen ∧
      out.udp.udp = { ss.udp.udp with rows := out.udp.udp.rows, chosen := core.num.Usize.MAX, turn := 1#usize } ∧
      next = { s with stack := { s.stack with turn := .First, ip := { s.stack.ip with
          host := { s.stack.ip.host with
            now := max (Machines.callNow s.stack.last_now) s.stack.ip.host.now
            last4 := (bareIpLoopbackCidr.address, some bareIpLoopbackCidr.address)
            last4_until := core.num.U64.MAX } } } } ∧ frame.len = total ∧
      Ipv4Encodes packet (octs frame.val) ∧ packet.header.ihl.toNat = 5 ∧
      packet.header.totalLength.toNat = total.val ∧ packet.header.df = true ∧
      packet.header.mf = false ∧ packet.header.fragmentOffset.toNat = 0 ∧
      packet.header.protocol.toNat = PROTOCOL.val ∧
      packet.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      packet.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      packet.payload = octs (frame.val.drop 20) ∧
      (frame.val.drop 20).drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := bareIpLoopbackUdpAddresses }
        ⟨srcPort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ packet.payload ∧
      ∃ scratch udpWire : Slice U8,
        scratch.length = 8 + m.len.val ∧
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem
          { ss.udp.udp with chosen := 0#usize } s.stack.last_now scratch =
          ok (out.udp.udp, udpWire) ∧
        udpWire.val = frame.val.drop 20 := by
  obtain ⟨buf, put, grant, grantLen, send⟩ := bare_ip_loopback_transmit stamp total
  have lent := lent_exact_grant (driver := bareIpLoopbackDevice) ⟨[], none⟩ stamp total buf put grant grantLen
  have enough : total.val ≤ buf.length := le_of_eq (congrArg UScalar.val grantLen.symm)
  have headerFits : (20#usize : Usize) ≤ total := by change 20 ≤ total.val; omega
  let range : core.ops.range.Range Usize := ⟨20#usize, total⟩
  obtain ⟨payload, putPayload, window, windowSpec⟩ := range_mut_spec range buf headerFits enough
  have windowRun : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice U8) buf { start := 20#usize, «end» := total } =
      ok (payload, putPayload) := window
  have room : payload.length = len.val := by
    have exactLength : payload.length = total.val - 20 := windowSpec.length
    omega
  let pre : AppVecUdpState := { ss.udp.udp with chosen := 0#usize }
  obtain ⟨afterUdp, a', udpWire, emit, afterRows, empty, emptyRx, socketFrame, udpFrame, udpSize, udpData, udpEncoded⟩ :=
    bare_ip_loopback_udp_emit pre a b m met pay payload len s.stack.last_now rows rfl view source
      srcPort none .Want held localAddr remote length room fits
  let mid := putPayload udpWire
  have assembled : mid.val = buf.val.take 20 ++ udpWire.val := by
    change (putPayload udpWire).val = _
    rw [windowSpec.write]
    apply set_suffix
    change 20 + udpWire.length = buf.len.val
    rw [udpSize, grantLen, frameSize]
  have midLength : mid.length = total.val := by
    change mid.val.length = _
    rw [assembled, List.length_append, List.length_take, Nat.min_eq_left (le_trans (by omega) enough)]
    exact (congrArg (20 + ·) udpSize).trans frameSize.symm
  have midBody : mid.val.drop 20 = udpWire.val := by
    rw [assembled]
    apply List.drop_left'
    rw [List.length_take, Nat.min_eq_left (le_trans (by omega) enough)]
  have wrapRoom : 20 ≤ mid.length ∧ mid.length ≤ 65535 := by omega
  obtain ⟨ip', frame, packet, wrap, ipFrame, packetSize, wireData, encoded, ihl, ipLength, df, mf, off, _, proto,
    src, dst, packetData⟩ := bare_ip_loopback_ipv4_wrap s.stack.ip ready s.stack.last_now len mid wrapRoom
  have frameBody := wireData.trans midBody
  have ipBytes : frame.len = total := UScalar.eq_of_val_eq (packetSize.trans midLength)
  have putFrame : mid.setSlice! 0 frame.val = frame := whole_writeback mid frame packetSize
  let txPlan : tx.IpPlan := ⟨20#usize, total, (bareIpLoopbackUdpHeader len none .Want).requested⟩
  let stack' : Stack R0 MB0 := { s.stack with ip := ip', turn := .First }
  have serialized : tx.Stack.emit_udp_ip mem { s.stack with turn := .Second } pre txPlan buf =
      ok (stack', afterUdp, frame) := by
    unfold tx.Stack.emit_udp_ip
    simp only [txPlan, headerFits, grantLen, le_refl, decide_true, Bool.and_self, ↓reduceIte]
    apply thenOk windowRun
    apply thenOk emit
    exact thenOk (whole_prefix mid total (UScalar.eq_of_val_eq midLength))
      (thenOk wrap (congrArg (fun bytes => ok (stack', afterUdp, bytes)) putFrame))
  let txSockets : AppVecSockets := { ss with udp := { ss.udp with udp := pre } }
  let out : AppVecSockets := { ss with udp := { ss.udp with udp := afterUdp } }
  have sent : iface.egress.InterfaceOf.send_udp_ip bareIpLoopbackDevice vecTcpSocketsMemory udpMemory
      { s.stack with turn := .Second } txSockets txPlan stamp ⟨[], none⟩ =
      ok (true, stack', out, ⟨[frame], none⟩) := by
    unfold iface.egress.InterfaceOf.send_udp_ip
    apply thenOk lent
    exact thenOk serialized (thenOk (send frame) rfl)
  have delivered : packet.payload = octs (frame.val.drop 20) := by rw [packetData, wireData]
  refine ⟨{ s with stack := stack' }, out, a', frame, packet, ?_, afterRows, empty, emptyRx, socketFrame, rfl, rfl, udpFrame, ?_,
    ipBytes, encoded, ihl, ipLength.trans midLength, df, mf, off, proto, src, dst, delivered, ?_, ?_,
    payload, udpWire, room.trans length, emit, frameBody.symm⟩
  · unfold iface.egress.InterfaceOf.udp_step
    exact thenOk plan (thenOk sent rfl)
  · simp only [stack' , ipFrame]
  · rw [frameBody]
    exact udpData
  · rw [delivered, frameBody]
    exact udpEncoded

#print axioms bare_ip_loopback_udp_step_sent

end StackGlue.Poll
