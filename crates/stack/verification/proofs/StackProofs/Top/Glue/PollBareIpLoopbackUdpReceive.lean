import StackProofs.Top.Glue.PollBareIpLoopbackUdpDecode
import StackProofs.Top.Glue.PollStandardOwnedUdpReceive
import StackProofs.Top.Glue.PollBareIpLoopbackSocketSync

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev addr := bareIpLoopbackCidr.address
private abbrev localIp := addresses.Address.V4 (core.num.U32.to_be_bytes addr)

/-- Native UDP lookup skips the first row and selects the second row
solely from their distinct bound ports and the wildcard receive filters. -/
theorem bare_ip_loopback_find_receiver (u : AppVecUdpState) (a b : Row) (portA portB : U16)
    (rows : u.rows.slice.val = [a, b]) (aPort : a.port = portA) (bPort : b.port = portB)
    (different : portA ≠ portB) (nonzero : portB ≠ 0#u16)
    (aAddress : a.address = none) (bAddress : b.address = none)
    (aRemote : a.remote = none) (bRemote : b.remote = none) :
    UdpEffect.FindRun mem u portB (some localIp) localIp portA (some 1#usize) := by
  have count := (owned_two_rows.mpr rows).count
  have first := owned_udp_layer_row_at u 0#usize a (by rw [rows]; rfl)
  have second := owned_udp_layer_row_at u 1#usize b (by rw [rows]; rfl)
  refine .mk count (.hit (i := 1#usize) (by decide) (by decide) ?_ ?_)
  · intro i _ below
    have zero : i = 0#usize := by
      apply UScalar.eq_of_val_eq
      scalar_tac
    rw [zero]
    refine .mismatch (bt := true) (br := true) first ?_ ?_ ?_
    · rw [aAddress]; exact .wildcard
    · rw [aRemote]; exact .unconnected
    · simp [aPort, different]
  · refine .found (bt := true) (br := true) second ?_ ?_ ?_
    · rw [bAddress]; exact .wildcard
    · rw [bRemote]; exact .unconnected
    · simp [bPort, nonzero]

/-- The exact IPv4 transport datagram passes UDP header and checksum validation,
selects the second bound row and appends the original payload. -/
theorem bare_ip_loopback_take_udp (u : AppVecUdpState) (a b : Row)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (frame data : Slice U8) (portA portB : U16)
    (rows : u.rows.slice.val = [a, b]) (aPort : a.port = portA) (bPort : b.port = portB)
    (different : portA ≠ portB) (nonzero : portB ≠ 0#u16)
    (aAddress : a.address = none) (bAddress : b.address = none)
    (aRemote : a.remote = none) (space : OwnedUdpReceiveSpace b) (fits : data.length ≤ 1452)
    (packet : d.packet = frame) (start : d.start = 20#u32) (stop : d.end = UScalar.cast .U32 frame.len)
    (bounds : 20 ≤ frame.length ∧ frame.length ≤ 65535)
    (endpoints : d.endpoints = .V4 addr addr)
    (specificDst : d.specific = .Destination) (unicastSource : d.source_class = .Unicast)
    (plain : Udp.Host.udpOptionsOf d = [])
    (encoded : Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
      (octs (frame.val.drop 20))) :
    ∃ (after : AppVecUdpState) (receiver : Row) (m : Meta) (met : Slice Meta) (pay : Slice U8),
      Udp.take mem u d = ok (.Done, after) ∧
      after = { u with rows := after.rows } ∧ after.rows.slice.val = [a, receiver] ∧
      receiver = { b with rx := receiver.rx } ∧
      UdpQueue.View metaRead payloadRead receiver.rx [m] met pay ∧
      m.local = localIp ∧ m.remote = localIp ∧ m.port = portA ∧
      (∃ check, m.entry = .Datagram (some localIp) check 0#usize) ∧ UdpQueue.octetsOf pay.val m = data.val := by
  obtain ⟨bytes, parsed, check, valid, ports, specificRun, noAcq, checksum, body, enough, options, optionRead, noOptions⟩ :=
    bare_ip_loopback_udp_decode d frame data portA portB packet start stop bounds endpoints specificDst unicastSource plain encoded
  have lookup : UdpEffect.TakeLookup mem u d parsed localIp localIp portA portB (some localIp) (some 1#usize) :=
    ⟨ports, UdpEffect.specific_to_run specificRun,
      bare_ip_loopback_find_receiver u a b portA portB rows aPort bPort different nonzero aAddress bAddress aRemote space.remote⟩
  have spaceForHeader : HEADER.val ≤ bytes.length := by rw [UdpLayerSend.header_val]; exact enough
  obtain ⟨payload, takePayload, payloadBytes, payloadLen⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ({ start := HEADER } : core.ops.range.RangeFrom Usize) bytes spaceForHeader)
  have octets : payload.val = data.val := by
    rw [payloadBytes, UdpLayerSend.header_val]
    exact body
  have optionLen : options.len = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, noOptions]
  let entry := UdpBuild.queueMeta localIp localIp portA 0#usize 0#usize (.Datagram (some localIp) check options.len)
  let view := owned_udp_empty_queue_view b.rx space.empty space.start space.tail space.entries space.payload
  obtain ⟨written, q, push⟩ := UdpQueue.push_view _ _ _ _
    (vecUdpLayerRfcLawfulMeta .Off) (vecUdpLayerRfcLawfulPayload .Off) view entry options payload
  have pushed : written = true := by
    cases written with
    | true => rfl
    | false =>
      obtain ⟨_, impossible⟩ := push.full rfl
      have fits' : options.length + payload.length ≤ b.rx.payload.slice.length := by
        rw [space.payload]
        simpa [Slice.length, noOptions, octets] using fits
      exact (impossible.elim (· rfl)
        (·.elim (fun none_ => by simpa [space.entries] using none_ _ view.hmeta) (not_lt_of_ge fits'))).elim
  obtain ⟨placed, write⟩ := push.queued pushed
  let m := { entry with offset := placed.offset, len := placed.len }
  let receiver := { b with rx := q }
  let after : AppVecUdpState := { u with rows := alloc.vec.Vec.mk (u.rows.slice.set_opt 1#usize (some receiver)) }
  have rowRead : u.rows.slice.val[(1#usize : Usize).val]? = some b := by rw [rows]; rfl
  have edit := owned_udp_layer_row_mut u.rows 1#usize b rowRead
  have stored : UdpEffect.QueueArrivalRun mem u 1#usize d bytes (localIp, localIp) portA (some localIp) after :=
    .queued ⟨optionRead, UdpEffect.checksummed_to_run checksum⟩
      edit (.mk takePayload (UdpEffect.queue_push_parts_to_run push.call))
  have afterRows : after.rows.slice.val = [a, receiver] := by
    change (u.rows.slice.set_opt 1#usize (some receiver)).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, rows]
    rfl
  have copied : UdpQueue.octetsOf placed.octets.val m = data.val := by
    rw [write.reads, noOptions, octets]
    rfl
  exact ⟨after, receiver, m, placed.metas, placed.octets,
    UdpEffect.take_of_run (.matched noAcq valid lookup stored), rfl, afterRows, rfl, write.view,
    rfl, rfl, rfl, ⟨check, by change Entry.Datagram (some localIp) check options.len = _; rw [optionLen]⟩, copied⟩

end StackGlue.Poll
