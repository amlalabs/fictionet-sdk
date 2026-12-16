import StackProofs.Top.Glue.PollBareIpLoopbackIpv4Header
import UdpLayer.Lemmas.Rfc.Copy
import UdpLayer.Effect.MetaOptions
import UdpLayer.Lemmas.Sim.Ready

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec UdpLayerRfc
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst
private abbrev octets := core.num.U32.to_be_bytes bareIpLoopbackCidr.address
private abbrev localIp := addresses.Address.V4 octets

/-- IPv4 pseudo-header addresses for the native UDP checksum on the loopback. -/
def bareIpLoopbackUdpAddresses : Udp.IpAddrs :=
  let bytes := octs octets.val
  have four : bytes.length = 4 := by rw [octs_length]; exact octets.property
  .v4 bytes bytes four four

/-- The actual UDP emit on the prepared first row writes a valid wire
datagram with exact source port, destination port and payload. It consumes
the entry, resets the selection and advances the sending turn. -/
theorem bare_ip_loopback_udp_emit (u : AppVecUdpState) (a b : Row)
    (m : Meta) (met : Slice Meta) (pay out : Slice U8) (len : Usize) (now : U64)
    (rows : u.rows.slice.val = [a, b]) (chosen : u.chosen = 0#usize)
    (view : UdpQueue.View metaRead payloadRead a.tx [m] met pay)
    (source : u.source4 = bareIpLoopbackCidr.address)
    (sourcePort : U16) (hop : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (held : m.entry = .Outbound sourcePort .Held 0#u8 hop df)
    (localAddr : m.local = .V4 (Array.repeat 4#usize 0#u8)) (remote : m.remote = localIp)
    (length : len.val = 8 + m.len.val) (room : out.length = len.val) (fits : len.val ≤ 1480) :
    ∃ (u' : AppVecUdpState) (a' : Row) (wire : Slice U8),
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now out =
        ok (u', wire) ∧
      u'.rows.slice.val = [a', b] ∧ a'.tx.len = 0#usize ∧ a'.rx = a.rx ∧
      a' = { a with tx := a'.tx } ∧
      u' = { u with rows := u'.rows, chosen := core.num.Usize.MAX, turn := 1#usize } ∧
      wire.length = len.val ∧
      wire.val.drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := bareIpLoopbackUdpAddresses }
        ⟨sourcePort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs wire.val) := by
  have readA : u.rows.slice.val[(0#usize : Usize).val]? = some a := by rw [rows]; rfl
  have rowA := owned_udp_layer_row_at u 0#usize a readA
  have edit := owned_udp_layer_row_mut u.rows 0#usize a readA
  have front := UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view
  have head : Udp.first mem { u with chosen := core.num.Usize.MAX } 0#usize = ok (some m) :=
    (UdpLayerSim.first_effect mem _ 0#usize (some m)).2 (.socket rowA front)
  have boots : Udp.first_boots mem { u with chosen := core.num.Usize.MAX } 0#usize = ok false := by
    unfold Udp.first_boots
    rw [head, Std.bind_ok]
    apply UdpLayerSim.boots_false_of
    simp [unspecified_source, held]
  have resolved := bare_ip_loopback_resolve_ipv4 m u.source4 u.source6 localAddr source
  have count : a.tx.len = 1#usize := UScalar.eq_of_val_eq view.len
  have nonempty : a.tx.len ≠ 0#usize := by rw [count]; decide
  have metadata : met.val[a.tx.start.val]'view.start = m := by
    have atStart := view.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt view.start, List.getElem?_eq_getElem view.start, Option.some.injEq] at atStart
    exact atStart
  have dataFits : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.mpr ⟨m, by simp, rfl⟩)
  have options : Meta.options m = ok 0#usize := by
    simp [UdpQueue.options_eq, UdpQueue.optionsOf, held]
  obtain ⟨body, frontData, bodyOctets⟩ := front_data_spec metaRead metaWrite payloadRead payloadWrite
    a.tx met pay view.hmeta view.hpay nonempty view.start (by rw [metadata]; exact dataFits)
    (by rw [metadata]; exact options)
  have bodyBytes : body.val = UdpQueue.octetsOf pay.val m := by
    rw [bodyOctets, metadata]
    rfl
  have bodyLength : body.length = m.len.val := by
    change body.val.length = _
    rw [bodyBytes, UdpQueue.octetsOf, List.length_take, List.length_drop]
    have : m.offset.val + m.len.val ≤ pay.val.length := dataFits
    omega
  have lenRun : HEADER + m.len = ok len :=
    StackDifftest.usize_add_eq HEADER m.len len (by rw [UdpLayerSend.header_val, length])
  have outSize : out.len = len := UScalar.eq_of_val_eq room
  obtain ⟨q, pop, after⟩ := UdpQueue.pop_view metaRead metaWrite payloadRead payloadWrite view
  have popped : Queue.pop_front metaRead metaWrite payloadRead payloadWrite a.tx = ok q := by
    rw [UdpQueue.pop_front_eq_pop metaRead metaWrite payloadRead payloadWrite a.tx nonempty, pop]
  let a' : Row := { a with tx := q }
  let u' : AppVecUdpState := { u with
    rows := alloc.vec.Vec.mk (u.rows.slice.set_opt 0#usize (some a'))
    chosen := core.num.Usize.MAX
    turn := 1#usize }
  have updatedRows : u'.rows.slice.val = [a', b] := by
    change (u.rows.slice.set_opt 0#usize (some a')).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, rows]
    rfl
  obtain ⟨encoded, wire⟩ := begin_copy_seal_rfc (.V4 octets octets) bareIpLoopbackUdpAddresses
    ⟨rfl, rfl⟩ sourcePort m.port len body out (by rw [length, bodyLength]) room (by omega)
  have frameLength : encoded.out2.length = len.val := by
    change encoded.out2.val.length = _
    rw [← octs_length encoded.out2.val, wire.octets, Udp.layout_eq, List.length_append, Udp.length_headerBytes,
      octs_length]
    change 8 + body.length = len.val
    rw [bodyLength, length]
  have frameData : encoded.out2.val.drop 8 = UdpQueue.octetsOf pay.val m := by
    apply octs_inj
    rw [List.map_drop, wire.octets, Udp.layout_eq]
    change List.drop Udp.headerLen _ = _
    rw [List.drop_left' (Udp.length_headerBytes _), bodyBytes]
  have correct : Udp.Encodes { addrs := bareIpLoopbackUdpAddresses }
      ⟨sourcePort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs encoded.out2.val) := by
    rw [← bodyBytes]
    exact wire.encodes
  refine ⟨u', a', encoded.out2, ?_, updatedRows, UScalar.eq_of_val_eq after.len, rfl, rfl, rfl,
    frameLength, frameData, correct⟩
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
  rw [chosen]
  simp [u', a', lift, boots, edit, front, lenRun, outSize, held, resolved, frontData,
    remote, wire.begin_ok, wire.tail_ok, wire.copy_ok, wire.seal_ok, popped,
    StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl]

#print axioms bare_ip_loopback_udp_emit

end StackGlue.Poll
