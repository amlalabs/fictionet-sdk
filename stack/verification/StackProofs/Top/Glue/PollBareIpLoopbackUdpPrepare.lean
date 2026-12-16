import StackProofs.Top.Glue.PollBareIpLoopbackMaintenance

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev metaRead := mem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev metaWrite := mem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev payloadRead := mem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev payloadWrite := mem.coreconvertAsMutSelf_PayloadSliceU8Inst
private abbrev localIp := addresses.Address.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)

theorem bare_ip_loopback_resolve_ipv4 (m : Meta) (source4 : U32) (source6 : U128)
    (localAddr : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (source : source4 = bareIpLoopbackCidr.address) :
    resolved m.local source4 source6 = ok localIp := by
  have wildcard : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide
  rw [localAddr, source]
  simp [resolved, wildcard, addresses.Address.v4, lift]

/-- The header request from a prepared loopback datagram, including the UDP header length. -/
def bareIpLoopbackUdpHeader (len : Usize) (hop : Option U8) (df : fictionet_interface_datagrams.DfMode) :
    layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) :=
  { len
    least := 0#usize
    requested :=
      { source := localIp, destination := localIp, protocol := PROTOCOL, tos := 0#u8
        hop_limit := hop, df_mode := df, options := (), payload := UScalar.cast .U32 len
        receiver_limit := none, initializing := false } }

/-- Native UDP prepare selects the bound sending row and supplies the exact
source, destination, UDP length and per-packet options to IP. -/
theorem bare_ip_loopback_udp_prepare (u : AppVecUdpState) (a b : Row)
    (m : Meta) (met : Slice Meta) (pay : Slice U8) (now : U64)
    (rows : u.rows.slice.val = [a, b]) (emptyB : b.tx.len = 0#usize)
    (view : UdpQueue.View metaRead payloadRead a.tx [m] met pay)
    (noError : u.send_error = none) (idle : u.deferred_at = core.num.U64.MAX)
    (source : u.source4 = bareIpLoopbackCidr.address)
    (sizes : u.size4_max = 1480#usize ∧ u.size6_max = 1460#usize)
    (port : U16) (hop : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (held : m.entry = .Outbound port .Held 0#u8 hop df)
    (localAddr : m.local = .V4 (Array.repeat 4#usize 0#u8))
    (remote : m.remote = localIp) (lenBound : m.len.val ≤ 1472) :
    ∃ len : Usize,
      len.val = 8 + m.len.val ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now =
        ok (some (bareIpLoopbackUdpHeader len hop df), { u with chosen := 0#usize }) := by
  have sendA : a.tx.len > 0#usize := by
    change 0 < a.tx.len.val
    simp [view.len]
  have chosen := bare_ip_loopback_next_sender u a b rows sendA emptyB
  have rowA := owned_udp_layer_row_at u 0#usize a (by rw [rows]; rfl)
  have head : Udp.first mem u 0#usize = ok (some m) :=
    (UdpLayerSim.first_effect mem u 0#usize (some m)).2
      (.socket rowA (UdpQueue.front_view metaRead metaWrite payloadRead payloadWrite view))
  have fits : fits_family localIp m.len u.size4_max u.size6_max = ok true := by
    rw [← remote, sizes.1, sizes.2]
    exact bare_ip_loopback_ipv4_fits m _ remote lenBound
  have src := bare_ip_loopback_resolve_ipv4 m u.source4 u.source6 localAddr source
  have room : HEADER.val + m.len.val ≤ Usize.max := by
    rw [UdpLayerSend.header_val]
    scalar_tac
  obtain ⟨len, add, exactLen⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) room)
  have lenValue : len.val = 8 + m.len.val := by rw [exactLen, UdpLayerSend.header_val]
  have wireLen : fictionet_interface_datagrams.length len = ok (UScalar.cast .U32 len) := by
    unfold fictionet_interface_datagrams.length
    have max32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rw [UScalar.cast_val_eq]
      have top : core.num.U32.MAX.val = 4294967295 := rfl
      rw [top, Nat.mod_eq_of_lt (by scalar_tac)]
    have bounded : ¬ len > UScalar.cast .Usize core.num.U32.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < len.val
      omega
    simp only [lift, Std.bind_ok, bounded, ↓reduceIte]
  refine ⟨len, lenValue, ?_⟩
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  simp [noError, idle, chosen, head, unspecified_source, Udp.sendable, held, fits, src,
    add, send_of, remote, wireLen, bareIpLoopbackUdpHeader]

#print axioms bare_ip_loopback_udp_prepare

end StackGlue.Poll
