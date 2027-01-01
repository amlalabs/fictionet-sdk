import StackProofs.Top.Glue.PollBareIpLoopbackMaintenance

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev localIp := addresses.Address.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)

/-- The header request from a prepared loopback datagram, including the UDP header length. -/
def bareIpLoopbackUdpHeader (len : Usize) (hop : Option U8) (df : fictionet_interface_datagrams.DfMode) :
    layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :=
  { len
    least := 0#usize
    requested :=
      { source := localIp, destination := localIp, protocol := PROTOCOL, tos := 0#u8
        hop_limit := hop, df_mode := df, options := .NONE, payload := UScalar.cast .U32 len
        receiver_limit := none, initializing := false } }

/-- Native UDP prepare selects the bound sending row and supplies the exact
source, destination, UDP length and per-packet options to IP. -/
theorem bare_ip_loopback_udp_prepare {u : AppVecUdpState} {a : Row} {m : Meta} {met : Slice Meta} {pay : Slice U8} (now : U64)
    (lone : UdpLayerTop.OnlySend mem u 2#usize 0#usize a m met pay)
    (src : resolved m.local u.source4 u.source6 = ok localIp)
    (sendable : Udp.sendable mem u m = ok true)
    (port : U16) (hop : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (entry : m.entry = .Outbound port .Held 0#u8 hop df .NONE)
    (remote : m.remote = localIp) (lenBound : m.len.val ≤ 1472) :
    ∃ len : Usize,
      len.val = 8 + m.len.val ∧
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem u now =
        ok (some (bareIpLoopbackUdpHeader len hop df), { u with chosen := 0#usize }) := by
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
  have named : unspecified_source mem m u.bootstrap = ok false := by simp [unspecified_source, entry]
  exact lone.prepare (UdpLayerTop.rows_ok (vecUdpStorageLaws .Off).rows) now named sendable src add
    (by simp [send_of, entry, remote, wireLen])

#print axioms bare_ip_loopback_udp_prepare

end StackGlue.Poll
