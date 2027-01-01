import StackProofs.Top.Glue.PollBareIpLoopbackIpv4Header

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec UdpLayerRfc
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev octets := core.num.U32.to_be_bytes bareIpLoopbackCidr.address
private abbrev localIp := addresses.Address.V4 octets

/-- IPv4 pseudo-header addresses for the native UDP checksum on the loopback. -/
def bareIpLoopbackUdpAddresses : Udp.IpAddrs :=
  let bytes := octs octets.val
  have four : bytes.length = 4 := by rw [octs_length]; exact octets.property
  .v4 bytes bytes four four

/-- `emit` writes the first socket's one datagram, with its ports and data, and leaves that socket nothing to send. -/
theorem bare_ip_loopback_udp_emit {u : AppVecUdpState} {a b : Row} {m : Meta} {met : Slice Meta} {pay out : Slice U8}
    {len : Usize} (now : U64) (rows : u.rows.slice.val = [a, b])
    (lone : UdpLayerTop.OnlySend mem u 2#usize 0#usize a m met pay)
    (src : resolved m.local u.source4 u.source6 = ok localIp)
    {sourcePort : U16} {hop : Option U8} {df : fictionet_interface_datagrams.DfMode}
    (entry : m.entry = .Outbound sourcePort .Held 0#u8 hop df .NONE) (remote : m.remote = localIp)
    (length : len.val = 8 + m.len.val) (room : out.length = len.val) (fits : len.val ≤ 1480) :
    ∃ (u' : AppVecUdpState) (a' : Row) (wire : Slice U8),
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem { u with chosen := 0#usize } now out =
        ok (u', wire) ∧
      u'.rows.slice.val = [a', b] ∧ a'.tx.len = 0#usize ∧ a' = { a with tx := a'.tx } ∧
      u' = { u with rows := u'.rows, chosen := core.num.Usize.MAX, turn := 1#usize } ∧
      wire.length = len.val ∧
      wire.val.drop 8 = UdpQueue.octetsOf pay.val m ∧
      Udp.Encodes { addrs := bareIpLoopbackUdpAddresses }
        ⟨sourcePort.val, m.port.val, octs (UdpQueue.octetsOf pay.val m)⟩ (octs wire.val) := by
  have sameIp : SameIp localIp m.remote bareIpLoopbackUdpAddresses := by rw [remote]; exact ⟨rfl, rfl⟩
  have total : HEADER + m.len = ok len :=
    StackDifftest.usize_add_eq HEADER m.len len (by rw [UdpLayerSend.header_val, length])
  have laws := vecUdpStorageLaws .Off
  obtain ⟨u', wire, tx, run, emitted, row, empty⟩ := lone.emit (UdpLayerTop.rows_ok laws.rows) (.of_chain laws.metas)
    (.of_chain laws.payload) now (by simp [unspecified_source, entry]) src sameIp entry total (le_trans fits (by decide)) room
  have turn : u'.turn = 1#usize := UScalar.eq_of_val_eq emitted.turn
  have two := (owned_two_rows.2 rows).first_changed row
  refine ⟨u', { a with tx }, wire, run, owned_two_rows.1 two, empty, rfl,
    emitted.frame.trans (by rw [turn]), ?_, octs_inj emitted.payload, emitted.encodes⟩
  rw [emitted.length, length, octs_length, lone.length, List.length_nil, Nat.zero_add]

#print axioms bare_ip_loopback_udp_emit

end StackGlue.Poll
