import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Handshake.Listen.ListenWithMtuAccept
import TcpLayer.Lemmas.Handshake.Listen.MssUsable
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # A listener at a device MTU with a full owed ring

`take_general_with_mtu` after the lookup named a LISTEN row and the confirm
hook left the host as it was. With the owed ring full, the segment stays
untaken when the row would owe a reset: for an ACK (RFC 9293 section
3.10.7.2), or for a SYN whose MSS at the device MTU leaves no room past the
SYN,ACK's option overhead (RFC 9293 section 3.7.1, `Tcp::syn_would_owe_reset`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerListenMtu

variable {M Bf Rn Rw Ow : Type}

/-- The run of `take_general_with_mtu` from the lookup that named `at_`, the
confirm hook's run at `mtu` and what the row then did (`AtRow` at `mtu`). -/
theorem run_of_lookup_with_mtu (mem : memory.Memory M Bf Rn Rw Ow)
    {start clocked after s3 s' : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {startNow clock : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize} {r : Arrived}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : TcpLayerCookieListenSplit.ListenLookup mem clocked after net decoded clock at_)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock mtu =
      ok s3)
    (atRow : TcpLayerTakeGeneral.AtRow mem s3 at_ net bytes decoded sg ce clock mtu r s') :
    Tcp.take_general_with_mtu mem start net bytes sy ce startNow mtu = ok (r, s') := by
  cases lookup with
  | kept find tick =>
    exact TcpLayerTakeGeneral.of_run_with_mtu mem
      (.kept advance dec seg ign (.row find tick confirm atRow))
  | moved find tick findAgain =>
    exact TcpLayerTakeGeneral.of_run_with_mtu mem
      (.kept advance dec seg ign (.moved find tick findAgain confirm atRow))

/-- A LISTEN row named by the lookup, the confirm hook quiet at `mtu`, and the
owed ring full: when the row owes a reset for the segment (`wouldReset`) or
its SYN guard at `mtu` does (`synReset`), the segment stays untaken. -/
theorem listen_untaken_with_mtu (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {start clocked after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {startNow clock : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {row : conn.Conn Bf Rn}
    (advance : Tcp.step_clock mem start startNow = ok (clock, clocked))
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (ign : syn_ignored sg.flags sy net = ok false)
    (lookup : TcpLayerCookieListenSplit.ListenLookup mem clocked after net decoded clock at_)
    (quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after at_ net decoded sg sy clock mtu =
      ok after)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok (some row))
    (listening : row.incarnation.state = .Listen)
    (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed))
    (owes : Tcp.row_would_owe_reset mem after at_ sg = ok true ∨
      (Tcp.row_would_owe_reset mem after at_ sg = ok false ∧
        Tcp.syn_would_owe_reset mem after at_ sg decoded.options.mss net mtu = ok true)) :
    Tcp.take_general_with_mtu mem start net bytes sy ce startNow mtu = ok (.Untaken, after) := by
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem after at_ net
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss mtu row
    read (by rw [listening]; exact conn.State.noConfusion)
  have view := (owedLaw laws).as_ref after.owed
  apply run_of_lookup_with_mtu mem advance dec seg ign lookup quiet
  rcases owes with wouldReset | ⟨noRowReset, synReset⟩
  · exact .refused handoff view full wouldReset
  · exact .refusedSyn handoff view full noRowReset synReset

/-- On a LISTEN row, a SYN without RST or FIN failing the listener's MSS check
at `mtu` owes the reset: the check fails only at a nonzero MTU, where the
device MSS leaves no room past the SYN,ACK's option overhead. -/
theorem syn_would_owe_reset_listen_rejected (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) {at_ : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (listening : row.incarnation.state = .Listen)
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (syn : (sg.flags &&& arrive.SYN) ≠ 0#u8)
    (noRst : (sg.flags &&& arrive.RST) = 0#u8) (noFin : (sg.flags &&& arrive.FIN) = 0#u8)
    (rejected : ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable mtu net row decoded) :
    Tcp.syn_would_owe_reset mem s at_ sg decoded.options.mss net mtu = ok true := by
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts dec
  obtain ⟨readSeg, readRun, _, _, _, _, _, _, _, stamps⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [seg] at readRun
  obtain rfl := Result.ok_injective readRun
  have same : sg.stamps.isSome = decoded.options.timestamps.isSome := by
    rw [stamps]; cases decoded.options.timestamps <;> rfl
  refine syn_would_owe_reset_listen_no_room mem s read listening sg decoded.options.mss net mtu
    (bne_iff_ne.mpr syn) noRst noFin
    (TcpLayerTopHandshakeArriveListenSyn.listenSynMssUsable_ne_zero_of_not rejected) ?_
  unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at rejected
  rw [same]
  omega

/-- `syn_would_owe_reset_listen_rejected` from the decoded header's flags. -/
theorem syn_would_owe_reset_listen_rejected_flags (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) {at_ : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (listening : row.incarnation.state = .Listen)
    (dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (syn : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).syn = true)
    (rst : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false)
    (fin : (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).fin = false)
    (rejected : ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable mtu net row decoded) :
    Tcp.syn_would_owe_reset mem s at_ sg decoded.options.mss net mtu = ok true := by
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts dec
  obtain ⟨readSeg, readRun, _, _, flags, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [seg] at readRun
  obtain rfl := Result.ok_injective readRun
  have bit (b : U8) (v : Bool) (read : arrive.has sg.flags b = ok v) : ((sg.flags &&& b) != 0#u8) = v :=
    Result.ok_injective ((TcpLayerHas.has_eq sg.flags b).symm.trans read)
  have synBit : ((sg.flags &&& arrive.SYN) != 0#u8) = true := by
    rw [bit _ _ (TcpLayerArrive.has_syn sg.flags), flags, syn]
  have rstBit : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
    rw [bit _ _ (TcpLayerArrive.has_rst sg.flags), flags, rst]
  have finBit : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    rw [bit _ _ (TcpLayerArrive.has_fin sg.flags), flags, fin]
  exact syn_would_owe_reset_listen_rejected mem s read listening dec seg (bne_iff_ne.mp synBit)
    (by simpa using rstBit) (by simpa using finBit) rejected

end TcpLayerListenMtu
