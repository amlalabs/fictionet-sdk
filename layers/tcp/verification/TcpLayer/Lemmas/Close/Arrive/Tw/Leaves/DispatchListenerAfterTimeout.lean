import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify
open TcpLayerTopCloseArriveTimeWait TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeArriveBase TcpLayerTopCloseArriveCommon

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTwLeaves

variable {cookieKey : Option TcpCookieKey}

/-! # Phase 3 (close): TIME-WAIT leaves of `CloseArrivalLeaves`

`time_wait_due_listener`: a TIME-WAIT arrival past its 2 MSL deadline. The
actual timeout closes the row. The second lookup then finds no row (the CLOSED
port path, the consumed reset, or the offered segment), or a listener. A
listener consumes an ignored segment (RST, or neither ACK nor SYN), leaves
the segment offered when the reset ring is full and it would owe a reset, and
otherwise takes it (`TcpLayerTopCloseArriveTwListener`): a reset for an ACK,
an accepted SYN, or a reset for a SYN whose MSS leaves no send room. The last
reads the listener's Timestamp offer through the `settings_reads` row clause,
taken here as the named premise `OfferTimestampsRead`.
-/

variable {M Bf Rn Rw Ow : Type}

/-- A non-reset segment on the selected TIME-WAIT row is control only in the
log before the arrival (the same derivation as the private
`TcpLayerTopCloseArriveDue.time_wait_due_control`). -/
theorem due_control
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey s l h) (state : row.state = .TimeWait)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (selected : SlotSome mem s i row)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨inc, last, matched, _⟩ := ((rows.slot_wf i row selected).connected four).matched
  have active : ActiveRowInc mem laws s cs l i row inc :=
    ⟨selected, by rw [state]; exact conn.State.noConfusion, last, matched⟩
  have records : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := records
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net decoded.fields.source_port decoded.fields.destination_port i row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ := dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  let pair := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerHas.has_eq, noReset] at nativeRst
  exact TcpLayerTopCloseArriveTimeWait.timeWait_controlOnly (h := h) (proto := proto)
    reads active split state addr network data (TcpLayerTopCloseArriveCommon.received_netSwap wire)
    (pair ▸ local_) (pair ▸ remote)
    (by rw [← pair, header]; unfold endsToPair; rw [localPort])
    (by rw [← pair, header]; unfold endsToPair; rw [remotePort])
    (by rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm)


/-- Dispatch the listener found after TIME-WAIT expires using its flags, receive
options and available reset-ring space, when the confirm hook left the host as
it was (`quiet`); a confirmation it seats (RFC 4987 §3.6) is the caller's
other case (`TcpLayerCookieListenSplit.confirm_cases`). -/
theorem dispatch_listener_after_timeout
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {start clocked after : Tcp M Bf Rn Rw Ow} {P : Prop}
    (now clock : U64) {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    (sy : Syns) (ce : Bool) {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i index : Usize} {listener : conn.Conn Bf Rn}
    (step : Tcp.step_clock mem start now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keepSeg : syn_ignored seg.flags sy net = ok false)
    (findStepped : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (tick : Tcp.tick_row_for_take mem clocked i clock = ok (true, after))
    (found : Tcp.find_for mem after net decoded.fields.source_port
      decoded.fields.destination_port = ok (some index))
    (slot : SlotSome mem after index listener) (listening : listener.state = .Listen)
    (owedLe : after.owed_len.val ≤ ((owedLaw laws).view after.owed).length)
    (onIgnored : ((seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧
      ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8))) → P)
    (onOffered : (seg.flags &&& arrive.RST) = 0#u8 →
      after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      Tcp.take_general mem start net bytes sy ce now = ok (.Untaken, after) → P)
    (onAck : (seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
      after.owed_len.val < ((owedLaw laws).view after.owed).length → P)
    (onAccept : (seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 →
      (seg.flags &&& arrive.SYN) ≠ 0#u8 → (seg.flags &&& arrive.FIN) = 0#u8 →
      TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded → P)
    (onReject : (seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 →
      (seg.flags &&& arrive.SYN) ≠ 0#u8 → (seg.flags &&& arrive.FIN) = 0#u8 →
      ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded →
      after.owed_len.val < ((owedLaw laws).view after.owed).length → P)
    (quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after index net decoded seg sy clock 0#u32 = ok after) :
    P := by
  by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧
      ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8))
  · exact onIgnored ignore
  · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := by
      by_contra set
      exact ignore (.inl set)
    have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨
        ((seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8) := by
      by_contra none
      simp only [not_or, not_and, not_not] at none
      by_cases synSet : (seg.flags &&& arrive.SYN) = 0#u8
      · exact ignore (.inr ⟨noRst, none.1, .inl synSet⟩)
      · exact ignore (.inr ⟨noRst, none.1, .inr (none.2 synSet)⟩)
    have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index =
        ok (some listener) := by
      obtain ⟨_, _, _, read⟩ := slot
      exact read
    have wouldReset : Tcp.row_would_owe_reset mem after index seg =
        ok ((seg.flags &&& arrive.ACK) != 0#u8) :=
        TcpLayerRowWouldOweReset.listen_eq mem readRow listening noRst
    have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
      decoded.options.mss readRow listening
    let open_ := (TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
      !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
      decoded.options.mss.any (fun m => decide (m.val + 20 ≤
        TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) &&
      !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin
    by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
        (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
    · obtain ⟨ends, readEnds, _, _, _⟩ :=
        TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port
          decoded.fields.destination_port
      obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
      obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
      rw [readRow] at readAgain
      obtain rfl := Result.ok_injective readAgain
      have take := (TcpLayerCookieListenSplit.takeOut_gates_of_lookup mem laws (ce := ce)
        step decode segment keepSeg (.moved findStepped tick found) quiet stamps mutate
        (by rw [show listener.incarnation.state = .Listen from listening]; exact conn.State.noConfusion)
        readEnds ((seg.flags &&& arrive.ACK) != 0#u8) open_
        (fun _ => wouldReset) (fun _ => opening)).1 offered
      exact onOffered noRst offered.1 take
    · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
          after.owed_len.val < ((owedLaw laws).view after.owed).length := by
        have le := owedLe
        have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
          intro same
          apply offered
          refine ⟨UScalar.eq_of_val_eq ?_, owes⟩
          rw [Slice.len_val]
          exact same
        omega
      by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
      · exact onAck noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
      · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
        have ⟨synSet, noFin⟩ : (seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8 := by
          rcases flagged with ack | syn
          · exact absurd ack ackSet
          · exact syn
        obtain ⟨_, _, _, _, _, _, _, stamps⟩ :=
          TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
        have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
          rw [stamps, Option.isSome_map]
        by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded
        · exact onAccept noRst noAck synSet noFin usable
        · have resetBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
            have test := TcpLayerArrive.has_rst seg.flags
            rw [TcpLayerHas.has_eq] at test
            exact (Result.ok_injective test).symm
          have synBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
            have test := TcpLayerArrive.has_syn seg.flags
            rw [TcpLayerHas.has_eq] at test
            exact (Result.ok_injective test).symm
          have finBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
            have test := TcpLayerArrive.has_fin seg.flags
            rw [TcpLayerHas.has_eq] at test
            exact (Result.ok_injective test).symm
          have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
              TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
            rw [stampsPresent]
            unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at usable
            by_contra no
            exact usable (Bool.eq_false_iff.mpr no)
          have opens : open_ = true := by
            simp only [open_, resetBit, synBit, finBit, noRst, noFin, small, bne_iff_ne.mpr synSet]
            rfl
          exact onReject noRst noAck synSet noFin usable (roomOf (by rw [opens, Bool.or_true]))

end TcpLayerTopCloseArriveTwLeaves
