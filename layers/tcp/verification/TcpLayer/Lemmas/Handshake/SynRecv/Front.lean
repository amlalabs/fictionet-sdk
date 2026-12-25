import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`): a segment for a SYN-RECEIVED row, up to the row's own step

The front half of the SYN-RECEIVED arrival (RFC 9293 §3.10.7.4): a decoded,
non-ignored segment that `find_for` sends to a SYN-RECEIVED row whose timers
are not reached at the stepped clock. `synRecv_front` follows the host from
`Takes::arrive` to the row's `arrive_open_with`, as
`TcpLayerTopHandshakeArriveDispatch.arrive_transport_listen_non_syn` does for
a LISTEN row:

* the take is `take_general` on a host `s0` with the stepped clock `eff`
  (`take_eq_take_general_of_phase1`);
* `find_for` on `s0` names the same slot (`unique_tcb`: two rows with a
  four-tuple never share their ends);
* `tick_row_for_take` only moves the row's clock to `eff`
  (`tick_row_for_take_quiet_spec`), giving `s2` with `row1 = { row with now := eff }`;
* `arrive_row_with` on `row1` is `arrive_open_with`
  (`arrive_row_with_synReceived_quiet_spec`);
* the host form's side: the arrival is accepted, not a discarded SYN, its
  pair is the row's, and it goes to the row's record (`Lookup.Dispatch` to
  `.tcb`, `Holds`).

`SynRecvFront` names these facts; `SynRecvFront.take_spec` is
`take_general_synReceived_spec` read on the take itself. The per-action arms
(no processing, reset, back to LISTEN or TIME-WAIT, reset reply, processing,
and the full reset ring) start from it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvFront

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

/-- The arrival as the host form reads it. -/
def arrOf (srcA dstA : fictionet_core.addresses.Address) (segIn : TcpProtoSpec.SegmentIn)
    (seg : TcpProtoSpec.Segment) : HostForm.Arriving :=
  { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }

/-- A row matching a segment's peer has the ends `ends_of` builds for it. -/
theorem ends_of_matchesPeerConn {B E : Type} {r : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {e : conn.Ends}
    (h : MatchesPeerConn r net sp dp) (he : ends_of net sp dp = ok e) : r.ends = e := by
  obtain ⟨_, hl, hr, hn⟩ := h
  obtain ⟨e', he', hel, her, hen⟩ := ends_of_spec net sp dp
  rw [he] at he'
  obtain rfl := ok_inj he'
  cases hre : r.ends with
  | mk rn rl rr =>
    cases e with
    | mk en el er =>
      rw [hre] at hl hr hn
      simp only at hl hr hn hel her hen
      subst hl hr hel her
      cases rn <;> cases net <;> simp_all

variable {M Bf Rn Rw Ow : Type}

/-- What the host does with a segment for a SYN-RECEIVED row before the row
takes it. `row1 = { row with now := eff }` is the row after the clock step;
`s2` holds it at `at_`, `back2` writes the slot back. -/
structure SynRecvFront (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (now : U64)
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : TcpProtoSpec.Segment) (at_ : Usize) (row : conn.Conn Bf Rn)
    (eff : U64) (s0 s2 : Tcp M Bf Rn Rw Ow) (back2 : Option (conn.Conn Bf Rn) → Rw)
    (sg : arrive.Seg) (ends : conn.Ends) : Prop where
  eff_eq : eff.val = max (callTime now) s.clock.val
  clock_eq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = eff.val
  /-- The take answers what `take_general` on `s0` answers, up to the flow
  table and the row table's representation (`take_predicted_state_ack` files the
  row of a pure ACK it takes). -/
  take_fold : ∀ arr sg, Tcp.take_general mem s0 net bytes syns ce eff = ok (arr, sg) →
    ∃ sf, (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (arr, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := sg.flows } sg
  step_clock0 : Tcp.step_clock mem s0 eff = ok (eff, { s0 with clock := eff })
  find0 : Tcp.find_for mem { s0 with clock := eff } net decoded.fields.source_port
    decoded.fields.destination_port = ok (some at_)
  tick : Tcp.tick_row_for_take mem { s0 with clock := eff } at_ eff = ok (false, s2)
  mut2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ =
    ok (some { row with now := eff }, back2)
  -- `s2` is `s` with the clock at `eff` and the row's clock moved.
  owed : s2.owed = s.owed
  owed_start : s2.owed_start = s.owed_start
  owed_len : s2.owed_len = s.owed_len
  key_eq : s2.key = s.key
  turn : s2.turn = s.turn
  reports_owed : s2.reports_owed = s.reports_owed
  advice_owed : s2.advice_owed = s.advice_owed
  deferred_mask : s2.deferred_mask = s.deferred_mask
  deferred_at : s2.deferred_at = s.deferred_at
  generation : s2.generation = s.generation
  cookies0 : s0.cookies = s.cookies
  cookies2 : s2.cookies = s.cookies
  cookie_ack_mtu0 : s0.cookie_ack_mtu = s.cookie_ack_mtu
  device_mtu0 : s0.device_mtu = s.device_mtu
  cookie_ack_mtu2 : s2.cookie_ack_mtu = s.cookie_ack_mtu
  device_mtu2 : s2.device_mtu = s.device_mtu
  clock2 : s2.clock = eff
  count2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  at2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
    ok (some { row with now := eff })
  other2 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  back_count : ∀ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back2 (some c)) =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  back_at : ∀ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some c)) at_ = ok (some c)
  back_other : ∀ c j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some c)) j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  -- The segment as the row reads it.
  dec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)
  seg_of : arrive.seg_of decoded (Slice.len bytes) = ok sg
  sg_fields : sg.seq = decoded.fields.sequence ∧ sg.ack = decoded.fields.acknowledgment ∧
    sg.flags = decoded.fields.flags ∧ sg.window = decoded.fields.window ∧
    sg.urgent = decoded.fields.urgent ∧ sg.«at».val = 4 * decoded.fields.data_offset.val ∧
    sg.text.val = (Slice.len bytes).val - 4 * decoded.fields.data_offset.val ∧
    sg.stamps = decoded.options.timestamps.map (fun t => (t.value, t.echo))
  text_fit : sg.«at».val + sg.text.val ≤ bytes.length
  text_limit : sg.text.val ≤ 65535
  ign : syn_ignored sg.flags syns net = ok false
  ends_of_eq : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends
  row_ends : row.ends = ends
  arrive_row : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } s2.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) eff =
    TcpEffect.thenWaits (arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg))
  -- The host form's reading of the arrival.
  source_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA)
  accepted : (arrOf srcA dstA segIn seg).Accepted
  /-- The host form reads the octets the row decodes (`tcpReading.below`). -/
  bytes_eq : segIn.bytes = tcpOcts bytes.val
  disc : TcpProtoSpec.discardsSyn (arrOf srcA dstA segIn seg).arrival = false
  pair_eq : (arrOf srcA dstA segIn seg).pair = endsToPair row.ends
  dispatch : ∀ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l →
    Lookup.Dispatch (held cs (toHostLog l)) (arrOf srcA dstA segIn seg).pair
        (arrOf srcA dstA segIn seg).arrival (.tcb (arrOf srcA dstA segIn seg).pair) ∧
      Holds cs (toHostLog l) (slotRecordId at_ row) (.tcb (arrOf srcA dstA segIn seg).pair)

/-- `take_general_synReceived_spec` read on the take: `Untaken` when the reset
ring is full and the row would owe a reset, else the row's step written back,
the row's report flag, and its reply owed. -/
theorem SynRecvFront.take_spec {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {now : U64}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hsr : row.state = .SynReceived)
    (wr present : Bool) (ecr : U32)
    (hmarks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∃ sf, (if ce then Tcp.take_with_ce mem s net bytes syns true now
        else Tcp.take mem s net bytes syns now) = ok (.Untaken, sf) ∧
        TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := s2.flows } s2) ∧
    (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
      ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn) (tos : U8) (hop : Option U8),
        TcpEffect.thenWaits (arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg)) =
            ok (r1, row') →
        TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row' tos hop →
        (r1 = .None →
          ∃ sf, (if ce then Tcp.take_with_ce mem s net bytes syns true now
            else Tcp.take mem s net bytes syns now) = ok (.Row at_, sf) ∧
            TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := s2.flows } { s2 with
              rows := back2 (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }) ∧
        (∀ s4, r1 ≠ .None →
          Tcp.owe_with_ts mem { s2 with
              rows := back2 (some row')
              reports_owed := row'.reports.pending || s2.reports_owed }
            ends r1 tos hop present (TcpLayerTopCloseSpec.resetTimestampValue row') ecr = ok s4 →
          ∃ sf, (if ce then Tcp.take_with_ce mem s net bytes syns true now
            else Tcp.take mem s net bytes syns now) = ok (.Row at_, sf) ∧
            TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := s4.flows } s4)) := by
  have H := TcpLayerTopHandshakeSynRecvTake.take_general_synReceived_spec mem laws s0 net bytes syns ce
    eff eff decoded sg at_ s2 { row with now := eff } back2 ends wr present ecr F.step_clock0 F.dec
    F.seg_of F.ign hmarks F.find0 F.tick F.mut2 hsr F.ends_of_eq hrw
  refine ⟨fun hU => F.take_fold _ _ (H.1 hU), fun hn r1 row' tos hop hopen hRM => ?_⟩
  have offerKept : TcpEffect.rowSynOffer { row with now := eff } sg = TcpEffect.rowSynOffer row sg := rfl
  have H2 := H.2 hn r1 row' tos hop (by rw [offerKept, F.arrive_row]; exact hopen) hRM
  exact ⟨fun h1 => F.take_fold _ _ (H2.1 h1), fun s4 h1 h2 => F.take_fold _ _ (H2.2 s4 h1 h2)⟩

end TcpLayerTopHandshakeSynRecvFront
