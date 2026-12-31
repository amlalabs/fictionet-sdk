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
import TcpLayer.Lemmas.Handshake.Listen.RowReads
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.ConfirmQuietOf
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Lemmas.Handshake.Listen.ListenWithMtuAccept

/-! # Phase 1 (`Handshake`): `TcpEffect.takeGeneral` for a LISTEN or SYN-SENT row

`TcpLayerTopHandshakeSynRecvTake.take_general_synReceived_spec` states
`TcpEffect.takeGeneral` past `find_for` for a SYN-RECEIVED row. For any row the
host after the arrival is the row written back, with the row's report flag.

* `take_general_synSent_spec`: the row was SYN-SENT.

Each builds the run with `TcpLayerTakeGeneral.Run`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopHandshakeSynRecvTake (StampMarks)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTakeRow

theorem seg_stamps_none (sg : arrive.Seg) (h : sg.stamps = none) :
    ({ sg with stamps := none } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem seg_stamps_some (sg : arrive.Seg) (p : U32 × U32) (h : sg.stamps = some p) :
    ({ sg with stamps := some p } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem with_state_self {B E : Type} (r : conn.Conn B E) (st : conn.State)
    (h : r.state = st) : ({ r with incarnation.state := st } : conn.Conn B E) = r := by
  subst h
  cases r with
  | mk row => cases row; rfl

variable {M Bf Rn Rw Ow : Type}

/-- What `TcpEffect.takeGeneral` does with a segment `find_for` sends to slot
`at_`, once `tick_row_for_take` left the slot open (`false`) as `s2` holding
`row2`. -/
def TakeOut (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32) : Prop :=
  ((s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Untaken, s2)) ∧
  (¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    ∀ (r1 : arrive.Reply) (row' : conn.Conn Bf Rn),
      arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
            (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
      (r1 = .None →
        TcpEffect.takeGeneral mem s net bytes sy traffic now mtu =
          ok (.Row at_, { s2 with rows := back (some row'),
                                  reports_owed := row'.reports.pending || s2.reports_owed })) ∧
      (∀ {tos hop tsVal s4}, r1 ≠ .None →
        TcpLayerTakeGeneral.ResetFields mem row2 row' traffic r1 tos hop tsVal →
        Tcp.owe_with_ts mem { s2 with rows := back (some row'),
                                      reports_owed := row'.reports.pending || s2.reports_owed }
          ends r1 tos hop present tsVal ecr = ok s4 →
        TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Row at_, s4)))

private theorem selected_row_read
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn)
    (writeBack : Option (conn.Conn Bf Rn) → Rw)
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, writeBack)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
  obtain ⟨opt, back, read, write⟩ := laws.rows.1 s.rows at_
  rw [selected] at write
  simpa only [← (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1] using read

/-- `TakeOut` from `reach`, which builds the run from the row `at_` the
segment reaches as `s2` on. -/
theorem takeOut_of_reach {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {sy : Syns} {traffic : U8} {now now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row2 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends} {wr : Bool}
    {present : Bool} {ecr : U32}
    (reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s2 at_ net bytes decoded sg traffic now1 mtu r s' →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (r, s'))
    (hmarks : StampMarks sg present ecr)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false)
    (settled : ∀ r1 row', arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
          (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
      row2.incarnation.state ≠ .Listen ∨ TcpEffect.synUnsent row' = false) :
    TakeOut mem laws s net bytes sy traffic now now1 mtu decoded sg at_ s2 row2 back ends wr present ecr :=
  TcpLayerTopHandshakeSynRecvTake.take_of_reach mem laws reach hmarks hmut notTimeWait hends hrw opening settled

/-- `takeOut_of_reach` once `find_for` named `at_` and its tick left the
slot open. -/
theorem takeOut_of_open_tick {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    {s clocked : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {sy : Syns} {traffic : U8} {now now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {s2 : Tcp M Bf Rn Rw Ow} {row2 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {ends : conn.Ends} {wr : Bool}
    {present : Bool} {ecr : U32}
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem clocked at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false)
    (notListen : row2.incarnation.state ≠ .Listen)
    (quiet : TcpLayerCookieQuiet.ConfirmQuiet s row2 sg := by confirm_quiet) :
    TakeOut mem laws s net bytes sy traffic now now1 mtu decoded sg at_ s2 row2 back ends wr present ecr :=
  takeOut_of_reach mem laws
    (fun _ _ atRow => TcpLayerTakeGeneral.of_run mem
      (.kept hclk hdec hseg hign (.row hfind htick (TcpLayerCookieQuiet.open_cookie_listener_quiet mem (selected_row_read mem laws s2 at_ row2 back hmut) (quiet.after_tick mem hclk htick)) atRow)))
    hmarks hmut notTimeWait hends hrw opening (fun _ _ _ => .inl notListen)

set_option hygiene false in
macro "take_row_proof_with" notTimeWait:ident opening:ident notListen:ident : tactic => `(tactic| (
  exact TcpLayerTopHandshakeTakeRow.takeOut_of_open_tick mem laws hclk hdec hseg hign hmarks
    hfind htick hmut $notTimeWait:ident hends hrw
    $opening:ident $notListen:ident))

set_option hygiene false in
macro "take_row_proof" hst2:ident : tactic => `(tactic| (
  have notTimeWait : row2.state ≠ .TimeWait := by rw [$hst2:ident]; nofun
  have opening (_ : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :=
    TcpEffect.syn_would_owe_reset_quiet mem sg decoded.options.mss net mtu (row := row2)
      (TcpLayerCookieQuiet.row_of_row_mut laws.rows hmut)
      (by rw [show row2.incarnation.state = _ from $hst2:ident]; exact conn.State.noConfusion)
      (by rw [show row2.incarnation.state = _ from $hst2:ident]; exact conn.State.noConfusion)
  have notListen : row2.incarnation.state ≠ .Listen := by rw [show row2.incarnation.state = _ from $hst2:ident]; nofun
  take_row_proof_with notTimeWait opening notListen))

/-- After a closing tick, the real receive selects the listener with a
second lookup and uses the already computed arrival time. The confirm hook
cannot seat on it (`ConfirmQuiet`: no key, a row not in LISTEN, or a segment
that is not a confirmation); a seated confirmation is
`TcpLayerTopHandshakeSynRecvTake.take_general_confirmed_row_spec`. -/
theorem take_general_after_tick_listen_room_spec {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (true, s2))
    (next : Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wr : Bool) (room : s2.owed_len ≠ Slice.len ((owedLaw laws).view s2.owed))
    (settled : ∀ r1 row', arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
          (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
      row2.incarnation.state ≠ .Listen ∨ TcpEffect.synUnsent row' = false)
    (quiet : TcpLayerCookieQuiet.ConfirmQuiet s row2 sg := by confirm_quiet) :
    TakeOut mem laws s net bytes sy traffic now now1 mtu decoded sg at_ s2 row2 back ends wr present ecr := by
  have hrw (full : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := (room full).elim
  have opening (full : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed)) :
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false := (room full).elim
  exact takeOut_of_reach mem laws
    (fun _ _ atRow => TcpLayerTakeGeneral.of_run mem
      (.kept hclk hdec hseg hign (.moved hfind htick next (TcpLayerCookieQuiet.open_cookie_listener_quiet mem
        (selected_row_read mem laws s2 at_ row2 back hmut) (quiet.after_tick mem hclk htick)) atRow)))
    hmarks hmut notTimeWait hends hrw opening settled

/-- A listener found after expiry checks both reset gates before mutation.
With space available it takes the same selected listener directly. As
`take_general_after_tick_listen_room_spec`, for a confirm hook that cannot
seat (`ConfirmQuiet`). -/
theorem take_general_after_tick_listen_spec {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (initial at_ : Usize) (clocked s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, clocked))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some initial))
    (htick : Tcp.tick_row_for_take mem clocked initial now1 = ok (true, s2))
    (next : Tcp.find_for mem s2 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (wr opening : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hopening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok opening)
    (settled : ∀ r1 row', arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row2 s2.key s2.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpEffect.ceOf traffic)
          (TcpEffect.rowSynOffer row2 sg) now1 mtu = ok (r1, row') →
      row2.incarnation.state ≠ .Listen ∨ TcpEffect.synUnsent row' = false)
    (quiet : TcpLayerCookieQuiet.ConfirmQuiet s row2 sg := by confirm_quiet) :
    TakeOut mem laws s net bytes sy traffic now now1 mtu decoded sg at_ s2 row2 back ends
      (wr || opening) present ecr := by
  have reach : ∀ r s', TcpLayerTakeGeneral.AtRow mem s2 at_ net bytes decoded sg traffic now1 mtu r s' →
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (r, s') := fun _ _ atRow =>
    TcpLayerTakeGeneral.of_run mem (.kept hclk hdec hseg hign (.moved hfind htick next (TcpLayerCookieQuiet.open_cookie_listener_quiet mem
        (selected_row_read mem laws s2 at_ row2 back hmut) (quiet.after_tick mem hclk htick)) atRow))
  cases opening
  · simp only [Bool.or_false]
    exact takeOut_of_reach mem laws reach hmarks hmut notTimeWait hends hrw hopening settled
  · simp only [Bool.or_true]
    constructor
    · rintro ⟨full, _⟩
      have selected := selected_row_read mem laws s2 at_ row2 back hmut
      have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem s2 at_ net decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss mtu row2 selected notTimeWait
      have view := (owedLaw laws).as_ref s2.owed
      apply reach
      cases wr
      · exact .refusedSyn handoff view full (hrw full) (hopening full)
      · exact .refused handoff view full (hrw full)
    · intro canTake
      have room : s2.owed_len ≠ Slice.len ((owedLaw laws).view s2.owed) :=
        fun full => canTake ⟨full, rfl⟩
      exact (take_general_after_tick_listen_room_spec mem laws s net bytes sy traffic now now1 decoded sg
        initial at_ clocked s2 row2 back ends present ecr hclk hdec hseg hign hmarks hfind htick
        next hmut notTimeWait hends true room settled).2 canTake

/-- The listener reached after a closing tick consumes an ignored segment
and writes its actual clock without queuing a reset, at any device MTU `mtu`.
The segment has RST or no ACK, so it is no cookie confirmation, at any key. -/
theorem take_general_after_tick_listen_ignore
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s clocked ticked : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now clock : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (initial index : Usize) (row : conn.Conn Bf Rn) (ends : conn.Ends)
    (advance : Tcp.step_clock mem s now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags sy net = ok false)
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, ticked))
    (next : Tcp.find_for mem ticked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (slot : SlotSome mem ticked index row) (listens : row.state = .Listen)
    (wakeFar : row.incarnation.timers.wake = seq.FAR) (rowClock : row.now.val ≤ clock.val)
    (still : row.send_buffer.len = 0#usize ∧ row.incarnation.send.fin = .None)
    (ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧
      ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8))) :
    ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows index =
        ok (some row, back) ∧
      TcpEffect.takeGeneral mem s net bytes sy traffic now mtu = ok (.Row index,
        { ticked with
          rows := back (some { row with now := clock })
          reports_owed := row.reports.pending || ticked.reports_owed }) := by
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows index =
      ok (some row) := by obtain ⟨_, _, _, read⟩ := slot; exact read
  have quiet : TcpLayerCookieQuiet.ConfirmQuiet s row seg := by
    refine Or.inr (Or.inr ?_)
    rcases ignore with reset | ⟨_, noAck, _⟩
    · exact TcpLayerCookieListenSplit.confirmBits_ne_of_rst reset
    · exact TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  let ready := { row with now := clock }
  obtain ⟨observed, back, read, mutate⟩ := laws.rows.1 ticked.rows index
  rw [readRow] at read
  obtain rfl := Result.ok_injective read
  have silent : listen_with_mtu bR bM eR eM ready ticked.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends clock mtu = ok (.None, ready) := by
    have spec := TcpLayerTopHandshakeConnSpecs.listen_spec bR bM eR eM ready ticked.key
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends clock mtu
    rcases ignore with reset | ⟨notReset, notAck, hdrop⟩
    · exact spec.1 (bne_iff_ne.mpr reset)
    · exact spec.2.2 notReset notAck (hdrop.imp id (fun hfin => bne_iff_ne.mpr hfin))
  have answered := TcpLayerListenMtu.listener_row_reads bR bM eR eM row ticked.key decoded seg bytes net
      (TcpEffect.ceOf traffic) clock mtu ends (micros := ticked.micros) (next := ready) readEnds listens
      wakeFar rowClock still silent
  have first : Tcp.row_would_owe_reset mem ticked index seg = ok false := by
    rcases ignore with reset | ⟨notReset, notAck, _⟩
    · exact TcpLayerRowWouldOweReset.reset_eq mem readRow reset
    · rw [TcpLayerRowWouldOweReset.listen_eq mem readRow listens notReset, notAck]; simp
  have second : Tcp.syn_would_owe_reset mem ticked index seg decoded.options.mss net mtu = ok false :=
    TcpLayerListenMtu.syn_would_owe_reset_listen_ignored mem readRow listens seg _ net mtu
      (ignore.imp id (·.2.2))
  obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  obtain ⟨_, handle⟩ := take_general_after_tick_listen_spec mem laws s net bytes sy traffic now clock
    decoded seg initial index clocked ticked row back ends present echo advance decode segment keep
    stamps find tick next mutate (by change row.state ≠ .TimeWait; rw [listens]; nofun) readEnds false false
    (fun _ => first) (fun _ => second)
    (fun _ _ run => .inr ((Library.ok_pair_inj (answered.symm.trans run)).2 ▸ TcpEffect.synUnsent_listen listens))
  exact ⟨back, mutate, (handle (by simp) .None ready answered).1 rfl⟩

#print axioms take_general_after_tick_listen_ignore

/-- `TcpEffect.takeGeneral` for a segment `find_for` sends to a SYN-SENT row. -/
theorem take_general_synSent_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (notTimeWait : row2.incarnation.state ≠ .TimeWait)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (opening : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss net mtu = ok false)
    (notListen : row2.incarnation.state ≠ .Listen)
    (quiet : TcpLayerCookieQuiet.ConfirmQuiet s row2 sg := by confirm_quiet) :
    TakeOut mem laws s net bytes sy traffic now now1 mtu decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof_with notTimeWait opening notListen

/-- `TcpEffect.takeGeneral` for a segment selecting a LAST-ACK row. -/
theorem take_general_lastAck_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (traffic : U8) (now now1 : U64) (mtu : U32)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .LastAck)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy traffic now now1 mtu decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2


#print axioms take_general_lastAck_spec

#print axioms take_general_after_tick_listen_room_spec
#print axioms take_general_after_tick_listen_spec
#print axioms take_general_synSent_spec

end TcpLayerTopHandshakeTakeRow
