import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.ListenSynWouldOweReset
import TcpLayer.Lemmas.Cookie.NoKeyTactic

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentDropStep

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: the segments the row drops

RFC 9293 section 3.10.7.3 drops, in SYN-SENT, a segment with an unacceptable
ACK that is itself a reset, a reset without an acceptable ACK, and a segment
with neither SYN nor RST. The Rust leaves the row as it was but for its clock
and the `owes` flag (`arrive_syn_sent_badAck_spec`, `arrive_syn_sent_rstDrop_spec`,
`arrive_syn_sent_noSyn_spec`).

`synSent_drop_step_rel`: such an arrival logs `.received x m` with action
`.dropSilent`, and `TcpTopRel`, `At` and `OnTime` hold after it. It is the
shared non-processing step (`TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel`)
with every row fact discharged for a SYN-SENT row: the phase is SYN-SENT, the
peer's SYN has not been processed, so no crossing SYN-ACK, no timestamp state
and no ECE change, and `RecvOk` comes from `recvOk_preSync_np`.
-/

/-- Native SYN-SENT drops either carry RST or leave the SYN flag clear.
An ACK selects the drop when it is acceptable (in range and without an unsent
timestamp echo) without RST, or rejected (out of range or unsent timestamp echo)
with RST. -/
def SynSentDropGuard {Bf Rn : Type} (row : conn.Conn Bf Rn) (time : Nat)
    (flags : U8) (wireAck : U32) (stamps : Option (U32 × U32)) : Prop :=
  (((flags &&& arrive.SYN) != 0#u8) = false ∨ ((flags &&& arrive.RST) != 0#u8) = true) ∧
  (((flags &&& arrive.ACK) != 0#u8) = true → ∀ ack,
    seq.lift_seq row.send.una wireAck = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time stamps) =
      ((flags &&& arrive.RST) != 0#u8))

variable {M Bf Rn Rw Ow : Type}

theorem no_opening_reset_of_flags
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (i : Usize) (sg : arrive.Seg) (mss : Option U16)
    (flags : ((sg.flags &&& arrive.SYN) != 0#u8) = false ∨
      ((sg.flags &&& arrive.RST) != 0#u8) = true) :
    TcpEffect.synResetWithoutDevice mem s i sg mss = ok false := by
  simp only [TcpEffect.Tcp.listen_syn_would_owe_reset_eq]
  rcases flags with noSyn | rst
  · simp [TcpLayerHas.has_eq sg.flags, noSyn, bind_ok]
  · cases syn : ((sg.flags &&& arrive.SYN) != 0#u8) <;>
      simp [TcpLayerHas.has_eq sg.flags, syn, rst, bind_ok]

/-- The native quiet tick and second row lookup shared by the drops and the
queued reset reply. -/
theorem take_general_synSent_quiet_front_of_lookup
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64} {wouldReset : Bool}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max (callTime now) s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (resetWhenFull : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      Tcp.row_would_owe_reset mem ticked i sg = ok wouldReset)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      TcpEffect.synResetWithoutDevice mem ticked i sg decoded.options.mss = ok false) :
    ∃ rowsTick back ends present ecr,
      let stepped : conn.Conn Bf Rn := { row with now := clock }
      let ticked : Tcp M Bf Rn Rw Ow := { s with
        clock := clock
        rows := rowsTick
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now clock decoded sg i
        ticked stepped back ends wouldReset present ecr ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rowsTick i = ok (some stepped, back) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsTick =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsTick j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr := by
  obtain ⟨eff, hclock, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have he : eff = clock := UScalar.eq_of_val_eq (by rw [heff, hnow]; omega)
  subst eff
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  have rowClock : (if clock > row.now then clock else row.now) = clock := by
    split
    · rfl
    · rename_i notLater
      have notGreater : ¬ row.now.val < clock.val := notLater
      exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨n, hcount, hi, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut stepped
  let s2 : Tcp M Bf Rn Rw Ow := { s with
    clock := clock
    rows := back (some stepped)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := clock } i clock =
      ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := clock } i clock row back emut hwake htw
      (by change row.state ≠ .Closed; rw [hst]; exact conn.State.noConfusion)
    simpa only [rowClock, stepped] using e
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some stepped) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some stepped)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ends, hends, _, _, _⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  refine ⟨back (some stepped), back2, ends, present, ecr, ?_, emut2, ecount, ?_, hends, hmarks⟩
  · exact TcpLayerTopHandshakeTakeRow.take_general_synSent_spec mem laws s net bytes sy ce
      now clock decoded sg i s2 stepped back2 ends wouldReset present ecr hclock hdec hseg hign
      hmarks hfind htick emut2 (by change row.state ≠ .TimeWait; rw [hst]; exact conn.State.noConfusion) hends (resetWhenFull s2 hrow2)
      (openingWhenFull s2 hrow2) (by change row.state ≠ .Listen; rw [hst]; exact conn.State.noConfusion)
      (TcpLayerCookieQuiet.quiet_of_state (by change row.state ≠ .Listen; rw [hst]; exact conn.State.noConfusion))
  · intro j other
    rw [eread, ite_eq_right other]

theorem take_general_synSent_quiet_front
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64} {wouldReset : Bool}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (_sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (resetWhenFull : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      Tcp.row_would_owe_reset mem ticked i sg = ok wouldReset)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      TcpEffect.synResetWithoutDevice mem ticked i sg decoded.options.mss = ok false) :
    ∃ rowsTick back ends present ecr,
      let stepped : conn.Conn Bf Rn := { row with now := clock }
      let ticked : Tcp M Bf Rn Rw Ow := { s with
        clock := clock
        rows := rowsTick
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now clock decoded sg i
        ticked stepped back ends wouldReset present ecr ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rowsTick i = ok (some stepped, back) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsTick =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsTick j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr :=
  take_general_synSent_quiet_front_of_lookup mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
    hnow oldClock hwake htw resetWhenFull openingWhenFull

/-- The selected SYN-SENT row advances through the native quiet tick and
returns a row without adding a reset reply. -/
private theorem take_general_synSent_quiet_none_of_arrival
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row after : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max (callTime now) s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (noReset : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      Tcp.row_would_owe_reset mem ticked i sg = ok false)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      TcpEffect.synResetWithoutDevice mem ticked i sg decoded.options.mss = ok false)
    (arrival : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key s.micros decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) clock = ok (.None, after)) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨rowsTick, back, ends, present, ecr, hout, rowMut, count, other, _, _⟩ :=
    take_general_synSent_quiet_front_of_lookup mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
      hnow oldClock hwake htw (fun ticked selected _ => noReset ticked selected) openingWhenFull
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 rowsTick i stepped back rowMut after
  obtain ⟨tos, hop, transmit⟩ : ∃ tos hop, TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst after tos hop := by
    by_cases closed : after.state = .Closed ∨ after.state = .Listen
    · refine ⟨0#u8, none, fun _ => ⟨rfl, rfl⟩, fun live => ?_⟩
      rcases closed with closed | listen
      · exact False.elim (live.1 closed)
      · exact False.elim (live.2 listen)
    · obtain ⟨tos, selectedTos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        after 0#u64 0#u64 arrive.RST
      exact ⟨tos, after.hop_limit, fun inactive => False.elim (closed inactive),
        fun _ => ⟨selectedTos, rfl⟩⟩
  have took := (hout.2 (by rintro ⟨_, h⟩; cases h) .None after tos hop arrival transmit).1 rfl
  refine ⟨back (some after), took, ecount.trans count, by rw [eread, ite_eq_left rfl], ?_⟩
  intro j ne
  rw [eread, ite_eq_right ne]
  exact other j ne

/-- A quiet receive leaves a sent SYN-SENT row selected without adding a reset. -/
theorem take_general_synSent_quiet_none
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row after : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (_sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (noReset : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      Tcp.row_would_owe_reset mem ticked i sg = ok false)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      TcpEffect.synResetWithoutDevice mem ticked i sg decoded.options.mss = ok false)
    (arrival : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key s.micros decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row sg) clock = ok (.None, after)) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
  take_general_synSent_quiet_none_of_arrival mem laws s net bytes sy ce now hdec hseg hign hfind
    hslot hst hnow oldClock hwake htw noReset openingWhenFull arrival

private theorem arrive_row_with_synSent_no_opening {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (hnow : row.now = now)
    (hwake : seq.reached row.timers.wake now = ok false)
    (hst : row.state = .SynSent)
    (noOpening : ((seg.flags &&& arrive.SYN) != 0#u8) = false ∨
      ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    arrive_row_with bR bM eR eM row key micros decoded seg bytes net sp dp ce (TcpEffect.rowSynOffer row seg) now =
      TcpEffect.thenWaits (arrive.Conn.arrive_syn_sent bR bM eR eM row decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg bytes
        row.agreed.receive_shift) := by
  have unsent := TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec bR bM eR eM row hst
  cases row
  cases ‹conn.Incarnation›
  dsimp only at hnow hwake hst
  subst hnow hst
  simp only [TcpEffect.arrive_row_with_eq]
  have notLater : ∀ x : U64, ¬ (x > x) := fun x h => Nat.lt_irrefl _ h
  simp only [notLater, ↓reduceIte, bind_ok]
  rw [hwake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [unsent, bind_ok]
  rcases noOpening with noSyn | rst
  · simp [TcpLayerHas.has_eq, noSyn, bind_ok]
  · simp [TcpLayerHas.has_eq, rst, bind_ok]

/-- The actual selected SYN-SENT writer drops the segment selected by
the native SYN, ACK, and RST branches. The native quiet tick sets the row clock to
the effective host clock before the receive. -/
theorem take_general_synSent_drop_quiet
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max (callTime now) s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (drop : SynSentDropGuard row clock.val sg.flags sg.ack sg.stamps) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i =
        ok (some { row with now := clock, owes := true }) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨ack, hlift, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec stepped.send.una sg.ack huna)
  have check (hasAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true) :
      (((ack <= stepped.send.iss) || (ack > stepped.send.max)) ||
        TcpEffect.echoesUnsent stepped sg.stamps) = ((sg.flags &&& arrive.RST) != 0#u8) :=
    drop.2 hasAck ack hlift
  have noReset (ticked : Tcp M Bf Rn Rw Ow)
      (rowRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows i = ok (some stepped)) :
      Tcp.row_would_owe_reset mem ticked i sg = ok false := by
    obtain ⟨picked, pickedLift, hreset⟩ := TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
      mem ticked i stepped sg rowRead hst huna
    obtain rfl := TcpLayerArrive.ok_inj (pickedLift.symm.trans hlift)
    rw [hreset]
    by_cases reset : ((sg.flags &&& arrive.RST) != 0#u8) = true
    · simp [reset]
    · by_cases hasAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true
      · have good := (check hasAck).trans (Bool.eq_false_iff.mpr reset)
        simp only [reset, hasAck, Bool.false_eq_true, ↓reduceIte, good]
      · simp [reset, hasAck]
  have hreach : seq.reached row.timers.wake clock = ok false := by
    rw [TcpLayerTier1.reached_eq_le_lt]
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro h
    apply hwake
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have harr := arrive_row_with_synSent_no_opening
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key (micros := s.micros) decoded sg bytes net decoded.fields.source_port
    decoded.fields.destination_port
    ce clock rfl hreach hst drop.1
  have hleaf : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes stepped.agreed.receive_shift =
        ok (.None, { stepped with owes := true }) := by
    by_cases reset : ((sg.flags &&& arrive.RST) != 0#u8) = true
    · by_cases hasAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true
      · cases hbad : ((ack <= stepped.send.iss) || (ack > stepped.send.max)) with
        | true =>
          have run := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_badAck_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
            sg bytes stepped.agreed.receive_shift ack hasAck hlift hbad
          simpa only [reset, ↓reduceIte] using run
        | false =>
          have hunsent : TcpEffect.echoesUnsent stepped sg.stamps = true := by
            have hc := (check hasAck).trans reset
            rw [hbad, Bool.false_or] at hc
            exact hc
          have run := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_unsentEcho_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
            sg bytes stepped.agreed.receive_shift ack hasAck hlift hbad hunsent
          simpa only [reset, ↓reduceIte] using run
      · exact TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_rstDrop_spec _ _ _ _
          stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg bytes stepped.agreed.receive_shift ack hlift reset (Or.inl (Bool.eq_false_iff.mpr hasAck))
    · have noReset := Bool.eq_false_iff.mpr reset
      have noSyn := drop.1.resolve_right reset
      exact TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_noSyn_spec _ _ _ _
        stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes stepped.agreed.receive_shift ack hlift noReset noSyn
        (fun hasAck => (Bool.or_eq_false_iff.mp ((check hasAck).trans noReset)).1)
        (fun hasAck => (Bool.or_eq_false_iff.mp ((check hasAck).trans noReset)).2)
  rw [hleaf, TcpEffect.thenWaits_ok, waitedRow_syn (row := { stepped with owes := true }) sameUna] at harr
  obtain ⟨rows', took, count, lookup, other⟩ := take_general_synSent_quiet_none_of_arrival
    mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst hnow oldClock hwake htw noReset
    (fun ticked _ _ => no_opening_reset_of_flags mem ticked i sg decoded.options.mss drop.1) harr
  refine ⟨rows', ?_, count, lookup, other⟩
  have reports : stepped.reports.pending = row.reports.pending := rfl
  simpa only [reports, ← Bool.or_assoc, Bool.or_self] using took

/-- Compatibility for the quiet drop after the local SYN was sent. -/
theorem take_general_synSent_drop
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (_sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (drop : SynSentDropGuard row clock.val sg.flags sg.ack sg.stamps) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i =
        ok (some { row with now := clock, owes := true }) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
  take_general_synSent_drop_quiet mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
    hnow oldClock hwake htw huna sameUna drop

#print axioms take_general_synSent_drop_quiet
#print axioms take_general_synSent_drop

/-- An invalid ACK requiring a reset with room in the ring writes the stepped
SYN-SENT row and appends the reset with the decoded echo and native marks. -/
theorem take_general_synSent_ack_reply_reset
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (badAck : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsent { row with now := clock } sg.stamps) = true)
    (capPos : 0 < ((owedLaw laws).view s.owed).length)
    (capBound : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (startBound : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (stampsOff : row.agreed.stamps = .Off) :
    ∃ after rowsFinal ends present ecr tos item,
      Tcp.take_general mem s net bytes sy ce now = ok (.Row i, after) ∧
      after = { s with
        clock := clock
        rows := rowsFinal
        owed := after.owed
        owed_len := after.owed_len
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed } ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsFinal =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal i =
        ok (some { row with now := clock, owes := true }) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      ((owedLaw laws).view after.owed).length = ((owedLaw laws).view s.owed).length ∧
      after.owed_len.val = s.owed_len.val + 1 ∧
      (∀ k, k < s.owed_len.val →
        ((owedLaw laws).view after.owed).val[(s.owed_start.val + k) %
          ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) %
          ((owedLaw laws).view s.owed).length]?) ∧
      ((owedLaw laws).view after.owed).val[(s.owed_start.val + s.owed_len.val) %
        ((owedLaw laws).view s.owed).length]? = some item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
        0#u64 0#u64 arrive.RST = ok tos ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = row.hop_limit ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧ item.syn_mss = 0#u16 ∧
      item.seq = sg.ack ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  let replyRow : conn.Conn Bf Rn := { stepped with owes := true }
  obtain ⟨ack, lift, _⟩ := ok_of_spec (lift_seq_spec stepped.send.una sg.ack huna)
  have wakeNotReached : seq.reached stepped.timers.wake clock = ok false := by
    rw [TcpLayerTier1.reached_eq_le_lt]
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro due
    exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)
  have arrived := TcpLayerTopHandshakeSynSentTake.arrive_row_with_synSent_without_seating
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key (micros := s.micros) decoded sg bytes net decoded.fields.source_port
    decoded.fields.destination_port
    ce (TcpEffect.rowSynOffer stepped sg) clock rfl wakeNotReached hst (Or.inr ackSet)
  have bad : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes
      stepped.agreed.receive_shift = ok (.Reset sg.ack, replyRow) := by
    cases hbad : ((ack <= stepped.send.iss) || (ack > stepped.send.max)) with
    | true =>
      have run := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_badAck_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes stepped.agreed.receive_shift ack ackSet lift hbad
      simpa only [noRst, Bool.false_eq_true, ↓reduceIte] using run
    | false =>
      have hunsent : TcpEffect.echoesUnsent stepped sg.stamps = true := by
        have hc : (((ack <= stepped.send.iss) || (ack > stepped.send.max)) ||
            TcpEffect.echoesUnsent stepped sg.stamps) = true := badAck ack lift
        rw [hbad, Bool.false_or] at hc
        exact hc
      have run := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_unsentEcho_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes stepped.agreed.receive_shift ack ackSet lift hbad hunsent
      simpa only [noRst, Bool.false_eq_true, ↓reduceIte] using run
  rw [bad, TcpEffect.thenWaits_ok, waitedRow_syn (row := replyRow) sameUna] at arrived
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    take_general_synSent_quiet_front_of_lookup (wouldReset := true) mem laws s net bytes sy ce now
      hdec hseg hign hfind hslot hst hnow oldClock hwake htw (by
        intro ticked selected _
        obtain ⟨picked, lifted, native⟩ :=
          TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem ticked i stepped
            sg selected hst huna
        have isBad : (((picked <= stepped.send.iss) || (picked > stepped.send.max)) ||
            TcpEffect.echoesUnsent stepped sg.stamps) = true :=
          badAck picked lifted
        simp only [native, noRst, ackSet, Bool.false_eq_true, ↓reduceIte, isBad])
      (fun _ _ full => False.elim
        (Nat.ne_of_lt room (by simpa only [Slice.len_val] using congrArg UScalar.val full)))
  have live : replyRow.state ≠ .Closed ∧ replyRow.state ≠ .Listen := by
    change row.state ≠ .Closed ∧ row.state ≠ .Listen
    rw [hst]; simp
  obtain ⟨tos, tosRead⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    replyRow 0#u64 0#u64 arrive.RST
  let s3 : Tcp M Bf Rn Rw Ow := { s with
    clock := clock
    rows := back (some replyRow)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have nonempty : arrive.Reply.Reset sg.ack ≠ .None := by intro eq; cases eq
  obtain ⟨after, owe, _, _, _, _, _, _, _, _, _, _, cap, _, added⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws s3 capPos capBound startBound room
      ends (.Reset sg.ack) tos row.hop_limit present 0#u32 ecr
  obtain ⟨len, older, item, itemRead, itemFields⟩ := added nonempty
  obtain ⟨framed, framedOwe, frame, _⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec
    mem laws s3 ends (.Reset sg.ack) tos row.hop_limit present 0#u32 ecr
    capPos capBound (Nat.le_of_lt room) startBound
  have sameHost := TcpLayerArrive.ok_inj (framedOwe.symm.trans owe)
  subst framed
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      replyRow tos row.hop_limit :=
    ⟨fun inactive => by
      rcases inactive with closed | listen
      · exact False.elim (live.1 closed)
      · exact False.elim (live.2 listen),
      fun _ => ⟨tosRead, rfl⟩⟩
  have notFull : ¬ (s.owed_len = Slice.len ((owedLaw laws).view s.owed) ∧ true = true) := by
    rintro ⟨full, _⟩
    have len := congrArg UScalar.val full
    rw [Slice.len_val] at len
    omega
  -- A SYN-SENT row has no Timestamps in use, so its reset carries TSval 0.
  have resetZero : TcpLayerTopCloseSpec.resetTimestampValue replyRow = 0#u32 := by
    have state : replyRow.incarnation.state = .SynSent := hst
    have stamps : replyRow.incarnation.agreed.stamps = .Off := stampsOff
    unfold TcpLayerTopCloseSpec.resetTimestampValue TcpLayerTopCloseSpec.negotiatedResetTimestampValue
    rw [state, stamps]
  have took := (take.2 notFull
    (.Reset sg.ack) replyRow tos row.hop_limit arrived marks).2 after nonempty (by
      rw [resetZero]
      simpa only [s3, replyRow, stepped, ← Bool.or_assoc, Bool.or_self] using owe)
  obtain ⟨finalCount, finalRows⟩ := laws.rows.2.1 rowsTick i stepped back rowMut replyRow
  refine ⟨after, back (some replyRow), ends, present, ecr, tos, item, took, frame,
    finalCount.trans count, by rw [finalRows, ite_eq_left rfl], ?_, cap, len, older,
    itemRead, endRead, stamp, tosRead, itemFields⟩
  intro j ne
  rw [finalRows, ite_eq_right ne]
  exact other j ne

theorem take_general_synSent_reply_reset
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (_sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (badAck : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsent { row with now := clock } sg.stamps) = true)
    (capPos : 0 < ((owedLaw laws).view s.owed).length)
    (capBound : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (startBound : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (stampsOff : row.agreed.stamps = .Off) :
    ∃ after rowsFinal ends present ecr tos item,
      Tcp.take_general mem s net bytes sy ce now = ok (.Row i, after) ∧
      after = { s with
        clock := clock
        rows := rowsFinal
        owed := after.owed
        owed_len := after.owed_len
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed } ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsFinal =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal i =
        ok (some { row with now := clock, owes := true }) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      ((owedLaw laws).view after.owed).length = ((owedLaw laws).view s.owed).length ∧
      after.owed_len.val = s.owed_len.val + 1 ∧
      (∀ k, k < s.owed_len.val →
        ((owedLaw laws).view after.owed).val[(s.owed_start.val + k) %
          ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) %
          ((owedLaw laws).view s.owed).length]?) ∧
      ((owedLaw laws).view after.owed).val[(s.owed_start.val + s.owed_len.val) %
        ((owedLaw laws).view s.owed).length]? = some item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
        0#u64 0#u64 arrive.RST = ok tos ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = row.hop_limit ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧ item.syn_mss = 0#u16 ∧
      item.seq = sg.ack ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST :=
  take_general_synSent_ack_reply_reset mem laws s net bytes sy ce now
    hdec hseg hign hfind hslot hst hnow oldClock hwake htw huna sameUna ackSet noRst badAck
    capPos capBound startBound room stampsOff

#print axioms take_general_synSent_ack_reply_reset
#print axioms take_general_synSent_reply_reset

/-- The phase of a SYN-SENT row whose SYN was sent is SYN-SENT. -/
theorem phase_synSent_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val) :
    phase inc.agreed inc.proto = .synSent := by
  rw [hm.phase_eq]; unfold rowPhase; rw [hst]; simp only [hsent, ↓reduceIte]

end TcpLayerTopHandshakeSynSentDropStep
