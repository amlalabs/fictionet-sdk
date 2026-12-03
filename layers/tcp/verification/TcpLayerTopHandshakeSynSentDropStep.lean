import TcpLayerTopHandshakeSynSentRecv
import TcpLayerStepClock
import TcpLayerTopHandshakeSynSentSpecs
import TcpLayerTopDataArriveRfcCoreStep
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopHandshakeSynSentTake
import TcpLayerTopHandshakeRowSpecs
import TcpLayerTopHandshakeArriveBase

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSynSentDropRow (tsState_none_of_peerSyn_none peerSyn_none_of_synSent)
open TcpLayerTopHandshakeSynSentDropSpec (crossingSynAck_false_of_peerSyn_none peerSyn_snoc_np
  eceOn_snoc_rx)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentDropStep

/-- Native SYN-SENT drops either carry RST or leave the SYN flag clear.
An ACK selects the drop when it is acceptable without RST or unacceptable
with RST. -/
def SynSentDropGuard {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (flags : U8) (wireAck : U32) : Prop :=
  (((flags &&& arrive.SYN) != 0#u8) = false ∨ ((flags &&& arrive.RST) != 0#u8) = true) ∧
  (((flags &&& arrive.ACK) != 0#u8) = true → ∀ ack,
    seq.lift_seq row.send.una wireAck = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = ((flags &&& arrive.RST) != 0#u8))

private theorem no_opening_reset_of_flags {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (s : Tcp M Bf Rn Rw Ow Ls)
    (i : Usize) (sg : arrive.Seg) (mss : Option U16)
    (flags : ((sg.flags &&& arrive.SYN) != 0#u8) = false ∨
      ((sg.flags &&& arrive.RST) != 0#u8) = true) :
    Tcp.listen_syn_would_owe_reset mem s i sg mss = ok false := by
  have hasFlag (flag : U8) : arrive.has sg.flags flag = ok ((sg.flags &&& flag) != 0#u8) := by
    unfold arrive.has
    simp [lift]
  unfold Tcp.listen_syn_would_owe_reset
  rcases flags with noSyn | rst
  · simp [hasFlag, noSyn, bind_ok]
  · cases syn : ((sg.flags &&& arrive.SYN) != 0#u8) <;>
      simp [hasFlag, syn, rst, bind_ok]

/-- The native quiet tick and second row lookup shared by the drops and the
queued reset reply. -/
theorem take_general_synSent_quiet_front_of_lookup {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64} {wouldReset : Bool}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max now.val s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (resetWhenFull : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      Tcp.row_would_owe_reset mem ticked i sg = ok wouldReset)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      Tcp.listen_syn_would_owe_reset mem ticked i sg decoded.options.mss = ok false) :
    ∃ rowsTick back ends present ecr,
      let stepped : conn.Conn Bf Rn := { row with now := clock }
      let ticked : Tcp M Bf Rn Rw Ow Ls := { s with
        clock := clock
        rows := rowsTick
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now clock decoded sg i
        ticked stepped back ends wouldReset present ecr ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut rowsTick i = ok (some stepped, back) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rowsTick =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsTick j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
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
  let s2 : Tcp M Bf Rn Rw Ow Ls := { s with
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
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some stepped) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some stepped)) i = _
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
      hmarks hfind htick emut2 hst hends (resetWhenFull s2 hrow2)
      (openingWhenFull s2 hrow2)
  · intro j other
    rw [eread, ite_eq_right other]

theorem take_general_synSent_quiet_front {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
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
    (hnow : clock.val = max now.val s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (resetWhenFull : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      Tcp.row_would_owe_reset mem ticked i sg = ok wouldReset)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      Tcp.listen_syn_would_owe_reset mem ticked i sg decoded.options.mss = ok false) :
    ∃ rowsTick back ends present ecr,
      let stepped : conn.Conn Bf Rn := { row with now := clock }
      let ticked : Tcp M Bf Rn Rw Ow Ls := { s with
        clock := clock
        rows := rowsTick
        reports_owed := row.reports.pending || s.reports_owed
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
      TcpLayerTopHandshakeTakeRow.TakeOut mem laws s net bytes sy ce now clock decoded sg i
        ticked stepped back ends wouldReset present ecr ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut rowsTick i = ok (some stepped, back) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rowsTick =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsTick j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr :=
  take_general_synSent_quiet_front_of_lookup mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
    hnow oldClock hwake htw resetWhenFull openingWhenFull

/-- The selected SYN-SENT row advances through the native quiet tick and
returns a row without adding a reset reply. -/
private theorem take_general_synSent_quiet_none_of_arrival {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row after : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max now.val s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (noReset : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      Tcp.row_would_owe_reset mem ticked i sg = ok false)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      Tcp.listen_syn_would_owe_reset mem ticked i sg decoded.options.mss = ok false)
    (arrival : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.None, after)) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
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
theorem take_general_synSent_quiet_none {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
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
    (hnow : clock.val = max now.val s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (noReset : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      Tcp.row_would_owe_reset mem ticked i sg = ok false)
    (openingWhenFull : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      Tcp.listen_syn_would_owe_reset mem ticked i sg decoded.options.mss = ok false)
    (arrival : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } s.key decoded sg bytes
      net decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.None, after)) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := after.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
  take_general_synSent_quiet_none_of_arrival mem laws s net bytes sy ce now hdec hseg hign hfind
    hslot hst hnow oldClock hwake htw noReset openingWhenFull arrival

private theorem arrive_row_with_synSent_no_opening {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (hnow : row.now = now)
    (hwake : seq.reached row.timers.wake now = ok false)
    (hst : row.state = .SynSent)
    (noOpening : ((seg.flags &&& arrive.SYN) != 0#u8) = false ∨
      ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    arrive_row_with bR bM eR eM row key decoded seg bytes net sp dp ce now =
      arrive.Conn.arrive_syn_sent bR bM eR eM row decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg bytes
        row.agreed.receive_shift := by
  have unsent := TcpLayerTopHandshakeSynSentTake.syn_unsent_synSent_spec bR bM eR eM row hst
  cases row
  cases ‹conn.Incarnation›
  dsimp only at hnow hwake hst
  subst hnow hst
  unfold arrive_row_with
  have notLater : ∀ x : U64, ¬ (x > x) := fun x h => Nat.lt_irrefl _ h
  simp only [notLater, ↓reduceIte, bind_ok]
  rw [hwake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [unsent, bind_ok]
  rcases noOpening with noSyn | rst
  · simp [TcpLayerTopHandshakeSynSentTake.has_spec, noSyn, bind_ok]
  · simp [TcpLayerTopHandshakeSynSentTake.has_spec, rst, bind_ok]

/-- The actual selected SYN-SENT writer drops the segment selected by
the native SYN, ACK, and RST branches. The native quiet tick sets the row clock to
the effective host clock before the receive. -/
theorem take_general_synSent_drop_quiet {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max now.val s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (drop : SynSentDropGuard row sg.flags sg.ack) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i =
        ok (some { row with now := clock, owes := true }) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨ack, hlift, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec stepped.send.una sg.ack huna)
  have check (hasAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true) :
      ((ack <= stepped.send.iss) || (ack > stepped.send.max)) = ((sg.flags &&& arrive.RST) != 0#u8) :=
    drop.2 hasAck ack hlift
  have noReset (ticked : Tcp M Bf Rn Rw Ow Ls)
      (rowRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i = ok (some stepped)) :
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
    unfold seq.reached
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro h
    apply hwake
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have harr := arrive_row_with_synSent_no_opening
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce clock rfl hreach hst drop.1
  have hleaf : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes stepped.agreed.receive_shift =
        ok (.None, { stepped with owes := true }) := by
    by_cases reset : ((sg.flags &&& arrive.RST) != 0#u8) = true
    · by_cases hasAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true
      · have run := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_badAck_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg bytes stepped.agreed.receive_shift ack hasAck hlift ((check hasAck).trans reset)
        simpa only [reset, ↓reduceIte] using run
      · exact TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_rstDrop_spec _ _ _ _
          stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
          sg bytes stepped.agreed.receive_shift ack hlift reset (Or.inl (Bool.eq_false_iff.mpr hasAck))
    · have noReset := Bool.eq_false_iff.mpr reset
      have noSyn := drop.1.resolve_right reset
      exact TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_noSyn_spec _ _ _ _
        stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        sg bytes stepped.agreed.receive_shift ack hlift noReset noSyn
        (fun hasAck => (check hasAck).trans noReset)
  rw [hleaf] at harr
  obtain ⟨rows', took, count, lookup, other⟩ := take_general_synSent_quiet_none_of_arrival
    mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst hnow oldClock hwake htw noReset
    (fun ticked _ _ => no_opening_reset_of_flags mem ticked i sg decoded.options.mss drop.1) harr
  refine ⟨rows', ?_, count, lookup, other⟩
  have reports : stepped.reports.pending = row.reports.pending := rfl
  simpa only [reports, ← Bool.or_assoc, Bool.or_self] using took

/-- Compatibility for the quiet drop after the local SYN was sent. -/
theorem take_general_synSent_drop {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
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
    (hnow : clock.val = max now.val s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (drop : SynSentDropGuard row sg.flags sg.ack) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i =
        ok (some { row with now := clock, owes := true }) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
  take_general_synSent_drop_quiet mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst
    hnow oldClock hwake htw huna drop

#print axioms take_general_synSent_drop_quiet
#print axioms take_general_synSent_drop

/-- Actual selected-row close on a RST with an acceptable ACK. The reset
queues an aborted report and leaves the reply queue untouched. -/
theorem take_general_synSent_reset_ack {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max now.val s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (rstSet : ((sg.flags &&& arrive.RST) != 0#u8) = true)
    (acceptable : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      ((ack <= row.send.iss) || (ack > row.send.max)) = false) :
    ∃ after rows_final,
      arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true } = ok after ∧
      Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := clock
          rows := rows_final
          reports_owed := true
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i = ok (some after) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨ack, lifted, _⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec stepped.send.una sg.ack huna)
  have inRange := acceptable ack lifted
  have sent : row.send.iss.val < row.send.max.val := by
    have bounds := inRange
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at bounds
    change (¬ ack.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ack.val at bounds
    omega
  have acceptsReset : ((stepped.send.una < ack) && (ack <= stepped.send.max)) = true := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inRange
    change (¬ ack.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ack.val at inRange
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val
    rw [sameUna]
    omega
  have noPendingReply (ticked : Tcp M Bf Rn Rw Ow Ls)
      (lookup : mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i = ok (some stepped)) :
      Tcp.row_would_owe_reset mem ticked i sg = ok false := by
    obtain ⟨_, _, native⟩ := TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
      mem ticked i stepped sg lookup hst huna
    simp only [native, rstSet, ↓reduceIte]
  have reachable : seq.reached stepped.timers.wake clock = ok false := by
    unfold seq.reached
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro due
    exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)
  have notSynReceived : ({ stepped with owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    change row.state ≠ .SynReceived
    rw [hst]
    intro impossible
    cases impossible
  obtain ⟨after, reset, reports⟩ : ∃ after,
      arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { stepped with owes := true } = ok after ∧
      after.reports.pending = true := by
    obtain ⟨cold, native, _, _⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { stepped with owes := true } notSynReceived
    exact ⟨_, native, rfl⟩
  have arrival := TcpLayerTopHandshakeSynSentTake.arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce clock rfl reachable hst sent
  have native := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_rstAck_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
    stepped.agreed.receive_shift ack ackSet lifted inRange rstSet acceptsReset
  rw [native, reset, bind_ok] at arrival
  obtain ⟨rows', take, count, get, other⟩ := take_general_synSent_quiet_none
    mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw noPendingReply
    (fun ticked _ _ => no_opening_reset_of_flags mem ticked i sg decoded.options.mss (Or.inr rstSet)) arrival
  exact ⟨after, rows', reset, by simpa only [reports, Bool.true_or] using take, count, get, other⟩

#print axioms take_general_synSent_reset_ack

/-- An invalid ACK requiring a reset with room in the ring writes the stepped
SYN-SENT row and appends the reset with the decoded echo and native marks. -/
theorem take_general_synSent_ack_reply_reset {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (hnow : clock.val = max now.val s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (badAck : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      ((ack <= row.send.iss) || (ack > row.send.max)) = true)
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
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rowsFinal =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal i =
        ok (some { row with now := clock, owes := true }) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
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
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧
      item.seq = sg.ack ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  let replyRow : conn.Conn Bf Rn := { stepped with owes := true }
  obtain ⟨ack, lift, _⟩ := ok_of_spec (lift_seq_spec stepped.send.una sg.ack huna)
  have wakeNotReached : seq.reached stepped.timers.wake clock = ok false := by
    unfold seq.reached
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro due
    exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)
  have arrived := TcpLayerTopHandshakeSynSentTake.arrive_row_with_synSent_without_seating
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce clock rfl wakeNotReached hst (Or.inr ackSet)
  have bad := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_badAck_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
    stepped.agreed.receive_shift ack ackSet lift (badAck ack lift)
  rw [bad] at arrived
  simp only [noRst, Bool.false_eq_true, ↓reduceIte] at arrived
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    take_general_synSent_quiet_front_of_lookup (wouldReset := true) mem laws s net bytes sy ce now
      hdec hseg hign hfind hslot hst hnow oldClock hwake htw (by
        intro ticked selected _
        obtain ⟨picked, lifted, native⟩ :=
          TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec mem ticked i stepped
            sg selected hst huna
        have isBad : ((picked <= stepped.send.iss) || (picked > stepped.send.max)) = true :=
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
  let s3 : Tcp M Bf Rn Rw Ow Ls := { s with
    clock := clock
    rows := back (some replyRow)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have nonempty : arrive.Reply.Reset sg.ack ≠ .None := by intro eq; cases eq
  obtain ⟨after, owe, _, _, _, _, _, _, _, _, _, _, cap, _, added⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3 capPos capBound startBound room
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

theorem take_general_synSent_reply_reset {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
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
    (hnow : clock.val = max now.val s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (badAck : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      ((ack <= row.send.iss) || (ack > row.send.max)) = true)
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
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rowsFinal =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal i =
        ok (some { row with now := clock, owes := true }) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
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
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧
      item.seq = sg.ack ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST :=
  take_general_synSent_ack_reply_reset mem laws s net bytes sy ce now
    hdec hseg hign hfind hslot hst hnow oldClock hwake htw huna ackSet noRst badAck
    capPos capBound startBound room stampsOff

#print axioms take_general_synSent_ack_reply_reset
#print axioms take_general_synSent_reply_reset

/-- The actual selected SYN-SENT writer drops a segment with none of SYN,
RST or ACK set. The row clock is already the effective host clock and no
row timer runs before this arrival. -/
theorem take_general_synSent_no_controls {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow Ls) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : row.now.val = max now.val s.clock.val)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (hnrst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((sg.flags &&& arrive.SYN) != 0#u8) = false)
    (hnack : ((sg.flags &&& arrive.ACK) != 0#u8) = false) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := row.now
          rows := rows_final
          reports_owed := row.reports.pending || s.reports_owed
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows_final =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final i =
        ok (some { row with owes := true }) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows_final j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  obtain ⟨eff, hclock, heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have he : eff = row.now := UScalar.eq_of_val_eq (by rw [heff, hnow]; omega)
  subst eff
  obtain ⟨n, hcount, hi, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut row
  let s2 : Tcp M Bf Rn Rw Ow Ls := { s with
    clock := row.now
    rows := back (some row)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := row.now } i row.now =
      ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := row.now } i row.now row back emut hwake htw
      (by rw [show row.incarnation.state = .SynSent from hst]; exact conn.State.noConfusion)
    simpa only [TcpLayerTopHandshakeSynRecvTake.now_step_idem row row.now (le_refl _)] using e
  have hrow2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some row) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := TcpLayerArrive.ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row back2 emut2 { row with owes := true }
  obtain ⟨ack, hlift, hreset⟩ := TcpLayerTopHandshakeSynSentTake.row_would_owe_reset_synSent_spec
    mem s2 i row sg hrow2 hst huna
  have hrw : Tcp.row_would_owe_reset mem s2 i sg = ok false := by
    simpa only [hnrst, hnack, Bool.false_eq_true, ↓reduceIte] using hreset
  have hreach : seq.reached row.timers.wake row.now = ok false := by
    unfold seq.reached
    apply congrArg ok
    apply Bool.eq_false_iff.mpr
    intro h
    apply hwake
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
  have harr := TcpLayerTopHandshakeSynSentTake.arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce row.now rfl hreach hst sent
  have hleaf := TcpLayerTopHandshakeSynSentTake.arrive_syn_sent_noSyn_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
    sg bytes row.agreed.receive_shift ack hlift hnrst hnsyn
    (by intro ht; rw [hnack] at ht; cases ht)
  rw [hleaf] at harr
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout := TcpLayerTopHandshakeTakeRow.take_general_synSent_spec mem laws s net bytes sy ce
    now row.now decoded sg i s2 row back2 ends false present ecr hclock hdec hseg hign hmarks hfind
    htick emut2 hst hends (fun _ => hrw)
    (fun _ => no_opening_reset_of_flags mem s2 i sg decoded.options.mss (Or.inl hnsyn))
  obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with owes := true } 0#u64 0#u64 arrive.RST
  have hm : TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with owes := true } tos row.hop_limit := by
    constructor
    · intro hc
      rcases hc with hc | hc
      · change row.state = .Closed at hc
        rw [hst] at hc
        cases hc
      · change row.state = .Listen at hc
        rw [hst] at hc
        cases hc
    · intro _
      exact ⟨htos, rfl⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None { row with owes := true }
    tos row.hop_limit harr hm).1 rfl
  refine ⟨back2 (some { row with owes := true }), ?_, ecount2.trans ecount,
    by rw [eread2]; simp, fun j hj => by
      rw [eread2]; simp only [hj, ↓reduceIte]
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
      rw [eread]; simp only [hj, ↓reduceIte]⟩
  simpa only [s2, ← Bool.or_assoc, Bool.or_self] using htake

#print axioms take_general_synSent_no_controls

/-- The phase of a SYN-SENT row whose SYN was sent is SYN-SENT. -/
theorem phase_synSent_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val) :
    phase inc.agreed inc.proto = .synSent := by
  rw [hm.phase_eq]; unfold rowPhase; rw [hst]; simp only [hsent, ↓reduceIte]

/-- Append the silent drop to the selected active-open record.
The row keeps its state and send and receive fields, and only its clock and owes flag change. -/
theorem synSent_drop_step_rel_of_tcb {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (openTcb : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    -- The decision `x`: dropped, with the fields of an unprocessed segment before the peer's SYN.
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := true }))
    (hnow' : n'.val ≤ s'.clock.val)
    (hnow_ge : row.now.val ≤ n'.val) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne : x.d.action ≠ .process := by rw [hdrop]; decide
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hst hmatch0
  have hwf := hRows.slot_wf at_ row hslot
  refine TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel_of_tcb
    (row' := { row with now := n', owes := true }) (hlast_ka := rfl)
    hrel hR hRows hNB hDue hslot hft (by rw [hst]; intro h0; cases h0) openTcb
    hcs_nm hmatch0 (Or.inr hdrop) (crossingSynAck_false_of_peerSyn_none hps x)
    (fun rs hrs => by rw [hqd, hrs]; rfl) hxt hb hfits hretRoute hdispatch hchallenge
    (fun net hnet => TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np net _ inc.agreed inc.proto x
      hps hne (hrec net hnet) hecho hts hverd hinv hqd hrtt (hactok net hnet) hce hiw)
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt
    hs'_other hs'_at
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    hwf.challenge_le hnow' hnow_ge rfl (hRows.cold_mask_sound at_ row hslot)
    (fun _ => rfl) id (fun h0 => by rw [hdrop] at h0; cases h0)
    (fun h0 => by rw [hdrop] at h0; cases h0) ?_ ?_
  · intro _ tc htc
    rw [tsState_none_of_peerSyn_none inc.agreed _ (by rw [peerSyn_snoc_np hne]; exact hps)] at htc
    cases htc
  · rw [eceOn_snoc_rx hce hne]
    exact (hmatch0.ecn_sync hft).2.2.2.1

/-- A quiet drop after the local SYN has been sent. -/
theorem synSent_drop_step_rel {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The decision `x`: dropped, with the fields of an unprocessed segment before the peer's SYN.
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := true }))
    (hnow' : n'.val ≤ s'.clock.val)
    (hnow_ge : row.now.val ≤ n'.val) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t :=
  synSent_drop_step_rel_of_tcb hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0
    (Or.inl (by rw [phase_synSent_of_row hmatch0 hst hsent]; intro impossible; cases impossible))
    hdrop hrec hecho hts hverd hinv hqd hrtt hactok hce hiw hxt hb hfits hretRoute hdispatch
    hchallenge hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hnow' hnow_ge

#print axioms synSent_drop_step_rel_of_tcb

/-- Actual selected-row effects feed the existing SYN-SENT drop history. -/
theorem take_general_synSent_drop_step_rel {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The decision `x`: dropped, with the fields of an unprocessed segment before the peer's SYN.
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hnow : row.now.val = max now.val s.clock.val)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (hnrst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((sg.flags &&& arrive.SYN) != 0#u8) = false)
    (hnack : ((sg.flags &&& arrive.ACK) != 0#u8) = false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    ∃ s', Tcp.take_general mem s net bytes sy ce now = ok (.Row at_, s') ∧
    TcpTopRel mem laws config key s'  (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm ev
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hbounds := (hRows.slot_wf at_ row hslot).connected hft
  have hissa := hbounds.iss_le_una
  have hun := hbounds.una_le_next
  have hnm := hbounds.next_le_max
  have hmax := hbounds.max_lt_limit
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have huna : row.send.una.val < 2 ^ 62 := by rw [hlim] at hmax; omega
  obtain ⟨rows_final, htake, hcount, hrow, hother⟩ :=
    take_general_synSent_no_controls mem laws s net bytes sy ce now hdec hseg hign hfind hslot
      hst hsent hnow hwake htw huna hnrst hnsyn hnack
  have hrep : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hr : s.reports_owed with
    | false => rw [hrel.host_queue.reports_owed_sound hr at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have hadv : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases ha : s.advice_owed with
    | false => rw [hrel.host_queue.advice_owed_sound ha at_ row hslot]; rfl
    | true => exact Bool.or_true _
  rw [hrep, hadv] at htake
  let s' : Tcp M Bf Rn Rw Ow Ls := { s with clock := row.now, rows := rows_final }
  refine ⟨s', htake, ?_⟩
  exact synSent_drop_step_rel (n' := row.now)
    hrel hR hRows hNB hDue hslot hst hsent hcs_nm hmatch0
    hdrop hrec hecho hts hverd hinv hqd hrtt hactok hce hiw
    hxt hb hfits hretRoute hdispatch hchallenge hnow
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hother hrow (le_refl _) (le_refl _)

#print axioms take_general_synSent_drop_step_rel

/-- A CE-marked transport arrival uses the actual general selected-row path. -/
theorem arrive_transport_synSent_no_controls_ce {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    -- The decision `x`: dropped, with the fields of an unprocessed segment before the peer's SYN.
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    -- The arrival on the host.
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hnow : row.now.val = max now.val s.clock.val)
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (hnrst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((sg.flags &&& arrive.SYN) != 0#u8) = false)
    (hnack : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (hb_transport : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce_wire : ce_of net dg = ok true) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨s', htake, hrel', hat, htime⟩ := take_general_synSent_drop_step_rel
    hrel hR hRows hNB hDue hslot hst hsent hcs_nm hmatch0
    hdrop hrec hecho hts hverd hinv hqd hrtt hactok hce hiw
    hxt hb hfits hretRoute hdispatch hchallenge net bytes sy true hdec hseg hign hfind
    hnow hwake htw hnrst hnsyn hnack
  obtain ⟨src0, dst0, net0, bytes0, sy0, ce0, segIn,
    haddr0, hnet0, hbytes0, hsy0, hce0, -, -, -, -, -, below, _, htake_arr⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [haddr] at haddr0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj haddr0)
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hnet0)
  rw [hbytes] at hbytes0
  obtain rfl := TcpLayerArrive.ok_inj hbytes0
  rw [hsy] at hsy0
  obtain rfl := TcpLayerArrive.ok_inj hsy0
  rw [hce_wire] at hce0
  obtain rfl := TcpLayerArrive.ok_inj hce0
  have ht : (if true then Tcp.take_with_ce mem s net bytes sy true now
      else Tcp.take mem s net bytes sy now) = ok (.Row at_, s') := by
    simpa only [Tcp.take_with_ce, ↓reduceIte] using htake
  have belowRx := below.symm.trans (by simpa only [hb_transport] using hb)
  have input := congrArg (fun event : CallsBelow Msg => match event with
    | .host (.segment _ _ item) => some item
    | _ => none) belowRx
  have unicast : segIn.facts.broadcastDestination = false := by
    rw [Option.some.inj input]
    exact (Bool.or_eq_false_iff.mp (show Lookup.discardsIngress x.arrival = false from hdispatch.1)).1
  have harr := htake_arr s s' now (.Row at_) unicast ht
  rw [← hb_transport] at harr
  let ev : CallsEv Msg := .host (.conn (slotRecordId at_ row)
    ⟨some inc.pair, none, .entry (.received x m)⟩)
  refine ⟨.Done, s', harr, trivial, Or.inl ⟨[ev], ?_, hat, htime, ?_, ?_⟩⟩
  · simpa only [answer, List.append_nil] using hrel'
  · intro he
    cases he
  · intro value he
    cases he

#print axioms arrive_transport_synSent_no_controls_ce

end TcpLayerTopHandshakeSynSentDropStep
