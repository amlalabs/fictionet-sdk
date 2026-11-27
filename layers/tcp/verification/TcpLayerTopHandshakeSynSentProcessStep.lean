import TcpLayerTopHandshakeSynSentDropStep

/-! # SYN-SENT arrivals carrying a SYN to process: the native host steps

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a SYN without RST, whose
ACK (if any) is acceptable, is processed, unless it leaves an effective send
MSS of zero (section 3.7.1), when it is answered with a reset
(`arrive.Conn.arrive_syn_sent`, the `send_mss_for` test). For a quiet
SYN-SENT row whose SYN was sent:

* `arrive_syn_sent_zeroMss_bare_spec`: a `<SYN>` without ACK and with no send
  room keeps the row (it only owes a pull) and answers `reset_for`
  (`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`);
* `arrive_syn_sent_zeroMss_synAck_spec`: a `<SYN,ACK>` with an acceptable ACK
  and no send room resets the row and answers `<SEQ=SEG.ACK><CTL=RST>`;
* `take_general_synSent_process`: the host's `take_general` for a SYN the row
  processes, given the row `arrive_syn_sent` returns with no reply;
* `take_general_synSent_zeroMss_bare` and `take_general_synSent_zeroMss_synAck`:
  the host's `take_general` for the two reset replies, with room in the reset
  ring: the reset is queued after the replies already owed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentProcessStep

open TcpLayerTopHandshakeSynSentTake (has_spec seatsIss arrive_row_with_synSent_spec
  row_would_owe_reset_synSent_spec)

/-! ## `arrive.Conn.arrive_syn_sent` with no send room -/

/-- A `<SYN>` without ACK or RST that leaves no send room: the row only owes
a pull, and the reply is `reset_for` of the segment. -/
theorem arrive_syn_sent_zeroMss_bare_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (zero : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok 0#u64) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      (do
        let r ← arrive.reset_for seg
        ok (r, { c with owes := true })) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [has_spec, bind_ok]
  simp only [noAck, Bool.false_eq_true, ↓reduceIte]
  rw [has_spec, bind_ok]
  simp only [noRst, Bool.false_eq_true, ↓reduceIte]
  rw [has_spec, bind_ok]
  simp only [synSet, ↓reduceIte]
  rw [zero, bind_ok]
  simp only [↓reduceIte]

/-- A `<SYN,ACK>` with an acceptable ACK and no RST that leaves no send room:
the row is reset (`arrive.Conn.reset`), and the reply is `reset_for` of the
segment. -/
theorem arrive_syn_sent_zeroMss_synAck_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (zero : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok 0#u64) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      (do
        let c' ← arrive.Conn.reset bR bM eR eM { c with owes := true }
        let r ← arrive.reset_for seg
        ok (r, c')) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [has_spec, bind_ok]
  simp only [ackSet, ↓reduceIte]
  rw [lifted, bind_ok]
  simp only [good, Bool.false_eq_true, ↓reduceIte]
  rw [has_spec, bind_ok]
  simp only [noRst, Bool.false_eq_true, ↓reduceIte]
  rw [has_spec, bind_ok]
  simp only [synSet, ↓reduceIte]
  rw [zero, bind_ok]
  simp only [accepts, ↓reduceIte]

/-- `reset_for` of a segment with ACK and no RST: `<SEQ=SEG.ACK><CTL=RST>`. -/
theorem reset_for_ack_spec (seg : arrive.Seg)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    arrive.reset_for seg = ok (.Reset seg.ack) := by
  unfold arrive.reset_for
  rw [has_spec, bind_ok]
  simp only [noRst, Bool.false_eq_true, ↓reduceIte]
  rw [has_spec, bind_ok]
  simp only [ackSet, ↓reduceIte]

/-- `reset_for` of a segment with neither ACK nor RST is a `ResetAck`
(`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`). -/
theorem reset_for_noAck_exists (sg : arrive.Seg)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (textBound : sg.text.val < 4294967296) :
    ∃ reply, arrive.reset_for sg = ok (.ResetAck reply) := by
  unfold arrive.reset_for
  rw [has_spec, bind_ok]
  simp only [noRst, Bool.false_eq_true, ↓reduceIte]
  rw [has_spec, bind_ok]
  simp only [noAck, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  obtain ⟨L, hL, hLv⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec sg textBound)
  rw [hL, bind_ok]
  have hcast : (UScalar.cast UScalarTy.U64 sg.seq).val = sg.seq.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simp at this; omega)
  have hadd_le : (UScalar.cast UScalarTy.U64 sg.seq).val + L.val ≤ UScalar.max .U64 := by
    rw [hcast, hLv]
    have hs := sg.seq.hBounds
    simp at hs
    have h1 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true then 1 else 0) ≤ 1 := by
      split <;> omega
    have h2 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true then 1 else 0) ≤ 1 := by
      split <;> omega
    simp only [UScalar.max, UScalarTy.numBits]
    omega
  obtain ⟨i2, hi2, _⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 sg.seq) (y := L) hadd_le)
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, _⟩ := TcpLayerDispatch.seq_wire_spec i2
  rw [hi3, bind_ok]
  exact ⟨i3, rfl⟩

/-! ## The host's quiet front for a SYN-SENT row -/

/-- The native quiet tick and second row lookup on a SYN-SENT row whose timers
are not due, with the reset-ring check `wouldReset`. -/
private theorem quiet_front {M Bf Rn Rw Ow : Type}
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
    (hnow : clock.val = max now.val s.clock.val)
    (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (resetWhenFull : ∀ ticked,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row ticked.rows i =
        ok (some { row with now := clock }) →
      ticked.owed_len = Slice.len ((owedLaw laws).view ticked.owed) →
      Tcp.row_would_owe_reset mem ticked i sg = ok wouldReset) :
    ∃ rowsTick back ends present ecr,
      let stepped : conn.Conn Bf Rn := { row with now := clock }
      let ticked : Tcp M Bf Rn Rw Ow := { s with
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
  obtain ⟨eff, hclock, heff, -, -⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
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
  · intro j other
    rw [eread, ite_eq_right other]

/-- A SYN with no RST and an acceptable ACK (when it has one) owes no reset
from `row_would_owe_reset` on a SYN-SENT row. -/
private theorem no_reset_of_process {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (i : Usize)
    (row : conn.Conn Bf Rn) (sg : arrive.Seg)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row))
    (hst : row.state = .SynSent) (huna : row.send.una.val < 2 ^ 62)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (acceptable : ((sg.flags &&& arrive.ACK) != 0#u8) = true →
      ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
        ((ack <= row.send.iss) || (ack > row.send.max)) = false) :
    Tcp.row_would_owe_reset mem s i sg = ok false := by
  obtain ⟨ack, lifted, native⟩ := row_would_owe_reset_synSent_spec mem s i row sg read hst huna
  rw [native]
  by_cases ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte, acceptable ackSet ack lifted]
  · simp only [noRst, ackSet, Bool.false_eq_true, ↓reduceIte]

/-- The wake test of a quiet row, as `arrive_row_with` runs it. -/
private theorem reached_false {Bf Rn : Type} {row : conn.Conn Bf Rn} {clock : U64}
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR)) :
    seq.reached row.timers.wake clock = ok false := by
  unfold seq.reached
  apply congrArg ok
  apply Bool.eq_false_iff.mpr
  intro due
  exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)

/-- A row whose SYN was sent seats no ISS. -/
private theorem seatsIss_false_of_sent {B E : Type} (row : conn.Conn B E) (sg : arrive.Seg)
    (sent : row.send.iss.val < row.send.max.val) :
    seatsIss row sg = false := by
  apply Bool.eq_false_iff.mpr
  intro seats
  obtain ⟨_, same, _⟩ := (TcpLayerTopHandshakeSynSentTake.seatsIss_iff row sg).mp seats
  have values := congrArg UScalar.val same
  change row.send.max.val = row.send.iss.val at values
  omega

/-! ## The host's `take_general` -/

/-- A SYN the SYN-SENT row processes: the host's `take_general` writes the
row `arrive_syn_sent` returns, with no reply. -/
theorem take_general_synSent_process {M Bf Rn Rw Ow : Type}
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
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max now.val s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (acceptable : ((sg.flags &&& arrive.ACK) != 0#u8) = true →
      ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
        ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (arrival : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes
      row.agreed.receive_shift = ok (.None, after)) :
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
  have rowWith := arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce clock rfl (reached_false hwake) hst
  rw [seatsIss_false_of_sent stepped sg sent] at rowWith
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at rowWith
  rw [show stepped.agreed.receive_shift = row.agreed.receive_shift from rfl, arrival] at rowWith
  exact TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_none
    mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst hnow oldClock hwake htw
    (fun ticked read => no_reset_of_process mem ticked i stepped sg read hst huna noRst acceptable)
    rowWith

#print axioms take_general_synSent_process

/-- The reset ring after one queued reset: what `owe_with_ts_spec` gives. -/
def QueuedReset {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s after : Tcp M Bf Rn Rw Ow) (item : Owed) : Prop :=
  ((owedLaw laws).view after.owed).length = ((owedLaw laws).view s.owed).length ∧
  after.owed_len.val = s.owed_len.val + 1 ∧
  (∀ k, k < s.owed_len.val →
    ((owedLaw laws).view after.owed).val[(s.owed_start.val + k) %
      ((owedLaw laws).view s.owed).length]? =
    ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) %
      ((owedLaw laws).view s.owed).length]?) ∧
  ((owedLaw laws).view after.owed).val[(s.owed_start.val + s.owed_len.val) %
    ((owedLaw laws).view s.owed).length]? = some item

/-- A `<SYN>` without ACK or RST and no send room, with room in the reset
ring: the row keeps all but its clock and `owes`, and
`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` is queued with the row's TOS and
hop limit and the segment's timestamp echo. -/
theorem take_general_synSent_zeroMss_bare {M Bf Rn Rw Ow : Type}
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
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max now.val s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (textBound : sg.text.val < 4294967296)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64)
    (capPos : 0 < ((owedLaw laws).view s.owed).length)
    (capBound : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (startBound : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    ∃ after rowsFinal ends present ecr tos item reply,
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
      QueuedReset laws s after item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
        0#u64 0#u64 arrive.RST = ok tos ∧
      arrive.reset_for sg = ok (.ResetAck reply) ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = row.hop_limit ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧
      item.seq = 0#u32 ∧ item.ack = reply ∧ item.flags = (arrive.RST ||| arrive.ACK) := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  let replyRow : conn.Conn Bf Rn := { stepped with owes := true }
  obtain ⟨reply, replyRun⟩ := reset_for_noAck_exists sg noAck noRst textBound
  have rowWith := arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce clock rfl (reached_false hwake) hst
  rw [seatsIss_false_of_sent stepped sg sent] at rowWith
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at rowWith
  rw [arrive_syn_sent_zeroMss_bare_spec _ _ _ _ stepped decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes
    stepped.agreed.receive_shift noAck noRst synSet zero, replyRun, bind_ok] at rowWith
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    quiet_front (wouldReset := false) mem laws s net bytes sy ce now
      hdec hseg hign hfind hslot hst hnow oldClock hwake htw (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read hst huna noRst
          (fun ackSet => absurd ackSet (by rw [noAck]; exact Bool.false_ne_true)))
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
  have nonempty : arrive.Reply.ResetAck reply ≠ .None := by intro eq; cases eq
  obtain ⟨after, owe, _, _, _, _, _, _, _, _, _, _, cap, _, added⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3 capPos capBound startBound room
      ends (.ResetAck reply) tos row.hop_limit present 0#u32 ecr
  obtain ⟨len, older, item, itemRead, itemFields⟩ := added nonempty
  obtain ⟨framed, framedOwe, frame, _⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec
    mem laws s3 ends (.ResetAck reply) tos row.hop_limit present 0#u32 ecr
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
  have notFull : ¬ (s.owed_len = Slice.len ((owedLaw laws).view s.owed) ∧ false = true) := by
    rintro ⟨_, impossible⟩
    cases impossible
  have took := (take.2 notFull
    (.ResetAck reply) replyRow tos row.hop_limit rowWith marks).2 after nonempty (by
      simpa only [s3, replyRow, stepped, ← Bool.or_assoc, Bool.or_self] using owe)
  obtain ⟨finalCount, finalRows⟩ := laws.rows.2.1 rowsTick i stepped back rowMut replyRow
  refine ⟨after, back (some replyRow), ends, present, ecr, tos, item, reply, took, frame,
    finalCount.trans count, by rw [finalRows, ite_eq_left rfl], ?_, ⟨cap, len, older, itemRead⟩,
    endRead, stamp, tosRead, replyRun, itemFields⟩
  intro j ne
  rw [finalRows, ite_eq_right ne]
  exact other j ne

#print axioms take_general_synSent_zeroMss_bare

/-- A `<SYN,ACK>` with an acceptable ACK, no RST and no send room, with room
in the reset ring: the row is reset (`arrive.Conn.reset`, reported) and
`<SEQ=SEG.ACK><CTL=RST>` is queued with the reset row's marks and the
segment's timestamp echo. -/
theorem take_general_synSent_zeroMss_synAck {M Bf Rn Rw Ow : Type}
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
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max now.val s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (acceptable : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (zero : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64)
    (capPos : 0 < ((owedLaw laws).view s.owed).length)
    (capBound : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (startBound : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    ∃ after closed rowsFinal ends present ecr tos hop item,
      arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true } = ok closed ∧
      closed.reports.pending = true ∧
      Tcp.take_general mem s net bytes sy ce now = ok (.Row i, after) ∧
      after = { s with
        clock := clock
        rows := rowsFinal
        owed := after.owed
        owed_len := after.owed_len
        reports_owed := true
        advice_owed := row.retrans.negative_advice_owed || s.advice_owed } ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rowsFinal =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal i = ok (some closed) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      QueuedReset laws s after item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      TcpLayerTopHandshakeSynRecvTake.ResetMarks
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        closed tos hop ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = hop ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧
      item.seq = sg.ack ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec stepped.send.una sg.ack huna)
  have inRange := acceptable ack lifted
  have accepts : ((stepped.send.una < ack) && (ack <= stepped.send.max)) = true := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inRange
    change (¬ ack.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ack.val at inRange
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val
    rw [sameUna]
    omega
  have notSynReceived : ({ stepped with owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    change row.state ≠ .SynReceived
    rw [hst]
    intro impossible
    cases impossible
  obtain ⟨closed, resetRun, reported⟩ : ∃ closed,
      arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { stepped with owes := true } = ok closed ∧
      closed.reports.pending = true := by
    obtain ⟨_, native, _, _⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { stepped with owes := true } notSynReceived
    exact ⟨_, native, rfl⟩
  have rowWith := arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce clock rfl (reached_false hwake) hst
  rw [seatsIss_false_of_sent stepped sg sent] at rowWith
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at rowWith
  rw [arrive_syn_sent_zeroMss_synAck_spec _ _ _ _ stepped decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes
    stepped.agreed.receive_shift ack ackSet lifted inRange accepts noRst synSet zero,
    resetRun, bind_ok, reset_for_ack_spec sg ackSet noRst, bind_ok] at rowWith
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    quiet_front (wouldReset := false) mem laws s net bytes sy ce now
      hdec hseg hign hfind hslot hst hnow oldClock hwake htw (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read hst huna noRst (fun _ => acceptable))
  obtain ⟨tos, hop, marks⟩ : ∃ tos hop, TcpLayerTopHandshakeSynRecvTake.ResetMarks
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst closed tos hop := by
    by_cases inactive : closed.state = .Closed ∨ closed.state = .Listen
    · refine ⟨0#u8, none, fun _ => ⟨rfl, rfl⟩, fun live => ?_⟩
      rcases inactive with gone | listen
      · exact False.elim (live.1 gone)
      · exact False.elim (live.2 listen)
    · obtain ⟨tos, selectedTos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        closed 0#u64 0#u64 arrive.RST
      exact ⟨tos, closed.hop_limit, fun gone => False.elim (inactive gone),
        fun _ => ⟨selectedTos, rfl⟩⟩
  let s3 : Tcp M Bf Rn Rw Ow := { s with
    clock := clock
    rows := back (some closed)
    reports_owed := true
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have nonempty : arrive.Reply.Reset sg.ack ≠ .None := by intro eq; cases eq
  obtain ⟨after, owe, _, _, _, _, _, _, _, _, _, _, cap, _, added⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3 capPos capBound startBound room
      ends (.Reset sg.ack) tos hop present 0#u32 ecr
  obtain ⟨len, older, item, itemRead, itemFields⟩ := added nonempty
  obtain ⟨framed, framedOwe, frame, _⟩ := TcpLayerTopDataTake.tcp_owe_with_ts_spec
    mem laws s3 ends (.Reset sg.ack) tos hop present 0#u32 ecr
    capPos capBound (Nat.le_of_lt room) startBound
  have sameHost := TcpLayerArrive.ok_inj (framedOwe.symm.trans owe)
  subst framed
  have notFull : ¬ (s.owed_len = Slice.len ((owedLaw laws).view s.owed) ∧ false = true) := by
    rintro ⟨_, impossible⟩
    cases impossible
  have took := (take.2 notFull
    (.Reset sg.ack) closed tos hop rowWith marks).2 after nonempty (by
      simpa only [s3, reported, Bool.true_or] using owe)
  obtain ⟨finalCount, finalRows⟩ := laws.rows.2.1 rowsTick i stepped back rowMut closed
  refine ⟨after, closed, back (some closed), ends, present, ecr, tos, hop, item, resetRun, reported,
    took, frame, finalCount.trans count, by rw [finalRows, ite_eq_left rfl], ?_,
    ⟨cap, len, older, itemRead⟩, endRead, stamp, marks, itemFields⟩
  intro j ne
  rw [finalRows, ite_eq_right ne]
  exact other j ne

#print axioms take_general_synSent_zeroMss_synAck

end TcpLayerTopHandshakeSynSentProcessStep
