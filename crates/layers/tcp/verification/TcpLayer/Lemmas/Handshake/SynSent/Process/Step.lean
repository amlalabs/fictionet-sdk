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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ResetFor
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Lemmas.Cookie.NoKeyTactic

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
open Machines (callTime)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentProcessStep

open TcpLayerTopHandshakeSynSentTake (arrive_row_with_synSent_spec row_would_owe_reset_synSent_spec)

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
  have hnoAck0 : (seg.flags &&& arrive.ACK) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noAck
  have hnoRst0 : (seg.flags &&& arrive.RST) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noRst
  have hzero' : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      seg.stamps.isSome = ok 0#u64 := by rwa [Library.option_is_some] at zero
  simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok] using
    TcpEffect.arrive_syn_sent_zero_mss_eq bR bM eR eM (.no_ack hnoAck0) hnoRst0
      (bne_iff_ne.mp synSet) hzero'

/-- A `<SYN,ACK>` with an acceptable ACK, no unsent timestamp echo, and no RST
that leaves no send room: the row is reset (`arrive.Conn.reset`), and the reply
is `reset_for` of the segment. -/
theorem arrive_syn_sent_zeroMss_synAck_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent c seg.stamps = false)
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
  have hbounds : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at good
    exact ⟨Nat.lt_of_not_le good.1, Nat.le_of_not_lt good.2⟩
  have huna : decide (c.incarnation.send.una < ack) = true := (Bool.and_eq_true _ _).mp accepts |>.1
  have hstatus : TcpEffect.SynSentAckStatus c seg.flags seg.ack seg.stamps true := by
    rw [← huna]
    exact .ack (bne_iff_ne.mp ackSet) lifted hbounds.1 hbounds.2 echoOk
  have hnoRst0 : (seg.flags &&& arrive.RST) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noRst
  have hzero' : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      seg.stamps.isSome = ok 0#u64 := by rwa [Library.option_is_some] at zero
  simpa only [↓reduceIte] using
    TcpEffect.arrive_syn_sent_zero_mss_eq bR bM eR eM hstatus hnoRst0
      (bne_iff_ne.mp synSet) hzero'

/-- `reset_for` of a segment with ACK and no RST: `<SEQ=SEG.ACK><CTL=RST>`. -/
theorem reset_for_ack_spec (seg : arrive.Seg)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    arrive.reset_for seg = ok (.Reset seg.ack) :=
  TcpEffect.reset_for_ack
    (by by_contra hne; exact Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans noRst))
    (bne_iff_ne.mp ackSet)

/-- `reset_for` of a segment with neither ACK nor RST is a `ResetAck`
(`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`). -/
theorem reset_for_noAck_exists (sg : arrive.Seg)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (textBound : sg.text.val < 4294967296) :
    ∃ reply, arrive.reset_for sg = ok (.ResetAck reply) := by
  have hnr : (sg.flags &&& arrive.RST) = 0#u8 := by
    by_contra hne; exact Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans noRst)
  have hna : (sg.flags &&& arrive.ACK) = 0#u8 := by
    by_contra hne; exact Bool.noConfusion ((bne_iff_ne.mpr hne).symm.trans noAck)
  obtain ⟨L, hL, hLv⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec sg textBound)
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
  obtain ⟨i3, hi3, _⟩ := TcpLayerDispatch.seq_wire_spec i2
  exact ⟨i3, (TcpEffect.reset_for_effect sg (.ResetAck i3)).mpr (.no_ack hnr hna hL hi2 hi3)⟩

/-! ## The host's quiet front for a SYN-SENT row -/

variable {M Bf Rn Rw Ow : Type}

/-- A SYN with no RST and an acceptable ACK (when it has one) owes no reset
from `row_would_owe_reset` on a SYN-SENT row. -/
private theorem no_reset_of_process
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (i : Usize)
    (row : conn.Conn Bf Rn) (sg : arrive.Seg)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (hst : row.state = .SynSent) (huna : row.send.una.val < 2 ^ 62)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (acceptable : ((sg.flags &&& arrive.ACK) != 0#u8) = true →
      ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
        (((ack <= row.send.iss) || (ack > row.send.max)) ||
          TcpEffect.echoesUnsent row sg.stamps) = false) :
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
  rw [TcpLayerTier1.reached_eq_le_lt]
  apply congrArg ok
  apply Bool.eq_false_iff.mpr
  intro due
  exact hwake (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using due)

/-! ## The host's `take_general` -/

/-- A SYN the SYN-SENT row processes: the host's `take_general` writes the
row `arrive_syn_sent` returns, its wait for the window started, with no reply. -/
theorem take_general_synSent_process
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row after : conn.Conn Bf Rn} {clock effective : U64}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := clock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row) (hst : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (acceptable : ((sg.flags &&& arrive.ACK) != 0#u8) = true →
      ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
        (((ack <= row.send.iss) || (ack > row.send.max)) ||
          TcpEffect.echoesUnsent { row with now := clock } sg.stamps) = false)
    (mss : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok effective)
    (positive : effective ≠ 0#u64)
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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i =
        ok (some (TcpEffect.waitedRow after)) ∧
      ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  have rowWith := arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key (micros := s.micros) decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce (TcpEffect.rowSynOffer row sg) clock rfl (reached_false hwake) hst sent
  rw [show stepped.agreed.receive_shift = row.agreed.receive_shift from rfl, arrival, TcpEffect.thenWaits_ok] at rowWith
  have effectiveMss : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst stepped decoded.options.mss sg.stamps.isSome =
      ok effective := mss
  exact TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_none
    mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw
    (fun ticked read => no_reset_of_process mem ticked i stepped sg read hst huna noRst acceptable)
    (by
      intro ticked read _
      rw [TcpLayerTier1.syn_sent_syn_would_owe_reset_spec mem ticked i stepped sg _ read hst
        effective effectiveMss]
      simp [positive])
    rowWith

#print axioms take_general_synSent_process

/-- The reset ring after one queued reset: what `owe_with_ts_spec` gives. -/
def QueuedReset {mem : memory.Memory M Bf Rn Rw Ow}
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
theorem take_general_synSent_zeroMss_bare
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
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss) (textBound : sg.text.val < 4294967296)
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
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (stampsOff : row.agreed.stamps = .Off) :
    ∃ after rowsFinal ends present ecr tos item reply,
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
      QueuedReset laws s after item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock, owes := true }
        0#u64 0#u64 arrive.RST = ok tos ∧
      arrive.reset_for sg = ok (.ResetAck reply) ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = row.hop_limit ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧ item.syn_mss = 0#u16 ∧
      item.seq = 0#u32 ∧ item.ack = reply ∧ item.flags = (arrive.RST ||| arrive.ACK) := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  let replyRow : conn.Conn Bf Rn := { stepped with owes := true }
  obtain ⟨reply, replyRun⟩ := reset_for_noAck_exists sg noAck noRst textBound
  have rowWith := arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key (micros := s.micros) decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce (TcpEffect.rowSynOffer row sg) clock rfl (reached_false hwake) hst sent
  rw [arrive_syn_sent_zeroMss_bare_spec _ _ _ _ stepped decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes
    stepped.agreed.receive_shift noAck noRst synSet zero, replyRun, bind_ok,
    TcpEffect.thenWaits_ok, waitedRow_syn (row := { stepped with owes := true }) sameUna] at rowWith
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_front (wouldReset := false)
      mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw
      (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read hst huna noRst
          (fun ackSet => absurd ackSet (by rw [noAck]; exact Bool.false_ne_true)))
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
  have nonempty : arrive.Reply.ResetAck reply ≠ .None := by intro eq; cases eq
  obtain ⟨after, owe, _, _, _, _, _, _, _, _, _, _, cap, _, added⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws s3 capPos capBound startBound room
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
  -- A SYN-SENT row has no Timestamps in use, so its reset carries TSval 0.
  have resetZero : TcpLayerTopCloseSpec.resetTimestampValue replyRow = 0#u32 := by
    have state : replyRow.incarnation.state = .SynSent := hst
    have stamps : replyRow.incarnation.agreed.stamps = .Off := stampsOff
    unfold TcpLayerTopCloseSpec.resetTimestampValue TcpLayerTopCloseSpec.negotiatedResetTimestampValue
    rw [state, stamps]
  have took := (take.2 notFull
    (.ResetAck reply) replyRow tos row.hop_limit rowWith marks).2 after nonempty (by
      rw [resetZero]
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
theorem take_general_synSent_zeroMss_synAck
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
    (hnow : clock.val = max (callTime now) s.clock.val) (oldClock : row.now.val ≤ clock.val)
    (hwake : ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (clock = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (huna : row.send.una.val < 2 ^ 62) (sameUna : row.send.una = row.send.iss)
    (ackSet : ((sg.flags &&& arrive.ACK) != 0#u8) = true)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (acceptable : ∀ ack, seq.lift_seq row.send.una sg.ack = ok ack →
      (((ack <= row.send.iss) || (ack > row.send.max)) ||
        TcpEffect.echoesUnsent { row with now := clock } sg.stamps) = false)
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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsFinal =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal i = ok (some closed) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      QueuedReset laws s after item ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr ∧
      TcpLayerTopHandshakeSynRecvTake.ResetMarks
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        closed tos hop ∧
      item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = hop ∧
      item.ts_present = present ∧ item.ts_val = 0#u32 ∧ item.ts_ecr = ecr ∧ item.syn_mss = 0#u16 ∧
      item.seq = sg.ack ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST := by
  let stepped : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec stepped.send.una sg.ack huna)
  have inRangeBoth := acceptable ack lifted
  have inRange : ((ack <= row.send.iss) || (ack > row.send.max)) = false :=
    (Bool.or_eq_false_iff.mp inRangeBoth).1
  have echoOk : TcpEffect.echoesUnsent stepped sg.stamps = false :=
    (Bool.or_eq_false_iff.mp inRangeBoth).2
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
  obtain ⟨closed, resetRun, reported, closedState, idle⟩ : ∃ closed,
      arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { stepped with owes := true } = ok closed ∧
      closed.reports.pending = true ∧ closed.incarnation.state = .Closed ∧
      TcpEffect.waitedRow closed = closed := by
    obtain ⟨_, native, _, _⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { stepped with owes := true } notSynReceived rfl
    exact ⟨_, native, rfl, rfl, TcpEffect.waitedRow_idle rfl (TcpEffect.finUnsent_none _ rfl)⟩
  have rowWith := arrive_row_with_synSent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    stepped s.key (micros := s.micros) decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    ce (TcpEffect.rowSynOffer row sg) clock rfl (reached_false hwake) hst sent
  rw [arrive_syn_sent_zeroMss_synAck_spec _ _ _ _ stepped decoded.options.mss
    decoded.options.window_scale decoded.options.sack_permitted sg bytes
    stepped.agreed.receive_shift ack ackSet lifted inRange echoOk accepts noRst synSet zero,
    resetRun, bind_ok, reset_for_ack_spec sg ackSet noRst, bind_ok, TcpEffect.thenWaits_ok, idle] at rowWith
  obtain ⟨rowsTick, back, ends, present, ecr, take, rowMut, count, other, endRead, stamp⟩ :=
    TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_quiet_front (wouldReset := false)
      mem laws s net bytes sy ce now hdec hseg hign hfind hslot hst sent hnow oldClock hwake htw
      (fun ticked read _ =>
        no_reset_of_process mem ticked i stepped sg read hst huna noRst (fun _ => acceptable))
      (fun _ _ full => False.elim
        (Nat.ne_of_lt room (by simpa only [Slice.len_val] using congrArg UScalar.val full)))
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
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec_full laws s3 capPos capBound startBound room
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
  -- The reset row is CLOSED, so its reset carries TSval 0.
  have resetZero : TcpLayerTopCloseSpec.resetTimestampValue closed = 0#u32 := by
    unfold TcpLayerTopCloseSpec.resetTimestampValue
    rw [closedState]
  have took := (take.2 notFull
    (.Reset sg.ack) closed tos hop rowWith marks).2 after nonempty (by
      rw [resetZero]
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
