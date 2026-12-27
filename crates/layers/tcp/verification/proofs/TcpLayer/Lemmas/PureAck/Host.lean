import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Lemmas.PureAck.Steps
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Lemmas.Flow.OneConnection
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Lemmas.SegmentRead.Words
import TcpLayer.Lemmas.SegmentRead.Scan
import TcpSegmentRfc.Constants

/-! # The host answers a predicted pure ACK with the row the steps give -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerFlow (OneConnection)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataTakePredictedDecode (shr_val)
open TcpLayerTopHandshakeDiscardedHelpers
open TcpLayerSegmentRead

set_option autoImplicit false

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The predicted path's sum over the header words folds to zero. -/
private theorem sum_passes {b : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network}
    {sp dp window : U16} {bytes : Slice U8} {seqWire ackWire w0 w3 w4 i1 i3 i4 : U32}
    (ends : TcpLayerTopHandshakeSpecs.MatchesPeerConn b net sp dp) (size : bytes.length = 20)
    (words : HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4)
    (long : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (good : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true) :
    ∃ pc total sum, fictionet_proto_tcp.segment.pseudo_const b.incarnation.ends.network = ok pc ∧
      total.val = pc.val + b.incarnation.ends.local_port.val + b.incarnation.ends.remote_port.val +
        bytes.length + seqWire.val + ackWire.val + w3.val + w4.val + (0#u64 : U64).val ∧
      fictionet_codec.checksum.Internet.of_total total = ok sum ∧
      fictionet_codec.checksum.Internet.value sum = ok 0#u16 := by
  obtain ⟨-, localPort, remotePort, network⟩ := ends
  obtain ⟨flip, -, pc, pseudo, bound⟩ := pseudo_const_flip_net net b.incarnation.ends.network network
  obtain ⟨_, base, -, -, baseVal⟩ := ends_sum_spec pc dp sp bound
  obtain ⟨w0', h0, v0, -⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨w1', h1, -, m1⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨w2', h2, -, m2⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3', h3, -, m3⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  obtain ⟨w4', h4, -, m4⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
  obtain rfl := Library.ok_inj (h0.symm.trans words.w0_ok)
  obtain rfl := Library.ok_inj (h1.symm.trans words.seq_ok)
  obtain rfl := Library.ok_inj (h2.symm.trans words.ack_ok)
  obtain rfl := Library.ok_inj (h3.symm.trans words.w3_ok)
  obtain rfl := Library.ok_inj (h4.symm.trans words.w4_ok)
  have shifted : i1.val = w0'.val >>> (16#i32 : I32).toNat := by
    obtain ⟨q, run, value, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w0' 16#i32 (by decide) (by decide))
    rw [← Library.ok_inj (run.symm.trans words.i1_ok)]
    exact value
  obtain ⟨i20, i22, i24, i26, i28, total, sum, a20, a22, a24, a26, a28, aTotal, sumRun, holds⟩ :=
    predicted_hdr_total_spec net bytes pc base w0' i1 w1' w2' w3' w4' 0#u64 20#usize (by omega) (by omega)
      pseudo bound (by rw [words.source, words.destination]; exact baseVal) v0 shifted m1 m2 m3 m4
      (by decide) (by simp [Wire.words16]) (by rw [size]; decide) (Or.inl rfl)
  have whole : bytes.val.take (20#usize : Usize).val = bytes.val :=
    List.take_of_length_le (by change bytes.length ≤ 20; omega)
  rw [whole] at holds
  obtain ⟨v, value, -⟩ := ok_of_spec (CodecMeaning.value_spec sum)
  obtain rfl := (holds_value_iff_checksumOk net bytes (by omega) long sum v holds value).mpr good
  refine ⟨pc, total, sum, flip.trans pseudo, ?_, sumRun, value⟩
  rw [TcpLayerArrive.add_ok _ _ _ aTotal, TcpLayerArrive.add_ok _ _ _ a28, TcpLayerArrive.add_ok _ _ _ a26,
    TcpLayerArrive.add_ok _ _ _ a24, TcpLayerArrive.add_ok _ _ _ a22, TcpLayerArrive.add_ok _ _ _ a20,
    baseVal, TcpLayerArrive.cast_usize_u64, Slice.len_val]
  simp only [core.convert.num.FromU64U32.from_val_eq]
  rw [show b.incarnation.ends.local_port = dp from localPort,
    show b.incarnation.ends.remote_port = sp from remotePort]

/-- Outside ESTABLISHED, `take_predicted` puts the row back as it was and hands the segment on. -/
private theorem take_predicted_hands_on {t : Tcp M Bf Rn Rw Ow} {i : Usize} {b : conn.Conn Bf Rn}
    {put : Option (conn.Conn Bf Rn) → Rw} {bytes : Slice U8} {seqWire ackWire w3 w4 rx : U32}
    {offset len : Usize} {flags : U8} {window : U16} {clock : U64}
    (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t.rows i = ok (some b, put))
    (state : TcpEffect.PredictedAckState b.incarnation.state) (idle : b.incarnation.idle = .Off)
    (at_ : seq.wire b.incarnation.recv.next = ok rx)
    (awake : seq.reached b.incarnation.timers.wake clock = ok false) :
    Tcp.take_predicted mem t i bytes seqWire ackWire w3 w4 offset len flags window clock =
      Tcp.take_predicted_state_ack mem { t with rows := put (some b) } i bytes clock := by
  rw [TcpEffect.Tcp.take_predicted_eq, row, bind_ok]
  rcases state with s | s | s | s | s <;> rcases f : b.incarnation.send.fin with _ | _ | x <;>
    simp only [uncurry_apply_pair, s, f, idle, at_, awake, bind_ok, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] <;>
    rw [← s, ← idle, ← f]

/-- The state-ACK path takes the segment and writes back the row the steps give. -/
private theorem state_ack_takes {t : Tcp M Bf Rn Rw Ow} {i : Usize} {b a : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp window : U16}
    {bytes : Slice U8} {ack clock : U64} {seqWire ackWire w0 w3 w4 i1 i3 i4 : U32}
    (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t.rows i = ok (some b, back))
    (segment : PureAck b net sp dp bytes window ack) (ready : ReadyForAck b clock)
    (size : bytes.length = 20) (at_ : seq.wire b.recv.next = ok seqWire)
    (awake : seq.reached b.incarnation.timers.wake clock = ok false)
    (words : HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4)
    (lift : seq.lift_seq b.send.una ackWire = ok ack)
    (long : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (good : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true)
    (steps : Steps mem b seqWire window ack clock a) :
    Tcp.take_predicted_state_ack mem t i bytes clock =
      ok (some (.Row i), TcpEffect.predictedHost t back a) := by
  have lenEq : Slice.len bytes = 20#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have notShort : ¬ Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN := by
    rw [lenEq]; rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]; decide
  have twenty : (5#usize : Usize) * 4#usize = ok 20#usize := five_words
  have header : TcpEffect.PredictedHeader bytes seqWire ackWire w3 w4 5#usize
      (UScalar.cast .U8 (i4 &&& 255#u32)) window 20#usize :=
    ⟨words.seq_ok, words.ack_ok, words.w3_ok, ⟨i3, words.i3_ok, words.offset.symm⟩, ⟨i4, words.i4_ok, rfl⟩,
      words.window_eq.symm, words.w4_ok, twenty⟩
  have tests : TcpEffect.PredictedTests b bytes seqWire 5#usize (UScalar.cast .U8 (i4 &&& 255#u32)) window
      20#usize seqWire false :=
    ⟨ready.state, Or.inl rfl, lenEq, words.flags, rfl, ready.early, ready.idle, ready.keepAlive, ready.window,
      segment.opened, rfl, ready.notFar⟩
  have options : TcpEffect.PredictedOptions mem b bytes 5#usize (UScalar.cast .U8 (i4 &&& 255#u32))
      b.incarnation.agreed true 0#u64 none := by
    have bare := TcpEffect.PredictedOptions.bare (mem := mem) (row := b) (bytes := bytes)
      (dataOffset := 5#usize) (flags := UScalar.cast .U8 (i4 &&& 255#u32)) (by decide)
    rw [show b.incarnation.agreed.stamps = .Off from ready.stamps] at bare
    exact bare
  obtain ⟨pc, total, sum, pseudo, totalVal, sumRun, value⟩ := sum_passes segment.ends size words long good
  rw [TcpEffect.Tcp.take_predicted_state_ack_effect]
  cases steps with
  | go opened shifted advanced windowed after counted =>
    have run := TcpEffect.TakePredictedStateAckRun.taken_go (mem := mem) (self := t) (at_ := i) notShort header
      row at_ awake tests options lift segment.new pseudo totalVal sumRun value opened shifted advanced windowed
      after (by rw [TcpLayerTopDataGeneralPredictedSpec.tsAfter_none]; exact counted)
    rw [TcpLayerTopDataGeneralPredictedSpec.tsAfter_none] at run
    exact run
  | other opened shifted advanced windowed after stops =>
    exact .taken_other notShort header row at_ awake tests options lift segment.new pseudo totalVal sumRun value
      opened shifted advanced windowed after stops

/-- A row put back as it was and then written reads as the row written at once. -/
private theorem put_back_then_write (laws : TcpStorageLaws mem) {table : Rw} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw}
    (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut table i = ok (some b, put)) :
    ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (put (some b)) i =
        ok (some b, back) ∧
      ∀ a, Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        (back (some a)) (put (some a)) := by
  obtain ⟨sameCount, sameRows⟩ := laws.rows.2.1 table i b put row b
  obtain ⟨o, back, read, borrow⟩ := laws.rows.1 (put (some b)) i
  rw [sameRows i, ite_eq_left rfl] at read
  obtain rfl := Library.ok_inj read
  refine ⟨back, borrow, fun a => ?_⟩
  obtain ⟨count2, rows2⟩ := laws.rows.2.1 (put (some b)) i b back borrow a
  obtain ⟨count1, rows1⟩ := laws.rows.2.1 table i b put row a
  refine ⟨count2.trans (sameCount.trans count1.symm), fun j => ?_⟩
  rw [rows2, rows1, sameRows]
  split <;> rfl

theorem host_takes_steps (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b a : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {bytes : Slice U8} {window : U16}
    {ack now : U64} {mtu : U32} {syns : Syns} {seqWire : U32}
    (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut h.rows i = ok (some b, put))
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count h.rows = ok n)
    (one : ∀ sp dp, OneConnection mem h.rows net sp dp)
    (segment : PureAck b net sp dp bytes window ack)
    (ready : ReadyForAck b (TcpLayerStepClock.effNow h now))
    (noCookie : h.cookie_sent_at = none) (size : bytes.length = 20)
    (at_ : seq.wire b.recv.next = ok seqWire)
    (steps : Steps mem b seqWire window ack (TcpLayerStepClock.effNow h now) a) :
    ∃ rows flows, Tcp.take_with_mtu mem h net bytes syns false now mtu =
        ok (.Row i, { h with clock := TcpLayerStepClock.effNow h now, rows := rows, flows := flows,
                             reports_owed := h.reports_owed || a.reports.pending }) ∧
      Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows (put (some a)) := by
  obtain ⟨seg, psh, ackWire, seqWire', dec, src, dst, flg, -, data, win, sq, sqWire, ak, lifted⟩ :=
    segment.segment
  obtain rfl := Library.ok_inj (at_.symm.trans sqWire)
  obtain ⟨w0, w3, w4, i1, i3, i4, words, long, good, -⟩ :=
    data_words (text := []) dec src dst flg (by rw [data]; rfl) win sq ak (by simpa using size)
  obtain ⟨f, octet, noSyn⟩ := words.noSyn
  obtain ⟨back, again, agree⟩ := put_back_then_write laws row
  have lenEq : Slice.len bytes = 20#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have awake : seq.reached b.incarnation.timers.wake (TcpLayerStepClock.effNow h now) = ok false :=
    TcpLayerTier1.reached_false (fun due => Nat.not_le_of_lt ready.timers due.1)
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie mem h net bytes syns false now mtu
      (by rw [lenEq]; rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]; decide) octet noSyn noCookie,
    TcpLayerTakeWithCe.take_with_ce_eq, ite_eq_right Bool.false_ne_true,
    TcpLayerFlow.take_by_find_for laws.rows counted net one bytes syns now,
    TcpLayerFlow.takeWith_of_clock _ (TcpLayerStepClock.step_clock_eq mem h now)]
  have hostEq : TcpLayerStepClock.stepped h now = { h with clock := TcpLayerStepClock.effNow h now } := by
    unfold TcpLayerStepClock.stepped TcpLayerStepClock.effNow
    split <;> rfl
  rw [hostEq]
  have found := scan_finds laws (t := { h with clock := TcpLayerStepClock.effNow h now }) row counted
    (one sp dp) segment.ends
  have handed := take_predicted_hands_on (mem := mem) (bytes := bytes) (seqWire := seqWire) (ackWire := ackWire)
    (w3 := w3) (w4 := w4) (offset := 5#usize) (len := 20#usize)
    (flags := UScalar.cast .U8 (i4 &&& 255#u32)) (window := window)
    (t := { h with clock := TcpLayerStepClock.effNow h now }) row ready.state ready.idle at_ awake
  have taken := state_ack_takes (mem := mem)
    (t := { h with clock := TcpLayerStepClock.effNow h now, rows := put (some b) }) again segment ready size
    at_ awake words lifted long good steps
  obtain ⟨n, counted⟩ := counted
  obtain ⟨last, after⟩ := TcpLayerFlow.afterPredicted_ok laws.rows
    (self1 := { h with clock := TcpLayerStepClock.effNow h now }) counted
    (TcpEffect.predictedHost
      { h with clock := TcpLayerStepClock.effNow h now, rows := put (some b) } back a) net sp dp i (.Row i)
  refine ⟨back (some a), last.flows, ?_, agree a⟩
  have twenty : (5#usize : Usize) * 4#usize = ok 20#usize := five_words
  unfold TcpLayerFlow.takeAfterClock
  simp only [lenEq, ge_iff_le, le_refl, ↓reduceIte, words.w0_ok, words.seq_ok, words.ack_ok, words.w3_ok,
    words.w4_ok, words.i1_ok, words.i3_ok, words.i4_ok, words.source, words.destination, words.offset,
    words.flags, words.window_eq, lift, bind_ok, twenty, decide_true, Bool.true_or, Bool.and_self]
  unfold TcpLayerFlow.scanPredicted
  simp only [found, handed, taken, after, bind_ok, uncurry_apply_pair]
  rw [TcpLayerFlow.afterPredicted_flows after]
  unfold TcpEffect.predictedHost
  cases a.reports.pending <;> simp

#print axioms host_takes_steps

end TcpLayerPureAck
