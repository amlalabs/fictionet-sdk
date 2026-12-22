import TcpLayer.Lemmas.DataArrives.Fast
import TcpLayer.Lemmas.DataArrives.GeneralHost
import TcpLayer.Lemmas.SegmentRead.Words
import TcpLayer.Lemmas.SegmentRead.Scan
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpSegmentRfc.Constants

/-! # The host takes a segment with text at RCV.NXT on an ESTABLISHED row

Header prediction takes it while RCV.NXT is below 2^61 (`host_takes_fast`); the general
path takes it otherwise (`host_takes_general`). SND.FIN is not set on an ESTABLISHED row
(`WellFormedRow.finState`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck TcpLayerTopDataRing TcpLayerSegmentRead
open TcpLayerFlow (OneConnection)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A well-formed ring holds as many octets as its length says. -/
theorem ringBytes_length {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) {r : ring.Ring B}
    (wf : RingWf lw r) : (ringBytes lw r).length = r.len.val := by
  obtain ⟨-, -, -, empty⟩ := wf
  unfold ringBytes ringSlice
  split
  · rename_i zero
    simp only [List.length_nil]
    exact ((empty zero).2).symm
  · simp

/-- Header prediction takes a segment with text at RCV.NXT on an ESTABLISHED row: the host
answers the row and writes back the row `DataTaken` describes. -/
theorem host_takes_fast (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {bytes : Slice U8} {window : U16} {now : U64} {mtu : U32} {syns : Syns}
    {seqWire ackWire w0 w3 w4 i1 i3 i4 : U32}
    (row : (rowOps).row_mut h.rows i = ok (some b, put))
    (counted : ∃ n, (rowOps).count h.rows = ok n)
    (one : ∀ sp dp, OneConnection mem h.rows net sp dp)
    (noCookie : h.cookie_sent_at = none)
    (ends : MatchesPeerConn b net sp dp) (tx : TxChecksumAndMtuOk b)
    (words : HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4)
    (long : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (good : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true)
    (at_ : seq.wire b.recv.next = ok seqWire) (acked : seq.wire b.send.una = ok ackWire)
    (state : b.state = .Established) (fin : b.send.fin = .None) (idle : b.idle = .Off)
    (keepAlive : b.last_keep_alive = seq.FAR) (early : b.early.len = 0#usize)
    (stamps : b.agreed.stamps = .Off) (sending : 0 < b.send.window.val) (opened : 0 < window.val)
    (wake : (TcpLayerStepClock.effNow h now).val < b.timers.wake.val)
    (unaMax : b.send.una.val ≤ b.send.max.val) (short : bytes.length ≤ b.tx_max_len.val)
    (shift : b.agreed.send_shift.val ≤ 14) (low : b.recv.next.val < 2 ^ 61)
    (recvRing : RingWf (bufLaw laws) b.recv_buffer) (longer : 20 < bytes.length)
    (fitsWindow : bytes.length - 20 ≤ b.recv.edge.val - b.recv.next.val)
    (fitsRoom : bytes.length - 20 ≤
      ((bufLaw laws).view b.recv_buffer.storage).length - b.recv_buffer.len.val) :
    ∃ a flows, Tcp.take_with_mtu mem h net bytes syns false now mtu =
        ok (.Row i, { h with clock := TcpLayerStepClock.effNow h now, rows := put (some a),
                             flows := flows }) ∧
      DataTaken laws b (bytes.val.drop 20) window (TcpLayerStepClock.effNow h now) a := by
  obtain ⟨f, octet, noSyn⟩ := words.noSyn
  obtain ⟨i20, i22, i24, i26, i28, total, sum, a20, a22, a24, a26, a28, aTotal, sumRun, zero⟩ :=
    data_sum ends tx (by omega) words long good
  have le20 : (20#usize : Usize) ≤ Slice.len bytes := by
    show 20 ≤ (Slice.len bytes).val
    rw [Slice.len_val]; omega
  have awake : seq.reached b.incarnation.timers.wake (TcpLayerStepClock.effNow h now) = ok false :=
    TcpLayerTier1.reached_false (fun due => Nat.not_le_of_lt wake due.1)
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie mem h net bytes syns false now mtu
      (by rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]; exact le20) octet noSyn noCookie,
    TcpLayerTakeWithCe.take_with_ce_eq, ite_eq_right Bool.false_ne_true,
    TcpLayerFlow.take_by_find_for laws.rows counted net one bytes syns now,
    TcpLayerFlow.takeWith_of_clock _ (TcpLayerStepClock.step_clock_eq mem h now)]
  have hostEq : TcpLayerStepClock.stepped h now = { h with clock := TcpLayerStepClock.effNow h now } := by
    unfold TcpLayerStepClock.stepped TcpLayerStepClock.effNow
    split <;> rfl
  rw [hostEq]
  have found := scan_finds laws (t := { h with clock := TcpLayerStepClock.effNow h now }) row counted
    (one sp dp) ends
  obtain ⟨a, taken, data⟩ := predicted_takes_data laws (t := { h with clock := TcpLayerStepClock.effNow h now })
    (flags := UScalar.cast .U8 (i4 &&& 255#u32)) row state fin idle keepAlive early stamps sending opened
    awake at_ acked unaMax short shift low recvRing longer fitsWindow fitsRoom a20 a22 a24 a26 a28 aTotal
    sumRun zero
  obtain ⟨n, counted⟩ := counted
  obtain ⟨last, after⟩ := TcpLayerFlow.afterPredicted_ok laws.rows
    (self1 := { h with clock := TcpLayerStepClock.effNow h now }) counted
    { h with clock := TcpLayerStepClock.effNow h now, rows := put (some a) } net sp dp i (.Row i)
  refine ⟨a, last.flows, ?_, data⟩
  have twenty : (5#usize : Usize) * 4#usize = ok 20#usize := five_words
  unfold TcpLayerFlow.takeAfterClock
  simp only [le20, ↓reduceIte, words.w0_ok, words.seq_ok, words.ack_ok, words.w3_ok,
    words.w4_ok, words.i1_ok, words.i3_ok, words.i4_ok, words.source, words.destination, words.offset,
    words.flags, words.window_eq, lift, bind_ok, twenty, decide_true, Bool.true_or, Bool.and_self]
  unfold TcpLayerFlow.scanPredicted
  simp only [found, taken, after, bind_ok, uncurry_apply_pair]
  rw [TcpLayerFlow.afterPredicted_flows after]

/-- TCP takes a segment with text at RCV.NXT on an ESTABLISHED row: the host answers the row,
and the row it writes back is `DataTaken`. -/
theorem host_takes_data (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {bytes : Slice U8} {window : U16} {text : List U8} {now : U64} {mtu : U32} {syns : Syns}
    (row : (rowOps).row h.rows i = ok (some b))
    (counted : ∃ n, (rowOps).count h.rows = ok n)
    (one : ∀ sp dp, OneConnection mem h.rows net sp dp)
    (noCookie : h.cookie_sent_at = none)
    (sound : WellFormedRow laws b) (recvRing : RingWf (bufLaw laws) b.recv_buffer)
    (edgeLimit : b.recv.edge.val < seq.LIMIT.val)
    (state : b.state = .Established) (stamps : b.agreed.stamps = .Off)
    (early : b.early.len = 0#usize) (idle : b.idle = .Off) (keepAlive : b.last_keep_alive = seq.FAR)
    (sending : 0 < b.send.window.val)
    (wake : (TcpLayerStepClock.effNow h now).val < b.timers.wake.val)
    (tx : TxChecksumAndMtuOk b)
    (size : bytes.length = 20 + text.length)
    (fits : text.length ≤ b.recv.edge.val - b.recv.next.val ∧
      text.length ≤ ((bufLaw laws).view b.recv_buffer.storage).length -
        (ringBytes (bufLaw laws) b.recv_buffer).length)
    (short : ∃ m, fictionet_proto_tcp.segment.max_segment_len net = ok m ∧ bytes.length ≤ m.val)
    (ends : MatchesPeerConn b net sp dp)
    (segment : ∃ (segment : TcpProtoSpec.Segment) (psh : Bool) (ackWire : U32) (seqWire : U32),
      TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok segment ∧
      segment.header.srcPort.toNat = sp.val ∧ segment.header.dstPort.toNat = dp.val ∧
      segment.header.flags = { cwr := false, ece := false, urg := false, ack := true, psh := psh,
                               rst := false, syn := false, fin := false } ∧
      segment.options = [] ∧ segment.data.map (fun x => x.toNat) = text.map (fun x => x.val) ∧
      segment.header.window.toNat = window.val ∧
      segment.header.seq.toNat = seqWire.val ∧ seq.wire b.recv.next = ok seqWire ∧
      segment.header.ack.toNat = ackWire.val ∧ seq.wire b.send.una = ok ackWire)
    (opened : 0 < window.val) (nonempty : 0 < text.length) :
    ∃ a h', Tcp.take_with_mtu mem h net bytes syns false now mtu = ok (.Row i, h') ∧
      h'.clock = TcpLayerStepClock.effNow h now ∧
      (rowOps).count h'.rows = (rowOps).count h.rows ∧ (rowOps).row h'.rows i = ok (some a) ∧
      (∀ j, j ≠ i → (rowOps).row h'.rows j = (rowOps).row h.rows j) ∧
      h'.cookie_sent_at = h.cookie_sent_at ∧ (h'.reports_owed = false → h.reports_owed = false) ∧
      DataTaken laws b text window (TcpLayerStepClock.effNow h now) a := by
  obtain ⟨o, put, read, borrow⟩ := laws.rows.1 h.rows i
  rw [row] at read
  obtain rfl := Library.ok_inj read
  obtain ⟨seg, psh, ackWire, seqWire, dec, src, dst, flg, -, data, win, sq, at_, ak, acked⟩ := segment
  obtain ⟨w0, w3, w4, i1, i3, i4, words, long, good, textEq⟩ :=
    data_words dec src dst flg data win sq ak size
  have shortTx : bytes.length ≤ b.tx_max_len.val := by
    obtain ⟨m, msl, le⟩ := short
    have flip := (TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net net
      b.incarnation.ends.network ends.2.2.2).2.1
    have e : m = b.tx_max_len := Library.ok_inj (msl.symm.trans (flip.symm.trans tx.2))
    rw [← e]; exact le
  have held := ringBytes_length (bufLaw laws) recvRing
  have fin : b.send.fin = .None := sound.finState state
  by_cases low : b.recv.next.val < 2 ^ 61
  · obtain ⟨a, flows, run, taken⟩ := host_takes_fast laws borrow counted one noCookie ends tx words long good
      at_ acked state fin idle keepAlive early stamps sending opened wake sound.unaMax shortTx sound.shift
      low recvRing (by omega) (by have := fits.1; omega) (by have := fits.2; rw [held] at this; omega)
    rw [← textEq] at taken
    obtain ⟨count, rows⟩ := laws.rows.2.1 h.rows i b put borrow a
    refine ⟨a, _, run, rfl, count, ?_, ?_, rfl, id, taken⟩
    · rw [rows i]; simp
    · intro j ne
      rw [rows j]; simp [ne]
  · obtain ⟨a, h', run, clock, count, rowI, others, cookie, reports, taken⟩ := host_takes_general laws borrow
      row counted one noCookie ends tx words dec long good at_ acked state fin idle keepAlive early stamps
      sending opened wake sound.unaMax shortTx sound.shift (by omega) recvRing edgeLimit (by omega)
      (by have := fits.1; omega) (by have := fits.2; rw [held] at this; omega)
    rw [← textEq] at taken
    exact ⟨a, h', run, clock, count, rowI, others, cookie, reports, taken⟩

end TcpLayerDataArrives
