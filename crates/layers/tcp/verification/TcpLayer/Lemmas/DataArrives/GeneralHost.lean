import TcpLayer.Lemmas.DataArrives.General
import TcpLayer.Lemmas.DataArrives.Declined
import TcpLayer.Lemmas.GeneralTake.OpenRow
import TcpLayer.Lemmas.GeneralTake.Decode
import TcpLayer.Lemmas.SegmentRead.Words
import TcpLayer.Lemmas.SegmentRead.Scan
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Lemmas.Data.Take.Predicted.Decode
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.SegOf
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpSegmentRfc.Constants

/-! # The host takes a segment with text through the general path

`host_takes_general`: on an ESTABLISHED row with RCV.NXT at 2^61 or past it, header
prediction declines the segment (`predicted_declines_high`), the general path decodes it,
steps the row's clock (`TcpLayerGeneralTake.take_general_open_row`), and `arrive_open`'s own
prediction takes the text (`general_row_takes_data`): the row written back is the row
`DataTaken` describes, as on the fast path. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck TcpLayerTopDataRing TcpLayerSegmentRead
open TcpLayerFlow (OneConnection)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem ack_only_nat : ∀ x < 256, x &&& 247 = 16 → x &&& 4 = 0 ∧ x &&& 2 = 0 := by
  decide +kernel

/-- Control bits with ACK alone, PSH aside: neither SYN nor RST is set. -/
theorem ack_alone_bits {f : U8}
    (h : f &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE |||
      arrive.CWR ||| arrive.ACK) = arrive.ACK) :
    arrive.has f arrive.RST = ok false ∧ arrive.has f arrive.SYN = ok false := by
  have hv : f.val &&& 247 = 16 := by
    have := congrArg UScalar.val h
    rw [UScalar.val_and] at this
    simpa [arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq,
      arrive.CWR_eq] using this
  obtain ⟨r, s⟩ := ack_only_nat f.val f.bv.isLt hv
  rw [TcpLayerHas.has_eq, TcpLayerHas.has_eq]
  constructor
  · have : f &&& arrive.RST = 0#u8 := UScalar.eq_of_val_eq (by
      rw [UScalar.val_and, arrive.RST_eq]; exact r)
    rw [this]; rfl
  · have : f &&& arrive.SYN = 0#u8 := UScalar.eq_of_val_eq (by
      rw [UScalar.val_and, arrive.SYN_eq]; exact s)
    rw [this]; rfl

/-- The general path takes a segment with text at RCV.NXT on an ESTABLISHED row whose RCV.NXT
is at 2^61 or past it: the host answers the row, and the row it writes back is `DataTaken`. -/
theorem host_takes_general (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {bytes : Slice U8} {window : U16} {now : U64} {mtu : U32} {syns : Syns}
    {seqWire ackWire w0 w3 w4 i1 i3 i4 : U32} {seg : TcpProtoSpec.Segment}
    (row : (rowOps).row_mut h.rows i = ok (some b, put))
    (read : (rowOps).row h.rows i = ok (some b))
    (counted : ∃ n, (rowOps).count h.rows = ok n)
    (one : ∀ sp dp, OneConnection mem h.rows net sp dp)
    (noCookie : h.cookie_sent_at = none)
    (ends : MatchesPeerConn b net sp dp) (tx : TxChecksumAndMtuOk b)
    (words : HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4)
    (dec : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok seg)
    (long : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (good : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true)
    (at_ : seq.wire b.recv.next = ok seqWire) (acked : seq.wire b.send.una = ok ackWire)
    (state : b.state = .Established) (fin : b.send.fin = .None) (idle : b.idle = .Off)
    (keepAlive : b.last_keep_alive = seq.FAR) (early : b.early.len = 0#usize)
    (stamps : b.agreed.stamps = .Off) (sending : 0 < b.send.window.val) (opened : 0 < window.val)
    (wake : (TcpLayerStepClock.effNow h now).val < b.timers.wake.val)
    (unaMax : b.send.una.val ≤ b.send.max.val) (short : bytes.length ≤ b.tx_max_len.val)
    (shift : b.agreed.send_shift.val ≤ 14) (high : 2 ^ 61 ≤ b.recv.next.val)
    (recvRing : RingWf (bufLaw laws) b.recv_buffer) (edgeLimit : b.recv.edge.val < seq.LIMIT.val)
    (longer : 20 < bytes.length)
    (fitsWindow : bytes.length - 20 ≤ b.recv.edge.val - b.recv.next.val)
    (fitsRoom : bytes.length - 20 ≤
      ((bufLaw laws).view b.recv_buffer.storage).length - b.recv_buffer.len.val) :
    ∃ a h', Tcp.take_with_mtu mem h net bytes syns false now mtu = ok (.Row i, h') ∧
      h'.clock = TcpLayerStepClock.effNow h now ∧
      (rowOps).count h'.rows = (rowOps).count h.rows ∧ (rowOps).row h'.rows i = ok (some a) ∧
      (∀ j, j ≠ i → (rowOps).row h'.rows j = (rowOps).row h.rows j) ∧
      h'.cookie_sent_at = h.cookie_sent_at ∧ (h'.reports_owed = false → h.reports_owed = false) ∧
      DataTaken laws b (bytes.val.drop 20) window (TcpLayerStepClock.effNow h now) a := by
  obtain ⟨f, octet, noSyn⟩ := words.noSyn
  obtain ⟨i20, i22, i24, i26, i28, total, sum, a20, a22, a24, a26, a28, aTotal, -, -⟩ :=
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
    TcpLayerFlow.takeWith_of_clock _ (TcpLayerStepClock.step_clock_eq mem h now),
    TcpLayerStepClock.stepped_eq]
  set e := TcpLayerStepClock.effNow h now with he
  have found := scan_finds laws (t := { h with clock := e }) row counted (one sp dp) ends
  have declined := predicted_declines_high laws (t := { h with clock := e })
    (flags := UScalar.cast .U8 (i4 &&& 255#u32)) row state fin idle keepAlive early stamps sending
    opened awake at_ acked short high recvRing longer a20 a22 a24 a26 a28 aTotal
  have twenty : (5#usize : Usize) * 4#usize = ok 20#usize := five_words
  unfold TcpLayerFlow.takeAfterClock
  simp only [le20, ↓reduceIte, words.w0_ok, words.seq_ok, words.ack_ok, words.w3_ok,
    words.w4_ok, words.i1_ok, words.i3_ok, words.i4_ok, words.source, words.destination, words.offset,
    words.flags, words.window_eq, lift, bind_ok, twenty, decide_true, Bool.true_or, Bool.and_self]
  unfold TcpLayerFlow.scanPredicted
  simp only [found, declined, bind_ok, uncurry_apply_pair]
  -- the host the general path starts from
  set s2 : Tcp M Bf Rn Rw Ow := { h with clock := e, rows := put (some b) } with hs2
  obtain ⟨count2, rows2⟩ := laws.rows.2.1 h.rows i b put row b
  have reads2 : ∀ j, (rowOps).row s2.rows j = (rowOps).row h.rows j := by
    intro j; show (rowOps).row (put (some b)) j = _
    rw [rows2 j]; split
    · rename_i hj; subst hj; exact read.symm
    · rfl
  have eff : TcpLayerStepClock.effNow s2 e = e := UScalar.eq_of_val_eq (by
    rw [TcpLayerStepClock.effNow_val]; exact TcpLayerStepClock.max_callTime_self e)
  -- the decoded segment
  obtain ⟨d, hdec, fieldsOk, -⟩ := TcpLayerGeneralTake.decode_received_accepts net bytes dec
  have i3Len : UScalar.cast .Usize i3 * 4#usize = ok 20#usize := by rw [words.offset]; exact twenty
  obtain ⟨hsp, hdp, sg, text, hsg, htext, sgEq⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg net
    bytes d hdec w0 seqWire ackWire w3 i1 i3 i4 20#usize words.w0_ok words.seq_ok words.ack_ok words.w3_ok
    words.i1_ok words.i3_ok words.i4_ok i3Len
  have atVal := ((TcpEffect.seg_of_effect _ _ _).mp hsg).out_at_val
  have at20 : sg.at = 20#usize := by rw [sgEq]
  have five : bytes.val[12]!.val / 16 = 5 := by
    have off := fieldsOk.off
    rw [TcpSegmentRfc.byteAt_tb _ _ (by have : bytes.val.length = bytes.length := rfl; omega)] at off
    rw [at20] at atVal
    have : (20#usize : Usize).val = 20 := rfl
    omega
  obtain ⟨tsNone, sack0⟩ := TcpLayerTopDataTakePredictedDecode.predicted_options_none net bytes d hdec five
  obtain ⟨rst, syn⟩ := ack_alone_bits words.flags
  have textLen : sg.text.val = bytes.length - 20 := by
    obtain ⟨text', textRun, textVal, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes)
      (y := 20#usize) le20)
    rw [htext] at textRun
    obtain rfl := Library.ok_inj textRun
    rw [sgEq]
    show text.val = _
    rw [textVal, Slice.len_val]; rfl
  have stampsNone : sg.stamps = none := by rw [sgEq]; simp only [tsNone]
  have sgSeq : sg.seq = seqWire := by rw [sgEq]
  have sgAck : sg.ack = ackWire := by rw [sgEq]
  have sgFlags : sg.flags = UScalar.cast .U8 (i4 &&& 255#u32) := by rw [sgEq]
  have sgWin : sg.window = window := by rw [sgEq]; exact words.window_eq
  obtain ⟨n, cnt⟩ := counted
  have slot : SlotSome mem s2 i b :=
    TcpLayerTopDataUserHelpers.slotSome_of_row_some laws ⟨n, count2.trans cnt⟩ (by rw [reads2]; exact read)
  have find2 : Tcp.find_for mem s2 net d.fields.source_port d.fields.destination_port = ok (some i) := by
    rw [hsp, hdp, words.source, words.destination]
    exact TcpLayerTopDataTake.find_for_congr mem { h with clock := e } s2 net sp dp count2 reads2 (some i) found
  have ign : syn_ignored sg.flags syns net = ok false := by
    rw [TcpEffect.syn_ignored_eq, sgFlags, syn]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨a, hrw, taken⟩ := general_row_takes_data laws (b := b) (decoded := d) (sg := sg) (bytes := bytes)
    (window := window) (clock := e) (key := s2.key) (net := net) (sp := d.fields.source_port)
    (dp := d.fields.destination_port) (twOffers := TcpEffect.rowSynOffer { b with now := rowTime b e } sg)
    state fin idle keepAlive early stamps sending opened (by rw [sgSeq]; exact at_)
    (by rw [sgAck]; exact acked) (by rw [sgFlags]; exact words.flags) (by rw [sgFlags]; exact rst) sgWin
    at20 textLen stampsNone sack0 unaMax shift recvRing edgeLimit longer fitsWindow fitsRoom wake
  have belowFar : e.val < seq.FAR.val := by
    have hw : b.incarnation.timers.wake.val < 2 ^ 64 := b.incarnation.timers.wake.hBounds
    have w : e.val < b.incarnation.timers.wake.val := wake
    rw [seq.FAR_val]
    omega
  obtain ⟨rows', run, cnt', rowI, others⟩ := TcpLayerGeneralTake.take_general_open_row mem laws s2 net
    bytes syns false e hdec hsg ign find2 slot (by rw [state]; exact True.intro)
    (by rw [eff]; exact fun hq => Nat.not_le_of_lt wake hq.1)
    (by rw [eff]; exact fun hq => absurd (congrArg UScalar.val hq.1) (Nat.ne_of_lt belowFar))
    (by rw [eff]; exact hrw)
  refine ⟨a, _, run, eff, cnt'.trans count2, rowI, fun j hj => (others j hj).trans (reads2 j), rfl,
    fun hr => ?_, taken⟩
  simp only [Bool.or_eq_false_iff] at hr
  exact hr.1.1

end TcpLayerDataArrives
