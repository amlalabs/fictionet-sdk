import TcpLayer.Lemmas.FinArrives.Decode
import TcpLayer.Lemmas.GeneralTake.OpenRow
import TcpLayer.Lemmas.PureAck.Statement
import TcpLayer.Lemmas.SegmentRead.Scan
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpSegmentRfc.Constants

/-! # The host takes a segment with FIN on a FIN-WAIT-2 row

`host_takes_fin`: header prediction reads only segments whose flags are ACK alone (PSH
aside), so a segment with FIN goes to the general path, which decodes it, steps the row's
clock (`TcpLayerGeneralTake.take_general_open_row`) and runs `arrive_row_with` on the row.
Given what `arrive_row_with` answers, the host answers the row and writes back the row it
gave; every other place is kept. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerSegmentRead
open TcpLayerFlow (OneConnection)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerFinArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The flags FIN, ACK (17) and FIN, PSH, ACK (25) are not ACK alone among the flags header
prediction tests. -/
theorem fin_not_ack_alone {f : U8} (fin : f = 17#u8 ∨ f = 25#u8) :
    (f &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE |||
      arrive.CWR ||| arrive.ACK) = arrive.ACK) = False := by
  rw [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq,
    arrive.ACK_eq]
  rcases fin with rfl | rfl <;> decide

/-- Neither 17 nor 25 has SYN. -/
theorem fin_no_syn {f : U8} (fin : f = 17#u8 ∨ f = 25#u8) :
    f &&& arrive.SYN = 0#u8 ∧ arrive.has f arrive.SYN = ok false := by
  rw [TcpLayerHas.has_eq, arrive.SYN_eq]
  rcases fin with rfl | rfl <;> exact ⟨by decide, congrArg ok (by decide)⟩

/-- The general path takes a segment with FIN, ACK (PSH aside) and a 20-octet header on a
FIN-WAIT-2 row with no timer due at the call's clock `e`: given that `arrive_row_with`, on
the row with its clock moved up to `e`, answers no reply and the row `a`, the host answers
the row, writes `a` back at its place, keeps every other place and the count, keeps the
cookie, and owes reports only when it did before or `b` or `a` holds one. -/
theorem host_takes_fin (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b a : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {bytes : Slice U8} {now : U64} {mtu : U32} {syns : Syns}
    {d : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (row : (rowOps).row h.rows i = ok (some b))
    (counted : ∃ n, (rowOps).count h.rows = ok n)
    (one : ∀ sp dp, OneConnection mem h.rows net sp dp)
    (noCookie : h.cookie_sent_at = none)
    (ends : MatchesPeerConn b net sp dp) (state : b.state = .FinWait2)
    (wake : (TcpLayerStepClock.effNow h now).val < b.timers.wake.val)
    (size : bytes.length = 20)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok sg)
    (src : d.fields.source_port = sp) (dst : d.fields.destination_port = dp)
    (fin : sg.flags = 17#u8 ∨ sg.flags = 25#u8)
    (hrw : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { b with now := TcpLayerPureAck.rowTime b (TcpLayerStepClock.effNow h now) } h.key h.micros d sg bytes net sp dp
      false (TcpEffect.rowSynOffer
        { b with now := TcpLayerPureAck.rowTime b (TcpLayerStepClock.effNow h now) } sg)
      (TcpLayerStepClock.effNow h now) = ok (.None, a)) :
    ∃ h', Tcp.take_with_mtu mem h net bytes syns false now mtu = ok (.Row i, h') ∧
      h'.clock = TcpLayerStepClock.effNow h now ∧
      (rowOps).count h'.rows = (rowOps).count h.rows ∧ (rowOps).row h'.rows i = ok (some a) ∧
      (∀ j, j ≠ i → (rowOps).row h'.rows j = (rowOps).row h.rows j) ∧
      h'.cookie_sent_at = h.cookie_sent_at ∧
      (h'.reports_owed = false →
        h.reports_owed = false ∧ b.reports.pending = false ∧ a.reports.pending = false) := by
  obtain ⟨o, put, read, borrow⟩ := laws.rows.1 h.rows i
  rw [row] at read
  obtain rfl := Library.ok_inj read
  obtain ⟨w0, seqWire, ackWire, w3, w4, i1, i3, i4, hl, f, h0, h1, h2, h3, h4, r1, r3, r4, mul, octet, flagsF⟩ :=
    fin_words bytes (by omega)
  obtain ⟨hsp, hdp, sg', text, hsg', -, sgEq⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg net
    bytes d hdec w0 seqWire ackWire w3 i1 i3 i4 hl h0 h1 h2 h3 r1 r3 r4 mul
  obtain rfl := Library.ok_inj (hsg.symm.trans hsg')
  have flagsEq : UScalar.cast .U8 (i4 &&& 255#u32) = sg.flags := by rw [sgEq]
  have finF : f = 17#u8 ∨ f = 25#u8 := by rw [← flagsF, flagsEq]; exact fin
  obtain ⟨noSyn, -⟩ := fin_no_syn finF
  obtain ⟨-, hasSyn⟩ := fin_no_syn fin
  have notAck := fin_not_ack_alone finF
  have le20 : (20#usize : Usize) ≤ Slice.len bytes := by
    show 20 ≤ (Slice.len bytes).val
    rw [Slice.len_val]; omega
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie mem h net bytes syns false now mtu
      (by rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]; exact le20) octet noSyn noCookie,
    TcpLayerTakeWithCe.take_with_ce_eq, ite_eq_right Bool.false_ne_true,
    TcpLayerFlow.take_by_find_for laws.rows counted net one bytes syns now,
    TcpLayerFlow.takeWith_of_clock _ (TcpLayerStepClock.step_clock_eq mem h now),
    TcpLayerStepClock.stepped_eq]
  set e := TcpLayerStepClock.effNow h now with he
  unfold TcpLayerFlow.takeAfterClock
  simp only [le20, ↓reduceIte, h0, h1, h2, h3, h4, r1, r3, r4, mul, lift, bind_ok, flagsF, notAck,
    decide_false, Bool.and_false, Bool.false_eq_true]
  -- the general path on the clock-stepped host
  set s1 : Tcp M Bf Rn Rw Ow := { h with clock := e } with hs1
  have eff : TcpLayerStepClock.effNow s1 e = e := UScalar.eq_of_val_eq (by
    rw [TcpLayerStepClock.effNow_val]; exact TcpLayerStepClock.max_callTime_self e)
  have found := scan_finds laws (t := s1) borrow counted (one sp dp) ends
  have find1 : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some i) := by
    rw [src, dst]; exact found
  have slot : SlotSome mem s1 i b :=
    TcpLayerTopDataUserHelpers.slotSome_of_row_some laws counted row
  have ign : syn_ignored sg.flags syns net = ok false := by
    rw [TcpEffect.syn_ignored_eq, hasSyn]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  have belowFar : e.val < seq.FAR.val := by
    have hw : b.incarnation.timers.wake.val < 2 ^ 64 := b.incarnation.timers.wake.hBounds
    have w : e.val < b.incarnation.timers.wake.val := wake
    rw [seq.FAR_val]
    omega
  obtain ⟨rows', run, cnt', rowI, others⟩ := TcpLayerGeneralTake.take_general_open_row mem laws s1 net
    bytes syns false e hdec hsg ign find1 slot (by rw [state]; exact True.intro)
    (by rw [eff]; exact fun hq => Nat.not_le_of_lt wake hq.1)
    (by rw [eff]; exact fun hq => absurd (congrArg UScalar.val hq.1) (Nat.ne_of_lt belowFar))
    (by rw [eff, src, dst]; exact hrw)
  refine ⟨_, run, eff, cnt', rowI, others, rfl, fun hr => ?_⟩
  simp only [Bool.or_eq_false_iff] at hr
  exact ⟨hr.1.1, hr.1.2, hr.2⟩

end TcpLayerFinArrives
