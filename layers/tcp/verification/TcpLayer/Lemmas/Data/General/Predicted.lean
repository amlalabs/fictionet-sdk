import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.General.Predicted.Ack
import TcpLayer.Lemmas.Data.General.Predicted.General
import TcpLayer.Lemmas.Data.General.Predicted.Open
import TcpLayer.Lemmas.Data.General.Predicted.Open.Ack
import TcpLayer.Lemmas.Data.General.Predicted.Rxw
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.Window
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # `arrive_open`'s header-predicted branches answer what the general path answers

`Conn::arrive_open` (layers/tcp/src/arrive.rs) takes two header-predicted
branches on an ESTABLISHED row with no FIN queued or sent and the idle probe
off, for a segment whose control bits are exactly ACK (among SYN, RST, FIN,
URG, ECE, CWR, ACK), at RCV.NXT, with nothing held out of order, both windows
nonzero, Timestamps present when agreed and PAWS keeping it:

* `arrive_open_predicted_data_eq_general`: text, SEG.ACK = SND.UNA, the text
  fits the receive window and the ring's room (in-order data written straight
  to the ring);
* `arrive_open_predicted_ack_eq_general`: no text, SND.UNA < SEG.ACK <=
  SND.MAX (a pure ACK advance).

In both, `arrive_open_general` (`arrive_open_general_with` with no SACK
blocks and no CE mark) on the same row and segment answers the same reply,
`Reply::None`, and leaves the same row: the two paths agree on every field.
`arrive_ack_with` on that row and segment answers `Go`, so the arrival is a
`.process` arrival of the general path. The row facts the theorems take are
those `OpenEnv` gives an open row, SND.UNA ≠ ISS on an ESTABLISHED row
(`RowsInv.syn_una_iss_sync`; otherwise the general path would take the ACK of
our SYN), and the text bound is `SegRel.text_le`
(`TcpLayerTopDataGeneralPredictedStep` supplies them).

The pure-ACK branch calls `take_window` with the old SND.UNA, as the general
path's ACK check does. When that shrinks SND.WND to zero, `take_window` calls
`zwp_acked` and the general path calls it a second time on the zero window;
the second call answers the row unchanged
(`TcpLayerTopDataGeneralPredictedWindow.take_window_zero`), so the rows agree.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredicted

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec acceptable_spec lifted at_next layerOk)
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedOpen
  TcpLayerTopDataGeneralPredictedOpenAck TcpLayerTopDataGeneralPredictedAck
  TcpLayerTopDataGeneralPredictedGeneral TcpLayerTopDataGeneralPredictedRxw

/-- A position at or past one cycle and below 2^62 lifts its own wire value to itself. -/
theorem lift_at (b : U64) (s : U32) (hb : 4294967296 ≤ b.val) (hb2 : b.val < 2 ^ 62)
    (hs : seq.wire b = ok s) : seq.lift_seq b s = ok b := by
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (lift_seq_spec b s hb2)
  have hsv := TcpLayerSegmentOut.wire_val b s hs
  have hslt : s.val < 4294967296 := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  have hl : lifted b.val s.val = b.val := (at_next _ _ hb hslt).mpr hsv
  rw [hv]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [hvv, hl]))

theorem lifted_self (b : U64) (s : U32) (hb : 4294967296 ≤ b.val) (hs : seq.wire b = ok s) :
    lifted b.val s.val = b.val := by
  have hsv := TcpLayerSegmentOut.wire_val b s hs
  have hslt : s.val < 4294967296 := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  exact (at_next _ _ hb hslt).mpr hsv

theorem ne_zero_of_gt (x : U64) (h : x > 0#u64) : x ≠ 0#u64 := by
  intro h0; rw [h0] at h; have := (uscalar_lt_iff _ _).mp h; simp at this

theorem limit_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl

theorem cycle_val : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl

/-- The header-predicted data branch: `arrive_open` answers what
`arrive_open_general` answers on the same row and segment. -/
theorem arrive_open_predicted_data_eq_general {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg) (bytes : Slice U8) (w rm : U64)
    -- the open row (`OpenEnv`)
    (hnext_lo : 4294967296 ≤ c.recv.next.val) (hnext_lim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_una : c.send.iss.val ≤ c.send.una.val)
    (huna_max : c.send.una.val ≤ c.send.max.val) (hmax_lim : c.send.max.val < seq.LIMIT.val)
    (hshift : c.agreed.send_shift.val ≤ 14)
    -- the header prediction (arrive.rs `predicted`)
    (hst : c.state = .Established)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hseq : seq.wire c.recv.next = ok seg.seq)
    (hearly : c.early.len = 0#usize) (hf : c.send.fin = .None) (hid : c.idle = .Off)
    (hka : c.incarnation.last_keep_alive = seq.FAR)
    (hsw : c.send.window > 0#u64) (hwin : seg.window > 0#u16)
    (hts : seg.stamps.isSome = true ∨ c.agreed.stamps = .Off)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    -- the data branch
    (htpos : seg.text > 0#usize) (hack : seq.wire c.send.una = ok seg.ack)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w) (htw : UScalar.cast .U64 seg.text ≤ w)
    (hrm : conn.Conn.room iR iM eR eM c = ok rm) (htrm : UScalar.cast .U64 seg.text ≤ rm)
    -- the segment's text fits one segment (`SegRel.text_le`)
    (htxt : seg.text.val ≤ 65535)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    r = .None ∧
    (∃ c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (.Go, c2)) ∧
    arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (.None, x) := by
  have hlim := limit_val
  have hcyc := cycle_val
  have huna : c.send.una ≤ c.send.max := (uscalar_le_iff _ _).mpr huna_max
  obtain ⟨hr, mw, y, i15, sl, taken, buf, nxt, c2, ⟨off, hoff, hmw⟩, hy, hi15, hsl, hwr, hnxt, htt,
    hL1, hL2⟩ :=
    arrive_open_pred_data_spec iR iM eR eM c x r seg bytes seg.seq seg.ack w rm hst hf hid hka hseq rfl
      hflg hearly hsw hwin hts hpaws htpos hack rfl huna hw htw hrm htrm hshift h
  -- the row `update_window` answered
  obtain ⟨hyeq, -⟩ := update_window_out iR iM eR eM (by exact hshift) hy
  have hyst : y.state = .Established := by rw [hyeq]; exact hst
  have hyid : y.idle = .Off := by rw [hyeq]; exact hid
  have hyka : y.incarnation.last_keep_alive = seq.FAR := by rw [hyeq]; exact hka
  have hyfin : y.send.fin = .None := by rw [hyeq]; exact hf
  have hyag : y.agreed = c.agreed := by rw [hyeq]
  have hyrecv : y.recv = c.recv := by rw [hyeq]
  have hy0 : y.send.window ≠ 0#u64 :=
    update_window_ne_zero iR iM eR eM (by exact hshift) hy hwin (by exact hsw)
  -- RCV.NXT and SND.UNA lift to themselves
  have hpos : seq.lift_seq c.recv.next seg.seq = ok c.recv.next :=
    lift_at _ _ hnext_lo (by omega) hseq
  have hlu : seq.lift_seq c.send.una seg.ack = ok c.send.una :=
    lift_at _ _ (by omega) (by omega) hack
  -- the segment's length and acceptability
  have htv : (UScalar.cast .U64 seg.text).val = seg.text.val := TcpLayerArrive.cast_usize_u64 _
  obtain ⟨w', hw', hw'v⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c
  rw [hw] at hw'
  have hww := ok_inj hw'
  have hwv : w.val = c.recv.edge.val - c.recv.next.val := by rw [hww]; exact hw'v
  have htw' : seg.text.val ≤ w.val := by have := (uscalar_le_iff _ _).mp htw; omega
  have htp : 0 < seg.text.val := by have := (uscalar_lt_iff _ _).mp htpos; simpa using this
  obtain ⟨hfin0, hsyn0, -, -⟩ := TcpLayerArrive.predicted_flags_bits seg.flags hflg
  obtain ⟨L, hlen, hLv⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec seg (by omega))
  simp only [hfin0, hsyn0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hLv
  obtain ⟨b, hacc, hbv⟩ := ok_of_spec
    (acceptable_spec c.recv.next w seg.seq L hnext_lo (by omega) (by omega) (by omega))
  have hb : b = true := by
    rw [hbv]
    have hL0 : ¬ L.val = 0 := by omega
    have hW0 : ¬ w.val = 0 := by omega
    simp only [layerOk, hL0, hW0, ↓reduceIte, lifted_self _ _ hnext_lo hseq, Bool.or_eq_true,
      decide_eq_true_eq]
    exact Or.inl ⟨Nat.le_refl _, by omega⟩
  subst hb
  -- the ACK check of the general path
  have hack2 : arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (.Go, y) :=
    arrive_ack_with_pred_data_eq iR iM eR eM c y seg _ off mw c.recv.next hst hflg hlu huna htpos
      hoff hmw hpos hy (ne_zero_of_gt _ hsw) hy0 hyid hyfin
  -- the text step on the row after TS.Recent
  have hx4 := tsAfter_frame y seg.stamps
  have hx4recv : (tsAfter y seg.stamps).recv = y.recv := by rw [hx4]
  have hx4buf : (tsAfter y seg.stamps).recv_buffer = c.recv_buffer := by rw [hx4, hyeq]
  have hx4st : (tsAfter y seg.stamps).state = .Established := by rw [hx4]; exact hyst
  have hx4send : (tsAfter y seg.stamps).send = y.send := by rw [hx4]
  have hw4 : conn.Conn.receive_window iR iM eR eM (tsAfter y seg.stamps) = ok w := by
    rw [receive_window_congr iR iM eR eM _ c (hx4recv.trans hyrecv)]; exact hw
  have hrm4 : conn.Conn.room iR iM eR eM (tsAfter y seg.stamps) = ok rm := by
    rw [room_congr iR iM eR eM _ c hx4buf]; exact hrm
  have hearly4 : (tsAfter y seg.stamps).early.len = 0#usize := by
    rw [hx4, hyeq]; exact hearly
  have hpos4 : seq.lift_seq (tsAfter y seg.stamps).recv.next seg.seq =
      ok (tsAfter y seg.stamps).recv.next := by
    rw [hx4recv, hyrecv]; exact hpos
  obtain ⟨wh, htake⟩ := take_text_inorder_eq iR iM eR eM (tsAfter y seg.stamps) c2 seg bytes w rm i15 sl
    taken buf nxt htpos hearly4 hw4 htw hrm4 htrm hi15 hsl
    (by rw [hx4]; exact hwr) (by rw [hx4recv]; exact hnxt)
    (by simpa only [show (tsAfter y seg.stamps).incarnation.recv = y.recv from hx4recv] using htt)
  have h0 : (0#u64 : U64).val = 0 := rfl
  have hw0 : w > 0#u64 := (uscalar_lt_iff _ _).mpr (by omega)
  have htext := arrive_text_data_eq iR iM eR eM (tsAfter y seg.stamps) c2 seg bytes w wh hx4st hflg
    hpos4 htpos hw4 hw0 htake
  -- the row `text_taken` answered
  obtain ⟨c2', hc2', hc2eq, -⟩ := TcpLayerTopDataArriveCore.arrive_text_taken_spec iR iM eR eM
    { tsAfter y seg.stamps with
      changed := true, incarnation.recv := { y.recv with next := nxt }, recv_buffer := buf }
  rw [htt] at hc2'
  have hc2e := ok_inj hc2'
  subst hc2e
  have hc2st : c2.state = .Established := by rw [hc2eq]; exact hx4st
  have hc2fin : c2.send.fin = .None := by rw [hc2eq]; show (tsAfter y seg.stamps).send.fin = _; rw [hx4send]; exact hyfin
  refine ⟨hr, ⟨y, hack2⟩, ?_⟩
  rw [arrive_open_general_eq]
  by_cases hlim2 : c2.recv.next >= seq.LIMIT
  · have hx := hL1 hlim2
    have hxcl : x.state = .Closed := by
      have := TcpLayerArrive.reset_state iR iM eR eM c2 x hx
      rw [TcpLayerArrive.resetStateAfter, show c2.incarnation.state = .Established from hc2st] at this
      exact this
    have htext' : arrive.Conn.arrive_text iR iM eR eM (tsAfter y seg.stamps) seg bytes = ok x := by
      rw [htext]; simp only [hlim2, ↓reduceIte]; exact hx
    cases hag : c.agreed.stamps
    · have ht := tsAfter_off y seg.stamps (by rw [hyag, hag])
      rw [ht] at htext'
      exact general_go_closed_off iR iM eR eM c y x seg bytes _ L w c.recv.next
        (by rw [hst]; exact conn.State.noConfusion) hflg hag hlen hpaws hw
        hacc hpos hack2 hyid hyka hyag htext' hxcl
    · have hsome : seg.stamps.isSome = true := by
        rcases hts with h1 | h1
        · exact h1
        · rw [hag] at h1; cases h1
      have hnote := note_timestamp_eq iR iM eR eM y seg (by rw [hyag, hag]) (by rw [hyrecv]; exact hpos)
      exact general_go_closed_on iR iM eR eM c y x seg bytes _ L w c.recv.next
        (by rw [hst]; exact conn.State.noConfusion) hflg hag hsome hlen
        hpaws hw hacc hpos hack2 hyid hyka hyag hnote htext' hxcl
  · obtain ⟨u, hu, hxe⟩ := hL2 hlim2
    have htext' : arrive.Conn.arrive_text iR iM eR eM (tsAfter y seg.stamps) seg bytes = ok c2 := by
      rw [htext]; simp only [hlim2, ↓reduceIte]
    rw [hxe]
    cases hag : c.agreed.stamps
    · have ht := tsAfter_off y seg.stamps (by rw [hyag, hag])
      rw [ht] at htext'
      exact general_go_open_off iR iM eR eM c y c2 seg bytes _ L w c.recv.next u
        (by rw [hst]; exact conn.State.noConfusion) hflg hag hlen hpaws hw
        hacc hpos hack2 hyid hyka hyag htext' hc2st hc2fin hu
    · have hsome : seg.stamps.isSome = true := by
        rcases hts with h1 | h1
        · exact h1
        · rw [hag] at h1; cases h1
      have hnote := note_timestamp_eq iR iM eR eM y seg (by rw [hyag, hag]) (by rw [hyrecv]; exact hpos)
      exact general_go_open_on iR iM eR eM c y c2 seg bytes _ L w c.recv.next u
        (by rw [hst]; exact conn.State.noConfusion) hflg hag hsome hlen
        hpaws hw hacc hpos hack2 hyid hyka hyag hnote htext' hc2st hc2fin hu

/-- The header-predicted pure-ACK branch: `arrive_open` answers what
`arrive_open_general` answers on the same row and segment. -/
theorem arrive_open_predicted_ack_eq_general {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg) (bytes : Slice U8) (ack : U64)
    -- the open row (`OpenEnv`)
    (hnext_lo : 4294967296 ≤ c.recv.next.val) (hnext_lim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_una : c.send.iss.val ≤ c.send.una.val)
    (huna_max : c.send.una.val ≤ c.send.max.val) (hmax_lim : c.send.max.val < seq.LIMIT.val)
    (hshift : c.agreed.send_shift.val ≤ 14)
    -- the header prediction (arrive.rs `predicted`)
    (hst : c.state = .Established) (hsyn : c.send.una ≠ c.send.iss)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hseq : seq.wire c.recv.next = ok seg.seq)
    (hearly : c.early.len = 0#usize) (hf : c.send.fin = .None) (hid : c.idle = .Off)
    (hka : c.incarnation.last_keep_alive = seq.FAR)
    (hsw : c.send.window > 0#u64) (hwin : seg.window > 0#u16)
    (hts : seg.stamps.isSome = true ∨ c.agreed.stamps = .Off)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    -- the pure-ACK branch
    (htz : ¬ seg.text > 0#usize)
    (hlu : seq.lift_seq c.send.una seg.ack = ok ack) (hlt : c.send.una < ack) (hle : ack ≤ c.send.max)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    r = .None ∧
    (∃ c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (.Go, c2)) ∧
    arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (.None, x) := by
  have hlim := limit_val
  have hcyc := cycle_val
  have hadv : ∀ (mw : U64) (z : conn.Conn B E), arrive.Conn.advance_una iR iM eR eM
      { c with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { c.send with max_window := mw } } ack seg.stamps = ok z →
      z.agreed = c.agreed :=
    fun mw z hz => (advance_una_keeps iR iM eR eM _ z ack seg.stamps hz).2.2.2.2.2.1
  obtain ⟨hr, off, mw, z, y, hoff, hmw, hz, hy, hL1, hL2⟩ :=
    arrive_open_pred_ack_spec iR iM eR eM c x r seg bytes seg.seq ack hst hf hid hka hseq rfl hflg hearly
      hsw hwin hts hpaws htz hlu hlt hle hshift hadv h
  -- what `advance_una` kept
  obtain ⟨hzw, hzfin, hzid, hzst, hzrecv, hzag, hzmax⟩ :=
    advance_una_keeps iR iM eR eM _ z ack seg.stamps hz
  have hzw' : z.send.window = c.send.window := hzw
  have hzfin' : z.send.fin = c.send.fin := hzfin
  have hzid' : z.idle = c.idle := hzid
  have hzst' : z.state = c.state := hzst
  have hzrecv' : z.recv = c.recv := hzrecv
  have hzag' : z.agreed = c.agreed := hzag
  have hzmax' : z.send.max = c.send.max := hzmax
  -- the row `take_window` answered
  obtain ⟨hyst0, hyid0, hyfin0, hyag0, hyrecv0, -, -⟩ :=
    TcpLayerTopDataGeneralPredictedWindow.take_window_frame iR iM eR eM _ _ _ _ _ _ hy
  have hyst : y.state = .Established := hyst0.trans (hzst'.trans hst)
  have hyid : y.idle = .Off := hyid0.trans (hzid'.trans hid)
  have hyka : y.incarnation.last_keep_alive = seq.FAR :=
    (TcpLayerTopDataGeneralPredictedWindow.take_window_keep_alive iR iM eR eM _ _ _ _ _ _ hy).trans
      ((advance_una_keeps_keep_alive iR iM eR eM _ z ack seg.stamps hz).trans hka)
  have hyfin : y.send.fin = .None := hyfin0.trans (hzfin'.trans hf)
  have hyag : y.agreed = c.agreed := hyag0.trans hzag'
  have hyrecv : y.recv = c.recv := hyrecv0.trans hzrecv'
  have hoff0 : off ≠ 0#u64 := by
    obtain ⟨wnd, hwnd, hwndv⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hshift
    rw [hoff] at hwnd
    have e := ok_inj hwnd
    subst e
    intro h0
    have hv : off.val = 0 := by rw [h0]; rfl
    have hf' : 0 < seg.window.val := by scalar_tac
    have : 0 < seg.window.val * 2 ^ c.agreed.send_shift.val := Nat.mul_pos hf' (Nat.two_pow_pos _)
    omega
  have hzw0 : z.send.window ≠ 0#u64 := by rw [hzw']; exact ne_zero_of_gt _ hsw
  have hy0 : y.send.window = 0#u64 → alive.Conn.zwp_acked iR iM eR eM y = ok y :=
    TcpLayerTopDataGeneralPredictedWindow.take_window_zero iR iM eR eM _ _ _ _ _ _ hy hoff0 hzw0
  have hpos : seq.lift_seq c.recv.next seg.seq = ok c.recv.next :=
    lift_at _ _ hnext_lo (by omega) hseq
  -- the general path runs `advance_una_inner` on the row before the window field is noted
  have hz' : arrive.Conn.advance_una iR iM eR eM
      (rxw true seg.window { c with incarnation.send := { c.send with max_window := mw } })
      ack seg.stamps = ok z := hz
  have hz0 : arrive.Conn.advance_una iR iM eR eM
      { c with incarnation.send := { c.send with max_window := mw } }
      ack seg.stamps = ok (rxw c.has_rx_ack_window c.last_rx_ack_window z) := by
    have := advance_una_rxw iR iM eR eM _ _ ack seg.stamps c.has_rx_ack_window c.last_rx_ack_window hz'
    rw [rxw_rxw] at this
    exact this
  have hzz : z = rxw true seg.window z := by
    have := advance_una_rxw iR iM eR eM _ _ ack seg.stamps true seg.window hz'
    rw [rxw_rxw, hz'] at this
    exact ok_inj this
  have ha : arrive.Conn.advance_una_inner iR iM eR eM
      { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
      ack seg.stamps false = ok (rxw c.has_rx_ack_window c.last_rx_ack_window z) := by
    have h := hz0; rw [advance_una_eq] at h; exact h
  have hz0w : (rxw c.has_rx_ack_window c.last_rx_ack_window z).send.window ≠ 0#u64 := by
    show z.send.window ≠ 0#u64
    rw [hzw']; exact ne_zero_of_gt _ hsw
  have hz0max : ack ≤ (rxw c.has_rx_ack_window c.last_rx_ack_window z).send.max := by
    show ack ≤ z.send.max
    rw [hzmax']; exact hle
  have hz0pos : seq.lift_seq (rxw c.has_rx_ack_window c.last_rx_ack_window z).recv.next seg.seq =
      ok c.recv.next := by
    show seq.lift_seq z.recv.next seg.seq = ok c.recv.next
    rw [hzrecv']; exact hpos
  have hu : arrive.Conn.take_window iR iM eR eM
      { rxw c.has_rx_ack_window c.last_rx_ack_window z with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window }
        c.recv.next c.send.una ack off =
        ok y := by
    have e : ({ rxw c.has_rx_ack_window c.last_rx_ack_window z with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window } :
        conn.Conn B E) = z := by
      show rxw true seg.window (rxw c.has_rx_ack_window c.last_rx_ack_window z) = z
      rw [rxw_rxw, ← hzz]
    rw [e, ← hzrecv']
    exact hy
  have hack2 : arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (.Go, y) :=
    arrive_ack_with_pred_ack_eq iR iM eR eM c _ y seg _ off mw ack c.recv.next hst hsyn hflg hlu hlt hle
      hoff hmw ha hz0max hz0pos hu hz0w hy0 hyid hyfin
  -- the segment's length and acceptability
  have ht0 : seg.text.val = 0 := by
    have : ¬ (0 < seg.text.val) := fun h0 => htz ((uscalar_lt_iff _ _).mpr (by simpa using h0))
    omega
  obtain ⟨hfin0, hsyn0, -, -⟩ := TcpLayerArrive.predicted_flags_bits seg.flags hflg
  obtain ⟨L, hlen, hLv⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec seg (by omega))
  simp only [hfin0, hsyn0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hLv
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c
  change w.val = c.recv.edge.val - c.recv.next.val at hwv
  obtain ⟨b, hacc, hbv⟩ := ok_of_spec
    (acceptable_spec c.recv.next w seg.seq L hnext_lo (by omega) (by omega) (by omega))
  have hb : b = true := by
    rw [hbv]
    have hL0 : L.val = 0 := by omega
    by_cases hW0 : w.val = 0
    · simp only [layerOk, hL0, hW0, ↓reduceIte, lifted_self _ _ hnext_lo hseq, decide_true,
        eq_self_iff_true]
    · simp only [layerOk, hL0, hW0, ↓reduceIte, lifted_self _ _ hnext_lo hseq, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, by omega⟩
  subst hb
  -- the text step on the row after TS.Recent
  have hx4 := tsAfter_frame y seg.stamps
  have hx4recv : (tsAfter y seg.stamps).recv = y.recv := by rw [hx4]
  have hx4st : (tsAfter y seg.stamps).state = .Established := by rw [hx4]; exact hyst
  have hx4send : (tsAfter y seg.stamps).send = y.send := by rw [hx4]
  have hpos4 : seq.lift_seq (tsAfter y seg.stamps).recv.next seg.seq =
      ok (tsAfter y seg.stamps).recv.next := by
    rw [hx4recv, hyrecv]; exact hpos
  have htext := arrive_text_empty_eq iR iM eR eM (tsAfter y seg.stamps) seg bytes (Or.inl hx4st)
    (pred_has seg.flags hflg).1 (pred_has seg.flags hflg).2.2.1 (pred_has seg.flags hflg).2.2.2.1
    hpos4 htz
  have hx4fin : (tsAfter y seg.stamps).send.fin = .None := by rw [hx4send]; exact hyfin
  refine ⟨hr, ⟨y, hack2⟩, ?_⟩
  rw [arrive_open_general_eq]
  by_cases hlim2 : y.recv.next >= seq.LIMIT
  · have hx := hL1 hlim2
    have hxcl : x.state = .Closed := by
      have := TcpLayerArrive.reset_state iR iM eR eM _ x hx
      rw [TcpLayerArrive.resetStateAfter,
        show (tsAfter y seg.stamps).incarnation.state = .Established from hx4st] at this
      exact this
    have htext' : arrive.Conn.arrive_text iR iM eR eM (tsAfter y seg.stamps) seg bytes = ok x := by
      rw [htext, hx4recv]; simp only [hlim2, ↓reduceIte]; exact hx
    cases hag : c.agreed.stamps
    · have ht := tsAfter_off y seg.stamps (by rw [hyag, hag])
      rw [ht] at htext'
      exact general_go_closed_off iR iM eR eM c y x seg bytes _ L w c.recv.next
        (by rw [hst]; exact conn.State.noConfusion) hflg hag hlen hpaws hw
        hacc hpos hack2 hyid hyka hyag htext' hxcl
    · have hsome : seg.stamps.isSome = true := by
        rcases hts with h1 | h1
        · exact h1
        · rw [hag] at h1; cases h1
      have hnote := note_timestamp_eq iR iM eR eM y seg (by rw [hyag, hag]) (by rw [hyrecv]; exact hpos)
      exact general_go_closed_on iR iM eR eM c y x seg bytes _ L w c.recv.next
        (by rw [hst]; exact conn.State.noConfusion) hflg hag hsome hlen
        hpaws hw hacc hpos hack2 hyid hyka hyag hnote htext' hxcl
  · obtain ⟨u, hu, hxe⟩ := hL2 hlim2
    have htext' : arrive.Conn.arrive_text iR iM eR eM (tsAfter y seg.stamps) seg bytes =
        ok (tsAfter y seg.stamps) := by
      rw [htext, hx4recv]; simp only [hlim2, ↓reduceIte]
    rw [hxe]
    cases hag : c.agreed.stamps
    · have ht := tsAfter_off y seg.stamps (by rw [hyag, hag])
      rw [ht] at htext' hu ⊢
      exact general_go_open_off iR iM eR eM c y y seg bytes _ L w c.recv.next u
        (by rw [hst]; exact conn.State.noConfusion) hflg hag hlen hpaws hw
        hacc hpos hack2 hyid hyka hyag htext' hyst hyfin hu
    · have hsome : seg.stamps.isSome = true := by
        rcases hts with h1 | h1
        · exact h1
        · rw [hag] at h1; cases h1
      have hnote := note_timestamp_eq iR iM eR eM y seg (by rw [hyag, hag]) (by rw [hyrecv]; exact hpos)
      exact general_go_open_on iR iM eR eM c y (tsAfter y seg.stamps) seg bytes _ L w c.recv.next u
        (by rw [hst]; exact conn.State.noConfusion) hflg
        hag hsome hlen hpaws hw hacc hpos hack2 hyid hyka hyag hnote htext' hx4st hx4fin hu

end TcpLayerTopDataGeneralPredicted
