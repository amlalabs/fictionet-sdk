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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv
open TcpLayerTopDataRing TcpLayerTopDataUser

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextNative

section
variable {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `arrive_text_synAck_finIn` for a segment with URG: RCV.UP and the urgent
signal move first as in `arrive_text_synAck_urg` (RFC 9293 section 3.10.7.4,
sixth check), then the text and the FIN are taken (seventh and eighth checks):
CLOSE-WAIT. -/
theorem arrive_text_synAck_urgFinIn (lwB : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hst : c.incarnation.state = .Established) (hearly : c.early.len = 0#usize)
    (hfin0 : c.incarnation.recv.fin = false) (hbuf0 : c.recv_buffer.len = 0#usize)
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = true)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hwf : RingWf lwB c.recv_buffer)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hin : sg.text.val < c.recv.edge.val - c.recv.next.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hfit : sg.at.val + sg.text.val ≤ bytes.length)
    (h : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c') :
    let up : Nat := TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)
    c' = { c with
      changed := true
      incarnation.ack_owed := true
      incarnation.timers := c'.timers
      incarnation.cold_mask := c'.cold_mask
      incarnation.state := .CloseWait
      incarnation.recv := { c.recv with
        next := c'.recv.next, unacknowledged := c'.recv.unacknowledged, fin := true,
        urgent := c'.recv.urgent }
      incarnation.recv_cold := c'.recv_cold
      incarnation.keep_alive_at := c'.keep_alive_at
      incarnation.user_timeout_at := c'.user_timeout_at
      recv_buffer := c'.recv_buffer
      reports := c'.reports
      early := { c.early with len := 0#usize, dropped := 0#u64 } } ∧
    c'.recv.urgent.val = max c.recv.urgent.val up ∧
    c'.recv_cold.consumed.val = c.recv.next.val ∧
    c'.recv_cold.urgent_signaled =
      ((decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) ||
        c.recv_cold.urgent_signaled) ∧
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
    c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
    c'.recv.next.val = c.recv.next.val + sg.text.val + 1 ∧
    c'.recv_buffer.len.val = sg.text.val ∧
    RingWf lwB c'.recv_buffer ∧
    (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
    (∀ j, j < sg.text.val →
      ringByteAt lwB c'.recv_buffer j = UInt8.ofNat (bytes.val.getD (sg.at.val + j) 0#u8).val) ∧
    ((c'.recv.unacknowledged = c.recv.unacknowledged ∧ c'.timers.ack = c.timers.ack) ∨
      c'.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    c'.timers.retransmit = c.timers.retransmit ∧
    ((decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) = true →
      c'.reports =
        { c.reports with
          urgent := true, urgent_remaining := c'.reports.urgent_remaining, pending := true } ∧
      c'.reports.urgent_remaining.val = max c.recv.urgent.val up - c.recv.next.val) ∧
    ((decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) = false →
      c'.reports = c.reports) := by
  intro up
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hseq_lt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by omega
  have hlen0v : c.recv_buffer.len.val = 0 := by rw [hbuf0]; rfl
  have hmin : min sg.text.val (c.recv.edge.val - c.recv.next.val) = sg.text.val := by omega
  unfold arrive.Conn.arrive_text at h
  rw [hst] at h
  simp only [bind_ok, uncurry_apply_pair] at h
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next sg.seq hnext_lt)
  rw [hpos, bind_ok, TcpLayerArrive.has_syn, hsyn, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨tp, htp, h⟩ := bind_ok_inv h
  have hpos_val : pos.val = seq.CYCLE.val + sg.seq.val := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    have hd : (sg.seq.val + 4294967296 - c.incarnation.recv.next.val % 4294967296) % 4294967296 =
        4294967295 := by omega
    rw [hd]
    simp only [show ¬ (4294967295 < 2147483648) by omega, ↓reduceIte]
    omega
  have htp_eq : tp = c.incarnation.recv.next := by
    have hadd := TcpLayerArrive.add_ok pos (core.convert.num.FromU64Bool.from true) tp htp
    have h1v : (core.convert.num.FromU64Bool.from true).val = 1 := rfl
    exact UScalar.eq_of_val_eq (by omega)
  subst htp_eq
  rw [TcpLayerArrive.has_urg, hurg, bind_ok] at h
  have sameState : ({ c with incarnation.state := .Established } : conn.Conn B E) = c := by
    rw [← hst]
  have hfin0' : (decide (¬ c.incarnation.recv.fin = true)) = true := by simp [hfin0]
  simp only [Bool.true_and, Bool.and_self, hfin0', eq_self_iff_true, ↓reduceIte, sameState] at h
  obtain ⟨c1, hc1, hc1eq, hcons1, hurg1, hsig1, hrepT, hrepF⟩ :=
    TcpLayerTopDataRunsMem.arrive_note_urgent_exact_spec bR bM eR eM c sg c.recv.next
      (by have := hwf.1; omega) hnext_lt
  obtain ⟨hts1, hef1⟩ := note_urgent_rest c c1 sg c.recv.next hc1
  rw [hc1, bind_ok] at h
  simp only [TcpLayerArrive.has_fin, hfin, Bool.true_and] at h
  have e_early : c1.early = c.early := by rw [hc1eq]
  have e_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
  have e_next : c1.recv.next = c.recv.next := by rw [hc1eq]
  have e_edge : c1.recv.edge = c.recv.edge := by rw [hc1eq]
  have e_timers : c1.timers = c.timers := by rw [hc1eq]
  have e_unack : c1.recv.unacknowledged = c.recv.unacknowledged := by rw [hc1eq]
  have hc1st : c1.incarnation.state = .Established := by rw [hc1eq]; exact hst
  have hc1fin : c1.incarnation.recv.fin = false := by rw [hc1eq]; exact hfin0
  have hcons1' : c1.recv_cold.consumed.val = c.recv.next.val := by
    rw [hcons1, hlen0v, hfin0]; rfl
  have hsig1' : c1.recv_cold.urgent_signaled =
      ((decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) ||
        c.recv_cold.urgent_signaled) := by
    rw [hsig1, hlen0v, hfin0]; rfl
  have hrep1 : (decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) = true →
      c1.reports =
        { c.reports with
          urgent := true, urgent_remaining := c1.reports.urgent_remaining, pending := true } ∧
      c1.reports.urgent_remaining.val = max c.recv.urgent.val up - c.recv.next.val := by
    intro hn
    obtain ⟨r1, r2⟩ := hrepT (by rw [hlen0v, hfin0]; exact hn)
    exact ⟨r1, by rw [r2, hlen0v, hfin0]; rfl⟩
  have hrep2 : (decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) = false →
      c1.reports = c.reports := fun hn => hrepF (by rw [hlen0v, hfin0]; exact hn)
  by_cases htx : 0 < sg.text.val
  · have htx' : (sg.text > 0#usize) := htx
    simp only [htx', decide_true, ↓reduceIte] at h
    obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c1
    change win.val = c1.recv.edge.val - c1.recv.next.val at hwinv
    rw [e_edge, e_next] at hwinv
    rw [hwin, bind_ok] at h
    have hw' : win > 0#u64 := by
      show (0#u64).val < win.val
      rw [hwinv]
      have h0 : (0#u64 : U64).val = 0 := rfl
      omega
    simp only [hw', ↓reduceIte] at h
    obtain ⟨whole, c3, htake, heq, hn3, hl3, hwf3, hcap3, -, hnew3, hun3, -, hrt3, -,
      -, -, hwhole⟩ := take_text_at_next_empty lwB c1 sg bytes (by rw [e_early]; exact hearly)
        (by rw [e_buf]; exact hwf) (by rw [e_buf, e_edge, e_next]; exact hroom)
        (by rw [e_edge, e_next]; omega) (by rw [e_edge]; exact hedge) htx hfit
    rw [e_next] at htake
    rw [htake, bind_ok] at h
    have hw1 : whole = true := hwhole.mpr (by rw [e_edge, e_next]; exact hmin)
    have hc3fin : c3.incarnation.recv.fin = false := by rw [heq]; exact hc1fin
    have hc3st : c3.incarnation.state = .Established := by rw [heq]; exact hc1st
    have hn3' : c3.recv.next.val = c.recv.next.val + sg.text.val := by
      rw [hn3, e_edge, e_next, hmin]
    have hcond : (c3.incarnation.recv.fin || decide (c3.incarnation.recv.next <
        c3.incarnation.recv.edge)) = true := by
      have he : c3.incarnation.recv.edge = c.incarnation.recv.edge := by rw [heq]; exact e_edge
      simp only [hc3fin, Bool.false_or, decide_eq_true_eq]
      show c3.incarnation.recv.next.val < c3.incarnation.recv.edge.val
      rw [he]
      show c3.recv.next.val < c.recv.edge.val
      rw [hn3']; omega
    simp only [bind_ok, uncurry_apply_pair, hw1, hcond, ↓reduceIte, Bool.and_self] at h
    obtain ⟨c4, hc4, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM c3
      (by show c3.recv.next.val < _; rw [hn3']; omega)
    rw [hc4, bind_ok] at h
    obtain ⟨heq4, hn4, hrt4, hack4, -, -⟩ := arrive_fin_closeWait hc3st hc3fin
      (by show c3.recv.next.val < _; rw [hn3']; omega) hc4
    have hlim4 : ¬ (c4.recv.next >= seq.LIMIT) := by
      intro hge
      have : seq.LIMIT.val ≤ c4.recv.next.val := hge
      rw [hn4, hn3'] at this
      omega
    have hlim4' : ¬ (c4.incarnation.recv.next >= seq.LIMIT) := hlim4
    simp only [hlim4, hlim4', ↓reduceIte] at h
    obtain rfl := ok_inj h
    have hrep4 : c4.reports = c1.reports := by rw [heq4, heq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [hn4, hn3'], ?_, ?_, ?_, ?_, ?_, by rw [hrt4, hrt3, e_timers],
      fun hn => by rw [hrep4]; exact hrep1 hn, fun hn => by rw [hrep4]; exact hrep2 hn⟩
    · rw [heq4, heq, hc1eq]
    · rw [heq4, heq]; exact hurg1
    · rw [heq4, heq]; exact hcons1'
    · rw [heq4, heq]; exact hsig1'
    · rw [heq4, heq]; exact hts1
    · rw [heq4, heq]; exact hef1
    · show (c4.recv_buffer.len.val) = _
      rw [heq4]; show c3.recv_buffer.len.val = _
      rw [hl3, e_buf, e_edge, e_next, hlen0v, Nat.zero_add, hmin]
    · rw [heq4]; exact hwf3
    · rw [heq4]; show (lwB.view c3.recv_buffer.storage).length = _; rw [hcap3, e_buf]
    · intro j hj
      rw [heq4]
      have := hnew3 j (by rw [e_edge, e_next, hmin]; exact hj)
      rw [e_buf, hlen0v, Nat.zero_add] at this
      exact this
    · right
      rw [heq4]; show c3.recv.unacknowledged = _; rw [hun3, e_unack]
  · have htx' : ¬ (sg.text > 0#usize) := htx
    have htx0 : sg.text.val = 0 := by omega
    have hcn : (c.incarnation.recv.next = c1.incarnation.recv.next) = True := eq_true e_next.symm
    have hc1' : ({ c1 with incarnation.ack_owed := c1.incarnation.ack_owed } : conn.Conn B E) =
        c1 := rfl
    simp only [htx', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcn, bind_ok,
      uncurry_apply_pair, hc1', Bool.true_and, Bool.and_true] at h
    have hcond : (c1.incarnation.recv.fin || decide (c1.incarnation.recv.next <
        c1.incarnation.recv.edge)) = true := by
      simp only [hc1fin, Bool.false_or, decide_eq_true_eq]
      show c1.recv.next.val < c1.recv.edge.val
      rw [e_next, e_edge]; omega
    simp only [hcond, ↓reduceIte] at h
    obtain ⟨c4, hc4, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM c1
      (by show c1.recv.next.val < _; rw [e_next]; omega)
    rw [hc4, bind_ok] at h
    obtain ⟨heq4, hn4, hrt4, hack4, -, -⟩ := arrive_fin_closeWait hc1st hc1fin
      (by show c1.recv.next.val < _; rw [e_next]; omega) hc4
    have hlim4 : ¬ (c4.recv.next >= seq.LIMIT) := by
      intro hge
      have : seq.LIMIT.val ≤ c4.recv.next.val := hge
      rw [hn4, e_next] at this
      omega
    have hlim4' : ¬ (c4.incarnation.recv.next >= seq.LIMIT) := hlim4
    simp only [hlim4, hlim4', ↓reduceIte] at h
    obtain rfl := ok_inj h
    have hrep4 : c4.reports = c1.reports := by rw [heq4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [hn4, e_next, htx0], ?_, ?_, ?_, ?_, ?_,
      by rw [hrt4, e_timers], fun hn => by rw [hrep4]; exact hrep1 hn,
      fun hn => by rw [hrep4]; exact hrep2 hn⟩
    · rw [heq4, hc1eq]
    · rw [heq4]; exact hurg1
    · rw [heq4]; exact hcons1'
    · rw [heq4]; exact hsig1'
    · rw [heq4]; exact hts1
    · rw [heq4]; exact hef1
    · rw [heq4, htx0]; show c1.recv_buffer.len.val = 0; rw [e_buf, hlen0v]
    · rw [heq4]; show RingWf lwB c1.recv_buffer; rw [e_buf]; exact hwf
    · rw [heq4]; show (lwB.view c1.recv_buffer.storage).length = _; rw [e_buf]
    · intro j hj; omega
    · left
      rw [heq4]
      exact ⟨e_unack, by rw [hack4, e_timers]⟩

end

end TcpLayerTopHandshakeSynSentEstTextNative

#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_urgFinIn
