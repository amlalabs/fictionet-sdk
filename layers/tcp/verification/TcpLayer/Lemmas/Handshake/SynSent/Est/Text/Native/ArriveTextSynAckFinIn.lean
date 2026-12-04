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
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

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

/-- `arrive_text` on the ESTABLISHED row a `<SYN,ACK>` leaves (RCV.NXT =
SEG.SEQ + 1, no held runs, no peer FIN, an empty receive buffer), for a
segment with URG and no FIN, with text or none: RCV.UP := max(RCV.UP,
SEG.SEQ + SEG.UP), the user signaled when the urgent pointer is past what was
consumed (RFC 9293 section 3.10.7.4, sixth check), then the first
min(text, RCV.WND) octets of the text appended as in `arrive_text_synAck_plain`
(seventh check), and the urgent report queued when the user is signaled. -/
theorem arrive_text_synAck_urg (lwB : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hst : c.incarnation.state = .Established) (hearly : c.early.len = 0#usize)
    (hfin0 : c.incarnation.recv.fin = false) (hbuf0 : c.recv_buffer.len = 0#usize)
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = true)
    (hfinOk : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false ∨
      ((TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true ∧
        c.recv.edge.val - c.recv.next.val ≤ sg.text.val ∧
        (0 < sg.text.val ∨ c.recv.edge.val = c.recv.next.val)))
    (hwf : RingWf lwB c.recv_buffer)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hfit : sg.at.val + sg.text.val ≤ bytes.length)
    (h : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c') :
    let up : Nat := TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)
    c' = { c with
      changed := c'.changed
      incarnation.ack_owed := c'.ack_owed
      incarnation.timers := c'.timers
      incarnation.cold_mask := c'.cold_mask
      incarnation.recv := { c.recv with
        next := c'.recv.next, unacknowledged := c'.recv.unacknowledged, urgent := c'.recv.urgent }
      incarnation.recv_cold := c'.recv_cold
      recv_buffer := c'.recv_buffer
      reports := c'.reports } ∧
    c'.recv.urgent.val = max c.recv.urgent.val up ∧
    c'.recv_cold.consumed.val = c.recv.next.val ∧
    c'.recv_cold.urgent_signaled =
      ((decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) ||
        c.recv_cold.urgent_signaled) ∧
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
    c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
    c'.recv.next.val = c.recv.next.val + min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    c'.recv_buffer.len.val = min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    RingWf lwB c'.recv_buffer ∧
    (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
    (∀ j, j < min sg.text.val (c.recv.edge.val - c.recv.next.val) →
      ringByteAt lwB c'.recv_buffer j = UInt8.ofNat (bytes.val.getD (sg.at.val + j) 0#u8).val) ∧
    ((c'.recv.unacknowledged = c.recv.unacknowledged ∧ c'.timers.ack = c.timers.ack) ∨
      c'.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.persist = c.timers.persist ∧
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
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hseq_lt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by omega
  have hlen0v : c.recv_buffer.len.val = 0 := by rw [hbuf0]; rfl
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
  have e_early : c1.early = c.early := by rw [hc1eq]
  have e_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
  have e_next : c1.recv.next = c.recv.next := by rw [hc1eq]
  have e_edge : c1.recv.edge = c.recv.edge := by rw [hc1eq]
  have e_ack : c1.ack_owed = c.ack_owed := by rw [hc1eq]
  have e_timers : c1.timers = c.timers := by rw [hc1eq]
  have e_unack : c1.recv.unacknowledged = c.recv.unacknowledged := by rw [hc1eq]
  have hcons1' : c1.recv_cold.consumed.val = c.recv.next.val := by
    rw [hcons1, hlen0v, hfin0]; rfl
  have hnotLim : ∀ n : U64, n.val ≤ c.recv.edge.val → ¬ (n >= seq.LIMIT) := by
    intro n hn hge
    have : seq.LIMIT.val ≤ n.val := hge
    omega
  have hsig1' : c1.recv_cold.urgent_signaled =
      ((decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) ||
        c.recv_cold.urgent_signaled) := by
    rw [hsig1, hlen0v, hfin0]; rfl
  -- The urgent report `note_urgent` queued, if any.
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
  rcases hfinOk with hfin | ⟨hfin, hout, htextZ⟩
  · simp only [TcpLayerArrive.has_fin, hfin, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      bind_ok] at h
    by_cases htx : 0 < sg.text.val
    · have htx' : (sg.text > 0#usize) := htx
      simp only [htx', decide_true, ↓reduceIte] at h
      obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c1
      change win.val = c1.recv.edge.val - c1.recv.next.val at hwinv
      rw [e_edge, e_next] at hwinv
      rw [hwin, bind_ok] at h
      by_cases hw : 0 < c.recv.edge.val - c.recv.next.val
      · have hw' : win > 0#u64 := by show (0#u64).val < win.val; rw [hwinv]; exact hw
        simp only [hw', ↓reduceIte] at h
        obtain ⟨whole, c3, htake, heq, hn3, hl3, hwf3, hcap3, -, hnew3, hun3, hao3, hrt3, -,
          hper3, -⟩ := take_text_at_next_empty lwB c1 sg bytes (by rw [e_early]; exact hearly)
            (by rw [e_buf]; exact hwf) (by rw [e_buf, e_edge, e_next]; exact hroom)
            (by rw [e_edge, e_next]; exact hle) (by rw [e_edge]; exact hedge) htx hfit
        rw [e_next] at htake
        rw [htake, bind_ok] at h
        have hlim3 : ¬ (c3.recv.next >= seq.LIMIT) :=
          hnotLim _ (by rw [hn3, e_edge, e_next]; omega)
        simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          hlim3] at h
        obtain rfl := ok_inj h
        have hrep3 : c3.reports = c1.reports := by rw [heq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [heq, hc1eq]
        · rw [heq]; exact hurg1
        · rw [heq]; exact hcons1'
        · rw [heq]; exact hsig1'
        · rw [heq]; exact hts1
        · rw [heq]; exact hef1
        · rw [hn3, e_edge, e_next]
        · rw [hl3, e_buf, e_edge, e_next, hlen0v, Nat.zero_add]
        · rw [hcap3, e_buf]
        · intro j hj
          have := hnew3 j (by rw [e_edge, e_next]; exact hj)
          rw [e_buf, hlen0v, Nat.zero_add] at this
          exact this
        · right; rw [hun3, e_unack]
        · intro ha; exact hao3 (by rw [e_ack]; exact ha)
        · rw [hrt3, e_timers]
        · rw [hper3, e_timers]
        · intro hn; rw [hrep3]; exact hrep1 hn
        · intro hn; rw [hrep3]; exact hrep2 hn
      · have hw' : ¬ (win > 0#u64) := by
          show ¬ ((0#u64).val < win.val); rw [hwinv]; exact hw
        simp only [hw', ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_and,
          Bool.false_eq_true] at h
        have hlim0 : ¬ (c1.recv.next >= seq.LIMIT) := hnotLim _ (by rw [e_next]; exact hle)
        simp only [hlim0, ↓reduceIte] at h
        obtain rfl := ok_inj h
        have hk0 : min sg.text.val (c.recv.edge.val - c.recv.next.val) = 0 := by omega
        rw [hk0]
        refine ⟨by rw [hc1eq], hurg1, hcons1', hsig1', hts1, hef1, by rw [e_next, Nat.add_zero],
          by rw [e_buf, hlen0v],
          by rw [e_buf]; exact hwf, by rw [e_buf], fun j hj => absurd hj (Nat.not_lt_zero _),
          Or.inl ⟨e_unack, by rw [e_timers]⟩, fun ha => by rw [e_ack]; exact ha,
          by rw [e_timers], by rw [e_timers], hrep1, hrep2⟩
    · -- No text: only the urgent pointer and its signal move.
      have htx' : ¬ (sg.text > 0#usize) := htx
      have hcn : (c.incarnation.recv.next = c1.incarnation.recv.next) = True := eq_true e_next.symm
      have hc1' : ({ c1 with incarnation.ack_owed := c1.incarnation.ack_owed } : conn.Conn B E) =
          c1 := rfl
      simp only [htx', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcn, bind_ok,
        uncurry_apply_pair, hc1'] at h
      have hlim1 : ¬ (c1.recv.next >= seq.LIMIT) := hnotLim _ (by rw [e_next]; exact hle)
      simp only [hlim1, ↓reduceIte] at h
      obtain rfl := ok_inj h
      have hk0 : min sg.text.val (c.recv.edge.val - c.recv.next.val) = 0 := by omega
      rw [hk0]
      refine ⟨by rw [hc1eq], hurg1, hcons1', hsig1', hts1, hef1, by rw [e_next, Nat.add_zero],
        by rw [e_buf, hlen0v],
        by rw [e_buf]; exact hwf, by rw [e_buf], fun j hj => absurd hj (Nat.not_lt_zero _),
        Or.inl ⟨e_unack, by rw [e_timers]⟩, fun ha => by rw [e_ack]; exact ha,
        by rw [e_timers], by rw [e_timers], hrep1, hrep2⟩
  · simp only [TcpLayerArrive.has_fin, hfin, Bool.true_and] at h
    -- A FIN past the window is not held: `hold_fin` keeps the row.
    have holdKeep : ∀ (y y' : conn.Conn B E) (at_ : U64), y.early.len = 0#usize →
        arrive.Conn.hold_fin bR bM eR eM y at_ = ok y' → y' = y := by
      intro y y' at_ hy hrun
      rcases TcpLayerTier1.hold_fin_cases bR bM eR eM y y' at_ hrun with same | ⟨_, n, -, pos0, le0⟩ |
        ⟨n, _, -, -, lt0⟩
      · exact same
      · rw [hy] at le0
        have : (0#usize : Usize).val = 0 := rfl
        omega
      · rw [hy] at lt0
        have : (0#usize : Usize).val = 0 := rfl
        omega
    have hc1early : c1.early.len = 0#usize := by rw [e_early]; exact hearly
    have hc1fin : c1.incarnation.recv.fin = false := by rw [hc1eq]; exact hfin0
    by_cases htx : 0 < sg.text.val
    · have htx' : (sg.text > 0#usize) := htx
      simp only [htx', decide_true, ↓reduceIte] at h
      obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c1
      change win.val = c1.recv.edge.val - c1.recv.next.val at hwinv
      rw [e_edge, e_next] at hwinv
      rw [hwin, bind_ok] at h
      by_cases hw : 0 < c.recv.edge.val - c.recv.next.val
      · have hw' : win > 0#u64 := by show (0#u64).val < win.val; rw [hwinv]; exact hw
        simp only [hw', ↓reduceIte] at h
        obtain ⟨whole, c3, htake, heq, hn3, hl3, hwf3, hcap3, -, hnew3, hun3, hao3, hrt3, -,
          hper3, -, hwhole⟩ := take_text_at_next_empty lwB c1 sg bytes
            (by rw [e_early]; exact hearly) (by rw [e_buf]; exact hwf)
            (by rw [e_buf, e_edge, e_next]; exact hroom) (by rw [e_edge, e_next]; exact hle)
            (by rw [e_edge]; exact hedge) htx hfit
        rw [e_next] at htake
        rw [htake, bind_ok] at h
        have hc3early : c3.early.len = 0#usize := by rw [heq]; exact hc1early
        have hrep3 : c3.reports = c1.reports := by rw [heq]
        by_cases hall : min sg.text.val (c.recv.edge.val - c.recv.next.val) = sg.text.val
        · -- The text fills the window exactly: the FIN is just past it, the ACK owed.
          have hw1 : whole = true := hwhole.mpr (by rw [e_edge, e_next]; exact hall)
          have hcond : (c3.incarnation.recv.fin || decide (c3.incarnation.recv.next <
              c3.incarnation.recv.edge)) = false := by
            have he : c3.incarnation.recv.edge = c.incarnation.recv.edge := by
              rw [heq]; exact e_edge
            have hf3 : c3.incarnation.recv.fin = false := by rw [heq]; exact hc1fin
            simp only [hf3, Bool.false_or, decide_eq_false_iff_not]
            show ¬ (c3.incarnation.recv.next.val < c3.incarnation.recv.edge.val)
            rw [he]
            show ¬ (c3.recv.next.val < c.recv.edge.val)
            rw [hn3, e_edge, e_next]; omega
          simp only [bind_ok, uncurry_apply_pair, hw1, hcond, Bool.false_eq_true, ↓reduceIte,
            Bool.and_self] at h
          have hlim3 : ¬ (c3.incarnation.recv.next >= seq.LIMIT) :=
            hnotLim _ (by show c3.recv.next.val ≤ _; rw [hn3, e_edge, e_next]; omega)
          simp only [bind_ok, hlim3, ↓reduceIte] at h
          obtain rfl := ok_inj h
          refine ⟨by rw [heq, hc1eq], by rw [heq]; exact hurg1, by rw [heq]; exact hcons1',
            by rw [heq]; exact hsig1', by rw [heq]; exact hts1, by rw [heq]; exact hef1,
            by show c3.recv.next.val = _; rw [hn3, e_edge, e_next],
            by show c3.recv_buffer.len.val = _; rw [hl3, e_buf, e_edge, e_next, hlen0v, Nat.zero_add],
            hwf3, by show (lwB.view c3.recv_buffer.storage).length = _; rw [hcap3, e_buf],
            fun j hj => ?_, Or.inr (by show c3.recv.unacknowledged = _; rw [hun3, e_unack]),
            fun _ => rfl, by show c3.timers.retransmit = _; rw [hrt3, e_timers],
            by show c3.timers.persist = _; rw [hper3, e_timers], fun hn => ?_, fun hn => ?_⟩
          · have := hnew3 j (by rw [e_edge, e_next]; exact hj)
            rw [e_buf, hlen0v, Nat.zero_add] at this
            exact this
          · show c3.reports = { c.reports with
              urgent := true, urgent_remaining := c3.reports.urgent_remaining, pending := true } ∧
              c3.reports.urgent_remaining.val = _
            rw [hrep3]; exact hrep1 hn
          · show c3.reports = c.reports
            rw [hrep3]; exact hrep2 hn
        · -- Part of the text is outside the window: the FIN is not held.
          have hw0 : whole = false := by
            cases hwh : whole
            · rfl
            · exact absurd (by have := hwhole.mp hwh; rw [e_edge, e_next] at this; exact this) hall
          simp only [bind_ok, uncurry_apply_pair, hw0, Bool.false_eq_true, ↓reduceIte, lift] at h
          obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
          obtain ⟨i2, -, hc4⟩ := bind_ok_inv hc4
          rw [holdKeep c3 c4 i2 hc3early hc4] at h
          have hlim3 : ¬ (c3.recv.next >= seq.LIMIT) :=
            hnotLim _ (by rw [hn3, e_edge, e_next]; omega)
          simp only [hlim3, ↓reduceIte] at h
          obtain rfl := ok_inj h
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [heq, hc1eq]
          · rw [heq]; exact hurg1
          · rw [heq]; exact hcons1'
          · rw [heq]; exact hsig1'
          · rw [heq]; exact hts1
          · rw [heq]; exact hef1
          · rw [hn3, e_edge, e_next]
          · rw [hl3, e_buf, e_edge, e_next, hlen0v, Nat.zero_add]
          · rw [hcap3, e_buf]
          · intro j hj
            have := hnew3 j (by rw [e_edge, e_next]; exact hj)
            rw [e_buf, hlen0v, Nat.zero_add] at this
            exact this
          · right; rw [hun3, e_unack]
          · intro ha; exact hao3 (by rw [e_ack]; exact ha)
          · rw [hrt3, e_timers]
          · rw [hper3, e_timers]
          · intro hn; rw [hrep3]; exact hrep1 hn
          · intro hn; rw [hrep3]; exact hrep2 hn
      · -- A zero window takes none of the text, and the FIN is not held.
        have hw' : ¬ (win > 0#u64) := by
          show ¬ ((0#u64).val < win.val); rw [hwinv]; exact hw
        simp only [hw', ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true, lift] at h
        obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
        obtain ⟨i2, -, hc4⟩ := bind_ok_inv hc4
        rw [holdKeep c1 c4 i2 hc1early hc4] at h
        have hlim0 : ¬ (c1.recv.next >= seq.LIMIT) := hnotLim _ (by rw [e_next]; exact hle)
        simp only [hlim0, ↓reduceIte] at h
        obtain rfl := ok_inj h
        have hk0 : min sg.text.val (c.recv.edge.val - c.recv.next.val) = 0 := by omega
        rw [hk0]
        refine ⟨by rw [hc1eq], hurg1, hcons1', hsig1', hts1, hef1, by rw [e_next, Nat.add_zero],
          by rw [e_buf, hlen0v],
          by rw [e_buf]; exact hwf, by rw [e_buf], fun j hj => absurd hj (Nat.not_lt_zero _),
          Or.inl ⟨e_unack, by rw [e_timers]⟩, fun ha => by rw [e_ack]; exact ha,
          by rw [e_timers], by rw [e_timers], hrep1, hrep2⟩
    · -- No text on a zero window: the FIN is next but outside it, the ACK owed.
      have htx' : ¬ (sg.text > 0#usize) := htx
      have hzero : c.recv.edge.val = c.recv.next.val := htextZ.resolve_left htx
      have hcn : (c.incarnation.recv.next = c1.incarnation.recv.next) = True := eq_true e_next.symm
      have hc1' : ({ c1 with incarnation.ack_owed := c1.incarnation.ack_owed } : conn.Conn B E) =
          c1 := rfl
      simp only [htx', decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcn, bind_ok,
        uncurry_apply_pair, hc1', Bool.true_and, Bool.and_true] at h
      have hcond : (c1.incarnation.recv.fin || decide (c1.incarnation.recv.next <
          c1.incarnation.recv.edge)) = false := by
        simp only [hc1fin, Bool.false_or, decide_eq_false_iff_not]
        show ¬ (c1.recv.next.val < c1.recv.edge.val)
        rw [e_next, e_edge]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
      have hlim1 : ¬ ((({ c1 with incarnation.ack_owed := true } : conn.Conn B E)).recv.next >=
          seq.LIMIT) := hnotLim _ (by show c1.recv.next.val ≤ _; rw [e_next]; exact hle)
      have hlim1' : ¬ (c1.recv.next >= seq.LIMIT) := hnotLim _ (by rw [e_next]; exact hle)
      have hlim1'' : ¬ (c1.incarnation.recv.next >= seq.LIMIT) := hlim1'
      simp only [hlim1, hlim1', hlim1'', ↓reduceIte] at h
      obtain rfl := ok_inj h
      have hk0 : min sg.text.val (c.recv.edge.val - c.recv.next.val) = 0 := by omega
      rw [hk0]
      refine ⟨by rw [hc1eq], hurg1, hcons1', hsig1', hts1, hef1,
        by show c1.recv.next.val = _; rw [e_next, Nat.add_zero],
        by show c1.recv_buffer.len.val = _; rw [e_buf, hlen0v],
        by show RingWf lwB c1.recv_buffer; rw [e_buf]; exact hwf,
        by show (lwB.view c1.recv_buffer.storage).length = _; rw [e_buf],
        fun j hj => absurd hj (Nat.not_lt_zero _),
        Or.inl ⟨e_unack, by show c1.timers.ack = _; rw [e_timers]⟩, fun _ => rfl,
        by show c1.timers.retransmit = _; rw [e_timers],
        by show c1.timers.persist = _; rw [e_timers], hrep1, hrep2⟩

/-- `arrive_text` on the ESTABLISHED row a `<SYN,ACK>` leaves (RCV.NXT =
SEG.SEQ + 1, no held runs, no peer FIN) for a segment with FIN and no URG whose
text and FIN fit the window: the text is appended and RCV.NXT passes it and the
FIN; CLOSE-WAIT (RFC 9293 section 3.10.7.4, seventh and eighth checks). -/
theorem arrive_text_synAck_finIn (lwB : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hst : c.incarnation.state = .Established) (hearly : c.early.len = 0#usize)
    (hfin0 : c.incarnation.recv.fin = false)
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hwf : RingWf lwB c.recv_buffer)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hin : sg.text.val < c.recv.edge.val - c.recv.next.val)
    (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hfit : sg.at.val + sg.text.val ≤ bytes.length)
    (h : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c') :
    c' = { c with
      changed := true
      incarnation.ack_owed := true
      incarnation.timers := c'.timers
      incarnation.cold_mask := c'.cold_mask
      incarnation.state := .CloseWait
      incarnation.recv := { c.recv with
        next := c'.recv.next, unacknowledged := c'.recv.unacknowledged, fin := true }
      incarnation.keep_alive_at := c'.keep_alive_at
      incarnation.user_timeout_at := c'.user_timeout_at
      recv_buffer := c'.recv_buffer
      early := { c.early with len := 0#usize, dropped := 0#u64 } } ∧
    c'.recv.next.val = c.recv.next.val + sg.text.val + 1 ∧
    c'.recv_buffer.len.val = c.recv_buffer.len.val + sg.text.val ∧
    RingWf lwB c'.recv_buffer ∧
    (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
    (∀ j, j < sg.text.val →
      ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + j) =
        UInt8.ofNat (bytes.val.getD (sg.at.val + j) 0#u8).val) ∧
    ((c'.recv.unacknowledged = c.recv.unacknowledged ∧ c'.timers.ack = c.timers.ack) ∨
      c'.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    c'.timers.retransmit = c.timers.retransmit ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hseq_lt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by omega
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
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok, sameState,
    TcpLayerArrive.has_fin, hfin, Bool.true_and] at h
  by_cases htx : 0 < sg.text.val
  · have htx' : (sg.text > 0#usize) := htx
    simp only [htx', decide_true, ↓reduceIte] at h
    obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
    change win.val = c.recv.edge.val - c.recv.next.val at hwinv
    rw [hwin, bind_ok] at h
    have hw' : win > 0#u64 := by
      show (0#u64).val < win.val
      rw [hwinv]
      have h0 : (0#u64 : U64).val = 0 := rfl
      omega
    simp only [hw', ↓reduceIte] at h
    obtain ⟨whole, c3, htake, heq, hn3, hl3, hwf3, hcap3, -, hnew3, hun3, -, hrt3, -,
      -, -, hwhole⟩ := take_text_at_next_empty lwB c sg bytes hearly hwf hroom
        (by omega) hedge htx hfit
    rw [htake, bind_ok] at h
    have hw1 : whole = true := hwhole.mpr hmin
    have hc3fin : c3.incarnation.recv.fin = false := by rw [heq]; exact hfin0
    have hc3st : c3.incarnation.state = .Established := by rw [heq]; exact hst
    have hcond : (c3.incarnation.recv.fin || decide (c3.incarnation.recv.next <
        c3.incarnation.recv.edge)) = true := by
      have he : c3.incarnation.recv.edge = c.incarnation.recv.edge := by rw [heq]
      simp only [hc3fin, Bool.false_or, decide_eq_true_eq]
      show c3.incarnation.recv.next.val < c3.incarnation.recv.edge.val
      rw [he]
      show c3.recv.next.val < c.recv.edge.val
      rw [hn3, hmin]; omega
    simp only [bind_ok, uncurry_apply_pair, hw1, hcond, ↓reduceIte] at h
    obtain ⟨c4, hc4, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM c3
      (by show c3.recv.next.val < _; rw [hn3, hmin]; omega)
    rw [hc4, bind_ok] at h
    obtain ⟨heq4, hn4, hrt4, hack4, -, hdef4⟩ := arrive_fin_closeWait hc3st hc3fin
      (by show c3.recv.next.val < _; rw [hn3, hmin]; omega) hc4
    have hlim4 : ¬ (c4.recv.next >= seq.LIMIT) := by
      intro hge
      have : seq.LIMIT.val ≤ c4.recv.next.val := hge
      rw [hn4, hn3, hmin] at this
      omega
    simp only [hlim4, ↓reduceIte] at h
    obtain rfl := ok_inj h
    refine ⟨?_, by rw [hn4, hn3, hmin], ?_, ?_, ?_, ?_, ?_, by rw [hrt4, hrt3], ?_⟩
    · rw [heq4, heq]
    · show (c4.recv_buffer.len.val) = _
      rw [heq4]; show c3.recv_buffer.len.val = _; rw [hl3, hmin]
    · rw [heq4]; exact hwf3
    · rw [heq4]; exact hcap3
    · intro j hj
      rw [heq4]
      exact hnew3 j (by rw [hmin]; exact hj)
    · right
      rw [heq4]; show c3.recv.unacknowledged = _; exact hun3
    · rw [hdef4, heq]
  · have htx' : ¬ (sg.text > 0#usize) := htx
    have htx0 : sg.text.val = 0 := by omega
    simp only [htx', decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok,
      uncurry_apply_pair] at h
    have hself : ({ c with incarnation.ack_owed := c.incarnation.ack_owed } : conn.Conn B E) = c :=
      rfl
    have hcond : (c.incarnation.recv.fin || decide (c.incarnation.recv.next <
        c.incarnation.recv.edge)) = true := by
      simp only [hfin0, Bool.false_or, decide_eq_true_eq]
      show c.recv.next.val < c.recv.edge.val
      omega
    simp only [hself, hcond, ↓reduceIte] at h
    obtain ⟨c4, hc4, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM c (by omega)
    rw [hc4, bind_ok] at h
    obtain ⟨heq4, hn4, hrt4, hack4, -, hdef4⟩ := arrive_fin_closeWait hst hfin0 (by omega) hc4
    have hlim4 : ¬ (c4.recv.next >= seq.LIMIT) := by
      intro hge
      have : seq.LIMIT.val ≤ c4.recv.next.val := hge
      rw [hn4] at this
      omega
    simp only [hlim4, ↓reduceIte] at h
    obtain rfl := ok_inj h
    refine ⟨?_, by rw [hn4, htx0], ?_, ?_, ?_, ?_, ?_, hrt4, hdef4⟩
    · rw [heq4]
    · rw [heq4, htx0, Nat.add_zero]
    · rw [heq4]; exact hwf
    · rw [heq4]
    · intro j hj; omega
    · left
      rw [heq4]
      exact ⟨rfl, hack4⟩

end

end TcpLayerTopHandshakeSynSentEstTextNative

#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_urg
#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_finIn
