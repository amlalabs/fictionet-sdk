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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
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

/-- `arrive_text_synAck_finPast` for nonempty text. -/
theorem arrive_text_synAck_finOut (lwB : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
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
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hout : c.recv.edge.val - c.recv.next.val ≤ sg.text.val)
    (hfit : sg.at.val + sg.text.val ≤ bytes.length) (htext : 0 < sg.text.val)
    (h : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c') :
    c' = { c with
      changed := c'.changed
      incarnation.ack_owed := c'.ack_owed
      incarnation.timers := c'.timers
      incarnation.recv := { c.recv with
        next := c'.recv.next, unacknowledged := c'.recv.unacknowledged }
      recv_buffer := c'.recv_buffer } ∧
    c'.recv.next.val = c.recv.next.val + min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    c'.recv_buffer.len.val =
      c.recv_buffer.len.val + min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    RingWf lwB c'.recv_buffer ∧
    (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
    (∀ k, k < c.recv_buffer.len.val →
      ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
    (∀ j, j < min sg.text.val (c.recv.edge.val - c.recv.next.val) →
      ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + j) =
        UInt8.ofNat (bytes.val.getD (sg.at.val + j) 0#u8).val) ∧
    ((c'.recv.unacknowledged = c.recv.unacknowledged ∧ c'.timers.ack = c.timers.ack) ∨
      c'.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.persist = c.timers.persist :=
  arrive_text_synAck_finPast lwB hst hearly hfin0 hnext hsyn hurg hfin hwf hroom hle hedge hout hfit
    (Or.inl htext) h

/-- `arrive_text_synAck_urg` for a segment with URG and no text and no FIN:
only the urgent pointer and its signal move (RFC 9293 section 3.10.7.4, sixth
check). -/
theorem arrive_text_synAck_urg0 {c c' : conn.Conn B E}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hst : c.incarnation.state = .Established)
    (hfin0 : c.incarnation.recv.fin = false) (hbuf0 : c.recv_buffer.len = 0#usize)
    (hcap : c.recv_buffer.len.val ≤ Usize.max / 2)
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = true)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (htext : sg.text.val = 0)
    (h : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c') :
    let up : Nat := TcpLayerAcceptable.lifted c.recv.next.val ((sg.seq.val + sg.urgent.val) % 4294967296)
    c' = { c with
      incarnation.cold_mask := c'.cold_mask
      incarnation.recv := { c.recv with urgent := c'.recv.urgent }
      incarnation.recv_cold := c'.recv_cold
      reports := c'.reports } ∧
    c'.recv.urgent.val = max c.recv.urgent.val up ∧
    c'.recv_cold.consumed.val = c.recv.next.val ∧
    c'.recv_cold.urgent_signaled =
      ((decide (c.recv.next.val < up) &&
        ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))) ||
        c.recv_cold.urgent_signaled) ∧
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
    c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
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
  obtain ⟨c1, hc1, hc1eq, hcons1, hurg1, hsig1, hrepT, hrepF⟩ :=
    TcpLayerTopDataRunsMem.arrive_note_urgent_exact_spec bR bM eR eM c sg c.recv.next
      hcap hnext_lt
  obtain ⟨hts1, hef1⟩ := note_urgent_rest c c1 sg c.recv.next hc1
  have e_next : c1.incarnation.recv.next = c.incarnation.recv.next := by rw [hc1eq]
  have e_ack : c1.incarnation.ack_owed = c.incarnation.ack_owed := by rw [hc1eq]
  have hc1' : ({ c1 with incarnation.ack_owed := c1.incarnation.ack_owed } : conn.Conn B E) = c1 :=
    rfl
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
  have hcondU : ((true && true) && decide (¬ c.incarnation.recv.fin = true)) = true := by
    simp [hfin0]
  simp only [hcondU, ↓reduceIte, sameState] at h
  rw [hc1, bind_ok] at h
  have htx : ¬ (sg.text > 0#usize) := by
    show ¬ ((0#usize).val < sg.text.val); rw [htext]; exact Nat.lt_irrefl _
  have hcondT : (true && decide (sg.text > 0#usize)) = false := by simp [htx]
  have hcn : (c.incarnation.recv.next = c1.incarnation.recv.next) = True := eq_true e_next.symm
  simp only [hcondT, Bool.false_eq_true, ↓reduceIte, hcn, bind_ok, uncurry_apply_pair,
    TcpLayerArrive.has_fin, hfin, Bool.false_and, hc1'] at h
  have hlim1 : ¬ (c1.recv.next >= seq.LIMIT) := by
    intro hge
    have : seq.LIMIT.val ≤ c1.recv.next.val := hge
    rw [show c1.recv.next = c.recv.next from e_next] at this
    omega
  simp only [hlim1, ↓reduceIte] at h
  obtain rfl := ok_inj h
  refine ⟨by rw [hc1eq], hurg1, ?_, ?_, hts1, hef1, ?_, ?_⟩
  · rw [hcons1, hlen0v, hfin0]; rfl
  · rw [hsig1, hlen0v, hfin0]; rfl
  · intro hn
    obtain ⟨r1, r2⟩ := hrepT (by rw [hlen0v, hfin0]; exact hn)
    exact ⟨r1, by rw [r2, hlen0v, hfin0]; rfl⟩
  · intro hn
    exact hrepF (by rw [hlen0v, hfin0]; exact hn)

end

end TcpLayerTopHandshakeSynSentEstTextNative

#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_urg0
#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_finOut
