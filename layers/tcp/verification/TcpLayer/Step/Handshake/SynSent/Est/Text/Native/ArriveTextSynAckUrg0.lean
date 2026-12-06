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
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Lemmas.Arrive.Text.SynTextAt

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
  cases (TcpEffect.arrive_text_effect bR bM eR eM c sg bytes c').mp h with
  | @run pos tp _ _ r1 r2 r3 _ liftSeq readSyn htp urgent text finStep limit =>
  have takes : TcpEffect.takesText c.incarnation.state = true := by rw [hst]; rfl
  have htp_eq : tp = c.incarnation.recv.next :=
    TcpLayerSynTextAt.syn_text_at c sg hnext hsyn liftSeq readSyn htp
  subst htp_eq
  have urgentNote : r1 = c1 := by
    cases urgent with
    | noted _ _ _ note => exact ok_inj (note.symm.trans hc1)
    | kept readUrg skip =>
      rw [TcpLayerArrive.has_urg, hurg] at readUrg
      obtain rfl := ok_inj readUrg
      rcases skip with e | e | e
      · cases e
      · exact absurd (takes.symm.trans e) (by decide)
      · exact absurd (hfin0.symm.trans e) (by decide)
  subst urgentNote
  have htx : ¬ (sg.text > 0#usize) := by
    show ¬ ((0#usize).val < sg.text.val); rw [htext]; exact Nat.lt_irrefl _
  have textAtNext : r2 = r1 := by
    cases text with
    | atNext => rfl
    | taken _ text => exact absurd text htx
    | shut _ text => exact absurd text htx
    | away _ _ away => exact absurd e_next.symm away
    | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
  subst textAtNext
  have noFin : r3 = r2 := by
    cases finStep with
    | kept => rfl
    | arrived readFin | acked readFin | held readFin =>
      rw [TcpLayerArrive.has_fin, hfin] at readFin
      exact absurd (ok_inj readFin) (by decide)
  subst noFin
  have hlim1 : ¬ (r3.recv.next >= seq.LIMIT) := by
    intro hge
    have : seq.LIMIT.val ≤ r3.recv.next.val := hge
    rw [show r3.recv.next = c.recv.next from e_next] at this
    omega
  cases limit with
  | reset past _ => exact absurd past hlim1
  | below =>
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
