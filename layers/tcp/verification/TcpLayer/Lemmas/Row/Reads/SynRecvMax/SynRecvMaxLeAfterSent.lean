import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopRowReads

set_option autoImplicit false

namespace TcpLayerTopRowReadsSynRecvMax

section send
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## The send of a SYN-RECEIVED row -/

private theorem plan_ack_shape {row : conn.Conn B E} {o : Option output.Plan}
    (h : output.Conn.plan_ack iR iM eR eM row = ok o) :
    ∀ q, o = some q → q.text = 0#u64 ∧ q.flags = arrive.ACK := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
  intro q hq
  split at h
  · rw [← TcpLayerScoreboard.ok_inj h] at hq
    cases hq
    exact ⟨rfl, rfl⟩
  · rw [← TcpLayerScoreboard.ok_inj h] at hq
    cases hq

private theorem ack_no_syn :
    (((arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

private theorem finAck_no_syn :
    ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) =
      false := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

private theorem synAck_no_fin :
    ((((arrive.SYN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) =
      false := by
  unfold arrive.ACK arrive.SYN arrive.FIN; decide

/-- **What `plan_syn_received` plans** (`layers/tcp/src/output.rs`): the SYN,ACK at ISS
while SND.NXT = ISS, else the queued FIN,ACK at SND.NXT, else an owed ACK at SND.MAX;
none carries text, and only the SYN,ACK carries SYN: it goes only at SND.NXT = ISS
and carries no FIN. -/
theorem plan_synRecv_shape {row : conn.Conn B E} {pl : output.Plan}
    (hst : row.incarnation.state = .SynReceived)
    (h : output.Conn.plan iR iM eR eM row = ok (.Segment pl)) :
    pl.text = 0#u64 ∧
      ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        pl.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false) := by
  unfold output.Conn.plan at h
  rw [hst] at h
  simp only at h
  unfold output.Conn.plan_syn_received at h
  -- an owed ACK alone, through `segment_or_nothing`
  have ackCase : ∀ (r : conn.Conn B E) (o : Option output.Plan),
      output.Conn.plan_ack iR iM eR eM r = ok o → output.segment_or_nothing o = ok (.Segment pl) →
      pl.text = 0#u64 ∧
        ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
          pl.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
          (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false) := by
    intro r o ho hs
    cases o with
    | none => simp only [output.segment_or_nothing] at hs; cases TcpLayerScoreboard.ok_inj hs
    | some q =>
      simp only [output.segment_or_nothing] at hs
      have hq := output.Planned.Segment.inj (TcpLayerScoreboard.ok_inj hs)
      subst hq
      obtain ⟨text, flags⟩ := plan_ack_shape iR iM eR eM ho q rfl
      refine ⟨text, fun hsyn => ?_⟩
      rw [flags, ack_no_syn] at hsyn
      cases hsyn
  split at h
  · rename_i hnext
    obtain ⟨i, hi, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hi' : i = arrive.SYN ||| arrive.ACK :=
      (TcpLayerScoreboard.ok_inj (show (ok (arrive.SYN ||| arrive.ACK) : Result U8) = ok i from hi)).symm
    subst hi'
    obtain ⟨o, ho, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    unfold output.Conn.plan_syn at ho
    rw [ite_eq_left hnext] at ho
    obtain rfl := TcpLayerScoreboard.ok_inj ho
    simp only [output.segment_or_nothing] at h
    have hq := output.Planned.Segment.inj (TcpLayerScoreboard.ok_inj h)
    subst hq
    exact ⟨rfl, fun _ => ⟨rfl, hnext, synAck_no_fin⟩⟩
  · obtain ⟨⟨_, _⟩, -, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · split at h
      · obtain ⟨i, hi, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        have hq := output.Planned.Segment.inj (TcpLayerScoreboard.ok_inj h)
        subst hq
        have hi' : i = arrive.FIN ||| arrive.ACK :=
          (TcpLayerScoreboard.ok_inj (show (ok (arrive.FIN ||| arrive.ACK) : Result U8) = ok i from hi)).symm
        subst hi'
        refine ⟨rfl, fun hsyn => ?_⟩
        rw [finAck_no_syn] at hsyn
        cases hsyn
      · obtain ⟨o, ho, h⟩ := TcpLayerScoreboard.bind_ok_inv h
        exact ackCase _ o ho h
    · obtain ⟨o, ho, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      exact ackCase _ o ho h

/-- **`synrecv_max` over `output.Conn.sent`.** The send of a SYN-RECEIVED row whose
plan carries no text and puts any SYN at ISS (`plan_synRecv_shape`), with
SEG.SEQ <= SND.MAX (`PlanFacts.seq_le_max`), raises SND.MAX at most to ISS + 1
(`SentCursor.max_val`); a FIN,ACK leaves SYN-RECEIVED in the same step (`leaves`,
`after_fin_sent`: SYN-RECEIVED becomes FIN-WAIT-1). -/
theorem synRecvMaxLe_after_sent {c c1 : conn.Conn B E} {pl : output.Plan} {endSeq : U64}
    (old : SynRecvMaxLe c)
    (cursor : TcpLayerTopTimersBurstSent.SentCursor c pl c1 endSeq)
    (core : TcpLayerTopTimersRowEmit.SentCorePreserved c c1)
    (text : pl.text = 0#u64)
    (syn : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
      pl.seq = c.incarnation.send.iss)
    (seqLe : pl.seq.val ≤ c.incarnation.send.max.val)
    (leaves : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c1.incarnation.state ≠ .SynReceived) :
    SynRecvMaxLe c1 := by
  intro st1
  have st1' : c1.incarnation.state = .SynReceived := st1
  have st0 : c.incarnation.state = .SynReceived := by
    rcases core.state_step with same | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact same.symm.trans st1'
    · exact absurd (h.symm.trans st1') (by intro e; cases e)
    · exact absurd (h.symm.trans st1') (by intro e; cases e)
    · exact absurd (h.symm.trans st1') (by intro e; cases e)
  have hold : c.incarnation.send.max.val ≤ c.incarnation.send.iss.val + 1 := old st0
  have hfin : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
    cases hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
    · rfl
    · exact absurd st1' (leaves hf)
  have hend := cursor.end_val
  simp only [hfin, Bool.false_eq_true, ↓reduceIte, text] at hend
  show c1.incarnation.send.max.val ≤ c1.incarnation.send.iss.val + 1
  rw [cursor.max_val, core.send_iss_eq]
  have hz : (0#u64 : U64).val = 0 := rfl
  by_cases hs : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
  · rw [ite_eq_left hs] at hend
    have hseq := congrArg UScalar.val (syn hs)
    omega
  · rw [ite_eq_right hs] at hend
    omega

end send

end TcpLayerTopRowReadsSynRecvMax

#print axioms TcpLayerTopRowReadsSynRecvMax.plan_synRecv_shape
#print axioms TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent
