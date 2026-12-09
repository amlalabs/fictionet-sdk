import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec

/-! # What `sent` keeps of the congestion state (`SentPost.congestion_eq`)

`Conn::sent` changes the congestion state in one case: a SYN,ACK that repeats
one already sent (below the old SND.MAX, the first SYN,ACK no longer owed)
caps the window at one SMSS and moves the ECN boundary to the data end
(`TcpEffect.sentHandshakeFields`). Every other segment keeps both. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {lwB : PoolProofs.Lawful bR bM} {c c1 : conn.Conn B E} {b : output.Built} {now end1 : U64}

/-- The plan is a SYN,ACK that repeats one already sent. -/
def RepeatsSynAck (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (pl.flags &&& arrive.ACK) ≠ 0#u8 ∧ (TcpEffect.sentSynFin pl &&& arrive.SYN) ≠ 0#u8 ∧
    pl.seq < c.incarnation.send.max ∧ c.incarnation.send_cold.first_syn_ack ≠ .Owed

theorem SentPost.mss_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss := by
  rw [h.congestion_eq]

theorem SentPost.ssthresh_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.ssthresh = c.incarnation.congestion.ssthresh := by
  rw [h.congestion_eq]

theorem SentPost.recovery_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.recovery = c.incarnation.congestion.recovery := by
  rw [h.congestion_eq]

theorem SentPost.recover_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.recover = c.incarnation.congestion.recover := by
  rw [h.congestion_eq]

theorem SentPost.repair_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.repair = c.incarnation.congestion.repair := by
  rw [h.congestion_eq]

theorem SentPost.duplicate_acks_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.duplicate_acks = c.incarnation.congestion.duplicate_acks := by
  rw [h.congestion_eq]

theorem SentPost.round_end_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.round_end = c.incarnation.congestion.round_end := by
  rw [h.congestion_eq]

theorem SentPost.hystart_eq (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.hystart = c.incarnation.congestion.hystart := by
  rw [h.congestion_eq]

/-- `sent` never raises the window. -/
theorem SentPost.cwnd_le (h : SentPost lwB c c1 b now end1) :
    c1.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.cwnd.val := by
  rw [h.congestion_eq]
  exact TcpEffect.sentHandshakeFields_cwnd_le _ _ _ _

/-- A window of at least one SMSS stays at least one SMSS. -/
theorem SentPost.mss_le_cwnd (h : SentPost lwB c c1 b now end1)
    (floor : c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val) :
    c1.incarnation.congestion.mss.val ≤ c1.incarnation.congestion.cwnd.val := by
  rw [h.congestion_eq]
  exact TcpEffect.sentHandshakeFields_mss_le _ _ _ _ floor

/-- A segment that is not a repeated SYN,ACK keeps the congestion state. -/
theorem SentPost.congestion_kept (h : SentPost lwB c c1 b now end1)
    (ordinary : ¬ RepeatsSynAck c b.plan) :
    c1.incarnation.congestion = c.incarnation.congestion := by
  have e := h.congestion_eq
  rw [TcpEffect.sentHandshakeFields_ordinary _ _ _ _ ordinary] at e
  exact e

/-- `sent` never lowers the ECN boundary. -/
theorem SentPost.ecn_reduced_le (h : SentPost lwB c c1 b now end1) :
    c.incarnation.ecn.reduced_until.val ≤ c1.incarnation.ecn.reduced_until.val := by
  rw [h.ecn_reduced_eq]
  rcases TcpEffect.sentHandshakeFields_cases c b.plan c.incarnation.send.max c1.incarnation.send
    with same | ⟨_, _, _, cap⟩
  · rw [same]
  · rw [cap, TcpEffect.greater_val]; exact Nat.le_max_left _ _

/-- A segment that is not a repeated SYN,ACK keeps the ECN boundary. -/
theorem SentPost.ecn_reduced_kept (h : SentPost lwB c c1 b now end1)
    (ordinary : ¬ RepeatsSynAck c b.plan) :
    c1.incarnation.ecn.reduced_until = c.incarnation.ecn.reduced_until := by
  have e := h.ecn_reduced_eq
  rw [TcpEffect.sentHandshakeFields_ordinary _ _ _ _ ordinary] at e
  exact e

/-- A repeated SYN,ACK caps the window at one SMSS and moves the ECN boundary
to the data end. -/
theorem SentPost.repeat_fields (h : SentPost lwB c c1 b now end1)
    (repeated : RepeatsSynAck c b.plan) :
    c1.incarnation.congestion.cwnd =
        TcpEffect.lesser c.incarnation.congestion.cwnd c.incarnation.congestion.mss ∧
      c1.incarnation.ecn.reduced_until =
        TcpEffect.greater c.incarnation.ecn.reduced_until
          (TcpLayerTier1.eceDataEnd c1.incarnation.send) := by
  have fields : TcpEffect.sentHandshakeFields c b.plan c.incarnation.send.max c1.incarnation.send =
      (TcpEffect.lesser c.incarnation.congestion.cwnd c.incarnation.congestion.mss,
        TcpEffect.greater c.incarnation.ecn.reduced_until
          (TcpLayerTier1.eceDataEnd c1.incarnation.send)) := by
    rw [TcpEffect.sentHandshakeFields_eq]
    exact ite_eq_left repeated
  refine ⟨?_, ?_⟩
  · rw [h.congestion_eq, fields]
  · rw [h.ecn_reduced_eq, fields]

end TcpLayerTopTimersRowEmitResidual
