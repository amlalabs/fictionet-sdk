import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix

/-! # What `Conn::sent` leaves in the keep-alive and resend fields

Each lemma reads the runs of `sent`'s steps (`sent_walk_prefix`) through their frames. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

open Classical in
/-- `output.Conn.sent` writes `last_keep_alive` only for a keep-alive while the idle timers run
(`alive.rs::idle_sent`): the send time then, else the row's value. -/
theorem sent_last_keep_alive {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    c1.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.una.val ∧
        built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false) then now
      else c.incarnation.last_keep_alive := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ _ _ _ _ _ lastKeepAlive _ _ _ _ _ _ _ _ _ _
    retransRun controlRun tailRun _
  rw [← lastKeepAlive, sent_tail_frame tailRun, sent_control_frame controlRun,
    sent_retrans_frame retransRun, shape5, shape4, shape3]

/-- `output.Conn.sent` leaves a keep-alive owed only when it was owed before and the segment is
not a keep-alive going while the idle timers run (`alive.rs::idle_sent` clears it then). -/
theorem sent_keep_alive_owed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (howed : c1.incarnation.keep_alive_owed = .Owed) :
    c.incarnation.keep_alive_owed = .Owed ∧
      ¬ (c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.una.val ∧
        built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false)) := by
  revert howed
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ _ _ _ owedKept idleFields _ _ _ _ _ _ _ _ _ _ _
    retransRun controlRun tailRun _
  have chain : c1.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed := by
    rw [sent_tail_frame tailRun, sent_control_frame controlRun, sent_retrans_frame retransRun,
      shape5, shape4, shape3]
  intro howed
  have e2 : self2.incarnation.keep_alive_owed = .Owed := chain.symm.trans howed
  rcases owedKept with same | ⟨_, cleared⟩
  · refine ⟨same.symm.trans e2, ?_⟩
    rintro ⟨hon, hka⟩
    have hno := ((idleFields hon).1.1 hka).1
    rw [e2] at hno
    cases hno
  · rw [e2] at cleared
    cases cleared

/-- A send after which the first unacknowledged segment is still owed again (`resend =
First`): it was owed before, the segment sent was an empty ACK (`Conn::resend_waits`, so
`Conn::resent` did not run), and HighRxt is as it was. -/
private theorem sent_first_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    (c1.incarnation.resend = .First →
      c.incarnation.resend = .First ∧ c1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
      built.plan.flags = arrive.ACK ∧ built.plan.text = 0#u64) ∧
    (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
      c.incarnation.resend = .First → c1.incarnation.resend = .First) := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 hs1_no hs1_resend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    retransRun controlRun tailRun _
  have c1_res : c1.incarnation.resend = self1.incarnation.resend := by
    rw [sent_tail_frame tailRun, sent_control_frame controlRun, sent_retrans_frame retransRun,
      shape5, shape4, shape3, shape2]
  have c1_rxt : c1.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
    have tail : c1.incarnation.send_cold = self7.incarnation.send_cold := by
      rw [sent_tail_frame tailRun]
    have start : self5.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
      rw [shape5, shape4, shape3, shape2]
    rw [tail, (sent_control_kept controlRun).1, (sent_retrans_cold_fields retransRun).1, start]
  refine ⟨?_, fun text waits first => c1_res.trans (hs1_no.2 text waits first)⟩
  intro hf
  rw [c1_res] at hf
  rw [c1_rxt]
  rcases hs1_resend with ⟨kept, rxt, -, ack, t0⟩ | ⟨hno, hfirst, hlost, -⟩
  · exact ⟨kept ▸ hf, rxt, ack, t0⟩
  · exfalso
    cases hc : c.incarnation.resend with
    | No => rw [hno hc] at hf; cases hf
    | First => rw [hfirst hc] at hf; cases hf
    | Lost =>
      rcases hlost hc with h0 | ⟨h0, -⟩ <;> rw [h0] at hf <;> cases hf

theorem sent_first_kept {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1) :
    c1.incarnation.resend = .First →
      c.incarnation.resend = .First ∧ c1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
      built.plan.flags = arrive.ACK ∧ built.plan.text = 0#u64 :=
  (sent_first_frame iR iM eR eM now c c1 built run).1

/-- Sending an empty segment under the native wait guard keeps the first retransmission owed. -/
theorem sent_keeps_first {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (text : built.plan.text = 0#u64)
    (waits : output.Conn.resend_waits iR iM eR eM c built.plan = ok true)
    (first : c.incarnation.resend = .First) :
    c1.incarnation.resend = .First :=
  (sent_first_frame iR iM eR eM now c c1 built run).2 text waits first

/-- A pure owed ACK leaves the first fast retransmission pending. -/
theorem sent_owed_ack_keeps_first_fast {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row after : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM row built now = ok after)
    (state : row.incarnation.state = .Established ∨ row.incarnation.state = .FinWait1 ∨
      row.incarnation.state = .FinWait2 ∨ row.incarnation.state = .CloseWait ∨
      row.incarnation.state = .Closing ∨ row.incarnation.state = .LastAck)
    (fast : row.incarnation.congestion.recovery = .Fast)
    (first : row.incarnation.resend = .First)
    (text : built.plan.text = 0#u64) (ack : built.plan.flags = arrive.ACK)
    (sequence : built.plan.seq = TcpEffect.emptySeqOf row.incarnation.send) (owed : row.incarnation.ack_owed = true) :
    after.incarnation.resend = .First :=
  sent_keeps_first iR iM eR eM now row after built run text
    (resend_waits_first_fast iR iM eR eM row built.plan state fast first ack sequence owed) first

/-- HighRxt after a send: the end of the resent text when a resend with text went below
SND.MAX, and kept otherwise. -/
theorem sent_rxt_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    (c1.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
        (built.plan.text = 0#u64 ∨ c.incarnation.send.max.val ≤ built.plan.seq.val ∨
          c.incarnation.resend = .No)) ∨
      (c1.incarnation.send_cold.rxt.val = built.plan.seq.val + built.plan.text.val ∧
        built.plan.seq.val < c.incarnation.send.max.val ∧ built.plan.text ≠ 0#u64 ∧
        c.incarnation.resend ≠ .No) := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ hs1_resend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    retransRun controlRun tailRun _
  have c1_res : c1.incarnation.resend = self1.incarnation.resend := by
    rw [sent_tail_frame tailRun, sent_control_frame controlRun, sent_retrans_frame retransRun,
      shape5, shape4, shape3, shape2]
  have c1_rxt : c1.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
    have tail : c1.incarnation.send_cold = self7.incarnation.send_cold := by
      rw [sent_tail_frame tailRun]
    have start : self5.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
      rw [shape5, shape4, shape3, shape2]
    rw [tail, (sent_control_kept controlRun).1, (sent_retrans_cold_fields retransRun).1, start]
  rcases hs1_resend with ⟨_, rxt, -, -, t0⟩ | ⟨-, -, -, hr⟩
  · exact Or.inl ⟨c1_rxt.trans rxt, Or.inl t0⟩
  · rcases hr with ⟨e, why⟩ | ⟨v, sl, t, n⟩
    · exact Or.inl ⟨c1_rxt.trans e, why⟩
    · exact Or.inr ⟨by rw [c1_rxt]; exact v, sl, t, n⟩

#print axioms sent_last_keep_alive
#print axioms sent_keep_alive_owed
#print axioms sent_first_kept
#print axioms sent_keeps_first
#print axioms sent_owed_ack_keeps_first_fast
#print axioms sent_rxt_frame

end TcpLayerTopTimersBurstSent
