import TcpLayer.Lemmas.Timers.Burst.Sent.NoText

/-! # A SYN-only send: the row fields a SYN-SENT row reads -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}

/-- **A SYN-only send** (`Conn::sent`) keeps, beside what every send without text keeps
(`sent_noText`), the delayed-ACK timer, the unacknowledged count and RCV.WND, which only an ACK
moves, and the clock of the text sent into a closed window: a SYN is no such text (`sent_zwp`), and
a segment at or above SND.UNA is no empty probe (`sent_probe`). -/
theorem sent_synOnly
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (syn : (built.plan.flags &&& arrive.SYN) ≠ 0#u8)
    (noAck : (built.plan.flags &&& arrive.ACK) = 0#u8)
    (noText : built.plan.text = 0#u64)
    (above : c.incarnation.send.una.val ≤ built.plan.seq.val)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1) :
    c1.incarnation.timers.ack = c.incarnation.timers.ack ∧
    c1.incarnation.recv = c.incarnation.recv ∧
    c1.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since := by
  apply sent_walk_prefix iR iM eR eM now c c1 built run
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ unacked
    retransRun controlRun tailRun _
  obtain ⟨_, ack5, recv5⟩ := unacked noAck
  have shape6 := sent_retrans_frame retransRun
  have shape7 := sent_control_frame controlRun
  have shape8 := sent_tail_frame tailRun
  refine ⟨?_, ?_, ?_⟩
  · rw [shape8, shape7, shape6]; exact ack5
  · rw [shape8, shape7, shape6]; exact recv5
  · have since5 : self5.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since := by
      rw [shape5, shape4, shape3, shape2, shape1]
    have since6 : self6.incarnation.retrans.probe_since = self5.incarnation.retrans.probe_since := by
      have none : ¬ built.plan.text > 0#u64 := by rw [noText]; decide
      cases retransRun with
      | skip _ => rfl
      | empty _ _ _ => exact (TcpEffect.sentArmFields_probe _ _ _ _ _ _ _ _).1
      | text_hot text _ _ _ | text_cold text _ _ _ _ => exact absurd text none
    have retrans7 : self7.incarnation.retrans = self6.incarnation.retrans := by
      cases controlRun with
      | skip _ => rfl
      | cold _ _ _ ran => exact sent_cold_syn_retrans syn ran
    rcases sent_tail_clocks tailRun with kept | ⟨_, _, below, _⟩
    · rw [kept]; dsimp only; rw [retrans7, since6, since5]
    · have una7 : self7.incarnation.send.una = c.incarnation.send.una := by
        rw [shape7, shape6, shape5, shape4, shape3, shape2, shape1]
      rw [una7] at below
      exact absurd above (Nat.not_le_of_lt below)

end TcpLayerTopTimersBurstSent
