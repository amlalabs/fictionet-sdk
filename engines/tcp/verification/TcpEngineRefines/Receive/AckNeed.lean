import TcpEngineRefines.Receive.ReceiveText
import TcpEngineRefines.Events.TimeWait
import TcpEngineRefines.Events.Acknowledgment

/-! # Answering an ACK need (`acknowledge`, `TcpSpec.acknowledge`)

RFC 9293 section 3.8.6.3 and RFC 5681 section 4.2: an immediate need sends
the bare ACK at once; a delayable one either sends it or, when the choice
delays ACKs, sets the ACK_DUE deadline, keeping an earlier one (MUST-40).
The engine stores the deadline capped at `FAR` (`storedRow`), as
`later` computes it.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.8.6.3 (`TcpSpec.acknowledge`), both sides: for every
need, `acknowledge` returns normally and the engine after it is the spec
TCB after it, with the ACK it sends staged. -/
theorem acknowledge_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (pos : Positions t) (room : fx.length < 24) (need : rules.AckNeed) :
    ∃ s', rules.TcpConnection.acknowledge W.asRef W.asMut W.clone W.services s need = ok s' ∧
      Mid W s' a (TcpSpec.acknowledge t (choice s.choice) (ackNeed need)).1 rel
        (fx ++ (TcpSpec.acknowledge t (choice s.choice) (ackNeed need)).2) := by
  have r := mid.body.tcb
  have scale := pos.scale
  obtain ⟨sa, hsa, hsat, msa⟩ := emit_acknowledgment_mid W mid scale room
  cases need with
  | None =>
    refine ⟨s, rfl, ?_⟩
    simpa [ackNeed, TcpSpec.acknowledge] using mid
  | Immediate =>
    exact ⟨sa, hsa, msa⟩
  | Delayable =>
    unfold rules.TcpConnection.acknowledge
    cases hd : s.choice.ack_delay with
    | none =>
      have e : (choice s.choice).ackDelay = none := by simp [choice, hd]
      refine ⟨sa, hsa, ?_⟩
      simp only [ackNeed, TcpSpec.acknowledge, e]
      exact msa
    | some d =>
      have e : (choice s.choice).ackDelay = some d.val := by simp [choice, hd]
      obtain ⟨cur, hcur, hcv⟩ := deadline_spec s.tcb control.ACK_DUE
      have hrow : cur.map (·.val) = t.ackDue.map (min · far) := by
        rw [hcv]; exact r.ackDue
      simp only [hcur, bind_ok]
      cases hc : cur with
      | some x =>
        have hs : ∃ y, t.ackDue = some y := by
          rw [hc] at hrow
          cases h : t.ackDue with
          | none => rw [h] at hrow; cases hrow
          | some y => exact ⟨y, rfl⟩
        obtain ⟨y, hy⟩ := hs
        refine ⟨s, by simp [core.option.Option.is_none], ?_⟩
        have keep : t.ackDue.or (some (t.now + d.val)) = t.ackDue := by rw [hy]; rfl
        simp only [ackNeed, TcpSpec.acknowledge, e, keep, List.append_nil]
        exact mid
      | none =>
        have hn : t.ackDue = none := by
          rw [hc] at hrow
          cases h : t.ackDue with
          | none => rfl
          | some y => rw [h] at hrow; cases hrow
        obtain ⟨u, hu, huv⟩ := later_spec s.tcb.now d
        obtain ⟨tt, hset, inv, rows⟩ := set_deadline_spec s.tcb r.table control.ACK_DUE
          (by rw [ack_due_val]; omega) (some u)
        refine ⟨{ s with tcb := { s.tcb with timers := tt } }, ?_, ?_⟩
        · simp [core.option.Option.is_none, hu, hset]
        · have now : s.tcb.now.val = t.now := r.now
          have r' : TcbRel { s.tcb with timers := tt } { t with ackDue := some (t.now + d.val) } :=
            { r with
              table := inv
              pending := by
                have h := r.pending
                unfold storedRow row at h ⊢
                rw [pending_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              application := by
                have h := r.application
                unfold storedRow row at h ⊢
                rw [application_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              timeWait := by
                have h := r.timeWait
                unfold storedRow row at h ⊢
                rw [time_wait_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              retransmit := by
                have h := r.retransmit
                unfold storedRow row at h ⊢
                rw [retransmit_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              ackDue := by
                unfold storedRow row
                rw [rows]
                simp [ack_due_val, huv, now]
              probe := by
                have h := r.probe
                unfold storedRow row at h ⊢
                rw [probe_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              override := by
                have h := r.override
                unfold storedRow row at h ⊢
                rw [override_val] at h ⊢
                rw [rows, ack_due_val]; exact h
              keep := by
                have h := r.keep
                unfold storedRow row at h ⊢
                rw [keep_val] at h ⊢
                rw [rows, ack_due_val]; exact h }
          simp only [ackNeed, TcpSpec.acknowledge, e, hn, Option.none_or, List.append_nil]
          have k : Keeps t { t with ackDue := some (t.now + d.val) } := by constructor <;> rfl
          exact mid_tcb mid r' k (SendShape.keep k rfl)

#print axioms acknowledge_mid

end TcpEngineRefines
