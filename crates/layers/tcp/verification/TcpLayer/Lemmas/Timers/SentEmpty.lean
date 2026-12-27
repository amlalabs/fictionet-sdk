import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Effect.Output.Resent
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Waits

/-! # A segment that uses no sequence space

An acknowledgment or a keep-alive starts no retry and changes nothing of `retrans`. When something waits with nothing
in flight, a persist timer that runs is kept, and one that is stopped starts. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerTopTimersWaits

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What the wait for the window reads of a row is the same in the other. -/
private structure Same (a b : conn.Conn B E) : Prop where
  retrans : b.incarnation.retrans = a.incarnation.retrans
  persist : b.incarnation.timers.persist = a.incarnation.timers.persist
  counted : b.incarnation.send_cold.ts_bytes_at = a.incarnation.send_cold.ts_bytes_at

private theorem Same.trans {a b c : conn.Conn B E} (first : Same a b) (second : Same b c) : Same a c :=
  ⟨second.retrans.trans first.retrans, second.persist.trans first.persist,
    second.counted.trans first.counted⟩

/-- The end of `sent`: a persist timer is stopped only when nothing waits or something is in flight. -/
private theorem tail_same {row out : conn.Conn B E} {now : U64} {idle changed : Bool}
    (run : SentTailRun iR iM eR eM row now idle changed out) :
    out.incarnation.retrans = row.incarnation.retrans ∧
      out.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
      (Waits out → out.incarnation.send.max = out.incarnation.send.una →
        out.incarnation.timers.persist.val ≤ row.incarnation.timers.persist.val) := by
  obtain @⟨unsent, persist, _, more, self8, self9, unsent_ok, persist_run, armed, settled, _⟩ := run
  have kept : (sentFinalRow self9 more).incarnation.retrans = row.incarnation.retrans ∧
      (sentFinalRow self9 more).incarnation.timers.persist = persist ∧
      (sentFinalRow self9 more).incarnation.send = row.incarnation.send ∧
      (sentFinalRow self9 more).send_buffer = row.send_buffer ∧
      (sentFinalRow self9 more).incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
    have timed {timers : conn.Timers} (settle : conn.Timers.settle self8.incarnation.timers = ok timers) :
        timers.persist = self8.incarnation.timers.persist := by
      rw [settle_eq] at settle
      exact (congrArg conn.Timers.persist (Library.ok_inj settle)).symm
    have eight : self8.incarnation.retrans = row.incarnation.retrans ∧ self8.incarnation.timers.persist = persist ∧
        self8.incarnation.send = row.incarnation.send ∧ self8.send_buffer = row.send_buffer ∧
        self8.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at := by
      cases armed with
      | off _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | on _ arm =>
        rw [arm_idle_eq] at arm
        obtain rfl := Library.ok_inj arm
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    unfold sentFinalRow
    cases settled with
    | unchanged _ => split <;> exact eight
    | settle _ settle => split <;> exact ⟨eight.1, (timed settle).trans eight.2.1, eight.2.2⟩
  obtain ⟨retrans, persist_, send, buffer, counted⟩ := kept
  refine ⟨retrans, counted, fun waits idle_ => ?_⟩
  unfold Waits finUnsent at waits
  rw [send, buffer] at waits
  rw [send] at idle_
  rw [persist_]
  rw [conn.Conn.unsent_eq] at unsent_ok
  obtain rfl := Library.ok_inj unsent_ok
  have waits := (waitsWith_iff (row := row) (unsent_val row)).mpr waits
  cases persist_run with
  | no_arm => simp [sentPersistNoArm, waits, idle_]
  | arm stopped _ =>
    simp only [sentNeedsPersistArm, Bool.and_eq_true, decide_eq_true_eq] at stopped
    rw [stopped.2]
    exact TcpLayerTopInv.le_far _

/-- A segment without text, SYN and FIN leaves `retrans` and the octets counted as they were, and moves the persist timer of what waits to no
later time. -/
theorem sent_empty {row out : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM row built now = ok out) (text : built.plan.text = 0#u64)
    (flags : built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8) :
    out.incarnation.retrans = row.incarnation.retrans ∧
      out.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
      (Waits out → out.incarnation.send.max = out.incarnation.send.una →
        out.incarnation.timers.persist.val ≤ row.incarnation.timers.persist.val) := by
  have no_text : ¬ built.plan.text > 0#u64 := by rw [text]; decide
  obtain @⟨f0, f1, self1, self2, self3, self4, self5, self6, self7, _, dataEnd, endSeq, _, _, _,
    _, resend, idled, ends, karn, _, ack, retrans, cold, tail⟩ := (sent_effect iR iM eR eM row built now out).mp run
  have s1 : Same row self1 := by
    cases resend with
    | no_resend | waits => exact ⟨rfl, rfl, rfl⟩
    | resent_text _ some_ _ => exact absurd some_ no_text
    | resent_empty _ _ _ resent => cases (resent_effect iR iM eR eM _ _ _ _ _).mp resent <;> exact ⟨rfl, rfl, rfl⟩
  have s2 : Same self1 self2 := by
    cases idled with
    | off _ => exact ⟨rfl, rfl, rfl⟩
    | on _ sent =>
      rw [idle_sent_eq] at sent
      obtain rfl := Library.ok_inj sent
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ : self3 = self2 ∧ endSeq = built.plan.seq := by
    cases ends with
    | plain _ added => exact ⟨rfl, UScalar.eq_of_val_eq (by have := Library.add_val added; rw [text] at this; simpa using this)⟩
    | syn_only some_ | with_fin some_ => exact absurd flags some_
  obtain rfl : self4 = self3 := by
    cases karn with
    | skip _ => rfl
    | karn moved _ => exact absurd rfl moved
  have s5 : Same self4 self5 := by
    cases ack with
    | no_ack _ => exact ⟨rfl, rfl, rfl⟩
    | ack_syn _ _ offered =>
      rw [TcpLayerTopTimersBurstSent.offered_syn_fields iR iM eR eM _ _ _ offered]
      exact ⟨rfl, rfl, rfl⟩
    | ack _ _ offered =>
      rw [TcpLayerTopTimersBurstSent.offered_fields iR iM eR eM _ _ _ offered]
      exact ⟨rfl, rfl, rfl⟩
  obtain rfl : self6 = self5 := by
    cases retrans with
    | skip _ => rfl
    | empty needs _ _ => simp [sentNeedsRetrans, text] at needs
    | text_hot some_ | text_cold some_ => exact absurd some_ no_text
  obtain rfl : self7 = self6 := by
    cases cold with
    | skip _ => rfl
    | cold some_ _ _ _ => exact absurd flags some_
  have before := (s1.trans s2).trans s5
  obtain ⟨retrans_, counted, persist⟩ := tail_same tail
  exact ⟨retrans_.trans before.retrans, counted.trans before.counted, fun waits idle_ => (persist waits idle_).trans_eq (congrArg UScalar.val before.persist)⟩

end TcpLayerTopTimersWaits
