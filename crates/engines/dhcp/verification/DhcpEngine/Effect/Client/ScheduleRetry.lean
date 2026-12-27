import FictionetEngineDhcp.Groups.Client_schedule_retry
import DhcpEngine.Effect.Client.Draw
import DhcpEngine.Effect.Client.RetryCenter

/-! # `Client::schedule_retry`, the one place proofs read it

Form: Run + iff (`ScheduleRetryRun`, `schedule_retry_effect`).

`schedule_retry` times the next retransmission (RFC 2131 §4.1): the backoff
center for the try (`retry_center` of one less than the tries, `0` before
any), less one second, plus a draw of at most 2 s at the client's entropy
index, from now; the index moves one word on.

`schedule_retry_effect` states a run as `ScheduleRetryRun`. It is the only
proof that unfolds `Client.schedule_retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::schedule_retry`: the jitter drawn, the next moment
`at_` and the entropy index moved to `index`. -/
inductive ScheduleRetryRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Client B M V D W S OFFERS OUT → Prop
  | run {jitter at_ index : U64}
      (draw : draw EInst entropy c.entropy_index 2000#u64 = ok jitter)
      (fits : c.now.val + DhcpClientView.retryCenter (c.tries.val - 1) ≤ U64.max)
      (at_val : at_.val = c.now.val + DhcpClientView.retryCenter (c.tries.val - 1) - 1000 +
        jitter.val)
      (index_val : index.val = c.entropy_index.val + 1) :
      ScheduleRetryRun c entropy { c with next_at := some at_, entropy_index := index }

private theorem attempt_eq (tries : U64) :
    ∃ a : U64, (if tries = 0#u64 then ok 0#u64 else tries - 1#u64) = ok a ∧
      a.val = tries.val - 1 := by
  by_cases h0 : tries = 0#u64
  · rw [ite_eq_left h0, h0]; exact ⟨0#u64, rfl, rfl⟩
  · rw [ite_eq_right h0]
    have hne : tries.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
    obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.sub_spec (x := tries) (y := 1#u64)
      (by have : (1#u64).val = 1 := rfl; omega))
    exact ⟨a, ha, by rw [hav.1]; rfl⟩

/-- The effect lemma of `Client::schedule_retry`. -/
theorem schedule_retry_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.schedule_retry asRef cl inst EInst c entropy = ok c' ↔
      ScheduleRetryRun EInst c entropy c' := by
  have h1000 : (1000#u64).val = 1000 := rfl
  have h1 : (1#u64).val = 1 := rfl
  obtain ⟨a, ha, hav⟩ := attempt_eq c.tries
  obtain ⟨center, hc, hcv, -⟩ := DhcpEngineSend.retry_center_spec a
  have hcv' : center.val = DhcpClientView.retryCenter (c.tries.val - 1) := by
    rw [hcv, hav]; rfl
  have hlo := (retryCenter_bounds (c.tries.val - 1)).1
  constructor
  · intro h
    unfold Client.schedule_retry at h
    rw [ha, bind_ok] at h
    obtain ⟨jitter, hj, h⟩ := bind_eq_ok.mp h
    rw [hc, bind_ok] at h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    have v1 := add_val hi1
    have v2 := sub_val hi2
    have v3 := add_val hi3
    have v4 := add_val hi4
    exact .run hj (by scalar_tac) (by omega) (by omega)
  · intro r
    cases r with
    | @run jitter at_ index hj fits hat hidx =>
      unfold Client.schedule_retry
      obtain ⟨i1, hi1, hi1v⟩ := u64_add_ok c.now center (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.sub_spec (x := i1) (y := 1000#u64) (by omega))
      rw [ha, bind_ok, hj, bind_ok, hc, bind_ok, hi1, bind_ok, hi2, bind_ok,
        (u64_add_iff i2 jitter at_).mpr (by omega), bind_ok,
        (u64_add_iff c.entropy_index 1#u64 index).mpr (by omega), bind_ok]

/-- The next moment a retransmission is scheduled for comes after now. -/
theorem ScheduleRetryRun.later {c c' : Client B M V D W S OFFERS OUT} {entropy : E}
    (r : ScheduleRetryRun EInst c entropy c') :
    ∃ t ei, c' = { c with next_at := some t, entropy_index := ei } ∧ c.now.val < t.val ∧
      ei.val = c.entropy_index.val + 1 := by
  cases r with
  | @run jitter at_ index hj fits hat hidx =>
    have hlo := (retryCenter_bounds (c.tries.val - 1)).1
    exact ⟨at_, index, rfl, by omega, hidx⟩

/-- A `schedule_retry` that answered `ok`, read back: the next moment is the
backoff center for the try less one second plus the bounded draw at the
client's index, and the index moves past it. -/
theorem schedule_retry_reads {c c' : Client B M V D W S OFFERS OUT} {entropy : E}
    (h : Client.schedule_retry asRef cl inst EInst c entropy = ok c') :
    ∃ t ei x, c' = { c with next_at := some t, entropy_index := ei } ∧
      ei.val = c.entropy_index.val + 1 ∧
      EInst.bounded entropy c.entropy_index 2000#u64 = ok x ∧
      t.val = c.now.val + DhcpClientView.retryCenter (c.tries.val - 1) - 1000 +
        min x.val 2000 := by
  cases (schedule_retry_effect asRef cl inst EInst c entropy c').mp h with
  | @run jitter at_ index hj fits hat hidx =>
    obtain ⟨x, hx, hjv⟩ := draw_ok hj
    have h2000 : (2000#u64).val = 2000 := rfl
    exact ⟨at_, index, x, ⟨rfl, hidx, hx, by omega⟩⟩

end DhcpEffect
