import TcpEngineRefines.RetryBelow

/-! # The engine's configuration check, both ways

`TcpConnection::new` (lib.rs) checks a configuration with `valid`, then with core's
`TcpConfig::new`; `Starts.lean` proves the second never refuses what the
first accepts (`rtt_config_some`) and states `new` both ways (`starts`).
This file states what each of `valid`'s four parts accepts, as a
predicate over the configuration's numbers, and proves the translated part
answers `true` exactly when the predicate holds (`*_spec`): both sides, so
`starts` can say a refusal means the configuration is not one the spec and
the engine's storage allow.

- `RetriesOk`: RFC 9293 section 3.8.3 (R1, R2, the SYN's R2) and RFC 6298
  sections 2.4 and 2.5 (the initial RTO, the granularity, the ceiling).
- `SettingsOk`: RFC 9293 sections 3.8.6.2.1, 3.8.6.3 and 3.8.4, RFC 5961
  section 7, RFC 7323 section 2.3.
- `SegmentsOk`: RFC 9293 section 3.7.1.
- `StorageOk`: the engine's storage (decision 1, machine sizes only).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-- The estimator a configuration starts with, as the spec's `Rtt`
(`TcpSpec.initial`'s `rtt`). -/
def rttOfConfig (c : Config) : TcpSpec.Rtt :=
  { granularity := c.granularity.val, ceiling := c.ceiling.map (·.val), rto := c.initial_rto.val }

/-- What `valid_retries` accepts. -/
def RetriesOk (c : Config) : Prop :=
  3 ≤ c.r1.val ∧ 1000 ≤ c.initial_rto.val ∧
    (∀ r2, c.r2 = some r2 → 100000 ≤ r2.val ∧
      TcpSpec.retryDuration (rttOfConfig c) c.r1.val < r2.val) ∧
    180000 ≤ c.r2_syn.val ∧ TcpSpec.retryDuration (rttOfConfig c) c.r1.val < c.r2_syn.val ∧
    0 < c.granularity.val ∧
    (∀ cap, c.ceiling = some cap → 60000 ≤ cap.val ∧ c.initial_rto.val ≤ cap.val)

/-- What `valid_settings` accepts. -/
def SettingsOk (c : Config) : Prop :=
  100 ≤ c.override_timeout.val ∧ c.override_timeout.val ≤ 1000 ∧
    0 < c.challenge_limit.val ∧ 0 < c.challenge_interval.val ∧ c.offered_scale.val ≤ 14 ∧
    c.diffserv.val < 64 ∧
    c.timer_slack.val < 500 ∧ 0 < c.delivery_limit.val ∧
    0 < c.keep_idle.val ∧ 0 < c.keep_interval.val ∧ 2 ≤ c.keep_limit.val ∧
    (∀ d, c.ack_delay = some d → 0 < d.val ∧ d.val + c.timer_slack.val < 500) ∧
    0 < c.send_fraction.1.val ∧ c.send_fraction.1.val ≤ c.send_fraction.2.val ∧
    0 < c.receive_fraction.1.val ∧ c.receive_fraction.1.val ≤ c.receive_fraction.2.val

/-- What `valid_segments` accepts, with `o` IP option octets. -/
def SegmentsOk (c : Config) (o : Nat) : Prop :=
  0 < c.local_mss.val ∧ c.local_mss.val ≤ 65535 ∧ c.local_mss.val + 20 ≤ c.mms_r.val ∧
    c.path_mtu.val < 2 ^ 32 ∧ o + 60 < c.path_mtu.val

/-- What `valid_storage` accepts: the engine's storage holds the
configuration, with room for the reserves of input and of its own work. -/
def StorageOk (c : Config) (s : Storage) : Prop :=
  2 ≤ s.slots.val ∧ 0 < s.sent.val ∧ 0 < s.recv_words.val ∧ s.recv.val = 64 * s.recv_words.val ∧
    s.recv.val < 2 ^ 32 ∧
    c.send_capacity.val < 2 ^ 40 ∧ c.send_capacity.val ≤ Usize.max ∧
    c.send_capacity.val + 2 ≤ 64 * s.sack_words.val ∧
    c.receive_capacity.val ≤ s.recv.val ∧ c.receive_capacity.val < 2 ^ 32 ∧
    c.batch_reserve.val < s.ipq.val ∧ 24 ≤ s.ipq.val - c.batch_reserve.val ∧
    24 ≤ s.userq.val ∧ s.ipq.val ≤ s.defer.val

/-- Counting the scoreboard in words: `x` positions fit `w` words of 64 bits
exactly when their ceiling in words is at most `w`. -/
theorem ceil64 (x w : Nat) : x ⌈/⌉ 64 ≤ w ↔ x ≤ 64 * w := by
  rw [ceilDiv_le_iff_le_mul (by norm_num : 0 < 64)]

theorem ceil64_lt (x w : Nat) : w < x ⌈/⌉ 64 ↔ 64 * w < x := by
  rw [← Nat.not_le, ceil64, Nat.not_le]

theorem valid_storage_spec (c : Config) (s : Storage) :
    valid_storage c s ⦃ b => (b = true ↔ StorageOk c s) ⦄ := by
  unfold valid_storage IP_ROOM USER_ROOM control.CYCLE
  simp only [POLLS, IP_WORK, IP_RESERVE, USER_WORK, USER_RESERVE]
  step* by scalar_tac
  all_goals (simp_all [StorageOk, U64.size, U64.numBits, ceil64_lt, core.num.Usize.MAX]; try (intros; scalar_tac))

theorem valid_segments_spec (c : Config) (o : U64) :
    valid_segments c o ⦃ b => (b = true ↔ SegmentsOk c o.val) ⦄ := by
  unfold valid_segments
  step* by scalar_tac
  all_goals (simp_all [SegmentsOk, U32.rMax]; try (intros; scalar_tac))

set_option maxHeartbeats 2000000 in
theorem valid_settings_spec (c : Config) :
    valid_settings c ⦃ b => (b = true ↔ SettingsOk c) ⦄ := by
  rcases hs : c.send_fraction with ⟨fn, fd⟩
  rcases hr : c.receive_fraction with ⟨rn, rd⟩
  unfold valid_settings
  simp only [hs, hr]
  step* by scalar_tac
  all_goals (simp_all [SettingsOk]; try (intros; scalar_tac))

theorem valid_retries_spec (c : Config) :
    valid_retries c ⦃ b => (b = true ↔ RetriesOk c) ⦄ := by
  have hrb : ∀ x, control.retry_below (UScalar.cast .U128 c.initial_rto) c.ceiling c.r1 x =
      ok (decide (TcpSpec.retryDuration (rttOfConfig c) c.r1.val < x.val)) :=
    fun x => retry_below_spec _ _ _ _ (rttOfConfig c) (by rw [U64.cast_U128_val_eq]; rfl) rfl
  unfold valid_retries
  simp only [lift, bind_ok, hrb]
  step* by scalar_tac
  all_goals (simp_all [RetriesOk]; try (intros; scalar_tac))

/-- `valid` answers true exactly when all four parts accept. -/
theorem valid_spec (c : Config) (s : Storage) :
    valid c s ⦃ b => (b = true ↔
      RetriesOk c ∧ SettingsOk c ∧ SegmentsOk c s.option_octets.val ∧ StorageOk c s) ⦄ := by
  unfold valid
  step with valid_retries_spec as ⟨b, hb⟩
  step with valid_settings_spec as ⟨b1, hb1⟩
  step with valid_segments_spec as ⟨b2, hb2⟩
  step with valid_storage_spec as ⟨b3, hb3⟩
  simp only [Bool.and_eq_true, hb, hb1, hb2, hb3, and_assoc]

#print axioms valid_spec

end TcpEngineRefines
