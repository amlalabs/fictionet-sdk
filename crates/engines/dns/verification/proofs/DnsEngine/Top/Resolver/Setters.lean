import DnsEngine.Effect.Resolver.Build
import Library

/-! # What the resolver's builder keeps of a span of time -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

/-- `ms` is the length of `span` in milliseconds, a part of one counted as a whole one, or the largest number if the
length is larger. -/
def InMilliseconds (span : core.time.Duration) (ms : U64) : Prop :=
  ms.val = min ((span.secs.val * 1000000000 + span.nanos.val) ⌈/⌉ 1000000) U64.max

private theorem milliseconds_ok (span : core.time.Duration) :
    ∃ ms, builder.milliseconds span = ok ms ∧ InMilliseconds span ms := by
  obtain ⟨part, run, part_⟩ := Library.ok_of_spec
    (core.num.U64.div_ceil.spec (UScalar.cast .U64 span.nanos) 1000000#u64 (by simp))
  have product := U64.checked_mul_bv_spec span.secs 1000#u64
  have nanos : (UScalar.cast .U64 span.nanos).val = span.nanos.val := by scalar_tac
  simp only [nanos, Nat.ceilDiv_eq_add_pred_div] at part_
  simp only [builder.milliseconds, core.time.Duration.subsec_nanos, core.time.Duration.as_secs, lift, bind_ok, run,
    InMilliseconds, Nat.ceilDiv_eq_add_pred_div]
  cases times : U64.checked_mul span.secs 1000#u64 with
  | none =>
    have most : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    simp only [times] at product
    exact ⟨_, rfl, by scalar_tac⟩
  | some whole =>
    simp only [times] at product
    exact ⟨_, rfl, by rw [core.num.U64.saturating_add_val_eq]; scalar_tac⟩

/-- Each method that takes a `Duration` changes its one setting, to that many milliseconds. -/
theorem spans_store {A : Type} (b : builder.Builder A) (span : core.time.Duration) :
    ∃ ms, InMilliseconds span ms ∧
      builder.Builder.retry_least b span = ok { b with retry_least_ms := ms } ∧
      builder.Builder.first_round_trip b span = ok { b with first_round_trip_ms := ms } ∧
      builder.Builder.tcp_wait b span = ok { b with tcp_wait_ms := ms } := by
  obtain ⟨ms, run, right⟩ := milliseconds_ok span
  exact ⟨ms, right, by simp [builder.Builder.retry_least, run],
    by simp [builder.Builder.first_round_trip, run], by simp [builder.Builder.tcp_wait, run]⟩

end DnsResolver
