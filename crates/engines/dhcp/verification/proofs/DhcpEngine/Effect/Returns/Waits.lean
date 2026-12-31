import FictionetEngineDhcp.Groups.builder_waits
import DhcpEngine.Effect.Client.Limit
import DhcpEngine.Effect.Values.Span
import DhcpEngine.Record.Address
import Library

/-! # Converting the waits, including those outside the client's clock -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect (carried_ends carried_no_end)

set_option autoImplicit false

namespace DhcpReturns

theorem milliseconds_returns (t : setup.TimeSpan) :
    ∃ out, t.milliseconds = ok out := by
  have run : t.milliseconds ⦃ fun _ => True ⦄ := by
    simp only [setup.TimeSpan.milliseconds, DhcpEngineClient.limit_eq, bind_ok, lift]
    step*
  obtain ⟨out, result, -⟩ := Library.ok_of_spec run
  exact ⟨out, result⟩

theorem seconds_returns (t : setup.TimeSpan) :
    ∃ out, t.whole_seconds = ok out := by
  have run : t.whole_seconds ⦃ fun _ => True ⦄ := by
    have cast : UScalar.cast .U64 core.num.U32.MAX = 4294967295#u64 := rfl
    by_cases whole : t.nanoseconds = 0#u32 <;>
      simp only [setup.TimeSpan.whole_seconds, lift, bind_ok, cast, whole, ↓reduceIte] <;>
      step*
  obtain ⟨out, result, -⟩ := Library.ok_of_spec run
  exact ⟨out, result⟩

theorem span_carried_returns (t : setup.TimeSpan) : ∃ out, t.carried = ok out := by
  simp only [setup.TimeSpan.carried, lift, bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem carried_returns (l : LeaseTime) : ∃ out, setup.LeaseTime.carried l = ok out := by
  cases l with
  | NoEnd => exact ⟨_, carried_no_end⟩
  | Ends time => rw [carried_ends]; exact span_carried_returns _

theorem most_returns : ∃ most, builder.LEASE_MOST_S = ok most := by
  obtain ⟨most, run, -⟩ := Library.ok_of_spec
    (U32.sub_spec (x := core.num.U32.MAX) (y := 1#u32) (by rw [DhcpAddress.max_eq]; decide))
  unfold builder.LEASE_MOST_S
  exact ⟨most, run⟩

theorem waits_returns (s : setup.Settings) :
    ∃ out, builder.waits s = ok out := by
  obtain ⟨a, first⟩ := milliseconds_returns s.collect_offers
  obtain ⟨b, second⟩ := milliseconds_returns s.nak_backoff_most
  obtain ⟨c, third⟩ := seconds_returns s.bound_lease_least
  have most : (4611686018427387904#u64 / 1000#u64 : Result U64) = ok 4611686018427387#u64 := rfl
  obtain ⟨least, fourth⟩ := carried_returns s.lease_least
  obtain ⟨bound, longest⟩ := most_returns
  cases a <;> cases b <;> cases c <;>
    simp only [builder.waits, first, second, third, DhcpEngineClient.limit_eq, most, bind_ok,
      Result.ok.injEq, exists_eq']
  cases s.requested_lease with
  | none => cases least <;> simp [fourth, longest]
  | some lease =>
    obtain ⟨requested, fifth⟩ := carried_returns lease
    cases requested <;> cases least <;> simp [fourth, fifth, longest]

end DhcpReturns
