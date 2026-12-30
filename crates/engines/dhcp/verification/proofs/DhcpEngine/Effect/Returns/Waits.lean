import FictionetEngineDhcp.Groups.builder_waits
import DhcpEngine.Effect.Client.Limit
import Library

/-! # Converting the waits, including those outside the client's clock -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

private theorem milliseconds_returns (t : setup.TimeSpan) :
    ∃ out, t.milliseconds = ok out := by
  have run : t.milliseconds ⦃ fun _ => True ⦄ := by
    simp only [setup.TimeSpan.milliseconds, DhcpEngineClient.limit_eq, bind_ok, lift]
    step*
  obtain ⟨out, result, -⟩ := Library.ok_of_spec run
  exact ⟨out, result⟩

private theorem seconds_returns (t : setup.TimeSpan) :
    ∃ out, t.whole_seconds = ok out := by
  have run : t.whole_seconds ⦃ fun _ => True ⦄ := by
    have cast : UScalar.cast .U64 core.num.U32.MAX = 4294967295#u64 := rfl
    by_cases whole : t.nanoseconds = 0#u32 <;>
      simp only [setup.TimeSpan.whole_seconds, lift, bind_ok, cast, whole, ↓reduceIte] <;>
      step*
  obtain ⟨out, result, -⟩ := Library.ok_of_spec run
  exact ⟨out, result⟩

theorem waits_returns (s : setup.Settings) :
    ∃ out, builder.waits s = ok out := by
  obtain ⟨a, first⟩ := milliseconds_returns s.collect_offers
  obtain ⟨b, second⟩ := milliseconds_returns s.nak_backoff_most
  obtain ⟨c, third⟩ := seconds_returns s.bound_lease_least
  have most : (4611686018427387904#u64 / 1000#u64 : Result U64) = ok 4611686018427387#u64 := rfl
  cases a <;> cases b <;> cases c <;>
    simp [builder.waits, first, second, third, DhcpEngineClient.limit_eq, most]

end DhcpReturns
