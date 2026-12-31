import FictionetEngineDhcp.Groups.setup_LeaseTime_carried

/-! # A `Duration` and a `LeaseTime`, as the settings hold them -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- A span of time, as the settings hold it. -/
def spanOf (t : core.time.Duration) : setup.TimeSpan :=
  { seconds := t.secs, nanoseconds := t.nanos }

/-- A lease time, as the settings hold it: the span of one that ends, or none. -/
def leaseSpan : LeaseTime → Option setup.TimeSpan
  | .Ends t => some (spanOf t)
  | .NoEnd => none

theorem span_of (t : core.time.Duration) : setup.TimeSpan.of t = ok (spanOf t) := by
  simp [setup.TimeSpan.of, core.time.Duration.as_secs, core.time.Duration.subsec_nanos, spanOf]

theorem lease_span (l : LeaseTime) : setup.LeaseTime.span l = ok (leaseSpan l) := by
  cases l <;> simp [setup.LeaseTime.span, span_of, leaseSpan]

theorem carried_ends (t : core.time.Duration) :
    setup.LeaseTime.carried (.Ends t) = (spanOf t).carried := by
  simp [setup.LeaseTime.carried, lease_span, leaseSpan]

theorem carried_no_end : setup.LeaseTime.carried .NoEnd = ok (.Ok .Infinity) := by
  simp [setup.LeaseTime.carried, lease_span, leaseSpan]

end DhcpEffect
