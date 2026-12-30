import DnsEngine.Record.Resolver.Story

/-! # All lookups of a resolver in the run

`Book` ties what the tables hold at every slot to the run so far. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

/-- The settings that the resolver keeps are those of the rules. -/
structure Fits (set : Settings) (own : resolver.Settings) : Prop where
  work : set.work = own.work.val
  sends : set.sends = own.sends_per_server.val
  udpWait : set.udpWait = own.retry_least_ms.val
  udpMost : set.udpMost = 300000
  tcpWait : set.tcpWait = own.tcp_wait_ms.val

/-- No reply answers both queries: they differ in their way or in their ID. -/
def Differ (one two : lookup.Attempt) : Prop :=
  wayOf one.route = wayOf two.route → one.draw.id ≠ two.draw.id

/-- No two queries in flight, of lookups that go on, have one reply. -/
structure Ways (held : Usize → Option Held) : Prop where
  own : ∀ slot x, held slot = some x → x.row.state = .Live → x.attempts.Pairwise Differ
  others : ∀ slot slot' x x', slot ≠ slot' → held slot = some x → held slot' = some x' →
    x.row.state = .Live → x'.row.state = .Live →
    ∀ one ∈ x.attempts, ∀ two ∈ x'.attempts, Differ one two

/-- What the slots hold and what the run says fit together. The lookup with the handle `out`
is in no slot any more, and its end is still to come. -/
structure Book (set : Settings) (opened : Nat) (run : List Event) (held : Usize → Option Held)
    (out : Option Nat) : Prop where
  lookups : LookupsOk set run
  stories : ∀ slot x, held slot = some x → x.row.state ≠ .Free → ∃ a, Story set opened run x a
  known : ∀ a h request, run[a]? = some (.asked h request) → Live run h a run.length →
    out = some h ∨ ∃ slot x, held slot = some x ∧ x.row.state ≠ .Free ∧ x.row.handle.val = h
  apart : ∀ slot slot' x x', held slot = some x → held slot' = some x' → x.row.state ≠ .Free →
    x'.row.state ≠ .Free → x.row.handle = x'.row.handle → slot = slot'
  away : ∀ slot x, held slot = some x → x.row.state ≠ .Free → out ≠ some x.row.handle.val
  ways : Ways held

end DnsResolver
