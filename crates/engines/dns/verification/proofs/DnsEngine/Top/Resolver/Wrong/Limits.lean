import DnsEngine.Top.Resolver.Over
import DnsEngine.Top.Resolver.Wrong.Sample

/-! # Resolvers that end a lookup wrongly

`EndsInTime` refuses a resolver that

* does not count the work of a lookup (`uncounted_refuted`);
* says of a lookup that ran out of time that the name does not exist (`absent_refuted`).

The statement fixes the whole answer of `over`, so each of the two breaks more of it than its rule. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver.Wrong

/-- There is always work left. -/
def uncounted (row : lookup.LookupRow) (now : U64) : Result (Option Failure) :=
  lookup.over { row with remaining := 1#usize } now

theorem uncounted_refuted : ¬ EndsInTime uncounted := fun meets => by
  obtain ⟨r, run, -, -, -, -, limits⟩ :=
    meets { row .Optional false with remaining := 0#usize } 3000#u64 rfl
  obtain rfl : r = none := ok_inj (run.symm.trans (by simp [uncounted, lookup.over, row]))
  obtain ⟨-, -, ends⟩ := limits ⟨1, 2, by decide, by decide⟩ 0 (Nat.zero_le _) ⟨rfl, by simp [row]⟩
  simpa using (ends rfl (.inr rfl)).1

/-- Whenever a lookup is over, the name does not exist. -/
def absent (row : lookup.LookupRow) (now : U64) : Result (Option Failure) := do
  let over ← lookup.over row now
  ok (over.map fun _ => .NameError)

theorem absent_refuted : ¬ EndsInTime absent := fun meets => by
  obtain ⟨r, run, -, -, -, says_, -⟩ := meets (row .Optional false) 10000#u64 rfl
  obtain rfl : r = some .NameError := ok_inj (run.symm.trans (by simp [absent, lookup.over, row]))
  simpa [Dns.Resolver.TemporaryFailureNotAbsence, resultOf] using says_ _ rfl

end DnsResolver.Wrong
