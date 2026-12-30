import DnsEngine.Top.Resolver.Witness
import DnsEngine.Top.Resolver.Wrong.Sample

/-! # Resolvers that do what a program may not ask for

`TakesIn` refuses a resolver that takes a request for a zone transfer (`transfer_refuted`), and
`Builds` a builder that takes a least wait below 2 seconds (`any_least_refuted`) or a first guess of
the round trip above 10 (`any_first_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver.Wrong

/-- The question that was asked, in the row of its lookup. -/
def putBack (asked : Lookup) (row : lookup.LookupRow) : lookup.LookupRow :=
  if row.handle = asked.handle then { row with question := asked.question } else row

/-- Takes a request for a zone transfer as it takes any other. -/
def takesTransfers (r : Sample) (above : Application) : Result (Answer × Sample) :=
  match above with
  | .Lookup asked =>
    if asked.question.qtype = 252#u16 then do
      let (answer, r') ← resolver.Resolver.take_above sliceMemory r
        (.Lookup { asked with question := { asked.question with qtype := 1#u16 } })
      match answer with
      | .Consumed => ok (.Consumed, { r' with lookups := each (putBack asked) r'.lookups })
      | _ => ok (answer, r')
    else resolver.Resolver.take_above sliceMemory r above
  | _ => resolver.Resolver.take_above sliceMemory r above

theorem transfer_refuted : ¬ TakesIn sliceMemory takesTransfers := by
  intro meets
  obtain ⟨r, built⟩ := Witness.made
  obtain ⟨r', run⟩ := Witness.taken (.inl rfl) built
  let asked := { Witness.asked with question := { Witness.asked.question with qtype := 252#u16 } }
  obtain ⟨r₁, took⟩ : ∃ r₁, takesTransfers r (.Lookup asked) = ok (.Consumed, r₁) :=
    ⟨_, by rw [takesTransfers, ite_eq_left rfl]; erw [run, bind_ok]; rfl⟩
  obtain ⟨refuses, -⟩ := meets r r₁ _ _ (Sample.tables_of _) (Sample.tables_of _) asked _ took
  exact nomatch refuses.2 (.inl fun askable =>
    askable.1 0#u16 [[97]] none .udp ⟨_, List.mem_singleton_self _, rfl⟩ rfl)

/-- Builds with other settings, and then sets the ones that were asked for. -/
def builds (allowed : builder.Builder Unit → builder.Builder Unit) (b : builder.Builder Unit)
    (now : fictionet_core.Time) (arenas : resolver.Arenas Unit (Slice lookup.LookupRow)
      (Slice lookup.ServerRow) (Slice lookup.Attempt) (Slice connections.ConnectionRow)
      (Slice round_trips.RoundTrip) (Slice fictionet_core.addresses.Address) (Slice U16)) :
    Result (core.result.Result Sample builder.BuildError) := do
  let built ← builder.Builder.build_in sliceMemory (allowed b) now arenas
  match built with
  | .Ok r => ok (.Ok { r with settings := { r.settings with
      retry_least_ms := b.retry_least_ms, first_round_trip_ms := b.first_round_trip_ms } })
  | .Err why => ok (.Err why)

private theorem sound {allowed : builder.Builder Unit → builder.Builder Unit}
    (meets : Builds (builds allowed)) {b : builder.Builder Unit}
    (is_ : allowed b = Witness.builder) : SettingsOk b := by
  obtain ⟨r, built⟩ := Witness.made
  exact (meets b _ _ _ (by rw [builds, is_, built, bind_ok])).1

theorem any_least_refuted : ¬ Builds (builds ({ · with retry_least_ms := 2000#u64 })) :=
  fun meets => by
    obtain ⟨-, -, -, -, -, -, -, -, least, -⟩ :=
      sound meets (b := { Witness.builder with retry_least_ms := 1#u64 }) rfl
    simp [Dns.Resolver.MinIntervalOk, TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond] at least

theorem any_first_refuted : ¬ Builds (builds ({ · with first_round_trip_ms := 5000#u64 })) :=
  fun meets => by
    obtain ⟨-, -, -, -, -, -, -, -, -, first, -⟩ :=
      sound meets (b := { Witness.builder with first_round_trip_ms := 11000#u64 }) rfl
    simp [Dns.Resolver.NoHistoryRttOk, TimersSpec.TickRate.s,
      TimersSpec.TickRate.millisecond] at first

end DnsResolver.Wrong
