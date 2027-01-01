import DnsEngine.Effect.Resolver.Fill
import DnsEngine.Record.Resolver.Memory
import DnsEngine.Top.Resolver.Settings
import Millis

/-! # `build_in` returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {A M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}

private theorem new_returns (lawful : MemoryLawful mem) (now : fictionet_core.Time)
    (set : resolver.Settings) {addresses : Slice fictionet_core.addresses.Address}
    {ports : Slice U16} {arenas : resolver.Arenas M L S T C R D P}
    (own : ∀ rows, mem.coreconvertAsRefSelf_AddressesSliceAddressInst.as_ref arenas.addresses =
      ok rows → rows.len = addresses.len)
    (excluded : ∀ rows, mem.coreconvertAsRefSelf_PortsSliceU16Inst.as_ref arenas.ports =
      ok rows → rows.len = ports.len) :
    ∃ r, resolver.Resolver.new mem now set addresses ports arenas = ok r := by
  obtain ⟨rows, _, lookups⟩ := lawful.lookups arenas.lookups
  obtain ⟨links, _, conns⟩ := lawful.connections arenas.connections
  obtain ⟨times, _, trips⟩ := lawful.roundTrips arenas.round_trips
  obtain ⟨_, _, addresses_⟩ := lawful.addresses arenas.addresses
  obtain ⟨_, _, ports_⟩ := lawful.ports arenas.ports
  obtain ⟨_, fills⟩ := fill_returns lookup.LookupRow.Insts.CoreMarkerCopy rows .EMPTY
  obtain ⟨_, fills₁⟩ := fill_returns connections.ConnectionRow.Insts.CoreMarkerCopy links
    .EMPTY
  obtain ⟨_, fills₂⟩ := fill_returns round_trips.RoundTrip.Insts.CoreMarkerCopy times .EMPTY
  obtain ⟨_, reads, _⟩ := Machines.as_millis_spec now
  exact ⟨_, by simp [resolver.Resolver.new, reads, lookups.as_mut, conns.as_mut, trips.as_mut,
    addresses_.as_mut, ports_.as_mut, fills, fills₁, fills₂, core.slice.Slice.copy_from_slice,
    own _ addresses_.as_ref, excluded _ ports_.as_ref]; rfl⟩

/-- Each table of `arenas` has the length that `needed` asks for. -/
structure Lengths (mem : resolver.Memory M L S T C R D P) (arenas : resolver.Arenas M L S T C R D P)
    (needed : builder.Layout) : Prop where
  lookups : ∀ rows, mem.coreconvertAsRefSelf_LookupsSliceLookupRowInst.as_ref arenas.lookups =
    ok rows → rows.len = needed.lookups
  servers : ∀ rows, mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref arenas.servers =
    ok rows → rows.len = needed.servers
  attempts : ∀ rows, mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref arenas.attempts =
    ok rows → rows.len = needed.attempts
  connections : ∀ rows, mem.coreconvertAsRefSelf_ConnectionsSliceConnectionRowInst.as_ref
    arenas.connections = ok rows → rows.len = needed.connections
  roundTrips : ∀ rows, mem.coreconvertAsRefSelf_RoundTripsSliceRoundTripInst.as_ref
    arenas.round_trips = ok rows → rows.len = needed.round_trips
  addresses : ∀ rows, mem.coreconvertAsRefSelf_AddressesSliceAddressInst.as_ref
    arenas.addresses = ok rows → rows.len = needed.addresses
  ports : ∀ rows, mem.coreconvertAsRefSelf_PortsSliceU16Inst.as_ref arenas.ports =
    ok rows → rows.len = needed.ports

private theorem table_returns (which : builder.Table) (length needed : Usize) :
    ∃ r, builder.table which length needed = ok r ∧ (r = .Ok () ↔ length = needed) := by
  refine ok_of_spec (Q := fun r => r = core.result.Result.Ok () ↔ length = needed) ?_
  unfold builder.table
  split <;> simp [*]

/-- `build_in` returns, whatever the program set and whatever tables it brought. When its limits
have no layout it says why, as `layout` does. It gives a resolver when they have one, the settings
are in the bounds (`checked_passes`) and the tables have the lengths of `layout`. -/
theorem build_in_returns (lawful : MemoryLawful mem) (b : builder.Builder A)
    (now : fictionet_core.Time) (arenas : resolver.Arenas M L S T C R D P) :
    ∃ answer, builder.Builder.build_in mem b now arenas = ok answer ∧
      (∀ why, b.layout = ok (.Err why) → answer = .Err why) ∧
      (SettingsOk b → 5000 ≤ b.first_round_trip_ms.val → b.tcp_wait_ms.val ≤ 2 ^ 61 →
        (∃ needed, b.layout = ok (.Ok needed) ∧ Lengths mem arenas needed) →
          ∃ r, answer = .Ok r) := by
  obtain ⟨settings, checked⟩ := checked_returns b
  obtain ⟨result, layout⟩ : ∃ result, b.layout = ok result := by
    obtain ⟨-, is_⟩ | ⟨-, -, _, _, is_⟩ | ⟨-, _, is_, -⟩ := layout_answers b <;> exact ⟨_, is_⟩
  cases result with
  | Err why =>
    exact ⟨.Err why, by simp [builder.Builder.build_in, layout, Library.result_branch_err,
      Library.result_residual_same], by simp [layout], by simp [layout]⟩
  | Ok needed =>
    obtain ⟨own, excluded⟩ : needed.addresses = b.addresses.len ∧
        needed.ports = b.excluded_ports.len := by
      obtain ⟨-, is_⟩ | ⟨-, -, _, _, is_⟩ | ⟨-, _, is_, sized⟩ := layout_answers b <;>
        cases ok_inj (layout.symm.trans is_)
      exact ⟨sized.addresses, sized.ports⟩
    obtain ⟨s₁, _, t₁⟩ := lawful.lookups arenas.lookups
    obtain ⟨s₂, _, t₂⟩ := lawful.servers arenas.servers
    obtain ⟨s₃, _, t₃⟩ := lawful.attempts arenas.attempts
    obtain ⟨s₄, _, t₄⟩ := lawful.connections arenas.connections
    obtain ⟨s₅, _, t₅⟩ := lawful.roundTrips arenas.round_trips
    obtain ⟨s₆, _, t₆⟩ := lawful.addresses arenas.addresses
    obtain ⟨s₇, _, t₇⟩ := lawful.ports arenas.ports
    obtain ⟨r₁, run₁, fits₁⟩ := table_returns .Lookups s₁.len needed.lookups
    obtain ⟨r₂, run₂, fits₂⟩ := table_returns .Servers s₂.len needed.servers
    obtain ⟨r₃, run₃, fits₃⟩ := table_returns .Attempts s₃.len needed.attempts
    obtain ⟨r₄, run₄, fits₄⟩ := table_returns .Connections s₄.len needed.connections
    obtain ⟨r₅, run₅, fits₅⟩ := table_returns .RoundTrips s₅.len needed.round_trips
    obtain ⟨r₆, run₆, fits₆⟩ := table_returns .Addresses s₆.len needed.addresses
    obtain ⟨r₇, run₇, fits₇⟩ := table_returns .Ports s₇.len needed.ports
    have all (has : Lengths mem arenas needed) : r₁ = .Ok () ∧ r₂ = .Ok () ∧ r₃ = .Ok () ∧
        r₄ = .Ok () ∧ r₅ = .Ok () ∧ r₆ = .Ok () ∧ r₇ = .Ok () :=
      ⟨fits₁.2 (has.lookups _ t₁.as_ref), fits₂.2 (has.servers _ t₂.as_ref),
        fits₃.2 (has.attempts _ t₃.as_ref), fits₄.2 (has.connections _ t₄.as_ref),
        fits₅.2 (has.roundTrips _ t₅.as_ref), fits₆.2 (has.addresses _ t₆.as_ref),
        fits₇.2 (has.ports _ t₇.as_ref)⟩
    unfold builder.Builder.build_in
    simp only [layout, checked, Library.result_branch_ok, t₁.as_ref, t₂.as_ref, t₃.as_ref, t₄.as_ref, t₅.as_ref, t₆.as_ref,
      t₇.as_ref, run₁, run₂, run₃, run₄, run₅, run₆, run₇, bind_ok]
    iterate 8
      first
      | cases settings
      | cases r₁
      | cases r₂
      | cases r₃
      | cases r₄
      | cases r₅
      | cases r₆
      | cases r₇
      swap
      · simp only [Library.result_branch_err, Library.result_residual_same, bind_ok]
        exact ⟨_, rfl, by simp, fun sound guess long ⟨_, is_, has⟩ => by
          cases ok_inj is_; first | simpa using all has | cases ok_inj (checked.symm.trans (checked_passes sound guess long))⟩
      simp only [Library.result_branch_ok, bind_ok]
    have same₆ := fits₆.1 rfl
    have same₇ := fits₇.1 rfl
    obtain ⟨r, run⟩ := new_returns lawful now
      { servers := b.limits.servers, work := b.limits.work, udp_reply_bytes := b.udp_reply_bytes,
        retry_least_ms := b.retry_least_ms, first_round_trip_ms := b.first_round_trip_ms,
        sends_per_server := b.sends_per_server, tcp_wait_ms := b.tcp_wait_ms }
      (fun rows is_ => by cases ok_inj (t₆.as_ref.symm.trans is_); exact same₆.trans own)
      (fun rows is_ => by cases ok_inj (t₇.as_ref.symm.trans is_); exact same₇.trans excluded)
    exact ⟨.Ok r, by simp only [run, bind_ok], by simp, fun _ _ _ _ => ⟨r, rfl⟩⟩

end DnsResolver
