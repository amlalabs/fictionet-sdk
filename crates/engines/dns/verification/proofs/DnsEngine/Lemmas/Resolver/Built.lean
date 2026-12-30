import DnsEngine.Effect.Resolver.Fill
import DnsEngine.Record.Resolver.Shape
import DnsEngine.Record.Resolver.Memory
import DnsEngine.Top.Resolver.Settings

/-! # A new resolver has its shape -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {A M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {now : fictionet_core.Time} {arenas : resolver.Arenas M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P}

/-- An empty row fits in its places whatever they hold. -/
private theorem empty_fits (set : resolver.Settings) (time : U64) (t : Tables) (slot : Usize) :
    RowFits set time lookup.LookupRow.EMPTY (t.serversOf set slot lookup.LookupRow.EMPTY)
      (t.attemptsOf set slot lookup.LookupRow.EMPTY) := by
  constructor <;> simp [lookup.LookupRow.EMPTY, Tables.serversOf, Tables.attemptsOf, endpoints]

private theorem new_shape (lawful : MemoryLawful mem)
    {set : resolver.Settings} (fit : SettingsFit set)
    {addresses : Slice fictionet_core.addresses.Address} {ports : Slice U16}
    {lookups : Slice lookup.LookupRow} {servers : Slice lookup.ServerRow}
    {attempts : Slice lookup.Attempt} {trips : Slice round_trips.RoundTrip}
    (lookups_ : mem.coreconvertAsRefSelf_LookupsSliceLookupRowInst.as_ref arenas.lookups =
      ok lookups)
    (servers_ : mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref arenas.servers =
      ok servers)
    (attempts_ : mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst.as_ref arenas.attempts =
      ok attempts)
    (trips_ : mem.coreconvertAsRefSelf_RoundTripsSliceRoundTripInst.as_ref arenas.round_trips =
      ok trips)
    (serverPlaces : servers.val.length = lookups.val.length * set.servers.val)
    (attemptPlaces : attempts.val.length = lookups.val.length * set.work.val)
    (some_ : 0 < trips.val.length)
    (run : resolver.Resolver.new mem now set addresses ports arenas = ok r) : Shaped mem r := by
  unfold resolver.Resolver.new at run
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨rows, fills, run⟩ := bind_ok_inv run
  obtain ⟨⟨links, back₁⟩, takes₁, run⟩ := bind_ok_inv run
  obtain ⟨links', fills₁, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back₂⟩, takes₂, run⟩ := bind_ok_inv run
  obtain ⟨trips', fills₂, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back₃⟩, takes₃, run⟩ := bind_ok_inv run
  obtain ⟨addresses', copies, run⟩ := bind_ok_inv run
  obtain ⟨⟨_, back₄⟩, takes₄, run⟩ := bind_ok_inv run
  obtain ⟨ports', copies', run⟩ := bind_ok_inv run
  cases ok_inj run
  obtain ⟨_, _, links_⟩ := lawful.connections arenas.connections
  obtain ⟨_, _, own_⟩ := lawful.addresses arenas.addresses
  obtain ⟨_, _, out_⟩ := lawful.ports arenas.ports
  obtain ⟨rfl, puts⟩ := viewed lawful.lookups lookups_ takes
  obtain ⟨rfl, puts₁⟩ := viewed lawful.connections links_.as_ref takes₁
  obtain ⟨rfl, puts₂⟩ := viewed lawful.roundTrips trips_ takes₂
  obtain ⟨rfl, puts₃⟩ := viewed lawful.addresses own_.as_ref takes₃
  obtain ⟨rfl, puts₄⟩ := viewed lawful.ports out_.as_ref takes₄
  have rows_ := fill_ok fills
  have trips'_ := fill_ok fills₂
  refine ⟨⟨rows, servers, attempts, links', trips', addresses', ports'⟩, {
    lookups := puts _ (by simp [rows_]), servers := servers_, attempts := attempts_
    connections := puts₁ _ (by simp [fill_ok fills₁]), roundTrips := puts₂ _ (by simp [trips'_])
    addresses := puts₃ _ (copy_ok copies).2, ports := puts₄ _ (copy_ok copies').2 }, {
    settings := fit
    now := by scalar_tac
    servers := by simpa [rows_] using serverPlaces
    attempts := by simpa [rows_] using attemptPlaces
    oldest := by simpa [trips'_] using some_
    means := by simp [trips'_, round_trips.RoundTrip.EMPTY]
    rows := fun slot row at_ => ?_ }⟩
  obtain ⟨_, -, rfl⟩ := List.getElem?_map .. ▸ rows_ ▸ at_ |> Option.map_eq_some_iff.1
  exact empty_fits ..

/-- A resolver that `build_in` gives has its shape. A slice of rows has fewer than
`usize::MAX`, since Rust has no slice of more than `isize::MAX` octets. -/
theorem built_shape (lawful : MemoryLawful mem)
    {b : builder.Builder A}
    (short : ∀ rows, mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref arenas.servers =
      ok rows → rows.length < Usize.max)
    (run : builder.Builder.build_in mem b now arenas = ok (.Ok r)) : Shaped mem r := by
  obtain ⟨checked, ⟨⟨lookups, lookups_, many⟩, ⟨servers, servers_, each⟩,
    ⟨attempts, attempts_, each'⟩, trips, trips_, all⟩, new⟩ := build_in_ok run
  obtain ⟨⟨-, some_, works, -, few, -, -, sends, ⟨least, most⟩, ⟨first, first'⟩, waits⟩, long⟩ :=
    checked_ok b checked
  obtain ⟨_, run, product⟩ := of_each_ok b.limits.lookups b.limits.servers
  obtain rfl := ok_inj (each.symm.trans run)
  obtain ⟨_, run', product'⟩ := of_each_ok b.limits.lookups b.limits.work
  obtain rfl := ok_inj (each'.symm.trans run')
  have := short _ servers_
  have most_ : 64512 ≤ Usize.max := by scalar_tac
  simp only [TimersSpec.TickRate.s, TimersSpec.TickRate.millisecond] at least most first first'
  simp only [Slice.len_val, Slice.length] at product product' this
  have many : lookups.val.length = b.limits.lookups.val := by simp [← many]
  have all : trips.val.length = 1024 := by
    simpa [round_trips.ROUND_TRIPS] using congrArg UScalar.val all
  refine new_shape lawful ?_ lookups_ servers_ attempts_ trips_ ?_ ?_ (by omega) new
  · exact {
      servers := some_, work := works, sends, retry := ⟨by simp only; omega, by simp only; omega⟩
      first := ⟨by simp only; omega, by simp only; omega⟩, tcpWait := ⟨waits, long⟩ }
  · rw [many]; simp only; omega
  · rw [many]; simp only; omega

end DnsResolver
