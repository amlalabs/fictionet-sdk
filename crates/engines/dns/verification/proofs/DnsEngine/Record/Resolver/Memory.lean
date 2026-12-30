import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Record.Resolver.Tables
import DnsEngine.Record.Responder.Arena

/-! # The memory of a resolver

The theorems on calls that write hold for every `Memory` whose tables are `Lawful`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsResponderArena (Lawful)

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type}

/-- Writing back a slice of the same length to a table of the resolver's memory stores that
slice. This is what arrays, `Vec` and slices do. -/
structure MemoryLawful (mem : resolver.Memory M L S T C R D P) : Prop where
  lookups : Lawful mem.coreconvertAsRefSelf_LookupsSliceLookupRowInst
    mem.coreconvertAsMutSelf_LookupsSliceLookupRowInst
  servers : Lawful mem.coreconvertAsRefSelf_ServersSliceServerRowInst
    mem.coreconvertAsMutSelf_ServersSliceServerRowInst
  attempts : Lawful mem.coreconvertAsRefSelf_AttemptsSliceAttemptInst
    mem.coreconvertAsMutSelf_AttemptsSliceAttemptInst
  connections : Lawful mem.coreconvertAsRefSelf_ConnectionsSliceConnectionRowInst
    mem.coreconvertAsMutSelf_ConnectionsSliceConnectionRowInst
  roundTrips : Lawful mem.coreconvertAsRefSelf_RoundTripsSliceRoundTripInst
    mem.coreconvertAsMutSelf_RoundTripsSliceRoundTripInst
  addresses : Lawful mem.coreconvertAsRefSelf_AddressesSliceAddressInst
    mem.coreconvertAsMutSelf_AddressesSliceAddressInst
  ports : Lawful mem.coreconvertAsRefSelf_PortsSliceU16Inst
    mem.coreconvertAsMutSelf_PortsSliceU16Inst

/-- What `as_mut` hands out is the table, and what is written back is the new one. -/
theorem viewed {A Row : Type} {ref : core.convert.AsRef A (Slice Row)}
    {put : core.convert.AsMut A (Slice Row)} (lawful : Lawful ref put) {x : A}
    {rows view : Slice Row} {back : Slice Row → A} (is_ : ref.as_ref x = ok rows)
    (takes : put.as_mut x = ok (view, back)) :
    view = rows ∧ ∀ new : Slice Row, new.val.length = view.val.length →
      ref.as_ref (back new) = ok new := by
  obtain ⟨s, back', law⟩ := lawful x
  obtain rfl := ok_inj (is_.symm.trans law.as_ref)
  cases ok_inj (takes.symm.trans law.as_mut)
  exact ⟨rfl, fun new same => law.write_back new (by simpa using same)⟩

/-- `as_mut` returns: it hands out the table, and what is written back is the new one. -/
theorem view_returns {A Row : Type} {ref : core.convert.AsRef A (Slice Row)}
    {put : core.convert.AsMut A (Slice Row)} (lawful : Lawful ref put) {x : A}
    {rows : Slice Row} (is_ : ref.as_ref x = ok rows) :
    put.as_mut x ⦃ view back => view = rows ∧ ∀ new : Slice Row, new.length = rows.length →
      ref.as_ref (back new) = ok new ⦄ := by
  obtain ⟨view, back, law⟩ := lawful x
  obtain rfl := ok_inj (is_.symm.trans law.as_ref)
  simpa [law.as_mut] using law.write_back

/-- Changing one row of a table: the row was there, and only it is another now. -/
theorem written {A Row : Type} {ref : core.convert.AsRef A (Slice Row)}
    {put : core.convert.AsMut A (Slice Row)} (lawful : Lawful ref put) {x : A}
    {rows view new : Slice Row} {back : Slice Row → A} {i : Usize} {row : Row}
    (is_ : ref.as_ref x = ok rows) (takes : put.as_mut x = ok (view, back))
    (puts : Slice.update view i row = ok new) :
    i.val < rows.val.length ∧ ref.as_ref (back new) = ok new ∧
      new.val = rows.val.set i.val row := by
  obtain ⟨rfl, back_⟩ := viewed lawful is_ takes
  obtain ⟨inside, set⟩ := slice_update_ok puts
  exact ⟨inside, back_ _ (by simp [set]), set⟩

/-- Changing one row of a table through `index_mut`. -/
theorem row_put {A Row : Type} {ref : core.convert.AsRef A (Slice Row)}
    {put : core.convert.AsMut A (Slice Row)} (lawful : Lawful ref put) {x : A}
    {rows view : Slice Row} {back : Slice Row → A} {i : Usize} {row : Row} {puts : Row → Slice Row}
    (is_ : ref.as_ref x = ok rows) (takes : put.as_mut x = ok (view, back))
    (place : Slice.index_mut_usize view i = ok (row, puts)) :
    rows.val[i.val]? = some row ∧ ∀ new, ref.as_ref (back (puts new)) = ok (puts new) ∧
      (puts new).val = rows.val.set i.val new := by
  obtain ⟨rfl, back_⟩ := viewed lawful is_ takes
  obtain ⟨at_, puts_⟩ := slice_index_mut_ok place
  exact ⟨at_, fun new => ⟨back_ _ (by simp [puts_]), puts_ new⟩⟩

/-- Changing the `n` rows of a table from `a` on through `index_mut`. -/
theorem range_put {A Row : Type} {ref : core.convert.AsRef A (Slice Row)}
    {put : core.convert.AsMut A (Slice Row)} (lawful : Lawful ref put) {x : A}
    {rows view part : Slice Row} {back : Slice Row → A} {puts : Slice Row → Slice Row}
    {a n b : Usize} (is_ : ref.as_ref x = ok rows) (takes : put.as_mut x = ok (view, back))
    (sum : a + n = ok b)
    (place : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Row) view
      { start := a, «end» := b } = ok (part, puts)) :
    part.val = (rows.val.drop a.val).take n.val ∧ ∀ new, new.val.length = part.val.length →
      ref.as_ref (back (puts new)) = ok (puts new) ∧
      ((puts new).val.drop a.val).take n.val = new.val ∧
      ∀ j, j < a.val ∨ a.val + n.val ≤ j → (puts new).val[j]? = rows.val[j]? := by
  obtain ⟨rfl, back_⟩ := viewed lawful is_ takes
  obtain ⟨part_, long, puts_⟩ := slice_range_mut_ok sum place
  refine ⟨part_, fun new same => ?_⟩
  obtain ⟨size, inside, outside⟩ := puts_ new (same.trans long)
  exact ⟨back_ _ size, inside, outside⟩

/-- A resolver has one set of tables. -/
theorem TablesOf.unique {mem : resolver.Memory M L S T C R D P}
    {r : resolver.Resolver M L S T C R D P} {t t' : Tables}
    (one : TablesOf mem r t) (other : TablesOf mem r t') : t = t' := by
  cases t; cases t'
  simp only [Tables.mk.injEq]
  exact ⟨ok_inj (one.lookups.symm.trans other.lookups),
    ok_inj (one.servers.symm.trans other.servers),
    ok_inj (one.attempts.symm.trans other.attempts),
    ok_inj (one.connections.symm.trans other.connections),
    ok_inj (one.roundTrips.symm.trans other.roundTrips),
    ok_inj (one.addresses.symm.trans other.addresses), ok_inj (one.ports.symm.trans other.ports)⟩

end DnsResolver
