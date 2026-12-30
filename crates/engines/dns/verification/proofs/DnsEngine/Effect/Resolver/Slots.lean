import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Record.Resolver.Tables

/-! # The servers and the queries of one lookup, as the code reads them -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- What the code reads as the places of the lookup at `slot`, `width` for each, is what
`Tables` says they are. -/
private theorem places_val {α : Type} {s part : Slice α} {slot width count first last : Usize}
    (product : slot * width = ok first) (sum : first + count = ok last)
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
      { start := first, «end» := last } = ok part) :
    part.val = (s.val.drop (slot.val * width.val)).take count.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at run
  split at run
  · obtain rfl := ok_inj run
    simp [List.slice, add_val sum, mul_val product]
  · simp at run

theorem servers_of_val (tables : TablesOf mem r t) {slot : Usize} {row : lookup.LookupRow}
    (at_ : t.lookups.val[slot.val]? = some row) {servers : Slice lookup.ServerRow}
    (run : resolver.Resolver.servers_of mem r slot = ok servers) :
    servers.val = t.serversOf r.settings slot row := by
  simp only [resolver.Resolver.servers_of, tables.servers, tables.lookups, bind_ok,
    (slice_index_iff _ _ _).2 at_] at run
  obtain ⟨first, product, run⟩ := bind_ok_inv run
  obtain ⟨last, sum, run⟩ := bind_ok_inv run
  exact places_val product sum run

theorem attempts_of_val (tables : TablesOf mem r t) {slot : Usize} {row : lookup.LookupRow}
    (at_ : t.lookups.val[slot.val]? = some row) {attempts : Slice lookup.Attempt}
    (run : resolver.Resolver.attempts_of mem r slot = ok attempts) :
    attempts.val = t.attemptsOf r.settings slot row := by
  simp only [resolver.Resolver.attempts_of, tables.attempts, tables.lookups, bind_ok,
    (slice_index_iff _ _ _).2 at_] at run
  obtain ⟨first, product, run⟩ := bind_ok_inv run
  obtain ⟨last, sum, run⟩ := bind_ok_inv run
  exact places_val product sum run

end DnsResolver
