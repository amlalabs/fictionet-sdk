import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Search
import DnsEngine.Lemmas.Resolver.Endpoint

/-! # Whose round trips a remembered mean counts -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- The row is that of the address `host` and the server `server`. -/
def Pair (host : Address) (server : Endpoint) (row : round_trips.RoundTrip) : Prop :=
  addrOf(row.local) = addrOf(host) ∧ epOf(row.remote) = epOf(server)

private theorem pair_iff (host : Address) (server : Endpoint) (row : round_trips.RoundTrip) :
    Pair host server row ↔ row.local = host ∧ row.remote = server :=
  and_congr (DnsEngineConfig.address_inj _ _) (DnsEngineConfig.endpoint_inj _ _)

theorem place_ok (rows : Slice round_trips.RoundTrip) (host : Address) (server : Endpoint) :
    ∃ r, round_trips.place rows host server = ok r ∧
      match r with
      | some k => ∃ row, rows.val[k.val]? = some row ∧ Pair host server row
      | none => ∀ row ∈ rows.val, ¬ Pair host server row := by
  obtain ⟨r, answer, found⟩ := search (n := Slice.len rows)
    (fits := fun j => ∃ row, rows.val[j]? = some row ∧ Pair host server row)
    (hit := some) (miss := none) (loop := round_trips.place_loop rows host server)
    (turn := fun i below => by
      have below : i.val < rows.val.length := by simpa using below
      rw [round_trips.place_loop.eq_def]
      by_cases address : rows.val[i.val].local = host <;>
        by_cases remote : rows.val[i.val].remote = server <;>
        simp [show i < Slice.len rows by simpa using below, index_eq rows i below, pair_iff,
          AddressSame.address_eq,
          AddressSame.endpoint_eq, List.getElem?_eq_getElem below, address, remote])
    (stop := fun i past => by
      rw [round_trips.place_loop.eq_def]
      simp [show ¬ i < Slice.len rows by simpa using past]) 0#usize
  refine ⟨r, answer, ?_⟩
  rcases found with ⟨k, _, _, fit, _, rfl⟩ | ⟨none_, rfl⟩
  · exact fit
  · intro row mem fit
    obtain ⟨j, lt, is⟩ := List.getElem_of_mem mem
    exact none_ j (by simp) (by simpa using lt) ⟨row, by simp [lt, is], fit⟩

/-- RFC 1035 7.2: "this information should be kept on a per address basis": the mean a
query's wait comes from is that of its own source address and its own server, port and
all, and there is none only when the table holds none for them. -/
theorem mean_rfc (rows : Slice round_trips.RoundTrip) (host : Address) (server : Endpoint) :
    ∃ r, round_trips.mean rows host server = ok r ∧
      match r with
      | some mean => ∃ row ∈ rows.val, Pair host server row ∧ row.mean = mean
      | none => ∀ row ∈ rows.val, ¬ Pair host server row := by
  obtain ⟨r, answer, found⟩ := place_ok rows host server
  unfold round_trips.mean
  cases r with
  | none => exact ⟨none, by simp [answer], found⟩
  | some k =>
    obtain ⟨row, at_, pair⟩ := found
    exact ⟨some row.mean, by simp [answer, Slice.index_usize, at_], row,
      List.mem_of_getElem? at_, pair, rfl⟩

end DnsResolver
