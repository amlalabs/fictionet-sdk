import DnsEngine.Top.Resolver.Choice

/-! # The servers that a lookup has not removed -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- The servers that a lookup has not removed. -/
def left (servers : List lookup.ServerRow) : List Dns.Endpoint :=
  endpoints (servers.filter (!·.removed))

theorem left_same {servers servers' : List lookup.ServerRow}
    (same : servers'.map (fun s => (s.remote, s.removed)) =
      servers.map fun s => (s.remote, s.removed)) : left servers' = left servers := by
  have (l : List lookup.ServerRow) : left l =
      ((l.map fun s => (s.remote, s.removed)).filter (!·.2)).map fun s => epOf(s.1) := by
    simp [left, endpoints, List.filter_map, Function.comp_def]
  rw [this, this, same]

/-- Removing the server at place `k` takes its key out of the list, when no two have one. -/
private theorem removed_ok {α : Type} [DecidableEq α] (key : lookup.ServerRow → α)
    {servers : List lookup.ServerRow} {k : Nat} {s : lookup.ServerRow}
    (at_ : servers[k]? = some s) (apart : (servers.map key).Nodup) :
    ((servers.set k { s with removed := true }).filter (!·.removed)).map key =
      ((servers.filter (!·.removed)).map key).filter (· ≠ key s) := by
  induction servers generalizing k with
  | nil => simp at at_
  | cons first rest ih =>
    obtain ⟨new, apart⟩ := List.nodup_cons.1 apart
    cases k with
    | zero =>
      obtain rfl : first = s := by simpa using at_
      have same : ((rest.filter (!·.removed)).map key).filter
            (fun e => !decide (e = key first)) =
          (rest.filter (!·.removed)).map key :=
        List.filter_eq_self.2 fun e mem => by
          simpa using fun same : e = key first => new (same ▸
            (List.filter_sublist.map key).subset mem)
      cases gone : first.removed <;> simp [gone, same]
    | succ k =>
      have at_ : rest[k]? = some s := by simpa using at_
      have other : key first ≠ key s :=
        fun same => new (same ▸ List.mem_map_of_mem (List.mem_of_getElem? at_))
      cases gone : first.removed <;> simpa [gone, other] using ih at_ apart

theorem left_removed {servers : List lookup.ServerRow} {k : Nat} {s : lookup.ServerRow}
    (at_ : servers[k]? = some s) (apart : (endpoints servers).Nodup) :
    left (servers.set k { s with removed := true }) = (left servers).filter (· ≠ epOf(s.remote)) :=
  removed_ok (fun s => epOf(s.remote)) at_ apart


end DnsResolver
