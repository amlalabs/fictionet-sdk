import DnsEngine.Top.Loaded.Given

/-! # Each zone has a handle of its own

`add_zone` gives the program a handle, and the program names the zone by it when it loads a record. If two zones had the same handle, the
program could not say which of them a record is for. The server could then refuse the record as one of the other zone, and `RefusedForAReason`
would call that a reason. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsLoaded

/-- Whatever was loaded, no two zones have the same handle. -/
def TellsZonesApart {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s → (loads.zones.map Prod.fst).Nodup

end DnsLoaded
