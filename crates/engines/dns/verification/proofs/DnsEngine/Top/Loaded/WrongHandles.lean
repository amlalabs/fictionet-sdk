import DnsEngine.Top.Loaded.Handles
import DnsEngine.Top.Loaded.WrongRefused

/-! # A server that gives every zone the same handle

It refuses every record as one outside its zone. `RefusedForAReason` lets it do so when two zones are loaded, for the record is always outside
one of them. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace DnsLoaded.WrongHandles

open Example WrongRefused

theorem one_handle_refuted : ¬ TellsZonesApart (server (.Err .Outside)) := fun apart =>
  absurd (apart (.zone (zone := zone) (s' := ()) zone_given origin_ok rfl)) (by simp)

end DnsLoaded.WrongHandles
