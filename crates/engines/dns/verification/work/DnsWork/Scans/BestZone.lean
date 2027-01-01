import DnsWork.Names.Below
import DnsWork.Tables.Names
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_store_Server_best_zone_loop

/-! # The work of `best_zone`

The name is compared with the origin of each zone. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.store.Server.best_zone_loop_rounds_le {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) {x : Slice U8} {a : Usize} (named : Ends x a.val 255)
    (rclass : U16) (best : Option Usize) (labels i : Usize) :
    Bounded (responder.store.Server.best_zone_loop MI s x a rclass best labels i) ((s.zones_len.val - i.val) * 1927) := by
  refine Bounded.scan (turns := fun found : Option Usize × Usize => responder.store.Server.best_zone_loop MI s x a rclass found.1 found.2)
    (fun found i left fits go => ?_) (best, labels) i
  replace go inside best labels := go inside (best, labels)
  have := tables.origin
  rw [responder.store.Server.best_zone_loop]
  bound_done

counted_work responder.store.Server.best_zone (tables : NamesEnd MemoryInst self) (named : Ends x a.val 255)

end fictionet_engine_dns.Counted
