import DnsWork.Names.Below
import DnsWork.Tables.Names
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_store_Server_cut_of_loop

/-! # The work of `cut_of`

For each NS record, its owner is compared with the origin of the zone and with the name. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.store.Server.cut_of_loop_rounds_le {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) (z : Usize) {x : Slice U8} {a : Usize} (named : Ends x a.val 255)
    {origin : Usize} (isOrigin : ∀ o c, (responder.store.Server.octets MI s).run = ok (o, c) → Ends o origin.val 255)
    (best : Option Usize) (labels i : Usize) :
    Bounded (responder.store.Server.cut_of_loop MI s z x a origin best labels i) ((s.records_len.val - i.val) * 3980) := by
  refine Bounded.scan (turns := fun found : Option Usize × Usize => responder.store.Server.cut_of_loop MI s z x a origin found.1 found.2)
    (fun found i left fits go => ?_) (best, labels) i
  replace go inside best labels := go inside (best, labels)
  have := tables.owner
  rw [responder.store.Server.cut_of_loop]
  bound_done

/-- `cut_of`, for a zone that is held. -/
theorem responder.store.Server.cut_of.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) {z : Usize} (isZone : z < s.zones_len) {x : Slice U8} {a : Usize}
    (named : Ends x a.val 255) : Bounded (responder.store.Server.cut_of MI s z x a) (s.records_len.val * 3980 + 3) := by
  have isOrigin (row : responder.ZoneRow) (c : Nat) (run : (responder.store.Server.zone MI s z).run = ok (row, c)) (o : Slice U8) (c' : Nat) :=
    tables.origin z row c o c' isZone run
  unfold responder.store.Server.cut_of
  bound_done

end fictionet_engine_dns.Counted
