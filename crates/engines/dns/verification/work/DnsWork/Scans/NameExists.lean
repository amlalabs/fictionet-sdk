import DnsWork.Names.Below
import DnsWork.Tables.Names
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_store_Server_name_exists_loop

/-! # The work of `name_exists`

One look whether a record's owner is at or below the name, for each record. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.store.Server.name_exists_loop_rounds_le {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) (z : Usize) {x : Slice U8} {a : Usize} {m : Nat} (named : Ends x a.val m)
    (i : Usize) :
    Bounded (responder.store.Server.name_exists_loop MI s z x a i) ((s.records_len.val - i.val) * ((765 + 11 * m) / 2 + 13)) := by
  refine Bounded.scan (turns := fun _ : Unit => responder.store.Server.name_exists_loop MI s z x a) (fun _ i left fits go => ?_) () i
  replace go inside := go inside ()
  have := tables.owner
  rw [responder.store.Server.name_exists_loop]
  bound_done

counted_work responder.store.Server.name_exists {m : Nat} (tables : NamesEnd MemoryInst self) (named : Ends x a.val m)

end fictionet_engine_dns.Counted
