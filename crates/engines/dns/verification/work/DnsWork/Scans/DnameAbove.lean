import DnsWork.Names.Below
import DnsWork.Tables.Names
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_store_DNAME

/-! # The work of `dname_above`

The name is compared with the owner of each DNAME record. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.store.Server.dname_above_loop_rounds_le {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) (z : Usize) {x : Slice U8} {a : Usize} (named : Ends x a.val 255) (i : Usize) :
    Bounded (responder.store.Server.dname_above_loop MI s z x a i) ((s.records_len.val - i.val) * 2058) := by
  refine Bounded.scan (turns := fun _ : Unit => responder.store.Server.dname_above_loop MI s z x a) (fun _ i left fits go => ?_) () i
  replace go inside := go inside ()
  have := tables.owner
  rw [responder.store.Server.dname_above_loop]
  bound_done

counted_work responder.store.Server.dname_above (tables : NamesEnd MemoryInst self) (named : Ends x a.val 255)

end fictionet_engine_dns.Counted
