import DnsWork.Names.SameName
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_store_Server_first_at_loop
import FictionetEngineDnsCounted.responder_store_Server_exists_at

/-! # The work of `first_at`

One comparison of names a record. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

counted_work responder.store.Server.owned_by {m : Nat} (named : Ends x a.val m)

theorem responder.store.Server.first_at_loop_rounds_le {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (z : Usize) {x : Slice U8} {a : Usize} (kind : Option U16) (named : Ends x a.val 255) (i : Usize) :
    Bounded (responder.store.Server.first_at_loop MI s z x a kind i) ((s.records_len.val - i.val) * 1285) := by
  refine Bounded.scan (turns := fun _ : Unit => responder.store.Server.first_at_loop MI s z x a kind) (fun _ i left fits go => ?_) () i
  replace go inside := go inside ()
  rw [responder.store.Server.first_at_loop]
  bound_done

counted_work responder.store.Server.first_at (named : Ends x a.val 255)
counted_work responder.store.Server.exists_at (named : Ends x a.val 255)

end fictionet_engine_dns.Counted
