import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_store_Server_next_type_loop

/-! # The work of `next_type`

One read of each record. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.store.Server.next_type_loop_rounds_le {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (kind : U16) (next : Option U16) (i : Usize) :
    Bounded (responder.store.Server.next_type_loop MI s kind next i) ((s.records_len.val - i.val) * 3) := by
  refine Bounded.scan (turns := responder.store.Server.next_type_loop MI s kind) (fun next i left fits go => ?_) next i
  rw [responder.store.Server.next_type_loop]
  bound_done

counted_work responder.store.Server.next_type

end fictionet_engine_dns.Counted
