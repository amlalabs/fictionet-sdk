import DnsWork.Names.SameName
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_resolve_Server_serves_cut_loop

/-! # The work of `serves_cut`

One comparison of names a record. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.resolve.Server.serves_cut_loop_rounds_le {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (z : Usize) {x : Slice U8} {a : Usize} (named : Ends x a.val 255) (i : Usize) :
    Bounded (responder.resolve.Server.serves_cut_loop MI s z x a i) ((s.records_len.val - i.val) * 1282) := by
  refine Bounded.scan (turns := fun _ : Unit => responder.resolve.Server.serves_cut_loop MI s z x a) (fun _ i left fits go => ?_) () i
  replace go inside := go inside ()
  rw [responder.resolve.Server.serves_cut_loop]
  bound_done

counted_work responder.resolve.Server.serves_cut (named : Ends x a.val 255)

end fictionet_engine_dns.Counted
