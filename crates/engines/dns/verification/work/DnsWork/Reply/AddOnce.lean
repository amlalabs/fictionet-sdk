import DnsWork.Reply.Add
import DnsWork.Reply.SameRow
import FictionetEngineDnsCounted.responder_resolve_Server_add_once_loop

/-! # The work of `add_once`

The row is compared with each record before the last name, and copied. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.resolve.Server.add_once.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (before : Usize) {d : Usize} (tables : NamesEnd MI s)
    (inUse : d < s.records_len)
    (aliases : ∀ n r c, n < before → (responder.write.Server.row MI s n).run = ok (r, c) → IsAlias r.kind) {octets : Nat}
    (short : ∀ row c, (responder.store.Server.record MI s d).run = ok (row, c) → copied row ≤ octets) :
    Bounded (responder.resolve.Server.add_once MI s reply before d) (before.val * 2610 + octets + 40) := by
  have turns row c (read : (responder.store.Server.record MI s d).run = ok (row, c)) (n : Usize) :
      Bounded (responder.resolve.Server.add_once_loop MI s reply before d row n) ((before.val - n.val) * 2610 + (octets + 30)) := by
    have owner o c' := tables.owner d row c o c' inUse read
    have target := tables.target d row c inUse read
    refine Bounded.walk (n := before) (turns := fun _ : Unit => responder.resolve.Server.add_once_loop MI s reply before d row) (fun _ _ => True)
      (fun _ n => (before.val - n.val) * 2610 + (octets + 30)) (found := ()) (fun _ n _ go => ?_) trivial
    rw [responder.resolve.Server.add_once_loop.eq_def]
    by_cases lt : n < before
    · replace go next step := go lt () next step trivial
      have seen r c := aliases n r c lt
      have : before.val - n.val ≠ 0 := by scalar_tac
      bound_done
    · have copied := responder.resolve.Server.add.work MI s reply .Answer d .Own short
      rw [ite_eq_right lt]
      bound_done
  unfold responder.resolve.Server.add_once
  bound_done

end fictionet_engine_dns.Counted
