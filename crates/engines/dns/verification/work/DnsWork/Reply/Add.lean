import DnsWork.Reply.Octets
import DnsWork.Tables.Names
import FictionetEngineDnsCounted.responder_resolve_Server_add

/-! # The work of `add`

The octets of the owner and of the data are copied, and a record is written. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.resolve.Server.add.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (part : responder.resolve.Part) (i : Usize)
    (owner : responder.resolve.Owner) {octets : Nat} (short : ∀ row c, (responder.store.Server.record MI s i).run = ok (row, c) →
      copied row ≤ octets) :
    Bounded (responder.resolve.Server.add MI s reply part i owner) (octets + 30) := by
  unfold responder.resolve.Server.add
  unfold copied at short
  bound_done

end fictionet_engine_dns.Counted
