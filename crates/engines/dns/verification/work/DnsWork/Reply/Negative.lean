import DnsWork.Reply.Add
import DnsWork.Tables.Short
import FictionetEngineDnsCounted.responder_resolve_Server_negative

/-! # The work of `negative`

It adds one record, the SOA record of the zone. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.resolve.Server.negative.work {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) {z : Usize} (rcode : U16) (rows : RowsCopied MI s)
    (isZone : z < s.zones_len) : Bounded (responder.resolve.Server.negative MI s reply z rcode) 900 := by
  have short zone c (read : (responder.store.Server.zone MI s z).run = ok (zone, c)) row c' := rows.soa z zone row c c' isZone read
  unfold responder.resolve.Server.negative
  bound_done

end fictionet_engine_dns.Counted
