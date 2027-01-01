import DnsWork.Reply.Negative
import DnsWork.Scans.Blocked
import FictionetEngineDnsCounted.responder_resolve_Server_nxdomain
import FictionetEngineDnsCounted.responder_resolve_Server_outside

/-! # The work of a name that no zone has -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (reply : responder.write.Reply)

theorem responder.resolve.Server.outside.work (tables : NamesEnd MI s) {a : Usize}
    (named : ∀ stage, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage → Ends stage a.val 255) :
    Bounded (responder.resolve.Server.outside MI s reply a) (s.blocked_len.val * 1796 + 4) := by
  unfold responder.resolve.Server.outside
  bound_done

theorem responder.resolve.Server.nxdomain.work (tables : NamesEnd MI s) (rows : RowsCopied MI s) {z : Usize} (isZone : z < s.zones_len) {a : Usize}
    (len : Usize) (ask : responder.Ask)
    (named : ∀ stage, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage → Ends stage a.val 255) :
    Bounded (responder.resolve.Server.nxdomain MI s reply z a len ask) (s.blocked_len.val * 1796 + 910) := by
  unfold responder.resolve.Server.nxdomain
  bound_done

end fictionet_engine_dns.Counted
