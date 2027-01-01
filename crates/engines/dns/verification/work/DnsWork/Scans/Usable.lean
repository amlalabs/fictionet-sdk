import DnsWork.Scans.BestZone
import DnsWork.Scans.CutOf
import DnsWork.Scans.ServesCut
import FictionetEngineDnsCounted.responder_resolve_Server_usable

/-! # The work of `usable`

One look for the zone of the host, one for the cut above it, and one for the host among the servers of the cuts. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.resolve.Server.usable.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) {x : Slice U8} {t : Usize} (cls : U16)
    (stage : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x) (named : Ends x t.val 255)
    (inUse : ∀ z c, (responder.store.Server.best_zone MI s x t cls).run = ok (some z, c) → z < s.zones_len) :
    Bounded (responder.resolve.Server.usable MI s t cls) (s.zones_len.val * 1927 + s.records_len.val * 5262 + 10) := by
  unfold responder.resolve.Server.usable
  bound_done

end fictionet_engine_dns.Counted
