import DnsWork.Names.Below
import DnsWork.Tables.Names
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_store_Server_is_blocked_loop

/-! # The work of `is_blocked`

The name is compared with each blocked name. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.store.Server.is_blocked.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (tables : NamesEnd MI s) {x : Slice U8} {a : Usize} (named : Ends x a.val 255) :
    Bounded (responder.store.Server.is_blocked MI s x a) (s.blocked_len.val * 1796 + 2) := by
  have blocked := tables.blocked
  have turns (rows : Slice responder.BlockedRow) (view : MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref s.arenas.blocked = ok rows)
      (i : Usize) : Bounded (responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x a rows i)
        ((s.blocked_len.val - i.val) * 1796) := by
    refine Bounded.scan (turns := fun _ : Unit => responder.store.Server.is_blocked_loop MI _ _ _ _ _ _ _ _ _ _ _ _ x a rows)
        (fun _ i left fits go => ?_) () i
    replace go inside := go inside ()
    rw [responder.store.Server.is_blocked_loop]
    bound_done
  unfold responder.store.Server.is_blocked
  bound_done

end fictionet_engine_dns.Counted
