import DnsWork.Names.SameName
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_resolve_Server_rrset_among_loop
import FictionetEngineDnsCounted.responder_resolve_Server_followed_loop

/-! # The work of a walk over the records of the reply

`rrset_among` compares the owner of a row with the owners of the records, and `followed` a name with the owners of the aliases. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.resolve.Server.rrset_among.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (first stop : Usize) (row : responder.RecordRow)
    (owned : ∀ o c, (responder.store.Server.octets MI s).run = ok (o, c) → Ends o row.owner.val 255) :
    Bounded (responder.resolve.Server.rrset_among MI s first stop row) ((stop.val - first.val) * 1282 + 2) := by
  have turns (stage : Slice U8) (n : Usize) : Bounded (responder.resolve.Server.rrset_among_loop MI s.zones_len s.records_len s.blocked_len
      s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch
      stop row stage n) ((stop.val - n.val) * 1282) := by
    refine Bounded.scan (turns := fun _ : Unit => responder.resolve.Server.rrset_among_loop MI _ _ _ _ _ _ _ _ _ _ _ _ stop row stage)
      (fun _ n left fits go => ?_) () n
    replace go inside := go inside ()
    rw [responder.resolve.Server.rrset_among_loop]
    bound_done
  unfold responder.resolve.Server.rrset_among
  bound_done

theorem responder.resolve.Server.followed.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (a : Usize)
    (named : ∀ stage, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage → Ends stage a.val 255) :
    Bounded (responder.resolve.Server.followed MI s reply a) (reply.answers.val * 1282 + 2) := by
  have turns (stage : Slice U8) (named : Ends stage a.val 255) (n : Usize) : Bounded (responder.resolve.Server.followed_loop MI s.zones_len
      s.records_len s.blocked_len s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
      s.arenas.sections s.scratch reply a stage n) ((reply.answers.val - n.val) * 1282) := by
    refine Bounded.scan (turns := fun _ : Unit => responder.resolve.Server.followed_loop MI _ _ _ _ _ _ _ _ _ _ _ _ reply a stage)
      (fun _ n left fits go => ?_) () n
    replace go inside := go inside ()
    rw [responder.resolve.Server.followed_loop]
    bound_done
  unfold responder.resolve.Server.followed
  bound_done

end fictionet_engine_dns.Counted
