import DnsWork.Names.Below
import DnsWork.Reply.Add
import FictionetEngineDnsCounted.responder_resolve_Server_looked_up_loop


/-! # The work of `looked_up`

The host of each earlier record is compared with the host. -/

open Aeneas Aeneas.Std Result Counted DnsWork fictionet_engine_dns

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type _}

/-- If the record `r` names a host, then its owner and the host are names in the stage. -/
structure HostEnds (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (r : fictionet_proto_dns.dns_message.Record) :
    Prop where
  owner : ∀ stage found c, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage →
    (Counted.responder.resolve.target r.kind r.class stage r.data.start).run = ok (some found, c) → Ends stage r.name.wire.start.val 255
  host : ∀ stage t six c, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage →
    (Counted.responder.resolve.target r.kind r.class stage r.data.start).run = ok (some (t, six), c) → Ends stage t.val 255

end DnsWork

namespace fictionet_engine_dns.Counted

theorem responder.resolve.Server.wanted.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (r : fictionet_proto_dns.dns_message.Record) (pick : responder.resolve.Pick) (names : HostEnds MI s r) :
    Bounded (responder.resolve.Server.wanted MI s r pick) 1797 := by
  obtain ⟨owner, host⟩ := names
  unfold responder.resolve.Server.wanted
  bound_done

theorem responder.resolve.Server.looked_up.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (first stop : Usize) (pick : responder.resolve.Pick) (r : fictionet_proto_dns.dns_message.Record)
    (t : Usize)
    (hosts : ∀ n r c, n < stop → (responder.write.Server.row MI s n).run = ok (r, c) → HostEnds MI s r)
    (named : ∀ stage, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage → Ends stage t.val 255) :
    Bounded (responder.resolve.Server.looked_up MI s first stop pick r t) ((stop.val - first.val) * 3078 + 1) := by
  have turns (n : Usize) : Bounded (responder.resolve.Server.looked_up_loop MI s stop pick r t n) ((stop.val - n.val) * 3078) := by
    refine Bounded.scan (turns := fun _ : Unit => responder.resolve.Server.looked_up_loop MI s stop pick r t)
      (fun _ n left fits go => ?_) () n
    replace go inside := go inside ()
    rw [responder.resolve.Server.looked_up_loop]
    bound_done
  unfold responder.resolve.Server.looked_up
  bound_done

end fictionet_engine_dns.Counted
