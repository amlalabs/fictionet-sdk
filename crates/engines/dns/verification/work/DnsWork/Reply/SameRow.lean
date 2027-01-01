import DnsEngine.Effect.Responder.Store.Kinds
import DnsWork.Names.SameName
import DnsWork.Tables.Names
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_resolve_Server_same_as_row

/-! # The work of a comparison with an alias

`add_once` compares a row with the records that led to the last name. Those are CNAME and DNAME records, whose data is one name, so a comparison
takes no more steps than two names do. -/

open Aeneas Aeneas.Std Result Counted DnsWork

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.store.same_octets_loop_rounds_le {x y : Slice U8} (a alen b i : Usize) :
    Bounded (responder.store.same_octets_loop x a alen y b i) ((alen.val - i.val) * 3) := by
  refine Bounded.scan (turns := fun _ : Unit => responder.store.same_octets_loop x a alen y b) (fun _ i left fits go => ?_) () i
  replace go inside := go inside ()
  rw [responder.store.same_octets_loop]
  bound_done

counted_work responder.store.same_octets

theorem responder.store.same_data.work {kind : U16} {x y : Slice U8} {a alen b blen : Usize} (isAlias : IsAlias kind) (short : blen.val ≤ 255)
    (named : Ends y b.val 255) : Bounded (responder.store.same_data kind x a alen y b blen) 1300 := by
  unfold responder.store.same_data responder.store.one_name
  rcases isAlias with rfl | rfl
  · rw [DnsEffect.Responder.Store.CNAME_eq]
    bound_done
  · rw [DnsEffect.Responder.Store.DNAME_eq, DnsEffect.Responder.Store.SOA_eq, DnsEffect.Responder.Store.MX_eq]
    bound_done

theorem responder.resolve.Server.same_as_row.work {M Z R B O S X : Type _} (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) {r : fictionet_proto_dns.dns_message.Record} {row : responder.RecordRow} (isAlias : IsAlias r.kind)
    (owner : ∀ o c, (responder.store.Server.octets MI s).run = ok (o, c) → Ends o row.owner.val 255)
    (target : IsAlias row.kind → row.data_len.val ≤ 255 ∧ ∀ o c, (responder.store.Server.octets MI s).run = ok (o, c) → Ends o row.data.val 255) :
    Bounded (responder.resolve.Server.same_as_row MI s r row) 2600 := by
  have same (alike : ¬ (r.kind != row.kind || r.class != row.class) = true) : IsAlias row.kind := by
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at alike
    exact alike.1 ▸ isAlias
  have short (alike : ¬ (r.kind != row.kind || r.class != row.class) = true) : row.data_len.val ≤ 255 := (target (same alike)).1
  have named o c (alike : ¬ (r.kind != row.kind || r.class != row.class) = true) := (target (same alike)).2 o c
  unfold responder.resolve.Server.same_as_row
  bound_done

end fictionet_engine_dns.Counted
