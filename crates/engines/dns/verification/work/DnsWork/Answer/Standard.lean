import DnsEngine.Lemmas.Responder.Writes.Replies
import DnsWork.Reply.Lookup
import DnsWork.Write.Finish
import FictionetEngineDnsCounted.responder_resolve_Server_standard

/-! # The work to answer a question

The lookup, and then the reply that it built, or the one that says that there was no room for it. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderEchoed DnsResponderLookupDone DnsEffect.Responder.Resolve
open DnsResponderFull (Seats)
open DnsResponderLookup (staged0)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat}
  {s : responder.Server M Z R B O S X} {query : Slice U8} {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query}
  {asked : responder.read.Asked} {t : S} {len : Usize} {st : Slice U8}

theorem update_within {α : Type} {n : Usize} {v a : Array α n} {i : Usize} {x : α} (run : Array.update v i x = ok a) : i.val < n.val := by
  by_contra outside
  have none_ : v[i]? = none := by simpa using outside
  simp [Array.update, none_] at run

/-- A name that is copied has 255 octets at most: there is no place for more. -/
theorem copied_loop_work (x : Slice U8) («at» len : Usize) {left : Nat} :
    ∀ (copy : names.Name) (i : Usize), 255 - i.val = left → Bounded (Counted.names.Name.copied_loop x «at» len copy i) (left + 1) := by
  induction left with
  | zero =>
    intro copy i isLeft
    rw [Counted.names.Name.copied_loop]
    refine Gives.bounded (.ite (fun _ => .after .tick fun _ _ _ => .lift fun _ _ => .lift fun _ _ => .lift fun a update => ?_)
        fun _ => .pure (by omega))
    have : i.val < 255 := update_within update
    omega
  | succ left ih =>
    intro copy i isLeft
    rw [Counted.names.Name.copied_loop]
    bound_done

theorem copied_work (x : Slice U8) («at» len : Usize) : Bounded (Counted.names.Name.copied x «at» len) 257 := by
  have loop := copied_loop_work x «at» len names.Name.ROOT 0#usize rfl
  unfold Counted.names.Name.copied
  bound_done

theorem standard_gives (law : DnsResponderArena.MemoryLawful MI) (content : DoneContent MI)
    (taken : QuestionTaken MI config s query m q Q asked t len st)
    (notTransfer : ¬ (q.qtype.val = 251 ∨ q.qtype.val = 252)) (seats : Seats MI s most) (on : responder.Transport)
    (truncate : responder.Truncate) {out : Slice U8} (short : out.length + 65600 ≤ Usize.max) (ask : responder.Ask) :
    Gives (Counted.responder.resolve.Server.standard MI (staged0 s t) Q (echoReply Q.opt.isSome responder.write.NOERROR len asked (anyOf on)) on
      truncate out ask) fun answer c =>
      c + 20 * (most + 1) ≤ lookupWork MI s most + 118 * DnsLoaded.replyOctets answer.1 + 450 := by
  have enough := lookupWork_ge (MI := MI) s most
  have class_ := Gives.both (Counted.responder.store.data_class.bounded asked.class) (.plain (Counted.responder.store.data_class.erase asked.class))
  have lookup := Gives.both (lookup_work law taken seats Q.opt.isSome on ask) (.plain (Counted.responder.resolve.Server.lookup.erase MI _ _ ask))
  unfold Counted.responder.resolve.Server.standard
  refine .after .tick fun _ _ _ => .bind class_ ?_
  rintro b _ ⟨_, isClass⟩
  rw [DnsEffect.Responder.Store.data_class_eq, ok.injEq, taken.class_eq] at isClass
  refine .ite (fun data => .bind lookup ?_) fun _ => ?_
  · have data := of_decide_eq_true (isClass.trans data)
    rintro ⟨r, s1, rp1⟩ _ ⟨_, run⟩
    have sends := DnsResponderWrites.lookup_sends law content taken notTransfer data run
    have seats := Seats.frame (s := staged0 s t) seats sends.frame
    have refused : Gives (Counted.C.bind (Counted.responder.resolve.failed rp1) fun r =>
        Counted.responder.write.Server.finish MI s1 Q r on truncate out) fun answer c =>
          c ≤ 20 * (most + 1) + 118 * DnsLoaded.replyOctets answer.1 + 410 := by
      refine .bind ((Counted.responder.resolve.failed.bounded rp1).gives.known (Counted.responder.resolve.failed.erase rp1) (failed_eq rp1)) ?_
      rintro _ _ ⟨rfl, _⟩
      refine (finish_gives law sends.failed seats on truncate short).mono ?_
      grind [Counted.responder.resolve.failed.cost]
    rcases r with (⟨a, l⟩ | _ | ⟨a, l⟩) | _
    · exact absurd rfl (sends.notNext a l)
    · refine .storage fun st view => .lift fun left isLeft => .ite (fun _ => refused.mono ?_) fun room => ?_
      · grind [Counted.responder.store.data_class.cost]
      obtain rfl := DnsEffect.Lib.ok_inj isLeft
      obtain ⟨_, _, _, _, built⟩ := sends.built rfl fun _ same opt => by
        obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans same)
        exact Nat.le_of_not_lt fun full => room ((DnsResponderLookup.no_room_iff rp1 st).mpr ⟨opt, full⟩)
      refine (finish_gives law built seats on truncate short).mono ?_
      grind [Counted.responder.store.data_class.cost]
    · refine .storage fun st _ => .after (copied_work st a l) fun _ _ _ => .pure ?_
      grind [Counted.responder.store.data_class.cost]
    · refine refused.mono ?_
      grind [Counted.responder.store.data_class.cost]
  · refine (finish_gives law (DnsResponderWrites.taken_sendable (rcode := responder.write.REFUSED) law taken (by
      rw [DnsEffect.Responder.Write.REFUSED_val]; decide)) seats on truncate short).mono ?_
    grind [Counted.responder.store.data_class.cost]

end DnsWork
