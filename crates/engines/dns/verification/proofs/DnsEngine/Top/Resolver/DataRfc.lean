import DnsEngine.Top.Resolver.Calls
import DnsEngine.Top.Resolver.Data

/-! # The program reads the data of its lookup -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- The program finds a record of the reply when it is one of its data. -/
private theorem finds_iff {msg : message.Message} {row : message.RecordAt} {record : Dns.RR}
    (tells : Tells msg row record) {«name» : names.Name} {owner : Dns.Name}
    (named : DnsResponderRun.IsName «name» owner) (q : Dns.Question) :
    Finds msg «name» q row ↔ Dns.Name.Equiv record.name owner ∧
      (q.qclass.val = Dns.RRClass.any ∨ record.rclass = q.qclass) ∧
      Dns.QuestionSelectsType q.qtype.val record.type.val := by
  obtain ⟨kind, «class», -, at_, -⟩ := tells
  let own : Question := { «name», qtype := 0#u16, qclass := 0#u16 }
  obtain ⟨same, call, iff⟩ := at_ own owner named.valid (DnsQueryWire.nameOf_eq (q := own) named)
  rw [Finds, show message.Message.is_at msg row «name» = ok same from call, ok.injEq, iff, kind,
    «class», Fin.val_inj]

/-- The data of a lookup are the records that the program finds in the reply. -/
theorem data_rfc (mem : resolver.Memory M L S T C R D P) (lawful : MemoryLawful mem)
    (b : builder.Builder A) (sound : SettingsOk b) :
    GivesData mem b sound (resolver.Resolver.take_below mem) := by
  intro did r r' now route octets msg m handle «name» ran named read takes
  obtain ⟨_, shows_, -, lookups, -⟩ := resolver_rfc mem lawful b sound _ r'
    (.call _ _ _ _ ran (.reply _ _ _ _ _ read _ takes)) fun asked answer is_ =>
      named asked answer (by simpa using is_)
  obtain ⟨⟨rows, left, reads⟩, decodes⟩ := read
  obtain ⟨_, _, reads', answer⟩ := read_rfc octets rows
  cases ok_inj (reads.symm.trans reads')
  obtain ⟨-, -, _, answers, decodes', tells, each⟩ := answer
  cases decodes.symm.trans decodes'
  generalize is_ : did ++ [_] = calls at shows_
  cases shows_ with
  | built => cases (List.append_inj' (s₂ := []) is_ rfl).2
  | reply _ run before _ _ _ _ _ _ shown =>
    cases (List.append_inj' is_ rfl).2
    cases (List.append_inj' is_ rfl).1
    obtain ⟨a, request, owner, rs, asked, live, owned, all, rfl⟩ := id shown
    refine ⟨run ++ [.clock (now.micros.val / 1000), .received (wayOf route) m octets.val.length], a, request, rs,
      answers, by simpa using Shows.reply _ _ before now route octets m _ _ shown,
      by simpa using lookups, (List.getElem?_append_left live.1).trans asked, ⟨?_, ?_⟩, tells, ?_⟩
    · simp; exact live.1.trans (by omega)
    · intro k e after _ at_
      rcases Nat.lt_or_ge k run.length with low | past
      · exact live.2 k e after low ((List.getElem?_append_left low).symm.trans at_)
      · have := List.mem_of_getElem? ((List.getElem?_append_right past).symm.trans at_)
        simp at this
        rcases this with rfl | rfl <;> simp [Frees]
    · refine List.forall₂_iff_zip.2 ⟨each.length_eq, fun {row record} mem => ?_⟩
      have tells := (List.forall₂_iff_zip.1 each).2 mem
      exact ⟨tells, by rw [finds_iff tells owned, all]; simp [(List.of_mem_zip mem).2]⟩
  | _ => cases (List.append_inj' is_ rfl).2

end DnsResolver
