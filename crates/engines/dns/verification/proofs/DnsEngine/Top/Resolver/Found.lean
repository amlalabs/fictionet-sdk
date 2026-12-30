import DnsEngine.Lemmas.Resolver.FoundWalked
import DnsEngine.Lemmas.Resolver.WalkedResult

/-! # What a reply says about a question -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

/-- RFC 1034 3.6.2, 5.2.1 and 5.2.2, RFC 2308 2.2: what a whole reply without an error,
or with a name error, means for the question it answers. Data come with the name that
their records are at; a name to go on at is where the aliases lead. -/
theorem found_rfc (octets : Slice U8) (msg : message.Message) (m : Dns.Message)
    (read : ReadFrom octets msg m) (q : Question) (n : Dns.Name)
    (valid : n.Valid) (named : DnsQueryWire.nameOf q = Dns.Name.flat n)
    (whole : m.header.tc = false)
    (code : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain) :
    let here : Dns.Question := ⟨n, DnsQueryWire.u16Fin q.qtype, DnsQueryWire.u16Fin q.qclass⟩
    let is_ := fun result => Dns.Resolver.GeneralLookupResultRecommended here m result ∧
      Dns.Resolver.ResolverCnameLoopSignalledRecommended here m result
    ∃ found, message.Message.found msg q = ok found ∧
      (∀ s : Sent, s.qname = Dns.Name.flat n → s.payload = none →
        (found = .Bizarre ↔ Fault here s m)) ∧
      match found with
      | .Data new => ∃ rs owner, is_ (.data rs) ∧
          DnsQueryWire.nameOf { q with «name» := new } = Dns.Name.flat owner ∧
          ∀ a ∈ rs, Dns.Name.Equiv a.name owner
      | .NameError => is_ .nameError
      | .NoData => is_ .dataNotFound
      | .Loop => is_ .temporaryFailure ∧ Dns.Resolver.FollowedCnameLoop here m.answer
      | .LeadsTo new => ∃ target, target.Valid ∧
          DnsQueryWire.nameOf { q with «name» := new } = Dns.Name.flat target ∧
            LeadsTo here n m target
      | .Bizarre => True := by
  intro here is_
  obtain ⟨found, run, negative, walks⟩ := found_walked read valid named code
  refine ⟨found, run, ?_⟩
  rcases code with fine | none_
  swap
  · obtain rfl := negative none_
    exact ⟨fun _ _ _ => iff_of_false nofun fun ⟨_, _, _, other, _⟩ => other none_,
      right_nameError none_⟩
  have walked := walks fine
  refine ⟨fun s asks plain => walked.fault.trans (fault_iff valid asks plain whole fine).symm, ?_⟩
  have start := Dns.AnswerName.question (q := here) (answer := m.answer) (cls := here.qclass) n rfl
  cases found with
  | Data nm =>
    obtain ⟨k, e, way, named, data, last⟩ := walked
    classical
    refine ⟨m.answer.filter fun a => Dns.Name.Equiv a.name e ∧ Selected here a, e,
      EndsAt.right_data fine ⟨e, rfl, last, way⟩ (way.answerName start) data fun a => ?_,
      DnsQueryWire.nameOf_eq named, fun a member => ?_⟩
    · rw [List.mem_filter, decide_eq_true_iff]
    · exact (of_decide_eq_true (List.mem_filter.1 member).2).1
  | NameError => exact walked.elim
  | NoData =>
    obtain ⟨k, e, way, ⟨bare, last⟩, signs⟩ := walked
    exact EndsAt.right_noData fine ⟨e, rfl, last, way⟩ (way.answerName start) bare last (signs.imp_right And.right)
  | Loop =>
    obtain ⟨e, way⟩ := walked
    exact ⟨way.right_loop fine, way.loop⟩
  | LeadsTo nm =>
    obtain ⟨k, e, way, named, ⟨bare, last⟩, noSoa⟩ := walked
    exact ⟨e, named.valid, DnsQueryWire.nameOf_eq named, way.leadsTo fine bare last noSoa⟩
  | Bizarre => trivial

end DnsResolver
