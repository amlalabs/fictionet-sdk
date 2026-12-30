import DnsEngine.Lemmas.Resolver.FaultCased
import DnsEngine.Lemmas.Resolver.FoundWalked
import DnsEngine.Lemmas.Resolver.Leads
import DnsEngine.Lemmas.Resolver.WalkedResult

/-! # What a reply means for the lookup that it is for -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

/-- For a lookup of `asked` that is at the name `n` and sent the query `s`, what
`Message::found` answers says this of the reply `m`. `q` is the question in the tables. -/
def Says (asked : Dns.Question) (n : Dns.Name) (q : Question) (s : Sent) (m : Dns.Message)
    (found : message.Found) : Prop :=
  let here := { asked with qname := n }
  let ends := fun result => ¬ Fault asked s m ∧ (¬ ∃ t, LeadsTo asked n m t) ∧ Right here m result
  match found with
  | .Data new => ∃ owner, DnsResponderRun.IsName new owner ∧
      ∀ rs, (∀ a, a ∈ rs ↔ a ∈ m.answer ∧ Dns.Name.Equiv a.name owner ∧ Selected here a) →
        ends (.data rs)
  | .NameError => ends .nameError
  | .NoData => ends .dataNotFound
  | .Loop => ends .temporaryFailure
  | .LeadsTo new => ¬ Fault asked s m ∧ ∃ t, t.Valid ∧
      DnsQueryWire.nameOf { q with «name» := new } = Dns.Name.flat t ∧ LeadsTo asked n m t
  | .Bizarre => Fault asked s m ∧ ∀ t, LeadsTo asked n m t → ¬ OneCanonical asked n m

theorem found_says {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) {asked : Dns.Question} {q : Question} {n n' : Dns.Name}
    (valid : n.Valid) (named : DnsQueryWire.nameOf q = Dns.Name.flat n)
    (type : DnsQueryWire.u16Fin q.qtype = asked.qtype)
    (class_ : DnsQueryWire.u16Fin q.qclass = asked.qclass) {s : Sent} (valid' : n'.Valid)
    (asks : s.qname = Dns.Name.flat n') (same : Dns.Name.Equiv n' n) (well : ¬ RefusesEdns s m)
    (whole : m.header.tc = false)
    (code : m.rcode = Dns.Rcode.noError ∨ m.rcode = Dns.Rcode.nxDomain) {found : message.Found}
    (run : message.Message.found msg q = ok found) : Says asked n q s m found := by
  obtain ⟨_, run', negative, walks⟩ := found_walked read valid named code
  cases DnsEffect.Lib.ok_inj (run.symm.trans run')
  rcases code with fine | none_
  swap
  · obtain rfl := negative none_
    exact ⟨fun ⟨_, _, _, other, _⟩ => other none_,
      fun ⟨_, _, _, fine, _⟩ => absurd (none_.symm.trans fine) (by decide), right_nameError none_⟩
  have walked := walks fine
  have here : askedAt q n = { asked with qname := n } := by simp [askedAt, type, class_]
  rw [here] at walked
  have fault : found = .Bizarre ↔ Fault asked s m := by
    rw [walked.fault, ← fault_iff (s := { s with qname := n.flat, payload := none }) valid rfl rfl
      whole fine]
    exact fault_recased valid valid' rfl asks same.symm (fun refuses => refuses.1 rfl) well
  have start := Dns.AnswerName.question (q := { asked with qname := n }) (answer := m.answer)
    (cls := asked.qclass) n rfl
  have stays {found' : message.Found} (is_ : found = found') (other : found' ≠ .Bizarre)
      (ends : ∀ nm, found' ≠ .LeadsTo nm) : ¬ Fault asked s m ∧ ¬ ∃ t, LeadsTo asked n m t := by
    subst is_
    exact ⟨mt fault.2 other, fun ⟨_, leads⟩ =>
      let ⟨nm, is_⟩ := walked.leads leads fun odd => absurd odd other
      ends nm is_⟩
  cases found with
  | Data nm =>
    have stays := stays rfl nofun nofun
    obtain ⟨k, e, way, named, data, last⟩ := walked
    exact ⟨e, named, fun rs all => ⟨stays.1, stays.2,
      EndsAt.right_data fine ⟨e, rfl, last, way⟩ (way.answerName start) data all⟩⟩
  | NameError => exact walked.elim
  | NoData =>
    have stays := stays rfl nofun nofun
    obtain ⟨k, e, way, ⟨bare, last⟩, signs⟩ := walked
    exact ⟨stays.1, stays.2, EndsAt.right_noData fine ⟨e, rfl, last, way⟩ (way.answerName start)
      bare last (signs.imp_right And.right)⟩
  | Loop =>
    have stays := stays rfl nofun nofun
    exact ⟨stays.1, stays.2, walked.elim fun _ way => way.right_loop fine⟩
  | LeadsTo nm =>
    refine ⟨mt fault.2 nofun, ?_⟩
    obtain ⟨k, e, way, named, ⟨bare, last⟩, noSoa⟩ := walked
    exact ⟨e, named.valid, DnsQueryWire.nameOf_eq named, way.leadsTo fine bare last noSoa⟩
  | Bizarre =>
    exact ⟨fault.1 rfl, fun _ leads one => nomatch walked.leads leads fun _ => one⟩

end DnsResolver
