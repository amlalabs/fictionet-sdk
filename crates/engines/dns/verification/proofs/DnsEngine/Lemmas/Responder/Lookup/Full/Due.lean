import DnsEngine.Lemmas.Responder.Lookup.Built.InvDef
import DnsEngine.Lemmas.Responder.Lookup.NoDupBase

/-! # Each record of a reply is one that the query demands

`Demand` says what a query asks a reply to have, section by section. `Due demand L` says that the records `L`, which the server has put in its reply
so far, are all of that kind, and that no two of them are the same. So a server that runs out of room when it adds the next one has more to say than
there is room for. -/

open fictionet_engine_dns
open DnsResponderLookupBuilt DnsResponderLookupNoDup

set_option autoImplicit false

namespace DnsResponderFull

/-- What a query asks the reply to have in each section. -/
structure Demand where
  /-- The records that the names before the last one put in the answer. -/
  before : List Dns.RR
  answer : Dns.RR → Prop
  authority : Dns.RR → Prop
  /-- The addresses that go beside these records of the answer and the authority section. -/
  additional : List Dns.RR → Dns.RR → Prop
  /-- A name that has records has one of the TYPE that the lookup tries. -/
  tried : Prop

/-- The records `L` are demanded, and no two of them are the same. An address that the answer has already is not repeated beside it. -/
structure Due (demand : Demand) (L : Secs) : Prop where
  before : ∀ x ∈ demand.before, x ∈ L.an
  answer : ∀ x ∈ L.an, demand.answer x
  authority : ∀ x ∈ L.ns, demand.authority x
  additional : ∀ x ∈ L.gl ++ L.ex, demand.additional (L.an ++ L.ns) x
  once : ND (L.an ++ (L.gl ++ L.ex))
  onceAuthority : ND L.ns

/-- The next record of `part` that is demanded and is not there yet. -/
inductive Fresh (demand : Demand) (L : Secs) (x : Dns.RR) : responder.resolve.Part → Prop
  | answer (asked : demand.answer x) (new : ∀ y ∈ L.an, ¬ Dns.SameRR y x) : Fresh demand L x .Answer
  | authority (asked : demand.authority x) (new : ∀ y ∈ L.ns, ¬ Dns.SameRR y x) : Fresh demand L x .Authority
  | glue (asked : demand.additional (L.an ++ L.ns) x) (new : ∀ y ∈ L.an ++ (L.gl ++ L.ex), ¬ Dns.SameRR y x) : Fresh demand L x .Glue
  | extra (asked : demand.additional (L.an ++ L.ns) x) (new : ∀ y ∈ L.an ++ (L.gl ++ L.ex), ¬ Dns.SameRR y x) : Fresh demand L x .Extra

theorem Due.add {demand : Demand} {L : Secs} {part : responder.resolve.Part} {x : Dns.RR} (due : Due demand L) (isOpen : L.Open part)
    (fresh : Fresh demand L x part) : Due demand (L.add part x) := by
  obtain ⟨before, answer, authority, additional, once, onceAuthority⟩ := due
  cases fresh with
  | answer asked new =>
    obtain ⟨-, gl, ex⟩ := isOpen
    simp only [gl, ex, List.append_nil] at once
    refine ⟨fun y mem => List.mem_append_left _ (before y mem), by simpa [Secs.add, or_imp, forall_and] using ⟨answer, asked⟩, authority,
      by simp [Secs.add, gl, ex], ?_, onceAuthority⟩
    simpa [Secs.add, gl, ex] using nd_snoc once new
  | authority asked new =>
    obtain ⟨gl, ex⟩ := isOpen
    exact ⟨before, answer, by simpa [Secs.add, or_imp, forall_and] using ⟨authority, asked⟩, by simp [Secs.add, gl, ex], once,
      nd_snoc onceAuthority new⟩
  | glue asked new =>
    have ex : L.ex = [] := isOpen
    simp only [ex, List.append_nil] at once new additional
    refine ⟨before, answer, authority, by simpa [Secs.add, ex, or_imp, forall_and] using ⟨additional, asked⟩, ?_, onceAuthority⟩
    simpa [Secs.add, ex] using nd_snoc once new
  | extra asked new =>
    refine ⟨before, answer, authority, fun y mem => ?_, ?_, onceAuthority⟩
    · rcases List.mem_append.mp (List.append_assoc .. ▸ mem : y ∈ (L.gl ++ L.ex) ++ [x]) with mem | mem
      · exact additional y mem
      · exact List.mem_singleton.mp mem ▸ asked
    · simpa [Secs.add] using nd_snoc once new

/-- The addresses that the records of the reply ask for are demanded, of those that the server may `use` (RFC 3596, section 3). -/
def Demand.Addresses (demand : Demand) (use : Dns.RR → Prop) : Prop :=
  ∀ records, (∀ x ∈ records, demand.answer x ∨ demand.authority x) → ∀ x ∈ records, ∀ host six, Dns.additionalTarget x = some (host, six) →
    ∀ y, use y → Dns.Name.Equiv y.name host → y.rclass = x.rclass →
      (y.type.val = Dns.RRType.a ∨ six = true ∧ y.type.val = Dns.RRType.aaaa) → demand.additional records y

end DnsResponderFull
