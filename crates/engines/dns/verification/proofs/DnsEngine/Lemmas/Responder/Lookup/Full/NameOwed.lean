import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Lemmas.Responder.Lookup.Full.Name

/-! # What the records of one name ask for

The name is the one that the query asks for, or the wildcard that covers it (RFC 1034, section 4.3.2, steps 3a and 3c). Its CNAME is followed, or its
RRs of the TYPE that is answered go in the answer (`NameOwed`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupExact DnsResponderLookupSets

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type}

/-- `y` is the CNAME of `source` in zone `z`, and it is followed: the QTYPE does not match it, and the name has no RRs of the QTYPE beside it. -/
structure Leads (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (qtype : U16) (z : Usize) (source : Dns.Name)
    (y : Dns.RR) : Prop where
  notCname : qtype ≠ responder.store.CNAME
  notAny : qtype ≠ responder.resolve.ANY
  alone : ¬ BesideAt (recordRows MI s) (octetsOf MI s) z qtype source
  held : y ∈ zoneRRs MI s z.val
  owner : Dns.Name.Equiv y.name source
  isCname : y.type.val = Dns.RRType.cname

/-- What the records of the name `source` in zone `z` ask for, each in the answer as `put` writes it. -/
structure NameOwed (MI : responder.Memory M Z R B O S X) (demand : Demand) (s : responder.Server M Z R B O S X) (qtype : U16)
    (any : responder.write.AnyAnswer) (z : Usize) (source : Dns.Name) (put : Dns.RR → Dns.RR) : Prop where
  «alias» : ∀ y, Leads MI s qtype z source y → demand.answer (put y)
  rows : (∀ y, ¬ Leads MI s qtype z source y) → ∀ wanted, AnsweredSpec (zoneRRs MI s z.val) qtype any source wanted →
    ∀ y ∈ zoneRRs MI s z.val, AtName source (Dns.QuestionSelectsType wanted.val) y → demand.answer (put y)
  soa : (∀ y, ¬ Leads MI s qtype z source y) → ∀ wanted, AnsweredSpec (zoneRRs MI s z.val) qtype any source wanted →
    (∀ y ∈ zoneRRs MI s z.val, ¬ AtName source (Dns.QuestionSelectsType wanted.val) y) → SoaOwed MI demand s z.val
  addresses : demand.Addresses (UsableNow MI s)
  tried : demand.tried → qtype = responder.resolve.ANY → ∀ kind, any = .One (some kind) →
    ∃ y ∈ zoneRRs MI s z.val, Dns.Name.Equiv y.name source ∧ y.type.val = kind.val

variable {MI : responder.Memory M Z R B O S X} {demand : Demand} {s : responder.Server M Z R B O S X} {qtype wanted : U16}
  {any : responder.write.AnyAnswer} {z : Usize} {source : Dns.Name} {put : Dns.RR → Dns.RR}

theorem NameOwed.keeps {s' : responder.Server M Z R B O S X} {k : Nat} (keeps : DnsResponderLookupFrame.Keeps MI k s s')
    (owed : NameOwed MI demand s qtype any z source put) : NameOwed MI demand s' qtype any z source put := by
  obtain ⟨rows, octets, -⟩ := keeps_rows MI keeps
  have data : zoneRRs MI s' z.val = zoneRRs MI s z.val := by unfold zoneRRs; rw [rows, octets]
  have led : Leads MI s' qtype z source = Leads MI s qtype z source := by
    ext y
    exact ⟨fun led => { led with alone := rows ▸ octets ▸ led.alone, held := data ▸ led.held },
      fun led => { led with alone := rows.symm ▸ octets.symm ▸ led.alone, held := data.symm ▸ led.held }⟩
  exact ⟨led ▸ owed.alias, led ▸ data ▸ owed.rows, by rw [led, data, soaOwed_keeps keeps]; exact owed.soa, usableNow_keeps keeps ▸ owed.addresses,
    data ▸ owed.tried⟩

/-- The lookup tries a TYPE that the name has. -/
theorem NameOwed.untried (owed : NameOwed MI demand s qtype any z source put) (isAny : qtype = responder.resolve.ANY)
    (none_ : ∃ kind, any = .One (some kind) ∧ ∀ y ∈ zoneRRs MI s z.val, Dns.Name.Equiv y.name source → y.type.val ≠ kind.val) : ¬ demand.tried :=
  fun tried =>
    let ⟨_, one, none_⟩ := none_
    let ⟨y, mem, owner, type⟩ := owed.tried tried isAny _ one
    none_ y mem owner type

theorem NameOwed.data (owed : NameOwed MI demand s qtype any z source put) (notLed : ∀ y, ¬ Leads MI s qtype z source y)
    (answered : AnsweredSpec (zoneRRs MI s z.val) qtype any source wanted) :
    OwedAt MI demand s z.val (AtName source (Dns.QuestionSelectsType wanted.val)) put :=
  ⟨owed.rows notLed wanted answered, owed.soa notLed wanted answered, owed.addresses⟩

end DnsResponderFull
