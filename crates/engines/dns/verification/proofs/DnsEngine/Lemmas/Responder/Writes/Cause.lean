import DnsEngine.Lemmas.Responder.Lookup.Full.Inside
import DnsEngine.Lemmas.Responder.Lookup.Full.Lookup

/-! # Why a reply is an error

The server refuses a question that it never answers (`Refuses`), and fails one that leads into a loop or to more records than a reply has room
for (`Fails`). An error of another kind is about the form of the query. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderEchoed DnsResponderFull DnsResponderLookupSets DnsResponderLookupDone
open DnsEffect.Responder.Resolve (isOne)
open DnsEffect.Responder.Write (FORMERR_val NOTIMP_val BADVERS_val)
open DnsEffect.Responder.Store (DataClass)

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type}

/-- The question asks for a copy of a zone, or in a class that no data has, or for a name outside the zones. -/
inductive Refuses (zones : List HeldZone) (qn : Dns.Question) : Prop
  | transfer (type : qn.qtype.val = 251 ∨ qn.qtype.val = 252)
  | noData (rclass : ¬ DataClass qn.qclass.val)
  | outside (none : ∀ z ∈ zones, z.2.1 = qn.qclass → ¬ Dns.Name.AtOrBelow qn.qname z.1.origin)

/-- The lookup of `qn` stops for want of room. -/
structure TooMany (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (on : responder.Transport) (q : Dns.Message)
    (qn : Dns.Question) : Prop where
  notTransfer : ¬ (qn.qtype.val = 251 ∨ qn.qtype.val = 252)
  rclass : DataClass qn.qclass.val
  stops {most : Nat} (seats : Seats MI s most) :
    ∃ any said n, isOne any = isOne (anyOf on) ∧ Stops most (dataOf MI s).zones q qn (UsableNow MI s) any said n
  /-- The one RRset that would answer ANY may have any TYPE, and none has room. -/
  each {most : Nat} (seats : Seats MI s most) (one : isOne (anyOf on) = true) (asksAny : qn.qtype.val = Dns.RRType.any) :
    ∀ row ∈ recordRows MI s, ∃ said n, Stops most (dataOf MI s).zones q qn (UsableNow MI s) (.One (some row.kind)) said n

/-- Only a name that the server gives has too many records. -/
theorem TooMany.gives {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {on : responder.Transport} {q : Dns.Message}
    {qn : Dns.Question} {most : Nat} (tooMany : TooMany MI s on q qn) (seats : Seats MI s most)
    (kept : DnsResponderLookupChain.WellKept (dataOf MI s).zones) : ¬ Refuses (dataOf MI s).zones qn := by
  rintro (transfer | noData | outside)
  · exact tooMany.notTransfer transfer
  · exact noData tooMany.rclass
  · obtain ⟨_, _, _, -, stops⟩ := tooMany.stops seats
    obtain ⟨z, isZone, rclass, below⟩ := stops.inside kept
    exact outside z isZone rclass below

/-- What the RCODE of a reply to `query` says of the query. -/
inductive Cause (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (on : responder.Transport) (query : Slice U8)
    (rcode : Nat) : Prop
  | other (notRefused : rcode ≠ Dns.Rcode.refused) (notFailed : rcode ≠ Dns.Rcode.servFail)
  | refused {q : Dns.Message} {qn : Dns.Question} (isRefused : rcode = Dns.Rcode.refused) (read : Dns.decodeLenient (wireOf query.val) = .ok q)
      (one : q.question = [qn]) (why : Refuses (dataOf MI s).zones qn)
  | failed {q : Dns.Message} {qn : Dns.Question} (isFailed : rcode = Dns.Rcode.servFail) (read : Dns.decodeLenient (wireOf query.val) = .ok q)
      (one : q.question = [qn]) (standard : q.header.opcode.val = Dns.Opcode.query)
      (version : ∀ opt, q.opt? = some opt → opt.version.val = 0) (why : Loops (dataOf MI s).zones q qn ∨ TooMany MI s on q qn)

/-- The RCODEs that speak of the form of a query. -/
def formRcodes : List U16 := [responder.write.FORMERR, responder.write.NOTIMP, responder.write.BADVERS]

theorem Cause.of_form {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {on : responder.Transport} {query : Slice U8}
    {rcode : U16} (form : rcode ∈ formRcodes) : Cause MI s on query rcode.val := by
  simp only [formRcodes, List.mem_cons, List.not_mem_nil, or_false] at form
  rcases form with rfl | rfl | rfl
  · exact .other (by rw [FORMERR_val]; decide) (by rw [FORMERR_val]; decide)
  · exact .other (by rw [NOTIMP_val]; decide) (by rw [NOTIMP_val]; decide)
  · exact .other (by rw [BADVERS_val]; decide) (by rw [BADVERS_val]; decide)

end DnsResponderWrites
