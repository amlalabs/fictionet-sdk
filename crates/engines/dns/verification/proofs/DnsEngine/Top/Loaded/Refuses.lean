import DnsEngine.Top.Loaded.Errors

/-! # A query for what the server does not give is refused

`ErrsForAReason` says that a query is refused only for a reason (`NotGiven`). Here is the converse: when there is such a reason, the client is
told so (`RefusesWhatItDoesNotGive`). An empty NOERROR would say that the name is there and has no records of the TYPE, and NXDOMAIN that there is
no such name (RFC 1035, section 4.1.1). A server that has no zone with the name knows neither. SERVFAIL would send the client back to ask again.

There is one exception, and the program asks for it: a name outside the zones that the program blocked gets NXDOMAIN, as `block` promises, and
so does each name below it. `rfc/dns/DEVIATIONS.md` names this. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The question is for a name that the program blocked, or for one below it. It asks for a TYPE and not for a copy of a zone, and its class is
one that data can have: not 0 or 65535, which are reserved, nor NONE (254) or ANY (255) (RFC 6895, section 3.2). -/
structure IsBlocked (loads : Loads) (qn : Dns.Question) : Prop where
  notTransfer : ¬ (qn.qtype.val = Dns.RRType.axfr ∨ qn.qtype.val = 251)
  rclass : qn.qclass.val ∉ [0, 254, 255, 65535]
  blocked : ∃ blocked ∈ loads.blocked, Dns.Name.AtOrBelow qn.qname (nameOf blocked)

/-- Whatever was loaded, a standard query with one question, and with EDNS version 0 or none, for what the server does not give gets REFUSED, or
NXDOMAIN if the name is blocked. `full` is the reply before it is cut to the size that the transport takes, as in
`AnswersFromWhatWasLoaded`. -/
def RefusesWhatItDoesNotGive {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {length : Usize} {s' : S} {q : Dns.Message} {qn : Dns.Question},
    RustSlice query → RustSlice out → server.answer s on query out ask = ok (.Reply length, s', out') →
    Dns.decodeLenient (wireOf query.val) = .ok q → q.header.opcode.val = Dns.Opcode.query →
    (∀ opt, q.opt? = some opt → opt.version.val = 0) → q.question = [qn] → NotGiven loads qn →
    ∃ data full reply, Serves loads data ∧
      Allowed (authority data udp) (transportOf on) q full reply (wireOf (out'.val.take length.val)) ∧
      (IsBlocked loads qn → reply.rcode = Dns.Rcode.nxDomain) ∧ (¬ IsBlocked loads qn → reply.rcode = Dns.Rcode.refused)

end DnsLoaded
