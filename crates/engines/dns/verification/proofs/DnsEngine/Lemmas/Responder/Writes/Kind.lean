import DnsEngine.Lemmas.Responder.Writes.Cause
import DnsEngine.Lemmas.Responder.Writes.ErrorSize

/-! # The two kinds of replies

A query is looked up, or refused, only if it is a standard query with one question (`Asks`). Any other gets an error reply (`Kind`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Store DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type}

/-- The octets `query` are the standard query `m`, of a version that the server has, with the one question `qn`. -/
structure Asks (query : Slice U8) (m : Dns.Message) (qn : Dns.Question) : Prop where
  read : Dns.decodeLenient (wireOf query.val) = .ok m
  qr : m.header.qr = false
  one : m.question = [qn]
  standard : m.header.opcode.val = 0
  version : ∀ opt, m.opt? = some opt → opt.version.val = 0

/-- The question is one that data could answer, and its name is at or below one of the names `blocked`. -/
structure Blocks (blocked : List Dns.Name) (qn : Dns.Question) : Prop where
  notTransfer : ¬ (qn.qtype.val = 251 ∨ qn.qtype.val = 252)
  rclass : DataClass qn.qclass.val
  below : ∃ above ∈ blocked, Dns.Name.AtOrBelow qn.qname above

/-- `rcode` tells a client that it gets no answer: NXDOMAIN if the program blocked the name, and otherwise REFUSED. -/
structure Refusal (blocked : List Dns.Name) (qn : Dns.Question) (rcode : Nat) : Prop where
  missing (blocks : Blocks blocked qn) : rcode = Dns.Rcode.nxDomain
  refused (not : ¬ Blocks blocked qn) : rcode = Dns.Rcode.refused

/-- What the reply `rp`, which has the records `an`, `ns`, `glue` and `extra`, says of `query`. -/
inductive Kind (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (query : Slice U8) (rp : responder.write.Reply) :
    List Dns.RR → List Dns.RR → List Dns.RR → List Dns.RR → Prop
  /-- It is an error about the form of the query, and as long as each error reply to it. -/
  | form {q : responder.read.Query} (read : responder.read.read query = ok q) (bad : ∀ {m qn}, ¬ Asks query m qn) (unblocked : rp.blocked = false)
      (size : ErrorSize MI s query q (headSize rp + if rp.opt then 11 else 0)) : Kind MI s query rp [] [] [] []
  | asked {m : Dns.Message} {qn : Dns.Question} {an ns glue extra : List Dns.RR} (asks : Asks query m qn)
      (refusal : Refuses (dataOf MI s).zones qn → Refusal (blockedNames MI s) qn rp.rcode.val) : Kind MI s query rp an ns glue extra

end DnsResponderWrites
