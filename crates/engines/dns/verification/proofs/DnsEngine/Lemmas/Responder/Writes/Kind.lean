import DnsEngine.Lemmas.Responder.Writes.ErrorSize

/-! # The two kinds of replies

A query is looked up, or refused, only if it is a standard query with one question. Any other gets an error reply (`Kind`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type}

/-- What the reply `rp`, which has the records `an`, `ns`, `glue` and `extra`, says of `query`. -/
inductive Kind (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (query : Slice U8) (rp : responder.write.Reply) :
    List Dns.RR → List Dns.RR → List Dns.RR → List Dns.RR → Prop
  /-- It is an error about the form of the query, and as long as each error reply to it. -/
  | form {q : responder.read.Query} (read : responder.read.read query = ok q) (unblocked : rp.blocked = false)
      (size : ErrorSize MI s query q (headSize rp + if rp.opt then 11 else 0)) : Kind MI s query rp [] [] [] []
  | asked {m : Dns.Message} {qn : Dns.Question} {an ns glue extra : List Dns.RR} (read : Dns.decodeLenient (wireOf query.val) = .ok m)
      (qr : m.header.qr = false) (one : m.question = [qn]) (standard : m.header.opcode.val = 0) (version : ∀ opt, m.opt? = some opt → opt.version.val = 0) :
      Kind MI s query rp an ns glue extra

end DnsResponderWrites
