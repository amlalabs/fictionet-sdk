import FictionetEngineDns
import DnsMessage
import DnsEngine.Record.Clause.ReadMessage
import DnsEngine.Lemmas.Responder.Read.Kept

/-! # The OPT the query keeps, against the OPT the spec recovers

`kept_recovered` (RFC 6891 6.1.1, RFC 3225 3): the OPT the query keeps
(`Query::opt`, the first OPT event of the additional section) is the OPT
`Dns.recoveredOpt` recovers from octets that do not decode: its payload
size, VERSION and DO bit. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

/-- What `kept_recovered` states of the kept OPT `op`, by name. -/
@[mk_iff keptOpt_iff]
structure KeptOpt (Q : responder.read.Query) (o : Dns.Opt) (op : responder.read.Opt) : Prop where
  some_eq : Q.opt = some op
  payload : op.payload.val = o.udpPayloadSize.val
  version : op.ttl.val / 2 ^ 16 % 256 = o.version.val
  dnssec_ok : (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk

/-- RFC 6891 6.1.1, RFC 3225 3: the OPT the query keeps (`Query::opt`, the
first OPT event of the additional section) is the OPT `Dns.recoveredOpt`
recovers from octets that do not decode: its payload size, VERSION and DO
bit. -/
theorem kept_recovered (q : Slice U8) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) (o : Dns.Opt) (hk : Kept Q evs)
    (h : DnsMessage.FirstOptRec q evs o) :
    ∃ op, Q.opt = some op ∧ op.payload.val = o.udpPayloadSize.val ∧
      op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk := by
  match firstOptRec_iff.mp h with
  | .intro (pre := pre) (rec := rec) (post := post) (split := hsplit) (before := hpre)
      (rec_ok := hmatch) =>
  subst hsplit
  have hm := optRecMatches_iff.mp hmatch
  have hk41 := hm.kind
  have hcls := hm.payload
  have hver := hm.version
  have hdo := hm.dnssec_ok
  have hf : firstOpt (pre ++ .Record .Additional rec :: post) = some (rec.class, rec.ttl) := by
    unfold firstOpt
    rw [List.findSome?_append]
    have h0 := firstOpt_pre pre hpre
    unfold firstOpt at h0
    rw [h0]
    simp [hk41]
  rw [← (kept_iff.mp hk).opt] at hf
  obtain ⟨op, hop, hfo⟩ := Option.map_eq_some_iff.mp hf
  simp only [optFields, Prod.mk.injEq] at hfo
  obtain ⟨hpay, httl⟩ := hfo
  exact ⟨op, (keptOpt_iff Q o op).mp
    { some_eq := hop
      payload := by rw [hpay]; exact hcls
      version := by rw [httl]; exact hver
      dnssec_ok := by rw [httl]; exact hdo }⟩

end DnsResponderRead
