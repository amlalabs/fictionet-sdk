import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Spec.Resolver

/-! # What `take_reply_rfc` states, by name

The parts of `DnsEngineTakeReply.take_reply_rfc`'s conclusion as structures
with named fields (`mk_iff` gives each one's form in the statement), so its
proof builds the conclusion by name. They live in a module of their own: a
`match` here would otherwise give the theorem's own `match`es this module's
helper names. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReply

variable {L S A C Q P X : Std.Usize}

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

-- The lookup's server count (`lookup::server_count`); `S` is the server
-- table's size where the macro is used.
set_option hygiene false in
local macro "cntOf(" q:term ")" : term =>
  `((if ($q).request.server_count < S then ($q).request.server_count else S).val)

-- The live servers of a row: the first `cntOf` configured servers whose bit
-- in `removed` is clear, as endpoints.
local macro "liveOf(" q:term "," c:term ")" : term =>
  `((List.range $c).filterMap fun j =>
    if j < 64 ∧ ($q).removed.val / 2 ^ j % 2 = 1 then none
    else ((($q).request.servers.val[j]?).map fun e => epOf(e)))

-- An EDNS query answered without OPT with FORMERR or NOTIMP, or where EDNS
-- is required (RFC 6891 6.2.2).
local macro "refusedOf(" q:term "," r:term ")" : term =>
  `(($q).edns = true ∧ ($r).opt? = none ∧
    (($r).rcode = 1 ∨ ($r).rcode = 4 ∨ ($q).request.edns = .Required))

/-- The row a truncated UDP reply leaves (RFC 2181 9): over TCP, its
transmissions gone, due now. -/
@[mk_iff tcpAgainRow_iff]
structure TcpAgainRow (p' : Pending S A) (now : Std.U64) : Prop where
  tcp : p'.tcp = true
  restarted : p'.attempt_count.val = 0
  due : p'.next = now

/-- The row an EDNS failure leaves when the lookup may go on without OPT
(RFC 6891 6.2.2): without OPT, due now. -/
@[mk_iff ednsAgainRow_iff]
structure EdnsAgainRow (p' : Pending S A) (now : Std.U64) : Prop where
  edns_off : p'.edns = false
  due : p'.next = now

/-- The row a server fault leaves when another server is live (RFC 1035
7.2): the same request, the server that sent it pruned, due now. -/
@[mk_iff prunedRow_iff]
structure PrunedRow (p p' : Pending S A) (peer : Endpoint) (now : Std.U64) : Prop where
  request : p'.request = p.request
  pruned : Dns.Resolver.PruneRecommended (liveOf(p, cntOf(p))) epOf(peer) true
    (liveOf(p', cntOf(p)))
  due : p'.next = now

/-- An answered reply (RFC 1034 5.2.1, 5.2.3, RFC 1035 7.3): not truncated,
NOERROR or NXDOMAIN, the lookups and the output kept, the RTT sample taken
only as `Dns.Resolver.RttSampleOk` allows. -/
@[mk_iff answeredFacts_iff]
structure AnsweredFacts (s0 s0' : Dns L S A C Q P X) (r : Dns.Message) (p : Pending S A)
    (route : Route) : Prop where
  not_tc : r.header.tc = false
  rcode : r.rcode = 0 ∨ r.rcode = 3
  lookups : s0'.lookups = s0.lookups
  output : s0'.output = s0.output
  sample : ∃ sample, rtt.sole_send p route = ok sample ∧
    Dns.Resolver.RttSampleOk
      (((p.attempts.val.take p.attempt_count.val).filter
          (fun a => match Option.ofResult (Route.same a.route route) with
            | some true => true | _ => false)).map (fun a => a.sent.val))
      none s0.now.val (sample.map fun s => s0.now.val - s.val) ∧
    (sample = none → s0' = s0)

/-- What `take_reply_rfc` states of the step's result `taken`, `self'`, by
name: one field per RFC rule, in the statement's order. -/
@[mk_iff takeReplyFacts_iff]
structure TakeReplyFacts (s0 s0' : Dns L S A C Q P X) (r : Dns.Message) (p : Pending S A)
    (slot : Std.Usize) (route : Route) (peer : Endpoint) (replyLimit : Nat)
    (taken : reply.Taken) : Prop where
  truncated : r.header.tc = true →
    Dns.TcReplyHandling r replyLimit (match (generalizing := false) taken with | .Answer => true | _ => false)
      (match (generalizing := false) taken with | .Again => some Dns.tcpMessageLimit | _ => none) ∧
    (match (generalizing := false) taken with
      | .Again => ∃ p', s0'.lookups.rows.val[slot.val]? = some p' ∧ p'.tcp = true ∧
          p'.attempt_count.val = 0 ∧ p'.next = s0.now
      | _ => s0'.lookups.count.val = s0.lookups.count.val - 1)
  edns_failure : r.header.tc = false → ((r.rcode = 16 ∧ p.edns = true) ∨ refusedOf(p, r)) →
    Dns.EdnsFallbackRecommended (match p.request.edns with | .Required => true | _ => false)
      (match (generalizing := false) taken with | .Again => true | _ => false) ∧
    (match (generalizing := false) taken with
      | .Again => ∃ p', s0'.lookups.rows.val[slot.val]? = some p' ∧ p'.edns = false ∧
          p'.next = s0.now
      | .Answer => False
      | .Ended => s0'.lookups.count.val = s0.lookups.count.val - 1)
  server_fault : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) → ¬ refusedOf(p, r) →
    r.rcode ≠ 0 → r.rcode ≠ 3 →
    (match (generalizing := false) taken with
      | .Again => ∃ p', s0'.lookups.rows.val[slot.val]? = some p' ∧ p'.request = p.request ∧
          Dns.Resolver.PruneRecommended (liveOf(p, cntOf(p))) epOf(peer) true
            (liveOf(p', cntOf(p))) ∧ p'.next = s0.now
      | .Answer => False
      | .Ended => (liveOf(p, cntOf(p))).filter (· ≠ epOf(peer)) = [] ∧
          s0'.lookups.count.val = s0.lookups.count.val - 1)
  answer_used : r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) → ¬ refusedOf(p, r) →
    (r.rcode = 0 ∨ r.rcode = 3) → taken = .Answer
  answered : match (generalizing := false) taken with
    | .Answer => r.header.tc = false ∧ (r.rcode = 0 ∨ r.rcode = 3) ∧
        s0'.lookups = s0.lookups ∧ s0'.output = s0.output ∧
        ∃ sample, rtt.sole_send p route = ok sample ∧
          Dns.Resolver.RttSampleOk
            (((p.attempts.val.take p.attempt_count.val).filter
                (fun a => match Option.ofResult (Route.same a.route route) with
                  | some true => true | _ => false)).map (fun a => a.sent.val))
            none s0.now.val (sample.map fun s => s0.now.val - s.val) ∧
          (sample = none → s0' = s0)
    | _ => True

end DnsEngineTakeReply
