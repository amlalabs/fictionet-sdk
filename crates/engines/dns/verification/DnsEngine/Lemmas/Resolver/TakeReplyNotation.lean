import FictionetEngineDns
import Dns.Spec.ProtoSpec
import DnsEngine.Record.Notation

/-! # The notations of `take_reply_rfc`'s statement

`DnsEngineTakeReply.take_reply_rfc` and the structures that name its parts
(`Lemmas/Resolver/TakeReplyFacts.lean`) write three things the same way:

* `cntOf(q)`: the lookup's server count, as `lookup::server_count` reads it
  (the request's count, at most the table size `S`);
* `liveOf(q, c)`: the live servers of a row, the first `c` configured
  servers whose bit in `removed` is clear, as endpoints;
* `refusedOf(q, r)`: an EDNS query answered without OPT with FORMERR or
  NOTIMP, or where EDNS is required (RFC 6891 6.2.2).

They are scoped to `DnsEngineTakeReply`. `cntOf` names the table size `S`
of the place it is used, so it is written without hygiene. -/

open Aeneas Aeneas.Std
open DnsEngineNotation

namespace DnsEngineTakeReply

set_option hygiene false in
/-- The lookup's server count (`lookup::server_count`). -/
scoped macro "cntOf(" q:term ")" : term =>
  `((if ($q).request.server_count < S then ($q).request.server_count else S).val)

/-- The live servers of a row, as endpoints. -/
scoped macro "liveOf(" q:term "," c:term ")" : term =>
  `((List.range $c).filterMap fun j =>
    if j < 64 ∧ ($q).removed.val / 2 ^ j % 2 = 1 then none
    else ((($q).request.servers.val[j]?).map fun e => epOf(e)))

/-- An EDNS query answered without OPT where the lookup may not keep EDNS. -/
scoped macro "refusedOf(" q:term "," r:term ")" : term =>
  `(($q).edns = true ∧ ($r).opt? = none ∧
    (($r).rcode = 1 ∨ ($r).rcode = 4 ∨ ($q).request.edns = .Required))

end DnsEngineTakeReply
