import DnsEngine.Lemmas.Responder.Writes.Sends

/-! # An error reply in any buffer

An error reply has a header, the question if it was read, and an OPT record if the query has one. That is 282 octets at most. `error`
returns with any buffer, and asks no more of it (`error_short`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderFinish DnsResponderEchoed

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X} {out : Slice U8}

/-- `outcome` is that of the short message `full` with the header of an error reply to `q`: it is in `out'`, or `out` is too short for it. -/
structure ShortReply (q : responder.read.Query) (rcode : U16) (out out' : Slice U8) (outcome : responder.Outcome) (full : Dns.Message) :
    Prop where
  sent : WholeOrNoRoom full out out' outcome
  fits : Dns.Wire.MessageFits full
  header : full.header = hdrOf q rcode
  few : (Dns.Encode.message full).length ≤ 282

/-- `error` returns. It writes such a reply, or says how long it is. -/
theorem error_short (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (q : responder.read.Query) (on : responder.Transport)
    {query : Slice U8} (isQuery : query.length < Usize.max) {rcode : U16} (small : rcode.val ≤ Dns.Rcode.yxDomain) (short : out.length + 65600 ≤ Usize.max) :
    ∃ outcome s' out' full, responder.resolve.Server.error MI s q query rcode on .AsNeeded out = ok (outcome, s', out') ∧
      ShortReply q rcode out out' outcome full := by
  obtain ⟨_, _, _, _, ⟨is, run⟩, -, unblocked, header⟩ := error_sends (q := q) (on := on) hlaw good isQuery small
  have few := is.question_few unblocked
  obtain ⟨_, _, -, enough, chosen, -, sends⟩ := is.as_needed hlaw on
  obtain rfl := chosen.eq_whole (few.trans (by omega))
  obtain ⟨_, _, _, finish, sent, -⟩ := sends short
  exact ⟨_, _, _, _, run finish, sent, is.fits, header, few⟩

end DnsResponderWrites
