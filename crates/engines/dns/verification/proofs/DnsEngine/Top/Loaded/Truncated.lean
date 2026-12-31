import Dns.Spec.Encode
import DnsEngine.Top.Loaded.Returns

/-! # What a truncated reply says

A program that limits its replies sends some clients a truncated one (`answer_truncated`), so that a client whose address was not forged asks
again over TCP. It has no records, which keeps it short, and must still be a right reply to the query.

What is right for a query is said elsewhere, of `answer`. So the truncated reply is compared with the reply that `answer` gives to the same
query, on the same server and with a buffer for every message (`TruncatesWhatItAnswers`): it is that reply without its records (`cutShort`). A
message that does not decode may be shorter than even that, and then gets nothing.

That it is no longer than the query is said in `TruncatesWithinTheQuery`.

Not said, and so open: which clients get a truncated reply, which is the rate limit's choice. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The reply `full` without its records. The question stays, and so does the OPT record, which a reply to a query with OPT must have, but not
the options in it.

The TC bit says that the client missed something. RFC 2181, section 9: "The TC bit should be set in responses only when an RRSet is required as
a part of the response, but could not be included in its entirety. The TC bit should not be set merely because some extra information could have
been included, but there was insufficient room. This includes the results of additional section processing." The records of the answer and
authority sections are required, and the other addresses are extra. A referral may need the addresses of its name servers too, but it has
their NS records in the authority section, so TC is set for it. The one option that `answer` writes is an extended error. RFC 8914, section 3:
"Implementations SHOULD set the truncation bit when dropping EDE options." TC stays set where `full` was itself truncated. -/
def cutShort (full : Dns.Message) : Dns.Message where
  header := { full.header with
    tc := full.header.tc || !full.answer.isEmpty || !full.authority.isEmpty || full.opt?.any fun opt => !opt.options.isEmpty }
  question := full.question
  answer := []
  authority := []
  additional := (full.opt?.map fun opt => .opt { opt with options := [] }).toList

/-- How `answer` ended for `query`, which left `answered` in its buffer, and then how `answer_truncated` ends for it, with the buffer `out`
which it leaves as `out'`. -/
inductive Shortened (query answered out out' : Slice U8) : responder.Outcome → responder.Outcome → Prop
  /-- No reply is sent to a message that gets none. -/
  | dropped : Shortened query answered out out' .Dropped .Dropped
  /-- The program asked to hear of names that the server does not have, and hears of the same one. -/
  | missing (unheld : names.Name) : Shortened query answered out out' (.Missing unheld) (.Missing unheld)
  | reply {length short : Usize} {full : Dns.Message} (isFull : Dns.decode (wireOf (answered.val.take length.val)) = .ok full)
      (isLength : short.val = (Dns.Encode.message (cutShort full)).length) (few : short.val ≤ 512)
      (isShort : wireOf (out'.val.take short.val) = Dns.Encode.message (cutShort full)) :
      Shortened query answered out out' (.Reply length) (.Reply short)
  /-- The buffer is too short, and the program hears how long the reply is. -/
  | noRoom {length needed : Usize} {full : Dns.Message} (isFull : Dns.decode (wireOf (answered.val.take length.val)) = .ok full)
      (isLength : needed.val = (Dns.Encode.message (cutShort full)).length) (few : needed.val ≤ 512) (over : out.length < needed.val) :
      Shortened query answered out out' (.Reply length) (.NoRoom needed)
  /-- The query does not decode, and even the truncated reply has more octets. Nothing is sent, for the address of the client may be forged. -/
  | withheld {length : Usize} {full : Dns.Message} (isFull : Dns.decode (wireOf (answered.val.take length.val)) = .ok full)
      (broken : ∀ q, Dns.decodeLenient (wireOf query.val) ≠ .ok q) (more : query.length < (Dns.Encode.message (cutShort full)).length) :
      Shortened query answered out out' (.Reply length) .Dropped

/-- For every query, `answer_truncated` returns, and its reply is the one that `answer` gives over UDP, without the records. It has 512
octets at most, which every client takes over UDP (RFC 1035, section 4.2.1). No message is longer than 65,535 octets, so a buffer of that length
has room for the reply of `answer`. -/
def TruncatesWhatItAnswers {S : Type} (server : Calls S) : Prop :=
  ∀ {s : S} (_ : Reached server s) {query large out : Slice U8} (ask : responder.Ask) (_ : RustSlice query) (_ : RustSlice large)
    (_ : 65535 ≤ large.length) (_ : RustSlice out),
    ∃ outcome s1 answered short s2 out', server.answer s .Udp query large ask = ok (outcome, s1, answered) ∧
      server.answerTruncated s query out ask = ok (short, s2, out') ∧ Shortened query answered out out' outcome short

end DnsLoaded
