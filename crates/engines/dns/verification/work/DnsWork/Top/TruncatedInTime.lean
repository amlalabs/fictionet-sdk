import DnsWork.Top.InTime

/-! # How long a truncated reply takes

A program that limits its replies sends a truncated one (`answer_truncated`) to clients that ask too often, so this call too is made as often as
somebody wishes. The server looks for the whole answer first, since TC says whether there is one (`TruncatesWhatItAnswers`). So the call may take
what `answer` takes for a reply of 512 octets, and no truncated reply is longer. RFC 1035, section 4.2.1: "Messages carried by UDP are restricted to
512 bytes (not counting the IP or UDP headers)." A client may say by EDNS that it takes more (RFC 6891, section 6.2.3), but a reply without records
does not need more. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsLoaded

/-- `counted` is the call `answer_truncated` of `server` with its steps counted. Its reply has 512 octets at most, whatever room there is for
it, and no call takes more steps than `answerSteps` for a reply of 512 octets. -/
structure TruncatesInTime {S : Type} (server : Calls S)
    (counted : S → Slice U8 → Slice U8 → responder.Ask → Counted.C (responder.Outcome × S × Slice U8)) : Prop where
  counts (s : S) (query out : Slice U8) (ask : responder.Ask) : Counted.Erases (server.answerTruncated s query out ask) (counted s query out ask)
  inTime {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S} (before : Given server limits udp loads s) {query out : Slice U8}
    (ask : responder.Ask) (isQuery : RustSlice query) (isOut : RustSlice out) :
    ∃ outcome s' out' steps, (counted s query out ask).run = ok ((outcome, s', out'), steps) ∧ replyOctets outcome ≤ 512 ∧
      steps ≤ answerSteps limits loads query.length 512

end DnsLoaded
