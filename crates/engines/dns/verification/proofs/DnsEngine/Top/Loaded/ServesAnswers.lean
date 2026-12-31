import DnsEngine.Top.Loaded.Given

/-! # What `serve` says to each query

`serve` writes for each message what `answer` gives over TCP with a buffer as long as `buffer`, and is silent where `answer` is
(`ServesWhatItAnswers`). So what the other statements say of the replies of `answer` holds for those of `serve`: that they come from what was
loaded (`AnswersFromWhatWasLoaded`), and that they are errors only for a reason (`ErrsForAReason`).

There is one exception. When `answer` finds no room for its reply in the buffer, the client still waits, and the replies to the queries behind
this one wait with it. Then `serve` sends a server failure, if there is room for that. SERVFAIL says that "the name server was unable to process
this query due to a problem with the name server" (RFC 1035, section 4.1.1), and here the problem is the short buffer. An error about the form of
the query, such as FORMERR or BADVERS, has no more octets than a server failure, so none is ever replaced by one.

That `serve` returns, that it leaves no query out, and why it stops, is said in `KeepsEveryQuery`.

Not said, and so open: why `serve` stops, when more than one zone was loaded. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- What `serve`, with a buffer of `room` octets, does with the message `query` that it takes from the stream when the server is `s`. It writes a
reply, or nothing. -/
inductive SaysTo {S : Type} (server : Calls S) (loads : Loads) (udp : Nat) (s : S) (room : Nat) (ask : responder.Ask) (query : Slice U8) :
    Option Dns.Bytes → Prop
  | silent {out out' : Slice U8} {s' : S} (isRoom : out.length = room) (answer : server.answer s .Tcp query out ask = ok (.Dropped, s', out')) :
      SaysTo server loads udp s room ask query none
  | answer {out out' : Slice U8} {length : Usize} {s' : S} (isRoom : out.length = room)
      (answer : server.answer s .Tcp query out ask = ok (.Reply length, s', out')) :
      SaysTo server loads udp s room ask query (some (wireOf (out'.val.take length.val)))
  /-- There is no room for the reply of `answer`. The query decodes, and the server failure `octets` is a reply to it that the RFCs allow. -/
  | failure {out out' : Slice U8} {length : Usize} {s' : S} {q : Dns.Message} {data : Dns.Run.ServedData} {full reply : Dns.Message}
      {octets : Dns.Bytes} (isRoom : out.length = room) (answer : server.answer s .Tcp query out ask = ok (.NoRoom length, s', out'))
      (read : Dns.decodeLenient (wireOf query.val) = .ok q) (serves : Serves loads data)
      (allowed : Allowed (authority data udp) (transportOf .Tcp) q full reply octets) (isFailure : reply.rcode = Dns.Rcode.servFail) :
      SaysTo server loads udp s room ask query (some octets)

/-- Whatever was loaded, the replies that `serve` writes to `out` are what comes of the messages that it takes from `stream`, in their order.
The server that a message meets, `s1`, has the same loads as `s`, for no query changes them. -/
def ServesWhatItAnswers {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {stream out buffer out' buffer' : Slice U8} {ask : responder.Ask} {served : responder.stream.Served} {s' : S},
    RustSlice stream → RustSlice out → RustSlice buffer → server.serve s stream out buffer ask = ok (served, s', out', buffer') →
    ∃ replies, List.Forall₂ (fun message reply => ∃ s1 query, Given server limits udp loads s1 ∧ RustSlice query ∧ wireOf query.val = message ∧
        SaysTo server loads udp s1 buffer.length ask query reply) (Dns.deframe (wireOf (stream.val.take served.consumed.val))).1 replies ∧
      wireOf (out'.val.take served.written.val) = ((replies.filterMap id).map Dns.tcpFrame).flatten

end DnsLoaded
