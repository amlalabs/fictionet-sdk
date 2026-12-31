import DnsEngine.Top.Loaded.Calls

/-! # A DNS server returns from every query

A program that calls `answer` or `serve` waits until the call returns. A call that never returns, or that stops with a panic, ends the service
for every client, and whoever can send a message chooses its octets. So both calls must return whatever the octets are
(`ReturnsFromEveryQuery`): names whose pointers go round, aliases that lead back to themselves, messages that are cut short.

The server may hold anything that a program can give it (`Reached`): many zones, none, blocked names. Calls that it refused may lie between.

That the calls which load a server return is a statement of its own, `ReturnsFromEveryLoad`, and that `answer_truncated` does is a part of
`TruncatesWhatItAnswers`. The calls of the rate limit are in `DnsRate.LimitsReplies`.

Not said, and so open:
* that a new server is made;
* that the way through the sockets returns;
* how long a call takes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- A program made a server, and any calls that returned, in any order, left it as `s`. Every name it gave is one that a `Name` can hold. -/
inductive Reached {S : Type} (server : Calls S) : S → Prop
  | made {limits : responder.Limits} {udp : Nat} {s : S} (made : server.New limits udp s) : Reached server s
  | zone {s s' : S} {zone : responder.store.Zone} {result : core.result.Result responder.ZoneId responder.Refusal} (before : Reached server s)
      (origin : NameOk zone.origin) (call : server.addZone s zone = ok (result, s')) : Reached server s'
  | record {s s' : S} {handle : responder.ZoneId} {record : records.Record} {result : core.result.Result Unit responder.Refusal}
      (before : Reached server s) (owner : NameOk record.owner) (call : server.addRecord s handle record = ok (result, s')) : Reached server s'
  | blocked {s s' : S} {blocked : names.Name} {result : core.result.Result Unit responder.Refusal} (before : Reached server s)
      (isName : NameOk blocked) (call : server.block s blocked = ok (result, s')) : Reached server s'
  | answered {s s' : S} {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome}
      (before : Reached server s) (call : server.answer s on query out ask = ok (outcome, s', out')) : Reached server s'
  | truncated {s s' : S} {query out out' : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome} (before : Reached server s)
      (call : server.answerTruncated s query out ask = ok (outcome, s', out')) : Reached server s'
  | served {s s' : S} {stream out buffer out' buffer' : Slice U8} {ask : responder.Ask} {served : responder.stream.Served}
      (before : Reached server s) (call : server.serve s stream out buffer ask = ok (served, s', out', buffer')) : Reached server s'

/-- `answer` and `serve` return, whatever octets they are given and however long their buffers are. -/
structure ReturnsFromEveryQuery {S : Type} (server : Calls S) : Prop where
  answer {s : S} (reached : Reached server s) (on : responder.Transport) {query out : Slice U8} (ask : responder.Ask)
    (isQuery : RustSlice query) (isOut : RustSlice out) : ∃ returned, server.answer s on query out ask = ok returned
  serve {s : S} (reached : Reached server s) {stream out buffer : Slice U8} (ask : responder.Ask) (isStream : RustSlice stream)
    (isOut : RustSlice out) (isBuffer : RustSlice buffer) : ∃ returned, server.serve s stream out buffer ask = ok returned

end DnsLoaded
