import DnsEngine.Inv.Responder.Run

/-! # A server that a program has loaded

The statements of this folder are about what a program sees of a DNS server: the calls it makes and what they return. They are said of any
server with these calls (`Calls`), so that a wrong server can be shown to break them. `engine` is the server that runs.

`Loaded` says what the program did: it made a server, added one zone and then records, each accepted, and may have had queries answered in
between. The zone and the records are those the program gave. Nothing here reads the tables of the server. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- The calls of a DNS server, on servers of the type `S`. A call returns what it answers, the server after it, and the buffers it wrote. -/
structure Calls (S : Type) where
  /-- `s` was just made, with room for what `limits` says. A reply of it over UDP has room for `udp` octets. -/
  New (limits : responder.Limits) (udp : Nat) (s : S) : Prop
  addZone : S → responder.store.Zone → Result (core.result.Result responder.ZoneId responder.Refusal × S)
  addRecord : S → responder.ZoneId → records.Record → Result (core.result.Result Unit responder.Refusal × S)
  block : S → names.Name → Result (core.result.Result Unit responder.Refusal × S)
  answer : S → responder.Transport → Slice U8 → Slice U8 → responder.Ask → Result (responder.Outcome × S × Slice U8)
  answerTruncated : S → Slice U8 → Slice U8 → responder.Ask → Result (responder.Outcome × S × Slice U8)
  serve : S → Slice U8 → Slice U8 → Slice U8 → responder.Ask → Result (responder.stream.Served × S × Slice U8 × Slice U8)

/-- The server that runs, on tables of any kind. A new one comes from the builder. Two settings of it bound a reply over UDP, `udp_payload_bytes`
and `udp_reply_bytes`. Each is 1,232 octets unless the program gives another number, and the smaller one counts. -/
def engine {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X) : Calls (responder.Server M Z R B O S X) where
  New limits udp s := ∃ (A : Type) (builder : responder.builder.Builder A) (arenas : responder.Arenas M Z R B O S X),
    responder.builder.Builder.build_in MI builder arenas = ok (.Ok s) ∧ builder.limits = limits ∧
      min builder.config.udp_payload.val builder.config.udp_reply_bytes.val = udp
  addZone := responder.store.Server.add_zone MI
  addRecord := responder.store.Server.add_record MI
  block := responder.store.Server.block MI
  answer := responder.resolve.Server.answer MI
  answerTruncated := responder.resolve.Server.answer_truncated MI
  serve := responder.stream.serve MI

/-- The domain name that a `Name` holds. -/
def nameOf (nm : names.Name) : Dns.Name := (nameAt (wireOf nm.wire.val) 0 nm.len.val).getD []

/-- Rust has no longer slice: "the total size of the slice must be no larger than `isize::MAX`". -/
def RustSlice (octets : Slice U8) : Prop := (octets.length : Int) ≤ Isize.max

/-- The program made the server `s` and added `zone` to it, whose handle is `handle`, and then `records` in this order. Every call accepted what
it was given. A reply has room for `most` records. Queries may have come at any time, into buffers of any length. -/
inductive Loaded {S : Type} (server : Calls S) (most : Nat) (zone : responder.store.Zone) (handle : responder.ZoneId) :
    List records.Record → S → Prop
  | zone {limits : responder.Limits} {udp : Nat} {new s : S} (made : server.New limits udp new) (inReply : limits.reply_records.val = most)
      (origin : NameOk zone.origin) (added : server.addZone new zone = ok (.Ok handle, s)) :
      Loaded server most zone handle [] s
  | record {record : records.Record} {records : List records.Record} {s s' : S} (before : Loaded server most zone handle records s)
      (owner : NameOk record.owner) (added : server.addRecord s handle record = ok (.Ok (), s')) :
      Loaded server most zone handle (records ++ [record]) s'
  | answered {records : List records.Record} {s s' : S} {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask}
      {outcome : responder.Outcome} (before : Loaded server most zone handle records s) (isQuery : RustSlice query) (isOut : RustSlice out)
      (call : server.answer s on query out ask = ok (outcome, s', out')) :
      Loaded server most zone handle records s'
  | truncated {records : List records.Record} {s s' : S} {query out out' : Slice U8} {ask : responder.Ask} {outcome : responder.Outcome}
      (before : Loaded server most zone handle records s) (isQuery : RustSlice query) (isOut : RustSlice out)
      (call : server.answerTruncated s query out ask = ok (outcome, s', out')) :
      Loaded server most zone handle records s'
  | served {records : List records.Record} {s s' : S} {stream out buffer out' buffer' : Slice U8} {ask : responder.Ask}
      {served : responder.stream.Served} (before : Loaded server most zone handle records s) (isStream : RustSlice stream)
      (isOut : RustSlice out) (isBuffer : RustSlice buffer)
      (call : server.serve s stream out buffer ask = ok (served, s', out', buffer')) :
      Loaded server most zone handle records s'

end DnsLoaded
