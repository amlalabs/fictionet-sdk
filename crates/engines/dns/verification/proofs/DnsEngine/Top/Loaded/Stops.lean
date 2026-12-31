import DnsEngine.Top.Loaded.ServesAnswers

/-! # `serve` asks for no more room than it needs

`serve` leaves a message in the stream when one of its buffers is too short, and names a length. `KeepsEveryQuery` says that the buffer is
shorter than that. This is of little use if the length is wrong: a server that asks for more than the reply takes would never send a short reply
to a program with short buffers. So the length is that of a reply that `serve` may give (`AsksForWhatItNeeds`).

For `buffer` it is the shortest one. For `out` this is not said: when `buffer` is too short for the answer, `serve` may give any server failure
that the RFCs allow, and the text does not say that the one it measured is the one that it writes later. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- For the message `query`, `length` is how long `buffer` must be, when it has `room` octets. -/
structure Shortest {S : Type} (server : Calls S) (loads : Loads) (udp : Nat) (s : S) (room : Nat) (ask : responder.Ask) (query : Slice U8)
    (length : Nat) : Prop where
  /-- A buffer of `length` octets has room for a reply, and is full then. -/
  full : ∃ reply, SaysTo server loads udp s length ask query (some reply) ∧ reply.length = length
  /-- No reply that `serve` may give now is shorter, and a server failure is one. -/
  least : ∀ {reply}, SaysTo server loads udp s room ask query (some reply) → length ≤ reply.length

/-- `serve` stopped at the message `query`, when the server was `s` and `buffer` had `room` octets. The length that it names is needed. -/
def NeedsRoom {S : Type} (server : Calls S) (loads : Loads) (udp : Nat) (s : S) (room : Nat) (ask : responder.Ask) (query : Slice U8) :
    responder.stream.Stop → Prop
  -- In `out` goes a reply, after its length, which has two octets.
  | .OutFull length => ∃ reply, SaysTo server loads udp s room ask query (some reply) ∧ length.val = reply.length + 2
  | .BufferFull length => Shortest server loads udp s room ask query length.val
  -- The other two do not ask for room. They are in `KeepsEveryQuery`.
  | .Incomplete | .Missing _ => True

/-- Whatever was loaded, the length that `serve` names is the one that the next message needs. The server that this message meets, `s1`, has the
same loads as `s`, for no query changes them. -/
def AsksForWhatItNeeds {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {stream out buffer out' buffer' : Slice U8} {ask : responder.Ask} {served : responder.stream.Served} {s' : S},
    RustSlice stream → RustSlice out → RustSlice buffer → server.serve s stream out buffer ask = ok (served, s', out', buffer') →
    ∀ message ∈ (Dns.deframe (wireOf (stream.val.drop served.consumed.val))).1.head?,
      ∃ s1 query, Given server limits udp loads s1 ∧ RustSlice query ∧ wireOf query.val = message ∧
        NeedsRoom server loads udp s1 buffer.length ask query served.stop

end DnsLoaded
