import DnsEngine.Top.Loaded.Stream
import DnsWork.Top.InTime

/-! # How long the messages of a stream take

`serve` answers the messages that a TCP connection brought, one after another, and returns when it has no whole message left or has to stop. A client
may send many messages at once, and may send them in pieces, so that `serve` is called again and again. The time of a call may grow with the
messages that it takes from the stream, and with the octets that it is given, but not with the product of the two: a server that looks through
the whole stream again for each message breaks the statement (`WrongOthersInTime.lean`). What the call says that it took is no more than it was given,
so the time is bounded by the stream.

Each message that is taken may need an answer of its own, and so does the one at which the call stops. Each costs what `answer` says for the longest
reply, 65,535 octets, since a reply that has no room in the buffer is written nowhere but was still measured. A message of fewer than 12
octets has no whole header (RFC 1035, section 4.1.1) and gets no answer. With the two octets of its length, a message that gets one takes 14
octets of the stream at least. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsLoaded

/-- The steps for a stream of `stream` octets, of which the call took `consumed`. -/
def serveSteps (limits : responder.Limits) (loads : Loads) (stream consumed : Nat) : Nat :=
  (consumed / 14 + 1) * answerSteps limits loads 0 longestMessage + 2_000 * (stream + 1)

/-- `counted` is the call `serve` of `server` with its steps counted. A call takes no more octets than the stream has, and no more
steps than `serveSteps`. -/
structure ServesInTime {S : Type} (server : Calls S)
    (counted : S → Slice U8 → Slice U8 → Slice U8 → responder.Ask → Counted.C (responder.stream.Served × S × Slice U8 × Slice U8)) : Prop where
  counts (s : S) (stream out buffer : Slice U8) (ask : responder.Ask) :
    Counted.Erases (server.serve s stream out buffer ask) (counted s stream out buffer ask)
  inTime {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S} (before : Given server limits udp loads s) {stream out buffer : Slice U8}
    (ask : responder.Ask) (isStream : RustSlice stream) (isOut : RustSlice out) (isBuffer : RustSlice buffer) :
    ∃ served s' out' buffer' steps, (counted s stream out buffer ask).run = ok ((served, s', out', buffer'), steps) ∧
      served.consumed.val ≤ stream.length ∧ steps ≤ serveSteps limits loads stream.length served.consumed.val

end DnsLoaded
