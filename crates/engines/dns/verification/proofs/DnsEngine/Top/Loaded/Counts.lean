import DnsEngine.Top.Loaded.Stream

/-! # `serve` counts only octets that are there

A program sends the first `written` octets of `out`, and tells the connection to forget the first `consumed` octets of the stream. If a count
were longer than its buffer, the program would stop with a panic, or the connection would refuse to forget so many octets and show the same
queries again.

`KeepsEveryQuery` does not say it: all that a server with one query in its stream takes is that query, whether it says that it took the 21
octets of it or 22 (`more_taken_refuted` in `WrongStream.lean`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- Whatever was loaded, the two counts that `serve` returns are within the stream and within `out`. -/
def CountsWhatIsThere {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {stream out buffer out' buffer' : Slice U8} {ask : responder.Ask} {served : responder.stream.Served} {s' : S},
    RustSlice stream → RustSlice out → RustSlice buffer → server.serve s stream out buffer ask = ok (served, s', out', buffer') →
    served.consumed.val ≤ stream.length ∧ served.written.val ≤ out.length

end DnsLoaded
