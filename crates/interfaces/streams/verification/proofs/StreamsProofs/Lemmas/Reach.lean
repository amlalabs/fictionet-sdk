module
public import FictionetInterfaceStreams
public import StreamOver
@[expose] public section

/-! # The runs of one provider of a stream's two ends

The states a provider of `InPlace` and `Calls` (`crates/interfaces/streams`)
reaches from the calls of a user at each end of one stream, with the log of
what each call the provider took did to the stream (`Machines.Streams.Op`,
`core/verification/proofs/StreamOver.lean`). Each end is a slot; `side` says which
end of the stream a slot is.

A step is one use of the calls, as a user of the interface makes it:
* RECEIVE: the user reads the ready octets where they sit (`readable`) and
  RECEIVEs the first `n` of them; taken, it logs `receive` of those octets.
* SEND: the user is shown the front of the free room
  (`writable_front_mut`), writes octets in it, and SENDs the first `n`;
  taken, it logs `send` of those octets.
* CLOSE and ABORT, taken, log `close` and `abort`.
* The end: STATUS shows the receiving direction ended (`Ends`) with no
  octet ready; it logs `ended` and changes nothing.
* A call the provider does not take (`Waits`, `Gone`, `Refused`), a
  write in the free room with no SEND, `set`, and `Calls::status` log
  nothing.

`readable_front_mut`, which lets a reader change ready octets before it
takes them, is no step: a user that changes octets in place is not reading
a stream. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_streams
open Machines.Streams

namespace Streams

variable {P S X T I C Info : Type}

/-- The octets ready to read, in order: the first part, then the second. -/
def ready (a b : Slice U8) : List U8 := a.val ++ b.val

/-- The states `p₀` leads to by the calls of the users at the two ends,
with the log of what each call taken did. `Ends` reads STATUS's answer:
the receiving direction ended. -/
inductive Reached (ip : InPlace P S Info) (cs : Calls P S X T I C) (side : S → Side)
    (Ends : Info → Prop) (p₀ : P) : P → List (Side × Op) → Prop
  | start : Reached ip cs side Ends p₀ p₀ []
  | receive {p p' : P} {log : List (Side × Op)} {s : S} {a b : Slice U8} {n : U64}
      {now : fictionet_core.Time} :
      Reached ip cs side Ends p₀ p log → ip.readable p s = ok (a, b) →
      n.val ≤ (ready a b).length →
      cs.call p now s (.Receive n) = ok (.Taken, p') →
      Reached ip cs side Ends p₀ p' (log ++ [(side s, .receive ((ready a b).take n.val))])
  | send {p p₁ p' : P} {log : List (Side × Op)} {s : S} {room room' : Slice U8}
      {back : Option (Slice U8) → P} {n : U64} {x : X} {now : fictionet_core.Time} :
      Reached ip cs side Ends p₀ p log → ip.writable_front_mut p s = ok (some room, back) →
      room'.length = room.length → n.val ≤ room'.length → p₁ = back (some room') →
      cs.call p₁ now s (.Send n x) = ok (.Taken, p') →
      Reached ip cs side Ends p₀ p' (log ++ [(side s, .send (room'.val.take n.val))])
  | close {p p' : P} {log : List (Side × Op)} {s : S} {now : fictionet_core.Time} :
      Reached ip cs side Ends p₀ p log → cs.call p now s .Close = ok (.Taken, p') →
      Reached ip cs side Ends p₀ p' (log ++ [(side s, .close)])
  | abort {p p' : P} {log : List (Side × Op)} {s : S} {now : fictionet_core.Time} :
      Reached ip cs side Ends p₀ p log → cs.call p now s .Abort = ok (.Taken, p') →
      Reached ip cs side Ends p₀ p' (log ++ [(side s, .abort)])
  | ended {p : P} {log : List (Side × Op)} {s : S} {info : Info} {a b : Slice U8} :
      Reached ip cs side Ends p₀ p log → ip.status p s = ok (some info) → Ends info →
      ip.readable p s = ok (a, b) → ready a b = [] →
      Reached ip cs side Ends p₀ p (log ++ [(side s, .ended)])
  | untaken {p p' : P} {log : List (Side × Op)} {s : S} {c : Call X} {r : Called (Call X) C}
      {now : fictionet_core.Time} :
      Reached ip cs side Ends p₀ p log → cs.call p now s c = ok (r, p') →
      r ≠ .Taken →
      Reached ip cs side Ends p₀ p' log
  | write {p : P} {log : List (Side × Op)} {s : S} {o : Option (Slice U8)}
      {back : Option (Slice U8) → P} {o' : Option (Slice U8)} :
      Reached ip cs side Ends p₀ p log → ip.writable_front_mut p s = ok (o, back) →
      (∀ room, o = some room → ∃ room', o' = some room' ∧ room'.length = room.length) →
      (o = none → o' = none) →
      Reached ip cs side Ends p₀ (back o') log
  | set {p p' : P} {log : List (Side × Op)} {s : S} {t : T} {r : Called T C}
      {now : fictionet_core.Time} :
      Reached ip cs side Ends p₀ p log → cs.set p now s t = ok (r, p') →
      Reached ip cs side Ends p₀ p' log
  | status {p p' : P} {log : List (Side × Op)} {s : S} {r : core.result.Result I C}
      {now : fictionet_core.Time} :
      Reached ip cs side Ends p₀ p log → cs.status p now s = ok (r, p') →
      Reached ip cs side Ends p₀ p' log

end Streams
