import Dns.Spec.Resolver
import DnsEngine.Lemmas.Resolver.QueryMessage

/-! # The run of a resolver

The events a program sees, in order: its calls, with what it gave, and the outputs
it took. The statements on a resolver read this list alone. -/

set_option autoImplicit false

open Dns Dns.Resolver

namespace DnsResolver

/-- The way of a query and its reply: over UDP between this host's endpoint
and the server's, or on a connection. -/
inductive Route where
  | udp (host server : Endpoint)
  | tcp (key : Nat)

/-- A query a resolver sent, the standard query (`DnsQueryWire.queryMessage`): the
ID, the question name's octets, QTYPE and QCLASS, and the UDP payload size its OPT
record offers, when it has one. -/
structure Sent where
  id : Aeneas.Std.U16
  qname : Bytes
  qtype : Aeneas.Std.U16
  qclass : Aeneas.Std.U16
  payload : Option Aeneas.Std.U16

/-- What a program asks: the question, the servers to ask that an address of
this host fits, the time the lookup must end by, whether a reply without OPT is
of no use to it (RFC 6891 6.2.2), and whether it asks over TCP at once. -/
structure Request where
  question : Question
  servers : List Endpoint
  deadline : Nat
  needsEdns : Bool
  tcpFirst : Bool

/-- What the run shows, in order: what each call took and what it gave.
`clock` is the time a call was given. `asked` is a lookup taken in, not one
refused. `drained` is a call for an output that had none to give, and `held` a
draw refused because the resolver holds one. `connect` is a connection to a server the
resolver asked for to serve that lookup, `connected` one that opened to a server,
`aborted` one that the program gives up, `close` one that the resolver asks to close, and
`closed` one that is no more.
`received` has the length of the reply in octets. `ended` names the reply the
result comes from, if one does. -/
inductive Event where
  | clock (now : Nat)
  | draw (id port : Aeneas.Std.U16)
  | asked (handle : Nat) (request : Request)
  | reduced (handle : Nat)
  | cancelled (handle : Nat)
  | received (route : Route) (r : Message) (octets : Nat)
  | connected (key : Nat) (server : Endpoint)
  | aborted (key : Nat)
  | close (key : Nat)
  | closed (key : Nat)
  | sent (handle : Nat) (route : Route) (s : Sent)
  | connect (handle : Nat) (server : Endpoint)
  | drained
  | held
  | ended (handle : Nat) (used : Option Message) (result : Result)
  | other

/-- What a resolver was built with, as far as the rules read it: the work one
lookup may spend, how often it asks one server for one name, the least and the
longest wait for a reply over UDP, and the wait over TCP. None is zero:
`Builder::build` refuses that. -/
structure Settings where
  work : Nat
  sends : Nat
  udpWait : Nat
  udpMost : Nat
  tcpWait : Nat
  works : 0 < work
  asks : 0 < sends
  waitsUdp : 0 < udpWait
  waitsTcp : 0 < tcpWait

/-- The time at place `i`: the last one a call was given. -/
def timeAt (run : List Event) (i : Nat) : Nat :=
  ((run.take i).reverse.findSome? fun e => match e with | .clock t => some t | _ => none).getD 0

/-- The event frees the handle `h`. -/
def Frees (h : Nat) (e : Event) : Prop :=
  e = .cancelled h ∨ ∃ used result, e = .ended h used result

/-- Place `i` lies in the lookup that was asked at place `a` with the handle
`h`: the handle was not free again in between. -/
def Live (run : List Event) (h a i : Nat) : Prop :=
  a < i ∧ ∀ k e, a < k → k < i → run[k]? = some e → ¬ Frees h e

end DnsResolver
