import DnsEngine.Top.Loaded.ServesAnswers
import DnsSockets.Program
import StackProofs.Acceptance.OnePair

/-! # Over TCP a client reads the replies to its own queries, whole and in order

Two programs on two hosts have one TCP connection between them. The one is a client that writes DNS queries, each behind the two octets of its
length (RFC 1035, section 4.2.2). The other answers them by the rules of its program. `AnswersConnection` says, after every call of either of
them:

* what the server's program wrote on the connection are the replies of the DNS server to the first messages that the client wrote, each reply
  whole and in the order of the queries. The reply to a query of another connection is not there, and none is there twice;
* every octet that it took from the connection is of one of these messages: its reply was written, or the server has none for it. So no query
  is lost.

What the client reads is the start of what the server's program wrote (`ReadsWhatWasWritten`, from the statement on two hosts). So the
client reads the replies to its own queries, and the first one that it misses is the first one that is still on its way.

The hosts, their records and what is asked of the connection (`Joined`) are those of `StackProofs/Acceptance/OnePair.lean`. The server's
program begins to serve the connection with the call `from_`, before anything was read or written on it, and until the call `to_` it has it on
one socket, `socket`. So nothing is said of a connection that it takes over half served.

A reply (`SaysToMessage`) is one that a server with the same loads gives. It need not have been in the very state that this one was in at that
call. No query changes the loads, and the cache that a query may change is not a part of them. What the reply to a message may be is said of
`serve` in `DnsEngine/Top/Loaded/ServesAnswers.lean`.

Not said, and so open: that a query is answered at all. The program may never look at the connection, and the stack may refuse each write.
A reply that is longer than the send buffer is never written, as the documentation of `serve` says. Nor is it said how long a call takes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsLoaded
open Machines.Streams (Side)
open StackAccept (RunStepOf)
open StackAccept.OnePair
open fictionet_stack.sockets (TcpHandle)

set_option autoImplicit false

namespace DnsSockets

/-- What the server says to a message of the stream, with a buffer of `room` octets for its reply: a reply, or nothing. -/
def SaysToMessage {S : Type} (server : Calls S) (limits : responder.Limits) (udp : Nat) (loads : Loads) (room : Nat) (message : Dns.Bytes)
    (reply : Option Dns.Bytes) : Prop :=
  ∃ s query, Given server limits udp loads s ∧ RustSlice query ∧ wireOf query.val = message ∧ SaysTo server loads udp s room .Never query reply

/-- The octets of `messages` in a stream, each behind its length. -/
def framed (messages : List Dns.Bytes) : Dns.Bytes := (messages.map Dns.tcpFrame).flatten

/-- `asked` is what the client wrote. What the server's program wrote are the replies to the first messages of it, and the `taken` octets that it
took are of these messages. -/
def AnswersConnection (Says : Dns.Bytes → Option Dns.Bytes → Prop) (asked wrote : List U8) (taken : Nat) : Prop :=
  ∃ messages replies, List.Forall₂ Says messages replies ∧ framed messages <+: wireOf asked ∧ wireOf wrote = framed (replies.filterMap id) ∧
    taken ≤ (framed messages).length

/-- From the call `from_` to the call `to_` the connection `conn` of `host` is on `socket`, and on no other. -/
def OnOneSocket (host : Host) (conn : Conn) (socket : TcpHandle) (from_ to_ : Nat) : Prop :=
  ∀ i h, from_ ≤ i → i < to_ → (host.Holds conn h i ↔ h = socket)

/-- Whatever a program loaded into its DNS server, and whatever other calls it makes: a program with these rules answers the messages of each
connection. -/
def ConnectionsAnswered {S : Type} (server : Calls S) (program : Service → Program S) : Prop :=
  ∃ o, ∀ (run : Run) (ran : ∀ e, Ran (fun _ _ _ => RunStepOf) (callsOf run e)),
    (∀ e, ∃ host, OnRecord o run e (ran e) host) ∧
      ∀ host : Side → Host, (∀ e, OnRecord o run e (ran e) (host e)) →
        ∀ conn : Side → Conn, (∀ e, (host e).Has run.length (conn e)) →
          Joined run.length (fun e => (conn e).inc.agreed) (fun e => (host e).log (conn e)) →
            ReadsWhatWasWritten run host conn ∧
              ∀ (e : Side) (service : Service) {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S} {doing : Doing S}
                {socket : TcpHandle} {from_ to_ : Nat}, Given server limits udp loads s → service.tcp socket → from_ ≤ to_ → to_ ≤ run.length →
                Follows (program service) ⟨s, .free, []⟩ (callsOf ((run.take to_).drop from_) e) doing →
                OnOneSocket (host e) (conn e) socket from_ to_ →
                written run e (host e) (conn e) from_ = [] → taken run e (host e) (conn e) from_ = [] →
                AnswersConnection (SaysToMessage server limits udp loads service.tcpRoom)
                  (written run e.other (host e.other) (conn e.other) to_) (written run e (host e) (conn e) to_)
                  (taken run e (host e) (conn e) to_).length

end DnsSockets
