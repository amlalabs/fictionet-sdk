import DnsEngine.Top.Loaded.Stream
import DnsSockets.Program
import StackProofs.Acceptance.WholeStack

/-! # Over UDP each client gets the reply to its own query

A program reads datagrams from its DNS sockets and sends replies on them. `AnswersDatagrams` says, of all its calls up to now:

* what it sent are the replies of the DNS server to the queries that it read, in their order: none is missing, none is there twice, and no
  octet is another;
* each reply goes out on the socket that its query came on, to the address and port that the query came from ("Replies to all queries must be
  directed to the port from which they were sent", RFC 2181, section 4.2), and from the address that the query was sent to (section 4.1). That
  is what `UdpTo` holds;
* each reply that the stack accepted is a datagram of its own on UDP's record. That record is the one of the whole-stack statement
  (`Replay`), and says how each of its datagrams ended (`DatagramsRead`): it left, or it was refused and the socket hears of it, or it waits.

A query has no reply in two cases alone (`SaysToDatagram`): it is no query, or the server told the program that its buffer is too short.
What a reply says is said of `answer` in `DnsEngine/Top/Loaded`: that it comes from what was loaded, for example.

The reply to the last query may be missing while that query is the last thing that the program read or did: its next call is the one that
sends the reply. No other reply may ever be missing.

The reply is one that the server gives with what was loaded before the first call. No query changes the loads, and the cache that a query may
change is not a part of them. UDP's record names the destination and the data of a datagram. That the reply is on the socket of its query is
said of the program's call.

Not said, and so open: that a datagram arrives, for UDP does not say it either; that the program reads its sockets; how long a call takes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsLoaded
open StackAccept (ProgramCall Step StepOf Records)
open StackGlue.Poll (PublicProfile PublicNetStart ProgramTrace)
open fictionet_stack.sockets (UdpHandle)
open fictionet_stack.sockets.udp (UdpTo)

set_option autoImplicit false

namespace DnsSockets

/-- A datagram on a socket: its data, and where it came from or goes to. -/
structure OnSocket where
  socket : UdpHandle
  data : List U8
  peer : UdpTo

open Classical in
/-- The query that a call read from a DNS socket. -/
noncomputable def queryOf (service : Service) : ProgramCall → Option OnSocket
  | .udpTaken socket _ (.Ok (data, from_)) => if service.udp socket then some ⟨socket, data, from_⟩ else none
  | _ => none

open Classical in
/-- What a call sent on a DNS socket, whether the stack accepted it or not. The program hears which. -/
noncomputable def sentBy (service : Service) : ProgramCall → Option OnSocket
  | .udpSend socket data to_ _ => if service.udp socket then some ⟨socket, data, to_⟩ else none
  | _ => none

open Classical in
/-- What a call sent on a DNS socket and the stack accepted. -/
noncomputable def acceptedBy (service : Service) : ProgramCall → Option OnSocket
  | .udpSend socket data to_ (.Ok ()) => if service.udp socket then some ⟨socket, data, to_⟩ else none
  | _ => none

/-- What the server says to the datagram `query`, with a buffer of `room` octets: a reply, or nothing. -/
inductive SaysToDatagram {S : Type} (server : Calls S) (limits : responder.Limits) (udp : Nat) (loads : Loads) (room : Nat) (query : List U8) :
    Option (List U8) → Prop
  | reply {s s' : S} {asked out out' : Slice U8} {length : Usize} (loaded : Given server limits udp loads s) (is : asked.val = query)
      (isRoom : out.length = room) (ran : server.answer s .Udp asked out .Never = ok (.Reply length, s', out')) :
      SaysToDatagram server limits udp loads room query (some (out'.val.take length.val))
  | noQuery (silent : ¬ IsQuery (wireOf query)) : SaysToDatagram server limits udp loads room query none
  /-- The program was told how long the reply is. -/
  | noRoom {s s' : S} {asked out out' : Slice U8} {length : Usize} (loaded : Given server limits udp loads s) (is : asked.val = query)
      (isRoom : out.length = room) (short : room < length.val)
      (ran : server.answer s .Udp asked out .Never = ok (.NoRoom length, s', out')) : SaysToDatagram server limits udp loads room query none

/-- The calls `calls` of a program answer the datagrams that it read, and UDP's record `r` has the replies that the stack accepted. -/
structure AnswersDatagrams {S : Type} (server : Calls S) (service : Service) (limits : responder.Limits) (udp : Nat) (loads : Loads)
    (calls : List ProgramCall) (r : Records) : Prop where
  replies : ∃ said, List.Forall₂ (fun query reply => SaysToDatagram server limits udp loads service.udpRoom query.data reply)
      (calls.filterMap (queryOf service)) said ∧
    let owed := ((calls.filterMap (queryOf service)).zip said).filterMap fun x => x.2.map fun reply => { x.1 with data := reply }
    calls.filterMap (sentBy service) = owed ∨
      calls.filterMap (sentBy service) = owed.dropLast ∧ (∃ call ∈ calls.getLast?, (queryOf service call).isSome) ∧
        ∃ reply ∈ said.getLast?, reply.isSome
  accepted : ∃ datagrams, datagrams.Sublist (StackAccept.acceptedIn r.udpLog) ∧
    List.Forall₂ (fun sent datagram => datagram.to_ = sent.peer ∧ datagram.data = sent.data) (calls.filterMap (acceptedBy service)) datagrams

/-- Whatever network a program made, whatever it loaded into its DNS server, and whatever other calls it makes: a program with these rules
answers each datagram that it reads. -/
def DatagramsAnswered {S : Type} (server : Calls S) (program : Service → Program S) : Prop :=
  ∃ o, ∀ (p : PublicProfile) {initial : p.State} (start : PublicNetStart p initial) {last : p.Iface} {final : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets last final),
    ∃ settings steps g r, StackAccept.MadeAsAsked o start settings ∧ StackAccept.ProgramSteps (fun _ _ _ => StepOf) calls steps ∧
      StackAccept.Replay o settings steps g r ∧
      ∀ (service : Service) {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S} {doing : Doing S},
        Given server limits udp loads s → Follows (program service) ⟨s, .free, []⟩ steps doing →
        AnswersDatagrams server service limits udp loads (steps.map (·.call)) r

end DnsSockets
