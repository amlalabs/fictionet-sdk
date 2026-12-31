import DnsEngine.Top.Loaded.Given
import StackProofs.Acceptance.ProgramCall

/-! # A program that answers DNS queries on the sockets of a network

The DNS server has no sockets: it takes octets and gives octets. The program brings the two together, and this file has what that program does,
as the documentation of the server shows it:

* over UDP, as in `examples/lookup.rs`: `recv_from_with`, `answer`, and `send_to` with the address that came with the query;
* over TCP, as in the documentation of `stream::serve`: `peek_slice`, `status`, `serve` with as much room as the send buffer has left, `send`
  if there is anything to send, and `consume`.

`Documented` has this call by call. It reads only what the calls answer. The statements are about any program with such rules (`Program`), so
that a wrong one can be shown to break them.

The program may do other things in between, on other sockets too. But it finishes an answer before anything else, and leaves its DNS sockets to
these rules (`Elsewhere`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsLoaded
open StackAccept (ProgramCall Step)
open fictionet_stack.sockets (TcpHandle UdpHandle)
open fictionet_stack.sockets.udp (UdpTo)

set_option autoImplicit false

namespace DnsSockets

/-- What the program does next on its DNS sockets. -/
inductive Next where
  /-- It looks for a query, or does something else. -/
  | free
  /-- It sends the reply `octets` on `socket`. -/
  | reply (socket : UdpHandle) (octets : List U8) (to_ : UdpTo)
  /-- It was shown `queries` on `socket`, and asks how much room there is for replies. -/
  | room (socket : TcpHandle) (queries : List U8)
  /-- It writes `replies` on `socket`, and then takes the `count` octets of their queries. -/
  | write (socket : TcpHandle) (replies : List U8) (count : Usize)
  | take (socket : TcpHandle) (count : Usize)

/-- Where the program is. -/
structure Doing (S : Type) where
  /-- The DNS server, with the zones it has by now. -/
  server : S
  next : Next := .free
  /-- The connections it gave up, because the stack refused to take the octets that it had answered. See `notTaken`. -/
  gaveUp : List TcpHandle := []

/-- The rules of a program: from where it is, it may make this call, and is there after the answer. -/
abbrev Program (S : Type) := Doing S → ProgramCall → Doing S → Prop

/-- What the program has for its DNS service: its UDP and its TCP sockets, and the lengths of its two buffers, for one reply over UDP and for one
over TCP. -/
structure Service where
  udp : UdpHandle → Prop
  tcp : TcpHandle → Prop
  udpRoom : Nat
  tcpRoom : Nat

/-- The call reads and writes no octets on a DNS socket. -/
def Elsewhere (service : Service) : ProgramCall → Prop
  | .udpSend socket .. | .udpRoom socket .. | .udpWritten socket _ | .udpTaken socket .. => ¬ service.udp socket
  | .tcpSend socket .. | .tcpRoom socket _ | .tcpWritten socket .. | .tcpTaken socket .. | .tcpConsume socket .. => ¬ service.tcp socket
  | _ => True

/-- The program that the documentation shows. -/
inductive Documented {S : Type} (server : Calls S) (service : Service) : Program S
  /-- It answers the query where it reads it. -/
  | query {s s' : S} {gaveUp : List TcpHandle} {socket : UdpHandle} {most : Nat} {query out out' : Slice U8} {from_ : UdpTo} {length : Usize}
      (mine : service.udp socket) (isQuery : RustSlice query) (isOut : RustSlice out) (long : out.length = service.udpRoom)
      (ran : server.answer s .Udp query out .Never = ok (.Reply length, s', out')) :
      Documented server service ⟨s, .free, gaveUp⟩ (.udpTaken socket most (.Ok (query.val, from_)))
        ⟨s', .reply socket (out'.val.take length.val) from_, gaveUp⟩
  /-- The server has no reply, or tells the program that `out` is too short for it. -/
  | noReply {s s' : S} {gaveUp : List TcpHandle} {socket : UdpHandle} {most : Nat} {query out out' : Slice U8} {from_ : UdpTo}
      {outcome : responder.Outcome} (mine : service.udp socket) (isQuery : RustSlice query) (isOut : RustSlice out)
      (long : out.length = service.udpRoom) (ran : server.answer s .Udp query out .Never = ok (outcome, s', out'))
      (none_ : ∀ length, outcome ≠ .Reply length) :
      Documented server service ⟨s, .free, gaveUp⟩ (.udpTaken socket most (.Ok (query.val, from_))) ⟨s', .free, gaveUp⟩
  | noQuery {s : S} {gaveUp : List TcpHandle} {socket : UdpHandle} {most : Nat} {why : fictionet_stack.sockets.udp.UdpRecvError}
      (mine : service.udp socket) : Documented server service ⟨s, .free, gaveUp⟩ (.udpTaken socket most (.Err why)) ⟨s, .free, gaveUp⟩
  /-- The answer says whether the stack takes the reply. -/
  | reply {s : S} {gaveUp : List TcpHandle} {socket : UdpHandle} {octets : List U8} {to_ : UdpTo}
      {answer : core.result.Result Unit fictionet_stack.sockets.udp.UdpSendError} :
      Documented server service ⟨s, .reply socket octets to_, gaveUp⟩ (.udpSend socket octets to_ answer) ⟨s, .free, gaveUp⟩
  | queries {s : S} {gaveUp : List TcpHandle} {socket : TcpHandle} {most : Nat} {octets : List U8} (mine : service.tcp socket)
      (served : socket ∉ gaveUp) :
      Documented server service ⟨s, .free, gaveUp⟩ (.tcpShown socket most (.Ok octets)) ⟨s, .room socket octets, gaveUp⟩
  /-- `serve` answers as many of the queries as there is room for. -/
  | serve {s s' : S} {gaveUp : List TcpHandle} {socket : TcpHandle} {status : fictionet_stack.sockets.tcp.TcpStatus}
      {stream out buffer out' buffer' : Slice U8} {served : responder.stream.Served} (isStream : RustSlice stream) (isOut : RustSlice out)
      (isBuffer : RustSlice buffer) (room : out.length = status.send_capacity.val - status.send_queue.val)
      (long : buffer.length = service.tcpRoom) (ran : server.serve s stream out buffer .Never = ok (served, s', out', buffer')) :
      Documented server service ⟨s, .room socket stream.val, gaveUp⟩ (.reads (.tcpStatus socket (.Ok status)))
        ⟨s', if served.written.val = 0 then .take socket served.consumed else .write socket (out'.val.take served.written.val) served.consumed, gaveUp⟩
  | noStatus {s : S} {gaveUp : List TcpHandle} {socket : TcpHandle} {queries : List U8} {why : fictionet_stack.sockets.InvalidHandle} :
      Documented server service ⟨s, .room socket queries, gaveUp⟩ (.reads (.tcpStatus socket (.Err why))) ⟨s, .free, gaveUp⟩
  /-- It does not look at `sent`: `replies` is no longer than the room, so the send takes them all (`StackAccept.SendsWhatFits`). -/
  | write {s : S} {gaveUp : List TcpHandle} {socket : TcpHandle} {replies : List U8} {count sent : Usize} :
      Documented server service ⟨s, .write socket replies count, gaveUp⟩ (.tcpSend socket replies (.Ok sent)) ⟨s, .take socket count, gaveUp⟩
  /-- The queries stay in the receive buffer. -/
  | notWritten {s : S} {gaveUp : List TcpHandle} {socket : TcpHandle} {replies : List U8} {count : Usize}
      {why : fictionet_stack.sockets.tcp.SendError} :
      Documented server service ⟨s, .write socket replies count, gaveUp⟩ (.tcpSend socket replies (.Err why)) ⟨s, .free, gaveUp⟩
  | take {s : S} {gaveUp : List TcpHandle} {socket : TcpHandle} {count : Usize} :
      Documented server service ⟨s, .take socket count, gaveUp⟩ (.tcpConsume socket count (.Ok ())) ⟨s, .free, gaveUp⟩
  /-- To go on would be to answer the same queries again. `consume` refuses a socket that has no connection, and a count that is more than what
  waits or more than both what `peek_slice` showed and the first part of the ring. This count is no more than `peek_slice` showed, and only
  `status` and `send` came after it, which take nothing from the receive buffer. So the refusal does not come. No statement on the stack says so,
  and so the rules have it. -/
  | notTaken {s : S} {gaveUp : List TcpHandle} {socket : TcpHandle} {count : Usize} {why : fictionet_stack.sockets.tcp.RecvError} :
      Documented server service ⟨s, .take socket count, gaveUp⟩ (.tcpConsume socket count (.Err why)) ⟨s, .free, socket :: gaveUp⟩
  | elsewhere {s : S} {gaveUp : List TcpHandle} {call : ProgramCall} (other : Elsewhere service call) :
      Documented server service ⟨s, .free, gaveUp⟩ call ⟨s, .free, gaveUp⟩

/-- The calls of `steps` are those of a program with these rules, one after the other, from `start` on. After them it is where the last says. -/
inductive Follows {S : Type} (program : Program S) (start : Doing S) : List Step → Doing S → Prop
  | nil : Follows program start [] start
  | next {steps : List Step} {doing doing' : Doing S} {step : Step} (before : Follows program start steps doing)
      (may : program doing step.call doing') : Follows program start (steps ++ [step]) doing'

end DnsSockets
