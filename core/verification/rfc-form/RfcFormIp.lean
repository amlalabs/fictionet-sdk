import RfcRefines
import Ip.Facts.Transport
import Ip.Facts.HostPaths

/-! # `rfc/ip` read as core's `Rfc`

`FictionetSpec.Ip.Host.form` reads the host rules of `rfc/ip` as they are,
over the host's path state (`HostPaths`, from `HostPaths.Initial`), as a
relation per event (`Rfc.ofSteps`):

* a whole datagram from the link goes up by `Recv4` or `Recv6` (RFC 791 3.3,
  RFC 1122 3.4, RFC 8200 4), leaving the paths as they are;
* a transport's SEND of an IPv4 datagram is sent or refused by `Ipv4Send`
  (RFC 1122 3.3.3, RFC 1191 3);
* ADVISE_DELIVPROB is taken by `AdviceReceived` and a link failure by
  `LinkFailureReceived` (RFC 1122 3.3.1.4);
* the host's own path changes are `PmtuRaised` and `PathForgotten` (RFC 1191
  3, 6.3), timed.

Below is what the link hands IP (`StackBoundary.IpInput`), above a
transport's SEND or advice, up a datagram for a transport with its protocol
(`Received`), down a datagram on the wire to its first hop. Fragments are
whole datagrams only after `IpReassemble4`; the ICMP messages that change
the paths arrive as datagrams and are read by `IpReceiveIcmp`. Neither is
read here; each is a relation per event of the same kind. -/

open Machines

namespace FictionetSpec.Ip.Host

/-- What happens at IP's sides. -/
inductive Ev where
  | recv4 (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
  | recv6 (p : List UInt8) (linkGroup : Bool) (out : Upward)
  | send4 (now clockMs : Nat) (req : Send) (r : Ipv4SendResult)
  | advice (sense : Advice) (k : PathKey)
  | linkFailure (f : StackBoundary.LinkFailure)
  | raise (now : Nat) (k : PathKey) (pmtu : Nat)
  | forget (now : Nat) (k : PathKey)

/-- One event, over the paths, by the rules of `rfc/ip`. -/
def Step (cfg : HostConfig) (st : HostPaths) : Ev → HostPaths → Prop
  | .recv4 p link out, st' => Recv4 cfg p link out ∧ st' = st
  | .recv6 p group out, st' => Recv6 cfg p group out ∧ st' = st
  | .send4 now clockMs req r, st' => r ≠ .localError ∧ Ipv4Send cfg st now clockMs req r st'
  | .advice sense k, st' => AdviceReceived cfg st sense k st'
  | .linkFailure f, st' => LinkFailureReceived st f st'
  | .raise now k pmtu, st' => PmtuRaised cfg st now k pmtu st'
  | .forget now k, st' => PathForgotten cfg st now k st'

/-- What a transport asks of IP. -/
inductive FromTransport where
  | send (req : Send)
  | advice (sense : Advice) (k : PathKey)

/-- The host rules of `rfc/ip` as core reads an RFC spec. -/
def form (cfg : HostConfig) :
    Rfc Ev (StackBoundary.IpInput (List UInt8)) (Nat × Received) FromTransport
      (List UInt8 × Ipv4Datagram) :=
  Rfc.ofSteps HostPaths.Initial (Step cfg) (fun _ => True)
    (fun
      | .recv4 p link _ => [.ipv4 p link]
      | .recv6 p group _ => [.ipv6 p group]
      | .linkFailure f => [.failure f]
      | _ => [])
    (fun
      | .send4 _ _ req _ => [.send req]
      | .advice sense k => [.advice sense k]
      | _ => [])
    (fun
      | .recv4 _ _ (.transport protocol d) | .recv6 _ _ (.transport protocol d) => [(protocol, d)]
      | _ => [])
    (fun
      | .send4 _ _ _ (.sent hop wire) => wire.map (hop, ·)
      | _ => [])
    (fun
      | .send4 now .. | .raise now .. | .forget now .. => some now
      | _ => none)

end FictionetSpec.Ip.Host
