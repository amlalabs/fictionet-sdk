import StackProofs.Acceptance.Refused

/-! # How long a datagram of UDP is

UDP itself bounds a datagram only by what its Length field can say. What a destination takes is known to IP: the MTU of the
link, the estimate of a path, or for the host itself what it receives. So the size is judged here, on the SENDs that IP has from
UDP.

* A datagram goes in one packet, and its destination takes that packet (`InOnePiece`). A host without local fragmentation "does
not send a datagram exceeding MMS_S in size" (RFC 1122 3.3.3). On a host with it, that still binds a socket under `Do`: "when an
attempt is made to SEND a datagram with the DF bit set, and the datagram is larger than the PMTU estimate, the SEND function
should fail and return a suitable error indication" (RFC 1191 6.2). Linux divides the sockets in the same way (v6.12,
`__ip_append_data` in net/ipv4/ip_output.c, by `ip_sk_ignore_df`).
* When IP refuses a datagram as too long, its socket is told so, with the length that would have gone (`EachTold`). That a datagram
  isn't just left where it is, is `NothingLeft.datagrams`.

A datagram is judged when it has its turn, not when the program sent it. The estimate of its path may have fallen since the call
returned; then it is refused like one sent later, and the socket is told the new length. -/

open Aeneas Aeneas.Std fictionet_core
open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept

variable (s : Settings) (r : Records)

/-- A SEND of UDP in the event, with the packets that it handed on: to the link, or inside the host. -/
def udpFrames (e : IpNativeRoutedEv) : Option (Send × List StackBoundary.Frame) :=
  match wholeEvent e with
  | some (.send4 _ _ req _ frames _) | some (.send6 _ req frames _) => if req.protocol = 17 then some (req, frames) else none
  | _ => none

/-- A SEND of UDP that IP refused in the event as too long, itself or for the link. -/
def udpTooLong (e : IpNativeRoutedEv) : Option SendRequest :=
  match wholeEvent e with
  | some (.send4Refused _ _ req .tooLarge) | some (.send4Unsent _ _ req .tooLarge ..) | some (.send6Refused req .tooLarge)
  | some (.send6Unsent _ req .tooLarge ..) => if req.protocol = 17 then some req else none
  | _ => none

/-- The octets of the longest packet that goes whole on `path` from the host in `st`: inside the host, if the event `e` is
there, and else on the link. -/
def takes (st : IpEvolvedState) (e : IpNativeRoutedEv) (path : PathKey) : Nat :=
  if insideOnly e then hostTakes s.ip st path.ipv6 else pathTakes s.ip st path

/-- IP's state before the event `i` of its log. -/
def IpBefore (i : Nat) (P : IpEvolvedState → Prop) : Prop := IpNow s { r with ipLog := r.ipLog.take i } P

/-- A datagram of UDP goes in one packet, which its destination takes, unless the host fragments and the socket lets it. -/
def InOnePiece : Prop :=
  ∀ (i : Nat) (e : IpNativeRoutedEv) (req : Send) (frames : List StackBoundary.Frame), r.ipLog[i]? = some e →
    udpFrames e = some (req, frames) → (s.udpFacts.localFragmentation = false ∨ req.dfMode = .Do) →
    frames.length ≤ 1 ∧ IpBefore s r i fun st => ∀ f ∈ frames, f.bytes.length ≤ takes s st e (sendKey req)

/-- The SENDs of UDP that IP refused as too long, each with its number in IP's log. -/
def tooLong (log : List IpNativeRoutedEv) : List (Nat × IpNativeRoutedEv × SendRequest) :=
  log.zipIdx.filterMap fun (e, i) => (udpTooLong e).map (i, e, ·)

/-- The datagrams whose sockets were told `TooLarge`, each by its number, with the length that was named. -/
def toldTooLarge (ended : List (Nat × Outcome)) : List (Nat × U32) :=
  ended.filterMap fun
    | (n, .reported (.TooLarge most)) => some (n, most)
    | _ => none

/-- The datagram `told.1` is the one that IP refused in `refused`, and `told.2` is what would have gone there then beside its IP
options: the octets of UDP, its header included. -/
def ToldOf (refused : Nat × IpNativeRoutedEv × SendRequest) (told : Nat × U32) : Prop :=
  let (i, e, req) := refused
  (∃ d request, (acceptedIn r.udpLog)[told.1]? = some d ∧ AsksIp d request ∧ req = RfcFormIpReading.ipRequestOf request) ∧
    IpBefore s r i fun st => told.2.val = takes s st e (sendKey (req.send [])) - (if req.ipv6 then 40 else 20) - req.optionLength

/-- Of each datagram that IP refused as too long its socket was told, in order, and of no other. -/
def EachTold : Prop := List.Forall₂ (ToldOf s r) (tooLong r.ipLog) (toldTooLarge r.ended)

end StackAccept
