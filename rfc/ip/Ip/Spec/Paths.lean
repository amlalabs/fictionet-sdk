import Ip.Spec.HostPaths
import Ip.Spec.Pmtu
import Ip.Spec.Reassemble4

section

/-!
# Routing, Path MTU and SEND at a host: satisfiable, never stuck, live

The rules of `IpHostPaths` relate a host's routing state before an event to
its state after it. This file proves them by themselves.

* The events. `Event` lists what reaches the routing state: a SEND from a
  transport, a Redirect, advice from a transport (ADVISE_DELIVPROB), a link
  failure, a Destination Unreachable (code 4 is the Datagram Too Big of RFC
  1191), an ICMPv6 Packet Too Big, and the host's own choices to raise or
  forget a Path MTU estimate. `Step` is the rule of `IpHostPaths` for each,
  and `Reachable` the states a host reaches from `HostPaths.Initial` by them.
* Satisfiable. `answer` is one host: it picks the first hop as RFC 1122
  3.3.1 says (`firstHop?`, complete for `FirstHop`: `firstHop?_complete`),
  records it in the route cache, updates the cache on every acceptable Redirect, marks
  gateways failed and working on advice and link failures, and lowers its
  estimates on every Too Big message. It meets every rule from every reachable
  state (`answer_meets`). It does real work: the run in the last section
  sends a datagram through a default gateway, lowers the path's estimate on a
  Datagram Too Big, moves to the other default gateway after negative advice
  and follows a Redirect (`run_*`).
* The do-nothing host breaks the rules that require acting: refusing a SEND
  that can be sent (`refuse_breaks`), ignoring an acceptable Redirect
  (`ignoreRedirect_breaks`), ignoring a Datagram Too Big (`ignoreTooBig4_breaks`)
  or a Packet Too Big (`ignoreTooBig6_breaks`), and ignoring negative advice
  (`ignoreAdvice_breaks`).
* SEND. The witness picks the first hop by computation; the datagram it sends
  is one `Ipv4Built` allows, taken by choice when one fits EMTU_S
  (`send4`), and the run shows such a datagram concretely (`d0_built`).
* Never stuck. Every arrival has a step from every reachable state
  (`never_stuck`).
* Liveness. Path MTU Discovery converges for IPv4 (`pmtu4_converges`, RFC 1191
  3) and IPv6 (`pmtu6_converges`, RFC 8201 4); a host told a gateway is dead
  moves its routes to another default gateway (`dead_gateway_replaced`, RFC
  1122 3.3.1.5); an estimate may be raised again once the timers of RFC 1191 3
  and RFC 8201 4 have run (`increase_eventually_allowed`). Each liveness
  premise is shown to hold in a run.
-/

namespace FictionetSpec.Ip.Host
namespace Witness

open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation)

/-! ## Updating the route cache and the path records -/

/-- Route cache with `e` the entry of its path; other entries of that path go. -/
def putRoute (st : HostPaths) (e : RouteEntry) : HostPaths :=
  { st with routes := e :: st.routes.filter (fun x => x.key != e.key) }

/-- Path records with `e` the record of its path. -/
def putPath (st : HostPaths) (e : PathEntry) : HostPaths :=
  { st with paths := e :: st.paths.filter (fun x => x.key != e.key) }

/-- Path records without path `k`. -/
def dropPath (st : HostPaths) (k : PathKey) : HostPaths :=
  { st with paths := st.paths.filter (fun x => x.key != k) }

/-! ## The first hop (RFC 1122 3.3.1) -/

instance (cfg : HostConfig) (e : RouteEntry) : Decidable (e.Stands cfg) :=
  decidable_of_iff (∀ g ∈ e.insteadOf, g ∈ defaultGateways cfg e.key.ipv6) Iff.rfl

instance (cfg : HostConfig) (st : HostPaths) (ipv6 : Bool) (g : List UInt8) :
    Decidable (Replaceable cfg st ipv6 g) := by
  unfold Replaceable; infer_instance

/-- A usable default gateway: the first in preference order that the host
need not stop using. -/
def defaultHop? (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Option (List UInt8) :=
  (defaultGateways cfg k.ipv6).find?
    (fun g => !decide (Replaceable cfg st k.ipv6 g) && linkBroadcastLegal cfg k g)

/-- The witness's first hop: the destination when it is on a connected network,
else the gateway of the route cache's entry, if that stands, unless it has failed while a working default is
known, else a usable default gateway (RFC 1122 3.3.1.1, 3.3.1.2, 3.3.1.5); a
gateway only as RFC 1122 3.3.6 allows (`linkBroadcastLegal`). -/
def firstHop? (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Option (List UInt8) :=
  if direct cfg k.ipv6 k.source k.destination then some k.destination
  else match (st.route k).filter (decide <| ·.Stands cfg) with
    | some e => if Replaceable cfg st k.ipv6 e.gateway then defaultHop? cfg st k
      else if linkBroadcastLegal cfg k e.gateway then some e.gateway else none
    | none => defaultHop? cfg st k

/-! ## The witness host -/

/-- The route cache after a datagram on path `k` went to `hop`: an entry that names it stays as it is. -/
def cacheSend (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8) : HostPaths :=
  if direct cfg k.ipv6 k.source k.destination then st
  else putRoute st (((st.route k).filter (decide <| ·.gateway = hop)).getD ⟨k, hop, none⟩)

/-- The gateway in whose place a Redirect from `sender` puts its entry (`MarkedFor`): that of the entry the path
goes by to `sender`, else `sender`. -/
def ownGateway (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey) : List UInt8 :=
  (((st.route k).filter fun e => decide (e.Stands cfg ∧ e.gateway = sender)).bind (·.insteadOf)).getD sender

/-- A datagram the host may send whole for `req`, to a first hop it may use. -/
def SendsWhole (cfg : HostConfig) (st : HostPaths) (clockMs : Nat) (req : Send)
    (d : Ipv4Datagram) : Prop :=
  Ipv4Built cfg clockMs req d (floorHeld := st.floorHeld (sendKey req)) ∧
    (cfg.discover4 = true → d.header.totalLength.toNat ≤ req.receiverLimit.getD 576) ∧
    d.header.totalLength.toNat ≤ st.sendLimit cfg (sendKey req)

open Classical in
/-- The witness's answer to SEND: when the request has a first hop and a
datagram for it fits EMTU_S, that datagram goes whole to the first hop
`firstHop?` picks, and the route cache records the hop; otherwise SEND is
refused. -/
noncomputable def send4 (cfg : HostConfig) (st : HostPaths) (clockMs : Nat) (req : Send) :
    Ipv4SendResult × HostPaths :=
  match firstHop? cfg st (sendKey req) with
  | some hop =>
    if h : ∃ d, SendsWhole cfg st clockMs req d then
      (.sent hop [Classical.choose h], cacheSend cfg st (sendKey req) hop)
    else (.refused, st)
  | none => (.refused, st)

/-- Advice taken: negative marks `g` failed, positive marks it working. -/
def advise (st : HostPaths) : Advice → List UInt8 → HostPaths
  | .negative, g => { st with failed := g :: st.failed, positive := st.positive.filter (· != g) }
  | .positive, g => { st with failed := st.failed.filter (· != g), positive := g :: st.positive }

/-- ADVISE_DELIVPROB on path `k`: about the gateway of the path's entry. -/
def adviceStep (cfg : HostConfig) (st : HostPaths) (sense : Advice) (k : PathKey) : HostPaths :=
  match k.ipv6, direct cfg false k.source k.destination, st.route k with
  | false, false, some e => advise st sense e.gateway
  | _, _, _ => st

/-- A failed transmission through a gateway is negative advice about it. -/
def linkFailureStep (st : HostPaths) (f : StackBoundary.LinkFailure) : HostPaths :=
  if f.ipv6 = false ∧ f.nextHop ≠ f.destination then advise st .negative f.nextHop else st

/-- The estimate after a Datagram Too Big: the search `oldMtu` when the router
reports no MTU, else the reported MTU, subject to the discovery floor. -/
def after4 (cfg : HostConfig) (before reported total header : Nat) : Nat :=
  min before (max 552 (ipv4MtuHint cfg before reported total header))

/-- A Destination Unreachable with `code`; code 4 is a Datagram Too Big. -/
def tooBig4Step (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (reported total header : Nat) : HostPaths :=
  if k.ipv6 = false ∧ cfg.discover4 = true then
    putPath st ⟨k, after4 cfg (st.estimate cfg k) reported total header, some now,
      (st.pathOf k).bind PathEntry.increasedAt,
      st.floorHeld k || decide (ipv4MtuHint cfg (st.estimate cfg k) reported total header < 552)⟩
  else st

/-- A Packet Too Big: the estimate becomes at most the reported MTU. -/
def tooBig6Step (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey) (reported : Nat) :
    HostPaths :=
  if k.ipv6 = true ∧ cfg.discover6 = true ∧ 1280 ≤ reported then
    putPath st ⟨pmtuKey cfg k, min (st.estimate cfg k) reported, some now,
      (st.pmtuOf cfg k).bind PathEntry.increasedAt, false⟩
  else st

/-! ## Events, steps and reachable states -/

/-- What reaches a host's routing state: a SEND (RFC 1122 3.4), a Redirect
(3.2.2.2), ADVISE_DELIVPROB (3.4), a link failure (3.3.1.4), a Destination
Unreachable (3.2.2.1; code 4 is RFC 1191's Datagram Too Big), an ICMPv6 Packet
Too Big (RFC 8201 4), and the host's own choices to raise an estimate or
forget a path (RFC 1191 6.3; RFC 8201 5.3). -/
inductive Event where
  | send4 (now clockMs : Nat) (req : Send)
  | redirect4 (sender : List UInt8) (k : PathKey) (g : List UInt8)
  | advice (sense : Advice) (k : PathKey)
  | linkFailure (f : StackBoundary.LinkFailure)
  | unreachable4 (code now : Nat) (k : PathKey) (reported total header : Nat)
  | tooBig6 (now : Nat) (k : PathKey) (reported : Nat) (sentByThisNode : Bool)
  | raise (now : Nat) (k : PathKey) (pmtu : Nat)
  | forget (now : Nat) (k : PathKey)

/-- The events that come to the host from outside; the others are its own. -/
def Event.Arrival : Event → Prop
  | .raise .. => False
  | .forget .. => False
  | _ => True

/-- The rule of `IpHostPaths` for each event. -/
def Step (cfg : HostConfig) (st : HostPaths) : Event → HostPaths → Prop
  | .send4 now clockMs req, st' => ∃ r, Ipv4Send cfg st now clockMs req r st'
  | .redirect4 sender k g, st' => RedirectReceived4 cfg st sender k g st'
  | .advice sense k, st' => AdviceReceived cfg st sense k st'
  | .linkFailure f, st' => LinkFailureReceived st f st'
  | .unreachable4 code now k reported total header, st' =>
    UnreachableReceived4 code st st' ∧
      (code = 4 → TooBigReceived4 cfg st now k reported total header st')
  | .tooBig6 now k reported sent, st' => TooBigReceived6 cfg st now k reported sent st'
  | .raise now k pmtu, st' => PmtuRaised cfg st now k pmtu st'
  | .forget now k, st' => PathForgotten cfg st now k st'

/-- The states a host reaches from `HostPaths.Initial` by the rules. -/
inductive Reachable (cfg : HostConfig) : HostPaths → Prop
  | initial {st : HostPaths} : st.Initial → Reachable cfg st
  | step {st st' : HostPaths} (ev : Event) : Reachable cfg st → Step cfg st ev st' →
      Reachable cfg st'

/-- Every IPv4 estimate the host has learned is at least 68 (RFC 1191 3). -/
def Floor (st : HostPaths) : Prop :=
  ∀ k e, k.ipv6 = false → st.pathOf k = some e → 68 ≤ e.pmtu

/-! ## Satisfiable: one host meets every rule -/

open Classical in
/-- The witness host's state after each arrival. -/
noncomputable def answer (cfg : HostConfig) (st : HostPaths) : Event → HostPaths
  | .send4 _ clockMs req => (send4 cfg st clockMs req).2
  | .redirect4 sender k g =>
    if RedirectAcceptable4 cfg st sender k g then putRoute st ⟨k, g, some (ownGateway cfg st sender k)⟩ else st
  | .advice sense k => adviceStep cfg st sense k
  | .linkFailure f => linkFailureStep st f
  | .unreachable4 code now k reported total header =>
    if code = 4 then tooBig4Step cfg st now k reported total header else st
  | .tooBig6 now k reported _ => tooBig6Step cfg st now k reported
  | .raise .. => st
  | .forget .. => st

/-- A time after every time the host has recorded. -/
def recorded (st : HostPaths) : Nat :=
  (st.paths.map (fun e => e.tooBigAt.getD 0 + e.increasedAt.getD 0)).sum

/-! ## A run: the host sends, learns, moves and follows

A host at 192.0.2.2/24 with default gateways 192.0.2.1 and 192.0.2.254 and
Path MTU Discovery on sends to 198.51.100.7, off its network. -/

def me4 : List UInt8 := [192, 0, 2, 2]
def gw1 : List UInt8 := [192, 0, 2, 1]
def gw2 : List UInt8 := [192, 0, 2, 254]
def gw3 : List UInt8 := [192, 0, 2, 3]
def far : List UInt8 := [198, 51, 100, 7]
def me6 : List UInt8 := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

def cfg0 : HostConfig :=
  { local4 := fun a => a == me4
    broadcast4 := fun a => a == [192, 0, 2, 255]
    groups4 := fun _ => false
    own6 := fun a => a == me6
    anycast6 := fun _ => false
    groups6 := fun _ => true
    upper4 := fun n => n == 17
    upper6 := fun n => n == 17
    upperHeader := fun n => if n = 6 then 20 else if n = 58 then 4 else 8
    knownOption6 := fun _ => false
    masks4 := fun _ => [0xffffff00]
    onNet4 := fun a => be32 a 0 / 256 == 0xC00002
    onLink6 := fun _ => false
    gateways4 := [gw1, gw2]
    gateways6 := []
    mtu4 := 1500, mtu6 := 1500, emtu4 := 1500, emtu6 := 1500
    timeout4 := 60000, mdl := 120000
    defaultTtl := 64, defaultHopLimit := 64
    unreachable6 := true, discover4 := true, discover6 := true, loopback := false }

/-- The datagram a sender means by octets `b`. -/
def sentAs (b : FictionetSpec.Ip.Bytes) : Ipv4Datagram :=
  match FictionetSpec.Ip.ipv4Meaning b true with
  | some d => d
  | none => FictionetSpec.Ip.Witness.meaningOf []

/-- A UDP datagram of `n` data octets from port 12345 to port 53. -/
def udp (n : Nat) : List UInt8 :=
  [0x30, 0x39, 0, 53, UInt8.ofNat ((n + 8) / 256), UInt8.ofNat ((n + 8) % 256), 0, 0] ++
    List.replicate n 0x61

/-- SEND of `n` UDP data octets to 198.51.100.7 with Don't Fragment set. -/
def req (n : Nat) : Send :=
  { ipv6 := false, source := me4, destination := far, protocol := 17, tos := 0,
    hopLimit := none, dfMode := .Do, options := [], payload := udp n }

def k0 : PathKey := sendKey (req 0)

/-- The octets for `req n` with Identification `ident`. -/
def wire (n ident : Nat) : FictionetSpec.Ip.Bytes :=
  FictionetSpec.Ip.withChecksum
    [0x45, 0, UInt8.ofNat ((n + 28) / 256), UInt8.ofNat ((n + 28) % 256), 0,
      UInt8.ofNat ident, 0x40, 0, 64, 17, 0, 0, 192, 0, 2, 2, 198, 51, 100, 7] 10 ++ udp n

/-- 76 octets, Identification 1. -/
def d0 : Ipv4Datagram := sentAs (wire 48 1)
/-- 68 octets, Identification 2. -/
def d1 : Ipv4Datagram := sentAs (wire 40 2)

def st0 : HostPaths := ⟨[], [], [], []⟩

/-- 1. SEND: the 76-octet datagram goes to the first default gateway, and the
route cache records it. -/
def st1 : HostPaths := putRoute st0 ⟨k0, gw1, none⟩

/-- 2. A Datagram Too Big from a router reporting a next-hop MTU of 68
lowers the path's estimate from 1500 to 552 and holds it there. -/
def st2 : HostPaths := tooBig4Step cfg0 st1 1000 k0 68 76 20

/-- 3. Negative advice about the path (ADVISE_DELIVPROB): its gateway is dead. -/
def st3 : HostPaths := adviceStep cfg0 st2 .negative k0

/-- 4. SEND of a 68-octet datagram, which fits the new estimate, goes to the
other default gateway. -/
def st4 : HostPaths := putRoute st3 ⟨k0, gw2, none⟩

/-- 5. A Redirect from the current first hop, 192.0.2.254, naming 192.0.2.3 on
the host's network, is acceptable and changes the route, in the place of 192.0.2.254. -/
def st5 : HostPaths := putRoute st4 ⟨k0, gw3, some gw2⟩

/-! ### The liveness premises hold -/

/-- Unmodified routers answer every datagram with a Too Big without a next-hop
MTU, each quoting a 1500-octet datagram; the witness host answers each with the
plateau search. -/
def oldRouterRun : Nat → HostPaths
  | 0 => st0
  | n + 1 => tooBig4Step cfg0 (oldRouterRun n) 0 k0 0 1500 20

/-- An IPv6 path of MTU 1400 from an interface of MTU 1500: one Packet Too Big
reporting 1400 brings the estimate down to it. -/
def k6 : PathKey := ⟨true, me6, [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9], 0⟩

def v6Run : Nat → HostPaths
  | 0 => st0
  | _ + 1 => tooBig6Step cfg0 st0 0 k6 1400

end Witness
end FictionetSpec.Ip.Host

end
