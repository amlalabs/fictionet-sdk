import StackProofs.Top.Glue.PollPublicIngressSingleReached
import StackProofs.Top.Glue.PollPublicIngressSingleLowerCalls

/-! # Link, IP and the sockets through one `poll_ingress_single`

Link and IP go on from the histories they had at every native call, on both media.
The socket history `S` and its receipts are the caller's: it answers only for the
six calls that take the sockets, at a state where Link and IP are reached. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr S : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}

/-- The calls that take the sockets. -/
def IngressSingleCall.takesSockets : IngressSingleCall → Bool
  | .sync | .mark _ | .notices | .transports | .deliver _ | .finish _ => true
  | _ => false

/-- The joined receipt of one call. `SocketDid` is the caller's. -/
structure IngressSingleDid (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (SocketDid : IngressSingleCall → S → State → S → State → Prop)
    (call : IngressSingleCall) (before : IngressLowerLog E × S) (a : State) (after : IngressLowerLog E × S)
    (b : State) : Prop where
  lower : ∃ linkCrossed ipCrossed, IngressLowerGained call.delivered before.1 after.1 linkCrossed ipCrossed ∧
    ∀ frame, call = .deliver frame → LinkFrameCrossed (socketUpper tcp udp) a.ifaceState.stack
      { a.sockets with arrived_changed := false } frame linkCrossed ipCrossed
  sockets : if call.takesSockets then SocketDid call before.2 a after.2 b
    else after.2 = before.2 ∧ b.sockets = a.sockets

/-- The caller's socket law: each call that takes the sockets, from a state where
Link and IP are reached. -/
def IngressSingleSocketLaws (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (pack : LinkBundlePack linkBase mtu E)
    (laws : LinkStagedClockLaws R MB pack.Rel₁) (ipCfg : fictionet_layer_ip.Config)
    (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128) (six : Whole.Six)
    (ctor : Whole.State → Prop) (At : S → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop)
    (SocketDid : IngressSingleCall → S → State → S → State → Prop) : Prop :=
  ∀ {call : IngressSingleCall} {log : IngressLowerLog E} {s : S} {a b : State}, call.takesSockets = true →
    call.Ran driver tcp udp a b → IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log a.ifaceState.stack →
    At s a.sockets → ∃ s', SocketDid call s a s' b ∧ At s' b.sockets

/-- The reached state: Link, IP and the sockets at one native state. -/
def IngressSingleLive (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4) (g4 : List U32) (g6 : List U128)
    (six : Whole.Six) (ctor : Whole.State → Prop)
    (At : S → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop)
    (h : IngressLowerLog E × S) (s : State) : Prop :=
  IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor h.1 s.ifaceState.stack ∧ At h.2 s.sockets

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : Whole.Six} {ctor : Whole.State → Prop}
variable {At : S → sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Prop}
variable {SocketDid : IngressSingleCall → S → EgressState R MB D TM UM TE UE B G C O U P Rows Addr →
  S → EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

/-- The socket law is enough for the whole call. -/
theorem ingress_single_laws
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    (socket : IngressSingleSocketLaws driver tcp udp pack laws ipCfg e4 g4 g6 six ctor At SocketDid) :
    IngressSingleLaws driver tcp udp (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor At)
      (IngressSingleDid tcp udp SocketDid) := by
  rintro call ⟨log, s⟩ a b plain ran ⟨live, sockets⟩
  obtain ⟨log', linkCrossed, ipCrossed, gained, crossed, live'⟩ : ∃ log' linkCrossed ipCrossed,
      IngressLowerGained call.delivered log log' linkCrossed ipCrossed ∧
      (∀ frame, call = .deliver frame → LinkFrameCrossed (socketUpper tcp udp) a.ifaceState.stack
        { a.sockets with arrived_changed := false } frame linkCrossed ipCrossed) ∧
      IngressLowerLive pack laws ipCfg e4 g4 g6 six ctor log' b.ifaceState.stack := by
    cases ran with
    | configure => exact (plain rfl).elim
    | clock run => exact ⟨log, [], [], .refl log, nofun, live.clock run⟩
    | sync | mark | transports | receive | release | finish => exact ⟨log, [], [], .refl log, nofun, live⟩
    | notices _ run =>
      obtain ⟨log', _, _, gained, live'⟩ := live.notices hands ipMtu run
      exact ⟨log', _, _, gained, nofun, live'⟩
    | addresses run => exact ⟨log, [], [], .refl log, nofun, live.addresses run⟩
    | acquiring run =>
      obtain ⟨log', _, gained, live'⟩ := live.acquiring run
      exact ⟨log', _, _, gained, nofun, live'⟩
    | deliver run =>
      obtain ⟨log', _, _, gained, crossed, live'⟩ := live.deliver hands ipMtu run
      exact ⟨log', _, _, gained, fun _ same_ => by cases same_; exact crossed, live'⟩
  cases takes : call.takesSockets with
  | true =>
    obtain ⟨s', did, at_⟩ := socket takes ran live sockets
    exact ⟨(log', s'), ⟨⟨_, _, gained, crossed⟩, by rw [takes]; exact did⟩, live', at_⟩
  | false =>
    have same_ : b.sockets = a.sockets := by cases ran <;> first | rfl | cases takes
    exact ⟨(log', s), ⟨⟨_, _, gained, crossed⟩, by rw [takes]; exact ⟨rfl, same_⟩⟩, live', by rw [same_]; exact sockets⟩

/-- What the receipts add up to at Link and IP. -/
theorem IngressSingleReceipt.gained {h h' : IngressLowerLog E × S} {a b : State} {calls : List IngressSingleCall}
    (receipt : IngressSingleReceipt driver tcp udp (IngressSingleLive pack laws ipCfg e4 g4 g6 six ctor At)
      (IngressSingleDid tcp udp SocketDid) h a calls h' b) :
    ∃ linkCrossed ipCrossed,
      IngressLowerGained (calls.flatMap IngressSingleCall.delivered) h.1 h'.1 linkCrossed ipCrossed := by
  induction receipt with
  | done => exact ⟨[], [], .refl _⟩
  | call _ _ did _ next =>
    obtain ⟨_, _, gained, _⟩ := did.lower
    obtain ⟨_, _, rest⟩ := next
    exact ⟨_, _, gained.trans rest⟩

#print axioms ingress_single_laws
#print axioms IngressSingleReceipt.gained

end StackGlue.Poll
