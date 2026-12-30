import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Form.Taken

/-! # What the event of an IPv4 Redirect says, with `any_ip` on or off

The host accepts the Redirect as the host that counts the address it came to, and reads the
path it quotes as the host that also counts the source and the destination of that path and the
gateway it names.
Each address may be held, or only taken in; the first at the clock the host had stored when
the datagram came, the others at the clock of the event. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The addresses a Redirect's event counts though the host only takes them in: the one the
datagram came to, taken in at the clock `arrived`, the source and the destination it quotes and
the gateway it names. -/
structure RedirectTaking where
  arrived : U64 := 0#u64
  asked : TakenAddress := {}
  quoted : TakenAddress := {}
  destination : TakenAddress := {}
  gateway : TakenAddress := {}

/-- The address `source`, if `st` only takes it in at `clock`, as a step to `destination`
counts it. -/
def IpEvolvedState.takenFrom4 (st : IpEvolvedState) (clock : U64) (source destination : U32) : TakenAddress :=
  if st.takes4 clock source && !st.addrs4.any (fun cidr => decide (cidr.address = source)) then
    { v4 := some source, connected := takenDirect4 st.addrs4 source destination }
  else {}

/-- The source of the path that the Redirect `p` quotes, if `st` only takes it in at `clock`:
nothing when the quote cannot be read, or its source is a broadcast address of the host's
networks, from which the host sends nothing (RFC 1122 3.2.1.3). -/
def IpEvolvedState.takenQuote4 (st : IpEvolvedState) (clock : U64) (p : List UInt8) : TakenAddress :=
  let quote := (payload4 p).drop 8
  if quotedProtocol quote = none ∨ bcast4 st.addrs4 (wireSource4 quote) = true then {}
  else st.takenFrom4 clock (wireSource4 quote) (wireDestination4 quote)

/-- The gateway that the Redirect `p` names. -/
def redirectGateway4 (p : List UInt8) : U32 := ⟨BitVec.ofNat 32 (be32 (payload4 p) 4)⟩

/-- What the event of the Redirect `p` counts. `asked` is an address `st` takes in for the
datagram at the clock the host had stored when it came, which is the state's or, for a
datagram completed in this call, the event's, unless messages were dropped first. The rest is
read at the event's own clock `now` and leaves no choice: `sg` is the static route of the path
that `p` quotes, `quoted` is the source of that path when `st` only takes it in, and likewise
`destination` its destination and `gateway` the gateway that `p` names. A path to an address of
the host's own has no first-hop gateway, so no Redirect corrects it (RFC 1122 3.2.2.2). -/
structure IpEvolvedState.RedirectTaken (c₀ : Config) (st : IpEvolvedState) (now : Nat) (p : List UInt8)
    (sg : Option U32) (taken : RedirectTaking) : Prop where
  asked : taken.asked = {} ∨
    (taken.arrived.val = st.q.aged ∨ taken.arrived.val = now ∨ (st.q.aged = now ∧ taken.arrived.val ≤ now)) ∧
      st.Taking c₀ taken.arrived taken.asked (some p)
  path : ∃ clock : U64, clock.val = now ∧
    sg = selectRoute4 st.tried4 (wireDestination4 ((payload4 p).drop 8)) clock ∧
    taken.quoted = st.takenQuote4 clock p ∧
    (let destination := wireDestination4 ((payload4 p).drop 8)
     taken.destination = st.takenFrom4 clock destination destination) ∧
    taken.gateway = st.takenFrom4 clock (redirectGateway4 p) (redirectGateway4 p)

/-- The host with the static router `sg` that counts the four addresses. -/
def redirectHost (cfg : HostConfig) (taken : RedirectTaking) : HostConfig :=
  hostConfigTaking (hostConfigTaking (hostConfigTaking (hostConfigTaking cfg taken.asked) taken.gateway)
    taken.destination) taken.quoted

/-- The host's answer to the Redirect `p`: the one of the host that counts these addresses. It
follows an acceptable Redirect and lets every other one go (RFC 1122 3.2.2.2). -/
def RedirectAnswer4 (c₀ : Config) (st : IpEvolvedState) (now : Nat) (p : List UInt8)
    (link : StackBoundary.LinkCast) (act : Icmp4Action) (sg : Option U32) (taken : RedirectTaking)
    (paths' : HostPaths) : Prop :=
  st.RedirectTaken c₀ now p sg taken ∧
  let host := redirectHost (hostConfigWithStatic (st.hostConfig c₀) sg none) taken
  Answer4 host ipChoices now st.q.paths st.q.pmtu4 (emtu4Of host st.q.reassembly_data4 - 20) p link act [] paths'

/-- Each owed message as it was, or with the first hop the host has at `now`, from that
message's own source, held or taken in. The rest of a datagram that has begun to leave,
which stands in front, is as it was (`Whole.OwedHop`). -/
def RedirectRerouted4 (c₀ : Config) (st : IpEvolvedState) (now : Nat) (paths' : HostPaths)
    (owed owed' : List StackBoundary.Frame) : Prop :=
  ∃ others, owed' = owed.takeWhile laterFragment ++ others ∧
  List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧ (f'.nextHop = f.nextHop ∨
    FirstHopWithStatic (st.hostConfig c₀) st.routes4 st.routes6 paths' now (Whole.frameKey f) f'.nextHop ∨
    ∃ (clock : U64) (source destination : U32), clock.val = now ∧
      FirstHop (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) (selectRoute4 st.tried4 destination clock) none)
        (st.takenFrom4 clock source destination)) paths' (Whole.frameKey f) f'.nextHop)) (owed.dropWhile laterFragment) others

end IpLayerTop
