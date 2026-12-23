import IpLayer.Top.Form.EvolvedStep

/-! When an IPv4 reassembly that ends by its timeout owes a Time Exceeded (RFC 1122 3.3.2),
and what that error is when the host does not hold the destination but takes it in under
`any_ip`. What the host takes in is read from its state at the clock of the end: no event
chooses it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- Ordered ICMPv4 Time Exceeded reply validity under deterministic
`OrderedFirstHopWithStatic` at exact clock `now`. The error's quote is whole, or cut because the
MTU is too small for it (`QuoteCut`). -/
def OrderedExpire4ReplyOk (c₀ : Config) (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (paths : HostPaths) (now : Nat) (z : Zero)
    (owe : List StackBoundary.Frame) : Prop :=
  owe ≠ [] ∧ ¬ Whole.zeroNoErrorAbout4 z ∧ ∃ full out x,
    Icmp4ErrorResponse (Whole.errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast,
        broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout full x ∧
    let limit := min cfg.mtu4 (paths.sendLimit cfg (Whole.key4Datagram full))
    (out = full ∨ Whole.QuoteCut limit z.invoking full out) ∧ Whole.Carries4Reply limit out owe ∧
    ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧
      OrderedFirstHopWithStatic cfg r4 r6 paths now (Whole.key4 f.bytes) f.nextHop

/-- The host holds the IPv4 address `address`. -/
def IpEvolvedState.holds4 (st : IpEvolvedState) (address : U32) : Bool :=
  st.addrs4.any fun cidr => decide (cidr.address = address)

/-- What the host takes in at `at_` for the IPv4 datagram `p`: the destination, when its routes
give it to the host, the host does not hold it, it is no broadcast address of the host's
networks, and the source is none of the host's own unless the host talks to itself. -/
def IpEvolvedState.takenFor4 (st : IpEvolvedState) (at_ : U64) (p : List UInt8) : TakenAddress :=
  if !bcastHop4 st.addrs4 (wireDestination4 p) && (st.q.loopback || !st.holds4 (wireSource4 p)) then
    if st.takes4 at_ (wireDestination4 p) && !st.holds4 (wireDestination4 p) then
      { v4 := some (wireDestination4 p)
        connected := takenDirect4 st.addrs4 (wireDestination4 p) (wireSource4 p) }
    else {}
  else {}

/-- `owe` is a valid Time Exceeded about the first fragment `z` from the host with `address`
among its own, to its first hop by the static router `router`. Its quote is whole, or cut because
the MTU is too small for it (`QuoteCut`). -/
def TakenExpire4ReplyOk (c₀ : Config) (cfg : HostConfig) (paths : HostPaths) (address : TakenAddress)
    (router : Option U32) (z : Zero) (owe : List StackBoundary.Frame) : Prop :=
  let wide := hostConfigTaking (hostConfigWithStatic cfg router none) address
  owe ≠ [] ∧ ¬ zeroNoErrorAbout4 z ∧ ∃ full out x,
    Icmp4ErrorResponse (errorContext4 wide wide.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 wide (destination4 z.header)⟩
      .reassemblyTimeout full x ∧
    let limit := min wide.mtu4 (paths.sendLimit wide (key4Datagram full))
    (out = full ∨ QuoteCut limit z.invoking full out) ∧ Carries4Reply limit out owe ∧
    ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧ FirstHop wide paths (key4 f.bytes) f.nextHop

/-- Why an end at `now` with the first fragment `z` in hand and room for an error brings none:
the source is an address the host itself holds, or there is no valid error. For a destination
the host takes in at `now` that is judged with the address among the host's own; one that it
neither holds nor takes in is nobody's here. -/
def IpEvolvedState.QuietEnd4 (c₀ : Config) (st : IpEvolvedState) (now : Nat) (z : Zero) : Prop :=
  let cfg := st.hostConfig c₀
  (cfg.rejectOwnSource4 = true ∧ cfg.local4 (source4 z.invoking) = true) ∨
  (∃ at_ : U64, at_.val = now ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true ∧
    ¬ ∃ fs, TakenExpire4ReplyOk c₀ cfg st.q.paths (st.takenFor4 at_ z.invoking)
      (selectRoute4 st.routes4 (wireSource4 z.invoking) at_) z fs) ∨
  ((∀ at_ : U64, at_.val = now → (st.takenFor4 at_ z.invoking).v4 = none) ∧
    (cfg.local4 (destination4 z.header) = false ∨
      ¬ ∃ fs, OrderedExpire4ReplyOk c₀ cfg st.routes4 st.routes6 st.q.paths now z fs))

/-- A timed event that ends a reassembly is an error about a destination the host takes in at
that clock: the event names that address, the router for the error, and the valid error.
Every other end is `.orderedExpire4`. -/
def IpEvolvedState.NamesEnd4 (c₀ : Config) (st : IpEvolvedState) (ev : Whole.Ev) (lookup : U64)
    (address : TakenAddress) (router : Option U32) : Prop :=
  match ev with
  | .expireReasm4 now k owe =>
      lookup.val = now ∧ ∃ r z, (k, r) ∈ st.q.reasm ∧ r.zero = some z ∧
        address = st.takenFor4 lookup z.invoking ∧ address.v4.isSome = true ∧
        router = selectRoute4 st.routes4 (wireSource4 z.invoking) lookup ∧
        TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths address router z owe
  | _ => True

end IpLayerTop
