import StackProofs.Top.Glue.PollEntryIpTaken
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv

/-! # What the event of an IPv4 Redirect says, with `any_ip` on or off

The host accepts the Redirect as the host that counts the address it came to, and reads the
path it quotes as the host that also counts the source of that path and the gateway it names.
Each address may be held, or only taken in; the first at the clock the host had stored when
the datagram came, the others at the clock of the event. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The addresses a Redirect's event counts though the host only takes them in: the one the
datagram came to, taken in at the clock `arrived`, the source it quotes and the gateway it
names. -/
structure RedirectTaking where
  arrived : U64 := 0#u64
  asked : TakenAddress := {}
  quoted : TakenAddress := {}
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
  if quotedProtocol quote = none ∨ bcastHop4 st.addrs4 (wireSource4 quote) = true then {}
  else st.takenFrom4 clock (wireSource4 quote) (wireDestination4 quote)

/-- The gateway that the Redirect `p` names. -/
def redirectGateway4 (p : List UInt8) : U32 := ⟨BitVec.ofNat 32 (be32 (payload4 p) 4)⟩

/-- What the event of the Redirect `p` counts. `asked` is an address `st` takes in for the
datagram at the clock the host had stored when it came, which is the state's or, for a
datagram completed in this call, the event's, unless messages were dropped first. The rest is
read at the event's own clock `now` and leaves no choice: `sg` is the static route of the path
that `p` quotes, `quoted` is the source of that path when `st` only takes it in, and `gateway`
the gateway that `p` names when `st` only takes that in. -/
structure IpEvolvedState.RedirectTaken (c₀ : Config) (st : IpEvolvedState) (now : Nat) (p : List UInt8)
    (sg : Option U32) (taken : RedirectTaking) : Prop where
  asked : taken.asked = {} ∨
    (taken.arrived.val = st.q.aged ∨ taken.arrived.val = now ∨ (st.q.aged = now ∧ taken.arrived.val ≤ now)) ∧
      st.Taking c₀ taken.arrived taken.asked (some p)
  path : ∃ clock : U64, clock.val = now ∧
    sg = selectRoute4 st.routes4 (wireDestination4 ((payload4 p).drop 8)) clock ∧
    taken.quoted = st.takenQuote4 clock p ∧
    taken.gateway = st.takenFrom4 clock (redirectGateway4 p) (redirectGateway4 p)

/-- The host with the static router `sg` that counts the three addresses. -/
def redirectHost (cfg : HostConfig) (taken : RedirectTaking) : HostConfig :=
  hostConfigTaking (hostConfigTaking (hostConfigTaking cfg taken.asked) taken.gateway) taken.quoted

theorem redirectHost_none (cfg : HostConfig) : redirectHost cfg {} = cfg := by
  unfold redirectHost; rw [hostConfigTaking_none, hostConfigTaking_none, hostConfigTaking_none]

/-- The host's answer to the Redirect `p`: the one of the host that counts these addresses. It
follows an acceptable Redirect and lets every other one go (RFC 1122 3.2.2.2). -/
def RedirectAnswer4 (c₀ : Config) (st : IpEvolvedState) (now : Nat) (p : List UInt8)
    (link : StackBoundary.LinkCast) (act : Icmp4Action) (sg : Option U32) (taken : RedirectTaking)
    (paths' : HostPaths) : Prop :=
  st.RedirectTaken c₀ now p sg taken ∧
  Answer4 (redirectHost (hostConfigWithStatic (st.hostConfig c₀) sg none) taken) ipChoices now st.q.paths p link act []
    paths'

/-- Each owed message as it was, or with the first hop the host has at `now`, from that
message's own source, held or taken in. -/
def RedirectRerouted4 (c₀ : Config) (st : IpEvolvedState) (now : Nat) (paths' : HostPaths)
    (owed owed' : List StackBoundary.Frame) : Prop :=
  List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧ (f'.nextHop = f.nextHop ∨
    FirstHopWithStatic (st.hostConfig c₀) st.routes4 st.routes6 paths' now (Whole.frameKey f) f'.nextHop ∨
    ∃ (clock : U64) (source destination : U32), clock.val = now ∧
      FirstHop (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) (selectRoute4 st.routes4 destination clock) none)
        (st.takenFrom4 clock source destination)) paths' (Whole.frameKey f) f'.nextHop)) owed owed'

theorem RedirectAnswer4.held {c₀ : Config} {st : IpEvolvedState} {now : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32} {paths' : HostPaths}
    (answer : RedirectAnswer4 c₀ st now p link act sg {} paths') :
    Answer4 (hostConfigWithStatic (st.hostConfig c₀) sg none) ipChoices now st.q.paths p link act [] paths' := by
  have same := answer.2
  rw [redirectHost_none] at same; exact same

theorem RedirectRerouted4.of_static {c₀ : Config} {st : IpEvolvedState} {now : Nat} {paths' : HostPaths}
    {owed owed' : List StackBoundary.Frame}
    (moved : ReroutedWithStatic (st.hostConfig c₀) st.routes4 st.routes6 paths' now owed owed') :
    RedirectRerouted4 c₀ st now paths' owed owed' :=
  moved.imp fun _ _ ⟨bytes, tos, hop⟩ => ⟨bytes, tos, hop.imp id .inl⟩

theorem IpEvolvedState.takes4_no_routes {st : IpEvolvedState} (empty : st.routes4 = []) (clock : U64) (a : U32) :
    st.takes4 clock a = false := by
  unfold takes4; rw [empty]
  show (_ && Option.any _ none) = false
  exact Bool.and_false _

/-- With no static route nothing is taken in, and the rerouting is the one over the cache. -/
theorem RedirectRerouted4.no_routes {c₀ : Config} {st : IpEvolvedState} {now : Nat} {paths' : HostPaths}
    {owed owed' : List StackBoundary.Frame} (empty4 : st.routes4 = []) (empty6 : st.routes6 = [])
    (moved : RedirectRerouted4 c₀ st now paths' owed owed') :
    Whole.Rerouted (st.hostConfig c₀) paths' owed owed' := by
  refine (reroutedWithStatic_nil_iff _ paths' now _ _).mp (moved.imp fun f f' ⟨bytes, tos, hop⟩ => ⟨bytes, tos, ?_⟩)
  rcases hop with same_ | static | ⟨clock, source, destination, _, first⟩
  · exact .inl same_
  · rw [empty4, empty6] at static; exact .inr static
  · refine .inr ?_
    have nothing : st.takenFrom4 clock source destination = {} := by
      unfold IpEvolvedState.takenFrom4; rw [st.takes4_no_routes empty4]; rfl
    rw [nothing, hostConfigTaking_none, empty4] at first
    exact (firstHopWithStatic_nil_iff _ _ _ _ _).mpr first

section Six
variable {c₀ : Config} {st : IpEvolvedState} {six : Whole.Six}

/-- The rules of the event read nothing of IPv6 but the addresses held and the default router. -/
theorem RedirectAnswer4.withSix {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action}
    {sg : Option U32} {taken : RedirectTaking} {paths' : HostPaths} (held : six.held = st.q.six.held)
    (config : ({ st with q := { st.q with six } } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀)
    (answer : RedirectAnswer4 c₀ st now p link act sg taken paths') :
    RedirectAnswer4 c₀ { st with q := { st.q with six } } now p link act sg taken paths' := by
  unfold RedirectAnswer4 at answer ⊢
  rw [config]
  refine ⟨⟨answer.1.asked.imp id fun ⟨clock, v4, v6, source⟩ => ⟨clock, ?_, ?_, ?_⟩, answer.1.path⟩, answer.2⟩
  · rw [config]; exact v4
  · rw [config]; intro a is; unfold IpEvolvedState.takes6; dsimp only; rw [held]; exact v6 a is
  · rw [config]; exact source

theorem RedirectRerouted4.withSix {now : Nat} {paths' : HostPaths} {owed owed' : List StackBoundary.Frame}
    (config : ({ st with q := { st.q with six } } : IpEvolvedState).hostConfig c₀ = st.hostConfig c₀)
    (moved : RedirectRerouted4 c₀ st now paths' owed owed') :
    RedirectRerouted4 c₀ { st with q := { st.q with six } } now paths' owed owed' := by
  unfold RedirectRerouted4 at moved ⊢
  rw [config]; exact moved
end Six

#print axioms RedirectAnswer4.held
#print axioms RedirectRerouted4.no_routes
#print axioms RedirectAnswer4.withSix

end StackGlue.Poll
