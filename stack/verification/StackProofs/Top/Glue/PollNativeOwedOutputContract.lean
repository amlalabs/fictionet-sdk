import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import Ip.Spec.Multicast

/-! The route and source obligations for an owed control frame at emission.

The native history records the prepared head and preserves its exact frame.
The additional contract checks that same frame against the reached host and
routes at the recorded output time. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

/-- The current host owns the source of the emitted control frame. An
unspecified IPv6 source is reserved for an actual decoded MLDv2 report. -/
inductive OwedControlSourceAllowed (cfg : HostConfig) (frame : StackBoundary.Frame) : Prop where
  | ipv4 (version : byteAt frame.bytes 0 / 16 = 4)
      (header : 20 ≤ frame.bytes.length)
      (held : cfg.local4 (source4 frame.bytes) = true)
  | ipv6 (version : byteAt frame.bytes 0 / 16 = 6)
      (header : 40 ≤ frame.bytes.length)
      (held : cfg.own6 (source6 frame.bytes) = true)
  | unspecifiedMldReport (packet : Ipv6Packet)
      (encoded : Ipv6Encodes (protocolConfig6 cfg) packet frame.bytes)
      (unspecified : packet.header.src = 0)
      (destination : packet.header.dst = mldAllMldv2Routers)
      (hopLimit : packet.header.hopLimit.toNat = 1)
      (protocol : packet.header.nextHeader.toNat = MulticastWire.nhIcmpv6)
      (report : Mld2ReportValid packet.header.src packet.header.dst packet.body)

/-- The ordered static lookup for the emitted frame's destination at the
recorded output time. The first-hop rule decides whether the answer is used. -/
inductive OwedControlStaticLookupAt (state : IpEvolvedState) (now : Nat) (key : PathKey) : Prop where
  | ipv4 (family : key.ipv6 = false) (selected : Option U32)
      (lookup : OrderedRoute4Match state.routes4 (addr4 key.destination) now selected)
  | ipv6 (family : key.ipv6 = true) (tick : U64) (clock : tick.val = now)
      (selected : Option U128)
      (lookup : selectRoute6 state.routes6 ⟨addr6 key.destination⟩ tick = selected)

/-- The additional output obligations on the actual owed frame in the
reached state. Its routing key comes from its wire bytes. -/
structure OwedControlOutputAt
    (c₀ : Config) (g4 : List U32) (g6 : List U128)
    (state : IpEvolvedState) (now : Nat) (frame : StackBoundary.Frame) : Prop where
  source : OwedControlSourceAllowed (state.hostConfig c₀ g4 g6) frame
  staticLookup : OwedControlStaticLookupAt state now (Whole.frameKey frame)
  nextHop : OrderedFirstHopWithStatic (state.hostConfig c₀ g4 g6)
    state.routes4 state.routes6 state.q.paths now (Whole.frameKey frame) frame.nextHop

/-- The stronger clause for every owed output in the actual native history.
The prefix determines the reached routing and source state. -/
def IpNativeOwedOutputsValid
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (log : List IpNativeRoutedEv) : Prop :=
  ∀ before after state now frame,
    log = before ++ (.evolved (.configuredOut now frame)) :: after →
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ before state →
    OwedControlOutputAt c₀ g4 g6 state now frame

theorem IpNativeOwedOutputsValid.empty
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) : IpNativeOwedOutputsValid c₀ e4₀ g4 g6 six₀ [] := by
  intro before after state now frame runs _
  have length := congrArg List.length runs
  simp at length

/-- Extend the history using the clause only when the appended event
emits an owed frame. The state supplied to the clause is the reached
state before that event. -/
theorem IpNativeOwedOutputsValid.snoc
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {log : List IpNativeRoutedEv} {event : IpNativeRoutedEv}
    (prior : IpNativeOwedOutputsValid c₀ e4₀ g4 g6 six₀ log)
    (output : ∀ now frame, event = .evolved (.configuredOut now frame) →
      ∀ state, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log state →
        OwedControlOutputAt c₀ g4 g6 state now frame) :
    IpNativeOwedOutputsValid c₀ e4₀ g4 g6 six₀ (log ++ [event]) := by
  intro before after state now frame splitLog reached
  cases after using List.reverseRecOn with
  | nil =>
    obtain ⟨beforeEq, eventEq⟩ := List.append_inj' splitLog (by rfl)
    subst before
    exact output now frame (List.singleton_inj.mp eventEq) state reached
  | append_singleton earlier last =>
    have split' : log ++ [event] =
        (before ++ (.evolved (.configuredOut now frame)) :: earlier) ++ [last] := by
      simpa only [List.append_assoc, List.cons_append] using splitLog
    exact prior before earlier state now frame (List.append_inj_left' split' rfl) reached

/-- An ordered live next hop also satisfies the general configured
first-hop rule for the same packet bytes and clock. -/
theorem OwedControlOutputAt.firstHop
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {state : IpEvolvedState} {now : Nat} {frame : StackBoundary.Frame}
    (valid : OwedControlOutputAt c₀ g4 g6 state now frame) :
    FirstHopWithStatic (state.hostConfig c₀ g4 g6)
      state.routes4 state.routes6 state.q.paths now (Whole.frameKey frame) frame.nextHop :=
  valid.nextHop.toFirstHopWithStatic

#print axioms IpNativeOwedOutputsValid.empty
#print axioms IpNativeOwedOutputsValid.snoc
#print axioms OwedControlOutputAt.firstHop

end StackGlue.Poll
