import StackProofs.Top.Glue.PollNativeUnifiedIpWrap4
import StackProofs.Top.Glue.PollNativeUnifiedIpWrap6

/-! The route choice in an actual native transport wrap is indexed by the
transport's SEND and the lookup clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The route table and time tested by one recorded IPv4 wrap. A missing
selection certifies a miss for the destination of this very SEND. -/
structure NativeTransportRoute4 (st : IpEvolvedState) (lookup : Nat)
    (req : Send) (selected : Option U32) : Prop where
  clock : lookup = st.q.aged
  longest : LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination)
    lookup (selected.map UScalar.bv)

theorem NativeTransportRoute4.no_static {st : IpEvolvedState} {lookup : Nat} {req : Send}
    (route : NativeTransportRoute4 st lookup req none) :
    ∀ row ∈ st.routes4.map toSpecRoute4, ¬ routeMatches4 lookup (addr4 req.destination) row :=
  route.longest

/-- The IPv6 route choice for the request in the same recorded wrap. -/
structure NativeTransportRoute6 (st : IpEvolvedState) (lookup : Nat)
    (req : Send) (selected : Option U128) : Prop where
  clock : lookup = st.q.aged
  longest : LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination)
    lookup (selected.map UScalar.bv)

theorem NativeTransportRoute6.no_static {st : IpEvolvedState} {lookup : Nat} {req : Send}
    (route : NativeTransportRoute6 st lookup req none) :
    ∀ row ∈ st.routes6.map toSpecRoute6, ¬ routeMatches6 lookup (addr6 req.destination) row :=
  route.longest

/-- Each specialized wrap event gives a route for its own SEND. The general
routing events also model decisions other than transport wrapping. -/
def NativeTransportRouteAt (st : IpEvolvedState) : IpNativeRoutedEv → Prop
  | .evolved (.routedWrap4 (.send4 _ _ req _ _ _) lookup _ selected _) =>
      NativeTransportRoute4 st lookup req selected
  | .evolved (.routedWrap6 (.send6 _ req _ _) lookup _ selected) =>
      NativeTransportRoute6 st lookup req selected
  | _ => True

theorem _root_.IpLayerTop.IpNativeRoutedStep.transport_route
    {c₀ : Config} {st next : IpEvolvedState}
    {event : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st event next) :
    NativeTransportRouteAt st event := by
  cases event with
  | evolved event =>
    cases event with
    | routedWrap4 inner lookup address selected redirect =>
      replace step : IpEvolvedStep c₀ st (.routedWrap4 inner lookup address selected redirect) next := step.1
      obtain ⟨_, _, req, _, _, _, _, rfl, clock, _, longest, _⟩ := step
      exact ⟨clock, longest⟩
    | routedWrap6 inner lookup address selected =>
      replace step : IpEvolvedStep c₀ st (.routedWrap6 inner lookup address selected) next := step.1
      obtain ⟨_, req, _, _, rfl, clock, _, longest, _⟩ := step
      exact ⟨clock, longest⟩
    | _ => trivial
  | _ => trivial

/-- At each occurrence of a transport wrap the request selects against the
table of its own reached prefix. Repeated frames remain distinct occurrences. -/
def NativeTransportRouteHistory
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) (log : List IpNativeRoutedEv) : Prop :=
  ∀ prefixLog event suffixLog, log = prefixLog ++ event :: suffixLog →
    ∃ before after,
      Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) prefixLog before ∧
      IpNativeRoutedStep c₀ before event after ∧
      NativeTransportRouteAt before event

private theorem native_runs_occurrence {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {prefixLog suffixLog : List E} {event : E} {finish : Q}
    (run : Machines.Rfc.Runs init step (prefixLog ++ event :: suffixLog) finish) :
    ∃ before after, Machines.Rfc.Runs init step prefixLog before ∧ step before event after := by
  induction suffixLog using List.reverseRecOn generalizing finish with
  | nil =>
    have full : Machines.Rfc.Runs init step (prefixLog ++ [event]) finish := run
    generalize hLog : prefixLog ++ [event] = log at full
    cases full with
    | nil => simp at hLog
    | @snoc log before _ last run step =>
      have samePrefix := List.append_inj_left' hLog (by simp)
      have sameLast := List.append_inj_right' hLog (by simp)
      have sameEvent := List.singleton_inj.mp sameLast
      subst log
      subst last
      exact ⟨before, finish, run, step⟩
  | append_singleton tail last ih =>
    have full : Machines.Rfc.Runs init step ((prefixLog ++ event :: tail) ++ [last]) finish := by
      simpa [List.append_assoc] using run
    generalize hLog : (prefixLog ++ event :: tail) ++ [last] = log at full
    cases full with
    | nil => simp at hLog
    | @snoc log middle _ last' run _ =>
      have same := List.append_inj_left' hLog (by simp)
      subst log
      exact ih run

theorem IpNativeUnifiedRel.transport_route_history {im : IpMemory}
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {s : StackDriven.IpState im}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    NativeTransportRouteHistory c₀ e4₀ g4 g6 six₀ ctor l := by
  intro prefixLog event suffixLog shape
  obtain ⟨_, _, _, _, _, _, atSt⟩ := live
  rw [shape] at atSt
  obtain ⟨before, after, reached, step⟩ := native_runs_occurrence atSt.runs.runs
  exact ⟨before, after, reached, step, step.transport_route⟩

#print axioms IpNativeRoutedStep.transport_route
#print axioms IpNativeUnifiedRel.transport_route_history

end StackGlue.Poll
