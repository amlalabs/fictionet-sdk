import IpLayer.Top.Form.Rfc
import RfcFormIpHostDraws4

/-! The IPv4 Identifications the routed host drew, read off its steps, and its rules with a rule over them
(`ipNativeRoutedRfcIds4`): `ipNativeRoutedRfc` has the rule of the host's own counters.

A datagram a transport sends draws its Identification as it leaves. An ICMP or IGMP message draws one as it becomes owed: it may
leave later, beside datagrams that drew after it, or never. So the rule is asked of what was drawn, as `Whole.StepDraws4` does,
and not of the list of what left. The record (`Whole.Draws4`) stands beside the state and says nothing the step does not: no part
of it is chosen. -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_layer_ip
open IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- The record after the step from `st` by `ev` to `st'`. An event of the plain host reads as there (`Draws4.next`). A message
that leaves does so at the place it drew at; one the link refuses, or that a change of the addresses, routes or settings drops,
leaves its draw behind; one that stays keeps its place, to whatever hop it goes. -/
noncomputable def IpEvolvedState.draws4 (c₀ : Config) (st : IpEvolvedState) (ev : IpEvolvedEv) (st' : IpEvolvedState)
    (a : Draws4) : Draws4 :=
  let kept (check : StackBoundary.Frame → Option StackBoundary.Frame) : Draws4 :=
    { a with waiting := keptWaiting (fun f => (check f).isSome) st.q.owed a.waiting }
  match ev with
  | .normal ev | .routed ev _ _ _ | .taken ev _ _ _ _ | .routedWrap4 ev _ _ _ _ | .routedWrap6 ev _ _ _ =>
      a.next (st.hosts c₀) ipChoices st.q ev st'.q
  | .commit change =>
      let base := st.settings c₀
      kept ((change.view base (change.redirect base ⟨st.gateway4, st.addrs4, st.tried4⟩)).recheckBoth change.clock)
  | .setting (.anyIp on reading) => kept ((reading.view c₀ st on).recheckBoth reading.clock)
  | .setting (.group change) => a.owe ipChoices (change.bornIn st).toList
  | .setting (.timeout ..) => a
  | .configuredOut now f => a.out ((owedDatagram4 ipChoices f).toList.map fun d => (now, (st.hostConfig c₀).mdl, d))
  | .configuredOutUnsent .. => { a with waiting := a.waiting.tail }
  | .configuredExpire4 _ _ owe => a.owe ipChoices owe
  | .configuredReconfig6 _ e6' gw6' now6 _ => kept ((st.reconfigView c₀ e6' gw6').recheck .V6 now6)

/-- The same for the routed events. A Redirect sends owed messages to other hops and drops none (`RedirectRerouted4`). -/
noncomputable def IpEvolvedState.routedDraws4 (c₀ : Config) (st : IpEvolvedState) (ev : IpNativeRoutedEv) (st' : IpEvolvedState)
    (a : Draws4) : Draws4 :=
  match ev with
  | .evolved ev => st.draws4 c₀ ev st' a
  | .orderedExpire4 _ _ owe => a.owe ipChoices owe
  | .routedRedirect4 .. => a

/-- A step of the routed host with its record, which keeps the rule `keeps`. -/
def RoutedDraws4 (keeps : IdRule4) (c₀ : Config) :
    IpEvolvedState × Draws4 → IpNativeRoutedEv → IpEvolvedState × Draws4 → Prop
  | (st, a), ev, (st', a') => IpNativeRoutedStep c₀ st ev st' ∧ a' = st.routedDraws4 c₀ ev st' a ∧ keeps a'.drawn a'.sent

/-- The host starts as `ipNativeRoutedRfcAnyIds4`'s does, having drawn nothing. -/
def RoutedDraws4Start (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) :
    IpEvolvedState × Draws4 → Prop
  | (st, a) => ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True) st ∧ a = {}

/-- The rules of the routed host with the rule `keeps` over the Identifications it drew. All else is
`ipNativeRoutedRfcAnyIds4`'s. -/
def ipNativeRoutedRfcIds4 (keeps : IdRule4) (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) :
    Machines.Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let base := ipNativeRoutedRfcAnyIds4 c₀ e4₀ g4 g6 six₀
  let runs := Machines.Rfc.Runs (RoutedDraws4Start c₀ e4₀ g4 g6 six₀) (RoutedDraws4 keeps c₀)
  { base with
    Allowed := fun log => ∃ p, runs log p
    Finished := fun log =>
      (∃ p, runs log p ∧ p.1.q.owed = [] ∧ p.1.q.reasm = [] ∧ p.1.q.held = none) ∧
      ∀ pre e post p t, log = pre ++ e :: post → runs pre p → ipNativeRoutedTime c₀ e = some t → ¬ p.1.q.Overdue t
    controlOnly := fun log b => ∀ p, runs log p → p.1.ControlOnlyAt c₀ (base.latest log) b }

/-- The RFC rules of the running IP: its Identifications are drawn from counters (`countedIds4`). -/
def ipNativeRoutedRfc (c₀ : Config) :=
  ipNativeRoutedRfcIds4 (countedIds4 c₀) c₀

/-- A log with the rule is a log without it. -/
theorem ipNativeRoutedRfcIds4_allowed {keeps : IdRule4} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {log : List IpNativeRoutedEv} {p : IpEvolvedState × Draws4}
    (run : Machines.Rfc.Runs (RoutedDraws4Start c₀ e4₀ g4 g6 six₀) (RoutedDraws4 keeps c₀) log p) :
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log p.1 := by
  induction run with
  | nil start => exact .nil start.1
  | snoc _ step ih => exact .snoc ih step.1

/-- A packet may wait at the end of a log, when every state the log reaches without the rule lets it. -/
theorem ipNativeRoutedRfc_controlOnly {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {b : Whole.Below}
    (waits : ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st →
      st.ControlOnlyAt c₀ ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest log) b) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).controlOnly log b := fun p run => by
  have at_ := waits p.1 (ipNativeRoutedRfcIds4_allowed run)
  rwa [latest_of_time (r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) (r' := ipNativeRoutedRfcAnyIds4 c₀ e4₀ g4 g6 six₀) rfl] at at_

end IpLayerTop
