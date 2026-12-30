import IpLayer.Top.Form.EndOwes4
import IpLayer.Top.Form.InHost
import IpLayer.Top.Form.Redirect4

/-! The RFC form of the running IP layer, `ipNativeRoutedRfcAnyIds4`: its events
(`IpNativeRoutedEv`), what each shows at the layer's boundaries, the state after each
(`IpNativeRoutedStep`), and the logs that are complete. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- Exact operative event alphabet extending `IpEvolvedEv` only at the two sites
where legacy `IpEvolvedStep` cannot admit the native behavior:
* `.orderedExpire4`: ordered IPv4 reassembly expiry (`OrderedExpire4ReplyOk`),
  admitting broadcast-tie silence when a broadcast row precedes a unicast row. A silent end has a
  reason (`IpEvolvedState.QuietEnd4`), also about a destination the host only takes in;
* `.routedRedirect4`: whole-datagram (`k = none`) or reassembled (`k = some k0`)
  IPv4 Redirect delivery over `hostConfigWithStatic`, admitting zero/broadcast
  default routers and nonempty owed-frame eviction rerouting across distinct static
  routes. `taken` names the addresses it counts though the host only takes them in;
* `.inHost`: the event `ev` at `now` is about a datagram the host sends to itself, which crosses no link
  (`IpEvolvedState.InsideStep`). The layer above sees it as any other; the link is given nothing and brings nothing.
  `taken` names the address it counts though the host only takes it in. -/
inductive IpNativeRoutedEv : Type where
  | evolved (ev : IpEvolvedEv)
  | orderedExpire4 (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
  | routedRedirect4 (now : Nat) (k : Option Key) (p : List UInt8)
      (link : StackBoundary.LinkCast) (act : Icmp4Action) (sg : Option U32) (taken : RedirectTaking := {})
  | inHost (now : Nat) (ev : Whole.Ev) (taken : TakenAddress := {})

def ipNativeRoutedBelow (c₀ : Config) : IpNativeRoutedEv → List Whole.Below
  | .evolved ev => ipEvolvedBelow c₀ ev
  | .orderedExpire4 .. | .inHost .. => []
  | .routedRedirect4 _ none p link _ _ _ => [.input (.ipv4 p link)]
  | .routedRedirect4 _ (some _) _ _ _ _ _ => []

def ipNativeRoutedAbove (c₀ : Config) : IpNativeRoutedEv → List Whole.FromTransport
  | .evolved ev => ipEvolvedAbove c₀ ev
  | .inHost _ ev _ => ipEvolvedAbove c₀ (.normal ev)
  | .orderedExpire4 .. | .routedRedirect4 .. => []

def ipNativeRoutedUp (c₀ : Config) : IpNativeRoutedEv → List Whole.Up
  | .evolved ev => ipEvolvedUp c₀ ev
  | .inHost _ ev _ => ipEvolvedUp c₀ (.normal ev)
  | .orderedExpire4 .. | .routedRedirect4 .. => []

def ipNativeRoutedDown (c₀ : Config) : IpNativeRoutedEv → List Whole.Down
  | .evolved ev => ipEvolvedDown c₀ ev
  | .orderedExpire4 .. | .routedRedirect4 .. | .inHost .. => []

def ipNativeRoutedTime (c₀ : Config) : IpNativeRoutedEv → Option Nat
  | .evolved ev => ipEvolvedTime c₀ ev
  | .orderedExpire4 now _ _ => some now
  | .routedRedirect4 now .. | .inHost now .. => some now

/-- The end of an IPv4 reassembly at its deadline. A fragment event that finds the reassembly
past its deadline is none: it reads the deadline itself. -/
def endsReasm4 : Whole.Ev → Bool
  | .expireReasm4 .. => true
  | _ => false

/-- The end of an IPv4 reassembly by the evolved rule, about no address taken in. The routed rule
ends one by `.orderedExpire4` instead. -/
def IpEvolvedEv.byTimeout4 : IpEvolvedEv → Bool
  | .configuredExpire4 .. => true
  | .normal ev | .routed ev .. | .routedWrap4 ev .. | .routedWrap6 ev .. | .configuredReconfig6 ev .. => endsReasm4 ev
  | _ => false

/-- The end of an IPv4 reassembly about an address the host takes in names that address, its
router and an error the host may send. -/
def IpEvolvedEv.EndNamed (c₀ : Config) (st : IpEvolvedState) : IpEvolvedEv → Prop
  | .taken ev lookup address sg4 _ => st.NamesEnd4 c₀ ev lookup address sg4
  | _ => True

/-- The steps of `evolved` for routed native IP states: an `.evolved` event steps as there, but the
evolved rule ends no IPv4 reassembly, and an end about an address taken in is only as `EndNamed`
says. The other events have rules of their own. -/
def RoutedOver (evolved : IpEvolvedState → IpEvolvedEv → IpEvolvedState → Prop)
    (c₀ : Config)
    (st : IpEvolvedState) : IpNativeRoutedEv → IpEvolvedState → Prop
  | .evolved ev, st' => evolved st ev st' ∧ ev.byTimeout4 = false ∧ ev.EndNamed c₀ st
  | .orderedExpire4 now k owe, st' =>
      let cfg := st.hostConfig c₀
      ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧
        r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
        ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.messages ∨
            ∃ z, r.zero = some z ∧ st.QuietEnd4 c₀ now z)) ∨
         (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.messages < st.q.ring ∧
            cfg.local4 (destination4 z.header) = true ∧
            OrderedExpire4ReplyOk c₀ cfg st.tried4 st.routes6 st.q.paths now z owe)) ∧
        st' = { st with q := { st.q with
          owed := st.q.owed ++ owe
          reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | .routedRedirect4 now none p link act sg taken, st' =>
      let cfg := st.hostConfig c₀
      let cfgAsked := hostConfigTaking (hostConfigWithStatic cfg sg none) taken.asked
      FictionetSpec.Ip.v4Protocol p = 1 ∧
      Accepted4 cfgAsked p link ipChoices.timestampOption ∧ SourceRouteAllowed4 ipChoices p ∧
      RecvIcmp4 cfgAsked p link .none ipChoices.timestampOption ∧
      (∀ gw, sg = some gw → ∃ dst, LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst now (some gw.bv)) ∧
      ∃ paths' owed',
        RedirectAnswer4 c₀ st now p link act sg taken paths' ∧
        RedirectRerouted4 c₀ st now paths' st.q.owed owed' ∧
        (∀ e ∈ paths'.routes, e.key.ipv6 = true → e ∈ st.q.paths.routes) ∧
        st' = { st with q := { st.q with paths := paths', owed := owed' } }
  | .routedRedirect4 now (some k) p link act sg taken, st' =>
      let cfg := st.hostConfig c₀
      let cfgAsked := hostConfigTaking (hostConfigWithStatic cfg sg none) taken.asked
      ∃ r n z body code paths' owed',
        (k, r) ∈ st.q.reasm ∧ (∃ s d pr i, k = .v4 s d pr i) ∧ Finished r n z ∧
        FitsReassembly4 cfg st.q.reassembly_data4 z.header.length n ∧
        Reassembles r.fragments n body ∧ ReassemblyEcn r.fragments code ∧
        p = reassembledEcn4 z.header n code ++ body ∧ (link != .unicast) = z.linkGroup ∧
        FictionetSpec.Ip.v4Protocol p = 1 ∧
        Accepted4 cfgAsked p link ipChoices.timestampOption ∧
        RecvIcmp4 cfgAsked p link .none ipChoices.timestampOption ∧
        (∀ gw, sg = some gw → ∃ dst, LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst now (some gw.bv)) ∧
        RedirectAnswer4 c₀ st now p link act sg taken paths' ∧
        RedirectRerouted4 c₀ st now paths' st.q.owed owed' ∧
        (∀ e ∈ paths'.routes, e.key.ipv6 = true → e ∈ st.q.paths.routes) ∧
        st' = { st with q := { st.q with
          paths := paths', owed := owed'
          reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } }
  | .inHost now ev taken, st' => st.InsideStep c₀ now ev taken st'

/-- Exact operative transition relation for routed native IP states: the routed events over
`IpEvolvedStep`. -/
def IpNativeRoutedStep (c₀ : Config) : IpEvolvedState → IpNativeRoutedEv → IpEvolvedState → Prop :=
  RoutedOver (IpEvolvedStep c₀) c₀

abbrev IpNativeRoutedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (l : List IpNativeRoutedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpNativeRoutedStep c₀) l st

def RoutedOnTimeLog (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (log : List IpNativeRoutedEv) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post →
    IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ pre st →
    ipNativeRoutedTime c₀ e = some t → ¬ st.q.Overdue t

/-- Routed native IP RFC over the exact same `Whole` boundary types and
`RfcFormIpReading.ipReading` as `ipNativeEvolvedRfc`. It has no rule on the IPv4
Identifications: `ipNativeRoutedRfc` has it. -/
def ipNativeRoutedRfcAnyIds4 (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) :
    Machines.Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let base := Machines.Rfc.ofSteps
    (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (IpNativeRoutedStep c₀)
    (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    (ipNativeRoutedBelow c₀) (ipNativeRoutedAbove c₀) (ipNativeRoutedUp c₀)
    (ipNativeRoutedDown c₀) (ipNativeRoutedTime c₀)
  { base with
    Finished := fun log => base.Finished log ∧ RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ log
    controlOnly := fun log b => ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st →
      st.ControlOnlyAt c₀ (base.latest log) b }

/-- The latest time of a log depends on nothing of the rules but the times of the events. -/
theorem latest_of_time {E B U W D : Type} {r r' : Machines.Rfc E B U W D} (same : r.time = r'.time)
    (log : List E) : r.latest log = r'.latest log := by
  induction log with
  | nil => rfl
  | cons _ _ ih => simp only [Machines.Rfc.latest, same, ih]

/-- What `controlOnly` asks of a log, at the latest time of that log. -/
theorem ipNativeRouted_controlOnly {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {b : Whole.Below} :
    (ipNativeRoutedRfcAnyIds4 c₀ e4₀ g4 g6 six₀).controlOnly log b ↔ ∀ st, IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st →
      st.ControlOnlyAt c₀ ((ipNativeRoutedRfcAnyIds4 c₀ e4₀ g4 g6 six₀).latest log) b :=
  forall_congr' fun st => Iff.of_eq (congrArg (fun t => _ → st.ControlOnlyAt c₀ t b) (latest_of_time (by rfl) log))

end IpLayerTop
