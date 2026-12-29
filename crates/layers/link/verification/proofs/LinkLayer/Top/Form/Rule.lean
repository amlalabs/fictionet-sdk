import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.Station

/-! # The link layer's form with its settings

`linkConfigRfc`: the events of `Link.Calls.rfc` under the settings in force, and one
event for each setting the caller changes: an IPv4 address, the directed
broadcasts, an IPv6 address, the station's address, an ARP pair it teaches. A
setting event takes nothing from a neighbour and gives it nothing. -/

open Aeneas Aeneas.Std
open LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

/-- Evolving Link RFC state: the settings that move, the live IPv4 directed
broadcast list and the station's address, with the `_root_.Link.Calls.State`. -/
structure LinkConfigState where
  broadcasts : List _root_.Link.Bytes
  address : LinkStationAddress
  state : _root_.Link.Calls.State

/-- Effective Link configuration at evolving state `cs`. -/
def effectiveConfig (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) :
    _root_.Link.Calls.Config :=
  withBroadcasts (withStation c₀ cs.address) cs.broadcasts

theorem withBroadcasts_self (c₀ : _root_.Link.Calls.Config) :
    withBroadcasts c₀ c₀.station.ipv4Broadcasts = c₀ := by
  cases c₀; simp [withBroadcasts]

theorem effectiveConfig_start (c₀ : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) :
    effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ = c₀ :=
  withBroadcasts_self c₀

/-- Initial evolving Link state for base configuration `c₀`. -/
def linkConfigInit (c₀ : _root_.Link.Calls.Config) : LinkConfigState :=
  ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, _root_.Link.Calls.State.initial c₀⟩

/-- Events of the evolving Link RFC: normal `_root_.Link.Calls.Ev` steps under
the current settings, plus silent direct configuration operations (`address4`,
`set_ipv4_broadcasts`, `request6`, the station address setter, an ARP pair the
caller teaches) emitting zero Link-to-IP records. -/
inductive LinkConfigEv where
  | normal (ev : _root_.Link.Calls.Ev)
  | directAddress4 (rq : StackBoundary.Address4Request)
  | directSetIpv4Broadcasts (broadcasts : List _root_.Link.Bytes)
  | directRequest6 (t : Nat) (rq : StackBoundary.AddressRequest)
      (own' : List _root_.Link.Nd.Host.OwnAddress)
      (reports : List StackBoundary.AddressReport)
  | directSetAddress (address : LinkStationAddress)
  | directLearn4 (address : U32) (mac : Std.Array U8 6#usize) (clock : U64)

/-- Step relation of the evolving Link RFC: every `.normal` event runs under
`effectiveConfig c₀ cs`, preserving per-event station facts. -/
def LinkConfigStep (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) :
    LinkConfigEv → LinkConfigState → Prop
  | .normal ev, cs' =>
      _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state ev cs'.state ∧
      cs'.broadcasts = cs.broadcasts ∧ cs'.address = cs.address
  | .directAddress4 rq, cs' =>
      _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.address4 rq) cs'.state ∧
      cs'.broadcasts = cs.broadcasts ∧ cs'.address = cs.address
  | .directSetIpv4Broadcasts bs, cs' =>
      cs' = { cs with broadcasts := bs, state := filterBroadcastArp (withBroadcasts c₀ bs) cs.state }
  | .directRequest6 t rq own' reports, cs' =>
      _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.request t rq own' reports) cs'.state ∧
      cs'.broadcasts = cs.broadcasts ∧ cs'.address = cs.address
  | .directSetAddress address, cs' =>
      cs' = { cs with address, state := readdressed address.hw cs.state }
  | .directLearn4 address mac clock, cs' =>
      clock.val = cs.state.arp.clock ∧ cs' = { cs with state := taughtState cs.state address mac clock }

/-- Evolving Link `Machines.Rfc`: normal events keep exact `_root_.Link.Calls.rfc`
projections; direct configuration events emit zero Link-to-IP boundary items. -/
def linkConfigRfc (c₀ : _root_.Link.Calls.Config) :
    Machines.Rfc LinkConfigEv
      _root_.Link.Calls.Below _root_.Link.Calls.Up
      _root_.Link.Calls.Above _root_.Link.Calls.Down :=
  Machines.Rfc.ofSteps
    (fun cs => cs = linkConfigInit c₀)
    (LinkConfigStep c₀)
    (fun cs => _root_.Link.Calls.Done (effectiveConfig c₀ cs) cs.state)
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).below ev | _ => [])
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).above ev | _ => [])
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).up ev | _ => [])
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).down ev | _ => [])
    (fun
      | .normal ev => (_root_.Link.Calls.rfc c₀).time ev
      | .directRequest6 t _ _ _ => some t
      | _ => none)
    (controlOnly := fun _ b => (_root_.Link.Calls.rfc c₀).controlOnly [] b)
    (Defers := fun e => ∃ t, e = .normal (.deferred t))
    (Waits := fun d e => match d, e with
      | .normal d', .normal e' => (_root_.Link.Calls.rfc c₀).Waits d' e'
      | _, _ => False)
    (Due := fun log t => ∃ cs, Machines.Rfc.Runs (fun cs => cs = linkConfigInit c₀) (LinkConfigStep c₀) log cs ∧
      cs.state.SolicitationOwed t)

/-- The station's address after the events `l`. -/
def linkAddress (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) : LinkStationAddress :=
  l.foldl (fun now ev => match ev with
    | .directSetAddress address => address
    | _ => now) (.ofConfig c₀)

end LinkLayerForm
