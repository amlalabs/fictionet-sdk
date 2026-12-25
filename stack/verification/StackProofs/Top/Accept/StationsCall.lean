import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.NamedHeld
import StackProofs.Top.Accept.StationsOwnFrame
import StackProofs.Top.Accept.StationsRedirect
import StackProofs.Top.Accept.StationsRows
import StackProofs.Top.Accept.StationsSettings
import StackProofs.Top.Accept.StationsTransportFrame
import StackProofs.Top.Accept.StepsWrote
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # The stations of the frames of a call

A frame that a call writes is of a lower step or of a step of a transport, and each such step sends its frame to the
right station (`LowerProduced.station`, `TransportFrame.station`): `CallRan.station`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip (v4Src)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- A step that wrote is a lower step or a step of a transport. -/
private theorem WroteBy.lower_or_turn {now : time.Instant} {kind : IpStepKind p.TransportTurn} {by_ : IpCallAt p.R p.MB}
    {write : DeviceTransmitFrame p.D} (wrote : WroteBy p now (kind, by_) write) :
    (∃ turn went, kind = .lower turn ∧
      LowerProduced turn.iface.stack turn.nextIface.stack now [by_] went [.wrote now write]) ∨
        ∃ turn, kind.turn = some turn := by
  obtain ⟨-, _, _, _, made⟩ := wrote
  cases made with
  | lower _ _ made => exact .inl ⟨_, _, rfl, made⟩
  | transport made => cases made <;> exact .inr ⟨_, rfl⟩

/-- At each step that can write, the stack has the settings of the program. -/
theorem CallRan.settings (c : CallRan o s n call m next seen entries calls items g r step) {turn : p.TransportTurn}
    (starts : TurnStarts after.ifaceState turn) {dev : p.D} {at_ : PublicModel p}
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ at_) :
    HasSettings turn.iface.stack (heldBy step.addressing false) g.routes := by
  have given := (PublicCall.given_after call).2
  have changed := PublicCall.changed_after call c.stood.with_.reached
  rw [starts.settled] at changed
  have same : after.ifaceState.cx.given_routes.list = g.routes := by
    rw [given, ← c.stood.settings.held.given.routes]
    split <;> simp_all
  have context : turn.iface.cx = after.ifaceState.cx := congrArg (·.1) starts.apart
  have clear : turn.iface.changed = false := (congrArg (·.2.1) starts.apart).trans starts.settled
  have has := reached.lower.hasSettings clear
  rwa [context, same, ← c.ran.shown.addressing_eq] at has

/-- **On Ethernet, with no Redirect, an IPv4 frame that a call writes from an address of the interface goes to the right
station.** `owes`: at each step that can write, an IPv4 message in IP's ring from an address of the
interface has the hop the routes gave. -/
theorem CallRan.station (c : CallRan o s n call m next seen entries calls items g r step) (named : NamedHeld m g)
    (ethernet : s.medium = .Ethernet)
    (plain : ∀ f ∈ g.got.map Prod.snd ++ step.read, ¬ Redirects f)
    (owes : ∀ {turn : p.TransportTurn} {dev : p.D} {part : List (PublicObservation p)} {at_ : PublicModel p},
      TurnStarts after.ifaceState turn → part <+: seen → m.Follows part at_ →
      PublicReached p ⟨turn.iface, dev, turn.sockets⟩ at_ →
      ∀ {plan ready}, tx.Stack.prepare_lower turn.iface.stack = ok (some (.Ip plan), ready) →
        ∃ owed, IpLayerQueue.Owes (StackEffect.Tx.ipMem p.R p.MB) ready.ip.host.icmp owed ∧
          ∀ f ∈ owed, f.nextHop.length = 4 → 20 ≤ f.bytes.length ∧
            (v4Src f.bytes ∈ (heldBy step.addressing false).map Prod.fst →
              ∃ made, OwedRight g step (liveAddrs4 turn.iface.stack.ip) f made))
    {frame : List U8} (wrote : frame ∈ step.wrote) (ipv4 : word frame 12 = 0x0800)
    (own : long frame 26 ∈ (heldBy step.addressing false).map Prod.fst) : RightStation g step frame := by
  obtain ⟨rows, listed, steps⟩ := c.ordered.valid.ipSteps
  obtain ⟨⟨_, made⟩, writing, _, _, by_, rfl⟩ := LinkMtu.forall₂_mem_left (steps_wrote listed c.ran).flip wrote
  obtain ⟨row, inside, rfl⟩ := row_of_writing writing
  obtain ⟨stands, part, first, follows⟩ := rows_stand steps.models row inside
  have limit := c.stood.settings.held.limit
  have medium : row.before.base.medium = .Ethernet := by
    rw [follows.base, ← c.stood.with_.holds.medium]; exact ethernet
  have heard {turn : p.TransportTurn} (states : row.step.kind.states = some turn) {pair : Nat × List U8}
      (there : LinkLayerForm.Named row.before.linkLog row.before.linkEvents pair) :
      pair ∈ g.named ++ (g.got.map Prod.snd ++ step.read).filterMap claims := by
    refine (named.inside c.ordered c.low c.ran limit first follows there).resolve_left ?_
    rintro ⟨_, _, taught, -⟩
    cases call <;> cases c.ran.shown.said.symm.trans taught
    have is := List.mem_map_of_mem (f := (·.step)) inside
    rw [show rows.map (·.step) = _ from listed, List.mem_singleton] at is
    rw [is] at states; cases states
  rcases WroteBy.lower_or_turn by_ with ⟨turn, _, kind, made⟩ | ⟨turn, kind⟩
  · have states : row.step.kind.states = some turn := by rw [kind]; rfl
    have starts := listed.turn_starts (List.mem_map_of_mem inside) states
    obtain ⟨_, at_⟩ := stands.starts turn states
    exact LowerProduced.station made (by simp [ipCallsWriting, by_.1]) at_.lower.called
      (at_.lower.medium.trans medium) (c.settings starts at_)
      (fun _ member live => heard states (at_.row_named medium member live)) (owes starts first follows at_) ipv4 own
      c.stood.settings.held.given.single
  · have states := IpStepKind.states_of_turn kind
    obtain ⟨_, _, _, _, -, frame⟩ := stands.frame kind by_
    obtain ⟨_, at_⟩ := stands.starts turn states
    obtain ⟨-, clock, link, -⟩ := stands.transport turn kind
    have starts := listed.turn_starts (List.mem_map_of_mem inside) states
    obtain ⟨_, called⟩ := at_.lower.called.told
    obtain ⟨_, clocked, now, -⟩ := c.ran.shown.device
    obtain rfl : after.ifaceState.now = _ := Library.ok_inj clocked
    have ticks := StackAcceptJoin.last_now_eq_msOf at_.lower.maxTime at_.lower.timeRead
    rw [show turn.iface.now = after.ifaceState.now from congrArg (·.2.2) starts.apart, ← now] at ticks
    have soon : step.now.toNat / 1000 < U64.max - 1 := by rw [now]; scalar_tac
    rw [msOf, Nat.min_eq_left soon.le] at ticks
    rw [row.before.base.linkRel, medium] at link
    exact frame.station at_ (at_.lower.medium.trans medium)
      (PublicReached.no_redirect at_ medium fun _ there =>
        plain _ (named.came_inside c.ordered c.ran limit first follows there))
      clock.1 (c.settings starts at_) ticks (by omega) called
      (fun _ member live => heard states (row_named link member live)) ipv4 own c.stood.settings.held.given.single

#print axioms CallRan.station

end StackAccept
