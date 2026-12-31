import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.LastNow
import StackProofs.Top.Accept.NamedHeld
import StackProofs.Top.Accept.NamedHeldStart
import StackProofs.Top.Accept.PacketsCame
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.SettingClocks
import StackProofs.Top.Accept.StationsFront
import StackProofs.Acceptance.NotAlone
import StackProofs.Acceptance.NotAsked

/-! # What the stations of the frames need to stand between two calls

`StationsStand` holds of a made network, every public call keeps it, and it does not read the device. Inside a call
the ledger with the frames the call read has the packets that came until then (`StationsStand.came_inside`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop StackGlue.Poll
open Machines.Calls (tookBelow)
open RfcFormIpReading (ipReading)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {g told : Program} {m next inside : PublicModel p}

structure StationsStand (state : p.State) (m : PublicModel p) (g : Program) : Prop where
  named : NamedHeld m g
  past : ∀ x ∈ g.got, x.1 ≤ g.now
  came : m.base.medium = .Ethernet → CameBy m.base.ipCfg m.ipLog g.got
  /-- No change of the settings had a clock ahead of the stack. -/
  clocks : ∀ e ∈ m.ipLog, ∀ t, e.settingClock = some t → t.val ≤ state.ifaceState.stack.last_now.val
  /-- A frame that went carried the last message of IP's own. -/
  left : m.base.medium = .Ethernet →
    LastLeft (g.named ++ (g.got.map Prod.snd).filterMap claims) (g.sent.map Prod.snd) (lastOwn m.ipLog)

theorem StationsStand.start {state : p.State} {start : PublicNetStart p state} (made : p.InitialModel start m)
    (got : g.got = []) : StationsStand state m g where
  named := .start made g
  past := by simp [got]
  came _ := by simp [CameBy, made.ipLog]
  clocks := by simp [made.ipLog]
  left _ := by simp [made.ipLog, LastLeft, lastOwn, lastIcmp4, ipOwedOutputs]

variable {before after : p.State} {call : PublicCall p before after} {seen part : List (PublicObservation p)}
  {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)} {made : Step}

/-- The clock of a step in milliseconds is far from the last that fits. -/
theorem StepOf.ms (shown : StepOf call made) : made.now.toNat / 1000 < U64.max - 1 ∧ msOf made.now = made.now.toNat / 1000 := by
  have soon : made.now.toNat / 1000 < U64.max - 1 := by rw [shown.clock_after]; scalar_tac
  exact ⟨soon, Nat.min_eq_left soon.le⟩

/-- **By the end of a first part of the call** the ledger with the frames read has the packets that came. `es` is
what IP does next at the time of the step, with no new packet. -/
theorem StationsStand.came_inside (stand : StationsStand before m g) (clock : Clocked g made)
    (limit : g.limit = before.ifaceState.stack.link.receive_limit) (ordered : call.Ordered m next seen entries calls)
    (ran : RunStepOf call made) (times : ∀ e ∈ PublicObservation.ipSteps seen, ∀ t,
      ipNativeRoutedTime m.base.ipCfg e = some t → t = msOf made.now)
    (first : part <+: seen) (follows : m.Follows part inside) {state : p.State} (there : PublicReached p state inside)
    (ethernet : m.base.medium = .Ethernet) {es : List IpNativeRoutedEv}
    (more : ∀ e ∈ es, ∀ t, ipNativeRoutedTime m.base.ipCfg e = some t → t = msOf made.now)
    (kept : (inside.ipLog ++ es).flatMap (ipNativeRoutedBelow m.base.ipCfg) = tookBelow ipReading [] inside.ipEvents) :
    CameBy m.base.ipCfg (inside.ipLog ++ es) (g.got ++ made.read.map (made.now, ·)) := by
  rw [follows.ipLog, List.append_assoc] at kept ⊢
  refine (stand.came ethernet).grow (List.subset_append_left _ _) (T := msOf made.now) (fun e inside => ?_) ?_
  · exact (List.mem_append.mp inside).elim (fun here => times e ((first.filterMap _).subset here)) (more e)
  rintro _ ⟨link, came⟩
  rw [kept] at came
  obtain ⟨_, _, packet, rfl⟩ := mem_tookBelow_ipv4 [] _ came
  obtain ⟨frame, taken, carries⟩ := there.ipv4_came (follows.base ▸ ethernet) packet
  rw [ran.shown.ms.2]
  rcases List.mem_append.mp (stand.named.came_inside ordered ran limit first follows taken) with old | new
  · obtain ⟨x, had, same⟩ := List.mem_map.mp old
    have := (stand.past x had).trans clock.after
    exact ⟨x, List.mem_append_left _ had, same ▸ carries, by omega⟩
  · exact ⟨(made.now, _), List.mem_append_right _ (List.mem_map_of_mem new), carries, le_rfl⟩

theorem StationsStand.step {o : Offsets} {s : Settings} {r r' more : Records} {tcpNow : Nat}
    (stand : StationsStand before m g) (reached : PublicReached p before m) (clock : Clocked g made)
    (limit : g.limit = before.ifaceState.stack.link.receive_limit) (ordered : call.Ordered m next seen entries calls)
    (there : PublicReached p after next) (low : call.LowerShown seen) (ran : RunStepOf call made)
    (times : ∀ e ∈ PublicObservation.ipSteps seen, ∀ t, ipNativeRoutedTime m.base.ipCfg e = some t → t = msOf made.now)
    (tells : TellsOne o s r more g told made)
    (left : m.base.medium = .Ethernet → LastLeft (toldBy g made) (g.sent.map Prod.snd ++ made.wrote) (lastOwn next.ipLog)) :
    StationsStand after next (told.after o s made r' more tcpNow) := by
  have follows := ordered.valid.follows
  have got : (told.after o s made r' more tcpNow).got = g.got ++ made.read.map (made.now, ·) := by
    simp only [Program.after, tells.got]
  constructor
  case named => exact stand.named.step ordered low ran limit tells
  case past =>
    rw [got]
    intro x inside
    rcases List.mem_append.mp inside with old | new
    · exact (stand.past x old).trans clock.after
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp new
      exact le_rfl
  case came =>
    intro ethernet
    obtain ⟨⟨_, _, _, _, _, _, at_⟩, -⟩ := there.ipRel
    have kept := at_.kept.below
    rw [follows.base] at ethernet kept
    rw [got, follows.base, ← List.append_nil next.ipLog]
    exact stand.came_inside clock limit ordered ran times (List.prefix_refl _) follows there ethernet
      (fun _ none_ => nomatch none_) (by rw [List.append_nil]; exact kept)
  case clocks =>
    rw [follows.ipLog]
    intro e inside t is
    rcases List.mem_append.mp inside with old | new
    · exact (stand.clocks e old t is).trans (StackAcceptJoin.last_now_grows reached call)
    · exact setting_clock_le reached low new is
  case left =>
    intro ethernet
    rw [got]
    simp only [Program.after, tells.sent, tells.named, List.map_append, List.map_map, Function.comp_def, List.map_id']
    refine (left (follows.base ▸ ethernet)).mono
        (List.append_subset.mpr ⟨fun pair there => List.mem_append_left _ ?_, List.subset_append_right _ _⟩)
    split <;> simp [there]

/-- It does not read the device: it moves to any device of any type. -/
theorem StationsStand.on {state : p.State} (stand : StationsStand state m g) {D : Type} (driver : device.Device D)
    (device : D) : StationsStand (p := p.on driver) ⟨state.ifaceState, device, state.sockets⟩ (modelOn m driver) g :=
  { stand with named := { stand.named with } }

/-- And back to the device type of the profile. -/
theorem StationsStand.back {D : Type} {driver : device.Device D} {state : (p.on driver).State}
    {m : PublicModel (p.on driver)} (stand : StationsStand state m g) (device : p.D) :
    StationsStand (p := p) ⟨state.ifaceState, device, state.sockets⟩ (modelBack m) g :=
  { stand with named := { stand.named with } }

#print axioms StationsStand.came_inside
#print axioms StationsStand.step

end StackAccept
