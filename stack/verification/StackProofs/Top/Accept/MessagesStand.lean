import StackProofs.Top.Accept.ChangedHeld
import StackProofs.Top.Accept.MessagesBegin
import StackProofs.Top.Accept.MessagesCounted
import StackProofs.Top.Accept.NothingWaits
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.UdpPortsFree

/-! # What the answers of a poll need to stand between two calls

`MessagesStand` holds of a made network, every public call keeps it, and it does not read the device. With what the program knows (`ProgramOf`), an
idle program that saw no fragment is at rest (`MessagesStand.rested`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {g : Program} {m : PublicModel p}

structure MessagesStand (state : p.State) (m : PublicModel p) (g : Program) : Prop where
  /-- IP started with places for four owed messages. -/
  ring : ∀ q, m.base.ipStart q → q.ring = 4
  changed : ChangedHeld state.ifaceState g
  inForce : GivenInForce state.ifaceState
  frames : FramesHeld state g

theorem MessagesStand.start {state : p.State} (start : PublicNetStart p state) (made : p.InitialModel start m)
    (settled : g.settledAt = none) (idle : g.idle = false) (got : g.got = []) : MessagesStand state m g :=
  ⟨made.ring, .start start settled idle, .start start, .start start got⟩

theorem MessagesStand.step {before after : p.State} {next : PublicModel p} {call : PublicCall p before after}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    {o : Offsets} {s : Settings} {r r' more : Records} {told : Program} {step : Step} {tcpNow : Nat}
    (stand : MessagesStand before m g) (addresses : AddressesHeld before.ifaceState.cx) (reached : PublicReached p before m)
    (ordered : call.Ordered m next seen entries calls) (there : PublicReached p after next) (ran : RunStepOf call step)
    (tells : Tells o s r more g told step) : MessagesStand after next (told.after o s step r' more tcpNow) where
  ring := by rw [ordered.valid.follows.base]; exact stand.ring
  changed := stand.changed.step reached ran.shown tells
  inForce := stand.inForce.step addresses reached call
  frames := stand.frames.step reached ordered there ran tells

/-- It does not read the device: it moves to any device of any type. -/
theorem MessagesStand.on {state : p.State} (stand : MessagesStand state m g) {D : Type} (driver : device.Device D)
    (device : D) : MessagesStand (p := p.on driver) ⟨state.ifaceState, device, state.sockets⟩ (modelOn m driver) g :=
  { stand with changed := { stand.changed with } }

/-- And back to the device type of the profile. -/
theorem MessagesStand.back {D : Type} {driver : device.Device D} {state : (p.on driver).State}
    {m : PublicModel (p.on driver)} (stand : MessagesStand state m g) (device : p.D) :
    MessagesStand (p := p) ⟨state.ifaceState, device, state.sockets⟩ (modelBack m) g :=
  { stand with changed := { stand.changed with } }

/-- **An idle program that saw no fragment is at rest.** -/
theorem MessagesStand.rested {o : Offsets} {s : Settings} {state : p.State} {r : Records} (stand : MessagesStand state m g)
    (reached : PublicReached p state m) (program : ProgramOf o s state g r) (model : HoldsSettings s m)
    (table : TcpTableReady p.tcp state.sockets.tcp) (addresses : AddressesHeld state.ifaceState.cx)
    (given : GivenHeld state.ifaceState.cx g)
    (names : UdpNamesHeld state g)
    (bare : s.medium = .Ip) (idle : g.idle = true) (whole : ∀ f ∈ g.got, word f.2 6 % 16384 = 0) :
    Rested g (min g.limit.val s.mtu.val) state m := by
  have medium := model.medium.symm.trans bare
  have link := reached.lower.medium.trans medium
  have frames := stand.frames link
  have settledAt := stand.changed.idle idle
  obtain ⟨polled, settled⟩ := Option.ne_none_iff_exists'.mp settledAt
  obtain ⟨silent, owes⟩ := nothing_waits reached link table (program.settled polled settled).2
    (frames (List.forall_mem_map.mpr whole)).2.2
  exact ⟨reached, medium, stand.ring, stand.changed.settled settledAt, stand.inForce, addresses, given, frames, whole,
    by rw [← program.limit]; exact Nat.min_le_left _ _, fun _ => names.port_free, silent, owes⟩

#print axioms MessagesStand.start
#print axioms MessagesStand.step
#print axioms MessagesStand.on
#print axioms MessagesStand.back
#print axioms MessagesStand.rested

end StackAccept
