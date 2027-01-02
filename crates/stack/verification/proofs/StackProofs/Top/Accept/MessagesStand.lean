import StackProofs.Top.Accept.AnswersSince
import StackProofs.Top.Accept.ChangedHeld
import StackProofs.Top.Accept.MessagesCounted
import StackProofs.Top.Accept.NoSockets

/-! # What the answers of the polls need to stand between two calls

`MessagesStand` holds of a made network, every public call keeps it (`MessagesStand.step`), and it does not read the device. Its field
`since` says which answers IP owes after the polls since it owed nothing.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerQueue (Owes)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {s : Settings} {g : Program} {m : PublicModel p}

/-- IP owes the messages `left`, and it and Link have no report. -/
structure OwesOnly {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory} (left : List StackBoundary.Frame)
    (stack : stackOn! lm im) : Prop where
  silent : stack.link.owed_up_len = 0#usize
  quiet : stack.ip.host.reports.len = 0#usize
  owes : Owes (StackEffect.Tx.ipMem im) stack.ip.host.icmp left

structure MessagesStand (s : Settings) (state : p.State) (m : PublicModel p) (g : Program) : Prop where
  /-- IP started with places for four owed messages at least. -/
  ring : ∀ q, m.base.ipStart q → 4 ≤ q.ring
  changed : ChangedHeld state.ifaceState g
  frames : FramesHeld state g
  places : PlacesGiven g
  /-- While only plain packets came, IP owes the answers that did not go, and TCP no reset if the program never had a socket. -/
  since : ∀ polls, g.since = some polls → PlainPolls s g (g.addrs false) (g.got.map (·.2)) polls →
    ∃ asked gone left, AnsweredSince g (g.addrs false) g.now polls asked gone left state.ifaceState.stack.own_last ∧
      OwesOnly left state.ifaceState.stack ∧
      (g.tcpRows = [] → g.udpRows = [] → state.sockets.tcp.host.owed_len = 0#usize)

theorem MessagesStand.start {state : p.State} (start : PublicNetStart p state) (made : p.InitialModel start m)
    (since : g.since = none) (got : g.got = []) (places : PlacesGiven g) : MessagesStand s state m g where
  ring q is := by have := made.ring q is; have := start.waiting; omega
  changed := .start start since
  frames := .start start got
  places
  since _ some_ := by cases since.symm.trans some_

/-- It does not read the device: it moves to any device of any type. -/
theorem MessagesStand.on {state : p.State} (stand : MessagesStand s state m g) {D : Type} (driver : device.Device D)
    (device : D) : MessagesStand (p := p.on driver) s ⟨state.ifaceState, device, state.sockets⟩ (modelOn m driver) g :=
  { stand with changed := { stand.changed with } }

/-- And back to the device type of the profile. -/
theorem MessagesStand.back {D : Type} {driver : device.Device D} {state : (p.on driver).State}
    {m : PublicModel (p.on driver)} (stand : MessagesStand s state m g) (device : p.D) :
    MessagesStand (p := p) s ⟨state.ifaceState, device, state.sockets⟩ (modelBack m) g :=
  { stand with changed := { stand.changed with } }

#print axioms MessagesStand.start
#print axioms MessagesStand.on
#print axioms MessagesStand.back

end StackAccept
