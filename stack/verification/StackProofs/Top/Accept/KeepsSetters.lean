import StackProofs.Top.Accept.GivenOfHeld
import StackProofs.Top.Accept.ProgramOfRecords
import StackProofs.Top.Accept.StandsStep

/-! # The step law for the calls that set the interface, and for `drawPort`

`KeepsProgram` for `setRoutes`, `setAnyIp`, the four group calls, `setReassemblyTimeout`,
`setReceiveLimit`, `setHardwareAddr` and `drawPort`. None of them touches the socket set, and the step
their code made (`PublicCall.Saw`) shows nothing of TCP and UDP. What the program set is held after every
call (`SettingsHeld.step`); the sockets' part comes from `ProgramOf.frame`. The native runs are
`stack/tests/accept_interface.rs`.

NOT PROVED: `setIpAddrs`, `learnNeighbour4` and `syncSockets`, for which `Saw` has no case yet.

Ten of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {call : PublicCall p before after}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- The calls that set the interface alone. -/
def setsInterface : ProgramCall → Bool
  | .addresses .. | .routes .. | .anyIp .. | .group .. | .reassemblyTimeout .. | .receiveLimit .. | .hardware .. => true
  | _ => false

/-- A step that shows nothing of TCP and UDP. -/
structure QuietTransports (seen : List (PublicObservation p)) : Prop where
  tcpSteps : PublicObservation.tcpSteps seen = []
  tcps : PublicObservation.tcps seen = []
  udpSteps : PublicObservation.udpSteps seen = []
  udps : PublicObservation.udps seen = []
  udpEnds : PublicObservation.udpEnds seen = []

private theorem quiet_of_setting (named : call.SettingOf m next seen) : QuietTransports seen := by
  cases call <;> first
    | exact (named : False).elim
    | (obtain ⟨_, rfl⟩ := named
       constructor <;> simp [configurationSeen, lowerSeen, PublicObservation.tcpSteps, PublicObservation.tcps,
         PublicObservation.udpSteps, PublicObservation.udps, PublicObservation.udpEnds, List.filterMap_append,
         List.filterMap_map])
    | (rcases named with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- What the code of a call that sets the interface shows of TCP and UDP: nothing. -/
private theorem quiet_of_saw (sets : setsInterface (shownBy call) = true) (saw : call.Saw m next seen) :
    QuietTransports seen := by
  have noPoll : call.isPoll = false := by cases call <;> first | rfl | exact nomatch sets
  rcases saw.cases noPoll with ⟨_, rfl, _⟩ | ⟨_, _, named, _⟩ | ⟨_, named, _⟩ | named | named
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases call <;> first | exact (named : False).elim | exact nomatch sets
  · cases call <;> first | exact (named : False).elim | exact nomatch sets
  · exact quiet_of_setting named
  · cases call <;> first | exact (named : False).elim | exact nomatch sets

/-- The frame of a call on the interface that leaves the socket set and shows nothing of TCP and UDP. -/
private theorem keeps_interface {g told : Program} {r : Records} {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (shown : StepOf call step) (quiet : QuietTransports seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) (sockets : after.sockets = before.sockets) (noFrame : step.read = [])
    (onIface : onInterface step.call = true) (unpolled : polls step.call = false) (noPoll : step.noPoll)
    (settled : ∀ polled,
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).settledAt = some polled →
      polled = after.ifaceState.now.micros.val ∧
      ∀ wake, PublicWakeSelected p.tcp p.udp after.ifaceState after.sockets wake →
        after.ifaceState.stack.last_now.val < wake.val) :
    ProgramOf o s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have held : SettingsHeld after
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow) :=
    .step stands.reached stands.settings shown tells
  obtain rfl := no_items read quiet.udps
  obtain rfl : g = told := (tells.2.2 onIface).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  obtain ⟨now, ran, at_, _⟩ := shown.device
  have same := Program.after_sockets o s g step (r.and (recordsSeen seen [])) (recordsSeen seen []) g.tcpNow
    noPoll noFrame quiet.tcps rfl
  refine (stands.program.frame sockets same held.limit held.anyIp ⟨now, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    held.givenOf (by rw [sockets]; exact stands.program.tcpNow) settled).same_transports ?_ ?_ ?_ ?_ ?_ <;>
    simp [Records.and, recordsSeen, quiet.tcpSteps, quiet.tcps, quiet.udpSteps, quiet.udpEnds]

/-- A call that sets the interface and leaves the socket set. -/
private theorem keeps_setting (sets : setsInterface (shownBy call) = true) (sockets : after.sockets = before.sockets) :
    KeepsProgram o s call := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  have quiet := quiet_of_saw sets saw
  have noFrame : step.read = [] := by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    cases call <;> first | exact onDevice.1 | exact nomatch sets
  rw [← shown.said] at sets
  have call_ : onInterface step.call = true ∧ polls step.call = false ∧ step.noPoll := by
    unfold Step.noPoll
    generalize step.call = c at sets ⊢
    cases c <;> first | exact ⟨rfl, rfl, trivial⟩ | exact nomatch sets
  have unsettled : (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).settledAt =
      none := by
    simp only [Program.after]
    generalize step.call = c at sets ⊢
    cases c <;> first | rfl | exact nomatch sets
  exact keeps_interface stands shown quiet read tells clock sockets noFrame call_.1 call_.2.1 call_.2.2
    fun _ last => nomatch (unsettled.symm.trans last)

theorem keepsProgram_setRoutes (routes : Slice fictionet_layer_ip.given.GivenRoute) (answer : Bool) (next : p.Iface)
    (ran : iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setRoutes (p := p) (before := before) routes answer next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_setAnyIp (on : Bool) (next : Stack p.R p.MB)
    (ran : Stack.set_any_ip before.ifaceState.stack on = ok next) :
    KeepsProgram o s (PublicCall.setAnyIp (p := p) (before := before) on next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_joinGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.join_group4 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.joinGroup4 (p := p) (before := before) group answer next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_joinGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.join_group6 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.joinGroup6 (p := p) (before := before) group answer next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_leaveGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.leave_group4 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.leaveGroup4 (p := p) (before := before) group answer next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_leaveGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.leave_group6 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.leaveGroup6 (p := p) (before := before) group answer next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_setReassemblyTimeout (timeout : time.Duration) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.set_reassembly_timeout before.ifaceState.stack timeout = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setReassemblyTimeout (p := p) (before := before) timeout answer next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_setReceiveLimit (limit : Usize) (next : Stack p.R p.MB)
    (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    KeepsProgram o s (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_setHardwareAddr (address : Option (Std.Array U8 6#usize)) (answer : Bool)
    (next : Stack p.R p.MB) (ran : Stack.set_hardware_addr before.ifaceState.stack address = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setHardwareAddr (p := p) (before := before) address answer next ran) :=
  keeps_setting rfl rfl

theorem keepsProgram_drawPort (answer : U16) (next : iface.context.Context)
    (ran : iface.context.Context.draw_port before.ifaceState.cx = ok (answer, next)) :
    KeepsProgram o s (PublicCall.drawPort (p := p) (before := before) answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨rfl, -⟩ := saw.of_free rfl
  have said := shown.said
  have onIface : onInterface step.call = true := by rw [said]; rfl
  obtain ⟨_, _, _, onDevice⟩ := shown.device
  refine keeps_interface stands shown ⟨rfl, rfl, rfl, rfl, rfl⟩ read tells clock rfl onDevice.1 onIface
    (by rw [said]; rfl) (by simp [Step.noPoll, said, shownBy]) fun polled last => ?_
  obtain rfl : g = told := (tells.2.2 onIface).symm
  have last : g.settledAt = some polled := by simpa [Program.after, said, shownBy] using last
  obtain ⟨at_, wakes⟩ := stands.program.settled polled last
  exact ⟨at_, fun wake selected => wakes wake ⟨selected.layers⟩⟩

#print axioms keepsProgram_setRoutes
#print axioms keepsProgram_setAnyIp
#print axioms keepsProgram_joinGroup4
#print axioms keepsProgram_joinGroup6
#print axioms keepsProgram_leaveGroup4
#print axioms keepsProgram_leaveGroup6
#print axioms keepsProgram_setReassemblyTimeout
#print axioms keepsProgram_setReceiveLimit
#print axioms keepsProgram_setHardwareAddr
#print axioms keepsProgram_drawPort

end StackAccept
