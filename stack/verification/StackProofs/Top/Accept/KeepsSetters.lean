import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Effect.GivenReads
import StackProofs.Effect.Stack.SetReceiveLimit

/-! # The step law for three calls on the interface

`KeepsProgram` for `setRoutes`, `setReceiveLimit` and `drawPort`. None of them touches the socket set.
Each proof names what the call changes of the receive limit, of `any_ip`, of what the program gave the
interface (`GivenOf`) and of the last poll, and takes the rest from `ProgramOf.frame`. The native run is
`stack/tests/accept_interface.rs`.

Three of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- `GivenOf` moves to an interface state that answers the same on groups, addresses and routes. -/
theorem GivenOf.of_reads {R MB : Usize} {face face' : iface.InterfaceOf R MB} {g : Program} (before : GivenOf face g)
    (joined4 : ∀ group, Stack.has_group4 face'.stack group = Stack.has_group4 face.stack group)
    (joined6 : ∀ group, Stack.has_group6 face'.stack group = Stack.has_group6 face.stack group)
    (asked : iface.InterfaceOf.ip_addrs face' = iface.InterfaceOf.ip_addrs face)
    (routes : iface.InterfaceOf.routes face' = iface.InterfaceOf.routes face) : GivenOf face' g where
  groups4 := by simpa only [joined4] using before.groups4
  groups6 := by simpa only [joined6] using before.groups6
  asked := by rw [asked]; exact before.asked
  routes := by rw [routes]; exact before.routes

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- The frame of a call on the interface that leaves the socket set and shows nothing: the interface's
parts are asked of the state after it. -/
private theorem keeps_interface {n : Nat} {m : PublicModel p} {g : Program} {r : Records} {step : Step}
    {after : p.State} {call : PublicCall p before after} (stands : StandsWith o s n before m g r)
    (shown : StepOf call step) (sockets : after.sockets = before.sockets) (noPoll : step.noPoll)
    (read : step.read = [])
    (limit : (g.after o s step r {} g.tcpNow).limit = after.ifaceState.stack.link.receive_limit)
    (anyIp : (g.after o s step r {} g.tcpNow).anyIp = after.ifaceState.stack.ip.host.config.any_ip)
    (given : GivenOf after.ifaceState (g.after o s step r {} g.tcpNow))
    (settled : ∀ polled, (g.after o s step r {} g.tcpNow).settledAt = some polled →
      polled = after.ifaceState.now.micros.val ∧
      ∀ wake, PublicWakeSelected p.tcp p.udp after.ifaceState after.sockets wake →
        after.ifaceState.stack.last_now.val < wake.val) :
    ProgramOf o s after (g.after o s step (r.and {}) {} g.tcpNow) (r.and {}) := by
  obtain ⟨clock, ran, at_, _⟩ := shown.device
  rw [Records.and_nothing]
  exact stands.program.frame sockets (Program.after_sockets o s g step r {} g.tcpNow noPoll read rfl rfl)
    limit anyIp ⟨clock, ran, at_⟩ ⟨_, shown.addressing, rfl⟩ given (by rw [sockets]; exact stands.program.tcpNow)
    settled

theorem keepsProgram_drawPort (answer : U16) (next : iface.context.Context)
    (ran : iface.context.Context.draw_port before.ifaceState.cx = ok (answer, next)) :
    KeepsProgram o s (PublicCall.drawPort (p := p) (before := before) answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ofRun read tells placed clock
  have shown := ofRun.shown
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain rfl : g = told := (tells.2.2 (by rw [said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  have kept := StackEffect.draw_port_keeps_given ran
  have read : step.read = [] := by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1
  refine keeps_interface stands shown rfl (by simp [Step.noPoll, said, shownBy]) read ?_ ?_ ?_ ?_
  · have told : (g.after o s step r {} g.tcpNow).limit = g.limit := by simp [Program.after, said, shownBy]
    exact told.trans stands.program.limit
  · have told : (g.after o s step r {} g.tcpNow).anyIp = g.anyIp := by simp [Program.after, said, shownBy]
    exact told.trans stands.program.anyIp
  · exact (stands.program.given.after o s step r {} g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
      (fun _ => rfl) (fun _ => rfl) (StackEffect.interface_ip_addrs_of_given kept.1)
      (StackEffect.interface_routes_of_given kept.2)
  · intro polled last
    have last : g.settledAt = some polled := by simpa [Program.after, said, shownBy] using last
    obtain ⟨at_, wakes⟩ := stands.program.settled polled last
    exact ⟨at_, fun wake selected => wakes wake ⟨selected.layers⟩⟩

theorem keepsProgram_setReceiveLimit (limit : Usize) (next : Stack p.R p.MB)
    (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    KeepsProgram o s (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ofRun read tells placed clock
  have shown := ofRun.shown
  obtain ⟨rfl, rfl⟩ : seen = [] ∧ nx = m := by
    rcases saw.cases with ⟨rfl, rfl, _⟩ | ⟨calls, _, named, _⟩
    · exact ⟨rfl, rfl⟩
    · exact named.elim
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain rfl : g = told := (tells.2.2 (by rw [said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain rfl := Library.ok_inj ((StackEffect.set_receive_limit_eq before.ifaceState.stack limit).symm.trans ran)
  have read : step.read = [] := by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1
  refine keeps_interface stands shown rfl (by simp [Step.noPoll, said, shownBy]) read ?_ ?_ ?_ ?_
  · have told : (g.after o s step r {} g.tcpNow).limit = limit := by simp [Program.after, said, shownBy]
    exact told
  · have told : (g.after o s step r {} g.tcpNow).anyIp = g.anyIp := by simp [Program.after, said, shownBy]
    exact told.trans stands.program.anyIp
  · exact (stands.program.given.after o s step r {} g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
      (StackEffect.has_group4_of_host rfl) (StackEffect.has_group6_of_host rfl) rfl rfl
  · intro polled last
    simp [Program.after, said, shownBy] at last

theorem keepsProgram_setRoutes (routes : Slice fictionet_layer_ip.given.GivenRoute) (answer : Bool) (next : p.Iface)
    (ran : iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setRoutes (p := p) (before := before) routes answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ofRun read tells placed clock
  have shown := ofRun.shown
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain rfl : g = told := (tells.2.2 (by rw [said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  have kept := set_routes_frame ran
  obtain ⟨addrs, refused, taken⟩ := set_routes_given ran
  have joined4 := StackEffect.has_group4_of_host (congrArg (fun st : Stack p.R p.MB => st.ip.host) kept.1)
  have joined6 := StackEffect.has_group6_of_host (congrArg (fun st : Stack p.R p.MB => st.ip.host) kept.1)
  have before_ := stands.program.given.of_reads (face' := next) joined4 joined6
    (StackEffect.interface_ip_addrs_of_given addrs)
  have read : step.read = [] := by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1
  refine keeps_interface stands shown rfl (by simp [Step.noPoll, said, shownBy]) read ?_ ?_ ?_ ?_
  · have told : (g.after o s step r {} g.tcpNow).limit = g.limit := by simp [Program.after, said, shownBy]
    refine told.trans (stands.program.limit.trans ?_)
    show _ = next.stack.link.receive_limit
    rw [kept.1]
  · have told : (g.after o s step r {} g.tcpNow).anyIp = g.anyIp := by simp [Program.after, said, shownBy]
    refine told.trans (stands.program.anyIp.trans ?_)
    show _ = next.stack.ip.host.config.any_ip
    rw [kept.1]
  · show GivenOf next (g.after o s step r {} g.tcpNow)
    cases answer with
    | false =>
      have same := Program.after_given o s g step r {} g.tcpNow (by simp [Step.givesNothing, said, shownBy])
      exact (before_ (StackEffect.interface_routes_of_given (refused rfl))).frame same.1 same.2.1 same.2.2
    | true =>
      have groups : (g.after o s step r {} g.tcpNow).groups = g.groups := by
        simp [Program.after, said, shownBy, groupsAfter]
      have asked : (g.after o s step r {} g.tcpNow).asked = g.asked := by simp [Program.after, said, shownBy]
      have told : (g.after o s step r {} g.tcpNow).routes = routes.val := by simp [Program.after, said, shownBy]
      obtain ⟨list, read, held⟩ := StackEffect.interface_routes_reads next
      exact
        { groups4 := by rw [groups]; simpa only [joined4] using stands.program.given.groups4
          groups6 := by rw [groups]; simpa only [joined6] using stands.program.given.groups6
          asked := by
            rw [asked, StackEffect.interface_ip_addrs_of_given addrs]
            exact stands.program.given.asked
          routes := ⟨list, read, by rw [held, told, StackEffect.given_routes_of_taken (taken rfl)]⟩ }
  · intro polled last
    simp [Program.after, said, shownBy] at last

#print axioms keepsProgram_drawPort
#print axioms keepsProgram_setReceiveLimit
#print axioms keepsProgram_setRoutes

end StackAccept
