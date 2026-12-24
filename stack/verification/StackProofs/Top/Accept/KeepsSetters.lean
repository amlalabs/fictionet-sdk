import StackProofs.Top.Accept.CrossedUdp
import StackProofs.Top.Accept.GivenOfHeld
import StackProofs.Top.Accept.ProgramOfRecords
import StackProofs.Top.Accept.QuietSettings
import StackProofs.Top.Accept.ReceivableLater
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicSlowSyncEntries
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import TcpLayer.Top.Join.HoldersSteps

/-! # The step law for the calls that set the interface, and for `drawPort`

`KeepsProgram` for `setIpAddrs`, `setRoutes`, `setAnyIp`, the four group calls, `setReassemblyTimeout`,
`setReceiveLimit`, `setHardwareAddr`, `learnNeighbour4`, `drawPort` and `syncSockets`. They show nothing of TCP, and
of UDP at most that datagrams no longer fit (`QuietTransports`). What the program set is held after every call
(`SettingsHeld.step`); the sockets' part comes from `ProgramOf.frame_entries`, since only `learnNeighbour4` and
`syncSockets` touch the socket set, and they leave the entries: a sync that starts with nothing owed notes nothing
(`sync_sockets_slow_entries`). The native runs are `stack/tests/accept_interface.rs`.

Calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {call : PublicCall p before after}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- The frame of a call on the interface that leaves the entries of the sockets, and shows nothing of TCP and of UDP at
most that datagrams no longer fit. -/
private theorem keeps_interface {g told : Program} {r : Records} {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (shown : StepOf call step) (quiet : QuietTransports seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) (entries : SameEntries before.sockets after.sockets) (noFrame : step.read = [])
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
  have unfit := quiet.udps.items read
  obtain rfl : g = told := (tells.2.2 onIface).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  obtain ⟨now, ran, at_, _⟩ := shown.device
  have same := Program.after_unnoted o s g step (r.and (recordsSeen seen items)) (recordsSeen seen items) g.tcpNow
    noPoll noFrame quiet.tcps unfit.errorsOn
  have holds := stands.holds.follows valid.follows
  have clocked : g.tcpNow = after.sockets.tcp.now.val := by rw [entries.now]; exact stands.program.tcpNow
  refine (stands.program.frame_entries entries same held.limit held.anyIp ⟨now, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    held.givenOf clocked settled).and_unfit quiet.tcpSteps quiet.tcps unfit
    (crossed_udp stands.reached stands.records stands.holds.udpFacts stands.holds.udpStart)
    (crossed_udp reached (stands.records.step valid read) holds.udpFacts holds.udpStart)

/-- A call that sets the interface and leaves the entries of the sockets. -/
private theorem keeps_setting (call : PublicCall p before after) (sets : setsInterface (shownBy call) = true)
    (entries : SameEntries before.sockets after.sockets) : KeepsProgram o s call := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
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
  exact keeps_interface stands valid reached shown quiet read tells clock entries noFrame call_.1 call_.2.1 call_.2.2
    fun _ last => nomatch (unsettled.symm.trans last)

theorem keepsProgram_setIpAddrs (cidrs : Slice fictionet_layer_ip.given.GivenCidr) (answer : Bool) (next : p.Iface)
    (ran : iface.InterfaceOf.set_ip_addrs before.ifaceState cidrs = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next ran) :=
  keeps_setting (.setIpAddrs cidrs answer next ran) rfl (.refl _)

theorem keepsProgram_setRoutes (routes : Slice fictionet_layer_ip.given.GivenRoute) (answer : Bool) (next : p.Iface)
    (ran : iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setRoutes (p := p) (before := before) routes answer next ran) :=
  keeps_setting (.setRoutes routes answer next ran) rfl (.refl _)

theorem keepsProgram_setAnyIp (on : Bool) (next : Stack p.R p.MB)
    (ran : Stack.set_any_ip before.ifaceState.stack on = ok next) :
    KeepsProgram o s (PublicCall.setAnyIp (p := p) (before := before) on next ran) :=
  keeps_setting (.setAnyIp on next ran) rfl (.refl _)

theorem keepsProgram_joinGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.join_group4 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.joinGroup4 (p := p) (before := before) group answer next ran) :=
  keeps_setting (.joinGroup4 group answer next ran) rfl (.refl _)

theorem keepsProgram_joinGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.join_group6 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.joinGroup6 (p := p) (before := before) group answer next ran) :=
  keeps_setting (.joinGroup6 group answer next ran) rfl (.refl _)

theorem keepsProgram_leaveGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.leave_group4 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.leaveGroup4 (p := p) (before := before) group answer next ran) :=
  keeps_setting (.leaveGroup4 group answer next ran) rfl (.refl _)

theorem keepsProgram_leaveGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.leave_group6 before.ifaceState.stack group = ok (answer, next)) :
    KeepsProgram o s (PublicCall.leaveGroup6 (p := p) (before := before) group answer next ran) :=
  keeps_setting (.leaveGroup6 group answer next ran) rfl (.refl _)

theorem keepsProgram_setReassemblyTimeout (timeout : time.Duration) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.set_reassembly_timeout before.ifaceState.stack timeout = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setReassemblyTimeout (p := p) (before := before) timeout answer next ran) :=
  keeps_setting (.setReassemblyTimeout timeout answer next ran) rfl (.refl _)

theorem keepsProgram_setReceiveLimit (limit : Usize) (next : Stack p.R p.MB)
    (ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next) :
    KeepsProgram o s (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran) :=
  keeps_setting (.setReceiveLimit limit next ran) rfl (.refl _)

theorem keepsProgram_setHardwareAddr (address : Option (Std.Array U8 6#usize)) (answer : Bool)
    (next : Stack p.R p.MB) (ran : Stack.set_hardware_addr before.ifaceState.stack address = ok (answer, next)) :
    KeepsProgram o s (PublicCall.setHardwareAddr (p := p) (before := before) address answer next ran) :=
  keeps_setting (.setHardwareAddr address answer next ran) rfl (.refl _)

/-- Telling the sockets that they may send leaves their entries. -/
private theorem sameEntries_unblocked {set told : p.Sockets}
    (run : sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked p.tcp p.udp set = ok told) :
    SameEntries set told := by
  obtain ⟨host, us, clears, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran run
  exact
    { tcp := rfl
      rows := .of_unblocked p.storage.tcpLayer clears
      epoch := rfl
      now := rfl
      udp := StackEffect.udp_unblock_entries unblocks }

theorem keepsProgram_learnNeighbour4 (address : U32) (link : Std.Array U8 6#usize) (next : Stack p.R p.MB)
    (told : p.Sockets) (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
      before.ifaceState.stack before.sockets address link = ok (next, told)) :
    KeepsProgram o s (PublicCall.learnNeighbour4 (p := p) (before := before) address link next told ran) :=
  keeps_setting (.learnNeighbour4 address link next told ran) rfl (sameEntries_unblocked (stack_learn_neighbour4_told ran).2)

theorem keepsProgram_drawPort (answer : U16) (next : iface.context.Context)
    (ran : iface.context.Context.draw_port before.ifaceState.cx = ok (answer, next)) :
    KeepsProgram o s (PublicCall.drawPort (p := p) (before := before) answer next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, -⟩ := saw.of_free rfl
  have said := shown.said
  have onIface : onInterface step.call = true := by rw [said]; rfl
  obtain ⟨_, _, _, onDevice⟩ := shown.device
  refine keeps_interface stands valid reached shown .nil read tells clock (.refl _) onDevice.1 onIface
    (by rw [said]; rfl) (by simp [Step.noPoll, said, shownBy]) fun polled last => ?_
  obtain rfl : g = told := (tells.2.2 onIface).symm
  have last : g.settledAt = some polled := by simpa [Program.after, said, shownBy] using last
  obtain ⟨at_, wakes⟩ := stands.program.settled polled last
  exact ⟨at_, fun wake selected => wakes wake ⟨selected.layers⟩⟩

/-- A sync leaves the entries of the sockets: UDP owes nothing when it starts. -/
private theorem sameEntries_synced (reached : PublicReached p before m)
    (unowed : before.sockets.udp.udp.send_error = none) {synced : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok synced) :
    SameEntries before.sockets synced := by
  obtain ⟨needs, _, slow⟩ := public_sync_sockets_of_run ran
  cases needs with
  | false => cases Library.ok_inj slow; exact .refl _
  | true =>
    have done := sync_sockets_slow_return slow
    exact
      { tcp := by rw [done.fields]
        rows := .trans (.of_rows (by rfl)) (.of_unblocked p.storage.tcpLayer done.tcpHost)
        epoch := by rw [done.fields]
        now := by rw [done.fields]
        udp := sync_sockets_slow_entries p.storage.udpLayer p.storage.setAddresses m.base.udpLayer.send_facts
          reached.lower.sourcesValid reached.udp.carrier.rows unowed slow }

theorem keepsProgram_syncSockets (next : p.Sockets)
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    KeepsProgram o s (PublicCall.syncSockets (p := p) (before := before) next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  have said := shown.said
  obtain ⟨_, _, _, onDevice⟩ := shown.device
  refine keeps_interface stands valid reached shown (quiet_of_sync stands.unowed saw) read tells clock
    (sameEntries_synced stands.reached stands.unowed ran) onDevice.1
    (by rw [said]; rfl) (by rw [said]; rfl) (by simp [Step.noPoll, said, shownBy]) fun polled last => ?_
  simp [Program.after, said, shownBy] at last

#print axioms keepsProgram_setIpAddrs
#print axioms keepsProgram_setRoutes
#print axioms keepsProgram_setAnyIp
#print axioms keepsProgram_joinGroup4
#print axioms keepsProgram_joinGroup6
#print axioms keepsProgram_leaveGroup4
#print axioms keepsProgram_leaveGroup6
#print axioms keepsProgram_setReassemblyTimeout
#print axioms keepsProgram_setReceiveLimit
#print axioms keepsProgram_setHardwareAddr
#print axioms keepsProgram_learnNeighbour4
#print axioms keepsProgram_drawPort
#print axioms keepsProgram_syncSockets

end StackAccept
