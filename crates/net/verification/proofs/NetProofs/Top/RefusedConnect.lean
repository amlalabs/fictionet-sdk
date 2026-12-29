import NetProofs.Lemmas.Calls.SocketsTold
import NetProofs.Top.Calls.Connect
import StackProofs.Effect.AddTcpUsed
import StackProofs.Effect.Sockets.SocketSetKept
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollPublicRoutesInstalled
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsData
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsOther
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import NetProofs.Lemmas.Calls.Live

/-! # What a refused `connect` leaves of the network

The clause `connectLeaves` of `OpensMeet`, for the call that runs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n asked left : NetOf p}

theorem routes_put {dev : p.D} {m : PublicModel p} (reached : PublicReached p (stateOf n dev) m)
    (ran : routed n = ok asked) : RoutesPut n asked := by
  obtain ⟨⟨core, told⟩, applied, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  by_cases waits : n.iface.core.changed = true
  · obtain ⟨due, syncs⟩ := apply_routes_ran waits applied
    have configures := reached.routes_due_configures due
    obtain ⟨⟨accepted, stack⟩, taken, configures⟩ := Library.bind_ok_inv configures
    cases accepted with
    | false => cases Library.ok_inj configures
    | true =>
      cases Library.ok_inj configures
      obtain ⟨-, -, ip, -, clock⟩ := stack_configure_factor taken
      exact ⟨fun still => (nomatch still.symm.trans waits), fun _ => taken, rfl, clock, ip.reasm, sockets_told syncs⟩
  · have still := Bool.eq_false_iff.mpr waits
    rw [iface.InterfaceOf.apply_routes, ite_eq_right waits] at applied
    cases Library.ok_inj applied
    exact ⟨fun _ => rfl, fun is => (waits is).elim, by rw [← still], rfl, rfl, .refl _⟩

/-- A row was added, only calls that leave the other rows alone followed (`others`), and the row was given back. -/
private theorem given_back {ss added last : p.Sockets} {h : sockets.TcpHandle} {tried : p.TcpTable} {removed}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss = ok (.Ok h, added)) (clock : Kept.TableKept p.tcp added.tcp tried)
    (others : ∀ i, i ≠ UScalar.cast .Usize h.row → TcpSlotFrame p.tcp i added.tcp tried)
    (remove : sockets.SocketSet.remove_tcp p.tcp p.udp { added with tcp := tried } h = ok (removed, last)) :
    last = { ss with tcp := last.tcp } ∧ last.tcp.now = ss.tcp.now ∧ InUseKept ss.tcp last.tcp := by
  obtain ⟨same, host⟩ := add_tcp_keeps_host add
  obtain ⟨_, _, _, _, row⟩ := add_tcp_taken p.storage.tcpEntries add
  have now := ((Kept.remove_tcp_leaves clock).of_run remove).clock.trans ((Kept.add_tcp_leaves (.refl _)).of_run add).clock
  have away : last = { added with tcp := last.tcp } ∧
      ∀ i, i ≠ UScalar.cast .Usize h.row → TcpSlotFrame p.tcp i tried last.tcp := by
    rcases socketSet_remove_tcp_iff.mp remove with ⟨-, -, rfl⟩ | ⟨_, _, found, gone, -, rfl⟩
    · exact ⟨rfl, fun _ _ => .refl _ _⟩
    · obtain ⟨_, _, -, rfl, -⟩ := tcpSockets_row_of_ok_iff.mp found
      exact ⟨rfl, fun _ other => tcpSockets_remove_other p.storage.tcpLayer p.storage.tcpEntries other gone⟩
  refine ⟨by rw [away.1, same], now, fun {entries i e} read here used => ?_⟩
  have other : i ≠ UScalar.cast .Usize h.row := by
    rintro rfl
    cases Library.ok_inj (row.read.symm.trans read)
    cases row.was.symm.trans here
    exact used row.free
  have kept := (others i other).trans (away.2 i other)
  obtain ⟨_, read, here⟩ := add_tcp_keeps_used p.storage.tcpEntries used add read here
  obtain ⟨_, _, read, here, -, -, tag, opened⟩ := kept.entry _ _ read here
  exact ⟨⟨_, _, read, here, tag, opened⟩, by rw [← host]; exact kept.row⟩

private theorem row_tried {dev : p.D} {to_ : addresses.Endpoint} {named : LocalEnd} {options : TcpOptions} {e : ConnectError}
    {calls : PublicTrace p (stateOf asked dev) (stateOf left dev)}
    (made : ConnectCalls to_ named options (stateOf asked dev) calls (.Err e)) : RowTried asked left := by
  have core : left.iface.core = (stateOf left dev).ifaceState := rfl
  have sockets_ : left.sockets = (stateOf left dev).sockets := rfl
  have optioned {ts after : p.TcpTable} {h : sockets.TcpHandle} {answer}
      (ran : sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp ts h options = ok (answer, after)) :
      Kept.TableKept p.tcp ts after ∧ ∀ i, TcpSlotFrame p.tcp i ts after := by
    rw [tcp_view_set_options] at ran
    exact ⟨(Kept.set_options_leaves (.refl _)).of_run ran,
      fun i => tcpSockets_set_options_frame p.storage.tcpLayer p.storage.tcpEntries i ran⟩
  suffices (stateOf left dev).ifaceState = { asked.iface.core with
      cx := { asked.iface.core.cx with ports := (stateOf left dev).ifaceState.cx.ports } } ∧
      (stateOf left dev).sockets = { asked.sockets with tcp := (stateOf left dev).sockets.tcp } ∧
      (stateOf left dev).sockets.tcp.now = asked.sockets.tcp.now ∧
      InUseKept asked.sockets.tcp (stateOf left dev).sockets.tcp from ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  clear core sockets_
  generalize stateOf left dev = last at calls made ⊢
  cases made with
  | full next added =>
    obtain ⟨same, host⟩ := add_tcp_keeps_host added
    refine ⟨rfl, same, ((Kept.add_tcp_leaves (.refl _)).of_run added).clock, fun read here used => ?_⟩
    obtain ⟨_, read, here⟩ := add_tcp_keeps_used p.storage.tcpEntries used added read here
    exact ⟨⟨_, _, read, here, rfl, rfl⟩, fun old there => ⟨old, host ▸ there, .refl old⟩⟩
  | refusedOptions _ _ _ added _ _ changed _ _ remove =>
    exact ⟨rfl, given_back added (optioned changed).1 (fun i _ => (optioned changed).2 i) remove⟩
  | noPort _ _ _ added _ changed _ _ _ remove =>
    exact ⟨rfl, given_back added (optioned changed).1 (fun i _ => (optioned changed).2 i) remove⟩
  | refused _ _ _ added _ changed _ _ _ _ _ tried _ _ remove =>
    rw [tcp_view_connect] at tried
    refine ⟨tcpSockets_connect_frame tried, given_back added ((Kept.connect_leaves (optioned changed).1).of_run tried)
      (fun i other => ((optioned changed).2 i).trans (tcpSockets_connect_other p.storage.tcpLayer p.storage.tcpEntries
        (fun _ found => ?_) tried)) remove⟩
    obtain ⟨_, _, -, rfl, -⟩ := tcpSockets_row_of_ok_iff.mp found
    exact other

theorem connect_with_leaves {T S : Type} {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {to_ : T} {from_ : S} {options : TcpOptions} {e : ConnectError} (reached : Reached n)
    (ran : nativeOpens.connectWith p toRemote toLocal n to_ from_ options = ok (.Err e, left)) :
    ∃ asked, routed n = ok asked ∧ RoutesPut n asked ∧ RowTried asked left := by
  obtain ⟨dev, _, first, -⟩ := reached.live
  obtain ⟨_, _, asked, -, -, routes, _, made⟩ := connect_with (dev := dev) ran
  exact ⟨asked, routes, routes_put first routes, row_tried made⟩

#print axioms connect_with_leaves

end NetAccept
