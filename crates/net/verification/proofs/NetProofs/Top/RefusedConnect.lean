import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.RowsPassed
import NetProofs.Top.Calls.Connect
import StackProofs.Effect.AddTcp
import StackProofs.Effect.Sockets.SocketSetKept
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Top.Glue.PollNetTraceStepAddTcp
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsData
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsOther
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets

/-! # What a refused `connect` leaves of the network

The clause `connectLeaves` of `OpensMeet`, for the call that runs. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

/-- `add_tcp` leaves a row in use as it was. -/
private theorem add_keeps {ss added : p.Sockets} {answer} {buffers} {entries : Slice sockets.TcpEntry} {i : Usize} {e : sockets.TcpEntry}
    (sized : TcpTableSized p.tcp ss.tcp) (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (answer, added))
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok entries)
    (here : entries[i]? = some e) (used : e.state ≠ .Free) : TcpSlotFrame p.tcp i ss.tcp added.tcp :=
  socketSet_add_tcp_frame p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized
    (fun _ again => ⟨e, Library.ok_inj (read.symm.trans again) ▸ here, used⟩) add

/-- A row was added, only calls that leave the other rows alone followed (`others`), and the row was given back. -/
private theorem given_back {ss added last : p.Sockets} {h : sockets.TcpHandle} {tried : p.TcpTable} {removed} {buffers}
    (sized : TcpTableSized p.tcp ss.tcp)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Ok h, added)) (clock : Kept.TableKept p.tcp added.tcp tried)
    (others : ∀ i, i ≠ UScalar.cast .Usize h.row → TcpSlotFrame p.tcp i added.tcp tried)
    (remove : sockets.SocketSet.remove_tcp p.tcp p.udp { added with tcp := tried } h = ok (removed, last)) :
    last = { ss with tcp := last.tcp } ∧ last.tcp.now = ss.tcp.now ∧ InUseKept ss.tcp last.tcp := by
  have now := ((Kept.remove_tcp_leaves clock).of_run remove).clock.trans ((Kept.add_tcp_leaves (.refl _)).of_run add).clock
  have away : last = { added with tcp := last.tcp } ∧
      ∀ i, i ≠ UScalar.cast .Usize h.row → TcpSlotFrame p.tcp i tried last.tcp := by
    rcases socketSet_remove_tcp_iff.mp remove with ⟨-, -, rfl⟩ | ⟨_, _, found, gone, -, rfl⟩
    · exact ⟨rfl, fun _ _ => .refl _ _⟩
    · obtain ⟨_, _, -, rfl, -⟩ := tcpSockets_row_of_ok_iff.mp found
      exact ⟨rfl, fun _ other => tcpSockets_remove_other p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries other gone⟩
  refine ⟨by rw [away.1, (add_tcp_iff.mp add).2], now, fun {entries i e} read here used => ?_⟩
  have other : i ≠ UScalar.cast .Usize h.row := by
    rintro rfl
    exact used ((add_tcp_free p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized add).free read here)
  exact in_use_kept ((add_keeps sized add read here used).trans ((others i other).trans (away.2 i other))) read here

private theorem row_tried {dev : p.D} {to_ : addresses.Endpoint} {named : LocalEnd} {buffers : TcpBuffers} {options : TcpOptions}
    {e : ConnectError}
    {calls : PublicTrace p (stateOf n dev) (stateOf left dev)} (sized : TcpTableSized p.tcp n.sockets.tcp)
    (made : ConnectCalls to_ named buffers options (stateOf n dev) calls (.Err e)) : RowsTried n left := by
  have core : left.iface.core = (stateOf left dev).ifaceState := rfl
  have sockets_ : left.sockets = (stateOf left dev).sockets := rfl
  have optioned {ts after : p.TcpTable} {h : sockets.TcpHandle} {answer}
      (ran : sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp ts h options = ok (answer, after)) :
      Kept.TableKept p.tcp ts after ∧ ∀ i, TcpSlotFrame p.tcp i ts after := by
    rw [tcp_view_set_options] at ran
    exact ⟨(Kept.set_options_leaves (.refl _)).of_run ran,
      fun i => tcpSockets_set_options_frame p.storage.tcpLayer p.storage.tcpEntries i ran⟩
  suffices (stateOf left dev).ifaceState = { n.iface.core with
      cx := { n.iface.core.cx with ports := (stateOf left dev).ifaceState.cx.ports } } ∧
      (stateOf left dev).sockets = { n.sockets with tcp := (stateOf left dev).sockets.tcp } ∧
      (stateOf left dev).sockets.tcp.now = n.sockets.tcp.now ∧
      InUseKept n.sockets.tcp (stateOf left dev).sockets.tcp from ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  clear core sockets_
  generalize stateOf left dev = last at calls made ⊢
  cases made with
  | full next added =>
    exact ⟨rfl, (add_tcp_iff.mp added).2, ((Kept.add_tcp_leaves (.refl _)).of_run added).clock, fun read here used =>
      in_use_kept (add_keeps sized added read here used) read here⟩
  | refusedOptions _ _ _ added _ _ changed _ _ remove =>
    exact ⟨rfl, given_back sized added (optioned changed).1 (fun i _ => (optioned changed).2 i) remove⟩
  | noPort _ _ _ added _ changed _ _ _ remove =>
    exact ⟨rfl, given_back sized added (optioned changed).1 (fun i _ => (optioned changed).2 i) remove⟩
  | refused _ _ _ added _ changed _ _ _ _ _ tried _ _ remove =>
    rw [tcp_view_connect] at tried
    refine ⟨tcpSockets_connect_frame tried, given_back sized added ((Kept.connect_leaves (optioned changed).1).of_run tried)
      (fun i other => ((optioned changed).2 i).trans (tcpSockets_connect_other p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries
        (fun _ found => ?_) tried)) remove⟩
    obtain ⟨_, _, -, rfl, -⟩ := tcpSockets_row_of_ok_iff.mp found
    exact other

theorem connect_leaves {T S : Type} {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {to_ : T} {from_ : S} {buffers : TcpBuffers} {options : TcpOptions} {e : ConnectError} (reached : Reached n)
    (ran : nativeOpens.connect p toRemote toLocal n to_ from_ buffers options = ok (.Err e, left)) :
    RowsTried n left := by
  obtain ⟨dev, _⟩ := id reached
  obtain ⟨_, _, -, -, made⟩ := connect (dev := dev) ran
  split at made
  · rw [made.2]
    exact ⟨rfl, rfl, rfl, fun read here _ => in_use_kept (.refl _ _) read here⟩
  · exact row_tried reached.tcp_sized made.choose_spec

end NetAccept
