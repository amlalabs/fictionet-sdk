import StackProofs.Effect.Sockets.RoomsEnded
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeRun

/-! # The whole native frame cycle's egress while cold wildcards wait

`finish_frame_cycle` runs the egress loop, then `finish_egress_poll` sweeps TCP,
and the result says whether either changed a socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Seen" => ColdWildcardResolvingSeen R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready turnReady : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
variable {Round : Bool → EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → ColdWildcardResolvingHistory →
  EgressAdvance (EgressState R MB D TM UM TE UE B G C O U P Rows Addr) → ColdWildcardResolvingHistory → List Ab → Prop}
variable {Pull : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → ColdWildcardResolvingHistory →
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → ColdWildcardResolvingHistory → List Ab → Prop}

/-- TCP's bookkeeping after a sweep that had something to do, before any pending
row is settled, with the entries the sweep left. -/
def tcpSweepCleared (t : sockets.tcp.TcpSockets TM TE B G C O) (entries : TE) :
    sockets.tcp.TcpSockets TM TE B G C O :=
  { t with entries, touched := false, called := false, reported := false
           epoch := if t.room_given then core.num.U64.wrapping_add t.epoch 1#u64 else t.epoch, room_given := false }

/-- One native `finish_egress_poll`, with the bit it returned. It writes TCP and
clears the arrival bit, which the returned bit reads. -/
inductive EgressPollSwept (tcp : sockets.TcpMemory TM TE B G C O) (before : Sockets) : Bool → Sockets → Prop where
  /-- No TCP row was touched: the arrival bit, and the same sockets with it cleared. -/
  | untouched (quiet : before.tcp.touched = false) :
      EgressPollSwept tcp before before.arrived_changed { before with arrived_changed := false }
  /-- A row was touched and none is left to settle. -/
  | cleared {entries : TE} (touched : before.tcp.touched = true) (settled : before.tcp.pending = false)
      (rooms : StackEffect.RoomsEnded tcp before.tcp entries (tcpSweepCleared before.tcp entries).epoch false) :
      EgressPollSwept tcp before (before.arrived_changed || (before.tcp.called || before.tcp.reported))
        { before with tcp := tcpSweepCleared before.tcp entries, arrived_changed := false }
  /-- A row was touched and the pending ones were settled. The bit has a report the settling found. -/
  | settled {entries : TE} {told : Bool} {after : sockets.tcp.TcpSockets TM TE B G C O}
      (touched : before.tcp.touched = true) (pending : before.tcp.pending = true)
      (rooms : StackEffect.RoomsEnded tcp before.tcp entries (tcpSweepCleared before.tcp entries).epoch false)
      (run : sockets.tcp.TcpSockets.settle_pending tcp (tcpSweepCleared before.tcp entries) = ok (told, after)) :
      EgressPollSwept tcp before ((before.arrived_changed || (before.tcp.called || before.tcp.reported)) || told)
        { before with tcp := after, arrived_changed := false }

theorem egress_poll_swept_of_run {before after : Sockets} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    EgressPollSwept tcp before swept after := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : before.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at run
    cases Library.ok_inj run
    exact .untouched touched
  | true =>
    rw [touched, ite_eq_left rfl] at run
    obtain ⟨⟨entries, epoch, room⟩, marks, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have rooms := StackEffect.rooms_ended marks
    obtain rfl := rooms.counted
    obtain rfl := rooms.cleared
    cases pending : before.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at run
      cases Library.ok_inj run
      exact .cleared touched pending rooms
    | true =>
      rw [pending, ite_eq_left rfl] at run
      obtain ⟨⟨_, after⟩, settle, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .settled touched pending rooms settle

/-- The sweep leaves every socket field but TCP and the arrival bit as it was. -/
theorem EgressPollSwept.frame {before after : Sockets} {swept : Bool} (sweep : EgressPollSwept tcp before swept after) :
    after = { before with tcp := after.tcp, arrived_changed := false } := by
  cases sweep <;> rfl

/-- The native return of the egress part of a frame cycle. `mid` is the state the
loop returned. The sweep keeps its interface, device and UDP sockets, so `final`
describes the sockets the application gets back. -/
theorem coldWildcardResolving_finish_frame_cycle
    (laws : ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n ready turnReady Round Pull)
    {start out : State} {received : Bool} {answer : iface.PollResult}
    (returned : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp
      start.ifaceState now start.dev start.sockets received udpEmpty = ok (answer, out.toTuple))
    {history : ColdWildcardResolvingHistory}
    (startReady : ready start) (initial : history.At udp c₀ facts₀ n start.sockets) :
    ∃ mid changed swept tcpIdle calls final,
      EgressLoopRun driver now tcp udp isIp udpEmpty start mid received changed ∧
      EgressQueueChoice tcp start udpEmpty tcpIdle ∧
      ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
        (.drain received) start history calls .ended mid final ∧
      ready mid ∧ final.At udp c₀ facts₀ n mid.sockets ∧
      sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, out.sockets) ∧
      EgressPollSwept tcp mid.sockets swept out.sockets ∧
      answer = (if changed || swept then .SocketStateChanged else .None) ∧
      out = { mid with sockets := { mid.sockets with tcp := out.sockets.tcp, arrived_changed := false } } ∧
      ready out ∧ final.At udp c₀ facts₀ n out.sockets ∧ history.Reaches udp c₀ facts₀ n out.sockets := by
  obtain ⟨mid, changed, swept, run, finish, result, ifaceEq, devEq⟩ := finish_frame_cycle_iff.mp returned
  obtain ⟨tcpIdle, calls, final, chosen, list, midReady, atMid⟩ :=
    coldWildcardResolving_egress_loop_run laws run startReady initial
  have sweep := egress_poll_swept_of_run finish
  have outReady := laws.finish finish midReady
  have outEq : out = { mid with sockets := out.sockets } := by
    cases out
    simp only [EgressState.mk.injEq]
    exact ⟨ifaceEq.symm, devEq.symm, trivial⟩
  have atOut : final.At udp c₀ facts₀ n out.sockets := by
    rw [sweep.frame]
    exact atMid
  refine ⟨mid, changed, swept, tcpIdle, calls, final, run, chosen, list, midReady, atMid, finish, sweep, ?_, ?_,
    outEq ▸ outReady, atOut, list.reaches atOut⟩
  · unfold iface.poll_result_of at result
    split at result <;> rename_i bit <;> rw [← Library.ok_inj result] <;> simp [bit]
  · rw [← sweep.frame]; exact outEq

/-- When no wildcard waits at the end, the returned sockets are in the ordinary
or owing stage again. -/
theorem ColdWildcardResolvingHistory.At.ordinary {history : ColdWildcardResolvingHistory} {set : Sockets}
    (at_ : history.At udp c₀ facts₀ n set) (none_ : history.lookups = fun _ => .none) :
    history.base.At udp c₀ facts₀ n set := by
  obtain ⟨base, lookups, log⟩ := history
  dsimp only at none_
  subst none_
  exact coldWildcardResolving_at_none_iff.mp at_

#print axioms egress_poll_swept_of_run
#print axioms EgressPollSwept.frame
#print axioms coldWildcardResolving_finish_frame_cycle
#print axioms ColdWildcardResolvingHistory.At.ordinary

end StackGlue.Poll
