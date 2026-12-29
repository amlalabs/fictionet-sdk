import StackProofs.Top.Glue.QuietReplyOffer
import StackProofs.Top.Glue.QuietTcpRows
import StackProofs.Effect.Sockets.ReportsTaken
import TcpLayer.Top.Calls.QuietUnput

/-! # The first reply and TCP's clock on a pull -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerNoHangs (FirstOwed)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}
local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

-- No table has a row at this index. QuietUnput at this index reads only the clock.
private def outsideTable : TcpName := ⟨core.num.Usize.MAX, 0#u64⟩

private theorem no_row {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {row}
    (slot : TcpLayerTopInv.SlotSome Mem host outsideTable.row row) : False := by
  obtain ⟨count, _, inside, _⟩ := slot
  change core.num.Usize.MAX.val < count.val at inside
  have maximum : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  rw [maximum] at inside
  scalar_tac

private theorem only_clock {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {bound : Nat}
    (clock : host.clock.val ≤ bound) : TcpTop.QuietUnput Mem bound outsideTable host :=
  ⟨clock, fun _ slot _ _ => (no_row slot).elim⟩

/-- TCP's clock stays at or below the bound through the native calls of an egress step. -/
theorem TcpEgressCalls.clock_le {a b : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {tick : U64} {bound : Nat}
    {ready : Bool} (calls : TcpEgressCalls Mem tick a false b ready)
    (clock : a.clock.val ≤ bound) (early : Machines.callTime tick ≤ bound) : b.clock.val ≤ bound := by
  have quiet : TcpTop.QuietUnput Mem bound outsideTable a := only_clock clock
  have unprepared (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) : TcpTop.NotPreparedFor Mem outsideTable host :=
    fun _ slot _ _ => (no_row slot).elim
  let laws := p.storage.tcpLayer
  have kept : TcpTop.QuietUnput Mem bound outsideTable b := by
    induction calls with
    | nil => exact quiet
    | prepared _ ran ih => exact (ih.of_prepare laws early ran).1
    | waiting _ ran ih => exact ih.of_waiting_for_v6 laws ran
    | emitted _ ran ih => exact ih.of_emit laws (unprepared _) early ran
    | deferred _ ran ih => exact ih.of_deferred laws (unprepared _) early ran
    | unsent _ ran ih => exact ih.of_unsent laws (unprepared _) early ran
  exact kept.1

/-- The reply at the front and the upper bound on TCP's clock. -/
structure ReplyHeadAt (p : PublicProfile) (head : fictionet_layer_tcp.Owed) (bound : Nat)
    (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) : Prop where
  first : FirstOwed p.tcp.fictionet_layer_tcpmemoryMemoryInst host head
  clock : host.clock.val ≤ bound

namespace ReplyHeadAt

variable {head : fictionet_layer_tcp.Owed} {bound : Nat}
  {a b : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}

theorem held_text (kept : ReplyHeadAt p head bound a) {tick : U64} (early : Machines.callTime tick ≤ bound)
    (ran : fictionet_layer_tcp.Tcp.held_text_waits Mem a tick = ok b) : ReplyHeadAt p head bound b :=
  ⟨TcpTop.held_text_waits_keeps_reply_head ran kept.first, ((only_clock kept.clock).of_held_text_waits p.storage.tcpLayer early ran).1⟩

theorem timers (kept : ReplyHeadAt p head bound a) {tick : U64} (early : Machines.callTime tick ≤ bound)
    (far : max a.clock.val tick.val < U64.max - 1)
    (ran : fictionet_layer_tcp.Tcp.run_timers Mem a tick = ok b) : ReplyHeadAt p head bound b :=
  ⟨TcpTop.run_timers_keeps_reply_head p.storage.tcpLayer far ran kept.first,
    ((only_clock kept.clock).of_run_timers p.storage.tcpLayer early ran).1⟩

theorem unblocked {before after : p.Sockets} (kept : ReplyHeadAt p head bound before.tcp.host)
    (ran : sockets.upper.SocketSet.unblocked_cold p.tcp p.udp before = ok after) :
    ReplyHeadAt p head bound after.tcp.host := by
  obtain ⟨_, _, clears, _, rfl⟩ := StackEffect.socket_unblocked_ran (tcp := p.tcp) (udp := p.udp) (s := before) ran
  exact ⟨TcpTop.unblocked_keeps_reply_head p.storage.tcpLayer clears kept.first,
    ((only_clock kept.clock).of_unblocked p.storage.tcpLayer clears).1⟩

theorem pull_phase {before : p.State} {face : p.Iface} {set : p.Sockets} {returned : Bool}
    (kept : ReplyHeadAt p head bound before.sockets.tcp.host)
    (early : Machines.callTime before.ifaceState.stack.last_now ≤ bound)
    (ran : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (returned, face, set)) :
    ReplyHeadAt p head bound set.tcp.host := by
  refine TcpPhaseFrame.pull_phase_of (I := fun table => ReplyHeadAt p head bound table.host)
    ran kept (fun {a b} told held => unblocked (before := a) (after := b) held told) ?_ ?_ ?_
  · intro _ _ _ ran held
    obtain ⟨_, ran, shape⟩ := TcpPhaseFrame.failed_v6_host ran
    rw [shape]
    exact ⟨TcpTop.failed_v6_keeps_reply_head ran held.first,
      ((only_clock held.clock).of_failed_v6 p.storage.tcpLayer (now := before.ifaceState.stack.last_now) ran).1⟩
  · intro _ _ ran held
    refine TcpPhaseFrame.pull_transports_of (I := fun table => ReplyHeadAt p head bound table.host) ran held ?_ (fun held _ host _ => host ▸ held)
    intro _ _ _ took held
    exact (StackEffect.reports_taken_keep (fun held pull =>
      ⟨TcpTop.pull_keeps_reply_head p.storage.tcpLayer pull held.first, ((only_clock held.clock).of_pull p.storage.tcpLayer early pull).1⟩)
      (StackEffect.tcpSockets_pull_reports_taken took) held).1
  · intro _ _ _ ran held
    obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.mp ran
    apply unblocked (ran := sync.unblocked)
    exact ⟨held.first, held.clock⟩

end ReplyHeadAt

end StackGlue.Poll
