import LinkLayer.Top.WakeRuns
import StackProofs.Top.Glue.PollNativeUnifiedIpControl
import UdpLayer.Top.Returns
import StackProofs.Top.Glue.LowerWakeReached
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollPublicPollJoinUdpPull
import StackProofs.Top.Glue.PollReturnsTcpHost
import TcpLayer.Top.Wake.Reads
import StackProofs.Top.Glue.PollWake
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import Millis

/-! # `poll_at` and `poll_delay` return

Each reads a deadline of Link, IP, TCP and UDP and turns it into a time. Nothing is asked of the
timestamp or of the device. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

theorem PublicReached.lower_wake_returns (reached : PublicReached p before m) :
    ∃ wake, Stack.lower_wake p.link.mem p.ip.mem before.ifaceState.stack = ok wake := by
  obtain ⟨link, linkRun⟩ := LinkLayerTop.wake_runs before.ifaceState.stack.link
  have ip : ∃ l h, IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      before.ifaceState.stack.ip l h := by
    rcases reached.lower.lower with staged | aligned
    · exact ⟨_, _, staged.ip⟩
    · exact ⟨_, _, aligned.ip⟩
  obtain ⟨_, _, ip⟩ := ip
  obtain ⟨wake, ipRun, _⟩ := ipNativeUnifiedRel_wake_spec ip
  obtain ⟨_, wake, -, -, run, -⟩ := reached.lower_wake linkRun ipRun
  exact ⟨wake, run⟩

theorem PublicReached.sockets_wake_returns (reached : PublicReached p before m) :
    ∃ wake, sockets.upper.SocketSet.wake p.tcp p.udp before.sockets = ok wake := by
  obtain ⟨tcp, tcpRun⟩ : ∃ w, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host = ok w := by
    obtain ⟨w, run, _⟩ := (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (memoryOf := fun _ => none)).wake reached.tcp.1
    exact ⟨w, (TcpLayerTop.wake_mtu _ m.base.mtu).symm.trans run⟩
  obtain ⟨udp, udpRun⟩ := UdpLayerTop.udp_wake_returns p.storage.udpLayer.rows reached.udp.carrier.table.rowCount
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
    p.udp.fictionet_layer_udpmemoryMemoryInst before.sockets.udp.udp = ok udp at udpRun
  have pending : ∃ i, lift (core.convert.num.FromUsizeBool.from before.sockets.tcp.pending) = ok i := ⟨_, rfl⟩
  obtain ⟨pending, pendingRun⟩ := pending
  have select : ∀ a b c d e, ∃ w, facade.select_transport_wake a b c d e = ok w := by
    intro a b c d e
    unfold facade.select_transport_wake
    repeat' first | split | simp only [Std.bind_ok]
    all_goals exact ⟨_, rfl⟩
  unfold sockets.upper.SocketSet.wake sockets.tcp.TcpSockets.live
  simp only [tcpRun, udpRun, Std.bind_ok]
  repeat' first | split | simp only [Std.bind_ok]
  all_goals simp only [pendingRun, Std.bind_ok, uncurry_apply_pair]
  all_goals exact select _ _ _ _ _

/-- `poll_at` answers a time that is not before the one it counts from. -/
private theorem PublicReached.pollAt_from (reached : PublicReached p before m) (timestamp : fictionet_core.Time) :
    ∃ base at_, facade.effective before.ifaceState.stack.last_now timestamp = ok base ∧
      iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok at_ ∧
      ∀ due, at_ = some due → base.micros.val ≤ due.micros.val := by
  obtain ⟨base, baseRun, _⟩ := effective_spec before.ifaceState.stack.last_now timestamp
  obtain ⟨raw, rawRun, _⟩ := Machines.as_millis_spec timestamp
  obtain ⟨wake, wakeRun⟩ := reached.sockets_wake_returns
  obtain ⟨lower, lowerRun⟩ := reached.lower_wake_returns
  have next : ∃ o, Stack.next_poll_ms p.link.mem p.ip.mem before.ifaceState.stack raw wake = ok o := by
    unfold Stack.next_poll_ms
    simp only [StackEffect.clamped_now_eq, StackEffect.clampedNow]
    rw [lowerRun]
    repeat' first | split | simp only [Std.bind_ok]
    all_goals exact ⟨_, rfl⟩
  obtain ⟨next, nextRun⟩ := next
  obtain ⟨at_, atRun, value⟩ := poll_at_spec base next
  refine ⟨base, at_, baseRun, by simp only [iface.InterfaceOf.poll_at, StackEffect.last_now_eq, Std.bind_ok, baseRun,
    rawRun, wakeRun, nextRun, atRun], ?_⟩
  rintro due rfl
  obtain ⟨_, -, is⟩ := Option.map_eq_some_iff.1 value.symm
  exact (le_max_left ..).trans_eq is

theorem PublicReached.pollAt_returns (reached : PublicReached p before m) (timestamp : fictionet_core.Time) :
    (PublicAsk.pollAt timestamp : PublicAsk p).Returns before :=
  have ⟨_, at_, _, run, _⟩ := reached.pollAt_from timestamp
  ⟨at_, run⟩

theorem PublicReached.pollDelay_returns (reached : PublicReached p before m) (timestamp : fictionet_core.Time) :
    (PublicAsk.pollDelay timestamp : PublicAsk p).Returns before := by
  obtain ⟨base, at_, baseRun, atRun, later⟩ := reached.pollAt_from timestamp
  show ∃ answer, iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok answer
  unfold iface.InterfaceOf.poll_delay
  simp only [StackEffect.last_now_eq, Machines.as_micros_eq, Std.bind_ok, baseRun, atRun]
  cases at_ with
  | none => exact ⟨none, rfl⟩
  | some due =>
    obtain ⟨wait, less, _⟩ := Library.ok_of_spec
      (U64.sub_spec (x := due.micros) (y := base.micros) (later due rfl))
    obtain ⟨delay, span, _⟩ := ClockEnd.from_micros_spec wait
    exact ⟨some delay, by simp only [less, span, Std.bind_ok]⟩

#print axioms PublicReached.pollAt_returns
#print axioms PublicReached.pollDelay_returns

end StackGlue.Poll
