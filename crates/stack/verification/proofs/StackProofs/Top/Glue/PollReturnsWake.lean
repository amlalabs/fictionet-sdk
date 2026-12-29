import LinkLayer.Top.WakeRuns
import StackProofs.Top.Glue.PollNativeUnifiedIpControl
import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import UdpLayer.Top.Returns
import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollPublicPollJoinUdpPull
import StackProofs.Top.Glue.PollReturnsTcpHost
import TcpLayer.Top.Wake.Reads
import StackProofs.Top.Glue.PollWake
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros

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
  rw [StackEffect.lower_wake_eq, linkRun, Std.bind_ok]
  change ∃ w, (do let b ← (StackDriven.Prepare.ipTakes p.ip).LayerInst.wake before.ifaceState.stack.ip; _) = ok w
  rw [ipRun, Std.bind_ok]
  split <;> exact ⟨_, rfl⟩

theorem PublicReached.sockets_wake_returns (reached : PublicReached p before m) :
    ∃ wake, sockets.upper.SocketSet.wake p.tcp p.udp before.sockets = ok wake := by
  obtain ⟨tcp, tcpRun⟩ : ∃ w, fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host = ok w := by
    obtain ⟨w, run, _⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.wake reached.tcp.1
    exact ⟨w, (TcpLayerTop.wake_mtu _ m.base.mtu).symm.trans run⟩
  obtain ⟨udp, udpRun⟩ := UdpLayerTop.udp_wake_returns p.storage.udpLayer.rows reached.udp.carrier.table.rowCount
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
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

theorem PublicReached.pollAt_returns (reached : PublicReached p before m) (timestamp : time.Instant) :
    (PublicAsk.pollAt timestamp : PublicAsk p).Returns before := by
  obtain ⟨base, baseRun, _⟩ := effective_micros_spec before.ifaceState.stack.last_now timestamp.micros
  obtain ⟨raw, rawRun, _⟩ := micros_to_ms_spec timestamp.micros
  obtain ⟨wake, wakeRun⟩ := reached.sockets_wake_returns
  obtain ⟨lower, lowerRun⟩ := reached.lower_wake_returns
  have next : ∃ o, Stack.next_poll_ms p.link.mem p.ip.mem before.ifaceState.stack raw wake = ok o := by
    unfold Stack.next_poll_ms
    simp only [StackEffect.clamped_now_eq, StackEffect.clampedNow]
    rw [lowerRun]
    repeat' first | split | simp only [Std.bind_ok]
    all_goals exact ⟨_, rfl⟩
  obtain ⟨next, nextRun⟩ := next
  obtain ⟨at_, atRun, _⟩ := poll_at_micros_spec base next
  change ∃ answer next, iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)
  unfold iface.InterfaceOf.poll_at
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq]
  have rawRun' : iface.instant_to_ms timestamp = ok raw := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]; simpa using rawRun
  simp only [Std.bind_ok, baseRun, rawRun', wakeRun, nextRun, atRun]
  cases at_ with
  | none => exact ⟨_, _, rfl⟩
  | some due => exact ⟨some ⟨due⟩, before.ifaceState, by simp [StackTime.from_micros_eq]⟩

theorem PublicReached.pollDelay_returns (reached : PublicReached p before m) (timestamp : time.Instant) :
    (PublicAsk.pollDelay timestamp : PublicAsk p).Returns before := by
  obtain ⟨base, baseRun, _⟩ := effective_micros_spec before.ifaceState.stack.last_now timestamp.micros
  obtain ⟨at_, next, atRun⟩ := reached.pollAt_returns timestamp
  change ∃ answer next, iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)
  unfold iface.InterfaceOf.poll_delay
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq]
  simp only [Std.bind_ok, baseRun, atRun]
  cases at_ with
  | none => exact ⟨_, _, rfl⟩
  | some due =>
    obtain ⟨delay, delayRun, _⟩ := poll_delay_micros_spec base due.micros
    exact ⟨some ⟨delay⟩, next, by simp [time.Duration.from_micros, delayRun]⟩

#print axioms PublicReached.pollAt_returns
#print axioms PublicReached.pollDelay_returns

end StackGlue.Poll
