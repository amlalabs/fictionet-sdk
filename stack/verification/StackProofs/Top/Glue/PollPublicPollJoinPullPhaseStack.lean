import StackProofs.Top.Glue.PollPublicPollJoinAnyIp
import StackProofs.Top.Glue.PollPublicPollJoinSocketsPull
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSweep
import StackProofs.Top.Glue.PollPublicPollJoinSocketsBootstrapRead
import StackProofs.Top.Glue.PollPublicPollJoinStackClock
import StackProofs.Top.Glue.PollPublicPollJoinStackLimit
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes

/-! # The reports of the transports, and the stack's copy of IP's addresses -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A step that writes nothing of either table. -/
private theorem same_tables_ran {before : p.State} {m : PublicModel p} {next : p.Sockets} (at_ : PublicPollAt p before m)
    (synced : PublicSynced p before m) (tcp : next.tcp = before.sockets.tcp) (udp : next.udp = before.sockets.udp) :
    PublicPollRan p before (before.withSockets next) m (PublicNoDevice before (before.withSockets next))
      (PublicSynced p (before.withSockets next)) := by
  refine .of_same_model rfl rfl (at_.sameTables synced tcp udp) ?_
  change next.tcp.host.device_mtu = _
  rw [tcp]; exact synced

private theorem quietly {a b c : p.State} (first : PublicSyncedStep p a b) (second : PublicSyncedStep p b c) :
    PublicSyncedStep p a c := fun m at_ synced =>
  (first m at_ synced).then (fun m' there synced => second m' there synced)
    fun _ _ ⟨x, d⟩ ⟨y, e⟩ => ⟨by rw [x, y]; rfl, e.trans d⟩

private theorem pull_run_steps {mem : fictionet_layer_tcp.memory.Memory p.TM p.B p.G p.C p.O} {tick : U64}
    {t t' : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} (run : TcpPullRun mem tick t t') :
    ∃ reports, TcpPullSteps mem tick t reports t' := by
  induction run with
  | stop read => exact ⟨[.Nothing], .cons read (.nil _)⟩
  | step _ read _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .cons read rest⟩

/-- TCP's reports, then UDP's unless it owes none and nothing waits. -/
theorem public_reports_ran {before : p.State} {pulled : p.Sockets}
    (run : sockets.upper.SocketSet.pull_transports p.tcp p.udp before.sockets before.ifaceState.stack.last_now =
      ok pulled) : PublicSyncedStep p before (before.withSockets pulled) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨more, read⟩, reports, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, steps⟩ := pull_run_steps (tcp_pull_reports_to_run p.tcp reports).1
  obtain ⟨table, marked, run⟩ := Library.bind_ok_inv run
  have host : table.host = read.host := by cases more <;> (cases Library.ok_inj marked; rfl)
  rw [← host] at steps
  have tcp : PublicSyncedStep p before (before.withTcp table) := fun m at_ synced => by
    obtain ⟨_, ran⟩ := steps.hostRan (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    exact at_.tcpRan synced ran
  refine quietly tcp ?_
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    cases Library.ok_inj run
    exact fun m at_ synced => same_tables_ran (before := before.withTcp table) at_ synced rfl rfl
  | false =>
    obtain ⟨_, all, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact quietly (public_udp_pull_law p (before := before.withTcp table) all)
      fun m at_ synced => same_tables_ran at_ synced rfl rfl

/-- The stack's copy reads IP and writes neither layer. -/
theorem public_copy_ran {before : p.State} {changed : Bool} {copied : Stack p.R p.MB}
    (run : Stack.sync6 before.ifaceState.stack = ok (changed, copied)) :
    PublicSyncedStep p before (before.withStack copied) := by
  intro m at_ synced
  obtain ⟨_, _, _, _, kept, copy⟩ := maintenance_sync_generation run
  cases changed with
  | false => rw [kept rfl]; exact .still at_ synced
  | true =>
    have copy := copy rfl
    obtain ⟨link, ip, _, clock, due, _⟩ := copied_preserves_layers copy
    have sources : StackUdpSourcesValid copied :=
      (IpNativeUnifiedRel.stack_copied_udpSourcesValid (source := unlimitedStack before.ifaceState.stack)
        (copied := unlimitedStack copied) at_.lower.lower.ip (copied_unlimited copy).1).of_cache_eq rfl rfl
    have off : copied.ip.host.config.any_ip = false := by
      rw [ip]; exact ipNativeUnified_any_ip_off at_.lower.lower.ip
    have lower : PublicLowerReached p { before.ifaceState with stack := copied } m := by
      obtain ⟨lower, ready, _, _, medium, _, deviceMtu, maxTime, timeRead, installed, owed⟩ := at_.lower
      refine ⟨?_, ⟨?_, ?_, ?_⟩, sources.addressValidity, sources.no_any_ip.trans off.symm, ?_,
        stack_copied_config_gen_marked copy, deviceMtu, ?_, ?_, ?_, ?_⟩
      · rcases lower with staged | aligned
        · refine .inl ⟨?_, ?_, ?_, ?_⟩
          · change m.base.linkClock.Stage { copied.link with receive_limit := _ } _ _ _
            rw [link]; exact staged.link
          · change _ ≤ (Machines.callNow copied.last_now).val
            rw [clock]; exact staged.targetTime
          · change IpNativeUnifiedRel _ _ _ _ _ _ copied.ip _ _
            rw [ip]; exact staged.ip
          · change copied.ip.host.now.val ≤ callTime copied.last_now
            rw [ip, clock]; exact staged.clock
        · refine .inr ⟨?_, ?_, ?_⟩
          · change m.base.link.Rel₁ { copied.link with receive_limit := _ } _ _
            rw [link]; exact aligned.link
          · change IpNativeUnifiedRel _ _ _ _ _ _ copied.ip _ _
            rw [ip]; exact aligned.ip
          · change copied.ip.host.now.val ≤ callTime copied.last_now
            rw [ip, clock]; exact aligned.clock
      · rw [due, link]; exact ready.linkDue
      · rw [link, clock]; exact ready.linkClock
      · rw [ip, clock]; exact ready.ipClock
      · rw [link]; exact medium
      · change copied.last_now ≤ _; rw [clock]; exact maxTime
      · change _ = ok copied.last_now; rw [clock]; exact timeRead
      · refine installed.of_same ?_
        change SameInstalledRoutes before.ifaceState.stack.ip.host copied.ip.host
        rw [ip]; exact SameInstalledRoutes.refl _
      · change PublicOwedAt copied.ip _ _; rw [ip]; exact owed
    exact .of_same_model rfl (congrArg (·.receive_limit) link) ⟨lower, at_.tcp, at_.udp, at_.crossed, at_.synced⟩ synced

#print axioms public_reports_ran
#print axioms public_copy_ran

end StackGlue.Poll
