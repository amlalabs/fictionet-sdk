import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollPublicPollJoinSocketsPull
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSweep
import StackProofs.Top.Glue.PollPublicPollJoinSocketsBootstrapRead
import StackProofs.Top.Glue.PollPublicPollJoinStackClock
import StackProofs.Top.Glue.PollPublicPollJoinStackLimit
import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollUdpAnyIpCopied
import StackProofs.Top.Glue.PollNetTraceLinkHeld

/-! # The reports of the transports, and the stack's copy of IP's addresses -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A step that writes nothing of either table. -/
private theorem same_tables_ran {before : p.State} {m : PublicModel p} {next : p.Sockets} (at_ : PublicPollAt p before m)
    (synced : PublicSynced p before m) (tcp : next.tcp = before.sockets.tcp) (udp : next.udp = before.sockets.udp)
    (marks : SocketMarksKept before.sockets next) :
    PublicPollRan p before (before.withSockets next) m (PublicNoDevice before (before.withSockets next))
      (fun last => PublicSynced p (before.withSockets next) last ∧ PublicBookStill m last) := by
  refine .of_same_model rfl rfl rfl rfl (at_.sameTables synced tcp udp)
    ⟨synced.sameTables tcp udp, rfl, rfl, rfl⟩ rfl ⟨marks, congrArg (·.entries) tcp, congrArg (·.entries) udp⟩
    (host := congrArg (·.host) tcp)

/-- TCP's reports, then UDP's unless it owes none and nothing waits. -/
theorem public_reports_ran {before : p.State} {pulled : p.Sockets}
    (run : sockets.upper.SocketSet.pull_transports p.tcp p.udp before.sockets before.ifaceState.stack.last_now =
      ok pulled) : PublicSyncedStep p PublicBookStill before (before.withSockets pulled) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨more, read⟩, reports, run⟩ := Library.bind_ok_inv run
  obtain ⟨table, marked, run⟩ := Library.bind_ok_inv run
  have tcp : PublicSyncedStep p PublicBookStill before (before.withTcp table) := fun m at_ synced => by
    obtain ⟨_, kept, some_, _, steps⟩ := tcp_pull_report_reads p.tcp reports
    obtain ⟨touched, reported⟩ := pull_reports_keeps_marks reports
    have host : table.host = read.host := by cases more <;> (cases Library.ok_inj marked; rfl)
    rw [← host] at steps
    refine (at_.tcpRan synced (steps.hostRan (opens := fun _ => False)) (pullCalls_no_user _) ?_ ?_).weaken (fun _ h => h)
      fun _ _ _ h => ⟨h.1, h.2.1⟩
    swap
    · have entries : table.entries = read.entries := by cases more <;> (cases Library.ok_inj marked; rfl)
      exact List.append_nil (tcpHostEvents _) ▸ kept.reported.trans (.of_entries entries)
    rintro (mark | tells)
    · refine SocketMarksKept.marked ?_ mark
      cases more <;> (cases Library.ok_inj marked; exact ⟨id, by simp [touched], by simp [reported]⟩)
    · obtain rfl : more = true := by simp [some_, pullCalls_tell tells]
      cases Library.ok_inj marked
      exact .inr ⟨rfl, rfl⟩
  refine PublicSyncedStep.then .trans tcp ?_
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    cases Library.ok_inj run
    exact fun m at_ synced => same_tables_ran (before := before.withTcp table) at_ synced rfl rfl ⟨id, id, id⟩
  | false =>
    obtain ⟨_, _, all, rfl⟩ := StackEffect.pull_transports_udp run
    exact PublicSyncedStep.then .trans (public_udp_pull_law p (before := before.withTcp table) all)
      (fun m at_ synced => same_tables_ran at_ synced rfl rfl ⟨by simp +contextual, id, id⟩)
      (Or.imp_right fun handed => .inl (by simp [handed]))

/-- The stack's copy reads IP and writes neither layer. -/
theorem public_copy_ran {before : p.State} {changed : Bool} {copied : Stack p.R p.MB}
    (run : Stack.sync6 before.ifaceState.stack = ok (changed, copied)) :
    PublicSyncedStep p PublicBookStill before (before.withStack copied) := by
  intro m at_ synced
  obtain ⟨_, _, _, _, kept, copy⟩ := maintenance_sync_generation run
  cases changed with
  | false => rw [kept rfl]; exact .still at_ ⟨synced, rfl, rfl, rfl⟩
  | true =>
    have copy := copy rfl
    obtain ⟨link, ip, _, clock, due, _⟩ := copied_preserves_layers copy
    have sources : StackUdpSourcesValid copied :=
      (IpNativeUnifiedRel.stack_copied_udpSourcesValid (source := unlimitedStack before.ifaceState.stack)
        (copied := unlimitedStack copied) at_.lower.lower.ip (copied_unlimited copy).1).of_cache_eq rfl rfl
    have lower : PublicLowerReached p { before.ifaceState with stack := copied } m := by
      refine { at_.lower with
        lower := ?_, ready := ⟨?_, ?_, ?_⟩, sources, anyIpCopied := (stack_copied_any_ip copy).trans (by rw [ip])
        sizesCopied := stack_copied_sizes copy (m.base.device_mtus at_.lower.lower).1 (m.base.device_mtus at_.lower.lower).2
        medium := ?_, marked := stack_copied_config_gen_marked copy, maxTime := ?_, timeRead := ?_, installed := ?_
        owed := ?_, called := StackStep.keeps_linkCalled (.untouched link) at_.lower.called
        held := at_.lower.held.same_link link (congrArg liveAddrs4 ip) (congrArg liveGateway4 ip)
          (configured6 := congrArg ipConfiguredCidrs6 ip)
        arp := at_.lower.arp.frame rfl rfl (congrArg (·.neighbours) link) }
      · rcases at_.lower.lower with staged | aligned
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
      · rw [due, link]; exact at_.lower.ready.linkDue
      · rw [link, clock]; exact at_.lower.ready.linkClock
      · rw [ip, clock]; exact at_.lower.ready.ipClock
      · rw [link]; exact at_.lower.medium
      · change copied.last_now ≤ _; rw [clock]; exact at_.lower.maxTime
      · change _ = ok copied.last_now; rw [clock]; exact at_.lower.timeRead
      · refine at_.lower.installed.of_same ?_
        change SameSettled before.ifaceState.stack.ip copied.ip
        rw [ip]; exact SameSettled.refl _
      · change PublicOwedAt copied.ip _ _; rw [ip]; exact at_.lower.owed
    exact .of_same_model rfl (congrArg (·.receive_limit) link) rfl rfl
      (at_.of_same_link rfl rfl rfl lower at_.tcp at_.udp at_.crossed at_.synced) ⟨synced, rfl, rfl, rfl⟩ clock

#print axioms public_reports_ran
#print axioms public_copy_ran

end StackGlue.Poll
