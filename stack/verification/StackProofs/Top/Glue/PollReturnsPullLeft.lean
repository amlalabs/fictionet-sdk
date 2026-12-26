import LinkLayer.Top.Driven.Counted
import StackProofs.Effect.Sockets.TcpPullReports
import StackProofs.Effect.Sockets.UdpPullAll
import StackProofs.Top.Glue.PollPublicMaintenanceFields
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Top.Glue.PollRankTcpCore
import TcpLayer.Top.Wake.PullWork

/-! # What a pull phase leaves to do

A pull phase hands up a notice of Link, and Link has fewer left. Or Link had none: then IP is as it was, and only the
transports gave up their reports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkDriven

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The stack's copy of IP's addresses is the one IP has now. -/
def CopyCurrent (s : Stack R MB) : Prop := s.ip.host.six.changes = s.generation

/-- Link's loop leaves fewer notices, or there was none and it changed only Link. -/
private theorem drain_left {V : Type} {upper : Upper V} {now : U64} {n : Nat} {link : StackEffect.DrainLink}
    {ip : StackEffect.DrainIp R MB} {u : V} {out} (run : StackEffect.DrainRun upper now link ip u out)
    (counted : NoticesLeft now n link) :
    (∃ fewer < n, NoticesLeft now fewer out.1) ∨
      (link.owed_up_len = 0#usize ∧ out.1.owed_up_len = 0#usize ∧ out.2 = (ip, u) ∧ NoticesLeft now n out.1) := by
  induction run generalizing n with
  | stop pull =>
    obtain ⟨none_, left⟩ := counted.pull_nothing pull
    exact .inr ⟨none_, left, rfl, counted.pull pull⟩
  | taken pull _ _ _ => exact (LinkLayerTop.pull_ne_taken _ _ _ pull).elim
  | up pull _ _ _ _ _ ih =>
    obtain ⟨_, fewer, counted⟩ := counted.pull_up pull
    rcases ih counted with ⟨_, less, left⟩ | ⟨_, _, _, left⟩
    · exact .inl ⟨_, less.trans fewer, left⟩
    · exact .inl ⟨_, fewer, left⟩

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What a pull phase did when Link had no notice: IP is untouched, and the sockets heard the transports alone. -/
structure PulledQuiet (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (n : Nat)
    (start final : Stack R MB) (before after : Socks) : Prop where
  none_ : start.link.owed_up_len = 0#usize
  left : final.link.owed_up_len = 0#usize
  ip : final.ip = start.ip
  counted : NoticesLeft start.last_now n final.link
  reports : sockets.upper.SocketSet.pull_transports tcp udp before start.last_now = ok after

/-- **After a pull phase** the copy of IP's addresses is current, and Link has fewer notices left, or it had none. -/
theorem pull_phase_left {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool} {n : Nat}
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after))
    (counted : NoticesLeft start.stack.last_now n start.stack.link) :
    CopyCurrent final.stack ∧ (CopyCurrent start.stack →
      (∃ fewer < n, NoticesLeft start.stack.last_now fewer final.stack.link) ∨
        PulledQuiet tcp udp n start.stack final.stack before after) := by
  obtain ⟨drained, copied, heard, pulled, changed, calls⟩ := pull_phase_calls run
  obtain ⟨_, read, generation, marks, same, copy⟩ := maintenance_sync_generation calls.copy
  cases Library.ok_inj read
  have kept : copied.link = drained.link ∧ copied.ip = drained.ip := by
    cases changed with
    | false => rw [same rfl]; exact ⟨rfl, rfl⟩
    | true => exact ⟨(copied_preserves_layers (copy rfl)).1, (copied_preserves_layers (copy rfl)).2.1⟩
  rw [calls.returned]
  refine ⟨by unfold CopyCurrent; rw [kept.2]; exact generation.symm, fun current => ?_⟩
  dsimp only
  rw [kept.1]
  have quiet (none_ : start.stack.link.owed_up_len = 0#usize) (left : drained.link.owed_up_len = 0#usize)
      (ip : drained.ip = start.stack.ip) (sockets : heard = before) (clock : drained.last_now = start.stack.last_now)
      (copies : drained.generation = start.stack.generation)
      (counted : NoticesLeft start.stack.last_now n drained.link) :
      PulledQuiet tcp udp n start.stack copied before after := by
    have still : changed = false := by
      cases changed with
      | false => rfl
      | true => exact absurd (by rw [ip, copies]; exact current) (marks.mp rfl)
    subst still sockets
    have reports := calls.reports
    rw [clock] at reports
    cases calls.sync
    exact ⟨none_, by rw [kept.1]; exact left, kept.2.trans ip, by rw [kept.1]; exact counted, reports⟩
  cases calls.notices with
  | idle early =>
    have none_ : start.stack.link.owed_up_len = 0#usize := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at early
      exact UScalar.eq_of_val_eq (by have := early.1; scalar_tac)
    exact .inr (quiet none_ none_ rfl rfl rfl rfl counted)
  | drained _ loop deadline =>
    have frame := StackEffect.sync_link_due_eq _ ▸ deadline
    obtain ⟨link, ip, clock⟩ := StackEffect.sync_link_due_frame deadline
    have copies : drained.generation = start.stack.generation := by
      split at frame <;> cases Library.ok_inj frame <;> rfl
    rw [link]
    rcases drain_left loop counted with fewer | ⟨none_, left, same, counted⟩
    · exact .inl fewer
    · obtain ⟨sameIp, sockets⟩ := Prod.mk.inj same
      exact .inr (quiet none_ (by rw [link]; exact left) (ip.trans sameIp) sockets clock copies
        (by rw [link]; exact counted))

/-- A pull phase leaves the turn of the lookups. -/
theorem pull_phase_keeps_lookups {start final : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp start before = ok (quiet, final, after)) :
    final.stack.lookups = start.stack.lookups := by
  obtain ⟨drained, _, _, _, changed, calls⟩ := pull_phase_calls run
  obtain ⟨_, _, _, _, same, copy⟩ := maintenance_sync_generation calls.copy
  rw [calls.returned]
  have pulled : drained.lookups = start.stack.lookups := by
    cases calls.notices with
    | idle => rfl
    | drained _ _ deadline =>
      rw [StackEffect.sync_link_due_run] at deadline
      cases Library.ok_inj deadline; rfl
  cases changed with
  | false => rw [same rfl]; exact pulled
  | true =>
    obtain ⟨_, _, _, _, _, kept, _⟩ := copied_preserves_layers (copy rfl)
    exact kept.trans pulled

/-- TCP's reports, pulled one by one, leave it no more to send. -/
private theorem reports_taken_work (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    {now : U64}
    {ts out : sockets.tcp.TcpSockets TM TE B G C O} (taken : StackEffect.ReportsTaken tcp now ts out) :
    tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst out.host ≤
      tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst ts.host := by
  have one {ts mid : sockets.tcp.TcpSockets TM TE B G C O} {more : Bool}
      (pulled : sockets.tcp.TcpSockets.pull_one tcp ts now = ok (more, mid)) :
      tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst mid.host ≤
        tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst ts.host := by
    obtain ⟨answer, host, pull, shape⟩ := StackEffect.tcpSockets_pull_one_iff.mp pulled
    have work := tcpEgressWork_le_of_workLe _ (TcpTop.pull_work_le laws pull)
    rcases answer with (_ | _ | _) | _ | _
    case Up.Report => obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_keep_report_iff.mp shape.2; exact work
    all_goals obtain ⟨_, rfl⟩ := shape; exact work
  induction taken with
  | last pulled => exact one pulled
  | more pulled _ ih => exact ih.trans (one pulled)

/-- The transports' reports, pulled: TCP has no more to send, and UDP was pulled too, or it is as it was and waits for
nothing. -/
theorem pull_transports_left (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) {now : U64}
    {before after : Socks} (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst after.tcp.host ≤
        tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst before.tcp.host ∧
      ((after.udp = before.udp ∧ sockets.udp.UdpSockets.waiting udp before.udp = ok false) ∨
        ∃ handed, sockets.udp.UdpSockets.pull_all udp before.udp now = ok (handed, after.udp)) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨found, mid⟩, pull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  have work : tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst marked.host ≤
      tcpEgressWork tcp.fictionet_layer_tcpmemoryMemoryInst before.tcp.host := by
    have less := reports_taken_work laws (StackEffect.tcpSockets_pull_reports_taken pull)
    split at mark <;> cases Library.ok_inj mark <;> exact less
  obtain ⟨quiet, asked, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    cases Library.ok_inj run
    refine ⟨work, .inl ⟨rfl, ?_⟩⟩
    split at asked
    · obtain ⟨waits, read, asked⟩ := Library.bind_ok_inv asked
      obtain rfl : waits = false := by simpa using Library.ok_inj asked
      exact read
    · cases Library.ok_inj asked
  | false =>
    obtain ⟨handed, _, pulled, rfl⟩ := StackEffect.pull_transports_udp run
    exact ⟨work, .inr ⟨handed, pulled⟩⟩

end StackGlue.Poll
