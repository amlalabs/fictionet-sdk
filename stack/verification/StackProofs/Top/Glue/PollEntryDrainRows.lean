import StackProofs.Top.Glue.PollEntryAddressedPulls
import StackProofs.Top.Glue.PollTcpPrepareRows

/-! Match native link report drains across row-agreeing TCP tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "SocketOps" => socketUpper tcp udp

/-- Replace the TCP row table while retaining both sockets and their scheduling fields. -/
def socketWithRows (set : Socks) (rows : C) : Socks :=
  { set with tcp := { set.tcp with host := { set.tcp.host with rows } } }

/-- Native unblocking uses the same deferral updates on row-agreeing tables. -/
theorem socket_unblocked_rows (law : RowsLawful TcpRows)
    {before after : Socks} {other : C} (same : RowsAgree TcpRows before.tcp.host.rows other)
    (run : (SocketOps).unblocked before = ok after) :
    ∃ written, (SocketOps).unblocked (socketWithRows before other) = ok (socketWithRows after written) ∧
      RowsAgree TcpRows after.tcp.host.rows written := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = _ at run
  change ∃ written, sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp
    (socketWithRows before other) = _ ∧ _
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run ⊢
  rw [Std.bind_ok] at run
  obtain ⟨t, nativeTcp, run⟩ := Library.bind_ok_inv run
  obtain ⟨u, nativeUdp, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨written, wrote, agreed⟩ := tcp_unblocked_rows law same nativeTcp
  exact ⟨written, by simp [socketWithRows, wrote, nativeUdp], agreed⟩

private theorem socket_failed_v6_rows (law : RowsLawful TcpRows)
    {before after : Socks} {other : C} {now token : U64} (same : RowsAgree TcpRows before.tcp.host.rows other)
    (run : (SocketOps).failed_v6 before now token = ok after) :
    ∃ written, (SocketOps).failed_v6 (socketWithRows before other) now token = ok (socketWithRows after written) ∧
      RowsAgree TcpRows after.tcp.host.rows written := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp before now token = _ at run
  change ∃ written, sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp
    (socketWithRows before other) now token = _ ∧ _
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run ⊢
  obtain ⟨t, nativeTcp, run⟩ := Library.bind_ok_inv run
  obtain ⟨u, nativeUdp, run⟩ := Library.bind_ok_inv run
  obtain ⟨drained, nativeDrain, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨written, wrote, agreed⟩ := tcp_failed_v6_rows law same nativeTcp
  rcases drained with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨written, by simp [socketWithRows, wrote, nativeUdp, nativeDrain], agreed⟩

private theorem drain_run_rows (law : RowsLawful TcpRows)
    {start : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {now : U64}
    {before : Socks} {out : StackDriven.LinkState × StackDriven.IpState R MB × Socks}
    (run : StackEffect.DrainRun SocketOps now start ip before out) :
    ∀ {other : C}, RowsAgree TcpRows before.tcp.host.rows other →
      ∃ written, StackEffect.DrainRun SocketOps now start ip (socketWithRows before other)
        (out.1, out.2.1, socketWithRows out.2.2 written) ∧
        RowsAgree TcpRows out.2.2.tcp.host.rows written := by
  induction run with
  | stop read =>
    intro other same
    exact ⟨other, .stop read, same⟩
  | taken read unblocked _ ih =>
    intro other same
    obtain ⟨_, unblocked', kept⟩ := socket_unblocked_rows law same unblocked
    obtain ⟨last, rest, final⟩ := ih kept
    exact ⟨last, .taken read unblocked' rest, final⟩
  | @up _ _ _ _ _ before handedSet _ _ failure _ read delivered failed handed unblocked _ ih =>
    intro other same
    have lifted : ∃ rows,
        (match (generalizing := false) failure with
        | none => ok (socketWithRows before other)
        | some token => (SocketOps).failed_v6 (socketWithRows before other) now token) =
          ok (socketWithRows handedSet rows) ∧ RowsAgree TcpRows handedSet.tcp.host.rows rows := by
      cases failure with
      | none =>
        cases Library.ok_inj handed
        exact ⟨other, rfl, same⟩
      | some token => exact socket_failed_v6_rows law same handed
    obtain ⟨_, handed', kept⟩ := lifted
    obtain ⟨_, unblocked', kept⟩ := socket_unblocked_rows law kept unblocked
    obtain ⟨last, rest, final⟩ := ih kept
    exact ⟨last, .up read delivered failed handed' unblocked' rest, final⟩

/-- The native link drain has the same Link, IP, and UDP outcome under the
reached row view, with each TCP table using its own real writeback. -/
theorem drain_link_up_rows (law : RowsLawful TcpRows)
    {stack next : Stack R MB} {before after : Socks} {other : C}
    (same : RowsAgree TcpRows before.tcp.host.rows other)
    (run : Stack.drain_link_up SocketOps stack before = ok (next, after)) :
    ∃ written, Stack.drain_link_up SocketOps stack (socketWithRows before other) =
      ok (next, socketWithRows after written) ∧ RowsAgree TcpRows after.tcp.host.rows written := by
  unfold Stack.drain_link_up at run ⊢
  obtain ⟨⟨link, ip, middle⟩, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have exactRun := (StackEffect.drain_link_up_loop_iff SocketOps stack.link stack.ip before
    stack.last_now (link, ip, middle)).1 read
  obtain ⟨written, rowsRun, kept⟩ := drain_run_rows law exactRun same
  have read' := (StackEffect.drain_link_up_loop_iff SocketOps stack.link stack.ip
    (socketWithRows before other) stack.last_now (link, ip, socketWithRows middle written)).2 rowsRun
  exact ⟨written, by simp only [read', Std.bind_ok, uncurry_apply_pair, sync], kept⟩

/-- Replay the real link notices, failure callbacks, and final idle read under row agreement. -/
theorem drain_link_up_addressed_reaches_by_rows
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {next : Stack R MB}
    {before after : Socks} {control : Control} {deviceMtu : U32}
    (rows : RowsLawful TcpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (ran : Stack.drain_link_up SocketOps s.stack before = ok (next, after)) :
    ∃ final, PollReach tcp udp (openPollApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows { s with stack := next } after control final ∧
      next.last_now = s.stack.last_now ∧ next.turn = s.stack.turn ∧
      next.link_due.val = min next.link.due.val next.link.arp_due.val ∧
      after.tcp.host.too_big = before.tcp.host.too_big ∧ after.udp.udp.too_big = before.udp.udp.too_big := by
  obtain ⟨written, native, kept⟩ := drain_link_up_rows rows related.1 ran
  have reached : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial
      (joinedView s (socketWithRows before joined.upper.first.rows) control) := related.2 ▸ prior
  obtain ⟨_, drain, stopped, clock, turn, due, tcpNotice, udpNotice⟩ :=
    drain_link_up_reaches tcp udp (control := control) reached native (failed_v6_report_reaches entries)
  exact ⟨_, idle_link_pull_reaches drain stopped, ⟨kept, rfl⟩,
    clock, turn, due, tcpNotice, udpNotice⟩

/-- Replay the maintenance prefix of a later poll on the reached row view. -/
theorem poll_maintenance_addressed_reaches_by_rows
    {initial joined : Layers} {s : iface.InterfaceOf R MB} {next : Stack R MB}
    {before after : Socks} {control : Control} {deviceMtu : U32} {changed : Bool}
    (rows : RowsLawful TcpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (prior : PollReach tcp udp (openPollApi tcp udp deviceMtu) initial joined)
    (related : RelatedByRows TcpRows s before control joined)
    (linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (ran : Stack.poll_maintenance_now SocketOps s.stack before = ok (changed, next, after)) :
    ∃ final, PollReach tcp udp (openPollApi tcp udp deviceMtu) initial final ∧
      RelatedByRows TcpRows { s with stack := next } after control final ∧
      next.last_now = s.stack.last_now ∧ next.turn = s.stack.turn ∧
      next.link_due.val = min next.link.due.val next.link.arp_due.val ∧
      after.tcp.host.reports_owed = false ∧
      after.tcp.host.too_big = before.tcp.host.too_big ∧ after.udp.udp.too_big = before.udp.udp.too_big ∧
      (after.udp_quiet = true →
        after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) := by
  rw [poll_maintenance_now_eq] at ran
  obtain ⟨⟨lower, afterLink⟩, drain, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨afterPull, pulled, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, synced⟩, syncedRun, ran⟩ := Library.bind_ok_inv ran
  have result := Library.ok_inj ran
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl, rfl⟩ := result
  have lowerReady : ∃ current, PollReach tcp udp (openPollApi tcp udp deviceMtu) initial current ∧
      RelatedByRows TcpRows { s with stack := lower } afterLink control current ∧
      lower.last_now = s.stack.last_now ∧ lower.turn = s.stack.turn ∧
      lower.link_due.val = min lower.link.due.val lower.link.arp_due.val ∧
      afterLink.tcp.host.too_big = before.tcp.host.too_big ∧
      afterLink.udp.udp.too_big = before.udp.udp.too_big := by
    split at drain
    · obtain ⟨final, reached, kept, clock, turn, due, tcpNotice, udpNotice⟩ :=
        drain_link_up_addressed_reaches_by_rows rows entries prior related drain
      exact ⟨final, reached, kept, clock, turn, due, tcpNotice, udpNotice⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj drain
      exact ⟨joined, prior, related, rfl, rfl, linkDue, rfl, rfl⟩
  obtain ⟨current, reached, kept, clock, turn, due, tcpNotice, udpNotice⟩ := lowerReady
  obtain ⟨final, reachedAfter, keptAfter⟩ := pull_transports_addressed_reaches_by_rows
    rows reached kept pulled
  obtain ⟨reports, tcpPull, udpPull, udpQuiet⟩ := pull_transports_facts tcp udp pulled
  obtain ⟨linkSame, ipSame, turnSame, clockSame, dueSame, _, _⟩ :=
    sync6_related { s with stack := lower } afterPull syncedRun (control := control) rfl
  refine ⟨final, reachedAfter, ⟨keptAfter.1, ?_⟩, clockSame.trans clock, turnSame.trans turn,
    by rw [dueSame, linkSame]; exact due, reports, tcpPull.trans tcpNotice, udpPull.trans udpNotice, udpQuiet⟩
  calc
    final = _ := keptAfter.2
    _ = _ := by simp only [joinedView, linkSame, ipSame, turnSame]

#print axioms drain_link_up_rows
#print axioms drain_link_up_addressed_reaches_by_rows
#print axioms poll_maintenance_addressed_reaches_by_rows

end StackGlue.Poll
