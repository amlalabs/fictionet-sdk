import StackProofs.Effect.Sockets.RoomsEnded
import StackProofs.Effect.Sockets.TcpLeaving
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.Sockets.UdpSettle
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.PollReturnsTcpClose
import StackProofs.Top.Glue.PollReturnsWake

/-! # The end of a poll, and the read of the bindings that still acquire an address, return

The sweep settles each connection whose socket is gone, over TCP's rows, and then asks
whether one is left or a deadline stands. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}

/-- Settling one row of the table keeps it live. -/
theorem TcpTableLive.settled (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ settled next, StackEffect.TcpSettled p.tcp one.host at_ settled next ∧
      ∀ two : p.TcpTable, two.host = next → two.now = one.now → TcpTableLive p m two := by
  obtain ⟨settled, next, run⟩ := live.settle at_
  exact ⟨settled, next, run, fun two same clock =>
    live.ran (TcpTableRanCalls.of_settle (two := two) (opens := fun _ => True) p.storage.tcpMemory trivial
      (by rw [same]; exact run) clock).choose_spec.2.ran⟩

private theorem swept_returns (rows : Usize) : ∀ (left : Nat) {table : p.TcpTable} (at_ : Usize),
    rows.val - at_.val ≤ left → TcpTableLive p m table →
    ∃ after, StackEffect.Swept p.tcp rows at_ table after ∧ TcpTableLive p m after := by
  intro left
  induction left with
  | zero =>
    intro table at_ bound live
    exact ⟨_, .over (by intro more; change at_.val < rows.val at more; omega), live⟩
  | succ left ih =>
    intro table at_ bound live
    by_cases more : at_ < rows
    · have inside : at_.val < rows.val := more
      obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have closer : rows.val - next.val ≤ left := by rw [sum]; change rows.val - (at_.val + 1) ≤ left; omega
      obtain ⟨settled, host, settles, after⟩ := live.settled at_
      obtain ⟨entries, back, reads, borrow, _⟩ := p.storage.tcpEntries table.entries
      have asks := (StackEffect.tcpSockets_leaving_iff (i := at_)).mpr ⟨entries, reads, rfl⟩
      cases gone : entries[at_]?.any StackEffect.isLeaving <;> rw [gone] at asks
      · obtain ⟨_, rest, live⟩ := ih next closer live
        exact ⟨_, .stays more adds asks rest, live⟩
      · cases settled with
        | false =>
          obtain ⟨_, rest, live⟩ := ih next closer (after { table with host } rfl rfl)
          exact ⟨_, .owes more adds asks settles rest, live⟩
        | true =>
          obtain ⟨_, rest, live⟩ := ih next closer (after { table with host, entries := _ } rfl rfl)
          exact ⟨_, .frees more adds asks settles borrow rest, live⟩
    · exact ⟨_, .over more, live⟩

private theorem TcpTableLive.rows_returns (live : TcpTableLive p m one) :
    ∃ rows, sockets.tcp.TcpSockets.rows p.tcp one = ok rows := by
  rw [StackEffect.tcpSockets_rows_eq]
  exact live.count

theorem TcpTableLive.wake_returns (live : TcpTableLive p m one) : ∃ wake,
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok wake := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨wake, run, _⟩ := (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (memoryOf := fun _ => none)).wake rel
  exact ⟨wake, (TcpLayerTop.wake_mtu _ m.base.mtu).symm.trans run⟩

theorem TcpTableLive.settle_pending (live : TcpTableLive p m one) :
    ∃ told next, sockets.tcp.TcpSockets.settle_pending p.tcp one = ok (told, next) ∧ TcpTableLive p m next := by
  obtain ⟨_, pulled, pulls, live⟩ := live.pull_reports one.now
  obtain ⟨rows, counts⟩ := live.rows_returns
  obtain ⟨swept, walk, live⟩ := swept_returns rows _ 0#usize (Nat.le_refl _) live
  have sweeps := StackEffect.tcpSockets_sweep_leaving_iff.mpr ⟨_, _, pulls, counts, walk⟩
  obtain ⟨rows', counts'⟩ := live.rows_returns
  obtain ⟨entries, _, reads, _⟩ := p.storage.tcpEntries swept.entries
  have asks := StackEffect.tcpSockets_any_leaving_iff.mpr ⟨rows', counts', .inr ⟨entries, reads, rfl⟩⟩
  obtain ⟨wake, wakes⟩ := live.wake_returns
  cases any : (entries.val.take rows'.val).any StackEffect.isLeaving <;> rw [any] at asks
  · by_cases named : swept.count = 0#usize
    · exact ⟨_, _, StackEffect.tcpSockets_settle_pending_iff.mpr
        ⟨_, _, sweeps, asks, .inr (.inl ⟨rfl, named, wake, wakes, rfl⟩)⟩, live.of_host rfl⟩
    · exact ⟨_, _, StackEffect.tcpSockets_settle_pending_iff.mpr
        ⟨_, _, sweeps, asks, .inr (.inr ⟨rfl, named, rfl⟩)⟩, live.of_host rfl⟩
  · exact ⟨_, _, StackEffect.tcpSockets_settle_pending_iff.mpr
      ⟨_, _, sweeps, asks, .inl ⟨rfl, rfl⟩⟩, live.of_host rfl⟩

private theorem finish_tcp_returns {ss : p.Sockets} (tables : PollTables p m ss) :
    ∃ told next, sockets.upper.SocketSet.finish_tcp_poll p.tcp p.udp ss = ok (told, next) ∧ next.udp = ss.udp := by
  unfold sockets.upper.SocketSet.finish_tcp_poll
  split
  · have rest : ∀ entries epoch room_given, ∃ told next, sockets.tcp.TcpSockets.settle_pending p.tcp
        { ss.tcp with touched := false, called := false, reported := false, entries, epoch, room_given } =
          ok (told, next) := fun _ _ _ =>
      let ⟨told, next, run, _⟩ := (tables.tcp.of_host (two := { ss.tcp with
        touched := false, called := false, reported := false, entries := _, epoch := _, room_given := _ })
        rfl).settle_pending
      ⟨told, next, run⟩
    obtain ⟨held, back, _, lent, _⟩ := p.storage.tcpEntries ss.tcp.entries
    obtain ⟨left, forgot, _⟩ := StackEffect.forget_rooms_spec held
    split <;> simp only [lift, lent, forgot, Std.bind_ok, uncurry_apply_pair]
    · split <;> simp only [Std.bind_ok, uncurry_apply_pair] <;> split
      all_goals first
        | exact ⟨_, _, rfl, rfl⟩
        | (obtain ⟨_, _, run⟩ := rest _ _ _
           refine ⟨_, _, by rw [run, Std.bind_ok, uncurry_apply_pair], ?_⟩
           rfl)
    · split
      · obtain ⟨_, _, run⟩ := rest _ _ _
        refine ⟨_, _, by rw [run, Std.bind_ok, uncurry_apply_pair], ?_⟩
        rfl
      · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

theorem sweep_returns (p : PublicProfile) : SweepReturns p := by
  intro m ss tables
  obtain ⟨told, next, ran, same⟩ := finish_tcp_returns tables
  unfold sockets.upper.SocketSet.finish_egress_poll
  rw [ran, Std.bind_ok, uncurry_apply_pair]
  split
  · obtain ⟨_, sweeps, -⟩ := StackEffect.udpSockets_sweep_leaving_spec p.storage.udpLayer p.storage.udpEntries
      p.storage.udpMemory (before := next.udp) (by rw [same]; exact tables.udp.count)
    exact ⟨_, _, by rw [sweeps, Std.bind_ok]⟩
  · exact ⟨_, _, rfl⟩

theorem bootstrap_read_returns (p : PublicProfile) : BootstrapReadReturns p := by
  intro m ss tables
  obtain ⟨active, reads, _⟩ := udp_acquiring_iff p.udp p.storage.udpLayer.rows ss.udp tables.udp.count
  obtain ⟨gen, sets⟩ : ∃ gen, facade.aux_gen_set ss.config_gen active = ok gen := by
    obtain ⟨_, shifts, _⟩ := Library.ok_of_spec
      (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 63#i32) (by decide) (by decide))
    unfold facade.aux_gen_set AUX_GEN_BIT
    simp only [shifts, lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap
  simp only [reads, sets, Std.bind_ok]
  exact ⟨_, _, rfl, tables.tcp, tables.udp⟩

#print axioms sweep_returns
#print axioms bootstrap_read_returns

end StackGlue.Poll
