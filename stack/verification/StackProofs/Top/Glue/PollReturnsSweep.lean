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

private theorem leaving_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ gone, sockets.tcp.TcpSockets.leaving p.tcp table at_ = ok gone := by
  unfold sockets.tcp.TcpSockets.leaving
  obtain ⟨entries, _, reads, _⟩ := p.storage.tcpEntries table.entries
  simp only [reads, Std.bind_ok, core.slice.Slice.get]
  cases entries[at_]? with
  | none => exact ⟨_, rfl⟩
  | some entry => cases state : entry.state <;> simp [state]

/-- Settling one row of the table keeps it live. -/
theorem TcpTableLive.settled (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ settled next, Tcp.settle p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ = ok (settled, next) ∧
      ∀ two : p.TcpTable, two.host = next → TcpTableLive p m two := by
  obtain ⟨settled, next, run⟩ := live.settle at_
  refine ⟨settled, next, run, fun two same => live.ran (two := two) (.of_settle (by rw [same]; exact run))⟩

private theorem sweep_loop_returns (rows : Usize) : ∀ (left : Nat) {table : p.TcpTable} (freed : Bool) (at_ : Usize),
    rows.val - at_.val ≤ left → TcpTableLive p m table →
    ∃ freed' after, sockets.tcp.TcpSockets.sweep_leaving_loop p.tcp table freed rows at_ = ok (freed', after) ∧
      TcpTableLive p m after := by
  intro left
  induction left with
  | zero =>
    intro table freed at_ bound live
    rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def, ite_eq_right (by
      intro more; change at_.val < rows.val at more; omega)]
    exact ⟨_, _, rfl, live⟩
  | succ left ih =>
    intro table freed at_ bound live
    rw [sockets.tcp.TcpSockets.sweep_leaving_loop.eq_def]
    split
    · rename_i more
      have more : at_.val < rows.val := more
      obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have closer : rows.val - next.val ≤ left := by rw [sum]; change rows.val - (at_.val + 1) ≤ left; omega
      obtain ⟨gone, reads⟩ := leaving_returns table at_
      obtain ⟨settled, host, settles, after⟩ := live.settled at_
      obtain ⟨entries, back, _, borrow, _⟩ := p.storage.tcpEntries table.entries
      simp only [reads, adds, Std.bind_ok]
      cases gone with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
        exact ih _ _ closer live
      | true =>
        simp only [↓reduceIte, settles, Std.bind_ok, uncurry_apply_pair]
        cases settled with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
          exact ih _ _ closer (after _ (by rfl))
        | true =>
          simp only [↓reduceIte, borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
          cases entries[at_]? <;> simp only [Std.bind_ok, uncurry_apply_pair] <;>
            exact ih _ _ closer (after _ (by rfl))
    · exact ⟨_, _, rfl, live⟩

private theorem any_leaving_loop_returns (table : p.TcpTable) (rows : Usize) : ∀ (left : Nat) (at_ : Usize),
    rows.val - at_.val ≤ left → ∃ any, sockets.tcp.TcpSockets.any_leaving_loop p.tcp table rows at_ = ok any := by
  intro left
  induction left with
  | zero =>
    intro at_ bound
    rw [sockets.tcp.TcpSockets.any_leaving_loop.eq_def, ite_eq_right (by
      intro more; change at_.val < rows.val at more; omega)]
    exact ⟨_, rfl⟩
  | succ left ih =>
    intro at_ bound
    rw [sockets.tcp.TcpSockets.any_leaving_loop.eq_def]
    split
    · rename_i more
      have more : at_.val < rows.val := more
      obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      obtain ⟨gone, reads⟩ := leaving_returns table at_
      simp only [reads, adds, Std.bind_ok]
      cases gone with
      | true => exact ⟨_, rfl⟩
      | false => exact ih next (by rw [sum]; change rows.val - (at_.val + 1) ≤ left; omega)
    · exact ⟨_, rfl⟩

private theorem TcpTableLive.rows_returns (live : TcpTableLive p m one) :
    ∃ rows, sockets.tcp.TcpSockets.rows p.tcp one = ok rows := by
  obtain ⟨rows, counts⟩ := live.count
  refine ⟨rows, ?_⟩
  unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory
  simpa only [Std.bind_ok] using counts

theorem TcpTableLive.wake_returns (live : TcpTableLive p m one) : ∃ wake,
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok wake := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨wake, run, _⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.wake rel
  exact ⟨wake, (tcp_wake_mtu _ m.base.mtu).symm.trans run⟩

theorem TcpTableLive.settle_pending (live : TcpTableLive p m one) :
    ∃ next, sockets.tcp.TcpSockets.settle_pending p.tcp one = ok next ∧ TcpTableLive p m next := by
  obtain ⟨_, pulled, pulls, live⟩ := live.pull_reports one.now
  obtain ⟨rows, counts⟩ := live.rows_returns
  obtain ⟨_, swept, sweeps, live⟩ := sweep_loop_returns rows _ false 0#usize (Nat.le_refl _) live
  obtain ⟨rows', counts'⟩ := live.rows_returns
  obtain ⟨any, asks⟩ := any_leaving_loop_returns swept rows' _ 0#usize (Nat.le_refl _)
  obtain ⟨wake, wakes⟩ := live.wake_returns
  unfold sockets.tcp.TcpSockets.settle_pending sockets.tcp.TcpSockets.sweep_leaving sockets.tcp.TcpSockets.any_leaving
  simp only [pulls, counts, sweeps, counts', asks, Std.bind_ok, uncurry_apply_pair]
  cases any with
  | true => exact ⟨_, rfl, live.of_host rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rw [wakes, Std.bind_ok]
      exact ⟨_, rfl, live.of_host rfl⟩
    · exact ⟨_, rfl, live.of_host rfl⟩

theorem sweep_returns (p : PublicProfile) : SweepReturns p := by
  intro m ss tables
  unfold sockets.upper.SocketSet.finish_egress_poll
  split
  · have rest : ∀ epoch room_given, ∃ next, sockets.tcp.TcpSockets.settle_pending p.tcp
        { ss.tcp with touched := false, called := false, reported := false, epoch, room_given } = ok next := fun _ _ =>
      let ⟨next, run, _⟩ := (tables.tcp.of_host (two := { ss.tcp with
        touched := false, called := false, reported := false, epoch := _, room_given := _ }) rfl).settle_pending
      ⟨next, run⟩
    split <;> simp only [lift, Std.bind_ok, uncurry_apply_pair] <;> split
    all_goals first
      | exact ⟨_, _, rfl⟩
      | (obtain ⟨next, run⟩ := rest _ _
         exact ⟨_, _, by rw [run, Std.bind_ok]⟩)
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
