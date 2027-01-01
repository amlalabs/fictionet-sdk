import ClockEndProofs
import StackProofs.Effect.CountedUserTimeout
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Glue.PollReturnsTcpClose
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The settings of a TCP socket are given to the host, and `set_options` returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

theorem TcpTableLive.give (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) :
    ∃ next, sockets.tcp.TcpSockets.give p.tcp one nm setting = ok next ∧ TcpTableLive p m next := by
  suffices returns : ∃ next, sockets.tcp.TcpSockets.give p.tcp one nm setting = ok next by
    obtain ⟨next, run⟩ := returns
    exact ⟨next, run, live.ran (opens := fun _ => False) (tcp_give_ran run)⟩
  unfold sockets.tcp.TcpSockets.give
  obtain ⟨marked, marks⟩ := tcp_mark_input_returns one
  obtain ⟨_, _, ran⟩ := (live.of_host (tcp_mark_input_host marks)).host_call marked.now (.Set nm setting) nofun nofun
  simp only [marks, ran, Std.bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl⟩

private theorem TcpTableLive.give_if (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (changed : Prop) [Decidable changed] :
    ∃ next, (if changed then sockets.tcp.TcpSockets.give p.tcp one nm setting else ok one) = ok next ∧
      TcpTableLive p m next := by
  split
  · exact live.give nm setting
  · exact ⟨one, rfl, live⟩

private theorem TcpTableLive.give_unless (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName)
    {read : Result fictionet_interface_streams.tcp.TcpSetting} {setting : fictionet_interface_streams.tcp.TcpSetting}
    (reads : read = ok setting) (same : Prop) [Decidable same] :
    ∃ next, (if same then ok one else do
        let setting ← read
        sockets.tcp.TcpSockets.give p.tcp one nm setting) = ok next ∧ TcpTableLive p m next := by
  split
  · exact ⟨one, rfl, live⟩
  · simpa only [reads, Std.bind_ok] using live.give nm setting

private theorem same_hop_limit_returns (old new : Option U8) : ∃ b, sockets.tcp.same_hop_limit old new = ok b := by
  unfold sockets.tcp.same_hop_limit
  cases old <;> cases new <;> exact ⟨_, rfl⟩

private theorem hop_limit_setting_returns (limit : Option U8) : ∃ s, sockets.tcp.hop_limit_setting limit = ok s := by
  unfold sockets.tcp.hop_limit_setting
  cases limit <;> exact ⟨_, rfl⟩

private theorem is_cubic_returns (algorithm : sockets.tcp.Algorithm) : ∃ b, sockets.tcp.is_cubic algorithm = ok b := by
  unfold sockets.tcp.is_cubic
  cases algorithm <;> exact ⟨_, rfl⟩

private theorem same_algorithm_returns (old new : sockets.tcp.Algorithm) :
    ∃ b, sockets.tcp.same_algorithm old new = ok b := by
  unfold sockets.tcp.same_algorithm
  obtain ⟨_, one⟩ := is_cubic_returns old
  obtain ⟨_, two⟩ := is_cubic_returns new
  simp only [one, two, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem TcpTableLive.give_changed (live : TcpTableLive p m one) (nm : fictionet_interface_streams.tcp.TcpName)
    (old new : sockets.tcp.Settings) :
    ∃ next, sockets.tcp.TcpSockets.give_changed p.tcp one nm old new = ok next ∧ TcpTableLive p m next := by
  suffices returns : ∃ next, sockets.tcp.TcpSockets.give_changed p.tcp one nm old new = ok next by
    obtain ⟨next, run⟩ := returns
    exact ⟨next, run, live.ran (opens := fun _ => False) (tcp_give_changed_ran run)⟩
  unfold sockets.tcp.TcpSockets.give_changed sockets.tcp.same_settings
  obtain ⟨hops, sameHops⟩ := same_hop_limit_returns old.hop_limit new.hop_limit
  obtain ⟨algorithms, sameAlgorithms⟩ := same_algorithm_returns old.algorithm new.algorithm
  simp only [sameHops, sameAlgorithms, Std.bind_ok]
  split
  · exact ⟨_, rfl⟩
  · unfold sockets.tcp.TcpSockets.give_each
    obtain ⟨t1, run1, live1⟩ := live.give_if nm (.AckDelayMs new.ack_delay_ms) (new.ack_delay_ms != old.ack_delay_ms)
    obtain ⟨t2, run2, live2⟩ := live1.give_if nm (.Timestamps new.timestamps) (new.timestamps != old.timestamps)
    obtain ⟨t3, run3, live3⟩ := live2.give_if nm (.Nagle new.nagle) (new.nagle != old.nagle)
    obtain ⟨hop, hopEq⟩ := same_hop_limit_returns new.hop_limit old.hop_limit
    obtain ⟨_, limit⟩ := hop_limit_setting_returns new.hop_limit
    obtain ⟨t4, run4, live4⟩ := live3.give_unless nm limit (hop = true)
    obtain ⟨t5, run5, live5⟩ := live4.give_if nm (.Tos new.tos) (new.tos != old.tos)
    obtain ⟨algorithm, algorithmEq⟩ := same_algorithm_returns new.algorithm old.algorithm
    obtain ⟨cubic, cubicEq⟩ := is_cubic_returns new.algorithm
    obtain ⟨t6, run6, live6⟩ : ∃ next, (if algorithm = true then ok t5 else do
        let b ← sockets.tcp.is_cubic new.algorithm
        sockets.tcp.TcpSockets.give p.tcp t5 nm (.Cubic b)) = ok next ∧ TcpTableLive p m next := by
      split
      · exact ⟨t5, rfl, live5⟩
      · simpa only [cubicEq, Std.bind_ok] using live5.give nm (.Cubic cubic)
    obtain ⟨timeout, counted⟩ := StackEffect.counted_user_timeout_returns new.user_timeout_us
    obtain ⟨t7, run7, live7⟩ := live6.give_if nm (.UserTimeoutMs timeout) (new.user_timeout_us != old.user_timeout_us)
    simp only [run1, run2, run3, hopEq, run4, run5, algorithmEq, run6, counted, run7, Std.bind_ok]
    split
    · obtain ⟨t8, run8, live8⟩ := live7.give nm (.KeepAliveIntvlMs new.keep_alive_ms)
      obtain ⟨t9, run9, _⟩ := live8.give nm (.KeepAliveMs new.keep_alive_ms)
      simp only [run8, run9, Std.bind_ok]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem tcp_settings_at_returns (table : p.TcpTable) (at_ : Usize) :
    ∃ settings, sockets.tcp.TcpSockets.settings_at p.tcp table at_ = ok settings := by
  unfold sockets.tcp.TcpSockets.settings_at
  obtain ⟨entries, _, borrow, _⟩ := p.storage.tcpEntries table.entries
  simp only [borrow, Std.bind_ok, core.slice.Slice.get]
  cases entries[at_]? <;> simp

private theorem millis_returns (duration : core.time.Duration) :
    ∃ n ms, fictionet_core.Time.micros_of duration = ok n ∧ core.num.U64.div_ceil n 1000#u64 = ok ms := by
  obtain ⟨n, counted, _⟩ := ClockEnd.micros_of_spec duration
  obtain ⟨ms, whole, _⟩ := Library.ok_of_spec (core.num.U64.div_ceil.spec_bounds n 1000#u64 (by decide))
  exact ⟨n, ms, counted, whole⟩

private theorem millis_or_far_returns (duration : Option core.time.Duration) :
    ∃ ms, sockets.tcp.millis_or_far duration = ok ms := by
  cases duration with
  | none => exact ⟨_, rfl⟩
  | some duration =>
    obtain ⟨_, ms, counted, whole⟩ := millis_returns duration
    exact ⟨ms, by simp only [sockets.tcp.millis_or_far, counted, whole, Std.bind_ok]⟩

private theorem user_timeout_us_returns (duration : Option core.time.Duration) :
    ∃ us, sockets.tcp.user_timeout_us duration = ok us := by
  unfold sockets.tcp.user_timeout_us
  cases duration with
  | none => exact ⟨_, rfl⟩
  | some duration =>
    obtain ⟨_, counted, _⟩ := ClockEnd.micros_of_spec duration
    simp only [counted, Std.bind_ok]
    split
    · obtain ⟨_, less, -⟩ := Library.ok_of_spec (U64.sub_spec (x := sockets.tcp.FAR) (y := 1#u64) (by
        simp [sockets.tcp.FAR, core.num.U64.MAX, U64.rMax]))
      exact ⟨_, less⟩
    · exact ⟨_, rfl⟩

private theorem ack_delay_ms_returns (duration : Option core.time.Duration) :
    ∃ ms, sockets.tcp.ack_delay_ms duration = ok ms := by
  unfold sockets.tcp.ack_delay_ms
  cases duration with
  | none =>
    simp only [Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  | some duration =>
    obtain ⟨_, _, counted, whole⟩ := millis_returns duration
    simp only [counted, whole, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩

theorem PublicReached.setTcpOptions_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (options : sockets.tcp.TcpOptions) :
    (PublicAsk.setTcpOptions handle minted options : PublicAsk p).Returns before := by
  simp only [PublicAsk.Returns, StackEffect.tcp_view_set_options]
  suffices returns : ∃ r, sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle options = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  unfold sockets.tcp.TcpSockets.set_options
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨old, olds⟩ := tcp_settings_at_returns before.sockets.tcp slot
    obtain ⟨delay, delays⟩ := ack_delay_ms_returns options.ack_delay
    obtain ⟨timeout, timeouts⟩ := user_timeout_us_returns options.timeout
    obtain ⟨alive, alives⟩ := millis_or_far_returns options.keep_alive
    obtain ⟨entries, back, _, borrow, _⟩ := p.storage.tcpEntries before.sockets.tcp.entries
    have rest : ∀ (written : p.TE) (new : sockets.tcp.Settings), ∃ r, (do
        let o ← sockets.tcp.TcpSockets.name_at p.tcp { before.sockets.tcp with entries := written } slot
        match o with
        | none => ok (core.result.Result.Ok (), { before.sockets.tcp with entries := written })
        | some nm =>
          let self1 ← sockets.tcp.TcpSockets.give_changed p.tcp { before.sockets.tcp with entries := written } nm old new
          ok (core.result.Result.Ok (), self1)) =
        (ok r : Result (core.result.Result Unit sockets.tcp.OptionsError × p.TcpTable)) := by
      intro written new
      obtain ⟨nm, named⟩ := tcp_name_at_returns { before.sockets.tcp with entries := written } slot
      simp only [named, Std.bind_ok]
      cases nm with
      | none => exact ⟨_, rfl⟩
      | some nm =>
        obtain ⟨_, run, _⟩ := (reached.tcpLive.of_host (two := { before.sockets.tcp with entries := written }) rfl).give_changed
          nm old new
        simp only [run, Std.bind_ok]
        exact ⟨_, rfl⟩
    simp only [olds, delays, timeouts, alives, borrow, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut]
    repeat' split
    all_goals simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    all_goals first | exact rest _ _ | exact ⟨_, rfl⟩

#print axioms TcpTableLive.give_changed
#print axioms PublicReached.setTcpOptions_returns

end StackGlue.Poll
