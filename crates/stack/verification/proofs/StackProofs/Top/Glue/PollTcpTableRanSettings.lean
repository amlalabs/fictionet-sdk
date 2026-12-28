import StackProofs.Effect.CountedUserTimeout
import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_millis_or_far
import FictionetStack.Groups.sockets_tcp_user_timeout_us
import FictionetStack.Groups.sockets_tcp_OptionsError
import FictionetStack.Groups.sockets_tcp_TcpOptions

/-! # `set_options` and the settings an open gives, as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

variable (tcp) in
/-- The host call of `give`: SET of the setting, on the host as `mark_input` left it, at the clock of
the table, with the answer the host gave. -/
def tcpGiveCall (ts : TcpSocks) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) :
    Result (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer) := do
  let marked ← sockets.tcp.TcpSockets.mark_input tcp ts
  let said ← Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst marked.host marked.now (.Set nm setting)
  ok (.inl (.Set nm setting, tcpNoOctets), .inl (said.1, []))

/-- `give` makes the host call `tcpGiveCall` names. -/
theorem tcp_give_calls {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : sockets.tcp.TcpSockets.give tcp ts nm setting = ok ts') :
    ∃ call, tcpGiveCall tcp ts nm setting = ok call ∧ TcpTableRanCalls tcp laws mtu opens ts [call] ts' := by
  unfold sockets.tcp.TcpSockets.give at run
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨said, host⟩, call, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  exact ⟨_, by simp only [tcpGiveCall, mark, call, Std.bind_ok],
    (TcpTableRanCalls.of_host (tcp_mark_input_host mark)
      (((StackEffect.Kept.mark_input_leaves (.refl _)).of_run mark).clock)).trans
      (.of_host_call (call := .Set nm setting) ⟨nofun, nofun⟩ nofun nofun call)⟩

theorem tcp_give_ran {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : sockets.tcp.TcpSockets.give tcp ts nm setting = ok ts') : TcpTableRan tcp laws mtu opens ts ts' := by
  obtain ⟨_, _, named⟩ := tcp_give_calls (laws := laws) (mtu := mtu) run
  exact named.ran

variable (tcp) in
/-- One step of `give_each`: no call for a setting that did not change; else the host call of `give`
and the table `give` left. -/
def tcpGiveStep (ts : TcpSocks) (nm : fictionet_interface_streams.tcp.TcpName) :
    Option fictionet_interface_streams.tcp.TcpSetting → Result (HostCalls × TcpSocks)
  | none => ok ([], ts)
  | some setting => do
    let call ← tcpGiveCall tcp ts nm setting
    let next ← sockets.tcp.TcpSockets.give tcp ts nm setting
    ok ([call], next)

variable (tcp) in
/-- The host calls of `give_each`, read off its own path: one SET for each setting that differs, in the
order of the code, each on the table the one before left. -/
def tcpGiveEachCalls (ts : TcpSocks) (nm : fictionet_interface_streams.tcp.TcpName)
    (old new : sockets.tcp.Settings) : Result HostCalls := do
  let s1 ← tcpGiveStep tcp ts nm
    (if new.ack_delay_ms != old.ack_delay_ms then some (.AckDelayMs new.ack_delay_ms) else none)
  let s2 ← tcpGiveStep tcp s1.2 nm (if new.timestamps != old.timestamps then some (.Timestamps new.timestamps) else
    none)
  let s3 ← tcpGiveStep tcp s2.2 nm (if new.nagle != old.nagle then some (.Nagle new.nagle) else none)
  let b ← sockets.tcp.same_hop_limit new.hop_limit old.hop_limit
  let s4 ← if b then ok ([], s3.2) else do
    let x ← sockets.tcp.hop_limit_setting new.hop_limit
    tcpGiveStep tcp s3.2 nm (some x)
  let s5 ← tcpGiveStep tcp s4.2 nm (if new.tos != old.tos then some (.Tos new.tos) else none)
  let b1 ← sockets.tcp.same_algorithm new.algorithm old.algorithm
  let s6 ← if b1 then ok ([], s5.2) else do
    let x ← sockets.tcp.is_cubic new.algorithm
    tcpGiveStep tcp s5.2 nm (some (.Cubic x))
  let timeout ← sockets.tcp.counted_user_timeout new.user_timeout_us
  let s7 ← tcpGiveStep tcp s6.2 nm
    (if new.user_timeout_us != old.user_timeout_us then some (.UserTimeoutMs timeout) else none)
  let s8 ← tcpGiveStep tcp s7.2 nm
    (if new.keep_alive_ms != old.keep_alive_ms then some (.KeepAliveIntvlMs new.keep_alive_ms) else none)
  let s9 ← tcpGiveStep tcp s8.2 nm
    (if new.keep_alive_ms != old.keep_alive_ms then some (.KeepAliveMs new.keep_alive_ms) else none)
  ok (s1.1 ++ s2.1 ++ s3.1 ++ s4.1 ++ s5.1 ++ s6.1 ++ s7.1 ++ s8.1 ++ s9.1)

variable (tcp) in
/-- The host calls of `give_changed`: none when the settings are the same, else those of `give_each`. -/
def tcpGiveChangedCalls (ts : TcpSocks) (nm : fictionet_interface_streams.tcp.TcpName)
    (old new : sockets.tcp.Settings) : Result HostCalls := do
  let b ← sockets.tcp.same_settings old new
  if b then ok [] else tcpGiveEachCalls tcp ts nm old new

private theorem give_step {nm : fictionet_interface_streams.tcp.TcpName} {one two : TcpSocks} {cond : Bool}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (step : (if cond then sockets.tcp.TcpSockets.give tcp one nm setting else ok one) = ok two) :
    ∃ calls, tcpGiveStep tcp one nm (if cond then some setting else none) = ok (calls, two) ∧
      TcpTableRanCalls tcp laws mtu opens one calls two := by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step ⊢
    cases Library.ok_inj step
    exact ⟨[], rfl, .refl _⟩
  | true =>
    simp only [↓reduceIte] at step ⊢
    obtain ⟨call, named, ran⟩ := tcp_give_calls (laws := laws) (mtu := mtu) step
    exact ⟨[call], by simp only [tcpGiveStep, named, step, Std.bind_ok], ran⟩

private theorem give_or {nm : fictionet_interface_streams.tcp.TcpName} {one two : TcpSocks} {same : Bool} {X : Type}
    {pick : Result X} {of : X → fictionet_interface_streams.tcp.TcpSetting}
    (step : (if same then ok one else do
      let x ← pick
      sockets.tcp.TcpSockets.give tcp one nm (of x)) = ok two) :
    ∃ calls, (if same then ok ([], one) else do
        let x ← pick
        tcpGiveStep tcp one nm (some (of x))) = ok (calls, two) ∧
      TcpTableRanCalls tcp laws mtu opens one calls two := by
  cases same with
  | true =>
    simp only [↓reduceIte] at step ⊢
    cases Library.ok_inj step
    exact ⟨[], rfl, .refl _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step ⊢
    obtain ⟨x, picked, given⟩ := Library.bind_ok_inv step
    obtain ⟨call, named, ran⟩ := tcp_give_calls (laws := laws) (mtu := mtu) given
    exact ⟨[call], by simp only [picked, tcpGiveStep, named, given, Std.bind_ok], ran⟩

/-- `give_each` makes the host calls `tcpGiveEachCalls` names. -/
theorem tcp_give_each_calls {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {old new : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_each tcp ts nm old new = ok ts') :
    ∃ calls, tcpGiveEachCalls tcp ts nm old new = ok calls ∧ TcpTableRanCalls tcp laws mtu opens ts calls ts' :=
      by
  unfold sockets.tcp.TcpSockets.give_each at run
  obtain ⟨_, counted⟩ := StackEffect.counted_user_timeout_returns new.user_timeout_us
  simp only [counted, Std.bind_ok] at run
  obtain ⟨ts1, h1, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts2, h2, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts3, h3, run⟩ := Library.bind_ok_inv run
  obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts4, h4, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts5, h5, run⟩ := Library.bind_ok_inv run
  obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts6, h6, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts7, h7, run⟩ := Library.bind_ok_inv run
  obtain ⟨c1, e1, r1⟩ := give_step (laws := laws) (mtu := mtu) h1
  obtain ⟨c2, e2, r2⟩ := give_step (laws := laws) (mtu := mtu) h2
  obtain ⟨c3, e3, r3⟩ := give_step (laws := laws) (mtu := mtu) h3
  obtain ⟨c4, e4, r4⟩ := give_or (laws := laws) (mtu := mtu) h4
  obtain ⟨c5, e5, r5⟩ := give_step (laws := laws) (mtu := mtu) h5
  obtain ⟨c6, e6, r6⟩ := give_or (laws := laws) (mtu := mtu) h6
  obtain ⟨c7, e7, r7⟩ := give_step (laws := laws) (mtu := mtu) h7
  have ran : TcpTableRanCalls tcp laws mtu opens ts _ ts7 :=
    (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7
  split at run
  next differs =>
    obtain ⟨ts8, h8, h9⟩ := Library.bind_ok_inv run
    obtain ⟨k8, n8, r8⟩ := tcp_give_calls (laws := laws) (mtu := mtu) h8
    obtain ⟨k9, n9, r9⟩ := tcp_give_calls (laws := laws) (mtu := mtu) h9
    refine ⟨_, ?_, (ran.trans r8).trans r9⟩
    simp only [tcpGiveEachCalls, e1, e2, e3, hb, e4, e5, hb1, e6, counted, e7, Std.bind_ok]
    simp only [differs, ↓reduceIte, tcpGiveStep, n8, h8, n9, h9, Std.bind_ok]
  next same =>
    cases Library.ok_inj run
    refine ⟨_, ?_, ran⟩
    simp only [tcpGiveEachCalls, e1, e2, e3, hb, e4, e5, hb1, e6, counted, e7, Std.bind_ok]
    simp only [eq_false same, ↓reduceIte, tcpGiveStep, Std.bind_ok, List.append_nil]

/-- `give_changed` makes the host calls `tcpGiveChangedCalls` names. -/
theorem tcp_give_changed_calls {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {old new : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_changed tcp ts nm old new = ok ts') :
    ∃ calls, tcpGiveChangedCalls tcp ts nm old new = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  unfold sockets.tcp.TcpSockets.give_changed at run
  obtain ⟨b, same, run⟩ := Library.bind_ok_inv run
  cases b with
  | true =>
    simp only [↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨[], by simp only [tcpGiveChangedCalls, same, Std.bind_ok, ↓reduceIte], .refl _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨calls, named, ran⟩ := tcp_give_each_calls (laws := laws) (mtu := mtu) run
    exact ⟨calls, by simp only [tcpGiveChangedCalls, same, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, named], ran⟩

theorem tcp_give_changed_ran {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {old new : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_changed tcp ts nm old new = ok ts') :
      TcpTableRan tcp laws mtu opens ts ts' := by
  obtain ⟨_, _, named⟩ := tcp_give_changed_calls (laws := laws) (mtu := mtu) run
  exact named.ran

variable (tcp) in
/-- The host calls of `set_options`, read off its own path: none for a handle the table does not hold,
for a hop limit of zero, or for a row with no name; else those of `give_changed` from the settings the
entry held to the ones asked, on the table with the entry written. -/
def tcpSetOptionsCalls (ts : TcpSocks) (h : sockets.TcpHandle) (options : sockets.tcp.TcpOptions) :
    Result HostCalls := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    if options.hop_limit = some 0#u8 then ok []
    else
      let old ← sockets.tcp.TcpSockets.settings_at tcp ts at_
      let i ← sockets.tcp.ack_delay_ms options.ack_delay
      let i1 ← sockets.tcp.user_timeout_us options.timeout
      let i2 ← sockets.tcp.millis_or_far options.keep_alive
      let view ← tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries
      let got ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view.1 at_
      let named ← sockets.tcp.TcpSockets.name_at tcp
        { ts with entries := view.2 (got.2 (got.1.map fun e => { e with settings :=
            { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
              hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
              user_timeout_us := i1, keep_alive_ms := i2 } })) } at_
      match named with
      | none => ok []
      | some nm =>
        tcpGiveChangedCalls tcp
          { ts with entries := view.2 (got.2 (got.1.map fun e => { e with settings :=
            { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
              hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
              user_timeout_us := i1, keep_alive_ms := i2 } })) } nm old
          { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
            hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
            user_timeout_us := i1, keep_alive_ms := i2 }

/-- `set_options` makes the host calls `tcpSetOptionsCalls` names. -/
theorem public_tcp_set_options_calls {ts ts' : TcpSocks} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {result : core.result.Result Unit sockets.tcp.OptionsError}
    (run : sockets.tcp.TcpSockets.set_options tcp ts h options = ok (result, ts')) :
    ∃ calls, tcpSetOptionsCalls tcp ts h options = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  unfold sockets.tcp.TcpSockets.set_options at run
  obtain ⟨r, row, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpSetOptionsCalls, row, Std.bind_ok], .refl _⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨⟨hop, zero⟩, check, run⟩ := Library.bind_ok_inv run
    have checked : hop = options.hop_limit ∧ (zero = true ↔ options.hop_limit = some 0#u8) := by
      cases asked : options.hop_limit with
      | none =>
        rw [asked] at check
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj check)
        simp
      | some value =>
        rw [asked] at check
        obtain ⟨flag, test, check⟩ := Library.bind_ok_inv check
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj check)
        refine ⟨rfl, ?_⟩
        split at test
        · obtain rfl := Library.ok_inj test; exact ⟨fun _ => rfl, fun _ => rfl⟩
        · rename_i other
          obtain rfl := Library.ok_inj test
          simpa using other
    obtain ⟨rfl, zero_iff⟩ := checked
    simp only [Std.uncurry_apply_pair] at run
    split at run
    next bad =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨[], by simp only [tcpSetOptionsCalls, row, Std.bind_ok, eq_true (zero_iff.mp bad), ↓reduceIte], .refl _⟩
    next fine =>
      have asked : ¬ options.hop_limit = some 0#u8 := fun is => fine (zero_iff.mpr is)
      obtain ⟨old, held, run⟩ := Library.bind_ok_inv run
      obtain ⟨i, delay, run⟩ := Library.bind_ok_inv run
      obtain ⟨i1, timeout, run⟩ := Library.bind_ok_inv run
      obtain ⟨i2, alive, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨view, back⟩, viewed, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨entry, put⟩, got, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨t, wrote, run⟩ := Library.bind_ok_inv run
      have written : t = back (put (entry.map fun e =>
          { e with settings :=
            { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
              hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
              user_timeout_us := i1, keep_alive_ms := i2 } })) := by
        cases entry <;> exact (Library.ok_inj wrote).symm
      subst written
      obtain ⟨opened, name_, run⟩ := Library.bind_ok_inv run
      cases opened with
      | none =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨[], by simp only [tcpSetOptionsCalls, row, Std.bind_ok, eq_false asked, ↓reduceIte, held, delay, timeout,
          alive, viewed, got, name_], .of_host rfl⟩
      | some nm =>
        obtain ⟨_, given, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨calls, named, ran⟩ := tcp_give_changed_calls (laws := laws) (mtu := mtu) given
        exact ⟨calls, by simp only [tcpSetOptionsCalls, row, Std.bind_ok, eq_false asked, ↓reduceIte, held, delay,
          timeout, alive, viewed, got, name_, named], (TcpTableRanCalls.of_host rfl).trans ran⟩

/-- `set_options` makes one host call for each setting that changes. -/
theorem public_tcp_set_options_ran {ts ts' : TcpSocks} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {result : core.result.Result Unit sockets.tcp.OptionsError}
    (run : sockets.tcp.TcpSockets.set_options tcp ts h options = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_set_options_calls (laws := laws) (mtu := mtu) run
  exact named.ran

/-- `give` leaves the entries and table metadata unchanged, and its call is a `Set` on `nm`. -/
theorem tcp_give_entries {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {call : TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer}
    (run : sockets.tcp.TcpSockets.give tcp ts nm setting = ok ts')
    (named : tcpGiveCall tcp ts nm setting = ok call) :
    ts'.entries = ts.entries ∧ ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      ∃ ans, call = (.inl (.Set nm setting, tcpNoOctets), .inl (ans, [])) := by
  unfold sockets.tcp.TcpSockets.give at run
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨said, host⟩, hcall, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  cases Library.ok_inj ((StackEffect.tcpSockets_mark_input_eq ts).symm.trans mark)
  unfold tcpGiveCall at named
  simp only [mark, hcall, Std.bind_ok] at named
  cases Library.ok_inj named
  exact ⟨rfl, rfl, rfl, rfl, rfl, said, rfl⟩

private theorem give_step_entries {nm : fictionet_interface_streams.tcp.TcpName} {one two : TcpSocks} {cond : Bool}
    {setting : fictionet_interface_streams.tcp.TcpSetting} {calls : HostCalls} {mid : TcpSocks}
    (step : (if cond then sockets.tcp.TcpSockets.give tcp one nm setting else ok one) = ok two)
    (named : tcpGiveStep tcp one nm (if cond then some setting else none) = ok (calls, mid)) :
    two.entries = one.entries ∧ two.set = one.set ∧ two.count = one.count ∧ two.now = one.now ∧ two.epoch = one.epoch ∧
      mid = two ∧ ∀ c ∈ calls, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, [])) := by
  cases cond with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step named
    cases Library.ok_inj step
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  | true =>
    simp only [↓reduceIte] at step named
    unfold tcpGiveStep at named
    obtain ⟨call, hcall, named⟩ := Library.bind_ok_inv named
    obtain ⟨next, hnext, named⟩ := Library.bind_ok_inv named
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj named
    obtain rfl := Library.ok_inj (step.symm.trans hnext)
    obtain ⟨hE, hS, hC, hN, hEp, ans, rfl⟩ := tcp_give_entries step hcall
    refine ⟨hE, hS, hC, hN, hEp, rfl, fun c hc => ?_⟩
    cases List.mem_singleton.mp hc
    exact ⟨setting, ans, rfl⟩

private theorem give_or_entries {nm : fictionet_interface_streams.tcp.TcpName} {one two : TcpSocks} {same : Bool}
    {X : Type} {pick : Result X} {of : X → fictionet_interface_streams.tcp.TcpSetting}
    {calls : HostCalls} {mid : TcpSocks}
    (step : (if same then ok one else do
      let x ← pick
      sockets.tcp.TcpSockets.give tcp one nm (of x)) = ok two)
    (named : (if same then ok ([], one) else do
      let x ← pick
      tcpGiveStep tcp one nm (some (of x))) = ok (calls, mid)) :
    two.entries = one.entries ∧ two.set = one.set ∧ two.count = one.count ∧ two.now = one.now ∧ two.epoch = one.epoch ∧
      mid = two ∧ ∀ c ∈ calls, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, [])) := by
  cases same with
  | true =>
    simp only [↓reduceIte] at step named
    cases Library.ok_inj step
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj named
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at step named
    obtain ⟨x, picked, given⟩ := Library.bind_ok_inv step
    rw [picked, Std.bind_ok] at named
    unfold tcpGiveStep at named
    obtain ⟨call, hcall, named⟩ := Library.bind_ok_inv named
    obtain ⟨next, hnext, named⟩ := Library.bind_ok_inv named
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj named
    obtain rfl := Library.ok_inj (given.symm.trans hnext)
    obtain ⟨hE, hS, hC, hN, hEp, ans, rfl⟩ := tcp_give_entries given hcall
    refine ⟨hE, hS, hC, hN, hEp, rfl, fun c hc => ?_⟩
    cases List.mem_singleton.mp hc
    exact ⟨of x, ans, rfl⟩

/-- `give_each` leaves the entries and table metadata unchanged, and makes only `Set` calls on `nm`. -/
theorem tcp_give_each_entries {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {old new : sockets.tcp.Settings} {calls : HostCalls}
    (run : sockets.tcp.TcpSockets.give_each tcp ts nm old new = ok ts')
    (named : tcpGiveEachCalls tcp ts nm old new = ok calls) :
    ts'.entries = ts.entries ∧ ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      ∀ c ∈ calls, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, [])) := by
  unfold sockets.tcp.TcpSockets.give_each at run
  unfold tcpGiveEachCalls at named
  obtain ⟨_, counted⟩ := StackEffect.counted_user_timeout_returns new.user_timeout_us
  simp only [counted, Std.bind_ok] at run named
  obtain ⟨ts1, h1, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts2, h2, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts3, h3, run⟩ := Library.bind_ok_inv run
  obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts4, h4, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts5, h5, run⟩ := Library.bind_ok_inv run
  obtain ⟨b1, hb1, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts6, h6, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts7, h7, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨c1, m1⟩, n1, named⟩ := Library.bind_ok_inv named
  obtain ⟨hE1, hS1, hC1, hN1, hEp1, rfl, hK1⟩ := give_step_entries h1 n1
  obtain ⟨⟨c2, m2⟩, n2, named⟩ := Library.bind_ok_inv named
  obtain ⟨hE2, hS2, hC2, hN2, hEp2, rfl, hK2⟩ := give_step_entries h2 n2
  obtain ⟨⟨c3, m3⟩, n3, named⟩ := Library.bind_ok_inv named
  obtain ⟨hE3, hS3, hC3, hN3, hEp3, rfl, hK3⟩ := give_step_entries h3 n3
  rw [hb, Std.bind_ok] at named
  obtain ⟨⟨c4, m4⟩, n4, named⟩ := Library.bind_ok_inv named
  obtain ⟨hE4, hS4, hC4, hN4, hEp4, rfl, hK4⟩ := give_or_entries h4 n4
  obtain ⟨⟨c5, m5⟩, n5, named⟩ := Library.bind_ok_inv named
  obtain ⟨hE5, hS5, hC5, hN5, hEp5, rfl, hK5⟩ := give_step_entries h5 n5
  rw [hb1, Std.bind_ok] at named
  obtain ⟨⟨c6, m6⟩, n6, named⟩ := Library.bind_ok_inv named
  obtain ⟨hE6, hS6, hC6, hN6, hEp6, rfl, hK6⟩ := give_or_entries h6 n6
  obtain ⟨⟨c7, m7⟩, n7, named⟩ := Library.bind_ok_inv named
  obtain ⟨hE7, hS7, hC7, hN7, hEp7, rfl, hK7⟩ := give_step_entries h7 n7
  have h17 : m7.entries = ts.entries ∧ m7.set = ts.set ∧ m7.count = ts.count ∧
      m7.now = ts.now ∧ m7.epoch = ts.epoch :=
    ⟨hE7.trans (hE6.trans (hE5.trans (hE4.trans (hE3.trans (hE2.trans hE1))))),
     hS7.trans (hS6.trans (hS5.trans (hS4.trans (hS3.trans (hS2.trans hS1))))),
     hC7.trans (hC6.trans (hC5.trans (hC4.trans (hC3.trans (hC2.trans hC1))))),
     hN7.trans (hN6.trans (hN5.trans (hN4.trans (hN3.trans (hN2.trans hN1))))),
     hEp7.trans (hEp6.trans (hEp5.trans (hEp4.trans (hEp3.trans (hEp2.trans hEp1)))))⟩
  split at run
  next differs =>
    obtain ⟨ts8, h8, h9⟩ := Library.bind_ok_inv run
    simp only [differs, ↓reduceIte] at named
    obtain ⟨⟨c8, m8⟩, n8, named⟩ := Library.bind_ok_inv named
    obtain ⟨hE8, hS8, hC8, hN8, hEp8, rfl, hK8⟩ := give_step_entries (cond := true) h8 n8
    obtain ⟨⟨c9, m9⟩, n9, named⟩ := Library.bind_ok_inv named
    obtain ⟨hE9, hS9, hC9, hN9, hEp9, rfl, hK9⟩ := give_step_entries (cond := true) h9 n9
    obtain rfl := Library.ok_inj named
    refine ⟨hE9.trans (hE8.trans h17.1), hS9.trans (hS8.trans h17.2.1), hC9.trans (hC8.trans h17.2.2.1),
      hN9.trans (hN8.trans h17.2.2.2.1), hEp9.trans (hEp8.trans h17.2.2.2.2), fun c hc => ?_⟩
    simp only [List.mem_append] at hc
    rcases hc with (((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc) | hc
    · exact hK1 c hc
    · exact hK2 c hc
    · exact hK3 c hc
    · exact hK4 c hc
    · exact hK5 c hc
    · exact hK6 c hc
    · exact hK7 c hc
    · exact hK8 c hc
    · exact hK9 c hc
  next same =>
    cases Library.ok_inj run
    simp only [eq_false same, ↓reduceIte, tcpGiveStep, Std.bind_ok] at named
    obtain rfl := Library.ok_inj named
    refine ⟨h17.1, h17.2.1, h17.2.2.1, h17.2.2.2.1, h17.2.2.2.2, fun c hc => ?_⟩
    simp only [List.mem_append, List.not_mem_nil, or_false] at hc
    rcases hc with (((((hc | hc) | hc) | hc) | hc) | hc) | hc
    · exact hK1 c hc
    · exact hK2 c hc
    · exact hK3 c hc
    · exact hK4 c hc
    · exact hK5 c hc
    · exact hK6 c hc
    · exact hK7 c hc

/-- `give_changed` leaves the entries and table metadata unchanged, and makes only `Set` calls on `nm`. -/
theorem tcp_give_changed_entries {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {old new : sockets.tcp.Settings} {calls : HostCalls}
    (run : sockets.tcp.TcpSockets.give_changed tcp ts nm old new = ok ts')
    (named : tcpGiveChangedCalls tcp ts nm old new = ok calls) :
    ts'.entries = ts.entries ∧ ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      ∀ c ∈ calls, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, [])) := by
  unfold sockets.tcp.TcpSockets.give_changed at run
  unfold tcpGiveChangedCalls at named
  obtain ⟨b, same, run⟩ := Library.bind_ok_inv run
  rw [same, Std.bind_ok] at named
  cases b with
  | true =>
    simp only [↓reduceIte] at run named
    cases Library.ok_inj run
    obtain rfl := Library.ok_inj named
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run named
    exact tcp_give_each_entries run named

#print axioms tcp_give_each_calls
#print axioms tcp_give_changed_entries
#print axioms public_tcp_set_options_calls
#print axioms public_tcp_set_options_ran

private theorem list_set_opt_none_set {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem list_set_opt_some_set {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem ack_delay_ms_val {duration : Option time.Duration} {ms : U64}
    (run : sockets.tcp.ack_delay_ms duration = ok ms) :
    ms.val = min 200 (duration.elim 0 (·.micros.val / 1000)) := by
  unfold sockets.tcp.ack_delay_ms at run
  have hMax : sockets.tcp.MAX_ACK_DELAY_MS.val = 200 := by unfold sockets.tcp.MAX_ACK_DELAY_MS; rfl
  cases duration with
  | none =>
    simp only [Std.bind_ok] at run
    have hZero : (0#u64).val = 0 := rfl
    have hNot : ¬ (0#u64 > sockets.tcp.MAX_ACK_DELAY_MS) := by
      intro h; have : sockets.tcp.MAX_ACK_DELAY_MS.val < (0#u64).val := h; omega
    simp only [hNot, ↓reduceIte] at run
    cases Library.ok_inj run
    simp
  | some d =>
    unfold time.Duration.total_millis at run
    obtain ⟨q, hq, run⟩ := Library.bind_ok_inv run
    have hqVal : q.val = d.micros.val / 1000 := by
      obtain ⟨q', eq', val'⟩ := Library.ok_of_spec (U64.div_spec d.micros (y := 1000#u64) (by decide))
      obtain rfl := Library.ok_inj (eq'.symm.trans hq)
      have hThou : (1000#u64 : U64).val = 1000 := rfl
      rw [val', hThou]
    split at run
    next hGt =>
      cases Library.ok_inj run
      have : sockets.tcp.MAX_ACK_DELAY_MS.val < q.val := hGt
      simp only [Option.elim_some]
      omega
    next hLe =>
      have : ¬ sockets.tcp.MAX_ACK_DELAY_MS.val < q.val := hLe
      cases Library.ok_inj run
      simp only [Option.elim_some]
      omega

private theorem millis_or_far_val {duration : Option time.Duration} {ms : U64}
    (run : sockets.tcp.millis_or_far duration = ok ms) :
    ms.val = duration.elim U64.max (·.micros.val / 1000) := by
  unfold sockets.tcp.millis_or_far at run
  cases duration with
  | none =>
    cases Library.ok_inj run
    simp [sockets.tcp.FAR, core.num.U64.MAX, U64.max, U64.rMax, U64.numBits]
  | some d =>
    unfold time.Duration.total_millis at run
    obtain ⟨q', eq', val'⟩ := Library.ok_of_spec (U64.div_spec d.micros (y := 1000#u64) (by decide))
    obtain rfl := Library.ok_inj (eq'.symm.trans run)
    have hThou : (1000#u64 : U64).val = 1000 := rfl
    rw [val', hThou]
    rfl

private theorem user_timeout_us_val {duration : Option time.Duration} {us : U64}
    (run : sockets.tcp.user_timeout_us duration = ok us) :
    us.val = duration.elim U64.max (fun d => min d.micros.val (U64.max - 1)) := by
  have never : sockets.tcp.FAR.val = U64.max := by
    simp [sockets.tcp.FAR, core.num.U64.MAX, U64.max, U64.rMax, U64.numBits]
  unfold sockets.tcp.user_timeout_us at run
  cases duration with
  | none =>
    cases Library.ok_inj run
    exact never
  | some d =>
    simp only [time.Duration.total_micros, Std.bind_ok, Option.elim_some] at run ⊢
    split at run
    next far =>
      obtain ⟨_, less, value, _⟩ := Library.ok_of_spec
        (U64.sub_spec (x := sockets.tcp.FAR) (y := 1#u64) (by rw [never]; scalar_tac))
      obtain rfl := Library.ok_inj (less.symm.trans run)
      have one : (1#u64 : U64).val = 1 := rfl
      rw [far, value, never, one]
      omega
    next near =>
      cases Library.ok_inj run
      have most : d.micros.val ≤ U64.max := by scalar_tac
      have short : d.micros.val ≠ U64.max := fun is => near (UScalar.eq_of_val_eq (is.trans never.symm))
      omega

/-- What `set_options` leaves in the table when it answers `Ok ()`: at the handle's row, `settings`
is updated to match `options`, every other row and the table metadata are unchanged, and every host
call in `tcpSetOptionsCalls` is a `Set` on the row's opened connection (or none when unopened). -/
theorem public_tcp_set_options_ok_entries
    (entriesLaw : Machines.Storage.SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.set_options tcp ts h options = ok (.Ok (), ts'))
    (named : tcpSetOptionsCalls tcp ts h options = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    options.hop_limit ≠ some 0#u8 ∧
    ∃ slot es' new,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      new.ack_delay_ms.val = min 200 (options.ack_delay.elim 0 (·.micros.val / 1000)) ∧
      new.timestamps = options.timestamps ∧
      new.nagle = options.nagle_enabled ∧
      new.hop_limit = options.hop_limit ∧
      new.tos = options.tos ∧
      new.algorithm = options.congestion_control ∧
      new.user_timeout_us.val = options.timeout.elim U64.max (fun d => min d.micros.val (U64.max - 1)) ∧
      new.keep_alive_ms.val = options.keep_alive.elim U64.max (·.micros.val / 1000) ∧
      (∀ e, es[slot]? = some e → es'[slot]? = some { e with settings := new }) ∧
      (∀ j, j ≠ slot → es'[j]? = es[j]?) ∧
      (∀ e, es[slot]? = some e → match e.opened with
        | none => calls = [] ∧ ts'.host = ts.host
        | some gen =>
          tcpGiveChangedCalls tcp { ts with entries := ts'.entries } ⟨slot, gen⟩ e.settings new = ok calls ∧
          ∀ c ∈ calls, ∃ s ans, c = (.inl (.Set ⟨slot, gen⟩ s, tcpNoOctets), .inl (ans, []))) := by
  unfold sockets.tcp.TcpSockets.set_options at run
  unfold tcpSetOptionsCalls at named
  obtain ⟨r, row, run⟩ := Library.bind_ok_inv run
  rw [row, Std.bind_ok] at named
  cases r with
  | Err _ => cases (Library.ok_pair_inj run).1
  | Ok slot =>
    dsimp only at run named
    obtain ⟨⟨hop, zero⟩, check, run⟩ := Library.bind_ok_inv run
    have checked : hop = options.hop_limit ∧ (zero = true ↔ options.hop_limit = some 0#u8) := by
      cases asked : options.hop_limit with
      | none =>
        rw [asked] at check
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj check)
        simp
      | some value =>
        rw [asked] at check
        obtain ⟨flag, test, check⟩ := Library.bind_ok_inv check
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj check)
        refine ⟨rfl, ?_⟩
        split at test
        · obtain rfl := Library.ok_inj test; exact ⟨fun _ => rfl, fun _ => rfl⟩
        · rename_i other
          obtain rfl := Library.ok_inj test
          simpa using other
    obtain ⟨rfl, zero_iff⟩ := checked
    simp only [Std.uncurry_apply_pair] at run
    split at run
    next bad => cases (Library.ok_pair_inj run).1
    next fine =>
      have asked : options.hop_limit ≠ some 0#u8 := fun is => fine (zero_iff.mpr is)
      rw [ite_eq_right asked] at named
      obtain ⟨old, held, run⟩ := Library.bind_ok_inv run
      obtain ⟨i, delay, run⟩ := Library.bind_ok_inv run
      obtain ⟨i1, timeout, run⟩ := Library.bind_ok_inv run
      obtain ⟨i2, alive, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨view, back⟩, viewed, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨entry, put⟩, got, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨t, wrote, run⟩ := Library.bind_ok_inv run
      let new : sockets.tcp.Settings :=
        { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
          hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
          user_timeout_us := i1, keep_alive_ms := i2 }
      have written : t = back (put (entry.map fun e => { e with settings := new })) := by
        cases entry <;> exact (Library.ok_inj wrote).symm
      subst written
      obtain ⟨es0, back0, hRef0, hMut0, hBack0⟩ := entriesLaw ts.entries
      obtain rfl := Library.ok_inj (read.symm.trans hRef0)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (viewed.symm.trans hMut0)
      have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view slot =
          ok (view[slot]?, fun y => view.set_opt slot y) := by
        unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (got.symm.trans hGetMut))
      let es1 := view.set_opt slot (view[slot]?.map fun e => { e with settings := new })
      have hLen1 : es1.length = view.length := by simp [es1, Slice.length, List.length_set_opt]
      have hRef1 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref (back es1) = ok es1 := hBack0 es1 hLen1
      have hAt1 : ∀ e, view[slot]? = some e → es1[slot]? = some { e with settings := new } := by
        intro e hAt
        have hBound : slot.val < view.val.length := (List.getElem?_eq_some_iff.mp hAt).1
        dsimp only [es1]
        rw [hAt, Option.map_some]
        change (view.set_opt slot (some _)).val[slot.val]? = some _
        rw [Slice.set_opt_val_eq, list_set_opt_some_set, List.getElem?_set_self hBound]
      have hOther1 : ∀ j, j ≠ slot → es1[j]? = view[j]? := by
        intro j hNe
        have hNeVal : slot.val ≠ j.val := fun eq => hNe (UScalar.eq_of_val_eq eq.symm)
        dsimp only [es1]
        cases hAt : view[slot]? with
        | none =>
          rw [Option.map_none]
          change (view.set_opt slot none).val[j.val]? = view.val[j.val]?
          rw [Slice.set_opt_val_eq, list_set_opt_none_set]
        | some e =>
          rw [Option.map_some]
          change (view.set_opt slot (some _)).val[j.val]? = view.val[j.val]?
          rw [Slice.set_opt_val_eq, list_set_opt_some_set, List.getElem?_set_ne hNeVal]
      have hOld : ∀ e, view[slot]? = some e → old = e.settings := by
        intro e hAt
        unfold sockets.tcp.TcpSockets.settings_at at held
        rw [read, Std.bind_ok] at held
        have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view slot =
            ok (some e) := by
          unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
          simpa using congrArg Result.ok hAt
        rw [hGet, Std.bind_ok] at held
        exact (Library.ok_inj held).symm
      obtain ⟨opened, name_, run⟩ := Library.bind_ok_inv run
      rw [held, Std.bind_ok, delay, Std.bind_ok, timeout, Std.bind_ok, alive, Std.bind_ok,
        viewed, Std.bind_ok, got, Std.bind_ok, name_, Std.bind_ok] at named
      have hOpenedEq : ∀ e, view[slot]? = some e →
          opened = e.opened.map fun gen => { row := slot, generation := gen } := by
        intro e hAt
        unfold sockets.tcp.TcpSockets.name_at at name_
        rw [hRef1, Std.bind_ok] at name_
        have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es1 slot =
            ok (some { e with settings := new }) := by
          unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
          simpa using congrArg Result.ok (hAt1 e hAt)
        rw [hGet, Std.bind_ok] at name_
        cases ho : e.opened <;> simp only [ho] at name_ <;> exact (Library.ok_inj name_).symm
      cases opened with
      | none =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        obtain rfl := Library.ok_inj named
        refine ⟨rfl, rfl, rfl, rfl, asked, slot, es1, new, row, hRef1, hLen1,
          ack_delay_ms_val delay, rfl, rfl, rfl, rfl, rfl, user_timeout_us_val timeout, millis_or_far_val alive,
          hAt1, hOther1, fun e hAt => ?_⟩
        have ho := hOpenedEq e hAt
        cases hEo : e.opened with
        | none => exact ⟨rfl, rfl⟩
        | some gen => rw [hEo] at ho; cases ho
      | some nm =>
        obtain ⟨ts2, given, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨hE, hS, hC, hN, hEp, hSets⟩ := tcp_give_changed_entries given named
        refine ⟨hS, hC, hN, hEp, asked, slot, es1, new, row, by rw [hE]; exact hRef1, hLen1,
          ack_delay_ms_val delay, rfl, rfl, rfl, rfl, rfl, user_timeout_us_val timeout, millis_or_far_val alive,
          hAt1, hOther1, fun e hAt => ?_⟩
        have ho := hOpenedEq e hAt
        cases hEo : e.opened with
        | none => rw [hEo] at ho; cases ho
        | some gen =>
          rw [hEo] at ho
          cases Option.some.inj ho
          have hOldEq := hOld e hAt
          subst hOldEq
          exact ⟨by rw [hE]; exact named, hSets⟩

#print axioms public_tcp_set_options_ok_entries

end StackGlue.Poll
