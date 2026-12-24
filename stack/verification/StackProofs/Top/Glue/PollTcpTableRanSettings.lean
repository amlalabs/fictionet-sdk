import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_millis_or_far
import FictionetStack.Groups.sockets_tcp_TcpSockets_set_options

/-! # `set_options` and the settings an open gives, as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
    {timed : Bool}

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
    ∃ call, tcpGiveCall tcp ts nm setting = ok call ∧ TcpTableRanCalls tcp laws mtu opens timed ts [call] ts' := by
  unfold sockets.tcp.TcpSockets.give at run
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨said, host⟩, call, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  exact ⟨_, by simp only [tcpGiveCall, mark, call, Std.bind_ok],
    (TcpTableRanCalls.of_host (tcp_mark_input_host mark)
      (((StackEffect.Kept.mark_input_leaves rfl).of_run mark).clock)).trans
      (.of_host_call (call := .Set nm setting) ⟨nofun, nofun⟩ nofun nofun call)⟩

theorem tcp_give_ran {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : sockets.tcp.TcpSockets.give tcp ts nm setting = ok ts') : TcpTableRan tcp laws mtu opens timed ts ts' := by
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
  let s7 ← tcpGiveStep tcp s6.2 nm
    (if new.user_timeout_ms != old.user_timeout_ms then some (.UserTimeoutMs new.user_timeout_ms) else none)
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
      TcpTableRanCalls tcp laws mtu opens timed one calls two := by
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
      TcpTableRanCalls tcp laws mtu opens timed one calls two := by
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
    ∃ calls, tcpGiveEachCalls tcp ts nm old new = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' :=
      by
  unfold sockets.tcp.TcpSockets.give_each at run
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
  have ran : TcpTableRanCalls tcp laws mtu opens timed ts _ ts7 :=
    (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7
  split at run
  next differs =>
    obtain ⟨ts8, h8, h9⟩ := Library.bind_ok_inv run
    obtain ⟨k8, n8, r8⟩ := tcp_give_calls (laws := laws) (mtu := mtu) h8
    obtain ⟨k9, n9, r9⟩ := tcp_give_calls (laws := laws) (mtu := mtu) h9
    refine ⟨_, ?_, (ran.trans r8).trans r9⟩
    simp only [tcpGiveEachCalls, e1, e2, e3, hb, e4, e5, hb1, e6, e7, Std.bind_ok]
    simp only [differs, ↓reduceIte, tcpGiveStep, n8, h8, n9, h9, Std.bind_ok]
  next same =>
    cases Library.ok_inj run
    refine ⟨_, ?_, ran⟩
    simp only [tcpGiveEachCalls, e1, e2, e3, hb, e4, e5, hb1, e6, e7, Std.bind_ok]
    simp only [eq_false same, ↓reduceIte, tcpGiveStep, Std.bind_ok, List.append_nil]

/-- `give_changed` makes the host calls `tcpGiveChangedCalls` names. -/
theorem tcp_give_changed_calls {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {old new : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_changed tcp ts nm old new = ok ts') :
    ∃ calls, tcpGiveChangedCalls tcp ts nm old new = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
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
      TcpTableRan tcp laws mtu opens timed ts ts' := by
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
      let i1 ← sockets.tcp.millis_or_far options.timeout
      let i2 ← sockets.tcp.millis_or_far options.keep_alive
      let view ← tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries
      let got ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view.1 at_
      let named ← sockets.tcp.TcpSockets.name_at tcp
        { ts with entries := view.2 (got.2 (got.1.map fun e => { e with settings :=
            { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
              hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
              user_timeout_ms := i1, keep_alive_ms := i2 } })) } at_
      match named with
      | none => ok []
      | some nm =>
        tcpGiveChangedCalls tcp
          { ts with entries := view.2 (got.2 (got.1.map fun e => { e with settings :=
            { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
              hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
              user_timeout_ms := i1, keep_alive_ms := i2 } })) } nm old
          { ack_delay_ms := i, timestamps := options.timestamps, nagle := options.nagle_enabled,
            hop_limit := options.hop_limit, tos := options.tos, algorithm := options.congestion_control,
            user_timeout_ms := i1, keep_alive_ms := i2 }

/-- `set_options` makes the host calls `tcpSetOptionsCalls` names. -/
theorem public_tcp_set_options_calls {ts ts' : TcpSocks} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {result : core.result.Result Unit sockets.tcp.OptionsError}
    (run : sockets.tcp.TcpSockets.set_options tcp ts h options = ok (result, ts')) :
    ∃ calls, tcpSetOptionsCalls tcp ts h options = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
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
              user_timeout_ms := i1, keep_alive_ms := i2 } })) := by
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
    TcpTableRan tcp laws mtu opens timed ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_set_options_calls (laws := laws) (mtu := mtu) run
  exact named.ran

#print axioms tcp_give_each_calls
#print axioms public_tcp_set_options_calls
#print axioms public_tcp_set_options_ran

end StackGlue.Poll
