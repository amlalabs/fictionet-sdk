import StackProofs.Lemmas.TimeConstructors
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpState
import FictionetStack.Groups.sockets_tcp_Settings_options
import FictionetStack.Groups.sockets_tcp_TcpSockets_options
import FictionetStack.Groups.time_Duration_total_millis
import FictionetStack.Groups.sockets_tcp_MAX_ACK_DELAY_MS
import FictionetStack.Groups.sockets_tcp_millis_or_far
import FictionetStack.Groups.sockets_tcp_ack_delay_ms
import FictionetStack.Groups.sockets_tcp_OptionsError
/-! # What the public read of a TCP socket's options answers

`options` reads the settings kept in the socket's entry. It does not read the
connection, so the answer is the same in every state of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- `ms` milliseconds read as a duration, `off` as none. -/
def TcpSpanRead (off ms : U64) (span : Option time.Duration) : Prop :=
  (ms = off ∧ span = none) ∨ ∃ d, ms ≠ off ∧ span = some d ∧ d.micros.val = ms.val * 1000

/-- A user timeout of `us` microseconds read in whole milliseconds, `FAR` as none. -/
def TcpTimeoutRead (us : U64) (span : Option time.Duration) : Prop :=
  (us = sockets.tcp.FAR ∧ span = none) ∨
    ∃ d, us ≠ sockets.tcp.FAR ∧ span = some d ∧ d.micros.val = us.val / 1000 * 1000

/-- The options that stand for the settings an entry keeps. -/
structure TcpOptionsOf (settings : sockets.tcp.Settings) (options : sockets.tcp.TcpOptions) : Prop where
  timeout : TcpTimeoutRead settings.user_timeout_us options.timeout
  keep_alive : TcpSpanRead sockets.tcp.FAR settings.keep_alive_ms options.keep_alive
  ack_delay : TcpSpanRead 0#u64 settings.ack_delay_ms options.ack_delay
  nagle : options.nagle_enabled = settings.nagle
  hop_limit : options.hop_limit = settings.hop_limit
  tos : options.tos = settings.tos
  congestion_control : options.congestion_control = settings.algorithm
  timestamps : options.timestamps = settings.timestamps

/-- What `options` answers. -/
inductive TcpOptionsObserved (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks)
    (handle : sockets.TcpHandle) : core.result.Result sockets.tcp.TcpOptions sockets.InvalidHandle → Prop
  | stale (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
      TcpOptionsObserved tcp table handle (.Err ())
  | settings (slot : Usize) (entry : sockets.TcpEntry) (options : sockets.tcp.TcpOptions)
      (at_ : TcpSocketAt tcp table handle slot entry) (read : TcpOptionsOf entry.settings options) :
      TcpOptionsObserved tcp table handle (.Ok options)

/-- A whole number of microseconds that a `Duration` holds, or none. -/
def TcpSpanFits (off ms : U64) : Prop := ms = off ∨ ms.val * 1000 ≤ U64.max

/-- The spans an entry keeps in milliseconds fit a `Duration`. -/
structure TcpSettingsFit (settings : sockets.tcp.Settings) : Prop where
  keep_alive : TcpSpanFits sockets.tcp.FAR settings.keep_alive_ms
  ack_delay : TcpSpanFits 0#u64 settings.ack_delay_ms

private theorem whole_millis {us ms : U64} (run : us / 1000#u64 = ok ms) : ms.val = us.val / 1000 := by
  obtain ⟨_, eq, value⟩ := Library.ok_of_spec (U64.div_spec us (y := 1000#u64) (by decide))
  obtain rfl := Library.ok_inj (eq.symm.trans run)
  exact value

private theorem whole_millis_fit {us ms : U64} (run : us / 1000#u64 = ok ms) : ms.val * 1000 ≤ U64.max := by
  have value := whole_millis run
  have bound : us.val ≤ U64.max := by scalar_tac
  omega

private theorem total_millis_fits {d : time.Duration} {ms : U64} (run : time.Duration.total_millis d = ok ms) :
    ms.val * 1000 ≤ U64.max := by
  unfold time.Duration.total_millis at run
  exact whole_millis_fit run

private theorem millis_or_far_fits {d : Option time.Duration} {ms : U64}
    (run : sockets.tcp.millis_or_far d = ok ms) : TcpSpanFits sockets.tcp.FAR ms := by
  unfold sockets.tcp.millis_or_far at run
  cases d with
  | none => exact .inl (Library.ok_inj run).symm
  | some d => exact .inr (total_millis_fits run)

private theorem from_millis_val {ms : U64} {d : time.Duration} (fits : ms.val * 1000 ≤ U64.max)
    (run : time.Duration.from_millis ms = ok d) : d.micros.val = ms.val * 1000 := by
  obtain ⟨made, eq, value⟩ := StackTime.duration_from_millis_whole fits
  rw [← Library.ok_inj (eq.symm.trans run), value]

private theorem duration_or_none_read {ms : U64} {span : Option time.Duration}
    (fits : TcpSpanFits sockets.tcp.FAR ms)
    (run : sockets.tcp.duration_or_none ms = ok span) : TcpSpanRead sockets.tcp.FAR ms span := by
  unfold sockets.tcp.duration_or_none at run
  by_cases far : ms = sockets.tcp.FAR
  · rw [ite_eq_left far] at run
    exact .inl ⟨far, (Library.ok_inj run).symm⟩
  · rw [ite_eq_right far] at run
    obtain ⟨d, made, rest⟩ := Library.bind_ok_inv run
    exact .inr ⟨d, far, (Library.ok_inj rest).symm, from_millis_val (fits.resolve_left far) made⟩

private theorem duration_or_none_ok (ms : U64) :
    ∃ span, sockets.tcp.duration_or_none ms = ok span := by
  unfold sockets.tcp.duration_or_none
  by_cases far : ms = sockets.tcp.FAR
  · exact ⟨none, ite_eq_left far⟩
  · obtain ⟨d, made, _⟩ := StackTime.duration_from_millis ms
    exact ⟨some d, (ite_eq_right far).trans (by rw [made, Std.bind_ok])⟩

private theorem user_timeout_read {us : U64} {span : Option time.Duration}
    (run : sockets.tcp.user_timeout us = ok span) : TcpTimeoutRead us span := by
  unfold sockets.tcp.user_timeout at run
  by_cases far : us = sockets.tcp.FAR
  · rw [ite_eq_left far] at run
    exact .inl ⟨far, (Library.ok_inj run).symm⟩
  · rw [ite_eq_right far] at run
    obtain ⟨_, whole, run⟩ := Library.bind_ok_inv run
    obtain ⟨d, made, rest⟩ := Library.bind_ok_inv run
    exact .inr ⟨d, far, (Library.ok_inj rest).symm, by rw [from_millis_val (whole_millis_fit whole) made, whole_millis whole]⟩

private theorem user_timeout_ok (us : U64) : ∃ span, sockets.tcp.user_timeout us = ok span := by
  unfold sockets.tcp.user_timeout
  by_cases far : us = sockets.tcp.FAR
  · exact ⟨none, ite_eq_left far⟩
  · obtain ⟨ms, whole, _⟩ := Library.ok_of_spec (U64.div_spec us (y := 1000#u64) (by decide))
    obtain ⟨d, made, _⟩ := StackTime.duration_from_millis ms
    exact ⟨some d, (ite_eq_right far).trans (by rw [whole, Std.bind_ok, made, Std.bind_ok])⟩

/-- The settings read for a selected entry. -/
private theorem settings_at_selected {table : TcpSocks} {handle : sockets.TcpHandle} {slot : Usize}
    {entry : sockets.TcpEntry} (at_ : TcpSocketAt tcp table handle slot entry) :
    sockets.tcp.TcpSockets.settings_at tcp table slot = ok entry.settings := by
  obtain ⟨entries, read, entryAt⟩ := at_.entryAt
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries slot =
      ok (some entry) := by rw [← entryAt]; rfl
  unfold sockets.tcp.TcpSockets.settings_at
  simp only [read, get, Std.bind_ok]

private theorem options_refused {table : TcpSocks} {handle : sockets.TcpHandle}
    (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
    sockets.tcp.TcpSockets.options tcp table handle = ok (.Err ()) := by
  unfold sockets.tcp.TcpSockets.options
  simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

/-- A new socket's settings fit. -/
theorem tcpSettingsFit_new : TcpSettingsFit sockets.tcp.Settings.NEW := by
  refine ⟨.inl ?_, .inr ?_⟩
  · simp [sockets.tcp.Settings.NEW, sockets.tcp.Settings.OPENED]
  · simp only [sockets.tcp.Settings.NEW]
    scalar_tac

/-- What `set_options` makes of any keep-alive interval and any delay fits. -/
theorem tcpSettingsFit_given {settings : sockets.tcp.Settings} {options : sockets.tcp.TcpOptions}
    (keep_alive : sockets.tcp.millis_or_far options.keep_alive = ok settings.keep_alive_ms)
    (ack_delay : sockets.tcp.ack_delay_ms options.ack_delay = ok settings.ack_delay_ms) :
    TcpSettingsFit settings := by
  refine ⟨millis_or_far_fits keep_alive, .inr ?_⟩
  unfold sockets.tcp.ack_delay_ms at ack_delay
  obtain ⟨ms, _, rest⟩ := Library.bind_ok_inv ack_delay
  have most : sockets.tcp.MAX_ACK_DELAY_MS.val = 200 := by simp [sockets.tcp.MAX_ACK_DELAY_MS]
  have small : settings.ack_delay_ms.val ≤ 200 := by
    by_cases long : ms > sockets.tcp.MAX_ACK_DELAY_MS
    · rw [ite_eq_left long] at rest
      rw [← Library.ok_inj rest, most]
    · rw [ite_eq_right long] at rest
      rw [← Library.ok_inj rest, ← most]
      exact Nat.le_of_not_lt long
  scalar_tac

/-- `options` from a literal call, when the settings it selects fit. -/
theorem TcpOptionsObserved.of_run
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {table : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (fits : ∀ slot entry, TcpSocketAt tcp table handle slot entry → TcpSettingsFit entry.settings)
    (ran : sockets.tcp.TcpSockets.options tcp table handle = ok answer) :
    TcpOptionsObserved tcp table handle answer := by
  rcases tcpSocketAt_or_refused entriesLaw table handle with refused | ⟨slot, entry, at_⟩
  · obtain rfl := Library.ok_inj ((options_refused refused).symm.trans ran)
    exact .stale refused
  · unfold sockets.tcp.TcpSockets.options sockets.tcp.Settings.options at ran
    simp only [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, settings_at_selected at_, Std.bind_ok,
      Std.bind_assoc] at ran
    obtain ⟨delay, delayRun, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨timeout, timeoutRun, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨keep, keepRun, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    have fit := fits slot entry at_
    refine .settings slot entry _ at_ ⟨user_timeout_read timeoutRun,
      duration_or_none_read fit.keep_alive keepRun, ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    by_cases zero : entry.settings.ack_delay_ms = 0#u64
    · rw [ite_eq_left zero] at delayRun
      exact .inl ⟨zero, (Library.ok_inj delayRun).symm⟩
    · rw [ite_eq_right zero] at delayRun
      obtain ⟨d, made, rest⟩ := Library.bind_ok_inv delayRun
      exact .inr ⟨d, zero, (Library.ok_inj rest).symm,
        from_millis_val (fit.ack_delay.resolve_left zero) made⟩

/-- `options` returns for every handle, when the settings it selects fit. -/
theorem tcpSockets_options_returns
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (table : TcpSocks) (handle : sockets.TcpHandle)
    (fits : ∀ slot entry, TcpSocketAt tcp table handle slot entry → TcpSettingsFit entry.settings) :
    ∃ answer, sockets.tcp.TcpSockets.options tcp table handle = ok answer ∧
      TcpOptionsObserved tcp table handle answer := by
  have returns : ∃ answer, sockets.tcp.TcpSockets.options tcp table handle = ok answer := by
    rcases tcpSocketAt_or_refused entriesLaw table handle with refused | ⟨slot, entry, at_⟩
    · exact ⟨_, options_refused refused⟩
    · obtain ⟨timeout, timeoutRun⟩ := user_timeout_ok entry.settings.user_timeout_us
      obtain ⟨keep, keepRun⟩ := duration_or_none_ok entry.settings.keep_alive_ms
      unfold sockets.tcp.TcpSockets.options sockets.tcp.Settings.options
      simp only [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, settings_at_selected at_, Std.bind_ok,
        Std.bind_assoc, timeoutRun, keepRun]
      by_cases zero : entry.settings.ack_delay_ms = 0#u64
      · exact ⟨_, by rw [ite_eq_left zero, Std.bind_ok]⟩
      · obtain ⟨d, made, _⟩ := StackTime.duration_from_millis entry.settings.ack_delay_ms
        exact ⟨_, by rw [ite_eq_right zero, made, Std.bind_ok, Std.bind_ok]⟩
  obtain ⟨answer, ran⟩ := returns
  exact ⟨answer, ran, .of_run entriesLaw fits ran⟩

theorem vecTcpSockets_options_of_run {table} {handle : sockets.TcpHandle} {answer}
    (fits : ∀ slot entry, TcpSocketAt vecTcpSocketsMemory table handle slot entry → TcpSettingsFit entry.settings)
    (ran : sockets.tcp.TcpSockets.options vecTcpSocketsMemory table handle = ok answer) :
    TcpOptionsObserved vecTcpSocketsMemory table handle answer :=
  .of_run vecTcpEntriesLawful fits ran

theorem borrowTcpSockets_options_of_run {table} {handle : sockets.TcpHandle} {answer}
    (fits : ∀ slot entry, TcpSocketAt borrowTcpSocketsMemory table handle slot entry → TcpSettingsFit entry.settings)
    (ran : sockets.tcp.TcpSockets.options borrowTcpSocketsMemory table handle = ok answer) :
    TcpOptionsObserved borrowTcpSocketsMemory table handle answer :=
  .of_run borrowTcpEntriesLawful fits ran

end StackGlue.Poll
