import ClockEndProofs
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpState
import FictionetStack.Groups.sockets_tcp_Settings_options
import FictionetStack.Groups.sockets_tcp_TcpSockets_options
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
def TcpSpanRead (off ms : U64) (span : Option core.time.Duration) : Prop :=
  (ms = off ∧ span = none) ∨ ∃ d, ms ≠ off ∧ span = some d ∧ ClockEnd.micros d = ms.val * 1000

/-- A user timeout of `us` microseconds read in whole milliseconds, a part of one as a whole one, `FAR` as none. -/
def TcpTimeoutRead (us : U64) (span : Option core.time.Duration) : Prop :=
  (us = sockets.tcp.FAR ∧ span = none) ∨
    ∃ d, us ≠ sockets.tcp.FAR ∧ span = some d ∧ ClockEnd.micros d = (us.val + 999) / 1000 * 1000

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

/-- The milliseconds of `us` microseconds, a part of one as a whole one. -/
private theorem whole_millis (us : U64) :
    ∃ ms, core.num.U64.div_ceil us 1000#u64 = ok ms ∧ ms.val = (us.val + 999) / 1000 := by
  obtain ⟨ms, run, least, most⟩ := Library.ok_of_spec (core.num.U64.div_ceil.spec_bounds us 1000#u64 (by decide))
  exact ⟨ms, run, by scalar_tac⟩

private theorem duration_or_none_read (ms : U64) :
    ∃ span, sockets.tcp.duration_or_none ms = ok span ∧ TcpSpanRead sockets.tcp.FAR ms span := by
  unfold sockets.tcp.duration_or_none
  by_cases far : ms = sockets.tcp.FAR
  · exact ⟨none, ite_eq_left far, .inl ⟨far, rfl⟩⟩
  · obtain ⟨d, made, value, -⟩ := ClockEnd.duration_from_millis_spec ms
    exact ⟨some d, by rw [ite_eq_right far, made, Std.bind_ok], .inr ⟨d, far, rfl, value⟩⟩

private theorem user_timeout_read (us : U64) :
    ∃ span, sockets.tcp.user_timeout us = ok span ∧ TcpTimeoutRead us span := by
  unfold sockets.tcp.user_timeout
  by_cases far : us = sockets.tcp.FAR
  · exact ⟨none, ite_eq_left far, .inl ⟨far, rfl⟩⟩
  · obtain ⟨ms, whole, up⟩ := whole_millis us
    obtain ⟨d, made, value, -⟩ := ClockEnd.duration_from_millis_spec ms
    exact ⟨some d, by rw [ite_eq_right far, whole, Std.bind_ok, made, Std.bind_ok],
      .inr ⟨d, far, rfl, by rw [value, up]⟩⟩

private theorem ack_delay_read (ms : U64) :
    ∃ span, (if ms = 0#u64 then ok none else do
      let d ← core.time.Duration.from_millis ms
      ok (some d)) = ok span ∧ TcpSpanRead 0#u64 ms span := by
  by_cases zero : ms = 0#u64
  · exact ⟨none, ite_eq_left zero, .inl ⟨zero, rfl⟩⟩
  · obtain ⟨d, made, value, -⟩ := ClockEnd.duration_from_millis_spec ms
    exact ⟨some d, by rw [ite_eq_right zero, made, Std.bind_ok], .inr ⟨d, zero, rfl, value⟩⟩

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

/-- `options` returns for every handle. -/
theorem tcpSockets_options_returns
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (table : TcpSocks) (handle : sockets.TcpHandle) :
    ∃ answer, sockets.tcp.TcpSockets.options tcp table handle = ok answer ∧
      TcpOptionsObserved tcp table handle answer := by
  rcases tcpSocketAt_or_refused entriesLaw table handle with refused | ⟨slot, entry, at_⟩
  · exact ⟨_, options_refused refused, .stale refused⟩
  · obtain ⟨delay, delayRun, delayRead⟩ := ack_delay_read entry.settings.ack_delay_ms
    obtain ⟨timeout, timeoutRun, timeoutRead⟩ := user_timeout_read entry.settings.user_timeout_us
    obtain ⟨keep, keepRun, keepRead⟩ := duration_or_none_read entry.settings.keep_alive_ms
    refine ⟨_, ?_, .settings slot entry
      { timeout, keep_alive := keep, ack_delay := delay, nagle_enabled := entry.settings.nagle
        hop_limit := entry.settings.hop_limit, tos := entry.settings.tos
        congestion_control := entry.settings.algorithm, timestamps := entry.settings.timestamps }
      at_ ⟨timeoutRead, keepRead, delayRead, rfl, rfl, rfl, rfl, rfl⟩⟩
    unfold sockets.tcp.TcpSockets.options sockets.tcp.Settings.options
    simp only [at_.selected, core.result.Result.Insts.CoreOpsTry.branch, settings_at_selected at_, Std.bind_ok,
      delayRun, timeoutRun, keepRun]

/-- `options` from a literal call. -/
theorem TcpOptionsObserved.of_run
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {table : TcpSocks} {handle : sockets.TcpHandle} {answer}
    (ran : sockets.tcp.TcpSockets.options tcp table handle = ok answer) :
    TcpOptionsObserved tcp table handle answer := by
  obtain ⟨_, again, seen⟩ := tcpSockets_options_returns entriesLaw table handle
  exact Library.ok_inj (again.symm.trans ran) ▸ seen

theorem vecTcpSockets_options_of_run {table} {handle : sockets.TcpHandle} {answer}
    (ran : sockets.tcp.TcpSockets.options vecTcpSocketsMemory table handle = ok answer) :
    TcpOptionsObserved vecTcpSocketsMemory table handle answer :=
  .of_run vecTcpEntriesLawful ran

theorem borrowTcpSockets_options_of_run {table} {handle : sockets.TcpHandle} {answer}
    (ran : sockets.tcp.TcpSockets.options borrowTcpSocketsMemory table handle = ok answer) :
    TcpOptionsObserved borrowTcpSocketsMemory table handle answer :=
  .of_run borrowTcpEntriesLawful ran

end StackGlue.Poll
