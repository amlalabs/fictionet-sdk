import StackProofs.Acceptance.Reads
import StackProofs.Top.Accept.TcpRowWritten
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptions
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpSettingsAt

/-! # The options of a TCP socket are read as they were set

`options` answers what the settings of the entry say (`SettingsOf.read_back`), and `set_options` made those of the options
asked for.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {table next : p.TcpTable} {h : sockets.TcpHandle} {slot : Usize}
  {asked read : sockets.tcp.TcpOptions} {kept : sockets.tcp.Settings}

/-- A whole number of milliseconds no larger than the longest span has is read as it is. -/
private theorem wholeMs_read {d : core.time.Duration} {ms : U64} {asked : Nat} (micros : ClockEnd.micros d = ms.val * 1000)
    (is : ms.val = (min asked U64.max + 999) / 1000) : wholeMs d = ms.val := by
  rw [wholeMs, micros]
  rw [U64.max_eq] at *
  omega

/-- The user timeout read is the one asked for, in whole milliseconds. -/
private theorem timeout_read {us : U64} {asked span : Option core.time.Duration}
    (kept : us.val = asked.elim U64.max (fun d => min (ClockEnd.micros d) (U64.max - 1)))
    (read : TcpTimeoutRead us span) : millisOf span = millisOf asked := by
  have never : sockets.tcp.FAR.val = U64.max := by simp [sockets.tcp.FAR]; simp [U64.max, U64.rMax, U64.numBits]
  cases asked with
  | none =>
    rcases read with ⟨-, rfl⟩ | ⟨_, some_, -⟩
    · rfl
    · exact absurd (UScalar.eq_of_val_eq (kept.trans never.symm)) some_
  | some d =>
    simp only [Option.elim_some] at kept
    rw [U64.max_eq] at kept never
    rcases read with ⟨rfl, -⟩ | ⟨_, -, rfl, micros⟩
    · omega
    · simp only [millisOf, wholeMs, micros, U64.max_eq]
      omega

private theorem keepAlive_read {ms : U64} {asked span : Option core.time.Duration} (kept : ms.val = millisOf asked)
    (read : TcpSpanRead sockets.tcp.FAR ms span) : millisOf span = millisOf asked := by
  have never : sockets.tcp.FAR.val = U64.max := by simp [sockets.tcp.FAR]; simp [U64.max, U64.rMax, U64.numBits]
  rw [← kept]
  rcases read with ⟨rfl, rfl⟩ | ⟨_, some_, rfl, micros⟩
  · exact never.symm
  · cases asked with
    | none => exact absurd (UScalar.eq_of_val_eq (kept.trans never.symm)) some_
    | some _ => exact wholeMs_read micros kept

private theorem ackDelay_read {ms : U64} {asked span : Option core.time.Duration}
    (kept : ms.val = min 200 (asked.elim 0 wholeMs)) (read : TcpSpanRead 0#u64 ms span) :
    span.elim 0 wholeMs = min 200 (asked.elim 0 wholeMs) := by
  rw [← kept]
  rcases read with ⟨rfl, rfl⟩ | ⟨d, -, rfl, micros⟩
  · rfl
  · simp only [Option.elim_some, wholeMs, micros, U64.max_eq]
    omega

theorem SettingsOf.read_back (of : SettingsOf asked kept) (read_ : TcpOptionsOf kept read) : SameOptions asked read where
  timeout := timeout_read of.userTimeout read_.timeout
  keepAlive := keepAlive_read of.keepAlive read_.keep_alive
  ackDelay := ackDelay_read of.ackDelay read_.ack_delay
  nagle := read_.nagle.trans of.nagle
  hopLimit := read_.hop_limit.trans of.hopLimit
  tos := read_.tos.trans of.tos
  congestion := read_.congestion_control.trans of.algorithm
  timestamps := read_.timestamps.trans of.timestamps

/-- A socket whose entry has the settings of the options asked for reads those options. -/
theorem tcp_options_back
    (row : sockets.tcp.TcpSockets.row_of p.tcp table h = ok (.Ok slot)) (has : TcpSettingsAt p.tcp slot kept table)
    (of : SettingsOf asked kept) :
    ∃ read, sockets.tcp.TcpSockets.options p.tcp table h = ok (.Ok read) ∧ SameOptions asked read := by
  obtain ⟨_, ran, seen⟩ := tcpSockets_options_returns p.storage.tcpEntries table h
  cases seen with
  | stale refused => cases Library.ok_inj (refused.symm.trans row)
  | settings _ entry read at_ is =>
    cases Library.ok_inj (row.symm.trans at_.selected)
    obtain ⟨_, _, again, here, rfl⟩ := has
    obtain ⟨_, read', there⟩ := at_.entryAt
    cases Library.ok_inj (again.symm.trans read')
    cases ((slice_getElem?_eq_val ..).symm.trans here).symm.trans there
    exact ⟨_, ran, of.read_back is⟩

/-- `set_options` that is taken leaves the settings of the options asked for. -/
theorem tcp_options_settings {set : p.Sockets} (minted : h.tag ≠ 0#u64)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp set.tcp h asked = ok (.Ok (), next)) :
    ∃ kept, TcpSettingsAt p.tcp (UScalar.cast .Usize h.row) kept next ∧ SettingsOf asked kept := by
  obtain ⟨_, named, -⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := 0#u32) (opens := fun _ => True) ran
  obtain ⟨_, kept, written, of, -⟩ := tcp_options_written minted ran named
  obtain ⟨es, read, here⟩ := written.now
  exact ⟨kept, ⟨es, _, read, (tcpEntryAt_iff (set := { set with tcp := next }) read).mp ⟨es, read, here⟩, rfl⟩, of⟩

end StackAccept
