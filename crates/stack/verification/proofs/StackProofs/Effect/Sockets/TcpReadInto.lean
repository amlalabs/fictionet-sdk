import FictionetStack.Groups.sockets_tcp_data_TcpSockets_read_into
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_slice
import FictionetCore
import StackProofs.Effect.Sockets.TcpMarkInput
import StackProofs.Effect.Sockets.TcpShown

/-! `TcpSockets.read_into`, the one place proofs read it: the layer copies and takes the octets;
the entry keeps how many of the shown ones are left. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The input marks a receive leaves when it owes the peer a window update. -/
def tcpReadMarked (owes : Bool) (table : TcpSocks) : TcpSocks :=
  if owes then { table with due_at := 0#u64, input := true, touched := true } else table

variable (tcp) in
/-- What `read_into` of the row at `slot` answers, the table after it and what `out` holds then. -/
inductive TcpReadIntoRun (table : TcpSocks) (slot : Usize) (out : Slice U8) :
    core.result.Result Usize sockets.tcp.RecvError → TcpSocks → Slice U8 → Prop
  | refused {error : fictionet_interface_streams.tcp.TcpError} {said : sockets.tcp.RecvError} {host : Tcp TM B G C O}
      {written : Slice U8}
      (read : stream.Tcp.read_recv_at TcpMem table.host table.now slot out = ok (.Err error, host, written))
      (named : sockets.tcp_data.recv_error error = ok said) :
      TcpReadIntoRun table slot out (.Err said) { table with host := host } written
  | given {count shown : Usize} {owes : Bool} {host : Tcp TM B G C O} {written : Slice U8} {mid : TcpSocks}
      (read : stream.Tcp.read_recv_at TcpMem table.host table.now slot out = ok (.Ok (count, owes), host, written))
      (showed : sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok shown)
      (lowered : if 0 < shown.val then TcpShownWritten tcp slot (core.num.Usize.saturating_sub shown count) table mid
        else mid = table) :
      TcpReadIntoRun table slot out (.Ok count) (tcpReadMarked owes { mid with host := host }) written

private theorem written_host {slot count : Usize} {table after : TcpSocks} {host : Tcp TM B G C O} :
    TcpShownWritten tcp slot count { table with host := host } after ↔
      ∃ mid, TcpShownWritten tcp slot count table mid ∧ after = { mid with host := host } := by
  constructor
  · rintro ⟨entries, back, lent, rfl⟩; exact ⟨_, ⟨entries, back, lent, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨entries, back, lent, rfl⟩, rfl⟩; exact ⟨entries, back, lent, rfl⟩

theorem tcpSockets_read_into_effect {table after : TcpSocks} {slot : Usize} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError} :
    sockets.tcp_data.TcpSockets.read_into tcp table slot out = ok (answer, after, written) ↔
      TcpReadIntoRun tcp table slot out answer after written := by
  have marked : ∀ (owes : Bool) (count : Usize) (left_ : TcpSocks) (filled : Slice U8),
      (if owes = true then do
          let next ← sockets.tcp.TcpSockets.mark_input tcp left_
          ok (core.result.Result.Ok count, next, filled)
        else ok (core.result.Result.Ok count, left_, filled)) =
        (ok (.Ok count, tcpReadMarked owes left_, filled) :
          Result (core.result.Result Usize sockets.tcp.RecvError × TcpSocks × Slice U8)) := by
    intro owes count left_ filled
    cases owes <;> simp [tcpReadMarked, tcpSockets_mark_input_eq]
  constructor
  · intro run
    unfold sockets.tcp_data.TcpSockets.read_into at run
    obtain ⟨⟨said, host, filled⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases said with
    | Err _ =>
      obtain ⟨_, named, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .refused read named
    | Ok given =>
      obtain ⟨count, owes⟩ := given
      simp only [uncurry_apply_pair] at run
      obtain ⟨shown, showed, run⟩ := Library.bind_ok_inv run
      rw [tcpSockets_shown_at_entries (one := table) (two := { table with host := host }) rfl] at showed
      obtain ⟨left_, keeps, run⟩ := Library.bind_ok_inv run
      rw [marked] at run
      cases Library.ok_inj run
      by_cases some_ : 0 < shown.val
      · rw [ite_eq_left (show shown > 0#usize from some_)] at keeps
        simp only [lift, Std.bind_ok] at keeps
        obtain ⟨mid, wrote, rfl⟩ := written_host.mp (tcpSockets_set_shown_effect.mp keeps)
        exact .given read showed (by rw [ite_eq_left some_]; exact wrote)
      · rw [ite_eq_right (show ¬ shown > 0#usize from some_)] at keeps
        cases Library.ok_inj keeps
        exact .given read showed (by rw [ite_eq_right some_])
  · intro run
    unfold sockets.tcp_data.TcpSockets.read_into
    cases run with
    | refused read named => simp only [read, Std.bind_ok, uncurry_apply_pair, named]
    | @given count shown owes host _ mid read showed lowered =>
      rw [← tcpSockets_shown_at_entries (one := table) (two := { table with host := host }) rfl] at showed
      simp only [read, Std.bind_ok, uncurry_apply_pair, showed]
      by_cases some_ : 0 < shown.val
      · rw [ite_eq_left some_] at lowered
        rw [ite_eq_left (show shown > 0#usize from some_)]
        simp only [lift, Std.bind_ok]
        rw [tcpSockets_set_shown_effect.mpr (written_host.mpr ⟨mid, lowered, rfl⟩), Std.bind_ok, marked]
      · rw [ite_eq_right some_] at lowered
        rw [ite_eq_right (show ¬ shown > 0#usize from some_), Std.bind_ok, marked, lowered]

/-- The table is the one before with the layer's host after its read, the count of shown octets
moved and, when an update is owed, the input marks. -/
theorem TcpReadIntoRun.moved {table after : TcpSocks} {slot : Usize} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : TcpReadIntoRun tcp table slot out answer after written) :
    ∃ said host mid owes, stream.Tcp.read_recv_at TcpMem table.host table.now slot out = ok (said, host, written) ∧
      TcpShownMoved tcp slot table mid ∧ after = tcpReadMarked owes { mid with host := host } := by
  cases run with
  | refused read _ => exact ⟨_, _, table, false, read, .inl rfl, rfl⟩
  | given read _ lowered =>
    refine ⟨_, _, _, _, read, ?_, rfl⟩
    split at lowered
    · exact .inr ⟨_, lowered⟩
    · exact .inl lowered

/-- What `read_into` answers where the layer's read answered `said`. -/
def TcpReadSays : core.result.Result (Usize × Bool) fictionet_interface_streams.tcp.TcpError →
    core.result.Result Usize sockets.tcp.RecvError → Prop
  | .Ok (count, _), answer => answer = .Ok count
  | .Err error, answer => ∃ said, sockets.tcp_data.recv_error error = ok said ∧ answer = .Err said

theorem TcpReadIntoRun.answered {table after : TcpSocks} {slot : Usize} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : TcpReadIntoRun tcp table slot out answer after written) :
    ∃ said, stream.Tcp.read_recv_at TcpMem table.host table.now slot out = ok (said, after.host, written) ∧
      TcpReadSays said answer := by
  cases run with
  | refused read named => exact ⟨_, read, _, named, rfl⟩
  | @given count _ owes _ _ _ read _ _ => exact ⟨.Ok (count, owes), by cases owes <;> exact read, rfl⟩

open Machines.Storage in
/-- The layer gave octets: they are given, whatever count has to be written. Where none was shown
no count is. -/
theorem TcpReadIntoRun.given_returns
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {table : TcpSocks} {slot count : Usize} {owes : Bool} {out written : Slice U8} {host : Tcp TM B G C O}
    (read : stream.Tcp.read_recv_at TcpMem table.host table.now slot out = ok (.Ok (count, owes), host, written)) :
    ∃ mid, TcpShownMoved tcp slot table mid ∧
      (sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok 0#usize → mid = table) ∧
      TcpReadIntoRun tcp table slot out (.Ok count) (tcpReadMarked owes { mid with host := host }) written := by
  obtain ⟨shown, showed⟩ := tcpSockets_shown_at_returns law slot table
  by_cases some_ : 0 < shown.val
  · obtain ⟨mid, wrote⟩ := tcpSockets_set_shown_returns law slot (core.num.Usize.saturating_sub shown count) table
    exact ⟨mid, .inr ⟨_, wrote⟩, fun none_ => by cases Library.ok_inj (showed.symm.trans none_); exact absurd some_ (by decide),
      .given read showed (by rw [ite_eq_left some_]; exact wrote)⟩
  · exact ⟨table, .inl rfl, fun _ => rfl, .given read showed (by rw [ite_eq_right some_])⟩

open Machines.Storage in
/-- It returns where the layer's read does. -/
theorem tcpSockets_read_into_returns
    (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (errors : ∀ error, ∃ said, sockets.tcp_data.recv_error error = ok said)
    {table : TcpSocks} {slot : Usize} {out : Slice U8}
    (reads : ∃ answer, stream.Tcp.read_recv_at TcpMem table.host table.now slot out = ok answer) :
    ∃ answer, sockets.tcp_data.TcpSockets.read_into tcp table slot out = ok answer := by
  obtain ⟨⟨said, host, filled⟩, read⟩ := reads
  unfold sockets.tcp_data.TcpSockets.read_into
  rw [read, Std.bind_ok]
  simp only [uncurry_apply_pair]
  cases said with
  | Err error =>
    obtain ⟨_, named⟩ := errors error
    simp only [named, Std.bind_ok]
    exact ⟨_, rfl⟩
  | Ok given =>
    obtain ⟨count, owes⟩ := given
    obtain ⟨shown, showed⟩ := tcpSockets_shown_at_returns law slot { table with host := host }
    simp only [uncurry_apply_pair, showed, Std.bind_ok, lift]
    obtain ⟨next, written⟩ :=
      tcpSockets_set_shown_returns law slot (core.num.Usize.saturating_sub shown count) { table with host := host }
    rw [tcpSockets_set_shown_effect.mpr written]
    split <;> simp only [Std.bind_ok, tcpSockets_mark_input_eq] <;> split <;> exact ⟨_, rfl⟩

/-- `recv_slice` reads the row of a handle that has octets ready. In every other case it changes nothing. -/
theorem tcpSockets_recv_slice_reads {table after : TcpSocks} {handle : sockets.TcpHandle} {out written : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.RecvError}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp table handle out = ok (answer, after, written)) :
    (∃ slot, sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot) ∧
      sockets.tcp_data.TcpSockets.read_into tcp table slot out = ok (answer, after, written)) ∨ after = table := by
  have left : ∀ {a b : core.result.Result Usize sockets.tcp.RecvError} {t t' : TcpSocks} {c c' : Slice U8},
      ok (a, t, c) = ok (b, t', c') → t' = t := fun same => (Prod.mk.inj (Library.ok_pair_inj same).2).1.symm
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => exact .inr (left run)
  | Ok slot =>
    obtain ⟨ready, _, run⟩ := Library.bind_ok_inv run
    cases ready with
    | true => exact .inl ⟨slot, row, run⟩
    | false =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨said, _, run⟩ := Library.bind_ok_inv run
      cases said <;> obtain ⟨_, _, run⟩ := Library.bind_ok_inv run <;> exact .inr (left run)

#print axioms tcpSockets_read_into_effect
#print axioms TcpReadIntoRun.moved
#print axioms tcpSockets_read_into_returns

end StackEffect
