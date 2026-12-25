import StackProofs.Effect.CountedUserTimeout
import StackProofs.Top.Glue.PollPublicReachedSettingsTable
import StackProofs.Top.Glue.PollTcpRecvNone
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_icmp_error
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_take_abandoned
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_room
import FictionetStack
import StackProofs.Effect.Sockets.Close

/-! # A fact about the stored TCP settings, through the calls on a named socket

`TcpSocketsStep` is every public call that gets the TCP sockets to change. All
but `set_options` keep whatever `TcpEntryFrame` carries, `listen` and `connect` where the write of an OPEN
that was answered with a name keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

/-- The settings the layer is given leave the entries and the told sizes. -/
private theorem give_keeps {a b : TcpSocks} {socketName setting}
    (run : sockets.tcp.TcpSockets.give tcp a socketName setting = ok b) : TcpEntriesSame b a := by
  unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input at run
  simp only [Std.bind_ok] at run
  pop run
  cases Library.ok_inj run
  exact ⟨rfl, rfl, rfl⟩

/-- `set_options` and OPEN give the layer settings; the entries and the told sizes stay. -/
theorem tcp_give_changed_keeps_entries {a b : TcpSocks} {socketName old new}
    (run : sockets.tcp.TcpSockets.give_changed tcp a socketName old new = ok b) : TcpEntriesSame b a := by
  have given : ∀ {a b : TcpSocks} {cond : Bool} {setting},
      (if cond then sockets.tcp.TcpSockets.give tcp a socketName setting else ok a) = ok b →
      TcpEntriesSame b a := by
    intro a b cond setting run
    split at run
    · exact give_keeps run
    · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
  unfold sockets.tcp.TcpSockets.give_changed at run
  pop run
  split at run
  · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
  · unfold sockets.tcp.TcpSockets.give_each at run
    obtain ⟨_, counted⟩ := StackEffect.counted_user_timeout_returns new.user_timeout_us
    simp only [counted, Std.bind_ok] at run
    obtain ⟨s1, r1, run⟩ := Library.bind_ok_inv run
    obtain ⟨s2, r2, run⟩ := Library.bind_ok_inv run
    obtain ⟨s3, r3, run⟩ := Library.bind_ok_inv run
    pop run
    obtain ⟨s4, r4, run⟩ := Library.bind_ok_inv run
    obtain ⟨s5, r5, run⟩ := Library.bind_ok_inv run
    pop run
    obtain ⟨s6, r6, run⟩ := Library.bind_ok_inv run
    obtain ⟨s7, r7, run⟩ := Library.bind_ok_inv run
    have e4 : TcpEntriesSame s4 s3 := by
      split at r4
      · cases Library.ok_inj r4; exact ⟨rfl, rfl, rfl⟩
      · pop r4; exact give_keeps r4
    have e6 : TcpEntriesSame s6 s5 := by
      split at r6
      · cases Library.ok_inj r6; exact ⟨rfl, rfl, rfl⟩
      · pop r6; exact give_keeps r6
    have e8 : TcpEntriesSame b s7 := by
      split at run
      · obtain ⟨_, r8, run⟩ := Library.bind_ok_inv run
        exact (give_keeps run).trans (give_keeps r8)
      · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
    exact e8.trans ((given r7).trans (e6.trans ((given r5).trans (e4.trans
      ((given r3).trans ((given r2).trans (given r1)))))))

/-- `set_options` leaves the entries, or writes the settings of one. -/
theorem tcpSockets_set_options_written {a b : TcpSocks} {handle options answer}
    (run : sockets.tcp.TcpSockets.set_options tcp a handle options = ok (answer, b)) :
    b.entries = a.entries ∨ ∃ entries back slot next,
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) ∧
      b.entries = back (entries.set_opt slot next) ∧
      ∀ new, next = some new → ∃ old settings, entries[slot]? = some old ∧ new = { old with settings } := by
  unfold sockets.tcp.TcpSockets.set_options at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact .inl rfl
  | Ok slot =>
    obtain ⟨⟨_, invalid⟩, _, run⟩ := Library.bind_ok_inv run
    cases invalid with
    | true => cases (Library.ok_pair_inj run).2; exact .inl rfl
    | false =>
      pop run; pop run; pop run; pop run
      obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
      obtain ⟨t, write, run⟩ := Library.bind_ok_inv run
      have wrote : ∃ next, t = back (entries.set_opt slot next) ∧
          ∀ new, next = some new → ∃ old settings, entries[slot]? = some old ∧ new = { old with settings } := by
        cases here : entries[slot]? with
        | none => rw [here] at write; cases Library.ok_inj write; exact ⟨none, rfl, nofun⟩
        | some e =>
          rw [here] at write; cases Library.ok_inj write
          exact ⟨_, rfl, fun _ eq => ⟨e, _, rfl, (Option.some.inj eq).symm⟩⟩
      obtain ⟨next, rfl, left⟩ := wrote
      refine .inr ⟨entries, back, slot, next, lent, ?_, left⟩
      obtain ⟨socketName, _, run⟩ := Library.bind_ok_inv run
      cases socketName with
      | none => cases (Library.ok_pair_inj run).2; rfl
      | some _ =>
        obtain ⟨_, gave, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        exact (tcp_give_changed_keeps_entries gave).entries

namespace TcpEntryFrame

private theorem drop_room (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot : Usize}
    (run : sockets.tcp_calls.TcpSockets.drop_room tcp a slot = ok b) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.drop_room at run
  obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
  cases here : entries[slot]? with
  | none => rw [here] at run; cases Library.ok_inj run; exact frame.none_written start lent ⟨rfl, rfl, rfl⟩
  | some e => rw [here] at run; cases Library.ok_inj run; exact frame.kept_written start lent here ⟨rfl, rfl, rfl⟩ rfl

private theorem finish_open (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot socketName endpoint}
    (opens : TcpOpenWritten tcp I slot)
    (run : sockets.tcp.TcpSockets.finish_open tcp a slot socketName endpoint = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  pop run
  obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
  obtain ⟨⟨t, _⟩, write, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
  have wrote : I { a with entries := t } := by
    cases here : entries[slot]? with
    | none =>
      rw [here] at write; cases (Library.ok_pair_inj write).1; exact frame.none_written start lent ⟨rfl, rfl, rfl⟩
    | some e =>
      rw [here] at write; cases (Library.ok_pair_inj write).1
      exact opens start lent here ⟨rfl, rfl, rfl⟩
  have kept := tcp_give_changed_keeps_entries run
  exact frame.same wrote ⟨kept.entries, kept.receive, kept.send⟩

private theorem open_refused (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {call error answer}
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp a call error = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  pop run
  split at run
  · obtain ⟨⟨more, mid⟩, pull, run⟩ := Library.bind_ok_inv run
    have first := frame.polled.pull_reports pull start
    cases more with
    | true =>
      obtain ⟨⟨said, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases said <;> (cases (Library.ok_pair_inj run).2; exact frame.same first ⟨rfl, rfl, rfl⟩)
    | false => cases (Library.ok_pair_inj run).2; exact first
  · cases (Library.ok_pair_inj run).2; exact start

private theorem open_passive (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot port bound answer}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp a slot port bound = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨said, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases said with
  | Named _ | Taken | Received _ | Status _ => cases (Library.ok_pair_inj run).2; exact frame.same start ⟨rfl, rfl, rfl⟩
  | Refused _ => exact frame.open_refused run (frame.same start ⟨rfl, rfl, rfl⟩)

private theorem abort_before_open (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot : Usize}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp a slot = ok b) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at run
  pop run
  obtain ⟨⟨_, aborted⟩, _, run⟩ := Library.bind_ok_inv run
  cases aborted with
  | true =>
    unfold sockets.tcp.TcpSockets.mark_input at run
    cases Library.ok_inj run; exact frame.same start ⟨rfl, rfl, rfl⟩
  | false => cases Library.ok_inj run; exact frame.same start ⟨rfl, rfl, rfl⟩

private theorem listen_after_time_wait (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot port bound answer}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp a slot port bound = ok (answer, b))
    (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run
  pop run; pop run
  split at run
  · obtain ⟨_, aborted, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨said, _⟩, opened, run⟩ := Library.bind_ok_inv run
    have step := frame.open_passive opened (frame.abort_before_open aborted start)
    cases said <;> (cases (Library.ok_pair_inj run).2; exact step)
  · cases (Library.ok_pair_inj run).2; exact start

theorem listen (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle endpoint answer}
    (opens : ∀ slot, sockets.tcp.TcpSockets.row_of tcp a handle = ok (.Ok slot) → answer = .Ok () →
      TcpOpenWritten tcp I slot)
    (run : sockets.tcp_calls.TcpSockets.listen tcp a handle endpoint = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact start
  | Ok slot =>
    dsimp only at run
    split at run
    · cases (Library.ok_pair_inj run).2; exact start
    · pop run
      obtain ⟨⟨said, _⟩, opened, run⟩ := Library.bind_ok_inv run
      have first := frame.open_passive opened start
      cases said with
      | Ok _ =>
        obtain ⟨_, finish, run⟩ := Library.bind_ok_inv run
        obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
        exact frame.finish_open (opens slot row said.symm) finish first
      | Err _ =>
        obtain ⟨⟨said, _⟩, again, run⟩ := Library.bind_ok_inv run
        have second := frame.listen_after_time_wait again first
        cases said with
        | Ok _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at run
          obtain ⟨_, finish, run⟩ := Library.bind_ok_inv run
          obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
          exact frame.finish_open (opens slot row said.symm) finish second
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
          obtain ⟨_, rfl⟩ := run
          exact second

private theorem open_active_once (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot ends answer}
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp a slot ends = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.open_active_once at run
  obtain ⟨⟨said, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases said with
  | Named _ | Taken | Received _ | Status _ => cases (Library.ok_pair_inj run).2; exact frame.same start ⟨rfl, rfl, rfl⟩
  | Refused _ => exact frame.open_refused run (frame.same start ⟨rfl, rfl, rfl⟩)

private theorem retry_ephemeral (frame : TcpEntryFrame tcp I) {slot : Usize} :
    ∀ (a : TcpSocks) (ends : sockets.tcp_calls.Active) (tries : U32) res,
      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp a slot ends tries = ok res → I a → I res.2 := by
  apply sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.fixpoint_induct tcp slot
    (motive := fun loop => ∀ a ends tries res, loop a ends tries = ok res → I a → I res.2)
  · exact Loop.answers_admissible3 _
  · intro loop ih a ends tries res run start
    dsimp only at run
    pop run
    split at run
    · pop run; pop run
      obtain ⟨⟨r, mid⟩, once, run⟩ := Library.bind_ok_inv run
      have first := frame.open_active_once once start
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨mid', r', more⟩, kind, last⟩ := Library.bind_ok_inv run
      have same : mid' = mid := by
        cases r with
        | Ok _ => exact (Prod.mk.inj (Library.ok_inj kind)).1.symm
        | Err _ =>
          pop kind
          exact (Prod.mk.inj (Library.ok_inj kind)).1.symm
      subst same
      simp only [uncurry_apply_pair] at last
      split at last
      · exact ih _ _ _ _ last first
      · cases Library.ok_inj last; exact first
    · cases Library.ok_inj run; exact start

private theorem open_active (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {slot ends drawn answer}
    (run : sockets.tcp_calls.TcpSockets.open_active tcp a slot ends drawn = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.open_active at run
  obtain ⟨⟨once, _⟩, ran, run⟩ := Library.bind_ok_inv run
  have one := frame.open_active_once ran start
  cases once with
  | Ok _ => cases (Library.ok_pair_inj run).2; exact one
  | Err te =>
    cases te <;> try (cases (Library.ok_pair_inj run).2; exact one)
    simp only [uncurry_apply_pair] at run
    split at run
    · exact frame.retry_ephemeral _ _ _ _ run one
    · cases (Library.ok_pair_inj run).2; exact one

theorem connect (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle cx cx' remote endpoint answer}
    (opens : ∀ slot, sockets.tcp.TcpSockets.row_of tcp a handle = ok (.Ok slot) → answer = .Ok () →
      TcpOpenWritten tcp I slot)
    (run : sockets.tcp_calls.TcpSockets.connect tcp a handle cx remote endpoint = ok (answer, b, cx')) (start : I a) :
    I b := by
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact start
  | Ok slot =>
    pop run
    obtain ⟨may, _, run⟩ := Library.bind_ok_inv run
    cases may with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact start
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ends, _, run⟩ := Library.bind_ok_inv run
      cases ends with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        obtain ⟨_, rfl, _⟩ := run; exact start
      | Ok val =>
        obtain ⟨source, drawn⟩ := val
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        pop run
        obtain ⟨mid, aborted, run⟩ := Library.bind_ok_inv run
        have first : I mid := by
          split at aborted
          · exact frame.abort_before_open aborted start
          · cases Library.ok_inj aborted; exact start
        pop run; pop run
        obtain ⟨⟨opened, _⟩, ran, run⟩ := Library.bind_ok_inv run
        have second := frame.open_active ran (frame.same first ⟨rfl, rfl, rfl⟩)
        cases opened with
        | Ok _ =>
          simp only [uncurry_apply_pair] at run
          pop run
          obtain ⟨_, finish, run⟩ := Library.bind_ok_inv run
          obtain ⟨said, rest⟩ := Library.ok_pair_inj run
          cases (Prod.mk.inj rest).1
          exact frame.finish_open (opens slot row said.symm) finish second
        | Err te => cases te <;> (cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact second)

theorem close (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle answer}
    (run : sockets.tcp_calls.TcpSockets.close tcp a handle = ok (answer, b)) (start : I a) : I b := by
  cases StackEffect.close_to_run run with
  | stale => exact start
  | gone _ drop | taken _ drop => exact frame.same (frame.drop_room drop start) ⟨rfl, rfl, rfl⟩

theorem abort (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle answer}
    (run : sockets.tcp_calls.TcpSockets.abort tcp a handle = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.abort at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run; exact start
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨_, dropped, run⟩ := Library.bind_ok_inv run
    have first := frame.drop_room dropped start
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
    split at run <;> (cases (Library.ok_pair_inj run).2; exact frame.same first ⟨rfl, rfl, rfl⟩)

theorem take_icmp_error (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle answer}
    (run : sockets.tcp_calls.TcpSockets.take_icmp_error tcp a handle = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.take_icmp_error at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run; exact start
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
    cases here : entries[slot]? with
    | none => rw [here] at run; cases (Library.ok_pair_inj run).2; exact frame.none_written start lent ⟨rfl, rfl, rfl⟩
    | some e =>
      rw [here] at run; cases (Library.ok_pair_inj run).2; exact frame.kept_written start lent here ⟨rfl, rfl, rfl⟩ rfl

theorem take_abandoned (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle answer}
    (run : sockets.tcp_calls.TcpSockets.take_abandoned tcp a handle = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_calls.TcpSockets.take_abandoned at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
    obtain ⟨_, rfl⟩ := run; exact start
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
    obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
    cases here : entries[slot]? with
    | none => rw [here] at run; cases (Library.ok_pair_inj run).2; exact frame.none_written start lent ⟨rfl, rfl, rfl⟩
    | some e =>
      rw [here] at run; cases (Library.ok_pair_inj run).2; exact frame.kept_written start lent here ⟨rfl, rfl, rfl⟩ rfl

theorem send_written (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle n answer}
    (run : sockets.tcp_data.TcpSockets.send_written tcp a handle n = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_data.TcpSockets.send_written at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact start
  | Ok slot =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, dropped, run⟩ := Library.bind_ok_inv run
    have first := frame.drop_room dropped start
    split at run
    · cases (Library.ok_pair_inj run).2; exact first
    · split at run
      · cases (Library.ok_pair_inj run).2; exact first
      · obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
        cases named with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
          obtain ⟨_, rfl⟩ := run; exact first
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at run
          obtain ⟨⟨said, _⟩, _, run⟩ := Library.bind_ok_inv run
          cases said <;> (cases (Library.ok_pair_inj run).2; exact frame.same first ⟨rfl, rfl, rfl⟩)

/-- The room `send_room` lends, whatever is given back for it. -/
theorem send_room (frame : TcpEntryFrame tcp I) {a : TcpSocks} {handle answer back}
    (run : sockets.tcp_data.TcpSockets.send_room tcp a handle = ok (answer, back)) (given) (start : I a) :
    I (back given) := by
  unfold sockets.tcp_data.TcpSockets.send_room at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact start
  | Ok slot =>
    obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
    cases named with
    | Err _ => cases (Library.ok_pair_inj run).2; exact start
    | Ok _ =>
      obtain ⟨may, _, run⟩ := Library.bind_ok_inv run
      cases may with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        cases (Library.ok_pair_inj run).2; exact start
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨room, _⟩, _, run⟩ := Library.bind_ok_inv run
        cases room with
        | none => cases (Library.ok_pair_inj run).2; exact frame.same start ⟨rfl, rfl, rfl⟩
        | some p =>
          obtain ⟨front, second⟩ := p
          simp only [uncurry_apply_pair] at run
          obtain ⟨empty, _, run⟩ := Library.bind_ok_inv run
          cases empty with
          | true =>
            simp only [↓reduceIte] at run
            cases (Library.ok_pair_inj run).2; exact frame.same start ⟨rfl, rfl, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨⟨entries, lend⟩, lent, run⟩ := Library.bind_ok_inv run
            simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
            cases here : entries[slot]? with
            | none =>
              rw [here] at run; cases (Library.ok_pair_inj run).2; exact frame.none_written start lent ⟨rfl, rfl, rfl⟩
            | some e =>
              rw [here] at run; cases (Library.ok_pair_inj run).2; exact frame.kept_written start lent here
                ⟨rfl, rfl, rfl⟩ rfl

theorem send_slice (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle data answer}
    (run : sockets.tcp_data.TcpSockets.send_slice tcp a handle data = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact start
  | Ok slot =>
    obtain ⟨mid, dropped, run⟩ := Library.bind_ok_inv run
    have first : I mid := by
      split at dropped
      · exact frame.drop_room dropped start
      · cases Library.ok_inj dropped; exact start
    obtain ⟨⟨sent, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases sent with
    | Err _ => cases (Library.ok_pair_inj run).2; exact frame.same first ⟨rfl, rfl, rfl⟩
    | Ok _ =>
      simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
      split at run <;> (cases (Library.ok_pair_inj run).2; exact frame.same first ⟨rfl, rfl, rfl⟩)

theorem consume (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle n answer}
    (run : sockets.tcp_data.TcpSockets.consume tcp a handle n = ok (answer, b)) (start : I a) : I b := by
  unfold sockets.tcp_data.TcpSockets.consume at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact start
  | Ok slot =>
    obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
    cases named with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
      obtain ⟨_, rfl⟩ := run; exact start
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, sockets.tcp.TcpSockets.mark_input] at run
      split at run
      · cases (Library.ok_pair_inj run).2; exact start
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        split at run
        · cases (Library.ok_pair_inj run).2; exact start
        · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).2; exact frame.same start ⟨rfl, rfl, rfl⟩

theorem recv_slice (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {handle out out' answer}
    (run : sockets.tcp_data.TcpSockets.recv_slice tcp a handle out = ok (answer, b, out')) (start : I a) : I b := by
  have into {slot : Usize} {answer}
      (run : sockets.tcp_data.TcpSockets.read_into tcp a slot out = ok (answer, b, out')) : I b := by
    unfold sockets.tcp_data.TcpSockets.read_into at run
    obtain ⟨⟨read, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases read with
    | Ok p =>
      obtain ⟨_, owes⟩ := p
      simp only [uncurry_apply_pair, sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at run
      split at run <;> (cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact frame.same start ⟨rfl, rfl, rfl⟩)
    | Err =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact frame.same start ⟨rfl, rfl, rfl⟩
  unfold sockets.tcp_data.TcpSockets.recv_slice at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact start
  | Ok slot =>
    pop run
    split at run
    · exact into run
    · pop run
      split at run
      · cases (Prod.mk.inj (Library.ok_pair_inj run).2).1; exact start
      · rcases tcp_recv_none_cases run with ⟨_, _, rfl, _⟩ | ⟨_, run⟩
        · exact start
        · exact into run

end TcpEntryFrame

namespace TcpSettingsFrame

theorem listen (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {handle endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp a handle endpoint = ok (answer, b)) : I a → I b :=
  frame.entry.listen (fun slot _ _ => frame.opened slot) run

theorem connect (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {handle cx cx' remote endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.connect tcp a handle cx remote endpoint = ok (answer, b, cx')) : I a → I b :=
  frame.entry.connect (fun slot _ _ => frame.opened slot) run

end TcpSettingsFrame

#print axioms TcpEntryFrame.listen
#print axioms TcpEntryFrame.connect
#print axioms TcpEntryFrame.send_room

end StackGlue.Poll
