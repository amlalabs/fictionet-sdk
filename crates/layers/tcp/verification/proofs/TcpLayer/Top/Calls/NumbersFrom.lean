import TcpLayer.Effect.RowKept.Output.ArmDeferredFirst
import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Lemmas.NoHangs.Fixed.HeldTextWaits
import TcpLayer.Lemmas.NoHangs.Fixed.Resolution
import TcpLayer.Lemmas.NoHangs.Fixed.RunTimers
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.Queue.TakeOwedRows
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Top.Join.DeferredRow
import TcpLayer.Top.Join.Learned

/-! # The numbers that a run of calls chooses are the clock's at a time from its start on

`NumbersKept mem scope s₁ s` is what calls of `scope` keep. `NumbersFrom mem start s₁ s` is it for the calls of a poll, each
made at `start` or later: an initial sequence number in `s` that the row did not have in `s₁` is the clock's at a time from
`start` to the host's clock in `s`. Each lemma asks lawful storage and a table that counts its places, and no invariant of
the host. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines (callTime)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The table says how many places it has. -/
abbrev Counted (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n

/-- Every row of `s` was in its place in `s₁`, with the number it has or one that a call of this `scope` may give. -/
structure NumbersKept (mem : memory.Memory M Bf Rn Rw Ow) (scope : Scope) (s₁ s : Tcp M Bf Rn Rw Ow) : Prop where
  choice : SameChoice s₁ s
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₁.rows
  rows : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    ∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows i = ok (some old) ∧
      NumberKept (callSeat scope s₁ s) row old

/-- The calls of a poll open nothing. They may send, and take a SYN. The numbers that they give are the clock's at `start` or later. -/
abbrev NumbersFrom (mem : memory.Memory M Bf Rn Rw Ow) (start : Nat) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  NumbersKept mem ⟨start, False, True, True⟩

namespace NumbersKept

variable {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {now : U64} {s₁ s s' : Tcp M Bf Rn Rw Ow}

theorem of_kept (kept : HostKept mem scope s s') : NumbersKept mem scope s s' where
  choice := kept.choice
  count := kept.table.count
  rows i row read := let ⟨old, prior, _, _, number⟩ := kept.table.rows i row read; ⟨old, prior, number⟩

theorem trans (first : NumbersKept mem scope s₁ s) (second : NumbersKept mem scope s s') : NumbersKept mem scope s₁ s' where
  choice := first.choice.trans second.choice
  count := second.count.trans first.count
  rows i row read :=
    let ⟨mid, between, late⟩ := second.rows i row read
    let ⟨old, prior, early⟩ := first.rows i mid between
    ⟨old, prior, (late.mono (callSeat_last first.choice)).trans (early.mono (callSeat_first second.choice))⟩

/-- The calls leave the reading of the clock of the numbers. -/
theorem micros (kept : NumbersKept mem scope s s') : s'.micros = s.micros := kept.choice.micros

/-- A step that leaves the rows. -/
theorem of_rows (same : s'.rows = s.rows) (choice : SameChoice s s' := by exact ⟨rfl, rfl, rfl, le_rfl⟩) :
    NumbersKept mem scope s s' :=
  ⟨choice, congrArg _ same, fun _ row read => ⟨row, same ▸ read, .same rfl⟩⟩

theorem refl (s : Tcp M Bf Rn Rw Ow) : NumbersKept mem scope s s := .of_rows rfl

theorem counted (kept : NumbersKept mem scope s s') (before : Counted mem s) : Counted mem s' :=
  before.imp fun _ => kept.count.trans

theorem of_learned {lesson} (run : (tcpLearns mem).learned s = ok (lesson, s')) : NumbersKept mem scope s s' := by
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((learned_eq mem s).symm.trans run)
  exact .of_rows rfl

variable (laws : TcpStorageLaws mem)
include laws

theorem of_arrive {below answer} (from_ : scope.start ≤ callTime now)
    (run : (tcpTakes mem).arrive s now below = ok (answer, s')) (takes : scope.takes := by trivial) : NumbersKept mem scope s s' :=
  .of_kept (arrive_kept laws takes run (from_.trans (by rw [TcpLayerStepClock.effNow_val]; omega)) (.refl _))

theorem of_pull (counted : Counted mem s) {report} (run : (tcpTakes mem).pull s now = ok (report, s')) :
    NumbersKept mem scope s s' :=
  .of_kept (pull_kept laws counted.choose_spec (.refl _) run)

theorem of_prepare (counted : Counted mem s) (from_ : scope.start ≤ callTime now) {offer}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (offer, s')) : NumbersKept mem scope s s' :=
  .of_kept (prepare_kept laws counted.choose_spec run from_ (.refl _))

theorem of_unblocked (counted : Counted mem s) (run : (tcpTakes mem).LayerInst.unblocked s = ok s') :
    NumbersKept mem scope s s' :=
  .of_kept (unblocked_kept laws counted run)

theorem of_waiting {hop : U128} (run : (tcpTakes mem).LayerInst.waiting_for_v6 s hop = ok s') :
    NumbersKept mem scope s s' :=
  .of_kept (.of_waiting laws (.refl _) run)

theorem of_failed {hop : U128} (run : (tcpTakes mem).LayerInst.failed_v6 s now hop = ok s') :
    NumbersKept mem scope s s' :=
  .of_kept (.of_failed laws (.refl _) run)

theorem of_held_text_waits (from_ : scope.start ≤ callTime now) (run : Tcp.held_text_waits mem s now = ok s') :
    NumbersKept mem scope s s' :=
  .of_kept (held_text_waits_kept laws run from_ (.refl _))

/-- Other memory in a row leaves the numbers. -/
theorem of_refitted {at_ : Usize} (counted : Counted mem s) (step : Refitted mem at_ s s') : NumbersKept mem scope s s' := by
  obtain ⟨⟨_, rfl⟩, rows⟩ := step
  refine ⟨⟨rfl, rfl, rfl, le_rfl⟩, rows.count, fun i row read => ?_⟩
  obtain ⟨old, ⟨_, _, _, prior⟩, number⟩ := rows.back i row (slotSome_of_read laws (counted.imp fun _ => rows.count.trans) read)
  exact ⟨old, prior, by rcases number with rfl | ⟨-, _, _, _, rfl⟩ <;> exact .same rfl⟩

theorem of_settle {memoryOf sizes} {at_ : Usize} {did : Bool} (counted : Counted mem s)
    (run : settleWith mem memoryOf s at_ sizes = ok (did, s')) : NumbersKept mem scope s s' := by
  have settled {mid} (settle : Tcp.settle mem s at_ = ok (did, mid)) : NumbersKept mem scope s mid :=
    .of_kept (TcpLayerSettle.settle_kept laws settle (.refl _))
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, step⟩⟩ | ⟨-, -, -, step⟩
  · exact .refl _
  · exact settled settle
  · exact (settled settle).trans (.of_refitted laws ((settled settle).counted counted) step)
  · exact .of_refitted laws counted step

omit laws in
/-- `deferred` leaves what chooses a number, and steps the clock. -/
private theorem deferred_choice (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : SameChoice s s' := by
  have stepped : SameChoice s (TcpLayerStepClock.stepped s now) := by
    rw [TcpLayerStepClock.stepped_eq]
    exact ⟨rfl, rfl, rfl, TcpLayerStepClock.clock_le_effNow _ _⟩
  replace run := (TcpEffect.Tcp.layer_deferred_eq mem s now).symm.trans run
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at run
  simp only [uncurry_apply_pair] at run
  refine stepped.trans ?_
  split at run
  · obtain rfl := Library.ok_inj run
    exact .refl _
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact ⟨rfl, rfl, rfl, le_rfl⟩
    · obtain ⟨⟨_, _⟩, taken, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape taken
      exact ⟨rfl, rfl, rfl, le_rfl⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> (obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl, rfl, le_rfl⟩)

theorem of_deferred (counted : Counted mem s) (run : (tcpTakes mem).LayerInst.deferred s now = ok s') :
    NumbersKept mem scope s s' := by
  have kept := RowsRel.of_deferred laws run
  refine ⟨deferred_choice run, kept.count, fun i row read => ?_⟩
  obtain ⟨old, ⟨_, _, _, prior⟩, same | ⟨-, _, arm, rfl⟩⟩ :=
    kept.back i row (slotSome_of_read laws (counted.imp fun _ => kept.count.trans) read)
  · exact ⟨old, prior, same ▸ .same rfl⟩
  · exact ⟨old, prior, («fictionet_layer_tcp.output.Conn.arm_deferred_first» arm).number.written⟩

/-- It puts off first segments, tells TCP to go on before and after, and runs the timers of each row. -/
theorem of_run_timers (counted : Counted mem s) (from_ : scope.start ≤ callTime now) (run : Tcp.run_timers mem s now = ok s') :
    NumbersKept mem scope s s' := by
  obtain ⟨_, _, _, letGo, putOff, told, kept⟩ := run_timers_kept laws run
  have prepared {a b offer} (held : NumbersKept mem scope s a) (run : (tcpTakes mem).LayerInst.prepare a now = ok (offer, b)) :=
    held.trans (.of_prepare laws (held.counted counted) from_ run)
  have drained := TcpEffect.put_off_firsts_ran mem (P := NumbersKept mem scope s) putOff (.of_unblocked laws counted letGo)
    (fun _ held => held.trans (.of_rows rfl))
    (fun held offered put => (prepared held offered).trans (.of_deferred laws ((prepared held offered).counted counted) put)) prepared
  exact (drained.trans (.of_unblocked laws (drained.counted counted) told)).trans (.of_kept (kept _))

omit laws in
private theorem taken {owed : Owed} (kept : NumbersKept mem scope s₁ s) (run : Tcp.take_owed mem s = ok (owed, s')) :
    NumbersKept mem scope s₁ s' := by
  obtain ⟨_, _, _, -, rfl⟩ := TcpEffect.Tcp.take_owed_shape run
  exact kept.trans (.of_rows rfl)

theorem of_emit {out out' : Slice U8} (run : (tcpTakes mem).LayerInst.emit s now out = ok (s', out'))
    (sends : scope.sends := by trivial) :
    NumbersKept mem scope s s' :=
  emit_keeps (K := NumbersKept mem scope s) (scope := scope) (fun kept before => before.trans (.of_kept kept)) sends laws
    (fun _ {_ _ _} take kept => kept.taken take) (.refl _) run

theorem of_unsent (counted : Counted mem s) {why} (run : (tcpTakes mem).LayerInst.unsent s now why = ok s')
    (sends : scope.sends := by trivial) : NumbersKept mem scope s s' :=
  (unsent_keeps (K := NumbersKept mem scope s) (scope := scope) (fun kept before => before.trans (.of_kept kept))
    sends laws (fun _ {_ _ _} take kept => kept.taken take) (.refl _) run).elim id 
    fun ⟨_, _, _, put, grown⟩ => (NumbersKept.of_deferred laws counted put).trans (.of_kept grown)

end NumbersKept

end TcpTop
