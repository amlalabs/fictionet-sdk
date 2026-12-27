import FictionetLayerTcp.Groups.Tcp_run_timers_loop
import TcpLayer.Effect.Result.BindCongrOk
import TcpLayer.Lemmas.Scoreboard

/-! # `Tcp::run_timers`, the one place proofs read it

Steps the clock, clears what was put off at an earlier time, ticks each row that is due, and ends each listener's
half-open connection whose user timeout is over.
`run_timers_walk` (the pass returns), `run_timers_ran` (a pass that returned) and `run_timers_beside` (two
hosts) are the only proofs that unfold `fictionet_layer_tcp.Tcp.run_timers`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

/-- What the pass does to a row: it ticks one that is due at `now`, then ends a half-open connection whose user timeout
is over. The flags say that a report is owed and that an advice is. -/
def rowTimers {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) : Result ((Bool × Bool) × conn.Conn B E) := do
  let ((reported, advised), ticked) ←
    if row.incarnation.timers.wake ≤ now then tick_if_not_deferred iR iM eR eM row now
    else ok ((false, false), row)
  let (ended, left) ← alive.Conn.end_half_open iR iM eR eM ticked now
  ok ((reported || ended, advised), left)

/-- What the pass does at the place `at_`: the timers of the row there. -/
def timersAt (s : Tcp M B E R O) (at_ : Usize) (now : U64) : Result (Tcp M B E R O) := do
  let (slot, back) ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_
  match slot with
  | none => ok { s with rows := back none }
  | some row => do
    let ((reported, advised), left) ← rowTimers mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now
    ok { s with
      rows := back (some left)
      reports_owed := s.reports_owed || reported
      advice_owed := s.advice_owed || advised }

/-- One turn of the loop does what `timersAt` says, and goes on at the next place. -/
private theorem loop_step {s : Tcp M B E R O} {now : U64} {count at_ : Usize} (inside : at_ < count) :
    Tcp.run_timers_loop mem s.rows s.reports_owed s.advice_owed now count at_ = (do
      let next ← timersAt mem s at_ now
      let after ← at_ + 1#usize
      Tcp.run_timers_loop mem next.rows next.reports_owed next.advice_owed now count after) := by
  rw [Tcp.run_timers_loop.eq_1, ite_eq_left inside]
  unfold timersAt
  simp only [Std.bind_assoc]
  refine bind_congr_of_ok _ _ _ fun ⟨slot, back⟩ _ => ?_
  simp only [uncurry_apply_pair]
  cases slot with
  | none => simp only [bind_ok, uncurry_apply_pair]
  | some row =>
    unfold rowTimers
    by_cases due : row.incarnation.timers.wake ≤ now
    · simp only [due, ↓reduceIte, Std.bind_assoc]
      refine bind_congr_of_ok _ _ _ fun ⟨⟨_, _⟩, _⟩ _ => ?_
      simp only [bind_ok, uncurry_apply_pair, Std.bind_assoc]
      refine bind_congr_of_ok _ _ _ fun ⟨_, _⟩ _ => ?_
      simp only [bind_ok, uncurry_apply_pair, Bool.or_assoc]
    · simp only [due, ↓reduceIte, bind_ok, uncurry_apply_pair, Std.bind_assoc]
      refine bind_congr_of_ok _ _ _ fun ⟨_, _⟩ _ => ?_
      simp only [bind_ok, uncurry_apply_pair, Bool.false_or, Bool.or_false]

/-- The pass writes the rows and the two marks alone. -/
private theorem timersAt_rest {s next : Tcp M B E R O} {at_ : Usize} {now : U64}
    (run : timersAt mem s at_ now = ok next) :
    next = { s with rows := next.rows, reports_owed := next.reports_owed, advice_owed := next.advice_owed } := by
  unfold timersAt at run
  obtain ⟨⟨slot, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none => cases Library.ok_inj run; rfl
  | some =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run; rfl

private theorem next_place {at_ count : Usize} (inside : at_ < count) :
    ∃ after : Usize, at_ + 1#usize = ok after ∧ after.val = at_.val + 1 := by
  obtain ⟨after, added, value⟩ := Library.ok_of_spec
    (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  exact ⟨after, added, by scalar_tac⟩

private theorem loop_walk (P : Nat → Tcp M B E R O → Prop) {now : U64} {count : Usize}
    (step : ∀ (at_ : Usize) current, at_.val < count.val → P at_.val current →
      ∃ next, timersAt mem current at_ now = ok next ∧ P (at_.val + 1) next) :
    ∀ (left : Nat) (at_ : Usize) (s : Tcp M B E R O), count.val - at_.val = left → at_.val ≤ count.val →
      P at_.val s → ∃ rows reports advice,
        Tcp.run_timers_loop mem s.rows s.reports_owed s.advice_owed now count at_ = ok (rows, reports, advice) ∧
          P count.val { s with rows := rows, reports_owed := reports, advice_owed := advice } := by
  intro left
  induction left with
  | zero =>
    intro at_ s done bound here
    have over : ¬ at_ < count := by scalar_tac
    refine ⟨s.rows, s.reports_owed, s.advice_owed, ?_, ?_⟩
    · rw [Tcp.run_timers_loop.eq_1, ite_eq_right over]
    · have same : at_.val = count.val := by omega
      exact same ▸ here
  | succ left ih =>
    intro at_ s todo bound here
    have inside : at_ < count := by scalar_tac
    obtain ⟨after, added, value⟩ := next_place inside
    obtain ⟨next, run, there⟩ := step at_ s inside here
    obtain ⟨rows, reports, advice, rest, final⟩ := ih after next (by omega) (by omega) (value ▸ there)
    refine ⟨rows, reports, advice, ?_, ?_⟩
    · rw [loop_step mem inside, run, bind_ok, added, bind_ok]
      exact rest
    · rw [timersAt_rest mem run] at final
      exact final

/-- Two hosts side by side: what relates them is kept while both go through the same places. -/
private theorem loop_beside (Q : Tcp M B E R O → Tcp M B E R O → Prop) {now : U64} {count : Usize}
    (step : ∀ (at_ : Usize) current other next, at_.val < count.val → timersAt mem current at_ now = ok next →
      Q current other → ∃ otherNext, timersAt mem other at_ now = ok otherNext ∧ Q next otherNext) :
    ∀ (left : Nat) (at_ : Usize) (s other : Tcp M B E R O) {rows : R} {reports advice : Bool},
      count.val - at_.val = left → Q s other →
      Tcp.run_timers_loop mem s.rows s.reports_owed s.advice_owed now count at_ = ok (rows, reports, advice) →
      ∃ rows' reports' advice',
        Tcp.run_timers_loop mem other.rows other.reports_owed other.advice_owed now count at_ =
          ok (rows', reports', advice') ∧
        Q { s with rows := rows, reports_owed := reports, advice_owed := advice }
          { other with rows := rows', reports_owed := reports', advice_owed := advice' } := by
  intro left
  induction left with
  | zero =>
    intro at_ s other rows reports advice done here run
    have over : ¬ at_ < count := by scalar_tac
    rw [Tcp.run_timers_loop.eq_1, ite_eq_right over] at run
    cases Library.ok_inj run
    exact ⟨other.rows, other.reports_owed, other.advice_owed,
      by rw [Tcp.run_timers_loop.eq_1, ite_eq_right over], here⟩
  | succ left ih =>
    intro at_ s other rows reports advice todo here run
    have inside : at_ < count := by scalar_tac
    obtain ⟨after, added, value⟩ := next_place inside
    rw [loop_step mem inside] at run
    obtain ⟨next, place, run⟩ := Library.bind_ok_inv run
    rw [added, bind_ok] at run
    obtain ⟨otherNext, otherPlace, there⟩ := step at_ s other next inside place here
    obtain ⟨rows', reports', advice', rest, final⟩ := ih after next otherNext (by omega) there run
    refine ⟨rows', reports', advice', ?_, ?_⟩
    · rw [loop_step mem inside, otherPlace, bind_ok, added, bind_ok]
      exact rest
    · rw [timersAt_rest mem place, timersAt_rest mem otherPlace] at final
      exact final

/-- A pass that returned stepped the clock, cleared earlier deferrals and went over the places: what holds
then, and is kept by each place, holds after it. -/
theorem run_timers_ran {s after : Tcp M B E R O} {asked : U64} (run : Tcp.run_timers mem s asked = ok after) :
    ∃ now clocked ready count, Tcp.step_clock mem s asked = ok (now, clocked) ∧
      (if clocked.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem clocked now else ok clocked) = ok ready ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ready.rows = ok count ∧
      ∀ P : Tcp M B E R O → Prop, P ready → (∀ (at_ : Usize) current next, at_.val < count.val →
        timersAt mem current at_ now = ok next → P current → P next) → P after := by
  unfold Tcp.run_timers at run
  obtain ⟨⟨now, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨ready, clear, run⟩ := Library.bind_ok_inv run
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, walk, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine ⟨now, clocked, ready, count, clock, clear, counted, fun P start step => ?_⟩
  -- The host beside itself.
  obtain ⟨_, _, _, -, -, final⟩ := loop_beside mem (fun one other => one = other ∧ P one)
    (fun at_ current other next inside place ⟨same, held⟩ =>
      ⟨next, same ▸ place, rfl, step at_ current next inside place held⟩) _ 0#usize ready ready rfl ⟨rfl, start⟩ walk
  exact final

/-- Two hosts side by side: if they stay related over the clock and the cleared deferrals, and over each place,
the pass returns for the second as well, and they are related after it. -/
theorem run_timers_beside (Q : Tcp M B E R O → Tcp M B E R O → Prop) {s other after : Tcp M B E R O} {asked : U64}
    (run : Tcp.run_timers mem s asked = ok after)
    (start : ∀ now clocked ready count, Tcp.step_clock mem s asked = ok (now, clocked) →
      (if clocked.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem clocked now else ok clocked) = ok ready →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ready.rows = ok count →
      ∃ clocked' ready', Tcp.step_clock mem other asked = ok (now, clocked') ∧
        (if clocked'.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem clocked' now
          else ok clocked') = ok ready' ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ready'.rows = ok count ∧ Q ready ready')
    (step : ∀ (now : U64) (at_ : Usize) current beside next, timersAt mem current at_ now = ok next →
      Q current beside → ∃ besideNext, timersAt mem beside at_ now = ok besideNext ∧ Q next besideNext) :
    ∃ after', Tcp.run_timers mem other asked = ok after' ∧ Q after after' := by
  unfold Tcp.run_timers at run
  obtain ⟨⟨now, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨ready, clear, run⟩ := Library.bind_ok_inv run
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, walk, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨clocked', ready', clock', clear', counted', related⟩ := start now clocked ready count clock clear counted
  obtain ⟨_, _, _, walk', final⟩ := loop_beside mem Q (fun at_ one two next _ => step now at_ one two next)
    _ 0#usize ready ready' rfl related walk
  refine ⟨_, ?_, final⟩
  unfold Tcp.run_timers
  rw [clock', bind_ok]
  simp only [uncurry_apply_pair]
  rw [clear', bind_ok, counted', bind_ok, walk', bind_ok]
  rfl

/-- What holds once the clock is stepped and earlier deferrals are cleared, and is kept from each place
to the next, holds after the pass, and the pass returns. -/
theorem run_timers_walk (P : Nat → Tcp M B E R O → Prop) {s clocked ready : Tcp M B E R O} {asked now : U64}
    {count : Usize} (clock : Tcp.step_clock mem s asked = ok (now, clocked))
    (clear : (if clocked.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem clocked now
      else ok clocked) = ok ready)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ready.rows = ok count)
    (start : P 0 ready)
    (step : ∀ (at_ : Usize) current, at_.val < count.val → P at_.val current →
      ∃ next, timersAt mem current at_ now = ok next ∧ P (at_.val + 1) next) :
    ∃ after, Tcp.run_timers mem s asked = ok after ∧ P count.val after := by
  obtain ⟨rows, reports, advice, walk, final⟩ :=
    loop_walk mem P step count.val 0#usize ready (by simp) (by simp) start
  refine ⟨_, ?_, final⟩
  unfold Tcp.run_timers
  rw [clock, bind_ok]
  simp only [uncurry_apply_pair]
  rw [clear, bind_ok, counted, bind_ok, walk, bind_ok]
  rfl

end TcpEffect
