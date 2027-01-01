import FictionetLayerTcp.Groups.Tcp_run_timers_loop
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_unblocked
import CoreProofs.Lemmas.Loop.For
import Library
import TcpLayer.Lemmas.Scoreboard

/-! # `Tcp::run_timers`, the one place proofs read it

Tells TCP to go on, puts off each first segment that has no timer, tells TCP to go on again, steps the clock, ticks each
row that is due, and ends each listener's half-open connection whose user timeout is over. `run_timers_walk` (the call
returns) and `run_timers_ran` (a call that returned) are the only proofs that unfold
`fictionet_layer_tcp.Tcp.run_timers`. -/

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
  refine Library.bind_congr_of_ok fun ⟨slot, back⟩ _ => ?_
  simp only [uncurry_apply_pair]
  cases slot with
  | none => simp only [bind_ok, uncurry_apply_pair]
  | some row =>
    unfold rowTimers
    by_cases due : row.incarnation.timers.wake ≤ now
    · simp only [due, ↓reduceIte, Std.bind_assoc]
      refine Library.bind_congr_of_ok fun ⟨⟨_, _⟩, _⟩ _ => ?_
      simp only [bind_ok, uncurry_apply_pair, Std.bind_assoc]
      refine Library.bind_congr_of_ok fun ⟨_, _⟩ _ => ?_
      simp only [bind_ok, uncurry_apply_pair, Bool.or_assoc]
    · simp only [due, ↓reduceIte, bind_ok, uncurry_apply_pair, Std.bind_assoc]
      refine Library.bind_congr_of_ok fun ⟨_, _⟩ _ => ?_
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
    obtain ⟨after, added, value⟩ := Loop.loopIndex_next at_ count inside
    obtain ⟨next, run, there⟩ := step at_ s inside here
    obtain ⟨rows, reports, advice, rest, final⟩ := ih after next (by omega) (by omega) (value ▸ there)
    refine ⟨rows, reports, advice, ?_, ?_⟩
    · rw [loop_step mem inside, run, bind_ok, added, bind_ok]
      exact rest
    · rw [timersAt_rest mem run] at final
      exact final

private theorem loop_ran {P : Tcp M B E R O → Prop} {now : U64} {count : Usize}
    (step : ∀ (at_ : Usize) current next, at_.val < count.val → timersAt mem current at_ now = ok next →
      P current → P next) :
    ∀ (left : Nat) (at_ : Usize) (s : Tcp M B E R O) {rows : R} {reports advice : Bool}, count.val - at_.val = left →
      P s → Tcp.run_timers_loop mem s.rows s.reports_owed s.advice_owed now count at_ = ok (rows, reports, advice) →
      P { s with rows := rows, reports_owed := reports, advice_owed := advice } := by
  intro left
  induction left with
  | zero =>
    intro at_ s rows reports advice done here run
    have over : ¬ at_ < count := by scalar_tac
    rw [Tcp.run_timers_loop.eq_1, ite_eq_right over] at run
    cases Library.ok_inj run
    exact here
  | succ left ih =>
    intro at_ s rows reports advice todo here run
    have inside : at_ < count := by scalar_tac
    obtain ⟨after, added, value⟩ := Loop.loopIndex_next at_ count inside
    rw [loop_step mem inside] at run
    obtain ⟨next, place, run⟩ := Library.bind_ok_inv run
    rw [added, bind_ok] at run
    have final := ih after next (by omega) (step at_ s next inside place here) run
    rw [timersAt_rest mem place] at final
    exact final

/-- A call that returned told TCP to go on, put off its first segments, told it to go on, stepped the clock and went
over the places: what holds then, and is kept by each place, holds after it. -/
theorem run_timers_ran {s after : Tcp M B E R O} {asked : U64} (run : Tcp.run_timers mem s asked = ok after) :
    ∃ fresh drained ready now clocked count,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok fresh ∧
      Tcp.put_off_firsts mem fresh asked = ok drained ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem drained = ok ready ∧
      Tcp.step_clock mem ready asked = ok (now, clocked) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok count ∧
      ∀ P : Tcp M B E R O → Prop, P clocked → (∀ (at_ : Usize) current next, at_.val < count.val →
        timersAt mem current at_ now = ok next → P current → P next) → P after := by
  unfold Tcp.run_timers at run
  obtain ⟨fresh, free, run⟩ := Library.bind_ok_inv run
  obtain ⟨drained, putOff, run⟩ := Library.bind_ok_inv run
  obtain ⟨ready, told, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨now, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, walk, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨fresh, drained, ready, now, clocked, count, free, putOff, told, clock, counted, fun _ start step =>
    loop_ran mem step _ 0#usize clocked rfl start walk⟩

/-- What holds once the clock is stepped, and is kept from each place to the next, holds after the pass, and the call
returns. -/
theorem run_timers_walk (P : Nat → Tcp M B E R O → Prop) {s fresh drained ready clocked : Tcp M B E R O}
    {asked now : U64} {count : Usize}
    (free : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok fresh)
    (putOff : Tcp.put_off_firsts mem fresh asked = ok drained)
    (told : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem drained = ok ready)
    (clock : Tcp.step_clock mem ready asked = ok (now, clocked))
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok count)
    (start : P 0 clocked)
    (step : ∀ (at_ : Usize) current, at_.val < count.val → P at_.val current →
      ∃ next, timersAt mem current at_ now = ok next ∧ P (at_.val + 1) next) :
    ∃ after, Tcp.run_timers mem s asked = ok after ∧ P count.val after := by
  obtain ⟨rows, reports, advice, walk, final⟩ :=
    loop_walk mem P step count.val 0#usize clocked (by simp) (by simp) start
  refine ⟨_, ?_, final⟩
  unfold Tcp.run_timers
  rw [free, bind_ok, putOff, bind_ok, told, bind_ok, clock, bind_ok]
  simp only [uncurry_apply_pair]
  rw [counted, bind_ok, walk, bind_ok]
  rfl

end TcpEffect
