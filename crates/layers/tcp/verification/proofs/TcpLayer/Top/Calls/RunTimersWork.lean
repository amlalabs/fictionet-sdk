import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareWork
import TcpLayer.Lemmas.NoHangs.Deferred.TimedOutWork

/-! # `Tcp::run_timers` leaves TCP no more to do

A row's due timer counts as work until it runs, so what the timer makes the row owe is no more than what
was there before (`WorkLe`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerNoHangs TcpLayerTopInv TcpLayerTopTimersBurstHost
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow}

/-- The table has `count` places, and every row in it is well-formed at the clock. -/
private def RowsWf (laws : TcpStorageLaws mem) (count : Usize) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
    ∀ i row, i.val < count.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      BurstRowWf (runsLaw laws) s.clock row

/-- What the pass does to one row. -/
private theorem row_timers_work_le {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row left : conn.Conn B E} {now : U64} {flags : Bool × Bool}
    (far : now.val < seq.FAR.val) (wf : BurstRowWf lwE now row)
    (run : TcpEffect.rowTimers iR iM eR eM row now = ok (flags, left)) :
    BurstRowWf lwE now left ∧ RowWorkLe now row left := by
  unfold TcpEffect.rowTimers at run
  obtain ⟨⟨⟨_, _⟩, ticked⟩, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, finish, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have first : BurstRowWf lwE now ticked ∧ RowWorkLe now row ticked := by
    split at tick
    · rename_i due
      exact tick_row_work_le wf (TcpLayerTier1.offerWakeActive_iff.mpr (.inl (Nat.lt_of_le_of_lt due far))) tick
    · cases Library.ok_inj tick; exact ⟨wf, .refl now row⟩
  rw [TcpEffect.end_half_open_eq] at finish
  split at finish
  · obtain ⟨_, delete, finish⟩ := Library.bind_ok_inv finish
    cases Library.ok_inj finish
    obtain ⟨leftWf, less, unmarked⟩ := timed_out_work_le first.1 delete
    exact ⟨leftWf, TcpLayerTopTimersBurst.rowBurstLe_trans first.2.burst less.burst, less.mss.trans first.2.mss,
      less.repair.trans first.2.repair, .inl (unmarked ▸ Nat.zero_le _)⟩
  · cases Library.ok_inj finish; exact first

/-- One place of the pass. -/
private theorem timers_at_work_le {next : Tcp M Bf Rn Rw Ow} {count at_ : Usize} (far : s.clock.val < seq.FAR.val)
    (held : RowsWf laws count s) (inside : at_.val < count.val)
    (run : TcpEffect.timersAt mem s at_ s.clock = ok next) :
    WorkLe mem next s ∧ next.clock = s.clock ∧ RowsWf laws count next := by
  obtain ⟨counted, wf⟩ := held
  obtain ⟨slot, back, read, readMut⟩ := laws.rows.1 s.rows at_
  unfold TcpEffect.timersAt at run
  rw [readMut, bind_ok] at run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain rfl := Library.ok_inj run
    rw [laws.rows.2.2.2 _ _ _ readMut]
    exact ⟨.refl mem s, rfl, counted, wf⟩
  | some row =>
    obtain ⟨⟨⟨_, _⟩, left⟩, step, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    obtain ⟨leftWf, less⟩ := row_timers_work_le far (wf at_ row inside read) step
    obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back readMut left
    refine ⟨.of_row mem laws.rows counted inside readMut rfl rfl rfl rfl rfl rfl less, rfl, sameCount.trans counted,
      fun i other within found => ?_⟩
    rw [reads i] at found
    by_cases same : i = at_
    · subst same
      rw [ite_eq_left rfl] at found
      obtain rfl := Option.some.inj (Library.ok_inj found)
      exact leftWf
    · exact wf i other within (by rwa [ite_eq_right same] at found)

/-- **The timers leave TCP no more to do.** -/
theorem run_timers_work_le {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32} {l : List (CallsEv Msg)} {h : List LayerEv} {after : Tcp M Bf Rn Rw Ow} {now : U64}
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (run : Tcp.run_timers mem s now = ok after) :
    WorkLe mem after s := by
  obtain ⟨_, _, rows, _, _⟩ := kept.toRel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  obtain ⟨_, _, ready, _, clock, clear, countedReady, walk⟩ := TcpEffect.run_timers_ran mem run
  rw [TcpLayerStepClock.step_clock_eq] at clock
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj clock)
  obtain ⟨work, countedAt, wf, time⟩ := cleared_work_le mem laws s ready now count counted
    kept.clock_inv.deferred_clock (fun _ _ inside read =>
      TcpLayerTopTimersQuiet.quietRowWf_of_rel kept.toRel ⟨count, counted, inside, read⟩) clear
  obtain rfl := Library.ok_inj (countedReady.symm.trans countedAt)
  have far := TcpLayerStepClock.effNow_lt_far s now kept.clock_inv.clock_lt_far
  refine (walk (fun current => WorkLe mem current s ∧ current.clock = TcpLayerStepClock.effNow s now ∧
    RowsWf laws _ current) ⟨work, time, countedAt, fun i row inside read => (wf i row inside read).burst⟩ ?_).1
  rintro at_ current next inside step ⟨work, time, held⟩
  rw [← time] at step far
  obtain ⟨less, same, held⟩ := timers_at_work_le far held inside step
  exact ⟨less.trans mem work, same.trans time, held⟩

end TcpTop
