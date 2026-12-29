import TcpLayer.Effect.Tcp.RunTimersWaiter
import TcpLayer.Lemmas.NoHangs.Fixed.RunTimers
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.Timers.Run.Row
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Join.StrictMeets

/-! # `Tcp::run_timers` keeps the host's relation

The pass logs what the timers did, at the time of the call. After it no row is over. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusPrepare TcpLayerTimersRun

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow}

include laws in
/-- One place of the pass keeps the rows. -/
theorem RowsKept.of_timers_at {origin before after : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64}
    (held : RowsKept mem origin before) (run : TcpEffect.timersAt mem before at_ now = ok after) :
    RowsKept mem origin after := by
  unfold TcpEffect.timersAt at run
  obtain ⟨⟨slot, back⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    obtain rfl := Library.ok_inj run
    exact held.of_same_rows (laws.rows.2.2.2 _ _ _ read)
  | some row =>
    obtain ⟨⟨⟨_, _⟩, left⟩, step, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact held.of_row_write laws read rfl (.of_waiter (TcpEffect.row_timers_waiter step))

/-- The rows are held as they were, at any host: no name is given or taken, and no wait for an address starts. -/
theorem RowsKept.of_run_timers (laws : TcpStorageLaws mem) {after : Tcp M Bf Rn Rw Ow} {now : U64}
    (run : Tcp.run_timers mem s now = ok after) : RowsKept mem s after := by
  obtain ⟨_, _, _, _, clock, clear, _, walk⟩ := TcpEffect.run_timers_ran mem run
  exact walk (RowsKept mem s) (((RowsKept.refl s).of_step_clock clock).of_clear_if_needed (laws := laws) clear)
    fun _ _ _ _ step held => held.of_timers_at (laws := laws) step

/-- What holds of the host at the place `at_` of the pass. -/
private structure Passed (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now count : Nat) (at_ : Nat)
    (current : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)) : Prop where
  kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ es) h
  atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now es
  onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now now
  rows : RowsKept mem s current
  clock : current.clock.val = now
  deferred : DeferredNow current
  counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count current.rows = ok n ∧ n.val = count
  notOver : ∀ i row, i.val < at_ → SlotSome mem current i row → NotOver current.clock row

/-- The pass returns, and keeps the invariant with what it logged. -/
theorem run_timers_plus {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ after es, Tcp.run_timers mem s now = ok after ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ RowsKept mem s after ∧
      after.clock.val = r.clock l now ∧ ∀ i row, SlotSome mem after i row → NotOver after.clock row := by
  intro r
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  obtain ⟨clockRun, sameRows, clockIs, time, stepKept, -, -, -, -, clockAt, clockOnTime⟩ :=
    step_clock_rel_with_reads_plus now H.toRel reads rows notBefore due
  obtain ⟨count, counted, _⟩ := rows.1.count_ok
  set clocked := TcpLayerStepClock.stepped s now
  set eff := TcpLayerStepClock.effNow s now
  have countedC : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok count := by
    rw [sameRows]; exact counted
  -- What was put off earlier is cleared.
  have cleared : ∃ ready, (if clocked.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem clocked eff
        else ok clocked) = ok ready ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu ready
        (l ++ if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []) h ∧
      ready.clock = eff ∧ DeferredNow ready := by
    by_cases some_ : clocked.deferred_mask = 0#u8
    · refine ⟨clocked, ?_, stepKept, clockIs, fun mask => absurd some_ mask⟩
      rw [some_]; rfl
    · rw [ite_eq_left (by simpa [bne_iff_ne] using some_), TcpEffect.Tcp.maybe_clear_deferred_eq]
      by_cases same : clocked.deferred_at = eff
      · refine ⟨clocked, ?_, stepKept, clockIs, fun _ => same.trans clockIs.symm⟩
        rw [same]; simp
      · rw [ite_eq_left (by simpa [bne_iff_ne] using same)]
        obtain ⟨ready, run, kept⟩ := clear_deferred_keeps_plus stepKept
        obtain ⟨_, run', -, -⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows clocked
          (fun _ => ⟨count, countedC⟩)
        obtain rfl := Library.ok_inj (run.symm.trans run')
        exact ⟨_, run, kept, clockIs, fun mask => absurd rfl mask⟩
  obtain ⟨ready, clear, readyKept, readyClock, readyDeferred⟩ := cleared
  have readyRows : RowsKept mem s ready :=
    ((RowsKept.refl s).of_step_clock clockRun).of_clear_if_needed (laws := laws) clear
  obtain ⟨_, -, rows', -⟩ := readyKept.witness
  obtain ⟨n, countedR, _⟩ := rows'.1.count_ok
  rw [← time] at clockAt clockOnTime
  rw [show r.clock l now = eff.val from time.symm]
  obtain ⟨after, run, es, passed⟩ := TcpEffect.run_timers_walk mem
    (fun at_ current => ∃ es, Passed mem laws config key cookieKey deviceMtu s l h eff.val n.val at_ current es)
    clockRun clear countedR
    ⟨_, readyKept, clockAt, clockOnTime, readyRows, congrArg _ readyClock, readyDeferred, ⟨n, countedR, rfl⟩,
      fun _ _ none_ => absurd none_ (Nat.not_lt_zero _)⟩ (by
    rintro at_ current - ⟨es, passed⟩
    obtain ⟨m, countedM, sameM⟩ := passed.counted
    have now_ : current.clock = eff := UScalar.eq_of_val_eq passed.clock
    obtain ⟨next, more, run, ran, notOver⟩ := timers_at passed.kept passed.deferred at_
      TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus
    have clock' : next.clock = current.clock := ran.frame.clock
    have moreAt := ran.atNow
    have moreOnTime := ran.onTime
    rw [passed.clock] at moreAt moreOnTime
    refine ⟨next, now_ ▸ run, es ++ more, ?_, ?_, ?_, passed.rows.of_timers_at (laws := laws) run,
      clock' ▸ passed.clock, ?_, ⟨m, ran.frame.count.trans countedM, sameM⟩, ?_⟩
    · rw [← List.append_assoc]; exact ran.kept
    · exact fun e member => (List.mem_append.mp member).elim (passed.atNow e) (moreAt e)
    · intro can
      rw [← List.append_assoc]
      exact moreOnTime (passed.onTime can)
    · intro mask
      rw [ran.frame.deferred_at, clock']
      exact passed.deferred (ran.frame.deferred_mask ▸ mask)
    · intro i row before found
      rw [clock']
      by_cases here : i = at_
      · subst here
        exact notOver row found
      · obtain ⟨k, countedK, inside, there⟩ := found
        have other : i.val ≠ at_.val := fun same => here (UScalar.eq_of_val_eq same)
        exact passed.notOver i row (by omega)
          ⟨k, ran.frame.count.symm.trans countedK, inside, (ran.frame.other i here).symm.trans there⟩)
  refine ⟨after, es, run, passed.kept, passed.atNow, passed.onTime, passed.rows, passed.clock, ?_⟩
  intro i row found
  obtain ⟨m, countedM, sameM⟩ := passed.counted
  have ⟨k, countedK, inside, _⟩ := found
  have same := Library.ok_inj (countedM.symm.trans countedK)
  exact passed.notOver i row (by rw [← sameM, same]; exact inside) found

/-- So does the relation with resolutions and settlements. No call crosses the boundary. -/
theorem run_timers_keeps_settle {log : List TcpSettleEv} {h : List LayerEvSettle} (now : U64)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ after es, Tcp.run_timers mem s now = ok after ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu after (log ++ es) h ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) ∧ RowsKept mem s after ∧
      after.clock.val = r.clock log now ∧ ∀ i row, SlotSome mem after i row → NotOver after.clock row := by
  intro r
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨after, es, run, kept, atTime, onTime, rows, clock, notOver⟩ := run_timers_plus now baseRel.1
  have time : r.clock log now =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (project log) now :=
    (settle_clock_eq hk.allowed.2 now).trans ((resolution_clock _ _).trans (strict_clock _ _))
  have named : NamesOk mem (SettledBefore log) after (project log ++ es) := by
    have opened := baseRel.2.1.opened.of_quiet (xs := []) baseRel.1.kept
      (by simpa only [List.append_nil] using kept.toRel) (by simp [tookAbove]) atTime
    exact baseRel.2.1.of_quiet (xs := []) (lasting_settledBefore log) baseRel.1.kept
      (by simpa only [List.append_nil] using kept.kept) kept.only_logged (by simp [tookAbove]) rows.holders opened
  obtain ⟨_, _, inv, _⟩ := baseRel.1.witness
  have counted := inv.1.count_ok.imp fun _ found => found.1
  have next : OpenResolutionRelOf mem laws config key cookieKey deviceMtu (SettledBefore log) after
      (project log ++ es) (hBase ++ []) :=
    baseRel.of_rowsKept ⟨by simpa only [List.append_nil] using kept, by simpa only [List.append_nil] using named⟩
      rfl rows (TcpLayerNoHangs.run_timers_kept laws counted run (.refl s)).table.runs
  rw [time]
  refine ⟨after, es.map TcpSettleEv.base, run, ?_, settle_at_map_base (settled := SettledBefore log) atTime,
    settle_onTime_of_base hk.allowed.2 (next.onTime (onTime_strict named.refused onTime)), rows, clock, notOver⟩
  simpa only [List.map_nil, List.append_nil] using step_base hk baseRel next

end TcpLayerTopJoin
