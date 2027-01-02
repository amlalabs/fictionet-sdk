import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Effect.Tcp.RunTimersWaiter
import TcpLayer.Lemmas.NoHangs.Fixed.RunTimers
import TcpLayer.Lemmas.NoHangs.Fixed.Silent
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.RowsInvPlus.WithTurn
import TcpLayer.Lemmas.Timers.Run.Row
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.AfterPrepare
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Join.ResolutionDeferred
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Top.Join.StrictForm
import TcpLayer.Top.NoHangs.UnsentWork
import TcpLayer.Top.Join.StrictMeets
import TcpLayer.Inv.OrphansShut

/-! # `Tcp::run_timers` keeps the host's relation

The call logs what TCP had to send and could not, and what the timers did, at the time of the call. After it no row is
over. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerNoHangs (Fixed deferred_fixed keeps_fixed nhWork prepare_kept put_off_workLt run_timers_kept unblocked_kept)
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
  obtain ⟨_, _, _, _, _, _, letGo, putOff, told, clock, _, walk⟩ := TcpEffect.run_timers_ran mem run
  have drained := TcpEffect.put_off_firsts_ran mem (P := RowsKept mem s) putOff
    (RowsRel.of_unblocked laws .refl .of_walk letGo) (fun _ held => held.of_same_rows rfl)
    (fun held offered put => (held.of_prepare (laws := laws) offered).of_deferred laws put)
    fun held offered => held.of_prepare (laws := laws) offered
  exact walk (RowsKept mem s) ((drained.trans (RowsRel.of_unblocked laws .refl .of_walk told)).of_step_clock clock)
    fun _ _ _ _ step held => held.of_timers_at (laws := laws) step

/-- **What TCP has to send is put off.** The call returns, and logs what `prepare` and `deferred` log. -/
private theorem put_off_firsts_plus {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ drained, Tcp.put_off_firsts mem s now = ok drained ∧ ∃ es,
      TcpTopInvPlus mem laws config key cookieKey deviceMtu drained (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ RowsKept mem s drained ∧
      ClearsWaits mem s drained es ∧ Fixed mem s drained ∧ (OpeningWaits mem s l → OpeningWaits mem drained (l ++ es)) := by
  intro r
  obtain ⟨_, _, rows, _⟩ := H.witness
  obtain ⟨_, counted, _⟩ := rows.1.count_ok
  refine TcpEffect.put_off_firsts_walk mem laws.rows (nhWork mem now) counted
    (fun place ⟨es, kept, atNow, onTime, rows, clears, fixed, waits⟩ =>
      ⟨es, H.with_turn kept rows.count place, atNow, onTime, rows.of_same_rows rfl, clears.after_rows rfl, { fixed with }, waits⟩)
        (fun _ _ => rfl) ?_
    ⟨[], by rwa [List.append_nil], List.forall_mem_nil _, by rw [OnTime, List.append_nil]; exact id, .refl s, .of_rows rfl, .refl s,
      by rw [List.append_nil]; exact id⟩
  rintro host ⟨es, kept, atNow, onTime, rows, clears, fixed, waits⟩
  have clock := clock_append_at atNow
  obtain ⟨offer, chosen, made, offered, planned, madeAt, retired, some_, none_⟩ :=
    TcpLayerTopAssemblyDischarges.phaseFourTimersPlus.prepare_step now kept
  have step := (RowsKept.refl host).of_prepare (laws := laws) offered
  obtain ⟨_, _, table, _⟩ := kept.witness
  obtain ⟨_, counted, _⟩ := table.1.count_ok
  have waits open_ := (waits open_).quiet (xs := []) kept ((List.append_nil h).symm ▸ planned) (List.forall_mem_nil _)
    (prepare_kept (scope := .silent) laws counted offered (Nat.zero_le _) (.refl _)).queue step.connections
  have rows := rows.trans step
  have clears := clears.append retired step
  have fixed := (keeps_fixed s).prepare ⟨_, _, kept⟩ fixed offered
  have madeAt := madeAt.at
  rw [clock] at madeAt
  have planned' := planned
  rw [List.append_assoc] at planned'
  have atNow := List.forall_mem_append.mpr ⟨atNow, madeAt⟩
  cases offer with
  | none =>
    have last := (none_ rfl).1
    rw [clock] at last
    exact .inl ⟨chosen, offered, _, planned', atNow,
      fun can => by rw [← List.append_assoc]; exact (last (onTime can)).mono (Nat.le_succ _), rows, clears, fixed,
      by rw [← List.append_assoc]; exact waits⟩
  | some header =>
    have first := (some_ header rfl).2.2.1
    rw [clock] at first
    obtain ⟨next, put, after, putAt, putOn, owed⟩ := deferred_after_prepare_plus now kept offered planned planned
    rw [clock_append_at (clock ▸ madeAt), clock] at putAt putOn
    have stable := RowsRel.of_prepared_deferred (laws := laws) kept.toRel offered put
    have step : RowsKept mem chosen next := stable.mono fun _ _ _ same => same.1
    refine .inr ⟨header, chosen, next, offered, put, ⟨_, ?_, List.forall_mem_append.mpr ⟨atNow, putAt⟩, fun can => ?_,
      rows.trans step, clears.append (.of_stable (stable.mono fun _ _ _ same => same.2)) step,
        deferred_fixed laws fixed put, fun open_ => ?_⟩,
      (put_off_workLt now kept offered planned put).nhWork_lt _⟩
    · rw [← List.append_assoc, ← List.append_assoc]; exact after
    · rw [← List.append_assoc, ← List.append_assoc]; exact putOn (first (onTime can))
    · rw [← List.append_assoc, ← List.append_assoc]
      exact (waits open_).owed_after (xs := []) planned ((List.append_nil h).symm ▸ after)
        (List.forall_mem_nil _) owed step.connections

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
  clears : ClearsWaits mem s current es

/-- The call returns, and keeps the invariant with what it logged. -/
theorem run_timers_plus {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ after es, Tcp.run_timers mem s now = ok after ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧ RowsKept mem s after ∧
      ClearsWaits mem s after es ∧ Fixed mem s after ∧ (OpeningWaits mem s l → OpeningWaits mem after (l ++ es)) ∧
        after.clock.val = r.clock l now ∧
      ∀ i row, SlotSome mem after i row → NotOver after.clock row := by
  intro r
  obtain ⟨fresh, letGo, freshKept⟩ := unblocked_step_plus H
  obtain ⟨drained, putOff, es₀, drainedKept, drainedAt, drainedOnTime, drainedRows, drainedClears, drainedFixed, drainedWaits⟩ :=
    put_off_firsts_plus now freshKept
  obtain ⟨ready, told, readyKept⟩ := unblocked_step_plus drainedKept
  have free := TcpEffect.Tcp.layer_unblocked_free told
  obtain ⟨_, reads, rows, notBefore, due⟩ := readyKept.witness
  obtain ⟨clockRun, sameRows, clockIs, time, stepKept, -, -, -, -, clockAt, clockOnTime⟩ :=
    step_clock_rel_with_reads_plus now readyKept.toRel reads rows notBefore due
  obtain ⟨n, counted, _⟩ := rows.1.count_ok
  set clocked := TcpLayerStepClock.stepped ready now
  set eff := TcpLayerStepClock.effNow ready now
  have countedC : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok n := by
    rw [sameRows]; exact counted
  have unblocked : RowsKept mem drained ready := RowsRel.of_unblocked laws .refl .of_walk told
  have freshRows : RowsKept mem s fresh := RowsRel.of_unblocked laws .refl .of_walk letGo
  have stable {before after : Tcp M Bf Rn Rw Ow} (run : (tcpTakes mem).LayerInst.unblocked before = ok after) :=
    RowsRel.of_unblocked laws (R := fun old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
      (fun _ => rfl) (fun _ _ => wait_marker_of_walkRow) run
  have clockedDeferred : DeferredNow clocked := fun mask =>
    absurd (by change (TcpLayerStepClock.stepped ready now).deferred_mask = _; rwa [TcpLayerStepClock.stepped_eq]) mask
  rw [← time] at clockAt clockOnTime
  rw [clock_append_at drainedAt] at time
  rw [← time] at drainedAt drainedOnTime ⊢
  obtain ⟨after, run, es, passed⟩ := TcpEffect.run_timers_walk mem
    (fun at_ current =>
      ∃ es, Passed mem laws config key cookieKey deviceMtu drained (l ++ es₀) h eff.val n.val at_ current es)
    letGo putOff told clockRun countedC
    ⟨_, stepKept, clockAt, clockOnTime, unblocked.of_step_clock clockRun, congrArg _ clockIs, clockedDeferred, ⟨n, countedC, rfl⟩,
      (fun _ _ none_ => absurd none_ (Nat.not_lt_zero _)), (ClearsWaits.of_stable (stable told)).after_rows sameRows⟩ (by
    rintro at_ current - ⟨es, passed⟩
    obtain ⟨m, countedM, sameM⟩ := passed.counted
    have now_ : current.clock = eff := UScalar.eq_of_val_eq passed.clock
    obtain ⟨next, more, run, ran, notOver⟩ := timers_at passed.kept passed.deferred at_
      TcpLayerTopAssemblyDischarges.tickDeferredReceiptPlus
    have clock' : next.clock = current.clock := ran.frame.clock
    have moreAt := ran.atNow
    have moreOnTime := ran.onTime
    rw [passed.clock] at moreAt moreOnTime
    have rowStep := (RowsKept.refl current).of_timers_at (laws := laws) run
    refine ⟨next, now_ ▸ run, es ++ more, ?_, ?_, ?_, passed.rows.trans rowStep,
      clock' ▸ passed.clock, ?_, ⟨m, ran.frame.count.trans countedM, sameM⟩, ?_,
      passed.clears.append ran.clears rowStep⟩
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
  obtain ⟨_, _, _, letGo', putOff', told', kept⟩ := run_timers_kept laws run
  cases Library.ok_inj (letGo.symm.trans letGo')
  cases Library.ok_inj (putOff.symm.trans putOff')
  cases Library.ok_inj (told.symm.trans told')
  have queued {a b l} (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu a l h)
      (run : (tcpTakes mem).LayerInst.unblocked a = ok b) : TcpEffect.QueueStays mem a b := by
    obtain ⟨_, _, table, _⟩ := kept.witness
    exact (unblocked_kept (scope := .silent) laws (table.1.count_ok.imp fun _ => And.left) run).queue
  refine ⟨after, es₀ ++ es, run, List.append_assoc .. ▸ passed.kept,
    List.forall_mem_append.mpr ⟨drainedAt, passed.atNow⟩,
    fun can => by rw [← List.append_assoc]; exact passed.onTime (drainedOnTime can),
    freshRows.trans (drainedRows.trans passed.rows),
    (ClearsWaits.of_stable (stable letGo) (es := [])).append (drainedClears.append passed.clears passed.rows)
      (drainedRows.trans passed.rows), ?_, fun waits => ?_, passed.clock, ?_⟩
  · exact ((keeps_fixed s).unblocked ⟨_, _, drainedKept⟩
      (((keeps_fixed s).unblocked ⟨_, _, H⟩ (.refl s) letGo).trans drainedFixed) told).kept (kept .any)
  · rw [← List.append_assoc]
    exact (drainedWaits (waits.of_same_log H (queued H letGo) freshRows.connections)).quiet (xs := []) drainedKept
      ((List.append_nil h).symm ▸ passed.kept) (List.forall_mem_nil _)
        ((queued drainedKept told).trans (kept .silent).queue) passed.rows.connections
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
  obtain ⟨after, es, run, kept, atTime, onTime, rows, cleared, fixed, waits, clock, notOver⟩ := run_timers_plus now baseRel.1
  have time := settle_clock_host (config := config) (deviceMtu := deviceMtu) (key := key) (cookieKey := cookieKey)
    hk.allowed.2 now
  have named : NamesOk mem (SettledBefore log) after (project log ++ es) := by
    have opened := baseRel.2.1.opened.of_quiet (xs := []) baseRel.1.kept
      (by simpa only [List.append_nil] using kept.toRel) (by simp [tookAbove]) atTime
    exact baseRel.2.1.of_quiet (xs := []) (lasting_settledBefore log) baseRel.1.kept
      (by simpa only [List.append_nil] using kept.kept) kept.only_logged (by simp [tookAbove]) rows.holders opened
  have next : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) after
      (project log ++ es) (hBase ++ []) :=
    baseRel.of_silent (by simpa only [List.append_nil] using kept) (by simpa only [List.append_nil] using named)
      rfl rows (baseRel.leads.free.of_rows baseRel.pairsOnce rows.pairs) (waits baseRel.leads.waits)
      (baseRel.leads.known.kept (xs := []) baseRel.1 (by simpa only [List.append_nil] using kept)
        (TcpTop.NumbersKept.of_run_timers (scope := .still) laws baseRel.1.counted (Nat.zero_le _) run).settled nofun)
      cleared.toRetiresWaits
  rw [time]
  refine ⟨after, es.map TcpSettleEv.base, run, ?_, 
    settle_at_map_base (config' := config.after log) (settled := SettledBefore log) atTime,
    settle_onTime_of_base hk.allowed.2 (next.onTime (onTime_strict named.refused onTime)), rows, clock, notOver⟩
  simpa only [List.map_nil, List.append_nil] using step_base hk baseRel next

end TcpLayerTopJoin
