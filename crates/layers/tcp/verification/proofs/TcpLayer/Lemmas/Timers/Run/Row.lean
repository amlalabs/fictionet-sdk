import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Quiet.TickQuietTimers
import TcpLayer.Lemmas.Timers.Run.HalfOpen
import TcpLayer.Top.Join.WaitersHeld

/-! # One place of `Tcp::run_timers`

The pass ticks the row there if it is due, and ends a half-open connection whose user timeout is over. The invariant
and the log are kept, and neither TIME-WAIT nor the user timeout of the row is over after it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusPrepare

set_option autoImplicit false

namespace TcpLayerTimersRun

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- The deadlines of TIME-WAIT and of the user timeout are after `now`. -/
def Ahead (now : U64) (row : conn.Conn Bf Rn) : Prop :=
  (row.state = .TimeWait → now.val < row.timers.time_wait.val) ∧ now.val < row.user_timeout_at.val

/-- Neither TIME-WAIT nor the user timeout of the row is over at `now`, nor that of a half-open connection, which has
a deadline of its own only after its last resend. -/
def NotOver (now : U64) (row : conn.Conn Bf Rn) : Prop :=
  Ahead now row ∧ TcpEffect.halfOpenOver row now = false

/-- What is put off was put off at the time of the clock. -/
def DeferredNow (s : Tcp M Bf Rn Rw Ow) : Prop := s.deferred_mask ≠ 0#u8 → s.deferred_at = s.clock

/-- In a tick frame, only the selected slot can lose a wait marker. -/
private theorem clears_of_frame {at_ : Usize} {next : Tcp M Bf Rn Rw Ow}
    {es : List (CallsEv Msg)} (frame : TcpLayerTopTimersTickRelOut.TickFrame mem s next at_)
    (selected : ∀ old row, SlotSome mem s at_ old → SlotSome mem next at_ row →
      slotRecordId at_ row = slotRecordId at_ old → row.state ≠ .Closed →
      row.incarnation.wait_v6 ≠ old.incarnation.wait_v6 → ReturnedToListen (slotRecordId at_ row) es) :
    ClearsWaits mem s next es := by
  intro i old row prior there same live changed
  by_cases atSlot : i = at_
  · subst i
    exact selected old row prior there same live changed
  · obtain rfl := SlotSome.unique prior ((frame.slotSome_iff_of_ne atSlot).mp there)
    exact (changed rfl).elim

/-- What the pass does at one place: the rest of the host stays, and the deadlines of the row there are ahead. -/
structure Ran (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (at_ : Usize)
    (next : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)) : Prop where
  kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (l ++ es) h
  atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val es
  onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
    s.clock.val s.clock.val
  frame : TcpLayerTopTimersTickRelOut.TickFrame mem s next at_
  ahead : ∀ row, SlotSome mem next at_ row → Ahead s.clock row
  clears : ClearsWaits mem s next es

private theorem ahead_of_idle (H : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {now : U64}
    (timeWait : now.val < row.timers.time_wait.val) (idle : now.val < row.timers.idle.val) :
    Ahead now row := by
  obtain ⟨_, -, -, notBefore, -⟩ := H.witness
  have least := (notBefore.idle_deadlines_exact i row slot).1
  exact ⟨fun _ => timeWait, by omega⟩

/-- A row that is not ticked has its deadlines ahead. -/
private theorem ahead_of_not_ticked (H : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (deferred : DeferredNow s) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (stays : ¬ (row.incarnation.timers.wake ≤ s.clock ∧ TcpEffect.TickRuns row s.clock)) :
    Ahead s.clock row := by
  obtain ⟨_, -, rows, notBefore, -⟩ := H.witness
  have far := H.clock_inv.clock_lt_far
  by_cases due : row.incarnation.timers.wake ≤ s.clock
  · obtain ⟨putOff, timeout⟩ := not_or.mp fun runs => stays ⟨due, runs⟩
    refine ⟨fun state => ?_, ?_⟩
    · have open_ : row.state ≠ .Closed := by rw [state]; exact nofun
      have mask : s.deferred_mask ≠ 0#u8 := fun zero =>
        H.host_queue.deferred_rows_sync ⟨i, row, slot, open_, putOff⟩ (by rw [zero]; simp)
      have live := (H.host_queue.deferred_timers i row slot open_ putOff).closing state
      rw [deferred mask] at live
      rcases live with before | ⟨never, -⟩
      · exact before
      · rw [never]; exact far
    · change s.clock.val < row.incarnation.user_timeout_at.val
      omega
  · have wake := notBefore.timers_wake_eq i row slot
    have later : s.clock.val < row.timers.wake.val := by
      change s.clock.val < row.incarnation.timers.wake.val
      scalar_tac
    exact ahead_of_idle H slot (by omega) (by omega)

/-- A place that reads as before, with the deadlines of its row ahead. -/
private theorem ran_of_same (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {at_ : Usize}
    {next : Tcp M Bf Rn Rw Ow} (same : TcpLayerTopDataGeneralDefs.TcpObsEq mem next s)
    (clean : ∀ row, SlotSome mem s at_ row → Ahead s.clock row) :
    Ran mem laws config key cookieKey deviceMtu s l h at_ next [] := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  obtain ⟨rel, rows', notBefore', due'⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus same H.toRel reads rows notBefore due
  obtain ⟨shape, count, places⟩ := same
  refine ⟨?_, fun _ here => (nomatch here), fun can => by rw [List.append_nil]; exact can, ?_, (fun row found => ?_), ?_⟩
  · rw [List.append_nil]
    exact ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, reads, rows', notBefore', due'⟩,
      rel.only_logged, rel.opened⟩
  · have field {α : Type} (f : Tcp M Bf Rn Rw Ow → α) : f { next with rows := s.rows } = f s :=
      congrArg f shape
    exact { clock := field (·.clock), key_eq := field (·.key), turn := field (·.turn), owed := field (·.owed),
            owed_start := field (·.owed_start), owed_len := field (·.owed_len),
            deferred_mask := field (·.deferred_mask), deferred_at := field (·.deferred_at),
            prepared := field (·.prepared), built := field (·.built), count, other := fun j _ => places j }
  · obtain ⟨n, counted, inside, there⟩ := found
    exact clean row ⟨n, count ▸ counted, inside, places at_ ▸ there⟩
  · exact .of_stable (.of_reads (fun _ _ => rfl) count fun i => .inl (places i))

/-- What one place does twice, it does at once. -/
private theorem Ran.trans {at_ : Usize} {mid next : Tcp M Bf Rn Rw Ow} {es more : List (CallsEv Msg)}
    (one : Ran mem laws config key cookieKey deviceMtu s l h at_ mid es)
    (two : Ran mem laws config key cookieKey deviceMtu mid (l ++ es) h at_ next more)
    (closed : ∀ row, SlotSome mem next at_ row → row.state = .Closed) :
    Ran mem laws config key cookieKey deviceMtu s l h at_ next (es ++ more) := by
  obtain ⟨kept, atNow, onTime, frame, ahead, _⟩ := two
  rw [one.frame.clock] at atNow onTime ahead
  have together : TcpLayerTopTimersTickRelOut.TickFrame mem s next at_ :=
    { clock := frame.clock.trans one.frame.clock, key_eq := frame.key_eq.trans one.frame.key_eq,
            turn := frame.turn.trans one.frame.turn, owed := frame.owed.trans one.frame.owed,
            owed_start := frame.owed_start.trans one.frame.owed_start,
            owed_len := frame.owed_len.trans one.frame.owed_len,
            deferred_mask := frame.deferred_mask.trans one.frame.deferred_mask,
            deferred_at := frame.deferred_at.trans one.frame.deferred_at,
            prepared := frame.prepared.trans one.frame.prepared, built := frame.built.trans one.frame.built,
            count := frame.count.trans one.frame.count,
            other := fun j other => (frame.other j other).trans (one.frame.other j other) }

  refine ⟨by rw [← List.append_assoc]; exact kept,
    fun e member => (List.mem_append.mp member).elim (one.atNow e) (atNow e), fun can => ?_, ?_, ahead, ?_⟩
  · rw [← List.append_assoc]
    exact onTime (one.onTime can)
  · exact together
  · exact clears_of_frame together fun _ row _ selected _ live _ => (live (closed row selected)).elim

/-- The tick of a row that is due. -/
private theorem tick_at (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (deferred : DeferredNow s)
    {at_ : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} (slot : SlotSome mem s at_ row)
    (readMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (receipt : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) :
    ∃ reported advised ticked es,
      (if row.incarnation.timers.wake ≤ s.clock then
        tick_if_not_deferred mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock
        else ok ((false, false), row)) = ok ((reported, advised), ticked) ∧
      Ran mem laws config key cookieKey deviceMtu s l h at_ { s with
        rows := back (some ticked)
        reports_owed := s.reports_owed || reported
        advice_owed := s.advice_owed || advised } es := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  by_cases ticks : row.incarnation.timers.wake ≤ s.clock ∧ TcpEffect.TickRuns row s.clock
  · obtain ⟨wake, runs⟩ := ticks
    have far := H.clock_inv.clock_lt_far
    have tickDue : TcpLayerTopTimersTickEarly.TickDue row s.clock := Or.inl ⟨wake, Nat.lt_of_le_of_lt wake far⟩
    obtain ⟨ticked, back', closed, after, tick, readMut', taken, -, rfl⟩ :=
      TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock
        (TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot) slot tickDue
    cases Library.ok_inj (readMut'.symm.trans readMut)
    obtain ⟨⟨_, _, _, _, frame, _, _⟩, es, returned, rel, atNow, -, cs', reads', rows', notBefore', due', -, onTime⟩ :=
      tick_row_due_records_plus H.toRel reads rows notBefore due slot taken tickDue
        (rows.2.records at_ row slot).orphan_deadline fun _ => receipt
    refine ⟨ticked.reports.pending, ticked.incarnation.retrans.negative_advice_owed, ticked, es, ?_, ?_⟩
    · rw [ite_eq_left wake, TcpEffect.tick_if_not_deferred_eq, ite_eq_left runs, tick, bind_ok]
    · rw [Bool.or_comm s.reports_owed, Bool.or_comm s.advice_owed]
      have installed := TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate
        (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := ticked) readMut') slot
      refine ⟨⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', rows', notBefore', due'⟩, rel.only_logged,
        rel.opened⟩, atNow, onTime, frame, (fun row' found => ?_), ?_⟩
      · have quiet := TcpLayerTopTimersQuiet.tick_quiet_timers _ _ _ _ (runsLaw laws) s.clock s.clock row ticked
          (TcpLayerTopTimersQuiet.quietRowWf_of_rel H.toRel slot) le_rfl runs tick
        obtain rfl := SlotSome.unique found installed
        obtain ⟨-, -, timeWait, idle, -⟩ := quiet.2.1 far
        exact ahead_of_idle rel found timeWait idle
      · refine clears_of_frame frame fun old current prior final same live changed => ?_
        obtain rfl := SlotSome.unique slot prior
        obtain rfl := SlotSome.unique installed final
        rcases TcpEffect.tick_marker tick with kept | over | listens
        · exact (changed kept).elim
        · exact (live over).elim
        · obtain ⟨tag, event, meaning⟩ := returned ticked final listens
          exact ⟨tag, same.symm ▸ event, meaning.symm ▸ .timeout _⟩
  · obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 s.rows at_ row back readMut row
    have ⟨_, _, _, read⟩ := slot
    refine ⟨false, false, row, [], ?_, ran_of_same H ⟨by simp only [Bool.or_false], sameCount, fun j => ?_⟩ ?_⟩
    · by_cases wake : row.incarnation.timers.wake ≤ s.clock
      · rw [ite_eq_left wake, TcpEffect.tick_if_not_deferred_eq, ite_eq_right fun runs => ticks ⟨wake, runs⟩]
      · rw [ite_eq_right wake]
    · dsimp only
      rw [readBack j]
      split
      · rename_i here; rw [here, read]
      · rfl
    · rintro row' ⟨_, _, _, there⟩
      rw [read] at there
      obtain rfl := Option.some.inj (Library.ok_inj there)
      exact ahead_of_not_ticked H.toRel deferred slot ticks

/-- The end of a half-open connection whose user timeout is over. -/
private theorem end_at (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {at_ : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s at_ row) (over : TcpEffect.halfOpenOver row s.clock = true)
    {rows : Rw} (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (written : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows j =
      if j = at_ then ok (some (timedOut row))
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    ∃ es, Ran mem laws config key cookieKey deviceMtu s l h at_ { s with rows, reports_owed := true } es := by
  have ⟨_, _, _, there⟩ := slot
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows at_
  cases Library.ok_inj (there.symm.trans read)
  obtain ⟨es, kept, atNow, onTime⟩ := half_open_ended H slot readMut over
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := timedOut row) readMut
  have frame := TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl
  have slotClosed := TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate update slot
  have ended : Ran mem laws config key cookieKey deviceMtu s l h at_ _ es :=
    ⟨kept, atNow, onTime, frame,
      (fun _ found => by
        obtain rfl := SlotSome.unique found slotClosed
        exact ⟨nofun, H.clock_inv.clock_lt_far⟩),
      clears_of_frame frame fun _ _ _ found _ live _ => by
        obtain rfl := SlotSome.unique found slotClosed
        exact (live rfl).elim⟩
  have advised : (row.incarnation.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases owed : s.advice_owed with
    | true => exact Bool.or_true _
    | false => rw [H.host_queue.advice_owed_sound owed at_ row slot]; rfl
  refine ⟨es ++ [], ended.trans (ran_of_same kept ⟨?_, sameCount.trans update.count.symm, fun j => ?_⟩ ended.ahead) ?_⟩
  · simp only [TcpLayerTickRowForTake.raiseFlags, TcpEffect.timedOutRow, TcpEffect.discardedRow, advised, Bool.true_or]
  · rw [written j]
    split
    · rename_i here; rw [here]; exact update.at_row.symm
    · rename_i other; exact (update.other j other).symm
  · rintro row' ⟨_, _, _, found⟩
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok (some row') at found
    rw [written at_, ite_eq_left rfl] at found
    obtain rfl := Option.some.inj (Library.ok_inj found)
    rfl

/-- One place. The row there is not over after it. -/
theorem timers_at (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (deferred : DeferredNow s)
    (at_ : Usize) (receipt : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) :
    ∃ next es, TcpEffect.timersAt mem s at_ s.clock = ok next ∧
      Ran mem laws config key cookieKey deviceMtu s l h at_ next es ∧
      ∀ row, SlotSome mem next at_ row → NotOver s.clock row := by
  obtain ⟨_, -, rows, -, -⟩ := H.witness
  obtain ⟨slot, back, read, readMut⟩ := laws.rows.1 s.rows at_
  unfold TcpEffect.timersAt
  rw [readMut, bind_ok]
  cases slot with
  | none =>
    have same := laws.rows.2.2.2 s.rows at_ back readMut
    have none_ {row} : ¬ SlotSome mem s at_ row := fun ⟨_, _, _, there⟩ => nomatch Library.ok_inj (read.symm.trans there)
    refine ⟨_, [], rfl, ran_of_same H ⟨rfl, ?_, ?_⟩ fun _ found => (none_ found).elim, ?_⟩
    · dsimp only; rw [same]
    · intro j; dsimp only; rw [same]
    · rw [same]; exact fun _ found => (none_ found).elim
  | some row =>
    have slot := TcpLayerTopJoin.slotSome_of_read laws (rows.1.count_ok.imp fun _ => And.left) read
    obtain ⟨reported, advised, ticked, es, tick, ran⟩ := tick_at H deferred slot readMut receipt
    simp only [uncurry_apply_pair, TcpEffect.rowTimers, tick, bind_ok, TcpEffect.end_half_open_eq]
    obtain ⟨sameCount, first⟩ := laws.rows.2.1 s.rows at_ row back readMut ticked
    by_cases over : TcpEffect.halfOpenOver ticked s.clock = true
    · obtain ⟨sameCount', second⟩ := laws.rows.2.1 s.rows at_ row back readMut (timedOut ticked)
      obtain ⟨n, counted, inside, _⟩ := slot
      obtain ⟨more, ended⟩ := end_at ran.kept (rows := back (some (timedOut ticked)))
        ⟨n, sameCount.trans counted, inside, (first at_).trans (ite_eq_left rfl)⟩ over
        (sameCount'.trans sameCount.symm) fun j => by
          rw [second j]
          split
          · rfl
          · rename_i other; exact ((first j).trans (ite_eq_right other)).symm
      let final : Tcp M Bf Rn Rw Ow := { s with
        rows := back (some (timedOut ticked))
        reports_owed := true }
      have finalClosed : ∀ row', SlotSome mem final at_ row' → row'.state = .Closed := by
        rintro _ ⟨_, _, _, there⟩
        obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans ((second at_).trans (ite_eq_left rfl))))
        rfl
      have finished := ran.trans ended finalClosed
      refine ⟨_, es ++ more, ?_, finished, fun row' found => ⟨finished.ahead row' found, ?_⟩⟩
      · simp only [over, ↓reduceIte, delete_timed_out_run, bind_ok, uncurry_apply_pair, Bool.or_true]
      · obtain ⟨_, _, _, there⟩ := found
        obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans ((second at_).trans (ite_eq_left rfl))))
        rfl
    · refine ⟨_, es, ?_, ran, fun row' found => ⟨ran.ahead row' found, ?_⟩⟩
      · simp only [over, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.or_false]
      · obtain ⟨_, _, _, there⟩ := found
        obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans ((first at_).trans (ite_eq_left rfl))))
        exact Bool.not_eq_true _ ▸ over

end TcpLayerTimersRun
