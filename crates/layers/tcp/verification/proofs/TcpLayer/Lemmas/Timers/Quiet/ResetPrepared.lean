import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Reset.Made

/-! # A host that owes the reset of a row, or is about to, holds a segment for the layer below

With an empty queue the first `prepare` after `unblocked` puts the reset of the row into it, or hands down a segment of
a row before it. The row owes the reset of an ABORT, or its keep-alive gives up at this very time. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersProgress

set_option autoImplicit false

namespace TcpLayerTopTimersProgressWrap

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {row : conn.Conn Bf Rn} {i : Usize} {now eff : U64}

/-- The queue is empty, the row `i` is `row`, and the time of the call is `eff`. -/
private structure Waits (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (i : Usize) (row : conn.Conn Bf Rn)
    (now eff : U64) (s : Tcp M Bf Rn Rw Ow) : Prop where
  empty : s.owed_len = 0#usize
  room : 0 < ((owedLaw laws).view s.owed).length
  read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)
  clock : TcpLayerStepClock.effNow s now = eff

private theorem offer_reset_some {at_ : U64} (waits : Waits mem laws i row now eff s) (reset : row.reset ≠ .None) :
    Tcp.offer_reset mem s i at_ ≠ ok (none, s') := by
  intro run
  obtain ⟨_, back, read, mutable⟩ := laws.rows.1 s.rows i
  cases Library.ok_inj (read.symm.trans waits.read)
  have fits : ¬ s.owed_len ≥ Slice.len ((owedLaw laws).view s.owed) := by
    have := Slice.len_val ((owedLaw laws).view s.owed)
    have := waits.room
    rw [waits.empty]; scalar_tac
  simp only [TcpEffect.Tcp.offer_reset_eq, (owedLaw laws).as_ref, bind_ok, fits, ↓reduceIte,
    TcpLayerStepClock.step_clock_eq, uncurry_apply_pair, TcpLayerStepClock.stepped_eq, mutable] at run
  split at run
  · exact reset ‹_›
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1

/-- A closed row that owes a reset does not answer that it has nothing. -/
private theorem offer_some (waits : Waits mem laws i row now eff s) (closed : row.incarnation.state = .Closed)
    (still : row.incarnation.timers.wake = seq.FAR) (owes : row.owes = true) (reset : row.reset ≠ .None) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) ≠ ok (none, s') := by
  obtain ⟨_, back, read, mutable⟩ := laws.rows.1 s.rows i
  cases Library.ok_inj (read.symm.trans waits.read)
  have idle : TcpLayerTier1.offerWakeActive row = false := by simp [TcpLayerTier1.offerWakeActive, still, closed]
  have run : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) =
      Tcp.offer_reset mem { s with rows := back (some row) } i (TcpLayerStepClock.clockAt now) := by
    cases is : row.reset with
    | None => exact absurd is reset
    | Owed =>
      simp only [TcpEffect.Tcp.offer_eq, mutable, bind_ok, uncurry_apply_pair, idle, Bool.false_eq_true, ↓reduceIte, owes, is]
      rw [← owes, ← is]
  rw [run]
  exact offer_reset_some ⟨waits.empty, waits.room, ((laws.rows.2.1 s.rows i row back mutable row).2 i).trans
    (ite_eq_left rfl), waits.clock⟩ reset

/-- A row whose keep-alive gives up now does not either. -/
private theorem offer_gives_up (waits : Waits mem laws i row now eff s)
    (prem : TcpLayerTopCloseArriveClosingTick.TickPremises row) (ticks : TcpEffect.TickRuns row eff)
    (due : row.incarnation.timers.wake.val ≤ eff.val ∧ row.incarnation.timers.wake.val < seq.FAR.val)
    (up : TcpLayerTopTimersTickReset.GivesUp row eff) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) ≠ ok (none, s') := by
  obtain ⟨_, back, read, mutable⟩ := laws.rows.1 s.rows i
  cases Library.ok_inj (read.symm.trans waits.read)
  have time : (if TcpLayerStepClock.clockAt now < s.clock then (ok s.clock : Result U64)
      else ok (TcpLayerStepClock.clockAt now)) = ok eff := by
    have at_ := (TcpLayerStepClock.effNow_val s now).symm.trans (congrArg UScalar.val waits.clock)
    have is := TcpLayerStepClock.clockAt_val now
    split <;> refine congrArg ok (UScalar.eq_of_val_eq ?_) <;> scalar_tac
  intro run
  simp only [TcpEffect.Tcp.offer_eq, mutable, bind_ok, uncurry_apply_pair,
    TcpLayerTier1.offerWakeActive_of_finite (row := row) due.2, ↓reduceIte, time,
    show row.incarnation.timers.wake ≤ eff from due.1] at run
  obtain ⟨_, back₁, read₁, mutable₁⟩ := laws.rows.1 (back (some row)) i
  cases Library.ok_inj (read₁.symm.trans (((laws.rows.2.1 s.rows i row back mutable row).2 i).trans (ite_eq_left rfl)))
  have run₀ := run
  simp only [TcpEffect.Tcp.offer_after_tick_eq, mutable₁, bind_ok, uncurry_apply_pair] at run₀
  obtain ⟨⟨⟨reported, advised⟩, row₁⟩, ticked, -⟩ := Library.bind_ok_inv run₀
  rw [offer_after_tick_tail mem _ i _ eff _ row₁ back₁ reported advised mutable₁ ticked] at run
  obtain ⟨-, ⟨-, reset⟩, owes⟩ | ⟨quiet, -⟩ := TcpLayerTopTimersTickReset.tick_reset prem
    (TcpLayerTopTimersBurstRows.tick_if_not_deferred_ticked _ _ _ _ eff row row₁ _ ticks ticked).1
  swap
  · exact quiet up
  have reset : row₁.reset ≠ .None := fun none_ => by rw [none_] at reset; cases reset
  obtain ⟨_, back₂, read₂, mutable₂⟩ := laws.rows.1 (back₁ (some row₁)) i
  cases Library.ok_inj (read₂.symm.trans
    (((laws.rows.2.1 _ i row back₁ mutable₁ row₁).2 i).trans (ite_eq_left rfl)))
  have tail : Tcp.offer_reset mem { afterTick (M := M) { s with rows := back (some row) } back₁ row₁ reported advised eff with
      rows := back₂ (some row₁) } i (TcpLayerStepClock.clockAt now) = ok (none, s') := by
    cases is : row₁.reset with
    | None => exact absurd is reset
    | Owed =>
      simp only [show (afterTick (M := M) { s with rows := back (some row) } back₁ row₁ reported advised eff).rows =
        back₁ (some row₁) from rfl, mutable₂, bind_ok, uncurry_apply_pair, offerTail, owes, ↓reduceIte, is,
        Bool.false_eq_true] at run
      rwa [← owes, ← is] at run
  refine offer_reset_some (laws := laws) (now := now) (eff := eff) ?_ reset tail
  refine ⟨waits.empty, waits.room, ((laws.rows.2.1 _ i row₁ back₂ mutable₂ row₁).2 i).trans (ite_eq_left rfl),
    UScalar.eq_of_val_eq ?_⟩
  have at_ := (TcpLayerStepClock.effNow_val s now).symm.trans (congrArg UScalar.val waits.clock)
  rw [TcpLayerStepClock.effNow_val]
  change max _ eff.val = _
  omega

/-- The walk over the rows does not pass by a row that has something. -/
private theorem walk_none_waits
    (some_ : ∀ {s s' : Tcp M Bf Rn Rw Ow}, Waits mem laws i row now eff s →
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) ≠ ok (none, s'))
    {count start : Usize} (inside : start.val < count.val) (k : Nat) :
    ∀ {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}, at_.val < count.val → TcpEffect.Tcp.chooseLenRem count start at_ ≤ k →
      Waits mem laws i row now eff s →
      TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (none, s') →
      Waits mem laws i row now eff s' := by
  induction k with
  | zero =>
    intro _ _ _ below left
    have := TcpEffect.Tcp.chooseLenRem_pos inside below
    omega
  | succ k ih =>
    intro s s' at_ below left waits run
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ inside below] at run
    obtain ⟨⟨_ | _, mid⟩, offered, run⟩ := Library.bind_ok_inv run <;> simp only [uncurry_apply_pair] at run
    · have other : i ≠ at_ := fun same => some_ waits (same ▸ offered)
      obtain ⟨before, after, len, -, -, -, -, rows, -⟩ := offer_none_facts mem laws.rows s mid at_ now offered
      have kept : Waits mem laws i row now eff mid := ⟨len.trans waits.empty,
        by rw [TcpLayerTopTimersQuiet.offer_none_owed mem laws.rows s mid at_ now offered]; exact waits.room,
        (rows i other).trans waits.read, waits.clock ▸ UScalar.eq_of_val_eq (by
          rw [TcpLayerStepClock.effNow_val, TcpLayerStepClock.effNow_val]; omega)⟩
      obtain ⟨_, one, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
      obtain ⟨below', -, -, shrinks, -⟩ := TcpEffect.Tcp.chooseLenStep_next inside below
        (by simpa using TcpLayerArrive.add_ok _ _ _ one) next
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact ⟨kept.empty, kept.room, kept.read, kept.clock⟩
      · exact ih below' (by have := shrinks ‹_›; omega) kept run
    · cases (Library.ok_pair_inj run).1

/-- A host with an empty queue and nothing put off hands down a segment. -/
private theorem owes_prepare_of_waits (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (waits : Waits mem laws i row now eff s) (clear : s.deferred_mask = 0#u8)
    (some_ : ∀ {s s' : Tcp M Bf Rn Rw Ow}, Waits mem laws i row now eff s →
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) ≠ ok (none, s'))
    (restless : row.owes = true ∨ TcpEffect.TickRuns row eff ∧ row.incarnation.timers.wake.val ≤ eff.val ∧
      row.incarnation.timers.wake.val < seq.FAR.val)
    (total : ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) : OwesPrepare (tcpTakes mem) s now := by
  obtain ⟨_ | header, s', run⟩ := total
  swap
  · exact ⟨header, s', run⟩
  exfalso
  obtain ⟨_, _, rows, -, due⟩ := rel.witness
  obtain ⟨count, counted, -⟩ := rows.count_ok
  have inside : i.val < count.val := by
    by_contra outside
    cases Library.ok_inj ((laws.rows.2.2.1 s.rows count i counted (Nat.le_of_not_lt outside)).symm.trans waits.read)
  have chosen := prepare_none_inv mem laws.rows s s' now count counted rel.clock_inv.clock_lt_far run
  obtain ⟨-, counted', -⟩ := choose_len_facts mem laws.rows s s' now none count counted rel.clock_inv.clock_lt_far chosen
  have rows_ : count > 0#usize := by scalar_tac
  simp only [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok, waits.empty, clear, counted, rows_,
    show ((0#usize > 0#usize : Bool) || ((0#u8 : U8) != 0#u8)) = false from by decide, Bool.false_eq_true,
    ↓reduceIte] at chosen
  obtain ⟨start, first, walk⟩ := Library.bind_ok_inv chosen
  have below := TcpEffect.Tcp.chooseLenStart_lt rows_ first
  rw [choose_len_loop1_eq_loop0 mem s now count start start below below] at walk
  have after := walk_none_waits some_ below _ below (Nat.le_refl _) waits walk
  obtain ⟨quiet, cold⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet_of_tick mem now rel run i row
    ⟨count, counted', inside, after.read⟩
  rcases restless with owes | ⟨ticks, reached, finite⟩
  · obtain quiet | ⟨-, -, more, -⟩ := quiet
    · exact Bool.noConfusion (owes.symm.trans quiet)
    · rw [after.empty] at more; exact Nat.lt_irrefl _ more
  · have at_ := (TcpLayerStepClock.effNow_val s now).symm.trans (congrArg UScalar.val waits.clock)
    have early := rel.clock_inv.clock_lt_far
    have call : callTime now < seq.FAR.val := TcpLayerStepClock.callTime_lt_far now
    have := (cold fun _ => waits.clock.symm ▸ ticks).1 (by omega)
    omega

/-- What `unblocked` leaves: nothing is put off, and the rows are as they were but for their marks. -/
private theorem unblocked_rows (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    ∃ s₁, (tcpTakes mem).LayerInst.unblocked s = ok s₁ ∧ TcpTopRel mem laws config key cookieKey deviceMtu s₁ l h ∧
      s₁.deferred_mask = 0#u8 ∧ s₁.owed_len = s.owed_len ∧ s₁.clock = s.clock ∧
      ∀ i row, SlotSome mem s i row → ∃ marked, SlotSome mem s₁ i (TcpLayerTopTimersDeferred.walkRow marked row) := by
  obtain ⟨s₁, unblocked, rel₁⟩ := TcpLayerTopTimersDeferred.unblocked_step rel
  refine ⟨s₁, unblocked, rel₁, ?_⟩
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at unblocked
  split at unblocked
  · obtain ⟨_, _, rows, -⟩ := rel.witness
    obtain ⟨count, counted, -⟩ := rows.count_ok
    obtain ⟨_, cleared, -, slots⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s fun _ => ⟨count, counted⟩
    obtain rfl := Library.ok_inj (cleared.symm.trans unblocked)
    exact ⟨rfl, rfl, rfl, fun i row slot => ⟨_, (slots i _).mpr ⟨row, slot, rfl⟩⟩⟩
  · obtain rfl := Library.ok_inj unblocked
    exact ⟨Classical.not_not.mp fun set_ => ‹¬ _› (bne_iff_ne.mpr set_), rfl, rfl, fun _ _ slot => ⟨false, slot⟩⟩

private theorem walkRow_shape {row : conn.Conn Bf Rn} (state : row.state ≠ .SynReceived) (marked : Bool) :
    ∃ mask owes, TcpLayerTopTimersDeferred.walkRow marked row = { row with incarnation.cold_mask := mask, owes := owes } := by
  have calm : TcpEffect.rearms row = false := by
    simp [TcpEffect.rearms, TcpEffect.halfOpenPassive, TcpEffect.inSynReceived]
  unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow TcpEffect.putOff TcpEffect.putOffParts
  simp only [calm, Bool.false_eq_true, ↓reduceIte]
  split
  · split <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- **A host that owes the reset of a row holds back a segment for the layer below**, whether its queue has segments or
not. -/
private theorem held_back_of_reset (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (slot : SlotSome mem s i row)
    (reset : row.reset ≠ .None)
    (total : ∀ s₁, (tcpTakes mem).LayerInst.unblocked s = ok s₁ → ∃ o s', (tcpTakes mem).LayerInst.prepare s₁ now = ok (o, s')) :
    HeldBack (tcpTakes mem) s now := by
  by_cases empty : s.owed_len = 0#usize
  swap
  · exact held_back_of_owed_pos mem now rel (Nat.pos_of_ne_zero fun zero => empty (UScalar.eq_of_val_eq zero)) total
  obtain ⟨s₁, unblocked, rel₁, clear, len, -, slots⟩ := unblocked_rows rel
  obtain ⟨marked, slot₁⟩ := slots i row slot
  obtain ⟨_, _, rows₀, -⟩ := rel.witness
  obtain ⟨_, _, shape⟩ := walkRow_shape (row := row)
    (fun state => reset ((rows₀.rows i row slot).live_no_reset (by rw [state]; nofun))) marked
  have reset : (TcpLayerTopTimersDeferred.walkRow marked row).reset ≠ .None := by rw [shape]; exact reset
  obtain ⟨_, _, rows, -, due⟩ := rel₁.witness
  have owes := due.pending_reset_tracked i _ slot₁ reset
  have closed : (TcpLayerTopTimersDeferred.walkRow marked row).incarnation.state = .Closed := by
    by_contra live
    exact reset ((rows.rows i _ slot₁).live_no_reset live)
  exact ⟨s₁, unblocked, owes_prepare_of_waits rel₁ (eff := _) ⟨len.trans empty, rel₁.clock_inv.owed_cap_pos,
    slot₁.choose_spec.2.2, rfl⟩ clear
    (fun waits => offer_some waits closed ((rows.slot_wf i _ slot₁).closed closed).2.1 owes reset) (.inl owes)
    (total s₁ unblocked)⟩

/-- **So does a host whose row gives up its keep-alive now.** -/
private theorem held_back_of_gives_up (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (slot : SlotSome mem s i row)
    (up : TcpLayerTopTimersTickReset.GivesUp row (TcpLayerStepClock.effNow s now))
    (total : ∀ s₁, (tcpTakes mem).LayerInst.unblocked s = ok s₁ → ∃ o s', (tcpTakes mem).LayerInst.prepare s₁ now = ok (o, s')) :
    HeldBack (tcpTakes mem) s now := by
  have early : (TcpLayerStepClock.effNow s now).val < seq.FAR.val := by
    have := rel.clock_inv.clock_lt_far
    have := TcpLayerStepClock.callTime_lt_far now
    rw [TcpLayerStepClock.effNow_val]
    omega
  have due := (TcpEffect.tickWakeDue_iff.mp up.wake).resolve_right fun far => by
    rw [far.1] at early; exact Nat.lt_irrefl _ early
  have prem {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
      (slot : SlotSome mem s i row) (due : row.incarnation.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val ∧
        row.incarnation.timers.wake.val < seq.FAR.val) : TcpLayerTopCloseArriveClosingTick.TickPremises row := by
    obtain ⟨_, _, rows, notBefore, deadlines⟩ := rel.witness
    have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore deadlines slot
    exact TcpLayerTopTimersTickCloseRow.tick_premises inv
      (TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due (now := TcpLayerStepClock.effNow s now) inv (.inl due))
  by_cases empty : s.owed_len = 0#usize
  swap
  · exact held_back_of_owed_pos mem now rel (Nat.pos_of_ne_zero fun zero => empty (UScalar.eq_of_val_eq zero)) total
  obtain ⟨s₁, unblocked, rel₁, clear, len, clock, slots⟩ := unblocked_rows rel
  obtain ⟨marked, slot₁⟩ := slots i row slot
  have eligible := (TcpLayerTopTimersTickRow.keepAliveAbortRow_info row _ up.silent (prem rel slot due).2.2.2.2.2.2.2.2.2).2.2.1
  obtain ⟨_, _, shape⟩ := walkRow_shape (row := row)
    (fun state => by rcases eligible with is | is | is <;> cases state.symm.trans is) marked
  have time : TcpLayerStepClock.effNow s₁ now = TcpLayerStepClock.effNow s now := by
    unfold TcpLayerStepClock.effNow; rw [clock]
  have due₁ : (TcpLayerTopTimersDeferred.walkRow marked row).incarnation.timers.wake.val ≤
      (TcpLayerStepClock.effNow s₁ now).val ∧
      (TcpLayerTopTimersDeferred.walkRow marked row).incarnation.timers.wake.val < seq.FAR.val := by
    rw [shape, time]; exact due
  have ticks : TcpEffect.TickRuns (TcpLayerTopTimersDeferred.walkRow marked row) (TcpLayerStepClock.effNow s₁ now) := by
    refine .inl (Classical.byContradiction fun marked_ => rel₁.host_queue.deferred_rows_sync ⟨i, _, slot₁, ?_, marked_⟩ ?_)
    · rw [shape]
      exact fun closed => by rcases eligible with is | is | is <;> cases closed.symm.trans is
    · rw [clear]; exact UScalar.eq_of_val_eq (Nat.zero_and _)
  have up₁ : TcpLayerTopTimersTickReset.GivesUp (TcpLayerTopTimersDeferred.walkRow marked row)
      (TcpLayerStepClock.effNow s₁ now) := by
    rw [shape, time]; exact ⟨up.wake, up.time_wait, up.orphan, up.silent⟩
  exact ⟨s₁, unblocked, owes_prepare_of_waits rel₁ ⟨len.trans empty, rel₁.clock_inv.owed_cap_pos,
    slot₁.choose_spec.2.2, rfl⟩ clear (fun waits => offer_gives_up waits (prem rel₁ slot₁ due₁) ticks due₁ up₁)
    (.inr ⟨ticks, due₁⟩) (total s₁ unblocked)⟩

/-- A row owes a reset, or its keep-alive gives up at `now`. -/
def OwesReset (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ (row.reset ≠ .None ∨ TcpLayerTopTimersTickReset.GivesUp row now)

theorem held_back_of_owes (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (owes : 0 < s.owed_len.val ∨ OwesReset mem s (TcpLayerStepClock.effNow s now))
    (total : ∀ s₁, (tcpTakes mem).LayerInst.unblocked s = ok s₁ → ∃ o s', (tcpTakes mem).LayerInst.prepare s₁ now = ok (o, s')) :
    HeldBack (tcpTakes mem) s now := by
  rcases owes with queued | ⟨_, _, slot, reset | up⟩
  · exact held_back_of_owed_pos mem now rel queued total
  · exact held_back_of_reset rel slot reset total
  · exact held_back_of_gives_up rel slot up total

end TcpLayerTopTimersProgressWrap
