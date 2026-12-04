import TcpLayer.Lemmas.Timers.Wake.Step
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Tick.Host
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Now
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Close.Arrive.Common
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Frame.Resend
/-! # Phase 4: `rank` and Clauses 1–4 of `Phase4Timers.progress_step`

Defines `rank s := seq.FAR.val - s.clock.val` and proves:
* `offer_reset_facts`, `offer_none_facts`, `offer_some_facts`,
  `choose_rows_cold_loop_facts`, `choose_len_loop0_facts`,
  `choose_len_loop1_facts`, `choose_len_facts`, `prepare_none_inv`,
  `prepare_clock_le`: pure structural, clock-monotonicity, and cyclic-visit
  specifications of `Tcp.offer`, `Tcp.choose_len`, and `Layer.prepare`.
* `progress_clause1`, `progress_clause2`, `progress_clause3`: Clauses 1–3 of
  `Phase4Timers.progress_step` (`pull = Taken`, `pull = Nothing`,
  `prepare = none`).
* `progress_clause4_advance`: Clause 4 of `Phase4Timers.progress_step`
  (`r.clock l now < w.val` and `o''.isSome = true ∨ rank s3 < rank s'` at
  `prepare s' w`), parameterized only by the post-`none` quietness fact
  shared with `prepare_step`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (Hot planOf MinIn far_val earliest_loop_spec)
open TcpLayerTopTimersChosen (earliest_spec)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersPlan (pull_ne_taken pull_clock_le)
open TcpLayerTopTimersWakeStep (isDefRow HotNonDefIn NonDefLeIn earliest_deferred_spec)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersTickSlot (ActiveAt SlotInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgress

/-- Progress rank for `MeetsRfc.progress`: distance from `s.clock` to `seq.FAR`. -/
def rank {M Bf Rn Rw Ow : Type} (s : Tcp M Bf Rn Rw Ow) : Nat :=
  seq.FAR.val - s.clock.val

/-- Cyclic forward distance from `at_` to `j` on `0..count`. -/
def cycDist (count at_ j : Nat) : Nat :=
  if at_ ≤ j then j - at_ else count - at_ + j

section WalkFacts

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem row_matches_clear_owes
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)}
    {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { row with owes := false } inc := by
  cases matched
  constructor <;> assumption

private theorem clear_deferred_fields
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hcd : Tcp.clear_deferred mem s = ok s1) :
    s1.clock = s.clock ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = 0#u8 ∧
    s1.deferred_at = seq.FAR ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n := by
  obtain ⟨t', ht', hc', _⟩ := clear_deferred_spec mem hRows s (fun _ => ⟨n, hcnt⟩)
  rw [ht'] at hcd
  obtain rfl := ok_inj hcd
  exact ⟨rfl, rfl, rfl, rfl, hc'.trans hcnt⟩

private theorem maybe_clear_deferred_fields
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (eff : U64) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hmcd : Tcp.maybe_clear_deferred mem s eff = ok s1) :
    s1.clock = s.clock ∧
    s1.owed_len = s.owed_len ∧
    (s1.deferred_mask ≠ 0#u8 → s1.deferred_at = eff ∧ s1.deferred_mask = s.deferred_mask) ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n := by
  unfold Tcp.maybe_clear_deferred at hmcd
  by_cases hne : (s.deferred_at != eff) = true
  · simp only [hne, ↓reduceIte] at hmcd
    obtain ⟨h1, h2, h3, _, h5⟩ := clear_deferred_fields mem hRows s s1 n hcnt hmcd
    exact ⟨h1, h2, fun h => absurd h3 h, h5⟩
  · have hne_f : (s.deferred_at != eff) = false := Bool.eq_false_iff.mpr hne
    simp only [hne_f, Bool.false_eq_true, ↓reduceIte] at hmcd
    obtain rfl := ok_inj hmcd
    have heq : s.deferred_at = eff := by
      have : ¬ (s.deferred_at ≠ eff) := fun h => hne (bne_iff_ne.mpr h)
      exact Classical.not_not.mp this
    exact ⟨rfl, rfl, fun _ => ⟨heq, rfl⟩, hcnt⟩

private theorem owe_with_rows_clock
    (s s1 : Tcp M Bf Rn Rw Ow) (ends : conn.Ends) (rep : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (h : Tcp.owe_with_ts mem s ends rep tos hop ts_p ts_v ts_e = ok s1) :
    s1.rows = s.rows ∧ s1.clock = s.clock := by
  unfold Tcp.owe_with_ts at h
  obtain ⟨⟨places, back⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl⟩
  · cases rep with
    | None =>
      obtain rfl := ok_inj h; exact ⟨rfl, rfl⟩
    | Reset _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h; exact ⟨rfl, rfl⟩
    | ResetAck _ =>
      simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h; exact ⟨rfl, rfl⟩

/-- Structural facts for `Tcp.offer_reset` at any time: its `step_clock` reads the time through
`clock_at`. -/
theorem offer_reset_facts_at
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max (callTime now) s.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ len, o = some len → s1.prepared = Prepared.Reset) ∧
    (o = none → s1.owed_len = s.owed_len ∧ s1.deferred_mask = s.deferred_mask ∧
      s1.deferred_at = s.deferred_at ∧ s1.turn = s.turn ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  unfold Tcp.offer_reset at h
  obtain ⟨places, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · rcases Prod.mk.inj (ok_inj h) with ⟨ho, hs⟩; subst ho; subst hs
    exact ⟨le_refl _, Nat.le_max_right _ _, rfl, (fun _ hc => by cases hc),
      fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · rw [TcpLayerStepClock.step_clock_eq, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    have hst_clk : (stepped s now).clock.val = max (callTime now) s.clock.val := by
      rw [stepped_clock, effNow_val]
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have hst_owed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hst_dm : (stepped s now).deferred_mask = s.deferred_mask := by unfold stepped; split <;> rfl
    have hst_da : (stepped s now).deferred_at = s.deferred_at := by unfold stepped; split <;> rfl
    have hst_turn : (stepped s now).turn = s.turn := by unfold stepped; split <;> rfl
    rw [hst_rows] at h
    obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
    rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o0 with
    | none =>
      have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
      rcases Prod.mk.inj (ok_inj h) with ⟨ho, hs⟩; subst ho; subst hs
      refine ⟨by change s.clock.val ≤ (stepped s now).clock.val; omega, le_of_eq hst_clk,
        by rw [hbn], (fun _ hc => by cases hc),
        fun _ => ⟨hst_owed, hst_dm, hst_da, hst_turn, fun j _ => by rw [hbn]⟩⟩
    | some row =>
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        rcases Prod.mk.inj (ok_inj h) with ⟨ho, hs⟩; subst ho; subst hs
        refine ⟨by change s.clock.val ≤ (stepped s now).clock.val; omega, le_of_eq hst_clk,
          hc1, (fun _ hc => by cases hc), fun _ => ⟨hst_owed, hst_dm, hst_da, hst_turn, fun j hj => ?_⟩⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _
        rw [hread1 j]; simp [hj]
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        simp only [hr] at h
        obtain ⟨⟨st', b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨b1, _, h⟩ := bind_ok_inv h
        obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
        obtain ⟨hc1, _⟩ := hRows.2.1 s.rows at_ row back0 hmut0
          { row with incarnation.state := st', owes := b1, reset := conn.Reset.None }
        obtain ⟨hrows2, hclk2⟩ := owe_with_rows_clock mem _ s2 ends (.Reset sq) tos hop ts_p ts_v ts_e hs2
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o1, _, h⟩ := bind_ok_inv h
        cases hts : o1.ts_present with
        | false =>
          simp only [hts, Bool.false_eq_true, ↓reduceIte] at h
          rcases Prod.mk.inj (ok_inj h) with ⟨ho, hs⟩; subst ho; subst hs
          refine ⟨by change s.clock.val ≤ s2.clock.val; rw [hclk2]; change s.clock.val ≤ (stepped s now).clock.val; omega,
            by change s2.clock.val ≤ _; rw [hclk2]; exact le_of_eq hst_clk,
            by rw [hrows2]; exact hc1,
            fun _ _ => rfl, (fun hc => by cases hc)⟩
        | true =>
          simp only [hts, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          rcases Prod.mk.inj (ok_inj h) with ⟨ho, hs⟩; subst ho; subst hs
          refine ⟨by change s.clock.val ≤ s2.clock.val; rw [hclk2]; change s.clock.val ≤ (stepped s now).clock.val; omega,
            by change s2.clock.val ≤ _; rw [hclk2]; exact le_of_eq hst_clk,
            by rw [hrows2]; exact hc1,
            fun _ _ => rfl, (fun hc => by cases hc)⟩

/-- Structural facts for `Tcp.offer_reset` at `clock_at now`, the time the row walks ask. -/
theorem offer_reset_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize)
    (h : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max (callTime now) s.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ len, o = some len → s1.prepared = Prepared.Reset) ∧
    (o = none → s1.owed_len = s.owed_len ∧ s1.deferred_mask = s.deferred_mask ∧
      s1.deferred_at = s.deferred_at ∧ s1.turn = s.turn ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  have facts := offer_reset_facts_at mem hRows s s1 at_ (TcpLayerStepClock.clockAt now) o h
  rwa [TcpLayerStepClock.callTime_clockAt] at facts

private def offerReplan (s : Tcp M Bf Rn Rw Ow) (eff : U64)
    (row : conn.Conn Bf Rn) (built : output.Built) (flags : U8) :
    Result (output.Built × conn.Conn Bf Rn × U8) :=
  if flags = PLAN_AGAIN then do
    let (nextFlags, next, nextBuilt) ←
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key built eff
    ok (nextBuilt, next, nextFlags)
  else ok (built, row, flags)

private theorem offer_replan_facts (s : Tcp M Bf Rn Rw Ow) (eff : U64)
    (initial row next : conn.Conn Bf Rn) (built nextBuilt : output.Built) (flags nextFlags : U8)
    (planned : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key s.built eff = ok (flags, row, built))
    (replanned : offerReplan mem s eff row built flags = ok (nextBuilt, next, nextFlags)) :
    next.timers.retransmit = initial.timers.retransmit ∧
      (nextFlags = 1#u8 → eff.val ≤ next.now.val) := by
  have facts := TcpLayerTopTimersEmitRow.plan_row_result mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst initial row s.key s.built built eff flags planned
  have ready (code : U8) (selected : conn.Conn Bf Rn)
      (result : code = 0#u8 ∨ (code = 1#u8 ∧ eff.val ≤ selected.now.val) ∨ code = PLAN_AGAIN)
      (sent : code = 1#u8) : eff.val ≤ selected.now.val := by
    subst code
    rcases result with empty | ⟨_, clock⟩ | retry
    · exact False.elim ((by decide : (1#u8 : U8) ≠ 0#u8) empty)
    · exact clock
    · exact False.elim ((by unfold PLAN_AGAIN; decide : (1#u8 : U8) ≠ PLAN_AGAIN) retry)
  unfold offerReplan at replanned
  split at replanned
  · obtain ⟨⟨code, selected, packet⟩, second, result⟩ := bind_ok_inv replanned
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj result)
    have secondFacts := TcpLayerTopTimersEmitRow.plan_row_result mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row next s.key built packet eff nextFlags second
    exact ⟨secondFacts.1.trans facts.1, ready nextFlags next secondFacts.2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj replanned)
    exact ⟨facts.1, ready flags row facts.2⟩

/-- The step `Tcp.offer` and `Tcp.offer_after_tick` take on the row `row` read at `at_`
through `row_mut` (with write-back `back`): plan a segment when the row owes one,
offer a reset when it owes one of those, and otherwise write the row back. This is
the source text of that step, so a hypothesis about either function's tail is a
hypothesis about `offerTail` by unfolding. -/
def offerTail (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) : Result (Option Usize × Tcp M Bf Rn Rw Ow) :=
  if row.owes
  then do
    let (r, b) ←
      match row.reset with
      | conn.Reset.None => ok (conn.Reset.None, true)
      | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
    if b
    then
      let (i, eff) ←
        if now > s.clock
        then ok (now, now)
        else ok (s.clock, s.clock)
      let (res, c, b1) ←
        plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with reset := r } s.key s.built eff
      let (built, selected, flags) ← offerReplan mem s eff c b1 res
      if flags != 1#u8
      then
        let t := back (some selected)
        ok (none, { s with rows := t, built := built, clock := i })
      else
        let i1 ← output.Built.length built
        let t := back (some selected)
        ok (some i1, { s with rows := t, prepared := .Row at_, built := built, clock := i })
    else
      let t := back (some { row with reset := r })
      Tcp.offer_reset mem { s with rows := t } at_ now
  else
    let t := back (some row)
    ok (none, { s with rows := t })

private theorem offer_effective_clock (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (if TcpLayerStepClock.clockAt now < s.clock then ok s.clock else ok (TcpLayerStepClock.clockAt now)) =
      ok (effNow s now) := by
  unfold effNow
  by_cases earlier : TcpLayerStepClock.clockAt now < s.clock
  · have notLater : ¬ TcpLayerStepClock.clockAt now > s.clock := by
      intro later
      have h1 : (TcpLayerStepClock.clockAt now).val < s.clock.val := earlier
      have h2 : s.clock.val < (TcpLayerStepClock.clockAt now).val := later
      omega
    simp only [earlier, notLater, ↓reduceIte]
  · by_cases later : TcpLayerStepClock.clockAt now > s.clock
    · simp only [earlier, later, ↓reduceIte]
    · have same : s.clock = TcpLayerStepClock.clockAt now := UScalar.eq_of_val_eq (by
        have h1 : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := earlier
        have h2 : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := later
        omega)
      rw [same]; simp

/-- The actual offer reaches its planner without ticking a future or absent timer. -/
theorem offer_of_not_due
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = offerTail mem s i (TcpLayerStepClock.clockAt now) row back := by
  unfold Tcp.offer
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
  rw [read, bind_ok]
  simp only [uncurry_apply_pair]
  by_cases active : TcpLayerTier1.offerWakeActive row = true
  · simp only [active, ↓reduceIte]
    have future : ¬ (row.timers.wake ≤ effNow s now) := Nat.not_le_of_lt (notDue active)
    simp only [offer_effective_clock, bind_ok, future, ↓reduceIte]
    rfl
  · simp only [active, ↓reduceIte]
    rfl

#print axioms offer_of_not_due

/-- An active wake at its deadline writes the row back before ticking. -/
theorem offer_of_active_wake
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (reached : row.timers.wake ≤ effNow s now) (active : TcpLayerTier1.offerWakeActive row = true) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) =
      Tcp.offer_after_tick mem { s with rows := back (some row) } i (TcpLayerStepClock.clockAt now) (effNow s now) := by
  unfold Tcp.offer
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
  rw [read, bind_ok]
  simp only [uncurry_apply_pair, active, ↓reduceIte,
    offer_effective_clock, bind_ok, reached]

/-- A finite due offer takes the tick path. -/
theorem offer_of_due
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) =
      Tcp.offer_after_tick mem { s with rows := back (some row) } i (TcpLayerStepClock.clockAt now) (effNow s now) :=
  offer_of_active_wake mem now read due.1 (TcpLayerTier1.offerWakeActive_of_finite due.2)

/-- A reached offer wake is finite or the exact TIME-WAIT deadline. -/
theorem offerWakeDue_cases {B E : Type} {row : conn.Conn B E} {now : U64}
    (reached : row.timers.wake.val ≤ now.val) (active : TcpLayerTier1.offerWakeActive row = true) :
    (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (row.state = .TimeWait ∧ now = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
  by_cases finite : row.timers.wake.val < seq.FAR.val
  · exact Or.inl ⟨reached, finite⟩
  · rcases TcpLayerTier1.offerWakeActive_iff.mp active with finite' | ⟨state, atFar⟩
    · exact (finite finite').elim
    · have bound := TcpLayerTopTimersTickRow.u64_val_le_far now
      exact Or.inr ⟨state, UScalar.eq_of_val_eq (by omega), atFar⟩

/-- With a present row, the tick path replaces the input clock by its actual effective clock. -/
theorem offer_after_tick_clock_update
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now eff : U64)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back)) :
    Tcp.offer_after_tick mem { s with clock := eff } i (TcpLayerStepClock.clockAt now) eff =
      Tcp.offer_after_tick mem s i (TcpLayerStepClock.clockAt now) eff := by
  unfold Tcp.offer_after_tick
  simp only [read, bind_ok, uncurry_apply_pair]

#print axioms offer_of_due
#print axioms offer_after_tick_clock_update

/-- The non-due offer reaches its planner before a finite persist-field
deadline, including when a user call previously advanced the row clock. -/
theorem offer_not_due_persist_not_reached
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} (now : U64)
    (clock : row.now.val ≤ s.clock.val)
    (wake : row.timers.wake.val ≤ row.timers.persist.val)
    (notDue : row.timers.wake < seq.FAR → effNow s now < row.timers.wake) :
    seq.reached row.timers.persist row.now = ok false := by
  have rowClock : row.now.val ≤ (effNow s now).val := by
    rw [effNow_val]
    exact clock.trans (Nat.le_max_right _ _)
  have notReached : ¬ (row.timers.persist.val ≤ row.now.val ∧
      row.timers.persist.val < seq.FAR.val) := by
    rintro ⟨due, finite⟩
    have future : (effNow s now).val < row.timers.wake.val := notDue (Nat.lt_of_le_of_lt wake finite)
    exact (Nat.not_lt_of_ge (wake.trans (due.trans rowClock))) future
  simp [TcpLayerTopTimersTickRow.seq_reached_eq, notReached]

#print axioms offer_not_due_persist_not_reached

private theorem offer_slot_update {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some old, back)) :
    TcpLayerTopTimersTickFrame.SlotUpdate mem s { s with rows := back (some row) } at_ row := by
  obtain ⟨sameCount, readback⟩ := laws.rows.2.1 s.rows at_ old back mutable row
  refine
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
      key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
      count := sameCount, other := ?_, at_row := ?_ }
  · intro j different
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) j = _
    rw [readback]; simp only [different, ↓reduceIte]
  · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row)) at_ = _
    rw [readback]; simp

/-- A row that owes no output is written back with the same observations and histories. -/
theorem offer_tail_not_owed_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s at_ row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (quiet : row.owes = false) :
    let after := { s with rows := back (some row) }
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (none, after) ∧
    TcpLayerTopTimersTickFrame.SlotUpdate mem s after at_ row ∧
    TcpTopRel mem laws config key after l h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInv mem laws config key after cs l ∧
    NotBeforeInv mem laws after cs l ∧ DueInv mem laws after cs l ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [] ∧
    OnTime (tcpHostForm config.receive_bytes key) l []
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  have update := offer_slot_update mem (laws := laws) (row := row) mutable
  obtain ⟨relation', rows', notBefore', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records relation reads rows notBefore due slot update
      (fun yes => yes) (fun yes => yes) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ matched => matched) (fun invariant => invariant)
  refine ⟨?_, update, relation', reads, rows', notBefore', due', ?_, ?_⟩
  · simp only [offerTail, quiet, Bool.false_eq_true, ↓reduceIte]
  · intro _ member
    cases member
  · intro recoverable
    simpa only [List.append_nil] using recoverable

#print axioms offer_tail_not_owed_records

/-- A planner that skips initial sequence seating and finds no plan clears only the owes flag. -/
theorem plan_row_nothing_spec (row : conn.Conn Bf Rn) (key : Std.Array U8 32#usize)
    (built : output.Built) (now : U64)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok output.Planned.Nothing) :
    plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row key built now = ok (0#u8, { row with owes := false }, built) := by
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
  unfold plan_row
  simp only [seated, bind_ok, Bool.false_eq_true, ↓reduceIte, nothing]

private theorem offer_tail_planned_nothing
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = conn.Reset.None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok output.Planned.Nothing) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some { row with owes := false }), clock := effNow s now }) := by
  have planned := plan_row_nothing_spec mem row s.key s.built (effNow s now) seated nothing
  have sameRow : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planned ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planned ⊢
    rw [planned]
    simp [offerReplan, PLAN_AGAIN, bind_ok, uncurry_apply_pair, ↓reduceIte, noReset]

private theorem plan_nothing_no_ack (row : conn.Conn Bf Rn)
    (nothing : planOf mem row = ok .Nothing)
    (notClosed : row.state ≠ .Closed) (notListen : row.state ≠ .Listen)
    (notSynSent : row.state ≠ .SynSent) : row.ack_owed = false := by
  cases ack : row.ack_owed with
  | false => rfl
  | true =>
    exact False.elim (TcpLayerTopTimersPlan.ack_owed_plan_not_nothing mem row .Nothing
      nothing ack notClosed notListen notSynSent rfl)

private theorem plan_nothing_not_initial_syn (row : conn.Conn Bf Rn)
    (nothing : planOf mem row = ok .Nothing)
    (state : row.state = .SynSent ∨ row.state = .SynReceived)
    (initial : row.send.next = row.send.iss) : False := by
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
  rcases state with sent | received
  · simp [output.Conn.plan, sent, output.Conn.plan_syn, output.segment_or_nothing, initial] at nothing
  · simp [output.Conn.plan, received, output.Conn.plan_syn_received, output.Conn.plan_syn,
      output.segment_or_nothing, initial, lift, bind_ok] at nothing


/-- The actual quiet offer after a Nothing plan preserves the row's incarnation match. -/
theorem offer_tail_planned_nothing_spec
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} (now : U64)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (owes : row.owes = true) (noReset : row.reset = conn.Reset.None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok output.Planned.Nothing) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some { row with owes := false }), clock := effNow s now }) ∧
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm { row with owes := false } inc ∧
    (row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .SynSent → row.ack_owed = false) ∧
    (row.state = .SynSent → row.send.next ≠ row.send.iss) := by
  refine ⟨offer_tail_planned_nothing mem now owes noReset seated nothing,
    row_matches_clear_owes mem matched, ?_, ?_⟩
  · exact plan_nothing_no_ack mem row nothing
  · intro state initial
    exact plan_nothing_not_initial_syn mem row nothing (Or.inl state) initial

#print axioms plan_row_nothing_spec
#print axioms offer_tail_planned_nothing_spec

private theorem owed_replies_empty_without_ack_or_syn
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (connected : HasFourTuple row.state) (noAck : row.ack_owed = false)
    (sentSyn : row.send.next ≠ row.send.iss) : owedReplies inc.agreed inc.proto = [] := by
  cases replies : owedReplies inc.agreed inc.proto with
  | nil => rfl
  | cons reply _ =>
    have member : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
    rcases matched.owed_sync connected reply member with ⟨_, _, ack, _⟩ | ⟨_, ack, -⟩ | ⟨_, initial⟩
    · rw [noAck] at ack
      cases ack
    · rw [noAck] at ack
      cases ack
    · exact (sentSyn initial).elim

/-- The planner and the last incarnation agree that a row whose plan is
Nothing has no reply left to send. -/
theorem plan_nothing_no_reply
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (h : SlotInv laws config key cs l clk ro ao i row)
    (active : ActiveAt laws cs l i row inc)
    (nothing : planOf mem row = ok .Nothing) :
    owedReplies inc.agreed inc.proto = [] := by
  obtain ⟨notClosed, last, matchInc⟩ := active
  rcases Classical.em (row.state = .SynSent) with syn | notSynSent
  · have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent syn matchInc
    have member := List.mem_of_getLast? last
    obtain ⟨net, _, _, trace⟩ :=
      (reads.1 (slotRecordId i row) matchInc.in_names).2.2.2.2.2.2.2.2 inc member
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := trace.2.2.2.2.1
    cases replies : owedReplies inc.agreed inc.proto with
    | nil => rfl
    | cons reply rest =>
      have inReplies : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
      obtain ⟨reset, rfl⟩ := TcpLayerTopHandshakeSynSentOwed.owedReplies_rst_of_peerSyn_none
        net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto events noPeer reply inReplies
      exact (matchInc.no_owed_rst reset inReplies).elim
  rcases Classical.em (row.state = .Listen) with listen | notListen
  · rw [(matchInc.listen_sync listen).2.2.1]
    rfl
  have four : HasFourTuple row.state := by
    cases state : row.state <;>
      first | exact False.elim (notClosed state) | exact False.elim (notListen state) | trivial
  have noAck := plan_nothing_no_ack mem row nothing notClosed notListen notSynSent
  have sentSyn : row.send.next ≠ row.send.iss := by
    intro initial
    by_cases tw : row.state = .TimeWait
    · have bounds := h.slot_wf.connected
      obtain ⟨_, issUna, unaNext, _⟩ := bounds four
      rw [initial] at unaNext
      have unaIss : row.send.una = row.send.iss :=
        UScalar.eq_of_val_eq (Nat.le_antisymm unaNext issUna)
      rcases (h.syn_una_iss_sync four).2 unaIss with state | state | state | state <;>
        rw [tw] at state <;> cases state
    · change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
      cases state : row.state
      all_goals
        first
        | exact notClosed state
        | exact notListen state
        | exact notSynSent state
        | exact tw state
        | exact plan_nothing_not_initial_syn mem row nothing (Or.inr state) initial
        | simp [output.Conn.plan, state, output.Conn.plan_syn_received, output.Conn.plan_open,
            output.Conn.plan_syn, output.segment_or_nothing, initial, lift, bind_ok] at nothing
  exact owed_replies_empty_without_ack_or_syn mem matchInc four noAck sentSyn

#print axioms plan_nothing_no_reply

/-- A real Held result leaves no immediate protocol reply on the selected row. -/
theorem plan_held_no_reply
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (held : planOf mem row = ok output.Planned.Held) :
    row.ack_owed = false ∧ owedReplies inc.agreed inc.proto = [] := by
  have neverHeld (result : Option output.Plan)
      (run : output.segment_or_nothing result = ok output.Planned.Held) : False := by
    cases result <;> unfold output.segment_or_nothing at run <;> cases ok_inj run
  have planning := held
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Held at planning
  unfold output.Conn.plan at planning
  have notClosed : row.state ≠ .Closed := by
    intro state
    change row.incarnation.state = .Closed at state
    rw [state] at planning
    obtain ⟨result, _, run⟩ := bind_ok_inv planning
    exact neverHeld result run
  have notListen : row.state ≠ .Listen := by
    intro state
    change row.incarnation.state = .Listen at state
    rw [state] at planning
    obtain ⟨result, _, run⟩ := bind_ok_inv planning
    exact neverHeld result run
  have notSyn : row.state ≠ .SynSent := by
    intro state
    change row.incarnation.state = .SynSent at state
    rw [state] at planning
    obtain ⟨result, _, run⟩ := bind_ok_inv planning
    exact neverHeld result run
  have connected : HasFourTuple row.state := by
    cases state : row.state <;> first | exact (notClosed state).elim | exact (notListen state).elim | trivial
  have sentSyn : row.send.next ≠ row.send.iss := by
    intro initial
    cases state : row.state <;>
      try (first | exact notClosed state | exact notListen state | exact notSyn state)
    all_goals
      simp [state, output.Conn.plan_syn_received, output.Conn.plan_open, output.Conn.plan_syn,
        output.segment_or_nothing, initial, lift, bind_ok] at planning
    obtain ⟨result, _, run⟩ := bind_ok_inv planning
    exact neverHeld result run
  have noAck := TcpLayerTopTimersPlan.held_plan_ack_not_owed mem row held notClosed notListen notSyn
  exact ⟨noAck, owed_replies_empty_without_ack_or_syn mem matched connected noAck sentSyn⟩

#print axioms plan_held_no_reply

private theorem plan_new_text_empty_fin_not_nothing (row : conn.Conn Bf Rn)
    (queued : row.send.fin = .Queued)
    (run : output.Conn.plan_new_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row 0#u64 0#u64 = ok .Nothing) : False := by
  have zero : ¬ ((0#u64 : U64) > 0#u64) := by decide
  simp only [output.Conn.plan_new_text, output.Conn.fin_goes, queued, le_refl, decide_true,
    Bool.true_and, bind_ok, zero, decide_false, Bool.false_or, ↓reduceIte, lift] at run
  cases ok_inj run

/-- A transmit planner that suppresses a queued pure FIN has exhausted its
fast recovery segment budget or has repairs still owed. -/
private theorem plan_new_tx_empty_fin_nothing_cap (row : conn.Conn Bf Rn) (counted : Bool)
    (queued : row.send.fin = .Queued)
    (run : output.Conn.plan_new_tx mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row 0#u64 counted = ok .Nothing) :
    row.ecn.timer_hold = true ∨ row.congestion.recovery = congestion.Recovery.Fast := by
  unfold output.Conn.plan_new_tx at run
  split at run
  · exact Or.inl ‹_›
  · obtain ⟨mss, _, run⟩ := bind_ok_inv run
    obtain ⟨room, _, run⟩ := bind_ok_inv run
    obtain ⟨⟨recovery, inFast⟩, state, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨hold, _, run⟩ := bind_ok_inv run
    obtain ⟨rep, _, run⟩ := bind_ok_inv run
    split at run
    · have zero : ¬ ((0#u64 : U64) > 0#u64) := by decide
      simp only [zero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        bind_ok, uncurry_apply_pair, output.Conn.fin_goes, queued, le_refl,
        decide_true, Bool.true_and, Bool.false_or, lift] at run
      cases ok_inj run
    · rename_i denied
      have fast : inFast = true := by
        cases flag : inFast
        · exact False.elim (denied (by simp [flag]))
        · rfl
      right
      cases rec : row.congestion.recovery with
      | None =>
        rw [rec] at state
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj state)
        cases fast
      | Fast => rfl
      | Timeout =>
        rw [rec] at state
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj state)
        cases fast

private theorem plan_new_cold_zero_fin_nothing_cap (row : conn.Conn Bf Rn)
    (queued : row.send.fin = .Queued)
    (run : output.Conn.plan_new_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row 0#u64 = ok .Nothing) :
    row.ecn.timer_hold = true ∨ row.congestion.recovery = congestion.Recovery.Fast := by
  have noLimited {next : Result output.Planned}
      (run : (do
        let offered ← output.Conn.plan_limited_transmit
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row 0#u64
        match offered with
        | none => next
        | some plan => ok (.Segment plan)) = ok .Nothing) :
      next = ok .Nothing := by
    obtain ⟨offer, _, result⟩ := bind_ok_inv run
    cases offer with
    | none => exact result
    | some segment => cases ok_inj result
  unfold output.Conn.plan_new_cold at run
  simp only [lift, bind_ok] at run
  split at run
  · unfold output.Conn.plan_new_initial at run
    simp only [lift, bind_ok] at run
    split at run
    · exact plan_new_tx_empty_fin_nothing_cap mem row true queued (noLimited run)
    · have zero : ¬ ((0#u64 : U64) > 0#u64) := by decide
      simp only [zero, ↓reduceIte, bind_ok, uncurry_apply_pair] at run
      exact (plan_new_text_empty_fin_not_nothing mem row queued (noLimited run)).elim
  · exact plan_new_tx_empty_fin_nothing_cap mem row false queued (noLimited run)

/-- A queued FIN with no buffered text can be suppressed by the new-output planner only at the Fast cap. -/
private theorem plan_new_empty_fin_nothing_cap (row : conn.Conn Bf Rn)
    (queued : row.send.fin = conn.Fin.Queued) (empty : row.send_buffer.len = 0#usize)
    (run : output.Conn.plan_new mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok output.Planned.Nothing) :
    row.ecn.timer_hold = true ∨ row.congestion.recovery = congestion.Recovery.Fast := by
  obtain ⟨u, hu, uv⟩ := TcpLayerTopTimersPlan.unsent_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  have uz : u = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [uv, empty]
    simp
  unfold output.Conn.plan_new at run
  simp only [hu, bind_ok, uz, ↓reduceIte, queued] at run
  cases keep : row.keep_alive_owed
  all_goals
    simp only [keep, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at run
    have sameRow : ({ row with incarnation.send := { row.send with fin := conn.Fin.Queued }, incarnation.keep_alive_owed := row.keep_alive_owed } : conn.Conn Bf Rn) = row := by rw [← queued]
    simp only [keep] at sameRow
    rw [sameRow] at run
    simp only [lift, bind_ok] at run
    split at run
    · exact plan_new_cold_zero_fin_nothing_cap mem row queued run
    · have zero : ¬ ((0#u64 : U64) > 0#u64) := by decide
      simp only [zero, ↓reduceIte, bind_ok, uncurry_apply_pair] at run
      exact (plan_new_text_empty_fin_not_nothing mem _ rfl run).elim

/-- The resend planner cannot hide a queued pure FIN except through the new-output Fast cap. -/
private theorem plan_owed_empty_fin_nothing_cap (row : conn.Conn Bf Rn)
    (queued : row.send.fin = conn.Fin.Queued) (empty : row.send_buffer.len = 0#usize)
    (run : output.Conn.plan_owed mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok output.Planned.Nothing) :
    row.ecn.timer_hold = true ∨ row.congestion.recovery = congestion.Recovery.Fast := by
  unfold output.Conn.plan_owed at run
  obtain ⟨planned, _, run⟩ := bind_ok_inv run
  cases planned with
  | none => exact plan_new_empty_fin_nothing_cap mem row queued empty run
  | some plan =>
    obtain ⟨room, _, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨ack, _, run⟩ := bind_ok_inv run
      cases ack <;> cases ok_inj run
    · cases ok_inj run

/-- An open planner's Nothing result with a queued pure FIN requires the Fast cap. -/
private theorem plan_open_empty_fin_nothing_cap (row : conn.Conn Bf Rn)
    (queued : row.send.fin = conn.Fin.Queued) (empty : row.send_buffer.len = 0#usize)
    (run : output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok output.Planned.Nothing) :
    row.ecn.timer_hold = true ∨ row.congestion.recovery = congestion.Recovery.Fast := by
  unfold output.Conn.plan_open at run
  split at run
  · rename_i initial
    simp only [lift, bind_ok] at run
    unfold output.Conn.plan_syn at run
    simp only [initial, ↓reduceIte, bind_ok, output.segment_or_nothing] at run
    cases ok_inj run
  · cases resend : row.resend with
    | No =>
      simp only [resend, bind_ok, uncurry_apply_pair, ↓reduceIte] at run
      exact plan_new_empty_fin_nothing_cap mem { row with incarnation.resend := conn.Resend.No } queued empty run
    | First =>
      simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      exact plan_owed_empty_fin_nothing_cap mem { row with incarnation.resend := conn.Resend.First } queued empty run
    | Lost =>
      simp only [resend, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      exact plan_owed_empty_fin_nothing_cap mem { row with incarnation.resend := conn.Resend.Lost } queued empty run

/-- Actual row invariants exclude a Nothing plan when a queued FIN is ready. -/
theorem plan_nothing_excludes_queued_fin
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} {reports advice : Bool}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (invariant : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clock reports advice i row)
    (active : TcpLayerTopTimersTickSlot.ActiveAt laws cs l i row inc)
    (queued : row.send.fin = conn.Fin.Queued) (empty : row.send_buffer.len = 0#usize)
    (noOutstanding : row.send.una = row.send.max) (notHeld : row.ecn.timer_hold = false)
    (nothing : planOf mem row = ok output.Planned.Nothing) : False := by
  obtain ⟨notClosed, last, matched⟩ := active
  by_cases listening : row.state = .Listen
  · have finNone := (invariant.pre_sync_clean.2.1 listening).1
    rw [queued] at finNone
    cases finNone
  have four : HasFourTuple row.state := by
    cases state : row.state <;> first | exact False.elim (notClosed state) | exact False.elim (listening state) | trivial
  have bounds := invariant.slot_wf.connected
  obtain ⟨_, issLe, unaNext, nextMax, _, _, _, maxWindow, _⟩ := bounds four
  by_cases synSent : row.state = .SynSent
  · have sameIss := (invariant.syn_una_iss_sync four).1 (Or.inl synSent)
    have nextIss : row.send.next = row.send.iss := by
      apply UScalar.eq_of_val_eq
      have huna := congrArg UScalar.val noOutstanding
      have hiss := congrArg UScalar.val sameIss
      omega
    change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
    unfold output.Conn.plan at nothing
    simp only [synSent] at nothing
    unfold output.Conn.plan_syn at nothing
    simp only [nextIss, ↓reduceIte, bind_ok, output.segment_or_nothing] at nothing
    cases ok_inj nothing
  by_cases synReceived : row.state = .SynReceived
  · change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
    unfold output.Conn.plan at nothing
    simp only [synReceived] at nothing
    unfold output.Conn.plan_syn_received at nothing
    split at nothing
    · rename_i initial
      simp only [lift, bind_ok] at nothing
      unfold output.Conn.plan_syn at nothing
      simp only [initial, ↓reduceIte, bind_ok, output.segment_or_nothing] at nothing
      cases ok_inj nothing
    · simp only [queued, empty, bind_ok, uncurry_apply_pair, ↓reduceIte, lift] at nothing
      cases ok_inj nothing
  have finSeq : ourFinSeq inc.proto = none := (matched.fin_sent_iff four).2 (Or.inr queued)
  by_cases timeWaitState : row.state = .TimeWait
  · have acked := (matched.state_sync four).2.2.2
    simp only [timeWaitState] at acked
    simp only [ourFinAcked, finSeq] at acked
    cases acked
  have rowPhaseSync : rowPhase row = .synchronized := by
    cases state : row.state <;> first
      | exact False.elim (notClosed state)
      | exact False.elim (listening state)
      | exact False.elim (synSent state)
      | exact False.elim (synReceived state)
      | simp only [rowPhase, state]
  have establishedHere : established inc.agreed inc.proto = true := by
    have phaseSync := matched.phase_eq.trans rowPhaseSync
    by_contra notEstablished
    have noEst := Bool.eq_false_iff.mpr notEstablished
    simp only [phase, noEst, finSeq, Option.isSome_none, Bool.and_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte] at phaseSync
    split at phaseSync
    · cases phaseSync
    · split at phaseSync <;> cases phaseSync
  have member : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? last
  obtain ⟨net, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc member
  have clean := TcpLayerTopTimersTickEcnShape.cong_clean_of_row matched issLe noOutstanding maxWindow trace four establishedHere
  obtain ⟨_, _, _, _, _, fastRel, _⟩ := matched.cong_sync four establishedHere
  have openRun : output.Conn.plan_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok output.Planned.Nothing := by
    change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
    unfold output.Conn.plan at nothing
    cases state : row.state <;> simp only [state] at nothing
    all_goals first
      | exact False.elim (notClosed state)
      | exact False.elim (listening state)
      | exact False.elim (synSent state)
      | exact False.elim (synReceived state)
      | exact False.elim (timeWaitState state)
      | exact nothing
  have cap := (plan_open_empty_fin_nothing_cap mem row queued empty openRun).resolve_left
    (by rw [notHeld]; decide)
  rcases fastRel.mp cap with recovery | episode
  · rw [clean.2.1] at recovery
    cases recovery
  · rw [clean.2.2] at episode
    cases episode

#print axioms plan_nothing_excludes_queued_fin

private theorem plan_nothing_no_buffered
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (invariant : SlotInv laws config key cs l clk ro ao i row)
    (four : HasFourTuple row.state) (notTimeWait : row.state ≠ .TimeWait)
    (nothing : planOf mem row = ok .Nothing)
    (same : row.send.next = row.send.una) (buffered : 0 < row.send_buffer.len.val) : False := by
  by_cases syn : row.state = .SynSent ∨ row.state = .SynReceived
  · exact plan_nothing_not_initial_syn mem row nothing syn
      (same.trans ((invariant.syn_una_iss_sync four).1 syn))
  have openState : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck := by
    cases state : row.state
    all_goals
      first
      | exact False.elim (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four state)
      | exact False.elim (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four state)
      | exact False.elim (syn (Or.inl state))
      | exact False.elim (syn (Or.inr state))
      | exact False.elim (notTimeWait state)
      | simp [state]
  obtain ⟨unsent, read, value⟩ := TcpLayerTopTimersPlan.unsent_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  have positive : 0 < unsent.val := by simpa [value, same] using buffered
  exact TcpLayerTopTimersPlan.plan_ne_nothing_of_unsent_pos _ _ _ _ row unsent openState read positive nothing

/-- Clearing owes after the planner finds no output keeps the slot facts when
the outstanding reply and timer obligations have their own retained evidence. -/
theorem slotInv_planned_nothing
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (h : SlotInv laws config key cs l clk ro ao i row)
    (noReset : row.reset = .None)
    (nothing : planOf mem row = ok .Nothing)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val)
    (emptyTimeWait : ∀ inc, ActiveAt laws cs l i row inc → row.state = .TimeWait →
      row.send_buffer.len = 0#usize) :
    SlotInv laws config key cs l clk ro ao i { row with owes := false } := by
  have hback : ∀ inc, ActiveAt laws cs l i { row with owes := false } inc →
      ActiveAt laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have ackQuiet := plan_nothing_no_ack mem row nothing
  have synQuiet := plan_nothing_not_initial_syn mem row nothing
  have nextBounds : HasFourTuple row.state →
      row.send.una.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val := by
    intro four
    have bounds := h.slot_wf.connected
    obtain ⟨_, _, una, maximum, _⟩ := bounds four
    exact ⟨una, maximum⟩
  have nextUna : HasFourTuple row.state → row.send.una = row.send.max →
      row.send.next = row.send.una := by
    intro four same
    obtain ⟨lower, upper⟩ := nextBounds four
    rw [← same] at upper
    exact UScalar.eq_of_val_eq (Nat.le_antisymm upper lower)
  have deferredReady : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      RowReadyOrDeferred ({ row with owes := false } : conn.Conn Bf Rn) := Or.inr
  have retransmitProgress {inc : Inc Msg} (live : ActiveAt laws cs l i row inc)
      (four : HasFourTuple row.state) (outstanding : row.send.una.val < row.send.max.val) :
      RowReadyOrDeferred ({ row with owes := false } : conn.Conn Bf Rn) ∨
        row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock ({ row with owes := false } : conn.Conn Bf Rn) clk := by
    cases held : row.ecn.timer_hold
    · exact (rto four held outstanding).imp deferredReady (fun h => h.imp id Or.inl)
    · by_cases far : row.timers.retransmit = seq.FAR
      · have notTimeWait : row.state ≠ .TimeWait := fun tw =>
          (Nat.ne_of_lt outstanding) (congrArg UScalar.val (live.2.2.tw_una_max tw))
        exact Or.inr (Or.inr (Or.inr ⟨held, h.row_ecn_hold_clock four notTimeWait held far⟩))
      · exact Or.inr (Or.inl far)
  have persistProgress (inc : Inc Msg) (live : ActiveAt laws cs l i row inc)
      (four : HasFourTuple row.state) (same : row.send.next = row.send.una)
      (buffered : 0 < row.send_buffer.len.val) :
      RowReadyOrDeferred ({ row with owes := false } : conn.Conn Bf Rn) ∨
        row.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val := by
    by_cases tw : row.state = .TimeWait
    · rw [emptyTimeWait inc live tw] at buffered
      exact (Nat.lt_irrefl 0 buffered).elim
    · exact (plan_nothing_no_buffered mem h four tw nothing same buffered).elim
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := h.row_fresh_isn
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha => h.persist_floor inc (hback inc ha)
      persist_at_una := fun inc ha => h.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := h.idle_deadlines_exact
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun inc ha owed =>
        (owed (plan_nothing_no_reply mem reads h (hback inc ha) nothing)).elim
      active_open_syn_due := fun _ _ hs hn => (synQuiet (Or.inl hs) hn).elim
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨closed, listen, syn, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        refine ⟨closed, listen, syn, ?_⟩
        rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
        · rw [ackQuiet closed listen syn] at ack
          cases ack
        · rw [ackQuiet closed listen syn] at ack
          cases ack
        · exact Or.inr (Or.inr timer)
      unacked_rto_armed := fun inc t0 ha ht0 => by
        have live := hback inc ha
        rcases Classical.em (row.state = .Listen) with listening | notListen
        · rw [(live.2.2.listen_sync listening).2.2.1] at ht0
          cases ht0
        have four : HasFourTuple row.state := by
          cases state : row.state <;>
            first | exact False.elim (live.1 state) | exact False.elim (notListen state) | trivial
        have outstanding := (h.unacked_rto_armed inc t0 live ht0).1
        exact ⟨outstanding, retransmitProgress live four outstanding⟩
      unacked_retransmit_armed := fun inc ha hlt => by
        have live := hback inc ha
        rcases h.unacked_retransmit_armed inc live hlt with a | b | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr d)
      zwp_armed := fun inc _ ha peer buffered => by
        have live := hback inc ha
        rcases Classical.em (row.state = .Listen) with listening | notListen
        · rw [(live.2.2.listen_sync listening).2.2.1] at peer
          cases peer
        have four : HasFourTuple row.state := by
          cases state : row.state <;>
            first | exact False.elim (live.1 state) | exact False.elim (notListen state) | trivial
        exact ⟨fun same => (persistProgress inc live four same.symm buffered).imp id (fun h => h.imp id (fun near => Or.inr (Or.inl near))),
          fun outstanding => retransmitProgress live four (Nat.lt_of_lt_of_le outstanding (nextBounds four).2)⟩
      fin_queued_progress := fun inc ha queued => by
        have live := hback inc ha
        by_cases listen : row.state = .Listen
        · cases (h.pre_sync_clean.2.1 listen).1.symm.trans queued
        have four : HasFourTuple row.state := by
          cases state : row.state <;>
            first | exact False.elim (live.1 state) | exact False.elim (listen state) | trivial
        by_cases outstanding : row.send.una.val < row.send.max.val
        · exact Or.inr (Or.inl outstanding)
        have same : row.send.una = row.send.max := UScalar.eq_of_val_eq
          (Nat.le_antisymm (Nat.le_trans (nextBounds four).1 (nextBounds four).2) (Nat.le_of_not_gt outstanding))
        -- Under the ECN hold the queued FIN waits for the retransmission timer
        -- (RFC 3168 section 6.1.2); the hold itself serves it.
        cases held : row.ecn.timer_hold
        case true => exact Or.inr (Or.inr (Or.inl (Or.inr held)))
        have buffered : 0 < row.send_buffer.len.val := by
          by_contra hz
          have empty : row.send_buffer.len = 0#usize :=
            UScalar.eq_of_val_eq (show row.send_buffer.len.val = 0 by omega)
          exact plan_nothing_excludes_queued_fin mem reads h live queued empty same held nothing
        exact (persistProgress inc live four (nextUna four same) buffered).imp id
          (fun armed => Or.inr (QueuedOutputTimer.of_persist armed))
      fin_queued_ready := fun inc ha queued same empty notHeld =>
        (plan_nothing_excludes_queued_fin mem reads h (hback inc ha) queued empty same notHeld nothing).elim
      unsent_progress := fun inc ha four _ buffered same =>
        (persistProgress inc (hback inc ha) four (nextUna four same) buffered).imp id
          QueuedOutputTimer.of_persist
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h1 := h.slot_wf.recv_ring
  have h2 := h.slot_wf.send_ring
  have h3 := h.slot_wf.recv_storage
  have h4 := h.slot_wf.send_storage
  have h5 := h.slot_wf.early_rows
  have h6 := h.slot_wf.sacked_rows
  have h7 := h.slot_wf.sack_board
  have h8 := h.slot_wf.early_runs
  have h9 := h.slot_wf.ack_delay_le
  have h10 := h.slot_wf.challenge_le
  have h11 := h.slot_wf.keep_alive_ms_ok
  have h12 := h.slot_wf.user_timeout_ms_ok
  have h13 := h.slot_wf.idle_off_iff
  have closed := h.slot_wf.closed
  have listen := h.slot_wf.listener
  have bounds := h.slot_wf.connected
  refine { h.slot_wf with
      closed := fun hc => ⟨by rw [noReset], (closed hc).2⟩
      listener := ?_
      connected := ?_ }
  · intro state
    obtain ⟨wake, inc, last, matched, generation⟩ := listen state
    exact ⟨wake, inc, last, row_matches_clear_owes mem matched, generation⟩
  · intro four
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, last, matched, generation⟩ :=
      bounds four
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, last,
      row_matches_clear_owes mem matched, generation⟩

#print axioms slotInv_planned_nothing

/-- At an unchanged host clock, the actual Nothing writeback uses the
existing slot frame and keeps the protocol and layer histories. -/
theorem offer_tail_planned_nothing_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (clock : effNow s now = s.clock)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok .Nothing)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val) :
    let after := { s with rows := back (some { row with owes := false }) }
    offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (none, after) ∧
    TcpTopRel mem laws config key after l h ∧
    RowsInv mem laws config key after cs l ∧
    NotBeforeInv mem laws after cs l ∧ DueInv mem laws after cs l ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [] ∧
    OnTime (tcpHostForm config.receive_bytes key) l []
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  have update := offer_slot_update mem (laws := laws) (row := { row with owes := false }) mutable
  obtain ⟨relation', rows', notBefore', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records relation reads rows notBefore due slot update
      (fun yes => yes) (fun yes => yes) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ matched => row_matches_clear_owes mem matched)
      (fun invariant => slotInv_planned_nothing mem reads invariant noReset nothing rto
        (fun _ active tw => (TcpLayerTopCloseArriveCommon.timeWait_send_clean
          reads rows notBefore ⟨slot, active⟩ tw).2.2.1))
  refine ⟨?_, relation', rows', notBefore', due', ?_, ?_⟩
  · have run := offer_tail_planned_nothing mem now (s := s) (at_ := i) (back := back)
      owes noReset seated nothing
    rw [clock] at run
    exact run
  · intro _ member
    cases member
  · intro recoverable
    simpa only [List.append_nil] using recoverable

#print axioms offer_tail_planned_nothing_records

/-- A non-due offer that finds no output advances only the host clock and
clears the selected row's owes flag. Its only possible event is the clock tick. -/
theorem offer_planned_nothing_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok .Nothing)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val) :
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let after := { s with rows := back (some { row with owes := false }), clock := effNow s now }
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (none, after) ∧
    TcpTopRel mem laws config key after (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs ∧
    RowsInv mem laws config key after cs (l ++ es) ∧
    NotBeforeInv mem laws after cs (l ++ es) ∧ DueInv mem laws after cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  have call := (offer_of_not_due mem now mutable notDue).trans
    (offer_tail_planned_nothing mem now owes noReset seated nothing)
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows, nextNotBefore, nextDue, atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now relation reads rows notBefore due
  have nextSlot : SlotSome mem (stepped s now) i row := by
    unfold SlotSome
    rw [sameRows]
    exact slot
  have nextMutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut
      (stepped s now).rows i = ok (some row, back) := by rwa [sameRows]
  have clockAdvance : s.clock.val ≤ (stepped s now).clock.val := by
    rw [nextClock, effNow_val]
    exact Nat.le_max_right _ _
  have clockSettled : effNow (stepped s now) now = (stepped s now).clock :=
    TcpLayerStepClock.effNow_of_le _ now (by rw [nextClock, effNow_val]; exact Nat.le_max_left _ _)
  have nextRto (four : HasFourTuple row.state) (hold : row.ecn.timer_hold = false)
      (flight : row.send.una.val < row.send.max.val) :
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨ row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ (stepped s now).clock.val + max 1000 row.rtt.rto.val :=
    (rto four hold flight).imp_right (fun timer => timer.imp_right
      (fun saturated => saturated.trans (Nat.add_le_add_right clockAdvance _)))
  obtain ⟨_, rel', rows', notBefore', due', _, _⟩ :=
    offer_tail_planned_nothing_records mem now nextRel nextReads nextRows nextNotBefore nextDue
      nextSlot nextMutable clockSettled owes noReset seated nothing nextRto
  have afterEq : ({ (stepped s now) with rows := back (some { row with owes := false }) } :
      Tcp M Bf Rn Rw Ow) =
      { s with rows := back (some { row with owes := false }), clock := effNow s now } := by
    unfold stepped effNow
    split <;> rfl
  rw [afterEq] at rel' rows' notBefore' due'
  exact ⟨call, rel', nextReads, rows', notBefore', due', atClock, timely⟩

#print axioms offer_planned_nothing_records


#print axioms plan_owed_empty_fin_nothing_cap
#print axioms plan_open_empty_fin_nothing_cap

#print axioms plan_new_empty_fin_nothing_cap

#print axioms plan_new_cold_zero_fin_nothing_cap

/-- `offerTail` returning `none`: the clock moves forward to at most `max s.clock now`,
only the row at `at_` may change, and ordinary planning preserves its flight timer. -/
theorem offer_tail_none
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (none, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max s.clock.val (callTime now) ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    s1.turn = s.turn ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    (row.reset = .None → ∃ after,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some after) ∧
      after.timers.retransmit = row.timers.retransmit) := by
  unfold offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hs⟩; subst hs
    obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut row
    exact ⟨le_refl _, Nat.le_max_left _ _, rfl, rfl, rfl, rfl, hc1,
      fun j hj => by rw [hread1 j]; simp [hj],
      fun _ => ⟨row, by rw [hread1 at_]; simp, rfl⟩⟩
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨r, b1⟩, resetChoice, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, eff2⟩, hie, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hic_v : i_clk.val = max (callTime now) s.clock.val := by
        split at hie
        · rename_i hgt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hie)
          have : s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt; have := TcpLayerStepClock.clockAt_val now; omega
        · rename_i hgt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hie)
          have : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt; have := TcpLayerStepClock.clockAt_val now; omega
      obtain ⟨⟨first, selected, firstBuilt⟩, planned, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨b3, c, res⟩, replanned, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have timer : c.timers.retransmit = row.timers.retransmit :=
        (offer_replan_facts mem s eff2 { row with owes := true, reset := r } selected c
          firstBuilt b3 first res planned replanned).1
      by_cases ready : res = 1#u8
      case' neg =>
        have empty : (res != 1#u8) = true := bne_iff_ne.mpr ready
        simp only [empty, ↓reduceIte] at h
        rcases Prod.mk.inj (ok_inj h) with ⟨_, hs⟩; subst hs
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut c
        exact ⟨by change s.clock.val ≤ i_clk.val; omega,
          by change i_clk.val ≤ _; omega, rfl, rfl, rfl, rfl, hc1,
          fun j hj => by rw [hread1 j]; simp [hj],
          fun _ => ⟨c, by rw [hread1 at_]; simp, timer⟩⟩
      case' pos =>
        simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut { row with owes := true, reset := r }
      obtain ⟨h1, h2, h3, _, h5⟩ := offer_reset_facts mem hRows _ s1 at_ now none h
      obtain ⟨h5_owed, h5_dm, h5_da, h5_turn, h5_rows⟩ := h5 rfl
      refine ⟨h1, by change s1.clock.val ≤ max (callTime now) s.clock.val at h2; omega,
        h5_owed, h5_dm, h5_da, h5_turn, by rw [h3]; exact hc1, ?_, ?_⟩
      · intro j hj
        rw [h5_rows j hj]
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row
          (back (some { row with owes := true, reset := r })) j = _
        rw [hread1 j]; simp [hj]
      · intro noReset
        rw [noReset] at resetChoice
        cases (Prod.mk.inj (ok_inj resetChoice)).2

/-- A non-due public offer with no output writes back the selected flight timer. -/
theorem offer_not_due_none_retransmit
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s after : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (noReset : row.reset = .None) (run : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, after)) :
    ∃ next, mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows at_ = ok (some next) ∧
      next.timers.retransmit = row.timers.retransmit := by
  rw [offer_of_not_due mem now read notDue] at run
  obtain ⟨_, _, _, _, _, _, _, _, timer⟩ :=
    offer_tail_none mem hRows s after at_ now row back read run
  exact timer noReset

#print axioms offer_not_due_none_retransmit

/-- `offerTail` returning `some len`: the clock does not go back, the count is kept, and
either a reset was prepared or the row at `at_` was. -/
theorem offer_tail_some
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (h : offerTail mem s at_ now row back = ok (some len, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row))) := by
  unfold offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨r, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, _⟩, hie, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hic_le : s.clock.val ≤ i_clk.val := by
        split at hie
        · rename_i hgt; obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hie)
          have : s.clock.val < now.val := hgt; omega
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hie); exact le_refl _
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, c, res⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      by_cases ready : res = 1#u8
      · simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut c
        refine ⟨hic_le, hc1, Or.inr ⟨rfl, c, ?_⟩⟩
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some c)) at_ = ok (some c)
        rw [hread1 at_]; simp
      · have empty : (res != 1#u8) = true := bne_iff_ne.mpr ready
        simp only [empty, ↓reduceIte] at h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hc1, _⟩ := hRows.2.1 s.rows at_ row back hmut { row with owes := true, reset := r }
      obtain ⟨h1, _, h3, h4, _⟩ := offer_reset_facts_at mem hRows _ s1 at_ now (some len) h
      exact ⟨h1, by rw [h3]; exact hc1, Or.inl (h4 len rfl)⟩

/-- A row offered for transmission has seen the prepare clock. This is also
the clock for a lower deferral in the same progress step. -/
theorem offer_tail_prepared_clock
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s after : Tcp M Bf Rn Rw Ow} {at_ len : Usize} {now : U64}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (run : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (some len, after)) :
    ∃ selected, SlotSome mem after at_ selected ∧
      after.prepared = .Row at_ ∧ after.clock = effNow s now ∧
      (effNow after now).val ≤ selected.now.val := by
  have unchanged : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have time : (if TcpLayerStepClock.clockAt now > s.clock then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now) else ok (s.clock, s.clock)) =
      ok (effNow s now, effNow s now) := by
    unfold effNow
    split <;> rfl
  unfold offerTail at run
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, unchanged, time] at run
  obtain ⟨⟨first, firstRow, firstBuilt⟩, planned, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨built, selected, flags⟩, replanned, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  by_cases ready : flags = 1#u8
  case' neg =>
    have empty : (flags != 1#u8) = true := bne_iff_ne.mpr ready
    simp only [empty, ↓reduceIte] at run
    cases (Prod.mk.inj (ok_inj run)).1
  case' pos =>
    simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    have clock := (offer_replan_facts mem s (effNow s now) row firstRow selected firstBuilt built
      first flags planned replanned).2 ready
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj run)
    obtain ⟨count, counted, bound, _⟩ := slot
    obtain ⟨sameCount, readBack⟩ := rows.2.1 s.rows at_ row back read selected
    refine ⟨selected, ⟨count, sameCount.trans counted, bound, ?_⟩, rfl, rfl, ?_⟩
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some selected)) at_ =
        ok (some selected)
      rw [readBack at_]
      simp
    · rw [effNow_val]
      change max (callTime now) (effNow s now).val ≤ selected.now.val
      have prior : callTime now ≤ (effNow s now).val := by
        rw [effNow_val]
        exact Nat.le_max_left _ _
      simpa only [max_eq_right prior] using clock

#print axioms offer_tail_prepared_clock

private theorem row_matches_planner_writeback
    {lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {row : conn.Conn Bf Rn}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (owes : Bool) (resend : conn.Resend) (clock persist wake : U64)
    (forward : row.now.val ≤ clock.val) (cleared : resend = row.incarnation.resend ∨ resend = .No) :
    RowMatchesInc lwB lwE l nm
      { row with
        owes := owes, incarnation.resend := resend, now := clock,
        incarnation.timers := { row.timers with persist := persist, wake := wake } } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step
    (TcpLayerTopFrame.rowMatchesInc_resend matched resend cleared) [] ?_ ?_
  · intro part _
    cases part <;> simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer, forward]
  · intro _ impossible
    simp at impossible

private theorem offer_tail_prepared_row
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (built : output.Built) (len : Usize)
    (owes : initial.owes = true) (noReset : initial.reset = .None)
    (planned : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key s.built (effNow s now) =
        ok (1#u8, row, built))
    (length : output.Built.length built = ok len) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (some len, { s with
      rows := back (some row), prepared := .Row at_, built := built, clock := effNow s now }) := by
  have noRetry : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  have sameRow : ({ initial with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = initial := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planned ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planned ⊢
    rw [planned]
    simp only [bind_ok, uncurry_apply_pair, offerReplan, noRetry, ↓reduceIte,
      bne_self_eq_false, Bool.false_eq_true, length]

#print axioms offer_tail_prepared_row

private theorem offer_tail_unprepared_row
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (owes : initial.owes = true) (noReset : initial.reset = .None)
    (planned : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key s.built (effNow s now) =
        ok (0#u8, row, s.built)) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back =
      ok (none, { s with rows := back (some row), clock := effNow s now }) := by
  have sameRow : ({ initial with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = initial := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planned ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planned ⊢
    rw [planned]
    simp [offerReplan, PLAN_AGAIN, bind_ok, uncurry_apply_pair, ↓reduceIte]

/-- The text plan is still inside its idle window, or does not send text. -/
def NoIdlePlanRestart (row : conn.Conn Bf Rn) (now : U64) (plan : output.Plan) : Prop :=
  plan.text > 0#u64 → ∃ idle rto : U64,
    seq.sub0 now row.incarnation.last_send = ok idle ∧
    conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok rto ∧ idle ≤ rto

/-- The real offer suppresses the denied retransmission and carries an owed
ACK through the normal builder and selected row writeback, preserving the
selected row's match to its unchanged connection log. -/
theorem offer_tail_denied_spec
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row checked : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (seats : Bool) (plan : output.Plan)
    (owes : initial.owes = true) (noReset : initial.reset = conn.Reset.None)
    (syn : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial = ok seats)
    (selected : (if seats then seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key (effNow s now) else ok initial) = ok row)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (noRestart : NoIdlePlanRestart mem row (effNow s now) plan)
    (earlier : plan.seq < row.send.max)
    (occupies : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (denied : arrive.Conn.retransmission_allowed mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row plan.flags (effNow s now) = ok (false, checked)) :
    let reached : Prop := row.timers.persist.val ≤ (effNow s now).val ∧
      row.timers.persist.val < seq.FAR.val
    ∃ wake : U64,
      (reached → wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val)))) ∧
      (¬ reached → wake = row.timers.wake) ∧
      let current : conn.Conn Bf Rn := { row with
        incarnation.resend := .No,
        incarnation.timers := { row.timers with
          persist := if reached then seq.FAR else row.timers.persist, wake := wake } }
      let clocked := { current with now := if effNow s now > current.now then effNow s now else current.now }
      let install := fun next : conn.Conn Bf Rn => { s with
        rows := back (some next), clock := effNow s now }
      let chooseAck := output.Conn.plan_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst current
      (∀ (lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst)
        {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg},
        RowMatchesInc lwB lwE l nm row inc →
        RowMatchesInc lwB lwE l nm { current with owes := false } inc ∧
        RowMatchesInc lwB lwE l nm clocked inc) ∧
      (chooseAck = ok none →
        offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (none, install { current with owes := false })) ∧
      (∀ ack, chooseAck = ok (some ack) →
        let build := output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst clocked ack
        (build = ok none → offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (none, install clocked)) ∧
        (∀ built len, build = ok (some built) → output.Built.length built = ok len →
          offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back =
            ok (some len, { install clocked with prepared := .Row at_, built := built }))) := by
  obtain ⟨wake, whenReached, whenNotReached, operational⟩ :=
    TcpLayerTopTimersEmitRow.plan_row_denied_shape mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial row row checked s.key s.built (effNow s now)
      seats plan syn selected planned (by
        by_cases text : plan.text > 0#u64
        · obtain ⟨idle, rto, idleRun, rtoRun, notDue⟩ := noRestart text
          exact Or.inr ⟨text, idle, rto, idleRun, rtoRun,
            Or.inl ⟨Nat.not_lt_of_ge notDue, rfl⟩⟩
        · exact Or.inl ⟨text, rfl⟩) earlier occupies denied
  refine ⟨wake, whenReached, whenNotReached, ?_⟩
  dsimp only at operational ⊢
  constructor
  · intro lwB lwE l nm inc matched
    refine ⟨row_matches_planner_writeback mem matched false .No row.now _ wake (Nat.le_refl _) (.inr rfl),
      row_matches_planner_writeback mem matched row.owes .No _ _ wake ?_ (.inr rfl)⟩
    split
    · exact Nat.le_of_lt ‹row.now.val < (effNow s now).val›
    · exact Nat.le_refl _
  constructor
  · intro noAck
    apply offer_tail_unprepared_row mem s at_ now initial _ back owes noReset
    rw [operational, noAck, bind_ok]
  · intro ack selectedAck
    constructor
    · intro missing
      apply offer_tail_unprepared_row mem s at_ now initial _ back owes noReset
      rw [operational, selectedAck, bind_ok]
      dsimp only
      rw [missing, bind_ok]
    · intro built len written length
      apply offer_tail_prepared_row mem s at_ now initial _ back built len owes noReset ?_ length
      rw [operational, selectedAck, bind_ok]
      dsimp only
      rw [written, bind_ok]

#print axioms offer_tail_denied_spec

/-- A selected fallback acknowledgment keeps the slot ready while denial clears
only resend and a reached persist deadline. No send event is credited here. -/
theorem slotInv_denied_ack_selected
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (ready : row.owes = true) (four : HasFourTuple row.state)
    (eff wake : U64) (clock : clk.val ≤ eff.val)
    (whenReached : row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val →
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val))))
    (whenNotReached : ¬ (row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val) →
      wake = row.timers.wake) :
    let reached : Prop := row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
    let after : conn.Conn Bf Rn := { row with
      incarnation.resend := .No
      now := if eff > row.now then eff else row.now
      incarnation.timers := { row.timers with
        persist := if reached then seq.FAR else row.timers.persist
        wake := wake } }
    SlotInv laws config key cs l eff ro ao i after := by
  have nowLe : row.now.val ≤ eff.val := h.row_now_le.trans clock
  have clockEq : (if eff > row.now then eff else row.now) = eff := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      have : ¬ row.now.val < eff.val := by assumption
      omega
  dsimp only
  rw [clockEq]
  let after : conn.Conn Bf Rn := { row with
    incarnation.resend := .No
    now := eff
    incarnation.timers := { row.timers with
      persist := if row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
        then seq.FAR else row.timers.persist
      wake := wake } }
  have frame : ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i after) after inc := by
    intro inc matched
    exact row_matches_planner_writeback mem matched row.owes .No eff _ wake nowLe (.inr rfl)
  have hback : ∀ inc, ActiveAt laws cs l i after inc → ActiveAt laws cs l i row inc :=
    fun inc active => TcpLayerTopTimersTickCalmIdle.activeAt_back' h active rfl rfl
  have rd : RowReadyOrDeferred after := Or.inl ready
  have persistKept : after.timers.persist ≠ seq.FAR →
      after.timers.persist = row.timers.persist := by
    intro finite
    dsimp only [after] at finite ⊢
    by_cases hit : row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
    · simp only [ite_eq_left hit] at finite
      exact (finite rfl).elim
    · simp only [ite_eq_right hit]
  have settled : after.timers.wake.val = min after.timers.retransmit.val
      (min after.timers.ack.val (min after.timers.time_wait.val
        (min after.timers.persist.val after.timers.idle.val))) := by
    dsimp only [after]
    by_cases hit : row.timers.persist.val ≤ eff.val ∧ row.timers.persist.val < seq.FAR.val
    · simpa [hit] using whenReached hit
    · simpa only [hit, ↓reduceIte, whenNotReached hit] using h.timers_wake_eq
  refine
    { row_now_le := Nat.le_refl _
      row_ecn_hold_clock := h.row_ecn_hold_clock.of_frame rfl id rfl clock
      row_fresh_isn := h.row_fresh_isn.of_frame id rfl rfl rfl rfl rfl clock
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := ?_
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := ?_
      time_wait_exact := fun inc active => h.time_wait_exact inc (hback inc active)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ⟨h.idle_deadlines_exact.1, h.idle_deadlines_exact.2.1,
        h.idle_deadlines_exact.2.2.1, h.idle_deadlines_exact.2.2.2.1,
        KaOwedDue.frame h.idle_deadlines_exact.2.2.2.2 rfl rfl rfl rfl rfl rfl rfl nowLe⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := settled
      owed_conn_replies := fun _ _ _ => rd
      active_open_syn_due := fun _ _ _ _ => Or.inl rd
      ack_deadline_armed := ?_
      unacked_rto_armed := fun inc t active outstanding =>
        ⟨(h.unacked_rto_armed inc t (hback inc active) outstanding).1, Or.inl rd⟩
      unacked_retransmit_armed := fun inc active hlt =>
        (h.unacked_retransmit_armed inc (hback inc active) hlt).imp id
          (fun armed => armed.imp (fun progress => progress.of_frame le_rfl id clock) id)
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl rd, fun _ => Or.inl rd⟩
      fin_queued_progress := fun _ _ _ => Or.inl rd
      fin_queued_ready := fun _ _ _ _ _ _ => rd
      unsent_progress := fun _ _ _ _ _ _ => Or.inl rd
      pending_reset_tracked := fun _ => ready
      pending_report_pullable := fun inc active => h.pending_report_pullable inc (hback inc active) }
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, _, bounds⟩ := h.slot_wf
    refine { h.slot_wf with
        closed := fun closed => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four closed).elim
        listener := fun listen => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four listen).elim
        connected := ?_ }
    intro ft
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
      inc, last, matched, generation⟩ := bounds ft
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21.trans nowLe, a22.trans nowLe, a23.trans nowLe, a24.trans nowLe,
      a25, a26, a27, a28, ?_, inc, last, frame inc matched, generation⟩
    exact a29.imp_right fun old => old.trans nowLe
  · intro inc active reopened
    obtain ⟨state, start, saved, pre, prev, found, history, body, bodySeat⟩ :=
      h.reopen_saved_sync inc (hback inc active) reopened
    exact ⟨state, start, saved, pre, prev, found, history,
      TcpLayerTopTimersTickSlot.reopenBody_now_mono body nowLe, by reopen_seat bodySeat⟩
  · intro inc active finite
    obtain ⟨at_, before, floor⟩ := h.rto_floor inc (hback inc active) finite
    exact ⟨at_, before.trans nowLe, floor⟩
  · intro inc active finite
    have kept := persistKept finite
    obtain ⟨at_, before, floor⟩ := h.persist_floor inc (hback inc active)
      (by rw [← kept]; exact finite)
    exact ⟨at_, before.trans nowLe, by rw [kept]; exact floor⟩
  · intro inc active finite
    have kept := persistKept finite
    have old := (h.persist_at_una inc (hback inc active)).clock_mono clock
    exact old (by rw [← kept]; exact finite) |>.imp_right fun ⟨stamps, bound⟩ =>
      ⟨stamps, by rw [kept]; exact bound⟩
  · intro finite
    obtain ⟨eligible, at_, before, bound⟩ := h.idle_positive_and_eligible finite
    exact ⟨eligible, at_, before.trans nowLe, bound⟩
  · intro inc idx rx active received needed unanswered
    obtain ⟨closed, listen, syn, armed⟩ :=
      h.ack_deadline_armed inc idx rx (hback inc active) received needed unanswered
    refine ⟨closed, listen, syn, ?_⟩
    rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
    · exact Or.inl ⟨ack, ready⟩
    · exact Or.inl ⟨ack, ready⟩
    · exact Or.inr (Or.inr timer)

#print axioms slotInv_denied_ack_selected

private theorem offer_fresh_native
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built : output.Built} {len : Usize}
    (now : U64)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) = ok (1#u8, next, built))
    (builtLen : output.Built.length built = ok len) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, { s with
      rows := back (some next), prepared := .Row i, built := built, clock := effNow s now }) := by
  rw [offer_of_not_due mem now mutable notDue]
  exact offer_tail_prepared_row mem s i now row next back built len owes noReset planRun builtLen

#print axioms offer_fresh_native

private theorem plan_row_fresh
    (row : conn.Conn Bf Rn) (key : Std.Array U8 32#usize)
    (stored : output.Built) (now : U64) (plan : output.Plan) (built : output.Built)
    (clock : row.now.val ≤ now.val)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (planned : planOf mem row = ok (.Segment plan))
    (noRestart : NoIdlePlanRestart mem row now plan)
    (fresh : plan.seq < row.send.max →
      ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false)
    (encoded : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now } plan = ok (some built)) :
    plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key stored now =
      ok (1#u8, { row with now := now }, built) := by
  have update : (if now > row.now then ok now else ok row.now) = ok now := by
    split
    · rfl
    · have notEarlier : ¬ row.now.val < now.val := by assumption
      rw [show row.now = now by apply UScalar.eq_of_val_eq; omega]
  change output.Conn.plan _ _ _ _ row = ok (output.Planned.Segment plan) at planned
  unfold plan_row
  simp only [seated, bind_ok, Bool.false_eq_true, ↓reduceIte, planned]
  by_cases hasText : plan.text > 0#u64
  case' pos =>
    obtain ⟨idle, rto, idleRun, rtoRun, notDue⟩ := noRestart hasText
    have idleNotDue : ¬ idle > rto := Nat.not_lt_of_ge notDue
    rw [ite_eq_left hasText, idleRun, bind_ok, rtoRun, bind_ok, ite_eq_right idleNotDue]
  case' neg => rw [ite_eq_right hasText]
  all_goals
    by_cases earlier : plan.seq < row.send.max
    · simp only [earlier, ↓reduceIte, lift, bind_ok, fresh earlier, Bool.false_eq_true, update, encoded]
    · simp only [earlier, ↓reduceIte, update, bind_ok, encoded]

/-- A non-due row preparing fresh output or an ACK updates its clock and
keeps the current connection history until the selected segment goes. -/
theorem offer_fresh_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (plan : output.Plan) (planned : planOf mem row = ok (.Segment plan))
    (noRestart : NoIdlePlanRestart mem row (effNow s now) plan)
    (fresh : plan.seq < row.send.max →
      ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false)
    (built : output.Built) (len : Usize)
    (encoded : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := effNow s now } plan = ok (some built))
    (length : output.Built.length built = ok len) :
    let r := tcpHostForm config.receive_bytes key
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let nextRow : conn.Conn Bf Rn := { row with now := effNow s now }
    let after : Tcp M Bf Rn Rw Ow := { s with
      rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) ∧
    TcpTopRel mem laws config key after (l ++ es) h ∧
    SlotSome mem after i nextRow ∧
    r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r es nextRow after
  have clock : row.now.val ≤ (effNow s now).val := by
    have prior := relation.clock_inv.row_now_le i row slot
    rw [effNow_val]
    exact prior.trans (Nat.le_max_right _ _)
  have planRun :=
    plan_row_fresh mem row s.key s.built (effNow s now) plan built clock seated planned noRestart fresh encoded
  have run : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) :=
    offer_fresh_native mem now mutable notDue owes noReset planRun length
  obtain ⟨steppedRel, atClock, timely⟩ := TcpLayerTopTimersReset.step_clock_rel now relation
  have sameRows : (stepped s now).rows = s.rows := by
    unfold stepped
    split <;> rfl
  have slotAtClock : SlotSome mem (stepped s now) i row := by
    unfold SlotSome
    rw [sameRows]
    exact slot
  have mutableAtClock : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut
      (stepped s now).rows i = ok (some row, back) := by rwa [sameRows]
  obtain ⟨sameCount, readBack⟩ :=
    laws.rows.2.1 (stepped s now).rows i row back mutableAtClock nextRow
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
    refine { clock := (stepped_clock s now).symm
             owed := ?_, owed_start := ?_, owed_len := ?_, key_eq := ?_, turn := ?_
             deferred_mask := ?_, deferred_at := ?_, count := sameCount
             other := ?_, at_row := ?_ }
    all_goals first
      | intro j different
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
        rw [readBack]
        simp only [different, ↓reduceIte]
      | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
        rw [readBack]
        simp
      | unfold after stepped
        split <;> rfl
  have kept := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump steppedRel slotAtClock update
    (by unfold after stepped; split <;> rfl) (by unfold after stepped; split <;> rfl)
    clock (by rw [stepped_clock])
  obtain ⟨count, counted, inside, _⟩ := slotAtClock
  exact ⟨run, kept, ⟨count, update.count.trans counted, inside, update.at_row⟩, atClock, timely⟩

#print axioms offer_fresh_records

/-- A non-due offer that selects an acknowledgment after retransmission denial
writes the real prepared row and keeps the same chosen connection histories.
Only the effective host-clock event is appended; no transmission is credited. -/
theorem offer_denied_ack_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {i : Usize} {row checked : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (plan : output.Plan)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (noRestart : NoIdlePlanRestart mem row (effNow s now) plan)
    (earlier : plan.seq < row.send.max)
    (occupies : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true)
    (denied : arrive.Conn.retransmission_allowed mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row plan.flags (effNow s now) = ok (false, checked))
    (timers : conn.Timers)
    (cleanup : (if row.timers.persist.val ≤ (effNow s now).val ∧ row.timers.persist.val < seq.FAR.val
      then conn.Timers.settle { row.timers with persist := seq.FAR }
      else ok row.timers) = ok timers)
    (ack : output.Plan)
    (selectedAck : output.Conn.plan_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with incarnation.resend := .No, incarnation.timers := timers } = ok (some ack))
    (built : output.Built) (len : Usize)
    (builtAck : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with incarnation.resend := .No, now := effNow s now, incarnation.timers := timers } ack = ok (some built))
    (length : output.Built.length built = ok len) :
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let after := { s with
      rows := back (some { row with incarnation.resend := .No, now := effNow s now, incarnation.timers := timers })
      prepared := .Row i
      built := built
      clock := effNow s now }
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after) ∧
    TcpTopRel mem laws config key after (l ++ es) h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs ∧
    RowsInv mem laws config key after cs (l ++ es) ∧
    NotBeforeInv mem laws after cs (l ++ es) ∧ DueInv mem laws after cs (l ++ es) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  dsimp only
  have rowClock : row.now.val ≤ (effNow s now).val := by
    have bounded := relation.clock_inv.row_now_le i row slot
    rw [effNow_val]
    exact bounded.trans (Nat.le_max_right _ _)
  have clockEq : (if effNow s now > row.now then effNow s now else row.now) = effNow s now := by
    split
    · rfl
    · apply UScalar.eq_of_val_eq
      have : ¬ row.now.val < (effNow s now).val := by assumption
      omega
  obtain ⟨wake, whenReached, whenNotReached, frame, noAck, withAck⟩ :=
    offer_tail_denied_spec mem s i now row row checked back false plan owes noReset seated rfl
      planned noRestart earlier occupies denied
  have timerEq : timers = { row.timers with
      persist := if row.timers.persist.val ≤ (effNow s now).val ∧ row.timers.persist.val < seq.FAR.val
        then seq.FAR else row.timers.persist
      wake := wake } := by
    by_cases hit : row.timers.persist.val ≤ (effNow s now).val ∧ row.timers.persist.val < seq.FAR.val
    · rw [ite_eq_left hit] at cleanup
      obtain ⟨nextWake, settled, value⟩ := TcpLayerTopTimersTickRow.timers_settle_spec
        { row.timers with persist := seq.FAR }
      obtain rfl := TcpLayerScoreboard.ok_inj (cleanup.symm.trans settled)
      have sameWake : nextWake = wake := UScalar.eq_of_val_eq (value.trans (whenReached hit).symm)
      simp only [ite_eq_left hit, sameWake]
    · rw [ite_eq_right hit] at cleanup
      obtain rfl := TcpLayerScoreboard.ok_inj cleanup
      simp only [ite_eq_right hit, whenNotReached hit]
  dsimp only at withAck
  rw [clockEq, ← timerEq] at withAck
  have call := (offer_of_not_due mem now mutable notDue).trans
    ((withAck ack selectedAck).2 built len builtAck length)
  have four : HasFourTuple row.state := by
    unfold output.Conn.plan_ack at selectedAck
    obtain ⟨inactive, classified, selectedAck⟩ := TcpLayerScoreboard.bind_ok_inv selectedAck
    cases state : row.state <;> simp only [state] at classified
    all_goals first
      | trivial
      | obtain rfl := TcpLayerScoreboard.ok_inj classified
        simp at selectedAck
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows, nextNotBefore, nextDue, atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now relation reads rows notBefore due
  have nextSlot : SlotSome mem (stepped s now) i row := by
    unfold SlotSome
    rw [sameRows]
    exact slot
  have nextMutable : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut
      (stepped s now).rows i = ok (some row, back) := by rwa [sameRows]
  let nextRow : conn.Conn Bf Rn := { row with incarnation.resend := .No, now := effNow s now, incarnation.timers := timers }
  let after : Tcp M Bf Rn Rw Ow := { s with
    rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMutable nextRow
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
    refine { clock := nextClock.symm
             owed := ?_
             owed_start := ?_
             owed_len := ?_
             key_eq := ?_
             turn := ?_
             deferred_mask := ?_
             deferred_at := ?_
             count := sameCount
             other := ?_
             at_row := ?_ }
    all_goals first
      | intro j different
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) j = _
        rw [readBack]; simp only [different, ↓reduceIte]
      | change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some nextRow)) i = _
        rw [readBack]; simp
      | unfold after stepped; split <;> rfl
  have reportsForward : (stepped s now).reports_owed = true → after.reports_owed = true := by
    unfold after stepped
    split <;> exact id
  have adviceForward : (stepped s now).advice_owed = true → after.advice_owed = true := by
    unfold after stepped
    split <;> exact id
  have newSlot (invariant : SlotInv laws config key cs (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) (stepped s now).clock
      (stepped s now).reports_owed (stepped s now).advice_owed i row) :
      SlotInv laws config key cs (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) after.clock after.reports_owed after.advice_owed i nextRow := by
    have transported := slotInv_denied_ack_selected mem invariant owes four (effNow s now) wake
      (by rw [nextClock]) whenReached whenNotReached
    dsimp only at transported
    rw [clockEq, ← timerEq] at transported
    exact TcpLayerTopTimersTickFrame.slotInv_host transported rfl reportsForward adviceForward
  obtain ⟨rel', rows', notBefore', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records
      (hdtw := fun _ h _ _ => TcpLayerTopInv.DeferredTwLive.frame h rfl
        (by show timers.time_wait = row.timers.time_wait; rw [timerEq]) rfl)
      nextRel nextReads nextRows nextNotBefore
      nextDue nextSlot update reportsForward adviceForward rfl rfl rfl rfl rfl rfl rfl rfl
      (fun inc matched => by
        dsimp only [nextRow]
        rw [timerEq]
        exact row_matches_planner_writeback mem matched row.owes .No _ _ wake rowClock (.inr rfl))
      newSlot
  exact ⟨call, rel', nextReads, rows', notBefore', due', atClock, timely⟩

#print axioms offer_denied_ack_records

/-- The actual held planner result is written back with no output, retaining the
builder and host report/advice state at the selected effective clock. -/
theorem offer_tail_held_spec
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (seats : Bool)
    (owes : initial.owes = true) (noReset : initial.reset = conn.Reset.None)
    (syn : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial = ok seats)
    (selected : (if seats then seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key (effNow s now) else ok initial) = ok row)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Held)
    {heldRow : conn.Conn Bf Rn}
    (holding : output.Conn.hold mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } (effNow s now) = ok heldRow) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back =
      ok (none, { s with rows := back (some heldRow), clock := effNow s now }) := by
  have planner : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key s.built (effNow s now) =
        ok (0#u8, heldRow, s.built) := by
    unfold plan_row
    rw [syn, bind_ok, selected, bind_ok, planned, bind_ok, holding, bind_ok]
  have sameRow : ({ initial with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = initial := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planner ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planner ⊢
    rw [planner]
    simp [offerReplan, PLAN_AGAIN, bind_ok, uncurry_apply_pair, ↓reduceIte]

/-- Existing hold timer facts carried through the actual no-output offer writer. -/
theorem offer_tail_held_timers_spec
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (seats : Bool)
    (owes : initial.owes = true) (noReset : initial.reset = conn.Reset.None)
    (syn : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial = ok seats)
    (selected : (if seats then seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key (effNow s now) else ok initial) = ok row)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Held)
    (previousFloor : row.timers.persist ≠ seq.FAR →
      ∃ armedAt, armedAt ≤ (effNow s now).val ∧
        min (armedAt + 1) seq.FAR.val ≤ row.timers.persist.val)
    (retransmitFloor : row.ecn.timer_hold = true → row.timers.retransmit ≠ seq.FAR →
      ∃ armedAt, armedAt ≤ (effNow s now).val ∧
        min (armedAt + 1) seq.FAR.val ≤ row.timers.retransmit.val)
    (rtoPositive : 1 ≤ row.rtt.rto.val)
    (cursor : row.send.una.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val) :
    ∃ persist wake : U64,
      output.Conn.hold mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } (effNow s now) =
        ok { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } ∧
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min persist.val row.timers.idle.val))) ∧
      (persist ≠ seq.FAR → ∃ armedAt, armedAt ≤ (effNow s now).val ∧
        min (armedAt + 1) seq.FAR.val ≤ persist.val) ∧
      (row.send.max = row.send.una ∧
        0 < row.send_buffer.len.val - (row.send.next.val - row.send.una.val) ∧
        ¬ TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row →
        persist ≠ seq.FAR ∨ (row.ecn.timer_hold = true ∧ row.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ (effNow s now).val + max 1000 row.rtt.rto.val) ∧
      offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (none,
        { s with
          rows := back (some { row with
            owes := false,
            incarnation.timers := { row.timers with persist := persist, wake := wake } }),
          clock := effNow s now }) ∧
      (persist ≠ seq.FAR → row.send.max ≠ row.send.una →
        row.agreed.stamps = .On ∧
        persist = core.num.U64.saturating_add (effNow s now) 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } = ok room ∧
          (room = 0#u64 ∨ room < row.agreed.send_mss)) ∧
      PersistWake (effNow s now)
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } ∧
      (∀ (lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst)
        {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg},
        RowMatchesInc lwB lwE l nm row inc →
        RowMatchesInc lwB lwE l nm
          { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } inc) := by
  obtain ⟨persist, wake, holding, settled, floor, armed, timestamp⟩ :=
    TcpLayerTopTimersEmitRow.hold_spec_with_timestamp_wake mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } (effNow s now)
      previousFloor retransmitFloor rtoPositive
  refine ⟨persist, wake, holding, settled, floor, armed,
    offer_tail_held_spec mem s at_ now initial row back seats owes noReset syn selected planned holding,
    timestamp, ?_, ?_⟩
  · intro finite
    by_cases una : row.send.next = row.send.una
    · exact Or.inl una
    · have flight : row.send.max ≠ row.send.una := fun same => una (UScalar.eq_of_val_eq (by
        have := congrArg UScalar.val same; omega))
      obtain ⟨stamps, retry, _⟩ := timestamp finite flight
      refine Or.inr ⟨stamps, ?_⟩
      change persist.val ≤ (effNow s now).val + 1
      rw [retry, TcpLayerTopTimersTickRow.u64_sat_add_val]
      exact Nat.min_le_left _ _
  · intro lwB lwE l nm inc matched
    exact row_matches_planner_writeback mem matched false row.resend row.now persist wake (Nat.le_refl _)
      (.inl rfl)

/-- The actual held-row write cannot have a queued empty FIN: Held requires
buffered data, which the hold operation preserves. -/
theorem held_fin_queued_ready
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (held : planOf mem row = ok output.Planned.Held) (persist wake : U64) :
    let after := { row with
      owes := false
      incarnation.timers := { row.timers with persist := persist, wake := wake } }
    ∀ inc, ActiveAt laws cs l i after inc →
      after.send.fin = conn.Fin.Queued → after.send.una = after.send.max →
      after.send_buffer.len = 0#usize → after.ecn.timer_hold = false → RowReadyOrDeferred after := by
  dsimp only
  intro inc active queued same empty _
  have positive := TcpLayerTopTimersPlan.plan_held_buffer_positive mem laws config key rows slot held
  rw [empty] at positive
  exact (Nat.lt_irrefl 0 positive).elim

#print axioms held_fin_queued_ready

#print axioms offer_tail_held_spec
#print axioms offer_tail_held_timers_spec

/-- `Tcp.settle_listen` changes only the rows, keeps their count and every row but the
one at `at_`, and either leaves that row as it was or closes it with `close_row`. -/
theorem settle_listen_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (b : Bool)
    (h : Tcp.settle_listen mem s at_ = ok (b, s1)) :
    s1 = { s with rows := s1.rows } ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    (mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ ∨
      ∃ r0 r1, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r0) ∧
        arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst r0 = ok r1 ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some r1)) := by
  unfold Tcp.settle_listen at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl, fun _ _ => rfl, Or.inl rfl⟩
  | some row =>
    obtain ⟨bc, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨o1, back1⟩, hmut1, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o1 with
      | none =>
        have hbn : back1 none = s.rows := hRows.2.2.2 s.rows at_ back1 hmut1
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨rfl, ?_, fun j _ => ?_, Or.inl ?_⟩ <;> simp only [hbn]
      | some row1 =>
        obtain ⟨row2, hcl, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row1 back1 hmut1 row2
        obtain ⟨o', back', hr', hm'⟩ := hRows.1 s.rows at_
        rw [hmut1] at hm'
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hm')
        refine ⟨rfl, hc1, fun j hj => ?_, Or.inr ⟨row1, row2, hr', hcl, ?_⟩⟩
        · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row2)) j = _
          rw [hread1 j]; simp [hj]
        · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back1 (some row2)) at_ = _
          rw [hread1 at_]; simp
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, fun _ _ => rfl, Or.inl rfl⟩

/-- The host state `Tcp.offer_after_tick` hands its tail: the ticked row written back at
`at_`, the clock at `eff`, the report and advice flags, and `settle_listen` when the
row went from SYN-RECEIVED back to LISTEN. Its rows keep their count and every row but
the one at `at_`, the row at `at_` is still there, and the other host fields are kept. -/
private theorem offer_after_tick_self1
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (eff : U64) (row row1 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (relisten b b1 : Bool) (self1 : Tcp M Bf Rn Rw Ow)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hself1 : (if relisten then do
        let (_, self2) ← Tcp.settle_listen mem
          { s with rows := back (some row1), reports_owed := b, advice_owed := b1, clock := eff } at_
        ok self2
      else ok { s with rows := back (some row1), reports_owed := b, advice_owed := b1, clock := eff })
      = ok self1) :
    self1.clock = eff ∧ self1.owed_len = s.owed_len ∧ self1.deferred_mask = s.deferred_mask ∧
    self1.deferred_at = s.deferred_at ∧ self1.turn = s.turn ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count self1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows at_ = ok (some r) := by
  obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut row1
  have hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) at_ =
      ok (some row1) := by rw [hread1 at_]; simp
  split at hself1
  · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
    simp only [uncurry_apply_pair] at hself1
    obtain rfl := ok_inj hself1
    obtain ⟨hs2, hc2, hrest2, hat2⟩ := settle_listen_facts mem hRows _ _ at_ _ hset
    rw [hs2]
    refine ⟨rfl, rfl, rfl, rfl, rfl, by rw [hc2]; exact hc1, fun j hj => ?_, ?_⟩
    · rw [hrest2 j hj]
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) j = _
      rw [hread1 j]; simp [hj]
    · rcases hat2 with hsame | ⟨r0, r1, _, _, hr1⟩
      · exact ⟨row1, by rw [hsame]; exact hat⟩
      · exact ⟨r1, hr1⟩
  · obtain rfl := ok_inj hself1
    refine ⟨rfl, rfl, rfl, rfl, rfl, hc1, fun j hj => ?_, row1, hat⟩
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) j = _
    rw [hread1 j]; simp [hj]

/-- A due nondeferred row reaches the existing planner from the state
returned by the checked arrival tick, including the relisten writeback. -/
theorem offer_after_tick_of_row_tick
    {s ticked : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now eff : U64}
    {row row1 planned : conn.Conn Bf Rn} {closed : Bool}
    {back planBack : Option (conn.Conn Bf Rn) → Rw}
    (rowsLawful : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (wake : (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (eff = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff = ok row1)
    (tickedRun : Tcp.tick_row_for_take mem { s with clock := eff } at_ eff = ok (closed, ticked))
    (next : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut ticked.rows at_ =
      ok (some planned, planBack)) :
    Tcp.offer_after_tick mem s at_ (TcpLayerStepClock.clockAt now) eff = offerTail mem ticked at_ (TcpLayerStepClock.clockAt now) planned planBack := by
  let initial : Tcp M Bf Rn Rw Ow := { s with clock := eff, rows := back (some row1) }
  let relisten := TcpLayerTopTimersTickTake.backToListen row.state row1.state
  have bumped : TcpLayerTopTimersTickTake.TickRun
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row eff row1 := by
    unfold TcpLayerTopTimersTickTake.TickRun
    rw [ite_eq_left wake]
    exact (TcpLayerTopTimersTickHost.output_tick_bumped
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row eff).trans run
  have taken := TcpLayerTopTimersTickTake.tick_row_for_take_spec
    mem { s with clock := eff } at_ eff row row1 back read bumped
  rw [tickedRun] at taken
  change ok (closed, ticked) = (if relisten then do
      let (answer, settled) ← Tcp.settle_listen mem initial at_
      ok (answer, TcpLayerTopTimersTickTake.raiseFlags row1 settled)
    else ok (TcpLayerTopTimersTickTake.stateClosed row1.state,
      TcpLayerTopTimersTickTake.raiseFlags row1 initial)) at taken
  have stateBeforePlan :
      (if relisten then do
        let (_, settled) ← Tcp.settle_listen mem (TcpLayerTopTimersTickTake.raiseFlags row1 initial) at_
        ok settled
      else ok (TcpLayerTopTimersTickTake.raiseFlags row1 initial)) = ok ticked := by
    cases h : relisten
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at taken ⊢
      rw [(Prod.mk.inj (ok_inj taken)).2]
    · simp only [h, ↓reduceIte] at taken ⊢
      obtain ⟨⟨answer, settled⟩, called, same⟩ := bind_ok_inv taken.symm
      have raised := TcpLayerTopHandshakeSynRecvSettle.settle_listen_report_advice
        (reports := row1.reports.pending || initial.reports_owed)
        (advice := row1.retrans.negative_advice_owed || initial.advice_owed) called
      obtain ⟨frame, _, _, _⟩ := settle_listen_facts mem rowsLawful initial settled at_ answer called
      have keptReports := congrArg (fun state : Tcp M Bf Rn Rw Ow => state.reports_owed) frame
      have keptAdvice := congrArg (fun state : Tcp M Bf Rn Rw Ow => state.advice_owed) frame
      dsimp only at keptReports keptAdvice
      have raisedRun : Tcp.settle_listen mem (TcpLayerTopTimersTickTake.raiseFlags row1 initial) at_ =
          ok (answer, TcpLayerTopTimersTickTake.raiseFlags row1 settled) := by
        simpa only [TcpLayerTopTimersTickTake.raiseFlags, keptReports, keptAdvice] using raised
      rw [raisedRun, bind_ok]
      exact congrArg ok (Prod.mk.inj (ok_inj same)).2
  have spec := TcpLayerTopTimersTickRto.tick_if_not_deferred_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff (fun _ => ⟨row1, run⟩)
  obtain ⟨after, afterRun, deferredRun⟩ := spec.2 ready
  rw [run] at afterRun
  obtain rfl := ok_inj afterRun
  have deferredEq : tick_if_not_deferred mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff =
        ok ((row1.reports.pending, row1.retrans.negative_advice_owed, relisten), row1) := by
    by_cases syn : row.state = .SynReceived
    · by_cases listen : row1.state = .Listen <;>
        simpa [relisten, TcpLayerTopTimersTickTake.backToListen, syn, listen] using deferredRun
    · simpa [relisten, TcpLayerTopTimersTickTake.backToListen, syn] using deferredRun
  unfold Tcp.offer_after_tick
  rw [read, bind_ok]
  simp only [uncurry_apply_pair, deferredEq, bind_ok]
  cases hr : row1.reports.pending <;> cases ha : row1.retrans.negative_advice_owed <;>
    simp only [initial, TcpLayerTopTimersTickTake.raiseFlags, hr, ha, Bool.false_or, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at stateBeforePlan ⊢ <;>
    rw [stateBeforePlan, bind_ok, next, bind_ok] <;> rfl

#print axioms offer_after_tick_of_row_tick

/-- A deferred due row reaches the planner at the effective clock with the
same row and host flags, without a timer event or return to LISTEN. -/
theorem offer_after_tick_of_deferred_row
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now eff : U64} {row : conn.Conn Bf Rn}
    {back planBack : Option (conn.Conn Bf Rn) → Rw}
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (deferred : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (next : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some row)) at_ =
      ok (some row, planBack)) :
    Tcp.offer_after_tick mem s at_ (TcpLayerStepClock.clockAt now) eff =
      offerTail mem { s with rows := back (some row), clock := eff } at_ (TcpLayerStepClock.clockAt now) row planBack := by
  have skipped := (TcpLayerTopTimersTickRto.tick_if_not_deferred_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff (fun active => (deferred active).elim)).1 deferred
  unfold Tcp.offer_after_tick
  rw [read, bind_ok]
  simp only [uncurry_apply_pair, skipped, bind_ok, Bool.false_eq_true, ↓reduceIte, next]
  rfl

#print axioms offer_after_tick_of_deferred_row

/-- `Tcp.offer_after_tick` on a present row, returning `none`: the clock ends between
`eff` and `max eff now`, host metadata is untouched, and only the row at `at_` may change. -/
theorem offer_after_tick_none_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64)
    (hpres : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r))
    (h : Tcp.offer_after_tick mem s at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    eff.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max eff.val (callTime now) ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    s1.turn = s.turn ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  obtain ⟨r, hr⟩ := hpres
  rw [hr] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨t, b⟩, ht, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have htb : t = back0 (some row1) := by
    split at ht <;> exact (Prod.mk.inj (ok_inj ht)).1.symm
  subst htb
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
  obtain ⟨hclk1, hown1, hdm1, hda1, hturn1, hc1, hrest1, r1, hr1⟩ :=
    offer_after_tick_self1 mem hRows s at_ eff r row1 back0 relisten b b1 self1 hmut0 hself1
  obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 self1.rows at_
  rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr1] at hrow1; obtain rfl := ok_inj hrow1
  obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH, _⟩ :=
    offer_tail_none mem hRows self1 s1 at_ now r1 back1 hmut1 h
  rw [hclk1] at hA hB
  exact ⟨hA, hB, hC.trans hown1, hD.trans hdm1, hE.trans hda1, hF.trans hturn1, hG.trans hc1,
    fun j hj => (hH j hj).trans (hrest1 j hj)⟩

/-- `Tcp.offer_after_tick` on a present row, returning `some len`. -/
theorem offer_after_tick_some_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (len : Usize)
    (hpres : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some r))
    (h : Tcp.offer_after_tick mem s at_ now eff = ok (some len, s1)) :
    eff.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row))) := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  obtain ⟨r, hr⟩ := hpres
  rw [hr] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨t, b⟩, ht, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have htb : t = back0 (some row1) := by
    split at ht <;> exact (Prod.mk.inj (ok_inj ht)).1.symm
  subst htb
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
  obtain ⟨hclk1, -, -, -, -, hc1, -, r1, hr1⟩ :=
    offer_after_tick_self1 mem hRows s at_ eff r row1 back0 relisten b b1 self1 hmut0 hself1
  obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 self1.rows at_
  rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr1] at hrow1; obtain rfl := ok_inj hrow1
  obtain ⟨hA, hB, hC⟩ := offer_tail_some mem hRows self1 s1 at_ now len r1 back1 hmut1 h
  rw [hclk1] at hA
  exact ⟨hA, hB.trans hc1, hC⟩

/-- Structural facts for `Tcp.offer` returning `none`: clock is monotonic and bounded by
`max s.clock now`, host metadata and other rows are untouched, and if `at_` holds a row
whose wake timer is `< FAR` and `≤ max s.clock now`, the clock advances to `max s.clock now`. -/
theorem offer_none_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max s.clock.val (callTime now) ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    s1.turn = s.turn ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    (∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) →
      row.timers.wake.val < seq.FAR.val →
      row.timers.wake.val ≤ max s.clock.val (callTime now) →
      max s.clock.val (callTime now) ≤ s1.clock.val) := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hs⟩; subst hs
    refine ⟨le_refl _, Nat.le_max_left _ _, rfl, rfl, rfl, rfl,
      by rw [hbn], fun j _ => by rw [hbn],
      fun row hrow => by rw [hrow0] at hrow; cases ok_inj hrow⟩
  | some row =>
    have hrow_eq : ∀ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row') →
        row' = row := fun row' hrow' => by
      rw [hrow0] at hrow'; exact (Option.some.inj (ok_inj hrow')).symm
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heffv : eff.val = max s.clock.val (callTime now) := by
        split at heff
        · rename_i hlt; obtain rfl := ok_inj heff; have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
        · rename_i hlt; obtain rfl := ok_inj heff; have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
      by_cases hle : row.timers.wake.val ≤ eff.val
      · have hle' : row.timers.wake <= eff := hle
        simp only [hle', ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        have hpres : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row
            (back0 (some row)) at_ = ok (some r) := ⟨row, by rw [hread0 at_]; simp⟩
        obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩ :=
          offer_after_tick_none_facts mem hRows _ s1 at_ now eff hpres h
        refine ⟨by omega, by omega, hC, hD, hE, hF, hG.trans hc0, fun j hj => ?_,
          fun _ _ _ _ => by omega⟩
        rw [hH j hj]
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _
        rw [hread0 j]; simp [hj]
      · have hle' : ¬ (row.timers.wake <= eff) := hle
        simp only [hle', ↓reduceIte] at h
        obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH, _⟩ :=
          offer_tail_none mem hRows s s1 at_ now row back0 hmut0 h
        refine ⟨hA, hB, hC, hD, hE, hF, hG, hH, fun row' hrow' _ h2 => ?_⟩
        obtain rfl := hrow_eq row' hrow'
        omega
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH, _⟩ :=
        offer_tail_none mem hRows s s1 at_ now row back0 hmut0 h
      refine ⟨hA, hB, hC, hD, hE, hF, hG, hH, fun row' hrow' h1 _ => ?_⟩
      obtain rfl := hrow_eq row' hrow'
      exact (hwf (TcpLayerTier1.offerWakeActive_of_finite h1)).elim

/-- Structural facts for `Tcp.offer` returning `some len`. -/
theorem offer_some_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ now = ok (some len, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
    (s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row))) := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heffv : s.clock.val ≤ eff.val := by
        split at heff
        · obtain rfl := ok_inj heff; exact le_refl _
        · rename_i hlt; obtain rfl := ok_inj heff; have : ¬ now.val < s.clock.val := hlt; omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        have hpres : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row
            (back0 (some row)) at_ = ok (some r) := ⟨row, by rw [hread0 at_]; simp⟩
        obtain ⟨hA, hB, hC⟩ := offer_after_tick_some_facts mem hRows _ s1 at_ now eff len hpres h
        exact ⟨by change eff.val ≤ s1.clock.val at hA; omega, hB.trans hc0, hC⟩
      · simp only [hle, ↓reduceIte] at h
        exact offer_tail_some mem hRows s s1 at_ now len row back0 hmut0 h
    · simp only [hwf, ↓reduceIte] at h
      exact offer_tail_some mem hRows s s1 at_ now len row back0 hmut0 h

/-- Structural facts for `Tcp.choose_rows_cold_loop`. -/
theorem choose_rows_cold_loop_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      s.clock.val ≤ s1.clock.val ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ p, o = some p → ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows p.1 = ok (some row)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel hloop
    rw [Tcp.choose_rows_cold_loop] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨le_refl _, rfl, fun _ hc => by cases hc⟩
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hloop
    rw [Tcp.choose_rows_cold_loop] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | none =>
        obtain ⟨hclk2, _, _, _, _, _, hcnt2, _, _⟩ := offer_none_facts mem hRows s s2 at_ now hoff
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
        split at hloop
        · obtain ⟨hclk3, hcnt3, hp3⟩ := ih s2 s1 now count 0#usize seen1 o (by omega) hloop
          exact ⟨le_trans hclk2 hclk3, hcnt3.trans hcnt2, hp3⟩
        · obtain ⟨hclk3, hcnt3, hp3⟩ := ih s2 s1 now count at1 seen1 o (by omega) hloop
          exact ⟨le_trans hclk2 hclk3, hcnt3.trans hcnt2, hp3⟩
      | some len =>
        obtain ⟨hclk2, hcnt2, hprep2⟩ := offer_some_facts mem hRows s s2 at_ (TcpLayerStepClock.clockAt now) len hoff
        cases hp : s2.prepared with
        | Nothing =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨hclk2, hcnt2, fun _ hc => by cases hc⟩
        | Reset =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨hclk2, hcnt2, fun _ hc => by cases hc⟩
        | Row ridx =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          refine ⟨hclk2, hcnt2, fun p hpeq => ?_⟩
          obtain rfl := Option.some.inj hpeq
          rcases hprep2 with hres | ⟨hrow_eq, row, hrow⟩
          · rw [hp] at hres; cases hres
          · rw [hp] at hrow_eq; cases hrow_eq; exact ⟨row, hrow⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, rfl, fun _ hc => by cases hc⟩

private theorem cycDist_step (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist
  split at hat1
  · subst hat1; split <;> split <;> omega
  · subst hat1; split <;> split <;> omega

/-- Complete structural + cyclic wake-hit specification for `Tcp.choose_len_loop0`. -/
theorem choose_len_loop0_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize) (o : Option Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s') →
      s.clock.val ≤ s'.clock.val ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ len, o = some len →
        s'.prepared = Prepared.Reset ∨
        ∃ ridx row, s'.prepared = Prepared.Row ridx ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows ridx = ok (some row)) ∧
      (o = none →
        s'.clock.val ≤ max s.clock.val (callTime now) ∧
        s'.owed_len = s.owed_len ∧
        s'.deferred_mask = s.deferred_mask ∧
        s'.deferred_at = s.deferred_at ∧
        (at_.val < count.val → ∀ j0 row0, j0.val < count.val →
          cycDist count.val at_.val j0.val < count.val - seen.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j0 = ok (some row0) →
          row0.timers.wake.val < seq.FAR.val →
          row0.timers.wake.val ≤ max s.clock.val (callTime now) →
          max s.clock.val (callTime now) ≤ s'.clock.val)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' now count at_ seen o hfuel hloop
    rw [Tcp.choose_len_loop0] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    rcases Prod.mk.inj (ok_inj hloop) with ⟨ho, hs⟩; subst ho; subst hs
    exact ⟨le_refl _, rfl, (fun _ hc => by cases hc),
      fun _ => ⟨Nat.le_max_left _ _, rfl, rfl, rfl, fun _ _ _ _ hlt => by omega⟩⟩
  | succ fuel ih =>
    intro s s' now count at_ seen o hfuel hloop
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s1⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len =>
        rcases Prod.mk.inj (ok_inj hloop) with ⟨ho, hs⟩; subst ho; subst hs
        obtain ⟨hclk1, hcnt1, hprep1⟩ := offer_some_facts mem hRows s s1 at_ (TcpLayerStepClock.clockAt now) len hoff
        refine ⟨hclk1, hcnt1, fun _ _ => ?_, fun hc => by cases hc⟩
        rcases hprep1 with hres | ⟨hrow_eq, row, hrow⟩
        · exact Or.inl hres
        · exact Or.inr ⟨at_, row, hrow_eq, hrow⟩
      | none =>
        obtain ⟨hclk1, hclk1_le, how1, hdm1, hda1, _, hcnt1, hother1, hhit1⟩ :=
          offer_none_facts mem hRows s s1 at_ now hoff
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_len_loop0 mem s1 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s') := by
          dsimp [nextAt]; split at hloop
          · rename_i he; simp only [he, ↓reduceIte]; exact hloop
          · rename_i he; simp only [he, ↓reduceIte]; exact hloop
        obtain ⟨hclk2, hcnt2, hsome2, hnone2⟩ := ih s1 s' now count nextAt seen1 o (by omega) hloop'
        have hmax_eq : max s1.clock.val (callTime now) = max s.clock.val (callTime now) := by omega
        refine ⟨le_trans hclk1 hclk2, hcnt2.trans hcnt1, hsome2, fun ho => ?_⟩
        obtain ⟨hclk2_le, how2, hdm2, hda2, hhit2⟩ := hnone2 ho
        refine ⟨by omega, how2.trans how1, hdm2.trans hdm1, hda2.trans hda1, ?_⟩
        intro hat_lt j0 row0 hj0 hdist hrow0 hwf hwk
        by_cases hj : j0.val = at_.val
        · have hjeq : j0 = at_ := UScalar.eq_of_val_eq hj
          subst hjeq
          have := hhit1 row0 hrow0 hwf hwk
          omega
        · have hne : j0 ≠ at_ := fun heq => hj (congrArg UScalar.val heq)
          have hnextv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
            dsimp [nextAt]; split
            · rename_i heq; have h1 : at_.val + 1 = count.val := by
                have := congrArg UScalar.val heq; omega
              simp [h1]
            · rename_i hne1
              have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
              simp [h1, hat1v]
          obtain ⟨hnext_lt, hdist_step⟩ := cycDist_step count.val at_.val nextAt.val j0.val
            hat_lt hj0 hj hnextv
          have hrow0' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j0 = ok (some row0) := by
            rw [hother1 j0 hne]; exact hrow0
          have := hhit2 hnext_lt j0 row0 hj0 (by omega) hrow0' hwf (by omega)
          omega
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      rcases Prod.mk.inj (ok_inj hloop) with ⟨ho, hs⟩; subst ho; subst hs
      exact ⟨le_refl _, rfl, (fun _ hc => by cases hc),
        fun _ => ⟨Nat.le_max_left _ _, rfl, rfl, rfl, fun _ _ _ _ hlt => by omega⟩⟩

/-- The two generated cyclic row walks run the same operations, including
early output, checked cursor additions and the final prepared marker. -/
theorem choose_len_loop1_eq_loop0 (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (count at_ seen : Usize) :
    Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at_ seen =
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen := by
  suffices equal : ∀ (fuel : Nat) (s : Tcp M Bf Rn Rw Ow) (now : U64)
      (count at_ seen : Usize), count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at_ seen =
        Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen by
    exact equal (count.val - seen.val) s now count at_ seen (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro s now count at_ seen remaining
    have done : ¬ seen < count := by change ¬ seen.val < count.val; omega
    rw [Tcp.choose_len_loop1, Tcp.choose_len_loop0]
    simp only [done, ↓reduceIte]
  | succ fuel ih =>
    intro s now count at_ seen remaining
    rw [Tcp.choose_len_loop1, Tcp.choose_len_loop0]
    by_cases inside : seen < count
    · simp only [inside, ↓reduceIte]
      apply congrArg (fun next => Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) >>= next)
      funext result
      obtain ⟨output, after⟩ := result
      simp only [uncurry_apply_pair]
      cases output with
      | some length => rfl
      | none =>
        obtain ⟨seen1, added, value⟩ :=
          ok_of_spec (UScalar.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
        simp only [added, Std.bind_ok]
        apply congrArg (fun next => (at_ + 1#usize) >>= next)
        funext at1
        split <;> exact ih after now count _ seen1 (by scalar_tac)
    · simp only [inside, ↓reduceIte]

#print axioms choose_len_loop1_eq_loop0

/-- Complete structural + cyclic wake-hit specification for `Tcp.choose_len_loop1`. -/
theorem choose_len_loop1_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize) (o : Option Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s') →
      s.clock.val ≤ s'.clock.val ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ len, o = some len →
        s'.prepared = Prepared.Reset ∨
        ∃ ridx row, s'.prepared = Prepared.Row ridx ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows ridx = ok (some row)) ∧
      (o = none →
        s'.clock.val ≤ max s.clock.val (callTime now) ∧
        s'.owed_len = s.owed_len ∧
        s'.deferred_mask = s.deferred_mask ∧
        s'.deferred_at = s.deferred_at ∧
        (at_.val < count.val → ∀ j0 row0, j0.val < count.val →
          cycDist count.val at_.val j0.val < count.val - seen.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j0 = ok (some row0) →
          row0.timers.wake.val < seq.FAR.val →
          row0.timers.wake.val ≤ max s.clock.val (callTime now) →
          max s.clock.val (callTime now) ≤ s'.clock.val)) := by
  intro fuel s final now count at_ seen o remaining run
  rw [choose_len_loop1_eq_loop0 mem s now count at_ seen] at run
  exact choose_len_loop0_facts mem hRows fuel s final now count at_ seen o remaining run

#print axioms choose_len_loop1_facts

/-- Complete structural facts for `Tcp.choose_len`. -/
theorem choose_len_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (o : Option Usize) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hcl : Tcp.choose_len mem s now = ok (o, s')) :
    s.clock.val ≤ s'.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows = ok count ∧
    (∀ len, o = some len →
      s'.prepared = Prepared.Reset ∨
      ∃ ridx row, s'.prepared = Prepared.Row ridx ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows ridx = ok (some row)) ∧
    (o = none →
      s'.clock.val ≤ max s.clock.val (callTime now) ∧
      s'.owed_len = 0#usize ∧
      (s'.deferred_mask ≠ 0#u8 →
        s'.clock.val = max s.clock.val (callTime now) ∧ s'.deferred_at = s'.clock) ∧
      (s.deferred_mask ≠ 0#u8 → s'.clock.val = max s.clock.val (callTime now)) ∧
      (s.owed_len = 0#usize → s.deferred_mask = 0#u8 →
        ∀ j0 row0, j0.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j0 = ok (some row0) →
          row0.timers.wake.val < seq.FAR.val →
          row0.timers.wake.val ≤ max s.clock.val (callTime now) →
          max s.clock.val (callTime now) ≤ s'.clock.val)) := by
  unfold Tcp.choose_len at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    have hst_clk : (stepped s now).clock.val = max (callTime now) s.clock.val := by
      rw [stepped_clock, effNow_val]
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have hst_owed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hst_dm : (stepped s now).deferred_mask = s.deferred_mask := by unfold stepped; split <;> rfl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_fields : s2.clock = effNow s now ∧ s2.owed_len = s.owed_len ∧
        (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok count := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte] at hs2
        obtain ⟨h1, h2, h3, h4⟩ := maybe_clear_deferred_fields mem hRows (stepped s now) s2
          (effNow s now) count (by rw [hst_rows]; exact hcnt) hs2
        exact ⟨h1.trans (stepped_clock s now), h2.trans hst_owed, fun hn => (h3 hn).1, h4⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        have hdm0 : (stepped s now).deferred_mask = 0#u8 := by
          have : ¬ ((stepped s now).deferred_mask ≠ 0#u8) := fun h => hdm (bne_iff_ne.mpr h)
          exact Classical.not_not.mp this
        exact ⟨stepped_clock s now, hst_owed, fun hn => absurd hdm0 hn, by rw [hst_rows]; exact hcnt⟩
    obtain ⟨hs2_clk, hs2_owed, hs2_da, hs2_cnt⟩ := hs2_fields
    have hs2_clkv : s2.clock.val = max (callTime now) s.clock.val := by rw [hs2_clk, effNow_val]
    by_cases how : s2.owed_len.val > 0
    · have how' : s2.owed_len > 0#usize := how
      simp only [how', ↓reduceIte] at hcl
      simp only [lift, bind_ok] at hcl
      by_cases hdo : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · simp only [hdo, ↓reduceIte] at hcl
        obtain ⟨⟨oc, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        unfold Tcp.choose_rows_cold at hcold
        rw [hs2_cnt, bind_ok] at hcold
        obtain ⟨at0, _, hcold⟩ := bind_ok_inv hcold
        obtain ⟨hclk3, hcnt3, hp3⟩ := choose_rows_cold_loop_facts mem hRows count.val s2 s3
          (effNow s now) count at0 0#usize oc (by simp)
          (by
            have hlt := TcpLayerStepClock.effNow_lt_far s now hfar
            have hmax : U64.max = 18446744073709551615 := U64.max_eq
            have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
            rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hcold)
        cases oc with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
          cases hts : o1.ts_present with
          | false =>
            simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            exact ⟨by change s.clock.val ≤ s3.clock.val; omega,
              by rw [hcnt3, hs2_cnt],
              fun _ _ => Or.inl rfl, (fun hc => by cases hc)⟩
          | true =>
            simp only [hts, ↓reduceIte] at hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            exact ⟨by change s.clock.val ≤ s3.clock.val; omega,
              by rw [hcnt3, hs2_cnt],
              fun _ _ => Or.inl rfl, (fun hc => by cases hc)⟩
        | some p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          obtain ⟨row, hrow⟩ := hp3 p rfl
          exact ⟨by change s.clock.val ≤ s3.clock.val; omega,
            by rw [hcnt3, hs2_cnt],
            fun _ _ => Or.inr ⟨p.1, row, rfl, hrow⟩, (fun hc => by cases hc)⟩
      · have hdo_f : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = false := Bool.eq_false_iff.mpr hdo
        simp only [hdo_f, Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        cases hts : o1.ts_present with
        | false =>
          simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          exact ⟨by change s.clock.val ≤ s2.clock.val; omega, hs2_cnt,
            fun _ _ => Or.inl rfl, fun hc => by cases hc⟩
        | true =>
          simp only [hts, ↓reduceIte] at hcl
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          exact ⟨by change s.clock.val ≤ s2.clock.val; omega, hs2_cnt,
            fun _ _ => Or.inl rfl, fun hc => by cases hc⟩
    · have how' : ¬ (s2.owed_len > 0#usize) := how
      have hs2_owed0 : s2.owed_len = 0#usize := UScalar.eq_of_val_eq (by change s2.owed_len.val = 0; omega)
      simp only [how', ↓reduceIte, hs2_cnt, bind_ok] at hcl
      obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
      obtain ⟨hclk3, hcnt3, hsome3, hnone3⟩ := choose_len_loop0_facts mem hRows count.val s2 s'
        now count at0 0#usize o (by simp) hcl
      refine ⟨by omega, hcnt3.trans hs2_cnt, hsome3, fun ho => ?_⟩
      obtain ⟨hclk3_le, how3, hdm3, hda3, _⟩ := hnone3 ho
      have hclk_eq : s'.clock.val = max s.clock.val (callTime now) := by omega
      have hclk_u64 : s'.clock = effNow s now := UScalar.eq_of_val_eq (by rw [effNow_val]; omega)
      refine ⟨by omega, how3.trans hs2_owed0, fun hdm_ne => ⟨hclk_eq, ?_⟩,
        fun _ => hclk_eq, fun how0 hdm0 => ?_⟩
      · rw [hda3, hs2_da (by rw [← hdm3]; exact hdm_ne), ← hclk_u64]
      · exfalso
        simp only [how0, hdm0, bne_self_eq_false, Bool.or_false, decide_eq_true_eq] at hcond
        have : (0#usize).val < (0#usize).val := hcond
        omega
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hcl
    have how0 : s.owed_len = 0#usize := by
      have h1 : decide (s.owed_len > 0#usize) = false := (Bool.or_eq_false_iff.mp hcond_f).1
      rw [decide_eq_false_iff_not] at h1
      have : ¬ (0 < s.owed_len.val) := h1
      exact UScalar.eq_of_val_eq (by change s.owed_len.val = 0; omega)
    have hdm0 : s.deferred_mask = 0#u8 := by
      have h2 : (s.deferred_mask != 0#u8) = false := (Bool.or_eq_false_iff.mp hcond_f).2
      have : ¬ (s.deferred_mask ≠ 0#u8) := fun h => by rw [bne_iff_ne.mpr h] at h2; cases h2
      exact Classical.not_not.mp this
    obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
    obtain ⟨hclk1, hcnt1, hsome1, hnone1⟩ := choose_len_loop1_facts mem hRows count.val s s'
      now count at0 0#usize o (by simp) hcl
    refine ⟨hclk1, hcnt1.trans hcnt, hsome1, fun ho => ?_⟩
    obtain ⟨hclk1_le, how1, hdm1, _, hhit1⟩ := hnone1 ho
    refine ⟨hclk1_le, how1.trans how0, fun hne => absurd (hdm1.trans hdm0) hne,
      fun hne => absurd hdm0 hne, fun _ _ j0 row0 hj0 hrow0 hwf hwk => ?_⟩
    have hat0_lt : at0.val < count.val := by
      split at hat0
      · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
      · obtain rfl := ok_inj hat0; change 0 < count.val; omega
    have hdist_lt : cycDist count.val at0.val j0.val < count.val - (0#usize).val := by
      unfold cycDist; change (if at0.val ≤ j0.val then j0.val - at0.val else count.val - at0.val + j0.val) < count.val - 0
      split <;> omega
    exact hhit1 hat0_lt j0 row0 hj0 hdist_lt hrow0 hwf hwk

/-- `Layer.prepare` returning `none` always comes from `Tcp.choose_len` returning `none`. -/
theorem prepare_none_inv
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    Tcp.choose_len mem s now = ok (none, s') := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (none, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
    exact hcl
  | some len =>
    obtain ⟨_, _, hsome, _⟩ := choose_len_facts mem hRows s s1 now (some len) count hcnt hfar hcl
    rcases hsome len rfl with hres | ⟨ridx, row, hrow_p, hrow⟩
    · simp only [hres] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      cases (Prod.mk.inj (ok_inj hprep)).1
    · simp only [hrow_p, hrow, bind_ok] at hprep
      simp only [lift, bind_ok] at hprep
      obtain ⟨⟨_, _, _⟩, _, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      cases (Prod.mk.inj (ok_inj hprep)).1

/-- `Layer.prepare` never decreases `s.clock`. -/
theorem prepare_clock_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)))
    (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) :
    s.clock.val ≤ s'.clock.val := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (o, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o_len, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  obtain ⟨hclk1, _, _, _⟩ := choose_len_facts mem hRows s s1 now o_len count hcnt hfar hcl
  cases o_len with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      simp only [hp] at hprep; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
    | Row ridx =>
      simp only [hp] at hprep
      obtain ⟨o1, _, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
      | some row =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨_, _, _⟩, _, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1

end WalkFacts

/-! ## Clauses 1–4 of `Phase4Timers.progress_step` -/

section Clauses

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Clause 1 of `progress_step`: `Takes.pull` never returns `.Taken`. -/
theorem progress_clause1 {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (_hRel : TcpTopRel mem laws config key s l h)
    (hpull : (tcpTakes mem).pull s now = ok (.Taken, s')) :
    rank s' < rank s :=
  False.elim (pull_ne_taken mem hpull)

/-- Clause 2 of `progress_step`: `Takes.pull` returning `.Nothing` never increases `rank`. -/
theorem progress_clause2 {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (_hRel : TcpTopRel mem laws config key s l h)
    (hpull : (tcpTakes mem).pull s now = ok (.Nothing, s')) :
    rank s' ≤ rank s := by
  have hle := pull_clock_le mem hpull
  unfold rank; omega

/-- Clause 3 of `progress_step`: `Layer.prepare` returning `none` never increases `rank`. -/
theorem progress_clause3 {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    rank s' ≤ rank s := by
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hle := prepare_clock_le mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hprep
  unfold rank; omega

/-- Clause 4 of `progress_step` (both `r.clock l now < w.val` and rank drop / work on
`prepare s' w`), given the post-`none` quietness characterization of `s'`. -/
theorem progress_clause4_advance {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hclk_lt : (tcpHostForm config.receive_bytes key).clock l now < U64.max / 2)
    (hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, planOf mem row = ok p)
    (hquiet : ∀ (j : Usize) (row : conn.Conn Bf Rn) (p : output.Planned),
      SlotSome mem s' j row →
      ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row →
      planOf mem row = ok p →
      ¬ Hot row p ∧ max s.clock.val (callTime now) < row.timers.wake.val) :
    let r := tcpHostForm config.receive_bytes key
    r.clock l now < w.val ∧
      ∀ o'' s3, (tcpTakes mem).LayerInst.prepare s' w = ok (o'', s3) →
        o''.isSome = true ∨ rank s3 < rank s' := by
  intro r
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  obtain ⟨_, hcnt', _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hcl
  obtain ⟨hclk'_le, howed', hdef_clk', _, _⟩ := hnone rfl
  have hrclk : r.clock l now = max s.clock.val (callTime now) := by
    unfold Machines.Rfc.clock
    rw [← hRel.clock_inv.clock_eq]
    omega
  have hmax_lt : max s.clock.val (callTime now) < seq.FAR.val / 2 := by
    rw [far_val]; rw [hrclk] at hclk_lt
    have : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
    omega
  have hfar_gt : max s.clock.val (callTime now) < seq.FAR.val - 1 := by
    have := far_val; omega
  have hw_ne_far : w ≠ seq.FAR := by
    intro heq; apply hw_ne; rw [heq, far_val]; simp [U64.max, UScalar.max, U64.numBits]
  have hw_gt_and_hit :
      max s.clock.val (callTime now) < w.val ∧
        (s'.deferred_mask ≠ 0#u8 ∨
          ∃ j0 row0, j0.val < count.val ∧
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j0 = ok (some row0) ∧
            row0.timers.wake = w) := by
    change Tcp.earliest mem s' = ok w at hwake
    by_cases hdm : s'.deferred_mask = 0#u8
    · -- Non-deferred path
      have heq_walk := earliest_spec mem s' count howed' hdm hcnt'
      rw [heq_walk] at hwake
      have hplan_all : ∀ (j : Usize) (row : conn.Conn Bf Rn), (0#usize).val ≤ j.val → j.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j = ok (some row) →
          row.owes = true → ∃ p, planOf mem row = ok p :=
        fun j row _ hj hr _ => hplan_s' j row ⟨count, hcnt', hj, hr⟩
      have hdm_rows_f : ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = false := by
        have h0 : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
          apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; unfold DEFERRED_ROWS; decide
        rw [hdm, h0]; rfl
      rcases earliest_loop_spec mem laws.rows s' count.val count 0#usize seq.FAR (by simp) hplan_all with
          ⟨hhot, h0⟩ | ⟨_, m, hmin, hend⟩
      · exfalso
        obtain ⟨j, row, p, _, hj, hr, hp, hhot'⟩ := hhot
        have hnd : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
          rw [hdm_rows_f]; intro hc; cases hc.1
        exact (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).1 hhot'
      · rw [hend] at hwake
        unfold TcpLayerTopTimersWake.walkEnd at hwake
        have hclk'_half : ¬ (seq.FAR.val / 2 ≤ s'.clock.val) := by omega
        simp only [hclk'_half, and_false, ↓reduceIte] at hwake
        obtain rfl := ok_inj hwake
        rcases hmin.2.2 with hfar | ⟨j0, row0, _, hj0, hrow0, hw0⟩
        · exact absurd hfar hw_ne_far
        · have hnd : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row0 := by
            rw [hdm_rows_f]; intro hc; cases hc.1
          obtain ⟨p0, hp0⟩ := hplan_s' j0 row0 ⟨count, hcnt', hj0, hrow0⟩
          have hgt := (hquiet j0 row0 p0 ⟨count, hcnt', hj0, hrow0⟩ hnd hp0).2
          rw [← hw0] at hgt
          exact ⟨hgt, Or.inr ⟨j0, row0, hj0, hrow0, hw0.symm⟩⟩
    · -- Deferred path: `s'.deferred_mask ≠ 0#u8`
      have hdm_b : (s'.deferred_mask != 0#u8) = true := bne_iff_ne.mpr hdm
      unfold Tcp.earliest at hwake
      have how_f : ((s'.owed_len > 0#usize) && ((s'.deferred_mask &&& DEFERRED_OWED) = 0#u8)) = false := by
        simp [howed']
      simp only [lift, bind_ok, how_f, Bool.false_eq_true, ↓reduceIte, hdm_b] at hwake
      obtain ⟨w1, hw1, hspec⟩ := earliest_deferred_spec mem laws.rows s' count hcnt'
        (fun j row hj hr => hplan_s' j row ⟨count, hcnt', hj, hr⟩)
      rw [hw1] at hwake; obtain rfl := ok_inj hwake
      obtain ⟨hclk'_eq, hda'_eq⟩ := hdef_clk' hdm
      rcases hspec with rfl | ⟨_, _, m, _, _, hgt_at⟩
      · exfalso
        unfold Tcp.earliest_deferred at hw1
        have hclk_ne_f : (s'.clock != s'.deferred_at) = false := by
          rw [hda'_eq]; exact bne_self_eq_false _
        simp only [hclk_ne_f, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hw1
        obtain ⟨far1, hfar1, hfar1v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64)
          (by rw [far_val]; decide))
        have hfar1v' : far1.val = seq.FAR.val - 1 := by simp at hfar1v; exact hfar1v.1
        rw [hfar1, bind_ok] at hw1
        obtain ⟨floor, hfloor, hw1⟩ := bind_ok_inv hw1
        rw [hcnt', bind_ok] at hw1
        have hfl_eq : floor.val = s'.deferred_at.val + 1 := by
          have hlt : s'.deferred_at.val < far1.val := by rw [hda'_eq]; omega
          have hlt' : s'.deferred_at < far1 := hlt
          simp only [hlt', ↓reduceIte] at hfloor
          exact add_ok s'.deferred_at 1#u64 floor hfloor
        have hloop := TcpLayerTopTimersWakeStep.earliest_deferred_loop_spec mem laws.rows s' far1
          ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor count.val count 0#usize seq.FAR
          (by simp) (fun j row _ hj hr => hplan_s' j row ⟨count, hcnt', hj, hr⟩)
        rcases hloop with ⟨hhot, _⟩ | ⟨_, m0, _, hm_fl, hend⟩
        · obtain ⟨j, row, p, _, hj, hr, hnd, hp, hhot'⟩ := hhot
          exact (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).1 hhot'
        · change TcpLayerHostWalks.dwalk mem s' far1
            ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) floor count seq.FAR 0#usize = ok 0#u64 at hw1
          rw [hend] at hw1
          have hm0_pos : 0 < m0.val := by
            have := hm_fl (by rw [hfl_eq, hda'_eq]; omega) (by rw [hfl_eq, hda'_eq]; omega)
              (fun j row _ hj hr hnd => by
                obtain ⟨p, hp⟩ := hplan_s' j row ⟨count, hcnt', hj, hr⟩
                have hgt := (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).2
                rw [hfl_eq, hda'_eq, hclk'_eq]
                exact Nat.succ_le_of_lt hgt)
            omega
          unfold TcpLayerTopTimersWakeStep.dwalkEnd TcpLayerTopTimersWake.walkEnd at hw1
          have ho_f : ((s'.owed_len > 0#usize) && (m0 = seq.FAR)) = false := by simp [howed']
          have hclk'_half : ¬ (seq.FAR.val / 2 ≤ s'.clock.val) := by omega
          simp only [ho_f, Bool.false_eq_true, hclk'_half, and_false, ↓reduceIte] at hw1
          have hm0_zero := ok_inj hw1
          have : m0.val = 0 := congrArg UScalar.val hm0_zero
          omega
      · have hgt := hgt_at (by rw [hda'_eq]; omega) (fun j row hj hr hnd => by
          obtain ⟨p, hp⟩ := hplan_s' j row ⟨count, hcnt', hj, hr⟩
          have hgt := (hquiet j row p ⟨count, hcnt', hj, hr⟩ hnd hp).2
          simpa only [hda'_eq, hclk'_eq] using hgt)
        rw [hda'_eq] at hgt
        exact ⟨by omega, Or.inl hdm⟩
  obtain ⟨hw_gt, hcase⟩ := hw_gt_and_hit
  refine ⟨by rw [hrclk]; exact hw_gt, fun o'' s3 hprep3 => ?_⟩
  cases o'' with
  | some hd => exact Or.inl rfl
  | none =>
    right
    have hfar' : s'.clock.val < seq.FAR.val := by omega
    have hcl3 := prepare_none_inv mem laws.rows s' s3 w count hcnt' hfar' hprep3
    obtain ⟨_, _, _, hnone3⟩ := choose_len_facts mem laws.rows s' s3 w none count hcnt' hfar' hcl3
    obtain ⟨_, _, _, hdef3, hhit3⟩ := hnone3 rfl
    have hwc : callTime w = w.val := TcpLayerStepClock.callTime_of_lt (by
      have hle : w.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      have hne : w.val ≠ seq.FAR.val := fun he => hw_ne_far (UScalar.eq_of_val_eq he)
      omega)
    have hw_le_s3 : w.val ≤ s3.clock.val := by
      rcases hcase with hdm | ⟨j0, row0, hj0, hrow0, hw0⟩
      · have := hdef3 hdm; omega
      · by_cases hdm0 : s'.deferred_mask = 0#u8
        · have hwf : row0.timers.wake.val < seq.FAR.val := by
            rw [hw0]; have hle : w.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
            have hne : w.val ≠ seq.FAR.val := fun he => hw_ne_far (UScalar.eq_of_val_eq he)
            omega
          have := hhit3 howed' hdm0 j0 row0 hj0 hrow0 hwf (by rw [hw0, hwc]; exact Nat.le_max_right _ _)
          omega
        · have := hdef3 hdm0; omega
    have hs3_le_far : s3.clock.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
    unfold rank; omega

#print axioms progress_clause1
#print axioms progress_clause2
#print axioms progress_clause3
#print axioms progress_clause4_advance

end Clauses

end TcpLayerTopTimersProgress
