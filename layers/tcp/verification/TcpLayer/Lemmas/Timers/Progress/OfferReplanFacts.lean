import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Wake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (Hot planOf MinIn far_val earliest_loop_spec)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersPlan (pull_ne_taken pull_clock_le)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersTickSlot (ActiveAt SlotInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgress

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

variable {M Bf Rn Rw Ow : Type}

/-- Progress rank for `MeetsRfc.progress`: distance from `s.clock` to `seq.FAR`. -/
def rank (s : Tcp M Bf Rn Rw Ow) : Nat :=
  seq.FAR.val - s.clock.val

/-- Cyclic forward distance from `at_` to `j` on `0..count`. -/
def cycDist (count at_ j : Nat) : Nat :=
  if at_ ≤ j then j - at_ else count - at_ + j

section WalkFacts

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem clear_deferred_fields
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcd : Tcp.clear_deferred mem s = ok s1) :
    s1.clock = s.clock ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = 0#u8 ∧
    s1.deferred_at = seq.FAR ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n := by
  obtain ⟨t', ht', hc', _⟩ := clear_deferred_spec mem hRows s (fun _ => ⟨n, hcnt⟩)
  rw [ht'] at hcd
  obtain rfl := ok_inj hcd
  exact ⟨rfl, rfl, rfl, rfl, hc'.trans hcnt⟩

theorem maybe_clear_deferred_fields
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (eff : U64) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hmcd : Tcp.maybe_clear_deferred mem s eff = ok s1) :
    s1.clock = s.clock ∧
    s1.owed_len = s.owed_len ∧
    (s1.deferred_mask ≠ 0#u8 → s1.deferred_at = eff ∧ s1.deferred_mask = s.deferred_mask) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n := by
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
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max (callTime now) s.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ len, o = some len → s1.prepared = Prepared.Reset) ∧
    (o = none → s1.owed_len = s.owed_len ∧ s1.deferred_mask = s.deferred_mask ∧
      s1.deferred_at = s.deferred_at ∧ s1.turn = s.turn ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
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
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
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
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize)
    (h : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max (callTime now) s.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ len, o = some len → s1.prepared = Prepared.Reset) ∧
    (o = none → s1.owed_len = s.owed_len ∧ s1.deferred_mask = s.deferred_mask ∧
      s1.deferred_at = s.deferred_at ∧ s1.turn = s.turn ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  have facts := offer_reset_facts_at mem hRows s s1 at_ (TcpLayerStepClock.clockAt now) o h
  rwa [TcpLayerStepClock.callTime_clockAt] at facts

def offerReplan (s : Tcp M Bf Rn Rw Ow) (eff : U64)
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

theorem offer_replan_facts (s : Tcp M Bf Rn Rw Ow) (eff : U64)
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

theorem offer_effective_clock (s : Tcp M Bf Rn Rw Ow) (now : U64) :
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

/-- An active wake at its deadline writes the row back before ticking. -/
theorem offer_of_active_wake
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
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
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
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
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back)) :
    Tcp.offer_after_tick mem { s with clock := eff } i (TcpLayerStepClock.clockAt now) eff =
      Tcp.offer_after_tick mem s i (TcpLayerStepClock.clockAt now) eff := by
  unfold Tcp.offer_after_tick
  simp only [read, bind_ok, uncurry_apply_pair]

#print axioms offer_of_due
#print axioms offer_after_tick_clock_update

theorem offer_slot_update {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back)) :
    TcpLayerTopTimersTickFrame.SlotUpdate mem s { s with rows := back (some row) } at_ row := by
  obtain ⟨sameCount, readback⟩ := laws.rows.2.1 s.rows at_ old back mutable row
  refine
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
      key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
      count := sameCount, other := ?_, at_row := ?_ }
  · intro j different
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
    rw [readback]; simp only [different, ↓reduceIte]
  · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) at_ = _
    rw [readback]; simp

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

theorem plan_nothing_no_ack (row : conn.Conn Bf Rn)
    (nothing : planOf mem row = ok .Nothing)
    (notClosed : row.state ≠ .Closed) (notListen : row.state ≠ .Listen)
    (notSynSent : row.state ≠ .SynSent) : row.ack_owed = false := by
  cases ack : row.ack_owed with
  | false => rfl
  | true =>
    exact False.elim (TcpLayerTopTimersPlan.ack_owed_plan_not_nothing mem row .Nothing
      nothing ack notClosed notListen notSynSent rfl)

theorem plan_nothing_not_initial_syn (row : conn.Conn Bf Rn)
    (nothing : planOf mem row = ok .Nothing)
    (state : row.state = .SynSent ∨ row.state = .SynReceived)
    (initial : row.send.next = row.send.iss) : False := by
  change output.Conn.plan _ _ _ _ row = ok output.Planned.Nothing at nothing
  rcases state with sent | received
  · simp [output.Conn.plan, sent, output.Conn.plan_syn, output.segment_or_nothing, initial] at nothing
  · simp [output.Conn.plan, received, output.Conn.plan_syn_received, output.Conn.plan_syn,
      output.segment_or_nothing, initial, lift, bind_ok] at nothing

#print axioms plan_row_nothing_spec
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
theorem plan_open_empty_fin_nothing_cap (row : conn.Conn Bf Rn)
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

#print axioms plan_owed_empty_fin_nothing_cap
#print axioms plan_open_empty_fin_nothing_cap

#print axioms plan_new_empty_fin_nothing_cap

#print axioms plan_new_cold_zero_fin_nothing_cap

/-- The text plan is still inside its idle window, or does not send text. -/
def NoIdlePlanRestart (row : conn.Conn Bf Rn) (now : U64) (plan : output.Plan) : Prop :=
  plan.text > 0#u64 → ∃ idle rto : U64,
    seq.sub0 now row.incarnation.last_send = ok idle ∧
    conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok rto ∧ idle ≤ rto

theorem plan_row_fresh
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

/-- `Tcp.settle_listen` changes only the rows, keeps their count and every row but the
one at `at_`, and either leaves that row as it was or closes it with `close_row`. -/
theorem settle_listen_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (b : Bool)
    (h : Tcp.settle_listen mem s at_ = ok (b, s1)) :
    s1 = { s with rows := s1.rows } ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ ∨
      ∃ r0 r1, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r0) ∧
        arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst r0 = ok r1 ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some r1)) := by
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
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some row2)) j = _
          rw [hread1 j]; simp [hj]
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some row2)) at_ = _
          rw [hread1 at_]; simp
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, fun _ _ => rfl, Or.inl rfl⟩

/-- The host state `Tcp.offer_after_tick` hands its tail: the ticked row written back at
`at_`, the clock at `eff`, the report and advice flags, and `settle_listen` when the
row went from SYN-RECEIVED back to LISTEN. Its rows keep their count and every row but
the one at `at_`, the row at `at_` is still there, and the other host fields are kept. -/
theorem offer_after_tick_self1
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (eff : U64) (row row1 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (relisten b b1 : Bool) (self1 : Tcp M Bf Rn Rw Ow)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hself1 : (if relisten then do
        let (_, self2) ← Tcp.settle_listen mem
          { s with rows := back (some row1), reports_owed := b, advice_owed := b1, clock := eff } at_
        ok self2
      else ok { s with rows := back (some row1), reports_owed := b, advice_owed := b1, clock := eff })
      = ok self1) :
    self1.clock = eff ∧ self1.owed_len = s.owed_len ∧ self1.deferred_mask = s.deferred_mask ∧
    self1.deferred_at = s.deferred_at ∧ self1.turn = s.turn ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at_ = ok (some r) := by
  obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut row1
  have hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ =
      ok (some row1) := by rw [hread1 at_]; simp
  split at hself1
  · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
    simp only [uncurry_apply_pair] at hself1
    obtain rfl := ok_inj hself1
    obtain ⟨hs2, hc2, hrest2, hat2⟩ := settle_listen_facts mem hRows _ _ at_ _ hset
    rw [hs2]
    refine ⟨rfl, rfl, rfl, rfl, rfl, by rw [hc2]; exact hc1, fun j hj => ?_, ?_⟩
    · rw [hrest2 j hj]
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j = _
      rw [hread1 j]; simp [hj]
    · rcases hat2 with hsame | ⟨r0, r1, _, _, hr1⟩
      · exact ⟨row1, by rw [hsame]; exact hat⟩
      · exact ⟨r1, hr1⟩
  · obtain rfl := ok_inj hself1
    refine ⟨rfl, rfl, rfl, rfl, rfl, hc1, fun j hj => ?_, row1, hat⟩
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j = _
    rw [hread1 j]; simp [hj]

theorem cycDist_step (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist
  split at hat1
  · subst hat1; split <;> split <;> omega
  · subst hat1; split <;> split <;> omega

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

end WalkFacts
end TcpLayerTopTimersProgress
