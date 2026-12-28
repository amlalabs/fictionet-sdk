import TcpLayer.Lemmas.NoHangs.Deferred.ColdOwesOffer
import TcpLayer.Lemmas.NoHangs.Deferred.WorkLe
import TcpLayer.Lemmas.Timers.Burst.Host.OfferBurstLe

/-! # One row's part of `WorkLe`

`RowWorkLe clk row row'`: at the clock, `row'` has no more to do than `row`. Written to its place it keeps
`WorkLe` (`WorkLe.of_row`). The tick of a due row keeps it (`tick_row_work_le`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstHost
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type}

/-- The parts of `retryBurst` do not rise, and the row starts to owe a deferred segment only where its burst
falls. -/
structure RowWorkLe (clk : U64) (row row' : conn.Conn Bf Rn) : Prop where
  burst : rowBurstLe clk row row'
  mss : rowMssBudget row' ≤ rowMssBudget row
  repair : TcpLayerFlight.flightRetryWork row'.flight ≤ TcpLayerFlight.flightRetryWork row.flight
  cold : coldOwesBit row' ≤ coldOwesBit row ∨ rowBurstLt clk row row'

theorem RowWorkLe.refl (clk : U64) (row : conn.Conn Bf Rn) : RowWorkLe clk row row :=
  ⟨rowBurstLe_refl clk row, le_refl _, le_refl _, .inl (le_refl _)⟩

/-- A row written to its place, the rest of the measure as it was. -/
theorem WorkLe.of_row (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) (inside : at_.val < n.val)
    (readMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (rows : s'.rows = back (some row')) (clock : s'.clock = s.clock) (owed : s'.owed_len = s.owed_len)
    (mask : s'.deferred_mask = s.deferred_mask) (behind : s'.owed_behind = s.owed_behind)
    (since : s'.deferred_at = s.deferred_at) (less : RowWorkLe s.clock row row') : WorkLe mem s' s := by
  obtain ⟨_, _, read, readMut'⟩ := hRows.1 s.rows at_
  rw [readMut] at readMut'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj readMut')
  obtain ⟨sameCount, reads⟩ := hRows.2.1 s.rows at_ row back readMut row'
  rw [← rows] at sameCount reads
  have counted' := sameCount.trans counted
  have here : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row') := by
    rw [reads at_]; simp
  have others : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j other => by
    rw [reads j]; simp [other]
  have deferral : L5 s' = L5 s := by unfold L5; rw [mask, since, clock]
  have mss := mssBudget_update mem (s := s) (s' := s') counted counted' inside read here others
  have repair := sumRows_update mem s.rows s'.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)
    n at_ row row' counted counted' inside read here others
  have := less.mss
  have := less.repair
  refine .of_step mem (retryBurst_le mem (burst_le_of_row_update mem clock (Nat.le_of_eq deferral)
    (Nat.le_of_eq (congrArg _ owed)) counted counted' inside read here others less.burst) (by omega)
    (by unfold repairBudget; omega))
    (congrArg UScalar.val (TcpEffect.chosenOwed_congr (by rw [mask]) behind)).ge ?_
  exact less.cold.imp (coldOwes_update_le mem counted counted' inside read here others)
    fun fell => retryBurst_lt_of_burst mem (burst_lt_of_row_update mem clock (Nat.le_of_eq deferral)
      (Nat.le_of_eq (congrArg _ owed)) counted counted' inside read here others fell)

/-- The tick of a due row makes it owe a deferred segment only where its burst falls. -/
theorem tick_row_coldOwes {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {clk eff : U64} {row row1 : conn.Conn Bf Rn} {reported advised : Bool}
    (hwf : BurstRowWf lwE clk row) (hwake : TcpLayerTier1.offerWakeActive row = true)
    (htk : tick_if_not_deferred iR iM eR eM row eff = ok ((reported, advised), row1)) :
    coldOwesBit row1 ≤ coldOwesBit row ∨ (eff = clk → rowBurstLt clk row row1) := by
  by_cases hnd : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  · by_cases hmarked : coldBit row1 = 0
    · -- The tick left the row unmarked: it owes no deferred segment.
      left
      have hz : ¬ ((row1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
          row1.owes = true) := fun hc => hc.1 hmarked
      unfold coldOwesBit
      rw [ite_eq_right hz]
      exact Nat.zero_le _
    · -- The tick marked the row: it answered a probe, and its burst fell.
      right
      intro hce
      have hto := (tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ (Or.inl hnd) htk).1
      have hft := fourTuple_of_wakeActive hwf hwake
      obtain ⟨_, _, _, _, ordered, _, _, hcfg, hbnd, _, hmin, hka_le, hidle, _, _⟩ := hwf.ft hft
      rw [hce] at hto
      exact Or.inl ((tick_body_unmarked _ _ _ _ clk row row1 hnd hka_le hidle hcfg hbnd
        hmin (hwf.rto_cap hft) ordered ((TcpEffect.tick_effect _ _ _ _ _ _ _).mp hto)).resolve_right
        fun unmarked => hmarked unmarked.1)
  · -- A marked row owes no more: it is not ticked, or its user timeout closed it.
    left
    by_cases runs : TcpEffect.TickRuns row eff
    · rcases tick_if_not_deferred_timed_out _ _ _ _ eff row row1 _ hnd runs
        (fun runs => unanswered_of_timeout hwf.idle_exact.2 runs) htk with
        rfl | ⟨_, clear, _⟩
      · exact le_refl _
      · unfold coldOwesBit
        rw [ite_eq_right fun hc => hc.1 clear]
        exact Nat.zero_le _
    · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ runs htk
      exact le_refl _

/-- **The tick of a due row leaves it no more to do.** -/
theorem tick_row_work_le {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {clk : U64} {row row1 : conn.Conn Bf Rn} {reported advised : Bool}
    (wf : BurstRowWf lwE clk row) (active : TcpLayerTier1.offerWakeActive row = true)
    (tick : tick_if_not_deferred iR iM eR eM row clk = ok ((reported, advised), row1)) :
    BurstRowWf lwE clk row1 ∧ RowWorkLe clk row row1 := by
  obtain ⟨wf1, burst, mss, repair, -⟩ := tick_row_burst wf (le_refl _) active tick
  exact ⟨wf1, burst rfl, mss, repair, (tick_row_coldOwes wf active tick).imp_right (· rfl)⟩

end TcpLayerNoHangs
