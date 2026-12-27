import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.StepClock

/-! TCP offers preserve agreement when they read and write an output row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem owe_reset_rows {host next : Host} {other : C}
    (same : RowsAgree rowOps host.rows other) {ends : conn.Ends} {seqNum : U32}
    {tos : U8} {hop : Option U8} {tsPresent : Bool} {tsVal tsEcho : U32}
    (run : Tcp.owe_with_ts tcp host ends (.Reset seqNum) tos hop tsPresent tsVal tsEcho = ok next) :
    Tcp.owe_with_ts tcp { host with rows := other } ends (.Reset seqNum) tos hop tsPresent tsVal tsEcho =
      ok { next with rows := other } ∧ RowsAgree rowOps next.rows other := by
  simp only [TcpEffect.Tcp.owe_with_ts_eq, TcpEffect.Tcp.replyAdvises, Bool.false_eq_true,
    ↓reduceIte] at run ⊢
  obtain ⟨⟨queued, out⟩, wrote, rest⟩ := Library.bind_ok_inv run
  cases Library.ok_inj rest
  constructor
  · simp only [TcpEffect.queue_owed_rows, wrote, Std.bind_ok, uncurry_apply_pair]
  · cases (TcpEffect.queue_owed_effect tcp _ _ _).1 wrote <;> exact same

/-- Moving a row's reset to the owed queue keeps the same length and the
corresponding table writebacks. -/
theorem tcp_offer_reset_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {index : Usize} {now : U64} {length : Option Usize}
    (run : Tcp.offer_reset tcp host index now = ok (length, next)) :
    ∃ written, Tcp.offer_reset tcp { host with rows := other } index now =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.offer_reset_eq] at run ⊢
  obtain ⟨ring, readRing, run⟩ := Library.bind_ok_inv run
  rw [readRing, Std.bind_ok]
  by_cases full : host.owed_len ≥ ring.len
  · rw [ite_eq_left full] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  · rw [ite_eq_right full] at run ⊢
    have clockSame : TcpLayerStepClock.effNow ({ host with rows := other } : Host) now =
        TcpLayerStepClock.effNow host now := rfl
    simp only [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, clockSame,
      Std.bind_ok, uncurry_apply_pair] at run ⊢
    obtain ⟨slot, put, putOther, read, readOther, back⟩ := same.borrow law index
    simp only [read, Std.bind_ok, uncurry_apply_pair] at run
    simp only [readOther, Std.bind_ok, uncurry_apply_pair]
    cases slot with
    | none =>
      cases Library.ok_inj run
      exact ⟨_, rfl, back⟩
    | some row =>
      dsimp only at run ⊢
      cases reset : row.reset with
      | None =>
        rw [reset] at run
        cases Library.ok_inj run
        exact ⟨_, rfl, back row⟩
      | Owed ends seqNum tos hop tsPresent tsVal tsEcho =>
        rw [reset] at run
        obtain ⟨⟨state, closed⟩, opened, run⟩ := Library.bind_ok_inv run
        dsimp only
        rw [opened, Std.bind_ok, uncurry_apply_pair]
        obtain ⟨owes, remaining, run⟩ := Library.bind_ok_inv run
        rw [remaining, Std.bind_ok]
        obtain ⟨queued, added, run⟩ := Library.bind_ok_inv run
        have paired := owe_reset_rows (back _) added
        have addedOther := paired.1
        dsimp only at addedOther
        rw [addedOther, Std.bind_ok]
        obtain ⟨_, places, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, entry, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, wireLen, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨_, by simp only [places, entry, wireLen, Std.bind_ok], paired.2⟩

private def offerPlan (tcp : memory.Memory M B G C O) (host : Host)
    (row : conn.Conn B G) (index : Usize) (now : U64) (put : Option (conn.Conn B G) → C) :
    Result (Option Usize × Host) := do
  let time ← if now > host.clock then ok (now, now) else ok (host.clock, host.clock)
  let planned ←
    plan_row tcp.coreconvertAsRefSelf_BufferSliceU8Inst tcp.coreconvertAsMutSelf_BufferSliceU8Inst
      tcp.coreconvertAsRefSelf_RunsSliceRunInst tcp.coreconvertAsMutSelf_RunsSliceRunInst
      row host.key host.micros host.built time.2
  let chosen ←
    if planned.1 = PLAN_AGAIN then do
      let again ←
        plan_row tcp.coreconvertAsRefSelf_BufferSliceU8Inst tcp.coreconvertAsMutSelf_BufferSliceU8Inst
          tcp.coreconvertAsRefSelf_RunsSliceRunInst tcp.coreconvertAsMutSelf_RunsSliceRunInst
          planned.2.1 host.key host.micros planned.2.2 time.2
      ok (again.2.2, again.2.1, again.1)
    else ok (planned.2.2, planned.2.1, planned.1)
  if chosen.2.2 != 1#u8 then
    ok (none, { host with rows := put (some chosen.2.1), built := chosen.1, clock := time.1 })
  else
    let len ← output.Built.length chosen.1
    ok (some len, { host with
      rows := put (some chosen.2.1)
      built := chosen.1
      clock := time.1
      prepared := .Row index })

private theorem offerPlan_rows {host next : Host} {row : conn.Conn B G} {index : Usize}
    {now : U64} {put putOther : Option (conn.Conn B G) → C} {length : Option Usize}
    (back : ∀ row, RowsAgree rowOps (put (some row)) (putOther (some row)))
    (run : offerPlan tcp host row index now put = ok (length, next)) :
    ∃ written, offerPlan tcp host row index now putOther =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  unfold offerPlan at run ⊢
  obtain ⟨⟨clock, eff⟩, tick, run⟩ := Library.bind_ok_inv run
  rw [tick, Std.bind_ok]
  obtain ⟨⟨planned, row1, built⟩, plan, run⟩ := Library.bind_ok_inv run
  rw [plan, Std.bind_ok]
  obtain ⟨⟨built, row2, planned⟩, selected, run⟩ := Library.bind_ok_inv run
  rw [selected, Std.bind_ok]
  by_cases waits : (planned != 1#u8) = true
  · rw [ite_eq_left waits] at run ⊢
    cases Library.ok_inj run
    exact ⟨_, rfl, back row2⟩
  · rw [ite_eq_right waits] at run ⊢
    obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨_, by rw [size, Std.bind_ok], back row2⟩

private theorem offer_after_tick_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {index : Usize} {now eff : U64} {length : Option Usize}
    (run : Tcp.offer_after_tick tcp host index now eff = ok (length, next)) :
    ∃ written, Tcp.offer_after_tick tcp { host with rows := other } index now eff =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.offer_after_tick_eq] at run ⊢
  obtain ⟨slot, put, putOther, read, readOther, back⟩ := same.borrow law index
  simp only [read, Std.bind_ok, uncurry_apply_pair] at run
  simp only [readOther, Std.bind_ok, uncurry_apply_pair]
  cases slot with
  | none =>
    cases Library.ok_inj run
    exact ⟨_, rfl, back⟩
  | some row =>
    dsimp only at run ⊢
    obtain ⟨⟨⟨reported, advised⟩, changed⟩, tick, run⟩ := Library.bind_ok_inv run
    rw [tick, Std.bind_ok]
    let reports := if reported then true else host.reports_owed
    let advice := if advised then true else host.advice_owed
    have readReport : (if reported then ok (put (some changed), true)
        else ok (put (some changed), host.reports_owed)) = ok (put (some changed), reports) := by
      cases reported <;> rfl
    have readReportOther : (if reported then ok (putOther (some changed), true)
        else ok (putOther (some changed), host.reports_owed)) = ok (putOther (some changed), reports) := by
      cases reported <;> rfl
    have readAdvice : (if advised then ok true else ok host.advice_owed) = ok advice := by
      cases advised <;> rfl
    simp only [readReport, Std.bind_ok, uncurry_apply_pair, readAdvice] at run
    simp only [readReportOther, Std.bind_ok, uncurry_apply_pair, readAdvice]
    obtain ⟨slot, write, writeOther, readNext, readNextOther, sameNext⟩ := (back changed).borrow law index
    simp only [readNext, Std.bind_ok, uncurry_apply_pair] at run
    simp only [readNextOther, Std.bind_ok, uncurry_apply_pair]
    let staged : Host := { host with reports_owed := reports, advice_owed := advice, clock := eff }
    cases slot with
    | none =>
      cases Library.ok_inj run
      exact ⟨_, rfl, sameNext⟩
    | some current =>
      dsimp only at run ⊢
      by_cases owes : current.owes = true
      · rw [ite_eq_left owes] at run ⊢
        cases reset : current.reset with
        | None =>
          rw [reset] at run
          simp only [Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at run ⊢
          exact offerPlan_rows (host := staged) (row := { current with reset := .None })
            (index := index) (now := now) sameNext run
        | Owed ends seqNum tos hop present value echo =>
          rw [reset] at run
          simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run ⊢
          exact tcp_offer_reset_rows law
            (host := { staged with rows := write (some { current with reset := .Owed ends seqNum tos hop present value echo }) })
            (sameNext _) run
      · rw [ite_eq_right owes] at run ⊢
        cases Library.ok_inj run
        exact ⟨_, rfl, sameNext current⟩

/-- A TCP offer selects the same unit and keeps the row writes of each run. -/
theorem tcp_offer_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    {index : Usize} {now : U64} {length : Option Usize}
    (run : Tcp.offer tcp host index now = ok (length, next)) :
    ∃ written, Tcp.offer tcp { host with rows := other } index now =
      ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.offer_eq] at run ⊢
  obtain ⟨slot, put, putOther, read, readOther, back⟩ := same.borrow law index
  simp only [read, Std.bind_ok, uncurry_apply_pair] at run
  simp only [readOther, Std.bind_ok, uncurry_apply_pair]
  cases slot with
  | none =>
    cases Library.ok_inj run
    exact ⟨_, rfl, back⟩
  | some row =>
    dsimp only at run ⊢
    have belowTimer
        (run : (do
          let (reset, plain) ← match row.reset with
            | .None => ok (conn.Reset.None, true)
            | .Owed _ _ _ _ _ _ _ => ok (row.reset, false)
          if plain then offerPlan tcp host { row with reset } index now put
          else Tcp.offer_reset tcp { host with rows := put (some { row with reset }) } index now) =
          ok (length, next)) :
        ∃ written, (do
          let (reset, plain) ← match row.reset with
            | .None => ok (conn.Reset.None, true)
            | .Owed _ _ _ _ _ _ _ => ok (row.reset, false)
          if plain then offerPlan tcp host { row with reset } index now putOther
          else Tcp.offer_reset tcp { host with rows := putOther (some { row with reset }) } index now) =
          ok (length, { next with rows := written }) ∧ RowsAgree rowOps next.rows written := by
      cases reset : row.reset with
      | None =>
        simp only [reset, Std.bind_ok, uncurry_apply_pair, ↓reduceIte] at run ⊢
        exact offerPlan_rows back run
      | Owed ends seqNum tos hop present value echo =>
        simp only [reset, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run ⊢
        exact tcp_offer_reset_rows law (host := { host with
          rows := put (some { row with reset := .Owed ends seqNum tos hop present value echo }) }) (back _) run
    by_cases timed : TcpLayerTier1.offerWakeActive row
    · rw [ite_eq_left timed] at run ⊢
      obtain ⟨eff, measured, run⟩ := Library.bind_ok_inv run
      rw [measured, Std.bind_ok]
      by_cases due : row.incarnation.timers.wake ≤ eff
      · rw [ite_eq_left due] at run ⊢
        exact offer_after_tick_rows law (host := { host with rows := put (some row) }) (back row) run
      · rw [ite_eq_right due] at run ⊢
        by_cases owes : row.owes = true
        · rw [ite_eq_left owes] at run ⊢
          exact belowTimer run
        · rw [ite_eq_right owes] at run ⊢
          cases Library.ok_inj run
          exact ⟨_, rfl, back row⟩
    · rw [ite_eq_right timed] at run ⊢
      by_cases owes : row.owes = true
      · rw [ite_eq_left owes] at run ⊢
        exact belowTimer run
      · rw [ite_eq_right owes] at run ⊢
        cases Library.ok_inj run
        exact ⟨_, rfl, back row⟩

#print axioms tcp_offer_rows
#print axioms tcp_offer_reset_rows

end StackGlue.Poll
