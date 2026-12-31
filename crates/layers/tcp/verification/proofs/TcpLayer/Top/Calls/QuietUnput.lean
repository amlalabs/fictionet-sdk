import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Effect.Tcp.RunTimers
import TcpLayer.Top.Calls.QuietUnputBase
import TcpLayer.Top.Calls.SameRowEnds
import TcpLayer.Top.Wake.PutOffConnection

/-! # Quiet unput connections across `Layer::prepare`

`QuietUnput.of_prepare` shows that `Layer::prepare` preserves `QuietUnput` and certifies
`NotPreparedFor mem nm next` for any connection `nm` that is quiet up to `t`.
`QuietUnput.of_prepare_none` establishes `QuietUnput` for any unput connection once `prepare`
returns nothing. `QuietUnput.of_run_timers` is here too, since `run_timers` prepares first. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersWakeStep (isDefRow)
open TcpLayerTopQuietUnput
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s next : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {t : Nat} {nm : TcpName}

/-! ## Per-slot choice and `Layer::prepare` -/

/-- Flushing a row's owed reset writes only slot `at_`, and whenever it chooses a segment it prepares `Reset`. -/
private theorem reset_other_slot (laws : TcpStorageLaws mem) {at_ : Usize} {now : U64}
    {chosen : Option Usize} (run : Tcp.offer_reset mem s at_ now = ok (chosen, next)) :
    (chosen.isSome = true → next.prepared = .Reset) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  rw [TcpEffect.Tcp.offer_reset_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
    exact ⟨(fun h => by rw [← hCh] at h; cases h), rfl, fun _ _ => rfl⟩
  · obtain ⟨⟨_, s1⟩, hClock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have hRows1 : s1.rows = s.rows := by
      have eq := hClock.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)
      have rflS : s1 = stepped s now := (Prod.mk.inj (Library.ok_inj eq)).2
      rw [rflS, stepped_eq]
    obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      dsimp only at run
      obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
      have hSame := laws.rows.2.2.2 _ _ _ hMut
      exact ⟨(fun h => by rw [← hCh] at h; cases h),
        (by rw [hSame, hRows1]), (fun _ _ => by rw [hSame, hRows1])⟩
    | some row =>
      dsimp only at run
      split at run
      · obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s1.rows at_ row back hMut row
        exact ⟨(fun h => by rw [← hCh] at h; cases h),
          sameCount.trans (congrArg mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count hRows1),
          fun j hj => (reads j).trans ((ite_eq_right hj).trans
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r j) hRows1))⟩
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨s2, hOwe, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem hOwe
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s1.rows at_ row back hMut _
        exact ⟨fun _ => rfl,
          sameCount.trans (congrArg mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count hRows1),
          fun j hj => (reads j).trans ((ite_eq_right hj).trans
            (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r j) hRows1))⟩

/-- Ticking and planning a row writes only slot `at_`, and whenever it chooses a segment it prepares `Reset` or `Row at_`. -/
private theorem after_tick_other_slot (laws : TcpStorageLaws mem) {at_ : Usize} {now eff : U64}
    {chosen : Option Usize} (run : Tcp.offer_after_tick mem s at_ now eff = ok (chosen, next)) :
    (chosen.isSome = true → next.prepared = .Reset ∨ next.prepared = .Row at_) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  rw [TcpEffect.Tcp.offer_after_tick_eq] at run
  obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    dsimp only at run
    obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
    have hSame := laws.rows.2.2.2 _ _ _ hMut
    exact ⟨(fun h => by rw [← hCh] at h; cases h), (by rw [hSame]), (fun _ _ => by rw [hSame])⟩
  | some row =>
    dsimp only at run
    obtain ⟨⟨⟨_, _⟩, row1⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨t1, b⟩, hT1, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have hT1Eq : t1 = back (some row1) := by split at hT1 <;> exact (Library.ok_pair_inj hT1).1.symm
    subst hT1Eq
    obtain ⟨sameCount1, reads1⟩ := laws.rows.2.1 s.rows at_ row back hMut row1
    obtain ⟨b1, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨o1, back1⟩, hMut1, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases o1 with
    | none =>
      dsimp only at run
      obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
      have hSame1 := laws.rows.2.2.2 _ _ _ hMut1
      exact ⟨(fun h => by rw [← hCh] at h; cases h), (by rw [hSame1, sameCount1]),
        (fun j hj => by rw [hSame1, reads1 j, ite_eq_right hj])⟩
    | some row2 =>
      dsimp only at run
      split at run
      · obtain ⟨⟨r, b2⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        split at run
        · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨⟨_, row4, _⟩, _, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨sameCount2, reads2⟩ := laws.rows.2.1 _ at_ row2 back1 hMut1 row4
          split at run
          · obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
            exact ⟨(fun h => by rw [← hCh] at h; cases h), sameCount2.trans sameCount1,
              fun j hj => (reads2 j).trans ((ite_eq_right hj).trans ((reads1 j).trans (ite_eq_right hj)))⟩
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
            exact ⟨fun _ => .inr rfl, sameCount2.trans sameCount1,
              fun j hj => (reads2 j).trans ((ite_eq_right hj).trans ((reads1 j).trans (ite_eq_right hj)))⟩
        · obtain ⟨sameCount2, reads2⟩ := laws.rows.2.1 _ at_ row2 back1 hMut1 { row2 with reset := r }
          obtain ⟨hp, hc, hr⟩ := reset_other_slot laws run
          exact ⟨fun h => .inl (hp h), hc.trans (sameCount2.trans sameCount1),
            fun j hj => (hr j hj).trans ((reads2 j).trans ((ite_eq_right hj).trans ((reads1 j).trans (ite_eq_right hj))))⟩
      · obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨sameCount2, reads2⟩ := laws.rows.2.1 _ at_ row2 back1 hMut1 row2
        exact ⟨(fun h => by rw [← hCh] at h; cases h), sameCount2.trans sameCount1,
          fun j hj => (reads2 j).trans ((ite_eq_right hj).trans ((reads1 j).trans (ite_eq_right hj)))⟩

/-- One slot check writes only slot `at_`, and whenever it chooses a segment it prepares `Reset` or `Row at_`. -/
private theorem choose_other_slot (laws : TcpStorageLaws mem) {at_ : Usize} {now : U64}
    {chosen : Option Usize} (run : Tcp.offer mem s at_ now = ok (chosen, next)) :
    (chosen.isSome = true → next.prepared = .Reset ∨ next.prepared = .Row at_) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  have tail : ∀ {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) →
      (if row.owes then
        (do
          let (r, b1) ← match row.reset with
            | conn.Reset.None => ok (conn.Reset.None, true)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
          if b1 then do
            let (i, eff1) ← if now > s.clock then ok (now, now) else ok (s.clock, s.clock)
            let (planned, row1, b2) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r } s.key s.micros s.built eff1
            let (b3, row2, planned1) ← if planned = PLAN_AGAIN then do
                let (planned2, row3, b4) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s.key s.micros b2 eff1
                ok (b4, row3, planned2)
              else ok (b2, row1, planned)
            if planned1 != 1#u8 then
              ok (none, { s with rows := back (some row2), built := b3, clock := i })
            else do
              let i1 ← output.Built.length b3
              ok (some i1, { s with rows := back (some row2), prepared := Prepared.Row at_, built := b3, clock := i })
          else Tcp.offer_reset mem { s with rows := back (some { row with reset := r }) } at_ now)
      else ok (none, { s with rows := back (some row) })) = ok (chosen, next) →
      (chosen.isSome = true → next.prepared = .Reset ∨ next.prepared = .Row at_) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    intro row back hMut hTail
    split at hTail
    · obtain ⟨⟨r, b1⟩, _, hTail⟩ := Library.bind_ok_inv hTail
      simp only [uncurry_apply_pair] at hTail
      split at hTail
      · obtain ⟨⟨_, _⟩, _, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        obtain ⟨⟨_, _, _⟩, _, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        obtain ⟨⟨_, row2, _⟩, _, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back hMut row2
        split at hTail
        · obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj hTail
          exact ⟨(fun h => by rw [← hCh] at h; cases h), sameCount, fun j hj => (reads j).trans (ite_eq_right hj)⟩
        · obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
          exact ⟨fun _ => .inr rfl, sameCount, fun j hj => (reads j).trans (ite_eq_right hj)⟩
      · obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back hMut { row with reset := r }
        obtain ⟨hp, hc, hr⟩ := reset_other_slot laws hTail
        exact ⟨fun h => .inl (hp h), hc.trans sameCount,
          fun j hj => (hr j hj).trans ((reads j).trans (ite_eq_right hj))⟩
    · obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj hTail
      obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back hMut row
      exact ⟨(fun h => by rw [← hCh] at h; cases h), sameCount, fun j hj => (reads j).trans (ite_eq_right hj)⟩
  rw [TcpEffect.Tcp.offer_eq] at run
  obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    dsimp only at run
    obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
    have hSame := laws.rows.2.2.2 _ _ _ hMut
    exact ⟨(fun h => by rw [← hCh] at h; cases h), (by rw [hSame]), (fun _ _ => by rw [hSame])⟩
  | some row =>
    dsimp only at run
    split at run
    · obtain ⟨eff, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back hMut row
        obtain ⟨hp, hc, hr⟩ := after_tick_other_slot laws run
        exact ⟨hp, hc.trans sameCount,
          fun j hj => (hr j hj).trans ((reads j).trans (ite_eq_right hj))⟩
      · exact tail hMut run
    · exact tail hMut run

/-- One slot check in `prepare` at `now ≤ t` keeps `QuietUnput`, and never chooses `nm`. -/
private theorem of_choose_slot (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {at_ : Usize} {now : U64} (by_ : now.val ≤ t) {chosen : Option Usize}
    (run : Tcp.offer mem s at_ now = ok (chosen, next)) :
    QuietUnput mem t nm next ∧ (chosen.isSome = true → NotPreparedFor mem nm next) := by
  have hClock : next.clock.val ≤ t :=
    le_trans (TcpLayerColdWalk.offer_frame mem s at_ now chosen next run).clock_le
      (Nat.max_le.mpr ⟨quiet.1, by_⟩)
  by_cases here : at_ = nm.row
  · subst here
    have orig := run
    rw [TcpEffect.Tcp.offer_eq] at run
    obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      dsimp only at run
      obtain ⟨hCh, rfl⟩ := Library.ok_pair_inj run
      exact ⟨quiet_of_same_slot quiet quiet.1
          (congrArg _ (laws.rows.2.2.2 _ _ _ hMut))
          (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
            (laws.rows.2.2.2 _ _ _ hMut)),
        (fun h => by rw [← hCh] at h; cases h)⟩
    | some row =>
      dsimp only at run
      by_cases active : row.generation = nm.generation ∧ row.incarnation.state ≠ .Closed
      · obtain ⟨_, _, hRead, hEdit⟩ := laws.rows.1 s.rows nm.row
        obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
        by_cases hasCount : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
            nm.row.val < n.val
        · obtain ⟨n, counted, inside⟩ := hasCount
          have ⟨owes, _, wake⟩ := quiet.2 row ⟨n, counted, inside, hRead⟩ active.1 active.2
          have hDone : chosen = none ∧ next = { s with rows := back (some row) } := by
            split at run
            · obtain ⟨eff, hEff, run⟩ := Library.bind_ok_inv run
              have hEffLe : eff.val ≤ t := by
                split at hEff
                · obtain rfl := Library.ok_inj hEff; exact quiet.1
                · obtain rfl := Library.ok_inj hEff; exact by_
              have hNotDue : ¬ row.incarnation.timers.wake ≤ eff := by
                rw [UScalar.le_equiv]; omega
              simp only [hNotDue, owes, Bool.false_eq_true, ↓reduceIte] at run
              have pair := Library.ok_pair_inj run
              exact ⟨pair.1.symm, pair.2.symm⟩
            · simp only [owes, Bool.false_eq_true, ↓reduceIte] at run
              have pair := Library.ok_pair_inj run
              exact ⟨pair.1.symm, pair.2.symm⟩
          obtain ⟨hCh, rfl⟩ := hDone
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows nm.row row back hMut row
          exact ⟨quiet_of_same_slot quiet quiet.1 sameCount
              ((reads nm.row).trans ((ite_eq_left rfl).trans hRead.symm)),
            (fun h => by rw [hCh] at h; cases h)⟩
        · have sameCount := (PrepareSteps.holders.offer (laws := laws) (RowsKept.refl s) orig).count
          refine ⟨⟨hClock, fun _ ⟨n, counted, inside, _⟩ _ _ =>
              absurd ⟨n, sameCount.symm.trans counted, inside⟩ hasCount⟩,
            fun _ _ ⟨n, counted, inside, _⟩ _ _ =>
              absurd ⟨n, sameCount.symm.trans counted, inside⟩ hasCount⟩
      · have kept := RowsKept.holders (PrepareSteps.holders.offer (laws := laws) (RowsKept.refl s) orig)
        have inactive : ∀ found, SlotSome mem s nm.row found →
            found.generation ≠ nm.generation ∨ found.incarnation.state = .Closed := by
          intro found ⟨_, _, _, hFound⟩
          obtain ⟨_, _, hRead, hEdit⟩ := laws.rows.1 s.rows nm.row
          obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
          obtain rfl := Option.some.inj (Library.ok_inj (hFound.symm.trans hRead))
          exact Classical.not_and_iff_not_or_not.mp active |>.imp_right Classical.not_not.mp
        exact ⟨quiet_of_held_inactive kept hClock inactive,
          fun _ => notPrep_of_held_inactive kept inactive⟩
  · obtain ⟨hp, hc, hr⟩ := choose_other_slot laws run
    refine ⟨quiet_of_same_slot quiet hClock hc (hr nm.row (Ne.symm here)), fun hSome => ?_⟩
    exact notPrep_of_ne fun hEq => by
      rcases hp hSome with h | h
      · rw [h] at hEq; cases hEq
      · rw [h] at hEq; exact here (Prepared.Row.inj hEq)

private theorem of_choose_walk (laws : TcpStorageLaws mem) {now : U64} (by_ : now.val ≤ t)
    {count first : Usize} (start : first.val < count.val) (fuel : Nat)
    {cur after : Tcp M Bf Rn Rw Ow} {i : Usize} {length : Option Usize}
    (inside : i.val < count.val) (remaining : TcpEffect.Tcp.chooseLenRem count first i ≤ fuel)
    (quiet : QuietUnput mem t nm cur)
    (run : TcpEffect.Tcp.chooseLenWalk₀ mem now cur count first i = ok (length, after)) :
    QuietUnput mem t nm after ∧ NotPreparedFor mem nm after := by
  induction fuel generalizing cur i with
  | zero =>
    have positive := TcpEffect.Tcp.chooseLenRem_pos start inside
    omega
  | succ fuel ih =>
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ start inside] at run
    obtain ⟨⟨chosen, mid⟩, hSlot, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨hqMid, hNpMid⟩ := of_choose_slot laws quiet by_ hSlot
    cases chosen with
    | some _ =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨hqMid, hNpMid rfl⟩
    | none =>
      obtain ⟨_, advance, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, wrap, run⟩ := Library.bind_ok_inv run
      have advanceVal := TcpLayerScoreboard.add_ok _ _ _ advance
      obtain ⟨nextInside, _, _, shortens, _⟩ :=
        TcpEffect.Tcp.chooseLenStep_next start inside (by simpa using advanceVal) wrap
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨quiet_of_same_slot hqMid hqMid.1 rfl rfl, notPrep_of_ne nofun⟩
      · rename_i continues
        exact ih nextInside (by have := shortens continues; omega) hqMid run

private theorem of_cold_walk (laws : TcpStorageLaws mem) {now : U64} (by_ : now.val ≤ t)
    {count : Usize} (fuel : Nat) {cur after : Tcp M Bf Rn Rw Ow} {i seen : Usize}
    {result : Option (Usize × Usize)} (remaining : count.val - seen.val ≤ fuel)
    (quiet : QuietUnput mem t nm cur)
    (run : Tcp.choose_rows_cold_loop mem cur now count i seen = ok (result, after)) :
    QuietUnput mem t nm after ∧
      (∀ j len, result = some (j, len) → NotPreparedFor mem nm { after with prepared := .Row j }) := by
  induction fuel generalizing cur i seen with
  | zero =>
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at run
    have done : ¬ seen < count := by intro more; change seen.val < count.val at more; omega
    rw [ite_eq_right done] at run
    obtain ⟨hRes, rfl⟩ := Library.ok_pair_inj run
    exact ⟨quiet, fun _ _ h => by cases hRes.trans h⟩
  | succ fuel ih =>
    have stepNext : ∀ {cur' : Tcp M Bf Rn Rw Ow}, QuietUnput mem t nm cur' →
        (do
          let seen' ← seen + 1#usize
          let i' ← i + 1#usize
          if i' = count then Tcp.choose_rows_cold_loop mem cur' now count 0#usize seen'
          else Tcp.choose_rows_cold_loop mem cur' now count i' seen') = ok (result, after) →
        QuietUnput mem t nm after ∧
          (∀ j len, result = some (j, len) → NotPreparedFor mem nm { after with prepared := .Row j }) := by
      intro cur' hq' hRun
      obtain ⟨_, advance, hRun⟩ := Library.bind_ok_inv hRun
      obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
      have seenVal := TcpLayerScoreboard.add_ok _ _ _ advance
      change _ = seen.val + 1 at seenVal
      split at hRun <;> exact ih (by omega) hq' hRun
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at run
    split at run
    · obtain ⟨⟨choice, mid⟩, hSlot, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨hqMid, hNpMid⟩ := of_choose_slot laws quiet by_ hSlot
      cases choice with
      | none => exact stepNext hqMid run
      | some _ =>
        cases hPrep : mid.prepared with
        | Nothing =>
          rw [hPrep] at run
          obtain ⟨hRes, rfl⟩ := Library.ok_pair_inj run
          exact ⟨hqMid, fun _ _ h => by cases hRes.trans h⟩
        | Row r =>
          rw [hPrep] at run
          obtain ⟨hRes, rfl⟩ := Library.ok_pair_inj run
          refine ⟨hqMid, fun j len h => ?_⟩
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (hRes.trans h))
          intro row slot gen open_
          dsimp only
          rw [← hPrep]
          exact hNpMid rfl row slot gen open_
        | Reset =>
          rw [hPrep] at run
          obtain ⟨⟨choice2, retried⟩, hSlot2, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          have hqRetry : QuietUnput mem t nm { mid with prepared := .Nothing } := hqMid
          obtain ⟨hqRetried, hNpRetried⟩ := of_choose_slot laws hqRetry by_ hSlot2
          cases choice2 with
          | none => exact stepNext hqRetried run
          | some _ =>
            cases hPrep2 : retried.prepared with
            | Nothing => rw [hPrep2] at run; exact stepNext hqRetried run
            | Reset =>
              rw [hPrep2] at run
              exact stepNext (cur' := { retried with prepared := .Nothing }) hqRetried run
            | Row r =>
              rw [hPrep2] at run
              obtain ⟨hRes, rfl⟩ := Library.ok_pair_inj run
              refine ⟨hqRetried, fun j len h => ?_⟩
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (hRes.trans h))
              intro row slot gen open_
              dsimp only
              rw [← hPrep2]
              exact hNpRetried rfl row slot gen open_
    · obtain ⟨hRes, rfl⟩ := Library.ok_pair_inj run
      exact ⟨quiet, fun _ _ h => by cases hRes.trans h⟩

/-- Preparing output at a time up to `t` keeps a quiet connection quiet and never prepares it. -/
theorem QuietUnput.of_prepare (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64} (by_ : callTime now ≤ t) {header}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (header, next)) :
    QuietUnput mem t nm next ∧ NotPreparedFor mem nm next := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (header, next) at run
  obtain ⟨_, choose⟩ := ((TcpEffect.Tcp.prepare_effect mem s now _ _).mp run).chosen_len
  rw [TcpEffect.Tcp.choose_len_eq, clock_at_eq, bind_ok] at choose
  have hNow1 : (clockAt now).val ≤ t := by rw [clockAt_val]; exact by_
  split at choose
  · obtain ⟨⟨eff, clocked⟩, hClock, choose⟩ := Library.bind_ok_inv choose
    simp only [uncurry_apply_pair] at choose
    have hCallClockAt : callTime (clockAt now) ≤ t := by
      unfold callTime
      rw [clockAt_val]
      exact le_trans (Nat.min_le_left _ _) by_
    obtain ⟨hqC, hEff⟩ := of_step_clock quiet hCallClockAt hClock
    obtain ⟨cleared, hClear, choose⟩ := Library.bind_ok_inv choose
    have hqCleared := of_clear_if_needed laws hqC hClear
    split at choose
    · have walked {cur after : Tcp M Bf Rn Rw Ow} {row} (kept : QuietUnput mem t nm cur)
          (hCold : Tcp.choose_rows_cold mem cur eff = ok (row, after)) : QuietUnput mem t nm after ∧
          ∀ j len, row = some (j, len) → NotPreparedFor mem nm { after with prepared := .Row j } := by
        obtain ⟨count, counted, -⟩ := Library.bind_ok_inv hCold
        obtain ⟨_, -, hWalk⟩ := TcpLayerColdWalk.of_run counted hCold
        exact of_cold_walk laws hEff count.val (Nat.sub_le ..) kept hWalk
      refine ⟨(TcpEffect.Tcp.chooseOwing_run choose).keeps
        (fun _ _ _ _ kept => quiet_of_same_slot kept kept.1 rfl rfl)
        (fun _ _ _ kept _ _ hCold => (walked kept hCold).1) hqCleared, ?_⟩
      cases TcpEffect.Tcp.chooseOwing_run choose with
      | reply asked => cases asked; exact notPrep_of_ne nofun
      | row asked hCold =>
        cases asked
        exact (walked (by exact quiet_of_same_slot hqCleared hqCleared.1 rfl rfl) hCold).2 _ _ rfl
      | after _ _ again => cases again <;> exact notPrep_of_ne nofun
    · obtain ⟨count, _, choose⟩ := Library.bind_ok_inv choose
      split at choose
      · rename_i positive
        obtain ⟨first, hFirst, hWalk⟩ := Library.bind_ok_inv choose
        have inside : first.val < count.val := by
          split at hFirst
          · obtain rfl := Library.ok_inj hFirst; assumption
          · obtain rfl := Library.ok_inj hFirst; exact positive
        exact of_choose_walk laws hNow1 inside _ inside (Nat.le_refl _) hqCleared hWalk
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj choose
        exact ⟨quiet_of_same_slot hqCleared hqCleared.1 rfl rfl, notPrep_of_ne nofun⟩
  · obtain ⟨count, _, choose⟩ := Library.bind_ok_inv choose
    split at choose
    · rename_i positive
      obtain ⟨first, hFirst, hWalk⟩ := Library.bind_ok_inv choose
      have inside : first.val < count.val := by
        split at hFirst
        · obtain rfl := Library.ok_inj hFirst; assumption
        · obtain rfl := Library.ok_inj hFirst; exact positive
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 _ _ _ _ _ _ inside inside] at hWalk
      exact of_choose_walk laws hNow1 inside _ inside (Nat.le_refl _) quiet hWalk
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj choose
      exact ⟨quiet_of_same_slot quiet quiet.1 rfl rfl, notPrep_of_ne nofun⟩

/-- `choose_len` moves the clock no later than `max s.clock.val (callTime now)`. -/
private theorem choose_len_clock_le {now : U64} {chosen : Option Usize}
    (run : Tcp.choose_len mem s now = ok (chosen, next)) :
    next.clock.val ≤ max s.clock.val (callTime now) := by
  have hWalk : ∀ {cur out : Tcp M Bf Rn Rw Ow} {now' : U64} {count first i : Usize} {o : Option Usize},
      first.val < count.val → i.val < count.val →
      ∀ (fuel : Nat), TcpEffect.Tcp.chooseLenRem count first i ≤ fuel →
      TcpEffect.Tcp.chooseLenWalk₀ mem now' cur count first i = ok (o, out) →
      out.clock.val ≤ max cur.clock.val now'.val := by
    intro cur out now' count first i o hs hi fuel
    induction fuel generalizing cur i with
    | zero => intro hRem _; have := TcpEffect.Tcp.chooseLenRem_pos hs hi; omega
    | succ fuel ih =>
      intro hRem hRun
      rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs hi] at hRun
      obtain ⟨⟨ch, mid⟩, hSlot, hRun⟩ := Library.bind_ok_inv hRun
      simp only [uncurry_apply_pair] at hRun
      have hMid := (TcpLayerColdWalk.offer_frame mem cur i now' ch mid hSlot).clock_le
      cases ch with
      | some _ =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
        exact hMid
      | none =>
        obtain ⟨_, adv, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨_, wrap, hRun⟩ := Library.bind_ok_inv hRun
        have advVal := TcpLayerScoreboard.add_ok _ _ _ adv
        obtain ⟨ni, _, _, shortens, _⟩ := TcpEffect.Tcp.chooseLenStep_next hs hi (by simpa using advVal) wrap
        split at hRun
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hRun
          exact hMid
        · rename_i cont
          have hOut := ih ni (by have := shortens cont; omega) hRun
          omega
  have hClearClock : ∀ {cur out : Tcp M Bf Rn Rw Ow} {now' : U64},
      (if cur.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem cur now' else ok cur) = ok out →
      out.clock = cur.clock := by
    intro cur out now' hRun
    split at hRun
    · rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at hRun
      split at hRun
      · rw [TcpEffect.Tcp.clear_deferred_eq] at hRun
        simp only [lift, bind_ok] at hRun
        split at hRun
        · obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
          obtain rfl := Library.ok_inj hRun; rfl
        · obtain rfl := Library.ok_inj hRun; rfl
      · obtain rfl := Library.ok_inj hRun; rfl
    · obtain rfl := Library.ok_inj hRun; rfl
  rw [TcpEffect.Tcp.choose_len_eq, clock_at_eq, bind_ok] at run
  have hNow1 : (clockAt now).val = callTime now := clockAt_val now
  split at run
  · obtain ⟨⟨eff, clocked⟩, hClock, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have hEq := hClock.symm.trans (TcpLayerStepClock.step_clock_eq mem s (clockAt now))
    obtain ⟨hEff, hClocked⟩ := Prod.mk.inj (Library.ok_inj hEq)
    have hEffVal : eff.val = max s.clock.val (callTime now) := by
      rw [hEff, effNow_val, show callTime (clockAt now) = callTime now by
        unfold callTime; rw [hNow1]; exact Nat.min_eq_left (by unfold callTime; omega), Nat.max_comm]
    have hClkVal : clocked.clock.val = max s.clock.val (callTime now) := by
      rw [hClocked, stepped_eq, ← hEff]; exact hEffVal
    obtain ⟨cleared, hClear, run⟩ := Library.bind_ok_inv run
    have hClrVal : cleared.clock.val = max s.clock.val (callTime now) := by
      rw [hClearClock hClear, hClkVal]
    split at run
    · refine (TcpEffect.Tcp.chooseOwing_run run).keeps (P := (·.clock.val ≤ max s.clock.val (callTime now)))
        (fun _ _ _ _ kept => kept) (fun asked row t kept _ _ walk => ?_) (le_of_eq hClrVal)
      have := (TcpLayerColdWalk.frame_of_run walk).clock_le
      rw [hEffVal] at this
      exact this.trans (Nat.max_le.mpr ⟨kept, le_rfl⟩)
    · obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i pos
        obtain ⟨first, hFirst, hRun⟩ := Library.bind_ok_inv run
        have inside : first.val < count.val := by
          split at hFirst
          · obtain rfl := Library.ok_inj hFirst; assumption
          · obtain rfl := Library.ok_inj hFirst; exact pos
        have hOut := hWalk inside inside _ (Nat.le_refl _) hRun
        rw [hClrVal, hNow1, Nat.max_assoc, Nat.max_self] at hOut
        exact hOut
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact le_of_eq hClrVal
  · obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i pos
      obtain ⟨first, hFirst, hRun⟩ := Library.bind_ok_inv run
      have inside : first.val < count.val := by
        split at hFirst
        · obtain rfl := Library.ok_inj hFirst; assumption
        · obtain rfl := Library.ok_inj hFirst; exact pos
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 _ _ _ _ _ _ inside inside] at hRun
      have hOut := hWalk inside inside _ (Nat.le_refl _) hRun
      rw [hNow1] at hOut
      exact hOut
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact Nat.le_max_left _ _

/-- `prepare` moves the clock no later than `max s.clock.val (callTime now)`. -/
theorem prepare_clock_le {now : U64} {header} (run : (tcpTakes mem).LayerInst.prepare s now = ok (header, next)) :
    next.clock.val ≤ max s.clock.val (callTime now) :=
  choose_len_clock_le ((TcpEffect.Tcp.prepare_effect mem s now header next).mp run).chosen_len.choose_spec

/-- After `prepare` returns nothing, every connection not put off is quiet at `max s.clock.val (callTime now)`. -/
theorem QuietUnput.of_prepare_none (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {now : U64} (quiet : (tcpTakes mem).LayerInst.prepare s now = ok (none, next))
    (unput : ¬ PutOff mem next (tcpNameId nm)) :
    QuietUnput mem (max s.clock.val (callTime now)) nm next := by
  obtain ⟨_, _, base⟩ := rel
  have before := base.1.toRel
  obtain ⟨_, _, rows, _, _⟩ := before.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have far := before.clock_inv.clock_lt_far
  obtain ⟨-, -, -, none_⟩ := choose_len_facts mem laws.rows s _ now none count counted far
    (prepare_none_inv mem laws.rows s _ now count counted far quiet)
  obtain ⟨-, -, putOff, -, -⟩ := none_ rfl
  obtain ⟨_, _, _, again, after, _⟩ := (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus mem laws.buf
    laws.runs laws.rows laws.owed (config.after l) key).prepare now base.1
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (quiet.symm.trans again)
  have hClock := prepare_clock_le quiet
  have time := max_lt far (TcpLayerStepClock.callTime_lt_far now)
  refine ⟨hClock, fun row slot gen open_ => ?_⟩
  obtain ⟨owes, later⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet_of_tick mem now before quiet nm.row row slot
  have hOwes : row.owes = false := owes.resolve_right fun ⟨_, closed, _⟩ => open_ closed
  have hUnmarked : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    by_contra marked
    have rowsMask := after.toRel.host_queue.deferred_rows_sync ⟨nm.row, row, slot, open_, marked⟩
    have some_ : next.deferred_mask ≠ 0#u8 := fun zero => rowsMask (by simp [zero])
    exact unput ⟨(putOff some_).2.symm, nm.row, row, slot, by unfold slotRecordId; rw [gen], open_, marked⟩
  have notDef : ¬ isDefRow ((next.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := fun hDef =>
    hDef.2 hUnmarked
  exact ⟨hOwes, hUnmarked, (later (absurd · notDef)).1 time⟩

/-- Running timers at a time up to `t` leaves a quiet row untouched or closes a timed-out half-open row. What the call
puts off first is another row's segment. -/
theorem QuietUnput.of_run_timers (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s)
    {now : U64} (by_ : callTime now ≤ t) (run : Tcp.run_timers mem s now = ok next) :
    QuietUnput mem t nm next := by
  obtain ⟨_, _, _, tick, _, _, free, putOff, told, clock, -, walk⟩ := TcpEffect.run_timers_ran mem run
  have drained := TcpEffect.put_off_firsts_ran mem (P := QuietUnput mem t nm) putOff (quiet.of_unblocked laws free)
    (fun _ held => held)
    (fun held offered put =>
      have ⟨held, other⟩ := held.of_prepare laws by_ offered
      held.of_deferred laws other by_ put)
    fun held offered => (held.of_prepare laws by_ offered).1
  obtain ⟨ready, tickLe⟩ := of_step_clock (drained.of_unblocked laws told) by_ clock
  refine walk (QuietUnput mem t nm) ready fun at_ cur after _ step hq => ?_
  have rest : after = { cur with
      rows := after.rows, reports_owed := after.reports_owed, advice_owed := after.advice_owed } := by
    unfold TcpEffect.timersAt at step
    obtain ⟨⟨slot, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases slot with
    | none => cases Library.ok_inj step; rfl
    | some => obtain ⟨_, _, step⟩ := Library.bind_ok_inv step; cases Library.ok_inj step; rfl
  have clockAfter : after.clock.val ≤ t := by rw [rest]; exact hq.1
  by_cases here : at_ = nm.row
  · subst here
    have orig := step
    unfold TcpEffect.timersAt at step
    obtain ⟨⟨slot, back⟩, hMut, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases slot with
    | none =>
      obtain rfl := Library.ok_inj step
      exact quiet_of_same_slot hq hq.1
        (congrArg _ (laws.rows.2.2.2 _ _ _ hMut))
        (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
          (laws.rows.2.2.2 _ _ _ hMut))
    | some row =>
      by_cases active : row.generation = nm.generation ∧ row.incarnation.state ≠ .Closed
      · obtain ⟨_, _, hRead, hEdit⟩ := laws.rows.1 cur.rows nm.row
        obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
        obtain ⟨⟨⟨_, _⟩, left⟩, hRow, step⟩ := Library.bind_ok_inv step
        obtain rfl := Library.ok_inj step
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 cur.rows nm.row row back hMut left
        refine ⟨hq.1, fun found ⟨n, counted, inside, hFound⟩ _ open_ => ?_⟩
        rw [reads nm.row, ite_eq_left rfl] at hFound
        obtain rfl := Option.some.inj (Library.ok_inj hFound)
        have prior : SlotSome mem cur nm.row row := ⟨n, sameCount.symm.trans counted, inside, hRead⟩
        have ⟨owes, clear, wake⟩ := hq.2 row prior active.1 active.2
        have notDue : ¬ row.incarnation.timers.wake ≤ tick := by
          rw [UScalar.le_equiv]; omega
        unfold TcpEffect.rowTimers at hRow
        simp only [notDue, ↓reduceIte, bind_ok, uncurry_apply_pair, TcpEffect.end_half_open_eq] at hRow
        split at hRow
        · simp only [Std.bind_assoc, bind_ok, uncurry_apply_pair] at hRow
          obtain ⟨ended, hDel, hRow⟩ := Library.bind_ok_inv hRow
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hRow
          obtain ⟨_, _, _, -, -, -, hClose⟩ :=
            (TcpEffect.delete_timed_out_effect _ _ _ _ row .UserTimeout ended).mp hDel
          rw [TcpEffect.close_row_eq] at hClose
          obtain rfl := Library.ok_inj hClose
          exact absurd rfl open_
        · simp only [bind_ok, uncurry_apply_pair] at hRow
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hRow
          exact ⟨owes, clear, wake⟩
      · have kept := ((RowsKept.refl cur).of_timers_at (laws := laws) orig).holders
        refine quiet_of_held_inactive kept clockAfter fun found ⟨_, _, _, hFound⟩ => ?_
        obtain ⟨_, _, hRead, hEdit⟩ := laws.rows.1 cur.rows nm.row
        obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
        obtain rfl := Option.some.inj (Library.ok_inj (hFound.symm.trans hRead))
        exact Classical.not_and_iff_not_or_not.mp active |>.imp_right Classical.not_not.mp
  · unfold TcpEffect.timersAt at step
    obtain ⟨⟨slot, back⟩, hMut, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases slot with
    | none =>
      obtain rfl := Library.ok_inj step
      exact quiet_of_same_slot hq hq.1
        (congrArg _ (laws.rows.2.2.2 _ _ _ hMut))
        (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r nm.row)
          (laws.rows.2.2.2 _ _ _ hMut))
    | some row =>
      obtain ⟨⟨⟨_, _⟩, left⟩, _, step⟩ := Library.bind_ok_inv step
      obtain rfl := Library.ok_inj step
      obtain ⟨sameCount, reads⟩ := laws.rows.2.1 cur.rows at_ row back hMut left
      exact quiet_of_same_slot hq hq.1 sameCount ((reads nm.row).trans (ite_eq_right (Ne.symm here)))

end TcpTop
