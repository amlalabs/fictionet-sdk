import TcpLayer.Effect.Tcp.PutOffFirsts
import TcpLayer.Lemmas.NoHangs.Fixed.ChooseKeeps
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts
import TcpLayer.Top.Calls.EmptyOwedCalls

/-! # Resets owed after an empty quiet point across `Layer::prepare`

`OwedFromPutOff.of_prepare` shows that `Layer::prepare` at a time up to `t` preserves
`OwedFromPutOff mem t P mid` and certifies `NotPreparedFrom mem P next`. Only a row whose timers already
wake by `t` (hence carrying `P`) can expire its keep-alive probes and queue a new active reset,
which keeps `P` on both the row and the host owed ring. `OwedFromPutOff.of_run_timers` is here too, since `run_timers`
prepares first. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open TcpLayerTopQuietUnput TcpLayerTopEmptyOwed
open TcpLayerTopTimersQuiet (FullRing)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {mid s next : Tcp M Bf Rn Rw Ow} {t : Nat} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}

private theorem slot_step_keeps_owed (laws : TcpStorageLaws mem)
    {cur cur' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {o : Option Usize}
    (nowLe : now.val ≤ t) (hCur : OwedFromPutOff mem t P mid cur) (run : Tcp.offer mem cur at_ now = ok (o, cur')) :
    OwedFromPutOff mem t P mid cur' := by
  have handleReset : ∀ {s0 s1 : Tcp M Bf Rn Rw Ow} {o1 : Option Usize},
      OwedFromPutOff mem t P mid s0 → Tcp.offer_reset mem s0 at_ now = ok (o1, s1) →
      OwedFromPutOff mem t P mid s1 := by
    intro s0 s1 o1 hS0 hOR
    rw [TcpEffect.Tcp.offer_reset_eq] at hOR
    obtain ⟨_, _, hOR⟩ := Library.bind_ok_inv hOR
    dsimp only at hOR
    split at hOR
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hOR; exact hS0
    · obtain ⟨⟨_, sMid⟩, hClk, hOR⟩ := Library.bind_ok_inv hOR
      simp only [uncurry_apply_pair] at hOR
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hClk.symm.trans (TcpLayerStepClock.step_clock_eq mem s0 now)))
      have hMid := kept_of_stepped hS0 ((TcpLayerStepClock.callTime_le now).trans nowLe)
      obtain ⟨⟨slot, back⟩, hMut, hOR⟩ := Library.bind_ok_inv hOR
      simp only [uncurry_apply_pair] at hOR
      cases slot with
      | none =>
        dsimp only at hOR; obtain ⟨-, rfl⟩ := Library.ok_pair_inj hOR
        exact kept_of_none_mut laws hMid hMut rfl rfl hMid.ring
      | some row =>
        dsimp only at hOR
        cases hRst : row.reset with
        | None =>
          rw [hRst] at hOR; obtain ⟨-, rfl⟩ := Library.ok_pair_inj hOR
          exact kept_of_same_mut laws hMid hMut rfl rfl hMid.ring
        | Owed ends seqNo tos hop tsP tsV tsE =>
          rw [hRst] at hOR
          obtain ⟨⟨st1, b⟩, hSt, hOR⟩ := Library.bind_ok_inv hOR
          simp only [uncurry_apply_pair] at hOR
          obtain ⟨b1, hB1, hOR⟩ := Library.bind_ok_inv hOR
          obtain ⟨s2, hOwe, hOR⟩ := Library.bind_ok_inv hOR
          obtain ⟨_, _, hOR⟩ := Library.bind_ok_inv hOR
          obtain ⟨_, _, hOR⟩ := Library.bind_ok_inv hOR
          obtain ⟨_, _, hOR⟩ := Library.bind_ok_inv hOR
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hOR
          have hStEq : st1 = row.incarnation.state ∧ (row.incarnation.state ≠ .Closed → b1 = row.owes) := by
            cases hS : row.incarnation.state <;> rw [hS] at hSt <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hSt
            · exact ⟨rfl, fun h => absurd rfl h⟩
            all_goals (obtain rfl := Library.ok_inj hB1; exact ⟨rfl, fun _ => rfl⟩)
          let repl : conn.Conn Bf Rn :=
            { row with incarnation := { row.incarnation with state := st1 }, owes := b1, reset := .None }
          let sCleared : Tcp M Bf Rn Rw Ow := { stepped s0 now with rows := back (some repl) }
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 (stepped s0 now).rows at_ row back hMut repl
          obtain ⟨others, here, -⟩ := slot_write laws hMut (after := sCleared) rfl
          have hCleared : OwedFromPutOff mem t P mid sCleared := by
            refine ⟨hMid.early, hMid.clock, counted_of_sameCount hMid sameCount, fun i found sr paired => ?_,
              rowResets_of_write_slot laws hMid hMut rfl (.inr rfl), hMid.ring⟩
            by_cases chosen : i = at_
            · subst chosen
              obtain ⟨rfl, hOldSlot⟩ := here found sr
              have paired0 : HasFourTuple row.incarnation.state := by simpa [repl, hStEq.1] using paired
              rcases hMid.openRows i row hOldSlot paired0 with hP | hQ
              · exact .inl hP
              · exact .inr ⟨hMid.clock, fun r sr' hg ho => by
                  obtain ⟨rfl, _⟩ := here r sr'
                  have ho0 : row.incarnation.state ≠ .Closed := by simpa [repl, hStEq.1] using ho
                  have ⟨hOw, hClr, hWk⟩ := hQ.2 row hOldSlot hg ho0
                  exact ⟨(hStEq.2 ho0).trans hOw, hClr, hWk⟩⟩
            · have hOldSlot := (others i found chosen).mp sr
              rcases hMid.openRows i found hOldSlot paired with hP | hQ
              · exact .inl hP
              · exact .inr (quiet_of_same_slot hQ hMid.clock sameCount ((reads i).trans (ite_eq_right chosen)))
          obtain ⟨_, _, hSeen, hEdit⟩ := laws.rows.1 (stepped s0 now).rows at_
          obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans hMut))
          have hPEnds : P ends.network (tos &&& 252#u8) ∨ FullRing mem mid :=
            hMid.rowResets at_ row ends seqNo tos hop tsP tsV tsE (slotSome_of_read laws hMid.counted hSeen) hRst
          obtain ⟨_, _, _, hOweFrame⟩ := TcpEffect.owe_with_ts_frame mem hOwe
          have oweRing : ∀ sC, OwedFromPutOff mem t P mid sC →
              Tcp.owe_with_ts mem sC ends (.Reset seqNo) tos hop tsP tsV tsE = ok s2 →
              RingFrom mem P mid s2 := by
            intro sC hC hO
            cases (TcpEffect.owe_with_ts_effect mem sC ends (.Reset seqNo) tos hop tsP tsV tsE s2).mp hO with
            | none h => cases h
            | advise h => cases h
            | resetAck h => cases h
            | reset _ qRun => exact queue_owed_ring laws hC hPEnds qRun
          have hS2Ring := oweRing sCleared hCleared hOwe
          rw [hOweFrame] at hS2Ring ⊢
          exact ⟨hCleared.early, hCleared.clock, hCleared.counted, hCleared.openRows, hCleared.rowResets, hS2Ring⟩
  have handleTail : ∀ {s0 s1 : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
      {back : Option (conn.Conn Bf Rn) → Rw} {o1 : Option Usize},
      OwedFromPutOff mem t P mid s0 →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s0.rows at_ = ok (some row, back) →
      (if row.owes then
        (do
          let (r, b1) ← match row.reset with
            | conn.Reset.None => ok (conn.Reset.None, true)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
          if b1 then do
            let (i, eff1) ← if now > s0.clock then ok (now, now) else ok (s0.clock, s0.clock)
            let (planned, row1, b2) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r } s0.key s0.micros s0.built eff1
            let (b3, row2, planned1) ← if planned = PLAN_AGAIN then do
                let (planned2, row3, b4) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row1 s0.key s0.micros b2 eff1
                ok (b4, row3, planned2)
              else ok (b2, row1, planned)
            if planned1 != 1#u8 then ok (none, { s0 with rows := back (some row2), clock := i, built := b3 })
            else do
              let len ← output.Built.length b3
              ok (some len, { s0 with rows := back (some row2), clock := i, built := b3, prepared := .Row at_ })
          else Tcp.offer_reset mem { s0 with rows := back (some { row with reset := r }) } at_ now)
        else ok (none, { s0 with rows := back (some row) })) = ok (o1, s1) →
      OwedFromPutOff mem t P mid s1 := by
    intro s0 s1 row back o1 hS0 hMut hTail
    split at hTail
    · rename_i hOwes
      obtain ⟨⟨r, b1⟩, hRstMatch, hTail⟩ := Library.bind_ok_inv hTail
      simp only [uncurry_apply_pair] at hTail
      have hReq : r = row.reset := by
        cases hR : row.reset <;> rw [hR] at hRstMatch <;> exact (Library.ok_pair_inj hRstMatch).1.symm
      subst hReq
      split at hTail
      · obtain ⟨⟨i, eff1⟩, hEff1, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        have hILe : i.val ≤ t := by
          split at hEff1 <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hEff1; first | exact nowLe | exact hS0.clock)
        obtain ⟨⟨planned, row1, b2⟩, hP1, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        obtain ⟨⟨b3, row2, planned1⟩, hP2, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        have hR1 := plan_row_reset_ends hP1
        have hR2 : row2.reset = row.reset ∧ row2.incarnation.state = row.incarnation.state ∧
            row2.incarnation.ends = row.incarnation.ends ∧ rowTos row2 = rowTos row := by
          split at hP2
          · obtain ⟨⟨_, row3, _⟩, hP2', hP2⟩ := Library.bind_ok_inv hP2
            simp only [uncurry_apply_pair] at hP2
            obtain ⟨_, rfl, _⟩ := ok_triple_inj hP2
            obtain ⟨hR, hS, hE, hT⟩ := plan_row_reset_ends hP2'
            exact ⟨hR.trans hR1.1, hS.trans hR1.2.1, hE.trans hR1.2.2.1, hT.trans hR1.2.2.2⟩
          · obtain ⟨_, rfl, _⟩ := ok_triple_inj hP2; exact hR1
        have hShape : s1.rows = back (some row2) ∧ s1.clock = i ∧
            RingFrom mem P mid s1 := by
          split at hTail
          · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail; exact ⟨rfl, rfl, hS0.ring⟩
          · obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail; exact ⟨rfl, rfl, hS0.ring⟩
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s0.rows at_ row back hMut row2
        obtain ⟨others, here, -⟩ := slot_write laws hMut hShape.1
        refine ⟨hS0.early, hShape.2.1 ▸ hILe,
          counted_of_sameCount hS0 ((congrArg _ hShape.1).trans sameCount),
          fun j found sr paired => ?_,
          rowResets_of_write_slot laws hS0 hMut hShape.1 (.inl hR2.1),
          hShape.2.2⟩
        by_cases chosen : j = at_
        · subst chosen
          obtain ⟨rfl, hOldSlot⟩ := here found sr
          have paired0 : HasFourTuple row.incarnation.state := hR2.2.1 ▸ paired
          rcases hS0.openRows j row hOldSlot paired0 with hP | hQ
          · exact .inl (hR2.2.2.1.symm ▸ hR2.2.2.2.symm ▸ hP)
          · have hOpen : row.incarnation.state ≠ .Closed := fun c => by rw [c] at paired0; exact paired0
            have hNoOwes := (hQ.2 row hOldSlot rfl hOpen).1
            rw [hOwes] at hNoOwes; cases hNoOwes
        · have hOldSlot := (others j found chosen).mp sr
          rcases hS0.openRows j found hOldSlot paired with hP | hQ
          · exact .inl hP
          · exact .inr (quiet_of_same_slot hQ (hShape.2.1 ▸ hILe) ((congrArg _ hShape.1).trans sameCount)
              ((congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r j) hShape.1).trans
                ((reads j).trans (ite_eq_right chosen))))
      · have hS' : OwedFromPutOff mem t P mid { s0 with rows := back (some { row with reset := row.reset }) } :=
          kept_of_same_mut laws hS0 hMut rfl rfl hS0.ring
        exact handleReset hS' hTail
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
      exact kept_of_same_mut laws hS0 hMut rfl rfl hS0.ring
  have handleAfterTick : ∀ {s0 : Tcp M Bf Rn Rw Ow} {eff : U64},
      OwedFromPutOff mem t P mid s0 → eff.val ≤ t →
      (∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some r) →
        r.incarnation.timers.wake.val ≤ eff.val) →
      Tcp.offer_after_tick mem s0 at_ now eff = ok (o, cur') →
      OwedFromPutOff mem t P mid cur' := by
    intro s0 eff hS0 hEffLe hWakeAt hAT
    rw [TcpEffect.Tcp.offer_after_tick_eq] at hAT
    obtain ⟨⟨slot, back⟩, hMut, hAT⟩ := Library.bind_ok_inv hAT
    simp only [uncurry_apply_pair] at hAT
    cases slot with
    | none =>
      dsimp only at hAT; obtain ⟨-, rfl⟩ := Library.ok_pair_inj hAT
      exact kept_of_none_mut laws hS0 hMut rfl rfl hS0.ring
    | some row =>
      dsimp only at hAT
      obtain ⟨_, _, hSeen0, hEdit0⟩ := laws.rows.1 s0.rows at_
      obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit0.symm.trans hMut))
      have hRowWake : row.incarnation.timers.wake.val ≤ eff.val := hWakeAt row hSeen0
      obtain ⟨⟨⟨rep, adv⟩, ticked⟩, hTickIf, hAT⟩ := Library.bind_ok_inv hAT
      simp only [uncurry_apply_pair] at hAT
      obtain ⟨⟨t1, b⟩, hT1, hAT⟩ := Library.bind_ok_inv hAT
      simp only [uncurry_apply_pair] at hAT
      have hT1Eq : t1 = back (some ticked) := by split at hT1 <;> exact (Library.ok_pair_inj hT1).1.symm
      subst hT1Eq
      obtain ⟨b1, _, hAT⟩ := Library.bind_ok_inv hAT
      let s1 : Tcp M Bf Rn Rw Ow := { s0 with rows := back (some ticked), reports_owed := b, advice_owed := b1, clock := eff }
      have hNotFar : eff.val < seq.FAR.val := lt_of_le_of_lt hEffLe hS0.far
      have hTickStep :
          (ticked = row) ∨
          (row.incarnation.timers.wake.val ≤ eff.val ∧
            ((ticked.reset = row.reset ∧ (HasFourTuple ticked.incarnation.state →
              HasFourTuple row.incarnation.state ∧ ticked.incarnation.ends = row.incarnation.ends ∧
                rowTos ticked = rowTos row)) ∨
            (HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .Closed ∧
              ticked.incarnation.state = .Closed ∧
              ∃ seqNo hop tsP tsV tsE,
                ticked.reset = .Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE))) := by
        rw [TcpEffect.tick_if_not_deferred_eq] at hTickIf
        split at hTickIf
        · obtain ⟨row1, hTick, hTickIf⟩ := Library.bind_ok_inv hTickIf
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf
          rcases tick_reset_step hNotFar hTick with hSame | ⟨hWake, hF, hO, hC, hOw⟩
          · exact .inr ⟨hRowWake, .inl hSame⟩
          · exact .inr ⟨hWake, .inr ⟨hF, hO, hC, hOw⟩⟩
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf; exact .inl rfl
      obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s0.rows at_ row back hMut ticked
      obtain ⟨others, here, -⟩ := slot_write laws hMut (after := s1) rfl
      have hS1 : OwedFromPutOff mem t P mid s1 := by
        refine ⟨hS0.early, hEffLe, counted_of_sameCount hS0 sameCount,
          fun i found sr paired => ?_, fun i found ends seqNo tos hop tsP tsV tsE sr hR => ?_,
          hS0.ring⟩
        · by_cases chosen : i = at_
          · subst chosen
            obtain ⟨rfl, hOldSlot⟩ := here found sr
            rcases hTickStep with rfl | ⟨hDue, ⟨-, hEnds⟩ | ⟨-, -, hC, -⟩⟩
            · rcases hS0.openRows i found hOldSlot paired with hP | hQ
              · exact .inl hP
              · exact .inr ⟨hEffLe, fun r sr' hg ho => by obtain ⟨rfl, _⟩ := here r sr'; exact hQ.2 r hOldSlot hg ho⟩
            · obtain ⟨hF0, hEqE, hEqT⟩ := hEnds paired
              rcases hS0.openRows i row hOldSlot hF0 with hP | hQ
              · exact .inl (hEqE ▸ hEqT ▸ hP)
              · have hOpen : row.incarnation.state ≠ .Closed := fun c => by rw [c] at hF0; exact hF0
                have hWake := (hQ.2 row hOldSlot rfl hOpen).2.2; omega
            · rw [hC] at paired; exact paired.elim
          · have hOldSlot := (others i found chosen).mp sr
            rcases hS0.openRows i found hOldSlot paired with hP | hQ
            · exact .inl hP
            · exact .inr (quiet_of_same_slot hQ hEffLe sameCount ((reads i).trans (ite_eq_right chosen)))
        · by_cases chosen : i = at_
          · subst chosen
            obtain ⟨rfl, hOldSlot⟩ := here found sr
            rcases hTickStep with rfl | ⟨hDue, ⟨hSame, -⟩ | ⟨hF0, hO0, -, _, _, _, _, _, hOw⟩⟩
            · exact hS0.rowResets i found ends seqNo tos hop tsP tsV tsE hOldSlot hR
            · exact hS0.rowResets i row ends seqNo tos hop tsP tsV tsE hOldSlot (hSame.symm.trans hR)
            · rw [hOw] at hR; cases hR
              rw [show rowTos row &&& 252#u8 = rowTos row from tos_mask_idem row.settings.tos]
              rcases hS0.openRows i row hOldSlot hF0 with hP | hQ
              · exact .inl hP
              · have hWake := (hQ.2 row hOldSlot rfl hO0).2.2; omega
          · exact hS0.rowResets i found ends seqNo tos hop tsP tsV tsE ((others i found chosen).mp sr) hR
      obtain ⟨⟨o1, back1⟩, hMut1, hAT⟩ := Library.bind_ok_inv hAT
      simp only [uncurry_apply_pair] at hAT
      cases o1 with
      | none =>
        dsimp only at hAT; obtain ⟨-, rfl⟩ := Library.ok_pair_inj hAT
        exact kept_of_none_mut laws hS1 hMut1 rfl rfl hS1.ring
      | some row2 =>
        dsimp only at hAT
        exact handleTail hS1 hMut1 hAT
  -- Main single-slot step
  rw [TcpEffect.Tcp.offer_eq] at run
  obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases slot with
  | none =>
    dsimp only at run; obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact kept_of_none_mut laws hCur hMut rfl rfl hCur.ring
  | some row =>
    dsimp only at run
    split at run
    · obtain ⟨eff, hEff, run⟩ := Library.bind_ok_inv run
      have hEffLe : eff.val ≤ t := by
        split at hEff <;> (obtain rfl := Library.ok_inj hEff; first | exact hCur.clock | exact nowLe)
      split at run
      · rename_i hDue
        have hWakeAt : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            (back (some row)) at_ = ok (some r) → r.incarnation.timers.wake.val ≤ eff.val := by
          intro r hRead
          have ⟨_, reads⟩ := laws.rows.2.1 cur.rows at_ row back hMut row
          rw [reads at_, ite_eq_left rfl] at hRead
          obtain rfl := Option.some.inj (Library.ok_inj hRead)
          rwa [UScalar.le_equiv] at hDue
        have hCur' : OwedFromPutOff mem t P mid { cur with rows := back (some row) } :=
          kept_of_same_mut laws hCur hMut rfl rfl hCur.ring
        exact handleAfterTick hCur' hEffLe hWakeAt run
      · exact handleTail hCur hMut run
    · exact handleTail hCur hMut run

theorem OwedFromPutOff.of_prepare (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s)
    {now : U64} (by_ : callTime now ≤ t) {header}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (header, next)) :
    OwedFromPutOff mem t P mid next ∧ NotPreparedFrom mem P next := by
  have ran := (TcpEffect.Tcp.prepare_effect mem s now header next).mp run
  obtain ⟨chosen, choice⟩ := ran.chosen_len
  have ⟨hKept, idle⟩ := TcpLayerNoHangs.choose_len_keeps (P := OwedFromPutOff mem t P mid)
    (fun _ below offer p => slot_step_keeps_owed laws
      (below.trans (by rw [effNow_val]; exact Nat.max_le.mpr ⟨by_, kept.clock⟩)) p offer)
    (fun _ p => ⟨p.early, p.clock, p.counted, p.openRows, p.rowResets, p.ring⟩)
    (fun clear => of_clear_if_needed_kept laws (kept_of_stepped kept by_) clear) (fun _ => kept) choice
  refine ⟨hKept, fun i row slot paired => ?_, fun reset => ?_⟩
  · obtain ⟨old, prior, gen, paired0, endsEq, tosEq⟩ :=
      SameRowEnds.of_prepare laws (nm := ⟨i, row.generation⟩) run row slot rfl paired
    rcases kept.openRows i old prior paired0 with hP | hQ
    · exact .inl (endsEq ▸ tosEq ▸ hP)
    · dsimp only at gen; rw [← gen]; exact .inr (hQ.of_prepare laws by_ run).2
  · cases chosen with
    | none => cases (idle rfl).symm.trans reset
    | some =>
      obtain ⟨-, -, _, reply, -⟩ := TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws
        kept.counted.choose_spec (kept.owed_ring laws) kept.ring.waiting choice reset
      exact reply.below

/-- `run_timers` puts off first segments, tells TCP to go on before and after, and runs the timers of each row. -/
theorem OwedFromPutOff.of_run_timers (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s)
    {now : U64} (by_ : callTime now ≤ t) (run : Tcp.run_timers mem s now = ok next) :
    OwedFromPutOff mem t P mid next := by
  obtain ⟨_, _, ready, _, _, _, free, putOff, told, clock, -, walk⟩ := TcpEffect.run_timers_ran mem run
  have drained := TcpEffect.put_off_firsts_ran mem (P := OwedFromPutOff mem t P mid) putOff (kept.of_unblocked laws free)
    (fun _ held => { held with })
    (fun held offered put =>
      have ⟨held, other⟩ := held.of_prepare laws by_ offered
      held.of_deferred laws other by_ put)
    fun held offered => (held.of_prepare laws by_ offered).1
  have readyKept := drained.of_unblocked laws told
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (clock.symm.trans (TcpLayerStepClock.step_clock_eq mem ready now))
  have hEffLe : (effNow ready now).val ≤ t := by rw [effNow_val]; exact Nat.max_le.mpr ⟨by_, readyKept.clock⟩
  refine walk (OwedFromPutOff mem t P mid) (kept_of_stepped readyKept by_) fun at_ cur after _ step hCur => ?_
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, back⟩, hMut, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none =>
    obtain rfl := Library.ok_inj step
    exact kept_of_none_mut laws hCur hMut rfl rfl hCur.ring
  | some row =>
    obtain ⟨⟨⟨rep1, adv1⟩, left⟩, hRow, step⟩ := Library.bind_ok_inv step
    obtain rfl := Library.ok_inj step
    unfold TcpEffect.rowTimers at hRow
    obtain ⟨⟨⟨_, _⟩, ticked⟩, hTickIf, hRow⟩ := Library.bind_ok_inv hRow
    simp only [uncurry_apply_pair] at hRow
    obtain ⟨⟨_, left'⟩, hEnd, hRow⟩ := Library.bind_ok_inv hRow
    simp only [uncurry_apply_pair] at hRow
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hRow
    have hNotFar : (effNow ready now).val < seq.FAR.val := lt_of_le_of_lt hEffLe hCur.far
    have hTickStep :
        (ticked = row) ∨
        (row.incarnation.timers.wake.val ≤ (effNow ready now).val ∧
          ((ticked.reset = row.reset ∧ (HasFourTuple ticked.incarnation.state →
            HasFourTuple row.incarnation.state ∧ ticked.incarnation.ends = row.incarnation.ends ∧
              rowTos ticked = rowTos row)) ∨
          (HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .Closed ∧
            ticked.incarnation.state = .Closed ∧
            ∃ seqNo hop tsP tsV tsE,
              ticked.reset = .Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE))) := by
      split at hTickIf
      · rename_i hDue
        have hDue' : row.incarnation.timers.wake.val ≤ (effNow ready now).val := by
          rwa [UScalar.le_equiv] at hDue
        rw [TcpEffect.tick_if_not_deferred_eq] at hTickIf
        split at hTickIf
        · obtain ⟨row1, hTick, hTickIf⟩ := Library.bind_ok_inv hTickIf
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf
          rcases tick_reset_step hNotFar hTick with hSame | ⟨-, hF, hO, hC, hOw⟩
          · exact .inr ⟨hDue', .inl hSame⟩
          · exact .inr ⟨hDue', .inr ⟨hF, hO, hC, hOw⟩⟩
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf; exact .inl rfl
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTickIf; exact .inl rfl
    have hEndStep : left'.reset = ticked.reset ∧ (left' = ticked ∨ left'.incarnation.state = .Closed) := by
      rw [TcpEffect.end_half_open_eq] at hEnd
      split at hEnd
      · obtain ⟨ended, hDel, hEnd⟩ := Library.bind_ok_inv hEnd
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj hEnd
        obtain ⟨_, _, _, -, -, -, hClose⟩ :=
          (TcpEffect.delete_timed_out_effect _ _ _ _ ticked .UserTimeout ended).mp hDel
        obtain ⟨hCR, hCC⟩ := close_row_reset hClose
        exact ⟨hCR, .inr hCC⟩
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj hEnd; exact ⟨rfl, .inl rfl⟩
    obtain ⟨sameCount, reads⟩ := laws.rows.2.1 cur.rows at_ row back hMut left'
    let sAfter : Tcp M Bf Rn Rw Ow := { cur with
      rows := back (some left')
      reports_owed := cur.reports_owed || rep1
      advice_owed := cur.advice_owed || adv1 }
    obtain ⟨others, here, -⟩ := slot_write laws hMut (after := sAfter) rfl
    refine ⟨hCur.early, hCur.clock, counted_of_sameCount hCur sameCount,
      fun i found slotF pairedF => ?_, fun i found ends seqNo tos hop tsP tsV tsE slotF hR => ?_,
      hCur.ring⟩
    · by_cases chosen : i = at_
      · subst chosen
        obtain ⟨rfl, hOldSlot⟩ := here found slotF
        rcases hEndStep.2 with rfl | hClosed
        · rcases hTickStep with rfl | ⟨hDue, ⟨-, hEnds⟩ | ⟨-, -, hC, -⟩⟩
          · rcases hCur.openRows i found hOldSlot pairedF with hP | hQ
            · exact .inl hP
            · exact .inr ⟨hCur.clock, fun r sr hg ho => by obtain ⟨rfl, _⟩ := here r sr; exact hQ.2 r hOldSlot hg ho⟩
          · obtain ⟨hF0, hEqE, hEqT⟩ := hEnds pairedF
            rcases hCur.openRows i row hOldSlot hF0 with hP | hQ
            · exact .inl (hEqE ▸ hEqT ▸ hP)
            · have hOpen : row.incarnation.state ≠ .Closed := fun c => by rw [c] at hF0; exact hF0
              have hWake := (hQ.2 row hOldSlot rfl hOpen).2.2; omega
          · rw [hC] at pairedF; exact pairedF.elim
        · rw [hClosed] at pairedF; exact pairedF.elim
      · have hOldSlot := (others i found chosen).mp slotF
        rcases hCur.openRows i found hOldSlot pairedF with hP | hQ
        · exact .inl hP
        · exact .inr (quiet_of_same_slot hQ hCur.clock sameCount ((reads i).trans (ite_eq_right chosen)))
    · by_cases chosen : i = at_
      · subst chosen
        obtain ⟨rfl, hOldSlot⟩ := here found slotF
        rw [hEndStep.1] at hR
        rcases hTickStep with rfl | ⟨hDue, ⟨hSame, -⟩ | ⟨hF0, hO0, -, _, _, _, _, _, hOw⟩⟩
        · exact hCur.rowResets i ticked ends seqNo tos hop tsP tsV tsE hOldSlot hR
        · exact hCur.rowResets i row ends seqNo tos hop tsP tsV tsE hOldSlot (hSame.symm.trans hR)
        · rw [hOw] at hR; cases hR
          rw [show rowTos row &&& 252#u8 = rowTos row from tos_mask_idem row.settings.tos]
          rcases hCur.openRows i row hOldSlot hF0 with hP | hQ
          · exact .inl hP
          · have hWake := (hQ.2 row hOldSlot rfl hO0).2.2; omega
      · exact hCur.rowResets i found ends seqNo tos hop tsP tsV tsE ((others i found chosen).mp slotF) hR

end TcpTop
