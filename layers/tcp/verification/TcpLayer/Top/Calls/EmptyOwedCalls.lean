import TcpLayer.Top.Calls.EmptyOwedSteps

/-! # Resets owed after an empty quiet point: non-prepare host calls

Every unblocking, lookup-failure, pull, settlement, learning, probe-due, held-text, timer,
wait-marking, emit, deferred and unsent call at a time up to `t` preserves `OwedFromPutOff mem t P`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open TcpLayerTopQuietUnput TcpLayerTopEmptyOwed
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpLayerTopEmptyOwed

open TcpTop (OwedFromPutOff QuietUnput SameRowEnds rowTos)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s next : Tcp M Bf Rn Rw Ow} {t : Nat} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}

theorem of_clear_if_needed_kept (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    {now : U64}
    (run : (if s.deferred_mask != 0#u8 then Tcp.maybe_clear_deferred mem s now else ok s) = ok next) :
    OwedFromPutOff mem t P next := by
  have hClock : next.clock.val ≤ t := by
    obtain ⟨nm, hQ, -⟩ := dummy_quiet (mem := mem) kept.clock
    exact (of_clear_if_needed laws hQ run).1
  have hEnds : ∀ nm, SameRowEnds mem nm s next := fun nm => by
    split at run
    · rename_i hMask
      rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run
      split at run
      · exact SameRowEnds.of_unblocked laws (by
          change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next
          rw [TcpEffect.Tcp.layer_unblocked_eq]; simp only [hMask, ↓reduceIte]; exact run)
      · obtain rfl := Library.ok_inj run; exact .refl s
    · obtain rfl := Library.ok_inj run; exact .refl s
  have hOwed : next.owed = s.owed ∧ next.owed_start = s.owed_start ∧ next.owed_len = s.owed_len := by
    split at run
    · rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run
      split at run
      · rw [TcpEffect.Tcp.clear_deferred_eq] at run
        simp only [lift, bind_ok] at run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
        · obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
      · obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩
  have ⟨hCount, hResets⟩ :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem next i row →
        row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8)) := by
    split at run
    · rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run
      split at run
      · have cleared := run
        rw [TcpEffect.Tcp.clear_deferred_eq] at run
        simp only [lift, bind_ok] at run
        split at run
        · obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run
          have hRel := RowsRel.of_clear_deferred (R := fun old row => row.reset = old.reset) laws
            (fun marked row => by
              cases marked
              · rfl
              · unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
                simp only [↓reduceIte]
                split
                · unfold TcpEffect.putOff TcpEffect.withMark; rfl
                · rfl) counted cleared
          exact ⟨hRel.count, rowResets_of_rowsRel kept hRel (fun _ _ _ h => .inl h)⟩
        · obtain rfl := Library.ok_inj run; exact ⟨rfl, kept.rowResets⟩
      · obtain rfl := Library.ok_inj run; exact ⟨rfl, kept.rowResets⟩
    · obtain rfl := Library.ok_inj run; exact ⟨rfl, kept.rowResets⟩
  exact ⟨kept.far, hClock, counted_of_sameCount kept hCount,
    openRows_step kept hEnds (fun _ hQ => of_clear_if_needed laws hQ run),
    hResets, (by rw [hOwed.1, hOwed.2.1, hOwed.2.2]; exact kept.ringStart),
    (by rw [hOwed.1, hOwed.2.1, hOwed.2.2]; exact kept.ringItems)⟩

end TcpLayerTopEmptyOwed

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s next : Tcp M Bf Rn Rw Ow} {t : Nat} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}

theorem OwedFromPutOff.of_unblocked (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok next) : OwedFromPutOff mem t P next := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok next at run
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · rename_i hMask
    have cleared := run
    rw [TcpEffect.Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    split at run
    · obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have hRel := RowsRel.of_clear_deferred (R := fun old row => row.reset = old.reset) laws
        (fun marked row => by
          cases marked
          · rfl
          · unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
            simp only [↓reduceIte]
            split
            · unfold TcpEffect.putOff TcpEffect.withMark; rfl
            · rfl) counted cleared
      exact ⟨kept.far, kept.clock, counted_of_sameCount kept hRel.count,
        openRows_step kept (fun _ => SameRowEnds.of_unblocked laws (by
          change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok _
          rw [TcpEffect.Tcp.layer_unblocked_eq]; simp only [hMask, ↓reduceIte]; exact cleared))
          (fun _ hQ => of_clear_deferred laws hQ cleared),
        rowResets_of_rowsRel kept hRel (fun _ _ _ h => .inl h),
        kept.ringStart, kept.ringItems⟩
    · obtain rfl := Library.ok_inj run
      exact ⟨kept.far, kept.clock, kept.counted, kept.openRows, kept.rowResets, kept.ringStart, kept.ringItems⟩
  · obtain rfl := Library.ok_inj run; exact kept

theorem OwedFromPutOff.of_failed_v6 (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    {now : U64} {token : U128}
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok next) : OwedFromPutOff mem t P next := by
  have run' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token =
      ok next := run
  have hFrame := (TcpLayerTop.failed_v6_frame run').1
  obtain ⟨sameCount, reads⟩ := TcpLayerTop.failed_v6_rows laws.rows run'
  refine ⟨kept.far, by rw [hFrame]; exact kept.clock, counted_of_sameCount kept sameCount,
    openRows_step kept (fun _ => SameRowEnds.of_failed_v6 laws run) (fun _ hQ => hQ.of_failed_v6 laws run),
    ?_, by rw [hFrame]; exact kept.ringStart, by rw [hFrame]; exact kept.ringItems⟩
  intro i row ends seqNo tos hop tsP tsV tsE ⟨n, counted, inside, read⟩ hReset
  rw [reads i] at read
  obtain ⟨o, _, hRead, _⟩ := laws.rows.1 s.rows i
  rw [hRead, bind_ok] at read
  cases o with
  | none => cases Library.ok_inj read
  | some old =>
    obtain rfl := Option.some.inj (Library.ok_inj read)
    have hSameR : (if token ≠ 0#u128 ∧ old.incarnation.wait_v6 = token then
        TcpEffect.failedResolutionRow old else old).reset = old.reset := by
      split <;> rfl
    exact kept.rowResets i old ends seqNo tos hop tsP tsV tsE
      ⟨n, sameCount.symm.trans counted, inside, hRead⟩ (hSameR.symm.trans hReset)

theorem OwedFromPutOff.of_pull (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    {now : U64} (by_ : callTime now ≤ t) {up}
    (run : (tcpTakes mem).pull s now = ok (up, next)) : OwedFromPutOff mem t P next := by
  have hOwed : next.owed = s.owed ∧ next.owed_start = s.owed_start ∧ next.owed_len = s.owed_len := by
    have spec := TcpLayerTopClosePull.takes_pull_spec mem s now
    have run' := run
    change (tcpTakes mem).pull s now = _ at spec
    rw [spec] at run'
    split at run'
    · let clocked : Tcp M Bf Rn Rw Ow :=
        if s.clock.val < (clockAt now).val then { s with clock := clockAt now } else s
      have hClkOwed : clocked.owed = s.owed ∧ clocked.owed_start = s.owed_start ∧
          clocked.owed_len = s.owed_len := by
        dsimp only [clocked]; split <;> exact ⟨rfl, rfl, rfl⟩
      have native := run'
      rw [TcpEffect.Tcp.pull_report_eq] at native
      obtain ⟨count, counted, _⟩ := Library.bind_ok_inv native
      obtain ⟨_, _, _, pulled, -⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows clocked count counted
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run'.symm.trans pulled)
      exact hClkOwed
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run'; exact ⟨rfl, rfl, rfl⟩
  have hRel := RowsRel.of_pull laws run
  obtain ⟨step, -⟩ := pull_gives_no_work laws run
  obtain ⟨nm, hQ, -⟩ := dummy_quiet (mem := mem) kept.clock
  refine ⟨kept.far, (hQ.of_pull laws by_ run).1, counted_of_sameCount kept hRel.count,
    openRows_step kept (fun _ => SameRowEnds.of_pull laws run) (fun _ h => h.of_pull laws by_ run),
    ?_, (by rw [hOwed.1, hOwed.2.1, hOwed.2.2]; exact kept.ringStart),
    (by rw [hOwed.1, hOwed.2.1, hOwed.2.2]; exact kept.ringItems)⟩
  intro i row ends seqNo tos hop tsP tsV tsE slot hReset
  rcases step.rows i row slot with ⟨-, hNone, -⟩ | ⟨old, prior, -, hSame, -⟩
  · rw [hNone] at hReset; cases hReset
  · exact kept.rowResets i old ends seqNo tos hop tsP tsV tsE prior (hSame.symm.trans hReset)

theorem OwedFromPutOff.of_settle (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    {at_ : Usize} {did : Bool} (run : Tcp.settle mem s at_ = ok (did, next)) :
    OwedFromPutOff mem t P next := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, hRead, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact kept
  | some row =>
    obtain ⟨b, hb, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact kept
    · rename_i hNotSkip
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have clearTail : ∀ {s1 : Tcp M Bf Rn Rw Ow}, OwedFromPutOff mem t P s1 →
          (do
            let (p, b2) ←
              match s1.prepared with
              | Prepared.Nothing => ok (Prepared.Nothing, false)
              | Prepared.Reset => ok (Prepared.Reset, false)
              | Prepared.Row p1 => do
                  let b3 ← if p1 = at_ then ok true else ok false
                  ok (s1.prepared, b3)
            let p1 ← if b2 then ok Prepared.Nothing else ok p
            let (o1, row_mut_back) ←
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows at_
            match o1 with
            | none =>
              let t1 := row_mut_back none
              ok (true, { s1 with rows := t1, prepared := p1 })
            | some row1 =>
              let row2 ← conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row1
              let t1 := row_mut_back (some row2)
              ok (true, { s1 with rows := t1, prepared := p1 })) = ok (did, next) →
          OwedFromPutOff mem t P next := by
        intro s1 hCur hTail
        obtain ⟨⟨_, _⟩, _, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        obtain ⟨p1, _, hTail⟩ := Library.bind_ok_inv hTail
        obtain ⟨⟨o1, back⟩, hMut, hTail⟩ := Library.bind_ok_inv hTail
        simp only [uncurry_apply_pair] at hTail
        cases o1 with
        | none =>
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
          exact kept_of_none_mut laws hCur hMut rfl rfl rfl rfl rfl
        | some row1 =>
          obtain ⟨row2, hReset, hTail⟩ := Library.bind_ok_inv hTail
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj hTail
          obtain ⟨-, -, -, -, -, -, hNone, -⟩ :=
            TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ _ _ hReset
          have hClosed2 := reset_closed_in_place_state (mem := mem) hReset
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s1.rows at_ row1 back hMut row2
          obtain ⟨others, here, -⟩ := slot_write laws hMut
            (after := { s1 with rows := back (some row2), prepared := p1 }) rfl
          refine ⟨hCur.far, hCur.clock, counted_of_sameCount hCur sameCount, fun i found sr paired => ?_,
            rowResets_of_write_slot laws hCur hMut rfl (.inr hNone), hCur.ringStart, hCur.ringItems⟩
          by_cases chosen : i = at_
          · subst chosen
            obtain ⟨rfl, _⟩ := here found sr
            rw [hClosed2] at paired; exact paired.elim
          · have hOldSlot := (others i found chosen).mp sr
            rcases hCur.openRows i found hOldSlot paired with hP | hQ
            · exact .inl hP
            · exact .inr (quiet_of_same_slot hQ hCur.clock sameCount ((reads i).trans (ite_eq_right chosen)))
      split at run
      · exact clearTail kept run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact kept
        · obtain ⟨s1, hFlush, run⟩ := Library.bind_ok_inv run
          have hS1 : OwedFromPutOff mem t P s1 := by
            have hClosed : row.incarnation.state = .Closed := by
              cases hSt : row.incarnation.state <;> simp [hSt] at hb
              · rfl
              all_goals obtain rfl := hb.symm; simp at hNotSkip
            cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp hFlush with
            | vacant slot => exact kept_of_none_mut laws kept slot rfl rfl rfl rfl rfl
            | quiet slot _ => exact kept_of_same_mut laws kept slot rfl rfl rfl rfl rfl
            | owed slot owedReset owe =>
              rename_i row0 back ends seqNo tos hop tsP tsV tsE
              obtain ⟨_, _, hSeen, hEdit⟩ := laws.rows.1 s.rows at_
              obtain rfl := congrArg Prod.fst (Library.ok_inj (hEdit.symm.trans slot))
              obtain rfl := Option.some.inj (Library.ok_inj (hRead.symm.trans hSeen))
              let sCleared : Tcp M Bf Rn Rw Ow :=
                { s with rows := back (some (TcpLayerFlushRowReset.flushed row)) }
              obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back slot
                (TcpLayerFlushRowReset.flushed row)
              obtain ⟨others, here, -⟩ := slot_write laws slot (after := sCleared) rfl
              have hCleared : OwedFromPutOff mem t P sCleared := by
                refine ⟨kept.far, kept.clock, counted_of_sameCount kept sameCount,
                  fun i found sr paired => ?_,
                  rowResets_of_write_slot laws kept slot rfl (.inr rfl),
                  kept.ringStart, kept.ringItems⟩
                by_cases chosen : i = at_
                · subst chosen
                  obtain ⟨rfl, _⟩ := here found sr
                  rw [TcpLayerFlushRowReset.flushed_incarnation, hClosed] at paired
                  exact paired.elim
                · have hOldSlot := (others i found chosen).mp sr
                  rcases kept.openRows i found hOldSlot paired with hP | hQ
                  · exact .inl hP
                  · exact .inr (quiet_of_same_slot hQ kept.clock sameCount ((reads i).trans (ite_eq_right chosen)))
              have hPEnds : P ends.network (tos &&& 252#u8) :=
                kept.rowResets at_ row ends seqNo tos hop tsP tsV tsE
                  (slotSome_of_read laws kept.counted hSeen) owedReset
              obtain ⟨_, _, _, hOweFrame⟩ := TcpEffect.owe_with_ts_frame mem owe
              have oweRing : ∀ sC, OwedFromPutOff mem t P sC →
                  Tcp.owe_with_ts mem sC ends (.Reset seqNo) tos hop tsP tsV tsE = ok s1 →
                  (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s1.owed = ok view →
                    s1.owed_start.val < view.val.length ∧ s1.owed_len.val ≤ view.val.length) ∧
                  (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s1.owed = ok view →
                    ∀ k, k < s1.owed_len.val →
                      ∀ item, view.val[(s1.owed_start.val + k) % view.val.length]? = some item →
                        P item.ends.network (item.tos &&& 252#u8)) := by
                intro sC hC hO
                cases (TcpEffect.owe_with_ts_effect mem sC ends (.Reset seqNo) tos hop tsP tsV tsE s1).mp hO with
                | none h => cases h
                | advise h => cases h
                | resetAck h => cases h
                | reset _ qRun => exact queue_owed_ring laws hC hPEnds qRun
              have hS1Ring := oweRing sCleared hCleared owe
              rw [hOweFrame] at hS1Ring ⊢
              exact ⟨hCleared.far, hCleared.clock, hCleared.counted, hCleared.openRows,
                hCleared.rowResets, hS1Ring.1, hS1Ring.2⟩
          exact clearTail hS1 run

theorem OwedFromPutOff.of_learned (kept : OwedFromPutOff mem t P s) {lesson}
    (run : (TcpLayerTopJoin.tcpLearns mem).learned s = ok (lesson, next)) :
    OwedFromPutOff mem t P next := by
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((TcpLayerTopJoin.learned_eq mem s).symm.trans run)
  exact ⟨kept.far, kept.clock, kept.counted, kept.openRows, kept.rowResets, kept.ringStart, kept.ringItems⟩

theorem OwedFromPutOff.of_probe_due (kept : OwedFromPutOff mem t P s) {now : U64}
    (by_ : callTime now ≤ t) {proto notice answer}
    (run : (tcpTakes mem).arrive s now (.ProbeDue proto notice) = ok (answer, next)) :
    OwedFromPutOff mem t P next := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem s now (.ProbeDue proto notice) = ok (answer, next) at run
  rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq] at run
  obtain ⟨⟨_, _⟩, hClock, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hClock.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
  exact kept_of_stepped kept by_

theorem OwedFromPutOff.of_held_text_waits (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    {now : U64} (by_ : callTime now ≤ t) (run : Tcp.held_text_waits mem s now = ok next) :
    OwedFromPutOff mem t P next := by
  cases untimed : s.text_untimed with
  | false =>
    obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect mem).mpr (.timed untimed)).symm.trans run)
    exact kept
  | true =>
    have hOwed : next.owed = s.owed ∧ next.owed_start = s.owed_start ∧ next.owed_len = s.owed_len := by
      cases (TcpEffect.held_text_waits_effect mem).mp run with
      | timed h => exact nomatch untimed.symm.trans h
      | walk => exact ⟨rfl, rfl, rfl⟩
    have rel := held_text_waits_walked laws untimed run
    obtain ⟨nm, hQ, -⟩ := dummy_quiet (mem := mem) kept.clock
    refine ⟨kept.far, (hQ.of_held_text_waits laws by_ run).1, counted_of_sameCount kept rel.count,
      openRows_step kept (fun _ => SameRowEnds.of_held_text_waits laws run)
        (fun _ h => h.of_held_text_waits laws by_ run),
      rowResets_of_rowsRel kept rel (fun _ old row hEq => by
        obtain ⟨_, _, _, -, hShape, -⟩ := TcpEffect.heldRow_shape (effNow s now) old
        rw [hEq, hShape]; exact .inl rfl),
      (by rw [hOwed.1, hOwed.2.1, hOwed.2.2]; exact kept.ringStart),
      (by rw [hOwed.1, hOwed.2.1, hOwed.2.2]; exact kept.ringItems)⟩

theorem OwedFromPutOff.of_run_timers (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    {now : U64} (by_ : callTime now ≤ t) (run : Tcp.run_timers mem s now = ok next) :
    OwedFromPutOff mem t P next := by
  obtain ⟨tick, clocked, ready, count, clockRun, clearRun, -, walk⟩ := TcpEffect.run_timers_ran mem run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
  have hEffLe : (effNow s now).val ≤ t := by rw [effNow_val]; exact Nat.max_le.mpr ⟨by_, kept.clock⟩
  have hReady := of_clear_if_needed_kept laws (kept_of_stepped kept by_) clearRun
  refine walk (OwedFromPutOff mem t P) hReady fun at_ cur after _ step hCur => ?_
  unfold TcpEffect.timersAt at step
  obtain ⟨⟨slot, back⟩, hMut, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases slot with
  | none =>
    obtain rfl := Library.ok_inj step
    exact kept_of_none_mut laws hCur hMut rfl rfl rfl rfl rfl
  | some row =>
    obtain ⟨⟨⟨rep1, adv1⟩, left⟩, hRow, step⟩ := Library.bind_ok_inv step
    obtain rfl := Library.ok_inj step
    unfold TcpEffect.rowTimers at hRow
    obtain ⟨⟨⟨_, _⟩, ticked⟩, hTickIf, hRow⟩ := Library.bind_ok_inv hRow
    simp only [uncurry_apply_pair] at hRow
    obtain ⟨⟨_, left'⟩, hEnd, hRow⟩ := Library.bind_ok_inv hRow
    simp only [uncurry_apply_pair] at hRow
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hRow
    have hNotFar : (effNow s now).val < seq.FAR.val := lt_of_le_of_lt hEffLe hCur.far
    have hTickStep :
        (ticked = row) ∨
        (row.incarnation.timers.wake.val ≤ (effNow s now).val ∧
          ((ticked.reset = row.reset ∧ (HasFourTuple ticked.incarnation.state →
            HasFourTuple row.incarnation.state ∧ ticked.incarnation.ends = row.incarnation.ends ∧
              rowTos ticked = rowTos row)) ∨
          (HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .Closed ∧
            ticked.incarnation.state = .Closed ∧
            ∃ seqNo hop tsP tsV tsE,
              ticked.reset = .Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE))) := by
      split at hTickIf
      · rename_i hDue
        have hDue' : row.incarnation.timers.wake.val ≤ (effNow s now).val := by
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
    refine ⟨hCur.far, hCur.clock, counted_of_sameCount hCur sameCount,
      fun i found slotF pairedF => ?_, fun i found ends seqNo tos hop tsP tsV tsE slotF hR => ?_,
      hCur.ringStart, hCur.ringItems⟩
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
          · exact hP
          · have hWake := (hQ.2 row hOldSlot rfl hO0).2.2; omega
      · exact hCur.rowResets i found ends seqNo tos hop tsP tsV tsE ((others i found chosen).mp slotF) hR

theorem OwedFromPutOff.of_waiting_for_v6 (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    {token : U128} (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok next) :
    OwedFromPutOff mem t P next := by
  have hRel := RowsRel.of_marked (R := fun old row => row.reset = old.reset) laws
    (fun _ => rfl) (fun _ => rfl) run
  have hFrame : next.clock = s.clock ∧ next.owed = s.owed ∧
      next.owed_start = s.owed_start ∧ next.owed_len = s.owed_len := by
    rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨_, _, _, _, rfl⟩ <;>
      exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨kept.far, hFrame.1 ▸ kept.clock, counted_of_sameCount kept hRel.count,
    openRows_step kept (fun _ => SameRowEnds.of_waiting_for_v6 laws run)
      (fun _ hQ => hQ.of_waiting_for_v6 laws run),
    rowResets_of_rowsRel kept hRel (fun _ _ _ h => .inl h),
    (by rw [hFrame.2.1, hFrame.2.2.1, hFrame.2.2.2]; exact kept.ringStart),
    (by rw [hFrame.2.1, hFrame.2.2.1, hFrame.2.2.2]; exact kept.ringItems)⟩

theorem NotPreparedFrom.of_waiting_for_v6 (laws : TcpStorageLaws mem)
    (notPrep : NotPreparedFrom mem P s) {token : U128}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok next) :
    NotPreparedFrom mem P next := by
  intro i row slot paired
  obtain ⟨old, prior, gen, paired0, endsEq, tosEq⟩ :=
    SameRowEnds.of_waiting_for_v6 laws (nm := ⟨i, row.generation⟩) run row slot rfl paired
  rcases notPrep i old prior paired0 with hP | hNP
  · exact .inl (endsEq ▸ tosEq ▸ hP)
  · dsimp only at gen; rw [← gen]; exact .inr (hNP.of_waiting_for_v6 laws run)

theorem OwedFromPutOff.of_emit (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    (notPrep : NotPreparedFrom mem P s) {now : U64} (by_ : callTime now ≤ t) {out out' : Slice U8}
    (run : (tcpTakes mem).LayerInst.emit s now out = ok (next, out')) : OwedFromPutOff mem t P next := by
  have orig := run
  obtain ⟨nm, hQ, hNP⟩ := dummy_quiet (mem := mem) kept.clock
  have hClock : next.clock.val ≤ t := (hQ.of_emit laws hNP by_ orig).1
  change Tcp.write_chosen mem s now out = ok (next, out') at run
  rw [TcpEffect.Tcp.write_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
  simp only [uncurry_apply_pair] at run
  have hClk := kept_of_stepped kept by_
  have ⟨hCount, hResets, hRingStart, hRingItems⟩ :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (stepped s now).rows ∧
      (∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem next i row →
        row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8)) ∧
      (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
        next.owed_start.val < view.val.length ∧ next.owed_len.val ≤ view.val.length) ∧
      (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
        ∀ k, k < next.owed_len.val →
          ∀ item, view.val[(next.owed_start.val + k) % view.val.length]? = some item →
            P item.ends.network (item.tos &&& 252#u8)) := by
    split at run
    · obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
      exact ⟨rfl, hClk.rowResets, hClk.ringStart, hClk.ringItems⟩
    · obtain ⟨⟨_, _⟩, reset, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
      obtain ⟨_, s1, taken, shape⟩ := TcpEffect.write_reset_frame reset
      have hRing := take_owed_ring hClk taken
      obtain ⟨_, _, _, _, hEq⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ taken
      rcases shape with rfl | rfl
      · exact ⟨by rw [hEq], by rw [hEq]; exact hClk.rowResets, hRing.1, hRing.2⟩
      · exact ⟨by rw [hEq], by rw [hEq]; exact hClk.rowResets, hRing.1, hRing.2⟩
    · rename_i j _
      obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨table, _⟩, hWrite, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have hShape : next.rows = table ∧ next.owed = (stepped s now).owed ∧
          next.owed_start = (stepped s now).owed_start ∧ next.owed_len = (stepped s now).owed_len := by
        split at run <;> (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl, rfl, rfl⟩)
      have hRS : ∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
          next.owed_start.val < view.val.length ∧ next.owed_len.val ≤ view.val.length := by
        rw [hShape.2.1, hShape.2.2.1, hShape.2.2.2]; exact hClk.ringStart
      have hRI : ∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
          ∀ k, k < next.owed_len.val →
            ∀ item, view.val[(next.owed_start.val + k) % view.val.length]? = some item →
              P item.ends.network (item.tos &&& 252#u8) := by
        rw [hShape.2.1, hShape.2.2.1, hShape.2.2.2]; exact hClk.ringItems
      cases slot with
      | none =>
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
        have hSame := laws.rows.2.2.2 _ _ _ hMut
        exact ⟨by rw [hShape.1, hSame],
          rowResets_of_same_rows hClk (by rw [hShape.1, hSame]) (fun i => by rw [hShape.1, hSame]),
          hRS, hRI⟩
      | some row =>
        obtain ⟨⟨_, _⟩, _, hWrite⟩ := Library.bind_ok_inv hWrite
        simp only [uncurry_apply_pair] at hWrite
        split at hWrite
        · obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
          obtain ⟨conn1, hSent, hWrite⟩ := Library.bind_ok_inv hWrite
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
          have hR := sent_reset_eq hSent
          exact ⟨(congrArg _ hShape.1).trans (laws.rows.2.1 _ j row back hMut conn1).1,
            rowResets_of_write_slot laws hClk hMut hShape.1 (.inl hR), hRS, hRI⟩
        · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hWrite
          exact ⟨(congrArg _ hShape.1).trans (laws.rows.2.1 _ j row back hMut row).1,
            rowResets_of_write_slot laws hClk hMut hShape.1 (.inl rfl), hRS, hRI⟩
  exact ⟨kept.far, hClock, counted_of_sameCount hClk hCount,
    openRows_step_notPrep kept notPrep (fun _ => SameRowEnds.of_emit laws orig)
      (fun _ h hN => h.of_emit laws hN by_ orig),
    hResets, hRingStart, hRingItems⟩

theorem OwedFromPutOff.of_deferred (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    (notPrep : NotPreparedFrom mem P s) {now : U64} (by_ : callTime now ≤ t)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok next) : OwedFromPutOff mem t P next := by
  have orig := run
  obtain ⟨nm, hQ, hNP⟩ := dummy_quiet (mem := mem) kept.clock
  have hClock : next.clock.val ≤ t := (hQ.of_deferred laws hNP by_ orig).1
  have hRel := RowsRel.of_deferred laws orig
  have hResets : ∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem next i row →
      row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8) :=
    rowResets_of_rowsRel kept (hRel.mono fun _ old row hR => by
      rcases hR with rfl | ⟨_, armed, hArm, rfl⟩
      · exact rfl
      · have hDefer : (TcpLayerTopTimersChosen.deferRow armed).reset = armed.reset := by
          unfold TcpLayerTopTimersChosen.deferRow; rfl
        exact hDefer.trans (arm_deferred_first_reset_eq hArm)) (fun _ _ _ h => .inl h)
  change Tcp.deferred_chosen mem s now = ok next at run
  rw [TcpEffect.Tcp.deferred_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
  simp only [uncurry_apply_pair] at run
  have hClk := kept_of_stepped kept by_
  have hRing : (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
      next.owed_start.val < view.val.length ∧ next.owed_len.val ≤ view.val.length) ∧
      (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
        ∀ k, k < next.owed_len.val →
          ∀ item, view.val[(next.owed_start.val + k) % view.val.length]? = some item →
            P item.ends.network (item.tos &&& 252#u8)) := by
    split at run
    · obtain rfl := Library.ok_inj run; exact ⟨hClk.ringStart, hClk.ringItems⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · simp only [lift, bind_ok] at run; obtain rfl := Library.ok_inj run
        exact ⟨hClk.ringStart, hClk.ringItems⟩
      · obtain ⟨⟨_, s2⟩, taken, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have hNext := Library.ok_inj run
        have hTake := take_owed_ring hClk taken
        rw [← hNext]; exact hTake
    · obtain ⟨⟨slot, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [lift, bind_ok] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run <;> (obtain rfl := Library.ok_inj run; exact ⟨hClk.ringStart, hClk.ringItems⟩)
  exact ⟨kept.far, hClock, counted_of_sameCount kept hRel.count,
    openRows_step_notPrep kept notPrep (fun _ => SameRowEnds.of_deferred laws orig)
      (fun _ h hN => h.of_deferred laws hN by_ orig),
    hResets, hRing.1, hRing.2⟩

private theorem of_unsent_chosen_kept (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    (notPrep : NotPreparedFrom mem P s) {now : U64} (by_ : callTime now ≤ t)
    (run : Tcp.unsent_chosen mem s now = ok next) : OwedFromPutOff mem t P next := by
  have orig := run
  have hClock : next.clock.val ≤ t := by
    obtain ⟨nm, hQ, hNP⟩ := dummy_quiet (mem := mem) kept.clock
    exact (hQ.of_unsent laws hNP by_ (why := .LocalNetwork) (by
      change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now .LocalNetwork = ok next
      rw [TcpEffect.Tcp.layer_unsent_eq]; exact orig)).1
  have hEnds : ∀ nm, SameRowEnds mem nm s next := fun nm =>
    SameRowEnds.of_unsent laws (why := .LocalNetwork) (by
      change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now .LocalNetwork = ok next
      rw [TcpEffect.Tcp.layer_unsent_eq]; exact orig)
  have hQuiet : ∀ nm, QuietUnput mem t nm s → NotPreparedFor mem nm s → QuietUnput mem t nm next := fun nm hQ hNP =>
    hQ.of_unsent laws hNP by_ (why := .LocalNetwork) (by
      change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now .LocalNetwork = ok next
      rw [TcpEffect.Tcp.layer_unsent_eq]; exact orig)
  rw [TcpEffect.Tcp.unsent_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clockRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem s now)))
  simp only [uncurry_apply_pair] at run
  have hClk := kept_of_stepped kept by_
  have ⟨hCount, hResets, hRingStart, hRingItems⟩ :
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (stepped s now).rows ∧
      (∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem next i row →
        row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8)) ∧
      (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
        next.owed_start.val < view.val.length ∧ next.owed_len.val ≤ view.val.length) ∧
      (∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
        ∀ k, k < next.owed_len.val →
          ∀ item, view.val[(next.owed_start.val + k) % view.val.length]? = some item →
            P item.ends.network (item.tos &&& 252#u8)) := by
    split at run
    · obtain rfl := Library.ok_inj run
      exact ⟨rfl, hClk.rowResets, hClk.ringStart, hClk.ringItems⟩
    · obtain ⟨⟨_, s2⟩, taken, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have hNext := Library.ok_inj run
      have hRing := take_owed_ring hClk taken
      obtain ⟨_, _, _, _, hEq⟩ := TcpLayerTopTimersBurst.take_owed_shape mem _ taken
      rw [← hNext]
      exact ⟨by rw [hEq], by rw [hEq]; exact hClk.rowResets, hRing.1, hRing.2⟩
    · rename_i j _
      obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨table, hWrite, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have hShape : next.rows = table ∧ next.owed = (stepped s now).owed ∧
          next.owed_start = (stepped s now).owed_start ∧ next.owed_len = (stepped s now).owed_len := by
        split at run <;> (obtain rfl := Library.ok_inj run; exact ⟨rfl, rfl, rfl, rfl⟩)
      have hRS : ∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
          next.owed_start.val < view.val.length ∧ next.owed_len.val ≤ view.val.length := by
        rw [hShape.2.1, hShape.2.2.1, hShape.2.2.2]; exact hClk.ringStart
      have hRI : ∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref next.owed = ok view →
          ∀ k, k < next.owed_len.val →
            ∀ item, view.val[(next.owed_start.val + k) % view.val.length]? = some item →
              P item.ends.network (item.tos &&& 252#u8) := by
        rw [hShape.2.1, hShape.2.2.1, hShape.2.2.2]; exact hClk.ringItems
      cases slot with
      | none =>
        obtain rfl := Library.ok_inj hWrite
        have hSame := laws.rows.2.2.2 _ _ _ hMut
        exact ⟨by rw [hShape.1, hSame],
          rowResets_of_same_rows hClk (by rw [hShape.1, hSame]) (fun i => by rw [hShape.1, hSame]),
          hRS, hRI⟩
      | some row =>
        obtain ⟨_, _, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨conn1, hSent, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain ⟨conn2, hRefused, hWrite⟩ := Library.bind_ok_inv hWrite
        obtain rfl := Library.ok_inj hWrite
        have hR := (refused_after_sent_reset_eq hRefused).trans (sent_reset_eq hSent)
        exact ⟨(congrArg _ hShape.1).trans (laws.rows.2.1 _ j row back hMut conn2).1,
          rowResets_of_write_slot laws hClk hMut hShape.1 (.inl hR),
          hRS, hRI⟩
  exact ⟨kept.far, hClock, counted_of_sameCount hClk hCount,
    openRows_step_notPrep kept notPrep hEnds hQuiet, hResets, hRingStart, hRingItems⟩

theorem OwedFromPutOff.of_unsent (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P s)
    (notPrep : NotPreparedFrom mem P s) {now : U64} (by_ : callTime now ≤ t)
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : (tcpTakes mem).LayerInst.unsent s now why = ok next) : OwedFromPutOff mem t P next := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why = ok next at run
  rw [TcpEffect.Tcp.layer_unsent_eq] at run
  cases why with
  | Arguments | NoRoute =>
    dsimp only at run
    split at run
    · exact kept.of_deferred laws notPrep by_ run
    all_goals exact of_unsent_chosen_kept laws kept notPrep by_ run
  | LocalNetwork =>
    dsimp only at run
    exact of_unsent_chosen_kept laws kept notPrep by_ run
  | TooLarge _ =>
    dsimp only at run
    rw [TcpEffect.Tcp.too_large_chosen_eq] at run
    split at run
    · exact of_unsent_chosen_kept laws kept notPrep by_ run
    · exact of_unsent_chosen_kept laws kept notPrep by_ run
    · rename_i j hPrep
      obtain ⟨⟨slot, back⟩, hMut, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases slot with
      | none =>
        have hSame := laws.rows.2.2.2 _ _ _ hMut
        have hS1 : OwedFromPutOff mem t P { s with rows := back none } := by rw [hSame]; exact kept
        have hNP1 : NotPreparedFrom mem P { s with rows := back none } := by rw [hSame]; exact notPrep
        exact of_unsent_chosen_kept laws hS1 hNP1 by_ run
      | some row =>
        obtain ⟨conn1, hLim, run⟩ := Library.bind_ok_inv run
        obtain ⟨sm, cg, pm, ow, rfl, -⟩ := TcpLayerTopTimersBurst.segment_limit_written hLim
        let s1 : Tcp M Bf Rn Rw Ow := { s with rows := back (some (TcpLayerTopTimersBurst.segmentWritten row sm cg pm ow)) }
        obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows j row back hMut
          (TcpLayerTopTimersBurst.segmentWritten row sm cg pm ow)
        obtain ⟨others, here, -⟩ := slot_write laws hMut (after := s1) rfl
        have hNP1 : NotPreparedFrom mem P s1 := fun i found sr paired => by
          by_cases chosen : i = j
          · subst chosen
            obtain ⟨rfl, hOldSlot⟩ := here found sr
            rcases notPrep i row hOldSlot paired with hP | hNP
            · exact .inl hP
            · exact .inr fun r sr' hg ho => by obtain ⟨rfl, _⟩ := here r sr'; exact hNP row hOldSlot hg ho
          · have hOldSlot := (others i found chosen).mp sr
            rcases notPrep i found hOldSlot paired with hP | hNP
            · exact .inl hP
            · exact .inr fun r sr' hg ho => hNP r ((others i r chosen).mp sr') hg ho
        have hS1 : OwedFromPutOff mem t P s1 := by
          refine ⟨kept.far, kept.clock, counted_of_sameCount kept sameCount, fun i found sr paired => ?_,
            rowResets_of_write_slot laws kept hMut rfl (.inl rfl), kept.ringStart, kept.ringItems⟩
          by_cases chosen : i = j
          · subst chosen
            obtain ⟨rfl, hOldSlot⟩ := here found sr
            have paired0 : HasFourTuple row.incarnation.state := paired
            rcases notPrep i row hOldSlot paired0 with hP | hNP
            · exact .inl hP
            · have hOpen : row.incarnation.state ≠ .Closed := fun c => by rw [c] at paired0; exact paired0
              exact absurd hPrep (hNP row hOldSlot rfl hOpen)
          · have hOldSlot := (others i found chosen).mp sr
            rcases kept.openRows i found hOldSlot paired with hP | hQ
            · exact .inl hP
            · exact .inr (quiet_of_same_slot hQ kept.clock sameCount ((reads i).trans (ite_eq_right chosen)))
        split at run
        · obtain ⟨⟨_, s2⟩, clockRun, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans (TcpLayerStepClock.step_clock_eq mem _ now)))
          exact kept_of_stepped (s := { s1 with prepared := .Nothing })
            ⟨hS1.far, hS1.clock, hS1.counted, hS1.openRows, hS1.rowResets, hS1.ringStart, hS1.ringItems⟩ by_
        · exact of_unsent_chosen_kept laws hS1 hNP1 by_ run
  | AddressUnreachable6 =>
    dsimp only at run
    obtain ⟨⟨table, prep, rep⟩, hMark, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have hMid : OwedFromPutOff mem t P { s with rows := table, prepared := prep, reports_owed := rep } ∧
        NotPreparedFrom mem P { s with rows := table, prepared := prep, reports_owed := rep } := by
      split at hMark
      · obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark
        exact ⟨⟨kept.far, kept.clock, kept.counted, kept.openRows, kept.rowResets,
          kept.ringStart, kept.ringItems⟩, fun _ _ _ _ => .inr fun _ _ _ _ h => nomatch h⟩
      · obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark
        exact ⟨⟨kept.far, kept.clock, kept.counted, kept.openRows, kept.rowResets,
          kept.ringStart, kept.ringItems⟩, fun _ _ _ _ => .inr fun _ _ _ _ h => nomatch h⟩
      · rename_i j hPrep
        obtain ⟨⟨slot, back⟩, hMut, hMark⟩ := Library.bind_ok_inv hMark
        simp only [uncurry_apply_pair] at hMark
        obtain ⟨⟨rows', rep'⟩, hRow, hMark⟩ := Library.bind_ok_inv hMark
        simp only [uncurry_apply_pair] at hMark
        obtain ⟨rfl, rfl, rfl⟩ := ok_triple_inj hMark
        cases slot with
        | none =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRow
          have hSame := laws.rows.2.2.2 _ _ _ hMut
          rw [hSame]
          exact ⟨⟨kept.far, kept.clock, kept.counted, kept.openRows, kept.rowResets,
            kept.ringStart, kept.ringItems⟩, notPrep⟩
        | some conn =>
          obtain ⟨conn1, hFail, hRow⟩ := Library.bind_ok_inv hRow
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hRow
          rw [TcpEffect.conn_resolution_failed_v6_eq] at hFail
          obtain rfl := Library.ok_inj hFail
          let s1 : Tcp M Bf Rn Rw Ow := { s with
            rows := back (some (TcpEffect.failedResolutionRow conn)),
            prepared := s.prepared,
            reports_owed := s.reports_owed || (TcpEffect.failedResolutionRow conn).reports.pending }
          obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows j conn back hMut (TcpEffect.failedResolutionRow conn)
          obtain ⟨others, here, -⟩ := slot_write laws hMut (after := s1) rfl
          refine ⟨⟨kept.far, kept.clock, counted_of_sameCount kept sameCount, fun i found sr paired => ?_,
            rowResets_of_write_slot laws kept hMut rfl (.inl rfl), kept.ringStart, kept.ringItems⟩,
            fun i found sr paired => ?_⟩
          · by_cases chosen : i = j
            · subst chosen
              obtain ⟨rfl, hOldSlot⟩ := here found sr
              rcases kept.openRows i conn hOldSlot paired with hP | hQ
              · exact .inl hP
              · exact .inr ⟨kept.clock, fun r sr' hg ho => by obtain ⟨rfl, _⟩ := here r sr'; exact hQ.2 conn hOldSlot hg ho⟩
            · have hOldSlot := (others i found chosen).mp sr
              rcases kept.openRows i found hOldSlot paired with hP | hQ
              · exact .inl hP
              · exact .inr (quiet_of_same_slot hQ kept.clock sameCount ((reads i).trans (ite_eq_right chosen)))
          · by_cases chosen : i = j
            · subst chosen
              obtain ⟨rfl, hOldSlot⟩ := here found sr
              rcases notPrep i conn hOldSlot paired with hP | hNP
              · exact .inl hP
              · exact .inr fun r sr' hg ho => by obtain ⟨rfl, _⟩ := here r sr'; exact hNP conn hOldSlot hg ho
            · have hOldSlot := (others i found chosen).mp sr
              rcases notPrep i found hOldSlot paired with hP | hNP
              · exact .inl hP
              · exact .inr fun r sr' hg ho => hNP r ((others i r chosen).mp sr') hg ho
    exact of_unsent_chosen_kept laws hMid.1 hMid.2 by_ run

end TcpTop
