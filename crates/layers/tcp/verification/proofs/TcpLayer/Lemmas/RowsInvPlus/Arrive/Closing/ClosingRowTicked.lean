import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone

/-! # The timers of a row in CLOSING or LAST-ACK, run before it takes a segment

`closing_row_ticked`: if the tick keeps the state, the row has the time of the call and the ends that it had, and a second tick at that
time changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot
open TcpLayerTopCloseArriveDuePlus
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveClosing

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- **The tick that keeps a row in CLOSING or LAST-ACK leaves nothing for a second one at the same time.** -/
theorem closing_row_ticked {start after1 : Tcp M Bf Rn Rw Ow} {l l1 : List (CallsEv Msg)} {h h1 : List LayerEv} {now : U64} {i : Usize}
    {row cT0 : conn.Conn Bf Rn} {cs1 : Nat → List (Inc Msg)} (state : row.state = .Closing ∨ row.state = .LastAck)
    (relS : TcpTopRel mem laws config key cookieKey deviceMtu start l h) (hslot : SlotSome mem start i row)
    (htick : Tcp.tick_row_for_take mem (stepped start now) i (effNow start now) = ok (false, after1))
    (curSlot : SlotSome mem after1 i cT0) (curState : cT0.state = row.state)
    (rel1 : TcpTopRel mem laws config key cookieKey deviceMtu after1 l1 h1)
    (rows1 : RowsInv mem laws config key cookieKey deviceMtu after1 cs1 l1)
    (nb1 : NotBeforeInv deviceMtu mem laws after1 cs1 l1) (due1 : DueInv deviceMtu mem laws after1 cs1 l1) :
    cT0.now = effNow start now ∧ cT0.ends = row.ends ∧
      TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 (effNow start now) = ok cT0 ∧
      (effNow start now = seq.FAR → cT0.timers.retransmit = seq.FAR) := by
  let now1 : U64 := effNow start now
  have slotC : SlotSome mem (stepped start now) i row := by
    rw [show stepped start now = { start with clock := now1 } by unfold stepped now1 effNow; split_ifs <;> rfl]
    exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start now).rows i
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4tA : HasFourTuple row.state := (IsCloseOrOpenState.of_closing state).four
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  have a17 := (hwfA.connected h4tA).config_valid
  have a18 := (hwfA.connected h4tA).estimate_bounded
  have a26 := (hwfA.connected h4tA).congestion_wf
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (IsCloseOrOpenState.of_closing state).ne_synReceived
  have hwakeA := hNbA.timers_wake_eq i row hslot
  have hleA : row.now.val ≤ now1.val := by
    have h1 : row.now.val ≤ start.clock.val := relS.clock_inv.row_now_le i row hslot
    have h2 : now1.val = max (callTime now) start.clock.val := effNow_val start now
    omega
  have htwA : row.incarnation.tw_at_far = false :=
    (hNbA.time_wait_only i row hslot
      ⟨(IsCloseOrOpenState.of_closing state).ne_timeWait, Or.inl (by
        cases hst : row.state <;> simp [hst] at state ⊢)⟩).2
  have held : ¬ LetGo row :=
    LetGo.not_of_live (IsCloseOrOpenState.of_closing state).ne_timeWait (IsCloseOrOpenState.of_closing state).ne_closed
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
      now1 hnsA (hwfA.send_wf held) (hwfA.recv_wf held) a26.1 a17 a18
  have state1 : cT0.state = .Closing ∨ cT0.state = .LastAck := curState ▸ state
  have h4t1 : HasFourTuple cT0.state := (IsCloseOrOpenState.of_closing state1).four
  by_cases hdue1 : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val
  · have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
      unfold TickRun
      simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue1, ↓reduceIte]
      exact htc
    have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row cT backC hmutC hrun
    obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
    obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC cT
    have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows i = ok (some cT) := by
      rw [hafter]
      show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some cT)) i = ok (some cT)
      rw [hrdC]; simp
    have hcurSlot := curSlot
    obtain ⟨-, -, -, hcur⟩ := hcurSlot
    rw [hrow1] at hcur
    have hcTeq : cT = cT0 := Option.some.inj (ok_inj hcur)
    subst cT
    have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
      TcpLayerTopTimersTickCloseRow.tick_premises
        (slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA hslot) h4tA
    have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT0 :=
      TcpLayerTopTimersTickCloseRow.tick_premises
        (slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1 curSlot) h4t1
    have htick_raw : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 = ok cT0 :=
      (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row now1).symm.trans htc
    obtain ⟨hnow1', hrowTick1'⟩ := TcpLayerTopCloseArriveClosingTick.rowTick_after_tick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row cT0 now1 premA prem1 state hleA hwakeA hdue1 htick_raw curState
    obtain ⟨-, hset⟩ := TcpLayerTopCloseArriveClosingTick.tick_settles
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row cT0 now1 premA state hleA hwakeA hdue1 htick_raw curState
    exact ⟨hnow1', hendsT, hrowTick1',
      fun hn => TcpLayerTopRowsInvPlusArriveOpenData.far_of_not_reached hn hset.2.2.2.1⟩
  · let rowNow : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
    have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 rowNow := by
      unfold TickRun
      have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
        rintro (h0 | ⟨-, h0⟩)
        · exact hdue1 h0
        · rw [htwA] at h0; cases h0
      simp only [hnot, ↓reduceIte]; rfl
    have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row rowNow backC hmutC hrun
    obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
    obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC rowNow
    have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows i = ok (some rowNow) := by
      rw [hafter]
      show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some rowNow)) i = ok (some rowNow)
      rw [hrdC]; simp
    obtain ⟨-, -, -, hcur⟩ := curSlot
    rw [hrow1] at hcur
    obtain rfl := Option.some.inj (ok_inj hcur)
    have hnow_eq : rowNow.now = now1 := by
      show (if now1 > row.now then now1 else row.now) = now1
      by_cases hgt : now1 > row.now
      · simp only [hgt, ↓reduceIte]
      · have hnotlt : ¬ (row.now.val < now1.val) := hgt
        simp only [hgt, ↓reduceIte]
        exact UScalar.eq_of_val_eq (by omega)
    have hng : ¬ (now1 > rowNow.now) := by rw [hnow_eq]; exact Nat.lt_irrefl _
    have hcond : ((rowNow.incarnation.timers.wake <= now1) &&
        (rowNow.incarnation.timers.wake < seq.FAR)) = false := by
      apply Bool.eq_false_iff.mpr
      intro h0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      exact hdue1 ⟨h0.1, h0.2⟩
    refine ⟨hnow_eq, rfl, ?_,
      fun hn => TcpLayerTopRowsInvPlusArriveOpenData.retransmit_far_of_wake hn hwakeA hdue1⟩
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    dsimp only
    rw [hcond]
    simp [show ¬ effNow start now > rowNow.now from hng]

#print axioms closing_row_ticked

end TcpLayerTopRowsInvPlusArriveClosing
