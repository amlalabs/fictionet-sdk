import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.MinimalDefs
/-! # TcpLayerTopRowsInvPlusPrepare: the planned row of the offer tail -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private def offerReplanLocalPlus (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (eff : U64) (row : conn.Conn Bf Rn) (built : output.Built) (flags : U8) :
    Result (output.Built × conn.Conn Bf Rn × U8) :=
  if flags = PLAN_AGAIN then do
    let (nextFlags, next, nextBuilt) ←
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key built eff
    ok (nextBuilt, next, nextFlags)
  else ok (built, row, flags)

theorem offer_tail_plan_row_none_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (0#u8, next, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some next), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (0#u8 = PLAN_AGAIN) := by unfold PLAN_AGAIN; decide
  have hneOne : (0#u8 != 1#u8) = true := by decide
  have hStep : ∀ (c : U64),
      ((do
        let (built, selected, flags) ← offerReplanLocalPlus mem s c next s.built 0#u8
        if flags != 1#u8 then
          let t := back (some selected)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some selected)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (none, { s with rows := back (some next), clock := c }) := by
    intro c
    simp only [offerReplanLocalPlus, hneAgain, hneOne, ↓reduceIte, bind_ok, uncurry_apply_pair]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _

theorem offer_tail_plan_row_some_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (1#u8, next, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (some len, { s with rows := back (some next), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (1#u8 = PLAN_AGAIN) := by unfold PLAN_AGAIN; decide
  have hStep : ∀ (c : U64),
      ((do
        let (built, selected, flags) ← offerReplanLocalPlus mem s c next built' 1#u8
        if flags != 1#u8 then
          let t := back (some selected)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some selected)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (some len, { s with rows := back (some next), prepared := .Row i, built := built', clock := c }) := by
    intro c
    simp only [offerReplanLocalPlus, hneAgain, bne_self_eq_false, Bool.false_eq_true, builtLen,
      ↓reduceIte, bind_ok, uncurry_apply_pair]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _

theorem offer_tail_plan_row_replan_none_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built (effNow s now) =
        ok (0#u8, selected, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some selected), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneOne : (0#u8 != 1#u8) = true := by decide
  have hStep : ∀ (c : U64),
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built c =
          ok (0#u8, selected, s.built) →
      ((do
        let (built, sel, flags) ← offerReplanLocalPlus mem s c restarted s.built PLAN_AGAIN
        if flags != 1#u8 then
          let t := back (some sel)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some sel)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (none, { s with rows := back (some selected), clock := c }) := by
    intro c h2
    simp only [offerReplanLocalPlus, ↓reduceIte, h2, bind_ok, uncurry_apply_pair, hneOne]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _ planRun2

theorem offer_tail_plan_row_replan_some_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built (effNow s now) =
        ok (1#u8, selected, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (some len, { s with rows := back (some selected), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hStep : ∀ (c : U64),
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.built c =
          ok (1#u8, selected, built') →
      ((do
        let (built, sel, flags) ← offerReplanLocalPlus mem s c restarted s.built PLAN_AGAIN
        if flags != 1#u8 then
          let t := back (some sel)
          ok (none, { s with rows := t, built := built, clock := c })
        else do
          let i1 ← output.Built.length built
          let t := back (some sel)
          ok (some i1, { s with rows := t, prepared := .Row i, built := built, clock := c })) :
        Result (Option Usize × Tcp M Bf Rn Rw Ow)) =
      ok (some len, { s with rows := back (some selected), prepared := .Row i, built := built', clock := c }) := by
    intro c h2
    simp only [offerReplanLocalPlus, ↓reduceIte, h2, bind_ok, uncurry_apply_pair,
      bne_self_eq_false, Bool.false_eq_true, builtLen]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [bind_ok, uncurry_apply_pair]
    exact hStep _ planRun2

end RowTickOfferAndPreparePlus

end TcpLayerTopRowsInvPlusPrepare
