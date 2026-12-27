import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Effect.Tcp.Constants

/-! # TcpLayerTopRowsInvPlusPrepare: the planned row of the offer tail -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem offer_tail_plan_row_none_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
        ok (0#u8, next, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some next), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (0#u8 = PLAN_AGAIN) := by rewrite [PLAN_AGAIN_eq]; decide
  have hneOne : (0#u8 != 1#u8) = true := by decide
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [TcpLayerTopTimersProgress.offerReplan, hneAgain, hneOne, ↓reduceIte, bind_ok, uncurry_apply_pair]

theorem offer_tail_plan_row_some_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
        ok (1#u8, next, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (some len, { s with rows := back (some next), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneAgain : ¬ (1#u8 = PLAN_AGAIN) := by rewrite [PLAN_AGAIN_eq]; decide
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun ⊢
    rw [planRun]
    simp only [TcpLayerTopTimersProgress.offerReplan, hneAgain, bne_self_eq_false, Bool.false_eq_true, builtLen,
      ↓reduceIte, bind_ok, uncurry_apply_pair]

theorem offer_tail_plan_row_replan_none_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.micros s.built (effNow s now) =
        ok (0#u8, selected, s.built)) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some selected), clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have hneOne : (0#u8 != 1#u8) = true := by decide
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [TcpLayerTopTimersProgress.offerReplan, ↓reduceIte, bind_ok, uncurry_apply_pair, planRun2, hneOne]

theorem offer_tail_plan_row_replan_some_local
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row restarted selected : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built' : output.Built} {len : Usize} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun1 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, s.built))
    (planRun2 : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key s.micros s.built (effNow s now) =
        ok (1#u8, selected, built'))
    (builtLen : output.Built.length built' = ok len) :
    TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
      ok (some len, { s with rows := back (some selected), prepared := .Row i, built := built', clock := effNow s now }) := by
  have restore : ({ row with owes := true, reset := .None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  unfold TcpLayerTopTimersProgress.offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, restore]
  unfold effNow at planRun1 planRun2 ⊢
  by_cases advance : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advance, ↓reduceIte, bind_ok, uncurry_apply_pair] at planRun1 planRun2 ⊢
    rw [planRun1]
    simp only [TcpLayerTopTimersProgress.offerReplan, ↓reduceIte, bind_ok, uncurry_apply_pair, planRun2,
      bne_self_eq_false, Bool.false_eq_true, builtLen]

end RowTickOfferAndPreparePlus

end TcpLayerTopRowsInvPlusPrepare
