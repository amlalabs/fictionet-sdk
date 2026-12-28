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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.UnsentChosenRetryBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.RetransmitTimeoutPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Host.PreparedRowReadyPathMss
import TcpLayer.Lemmas.Timers.Burst.Host.PreparedSend
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Row.Emit.SentTotalAndCore
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.Tick

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {M Bf Rn Rw Ow : Type}

theorem prepared_sent_row_progress {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row after : conn.Conn B E}
    {built : output.Built} {len : Usize} {clock : U64}
    (ready : PreparedRowReady bR bM eR eM row built len)
    (send : PreparedSend clock row built.plan)
    (sent : output.Conn.sent bR bM eR eM (rowAtClock clock row) built clock = ok after)
    (post : TcpLayerTopTimersRowEmit.SentCorePreserved (rowAtClock clock row) after ∧
      TcpLayerTopTimersRowEmit.SentFlightPost law bR bM (rowAtClock clock row) after built.plan) :
    RowRetryProgress clock row after := by
  have progress := sent_row_progress (c := rowAtClock clock row) ready.max_lt ready.iss_una ready.next_max
    ready.una_max ready.rto_ge send.cap ready.ut_ms_ok ready.live
    (congrArg UScalar.val (rowAtClock_now send.clock)).le ready.idle_ok
    ⟨send.clocks.handoff, send.clocks.clock, send.clocks.probes⟩ (ready.plan_facts.at_clock clock) send.starts
    ready.acked ready.syn_received_no_fin sent
  cases progress with
  | ordinary less => exact .ordinary less
  | pathRepair otherWork repair =>
    obtain ⟨core, flight⟩ := post
    have selected := ready.path_retry_selected (show PlanPathRetryProgress row built.plan from repair)
    have stillSelected : output.Conn.plan_path_retry bR bM eR eM (rowAtClock clock row) = ok (some built.plan) :=
      (TcpEffect.plan_path_retry_context_eq bR bM eR eM row (rowAtClock clock row).now row.incarnation.cc).trans selected
    have shrinks := flight.repairShrinks repair.noResend stillSelected
    have mssKept := congrArg conn.Agreed.send_mss core.agreed_eq
    have mss : rowMssBudget after ≤ rowMssBudget row := by
      have reads : after.incarnation.agreed.send_mss = row.incarnation.agreed.send_mss := mssKept
      have steps := core.state_step
      rcases steps with same | ⟨before, next⟩ | ⟨before, next⟩ | ⟨before, next⟩
      · exact (rowMssBudget_eq same reads).le
      all_goals
        change row.incarnation.state = _ at before
        simp only [rowMssBudget, before, next, reads, Nat.le_refl]
    exact .repair otherWork mss shrinks

/-- Refusal on a selected row (`Layer.unsent`, `Tcp.unsent_chosen`): the segment counts as sent
and lost, so the retry burst falls. -/
theorem refused_prepared_row
    {mem : memory.Memory M Bf Rn Rw Ow}
    {law : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s after : Tcp M Bf Rn Rw Ow} {i len : Usize} {old : conn.Conn Bf Rn} {now : U64}
    (selected : s.prepared = .Row i) (present : SlotSome mem s i old)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built len)
    (send : PreparedSend (effNow s now) old s.built.plan)
    (committed : ∀ next,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) old) s.built (effNow s now) = ok next →
      TcpLayerTopTimersRowEmit.SentCorePreserved (rowAtClock (effNow s now) old) next ∧
      TcpLayerTopTimersRowEmit.SentFlightPost law mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst (rowAtClock (effNow s now) old) next s.built.plan)
    (run : Tcp.unsent_chosen mem s now = ok after) :
    retryBurst mem after < retryBurst mem s := by
  obtain ⟨n, counted, bound, observed⟩ := present
  exact unsent_chosen_row_retry_burst_lt mem storage s after now i n old selected
    counted bound observed (fun next sent => by
      refine ⟨?_, sent_next_le_max _ _ _ _ (effNow s now)
        (rowAtClock (effNow s now) old)
        next s.built ready.next_max sent⟩
      cases prepared_sent_row_progress ready send sent (committed next sent) with
      | ordinary less => exact .ordinary less
      | repair work mss shrinks => exact .repair work mss shrinks) run

end TcpLayerTopTimersBurstHost
