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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Quiet.OfferAfterTickNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.OfferNonePreservesDeferred
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

/-- `output.Conn.build` NEVER returns `ok none` for a segment planned by `output.Conn.plan`
on a row with `agreed.send_mss ≤ 1460` (when `state ≠ SynSent, TimeWait`). -/
theorem build_some_of_plan {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_now : conn.Conn B E) (pl : output.Plan)
    (_hnow : c_now = { c with now := c_now.now })
    (hmss : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait → c.incarnation.agreed.send_mss.val ≤ 1460)
    (hp : output.Conn.plan iR iM eR eM c = ok (output.Planned.Segment pl)) :
    output.Conn.build iR iM eR eM c_now pl ≠ ok none :=
  build_some_of_text_le iR iM eR eM c_now pl (plan_text_le_1460 iR iM eR eM c pl hmss hp)

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A native retry selected positive text strictly after one RTO since
the original row's last send. Seating the SYN does not change either clock. -/
theorem plan_row_idle_guard (row after : conn.Conn Bf Rn) (key : Array U8 32#usize)
    (built result : output.Built) (now : U64)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (PLAN_AGAIN, after, result)) :
    ∃ (selected : conn.Conn Bf Rn) (plan : output.Plan) (rto : U64),
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst selected = ok (.Segment plan) ∧
      0 < plan.text.val ∧
      conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok rto ∧
      row.incarnation.last_send.val + rto.val < now.val := by
  obtain ⟨selected, seated, _, plan, idle, rto, planned, hasText, idleRun, rtoRun, due⟩ :=
    plan_row_retry_source mem row after key built result now run
  have clocks : selected.incarnation.last_send = row.incarnation.last_send ∧
      selected.incarnation.rtt = row.incarnation.rtt := by
    rcases seated with ⟨rfl, -⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  rw [clocks.1] at idleRun
  have before : idle.val = now.val - row.incarnation.last_send.val := sub0_val idleRun
  have strict : rto.val < idle.val := due
  refine ⟨selected, plan, rto, planned, hasText, ?_, by omega⟩
  rw [TcpEffect.rto_ms_eq] at rtoRun ⊢
  simpa only [TcpEffect.rtoMs, clocks.2] using rtoRun

#print axioms plan_row_idle_guard

/-- A retry leaves no initial `<SYN>` unsent: the first planner seated it or
had none to seat. -/
private theorem plan_row_again_seated (row after : conn.Conn Bf Rn) (key : Array U8 32#usize)
    (built result : output.Built) (now : U64)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (PLAN_AGAIN, after, result)) :
    user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst after = ok false := by
  obtain ⟨selected, seated, retry, _⟩ := plan_row_retry_source mem row after key built result now run
  obtain ⟨cwnd, cc, limit, frame, _, _, _⟩ := idle_retry_frame mem selected after now retry
  rw [frame, TcpLayerTopTimersEmitRow.syn_unsent_spec]
  rcases seated with ⟨rfl, unsent⟩ | ⟨start, sendCold, _, rfl⟩
  · rw [TcpLayerTopTimersEmitRow.syn_unsent_spec] at unsent
    exact unsent
  · simp

/-- A retry leaves the sampled congestion state in the actual final row,
including when the second planner prepares no segment. -/
theorem plan_row_idle_record_readback (now : U64) (row restarted after : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built retryBuilt finalBuilt : output.Built) (flags : U8)
    (first : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now =
        ok (PLAN_AGAIN, restarted, retryBuilt))
    (second : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted key retryBuilt now =
        ok (flags, after, finalBuilt)) :
    flags ≠ PLAN_AGAIN ∧ after.incarnation.ecn = row.incarnation.ecn ∧
      after.incarnation.congestion = restarted.incarnation.congestion ∧
      after.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      after.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh ∧
      after.incarnation.congestion.cwnd.val < row.incarnation.congestion.cwnd.val ∧
      after.incarnation.congestion.cwnd.val = initialWindow after.incarnation.congestion.mss.val := by
  obtain ⟨limit, window, mss, threshold, atLimit, reduced, _⟩ :=
    plan_row_retry_facts mem now now row restarted key built retryBuilt first
  have final : flags ≠ PLAN_AGAIN := by
    intro retry
    have run := second
    rw [retry] at run
    obtain ⟨limit', window', _, _, atLimit', reduced', _⟩ :=
      plan_row_retry_facts mem now now restarted after key retryBuilt finalBuilt run
    rw [mss, window] at window'
    rw [ok_inj window'] at atLimit
    omega
  have firstFrame := plan_row_readback mem row restarted key built retryBuilt now PLAN_AGAIN first
  have finalFrame := plan_row_readback mem restarted after key retryBuilt finalBuilt now flags second
  have congestion := finalFrame.2.2 final
    (plan_row_again_seated mem row restarted key built retryBuilt now first)
  refine ⟨final, finalFrame.1.trans firstFrame.1, congestion, ?_⟩
  rw [congestion]
  exact ⟨mss, threshold, reduced, atLimit.trans (by
    rw [mss]
    exact TcpLayerCongestion.initial_window_rfc _ _ window)⟩

/-- The selected planner retry supplies a single internal congestion
sample at the planner clock. Its projection leaves the protocol trace alone. -/
theorem plan_row_idle_record (now : U64) (row restarted after : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built retryBuilt finalBuilt : output.Built) (flags : U8)
    {lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (est : established inc.agreed inc.proto = true)
    (first : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now =
        ok (PLAN_AGAIN, restarted, retryBuilt))
    (second : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted key retryBuilt now =
        ok (flags, after, finalBuilt)) :
    let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
      after.congestion.mss.val⟩
    ∃ pc, congestionNow (entries inc.log) = some pc ∧
      cv.cwnd < pc.cwnd ∧ cv.ssthresh = pc.ssthresh ∧ cv.smss = pc.smss ∧
      proj (entries inc.log ++ [.congestion now.val cv]) = inc.proto ∧
      congestionNow (entries inc.log ++ [.congestion now.val cv]) = some cv ∧
      cv.cwnd = initialWindow cv.smss := by
  obtain ⟨pc, known, cwnd, ssthresh, smss⟩ := (matched.cong_sync four est).1
  obtain ⟨_, _, _, hmss, hssthresh, decrease, atWindow⟩ :=
    plan_row_idle_record_readback mem now row restarted after key built retryBuilt finalBuilt flags first second
  dsimp only
  refine ⟨pc, known, ?_, ?_, ?_, ?_, ?_, atWindow⟩
  · rw [cwnd]; exact decrease
  · rw [ssthresh]; exact congrArg UScalar.val hssthresh
  · rw [smss]; exact congrArg UScalar.val hmss
  · change _ = proj (entries inc.log)
    simp [proj, List.filterMap_append, Entry.event?]
  · simp [congestionNow, List.reverse_append]

/-- Read a restart record from the row that the offer actually writes back.
The output option is immaterial to the internal sample. -/
theorem offer_tail_idle_record
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s after : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {out : Option Usize}
    {row restarted : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {retryBuilt : output.Built}
    {lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (est : established inc.agreed inc.proto = true)
    (first : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, retryBuilt))
    (run : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (out, after)) :
    ∃ final, SlotSome mem after at_ final ∧ after.clock = effNow s now ∧
      let cv : CongestionVars := ⟨final.congestion.cwnd.val, final.congestion.ssthresh.val,
        final.congestion.mss.val⟩
      ∃ pc, congestionNow (entries inc.log) = some pc ∧
        cv.cwnd < pc.cwnd ∧ cv.ssthresh = pc.ssthresh ∧ cv.smss = pc.smss ∧
        proj (entries inc.log ++ [.congestion after.clock.val cv]) = inc.proto ∧
        congestionNow (entries inc.log ++ [.congestion after.clock.val cv]) = some cv ∧
        cv.cwnd = initialWindow cv.smss := by
  have unchanged : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have clock : (if TcpLayerStepClock.clockAt now > s.clock then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now) else ok (s.clock, s.clock)) =
      ok (effNow s now, effNow s now) := by
    unfold effNow
    split <;> rfl
  unfold offerTail at run
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, unchanged, clock, first] at run
  obtain ⟨⟨built, selected, flags⟩, replan, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  change (if PLAN_AGAIN = PLAN_AGAIN then do
    let (code, next, packet) ←
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key retryBuilt (effNow s now)
    ok (packet, next, code)
  else ok (retryBuilt, restarted, PLAN_AGAIN)) = ok (built, selected, flags) at replan
  rw [ite_eq_left rfl] at replan
  obtain ⟨⟨_, _, _⟩, second, replan⟩ := bind_ok_inv replan
  simp only [uncurry_apply_pair] at replan
  have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replan)
  have ⟨selectedEq, flagsEq⟩ := Prod.mk.inj pairEq
  rw [builtEq, selectedEq, flagsEq] at second
  have record := plan_row_idle_record mem (effNow s now) row restarted selected s.key s.built
    retryBuilt built flags matched four est first second
  have writeBack : after.rows = back (some selected) ∧ after.clock = effNow s now := by
    split at run
    · obtain rfl := (Prod.mk.inj (ok_inj run)).2
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain rfl := (Prod.mk.inj (ok_inj run)).2
      exact ⟨rfl, rfl⟩
  obtain ⟨count, counted, bound, _⟩ := slot
  obtain ⟨sameCount, readBack⟩ := rows.2.1 s.rows at_ row back read selected
  refine ⟨selected, ⟨count, ?_, bound, ?_⟩, writeBack.2, ?_⟩
  · rw [writeBack.1]
    exact sameCount.trans counted
  · rw [writeBack.1, readBack at_]
    simp
  · rw [writeBack.2]
    exact record

end QuietHost

#print axioms plan_row_idle_record_readback
#print axioms offer_tail_idle_record
#print axioms build_some_of_plan
end TcpLayerTopTimersQuiet
