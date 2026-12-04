import Endpoints
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersEmitRow

theorem hold_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.incarnation.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.persist.val)
    (hrt_floor : row.incarnation.ecn.timer_hold = true → row.incarnation.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.retransmit.val)
    (hrto_lo : 1 ≤ row.incarnation.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p', wake := w' } } ∧
      w'.val = min row.incarnation.timers.retransmit.val
        (min row.incarnation.timers.ack.val (min row.incarnation.timers.time_wait.val (min p'.val row.incarnation.timers.idle.val))) ∧
      (p' ≠ seq.FAR → ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ p'.val) ∧
      (row.incarnation.send.max = row.incarnation.send.una ∧
        0 < row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) ∧
        ¬ EcnHoldBlocksPersist row →
        p' ≠ seq.FAR ∨
          (row.incarnation.ecn.timer_hold = true ∧ row.incarnation.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val) := by
  obtain ⟨persist, wake, result, settled, floor, armed, _⟩ :=
    hold_spec_with_timestamp_wake bR bM eR eM row now hprev_pers hrt_floor hrto_lo
  exact ⟨persist, wake, result, settled, floor, armed⟩

/-- A finite hold wake with the cursor still past UNA is the timestamp
byte-cap retry at the next clock millisecond. -/
theorem hold_timestamp_wake {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (hprev_pers : row.incarnation.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.persist.val)
    (hrt_floor : row.incarnation.ecn.timer_hold = true → row.incarnation.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ now.val ∧ min (t_arm + 1) seq.FAR.val ≤ row.incarnation.timers.retransmit.val)
    (hrto_lo : 1 ≤ row.incarnation.rtt.rto.val) :
    ∃ p' w' : U64,
      output.Conn.hold bR bM eR eM row now =
        ok { row with incarnation.timers := { row.incarnation.timers with persist := p', wake := w' } } ∧
      (p' ≠ seq.FAR → row.incarnation.send.max ≠ row.incarnation.send.una →
        row.incarnation.agreed.stamps = .On ∧ p' = core.num.U64.saturating_add now 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room bR bM eR eM row = ok room ∧
          (room = 0#u64 ∨ room < row.incarnation.agreed.send_mss)) := by
  obtain ⟨persist, wake, result, _, _, _, timestamp⟩ :=
    hold_spec_with_timestamp_wake bR bM eR eM row now hprev_pers hrt_floor hrto_lo
  exact ⟨persist, wake, result, timestamp⟩

/-- Planning keeps the host's fresh-ISS invariant: a row it seats is selected
from `key` at the planner clock, and a row already seated keeps its selection. -/
theorem freshIsnClock_of_plan_row {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {key : Array U8 32#usize}
    {built built' : output.Built} {now : U64} {flags : U8} {c c' : U64}
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (prior : TcpLayerTopInv.FreshIsnClock key row c) (hc : c.val ≤ c'.val) (hn : now.val ≤ c'.val) :
    TcpLayerTopInv.FreshIsnClock key after c' := by
  obtain ⟨_, _, reopen, _, choice⟩ := plan_row_result_with_iss bR bM eR eM row after key built built' now flags run
  intro f seated pending
  have fr : row.reopen.from_tw = false := by rw [← reopen]; exact f
  exact choice c'.val hn fr (fun s p => let ⟨a, b⟩ := prior fr s p; ⟨a, Nat.le_trans b hc⟩) seated pending

variable {M Bf Rn Rw Ow : Type}

/-- The prepared row keeps the native fresh ISS and its time bound through a planner retry. -/
theorem PreparedPlanRuns.fresh_iss {mem : memory.Memory M Bf Rn Rw Ow}
    {before after : conn.Conn Bf Rn} {key : Array U8 32#usize}
    {built built' : output.Built} {clock : U64} {flags : U8}
    (runs : PreparedPlanRuns mem before after key built built' clock flags)
    {cutoff : Nat} (clockLe : clock.val ≤ cutoff) (fresh : after.reopen.from_tw = false)
    (prior : before.incarnation.isn = .Seated → FirstSynPending before →
      FreshIssSelected key before ∧ before.incarnation.isn_chosen_at.val ≤ cutoff)
    (seated : after.incarnation.isn = .Seated) (pending : FirstSynPending after) :
    FreshIssSelected key after ∧ after.incarnation.isn_chosen_at.val ≤ cutoff := by
  have preserve {source target : conn.Conn Bf Rn} {input output : output.Built} {code : U8}
      (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        source key input clock = ok (code, target, output)) :=
    (plan_row_result_with_iss
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      source target key input output clock code run).2.2
  rcases runs with single | ⟨middle, middleBuilt, first, last⟩
  · obtain ⟨reopen, _, choice⟩ := preserve single
    exact choice cutoff clockLe (by rwa [← reopen]) prior seated pending
  · obtain ⟨reopenFirst, _, choiceFirst⟩ := preserve first
    obtain ⟨reopenLast, _, choiceLast⟩ := preserve last
    have freshMiddle : middle.reopen.from_tw = false := by rwa [← reopenLast]
    have freshBefore : before.reopen.from_tw = false := by rwa [← reopenFirst]
    exact choiceLast cutoff clockLe freshMiddle (choiceFirst cutoff clockLe freshBefore prior) seated pending

#print axioms PreparedPlanRuns.fresh_iss

/-- Planning, holding and denial retain the previously armed flight timer. -/
theorem plan_row_retransmit_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (run : plan_row bR bM eR eM row key built now = ok (flags, after, built')) :
    after.incarnation.timers.retransmit = row.incarnation.timers.retransmit :=
  (plan_row_result bR bM eR eM row after key built built' now flags run).1

#print axioms plan_row_retransmit_eq
#print axioms hold_spec
#print axioms hold_timestamp_wake

end TcpLayerTopTimersEmitRow
