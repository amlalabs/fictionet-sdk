import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Data.General.OpenBranch
import TcpLayer.Lemmas.Data.General.Go.Text.Open
import TcpLayer.Lemmas.Data.General.Go.Text.Recv
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Close.Arrive.Untaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
/-! # TcpLayerTopDataGeneralGo: the retransmission deadline and hold source armed at the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section SliceRow

theorem connRtoU64_val_far {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    (TcpLayerTopCloseSpec.connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val :=
  TcpLayerTopCloseArriveSpec.connRtoU64_val_far c

/-- The retransmission deadline now + RTO, saturating at `seq.FAR`, that
`handle_ece` arms (RFC 3168 section 6.1.2, cwnd at one segment) is finite,
or `seq.FAR` lies within now + max(1000, RTO). -/
theorem rto_deadline_armed {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) ≠ seq.FAR ∨
      seq.FAR.val ≤ c.now.val + max 1000 c.rtt.rto.val := by
  by_cases hfin : core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) = seq.FAR
  · right
    have hv := congrArg UScalar.val hfin
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, connRtoU64_val_far] at hv
    have := Nat.le_max_right 1000 c.rtt.rto.val
    omega
  · exact Or.inl hfin

/-- Saturating a bounded RTO puts the current clock in its upper half. -/
theorem rto_deadline_near_max {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (rtoBound : row.rtt.rto.val ≤ 60000)
    (saturated : core.num.U64.saturating_add row.now (TcpLayerTopCloseSpec.connRtoU64 row) = seq.FAR) :
    seq.FAR.val / 2 ≤ row.now.val :=
  rto_clock_near_max rtoBound ((rto_deadline_armed row).resolve_left (fun finite => finite saturated))

theorem ack_rto_armed_at_host {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {oldClock newClock : U64} (armed : TcpLayerTopCloseArriveAckSpec.AckRtoArmed before after)
    (prior : EcnHoldClock before oldClock)
    (four : HasFourTuple before.state) (live : before.state ≠ .TimeWait)
    (rtoBound : before.rtt.rto.val ≤ 60000)
    (clockMono : oldClock.val ≤ newClock.val)
    (beforeClock : before.now.val ≤ newClock.val) (afterClock : after.now.val ≤ newClock.val) :
    after.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock after newClock := by
  rcases armed with finite | allocated | ⟨held, source⟩
  · exact Or.inl finite
  · exact Or.inr (Or.inl (allocated.trans (Nat.add_le_add_right afterClock _)))
  · refine Or.inr (Or.inr ⟨held, ?_⟩)
    rcases source with ⟨oldHeld, oldFar⟩ | oldAllocation
    · exact (prior four live oldHeld oldFar).trans clockMono
    · exact (rto_deadline_near_max rtoBound oldAllocation).trans beforeClock

theorem ack_hold_source_at_host {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {oldClock newClock : U64} (source : TcpLayerTopCloseArriveAckSpec.AckHoldSource before after)
    (prior : EcnHoldClock before oldClock)
    (four : HasFourTuple before.state) (live : before.state ≠ .TimeWait)
    (beforeRto : before.rtt.rto.val ≤ 60000) (afterRto : after.rtt.rto.val ≤ 60000)
    (clockMono : oldClock.val ≤ newClock.val)
    (beforeClock : before.now.val ≤ newClock.val) (afterClock : after.now.val ≤ newClock.val) :
    EcnHoldClock after newClock := by
  intro _ _ held far
  rcases source held far with original | allocated
  · rcases original with ⟨oldHeld, oldFar⟩ | oldAllocation
    · exact (prior four live oldHeld oldFar).trans clockMono
    · exact (rto_deadline_near_max beforeRto oldAllocation).trans beforeClock
  · exact (rto_clock_near_max afterRto allocated).trans afterClock

#print axioms rto_deadline_armed
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopFrame (Fld rowMatchesInc_ofFields)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

end SliceRow

end TcpLayerTopDataGeneralGo
