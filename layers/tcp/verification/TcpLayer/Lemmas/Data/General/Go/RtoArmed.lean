import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.RtoMs

/-! # TcpLayerTopDataGeneralGo: the retransmission deadline and hold source armed at the host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section SliceRow

/-- The retransmission deadline now + RTO, saturating at `seq.FAR`, that
`handle_ece` arms (RFC 3168 section 6.1.2, cwnd at one segment) is finite,
or `seq.FAR` lies within now + max(1000, RTO). -/
theorem rto_deadline_armed {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    core.num.U64.saturating_add c.now (TcpEffect.rtoMs c) ≠ seq.FAR ∨
      seq.FAR.val ≤ c.now.val + max 1000 c.rtt.rto.val := by
  by_cases hfin : core.num.U64.saturating_add c.now (TcpEffect.rtoMs c) = seq.FAR
  · right
    show seq.FAR.val ≤ c.now.val + max 1000 c.incarnation.rtt.rto.val
    have hv := congrArg UScalar.val hfin
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, TcpEffect.rtoMs_val] at hv
    have := Nat.le_max_right 1000 c.incarnation.rtt.rto.val
    omega
  · exact Or.inl hfin

/-- Saturating a bounded RTO puts the current clock in its upper half. -/
theorem rto_deadline_near_max {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (rtoBound : row.rtt.rto.val ≤ 60000)
    (saturated : core.num.U64.saturating_add row.now (TcpEffect.rtoMs row) = seq.FAR) :
    seq.FAR.val / 2 ≤ row.now.val :=
  rto_clock_near_max rtoBound ((rto_deadline_armed row).resolve_left (fun finite => finite saturated))

/-- A saturated hold needs a clock near its limit, whatever saturated it. -/
theorem ecn_hold_source_clock {Bf Rn : Type} {before : conn.Conn Bf Rn} {oldClock newClock : U64}
    (source : TcpLayerTopCloseArriveAckSpec.EcnHoldSource before)
    (prior : EcnHoldClock before oldClock)
    (four : HasFourTuple before.state) (live : before.state ≠ .TimeWait)
    (rtoBound : before.rtt.rto.val ≤ 60000) (clockMono : oldClock.val ≤ newClock.val)
    (beforeClock : before.now.val ≤ newClock.val) : seq.FAR.val / 2 ≤ newClock.val := by
  rcases source with ⟨held, timer | holdEnd⟩ | allocation
  · exact ((prior four live held).1 timer).trans clockMono
  · exact ((prior four live held).2.1.far holdEnd).trans beforeClock
  · exact (rto_deadline_near_max rtoBound allocation).trans beforeClock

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
    exact ecn_hold_source_clock source prior four live rtoBound clockMono beforeClock

theorem ack_hold_source_at_host {Bf Rn : Type} {before after : conn.Conn Bf Rn}
    {oldClock newClock : U64} (source : TcpLayerTopCloseArriveAckSpec.AckHoldSource before after)
    (prior : EcnHoldClock before oldClock)
    (four : HasFourTuple before.state) (live : before.state ≠ .TimeWait)
    (beforeRto : before.rtt.rto.val ≤ 60000) (afterRto : after.rtt.rto.val ≤ 60000)
    (beforeLeast : 1000 ≤ before.rtt.rto.val) (afterLeast : 1000 ≤ after.rtt.rto.val)
    (clockMono : oldClock.val ≤ newClock.val)
    (beforeClock : before.now.val ≤ newClock.val) (rowClock : after.now = before.now)
    (opened : after.state ≠ .SynReceived) :
    EcnHoldClock after newClock := by
  have afterClock : after.now.val ≤ newClock.val := by rw [rowClock]; exact beforeClock
  have ordered : before.now.val ≤ after.now.val := by rw [rowClock]
  intro _ _ held
  refine ⟨fun far => ?_, ?_, opened⟩
  · rcases source.1 held far with original | allocated
    · exact ecn_hold_source_clock original prior four live beforeRto clockMono beforeClock
    · exact (rto_clock_near_max afterRto allocated).trans afterClock
  · rcases source.2 held with ⟨oldHeld, kept⟩ | allocated | allocated
    · rw [kept]; exact (prior four live oldHeld).2.1.clock_mono ordered
    · rw [allocated]; exact HoldSpan.of_now beforeLeast beforeRto ordered
    · rw [allocated]; exact HoldSpan.of_now afterLeast afterRto (Nat.le_refl _)

#print axioms rto_deadline_armed
open TcpLayerSackInv (boardOf)

end SliceRow

end TcpLayerTopDataGeneralGo
