import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Row
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc)
open TcpLayerTopDataProcBurst (optEntry)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoTiming

section Stage

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The retransmission timer of the processed CLOSE-WAIT row with data
outstanding** (the second half of `unacked_rto_armed` and the retransmission
half of `zwp_armed`, where CLOSE-WAIT does not raise `owes`). On an ACK of new
data short of SND.MAX the ACK check leaves the timer armed (`AckRtoArmed`,
RFC 6298 section 5.3: "restart it so that it will expire after RTO seconds"),
which the host clock reads through the old row's `EcnHoldClock`
(`ack_rto_armed_at_host`). On an ACK of nothing new the data outstanding was
outstanding on the old row, whose `hold` gives it ready, a running timer or the
clock past the RTO; the ACK check keeps the timer or arms it at now plus the
RTO (`handle_ece`, RFC 3168 section 6.1.2), keeps the estimator and never clears
the timer hold (`close_go_same_ack_ecn_row`). The tail keeps the timer, the
estimator and the hold (`close_tail_any`), and `owes` once raised
(`closeWait_go_ready`). -/
theorem closeWait_go_rto_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    {clk clk' : U64}
    (hold : c.send.una.val < c.send.max.val →
      RowReadyOrDeferred c ∨ c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c clk)
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val)
    (hlt : c'.send.una.val < c'.send.max.val) :
    RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clk' := by
  have hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inl hcw
  have hcwfin := TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin
  obtain ⟨-, -, -, -, k_rtt, -, -, -, k_send, -, -, -, -, -, -, htm, -, -, -, k_ecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  obtain ⟨-, h2st, hready, -, -⟩ :=
    TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready lwB lwE env hcw hrfin hseg hrst hsyn hack
      hverd hgo hrun
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · rw [h2st] at htw; cases htw
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_now := inRangeFacts.clock_kept
  have hfw1 : c.state ≠ .FinWait1 := by rw [hcw]; intro h; cases h
  have hcl : c.state ≠ .Closing := by rw [hcw]; intro h; cases h
  have hla : c.state ≠ .LastAck := by rw [hcw]; intro h; cases h
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      have e1 : c'.send.una = ack := by rw [k_send]; exact hu2
      have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
      rw [e1, e2] at hlt
      exact hlt
    have h2nc : c2.state ≠ .Closed := by rw [h2st]; intro h; cases h
    have h2ntw : c2.state ≠ .TimeWait := by rw [h2st]; intro h; cases h
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax h2nc h2ntw) hprior
        (by rw [hcw]; trivial) (by rw [hcw]; intro h; cases h) hrto hclk hnow
        (by rw [a_now]; exact hnow) with fin | prog
    · exact Or.inr (Or.inl (by rw [k_rt]; exact fin))
    · exact Or.inr (Or.inr (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _)))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    obtain ⟨-, -, e_una, e_max, -, -, -, -, -, e_hold, -, -, e_rt, -, -, -⟩ :=
      close_go_same_ack_ecn_row lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
        hlift hle (fun at' h => absurd h (hcwfin hcw at'))
    have e_rtt : c'.rtt = c.rtt := k_rtt.trans (hsame hfw1 hcl hla hrangeInside hadv).1
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    rcases e_rt with hk | hk
    · rcases hold hlt0 with h | h | h
      · exact Or.inl (hready h)
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (h.of_frame (by rw [e_rtt]) e_hold hclk))
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inr (Or.inl (by rw [hk]; exact h))
      · exact Or.inr (Or.inr (Or.inl (by rw [e_rtt]; omega)))

#print axioms closeWait_go_rto_armed

/-- **The retransmission timer of the processed CLOSE-WAIT row with data outstanding**
(`unacked_retransmit_armed`, RFC 6298 section 5.1: while data is outstanding the timer
runs), as `closeWait_go_rto_armed` with the old row's clause of the same form for
`hold`. On an ACK of new data short of SND.MAX the ACK check leaves the timer armed
(`AckRtoArmed`); on an ACK of nothing new SND.UNA and SND.MAX are the old row's, whose
`hold` gives a running timer, the clock past the RTO or a queued FIN on a ready or
deferred row, and the ACK check keeps the timer or arms it at now plus the RTO, keeps
the estimator, the hold and the FIN, and `owes` once raised (`close_go_same_ack_ecn_row`,
`close_go_keep_any`). -/
theorem closeWait_go_retransmit_armed (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    {clk clk' : U64}
    (hold : c.send.una.val < c.send.max.val →
      c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c clk ∨
        c.state = .Listen)
    (hprior : EcnHoldClock c clk) (hrto : c.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val)
    (hlt : c'.send.una.val < c'.send.max.val) :
    c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' clk' ∨
      c'.state = .Listen := by
  have hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := Or.inl hcw
  have hcwfin := TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin hcwfin
    hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨-, -, -, -, k_rtt, -, -, -, k_send, -, -, -, -, -, -, htm, -, -, -, k_ecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn hack
      hverd hgo hrun
  obtain ⟨-, h2st, hready, -, -⟩ :=
    TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready lwB lwE env hcw hrfin hseg hrst hsyn hack
      hverd hgo hrun
  have k_rt : c'.timers.retransmit = c2.timers.retransmit := by
    rcases htm with ⟨h, -⟩ | ⟨htw, -⟩
    · exact h
    · rw [h2st] at htw; cases htw
  have k_hold : c'.ecn.timer_hold = c2.ecn.timer_hold := by rw [k_ecn]
  -- The ACK check.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, harmed, -, -, -, -, hsame, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_now := inRangeFacts.clock_kept
  have hfw1 : c.state ≠ .FinWait1 := by rw [hcw]; intro h; cases h
  have hcl : c.state ≠ .Closing := by rw [hcw]; intro h; cases h
  have hla : c.state ≠ .LastAck := by rw [hcw]; intro h; cases h
  by_cases hadv : c.send.una.val < ack.val
  · -- An ACK of new data short of SND.MAX: the timer is armed.
    have hu2 : c2.send.una = ack := by rw [a_una]; simp [hadv]
    have hackmax : ack.val < c.send.max.val := by
      have e1 : c'.send.una = ack := by rw [k_send]; exact hu2
      have e2 : c'.send.max = c.send.max := by rw [k_send]; exact a_max
      rw [e1, e2] at hlt
      exact hlt
    have h2nc : c2.state ≠ .Closed := by rw [h2st]; intro h; cases h
    have h2ntw : c2.state ≠ .TimeWait := by rw [h2st]; intro h; cases h
    rcases TcpLayerTopDataGeneralGo.ack_rto_armed_at_host (harmed hadv hackmax h2nc h2ntw) hprior
        (by rw [hcw]; trivial) (by rw [hcw]; intro h; cases h) hrto hclk hnow
        (by rw [a_now]; exact hnow) with fin | prog
    · exact Or.inl (by rw [k_rt]; exact fin)
    · exact Or.inr (Or.inl (prog.of_frame (by rw [k_rtt]) (fun h => by rw [k_hold]; exact h)
        (Nat.le_refl _)))
  · -- An ACK of nothing new: the data was outstanding on the old row.
    have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hadv
    obtain ⟨-, -, e_una, e_max, -, -, -, -, -, e_hold, -, -, e_rt, -, -⟩ :=
      close_go_same_ack_ecn_row lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
        hlift hle (fun at' h => absurd h (hcwfin hcw at'))
    have e_rtt : c'.rtt = c.rtt := k_rtt.trans (hsame hfw1 hcl hla hrangeInside hadv).1
    have hlt0 : c.send.una.val < c.send.max.val := by
      rw [← e_una, ← e_max]
      exact hlt
    rcases e_rt with hk | hk
    · rcases hold hlt0 with h | h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (h.of_frame (by rw [e_rtt]) e_hold hclk))
      · rw [hcw] at h; cases h
    · rcases TcpLayerTopDataGeneralGo.rto_deadline_armed c with h | h
      · exact Or.inl (by rw [hk]; exact h)
      · exact Or.inr (Or.inl (Or.inl (by rw [e_rtt]; omega)))

#print axioms closeWait_go_retransmit_armed

end Stage
end TcpLayerTopCloseArriveClosingGoTiming
