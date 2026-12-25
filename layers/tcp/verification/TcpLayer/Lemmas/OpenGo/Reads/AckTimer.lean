import TcpLayer.Effect.Arrive.HandleEce
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.HandleEceHoldClock
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Walk.SameAckEcnWalk

/-! # The retransmission timer after an ACK of nothing new

Such an ACK keeps the timer, unless its ECN-Echo makes `handle_ece` react at a congestion window of
one segment (RFC 3168 section 6.1.2). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut EcnKeep EcnEntry)

set_option autoImplicit false

namespace TcpLayerTopOpenGoReads

variable {deviceMtu : Aeneas.Std.U32} {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `handle_ece` leaves the retransmission timer and the hold, or the window is one segment and the
timer is kept or set to one RTO after now. -/
theorem handle_ece_timer {x d : conn.Conn B E} (run : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    (d.timers.retransmit = x.timers.retransmit ∧ d.ecn.timer_hold = x.ecn.timer_hold ∧
      d.ecn.hold_end = x.ecn.hold_end) ∨
    (x.congestion.cwnd.val ≤ x.congestion.mss.val ∧
      (d.timers.retransmit = x.timers.retransmit ∨
        d.timers.retransmit = core.num.U64.saturating_add x.now (TcpEffect.rtoMs x))) := by
  cases (TcpEffect.handle_ece_effect iR iM eR eM x d).mp run with
  | guarded => exact Or.inl ⟨rfl, rfl, rfl⟩
  | minCwnd _ _ _ _ _ small timer _ refresh =>
    have late := (TcpLayerTopDataGeneralGoSameAckFields.refresh_cold_mask_ecn refresh).2.1
    cases timer with
    | keep => exact Or.inr ⟨small, Or.inl late⟩
    | rearm _ set =>
      obtain ⟨tm, shape, value, -⟩ := TcpLayerTopDataArriveAck.conn_set_retransmit_spec iR iM eR eM
        (TcpEffect.handleEceHold x _) (TcpEffect.rtoFromNow x)
      rw [shape] at set
      obtain rfl := TcpLayerArrive.ok_inj set
      exact Or.inr ⟨small, Or.inr (late.trans value)⟩
  | aboveMss _ _ _ _ _ _ _ refresh =>
    obtain ⟨ecn, late, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.refresh_cold_mask_ecn refresh
    exact Or.inl ⟨late, (congrArg conn.EcnState.timer_hold ecn :), (congrArg conn.EcnState.hold_end ecn :)⟩

/-- `duplicate` keeps SND.MAX and the end of the last reduction, or moves that end to SND.MAX. -/
theorem duplicate_reduced {x d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (mss : x.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    d.send.max = x.send.max ∧
      (d.ecn.reduced_until = x.ecn.reduced_until ∨ d.ecn.reduced_until = x.send.max) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, rfl⟩ :=
      TcpEffect.duplicate_writes iR iM eR eM run
    rfl
  · rcases TcpLayerTopCloseArriveCcSpec.duplicate_cases mss run with ⟨-, -, starts⟩ | ⟨-, keeps⟩
    · rw [show d.ecn = TcpEffect.duplicateEcnState x from starts.ecn]
      unfold TcpEffect.duplicateEcnState
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact Or.inl (congrArg conn.EcnState.reduced_until keeps.ecn)

/-- **The retransmission timer after an ACK of nothing new** that leaves the row out of TIME-WAIT.
The RTT state is kept. A reaction to ECN-Echo at a window of one segment starts a hold for one RTO
after now, or to the end of an older hold, and leaves the timer running for at least that RTO. Any
other such ACK keeps the timer and the hold. -/
theorem ack_same_una_timer (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (notTimeWait : c2.state ≠ .TimeWait) (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (nothingNew : ¬ c.send.una.val < ack.val) :
    c2.rtt = c.rtt ∧
    (¬ (eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val) →
      c2.timers.retransmit = c.timers.retransmit ∧ c2.ecn.timer_hold = c.ecn.timer_hold ∧
        c2.ecn.hold_end = c.ecn.hold_end) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val →
      let due := core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)
      c2.ecn.timer_hold = true ∧ c2.ecn.hold_end = TcpEffect.holdEndFrom c.ecn due ∧
        (TcpLayerTier1.eceDataEnd c.send).val ≤ c2.ecn.reduced_until.val ∧
        due.val ≤ c2.timers.retransmit.val ∧
        (c2.timers.retransmit = due ∨ (c2.timers.retransmit = c.timers.retransmit ∧
          (c.ecn.timer_hold = false → c.timers.retransmit ≠ seq.FAR)))) := by
  have limit : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨s1, s2, s3, ece, newSack, e1ecn, e1tim, e1cong, e1una, e1max, e1fin, e1now, e1rtt,
      ⟨-, e1iss⟩, block, call, skip, frame, -, max2, -, -, -, dup, noDup, last, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_walk lwE env.sacked limit env.cong env.state
      hgo lifted (Nat.le_of_not_lt nothingNew)
  have end3 : EcnKeep s3 c2 ∨ EcnEntry s3 c2 :=
    (last.imp_left (Or.imp_left And.left)).resolve_right fun closing => notTimeWait closing.2
  obtain ⟨moved, kept, -, -, -, starts⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_handle_ece (iR := iR) (iM := iM) (eR := eR)
      (eM := eM) (sg := sg) e1ecn e1tim e1cong e1una e1max e1fin e1now e1rtt e1iss block call skip
  have mss2 : s2.congestion.mss.val ≤ 65535 := by rw [frame.mss_kept]; exact env.cong.1
  have step3 : s3.timers.retransmit = s2.timers.retransmit ∧
      s3.ecn.timer_hold = s2.ecn.timer_hold ∧ s3.ecn.hold_end = s2.ecn.hold_end ∧
      s3.send.max = c.send.max ∧
      (s3.ecn.reduced_until = s2.ecn.reduced_until ∨ s3.ecn.reduced_until = c.send.max) := by
    by_cases counted : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.send.iss.val < c.send.una.val
    · have run := dup counted.1 counted.2
      have fields := TcpLayerTopDataGeneralGoSameAckFields.duplicate_ecn mss2 run
      have reduced := duplicate_reduced mss2 run
      rw [max2] at reduced
      exact ⟨fields.1, fields.2.1, TcpLayerTopCloseArriveCcSpec.duplicate_hold_end mss2 run, reduced⟩
    · rw [noDup (fun same rest => counted ⟨same, rest⟩)]
      exact ⟨rfl, rfl, rfl, max2, Or.inl rfl⟩
  have step2 : c2.timers.retransmit = s3.timers.retransmit ∧
      c2.ecn.timer_hold = s3.ecn.timer_hold ∧ c2.ecn.hold_end = s3.ecn.hold_end ∧
      (c2.ecn.reduced_until = s3.ecn.reduced_until ∨ c2.ecn.reduced_until = s3.send.max) := by
    rcases end3 with k | k
    · exact ⟨k.2.1, by rw [k.1], by rw [k.1], Or.inl (by rw [k.1])⟩
    · refine ⟨k.2.1, ?_⟩
      rw [k.1]
      unfold TcpLayerArrive.sackEntryEcn
      split
      · exact ⟨rfl, rfl, Or.inl rfl⟩
      · exact ⟨rfl, rfl, Or.inr rfl⟩
  have timer := step2.1.trans step3.1
  have hold := step2.2.1.trans step3.2.1
  have holdEnd := step2.2.2.1.trans step3.2.2.1
  refine ⟨?_, fun quiet => ?_, fun cut small => ?_⟩
  · -- the RTT state
    have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      have := env.flight_le
      rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
    obtain ⟨ack', step', c4, run', lifted', out, inRange, -, -, -, -, -, sameOpen, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
        lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded flight
    obtain rfl := TcpLayerArrive.ok_inj (lifted.symm.trans lifted')
    rw [hgo] at run'
    obtain ⟨stepIs, thereIs⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run')
    subst step' c4
    have inside : TcpEffect.AckInside c ack :=
      TcpEffect.AckInside.of_out out (by intro h; cases h)
    obtain ⟨step, c3, r, run, -, -, -, -, -, -, -, -, -, -, same, -, -, -, -, finStage⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
        sack_len ack lifted inside env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded flight
    rw [hgo] at run
    obtain ⟨-, there⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
    subst c3
    have rtt := (same nothingNew).1
    obtain ⟨open_, finWait1, -⟩ := finStage
    cases passed : (match c.send.fin with
        | .Sent at' => decide
            ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, e⟩ := open_ passed
      rw [e]; exact rtt
    · by_cases one : c.state = .FinWait1
      · obtain ⟨-, off, on⟩ := finWait1 passed one
        cases idle : r.idle <;>
          first | rw [off idle] | (obtain ⟨_, _, e, -⟩ := on idle; rw [e])
        all_goals
          unfold TcpEffect.armedFinWait2
          split <;> exact rtt
      by_cases both : c.state = .Closing
      · exact absurd (((inRange inside).fin_transition.2 passed).2.1 both).2.1 notTimeWait
      by_cases last : c.state = .LastAck
      · cases (((inRange inside).fin_transition.2 passed).2.2.1 last).1
      exact (sameOpen one both last inside nothingNew).1
  · -- no reaction at one segment
    rw [timer, hold, holdEnd]
    by_cases cut : eceCut c sg
    · rcases handle_ece_timer (call (block.symm.trans cut.1)) with same | ⟨small, -⟩
      · rwa [e1tim, e1ecn] at same
      · exact absurd ⟨cut, by rwa [e1cong] at small⟩ quiet
    · obtain ⟨ecn, late⟩ := kept cut
      rw [ecn]
      exact ⟨late, rfl, rfl⟩
  · -- the reaction at one segment
    have run := call (block.symm.trans cut.1)
    have reduced := (moved cut).2
    have reacted : s2.ecn.reduced_until ≠ s1.ecn.reduced_until := by
      rw [reduced, e1ecn]
      exact fun same => cut.2 (Or.inr (Or.inr (congrArg UScalar.val same).le))
    have deadline : core.num.U64.saturating_add s1.now (TcpEffect.rtoMs s1) =
        core.num.U64.saturating_add c.now (TcpEffect.rtoMs c) := by
      unfold TcpEffect.rtoMs
      rw [e1now, show s1.incarnation.rtt = c.incarnation.rtt from e1rtt]
    have ends := TcpLayerTopCloseArriveAckSpec.handle_ece_hold_end_at_one_segment run reacted
      (by rw [e1cong]; exact small)
    rw [deadline, e1ecn] at ends
    obtain ⟨on, least, far⟩ := starts cut small
    refine ⟨hold.trans on, holdEnd.trans ends, ?_, by rw [timer]; exact least, ?_⟩
    · have most := TcpLayerTier1.eceDataEnd_le_max c.send
      rcases step2.2.2.2 with two | two <;> rw [two]
      · rcases step3.2.2.2.2 with three | three <;> rw [three]
        · rw [reduced]
        · exact most
      · rw [step3.2.2.2.1]
        exact most
    · rw [timer]
      by_cases off : c.timers.retransmit = seq.FAR ∧ c.ecn.timer_hold = false
      · exact Or.inl (far off)
      · have came : s2.timers.retransmit = s1.timers.retransmit ∨ s2.timers.retransmit =
            core.num.U64.saturating_add s1.now (TcpEffect.rtoMs s1) := by
          rcases handle_ece_timer run with same | ⟨-, came⟩
          · exact Or.inl same.1
          · exact came
        rw [deadline, e1tim] at came
        exact came.symm.imp_right fun same => ⟨same, fun free at_ => off ⟨at_, free⟩⟩

#print axioms ack_same_una_timer

end TcpLayerTopOpenGoReads
