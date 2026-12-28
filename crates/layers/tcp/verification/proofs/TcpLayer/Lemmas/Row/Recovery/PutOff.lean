import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Timers.Chosen

/-! # The recovery record of a row whose segment, or probe, is put off

`Conn::arm_deferred_first` starts the timer of a first segment, or the count of a probe behind a segment that waits
already. The log gets `lowerDeferred` at the same time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpEffect (ArmsDeferred armDeferredRow armDeferredRetrans)
open TcpLayerRetransmitTimeout (zeroWindow)

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {plan : output.Plan} {now : U64} {inc inc' : Inc Msg}

/-- What the log says of the connection before its segment, or its probe, is put off. -/
structure PutOffReads (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  four : HasFourTuple row.state
  flight : earliestOutstanding inc.agreed inc.proto = none
  shut : zeroWindowRegime inc.agreed inc.proto = zeroWindow row
  synAcked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss

/-- The entry of the segment, or the probe, that is put off. -/
abbrev putOffEntry (row : conn.Conn Bf Rn) (now : U64) : Entry Msg :=
  .lowerDeferred now.val (r1Pos row) (decide (row.send.una = row.send.iss))

/-- The position that waits is the one the log knew, or the first. -/
private theorem position_put_off {tr : List (Entry Msg)} {a : Agreed} {o : DeferredSend}
    (flight : earliestOutstanding a (proj tr) = none) (origin : deferredRtoOrigin a tr = some o) :
    earliestRtoPosition a tr = some o.seq := by
  rw [earliestRtoPosition, flight, origin]
  rfl

/-- The segment that waits, in the log after the call. -/
theorem origin_put_off (old : RowRecovery row inc) (why : ArmsDeferred row plan) (reads : PutOffReads row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [putOffEntry row now]) :
    ∃ o, deferredRtoOrigin inc'.agreed (entries inc'.log) = some o ∧ o.seq = r1Pos row ∧
      o.time = (armDeferredRetrans row now).retry_since.val ∧
      o.syn = !(sndState inc.agreed inc.proto).synAcked ∧
      o.probe = if zeroWindow row then some now.val else none := by
  have idle := why.empty.symm
  have shut := reads.shut
  rw [agreed, log]
  cases handoff : row.retrans.first_handoff with
  | None =>
    refine ⟨_, deferredRtoOrigin_snoc_lowerDeferred _ _ _ _ _ reads.flight
      ((old.handoff_sync reads.four idle).2 handoff), rfl, ?_, ?_, by rw [← shut]; rfl⟩
    · rw [TcpEffect.armDeferredRetrans_since_first now handoff]
    · have := reads.synAcked
      cases acked : (sndState inc.agreed inc.proto).synAcked <;> simp_all
  | Deferred =>
    obtain ⟨o, origin, seq, time, -⟩ := (old.handoff_sync reads.four idle).1 handoff
    have waits := old.deferred_origin reads.four
    have unprobed := waits.idle_probe_sync reads.four idle handoff o origin
    rw [ite_eq_left (why.again handoff).2, ite_self] at unprobed
    refine ⟨_, deferredRtoOrigin_snoc_putOff_again _ _ _ _ _ origin, seq,
      time.trans (congrArg UScalar.val (TcpEffect.armDeferredRetrans_since_again now handoff).symm),
      waits.syn_prefix_sync _ (List.prefix_refl _) o origin, by rw [← shut, unprobed]; rfl⟩

/-- No timeout of the segment that waits is counted: the count starts at the call. -/
theorem count_put_off (old : RowRecovery row inc) (why : ArmsDeferred row plan) (reads : PutOffReads row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [putOffEntry row now]) :
    retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row) = 0 := by
  rw [agreed, log]
  have idle := why.empty.symm
  cases handoff : row.retrans.first_handoff with
  | None =>
    exact retransmissionTimeouts_snoc_lowerDeferred _ _ _ _ _ reads.flight ((old.handoff_sync reads.four idle).2 handoff)
  | Deferred =>
    obtain ⟨o, origin, seq, -, -, count⟩ := (old.handoff_sync reads.four idle).1 handoff
    obtain ⟨shut, since⟩ := why.again handoff
    have native := old.r1.clock reads.four (.inr handoff) (TcpEffect.acked_of_zeroWindow shut)
      (TcpEffect.window_of_zeroWindow shut) (.inl since)
    have zero : retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) = 0 :=
      (Nat.min_eq_zero_iff.mp (count.symm.trans native)).resolve_right (by scalar_tac)
    rw [retransmissionTimeouts_snoc_other _ _ _ _ (fun _ e => by cases e) (fun _ _ e => by cases e), zero, ite_self]

/-- The recovery record keeps the segment that waits, its timer and its count. -/
theorem DeferredOriginRowInv.put_off (old : RowRecovery row inc) (why : ArmsDeferred row plan) (reads : PutOffReads row inc)
    (early : now ≠ seq.FAR) (finUnacked : row.state ≠ .FinWait2)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [putOffEntry row now]) :
    DeferredOriginRowInv (armDeferredRow row now) inc' := by
  have waits := old.deferred_origin reads.four
  have idle := why.empty.symm
  obtain ⟨o, origin, -, -, syn, probe⟩ := origin_put_off old why reads agreed log
  exact
    { unheld_deferred := fun _ _ _ _ _ _ => rfl
      flight_no_handoff := fun flight => absurd (congrArg UScalar.val idle) flight.ne
      non_live_no_handoff := fun gone => by
        obtain ⟨closed, listen, timeWait⟩ := why.live
        exact gone.elim (absurd · closed) (·.elim (absurd · listen) (absurd · timeWait))
      fin_acked_no_handoff := (absurd · finUnacked)
      syn_prefix_sync := by
        intro pre before o' found
        rw [log] at before
        rcases prefix_snoc_cases before with earlier | rfl
        · rw [agreed] at found ⊢
          exact waits.syn_prefix_sync pre earlier o' found
        · rw [← log, origin] at found
          obtain rfl := Option.some.inj found
          rw [agreed, proj_snoc_lowerDeferred]
          exact syn
      idle_probe_sync := by
        intro _ _ _ o' found
        obtain rfl := Option.some.inj (origin.symm.trans found)
        have since : (armDeferredRow row now).retrans.probe_since =
          if zeroWindow row then now else row.retrans.probe_since := rfl
        rw [probe, since]
        have closed : zeroWindow row = true ↔ row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 := by
          simp [zeroWindow]
        by_cases shut : zeroWindow row = true
        · rw [ite_eq_left shut, ite_eq_left shut, ite_eq_right early]
          exact (ite_eq_left (closed.mp shut)).symm
        · rw [ite_eq_right shut]
          exact (ite_eq_right (shut ∘ closed.mpr)).symm
      idle_probe_far := fun four _ atIss => by
        refine (ite_eq_right fun shut => ?_).trans (waits.idle_probe_far four idle atIss)
        exact TcpEffect.acked_of_zeroWindow shut atIss }

/-- The R1 facts: the count starts, and a report of the segment that waits stands. -/
theorem R1Row.put_off (old : RowRecovery row inc) (why : ArmsDeferred row plan) (reads : PutOffReads row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [putOffEntry row now]) :
    R1Row (armDeferredRow row now) inc' := by
  have zero : retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos (armDeferredRow row now)) = 0 :=
    count_put_off (row := row) old why reads agreed log
  refine ⟨fun _ _ pos => absurd zero pos.ne', fun _ _ reached => absurd zero (by omega), fun _ => ?_,
    fun _ _ advised _ => (nomatch advised), fun _ _ _ _ _ => rfl⟩
  change ReportInStall inc'.agreed (entries inc'.log) (r1Pos row)
  rw [agreed, log]
  have idle := why.empty.symm
  have flight : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := reads.flight
  cases handoff : row.retrans.first_handoff with
  | None =>
    have fresh := (old.handoff_sync reads.four idle).2 handoff
    refine .of_fresh fun k _ timer stall => ?_
    have before : k < (entries inc.log).length := by
      by_contra after
      rw [List.getElem?_append_right (Nat.le_of_not_lt after)] at timer
      cases List.mem_singleton.mp (List.mem_of_getElem? timer)
    have waited := (sameR1Stall_shrink before (by simp) stall)
    rw [sameR1Stall, sameStall, sameDeferredSynStall] at waited
    rcases waited with ⟨_, out, _⟩ | ⟨_, ⟨_, _, _, waits⟩, _⟩
    · have := (out _ before.le le_rfl).1
      rw [List.take_left, outstanding_false_of_idle flight] at this
      cases this
    · have := (waits _ before.le le_rfl).1
      rw [List.take_left, earliestRtoPosition, flight, fresh] at this
      cases this
  | Deferred =>
    obtain ⟨o, origin, -⟩ := (old.handoff_sync reads.four idle).1 handoff
    refine (old.r1.report reads.four).append (by simp) fun k => sameR1Stall_snoc_keep
      (fun _ => by rw [proj_snoc_lowerDeferred]) (fun out => by rwa [proj_snoc_lowerDeferred])
      (fun _ _ e => by cases e) fun position => ?_
    have again := deferredRtoOrigin_snoc_putOff_again inc.agreed _ now.val (r1Pos row)
      (decide (row.send.una = row.send.iss)) origin
    have same := Option.some.inj ((position_put_off flight origin).symm.trans position)
    refine ⟨(position_put_off (by rwa [proj_snoc_lowerDeferred]) again).trans (congrArg some same), ?_⟩
    simp [ordinaryRtoStallSince, again, origin, same, Option.filter]

/-- The timer of the segment that waits runs from the call, or from the time it ran from before. -/
theorem TimerStart.put_off (old : RowRecovery row inc) (why : ArmsDeferred row plan) (reads : PutOffReads row inc)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [putOffEntry row now])
    (rto : (row.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc'.agreed (entries inc'.log)) :
    TimerStart (armDeferredRow row now) inc' := by
  have idle := why.empty.symm
  cases handoff : row.retrans.first_handoff with
  | Deferred =>
    exact old.timer_start.of_append agreed log (by simp [Entry.isReaction]) id rfl rfl handoff.symm
      (TcpEffect.armDeferredRetrans_since_again now handoff)
      (TcpEffect.armDeferredDeadline_again now handoff) rfl
  | None =>
    have fresh := (old.handoff_sync reads.four idle).2 handoff
    refine .starts (row := row) agreed log ⟨rfl, ?_⟩ rfl rto (fun held => ?_) (fun free => ?_)
      (congrArg UScalar.val (TcpEffect.armDeferredRetrans_since_first now handoff)).le
      (fun _ _ e => by cases e) (count_put_off (row := row) old why reads agreed log)
    · rw [earliestRtoPosition, show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from reads.flight,
        fresh]
      rfl
    · rw [show (armDeferredRow row now).timers.retransmit = row.timers.retransmit from
        TcpEffect.armDeferredDeadline_held now held]
      exact old.hold_start.idle ⟨reads.four, why.live.2.2⟩ held idle _
    · refine (TcpLayerTopTimersChosen.armDeferredDeadline_first now handoff).trans_le ?_
      rw [show row.incarnation.ecn.timer_hold = false from free]
      exact Nat.min_le_left ..

/-- The pause after an ECN-Echo keeps its end and its timer. -/
theorem HoldStart.put_off (old : RowRecovery row inc) (why : ArmsDeferred row plan)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [putOffEntry row now]) :
    HoldStart (armDeferredRow row now) inc' := by
  have idle := why.empty.symm
  have kept (timer : row.ecn.timer_hold = true ∨ row.retrans.first_handoff = .Deferred) :
      HoldStart (armDeferredRow row now) inc' :=
    old.hold_start.of_append agreed log (·.quiet (by simp)) (by simp [Entry.ecnHoldExpiry?])
      (by simp [Entry.isReaction]) id ⟨rfl, rfl⟩
      (fun _ => ⟨idle, fun _ => timer.elim (TcpEffect.armDeferredDeadline_held now) (TcpEffect.armDeferredDeadline_again now)⟩)
      fun free _ => ⟨timer.resolve_left (by simp [free]), rfl⟩
  cases held : row.ecn.timer_hold with
  | true => exact kept (.inl held)
  | false =>
    cases handoff : row.retrans.first_handoff with
    | Deferred => exact kept (.inr handoff)
    | None =>
      refine old.hold_start.release agreed log (by simp) id held fun _ =>
        ⟨putOffEntry row now, by rw [log]; exact List.mem_append_right _ List.mem_cons_self, ?_⟩
      refine (TcpLayerTopTimersChosen.armDeferredDeadline_first now handoff).trans_le ?_
      rw [show row.incarnation.ecn.timer_hold = false from held]
      exact Nat.min_le_left ..

/-- The whole recovery record. -/
theorem RowRecovery.put_off (old : RowRecovery row inc) (why : ArmsDeferred row plan) (reads : PutOffReads row inc)
    (early : now ≠ seq.FAR) (finUnacked : row.state ≠ .FinWait2)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ [putOffEntry row now])
    (rto : (row.rtt.rto.val : Rat) ≤
      TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc'.agreed (entries inc'.log))
    (karn : KarnUnsampled row inc → KarnUnsampled (armDeferredRow row now) inc') :
    RowRecovery (armDeferredRow row now) inc' := by
  have idle := why.empty.symm
  have unaMax : row.send.max.val ≤ row.send.una.val := (congrArg UScalar.val idle).ge
  have proto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [log, proj_snoc_lowerDeferred]
  obtain ⟨o, origin, seq, time, -, -⟩ := origin_put_off old why reads agreed log
  have position : earliestRtoPosition inc'.agreed (entries inc'.log) = some (r1Pos row) :=
    (position_put_off (by rw [agreed]; exact (congrArg _ proto).trans reads.flight) origin).trans (congrArg some seq)
  have count := count_put_off old why reads agreed log
  exact
    { newreno_sync := fun four sent => by
        rw [agreed, log, newRenoRecoveryEnd, fold_snoc_deferred]
        exact old.newreno_sync four sent
      limited_sync := fun four est episode dups => by
        rw [proto, agreed] at est
        rw [agreed, log, lossEpisode, fold_snoc_deferred] at episode
        rw [agreed, log, dupAcks, fold_snoc_deferred] at dups
        rw [agreed, log, limitedSent, fold_snoc_deferred]
        exact old.limited_sync four est episode dups
      retrans_origin_sync := fun _ flight => absurd unaMax flight.not_ge
      rto_sync := fun four sent point found => by
        rw [agreed, log, rtoRecoveryPoint, fold_snoc_deferred] at found
        exact old.rto_sync four sent point found
      handoff_sync := fun _ _ =>
        ⟨fun _ => ⟨o, origin, seq, time, position, congrArg (min · U8.max) count.symm⟩, nofun⟩
      syn_resent_timeout := fun syn resent => old.syn_resent_timeout syn (by rwa [proto] at resent)
      karn_unsampled := karn old.karn_unsampled
      rto_est_sync := rtoEst_of_same old.rto_est_sync id rfl (by
        rw [agreed, log]
        rw [TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ (putOffEntry row now) rfl
          (fun _ _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)])
      last_send_sync := fun four t sent => old.last_send_sync four t (by
        unfold lastTextSendAt at sent ⊢
        rwa [log, proj_snoc_lowerDeferred] at sent)
      deferred_origin := fun _ => .put_off old why reads early finUnacked agreed log
      una_since_far := fun four _ stopped => by
        cases handoff : row.retrans.first_handoff with
        | None => exact absurd ((TcpEffect.armDeferredRetrans_since_first now handoff).symm.trans stopped) early
        | Deferred =>
          rw [show (armDeferredRow row now).timers.retransmit = _ from TcpEffect.armDeferredDeadline_again now handoff]
          exact old.una_since_far four (.inr handoff)
            ((TcpEffect.armDeferredRetrans_since_again now handoff).symm.trans stopped)
      flight_cover := flightCover_of_idle unaMax
      resent_sync := old.resent_sync.of_same id rfl rfl rfl rfl rfl (fun y => by
          rw [agreed, log, timerResentPosition, fold_snoc_deferred]
          rfl) fun _ => by rw [proto, agreed]
      dup_idle := .of_same old.dup_idle id rfl rfl (.inl (by
        rw [agreed, log, dupAcks, fold_snoc_deferred]
        rfl))
      fast_gate := old.fast_gate.snoc_same id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl agreed log
        (lossEpisode_snoc_lowerDeferred ..) nofun (fun est => by rwa [proto, agreed] at est) id
      go_back := old.go_back.of_step_quiet (fun four behind _ => ⟨four, behind, le_rfl, le_rfl⟩) agreed _ log (by simp)
      go_back_pending := old.go_back_pending.of_step (fun four _ => ⟨four, le_rfl, le_rfl, rfl, le_rfl⟩) agreed _ log
        (by simp) (fun unsent => by rwa [proto]) (.of_silent agreed _ log (by simp [Entry.event?]))
      rxt_high := .of_idle unaMax
      lost_owed := old.lost_owed.of_same id rfl rfl rfl rfl
      spec_round := specRound_lowerDeferred old.spec_round id rfl rfl rfl (by unfold RoundColdKept; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
        rfl agreed log
      r1 := .put_off old why reads agreed log
      iw_count := (old.iw_count.of_log (iwLogKept_append_silent agreed log (by simp [Silent, Entry.event?]))).of_same id
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (TcpLayerTopRowIwCount.IwLogKept.rfl _) id
      lt_credit := (old.lt_credit.of_log
        (ltLogKept_append_ltQuiet agreed log (by simp [LtQuiet, Silent, Entry.event?]))).of_same id
        rfl (TcpLayerTopRowIwCount.LtLogKept.rfl _) id
      recover_cover := .of_idle unaMax
      timer_start := .put_off old why reads agreed log rto
      hold_start := .put_off old why agreed log }

end TcpLayerTopRowRecovery
