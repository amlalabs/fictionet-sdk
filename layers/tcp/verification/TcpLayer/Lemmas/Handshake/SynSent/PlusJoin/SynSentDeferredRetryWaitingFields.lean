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
import TcpLayer.Lemmas.Row.Recovery.Base.HoldAgreed
import TcpLayer.Lemmas.Row.Recovery.Base.TimerAgreed
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Cong.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Rules
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Timers
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.CrossingShiftNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingRecovery
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingHrow
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingProbeAt
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingSyncNative
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckRttOff
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentUnsentIdleFar
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Agreed
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # The SYN-SENT arrival over the carried relation, unsent and due arms included

`connected_synSent_plus` proves `ConnectedHandshakeArrival ... .SynSent` over
`TcpTopInvPlus` with the unsent active-OPEN `SYN-SENT` slice (`send.max ≤ send.iss`,
both quiet and due-timer) discharged unconditionally from `SynSentFresh.unsent_ts_offer`,
the unheld deferred-expiry receipt (`SelectedDeferredTickReceiptPlus`), and the row reads
(`RowReads.seat_reads`).
-/

/-- The crossing `<SYN>`'s row clauses, from the row records. -/
theorem crossingRowOk_of_records : (TcpLayerTopHandshakeSynSentCrossingArrive.CrossingRowOk cookieKey deviceMtu) :=
  TcpLayerTopHandshakeSynSentCrossingCompose.crossingRowOk_of
    TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
    TcpLayerTopHandshakeSynSentCrossingCompose.crossingSynSentExtra_of_records

/-- The retransmission records of a seated `SYN-SENT` row whose SYN has not gone
(SND.MAX = ISS) across the peer's crossing `<SYN>` (RFC 9293 section 3.10.7.3, fourth
check): nothing is outstanding before or after it (no SYN of ours on the log), so the
recovery, origin and RTO clauses are vacuous, and a first segment held below TCP keeps
its deferred origin, since the bare SYN carries no ACK (RFC 6298 section 5). -/
theorem crossing_recovery_unsent {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row after : conn.Conn B E} {inc : Inc Msg} {a : Agreed} {x : Rx} {more : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {clock shiftValue : U64} {shift : U8}
    (state : row.state = .SynSent) (maxIss : row.send.max = row.send.iss)
    (unaIss : row.send.una = row.send.iss)
    (old : TcpLayerTopRowRecovery.RowRecovery row inc)
    (oldOff : row.agreed.stamps = .Off)
    (noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (noSyns : ourSyns inc.proto = [])
    (ackOff : x.seg.header.flags.ack = false)
    (notEst : established a (inc.proto ++ [.received x]) = false)
    (oldClock : row.now.val ≤ clock.val)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok shiftValue)
    (positive : shiftValue ≠ 0#u64) (shiftBound : shift.val ≤ 14)
    (run : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack
      seg bytes shift = ok (.None, after))
    (nextUna : row.send.next = row.send.una) :
    TcpLayerTopRowRecovery.RowRecovery after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨after', selectedRun, stateAfter, _, _, _, _, _, _, _, _, issA, unaA, maxA, _, nextA, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
      positive shiftBound
  rw [run] at selectedRun
  obtain rfl := (Prod.mk.inj (ok_inj selectedRun)).2
  obtain ⟨_, _, _, _, _, rtt, _, retrans, _, _, _, _, _, _, _, _, _, _, _, recoverA, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss
      after run
  have unaEq : after.send.una = row.send.una := unaA
  have maxEq : after.send.max = row.send.max := maxA
  have issEq : after.send.iss = row.send.iss := issA
  have notSent : ¬ after.send.iss.val < after.send.max.val := by
    rw [issEq, maxEq, maxIss]; exact Nat.lt_irrefl _
  have notOut : ¬ after.send.una.val < after.send.max.val := by
    rw [unaEq, maxEq, unaIss, maxIss]; exact Nat.lt_irrefl _
  have protoAfter : proj (entries inc.log ++ [.received x more]) = inc.proto ++ [.received x] := by
    rw [TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
    rfl
  have noneBefore (a0 : Agreed) : earliestOutstanding a0 (proj (entries inc.log)) = none := by
    change earliestOutstanding a0 inc.proto = none
    unfold earliestOutstanding
    simp [TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a0 _ noSyns]
  have noneAfter : earliestOutstanding a (proj (entries inc.log ++ [.received x more])) = none := by
    rw [protoAfter]
    unfold earliestOutstanding
    have hno' : ourSyns (inc.proto ++ [.received x]) = [] := by
      rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received inc.proto x, noSyns]
    simp [TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a _ hno']
  have deferred : deferredRtoOrigin a (entries inc.log ++ [.received x more]) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    have step : deferredRtoOrigin a (entries inc.log ++ [.received x more]) =
        deferredRtoOrigin a (entries inc.log) := by
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [noneBefore a, ackOff]
    rw [step]
    exact TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc a inc.agreed noProc
  have position : earliestRtoPosition a (entries inc.log ++ [.received x more]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    unfold earliestRtoPosition
    rw [noneAfter, noneBefore inc.agreed, deferred]
  have timeouts : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
      retransmissionTimeouts a (entries inc.log ++ [.received x more]) y =
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
    intro y hy
    rw [retransmissionTimeouts_snoc_received, position, hy, ackOff]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a inc.agreed
      noProc y
  obtain ⟨_, _, _, marker, _, active, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingSync.crossing_sync_native bR bM eR eM row clock
      mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state after run
  have keepMarker (off : after.agreed.stamps = .Off) : after.karn = row.karn := by
    change after.incarnation.karn = row.incarnation.karn
    rw [marker, active off]
  have oldHandoff := old.handoff_sync four (unaIss.trans maxIss.symm)
  have seqEq : UInt32.ofNat after.send.una.val = UInt32.ofNat row.send.una.val := by rw [unaEq]
  have kept := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_hrow bR bM eR eM row clock
    oldClock mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound after
    run
  have retransmitKept : after.timers.retransmit = row.timers.retransmit :=
    kept .timersRetransmit (by decide)
  have ecnKept : after.ecn.ece_owed = row.ecn.ece_owed ∧
      after.ecn.cwr_owed = row.ecn.cwr_owed ∧
      after.ecn.reduced_until = row.ecn.reduced_until ∧
      after.ecn.timer_hold = row.ecn.timer_hold ∧
      after.ecn.hold_end = row.ecn.hold_end := kept .ecnState (by decide)
  have defOrig : TcpLayerTopRowRecovery.DeferredOriginRowInv after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
    have oldDef := old.deferred_origin four
    refine
      { unheld_deferred := fun _ _ _ _ armed unheld => by
          rw [retrans]
          rw [retransmitKept] at armed
          rw [ecnKept.2.2.2.1] at unheld
          exact oldDef.unheld_deferred (by rw [state]; exact conn.State.noConfusion)
            (by rw [state]; exact conn.State.noConfusion)
            (by rw [state]; exact conn.State.noConfusion)
            (unaIss.trans maxIss.symm) armed unheld
        flight_no_handoff := fun out => absurd out notOut
        non_live_no_handoff := fun nl => by
          exfalso
          rcases nl with h | h | h <;>
            (change after.incarnation.state = _ at h; rw [stateAfter] at h; cases h)
        fin_acked_no_handoff := fun h => by
          exfalso
          change after.incarnation.state = _ at h; rw [stateAfter] at h; cases h
        syn_prefix_sync := ?_
        idle_probe_sync := fun _ _ held o ho => by
          change deferredRtoOrigin a
            (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) =
              some o at ho
          rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, deferred] at ho
          rw [retrans] at held ⊢
          rw [retransmitKept]
          have h := oldDef.idle_probe_sync four (unaIss.trans maxIss.symm) held o ho
          simp only [unaEq, issEq, unaIss, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at h ⊢
          exact h
        idle_probe_far := TcpLayerTopRowRecovery.IdleProbeFar.of_far (by
          rw [retrans]
          exact oldDef.idle_probe_far four (unaIss.trans maxIss.symm) (Or.inr unaIss)) }
    show ∀ pre, pre <+:
        entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log →
      ∀ o, deferredRtoOrigin a pre = some o → o.syn = !(sndState a (proj pre)).synAcked
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
    refine TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received a _ x more ?_
    intro pre hpre o ho
    have hnp' : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj pre) :=
      TcpLayerTopHandshakeSynSentAgreedCongFns.np_prefix noProc
        (by obtain ⟨r, hr⟩ := hpre; exact ⟨r, hr⟩)
    rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc inc.agreed a hnp']
      at ho
    rw [← TcpLayerTopHandshakeSynSentAgreedBase.sndState_agreed_noProc inc.agreed a _ hnp']
    exact oldDef.syn_prefix_sync pre hpre o ho
  have r1New : TcpLayerTopRowRecovery.R1Row after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more) := by
    obtain ⟨-, recoveryEq, -⟩ :=
      TcpLayerTopHandshakeSynSentCrossingCompose.crossing_congestion_opened bR bM eR eM
        { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
        positive shiftBound after run
    have afterNotFast : after.congestion.recovery ≠ .Fast := by
      intro h
      change after.incarnation.congestion.recovery = .Fast at h
      rw [recoveryEq] at h
      split at h <;> cases h
    have hy : TcpLayerTopRowRecovery.r1Pos after = TcpLayerTopRowRecovery.r1Pos row := by
      show UInt32.ofNat after.send.una.val = UInt32.ofNat row.send.una.val; rw [unaEq]
    have ent : entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log =
        entries inc.log ++ [Entry.received x more] :=
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries inc a x more
    have countLe : ∀ y, retransmissionTimeouts a (entries inc.log ++ [Entry.received x more]) y ≤
        retransmissionTimeouts inc.agreed (entries inc.log) y := by
      intro y
      have le := TcpLayerTopRowRecovery.retransmissionTimeouts_snoc_le a (entries inc.log)
        (Entry.received x more) y (fun t h => by cases h)
      rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a inc.agreed
        noProc y] at le
      exact le
    have unanswered : probesAnswered inc.agreed inc.proto = false := by
      have hw := TcpLayerTopHandshakeSynSentCrossingFields.wnd_noProc inc.agreed _ noProc
      unfold probesAnswered adoptedZero effectiveWindow
      simp [hw]
    have notFirst : ¬ TcpLayerTopRowRecovery.SynAckFirst row inc := fun s => by
      have h2 := s.2.1
      rw [maxIss] at h2
      exact Nat.lt_irrefl _ h2
    -- the stall at SND.UNA runs on across the bare SYN (no ACK, nothing outstanding)
    have ext : ∀ k, sameR1Stall inc.agreed (entries inc.log) (TcpLayerTopRowRecovery.r1Pos row) k
          (entries inc.log).length →
        sameR1Stall a (entries inc.log ++ [Entry.received x more])
          (TcpLayerTopRowRecovery.r1Pos row) k (entries inc.log ++ [Entry.received x more]).length := by
      intro k st
      have st' := (TcpLayerTopHandshakeSynSentAgreedRttRules.sameR1Stall_noProc a inc.agreed
        noProc _ k _).mpr st
      have noOut : outstanding (sndState a (proj (entries inc.log)))
          (TcpLayerTopRowRecovery.r1Pos row) = false := by
        have i0 := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a _ noSyns
        unfold outstanding
        change ((sndState a inc.proto).iss.isSome && _) = false
        rw [i0]
        rfl
      refine TcpLayerTopRowRecovery.sameR1Stall_snoc_keep
        (fun out => absurd out (by rw [noOut]; exact Bool.false_ne_true)) ?_ ?_ ?_ st'
      · intro out
        exfalso
        have i0 := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a _ noSyns
        unfold outstanding at out
        change ((sndState a inc.proto).iss.isSome && _) = true at out
        rw [i0] at out
        cases out
      · intro r mm h
        cases h
        exact fun hc => by rw [ackOff] at hc; cases hc.1
      · intro hpos
        have hpos0 : earliestRtoPosition inc.agreed (entries inc.log) =
            some (TcpLayerTopRowRecovery.r1Pos row) := by
          rw [← TcpLayerTopHandshakeSynSentAgreedUserTimers.earliestRtoPosition_noProc a inc.agreed
            noProc]
          exact hpos
        refine ⟨position.trans hpos0, ?_⟩
        have hdefA : deferredRtoOrigin a (entries inc.log ++ [Entry.received x more]) =
            deferredRtoOrigin a (entries inc.log) := by
          rw [deferred, ← TcpLayerTopHandshakeSynSentAgreedUserTimers.deferredRtoOrigin_noProc a
            inc.agreed noProc]
        have eo0 := noneBefore a
        simp only [earliestRtoPosition, eo0, Option.none_or] at hpos
        obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
        exact TcpLayerTopRowRecovery.ordinary_of_origin a (entries inc.log) _ _ o ho hseq hdefA
    refine ⟨fun _ _ _ => ?_, fun f nx cnt pa _ => ?_, fun f => ?_, fun f runA adv on => ?_,
      fun _ _ acked _ _ => ?_⟩
    · change after.incarnation.send.una.val ≤ after.incarnation.congestion.recover.val ∧ _
      rw [unaEq, recoverA, unaIss]
      exact ⟨Nat.le_refl _, afterNotFast⟩
    · change 3 ≤ retransmissionTimeouts a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after) at cnt
      rw [ent, hy] at cnt
      have old0 := old.r1.advice four nextUna (le_trans cnt (countLe _)) unanswered notFirst
      change TcpLayerTopRowRecovery.AdviceSince a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after)
      rw [ent, hy]
      have prior := (old.r1.agreed_noProc a noProc).advice four nextUna
        (by change 3 ≤ retransmissionTimeouts a (entries inc.log) _
            rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.retransmissionTimeouts_noProc a
              inc.agreed noProc]
            exact le_trans cnt (countLe _))
        (by change probesAnswered a inc.proto = false
            rw [TcpLayerTopHandshakeSynSentAgreedUserTimers.probesAnswered_noProc a inc.agreed noProc]
            exact unanswered)
        notFirst
      exact prior.append_nosend (fun e he s n h => by rw [List.mem_singleton] at he; subst he; cases h)
    · change TcpLayerTopRowRecovery.ReportInStall a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after)
      rw [ent, hy]
      have old0 := (old.r1.agreed_noProc a noProc).report four
      change TcpLayerTopRowRecovery.ReportInStall a (entries inc.log)
        (TcpLayerTopRowRecovery.r1Pos row) at old0
      refine old0.append (fun e he t h => by rw [List.mem_singleton] at he; subst he; cases h) ?_
      intro k st
      exact ext k ((TcpLayerTopHandshakeSynSentAgreedRttRules.sameR1Stall_noProc a inc.agreed
        noProc _ k _).mp st)
    · have run0 : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred := by
        rcases runA with lt | held
        · exact absurd lt notOut
        · right
          have e : after.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff :=
            congrArg (·.first_handoff) retrans
          change after.incarnation.retrans.first_handoff = _ at held
          rw [← e]; exact held
      have adv0 : row.retrans.r1_advised = true := by
        have e : after.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised :=
          congrArg (·.r1_advised) retrans
        change after.incarnation.retrans.r1_advised = true at adv
        rw [← e]; exact adv
      obtain ⟨settingsEq⟩ : after.settings = row.settings ∧ True := ⟨by
          obtain ⟨_, _, _, se, _⟩ :=
            TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native bR bM eR eM row clock
              mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state
              unaIss after run
          exact se, trivial⟩
      rw [settingsEq] at on
      obtain ⟨k, t, st, hr, rep⟩ := old.r1.advised four run0 adv0 on
      have hk := TcpLayerTopRowRecovery.sameR1Stall_lt st
      change ∃ k t, sameR1Stall a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc
        inc a x more).log) (TcpLayerTopRowRecovery.r1Pos after) k _ ∧ _ ∧ _
      rw [ent, hy]
      refine ⟨k, t, ext k st, ?_, by rw [List.getElem?_append_left hk]; exact rep⟩
      rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
      have e1 := TcpLayerTopHandshakeSynSentAgreedRttRules.take_thresholds a inc.agreed noProc
        tcpEndpointConfig k (TcpLayerTopRowRecovery.r1Pos row)
      have e2 := TcpLayerTopHandshakeSynSentAgreedRttRules.take_reached a inc.agreed noProc
        k (TcpLayerTopRowRecovery.r1Pos row) t
      change reached a ((entries inc.log).take k) (TcpLayerTopRowRecovery.r1Pos row) t
        (thresholds tcpEndpointConfig a ((entries inc.log).take k)
          (TcpLayerTopRowRecovery.r1Pos row)).1 = true
      rw [e1, e2]
      exact hr
    · exact absurd (by
        change after.incarnation.send.una = after.incarnation.send.iss
        rw [unaEq, issEq, unaIss]) acked
  refine
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [maxEq, unaEq, maxIss, unaIss]))
    { r1 := fun _ => r1New
      iw_count := TcpLayerTopRowIwCount.IwCount.of_not_est (by
        change established a (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = false
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]; exact notEst)
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_not_est (by
        change established a (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = false
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]; exact notEst)
      newreno_sync := fun _ sent => absurd sent notSent
      limited_sync := fun _ est => by
        change established a
          (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = true at est
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, notEst] at est
        cases est
      rto_sync := fun _ sent => absurd sent notSent
      handoff_sync := fun _ _ => ⟨fun held => ?_, fun none0 => ?_⟩
      syn_resent_timeout := by
        intro impossible
        change after.incarnation.state = .SynSent at impossible
        rw [stateAfter] at impossible
        cases impossible
      karn_unsampled := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_karn_unsampled
        old.karn_unsampled state noProc oldOff keepMarker unaEq maxEq
      rto_est_sync := TcpLayerTopRowRecovery.rtoEst_of_same old.rto_est_sync (fun _ => four) rtt (by
        change (rtoAfter tcpEndpointConfig.rto a (entries
          (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log)).estimate = _
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est tcpEndpointConfig.rto a
            (entries inc.log) x more notEst,
          ← TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc inc.agreed a tcpEndpointConfig.rto
            (q := entries inc.log) noProc])
      last_send_sync := TcpLayerTopRowRecovery.lastSendLe_of_same old.last_send_sync (fun _ => four)
        (TcpLayerTopHandshakeSynSentCrossingCompose.crossing_last_send_native bR bM eR eM row clock
          mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state
          after run) (by
        unfold TcpLayerTopRowRecovery.lastTextSendAt
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpLayerTopHandshakeListenSynTrace.proj_append_entry]
        change ((txs (inc.proto ++ [.received x])).filter _).getLast?.map _ =
          ((txs inc.proto).filter _).getLast?.map _
        have sameTx : txs (inc.proto ++ [.received x]) = txs inc.proto := by
          simp [txs, List.filterMap_append, Event.tx?]
        rw [sameTx])
      deferred_origin := fun _ => defOrig
      timer_start := .of_append (TcpLayerTopRowRecovery.TimerStart.agreed_noProc (a' := a) old.timer_start noProc) rfl
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries inc a x more) (fun _ member => nomatch member)
        (fun _ => ⟨four, by rw [state]; nofun⟩) unaEq maxEq (by rw [retrans]) (by rw [retrans]) retransmitKept
        (by rw [rtt]) (.arrival (TcpLayerTopHandshakeSynSentCrossingStep.acksNew_of_no_ack _ _ ackOff) (by simp))
      hold_start := old.hold_start.first_processed noProc
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries inc a x more)
        ⟨four, by rw [state]; nofun⟩ unaEq maxEq (by rw [retrans]) retransmitKept ecnKept.2.2.2.1 (by rw [rtt])
      una_since_far := old.una_since_far.of_same (fun _ => four) (by rw [unaEq])
        (by rw [maxEq]) (by rw [retrans]) (by rw [retrans]) retransmitKept
      fast_gate := TcpLayerTopHandshakeSynSentCrossingCompose.crossing_fastGate bR bM eR eM row clock
        mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound state unaIss
        (Nat.le_of_eq (congrArg UScalar.val maxIss).symm)
        (by have := congrArg UScalar.val maxIss; omega) old.fast_gate after run
      spec_round := by
        intro _ establishedAfter _ _
        change established a (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).proto = true at establishedAfter
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, notEst] at establishedAfter
        cases establishedAfter
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
        change dupAcks a (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = 0
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpProtoSpec.dupAcks_snoc_received]
        have hdup : isDuplicateAck a (proj (entries inc.log)) x = false := by
          unfold isDuplicateAck; simp [ackOff]
        have h0 : dupAcks a (entries inc.log) = 0 :=
          (TcpLayerTopHandshakeSynSentAgreedRttFns.dupAcks_noProc (a := a) (a' := inc.agreed)
            (q := entries inc.log) noProc).trans (old.dup_idle four (unaIss.trans maxIss.symm))
        simp [hdup, h0])
      resent_sync := by
        have idle0 : row.send.max.val ≤ row.send.una.val := Nat.le_of_eq (by rw [maxIss, unaIss])
        have resentEnd := TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_resent_end bR bM eR eM
          row clock mss ws sack seg bytes shift shiftValue noAck noRst syn room positive shiftBound
          after run
        have zero : row.send_cold.timer_resent = assemble.Run.EMPTY := (old.resent_sync four).2.2.1 maxIss
        refine TcpLayerTopRowRecovery.ResentSync.of_idle
          (Nat.le_of_eq (by rw [maxEq, unaEq, maxIss, unaIss]))
          (by rw [resentEnd, zero]; simp [assemble.Run.EMPTY]) (fun _ => by rw [resentEnd]; exact zero) ?_
          (fun t => old.resent_sync.not_timeout four idle0
            ((TcpLayerTopHandshakeSynSentCrossingCompose.crossing_recovery_timeout_iff bR bM eR eM
              { row with now := clock } mss ws sack seg bytes shift shiftValue noAck noRst syn room
              positive shiftBound after run).mp t))
        show (timerResentPosition a
          (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) 0).1 = false
        rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
          TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
        simp only [TcpLayerTopHandshakeSynSentCrossingCompose.timerResentPosition_noProc a inc.agreed
            _ noProc, old.resent_sync.bit_off four idle0, Bool.false_and] }
  · have d0 : row.retrans.first_handoff = .Deferred := by rw [← retrans]; exact held
    obtain ⟨o, ho, hseq, htime, hpos, hcount⟩ := oldHandoff.1 d0
    refine ⟨o, ?_, ?_, ?_, ?_, ?_⟩
    · change deferredRtoOrigin a
        (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = some o
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, deferred]
      exact ho
    · rw [seqEq]; exact hseq
    · rw [retrans]; exact htime
    · change earliestRtoPosition a
        (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = _
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, position, seqEq]
      exact hpos
    · change after.retrans.retransmissions.val = min (retransmissionTimeouts a
        (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log)
        (UInt32.ofNat after.send.una.val)) U8.max
      rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, seqEq, timeouts _ hpos,
        retrans]
      exact hcount
  · have n0 : row.retrans.first_handoff = .None := by rw [← retrans]; exact none0
    change deferredRtoOrigin a
      (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a x more).log) = none
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries, deferred]
    exact oldHandoff.2 n0

end TcpLayerTopHandshakeSynSentPlusJoin

#print axioms TcpLayerTopHandshakeSynSentPlusJoin.crossingRowOk_of_records
