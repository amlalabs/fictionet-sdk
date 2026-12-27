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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitStateOfNoFin
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe
  DeferredOriginRowInv UnaSinceFar FlightCover ResentSync)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape sent_cold_fields)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- A row emit that leaves nothing outstanding sent no text, SYN or FIN, at SND.UNA = SND.MAX. -/
theorem emit_quiet (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : row'.send.una = row'.send.max) :
    row.send.una = row.send.max ∧ s'.built.plan.text = 0#u64 ∧
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧ end1 = s'.built.plan.seq ∧
      row'.send.max = row.send.max := by
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hm := C.hcur.max_val
  have hv : row'.incarnation.send.una.val = row'.incarnation.send.max.val := congrArg (·.val) h
  have una_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  have seq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := C.ready.plan_facts.seq_le_max
  have nocc : ¬ (0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
    intro occ
    have hne := C.hcur.end_ne.mpr occ
    have hend := C.hcur.end_val
    have hge : s'.built.plan.seq.val ≤ end1.val := by
      rw [hend]; split <;> split <;> omega
    have hne' : end1.val ≠ s'.built.plan.seq.val := fun e => hne (UScalar.eq_of_val_eq e)
    have una_next := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
    have next_max := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
    have hseq := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ
    rw [hu] at hv
    omega
  have hend1 : end1 = s'.built.plan.seq := by
    by_contra hne; exact nocc (C.hcur.end_ne.mp hne)
  have hmax' : row'.incarnation.send.max.val = row.incarnation.send.max.val := by
    rw [hm, hend1]; omega
  refine ⟨?_, ?_, ?_, hend1, UScalar.eq_of_val_eq hmax'⟩
  · apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val = row.incarnation.send.max.val
    rw [hu] at hv; omega
  · apply UScalar.eq_of_val_eq
    have z : (0#u64 : U64).val = 0 := rfl
    rw [z]; omega
  · by_contra hf; exact nocc (Or.inr hf)

/-- A row emit leaves a CLOSED, LISTEN, TIME-WAIT or FIN-WAIT-2 row in its state. -/
private theorem emit_state_back (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : row'.state = .Closed ∨ row'.state = .Listen ∨ row'.state = .TimeWait ∨
      row'.state = .FinWait2) :
    row.state = row'.state := by
  change row'.incarnation.state = _ ∨ row'.incarnation.state = _ ∨ row'.incarnation.state = _ ∨
    row'.incarnation.state = _ at h
  change row.incarnation.state = row'.incarnation.state
  rcases C.hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
  · exact e.symm
  all_goals rw [e] at h; simp at h

/- `RowRecovery.retrans_origin_sync` across the emit: a retransmission timeout at a clock where
`now + RTO` saturates (`RtoProgressClock`) leaves the timer at FAR with data outstanding. In
`Conn::sent` (output.rs) the resend at SND.UNA then resets `una_since` and
`retransmissions` only when the timer was stopped (`timers.retransmit == FAR` and nothing was
outstanding, `prev_max == send.una`) or under the ECN hold, so the stall and its timeout count
go on, as the log has them (`stalledSince_sent_keep`; `retransmissionTimeouts_snoc_other`).
Native run: `crates/layers/tcp/tests/suite/retransmission_deadline.rs` `a_late_clock_resend_keeps_the_timeout_count`. -/

theorem emit_handoff_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.una = row'.send.max →
      (row'.retrans.first_handoff = .Deferred →
        ∃ o, deferredRtoOrigin (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some o ∧
          o.seq = UInt32.ofNat row'.send.una.val ∧ o.time = row'.retrans.retry_since.val ∧
          earliestRtoPosition (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = some (UInt32.ofNat row'.send.una.val) ∧
          row'.retrans.retransmissions.val =
            min (retransmissionTimeouts (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) (UInt32.ofNat row'.send.una.val))
              U8.max) ∧
      (row'.retrans.first_handoff = .None → deferredRtoOrigin (Inc.appendOwn inc [.entry (.sent tx more)]).agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = none) := by
  intro _ heq
  obtain ⟨huna_max, t0, f0, _, hmax'⟩ := emit_quiet C heq
  have hret : row'.incarnation.retrans = row.incarnation.retrans :=
    sent_quiet_retrans _ _ _ _ s'.clock row row' s'.built C.hsent t0 f0
  have hfh : row'.retrans.first_handoff = row.retrans.first_handoff :=
    congrArg conn.RetransLimits.first_handoff hret
  have hsince : row'.retrans.retry_since = row.retrans.retry_since :=
    congrArg conn.RetransLimits.retry_since hret
  have hcount : row'.retrans.retransmissions = row.retrans.retransmissions :=
    congrArg conn.RetransLimits.retransmissions hret
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  obtain ⟨hD, hN⟩ := h.handoff_sync C.hfour huna_max
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hdef := TcpProtoSpec.deferredRtoOrigin_snoc_sent inc.agreed (entries inc.log) tx more
  have hle : row.send.iss.val ≤ row.send.max.val := by
    have := C.ready.iss_una; have := C.ready.una_max; omega
  have eoOld := eo_none_of_rm C.hrm0 C.hfour huna_max hle
  have eoNew : earliestOutstanding inc.agreed (proj (entries inc.log ++ [.sent tx more])) = none := by
    have e := eo_none_of_rm C.hrm' (C.hcore.hasFourTuple_iff.mpr C.hfour) heq
      (by rw [hiss, hmax']; exact hle)
    rw [hent, hag] at e
    exact e
  have erp : earliestRtoPosition inc.agreed (entries inc.log ++ [.sent tx more]) =
      earliestRtoPosition inc.agreed (entries inc.log) := by
    unfold earliestRtoPosition
    rw [eoOld, eoNew, hdef]
  rw [hag, hent, hdef, erp, hfh, hsince, hcount, hu]
  refine ⟨fun hdf => ?_, hN⟩
  obtain ⟨o, ho, hs, ht, hp, hc⟩ := hD hdf
  refine ⟨o, ho, hs, ht, hp, ?_⟩
  rw [retransmissionTimeouts_snoc_other _ _ _ (.sent tx more) (by intro t hh; cases hh)
    (by intro r n hh; cases hh), erp, hp]
  simpa using hc

theorem emit_deferred_origin (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → DeferredOriginRowInv row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _
  have d := h.deferred_origin C.hfour
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hdef := TcpProtoSpec.deferredRtoOrigin_snoc_sent inc.agreed (entries inc.log) tx more
  have hu : row'.send.una = row.send.una := C.hcur.una
  have hiss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  have hwin : row'.send.window = row.send.window := C.hcur.window
  have hhold : row'.ecn.timer_hold = row.ecn.timer_hold := C.hpost.ecn_hold_kept
  -- the facts of a quiet emit (nothing outstanding after it)
  have quietFacts : row'.send.una = row'.send.max →
      row.send.una = row.send.max ∧ row'.state = row.state ∧
        row'.retrans = row.retrans ∧ row'.timers.retransmit = row.timers.retransmit := by
    intro heq
    obtain ⟨huna_max, t0, f0, hend1, _⟩ := emit_quiet C heq
    exact ⟨huna_max, emit_state_of_noFin C f0,
      sent_quiet_retrans _ _ _ _ s'.clock row row' s'.built C.hsent t0 f0,
      C.hpost.retransmit_kept_empty hend1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c0 l0 t0 heq armed held
    obtain ⟨huna_max, hst, hret, htimer⟩ := quietFacts heq
    rw [hst] at c0 l0 t0
    rw [htimer] at armed
    rw [hhold] at held
    rw [hret]
    exact d.unheld_deferred c0 l0 t0 huna_max armed held
  · intro hlt
    by_cases hflight : row.send.una.val < row.send.max.val
    · exact emit_handoff_none C (d.flight_no_handoff hflight)
    · have hidle : row.send.una = row.send.max := by
        apply UScalar.eq_of_val_eq
        have : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
        change ¬ row.incarnation.send.una.val < row.incarnation.send.max.val at hflight
        change row.incarnation.send.una.val = row.incarnation.send.max.val
        omega
      by_cases occ : 0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · obtain ⟨_, _, una_next, next_max, _⟩ :=
          (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
        have hseq := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ
        exact sent_handoff_cleared _ _ _ _ s'.clock row row' s'.built C.hsent hidle occ hseq
      · exfalso
        have hend1 : end1 = s'.built.plan.seq := by
          by_contra hne; exact occ (C.hcur.end_ne.mp hne)
        have hm := C.hcur.max_val
        have hu' : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
        have seq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
          C.ready.plan_facts.seq_le_max
        have hv : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg (·.val) hidle
        change row'.incarnation.send.una.val < row'.incarnation.send.max.val at hlt
        rw [hu', hm, hend1] at hlt
        omega
  · intro nl
    have hst := emit_state_back C (by rcases nl with e | e | e <;> simp [e])
    rw [← hst] at nl
    exact emit_handoff_none C (d.non_live_no_handoff nl)
  · intro fw
    have hst := emit_state_back C (Or.inr (Or.inr (Or.inr fw)))
    rw [← hst] at fw
    exact emit_handoff_none C (d.fin_acked_no_handoff fw)
  · intro pre hpre o ho
    rw [hag] at ho ⊢
    rw [hent] at hpre
    rcases TcpLayerTopRowRecovery.prefix_snoc_cases hpre with hp | rfl
    · exact d.syn_prefix_sync pre hp o ho
    · rw [hdef] at ho
      rw [TcpLayerTopRowRecovery.proj_snoc_sent, TcpLayerTopTimersSendRfc.sndState_synAcked_snoc_sent]
      exact d.syn_prefix_sync _ (List.prefix_refl _) o ho
  · intro _ heq hdf o ho
    obtain ⟨huna_max, _, hret, htimer⟩ := quietFacts heq
    have hps : row'.retrans.probe_since = row.retrans.probe_since := by rw [hret]
    rw [hret] at hdf
    rw [hag, hent, hdef] at ho
    rw [hu, hiss, hwin, hps, htimer]
    exact d.idle_probe_sync C.hfour huna_max hdf o ho
  · -- a quiet emit keeps every field `IdleProbeFar` reads; otherwise data is outstanding
    intro hf heq
    obtain ⟨huna_max, hst, hret, -⟩ := quietFacts heq
    have hmax : row'.send.max = row.send.max := by rw [← heq, hu, huna_max]
    exact d.idle_probe_far.of_same (fun f => hst ▸ f) hu hmax hiss hwin (by rw [hret]) (by rw [hret])
      hf heq

end Emit

#print axioms emit_handoff_sync
#print axioms emit_deferred_origin

end TcpLayerTopRowEmitRecords
