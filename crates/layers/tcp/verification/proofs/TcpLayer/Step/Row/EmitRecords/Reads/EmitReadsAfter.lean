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
import TcpLayer.Lemmas.Emit.Sent.HandoffCleared
import TcpLayer.Lemmas.Row.Reads.KeepAliveSynAcked
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Step.Row.EmitRecords.Reads.EmitReadsAfter.ProbeSync
import TcpLayer.Step.Row.EmitRecords.Reads.EmitReadsAfter.Tail
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Reads.EmitTimerResendCursor
import TcpLayer.Lemmas.Row.EmitRecords.Reads.FinMaskTestBit
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitDeferredOrigin
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitStateOfNoFin
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Row.Reads.Awaited.AwaitedOpenOfCrossing
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynRecvMax.SynRecvMaxLeAfterSent
import TcpLayer.Lemmas.RowsInvPlus.Accept.CrossingSynSentExtraOfFresh
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.ProbeRto
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Ecn.EcnHoldClockAfterEmit
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SynCursorKept
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Tos
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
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
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

theorem emit_reads_after (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads deviceMtu row inc) :
    RowReads deviceMtu row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hcore := C.hcore
  have hpost := C.hpost
  have hcur := C.hcur
  have hft : HasFourTuple row.state := C.hfour
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected hft
  have hiss_una := hwf.iss_le_una
  have huna_next := hwf.una_le_next
  have hnext_max := hwf.next_le_max
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hiss_una
  have hunx : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := huna_next
  have hnxm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hnext_max
  obtain ⟨_, _, hrst_bit, hack_bit⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq hft) C.hwr C.hencs
  have htx := C.htx
  have hmore := C.hmore
  subst htx hmore
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit s'.built.plan.flags
  -- the state moves only on a FIN (`SentPost.state_eq`)
  have hst_nofin : s'.built.plan.flags.val.testBit 0 = false → row'.state = row.state := by
    intro hf
    have e := hpost.state_eq
    rw [hfin_b, hf] at e
    exact e
  have hsynsent_back : row'.state = .SynSent → row.state = .SynSent := by
    intro h'
    change row'.incarnation.state = .SynSent at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hsr_back : row'.state = .SynReceived → row.state = .SynReceived := by
    intro h'
    change row'.incarnation.state = .SynReceived at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have htw_back : row'.state = .TimeWait → row.state = .TimeWait := by
    intro h'
    change row'.incarnation.state = .TimeWait at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hclosing_back : row'.state = .Closing → row.state = .Closing := by
    intro h'
    change row'.incarnation.state = .Closing at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hfour_back : HasFourTuple row'.state → HasFourTuple row.state := hcore.hasFourTuple_iff.mp
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hiss' : row'.send.iss = row.send.iss := hcore.send_iss_eq
  have hag' : row'.agreed = row.agreed := hcore.agreed_eq
  have hmax_le : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hcur.max_val]; omega
  have hplan_sr : row.state = .SynReceived → s'.built.plan.text = 0#u64 ∧
      ((((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        s'.built.plan.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false) := by
    intro hsr
    refine ⟨hflags.synRecv_no_text hsr, fun hs => ?_⟩
    rw [hsyn_b] at hs
    obtain ⟨hseq, _, hf0⟩ := hflags.syn_at_iss hs
    have hnext : row.incarnation.send.next = row.incarnation.send.iss := by
      rcases hflags.syn_only_at_unacked hs with e | e
      · have hsr' : row.incarnation.state = .SynReceived := hsr
        rw [hsr'] at e; cases e
      · exact e
    exact ⟨hseq, hnext, by rw [hfin_b]; exact hf0⟩
  have hleaves : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      row'.incarnation.state ≠ .SynReceived := by
    intro hfb hsr'
    have e := hpost.state_eq
    rw [hfb] at e
    have hsr0 : row.incarnation.state = .SynReceived := hsr_back hsr'
    simp only [↓reduceIte, hsr0] at e
    rw [hsr'] at e; cases e
  -- the log's events are lawful (`HostReads`)
  have hinc_mem : inc ∈ cs (slotRecordId at_ row) := by rw [C.hcs_nm]; simp
  obtain ⟨net0, _, _, htr0⟩ := (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hEvs := htr0.events_ok
  have hsr_rfin : row.state = .SynReceived → row.recv.fin = false := fun h0 =>
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws) hEvs C.hrm0 h0
      (by rw [C.hrm0.phase_eq]; simp [rowPhase, h0])
  have hmax_lt := C.ready.max_lt
  have hno_init : row.state = .SynReceived → seg.isInitialSyn = false := by
    intro hsr
    show (seg.header.flags.syn && !seg.header.flags.ack) = false
    rw [C.hsyn, hack_bit]
    cases hb : s'.built.plan.flags.val.testBit 1
    · rfl
    · have hf := hflags.syn_flags hb
      have hsr' : row.incarnation.state = .SynReceived := hsr
      rw [hsr'] at hf
      simp only at hf
      have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
      have ha : (arrive.ACK : U8).val = 16 := arrive.ACK_val
      rw [hf, UScalar.val_or, hs, ha]; decide
  refine TcpLayerTopTimersRowEmitActive.rowReads_after_emit_of_core (pl := s'.built.plan) (end1 := end1)
    (tx := { t := s'.clock.val
             seg := seg
             bytes := tcpOcts out'.val
             ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
             dontFragment := true
             loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
             isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg })
    (more := rowSendMore row inc.pair)
    (hrr0 := h) (hcore := hcore) (hcur := hcur)
    (hiss_le_max := by omega)
    (hno_init_syn_in_synRecv := hno_init)
    (htx_no_ect_synRecv := ?htx_no_ect_synRecv)
    (hka_off := ?hka_off)
    (htw_pr := ?htw_pr)
    (hece_eq := hpost.ecn_ece_eq)
    (hecn_mark := ?hecn_mark)
    (htw_ho := ?htw_ho)
    (hchal := ?hchal)
    (hsyn_sent := ?hsyn_sent)
    (hprobe_sync := ?hprobe_sync)
    (hcrossing_eq := hcore.send_cold_crossing_eq)
    (hunsent_wnd := ?hunsent_wnd)
    (hawaited_our := ?hawaited_our)
    (hreopen_from_tw_sr := ?hreopen_from_tw_sr)
    (hfin_ack := ?hfin_ack)
    (hawaited_fresh := ?hawaited_fresh)
    (hsynrecv_max := ?hsynrecv_max)
    (hsyn_unseen := ?hsyn_unseen)
    (hfour_back := hfour_back)
    (htw_back := fun hn htw0 => hn (by
      change row'.incarnation.state = .TimeWait
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans htw0
      all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1)))
    (hshift_off := ?hshift_off)
    (hclosing_no_text := ?hclosing_no_text)
    (hrecv_fin_state := ?hrecv_fin_state)
    (hfin_past_iss := ?hfin_past_iss)
    (hfast_una_le := ?hfast_una_le)
    (hcwnd_le := ?hcwnd_le)
    (hcwnd_floor := emit_cwnd_floor C h)
    (hfast_recover_lt_ru := ?hfast_recover_lt_ru)
    (hiss_guard := ?hiss_guard)
    (hsst := ?hsst)
    (hmss_pos := ?hmss_pos)
    (hrst := ?hrst)
    (hsyn_timers := ?hsyn_timers)
    (hseat := ?hseat)
    (hcong := hpost.congestion_eq)
    (hprev_keep := ?hprev_keep)
    (hsr_una := fun hsr => (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).1 (Or.inr hsr))
    (hseated := fun hsr hmi hd => C.ready.syn_seated ⟨hd, Or.inr hsr, hmi⟩)
    (hbounds := ⟨C.ready.iss_next, hnext_max⟩)
    (hsyn_seq := fun hs => (hflags.syn_at_iss (C.hsyn.symm.trans hs)).1)
    (hprior_max := ?hprior_max)
    (hsyn_first := ?hsyn_first)
    (hfin_owed := ?hfin_owed)
    (hsr_ack_clear := ?hsr_ack_clear)
    (hfw1_keep := ?hfw1_keep)
    (hrto := ?hrto)
    (htimer_cursor := emit_timer_resend_cursor C)
    (hsyn_bit := C.hsyn)
    (hplan_sr := hplan_sr)
    (hseq_le := C.ready.plan_facts.seq_le_max)
    (hleaves := hleaves)
    (hfsa := hpost.first_syn_ack_eq)
    (hack_bit := hack_bit)
  case hprior_max =>
    intro prior
    by_contra hnot
    have hmi : row.send.max.val = row.send.iss.val := by
      change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hnot
      change row.incarnation.send.max.val = row.incarnation.send.iss.val
      omega
    rw [(C.hrm0.unsent_syn_no_syns hft hmi).1] at prior
    simp at prior
  case hsyn_first =>
    intro _ hni
    cases hb : s'.built.plan.flags.val.testBit 1
    · exact Or.inr (TcpLayerTopTimersRowEmitResidual.end_eq_seq_of_no_syn C.ready hflags hcur hni hb)
    · exact Or.inl (C.hsyn.trans hb)
  case hfin_owed =>
    intro owed
    have hni := TcpLayerTopRowSynUnacked.owed_synAck_cursor C.hrm0 hft owed
    change seg.header.flags.fin = false
    rw [C.hfin]
    cases hb : s'.built.plan.flags.val.testBit 1
    · exact TcpLayerTopTimersRowEmitResidual.no_fin_of_no_syn_at_cursor C.ready hflags hni hb
    · exact (hflags.syn_at_iss hb).2.2
  case hsr_ack_clear =>
    intro hsr'
    have hsr : row.incarnation.state = .SynReceived := hsr_back hsr'
    have hns : row.incarnation.state ≠ .SynSent := by rw [hsr]; intro c; cases c
    exact (hpost.ack_set ((arrive.ack_mask_iff _).mpr (hflags.ack_unless_synSent hns))).1
  case hsyn_timers =>
    intro st'
    -- the old row was in the same SYN state (`state_step` moves only to FIN-WAIT-1 or LAST-ACK)
    have hst : row.incarnation.state = row'.incarnation.state := by
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm
      all_goals
        change row'.incarnation.state = _ ∨ row'.incarnation.state = _ at st'
        rw [e] at st'; simp at st'
    have st : row.state = .SynSent ∨ row.state = .SynReceived := by
      change row.incarnation.state = _ ∨ row.incarnation.state = _
      rw [hst]; exact st'
    obtain ⟨a0, -, q0⟩ := h.syn_timers_quiet st
    refine ⟨?_, ?_, ?_⟩
    · -- the delayed ACK: cleared by an ACK, else kept
      by_cases hackb : (s'.built.plan.flags &&& arrive.ACK) = 0#u8
      · exact (hpost.ack_clear hackb).2.2.1.trans a0
      · exact (hpost.ack_set hackb).2.2.1
    · -- persist: the emit leaves something outstanding (the SYN, or what was outstanding)
      apply hpost.persist_eq.1
      right
      intro hmu
      obtain ⟨huna_max, _, f0, _, _⟩ := emit_quiet C hmu.symm
      have unaIss : row.incarnation.send.una = row.incarnation.send.iss :=
        (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).1 st
      have hmaxIss : row.incarnation.send.max = row.incarnation.send.iss :=
        huna_max.symm.trans unaIss
      have hnextIss : row.incarnation.send.next = row.incarnation.send.iss := by
        apply UScalar.eq_of_val_eq
        have e1 := congrArg UScalar.val hmaxIss
        omega
      have ntw : row.incarnation.state ≠ .TimeWait := by
        rcases st with e | e <;> (change row.incarnation.state = _ at e; rw [e]; intro h; cases h)
      have hbit := C.ready.unsent_syn hnextIss hmaxIss ntw
      have hs := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
      rw [f0, hbit, TcpLayerTopTimersDeferred.zero_and_u8] at hs
      simp at hs
    · -- probes: none counted in a SYN state
      rcases st' with ss' | sr'
      · have ss : row.incarnation.state = .SynSent := hst.trans ss'
        have onlySyn := hflags.synSent_only ss
        obtain ⟨hseqI, _, _⟩ := hflags.syn_at_iss onlySyn.2.2
        have unaIss : row.incarnation.send.una = row.incarnation.send.iss :=
          (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).1 st
        have notBelow : ¬ (s'.built.plan.seq.val < row.incarnation.send.una.val ∧
            s'.built.plan.text = 0#u64 ∧ (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := by
          intro c
          have := c.1
          rw [hseqI, unaIss] at this
          exact Nat.lt_irrefl _ this
        change row'.incarnation.probes_unanswered = 0#u8
        rw [hpost.probes_unanswered_eq]
        split
        · rw [ite_eq_right (fun c => notBelow ⟨c.1, c.2.1, c.2.2.1⟩)]; exact q0
        · exact q0
      · have four' : HasFourTuple row'.state := by
          rw [sr']; trivial
        have hp := C.hrm'.phase_eq
        simp only [rowPhase, sr'] at hp
        have peer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hp
        have hacked := TcpLayerTopHandshakeSynRecvDuePlus.synRecv_established_false C.hrm' sr'
        unfold established at hacked
        simp only [peer, Bool.true_and] at hacked
        have probes := (C.hrm'.alive_sync four').1
        rw [TcpLayerTopRowReads.keepAlivesUnanswered_of_synAcked_false _ _ hacked] at probes
        apply UScalar.eq_of_val_eq
        have z : (0#u8 : U8).val = 0 := rfl
        rw [z]; omega
  case hrst =>
    show seg.header.flags.rst = false
    rw [hrst_bit]; exact hflags.no_rst
  case htx_no_ect_synRecv =>
    intro hsr
    obtain ⟨tos, htos, heq⟩ := C.hprepare.tos
    have hrfc := TcpLayerSackEcn.tx_tos_ecn_rfc _ _ _ _ row _ _ _ tos htos
    have hmod : tos.val % 4 = 0 := by
      cases hecn : row.incarnation.agreed.ecn with
      | Off => rw [hrfc.1 hecn]; exact TcpLayerTopHandshakeSynRecvArmRstItem.tos_mask_mod4 _
      | On =>
        apply tos_and3_mod4
        apply (hrfc.2 hecn).2.2
        intro ⟨hpos, _⟩
        rw [hflags.synRecv_no_text hsr] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
    show ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)) = false
    rw [heq, hmod]; rfl
  case hka_off =>
    -- a keep-alive goes only when one is owed (`PlanFacts.asks`), never with
    -- keep-alives off (`NotBeforeInv.idle_deadlines_exact`)
    intro hf' hka'
    have hka : row.keep_alive_ms = seq.FAR := by
      have e : row'.settings = row.settings := hcore.settings_eq
      change row'.settings.keep_alive_ms = seq.FAR at hka'
      rw [e] at hka'; exact hka'
    have hold := h.ka_off_probes hft hka
    change row'.incarnation.probes_unanswered = 0#u8
    rw [hpost.probes_unanswered_eq]
    cases hidle : row.incarnation.idle with
    | Off => exact hold
    | On =>
      dsimp only
      split
      · rename_i hshape
        exfalso
        have howed := TcpEffect.keep_alive_owed_of_askDue
          (C.ready.plan_facts.asks (hshape.1.trans_le huna_next) hshape.1 hshape.2.1 hshape.2.2.1).1 hshape.2.2.2
        have hno := (C.hNB.idle_deadlines_exact at_ row C.hslot).2.1 hka
        change row.incarnation.keep_alive_owed = conn.KeepAlive.No at hno
        rw [hno] at howed; cases howed
      · exact hold
  case htw_pr =>
    intro htw'
    have htw0 := htw_back htw'
    have hold := h.tw_probes_zero htw0
    change row'.incarnation.probes_unanswered = 0#u8
    rw [hpost.probes_unanswered_eq]
    cases hidle : row.incarnation.idle with
    | Off => exact hold
    | On =>
      dsimp only
      split
      · rename_i hshape
        exact absurd htw0 (C.ready.plan_facts.asks (hshape.1.trans_le huna_next) hshape.1 hshape.2.1 hshape.2.2.1).2
      · exact hold
  case hecn_mark =>
    -- the old row's marking permission, kept by a segment that is no non-ECN-setup SYN; the
    -- first `<SYN,ACK>` (SYN-RECEIVED at SND.MAX = ISS) opens it: ECN-setup (`write_wire_facts`)
    -- after a log with no SYN of ours and one ECN-setup peer SYN (`peerSyns_unsent_synRecv`)
    intro hf' hss' hready' hon'
    have hon : row.agreed.ecn = .On := by rw [← hag']; exact hon'
    have hon_i : row.incarnation.agreed.ecn = .On := hon
    have hss : row.state ≠ .SynSent := by
      intro e0
      apply hss'
      change row'.incarnation.state = .SynSent
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans e0
      all_goals (have e2 : row.incarnation.state = .SynSent := e0; rw [e2] at e1; cases e1)
    by_cases hsynb : s'.built.plan.flags.val.testBit 1 = true
    · have hsegsyn : seg.header.flags.syn = true := C.hsyn.trans hsynb
      have planned := hflags.syn_flags hsynb
      have synAckFlags : s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
        cases state : row.incarnation.state <;>
          first | exact (hss state).elim | simpa only [state] using planned
      have noUrg : s'.built.plan.flags.val.testBit 5 = false := by
        rw [synAckFlags, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      have noEce : s'.built.plan.flags.val.testBit 6 = false := by
        rw [synAckFlags, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      have noCwr : s'.built.plan.flags.val.testBit 7 = false := by
        rw [synAckFlags, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      have ackBit : s'.built.plan.flags.val.testBit 4 = true := by
        rw [synAckFlags, UScalar.val_or]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      obtain ⟨_, _, _, _, _, emittedEce, emittedCwr, _⟩ :=
        TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
          seg C.ready C.hspan noUrg noEce noCwr C.hwr C.hencs
      have hece : seg.header.flags.ece = true := by
        rw [emittedEce, hsynb, ackBit]; simp [hon_i]
      have hcwr : seg.header.flags.cwr = false := by
        rw [emittedCwr, hsynb, ackBit]; simp
      have hack1 : seg.header.flags.ack = true := hack_bit.trans ackBit
      have hset : seg.isEcnSetup = true := by
        simp [Segment.isEcnSetup, Segment.isEcnSetupSynAck, Segment.isSynAck, hsegsyn, hece,
          hcwr, hack1]
      have hnon : seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, hset]
      by_cases hrdy : TcpLayerTopRowReads.EcnMayMarkReady row
      · exact ecnMayMark_snoc_setup _ _ hnon (h.ecn_may_mark hft hss hrdy hon)
      · have hsr : row.state = .SynReceived := by
          by_contra hn
          exact hrdy (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hn)
        have hle : ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val :=
          fun hh => hrdy (fun _ => hh)
        have hmi : row.send.max.val = row.send.iss.val := by
          show row.incarnation.send.max.val = row.incarnation.send.iss.val
          omega
        have hui : row.send.una = row.send.iss := by
          apply UScalar.eq_of_val_eq
          show row.incarnation.send.una.val = row.incarnation.send.iss.val
          omega
        have hno_syns := (C.hrm0.unsent_syn_no_syns hft hmi).1
        have hsetsyn := C.hrm0.ecn_setup_syn_ack hft hon hui
        have hph : phase inc.agreed inc.proto = .synReceived := by
          rw [C.hrm0.phase_eq]; simp [rowPhase, hsr]
        exact ecnMayMark_first_setup _ _ hset hno_syns
          (peerSyns_unsent_synRecv hEvs hph hno_syns hsetsyn).1 (h.ecn_unrefused hsr hon)
    · have hsynf : s'.built.plan.flags.val.testBit 1 = false := Bool.eq_false_iff.mpr hsynb
      have hsegsyn : seg.header.flags.syn = false := C.hsyn.trans hsynf
      have hnon : seg.isNonEcnSetup = false := by
        simp [Segment.isNonEcnSetup, Segment.isSyn, hsegsyn]
      have hrdy : TcpLayerTopRowReads.EcnMayMarkReady row := by
        intro hsr
        by_contra hle
        change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hle
        have hnext : row.incarnation.send.next.val = row.incarnation.send.iss.val := by omega
        -- no FIN: queued it would go at SND.NXT ≠ ISS, sent it lies past ISS below SND.MAX
        have hfb : s'.built.plan.flags.val.testBit 0 = false := by
          cases hb : s'.built.plan.flags.val.testBit 0
          · rfl
          · exfalso
            obtain ⟨hnone, _⟩ := C.hfinOk hb
            cases hf0 : row.incarnation.send.fin with
            | None => exact absurd hf0 hnone
            | Queued =>
              obtain ⟨_, hne⟩ := hflags.fin_queued_at_next hb hf0
              exact hne (UScalar.eq_of_val_eq hnext)
            | Sent at0 =>
              obtain ⟨h1, h2⟩ := h.fin_past_iss hft at0 hf0
              change row.incarnation.send.iss.val < at0.val at h1
              change at0.val < row.incarnation.send.max.val at h2
              omega
        have hst' : row'.state = .SynReceived := (hst_nofin hfb).trans hsr
        have htext : s'.built.plan.text.val = 0 := by
          rw [hflags.synRecv_no_text hsr]; rfl
        have hsq := C.ready.plan_facts.seq_le_max
        have hev := hcur.end_val
        rw [hsyn_b, hfin_b, hsynf, hfb] at hev
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hev
        have hm := hcur.max_val
        have hr' := hready' hst'
        change row'.incarnation.send.iss.val < row'.incarnation.send.max.val at hr'
        have hi' : row'.incarnation.send.iss = row.incarnation.send.iss := hiss'
        rw [hi', hm] at hr'
        omega
      exact ecnMayMark_snoc_setup _ _ hnon (h.ecn_may_mark hft hss hrdy hon)
  case htw_ho =>
    intro htw
    rcases hpost.first_handoff_cleared_or_kept with e | e
    · exact e
    · exact e.trans (h.tw_no_handoff (htw_back htw))
  case hchal =>
    intro hf'
    obtain ⟨window, count⟩ := h.challenge_sync (hfour_back hf')
    have hch : row'.challenge = row.challenge := hcore.challenge_eq
    have hnow : row'.now = row.now := hcore.now_eq
    rw [hch, hnow]
    exact ⟨window, fun rb k => Nat.le_trans (count rb k)
      (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _)⟩
  case hsyn_sent =>
    -- a SYN-SENT row sends its SYN alone, at ISS (`PlanFlagFacts.synSent_only`, `syn_flags`)
    intro hss'
    have hss := hsynsent_back hss'
    have hss0 : row.incarnation.state = .SynSent := hss
    obtain ⟨htext0, _, hsb⟩ := hflags.synSent_only hss0
    have hfl : s'.built.plan.flags = arrive.SYN := by
      have e := hflags.syn_flags hsb
      rw [hss0] at e; exact e
    obtain ⟨hseq_iss, _, hf0⟩ := hflags.syn_at_iss hsb
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b]; exact hsb
    have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      rw [hfin_b]; exact hf0
    have hz : (0#u64 : U64).val = 0 := rfl
    have hev := hcur.end_val
    rw [hsm, hfm, htext0] at hev
    simp only [↓reduceIte, Bool.false_eq_true] at hev
    rw [hz] at hev
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq_iss
    have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore.send_iss_eq
    have hseglen : seg.segLen = 1 := by
      unfold Segment.segLen
      rw [C.hdlen, C.hsyn, C.hfin, hsb, ← hfin_b, hfm, htext0, hz]
      rfl
    have hlen : seg.segLen ≤ row'.send.max.val - row'.send.iss.val := by
      rw [hseglen]
      show 1 ≤ row'.incarnation.send.max.val - row'.incarnation.send.iss.val
      omega
    have hinit : seg.isInitialSyn = true := by
      show (seg.header.flags.syn && !seg.header.flags.ack) = true
      rw [C.hsyn, hack_bit, hsb, hfl]; rewrite [arrive.SYN_eq]; decide
    have hseqI : seg.header.seq = UInt32.ofNat row.send.iss.val := by
      rw [C.hseq, hseq_iss]
    -- the log's SYNs: none before the first, and every one an initial SYN (no segment taken)
    have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss C.hrm0
    have noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto :=
      TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none hEvs noPeer
    refine TcpLayerTopRowsInvPlusSynEmit.synSentFresh_after_sent_syn _ _ _ _ h.syn_sent hcore C.hsent
      (by rw [hfl]; rewrite [arrive.SYN_eq]; decide) (by rw [hfl]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide) htext0
      (by rw [hseq_iss, (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).1 (.inl hss)])
      (by rw [hrst_bit]; exact hflags.no_rst)
      (List.eq_nil_of_length_eq_zero (by rw [C.hdlen, htext0]; rfl))
      (by omega) ?ourSyn
      (fun e => by
        show row'.incarnation.congestion.recover = row'.incarnation.send.iss
        rw [hcore.send_iss_eq, hpost.recover_eq]
        exact e)
      (fun old hlt' => ?handoff) ?rewound hss'
    case ourSyn =>
      intro old
      cases hos : ourSyns inc.proto with
      | nil =>
        have noSyn : ∀ u ∈ txs inc.proto, u.seg.isSyn = false := by
          intro u hu
          have h1 := List.filter_eq_nil_iff.mp hos u.seg (List.mem_map.mpr ⟨u, hu, rfl⟩)
          simpa using h1
        exact TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_firstSyn noSyn hinit
          (by show seg.header.seq = _; rw [hseqI, hiss']) hlen
      | cons s0 rest =>
        have hall := TcpLayerTopHandshakeSynSentCrossingArrive.ourSyns_initial_of_noProc _ _ _ _
          hEvs noProc
        have first : ∃ o, (txs inc.proto).find? (·.seg.isInitialSyn) = some o := by
          cases hf : (txs inc.proto).find? (·.seg.isInitialSyn) with
          | some o => exact ⟨o, rfl⟩
          | none =>
            exfalso
            have hmem : s0 ∈ ourSyns inc.proto := by rw [hos]; exact List.mem_cons_self ..
            have hi0 := hall s0 hmem
            unfold ourSyns at hmem
            obtain ⟨hmap, _⟩ := List.mem_filter.mp hmem
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
            have := List.find?_eq_none.mp hf u hu
            exact this hi0
        exact TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_resent old first hiss' hmax_le
          (fun _ _ => hlen)
    case handoff =>
      by_cases hlt : row.send.iss.val < row.send.max.val
      · rcases hpost.first_handoff_cleared_or_kept with e | e
        · exact e
        · exact e.trans (old hlt)
      · have hidle : row.incarnation.send.una = row.incarnation.send.max :=
          UScalar.eq_of_val_eq (by change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt; omega)
        exact sent_handoff_cleared _ _ _ _ s'.clock row row' s'.built C.hsent hidle
          (Or.inr (by rw [hfl]; rewrite [arrive.SYN_eq, arrive.FIN_eq]; decide))
          (by
            have := congrArg UScalar.val hidle
            change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt
            omega)
    case rewound =>
      -- the SYN just sent puts SND.NXT at ISS + 1
      intro _ _ hnext
      exfalso
      have hne : ¬ (end1 = s'.built.plan.seq) := by
        intro q; have := congrArg UScalar.val q; omega
      have hn := hcur.next_sent.past hne
      have hnv := congrArg UScalar.val hnext
      change row'.incarnation.send.next.val = row'.incarnation.send.iss.val at hnv
      omega
  case hprobe_sync =>
    exact emit_reads_after_probe_sync C h
  case hunsent_wnd =>
    -- a SYN-RECEIVED row whose SYN,ACK has not gone sends it (`unsent_syn`), which
    -- moves SND.MAX past ISS
    intro hsr' hmi'
    exfalso
    have hsr := hsr_back hsr'
    have hm1 : row'.incarnation.send.max.val = row'.incarnation.send.iss.val := congrArg UScalar.val hmi'
    have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore.send_iss_eq
    have hml : row.incarnation.send.max.val ≤ row'.incarnation.send.max.val := hmax_le
    have hmi0 : row.incarnation.send.max = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hni0 : row.incarnation.send.next = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hntw : row.incarnation.state ≠ .TimeWait := by
      have hsr2 : row.incarnation.state = .SynReceived := hsr
      rw [hsr2]; intro e; cases e
    have hsb := C.ready.unsent_syn hni0 hmi0 hntw
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b]; exact hsb
    obtain ⟨htext, hshape⟩ := hplan_sr hsr
    obtain ⟨hseq, _, hf0⟩ := hshape hsm
    have hev := hcur.end_val
    rw [hsm, hf0, htext] at hev
    simp only [↓reduceIte] at hev
    have hz : (0#u64 : U64).val = 0 := rfl
    rw [hz] at hev
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq
    omega
  case hawaited_our =>
    intro hsr' _ _ hold
    have hsr := hsr_back hsr'
    refine TcpLayerTopRowReadsAwaited.ourSynIss_snoc_synAck hold hiss' hmax_le (hno_init hsr) ?_
    intro hs _
    have hseglen : seg.segLen = s'.built.plan.text.val +
        (if ((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if ((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) := by
      unfold Segment.segLen
      rw [C.hdlen, C.hsyn, C.hfin, hsyn_b, hfin_b]
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b, ← C.hsyn]; exact hs
    have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      cases hf : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
      · rfl
      · exact absurd hsr' (hleaves hf)
    obtain ⟨htext, hshape⟩ := hplan_sr hsr
    obtain ⟨hseq, _, _⟩ := hshape hsm
    have hev := hcur.end_val
    rw [hsm, hfm, htext] at hev
    rw [hseglen, hsm, hfm, htext]
    simp only [↓reduceIte] at hev ⊢
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq
    show (0#u64 : U64).val + 1 + 0 ≤ row'.incarnation.send.max.val - row'.incarnation.send.iss.val
    rw [hcore.send_iss_eq]
    have hz : (0#u64 : U64).val = 0 := rfl
    rw [hz] at hev ⊢
    omega
  case hreopen_from_tw_sr =>
    intro hsr'
    have hsr0 := hsr_back hsr'
    have hre := hpost.reopen_eq
    cases hb : s'.built.plan.flags.val.testBit 0
    · rw [hfin_b, hb] at hre
      simp only [Bool.false_eq_true, ↓reduceIte] at hre
      rw [hre]
    · exfalso
      have e := hpost.state_eq
      rw [hfin_b, hb] at e
      have hsr0' : row.incarnation.state = .SynReceived := hsr0
      simp only [↓reduceIte, hsr0'] at e
      have : row'.incarnation.state = .SynReceived := hsr'
      rw [this] at e; cases e
  case hfin_ack =>
    intro hf' hntw' hrfin hrun
    by_cases hackf : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact absurd (hpost.ack_set hackf).2.2.1 hrun
    · have hz : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp hackf
      obtain ⟨howed, _, htimer, _, _⟩ := hpost.ack_clear hz
      have hfin_eq : row'.recv.fin = row.recv.fin := hcore.recv_fin_eq
      have : row.ack_owed = true :=
        h.fin_ack_owed (hfour_back hf') (fun e => hntw' (by
          rcases hcore.state_step with e' | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
          · exact e'.trans e
          all_goals (have e2 : row.incarnation.state = .TimeWait := e; rw [e2] at e1; cases e1)))
          (hfin_eq ▸ hrfin) (htimer ▸ hrun)
      show row'.incarnation.ack_owed = true
      rw [howed]; exact this
  case hawaited_fresh =>
    -- a SYN-RECEIVED row sends no text: the send keeps the timestamp byte count and its clock
    -- (`sent_noText`), adds no data octet and no timestamp state, and an ACK it carries
    -- acknowledges RCV.NXT
    intro hsr' hpo' haw' hst' hoff'
    have hsr := hsr_back hsr'
    rw [TcpLayerTopRowsInvPlusSynEmit.appendOwn_sent_proto] at hpo' ⊢
    have hpo : passiveOpen inc.proto = false := by
      unfold passiveOpen at hpo' ⊢
      rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent] at hpo'
      exact hpo'
    have haw : row.incarnation.send_cold.crossing = .Awaited := by
      rw [← hcore.send_cold_crossing_eq]; exact haw'
    have hst : row.agreed.stamps = .Off := by
      change row'.incarnation.agreed.stamps = _ at hst'
      rw [hcore.agreed_eq] at hst'; exact hst'
    have hoff : TcpLayerUser.connSynTimestampOffer row = true := by
      have e1 : row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer :=
        hcore.send_cold_active_ts_offer_eq
      have e2 : row'.settings = row.settings := hcore.settings_eq
      unfold TcpLayerUser.connSynTimestampOffer at hoff' ⊢
      rw [e1] at hoff'
      rw [show row'.offer_timestamps = row.offer_timestamps from congrArg conn.Settings.offer_timestamps e2]
        at hoff'
      exact hoff'
    obtain ⟨hlas, hnext, hbytes, hts, hat, htsS, hours⟩ := h.awaited_fresh hsr hpo haw hst hoff
    have hpl0 := (h.syn_recv_fresh hsr).prev_loss_zero
    have ht0 := hflags.synRecv_no_text hsr
    have kept := TcpLayerTopTimersBurstSent.sent_noText s'.clock s'.built ht0 hpl0 C.hsent
    have hrn : row'.incarnation.recv.next = row.incarnation.recv.next := hcore.recv_next_eq
    have hirs : row'.incarnation.recv.irs = row.incarnation.recv.irs := hcore.recv_irs_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show row'.incarnation.last_ack_sent = row'.incarnation.recv.next
      by_cases hackf : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
      · rw [(hpost.ack_set hackf).2.1, hrn]
      · have hz := Classical.not_not.mp hackf
        rw [(hpost.ack_clear hz).2.1, hrn]; exact hlas
    · show row'.incarnation.recv.next.val = row'.incarnation.recv.irs.val + 1
      rw [hrn, hirs]; exact hnext
    · exact TcpLayerTopRowsInvPlusSynEmit.bytesSent_snoc_sent_zero
        (List.eq_nil_of_length_eq_zero (by rw [C.hdlen, ht0]; rfl)) hbytes
    · show row'.incarnation.send_cold.ts_bytes.val = 0
      rw [kept.ts_bytes]; exact hts
    · show row'.incarnation.send_cold.ts_bytes_at.val ≤ row'.now.val
      rw [kept.ts_bytes_at, show row'.now = row.now from hcore.now_eq]; exact hat
    · show tsState inc.agreed _ = none
      rw [TcpLayerTopTimersSendRfc.tsState_snoc_sent, htsS]; rfl
    · rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append, hours]; simp
  case hsynrecv_max =>
    intro hsr'
    have hsr := hsr_back hsr'
    exact TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent h.synrecv_max hcur hcore
      (hplan_sr hsr).1 (fun hs => ((hplan_sr hsr).2 hs).1) C.ready.plan_facts.seq_le_max hleaves hsr'
  case hsyn_unseen =>
    exact emit_reads_after_syn_unseen C h
  case hshift_off =>
    intro hf' hns' hoff'
    have hag := hag'
    have hns : row.state ≠ .SynSent := fun e => hns' (by
      rcases hcore.state_step with e' | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e'.trans e
      all_goals (have e2 : row.incarnation.state = .SynSent := e; rw [e2] at e1; cases e1))
    show row'.incarnation.agreed.send_shift.val = 0
    rw [show row'.incarnation.agreed = row.incarnation.agreed from hag]
    exact h.shift_off (hfour_back hf') hns (by
      have : row'.incarnation.agreed.scaling = .Off := hoff'
      rw [show row'.incarnation.agreed = row.incarnation.agreed from hag] at this; exact this)
  case hclosing_no_text =>
    intro hcl hu
    have hlen : row'.send_buffer.len = row.send_buffer.len := by rw [hcore.send_buffer_eq]
    rw [hlen]
    exact h.closing_no_text (hclosing_back hcl) (by rw [← huna', ← hiss']; exact hu)
  case hrecv_fin_state =>
    have hfin_eq : row'.recv.fin = row.recv.fin := hcore.recv_fin_eq
    refine ⟨fun hcw' => ?_, fun hfw' => ?_⟩
    · have hcw : row.state = .CloseWait := by
        change row'.incarnation.state = .CloseWait at hcw'
        rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact e.symm.trans hcw'
        all_goals (rw [e] at hcw'; cases hcw')
      rw [hfin_eq]; exact h.recv_fin_state.1 hcw
    · rw [hfin_eq]
      change row'.incarnation.state = .FinWait1 at hfw'
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e⟩
      · exact h.recv_fin_state.2 (e.symm.trans hfw')
      · exact hsr_rfin e1
      · exact C.hRowsP.1.est_recv_fin at_ row C.hslot e1
      · rw [e] at hfw'; cases hfw'
  case hfin_past_iss =>
    exact emit_reads_after_fin_past_iss C h
  case hfast_una_le =>
    intro hf' hfast
    rw [show row'.congestion.recovery = row.congestion.recovery from hpost.recovery_eq] at hfast
    rw [show row'.congestion.recover = row.congestion.recover from hpost.recover_eq, huna']
    exact h.fast_una_le (hfour_back hf') hfast
  case hcwnd_le =>
    intro hf'
    obtain ⟨window, threshold⟩ := h.cwnd_le_largest (hfour_back hf')
    refine ⟨hpost.cwnd_le.trans window, ?_⟩
    rw [show row'.congestion.ssthresh = row.congestion.ssthresh from hpost.ssthresh_eq]
    exact threshold
  case hfast_recover_lt_ru =>
    intro hf' hon hfast
    rw [show row'.congestion.recovery = row.congestion.recovery from hpost.recovery_eq] at hfast
    rw [show row'.congestion.recover = row.congestion.recover from hpost.recover_eq]
    exact Nat.lt_of_lt_of_le
      (h.fast_recover_lt_ru (hfour_back hf') (by rw [← hag']; exact hon) hfast) hpost.ecn_reduced_le
  case hiss_guard =>
    exact emit_reads_after_iss_guard C h
  case hsst =>
    intro hss hr hu
    rw [show row'.congestion.recovery = row.congestion.recovery from hpost.recovery_eq] at hr
    rw [show row'.congestion.mss = row.congestion.mss from hpost.mss_eq]
    exact hpost.cwnd_le.trans
      (h.syn_sent_timeout (hsynsent_back hss) hr (by rw [← huna', ← hiss']; exact hu))
  case hmss_pos =>
    intro hf'
    rw [show row'.congestion.mss = row.congestion.mss from hpost.mss_eq]
    exact h.mss_pos (hfour_back hf')
  case hseat =>
    intro st' hm' due'
    exfalso
    apply C.ready.syn_seated
    have hiss_max : row.send.iss.val ≤ row.send.max.val := by
      show row.incarnation.send.iss.val ≤ row.incarnation.send.max.val; omega
    refine ⟨?_, ?_, ?_⟩
    · have : row'.incarnation.isn = row.incarnation.isn := hcore.isn_eq
      rw [← this]; exact due'
    · rcases st' with e | e
      · exact Or.inl (hsynsent_back e)
      · exact Or.inr (hsr_back e)
    · apply UScalar.eq_of_val_eq
      have h1 : row'.send.max.val = row'.send.iss.val := congrArg UScalar.val hm'
      have h2 : row'.send.iss = row.send.iss := hiss'
      rw [h2] at h1
      show row.incarnation.send.max.val = row.incarnation.send.iss.val
      have := hmax_le
      change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val at this
      change row'.incarnation.send.max.val = row.incarnation.send.iss.val at h1
      omega
  case hprev_keep =>
    -- a SYN-RECEIVED row sends no text; with no previous loss end (`SynRecvFresh`) the send
    -- keeps it (`sent_noText`)
    intro hsr'
    have hsr := hsr_back hsr'
    have hpl0 := (h.syn_recv_fresh hsr).prev_loss_zero
    have kept := TcpLayerTopTimersBurstSent.sent_noText s'.clock s'.built
      (hflags.synRecv_no_text hsr) hpl0 C.hsent
    exact kept.prev_loss_end
  case hfw1_keep =>
    exact emit_reads_after_fw1_keep C h hack_bit
  case hrto =>
    exact emit_reads_after_rto C h

end Emit
end TcpLayerTopRowEmitRecords
