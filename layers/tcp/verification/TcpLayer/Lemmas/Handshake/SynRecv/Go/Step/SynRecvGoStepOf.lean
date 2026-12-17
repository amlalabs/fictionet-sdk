import TcpLayer.Lemmas.Data.General.Rx.PacedChallenge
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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Host
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Open.SynRecvGoEcnSync
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Open.SynRecvGoOpenFields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.GoNoPendingSynRecv
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Timers
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SndShift
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ProcAdvRestAwaits
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase TcpLayerTopDataHostBurst
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynRecvDispatchProc TcpLayerTopDataGeneralGo
open TcpLayerTopHandshakeSynRecvProcGo
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reaction_reactEntry)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest tailEs burstEs_append
  reactions_at toHostLog_advRest validTraceUntimed_snoc_process_open_compatible procOut_of_adv
  CrossingAckCompatible)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataProcBurst (optEntry optCwnd)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The producer of `SynRecvGoStep` -/

/-- The CE mark the decision honors: the segment's, in the window, with ECN on
(`recvOk_go_sr`'s guard). -/
def ceHonOf {B E : Type} (ce : Bool) (c : conn.Conn B E) (s : Segment) : Bool :=
  ce && rxInWin c s && (match c.agreed.ecn with | .On => true | .Off => false)

/-- **`SynRecvGoStep`** from its named inputs (see the module comment). -/
theorem synRecvGoStep_of (withSyn : (SynRecvGoStepSyn cookieKey deviceMtu)) :
    (SynRecvGoStep cookieKey deviceMtu) := by
  unfold SynRecvGoStep
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr
    wr hrw hnot env hnc hopen hce' hceOn hgen hverd hflags hact hstep hreply hseg
  have hRows := hRowsPlus.rows
  cases hsyn : seg.header.flags.syn with
  | true =>
    exact withSyn F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq
      hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hgen hverd hflags hact hstep hreply hsyn
  | false =>
    -- The ACK as the run lifts it, and the run's TSval.
    obtain ⟨ack, _, _, _, _, _, _, hlift, hadvA, hle, hlowA, _⟩ := id hstep
    obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := eff } : conn.Conn Bf Rn)
    -- a cut comes in a window not yet reduced (RFC 3168 section 6.1.2): SND.UNA = ISS in
    -- SYN-RECEIVED (`TcpLayerTopReducedWindowCut.cut_not_reduced_of_una_iss`)
    have hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut
        ({ row with now := eff } : conn.Conn Bf Rn) sg →
        reducedThisWindow inc.agreed (entries inc.log) = false :=
      TcpLayerTopReducedWindowCut.cut_not_reduced_of_una_iss hm (by rw [hsr]; trivial) rfl rfl rfl
        env.una_iss
    -- The receive's own reactions as the run makes them: its RTT sample, the first congestion
    -- record (the processed row's congestion state) and `cwndReduced` exactly on a cut.
    set optRtt : Option Nat := TcpLayerTopDataGeneralGoRttInputs.rttOf
      ({ row with now := eff } : conn.Conn Bf Rn) sg.stamps ack tv
    set optCong : Option CongestionVars :=
      some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
    set emitCwndRed : Bool := decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut
      ({ row with now := eff } : conn.Conn Bf Rn) sg)
    -- The decision's queue: the positions the processed row holds and the FIN it keeps.
    set q : List UInt32 := TcpLayerTopDataRunsMem.boardSeqs
      (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList
    -- The decision's RTT sample is the run's.
    set samp := TcpLayerTopDataGeneralGoRttInputs.sampOf ({ row with now := eff } : conn.Conn Bf Rn)
      sg.stamps ack tv
    -- The decision's urgent report is the run's.
    set optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport
      ({ row with now := eff } : conn.Conn Bf Rn) c' sg
    -- No reaction after the receive's own (`no_further_reactions`).
    have hrstep : ∀ tr, TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu config.receive_bytes key
        (netSwap (netOf net)) inc.agreed inc.start.isReopened tr [] :=
      fun tr => TcpLayerTopDataGeneralGoReact.reactionStep_nil config.receive_bytes key
        (netSwap (netOf net)) inc.agreed inc.start.isReopened tr
    -- The ACK deadlines of the old log (`old_ack_deadlines`).
    have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines (now := now) hRel hR hRows
      hslot (by rw [hsr]; intro h0; cases h0) hcs_nm hm
    have hft : HasFourTuple row.state := by rw [hsr]; trivial
    have hnss : row.state ≠ .SynSent := by rw [hsr]; intro h0; cases h0
    -- An ACK that first settles crossed SYNs agrees with the offers in the log
    -- (RFC 7323 sections 2.2 and 3.2): `crossing_settlement_options`.
    have hcompat : ∀ y : Rx, CrossingAckCompatible inc.agreed inc.proto y := by
      intro y hcross hunset _
      exact TcpLayerTopDataGeneralGoAdvReact.crossing_settlement_options hRows hslot hft hnss
        hm (hm.crossing_offers hft)
        ((hRowsPlus.reads hslot (inc := inc) (by rw [hcs_nm]; simp)).shift_off hft hnss)
        hcross hunset
    have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]
      exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    have hm1 := TcpLayerTopTimersTickRfc.rmi_now_bump hm hn
    have hmem : inc ∈ cs (slotRecordId at_ row) := by
      rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
    -- The host-step clauses of the processed row (`synRecv_go_host`): the row after its
    -- clock step is well formed, has taken no FIN of the peer and keeps none ahead of
    -- RCV.NXT, and the segment passed the first check.
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    obtain ⟨_, _, _, htrL⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hrfin : ({ row with now := eff } : conn.Conn Bf Rn).recv.fin = false :=
      TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws)
        htrL.events_ok hm1 hsr env.phase
    have hnoKept : ¬ TcpLayerArrive.KeptFin ({ row with now := eff } : conn.Conn Bf Rn) :=
      TcpLayerTopRowReads.noKeptFin_of_far
        (((hRowsPlus.reads hslot (inc := inc) (by rw [hcs_nm]; simp)).syn_recv_fresh hsr).early_far)
    have hgv : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict ({ row with now := eff } : conn.Conn Bf Rn)
        seg := by
      cases hv : rxVerd ({ row with now := eff } : conn.Conn Bf Rn) seg with
      | accept => exact Or.inl hv
      | outsideWindow =>
        exact Or.inr ⟨hv, TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk
          config.receive_bytes key (Or.inr env.phase) env.time_wait eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival false [] none (hact false [] none) hv hflags.1 hsyn
          hflags.2⟩
      | rejectSendAck => exact absurd hv hverd.1
      | dropMissingTs => exact absurd hv hverd.2
    obtain ⟨hostF, hnc', hnl', hrepNone, hrepSome, hrem⟩ :=
      TcpLayerTopHandshakeSynRecvGoHost.synRecv_go_host
        (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot
        hrfin hnoKept hseg hflags.1 hsyn hflags.2 hgv F.text_fit hlift hadvA hle hlowA hgen
    -- The processed row's reports: the row's with the urgent report set when the run queued
    -- one, the row's otherwise (`synRecv_go_host`).
    have hnone : optUrg = none →
        c'.reports.pending = row.reports.pending ∧ rowPendingReports c' = rowPendingReports row := by
      intro h0
      have h' : c'.reports = row.reports := hrepNone h0
      refine ⟨by rw [h'], ?_⟩
      unfold rowPendingReports
      rw [h']
    have hsome : ∀ n, optUrg = some n → UrgentSet row.reports c'.reports n := fun n h0 => hrepSome n h0
    -- The ACK acknowledges our SYN (RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED
    -- STATE: "If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state"), so the log
    -- with the arrival is established (`advancing_post_una`).
    have hest1 : established inc.agreed (inc.proto ++ [.received (openRx
        ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .process
        (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)]) =
        true := by
      have hacked := (TcpLayerTopDataGeneralGoRttInputs.advancing_post_una
        (c := ({ row with now := eff } : conn.Conn Bf Rn))
        (x := openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)
        hm1 hft env.send_cycle env.send_iss_una (env.send_una_nxt.trans env.send_nxt_max)
        env.send_max_lim env.send_span hseg.ack rfl hflags.2 hlift hadvA hle).2.2 env.una_iss
      unfold established
      rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto
          (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
            (arrOf srcA dstA segIn seg).arrival .process
            (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)
          hsyn).1,
        TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase, hacked]
      rfl
    -- The decision's queue meets `ReceiveQueueOk`, with or without <FIN> (`synRecv_go_queue`).
    have hrq : ReceiveQueueOk inc.agreed inc.proto (openRx
        ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .process
        (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp) :=
      TcpLayerTopHandshakeSynRecvGoHost.synRecv_go_queue
        (c := ({ row with now := eff } : conn.Conn Bf Rn)) (c' := c')
        (x := openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)
        hsr timedSlot hm1 env.phase hrfin hnoKept hseg hflags.1 hsyn hflags.2 hgv F.text_fit
        hlift hadvA hle hlowA hgen rfl rfl rfl rfl rfl rfl hest1
    -- The urgent report against the log (`go_urgent_report_log`): the run's report, for any
    -- segment past the ACK check, with or without <FIN>.
    obtain ⟨hurg_ok, hurg_new⟩ := TcpLayerTopDataGeneralGo.go_urgent_report_log
      (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .process
        (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)
      hm1.butKarn hft hnss (by rw [env.phase]; intro h0; cases h0) hrfin hseg
      (phase_synchronized_of_established hest1) rfl hrem
    obtain ⟨-, -, hfits, hretx, hdispatch, hnetI⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRx.synRecv_rx_facts (h := h) (proto := proto) (dg := dg)
        F hR hRows hft hm hloc_eq hret hbelow_eq hnet_pair .process
        (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp
    -- The sample is the echoed timestamp's, at an ACK past SND.UNA (RFC 7323 section 4.1):
    -- `synRecv_rtt_inputs`.
    have hrtt := TcpLayerTopDataGeneralGoRttInputs.synRecv_rtt_inputs (config := config) (key := key)
      (arv := (arrOf srcA dstA segIn seg).arrival) hRows hslot hm1 env hseg hflags.1 hsyn hflags.2
      hnetI hfits.1 hfits.2.1 hlift hle htv
    have hsamp : ∀ sample, samp = some sample →
        tsOkNow inc.agreed inc.proto = true ∧
        acksNew inc.agreed inc.proto
          (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
            (arrOf srcA dstA segIn seg).arrival .process
            (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp) = true ∧
        ∃ v ∈ seg.tsValues, rxTsVal ({ row with now := eff } : conn.Conn Bf Rn) seg = some v.1 ∧
          sample = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue (netSwap (netOf net))
            seg.header.dstPort seg.header.srcPort eff.val - v.2 :=
      fun sample h0 => hrtt.1 segIn.bytes
        (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q sample h0
    -- The octets are the segment over the pair's IP layer.
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes (.accept seg) := by
      obtain ⟨net', hn', hr'⟩ := F.accepted
      rw [← TcpLayerTopHandshakeSynRecvArmOtherRx.pair_of_front F hft hm, hnetI] at hn'
      obtain rfl := Option.some.inj hn'
      exact hr'
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        (seg.header.flags.syn && (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, hsyn]; rfl
    -- The decision meets `RecvOk`.
    have hrecvx := recvOk_go_sr config.receive_bytes key (netSwap (netOf net)) env eff.val
      segIn.bytes (arrOf srcA dstA segIn seg).arrival hrecvR rfl hdisc hflags.1 hsyn
      hflags.2 segIn.facts.ce (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg)
      rfl rfl (fun h0 => (hm.ecn_sync hft).2.2.1 h0
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase)) q samp (hact _ _ _) hrq hsamp
    -- The log step on the SYN-RECEIVED log.
    have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      intro hl
      have h0 := (hm.state_sync hft).2.2.1
      simp only [hsr] at h0
      rw [h0] at hl
      cases hl
    have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (cookieKey := cookieKey) (deviceMtu := deviceMtu) hR hm.in_names hmem
      (x := openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .process
        (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)
      ⟨hfits.1, hfits.2.1⟩
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ eff.val := by
      intro ev hev te hte
      have h1 := hRel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hRel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [← F.clock_eq]; omega
    -- The old row's log, reads and receive premises.
    obtain ⟨net', hnet', -, htrR⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnetI] at hnet'
    obtain rfl := Option.some.inj hnet'
    have hlastR : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs_nm]; simp
    have readsR := hRowsPlus.reads hslot hlastR
    have freshR := readsR.syn_recv_fresh hsr
    have hui : row.send.una = row.send.iss := env.una_iss
    have hiss_max : row.send.iss.val < row.send.max.val := by
      have := congrArg UScalar.val hui
      omega
    have hnest : established inc.agreed inc.proto = false := by
      have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
      unfold established
      rw [hsa, hui]
      simp
    -- The ACK stage and the receive tail (`synRecv_go_cong_native`).
    obtain ⟨c2a, hgoA, -, -, -, -, -, -⟩ :=
      TcpLayerTopHandshakeSynRecvGoHost.synRecv_ack_go
        (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot sack sack_len hlift
        hadvA hle hlowA
    have hwfR := hRows.slot_wf at_ row hslot
    have hroomR := (hwfR.connected hft).window_storage
    have hlo : 4294967296 ≤ row.recv.next.val := by
      have hc := env.recv_cycle
      have hi := env.recv_irs_nxt
      have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
      change seq.CYCLE.val ≤ row.recv.irs.val at hc
      change row.recv.irs.val ≤ row.recv.next.val at hi
      omega
    -- The receive's own reactions meet their RFC justifications (`synRecv_adv_reaction`):
    -- the ACK stage leaves at most the old window and the same SMSS
    -- (`synRecv_go_cong_native`, with or without <FIN>), the old log is not established,
    -- and a cut comes in a window not yet reduced (`hcut`).
    have hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) (netSwap (netOf net))
        inc.agreed (entries inc.log)
        (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)
        segIn.ip optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt) := by
      have nat := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native
        (c := ({ row with now := eff } : conn.Conn Bf Rn)) (c' := c') hsr timedSlot hlo
        env.recv_win hwfR.early_runs hroomR
        (TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm1.early_above_next hft))
        hseg hflags.1 hsyn hflags.2 hgv hrfin hnoKept F.text_fit hgoA hgen freshR.not_fast
        freshR.prev_loss_zero env.una_iss (readsR.synrecv_max hsr)
      -- The run's RTT sample: its witness (`synRecv_rtt_inputs`) and the obligation the ACK
      -- opens for a once-sent segment (`honce_open`).
      have hsynX : (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp).seg.header.flags.syn = false := hsyn
      have hsynx : (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp).seg.isSyn = false := by
        simpa [Segment.isSyn] using hsynX
      have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)]) =
          tsOkNow inc.agreed inc.proto := by
        unfold tsOkNow handshakeSeen
        rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsynx),
          TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsynx)
            (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynX),
          TcpLayerTopDataRfcRx.ourSyns_snoc_received]
      have hports' := hports
      unfold ConnectionPortsOk at hports'
      dsimp only at hports'
      have hss := hm1.snd_sync hft hiss_max
      have hpost := (TcpLayerTopDataGeneralGoRttInputs.advancing_post_una
        (c := ({ row with now := eff } : conn.Conn Bf Rn))
        (x := (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp))
        hm1 hft env.send_cycle env.send_iss_una (env.send_una_nxt.trans env.send_nxt_max)
        env.send_max_lim env.send_span hseg.ack rfl hflags.2 hlift hadvA hle).1
      have hoffset := TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair (c := row) hRows hslot hft
        (hm.pair_eq hft) hnetI hfits.1 hfits.2.1
      have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open
        (x := (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp))
        (m := segIn.ip) hm1
        (TcpLayerTopDataArriveQuietInputs.rowRecovery_of_now_bump (hRowsPlus.recovery hslot hlastR))
        hft htrR env.ts_now tsAfter hss.2.1 hss.2.2.1 (env.send_una_nxt.trans env.send_nxt_max)
        (by have := env.send_span; omega) hadvA hle hpost
        (TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem)
        hseg rfl
        hoffset
        (fun y hy => hports' y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
          (by
            rw [List.filterMap_append]
            exact List.mem_append_right _
              (List.mem_filterMap.mpr ⟨.received (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes
          (arrOf srcA dstA segIn seg).arrival .process
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp),
                List.mem_singleton_self _, rfl⟩)))
        htv
      exact TcpLayerTopHandshakeSynRecvGoReact.synRecv_adv_reaction config.receive_bytes key
        (netSwap (netOf net)) htrR hm1
        (TcpLayerTopChallengeWire.rowReads_of_now_bump readsR hn)
        (TcpLayerTopDataArriveQuietInputs.rowPathCong_of_now_bump (hRowsPlus.path hslot hlastR))
        (TcpLayerTopDataGeneralGoReactInputs.routes_of_rel (cookieKey := cookieKey) (deviceMtu := deviceMtu) hRel hR hcs_nm hm)
        hsr env.phase env.fin hnetI hiss_max nat hnest hest1 hseg rfl hsyn rfl hret
        (fun r hr => hrtt.2 segIn.bytes
          (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q r hr)
        honce hcut
    have hreads := go_reads_synRecv (cookieKey := cookieKey) (deviceMtu := deviceMtu) config.receive_bytes key (netSwap (netOf net))
      (bufLaw laws) (runsLaw laws) (nm := slotRecordId at_ row) (init := init) (rs := [])
      (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
      hR hRows.handOffs_complete hcs_nm env hm1 (hcompat _) hla hnetI hrecvx rfl hsyn
      (TcpLayerPacedLog.challenge_process env.invalid_ack_sync
        (by show eff.val < seq.FAR.val; rw [F.eff_eq]; exact hRel.clock_inv.call_max_lt_far now) rfl
        config.receive_bytes key)
      hurg_ok hurg_new hports htimeH
      (hfits.2.2.trans (TcpLayerTopRecoverable.network_localAddress hnetI).symm) hretx hfits
      hdispatch hreact (fun _ he => nomatch he) (hrstep _)
    -- The processed row's `ProcRowOk` (`synRecv_go_procRowOk`): the old row's clauses read
    -- off the invariants at the row after its clock step, its open fields
    -- (`synRecv_go_open_fields`) and its ECN hold clause (`synRecv_go_ecn_hold_clock`).
    have readsC := TcpLayerTopChallengeWire.rowReads_of_now_bump readsR hn
    have hrec := TcpLayerTopDataArriveQuietInputs.rowRecovery_of_now_bump (now' := eff)
      (hRowsPlus.recovery hslot hlastR)
    have hncl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
    have hactive : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := ⟨hslot, hncl, hlastR, hm⟩
    have hsyns : ourSyns inc.proto ≠ [] := by
      intro hnil
      have h0 := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      rw [(hm.snd_sync hft hiss_max).1] at h0
      cases h0
    have hshift : sndShiftNow inc.agreed inc.proto = ({ row with now := eff } : conn.Conn Bf Rn).agreed.send_shift.val :=
      TcpLayerTopSndShift.snd_shift_now hR hlastR hm1 hft hnss hsyns
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) readsC.shift_off
    have s_kam := timedSlot.keep_alive_ms_ok
    have s_utm := timedSlot.user_timeout_ms_ok
    have s_iff := timedSlot.idle_off_iff
    have s_four := timedSlot.connected
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, t_rhi, t_kaf, t_us, t_os, t_lh,
      -, -, -, -, t_ps, -⟩ := s_four hft
    obtain ⟨d_min, d_ka, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
    have old_cfg := hNB.rtt_min_floor at_ row hslot
    have old_persist_floor : ({ row with now := eff } : conn.Conn Bf Rn).timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ ({ row with now := eff } : conn.Conn Bf Rn).now.val ∧ min (t_arm + 1) seq.FAR.val ≤ ({ row with now := eff } : conn.Conn Bf Rn).timers.persist.val := by
      intro h0
      obtain ⟨t, ht, hp⟩ := hNB.persist_floor at_ row inc hactive h0
      exact ⟨t, Nat.le_trans ht hn, hp⟩
    have old_tw_only := hNB.time_wait_only at_ row hslot (by simp [ClosingTimerInactive, hsr])
    have old_armed : TcpLayerTopCloseArriveClosingGoMatch.AckArmed ({ row with now := eff } : conn.Conn Bf Rn) inc.agreed inc.proto l
        (slotRecordId at_ row) s.clock.val :=
      fun idx rx h1 h2 h3 => hDue.ack_deadline_armed at_ row inc idx rx hactive h1 h2 h3
    have hnotB := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm1.early_above_next hft)
    have hruns := hwfR.early_runs
    have hclk2 : s.clock.val ≤ s2.clock.val := by
      rw [F.clock2, F.eff_eq]; exact Nat.le_max_right _ _
    have hdata := TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front_seg_data F
    -- The ACK the run takes acknowledges exactly our SYN: SND.UNA after it is the lifted ACK.
    have kk := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep (c := ({ row with now := eff } : conn.Conn Bf Rn)) hsr timedSlot hlo
      env.recv_win hruns hroomR hnotB hseg hflags.1 hsyn hflags.2 (fun _ => env.fin) hgv hrfin hnoKept
      F.text_fit hgoA hgen
    obtain ⟨-, hu1, hmx⟩ := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_una_max kk env.una_iss
      (readsC.synrecv_max hsr)
    have hpostA := TcpLayerTopDataGeneralGoRttInputs.advancing_post_una (c := ({ row with now := eff } : conn.Conn Bf Rn)) (x := (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp))
      hm1 hft env.send_cycle env.send_iss_una (env.send_una_nxt.trans env.send_nxt_max)
      env.send_max_lim env.send_span hseg.ack rfl hflags.2 hlift hadvA hle
    have hu1' : c'.send.una.val = row.send.iss.val + 1 := hu1
    have hmx' : row.send.max.val = row.send.iss.val + 1 := hmx
    have hui' : row.send.una.val = row.send.iss.val := congrArg UScalar.val env.una_iss
    have hack_eq : c'.send.una.val = ack.val := by omega
    have huna' : (sndState inc.agreed (inc.proto ++ [.received (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)])).una =
        UInt32.ofNat c'.send.una.val := by
      rw [hpostA.1, hack_eq]
    -- The CE mark the decision honors is the run's: with ECN on the run reads the segment's
    -- (`arrive_open_with_synReceived_run`), with it off neither honors one.
    have hcex : (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp).d.ceHonored = (rxInWin ({ row with now := eff } : conn.Conn Bf Rn) seg && ce' && ecnOn ({ row with now := eff } : conn.Conn Bf Rn)) := by
      show ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg = _
      have hE : ({ row with now := eff } : conn.Conn Bf Rn).agreed.ecn = row.incarnation.agreed.ecn := rfl
      unfold ceHonOf ecnOn
      rw [hE, hce_eq]
      cases hEcn : row.incarnation.agreed.ecn with
      | On =>
        rw [hceOn hEcn]
        cases rxInWin ({ row with now := eff } : conn.Conn Bf Rn) seg <;> cases ce <;> rfl
      | Off => simp
    have hkeep := (TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_ack_armed (c := ({ row with now := eff } : conn.Conn Bf Rn)) (x := (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp))
      (m := segIn.ip) (l' := l) (clock' := s.clock.val) hsr timedSlot hm1.butKarn env env.phase env.una_iss
      env.fin hshift hlo env.recv_win hruns hroomR hnotB hseg hflags.1 hsyn hflags.2 hgv hrfin hnoKept
      F.text_fit hgoA hgen rfl hdata rfl rfl rfl rfl rfl rfl old_armed).2
    have fields := TcpLayerTopHandshakeSynRecvGoOpen.synRecv_go_open_fields
      (l' := (l ++ procEv (slotRecordId at_ ({ row with now := eff } : conn.Conn Bf Rn)) inc.pair (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp) segIn.ip :: (advRest (slotRecordId at_ ({ row with now := eff } : conn.Conn Bf Rn)) (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp).t optRtt optUrg optCong emitCwndRed []))) (nm' := slotRecordId at_ c') (c := ({ row with now := eff } : conn.Conn Bf Rn)) (x := (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)) (m := segIn.ip)
      (optRtt := optRtt) (optUrg := optUrg)
      htrR hsr timedSlot hm1.butKarn readsC.synrecv_max readsC.syn_recv_fresh readsC.ecn_may_mark
      (TcpLayerTopHandshakeSynRecvGoOpen.synAckOwed_of_reads readsC hsr env.una_iss hiss_max) hrec.rto_sync env hshift hlo env.recv_win hruns hroomR hnotB hseg hflags.1
      hsyn hflags.2 hgv hrfin hnoKept F.text_fit hgoA hgen rfl rfl rfl rfl rfl hcex hpostA.2.1 huna'
      (fun ack' hl' _ tv' htv' => by
        have hl2 : seq.lift_seq row.send.una sg.ack = ok ack' := hl'
        rw [hlift] at hl2
        obtain rfl := TcpLayerArrive.ok_inj hl2
        exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (c := ({ row with now := eff } : conn.Conn Bf Rn)) hadvA htv tv' htv')
      old_cfg.2 (hrec.rto_est_sync hft) hkeep (readsC.ecn_off_quiet hft)
    simp only [← TcpLayerTopHandshakeSynRecvGoOpen.burstEs_cv] at fields
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, t_rhi', -⟩ :=
      TcpLayerTopHandshakeSynRecvGoTimers.synRecv_go_timer_clauses (c := ({ row with now := eff } : conn.Conn Bf Rn)) (clk := s.clock)
        (clk' := s2.clock) hsr timedSlot old_persist_floor (hNB.persist_at_una at_ row inc hactive)
        old_tw_only ⟨d_min, d_ka, d_off⟩ (hNB.timers_wake_eq at_ row hslot) s_kam s_utm s_iff t_kaf
        t_us t_os t_lh t_ps hlo env.recv_win hruns hroomR hnotB hseg hflags.1 hsyn hflags.2
        (fun _ => env.fin) hgv hrfin hnoKept F.text_fit hgoA hgen old_cfg.2 hclk2
    have hecn := TcpLayerTopHandshakeSynRecvGoOpen.synRecv_go_ecn_hold_clock (c := ({ row with now := eff } : conn.Conn Bf Rn))
      (clk := s.clock) (clk' := s2.clock) hsr timedSlot env.fin hlo env.recv_win hruns hroomR hnotB
      hseg hflags.1 hsyn hflags.2 hgv hrfin hnoKept F.text_fit hgoA hgen
      (hRel.clock_inv.row_ecn_hold_clock at_ row hslot) t_rhi t_rhi' hclk2
      (Nat.le_of_eq (congrArg UScalar.val F.clock2.symm))
    have hnpo := go_no_pending_synRecv config.receive_bytes key (netSwap (netOf net))
      (bufLaw laws) (runsLaw laws) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) env hm1 (hcompat _) hla htrR hrecvx rfl hsyn
      (TcpLayerPacedLog.challenge_process env.invalid_ack_sync
        (by show eff.val < seq.FAR.val; rw [F.eff_eq]; exact hRel.clock_inv.call_max_lt_far now) rfl
        config.receive_bytes key)
      hurg_ok hurg_new hports
      (TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem)
      (hfits.2.2.trans (TcpLayerTopRecoverable.network_localAddress hnetI).symm) hretx hreact
      (hrstep _)
    -- No CLOSE was requested on the wire (`wire_close_origin`, `NoWireClose`).
    have hwire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log := by
      intro t wire
      obtain ⟨tag, member, shape⟩ := TcpLayerTopHandshakeHostLog.wire_close_origin
        (hR.1 _ hm.in_names) hmem wire
      exact hRel.no_wire_close _ tag t (TcpLayerTopRecoverable.mem_subLog member) shape
    have hok := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_procRowOk (cookieKey := cookieKey) (deviceMtu := deviceMtu) (c := ({ row with now := eff } : conn.Conn Bf Rn)) (c' := c')
      (hawaits := TcpLayerTopCloseArriveClosingGoClasses.awaitsAt_proc_advRest_any _ _ l inc.pair _ segIn.ip _
        optRtt optUrg optCong emitCwndRed [] (fun _ h => nomatch h))
      (s' := ({ ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with reports_owed := c'.reports.pending || s2.reports_owed })) (x := (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp)) (m := segIn.ip)
      (es := burstEs (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp).t optRtt optUrg optCong emitCwndRed ++ []) (rest := (advRest (slotRecordId at_ ({ row with now := eff } : conn.Conn Bf Rn)) (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp).t optRtt optUrg optCong emitCwndRed []))
      (clk := s.clock)
      htrR hsr timedSlot hm1.butKarn (hm1.karnSeqLe hft)
      (by obtain ⟨_, _, _, g⟩ := (timedSlot.connected hft).matched; exact g)
      env env.phase env.una_iss env.fin hshift
      (hRows.send_max_le_buf at_ row hslot hft) readsC.goReads
      ((hRows.rows at_ row hslot).frame [] (by row_same <;> rfl) (by row_rest))
      old_cfg old_persist_floor (hNB.persist_at_una at_ row inc hactive) old_tw_only
      ⟨d_min, d_ka, d_off⟩ (hNB.timers_wake_eq at_ row hslot) s_kam s_utm s_iff t_kaf t_us t_os t_lh
      t_ps (hDue.owed_conn_replies at_ row inc hactive) old_armed
      hlo env.recv_win hruns hroomR hnotB hseg hflags.1 hsyn hflags.2 hgv hrfin hnoKept F.text_fit
      hgoA hgen rfl hdata rfl rfl rfl rfl rfl rfl rfl rfl rfl hseg.urgent
      (TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry (openRx ({ row with now := eff } : conn.Conn Bf Rn) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .process (ceHonOf segIn.facts.ce ({ row with now := eff } : conn.Conn Bf Rn) seg) q samp).t optRtt optUrg optCong emitCwndRed
        (fun _ he => nomatch he))
      (TcpLayerTopHandshakeSynRecvGoMatch.burstEs_one_cong _ _ _ _ _)
      hwire hclk2 hnpo fields hecn
      (by show eff.val < seq.FAR.val; rw [F.eff_eq]; exact hRel.clock_inv.call_max_lt_far now)
    -- `ProcOut` on the row after its clock step, which is the row's.
    have hout := procOut_of_adv (cookieKey := cookieKey) (deviceMtu := deviceMtu) (hsettle := by
        intro off cleared act adv cov
        exact Or.inl (TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf (c := ({ row with now := eff } : conn.Conn Bf Rn))
          (c' := c') (optRtt := optRtt) hm1 hft
          (TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem)
          (by rw [kk.agreed]) (fun _ => UScalar.eq_of_val_eq hack_eq) rfl off cleared act adv cov))
      (c := ({ row with now := eff } : conn.Conn Bf Rn)) (c' := c')
      (s' := ({ ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed }))
      (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong) (emitCwndRed := emitCwndRed)
      (rs := []) (hloss := fun _ _ h => nomatch h)
      hRel hR hRows hcs_nm hm1 F.clock_eq.symm rfl hsyn hfresh (fun _ he => nomatch he)
      hreads hostF.generation hostF.ends hnc' hnl' hostF.clock hostF.deferred hostF.advice hnone
      hsome hok fields.rto_est
    exact ⟨_, _, _, _, _, _,
      ⟨hout.time, hout.rest_internal, hout.rest_reports, hout.rest_urgent, hout.reads,
        hout.carried, hout.agreed, hout.syns, hout.acks, hout.gen, hout.ends, hout.not_closed,
        hout.not_listen, hout.now_le, hout.deferred, hout.reports_none, hout.reports_some,
        hout.advice, hout.ok, hout.burst, hout.rto_est, hout.karn_settle, hout.loss_una,
        hout.own_rebuilt⟩⟩

#print axioms synRecvGoStep_of

end TcpLayerTopHandshakeSynRecvGoStep
