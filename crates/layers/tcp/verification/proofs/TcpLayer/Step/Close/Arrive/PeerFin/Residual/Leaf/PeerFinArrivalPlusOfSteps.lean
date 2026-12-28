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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.AdvReactionPinned
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.Log
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.State
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinArrivalPlus
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinGoPlusStepOfInputsResidual
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CloseWaitDup.PeerFinCloseWaitDupProcRowOk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinCongSyncPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.EstBare.Adv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.EstBare.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinAdvOfSynUnacked
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinFinWait1ProcRowOk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait2
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Leaf.PeerFinFinWait2Reaction
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.LeafFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section LeafResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **`PeerFinGoInputsResidual` holds**: every peer-`<FIN>` `.Go` slice it routes is proved. -/
theorem peerFinGoInputsResidual_holds : PeerFinGoInputsResidual cookieKey deviceMtu where
  closeWait_dup := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env offers hnow
      hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin
      hchecks hingress hact hgo hrun hlift hlo hhi htv hclk _ _ _ _ _ _ _ _ _ _ _ _
    have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
      rw [hrr] at h; cases h
    -- Past the PAWS checks the segment is accepted or let through by the zero-window allowance.
    have hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow := by
      cases h0 : rxVerd c arv.segment with
      | accept => exact Or.inl rfl
      | outsideWindow => exact Or.inr rfl
      | rejectSendAck => exact (hv1 h0).elim
      | dropMissingTs => exact (hv2 h0).elim
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hcw]; trivial) hrec
    -- `cong_sync`: the duplicate FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hcw]; intro h; cases h)
    obtain ⟨hcw', -, -, -, -, htk, -⟩ := peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0
      env offers hcw hrfin hseg hrst hsyn hack hfin hchecks hgo hrun
      (sampOf (runsLaw laws) c sg.stamps ack tv)
    -- `ReactionStep`: advancing, the entry's loss reaction or nothing; not advancing, the SACK
    -- entry or the quiet reaction (`peerFin_reaction_step_pinned`); our FIN is unsent.
    have hft : HasFourTuple c.state := by rw [hcw]; trivial
    have hnsent := TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 hcw hrfin
    have hfin_un : c.send.fin = .None ∨ c.send.fin = .Queued := by
      cases hf : c.send.fin with
      | None => exact Or.inl rfl
      | Queued => exact Or.inr rfl
      | Sent at' => exact absurd hf (hnsent at')
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hestL : established inc.agreed inc.proto = true := by
      have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process
            (arv.ce && rxInWin c arv.segment && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) m]) := by
      simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hrr (arv.ce && rxInWin c arv.segment && ecnOn c)
          (sampOf (runsLaw laws) c sg.stamps ack tv) none none []
    -- `AdvReactionOk`: none on an ACK that does not advance (`pin_facts`), else
    -- `adv_reaction_ok_pinned_any` (our FIN is unsent, so the log is not LAST-ACK)
    have hs0 : (¬ c.send.una.val < ack.val ∧ pinCong c c2 c' ack = none ∧
        pinCwndRed c c2 ack sg = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
          (openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
            (sampOf (runsLaw laws) c sg.stamps ack tv)) m (rttOf (runsLaw laws) c sg.stamps ack tv) none (pinCong c c2 c' ack)
          (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
      by_cases hadv : c.send.una.val < ack.val
      · exact Or.inr (TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any (m := m) hrel hR hRows
          hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htk.congestion
          htk.send hiu hlift hadv htv (fun _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft hfin_un).1))
      · exact Or.inl ⟨hadv, (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
          (t := c.now.val)).2.2.2 hadv⟩
    have hs1 : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
      peerFin_reaction_step_pinned (tv := tv)
      (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c) (q := []) (optUrg := none) (m := m)
      hR hcs_nm hmatch0 hrec env hopen hiu (fun h0 => by rw [hcw] at h0; cases h0) hseg hsyn hack hfin
      hgo hlift hhi htk.send htk.congestion (by rw [hcw']; trivial) hrep
      (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
        have h1 := TcpLayerArrive.has_ack sg.flags
        rw [TcpLayerHas.has_eq] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
      (fun at' h0 => absurd h0 (hnsent at')) htime hsmssCap
      (fun _ _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft hfin_un).1)
    exact peerFin_closeWait_dup_procRowOk hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env
      offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hchecks hact
      hgo hrun hlift htv hclk_le (by rw [hnow, hclk]) hpr_off
      ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
        (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
        hseg hsyn hack hfin hgo hlift htk (by rw [hcw']; trivial) none⟩
  est_bare_adv := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn
      hack hfin htaken hchecks hingress hact hgo hrun hlift hadv hack_le htv hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨-, hbytes, hdata, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnclA, hnliA, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
    have hftA : HasFourTuple c'.state := by
      revert hnclA hnliA; cases c'.state <;> simp [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrqA, _, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inl hest)
        hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
        (sampOf (runsLaw laws) c sg.stamps ack tv) (Bool.or_eq_true_iff.mpr (Or.inl hready))
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hest]; intro h; cases h)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
    have hft' : HasFourTuple c'.state := by
      revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
    -- `ReactionStep`: empty without a SACK entry, the entry's loss reaction with one
    have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    have hestL : established inc.agreed inc.proto = true := by
      have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
            [] (sampOf (runsLaw laws) c sg.stamps ack tv)) m]) := by
      simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hret (arv.ce && ecnOn c) (sampOf (runsLaw laws) c sg.stamps ack tv) none none []
    have hs0 := TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any (m := m) (bts := bts)
      (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
      (ceHon := arv.ce && ecnOn c) (q := []) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg
      hsyn hack hnet hdst hsrc hret hgo htk.congestion htk.send hiu hlift hadv htv
      (fun _ => (peerFin_close_flags_of_fin_unsent hmatch0 hft (Or.inl hfin_none)).1)
    have hs1 : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
      peerFin_est_bare_adv_reaction_step (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (q := [])
      (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) hR hcs_nm
      hmatch0 hrec env (open_data_state6 hopen) hiu hseg hsyn hack hgo hlift hadv hack_le htk.send htk.congestion hft' hrep
      (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
        have h1 := TcpLayerArrive.has_ack sg.flags
        rw [TcpLayerHas.has_eq] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
      (fun at' h => by rw [hfin_none] at h; cases h) htime hsmssCap
    obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna⟩ :=
      peerFin_est_bare_adv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm
        hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc (fun h => by rw [hret] at h; cases h)
        hverd hrst hsyn hack hfin
        hbytes hdata htaken hchecks hact hgo hrun hlift hadv hack_le htv hready hclk_le (by rw [hnow, hclk]) hpr_off
        ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
          (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
          hseg hsyn hack hfin hgo hlift htk hft' _⟩
    exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna, hrqA,
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
        (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
        htaken _ _ _, hftA⟩
  est_bare_same_ack := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr hverd hrst hsyn
      hack hfin htaken hchecks hingress hact hgo hrun hlift hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨-, hbytes, hdata, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnclA, hnliA, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
    have hftA : HasFourTuple c'.state := by
      revert hnclA hnliA; cases c'.state <;> simp [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrqA, _, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inl hest)
        hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
        none (Bool.or_eq_true_iff.mpr (Or.inl hready))
    have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
      rw [hrr] at h; cases h
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    have hsub : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
      peerFin_est_bare_nonAdv_reaction (s' := s') hrel hR hRows hNB hDue hslot hest
      hfresh hnoKept hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet
      hloc hdst hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun
      hlift (Nat.lt_irrefl _) hready
    obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna⟩ :=
      peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hcs_nm
        hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
        hbytes hdata htaken hchecks hact hgo hrun hlift (Nat.lt_irrefl _) hready hclk_le (by rw [hnow, hclk]) hpr_off hsub
    exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna, hrqA,
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
        (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
        htaken _ _ _, hftA⟩
  bare_in_order_fw := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hst3 hest_old hfresh hnoKept
      hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hrr
      hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun hlift hlo hack_le htv
      hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
    obtain ⟨-, hbytes, hdata, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnclA, hnliA, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env hst3 hfresh
        hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
    have hftA : HasFourTuple c'.state := by
      revert hnclA hnliA; cases c'.state <;> simp [HasFourTuple]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrqA, _, _⟩ :=
      TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env hst3
        hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
        (sampOf (runsLaw laws) c sg.stamps ack tv) hready
    have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
      rw [hrr] at h; cases h
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rcases hst3 with hest | hfw1 | hfw2
    · have hnadv : ¬ c.send.una.val < ack.val := by have := hest_old hest; omega
      have hs0 : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hr0 : rttOf (runsLaw laws) c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
      -- ESTABLISHED is past our SYN: the log is established after the receive
      have hreadyE := TcpLayerTopCloseArrivePeerFinInputs.peerFin_est_after_of_una_ne
        (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))
        hmatch0 env (by rw [hest]; trivial) hsyn
        (TcpLayerTopCloseArrivePeerFinInputs.peerFin_una_ne_iss_of_not_finWait1 hRows hslot
          (by rw [hest]; trivial) (by rw [hest]; intro h0; cases h0))
      rw [hs0] at hreadyE hrqA
      rw [hs0, hr0]
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
      have hsub : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
        peerFin_est_bare_nonAdv_reaction (s' := s') hrel hR hRows hNB hDue hslot hest
        hfresh hnoKept hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc
        hnet hloc hdst hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo
        hrun hlift hnadv hreadyE
      obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna⟩ :=
        peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept
          hcs_nm hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hbytes hdata htaken hchecks hact hgo hrun hlift hnadv hreadyE hclk_le (by rw [hnow, hclk]) hpr_off hsub
      exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna, hrqA,
        TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
          (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
          htaken _ _ _, hftA⟩
    · by_cases hui : c.send.una = c.send.iss
      · have hft : HasFourTuple c.state := by rw [hfw1]; trivial
        have hiss_max : c.send.iss.val < c.send.max.val :=
          TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (Or.inr (Or.inl hfw1))
            (by rw [hcs_nm]; simp) hmatch0
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        by_cases hadv : c.send.una.val < ack.val
        swap
        · -- FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED, an ACK of nothing new: the log stays
          -- unestablished and the FIN is taken on the peer's SYN and our FIN (`receiveArrival`);
          -- the reaction is empty (`peerFin_finWait1_procRowOk`)
          obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna⟩ :=
            peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hcs_nm
              hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
              hbytes hdata htaken hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
              ⟨Or.inl ⟨hadv, (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
                (t := c.now.val)).2.2.2 hadv⟩,
               fun hq => absurd ⟨hui, hadv⟩ hq,
               fun hiu => by rw [hui] at hiu; exact absurd hiu (Nat.lt_irrefl _)⟩
          exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna, hrqA,
            TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
              (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
              htaken _ _ _, hftA⟩
        have hE := peerFin_est_after_of_syn_adv (bts := bts) (ceHon := arv.ce && ecnOn c) (q := [])
          (samp := sampOf (runsLaw laws) c sg.stamps ack tv) hmatch0 env hft hiss_max hui hseg hsyn hack hgo hlift hadv
        have h0 := peerFin_finWait1_bare_adv_reaction hrel hR hRows hNB hDue hslot hfw1 hui hfresh hnoKept
          hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
          hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact hgo hrun hlift hlo
          hack_le htv hE hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
        -- The arrival acknowledges our SYN (`peerFin_adv_of_syn_unacked`), and that ACK takes no
        -- SACK entry (`peerFin_fw1_iss_ack`): the reaction list is empty.
        obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by
            have := env.next_lim; have : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
            omega))
        obtain ⟨-, -, -, hnf2, -, -⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo hack_le hadv
        have hpr : pinReaction c c2 c' ack sg c.now.val = [] :=
          ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
            (t := c.now.val)).2.1 hadv (fun hE => hnf2 hE.1)).2.2
        obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna⟩ :=
          peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hcs_nm
            hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
            hbytes hdata htaken hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
            ⟨Or.inr h0, fun _ => by rw [hpr]; exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _,
              fun hiu => by rw [hui] at hiu; exact absurd hiu (Nat.lt_irrefl _)⟩
        exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna, hrqA,
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
            (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
            htaken _ _ _, hftA⟩
      · have hiu : c.send.iss.val < c.send.una.val := by
          have := env.iss_le_una
          have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
          omega
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
        have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
            hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
        have hft' : HasFourTuple c'.state := by
          revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
        -- `ReactionStep` (`peerFin_reaction_step_pinned`): our FIN, if sent, is the last octet
        -- (`close_fin_flight`); on a cut the row enters CLOSING or TIME-WAIT, not LAST-ACK
        -- (`TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync`).
        have hft : HasFourTuple c.state := by rw [hfw1]; trivial
        have hfin_flight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm
          hmatch0 (Or.inr (Or.inr hfw1))
        have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
        obtain ⟨hcl, hssync, -⟩ :=
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync hRows hslot
            hmatch0 env hfw1 hiss_max hfin_flight hfresh hnoKept hseg hrst hsyn hack hfin hverd
            hbytes hchecks hgo hrun htaken (sampOf (runsLaw laws) c sg.stamps ack tv) hready
        have hla : lastAck inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
            (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))]) = false := by
          have h3 := hssync.2.2.1
          rcases hcl with h | h <;> rw [h] at h3 <;> exact h3
        have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
          intro ev hev te hte
          have h1 := hrel.clock_inv.host_time_le ev hev te hte
          have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
            rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
          rw [hnow]; omega
        have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
          TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
            (by rw [hcs_nm]; simp)
        have hestL : established inc.agreed inc.proto = true := by
          have hss := hmatch0.snd_sync hft hiss_max
          unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
        have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
          (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet
          hsyn
        have hsmssCap : c.congestion.mss.val ≤
            smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
              (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process
                (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) m]) := by
          simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
            hrb.smss_cap hestL hrr (arv.ce && ecnOn c) (sampOf (runsLaw laws) c sg.stamps ack tv) none none []
        have h1 : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
          peerFin_reaction_step_pinned (tv := tv) (ceHon := arv.ce && ecnOn c) (q := [])
          (optUrg := (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)) (m := m) hR hcs_nm hmatch0 hrec env hopen hiu
          (fun h0 => by rw [hfw1] at h0; cases h0) hseg hsyn hack hfin hgo hlift hack_le htk.send htk.congestion hft' hrep
          (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
            have h1 := TcpLayerArrive.has_ack sg.flags
            rw [TcpLayerHas.has_eq] at h1
            exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
          (fun at' h0 => (hfin_flight at' h0).2) htime hsmssCap
          (fun _ _ => hla)
        -- `AdvReactionOk`: none on an ACK that does not advance (`pin_facts`), else
        -- `adv_reaction_ok_pinned_any` (we closed first, so the log is not LAST-ACK)
        have h0 : (¬ c.send.una.val < ack.val ∧ pinCong c c2 c' ack = none ∧
            pinCwndRed c c2 ack sg = false) ∨
            AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
              (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) m
              (rttOf (runsLaw laws) c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
          by_cases hadv : c.send.una.val < ack.val
          · exact Or.inr (TcpLayerTopAdvReactionPinned.adv_reaction_ok_pinned_any (m := m) hrel hR
              hRows hslot hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo
              htk.congestion htk.send hiu hlift hadv htv (fun _ => hla))
          · exact Or.inl ⟨hadv, (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
              (t := c.now.val)).2.2.2 hadv⟩
        obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna⟩ :=
          peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hcs_nm
            hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
            hbytes hdata htaken hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
            ⟨h0, fun _ => h1, fun _ => peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
              (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
              hseg hsyn hack hfin hgo hlift htk hft' _⟩
        exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna, hrqA,
          TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
            (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
            htaken _ _ _, hftA⟩
    · obtain ⟨hum, -, -, -, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
      have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
      have hs0 : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hreadyE : established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
            (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true :=
        TcpLayerTopCloseArrivePeerFinInputs.peerFin_est_after_of_una_ne hmatch0 env
          (by rw [hfw2]; trivial) hsyn
          (TcpLayerTopCloseArrivePeerFinInputs.peerFin_una_ne_iss_of_not_finWait1 hRows hslot
            (by rw [hfw2]; trivial) (by rw [hfw2]; intro h0; cases h0))
      have hready0 : established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true := by
        rwa [hs0] at hreadyE
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw2]; trivial) hrec
      have hsub : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
        peerFin_finWait2_reaction (s' := s') (tv := tv) hrel hR hRows hNB hDue hslot
        hfw2 hfresh hnoKept hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc
        hnc hnet hloc hdst hsrc hrr hverd hrst hsyn hack hfin htaken hchecks hingress hact
        hgo hrun hlift hack_le hready0
      obtain ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna⟩ :=
        peerFin_finWait2_procRowOk hrel hR hRows hNB hslot hfw2 hfresh hnoKept hcs_nm
          hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hbytes hdata htaken hchecks hact hgo hrun hlift hack_le hreadyE hpr_off hsub
      exact ⟨optCongA, emitA, rsA, hA1, hA2, hA3, hA4, hA5, lossUna, hrqA,
        TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent (bts := bts) hRows hslot hmatch0 env
          (Or.inr (Or.inr hfw2)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
          htaken _ _ _, hftA⟩

/-- `PeerFinGoPlusStep` from the untaken and kept-join steps. -/
theorem peerFinGoPlusStep_of_steps
    (untaken : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep cookieKey deviceMtu))
    (keptJoin : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep cookieKey deviceMtu)) : (PeerFinGoPlusStep cookieKey deviceMtu) :=
  peerFinGoPlusStep_of_inputsResidual peerFinGoInputsResidual_holds untaken keptJoin

variable {M Bf Rn Rw Ow : Type}

/-- Quiet peer-`<FIN>` arrival over `TcpTopInvPlus` from the untaken and kept-join steps. -/
theorem peerFin_arrival_quiet_plus_of_steps
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (untaken : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep cookieKey deviceMtu))
    (keptJoin : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep cookieKey deviceMtu)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  peerFin_arrival_quiet_plus now b relPlus selected openRow quiet (peerFinGoPlusStep_of_steps untaken keptJoin)

/-- Full peer-`<FIN>` arrival over `TcpTopInvPlus` from the untaken and kept-join steps. -/
theorem peerFin_arrival_plus_of_steps
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row true)
    (openRow : IsOpenDataState row.state)
    (untaken : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinUntakenStep cookieKey deviceMtu))
    (keptJoin : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinKeptJoinStep cookieKey deviceMtu))
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  peerFin_arrival_plus now b relPlus selected openRow (peerFinGoPlusStep_of_steps untaken keptJoin) onDue

end LeafResidual

#print axioms peerFinGoInputsResidual_holds

#print axioms peerFinGoPlusStep_of_steps

#print axioms peerFin_arrival_quiet_plus_of_steps

#print axioms peerFin_arrival_plus_of_steps

end TcpLayerTopCloseArrivePeerFinResidual
