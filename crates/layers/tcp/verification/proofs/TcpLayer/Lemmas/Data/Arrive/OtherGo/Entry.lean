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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Entry
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinCongSyncPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinAdvOfSynUnacked
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvProcOutGen
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnWalk
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.EnterSackRecoveryHold
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The ESTABLISHED advancing ACK that takes the SACK entry (`TcpLayerTopDataArriveOtherGoEntry`)

RFC 6675 section 5, RFC 6582 section 3.2: an advancing ACK that enters SACK loss recovery
(`advEntered`: from outside fast recovery, or after a full ACK in it), with or without an
ECN-Echo, any URG, on an ESTABLISHED row whose text stops before a retained FIN's run or is
absent (`TailGeometry`). The receive's burst carries the congestion record of the values the ACK
left before the entry (`exitCong`), no `cwndReduced`, and the reaction list is the entry's loss
reaction (`entryReaction`, with `cwndReduced` when the window was reduced, `pinEntryRed`): the
pieces the CLOSE-WAIT / CLOSING / LAST-ACK rows use (`TcpLayerTopCloseArriveClosingGoEntry`).

* `otherGoEstAdvEntryStep_holds`: the arm `EstAdvEntrySlice` of `other_go`, through
  `est_adv_procOut_gen` with `AdvReactionOk` from `adv_entry_reaction_ok_any`, `ReactionStep` from `peerFin_est_bare_adv_reaction_step`,
  `cong_sync` from `peerFin_est_bare_adv_cong_sync_any`, `ecn_sync` from
  `peerFin_entry_ecn_sync`, and `cubic_sync` vacuous: the entry ends the CUBIC epoch
  (`peerFin_adv_entry_epoch`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample)
open TcpLayerTopDataProcBurst (optEntry optCwnd)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual
open TcpLayerTopCloseArrivePeerFinResidual (exitCong pinEntryRed)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoEntry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **The advancing ACK that takes the SACK entry on a row the ACK keeps in its state**
(`EstAdvEntrySlice`: ESTABLISHED, or FIN-WAIT-1 leaving our FIN unacknowledged, `AdvKept`):
`est_adv_procOut_gen` with the pre-entry record (`exitCong`), no `cwndReduced` in the burst and
the entry's loss reaction (`entryReaction`). -/
theorem otherGoEstAdvEntryStep_holds : (OtherGoEstAdvEntryStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hk, hfk, hverdCase, hadv, hent⟩ := hcase
  -- at SND.UNA = ISS the ACK of our SYN takes no SACK entry (`peerFin_fw1_iss_ack`)
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := fun hi => by
    obtain ⟨ack0, hl0, -, hhi⟩ := open_go_ack_lift env hgo
    rw [hlift] at hl0
    obtain rfl := TcpLayerArrive.ok_inj hl0
    have hlt62 : c.recv.next.val < 2 ^ 62 := by
      rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
      exact env.next_lim
    obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
    exact (TcpLayerTopCloseArrivePeerFinResidual.peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env
      hi.1 hi.2.1 hgo hlift hpos hhi (hi.adv hlift)).2.2.2.1 hent.1
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hk.textIss_of hni
  have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := hk.takesText
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hk.1 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
  have hrfin : c.recv.fin = false := TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot
    hmatch0 hrec.records.2.1.recv_fin_state ht
  -- our FIN, when sent, is the last octet (none on ESTABLISHED: `est_fin_none`)
  have hfinFlight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases hk.1 with h0 | h0
    · intro at' hs
      rw [hRows.est_fin_none at_ c hslot h0] at hs; cases hs
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
        (Or.inr (Or.inr h0))
  have hiu : c.send.iss.val < c.send.una.val := advKept_iss_lt_una hRows hslot env hk hni
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  -- The run, CE mark and verdict: accepted, or the zero-window allowance with the run at
  -- `ce = false` (`TcpLayerTopDataArriveQuietResidual.run_ce_false`).
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ := TcpLayerTopDataArriveQuietResidual.run_of_verdict_case
    env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  -- the receive tail keeps the ACK check's send side, congestion, RTT and ECN steps
  obtain ⟨hrt', -, -, -, tSend, -, tState, tRtt, -, -, -, -, -, -, -, tAgr, tCold, tView, -,
      tState2, -, -, -, tWin, tLast, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun0 ht hk.kept hrfin geom (hfin.untaken) hverd
      hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at tView
  have tState2' : c2.state = c.state :=
    TcpLayerTopDataGeneralGoTakesText.ack_go_state_kept (bufLaw laws) (runsLaw laws) env ht hgo
      hlift hfk
  have tStateC : c'.state = c.state := tState.trans tState2'
  have tCong : c'.congestion = c2.congestion := tView.2.2.2.2.1
  have tCc : c'.cc = c2.cc := tView.2.2.2.2.2.1
  have tEnds : c'.ends = c2.ends := tView.2.2.2.2.2.2.1
  have tFour : HasFourTuple c'.state := by rw [tStateC]; exact hft
  obtain ⟨-, tEcn, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws)
    (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo
    hrun0 ht hk.kept hrfin
    geom (hfin.untaken) hverd hbytes
  have hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q (sampOf (runsLaw laws) c sg.stamps ack tv))
        m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (exitCong c2) false (inc.own.any Ev.isRebuilt) := fun q optUrg =>
    TcpLayerTopCloseArriveClosingGoEntry.adv_entry_reaction_ok_any (ceHon := ce0 && ecnOn c) (q := q)
      (optUrg := optUrg) (bts := bts) (m := m) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow
      hseg hsyn hack hnet hdst hsrc hrr hgo tSend hiu hlift hadv htv hent
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by rcases hk.1 with h0 | h0 <;> simp [IsOpenDataState, h0]))
    hcs_nm hmatch0 hrec hnet hsyn
  have hsaved := est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  let rs := entryReaction c' c.now.val (pinEntryRed c c2 sg)
  have hpinR := TcpLayerTopCloseArrivePeerFinResidual.pinned_reactions (c := c) (c2 := c2)
    (c' := c') (ack := ack) (t := c.now.val) (red := pinEntryRed c c2 sg) (rs := rs)
    (fun hn => absurd hent hn) (fun _ => rfl)
  obtain ⟨hcg, hcr, hpr⟩ := (TcpLayerTopCloseArrivePeerFinResidual.pin_facts (c := c) (c2 := c2)
    (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.1 hent
  -- `ReactionStep`: the pinned witnesses on the SACK entry
  have hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q
            (sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
          burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (exitCong c2) false)
        rs := by
    intro q optUrg
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (ce0 && ecnOn c) q
            (sampOf (runsLaw laws) c sg.stamps ack tv)) m]) := by
      simpa [headEs, optEntry] using
        hrb.smss_cap hestL hrr (ce0 && ecnOn c) (sampOf (runsLaw laws) c sg.stamps ack tv) none none q
    have h0 : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
      TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_reaction_step
      (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (q := q) (optUrg := optUrg) hR hcs_nm hmatch0 hrec env
      hst6 hiu hseg hsyn hack hgo hlift hadv hack_le tSend tCong tFour hrep hsack
      (fun at' h0 => (hfinFlight at' h0).2) htime hsmssCap
    rw [hcg hadv, hcr, hpr] at h0
    exact @h0
  subst hbts
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_gen (s' := s')
    (hloss := fun _ _ h =>
      TcpLayerTopDataGeneralGoAdvCongCc.entryReaction_loss_una c' _ _ h)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (hfin.untaken) hk hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun0 hlift hadv htv hs_le hc_le
    (exitCong c2) false rs hreact (fun e he => (hpinR e he).1) (fun e he => (hpinR e he).2) hstep
    (fun q optUrg huna' _ hrto => by
      refine ⟨?_, ?_, ?_⟩
      · -- `cong_sync`
        exact (TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_cong_sync_any
          (m := m) (t := c.now.val) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv)
          (reduced := pinEntryRed c c2 sg) (bts := tcpOcts bytes.val) (ceHon := ce0 && ecnOn c)
          (samp := sampOf (runsLaw laws) c sg.stamps ack tv) (q := q) (optUrg := optUrg)
          hR hcs_nm hmatch0 hrec env hst6 hiu hseg hsyn hack hgo hlift hadv tSend tCong tCold
          tAgr tEnds tWin tLast tFour).2 hent
      · -- `ecn_sync`
        have heq : burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (exitCong c2) false ++ rs =
            (headEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg ++
              optEntry (exitCong c2) (Entry.congestion c.now.val)) ++
            (Entry.lossDetected c.now.val (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion c.now.val ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              optCwnd (pinEntryRed c c2 sg) c.now.val) := by
          rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_exit_eq]
          rfl
        rw [heq] at hrto ⊢
        dsimp only [Fld.holds] at hrto
        have hrto' := (hrto tFour).1
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
        exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_entry_ecn_sync
          (ce := ce0) (t := c.now.val) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (optUrg := optUrg)
          (hfiniss := hrec.records.2.1.fin_past_iss)
          (hfinmax := fun at' h0 => by have := (hfinFlight at' h0).2; omega)
          env hmatch0 hst6 hseg hsyn hgo
          (by rw [tState2']; rcases hk.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1) tAgr tSend
          tRtt tEcn (fun _ => hrt') (Or.inl hiu) rfl rfl rfl hlift hadv huna' hrb.ecn_off_quiet hrto' hent
          (by rw [tStateC]; rcases hk.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
          hsaved
      · -- `cubic_sync`: the entry ends the CUBIC epoch
        dsimp only [Fld.holds, rowCubicSync]
        intro _ _ hon
        have hep := TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_entry_epoch hR hcs_nm hmatch0
          env hst6 hiu hgo hlift hadv hent
        rw [tCc, hep] at hon
        cases hon)
    (fun q optUrg => by
      -- `StreamClosed`: the arrival closes its own closures (a cut: the entry's record within the
      -- cut, then `.cwndReduced`), and each record is followed by `.cwndReduced` with ECN on
      have heq : burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (exitCong c2) false ++ rs =
          (headEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg ++
            optEntry (exitCong c2) (Entry.congestion c.now.val)) ++
          (Entry.lossDetected c.now.val (UInt32.ofNat c'.send.una.val) ::
            Entry.congestion c.now.val ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩ ::
            optCwnd (pinEntryRed c c2 sg) c.now.val) := by
        rw [TcpLayerTopCloseArrivePeerFinResidual.burstEs_exit_eq]
        rfl
      rw [heq]
      have hntw : c.state ≠ .TimeWait := by
        rcases hk.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
      have hnsr : c.state ≠ .SynReceived := by
        rcases hk.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
      have hhd : ∀ e ∈ (headEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg ++
          optEntry (exitCong c2) (Entry.congestion c.now.val) : List (Entry Msg)),
          TcpLayerTopStreamClosed.QuietEntry e ∨ ∃ t c, e = .congestion t c := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · left
          simp only [headEs, List.mem_append] at he
          generalize rttOf (runsLaw laws) c sg.stamps ack tv = r at he
          cases r <;> cases optUrg <;> simp [optEntry] at he <;>
            rcases he with rfl | rfl <;> trivial
        · right
          cases hx : exitCong c2 <;> simp [hx, optEntry] at he
          exact ⟨_, _, he⟩
      have hsend : ∀ e ∈ (headEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg ++
          optEntry (exitCong c2) (Entry.congestion c.now.val) : List (Entry Msg)),
          ∀ y, e.event? ≠ some (.sent y) := by
        intro e he y
        rcases List.mem_append.mp he with he | he
        · simp only [headEs, List.mem_append] at he
          generalize rttOf (runsLaw laws) c sg.stamps ack tv = r at he
          cases r <;> cases optUrg <;> simp [optEntry] at he <;>
            rcases he with rfl | rfl <;> simp [Entry.event?]
        · cases hx : exitCong c2 <;> simp [hx, optEntry] at he
          subst he; simp [Entry.event?]
      have hred : c.agreed.ecn = .On → pinEntryRed c c2 sg = true := by
        intro hon
        have hside : c.congestion.recovery = .Fast → c.congestion.recover.val < ack.val →
            ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := fun hf _ => by
          have h1 := hsaved hf
          have h2 := env.max_lim
          rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at h2
          omega
        have mark := (TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws)
          (fun _ => env.cold) env.send_buf env.flight.planning.bounds env.sacked env.iss_lo env.max_lim env.cong env.rtt_valid
          env.rtt_bounded env.flight_le env.next_lim env.send_shift hntw env.iss_le_una hgo hlift
          hadv hack_le).2.2.2.2.2.2.1 hent.1 hent.2 hon hside
        unfold pinEntryRed
        simp [ecnOn, hon, mark.2.2.2.1, mark.2.2.2.2]
      refine TcpLayerTopStreamClosedRxCut.sc_rx_entry hmatch0 hft hntw _ hhd hsend hred ?_
      by_cases hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
      · have hnf : c.congestion.recovery ≠ .Fast := fun hf =>
          TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf hcut
        obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.adv_cut_cong (runsLaw laws)
          env.iss_le_una env.sacked (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong hnsr hntw
          env.next_lim env.send_shift hgo hlift hadv hack_le hnf hcut
        rw [← tCong] at bm bcw bss
        have hpin : pinEntryRed c c2 sg = true := by
          unfold pinEntryRed; rw [decide_eq_true hcut]; rfl
        rw [hpin]
        set hd := (headEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg ++
          optEntry (exitCong c2) (Entry.congestion c.now.val) : List (Entry Msg)) with hhdd
        exact TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong hmatch0 hft hestL hiu
          env.una_le_max env.flight_le _ (k := hd.length + 1) (t := c.now.val)
          (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          (by
            rw [List.getElem?_append_right (by omega), show hd.length + 1 - hd.length = 1 by omega]
            rfl)
          (by show c'.congestion.mss.val = _; rw [bm]) bcw bss
          ⟨hd.length + 2, c.now.val, by
            rw [List.getElem?_append_right (by omega), show hd.length + 2 - hd.length = 2 by omega]
            rfl⟩
      · exact TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg hiu hcut
          rfl _)
    (fun hia => absurd hia hni)
  exact ⟨ce0 && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoEstAdvEntryStep_holds

end TcpLayerTopDataArriveOtherGoEntry
