import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsWalk
import TcpLayerTopDataGeneralGoSameAckFieldsCut
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualFinWait2
import TcpLayerTopCloseArrivePeerFinResidualCloseWaitDup
import TcpLayerTopCloseArrivePeerFinResidualEstBareAdv
import TcpLayerTopCloseArrivePeerFinResidualRtoEst
import TcpLayerTopCloseArrivePeerFinResidualEstBareNonAdv
import TcpLayerTopCloseArrivePeerFinResidualFinWait1
import TcpLayerTopCloseArrivePeerFinResidualLeafFields

/-! # TcpLayerTopCloseArrivePeerFinResidual: the drop-in assembly of PeerFinGoInputsResidual from the leaf residual -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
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
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section LeafResidual

/-- **Drop-in discharge of `PeerFinGoInputsResidual`** from the minimal `PeerFinGoLeafResidual`. -/
theorem peerFinGoInputsResidual_of_leaf (leaf : PeerFinGoLeafResidual) :
    PeerFinGoInputsResidual where
  closeWait_dup := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env offers hnow
      hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin
      hchecks hingress hact hgo hrun hlift hlo hhi htv hclk _ _ _ _ _ _ _ _ _ _ _ _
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
    obtain ⟨hs0, hs1⟩ := leaf.closeWait_dup_leaf hrel hR hRows hNB hDue hslot hcw
      hrfin hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
      hsrc hret hverd hrst hsyn hack hfin hchecks hingress hact hgo hrun hlift hlo hhi htv
    -- `cong_sync`: the duplicate FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hcw]; intro h; cases h)
    obtain ⟨hcw', -, -, -, -, htk, -⟩ := peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0
      env offers hcw hrfin hseg hrst hsyn hack hfin hchecks.1 hchecks.2 hgo hrun
      (sampOf c sg.stamps ack tv)
    exact peerFin_closeWait_dup_procRowOk hrel hR hRows hNB hDue hslot hcw hrfin hcs_nm hmatch0 hrec env
      offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hchecks hact
      hgo hrun hlift htv hclk_le (by rw [hnow, hclk]) hpr_off
      ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
        (ceHon := arv.ce && rxInWin c arv.segment && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
        hseg hsyn hack hfin hgo hlift htk (by rw [hcw']; trivial)⟩
  est_bare_adv := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn
      hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hadv hack_le htv hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    have hs0 := leaf.est_bare_adv_leaf (s' := s') hrel hR hRows hNB hDue hslot hest
      hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet
      hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun
      hlift hadv hack_le htv hready
    -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
    have hiu := peerFin_iss_lt_una_of_not_finWait1 hRows hslot env hopen
      (by rw [hest]; intro h; cases h)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
      peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom
        hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
        (sampOf c sg.stamps ack tv) hready
    have hft' : HasFourTuple c'.state := by
      revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
    -- `ReactionStep`: empty without a SACK entry, the entry's loss reaction with one
    have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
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
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
          (entries inc.log ++ [Entry.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
            [] (sampOf c sg.stamps ack tv)) m]) := by
      simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hret (arv.ce && ecnOn c) (sampOf c sg.stamps ack tv) none none []
    have hs1 := peerFin_est_bare_adv_reaction_step (optRtt := rttOf c sg.stamps ack tv) hR hcs_nm
      hmatch0 hrec env (open_data_state6 hopen) hiu hseg hsyn hack hgo hlift hadv hack_le htk hft' hrep
      (TcpLayerTopCloseArriveClosingGo.runSack_arg c decoded sg arv.ce (by
        have h1 := TcpLayerArrive.has_ack sg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hack)))
      (fun at' h => by rw [hfin_none] at h; cases h) htime hsmssCap
    exact peerFin_est_bare_adv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm
      hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc (fun h => by rw [hret] at h; cases h)
      hverd hrst hsyn hack hfin hurg
      htext0 hpos hchecks hact hgo hrun hlift hadv hack_le htv hready hclk_le (by rw [hnow, hclk]) hpr_off
      ⟨hs0, hs1, peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
        (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
        hseg hsyn hack hfin hgo hlift htk hft'⟩
  est_bare_same_ack := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm hmatch0 hrec
      env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn
      hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hready hclk
      _ _ _ _ _ _ _ _ _ _ _ _
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
    have hsub := leaf.est_bare_nonAdv_leaf (s' := s') hrel hR hRows hNB hDue hslot hest
      hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet
      hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun
      hlift (Nat.lt_irrefl _) hready
    exact peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom hcs_nm
      hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg
      htext0 hpos hchecks hact hgo hrun hlift (Nat.lt_irrefl _) hready hclk_le (by rw [hnow, hclk]) hpr_off hsub
  bare_in_order_fw := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hst3 hest_old hfresh hnoKept hroom
      hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret
      hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hlo hack_le htv
      hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
    have hclk_le : s.clock.val ≤ s'.clock.val := by
      rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rcases hst3 with hest | hfw1 | hfw2
    · have hnadv : ¬ c.send.una.val < ack.val := by have := hest_old hest; omega
      have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hr0 : rttOf c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
      rw [hs0] at hready
      rw [hs0, hr0]
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hest]; trivial) hrec
      have hsub := leaf.est_bare_nonAdv_leaf (s' := s') hrel hR hRows hNB hDue hslot hest
        hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc
        hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo
        hrun hlift hnadv hready
      exact peerFin_est_bare_nonAdv_procRowOk hrel hR hRows hNB hDue hslot hest hfresh hnoKept hroom
        hcs_nm hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
        hurg htext0 hpos hchecks hact hgo hrun hlift hnadv hready hclk_le (by rw [hnow, hclk]) hpr_off hsub
    · by_cases hui : c.send.una = c.send.iss
      · have h0 := leaf.finWait1_bare hrel hR hRows hNB hDue hslot hfw1 hui hfresh hnoKept
          hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
          hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hlo
          hack_le htv hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
        -- The arrival acknowledges our SYN (`peerFin_adv_of_syn_unacked`), and that ACK takes no
        -- SACK entry (`peerFin_fw1_iss_ack`): the reaction list is empty.
        have hft : HasFourTuple c.state := by rw [hfw1]; trivial
        have hiss_max := peerFin_iss_lt_max_of_ready hmatch0 env hft hready
        have hadv := peerFin_adv_of_syn_unacked hmatch0 env hft hiss_max hui hseg hack hgo hlift hready
        obtain ⟨-, -, -, hnf2, -, -⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo hack_le hadv
        have hpr : pinReaction c c2 c' ack sg c.now.val = [] :=
          ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
            (t := c.now.val)).2.1 hadv (fun hE => hnf2 hE.1)).2.2
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        exact peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hroom hcs_nm
          hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hurg htext0 hpos hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
          ⟨Or.inr h0, by rw [hpr]; exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _,
            fun hiu => by rw [hui] at hiu; exact absurd hiu (Nat.lt_irrefl _)⟩
      · have hiu : c.send.iss.val < c.send.una.val := by
          have := env.iss_le_una
          have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
          omega
        have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw1]; trivial) hrec
        have hsub := leaf.finWait1_bare_leaf (s' := s') hrel hR hRows hNB hDue hslot hfw1
          hiu hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg
          hdisc hnc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks
          hingress hact hgo hrun hlift hlo hack_le htv hready
        -- past our SYN the procRowOk premise read at SND.UNA = ISS holds vacuously
        obtain ⟨h0, h1⟩ := hsub
        -- `cong_sync`: the bare FIN's tail keeps the ACK check's state (`FinTailKeep`)
        have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, hncl, hnli, _⟩ :=
          peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept
            hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
            (sampOf c sg.stamps ack tv) hready
        have hft' : HasFourTuple c'.state := by
          revert hncl hnli; cases c'.state <;> simp [HasFourTuple]
        exact peerFin_finWait1_procRowOk hrel hR hRows hNB hDue hslot hfw1 hfresh hnoKept hroom hcs_nm
          hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin
          hurg htext0 hpos hchecks hact hgo hrun hlift htv hready hclk_le (by rw [hnow, hclk]) hpr_off
          ⟨h0, h1, fun _ => peerFin_cong_sync_pinned (bts := bts) (m := m) (tv := tv)
            (ceHon := arv.ce && ecnOn c) hR hcs_nm hmatch0 hrec env hopen hiu
            hseg hsyn hack hfin hgo hlift htk hft'⟩
    · obtain ⟨hum, -, -, -, -⟩ := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
      have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
      have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
      have hready0 : established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true := by
        rwa [hs0] at hready
      have hpr_off := peerFin_hpr_off hRows hslot (by rw [hfw2]; trivial) hrec
      have hsub := leaf.finWait2_bare_leaf (s' := s') (tv := tv) hrel hR hRows hNB hDue hslot
        hfw2 hfresh hnoKept hroom hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc
        hnc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact
        hgo hrun hlift hack_le hready0
      exact peerFin_finWait2_procRowOk hrel hR hRows hNB hslot hfw2 hfresh hnoKept hroom hcs_nm
        hmatch0 hrec env offers hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hverd hrst hsyn hack hfin hurg
        htext0 hpos hchecks hact hgo hrun hlift hack_le hready hclk_le hpr_off hsub
  other_fin := by
    intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
      bytes netR decoded ack tv hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow
      hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin
      hchecks hingress hact hgo hrun hlift hlo hhi htv hcw hbare hclk howed hstart hlen hkey hturn
      hrepo hadvo hdm hda hcnt hother hat
    obtain ⟨hreact, hstep, hok⟩ :=
      leaf.other_fin hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec
        hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin
        hchecks hingress hact hgo hrun hlift hlo hhi htv hcw hbare hclk howed hstart hlen hkey
        hturn hrepo hadvo hdm hda hcnt hother hat
    -- The row has not taken the peer's FIN and takes text: ESTABLISHED (`est_recv_fin`),
    -- FIN-WAIT-1 (`RowReads.recv_fin_state`), FIN-WAIT-2 (`TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin`);
    -- CLOSE-WAIT has taken it (`RowReads.recv_fin_state`), which `hcw` excludes.
    have hpre : c.recv.fin = false ∧
        (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) := by
      cases hs : c.state with
      | Established => exact ⟨hRows.est_recv_fin at_ c hslot hs, Or.inl rfl⟩
      | FinWait1 => exact ⟨hrec.2.1.recv_fin_state.2 hs, Or.inr (Or.inl rfl)⟩
      | FinWait2 => exact ⟨TcpLayerTopDataGeneralGoTakesText.finWait2_recv_fin hmatch0 hs, Or.inr (Or.inr rfl)⟩
      | CloseWait => exact (hcw ⟨hs, hrec.2.1.recv_fin_state.1 hs⟩).elim
      | _ => exact absurd hst (by rw [hs]; simp [IsOpenDataState])
    have hfl : arv.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
    have hr' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
    have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
    have hack' : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
    -- The processed row keeps a four-tuple: past the ACK check (`ack_go_facts`: the row stays
    -- ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2) the receive tail (`openTailOut`, with or without a
    -- FIN held beyond RCV.NXT) leaves the text stage's row in a state of `OpenTailState`, and
    -- the final row keeps that state.
    have hft0 := open_data_has_four_tuple hst
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
      -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
    have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft0)
    have hbytes := (TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
      (by rw [← hbts]; exact hrecv) hrep).2.1
    obtain ⟨-, h2recv, -, -, -, -, -, -, h2st⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws)
      (runsLaw laws) env hgo
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
      · rw [e]; exact hpre.2
      · exact Or.inr (Or.inr e)
      · rcases hpre.2 with e' | e' | e' <;> rw [e'] at e <;> cases e
    have hverdG := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key env hrst hsyn hack
      ⟨hv1, hv2⟩ hact
    have hout := TcpLayerTopOpenGoTail.openTailOut (bufLaw laws) (runsLaw laws) env hwf.1
      hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hnot hseg hrst hsyn hack hverdG hpre.1 hbytes hgo
      hrun h2st'
    -- The decision's queue (`peerFin_other_queue`): no FIN kept, let through at a zero window,
    -- or a FIN kept beyond RCV.NXT, with the log's queue history (`queue_history_of_reads`).
    have hrq : ReceiveQueueOk inc.agreed inc.proto (openRx c c.now.val bts arv .process
        (arv.ce && ecnOn c)
        (TcpLayerTopDataRunsMem.boardSeqs
          (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)) :=
      TcpLayerTopCloseArrivePeerFinQueue.peerFin_other_queue (c2 := c2) (c' := c') env hmatch0
        (TcpLayerTopCloseArrivePeerFinQueue.queue_history_of_reads hR hmatch0.in_names hcs_nm)
        hpre.1 hpre.2 hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hseg hrst hsyn hack hfin hverdG
        hbytes hgo hrun h2st' rfl rfl rfl rfl rfl rfl
    have htkT : TcpLayerTopRowRecovery.TailKeep c2 c' :=
      (TcpLayerTopOpenGoTail.open_tail_facts (bufLaw laws) (runsLaw laws) env hgo h2st' hout).1
    have hfour' : HasFourTuple c'.state := by
      obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, -, h56, -, -, -, hfinal⟩ := hout
      have h5st : c5.state = c2.state := by
        obtain ⟨h5eq, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := _)
          (iM := _) (eR := _) (eM := _) (c2 := c2) (isAcc := rxInWin c arv.segment)
          (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
        rw [h5eq]
      have h6 : HasFourTuple c6.state := by
        rcases h56 with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
        · rw [e, h5st]
          rcases h2st' with e2 | e2 | e2 <;> rw [e2] <;> trivial
        all_goals rw [e]; trivial
      rcases hfinal with ⟨-, u, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact h6
    -- RCV.NXT of the processed row is below `seq.LIMIT` (`ProcRowOk.slot_wf`).
    have hbound : c'.recv.next.val < seq.LIMIT.val := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hne', -, -, hedge', -⟩ :=
        hok.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour'
      omega
    have hcap : c.recv_buffer.len.val ≤ Usize.max / 2 := by
      have hrw := (hRows.slot_wf at_ c hslot).1
      have := hrw.1
      have := hrw.2.1
      omega
    obtain ⟨-, -, -, hreports⟩ := TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_host
      (bufLaw laws) (runsLaw laws) env hst hr' hchecks.1 hchecks.2 hsyn' hack' hgo hrun hbound
    obtain ⟨hnone, hsome, hrem⟩ := hreports hcap hpre.1 hpre.2
    -- The converse urgent clause, against the log (`go_urgent_report_log`): the run's report
    -- whenever the log after the receive is established and an urgent offset is past the
    -- octets received. The reactions are the pinned list's, each at `now` (`pin_facts`).
    have hnss : c.state ≠ .SynSent := by
      rcases hpre.2 with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
    have hsync0 : phase inc.agreed inc.proto = .synchronized := by
      rw [hmatch0.phase_eq]
      rcases hpre.2 with e | e | e <;> simp [rowPhase, e]
    have hph : phase inc.agreed inc.proto ≠ .synSent := by
      rw [hsync0]; intro h0; cases h0
    -- The log after the receive is synchronized (ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 before
    -- the receive; RFC 9293 3.10.7.4 processes URG in each, also before our SYN is acked).
    let xq : Rx := openRx c c.now.val bts arv .process (arv.ce && ecnOn c)
      (TcpLayerTopDataRunsMem.boardSeqs
        (TcpLayerSackInv.boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) (sampOf c sg.stamps ack tv)
    have hsyncA : phase inc.agreed (inc.proto ++ [.received xq]) = .synchronized :=
      TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized _ _ xq hsyn hsync0
    have hurgL := TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws)
      (c6 := c') (x := xq) hmatch0 (open_data_has_four_tuple hst) hnss hph hpre.1 hseg hsyncA rfl
      hrem
    exact ⟨_, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg, _, _, _, hrq,
      hurgL.1,
      hurgL.2,
      hreact,
      fun e he => ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
        (t := c.now.val)).1 e he).1,
      hstep,
      fun h0 => ⟨congrArg conn.Reports.pending (hnone h0),
        by unfold rowPendingReports; rw [hnone h0]⟩,
      hsome, hfour', hok,
      peerFin_other_rtoEst (bts := bts) (m := m) (ceHon := arv.ce && ecnOn c)
        (optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (optCong := pinCong c c2 c' ack) (emitCwndRed := pinCwndRed c c2 ack sg)
        hR hRows hNB hslot hcs_nm hmatch0 hrec env hpre.2 hseg hsyn hack hfin hgo hlift hlo hhi htv
        htkT ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
          (t := c.now.val)).1)⟩

/-- Drop-in `PeerFinGoPlusStep` from `PeerFinGoLeafResidual`. -/
theorem peerFinGoPlusStep_of_leaf (leaf : PeerFinGoLeafResidual) : PeerFinGoPlusStep :=
  peerFinGoPlusStep_of_inputsResidual (peerFinGoInputsResidual_of_leaf leaf)

/-- Drop-in quiet peer-`<FIN>` arrival over `TcpTopInvPlus` from `PeerFinGoLeafResidual`. -/
theorem peerFin_arrival_quiet_plus_of_leaf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (leaf : PeerFinGoLeafResidual) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_quiet_plus now b relPlus selected openRow quiet (peerFinGoPlusStep_of_leaf leaf)

/-- Drop-in full peer-`<FIN>` arrival over `TcpTopInvPlus` from `PeerFinGoLeafResidual`. -/
theorem peerFin_arrival_plus_of_leaf {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (leaf : PeerFinGoLeafResidual)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_plus now b relPlus selected openRow (peerFinGoPlusStep_of_leaf leaf) onDue

end LeafResidual

#print axioms peerFinGoInputsResidual_of_leaf

#print axioms peerFinGoPlusStep_of_leaf

#print axioms peerFin_arrival_quiet_plus_of_leaf

#print axioms peerFin_arrival_plus_of_leaf

end TcpLayerTopCloseArrivePeerFinResidual
