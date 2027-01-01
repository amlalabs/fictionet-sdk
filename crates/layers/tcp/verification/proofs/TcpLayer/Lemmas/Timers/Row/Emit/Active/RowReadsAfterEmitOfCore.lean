import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore.CongSync

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerTopTimersRowEmitInputs
open TcpLayerTopTimersEmitRow
open TcpLayerTopTimersEmitSent
open TcpLayerTopTimersBurstSent
open TcpLayerTopRowReads
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive


section OwedCongSendRulesAndRowReads

/-- **Drop-in `RowReads` producer** across `Layer.emit` (`Inc.appendOwn inc [.entry (.sent tx more)]`),
wiring landed `TcpLayerTopRowsInvPlusSynEmit.synSentFresh_after_sent` and
`TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent`. -/
theorem rowReads_after_emit_of_core {Bf Rn : Type}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {pl : output.Plan} {tx : Tx}
    {more : SendMore} {end1 : U64}
    (hrr0 : RowReads deviceMtu row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hiss_le_max : row.send.iss.val ≤ row.send.max.val)
    (hno_init_syn_in_synRecv : row.state = .SynReceived → tx.seg.isInitialSyn = false)
    (htx_no_ect_synRecv : row.state = .SynReceived → tx.ect = false)
    (hka_off : HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8)
    (htw_pr : row'.state = .TimeWait → row'.probes_unanswered = 0#u8)
    (hece_eq : row'.ecn.ece_owed = row.ecn.ece_owed)
    (hecn_mark : HasFourTuple row'.state → row'.state ≠ .SynSent → EcnMayMarkReady row' →
      row'.agreed.ecn = .On → ecnMayMark (inc.proto ++ [.sent tx]) = true)
    (htw_ho : row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hchal : HasFourTuple row'.state → row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed
          (entries inc.log ++ [.sent tx more]) row'.challenge.window_ms.val)
    (hsyn_sent : row'.state = .SynSent →
      TcpLayerTopRowReads.SynSentFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hprobe_sync : TcpLayerTopDataGeneralGoProcProbe.ProbeSync row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hcrossing_eq : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (hunsent_wnd : row'.state = .SynReceived → row'.send.max = row'.send.iss →
      row'.recv.edge.val - row'.recv.next.val ≤ 65535)
    (hawaited_our : row'.state = .SynReceived → passiveOpen (inc.proto ++ [.sent tx]) = false →
      row'.incarnation.send_cold.crossing = .Awaited →
      TcpLayerTopRowReads.OurSynIss row inc.proto →
      TcpLayerTopRowReads.OurSynIss row' (inc.proto ++ [.sent tx]))
    (hreopen_from_tw_sr : row'.state = .SynReceived → row'.reopen.from_tw = row.reopen.from_tw)
    (hfin_ack : TcpLayerTopRowReads.FinAckOwed row')
    (hawaited_fresh : TcpLayerTopRowReads.AwaitedFresh row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hsynrecv_max : TcpLayerTopRowReads.SynRecvMaxLe row')
    (hsyn_unseen : row'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row')
    (hfour_back : HasFourTuple row'.state → HasFourTuple row.state)
    (htw_back : row'.state ≠ .TimeWait → row.state ≠ .TimeWait)
    (hshift_off : TcpLayerTopRowReads.ShiftOff row')
    (hclosing_no_text : TcpLayerTopRowReads.ClosingNoText row')
    (hrecv_fin_state : TcpLayerTopRowReads.RecvFinState row')
    (hfin_past_iss : TcpLayerTopRowReads.FinPastIss row')
    (hfast_una_le : TcpLayerTopRowReads.FastUnaLe row')
    (hcwnd_le : TcpLayerTopRowReads.CwndLeLargest row')
    (hcwnd_floor : TcpLayerTopRowReads.CwndFloor row')
    (hfast_recover_lt_ru : TcpLayerTopRowReads.FastRecoverLtRu row')
    (hiss_guard : TcpLayerTopRowReads.IssGuard row')
    (hsst : TcpLayerTopRowReads.SynSentTimeoutCwnd row')
    (hmss_pos : TcpLayerTopRowReads.MssPos row')
    (hrst : tx.seg.header.flags.rst = false)
    (hseat : TcpLayerTopRowReads.SeatReads row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    -- a repeated SYN,ACK caps the window at one SMSS and the rest of the congestion state is
    -- kept (`SentPost.congestion_eq`)
    (hcong : row'.incarnation.congestion = { row.incarnation.congestion with
      cwnd := (TcpEffect.sentHandshakeFields row pl row.incarnation.send.max
        row'.incarnation.send).1 })
    (hprev_keep : row'.state = .SynReceived →
      row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    -- SND.UNA = ISS in SYN-RECEIVED (`SlotInv.syn_una_iss_sync`)
    (hsr_una : row.state = .SynReceived → row.send.una = row.send.iss)
    (hseated : row.state = .SynReceived → row.send.max = row.send.iss → row.isn ≠ conn.Isn.Due)
    (hbounds : row.send.iss.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val)
    -- a SYN goes at ISS (`PlanFlagFacts.syn_at_iss`)
    (hsyn_seq : tx.seg.isSyn = true → pl.seq = row.incarnation.send.iss)
    -- a SYN,ACK on the log moved SND.MAX past ISS
    (hprior_max : (ourSyns inc.proto).any (·.isSynAck) = true →
      row.send.iss.val < row.send.max.val)
    -- with SND.NXT at ISS and our SYN unacknowledged, the SYN,ACK goes first; when the
    -- retransmission limit holds it, only an acknowledgment alone goes (`plan_row`)
    (hsyn_first : SynUnackedState row.state → row.send.next = row.send.iss →
      tx.seg.isSyn = true ∨ end1 = pl.seq)
    -- while a SYN,ACK is owed the row sends that SYN,ACK or an acknowledgment alone
    (hfin_owed : Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      tx.seg.header.flags.fin = false)
    -- every segment of a SYN-RECEIVED row carries ACK, which pays the owed acknowledgment
    -- (`SentPost.ack_set`)
    (hsr_ack_clear : row'.state = .SynReceived → row'.ack_owed = false)
    -- a FIN-WAIT-1 or CLOSING row whose SYN is unacknowledged was FIN-WAIT-1, CLOSING or
    -- SYN-RECEIVED (CLOSE after the SYN,ACK: the FIN goes at SND.UNA = ISS), sends with its
    -- congestion state kept, a SYN,ACK only at SND.NXT = ISS, and leaves SND.NXT at ISS only by
    -- sending no SYN
    (hfw1_keep : (row'.state = .FinWait1 ∨ row'.state = .Closing) → row'.send.una = row'.send.iss →
      (row.state = .FinWait1 ∨ row.state = .Closing ∨ row.state = .SynReceived) ∧
        row.send.una = row.send.iss ∧
        row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
        tx.seg.isInitialSyn = false ∧
        (tx.seg.isSyn = true → row.send.next = row.send.iss) ∧
        (row'.send.next = row'.send.iss → row.send.next = row.send.iss ∧ tx.seg.isSyn = false))
    (hrto : TcpLayerTopRowReads.RtoArmed row')
    (htimer_cursor : TcpLayerTopRowReads.TimeoutResendCursor row')
    -- the segment's SYN bit is the plan's (`outgoing_wire_facts`)
    (hsyn_bit : tx.seg.header.flags.syn = pl.flags.val.testBit 1)
    -- `plan_syn_received` (`TcpLayerTopRowReadsSynRecvMax.plan_synRecv_shape`): no text, and
    -- the SYN,ACK goes at ISS, only at SND.NXT = ISS, without FIN
    (hplan_sr : row.state = .SynReceived → pl.text = 0#u64 ∧
      ((((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        pl.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false))
    -- SEG.SEQ <= SND.MAX (`PlanFacts.seq_le_max`)
    (hseq_le : pl.seq.val ≤ row.incarnation.send.max.val)
    -- a FIN sent from SYN-RECEIVED moves the row to FIN-WAIT-1
    -- (`TcpLayerTopTimersBurstSent.sent_fin_leaves_synReceived`)
    (hleaves : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      row'.state ≠ .SynReceived)
    (hsyn_timers : TcpLayerTopRowReads.SynTimersQuiet row')
    -- a SYN,ACK sent clears the owed first SYN,ACK (`SentPost.first_syn_ack_eq`); the segment's
    -- ACK bit is the plan's (`outgoing_wire_facts`)
    (hfsa : row'.send_cold.first_syn_ack =
      if (pl.flags &&& arrive.ACK) ≠ 0#u8 ∧
          ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8 then
        conn.FirstSynAck.Gone
      else row.send_cold.first_syn_ack)
    (hack_bit : tx.seg.header.flags.ack = pl.flags.val.testBit 4) :
    RowReads deviceMtu row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hproto2 : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
    rw [appendOwn_proto]; rfl
  have hent2 : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hag2 : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hst_synRecv : row'.state = .SynReceived → row.state = .SynReceived := by
    intro h; change row'.incarnation.state = .SynReceived at h
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · rw [e] at h; cases h
  -- `plan_syn_received` on the cursor: a SYN,ACK goes only at SND.NXT = ISS and moves
  -- SND.NXT and SND.MAX past the ISS; any other segment of a SYN-RECEIVED row keeps both
  have hsynm : tx.seg.isSyn =
      (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) :=
    hsyn_bit.trans (synMask_testBit pl.flags).symm
  have hz : (0#u64 : U64).val = 0 := rfl
  have hsyn_next : row.state = .SynReceived → tx.seg.isSyn = true →
      row.send.next = row.send.iss := fun hsr hs =>
    ((hplan_sr hsr).2 (hsynm.symm.trans hs)).2.1
  have hsyn_after : row'.state = .SynReceived → tx.seg.isSyn = true →
      row'.send.iss.val < row'.send.max.val ∧ row'.send.next ≠ row'.send.iss := by
    intro hsr' hs
    have hm := hsynm.symm.trans hs
    obtain ⟨htext, hshape⟩ := hplan_sr (hst_synRecv hsr')
    obtain ⟨hseq, -, hfin0⟩ := hshape hm
    have hend := hcur.end_val
    simp only [hfin0, Bool.false_eq_true, ↓reduceIte, htext] at hend
    rw [ite_eq_left hm] at hend
    have hseqv := congrArg UScalar.val hseq
    have hne : end1 ≠ pl.seq := by
      intro e
      have := congrArg UScalar.val e
      omega
    constructor
    · show row'.incarnation.send.iss.val < row'.incarnation.send.max.val
      rw [hcur.max_val, hcore.send_iss_eq]
      omega
    · intro heq
      have hv : row'.incarnation.send.next.val = row'.incarnation.send.iss.val :=
        congrArg UScalar.val heq
      have hn := hcur.next_sent.past hne
      rw [hcore.send_iss_eq] at hv
      omega
  have hnosyn_keep : row'.state = .SynReceived → tx.seg.isSyn = false →
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max := by
    intro hsr' hs
    have hm := hsynm.symm.trans hs
    have htext := (hplan_sr (hst_synRecv hsr')).1
    have hfin0 : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      cases hf : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
      · rfl
      · exact absurd hsr' (hleaves hf)
    have hend := hcur.end_val
    simp only [hfin0, hm, Bool.false_eq_true, ↓reduceIte, htext] at hend
    have heq : end1 = pl.seq := UScalar.eq_of_val_eq (by omega)
    constructor
    · exact hcur.next_sent.stays heq
    · apply UScalar.eq_of_val_eq
      show row'.incarnation.send.max.val = row.incarnation.send.max.val
      rw [hcur.max_val]
      omega
  have hpo_eq_sr : passiveOpen (inc.proto ++ [.sent tx]) = passiveOpen inc.proto := by
    unfold passiveOpen
    rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
  have initial_eq_sr : row.state = .SynReceived →
      (ourSyns (inc.proto ++ [.sent tx])).any (·.isInitialSyn) =
        (ourSyns inc.proto).any (·.isInitialSyn) := by
    intro hsr
    have hnis := hno_init_syn_in_synRecv hsr
    rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append]
    cases hsyn : tx.seg.isSyn <;> simp [hsyn, hnis]
  have hca_eq_sr : row.state = .SynReceived →
      crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := fun hsr =>
    TcpProtoSpec.Progress.crossingAckSeen_snoc_sent _ tx (hno_init_syn_in_synRecv hsr)
  have hmss' : row'.congestion.mss = row.congestion.mss := by
    change row'.incarnation.congestion.mss = row.incarnation.congestion.mss
    rw [hcong]
  have hrec' : row'.congestion.recover = row.congestion.recover := by
    change row'.incarnation.congestion.recover = row.incarnation.congestion.recover
    rw [hcong]
  have hcwnd_le' : row'.congestion.cwnd.val ≤ row.congestion.cwnd.val := by
    change row'.incarnation.congestion.cwnd.val ≤ row.incarnation.congestion.cwnd.val
    rw [hcong]
    exact TcpEffect.sentHandshakeFields_cwnd_le _ _ _ _
  have hack_ne : ((pl.flags &&& arrive.ACK) != 0#u8) = pl.flags.val.testBit 4 :=
    testBit_and_mask_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
  -- a SYN,ACK that repeats one already sent leaves a window of at most one SMSS
  have hrepeat_le : tx.seg.isSynAck = true → row.send.iss.val < row.send.max.val →
      row.send_cold.first_syn_ack ≠ conn.FirstSynAck.Owed →
      row'.congestion.cwnd.val ≤ row.congestion.mss.val := by
    intro hsa hlt hprior
    have hs : tx.seg.header.flags.syn = true ∧ tx.seg.header.flags.ack = true := by
      simpa [Segment.isSynAck] using hsa
    have ack : (pl.flags &&& arrive.ACK) ≠ 0#u8 := by
      intro e
      have h1 : ((pl.flags &&& arrive.ACK) != 0#u8) = true := by
        rw [hack_ne, ← hack_bit]; exact hs.2
      rw [e] at h1; exact absurd h1 (by decide)
    have syn : (TcpEffect.sentSynFin pl &&& arrive.SYN) ≠ 0#u8 := by
      intro e
      have h1 : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
        rw [synMask_testBit, ← hsyn_bit]; exact hs.1
      unfold TcpEffect.sentSynFin at e
      rw [e] at h1; exact absurd h1 (by decide)
    have hseq := congrArg UScalar.val (hsyn_seq hs.1)
    have hlt' : row.incarnation.send.iss.val < row.incarnation.send.max.val := hlt
    have below : pl.seq < row.incarnation.send.max := by
      show pl.seq.val < row.incarnation.send.max.val
      omega
    change row'.incarnation.congestion.cwnd.val ≤ row.incarnation.congestion.mss.val
    rw [hcong]
    exact TcpEffect.sentHandshakeFields_retry row pl _ _ ack syn below hprior
  have hunacked_back : SynUnackedState row'.state → row'.send.una = row'.send.iss →
      SynUnackedState row.state ∧ row.send.una = row.send.iss ∧ tx.seg.isInitialSyn = false := by
    intro st hu
    refine ⟨?_, hcore.send_una_eq.symm.trans (hu.trans hcore.send_iss_eq), ?_⟩
    · rcases st with e | e | e
      · exact Or.inl (hst_synRecv e)
      · rcases (hfw1_keep (Or.inl e) hu).1 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · rcases (hfw1_keep (Or.inr e) hu).1 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
    · rcases st with e | e | e
      · exact hno_init_syn_in_synRecv (hst_synRecv e)
      · exact (hfw1_keep (Or.inl e) hu).2.2.2.1
      · exact (hfw1_keep (Or.inr e) hu).2.2.2.1
  have hfour_unacked : SynUnackedState row.state → HasFourTuple row.state := by
    intro st0
    rcases st0 with e | e | e <;> rw [e] <;> trivial
  -- a SYN,ACK on the log means the first SYN,ACK is no longer owed
  have hfirst_gone : SynUnackedState row.state → row.send.una = row.send.iss →
      (ourSyns inc.proto).any (·.isSynAck) = true →
      row.send_cold.first_syn_ack ≠ conn.FirstSynAck.Owed := by
    intro st0 hu0 prior owed
    have none := ((hrr0.first_syn_ack (hfour_unacked st0)).2 owed).2 st0 hu0
    rw [none] at prior
    cases prior
  refine TcpLayerTopRowReads.RowReads.of_states TcpLayerTopRowReads.allStates
    (TcpLayerTopRowReads.mem_allStates _) ?_
  states_rest
  case ka_off_probes => exact hka_off
  case tw_probes_zero => exact htw_pr
  case ecn_off_quiet =>
    intro hft' hoff'
    have hft0 : HasFourTuple row.state := by
      change HasFourTuple row'.incarnation.state at hft'
      change HasFourTuple row.incarnation.state
      rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
      · rw [← e]; exact hft'
      · rw [e]; trivial
      · rw [e]; trivial
      · rw [e]; trivial
    have hoff0 : row.agreed.ecn = .Off := by
      change row'.incarnation.agreed.ecn = .Off at hoff'; rw [hcore.agreed_eq] at hoff'; exact hoff'
    rw [hece_eq]; exact hrr0.ecn_off_quiet hft0 hoff0
  case ecn_may_mark =>
    intro hft' hnss' ready hon'
    rw [hproto2]
    exact hecn_mark hft' hnss' ready hon'
  case ecn_unrefused =>
    intro hsr' on
    rw [hproto2, TcpLayerEcnRefused.ecnRefused_snoc (TcpLayerTopTimersSendRfc.peerSyns_snoc_sent ..) rfl]
    exact hrr0.ecn_unrefused (hst_synRecv hsr') (congrArg (·.ecn) hcore.agreed_eq ▸ on)
  case tw_no_handoff => exact htw_ho
  case challenge_sync => exact fun hft' => by rw [hent2, hag2]; exact hchal hft'
  case syn_sent => exact hsyn_sent
  case probe_sync => exact hprobe_sync
  case crossing_taken =>
    intro hsr' hpo' hne'
    have hsr0 := hst_synRecv hsr'
    rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
    rw [hproto2, initial_eq_sr hsr0] at hpo'
    exact hrr0.crossing_taken hsr0 hpo' (by rw [← hcrossing_eq]; exact hne')
  case crossing_awaited =>
    intro hsr' hpo' haw'
    have hsr0 := hst_synRecv hsr'
    rw [hproto2, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, hca_eq_sr hsr0]
    rw [hproto2, hpo_eq_sr] at hpo'
    exact hrr0.crossing_awaited hsr0 hpo' (by rw [← hcrossing_eq]; exact haw')
  case unsent_wnd => exact hunsent_wnd
  case unsent_crossing =>
    intro hsr' hmi'
    have hmi0 : row.send.max = row.send.iss := by
      apply UScalar.eq_of_val_eq
      have h1 : row'.send.max.val = row'.send.iss.val := congrArg UScalar.val hmi'
      have h2 : row.send.max.val ≤ row'.send.max.val := by
        show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
      have h4 := congrArg UScalar.val hcore.send_iss_eq
      dsimp only [conn.Conn.send] at h1 h2 hiss_le_max ⊢
      omega
    rw [hcrossing_eq]; exact hrr0.unsent_crossing (hst_synRecv hsr') hmi0
  case awaited_syns =>
    intro hsr' hpo' haw'
    have hsr0 := hst_synRecv hsr'
    rw [hproto2] at hpo' ⊢
    have hpo0 : passiveOpen inc.proto = false := hpo_eq_sr ▸ hpo'
    obtain ⟨hpirs0, houri0⟩ := hrr0.awaited_syns hsr0 hpo0 (hcrossing_eq ▸ haw')
    refine ⟨fun theirs hth => ?_, hawaited_our hsr' hpo' haw' houri0⟩
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent] at hth
    have h1 := hpirs0 theirs hth
    show theirs.seg.header.seq = UInt32.ofNat row'.incarnation.recv.irs.val
    rw [hcore.recv_irs_eq]; exact h1
  case reopened_settled =>
    intro hsr' hftw'
    rw [hcrossing_eq]
    have hftw0 : row.reopen.from_tw = true := (hreopen_from_tw_sr hsr').symm.trans hftw'
    exact hrr0.reopened_settled (hst_synRecv hsr') hftw0
  case fin_ack_owed => exact hfin_ack
  case awaited_fresh => exact hawaited_fresh
  case synrecv_max => exact hsynrecv_max
  case awaited_open =>
    intro hsr' haw'
    obtain ⟨hlog, hshift⟩ := hrr0.awaited_open (hst_synRecv hsr') (hcrossing_eq ▸ haw')
    refine ⟨?_, ?_⟩
    · rw [hproto2]
      exact TcpLayerTopRowReads.awaitedLogOk_append [.sent tx] (by simp [rxs, Event.rx?]) hlog
    · change row'.incarnation.agreed.scaling = .Off →
        row'.incarnation.agreed.send_shift.val = 0
      rw [hcore.agreed_eq]
      exact hshift
  case awaited_quiet =>
    intro hsr'
    have hsr0 := hst_synRecv hsr'
    obtain ⟨hect, hece⟩ := hrr0.awaited_quiet hsr0
    refine ⟨?_, fun hpo' haw' => hece_eq.trans
      (hece (by rwa [hproto2, hpo_eq_sr] at hpo') (hcrossing_eq ▸ haw'))⟩
    unfold ectEver
    rw [hproto2, TcpLayerTopTimersSendRfc.txs_snoc_sent, List.any_append]
    simp [htx_no_ect_synRecv hsr0, ectEver] at hect ⊢
    exact hect
  case syn_unseen => exact hsyn_unseen
  case synack_head =>
    intro four ntw
    unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
    rw [hag2, hproto2]
    exact TcpLayerTopRowSynUnacked.head_snoc_sent
      (hrr0.synack_head (hfour_back four) (htw_back ntw)) (fun member => Or.inl (hfin_owed member))
  case shift_off => exact hshift_off
  case closing_no_text => exact hclosing_no_text
  case synack_ack =>
    intro st hu
    have four' : HasFourTuple row'.state := by rcases st with e | e | e <;> rw [e] <;> trivial
    have ntw' : row'.state ≠ .TimeWait := by
      rcases st with e | e | e <;> rw [e] <;> exact conn.State.noConfusion
    obtain ⟨st0, hu0, -⟩ := hunacked_back st hu
    refine ⟨fun hm ho => ?_, fun _ _ hsr' hack => ?_⟩
    · -- a first SYN,ACK still owed after a send would have survived a send with no SYN,ACK
      -- before it, which only a held retransmission's acknowledgment allows
      exfalso
      rw [hag2, hproto2] at hm
      have hnot : ¬ ((pl.flags &&& arrive.ACK) ≠ 0#u8 ∧
          ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) := by
        intro hc
        rw [ite_eq_left hc] at hfsa
        rw [hfsa] at ho
        cases ho
      rw [ite_eq_right hnot] at hfsa
      have none := ((hrr0.first_syn_ack (hfour_back four')).2 (hfsa.symm.trans ho)).2 st0 hu0
      have prior := TcpLayerTopRowSynUnacked.retained_synAck_has_prior hrst
        (hrr0.synack_head (hfour_back four') (htw_back ntw')) hm
      rw [none] at prior
      cases prior
    · rw [hsr_ack_clear hsr'] at hack
      cases hack
  case isn_chosen =>
    refine hrr0.isn_chosen.of_step (fun o m f => ⟨?_, ?_, (hcore.fresh_back o).symm.trans f⟩) hcore.isn_eq
      hcore.isn_chosen_at_eq (congrArg UScalar.val hcore.now_eq).ge (TcpLayerTopRowReads.created_of_append _ hent2)
    · change row'.incarnation.state = _ ∨ row'.incarnation.state = _ at o
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at o
      · exact o
      all_goals rcases o with o | o <;> cases o
    · apply UScalar.eq_of_val_eq
      have sent := hcur.max_val
      have same : row'.incarnation.send.max.val = row'.incarnation.send.iss.val := congrArg UScalar.val m
      rw [hcore.send_iss_eq] at same
      dsimp only [conn.Conn.send] at hiss_le_max ⊢
      omega
  case seat_reads => exact hseat
  case syn_recv_fresh =>
    intro hsr'
    have hsr0 := hst_synRecv hsr'
    have hmss := hmss'
    have hprev := hprev_keep hsr'
    have hrec := hrec'
    have h0 := hrr0.syn_recv_fresh hsr0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change row'.incarnation.congestion.mss = row'.incarnation.agreed.send_mss
      rw [hcore.agreed_eq]
      exact hmss.trans h0.mss_eq
    · change row'.incarnation.congestion.recovery ≠ .Fast
      rw [hcur.recovery]
      exact h0.not_fast
    · rw [hprev]; exact h0.prev_loss_zero
    · rw [hmss]; exact Nat.le_trans hcwnd_le' h0.iw_cap
    · rw [show row'.recv_cold = row.recv_cold from hcore.recv_cold_eq]; exact h0.early_far
    · intro hd
      have hd0 : row.isn ≠ conn.Isn.Due ∨ row.send.iss.val < row.send.max.val := by
        by_cases hlt : row.send.iss.val < row.send.max.val
        · exact Or.inr hlt
        · refine Or.inl (hseated hsr0 (UScalar.eq_of_val_eq ?_))
          have := hiss_le_max
          omega
      change row'.incarnation.congestion.recover = row'.incarnation.send.iss
      rw [hrec, hcore.send_iss_eq]
      exact h0.recover_iss hd0
  case rto_armed => exact hrto
  case syn_recv_lost =>
    intro hsr'
    -- RFC 5681 section 3.1: a second SYN,ACK goes only after the RTO pulled SND.NXT
    -- back to ISS, which the old row's `syn_recv_lost` reads as one SMSS
    have hsr0 := hst_synRecv hsr'
    have hmss := hmss'
    have old := hrr0.syn_recv_lost hsr0
    have hnis := hno_init_syn_in_synRecv hsr0
    rw [hproto2]
    cases hs : tx.seg.isSyn with
    | true =>
      have hsa : tx.seg.isSynAck = true := by
        unfold Segment.isSyn at hs
        unfold Segment.isInitialSyn at hnis
        unfold Segment.isSynAck
        rw [hs] at hnis ⊢
        simpa using hnis
      obtain ⟨hmax', hnext'⟩ := hsyn_after hsr' hs
      refine ⟨fun _ => hmax', fun hl => ?_⟩
      rw [hmss]
      rcases TcpLayerTopRowReads.synLost_snoc_sent_cases _ _ hnis hl with h | h
      · exact Nat.le_trans hcwnd_le' (old.2 h)
      · exact hrepeat_le hsa (old.1 h) (hfirst_gone (Or.inl hsr0) (hsr_una hsr0) h)
    | false =>
      have hours : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
        rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
        simp [hs]
      obtain ⟨hnext, hmax⟩ := hnosyn_keep hsr' hs
      have hiss : row'.send.iss = row.send.iss := hcore.send_iss_eq
      refine ⟨fun ha => ?_, fun hl => ?_⟩
      · rw [hours] at ha
        rw [hiss, hmax]
        exact old.1 ha
      · rw [hmss]
        rw [TcpLayerTopRowReads.synLost_snoc_sent _ _ hs] at hl
        exact Nat.le_trans hcwnd_le' (old.2 hl)
  case fw1_syn_cong =>
    intro hfw hu
    -- RFC 5681 section 3.1: as `syn_recv_lost`, a second SYN,ACK goes only at SND.NXT = ISS
    obtain ⟨hfw0, hu0, hpl, hnis, _, _⟩ := hfw1_keep hfw hu
    have st0 : SynUnackedState row.state := by
      rcases hfw0 with e | e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
    have hold : TcpLayerTopRowReads.SynUnackedCong row ∧
        (synLost inc.proto = true → row.congestion.cwnd.val ≤ row.congestion.mss.val) := by
      rcases hfw0 with e | e | e
      · exact hrr0.fw1_syn_cong (Or.inl e) hu0
      · exact hrr0.fw1_syn_cong (Or.inr e) hu0
      · have f := hrr0.syn_recv_fresh e
        exact ⟨⟨f.mss_eq, f.not_fast, f.prev_loss_zero, f.iw_cap⟩, (hrr0.syn_recv_lost e).2⟩
    obtain ⟨h0, hl0⟩ := hold
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hl => ?_⟩
    · rw [hmss']
      change row.incarnation.congestion.mss = row'.incarnation.agreed.send_mss
      rw [hcore.agreed_eq]
      exact h0.mss_eq
    · change row'.incarnation.congestion.recovery ≠ .Fast
      rw [hcur.recovery]
      exact h0.not_fast
    · rw [hpl]; exact h0.prev_loss_zero
    · rw [hmss']; exact Nat.le_trans hcwnd_le' h0.iw_cap
    · rw [hmss']
      rw [hproto2] at hl
      rcases TcpLayerTopRowReads.synLost_snoc_sent_cases _ _ hnis hl with h | h
      · exact Nat.le_trans hcwnd_le' (hl0 h)
      · cases hs : tx.seg.isSyn with
        | true =>
          have hsa : tx.seg.isSynAck = true := by
            unfold Segment.isSyn at hs
            unfold Segment.isInitialSyn at hnis
            unfold Segment.isSynAck
            rw [hs] at hnis ⊢
            simpa using hnis
          exact hrepeat_le hsa (hprior_max h) (hfirst_gone st0 hu0 h)
        | false =>
          rw [TcpLayerTopRowReads.synLost_snoc_sent _ _ hs] at hl
          exact Nat.le_trans hcwnd_le' (hl0 hl)
  case recv_fin_state => exact hrecv_fin_state
  case fin_past_iss => exact hfin_past_iss
  case fast_una_le => exact hfast_una_le
  case cwnd_le_largest => exact hcwnd_le
  case iss_guard => exact hiss_guard
  case isn_due_passive =>
    intro hsr' hmax' hdue'
    -- Sending keeps ISS, the ISS choice and how the row was opened; SND.MAX only grows,
    -- so a SYN-RECEIVED row at SND.MAX = ISS after the send was there before it.
    have hsr0 := hst_synRecv hsr'
    have hm' := hcur.max_val
    have hi' := congrArg UScalar.val hcore.send_iss_eq
    have h0 : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := hiss_le_max
    have h1 := congrArg UScalar.val hmax'
    change row'.incarnation.send.max.val = row'.incarnation.send.iss.val at h1
    have hmi : row.send.max = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.max.val = row.incarnation.send.iss.val
      omega
    have hdue0 : row.isn = .Due := by
      change row'.incarnation.isn = .Due at hdue'
      change row.incarnation.isn = .Due
      rw [← hcore.isn_eq]; exact hdue'
    have hop : row'.opened = row.opened := hcore.opened_eq
    rw [hop, hreopen_from_tw_sr hsr']
    exact hrr0.isn_due_passive hsr0 hmi hdue0
  case syn_sent_timeout => exact hsst
  case mss_pos => exact hmss_pos
  case fast_recover_lt_ru => exact hfast_recover_lt_ru
  case syn_recv_unheld =>
    intro hsr'
    -- Sending keeps the ECN hold.
    change row'.incarnation.ecn.timer_hold = false
    rw [hcore.ecn_hold_eq]
    exact hrr0.syn_recv_unheld (hst_synRecv hsr')
  case syn_timers_quiet => exact hsyn_timers
  case timer_resend_cursor => exact htimer_cursor
  case cwnd_floor => exact hcwnd_floor
  case first_syn_ack =>
    -- any segment sent answers the owed <SYN,ACK> (`owedStep`), and a <SYN,ACK> sent clears
    -- `first_syn_ack` (`Conn::sent`)
    intro four'
    refine ⟨fun st hu hlt => ?_, fun ho => ?_⟩
    · obtain ⟨st0, hu0, hnis⟩ := hunacked_back st hu
      rw [hproto2, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append]
      by_cases hc : (pl.flags &&& arrive.ACK) ≠ 0#u8 ∧
          ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8
      · -- the SYN,ACK itself went
        rw [ite_eq_left hc] at hfsa
        have h4 : pl.flags.val.testBit 4 = true := by
          rw [← hack_ne]; exact bne_iff_ne.mpr hc.1
        have h1 : pl.flags.val.testBit 1 = true := by
          rw [← synMask_testBit]; exact bne_iff_ne.mpr hc.2
        have hsyn1 : tx.seg.header.flags.syn = true := hsyn_bit.trans h1
        have hack1 : tx.seg.header.flags.ack = true := hack_bit.trans h4
        have hs : tx.seg.isSyn = true := hsyn1
        have hsa : tx.seg.isSynAck = true := by simp [Segment.isSynAck, hsyn1, hack1]
        rw [hfsa]
        simp [hs, hsa]
      · -- any other segment keeps the mark and adds no SYN,ACK to the log
        rw [ite_eq_right hc] at hfsa
        have hnsa : tx.seg.isSynAck = false := by
          cases h : tx.seg.isSynAck
          · rfl
          · exfalso
            apply hc
            have hs : tx.seg.header.flags.syn = true ∧ tx.seg.header.flags.ack = true := by
              simpa [Segment.isSynAck] using h
            refine ⟨fun e => ?_, fun e => ?_⟩
            · have h1 : ((pl.flags &&& arrive.ACK) != 0#u8) = true := by
                rw [hack_ne, ← hack_bit]; exact hs.2
              rw [e] at h1; exact absurd h1 (by decide)
            · have h1 : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
                rw [synMask_testBit, ← hsyn_bit]; exact hs.1
              rw [e] at h1; exact absurd h1 (by decide)
        have hsynF : tx.seg.isSyn = false := by
          cases hs : tx.seg.isSyn
          · rfl
          · exfalso
            have h1 : tx.seg.header.flags.syn = true := hs
            cases ha : tx.seg.header.flags.ack
            · have init : tx.seg.isInitialSyn = true := by simp [Segment.isInitialSyn, h1, ha]
              rw [init] at hnis; cases hnis
            · have both : tx.seg.isSynAck = true := by simp [Segment.isSynAck, h1, ha]
              rw [both] at hnsa; cases hnsa
        -- SND.MAX was already past ISS: at SND.MAX = ISS only the SYN,ACK occupies sequence space
        have hlt0 : row.send.iss.val < row.send.max.val := by
          have hlt1 : row'.incarnation.send.iss.val < row'.incarnation.send.max.val := hlt
          have hle0 : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := hiss_le_max
          have hb1 : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := hbounds.1
          have hb2 : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hbounds.2
          show row.incarnation.send.iss.val < row.incarnation.send.max.val
          by_contra hge
          have hni : row.send.next = row.send.iss := by
            apply UScalar.eq_of_val_eq
            show row.incarnation.send.next.val = row.incarnation.send.iss.val
            omega
          rcases hsyn_first st0 hni with hs | he
          · rw [hsynF] at hs; cases hs
          · have hm := hcur.max_val
            have hi := congrArg UScalar.val hcore.send_iss_eq
            have he' := congrArg UScalar.val he
            omega
        rw [hfsa, (hrr0.first_syn_ack (hfour_back four')).1 st0 hu0 hlt0]
        simp [hsynF]
    · have hnot : ¬ ((pl.flags &&& arrive.ACK) ≠ 0#u8 ∧
          ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) := by
        intro hc
        rw [ite_eq_left hc] at hfsa
        rw [hfsa] at ho
        cases ho
      rw [ite_eq_right hnot] at hfsa
      have hnsa : tx.seg.isSynAck = false := by
        cases h : tx.seg.isSynAck
        · rfl
        · exfalso
          apply hnot
          have hs : tx.seg.header.flags.syn = true ∧ tx.seg.header.flags.ack = true := by
            simpa [Segment.isSynAck] using h
          have hack_ne : ((pl.flags &&& arrive.ACK) != 0#u8) = pl.flags.val.testBit 4 :=
            testBit_and_mask_ne_zero pl.flags arrive.ACK 4 (by simp [arrive.ACK_eq])
          refine ⟨fun e => ?_, fun e => ?_⟩
          · have h1 : ((pl.flags &&& arrive.ACK) != 0#u8) = true := by
              rw [hack_ne, ← hack_bit]; exact hs.2
            rw [e] at h1; exact absurd h1 (by decide)
          · have h1 : (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
              rw [synMask_testBit, ← hsyn_bit]; exact hs.1
            rw [e] at h1; exact absurd h1 (by decide)
      obtain ⟨hns, hsyns⟩ := (hrr0.first_syn_ack (hfour_back four')).2 (hfsa.symm.trans ho)
      refine ⟨fun e => hns ?_, fun st hu => ?_⟩
      · -- sending moves the state only to FIN-WAIT-1 or LAST-ACK
        change row'.incarnation.state = .SynSent at e
        change row.incarnation.state = .SynSent
        rcases hcore.state_step with e1 | ⟨_, e1⟩ | ⟨_, e1⟩ | ⟨_, e1⟩
        · exact e1.symm.trans e
        all_goals (rw [e1] at e; cases e)
      · have hu0 : row.send.una = row.send.iss :=
          hcore.send_una_eq.symm.trans (hu.trans hcore.send_iss_eq)
        have st0 : SynUnackedState row.state := by
          rcases st with e | e | e
          · exact Or.inl (hst_synRecv e)
          · rcases (hfw1_keep (Or.inl e) hu).1 with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
          · rcases (hfw1_keep (Or.inr e) hu).1 with h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl h
        rw [hproto2, TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append, hsyns st0 hu0]
        cases hs : tx.seg.isSyn <;> simp [hnsa]
  case closing_tw_early =>
    -- sending keeps the out-of-order runs, and enters neither CLOSING nor TIME-WAIT
    intro st'
    change row'.early.len = 0#usize
    rw [hcore.early_eq]
    refine hrr0.closing_tw_early ?_
    change row'.incarnation.state = .Closing ∨ row'.incarnation.state = .TimeWait at st'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · rw [e] at st'; exact st'
    all_goals (rw [e] at st'; rcases st' with h | h <;> cases h)

end OwedCongSendRulesAndRowReads

#print axioms options_wire_facts
#print axioms outgoing_wire_facts
#print axioms write_wire_facts
#print axioms syn_sent_syns_after_emit
#print axioms cong_sync_preserved_after_emit
#print axioms rowReads_after_emit_of_core

end TcpLayerTopTimersRowEmitActive
