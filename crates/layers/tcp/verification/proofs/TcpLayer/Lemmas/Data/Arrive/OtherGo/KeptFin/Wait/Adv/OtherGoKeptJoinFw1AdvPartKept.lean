import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Adv.OtherGoKeptJoinFw1AdvPartKept.ProcRowOk

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf other_go_procOut_of_procRowOk
  KeptJoinFw1QuietSlice)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_bare_snd_sync peerFin_go_acks_new
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState
  takesText_recv_fin close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitSync (ack_go_fin_una kept_join_recv_fw_open
  kept_join_state_sync_fw_open)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTimers (kept_join_timers_fw kept_join_ring_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTs (kept_join_ts_sync_fw)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitAdv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}


/-- **The advancing half of the FIN-WAIT-1 kept-join arm of `other_go`** (`KeptJoinFw1QuietSlice`
with SEG.ACK past SND.UNA): the `ProcOut` of the receive, from the ACK stage's reaction (the SACK
entry: `adv_entry_reaction_ok_any`; fast recovery: `adv_fast_reaction_ok_any`; an ECN-Echo cut:
`adv_cut_reaction_ok_any`, the log not in LAST-ACK after the receive; otherwise
`adv_open_reaction_ok_any`), its step (`peerFin_est_bare_adv_reaction_step`),
`fw1_kept_adv_procRowOk` and `other_go_procOut_of_procRowOk`: no queued position, the urgent
report `urgentReport c c' sg` (RFC 9293 section 3.10.7.4, sixth check), the row in CLOSING or
TIME-WAIT. -/
theorem otherGoKeptJoinFw1AdvPart_kept : OtherGoKeptStepOf cookieKey deviceMtu
    (fun M Bf Rn Rw Ow mem laws c c2 c' arv sg ack =>
      @KeptJoinFw1QuietSlice M Bf Rn Rw Ow mem laws c c2 c' arv sg ack ∧
        c.send.una.val < ack.val)
    (fun _ _ => TcpLayerTopDataArriveQuietResidual.KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hsl
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsackArg hclk _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hslice, hadv⟩ := hsl
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hfw1 : c.state = .FinWait1 := hslice.1
  have hiu : c.send.iss.val < c.send.una.val := hslice.2.1
  have htext : KeptJoinTextFw laws c arv sg := hslice.2.2
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.records.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg := fw1_adv_textAckKept hfw1 hiu hlift hadv
  have hflight := close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inr hfw1))
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  obtain ⟨htk, hmove, -, -, -, -, -, -, hrepU, -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  have hst_or : c'.state = .Closing ∨ c'.state = .TimeWait := by
    rcases hmove with ⟨-, -, e, -⟩ | ⟨-, e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hft' : HasFourTuple c'.state := by rcases hst_or with h0 | h0 <;> rw [h0] <;> trivial
  have hnss' : c'.state ≠ .SynSent := by
    rcases hst_or with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)
  -- the log after the receive is CLOSING or TIME-WAIT, never LAST-ACK
  have hlast : lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
    have hpeer : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = true := by
      obtain ⟨-, r1, -⟩ := kept_join_recv_fw_open (l := l) (bts := bts) (m := m)
        (rest := []) (es := []) (ceHonored := ce && ecnOn c) (samp := sampOf (runsLaw laws) c sg.stamps ack tv)
        (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
        (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack)
        (hfin := hfin) (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin)
        (hes := fun _ h => by cases h) (hslice := htext)
      obtain ⟨_, -, -, -, -, hpf, -⟩ := r1 hft' hnss'
      have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
        rw [proto_procInc inc x m []]; exact List.append_nil _
      have hrfin' : c'.recv.fin = true := by
        obtain ⟨-, -, -, hrf, -⟩ :=
          kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
        exact hrf
      rw [hp1, hrfin'] at hpf
      exact hpf
    obtain ⟨-, hss, -⟩ := kept_join_state_sync_fw_open (bts := bts) (ack := ack)
      (hR := hR) (hRows := hRows) (hslot := hslot) (hcs_nm := hcs_nm) (hmatch0 := hmatch0)
      (env := env) (hseg := hseg) (hbytes := hbytes) (hrst := hrst) (hsyn := hsyn) (hack := hack)
      (hfin := hfin) (hgo := hgo) (hrun := hrun) (hlift := hlift) (hkf1 := hkf1) (hrfin := hrfin)
      (hslice := htext) (ceHonored := ce && ecnOn c) (samp := sampOf (runsLaw laws) c sg.stamps ack tv)
      (hpeer := hpeer)
    have h0 := hss.2.2.1
    rcases hst_or with e | e <;> rw [e] at h0 <;> exact h0
  have hpins := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val))
  have hreact : AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed
      (entries inc.log) x m (rttOf (runsLaw laws) c sg.stamps ack tv) u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
    by_cases hent : advEntered c c2 ack
    · obtain ⟨hcg, hcr, -⟩ := hpins.2.2.1 hent
      rw [hcg hadv, hcr]
      exact TcpLayerTopCloseArriveClosingGoEntry.adv_entry_reaction_ok_any hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htk.send hiu hlift
        hadv htv hent
    obtain ⟨hcg, hcr, -⟩ := hpins.2.1 hadv hent
    rw [hcg, hcr]
    by_cases hf : c.congestion.recovery = .Fast
    · rw [decide_eq_false (TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf)]
      exact TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htk.congestion
        htk.send hiu hlift hadv htv hf hent
    by_cases hcut : eceCut c sg
    · exact TcpLayerTopDataArriveOtherGoEceCut.adv_cut_reaction_ok_any u hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htk.congestion
        htk.send hiu hlift hadv htv hf hent hcut hlast
    rw [decide_eq_false hcut]
    exact TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any u hrel hR hRows hslot
      hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo htk.congestion
      htk.send hiu hlift hadv htv hf hent hcut
  have hstep : ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val) :=
    peerFin_est_bare_adv_reaction_step (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (q := [])
      (optUrg := u) hR hcs_nm hmatch0 hrec env (Or.inr (Or.inl hfw1)) hiu hseg hsyn hack hgo hlift
      hadv hack_le htk.send htk.congestion hft' hrep hsackArg
      (fun at' h0 => (hflight at' h0).2) htime
      (by simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf (runsLaw laws) c sg.stamps ack tv) none none [])
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
  have hurg_ok : ∀ n, u = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length := by
    exact (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw1]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)).1
  have hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, u = some n ∧ n = uOff - (receivedStream (entries inc.log)).length := by
    exact (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw1]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)).2
  have hsome : ∀ n, u = some n → TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n := by
    intro n hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n := hn0
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
    cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [ht] at hn; cases hn
    · simp only [ht, ↓reduceIte, Option.some.injEq] at hn
      obtain ⟨e1, -⟩ := hrepU.1 ht
      exact TcpLayerTopDataGeneralGo.UrgentSet.of_reports e1 hn
  have hnone' : u = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c := by
    intro hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none := hn0
    have hrep' : c'.reports = c.reports := by
      unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
      cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
      · exact hrepU.2 ht
      · simp only [ht, ↓reduceIte, reduceCtorEq] at hn
    unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩
  obtain ⟨hst', hok, hestR⟩ := fw1_kept_adv_procRowOk (s' := s') hrel hR hRows hNB hDue hslot
    hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc
    hrr hrst hsyn hack hfin hact hgo hrun hlift htv hbts hslice hadv hclk hurg_ok hurg_new hreact
    hstep
  subst hbts
  exact ⟨ce && ecnOn c, [], sampOf (runsLaw laws) c sg.stamps ack tv, _, _, u,
    other_go_procOut_of_procRowOk (hloss :=
      TcpLayerTopCloseArrivePeerFinResidual.pinReaction_loss_una c c2 c' ack sg c.now.val) [] u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg)
      (pinReaction c c2 c' ack sg c.now.val)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun _ hu => absurd (congrArg UScalar.val hu) (by omega))
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      hurg_ok hurg_new hreact (fun e he => (hpins.1 e he).1) hstep
      hnone' hsome hok hft' hestR⟩

end TcpLayerTopDataArriveOtherGoKeptFinWaitAdv
