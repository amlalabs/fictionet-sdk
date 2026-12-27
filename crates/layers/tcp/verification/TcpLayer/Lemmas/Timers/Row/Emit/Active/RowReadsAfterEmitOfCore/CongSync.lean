import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore.WireAndSyn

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

/-- **`RowMatchesInc.cong_sync` preservation** across `Layer.emit`
(covers all 11 conjuncts of `cong_sync`, including `congestionNow`, `mss` bounds, `dupAcks`,
`recovery`/`inRecovery`, `lossEpisode` + `RoundLast`/`RoundSync`, `rtoRecoveryPoint`,
`rx_ack_window`, `rowPreviousLoss`, `rowAvoidanceHistory`, and `rowRepairHistory`). -/
theorem cong_sync_preserved_after_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {pl : output.Plan} {tx : Tx} {more : SendMore} {end1 : U64}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row pl row' end1)
    (hcong_eq : row'.congestion = row.congestion)
    (hprev_loss_step : established inc.agreed inc.proto = true →
      rowPreviousLoss row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hprior_occ_lt_max : established inc.agreed inc.proto = true → ∀ i s n, i < (entries inc.log).length →
      (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      ∀ y, row.send.una.val ≤ y → y < row'.send.max.val →
        occupies s.seg (UInt32.ofNat y) = true →
        (∀ k, i < k → k ≤ (entries inc.log).length →
          outstanding (sndState inc.agreed (proj ((entries inc.log).take k))) (UInt32.ofNat y) = true) →
        y < row.send.max.val)
    (hround_step : established inc.agreed inc.proto = true →
      ∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
        row'.send_cold.loss_flight = row.send_cold.loss_flight ∧
        row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget ∧
        (row'.send_cold.ep_seg_sent.val > 0 →
          row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast inc.agreed (entries inc.log ++ [.sent tx more])
            row'.send_cold.ep_last_seq.val) ∧
        RoundSync inc.agreed (entries inc.log ++ [.sent tx more]) ep
          row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state → established inc2.agreed inc2.proto = true →
      (∃ c, congestionNow (entries inc2.log) = some c ∧
        c.cwnd = row'.congestion.cwnd.val ∧
        c.ssthresh = row'.congestion.ssthresh.val ∧
        c.smss = row'.congestion.mss.val) ∧
      row'.agreed.send_mss.val ≤ row'.congestion.mss.val ∧
      row'.congestion.mss.val ≤
        min inc2.agreed.sendMss (TcpEffect.deviceMss row'.ends.network deviceMtu).val -
          (match row'.agreed.stamps with | .On => 12 | .Off => 0) ∧
      (row'.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks inc2.agreed (entries inc2.log) ≥ 3) ∧
      (row'.congestion.duplicate_acks.val < 3 →
        row'.congestion.duplicate_acks.val = dupAcks inc2.agreed (entries inc2.log)) ∧
      (row'.congestion.recovery = .Fast ↔
        (inRecovery inc2.agreed (entries inc2.log) = true ∨
         (lossEpisode inc2.agreed (entries inc2.log)).1.isSome = true)) ∧
      (inRecovery inc2.agreed (entries inc2.log) = true →
        (lossEpisode inc2.agreed (entries inc2.log)).1.isSome = true) ∧
      (∀ ep, (lossEpisode inc2.agreed (entries inc2.log)).1 = some ep →
        ep.recover = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        ep.flight = row'.send_cold.loss_flight.val ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val ∧
        row'.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
        (row'.send_cold.ep_seg_sent.val > 0 → row'.send_cold.ep_last_seq.val < row'.send.max.val ∧
          RoundLast inc2.agreed (entries inc2.log) row'.send_cold.ep_last_seq.val) ∧
        RoundSync inc2.agreed (entries inc2.log) ep row'.send.una.val row'.send.max.val
          row'.send_cold.ep_seg_sent.val row'.send_cold.ep_seg_budget.val) ∧
      ((rtoRecoveryPoint inc2.agreed (entries inc2.log) ≠ none →
          row'.send.una.val ≤ row'.congestion.recover.val + 1) ∧
        (∀ rp, rtoRecoveryPoint inc2.agreed (entries inc2.log) = some rp →
          rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
          row'.congestion.recover.val + 1 ≤ row'.send.max.val)) ∧
      (row'.has_rx_ack_window = true ↔
        ((rxs inc2.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
      (∀ r, ((rxs inc2.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
        row'.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
      rowCongestionHistory row' inc2 := by
  intro inc2 _ hest'
  have hent2 : entries inc2.log = entries inc.log ++ [.sent tx more] := by
    rw [appendOwn_entries]; rfl
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag2 : inc2.agreed = inc.agreed := rfl
  have hest0 : established inc.agreed inc.proto = true := by
    rw [hproto2, hag2, TcpLayerTopTimersSendRfc.established_snoc_sent] at hest'; exact hest'
  obtain ⟨hc0, hm1, hm2, hd1, hd2, hrec1, hrec2, hep0, hrto0, hrx1, hrx2, hhist0⟩ :=
    hrm0.cong_sync hft hest0
  have hcn_eq : congestionNow (entries inc.log ++ [.sent tx more]) = congestionNow (entries inc.log) := by
    unfold congestionNow; simp [List.filterMap_append]
  have hdup_eq : dupAcks inc.agreed (entries inc.log ++ [.sent tx more]) = dupAcks inc.agreed (entries inc.log) := by
    unfold dupAcks
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hir_eq : inRecovery inc.agreed (entries inc.log ++ [.sent tx more]) = inRecovery inc.agreed (entries inc.log) := by
    unfold inRecovery
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hle1_eq : (lossEpisode inc.agreed (entries inc.log ++ [.sent tx more])).1 =
      (lossEpisode inc.agreed (entries inc.log)).1 := by
    unfold lossEpisode
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ (none, none) (prefixes (entries inc.log)) = acc
    obtain ⟨a1, a2⟩ := acc
    cases a1 with
    | some ep => rfl
    | none =>
      cases a2 with
      | none => rfl
      | some w => dsimp only; split <;> [split <;> rfl; rfl]
  have hrto_eq : rtoRecoveryPoint inc.agreed (entries inc.log ++ [.sent tx more]) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hmax_mono : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val; rw [hcur.max_val]; omega
  have hag_eq : row'.agreed = row.agreed := hcore.agreed_eq
  have hends_eq : row'.ends = row.ends := hcore.ends_eq
  have hhas_rx : row'.has_rx_ack_window = row.has_rx_ack_window := hcore.has_rx_ack_window_eq
  have hlast_rx : row'.last_rx_ack_window = row.last_rx_ack_window := hcore.last_rx_ack_window_eq
  -- `rowAvoidanceHistory` and `rowRepairHistory`: appending `.sent tx more` adds 0 to `caSum`/`gSum`!
  have havoid' : rowAvoidanceHistory row' inc2 := by
    unfold rowAvoidanceHistory
    rw [hent2, hag2, hcong_eq, huna']
    dsimp only
    intro i s n hi hget hss y hy1 hy2 hocc hstay
    have hlenA : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
    have hz : ∀ k, (entries inc.log).length ≤ k → k < (entries inc.log).length + 1 →
        (match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = 0 := by
      intro k hk1 hk2
      have hk_eq : k = (entries inc.log).length := by omega
      subst hk_eq; simp
    by_cases hiL : i < (entries inc.log).length
    · rw [List.getElem?_append_left hiL] at hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hss
      by_cases hy_old : y < row.send.max.val
      · obtain ⟨o1, o2⟩ := hhist0.2.1 i s n hiL hget hss y hy1 hy_old hocc (stay_of_prefix (by simp) hstay)
        let F : Nat → Nat := fun k =>
          match (entries inc.log ++ [Entry.sent tx more])[k]?,
              congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0
        let G : Nat → Nat := fun k =>
          match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log).take k) = false ∧
                pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0
        have heq := repairHist_sum_append (entries inc.log).length 1 i F G
          (fun k hk => by
            dsimp only [F, G]
            rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
            cases (entries inc.log)[k]? with
            | none => rfl
            | some e => cases e <;> cases congestionNow ((entries inc.log).take k) <;> rfl)
          hz
        have hM := repairHist_maxSmss_append (entries inc.log) [Entry.sent tx more] i
        rw [hlenA] at hM ⊢
        change (row.congestion.round_end.val ≤ y →
            (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
          (y < row.congestion.round_end.val →
            (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
              maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) i ((entries inc.log).length + 1 - 1))
        rw [heq]
        exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
      · exact absurd (hprior_occ_lt_max hest0 i s n hiL hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)) hy_old
    · have hi_eq : i = (entries inc.log).length := by simp at hi; omega
      subst hi_eq
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false ∧
              pc.ssthresh ≤ pc.cwnd ∧ caGrowth inc.agreed ((entries inc.log ++ [Entry.sent tx more]).take k) = true
          then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      rw [hlenA]
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) (entries inc.log).length ((entries inc.log).length + 1 - 1))
      rw [repairHist_sum_append (entries inc.log).length 1 (entries inc.log).length F F (fun _ _ => rfl) hz]
      have hnil : (List.range (entries inc.log).length).filter
          (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length - 1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun k hk => by rw [List.mem_range] at hk; simp; omega)
      rw [hnil]
      exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hprev_loss_step hest0, havoid', ?_⟩⟩
  · rw [hent2, hcn_eq, hcong_eq]; exact hc0
  · rw [hag_eq, hcong_eq]; exact hm1
  · rw [hag_eq, hcong_eq, hends_eq, hag2]; exact hm2
  · rw [hent2, hag2, hdup_eq, hcong_eq]; exact hd1
  · rw [hent2, hag2, hdup_eq, hcong_eq]; exact hd2
  · rw [hent2, hag2, hir_eq, hle1_eq, hcong_eq]; exact hrec1
  · rw [hent2, hag2, hir_eq, hle1_eq]; exact hrec2
  · intro ep hep
    rw [hent2, hag2, hle1_eq] at hep
    obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := hep0 ep hep
    obtain ⟨hlf, hbud, hrl, hrs⟩ := hround_step hest0 ep hep
    rw [huna', hbud] at hrs
    rw [hent2, hag2, hcong_eq, hlf, hbud, huna']
    exact ⟨h1, h2, h3, Nat.le_trans h4 hmax_mono, h5, hrl, hrs⟩
  · rw [hent2, hag2, hrto_eq, hcong_eq, huna']
    exact ⟨hrto0.1, fun rp hrp => ⟨(hrto0.2 rp hrp).1, Nat.le_trans (hrto0.2 rp hrp).2 hmax_mono⟩⟩
  · rw [hproto2, TcpLayerTopTimersSendRfc.rxs_snoc_sent, hhas_rx]; exact hrx1
  · rw [hproto2, TcpLayerTopTimersSendRfc.rxs_snoc_sent, hlast_rx]; exact hrx2
  · unfold rowRepairHistory
    rw [hent2, hag2, hcong_eq, huna']
    dsimp only
    intro i x0 m0 hi hget hrep hprem
    have hiL : i < (entries inc.log).length := by
      by_contra hge
      have hi_eq : i = (entries inc.log).length := by simp at hi; omega
      subst hi_eq
      simp at hget
    rw [List.getElem?_append_left hiL] at hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hiL)] at hrep
    have hprem0 : ∀ k, i < k → k < (entries inc.log).length → ∀ e', (entries inc.log)[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd (entries inc.log) i ≤ k →
             ∀ pc', congestionNow ((entries inc.log).take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True) := by
      intro k hk1 hk2 e' hge
      have h := hprem k hk1 (by simp; omega) e' (by rw [List.getElem?_append_left hk2]; exact hge)
      cases e' <;> try exact h
      intro hre' pc' hpc'
      have hre_eq : reactionEnd (entries inc.log ++ [Entry.sent tx more]) i = reactionEnd (entries inc.log) i := by
        unfold reactionEnd; dsimp only
        have hlt_len : i + 1 ≤ (entries inc.log).length := by omega
        rw [List.drop_append_of_le_length hlt_len, List.takeWhile_append]
        split
        · rename_i htw_eq; simp [Entry.isReaction]; rw [List.length_drop] at htw_eq; exact htw_eq.symm
        · rfl
      exact h (by rw [hre_eq]; exact hre') pc'
        (by rw [List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hpc')
    obtain ⟨hss0, hsum0⟩ := hhist0.2.2 i x0 m0 hiL hget hrep hprem0
    have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
      constructor
      · intro h; rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact e.symm.trans h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
        · change row'.incarnation.state = .TimeWait at h; rw [e] at h; cases h
      · intro h
        have h' : row.incarnation.state = .TimeWait := h
        rcases hcore.state_step with e | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
        · exact e.trans h'
        · rw [h'] at e; cases e
        · rw [h'] at e; cases e
        · rw [h'] at e; cases e
    refine ⟨fun hntw => hss0 (fun h => hntw (htw_iff.mpr h)), ?_⟩
    intro i' s n hii' hi' hget2 hss2 y hy1 hy2 hocc hstay
    have hlenA : (entries inc.log ++ [Entry.sent tx more]).length = (entries inc.log).length + 1 := by simp
    have hz : ∀ k, (entries inc.log).length ≤ k → k < (entries inc.log).length + 1 →
        (match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
          | some (.congestion _ c), some pc =>
            if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
          | _, _ => 0) = 0 := by
      intro k hk1 hk2
      have hk_eq : k = (entries inc.log).length := by omega
      subst hk_eq; simp
    by_cases hi'L : i' < (entries inc.log).length
    · rw [List.getElem?_append_left hi'L] at hget2
      rw [List.take_append_of_le_length (Nat.le_of_lt hi'L)] at hss2
      have hy_old := hprior_occ_lt_max hest0 i' s n hi'L hget2 hss2 y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
      obtain ⟨o1, o2⟩ := hsum0 i' s n hii' hi'L hget2 hss2 y hy1 hy_old hocc (stay_of_prefix (by simp) hstay)
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      let G : Nat → Nat := fun k =>
        match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      have heq := repairHist_sum_append (entries inc.log).length 1 i' F G
        (fun k hk => by
          dsimp only [F, G]
          rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
          cases (entries inc.log)[k]? with
          | none => rfl
          | some e => cases e <;> cases congestionNow ((entries inc.log).take k) <;> rfl)
        hz
      have hM := repairHist_maxSmss_append (entries inc.log) [Entry.sent tx more] i'
      rw [hlenA] at hM ⊢
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i' < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter (fun k => decide (i' < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) i' ((entries inc.log).length + 1 - 1))
      rw [heq]
      exact ⟨o1, fun h => Nat.le_trans (o2 h) hM⟩
    · have hi'_eq : i' = (entries inc.log).length := by simp at hi'; omega
      subst hi'_eq
      let F : Nat → Nat := fun k =>
        match (entries inc.log ++ [Entry.sent tx more])[k]?,
            congestionNow ((entries inc.log ++ [Entry.sent tx more]).take k) with
        | some (Entry.congestion _ c), some pc =>
          if cubicOn ((entries inc.log ++ [Entry.sent tx more]).take k) = false then c.cwnd - pc.cwnd else 0
        | _, _ => 0
      rw [hlenA]
      change (row.congestion.round_end.val ≤ y →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum = 0) ∧
        (y < row.congestion.round_end.val →
          (((List.range ((entries inc.log).length + 1)).filter
            (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length + 1 - 1))).map F).sum ≤
            maxSmssInRange (entries inc.log ++ [Entry.sent tx more]) (entries inc.log).length ((entries inc.log).length + 1 - 1))
      rw [repairHist_sum_append (entries inc.log).length 1 (entries inc.log).length F F (fun _ _ => rfl) hz]
      have hnil : (List.range (entries inc.log).length).filter
          (fun k => decide ((entries inc.log).length < k ∧ k ≤ (entries inc.log).length - 1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun k hk => by rw [List.mem_range] at hk; simp; omega)
      rw [hnil]
      exact ⟨fun _ => rfl, fun _ => Nat.zero_le _⟩


end OwedCongSendRulesAndRowReads

end TcpLayerTopTimersRowEmitActive
