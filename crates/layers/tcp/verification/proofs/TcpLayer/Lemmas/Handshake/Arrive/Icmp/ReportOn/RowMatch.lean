import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Proto
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.WindowProbesNonTxRx
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Log.ReleasedIn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopRecoverable

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

theorem arrive_icmp_report_on_row_match
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l es : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {msg : fictionet_interface_datagrams.IcmpMessage} {v6 : Bool}
    {inc : Inc Msg} {t : Nat} {ie : IcmpError Msg} {rep : Report}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hiss_eq : (sndState inc.agreed inc.proto).iss = some (UInt32.ofNat row.send.iss.val))
    (huna_eq : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt_eq : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.icmp t ie, .report t rep]) inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l))
    (haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ es)) = awaitsAt n (toHostLog l)) :
    let row' : conn.Conn Bf Rn :=
      { row with
        changed := true, incarnation.soft_error := some msg,
        reports := { row.reports with
          icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
          pending := true } }
    let x1 : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
    let x2 : Tagged Msg := ⟨none, none, .entry (.report t rep)⟩
    let inc' : Inc Msg := { inc with own := inc.own ++ [x1.ev, x2.ev] }
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' inc' := by
  intro row' x1 x2 inc'
  let nm : Nat := slotRecordId at_ row
  have hf_i := (hrows.slot_wf at_ row hslot).connected hft
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.icmp t ie, .report t rep] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.icmp t ie), .entry (.report t rep)])) = _
    rw [← List.append_assoc, entries_append2_icmp_report]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_ent, proj_append2_icmp_report]
  refine TcpLayerTopFrame.rowMatchesInc_frame hrm
    (TcpLayerTopFrame.rowBounds_of_rowsInv hrows hslot) []
    (fun p _ => by
      cases p <;> first | exact ⟨rfl, id⟩ | repeat' constructor)
    (.pfx :: .windowProbes :: TcpLayerTopFrame.protoKept) (fun o ho => by
      rcases List.mem_cons.mp ho with rfl | ho
      · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
        exact ⟨_, TcpLayerTopFrame.appendOwn_entries _ _⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
        have hent : entries (TcpLayerTopFrame.Inc.appendOwn inc [x1.ev, x2.ev]).log =
            entries inc.log ++ [.icmp t ie] ++ [.report t rep] := by
          rw [TcpLayerTopFrame.appendOwn_entries, List.append_assoc]; rfl
        have nonIcmp : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.icmp t ie : Entry Msg) :=
          ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun⟩
        have nonReport : TcpLayerTopTimersUserTimeout.IsNonWireTxRx (Entry.report t rep : Entry Msg) :=
          ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun⟩
        have p1 : proj (entries inc.log ++ [.icmp t ie]) = proj (entries inc.log) :=
          proj_snoc_icmp _ t ie
        have p2 : proj (entries inc.log ++ [.icmp t ie] ++ [.report t rep]) =
            proj (entries inc.log ++ [.icmp t ie]) := by
          unfold proj; rw [List.filterMap_append]; exact List.append_nil _
        have r1 : reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) =
            reportsOn tcpEndpointConfig (entries inc.log) := by
          simp only [reportsOn, lastCall_snoc_icmp]
        have r2 : reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie] ++ [.report t rep]) =
            reportsOn tcpEndpointConfig (entries inc.log ++ [.icmp t ie]) := by
          simp only [reportsOn, List.append_assoc, List.singleton_append,
            lastCall_append2_icmp_report, lastCall_snoc_icmp]
        intro _ _ _ _ _ _ _ _ row old
        dsimp only [TcpLayerTopFrame.Fld.holds] at old ⊢
        simp only [TcpLayerTopFrame.appendOwn_agreed, hent]
        exact TcpLayerTopFrame.windowProbes_snoc_nonTxRx nonReport trivial r2
          (TcpLayerTopFrame.windowProbes_snoc_nonTxRx nonIcmp trivial r1 old)
      · exact TcpLayerTopFrame.protoKept_kept rfl o ho) ?_
  frame_rest
  case in_names =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .in_names
    exact (hnames_iff nm).mpr hrm.in_names
  case not_ended =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .not_ended
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc'_proto]; exact hrm.not_ended
  case not_awaiting_rst =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .not_awaiting_rst
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc'_proto]; exact hrm.not_awaiting_rst
  case not_pending_abort =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .not_pending_abort
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc'_proto]; exact hrm.not_pending_abort
  case no_abort_call =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .no_abort_call
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc'_ent, any_abortCall_append2_icmp_report]; exact hrm.no_abort_call
  case no_pending_obl =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .no_pending_obl
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc'_ent]; exact (by exact_flag hno')
  case listening_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .listening_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hinc'_ent, listening_append2_icmp_report]; exact hrm.listening_eq
  case passive_binding_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .passive_binding_sync
    have hl : HostForm.listens inc'.log = HostForm.listens inc.log := by
      show HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = _
      rw [← List.append_assoc]; exact listens_append2_icmp_report _ t ie rep
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [haw_eq, hl]
    exact hrm.passive_binding_sync
  case release_orphaned =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .release_orphaned
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [TcpLayerLogReleased.releasedIn_of_entries_noUser hinc'_ent
      (by intro e he t c h; subst h; simp at he)]
    exact hrm.release_orphaned
  case listen_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .listen_sync
    exact fun hlis => by rw [hlis] at hft; exact False.elim hft
  case syn_recv_listen_carried =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .syn_recv_listen_carried
    exact fun hsr hop => by
      have hph_ne : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
        show phase inc.agreed inc.proto ≠ .start
        have hsr0 : row.state = .SynReceived := hsr
        rw [hrm.phase_eq, rowPhase, hsr0]; intro h; cases h
      have hlc_eq : listenCarried inc'.agreed inc'.log = listenCarried inc.agreed inc.log := by
        show listenCarried inc.agreed (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = _
        rw [← List.append_assoc]
        exact listenCarried_append2_icmp_report_of_ne_start inc.agreed inc.log t ie rep hph_ne
      dsimp only; rw [hlc_eq, haw_eq]
      exact hrm.syn_recv_listen_carried hsr hop
  case live_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .live_sync
    exact fun hft0 => by
      obtain ⟨a1, a2⟩ := hrm.live_sync hft0
      exact ⟨by rw [hinc'_ent, connectionLive_append2_icmp_report]; exact a1,
             fun hss => by
               show HostForm.listens (inc.carried ++ (inc.own ++ [x1.ev, x2.ev])) = false
               rw [← List.append_assoc]; exact (listens_append2_icmp_report _ t ie rep).trans (a2 hss)⟩
  case fin_called_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .fin_called_iff
    exact fun hft0 => by rw [hinc'_ent, any_closeCall_append2_icmp_report]; exact hrm.fin_called_iff hft0
  case rx_urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .rx_urgent_sync
    exact fun hft0 hns hnf => by
      rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_report]; exact hrm.rx_urgent_sync hft0 hns hnf
  case settings_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .settings_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc'_ent]
    have hlc : ∀ {α : Type} (p : UserCall → Option α),
        lastCall (entries inc.log ++ [.icmp t ie, .report t rep]) p = lastCall (entries inc.log) p :=
      fun p => lastCall_append2_icmp_report (entries inc.log) t ie rep p
    simpa [TcpLayerTopFrame.Fld.holds, row', nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow,
      reportsOn, diffservNow, ttlNow, openedPassively, hlc]
      using (TcpLayerTopFrame.rowMatchesInc_field hrm .settings_sync)
  case cong_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .cong_sync
    exact fun hft0 hest => by
      rw [hinc'_proto] at hest
      have previous := hrm.cong_sync hft0 hest
      unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := previous
      have hrep := rowRepairHistory_append (c' := row') (inc' := inc') [.icmp t ie, .report t rep]
        c14 hinc'_ent rfl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
        (fun j x m hj => by
          match j with
          | 0 => simp at hj
          | 1 => simp at hj
          | _ + 2 => simp at hj)
        (fun j t' cv' pc' hj => by
          match j with
          | 0 => simp at hj
          | 1 => simp at hj
          | _ + 2 => simp at hj)
      refine ⟨by rw [hinc'_ent, congestionNow_append2_icmp_report]; exact c1,
        c2, c3,
        by rw [hinc'_ent, dupAcks_append2_icmp_report]; exact c4,
        by rw [hinc'_ent, dupAcks_append2_icmp_report]; exact c5,
        by rw [hinc'_ent, inRecovery_append2_icmp_report, lossEpisode_append2_icmp_report]; exact c6,
        by rw [hinc'_ent, inRecovery_append2_icmp_report, lossEpisode_append2_icmp_report]; exact c7,
        fun ep hep => by
          rw [hinc'_ent, lossEpisode_append2_icmp_report] at hep
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
          rw [hinc'_ent]
          exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.icmp t ie, Entry.report t rep])
            (fun e he s n h => by subst h; simp at he)
            e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩,
        by rw [hinc'_ent, rtoRecoveryPoint_append2_icmp_report]; exact c9,
        by rw [hinc'_proto]; exact c10,
        by rw [hinc'_proto]; exact c11,
        by rw [hinc'_ent, lossEpisode_append2_icmp_report]; exact c12,
        fun i0 s0 n0 hi0 hget hss y hy1 hy2 hocc hstay => ?_, hrep⟩
      rw [hinc'_ent] at hi0 hget hss hstay ⊢
      have hi0_lt : i0 < (entries inc.log).length :=
        lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
      rw [getElem?_append2_lt hi0_lt] at hget
      rw [take_append2_le _ _ _ (by omega)] at hss
      have hres := c13 i0 s0 n0 hi0_lt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
      dsimp only [inc', row'] at hres ⊢
      refine ⟨fun h => Eq.trans ?_ (hres.1 h), fun h => ?_⟩
      · apply sum_range_append2 (entries inc.log) (.icmp t ie) (.report t rep) i0 hi0_lt
        · simp [getElem?_append2_eq1]
        · simp [getElem?_append2_eq2]
        · intro k hk; rw [getElem?_append2_lt hk, take_append2_le _ _ _ (by omega)]
      · rw [maxSmss_append2_icmp_report (entries inc.log) t ie rep i0 hi0_lt]
        refine Nat.le_trans (Nat.le_of_eq ?_) (hres.2 h)
        apply sum_range_append2 (entries inc.log) (.icmp t ie) (.report t rep) i0 hi0_lt
        · simp [getElem?_append2_eq1]
        · simp [getElem?_append2_eq2]
        · intro k hk; rw [getElem?_append2_lt hk, take_append2_le _ _ _ (by omega)]
  case cubic_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .cubic_sync
    exact fun four notTimeWait active => by
      rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_ent]
      rw [show entries inc.log ++ [Entry.icmp t ie, Entry.report t rep] =
        (entries inc.log ++ [Entry.icmp t ie]) ++ [Entry.report t rep] from
        (List.append_assoc (entries inc.log) [Entry.icmp t ie] [Entry.report t rep]).symm]
      rw [cubicCaBounds_snoc_quiet _ _ (.report t rep)
        (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
      rw [cubicCaBounds_snoc_quiet _ _ (.icmp t ie)
        (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
      exact hrm.cubic_sync four notTimeWait active
  case ecn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .ecn_sync
    exact fun hft0 => by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft0
      refine ⟨by rw [hinc'_proto]; exact e1, by rw [hinc'_proto]; exact e2,
        by rw [hinc'_proto]; exact e3, by rw [hinc'_proto]; exact e4,
        by rw [hinc'_proto]; exact e5, by rw [hinc'_proto]; exact e6,
        by rw [hinc'_ent, reducedThisWindow_append2_icmp_report]; exact e7,
        fun hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle hnt => ?_,
        by
          rw [hinc'_ent, hinc'_proto, TcpLayerTopInv.MarkerCovers, lastReductionOffset_append2_icmp_report,
            sentNew_append2_icmp_report]
          exact e10⟩
      rw [hinc'_ent] at hi0 hmay hnr hc0 hnt ⊢
      have hi0_lt : i0 < (entries inc.log).length :=
        lt_of_getElem?_append2_ne hi0 (by intro h0; cases h0) (by intro h0; cases h0)
      rw [getElem?_append2_lt hi0_lt] at hi0
      rw [take_append2_le _ _ _ (by omega)] at hmay hnr hc0
      rw [rtoAtReaction_append2_icmp _ _ _ _ _ _ i0 hi0_lt]
      exact e9 hntw i0 x0 m0 hi0 hact hece hmay hnr c0 hc0 hcle
        (fun j hij hj e' he' => hnt j hij (by simp; omega) e' (by rwa [getElem?_append2_lt hj]))
  case urgent_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .urgent_sync
    exact fun hft0 => by
      rw [hinc'_proto, hinc'_ent, urgentEndOffset_append2_icmp_report]; exact hrm.urgent_sync hft0
  case ack_owed_read =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .ack_owed_read
    exact fun hft0 hns hao h0 hno => by
      rw [hinc'_proto] at h0 hno
      rw [hinc'_ent]
      exact readSinceAck_append (by simp [AckSend]) (hrm.ack_owed_read hft0 hns hao h0 hno)
  case settings_reads =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .settings_reads
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hinc'_ent]
    exact settingsReads_of_append (by simp [Entry.setting]) rfl hrm.settings_reads
  case retrans_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .retrans_sync
    exact fun hft0 hlt => by
      have hout := outstanding_una_of_snd_sync hiss_eq huna_eq hnxt_eq hlt (span_of_room hf_i.send_room)
      obtain ⟨r1, r3, r4⟩ := hrm.retrans_sync hft0 hlt
      refine ⟨by rw [hinc'_ent, stalledSince_append2_icmp_report _ _ _ _ _ _ hout]; exact r1,
        fun hw0 => by
          rw [hinc'_ent, TcpLayerTopInv.rtoProbeSince_append2_keep _ _ (.icmp t ie) (.report t rep) _
            ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
            ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
            (probeTransmissions_append2_icmp_report _ _ _ _ _ _ hout)]
          exact r3 hw0,
        fun hr1 hron => by
          rw [hinc'_ent] at hron ⊢
          have hron0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
            unfold reportsOn settingsNow at hron ⊢
            rwa [Settings.read_append] at hron
          obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hr1 hron0
          have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hget).1
          exact ⟨k, tk, TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_, _] _ _
            (fun _ he => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩) hss,
            by rw [take_append2_le _ _ _ (by omega)]; exact hreach,
            by rwa [getElem?_append2_lt hklt]⟩⟩
  case rto_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .rto_sync
    exact fun hft0 => by
      rw [hinc'_ent]
      exact TcpLayerRtoWhole.stored_kept (rtoAfter_append2_icmp_report _ _ _ _ _ _) (by simp [Entry.isRtt])
        (hrm.rto_sync hft0)
  case retrans_timer_ge_lastSend =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .retrans_timer_ge_lastSend
    exact fun hft0 hne hlt => by
      rw [hinc'_ent, lastSend_append2_icmp_report]; exact hrm.retrans_timer_ge_lastSend hft0 hne hlt
  case last_send_rto =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .last_send_rto
    exact fun hft0 he y t0 r0 hout hls => by
      rw [hinc'_ent, lastSend_append2_icmp_report] at hls
      rw [hinc'_ent, rtoAfter_append2_icmp_report]
      rw [hinc'_proto] at he hout
      exact hrm.last_send_rto hft0 he y t0 r0 hout hls
  case karn_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .karn_sync
    exact fun hft0 => by
      obtain ⟨k1, k2⟩ := hrm.karn_sync hft0
      rw [hinc'_ent]
      refine ⟨fun ha => ?_, fun hoff hnf i0 s0 n0 hi0 hget hck hss honce y hy1 hy2 hocc => ?_⟩
      · obtain ⟨h1, h2, i0, s0, n0, hi0, hget, hs_at, hss, honce, hocc⟩ := k1 ha
        exact ⟨h1, h2, i0, s0, n0, by simp; omega, by rwa [getElem?_append2_lt hi0], hs_at,
          by rwa [take_append2_le _ _ _ (by omega)],
          (sentOnce_append2_icmp_report inc.agreed (entries inc.log) t ie rep hi0 s0).mpr honce, hocc⟩
      · have hi0_lt : i0 < (entries inc.log).length :=
          lt_of_getElem?_append2_ne hget (by intro h0; cases h0) (by intro h0; cases h0)
        rw [getElem?_append2_lt hi0_lt] at hget
        rw [take_append2_le _ _ _ (by omega)] at hss
        have honce' := (sentOnce_append2_icmp_report inc.agreed (entries inc.log) t ie rep hi0_lt s0).mp honce
        rcases k2 hoff hnf i0 s0 n0 hi0_lt hget (karnCookie_prefix hck) hss honce' y hy1 hy2 hocc with
          ⟨k0, tk, rk, hik, hklt, hgetk⟩ | ⟨k0, ek, hik, hklt, hgetk, hm⟩
        · exact Or.inl ⟨k0, tk, rk, hik, by simp; omega, by rwa [getElem?_append2_lt hklt]⟩
        · refine Or.inr ⟨k0, ek, hik, by simp; omega, by rwa [getElem?_append2_lt hklt], ?_⟩
          cases ek with
          | lossDetected _ _ | timerExpired _ => exact hm
          | sent z m =>
            rw [take_append2_le _ _ _ (by omega)]; exact hm
          | _ => exact hm
  case written_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .written_eq
    exact fun hft0 => by rw [hinc'_ent, written_append2_icmp_report, sentNew_append2_icmp_report]; exact hrm.written_eq hft0
  case send_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .send_buf_bytes
    exact fun hft0 => by rw [hinc'_ent, sendStream_append2_icmp_report]; exact hrm.send_buf_bytes hft0
  case recv_buf_bytes =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .recv_buf_bytes
    exact fun hft0 hns => by rw [hinc'_ent, hinc'_proto, receivedStream_append2_icmp_report]; exact hrm.recv_buf_bytes hft0 hns
  case rx_urgent_floor =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .rx_urgent_floor
    exact fun hft0 hns hnf => by
      rw [hinc'_proto, hinc'_ent, receivedStream_append2_icmp_report]; exact hrm.rx_urgent_floor hft0 hns hnf
  case stream_closed =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .stream_closed
    exact hrm.stream_closed.append_eq rfl hinc'_ent
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> trivial)

end TcpLayerTopHandshakeArriveIcmp
