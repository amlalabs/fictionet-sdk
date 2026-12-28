import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.UserTrace.EndpointTraceUntimedAndNoPendingSnocStatusOrSetting
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.StatusSetFrame
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusHost: the observers and RowMatchesInc after a STATUS or setting entry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section StatusSet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem snoc_status_or_setting_observers (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (uc : UserCall) (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc) :
    let tr' := tr ++ [.user t uc]
    proj tr' = proj tr ∧
    rtoAfter tcpEndpointConfig.rto a tr' = rtoAfter tcpEndpointConfig.rto a tr ∧
    congestionNow tr' = congestionNow tr ∧
    dupAcks a tr' = dupAcks a tr ∧
    inRecovery a tr' = inRecovery a tr ∧
    lossEpisode a tr' = lossEpisode a tr ∧
    rtoRecoveryPoint a tr' = rtoRecoveryPoint a tr ∧
    reducedThisWindow a tr' = reducedThisWindow a tr ∧
    urgentEndOffset tr' = urgentEndOffset tr ∧
    sendStream tr' = sendStream tr ∧
    receivedStream tr' = receivedStream tr ∧
    written tr' = written tr ∧
    sentNew a tr' = sentNew a tr ∧
    openedPassively tr' = openedPassively tr ∧
    listening tr' = listening tr := by
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hp : proj (tr ++ [.user t uc]) = proj tr :=
    TcpLayerTopHandshakeUserTrace.proj_snoc_user tr t uc hnc
  have hev : (Entry.user (Message := Msg) t uc).event? = none := by
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
  have hrto : rtoAfter tcpEndpointConfig.rto a (tr ++ [.user t uc]) =
      rtoAfter tcpEndpointConfig.rto a tr :=
    TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto a tr
      (.user t uc) hev (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun)
  have hfold {α : Type} (step : α → List (Entry Msg) × Entry Msg → α) (init : α)
      (hstep : ∀ acc p, step acc (p, .user t uc) = acc) :
      (prefixes (tr ++ [.user t uc])).foldl step init = (prefixes tr).foldl step init := by
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep]
  have hurg : urgentEndOffset (tr ++ [.user t uc]) = urgentEndOffset tr := by
    unfold urgentEndOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
  have hss : sendStream (tr ++ [.user t uc]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append, List.flatten_append]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> simp
  have hrs : receivedStream (tr ++ [.user t uc]) = receivedStream tr := by
    unfold receivedStream; rw [List.filterMap_append, List.flatten_append]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> simp
  have hwr : written (tr ++ [.user t uc]) = written tr := by
    simp [written, hss]
  have hsn : sentNew a (tr ++ [.user t uc]) = sentNew a tr := by
    unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.user t uc]) = lastReductionOffset a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hred : reducedThisWindow a (tr ++ [.user t uc]) = reducedThisWindow a tr := by
    unfold reducedThisWindow; rw [hlro, hp, hsn]
  refine ⟨hp, hrto, by simp [congestionNow, List.reverse_append],
    hfold _ _ (fun _ _ => rfl), hfold _ _ (fun _ _ => rfl), hfold _ _ (fun _ _ => rfl),
    hfold _ _ (fun _ _ => rfl), hred, hurg, hss, hrs, hwr, hsn,
    TcpLayerTopHandshakeStatusSet.openedPassively_snoc_status_or_setting tr t uc huc,
    TcpLayerTopHandshakeStatusSet.listening_snoc_status_or_setting tr t uc huc⟩

theorem listenCarried_snoc_user_of_ne_start {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (c : UserCall)
    (hph_snoc : phase a (proj (entries (xs ++ [Ev.entry (Entry.user t c)]))) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.user t c)]) =
      if isListenerSetting c then listenCarried a xs ++ [Ev.entry (Entry.user t c)] else listenCarried a xs := by
  unfold listenCarried; dsimp only
  rw [Uniq.startPrefix_snoc a xs _ hph_snoc,
      List.drop_append_of_le_length (Uniq.startPrefix_length_le a xs), List.filter_append]
  cases his : isListenerSetting c with
  | true => simp [his, List.append_assoc]
  | false => simp [his]

theorem rmi_snoc_status_or_setting
   {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s i row)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (owned : row.orphaned = false)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user t uc]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hset_new : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc.log ++ [.user t uc]) row')
    (hreads_new : TcpLayerTopHandshakeStatusSet.SettingsReads (entries inc.log ++ [.user t uc]) row')
    (hinc_time_le : ∀ e ∈ entries inc.log, e.time ≤ t) :
    let nm := slotRecordId i row
    let ev : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.user t uc)⟩)
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' := by
  intro nm ev inc'
  have hpres := hstep.preserves
  have hst : row'.state = row.state := hpres.state
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hent : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  obtain ⟨hp, hrto, _, _, _, _, _, _, hurg, hss, hrs, hwr, hsn, hop, hlis⟩ :=
    snoc_status_or_setting_observers inc.agreed (entries inc.log) t uc huc
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log); rw [hent, hp]
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm ⟨none, none, .entry (.user t uc)⟩] := by
    rw [toHostLog_append]; rfl
  have haw : awaitsAt nm (toHostLog (l ++ [ev])) = awaitsAt nm (toHostLog l) := by
    rw [hthl]
    exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨none, none, .entry (.user t uc)⟩
      (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
  have hnot_open : ∀ t0 la, (Ev.entry (Message := Msg) (.user t uc)) ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h0; cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h0
  have hsc : row'.send_cold =
      { row.send_cold with
        active_ts_offer := row'.send_cold.active_ts_offer
        ts_offset := row'.send_cold.ts_offset } := by
    have fields := TcpLayerTopHandshakeStatusSet.send_cold_fields hpres
    exact fields
  have hlive' : connectionLive inc.agreed (entries inc'.log) inc.start.isReopened =
      connectionLive inc.agreed (entries inc.log) inc.start.isReopened := by
    unfold connectionLive; rw [hent, hp]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.openCall] at huc ⊢
  have habort' : (entries inc'.log).any Entry.abortCall = (entries inc.log).any Entry.abortCall := by
    rw [hent]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.abortCall] at huc ⊢
  have hclose' : (entries inc'.log).any Entry.closeCall = (entries inc.log).any Entry.closeCall := by
    rw [hent]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.closeCall] at huc ⊢
  have hlastSend (y : UInt32) : lastSend tcpEndpointConfig.rto inc.agreed (entries inc'.log) y =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y := by
    rw [hent]; unfold lastSend
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hquiet_e : TcpLayerTopRowRecovery.Quiet (Entry.user (Message := Msg) t uc) :=
    ⟨Or.inl (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl),
     fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have hmem_proto_time : ∀ e ∈ inc.proto, e.time ≤ t := by
    intro e he
    obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_filterMap.1 he
    have het : ent.time = e.time := by
      cases ent with
      | sent x _ => cases hent_eq; rfl
      | received x _ => cases hent_eq; rfl
      | wire ev0 => cases ev0 <;> cases hent_eq <;> rfl
      | user _ c => cases c <;> cases hent_eq; rfl
      | _ => cases hent_eq
    rw [← het]; exact hinc_time_le ent hent_mem
  have reportsBefore (advised : row'.retrans.r1_advised = true)
      (on : reportsOn tcpEndpointConfig (entries inc.log ++ [.user t uc]) = true) :
      reportsOn tcpEndpointConfig (entries inc.log) = true := by
    have set : row'.settings.reports = conn.ReportSwitch.On := by
      have := hset_new.2.2.2.2.2.2.1; rw [on] at this
      cases he : row'.settings.reports <;> simp [he] at this ⊢
    rw [hrm.settings_sync.2.2.2.2.2.2.1, hstep.r1_adv_reports advised set]
  refine TcpLayerTopFrame.rowMatchesInc_frame_extendLast hrm
    (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot) TcpLayerTopStatusSetFrame.statusSetChanged
    (TcpLayerTopStatusSetFrame.statusSet_parts_same hstep hnow_ge)
    TcpLayerTopStatusSetFrame.statusSetKept
    (TcpLayerTopStatusSetFrame.quietUser_log_kept nm l inc t (Or.inl huc) rfl hno') ?_
  frame_rest
  case orphan_release =>
    intro _ _ _ released
    have owner : row'.orphaned = false := hpres.orphaned.trans owned
    rw [owner] at released
    cases released
  case listening_eq =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .listening_eq
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hent, hlis, hst]; exact hrm.listening_eq
  case passive_binding_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .passive_binding_sync
    have hl : listens inc'.log = listens inc.log := by
      show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
      rw [← List.append_assoc]
      exact TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [haw, hl, hpres.listener_port, hpres.bound]
    exact hrm.passive_binding_sync
  case listen_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .listen_sync
    exact fun hli => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm.listen_sync (hst ▸ hli)
        refine ⟨by show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = true
                   rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; exact a1,
          by rw [hent, hlis]; exact a2, by rw [hproto]; exact a3, by rw [haw, hpres.bound, hpres.ends]; exact a4,
          fun e he => by
            rw [hent, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · rw [hpres.bound]; exact a5 e he
            · cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc ⊢,
          fun x hx => by
            rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_eq] at hx
            have hlen_snoc : (subLog nm (toHostLog l) ++ [Tagged.mk none none (Ev.entry (Entry.user t uc))]).length - inc'.own.length =
                (subLog nm (toHostLog l)).length - inc.own.length := by simp [inc']
            rw [hlen_snoc] at hx
            by_cases hle : (subLog nm (toHostLog l)).length - inc.own.length ≤ (subLog nm (toHostLog l)).length
            · rw [List.drop_append_of_le_length hle, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact a6 x hx
              · rfl
            · omega⟩
  case syn_sent_syns =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .syn_sent_syns
    exact fun hss s0 hs0 => by
        rw [hproto] at hs0
        have hft : HasFourTuple row.state := by simp [HasFourTuple, hst ▸ hss]
        have hwf := (hRows.slot_wf i row hslot).connected hft
        have hiss_le : row.send.iss.val ≤ row.send.max.val := Nat.le_trans hwf.iss_le_una (Nat.le_trans hwf.una_le_next hwf.next_le_max)
        have hne_max : row.send.max.val ≠ row.send.iss.val := fun heq => by
          have hempty := (hrm.unsent_syn_no_syns hft heq).1
          rw [hempty] at hs0; cases hs0
        have hlt : row'.send.iss < row'.send.max := by
          change row'.send.iss.val < row'.send.max.val; rw [hpres.send]
          exact Nat.lt_of_le_of_ne hiss_le (Ne.symm hne_max)
        obtain ⟨hot, hecn⟩ := hstep.syn_opts_ok
          ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, hlt⟩))
        rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
        exact hrm.syn_sent_syns (hst ▸ hss) s0 hs0
  case syn_recv_listen_carried =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .syn_recv_listen_carried
    exact fun hsr hop' => by
        have hsr0 : row.state = .SynReceived := hst ▸ hsr
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hrm.syn_recv_listen_carried hsr0 (hpres.opened ▸ hop')
        have haw' : awaitsAt nm (toHostLog (l ++ [ev])) =
            some ⟨boundToAddr row'.bound, UInt16.ofNat row'.ends.local_port.val, none⟩ := by
          rw [haw, hpres.bound, hpres.ends]; exact b5
        have hloc_back : ∀ (net0 : Network), (∀ a, boundToAddr row'.bound = some a → net0.localAddress = a) →
            ∀ a, boundToAddr row.bound = some a → net0.localAddress = a := by
          intro net0 hloc a ha; exact hloc a (by rw [hpres.bound]; exact ha)
        have hinc'_log_eq : inc'.log = inc.log ++ [Ev.entry (Entry.user t uc)] := by
          simp [Conn.log, inc', List.append_assoc]
        have hph_snoc : phase inc.agreed (proj (entries (inc.log ++ [Ev.entry (Entry.user t uc)]))) ≠ .start := by
          rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, hp]
          change phase inc.agreed inc.proto ≠ .start
          rw [hrm.phase_eq]; simp [rowPhase, hsr0]
        have hlc_eq : listenCarried inc'.agreed inc'.log =
            if isListenerSetting uc then listenCarried inc.agreed inc.log ++ [Ev.entry (Entry.user t uc)]
            else listenCarried inc.agreed inc.log := by
          change listenCarried inc.agreed inc'.log = _
          rw [hinc'_log_eq]
          exact listenCarried_snoc_user_of_ne_start inc.agreed inc.log t uc hph_snoc
        cases hls : isListenerSetting uc with
        | false =>
          simp only [hls, Bool.false_eq_true, ↓reduceIte] at hlc_eq
          rw [hlc_eq]
          exact ⟨b1, b2, b3, b4, haw', fun e he => by rw [hpres.bound]; exact b6 e he,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => b7 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)⟩
        | true =>
          simp only [hls, ↓reduceIte] at hlc_eq
          rw [hlc_eq]
          have hne_stat : uc ≠ .status := fun h => by rw [h] at hls; cases hls
          refine ⟨b1,
            by rw [TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; exact b2,
            by rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, TcpLayerTopHandshakeStatusSet.listening_snoc_status_or_setting _ t uc huc]; exact b3,
            by rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ t uc hnc]; exact b4,
            haw',
            fun e he => by
              rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, List.mem_append, List.mem_singleton] at he
              rcases he with hold | rfl
              · rw [hpres.bound]; exact b6 e hold
              · cases uc <;> simp only [isListenerSetting] at hls <;> first | exact Bool.noConfusion hls | rfl,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => by
              obtain ⟨het0, hno0⟩ := b7 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)
              rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry]
              exact TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_setting_or_release
                cfgOf secret net0 0 tcpEndpointConfig a0 (entries (listenCarried inc.agreed inc.log)) false t uc
                het0 hno0 (fun e he => hinc_time_le e (Uniq.mem_entries_listenCarried he)) (Or.inl huc) (fun h => absurd h hne_stat)⟩
  case release_orphaned =>
    -- a STATUS or a setting is no RELEASE, and the row keeps its released flag
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .release_orphaned
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [TcpLayerLogReleased.releasedIn_of_entries_noRelease hent (by
      intro e he t0 h
      simp only [List.mem_singleton] at he
      subst he
      cases h
      simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc),
      hpres.orphaned, hpres.ended]
    exact hrm.release_orphaned
  case live_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .live_sync
    exact fun hft => by
        rw [hlive', show listens inc'.log = listens inc.log by
          show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
          rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; rfl, hst]
        exact hrm.live_sync (hst ▸ hft)
  case fin_called_iff =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .fin_called_iff
    exact fun hft => by rw [hclose', hpres.send]; exact hrm.fin_called_iff (hst ▸ hft)
  case settings_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .settings_sync
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hent]
    exact ⟨hset_new.1, hset_new.2.1, hset_new.2.2.1, hset_new.2.2.2.1, hset_new.2.2.2.2.1,
      hset_new.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.2.2,
      by rw [hop, hpres.opened]; exact hrm.settings_sync.2.2.2.2.2.2.2.2.2⟩
  case cubic_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .cubic_sync
    exact fun four notTimeWait active => by
        obtain ⟨epoch, algorithm⟩ := hpres.active_cubic active
        rw [epoch] at active
        rw [show inc'.agreed = inc.agreed from rfl, hproto, hent,
          cubicCaBounds_snoc_quiet _ _ (.user t uc)
            (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq),
          epoch, algorithm, hpres.congestion, hpres.send]
        exact hrm.cubic_sync (hst ▸ four) (hst ▸ notTimeWait) active
  case alive_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .alive_sync
    exact fun hft => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := hrm.alive_sync (hst ▸ hft)
        have none_ : TcpLayerTopLogKeepAlive.NoSegment (Entry.user (Message := Msg) t uc) :=
          ⟨fun _ _ => nofun, fun _ _ => nofun⟩
        have last := TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment inc.agreed (entries inc.log) _ none_
        rw [hproto, hent, TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ none_, last]
        refine ⟨Nat.le_trans hstep.probes_le a1, fun hon => ⟨?_, ?_, ?_⟩,
          fun live => by rw [hpres.send, hstep.probe_ans_eq]; exact a3 (hst ▸ live),
          fun live t0 ht0 => (congrArg UScalar.val hpres.last_keep_alive).trans
            (a4 (hst ▸ live) t0 ht0),
          fun eligible empty => ?_⟩
        rotate_left 3
        · obtain ⟨forgotten, moved⟩ := a5 (hst ▸ eligible) (hpres.send ▸ empty)
          rw [last]
          refine ⟨fun quiet => hpres.last_keep_alive.trans (forgotten quiet), fun hon => ?_⟩
          rcases hstep.ka_from_ok hon with now | ⟨hon0, heq⟩
          · exact ⟨.user t uc, List.mem_append_right _ List.mem_cons_self, trivial, now.le⟩
          · rw [heq]; exact (moved hon0).append _
        · intro r hr
          rcases hstep.last_heard_ok hon with hle | ⟨hon0, heq⟩
          · exact Nat.le_trans (hmem_proto_time (.received r) (TcpLayerTopHandshakeStatusSet.mem_rxs_event (List.mem_filter.mp hr).1)) hle
          · rw [heq]; exact (a2 hon0).1 r hr
        · intro r hr
          rcases hstep.ka_from_ok hon with hle | ⟨hon0, heq⟩
          · exact Nat.le_trans (hmem_proto_time (.received r) (TcpLayerTopHandshakeStatusSet.mem_rxs_event (List.mem_filter.mp hr).1)) hle.ge
          · rw [heq]; exact (a2 hon0).2.1 r hr
        · intro t0 ht0
          rcases hstep.ka_from_ok hon with hle | ⟨hon0, heq⟩
          · obtain ⟨x, hx, hxt⟩ := TcpLayerTopHandshakeStatusSet.lastKeepAliveTime_mem ht0
            rw [← hxt]; exact Nat.le_trans (hmem_proto_time (.sent x) hx) hle.ge
          · rw [heq]; exact (a2 hon0).2.2 t0 ht0
  case window_probe_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .window_probe_sync
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hent]
    exact (hrm.window_probe_sync.row_frame (after := row') (by rw [hst]; exact fun four up => ⟨four, up⟩)
      hpres.retrans_probes (TcpEffect.probing_frame hpres.send (congrArg (·.len) hpres.send_buffer))
      hpres.retrans_r1_adv).quiet trivial (by unfold Shut; rw [hp]; exact id) reportsBefore
        (fun four up => ⟨four, up⟩) fun _ on => on
  case tw_una_max =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .tw_una_max
    exact fun htw => ⟨by rw [hpres.send]; exact hrm.tw_una_max (hst ▸ htw),
      hstep.probe_clear (hrm.tw_probe_clear (hst ▸ htw))⟩
  case settings_reads =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .settings_reads
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    exact by rw [hent]; exact hreads_new
  case retrans_sync =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .retrans_sync
    exact fun hft hlt => by
        have hft0 : HasFourTuple row.state := hst ▸ hft
        have hlt0 : row.send.una.val < row.send.max.val := hpres.send ▸ hlt
        obtain ⟨r1, r3, r4⟩ := hrm.retrans_sync hft0 hlt0
        have hwf_i := (hRows.slot_wf i row hslot).connected hft0
        have := hwf_i.iss_le_una
        have := hwf_i.una_le_next
        have := hwf_i.next_le_max
        obtain ⟨hs_iss, hs_una, hs_nxt, _, _, _⟩ := hrm.snd_sync hft0 (by omega)
        have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
          TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hs_iss]; rfl) hs_una hs_nxt hlt0 (span_of_room hwf_i.send_room)
        rw [hent, hpres.send]
        have hst_eq : stalledSince inc.agreed (entries inc.log ++ [.user t uc]) (UInt32.ofNat row.send.una.val) =
            stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
          unfold stalledSince
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          have hp0 : proj (entries inc.log ++ [.user t uc]) = inc.proto := hp
          rw [hp0, hout]; rfl
        have hpr_eq : probeTransmissions inc.agreed (entries inc.log ++ [.user t uc]) (UInt32.ofNat row.send.una.val) =
            probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
          unfold probeTransmissions
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          have hp0 : proj (entries inc.log ++ [.user t uc]) = inc.proto := hp
          rw [hp0, hout]; rfl
        refine ⟨by rw [hst_eq, hpres.retrans_una]; exact r1,
          by
            rw [TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ (.user t uc) _ (fun _ _ => nofun) (fun _ _ => nofun)
              (fun _ _ _ => nofun) (fun _ _ => nofun) hpr_eq, hstep.retrans_probe]
            exact r3, fun hadv hrep_on => ?_⟩
        have hadv0 : row.retrans.r1_advised = true := hpres.retrans_r1_adv hadv
        obtain ⟨k, tk, hss0, hreach, hget⟩ := r4 hadv0 (reportsBefore hadv hrep_on)
        have hklt : k < (entries inc.log).length := hss0.elim (·.1) (·.1)
        refine ⟨k, tk, TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
          (fun _ he => by
            rw [List.mem_singleton] at he; subst he
            exact ⟨Or.inl (by simp [Entry.event?, hnc]), fun _ => nofun, fun _ _ _ => nofun,
              fun _ _ => nofun⟩) hss0,
          by rw [List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hreach,
          by rw [List.getElem?_append_left hklt]; exact hget⟩
  case syn_recv_crossing_offer =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .syn_recv_crossing_offer
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hproto]
    have hcross : row'.send_cold.crossing = row.send_cold.crossing := by
      rw [hsc]
    intro hsr hcr
    have hoff := (hstep.syn_opts_ok
      ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
    exact TcpLayerTopInv.synRecvCrossingOffer_of_same hrm.syn_recv_crossing_offer hst hcross
      hoff rfl hsr hcr
  case ka_owed_rxs_due =>
    change TcpLayerTopFrame.Fld.holds _ _ _ _ _ row' inc' .ka_owed_rxs_due
    dsimp (config := { zeta := false }) only [TcpLayerTopFrame.Fld.holds]
    rw [hproto]
    exact fun hft ho hmu hpu r hr => by
      have hko : row.keep_alive_owed = .Owed := by
        cases h0 : row.keep_alive_owed with
        | Owed => rfl
        | No => exact absurd (hstep.probe_clear h0) (by rw [ho]; exact nofun)
      have h1 := hrm.ka_owed_rxs_due (hst ▸ hft) hko (hpres.send ▸ hmu)
        (Nat.lt_of_lt_of_le hpu hstep.probes_le) r hr
      have hka_val : row'.keep_alive_ms.val = row.keep_alive_ms.val :=
        congrArg UScalar.val (hstep.ka_owed_eq ho)
      omega

end StatusSet

end TcpLayerTopRowsInvPlusHost
