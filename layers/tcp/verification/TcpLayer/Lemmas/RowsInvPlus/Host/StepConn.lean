import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingWindowWaits
import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.StatusSet.RowClausesOfSetting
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.StepConn
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Handshake.UserTrace.EndpointTraceUntimedAndNoPendingSnocStatusOrSetting
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.RowsInvPlus.Host.Setting.Fields
import TcpLayer.Lemmas.RowsInvPlus.Host.Setting.Kept
import TcpLayer.Lemmas.RowsInvPlus.Host.StatusObservers
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Frame.Host.Ordinary
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusHost: the STATUS or setting step on one connection -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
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

theorem step_status_or_setting_conn_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (i : Usize) (row row' : conn.Conn Bf Rn) (uc : UserCall)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hslot : SlotSome mem s i row)
    (hne_cl : row.state ≠ .Closed)
    (owned : row.orphaned = false)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = i then ok (some row') else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (hts : TsOffsetSync key row')
    (hkept : SettingRecordsKept row row')
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hsettings_new : ∀ (tr : List (Entry Msg)),
      TcpLayerTopHandshakeStatusSet.SettingsMatch tr row →
      TcpLayerTopHandshakeStatusSet.SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc]) row')
    (hreads_new : ∀ (tr : List (Entry Msg)),
      TcpLayerTopHandshakeStatusSet.SettingsReads tr row →
      TcpLayerTopHandshakeStatusSet.SettingsReads (tr ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc]) row')
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc)⟩).up)
    (hdown : downs xs = [])
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId i row) ⟨none, none, .entry (.user t uc)⟩)
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let nm := slotRecordId i row
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  have notRelease : uc ≠ .release := by intro eq; subst uc; exact huc
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  obtain ⟨hRel', hAt, hOT, _⟩ := TcpLayerTopHandshakeStatusSet.step_same_state_user_conn (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev)
    now eff i row row' uc H.toRel hR hRows hNB hDue heff hslot hne_cl owned hfields hcnt_eq
    (by simpa only [TcpLayerTopHandshakeStatusSet.sameStateUserRow_of_ne_release _ _ notRelease] using hrow_eq)
    hstep hts hnow_ge hnow_le
    (Or.inl huc) (fun _ => hsettings_new) (fun _ => hreads_new) hbelow habove hup hdown
    (fun eq => (notRelease eq).elim) hkept.retry_since
  simp only [notRelease, ↓reduceIte] at hRel' hAt hOT
  refine ⟨?_, hAt, hOT⟩
  have hpres := hstep.preserves
  have hnc_uc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, H.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hwf_i := hRows.slot_wf i row hslot
  have hinc_ex : ∃ inc, (cs nm).getLast? = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc ∧ row.generation.val > 0 := by
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen => exact (hwf_i.listener hst).2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.connected (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hm, hgp⟩
      exact ⟨inc, hlast, hm, hgp⟩
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hinc_ex
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last
      have hl := Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hl, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hinc'_entries : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_entries, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ hnc_uc]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hrm.in_names
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have htime_host : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (H.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ e ∈ entries inc.log, e.time ≤ t := fun e he0 =>
    Nat.le_trans (TcpLayerTopRecoverable.entries_time_le_of_hostReads hR H.clock_inv.host_time_le hrm.in_names inc hinc_mem e he0)
      (by rw [ht_eq_eff]; exact hclk_le)
  have hlive_uc : uc = .status → connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    intro _
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      exact TcpLayerTopHandshakeStatusSet.connectionLive_of_listening _ _ _
        (hrm.listen_sync hst).2.1
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hrm.live_sync (by simp [HasFourTuple, hst])).1
  obtain ⟨htrace', hno'⟩ := TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_setting_or_release
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t uc htrace hrm.no_pending_obl hent_le (Or.inl huc) hlive_uc
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [hthl]
    exact (TcpLayerTopHandshakeStatusSet.hostReads_snoc_status_setting_or_release hR (Or.inl huc)
      hrm.in_names hcs_nm hrm.not_ended (fun e member time read => htime_host e member time t read rfl)
      hnet hev_ok htrace' hRows.handOffs_complete).1
  have hsm0 : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc.log) row := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, _⟩ := hrm.settings_sync
    exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  have hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    rmi_snoc_status_or_setting hRows hslot hrm hstep owned hnow_ge huc hno'
      (hsettings_new (entries inc.log) hsm0)
      (hreads_new (entries inc.log) hrm.settings_reads) hent_le
  have hRec' : RecordsInv deviceMtu laws s' cs' := by
    refine recordsInv_step (row' := row') hRec hcnt_eq (fun j hj => by rw [hrow_eq j]; simp [hj])
      (fun n hn => by simp [cs', nm, hn]) hslot (by rw [hrow_eq i]; simp) ?_
      (fun _ => .of_open (by rw [hpres.state]; exact hne_cl))
    intro old
    have hid_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
    rw [hid_eq]; rw [hcs_nm] at old; simp only [cs', ↓reduceIte]
    refine old.of_snoc
      (retry := fun r => r.of_silent_one hpres.flight (congrArg conn.Sending.una hpres.send)
        (congrArg conn.Sending.max hpres.send) (congrArg conn.Sending.fin hpres.send)
        (congrArg conn.Agreed.send_mss hpres.agreed)
        (fun four => by rw [hpres.state] at four; exact four) rfl hinc'_entries
        (by cases uc <;> first | exact absurd rfl hnc_uc | rfl))
      (fun hrr => rowRecords_of_rowStepOk hrr hstep hkept hnow_ge (Or.inl huc) rfl hinc'_entries) ?_
    intro deadline released waiting
    have armed := deadline (hpres.orphaned ▸ released) (hpres.state ▸ waiting)
    exact TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.append_user armed hinc'_entries rfl
      hnc_uc hpres.timer_tw hpres.tw_at_far
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔ (i = j ∧ row' = rj) ∨ (j ≠ i ∧ SlotSome mem s j rj) := by
    intro j rj
    obtain ⟨n_cnt, hcnt_s, hi_lt, _⟩ := hslot
    constructor
    · rintro ⟨n', hn', hjlt, hr'⟩
      rw [hcnt_eq, hcnt_s] at hn'; obtain rfl := ok_inj hn'
      rw [hrow_eq j] at hr'
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte] at hr'; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr')⟩
      · simp only [hj, ↓reduceIte] at hr'; exact Or.inr ⟨hj, n_cnt, hcnt_s, hjlt, hr'⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hj, n', hn', hjlt, hr'⟩)
      · exact ⟨n_cnt, hcnt_eq.trans hcnt_s, hi_lt, by rw [hrow_eq i]; simp⟩
      · exact ⟨n', hcnt_eq.trans hn', hjlt, by rw [hrow_eq j]; simp [hj, hr']⟩
  have hostAppend : toHostLog (l ++ [ev]) = toHostLog l ++ [tg].map (HostEv.conn nm) := hthl
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 := fun _ _ _ hne hm =>
    TcpLayerTopCloseHelpers.rmi_other_slot_back hne hostAppend hm
  have hslot_ne_nm : ∀ j rj, j ≠ i → slotRecordId j rj ≠ nm :=
    TcpLayerTopFrameHost.other_id_ne (at_ := i) (row := row)
  have hid_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) j rj c0 →
      (i = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ i ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) := by
    intro j rj c0 ⟨hsj, hne_j, hlast_j, hrm_j⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj0⟩
    · rw [hid_eq] at hlast_j
      simp only [cs', ↓reduceIte, List.getLast?_concat, Option.some.injEq] at hlast_j
      exact Or.inl ⟨rfl, rfl, hlast_j⟩
    · have hne_n := hslot_ne_nm j rj hji
      simp only [cs', hne_n, ↓reduceIte] at hlast_j
      exact Or.inr ⟨hji, hsj0, hne_j, hlast_j, hrm_other_back _ _ _ hne_n hrm_j⟩
  have slot' : SlotSome mem s' i row' := (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩)
  have quietCall : ∀ (c : UserCall) (time : Nat), TcpLayerTopHandshakeUserTrace.IsStatusOrSetting c →
      (Ev.entry (Entry.user time c) : Ev Msg).isOpen = false := by
    intro c time kind
    cases c <;> first
      | rfl
      | exact absurd kind (by simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting])
  have step : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l [ev] t i row row' init inc inc' :=
    { slot := hslot
      at_row := by rw [hrow_eq i]; simp
      count := hcnt_eq
      other := fun j hj => by rw [hrow_eq j]; simp [hj]
      generation_eq := hpres.generation
      host_generation := hs'_gen
      cs_nm := hcs_nm
      cs'_nm := by simp [cs', nm]
      cs'_other := fun n hn => by simp [cs', nm, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm
      quiet := fun h0 member => by
        change h0 ∈ [he] at member
        rw [List.mem_singleton] at member
        exact ⟨tg, member, quietCall uc t huc, rfl⟩
      clk_le := by rw [hf_clk]; exact hclk_le
      reports_owed := fun owed => by rw [hf_rep]; exact owed }
  have changed : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) i row' inc' :=
    { toRowClauses :=
        (hRows.rows i row hslot).of_setting hpres hstep.retrans_r2_syn hstep.cold_mask_sound hts
      reopen_no_syn_data := fun y m hre =>
        hRows.reopen_no_syn_data nm hrm.in_names inc hinc_mem y m hre
      listen_start_clean := fun hns => by
        have hns0 : nextStart inc.toConn = .listen := by
          unfold nextStart Conn.proto at hns ⊢
          rw [show proj (entries inc'.log) = proj (entries inc.log) from hinc'_proto] at hns
          exact hns
        have hsp := hRows.listen_start_clean nm hrm.in_names inc hinc_mem hns0
        rw [Uniq.startPrefix_proj_eq_takeWhile] at hsp ⊢
        rw [show proj (entries inc'.log) = proj (entries inc.log) from hinc'_proto]
        exact hsp
      all_syns_ws := by rw [hinc'_proto]; exact hRows.all_syns_ws nm hrm.in_names inc hinc_mem
      slot_wf := by
        refine ⟨hpres.recv_buffer ▸ hwf_i.recv_ring, hpres.send_buffer ▸ hwf_i.send_ring,
          hpres.recv_buffer ▸ hwf_i.recv_storage, hpres.send_buffer ▸ hwf_i.send_storage,
          hpres.early ▸ hwf_i.early_rows, hpres.sacked ▸ hwf_i.sacked_rows,
          by unfold TcpLayerSackInv.SackBoardInv
             change TcpLayerSackInv.RunsInv (runsLaw laws) row'.sacked (row'.send.una.val + 1) row'.send.max.val
             rw [hpres.sacked, hpres.send]; exact hwf_i.sack_board,
          by rw [hpres.early, hpres.recv, hpres.recv_buffer]; exact hwf_i.early_runs,
          hstep.ack_delay_le, hstep.challenge_le, hstep.keep_alive_ms, hstep.user_timeout_ms,
          hstep.keep_alive_intvl_ms, hstep.keep_alive_probes,
          hstep.idle_off_iff, fun hcl => absurd (hpres.state ▸ hcl) hne_cl,
          fun hli => ⟨hstep.listen_wake hli, inc', by rw [hid_eq]; simp [cs'], by rw [hid_eq]; exact hrm',
            by rw [hpres.generation]; exact hgen_pos⟩,
          fun hft => ?_, by rw [hpres.flight, hpres.send, hpres.send_buffer]; exact hwf_i.flight,
          hwf_i.initial_none.of_frame (by rw [hpres.send])
            (by have same := congrArg conn.SendCold.iw_sent hpres.send_cold; exact same) (by rw [hpres.send]),
          by rw [hpres.state, hpres.send_buffer]; exact hwf_i.listener_empty⟩
        have a1 := (hwf_i.connected (hpres.state ▸ hft)).iss_min
        have a2 := (hwf_i.connected (hpres.state ▸ hft)).iss_le_una
        have a3 := (hwf_i.connected (hpres.state ▸ hft)).una_le_next
        have a4 := (hwf_i.connected (hpres.state ▸ hft)).next_le_max
        have a5 := (hwf_i.connected (hpres.state ▸ hft)).max_lt_limit
        have a6 := (hwf_i.connected (hpres.state ▸ hft)).send_room
        have a7 := (hwf_i.connected (hpres.state ▸ hft)).send_window_limit
        have a8 := (hwf_i.connected (hpres.state ▸ hft)).max_window_limit
        have a9 := (hwf_i.connected (hpres.state ▸ hft)).send_shift_le
        have a10 := (hwf_i.connected (hpres.state ▸ hft)).receive_shift_le
        have a11 := (hwf_i.connected (hpres.state ▸ hft)).irs_min
        have a12 := (hwf_i.connected (hpres.state ▸ hft)).irs_le_next
        have a13 := (hwf_i.connected (hpres.state ▸ hft)).next_le_edge
        have a14 := (hwf_i.connected (hpres.state ▸ hft)).window_limit
        have a15 := (hwf_i.connected (hpres.state ▸ hft)).window_fits_shift
        have a16 := (hwf_i.connected (hpres.state ▸ hft)).edge_lt_limit
        have a17 := (hwf_i.connected (hpres.state ▸ hft)).config_valid
        have a18 := (hwf_i.connected (hpres.state ▸ hft)).estimate_bounded
        have a19 := (hwf_i.connected (hpres.state ▸ hft)).rto_min
        have a20 := (hwf_i.connected (hpres.state ▸ hft)).rto_max
        have a21 := (hwf_i.connected (hpres.state ▸ hft)).keep_alive_from
        have a22 := (hwf_i.connected (hpres.state ▸ hft)).una_since
        have a23 := (hwf_i.connected (hpres.state ▸ hft)).outstanding_since
        have a24 := (hwf_i.connected (hpres.state ▸ hft)).last_heard
        have a25 := (hwf_i.connected (hpres.state ▸ hft)).tx_checksum_mtu
        have a26 := (hwf_i.connected (hpres.state ▸ hft)).congestion_wf
        have a27 := (hwf_i.connected (hpres.state ▸ hft)).fin_sent
        have a28 := (hwf_i.connected (hpres.state ▸ hft)).window_storage
        have a29 := (hwf_i.connected (hpres.state ▸ hft)).probe_since
        have ht := hstep.idle_times_le hft
        refine ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2, by rw [hpres.send]; exact a3,
          by rw [hpres.send]; exact a4, by rw [hpres.send]; exact a5, by rw [hpres.send, sendEnd_congr hpres.send hpres.send_buffer, isnRoom_congr hpres.isn]; exact a6,
          by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8, by rw [hpres.agreed]; exact a9,
          by rw [hpres.agreed]; exact a10, by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
          by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14, by rw [hpres.recv, hpres.agreed]; exact a15,
          by rw [hpres.recv]; exact a16, by rw [hpres.rtt_config]; exact a17, by rw [hpres.rtt]; exact a18,
          by rw [hpres.rtt]; exact a19, by rw [hpres.rtt]; exact a20, ht.1,
          by rw [hpres.retrans_una]; exact Nat.le_trans a22 hnow_ge, ht.2.1, ht.2.2,
          by unfold TxChecksumAndMtuOk; rw [hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a25,
          by unfold CongestionWf; rw [hpres.congestion]; exact a26,
          fun at' hat => by unfold textStart; rw [hpres.send, hpres.send_buffer]; exact a27 at' (hpres.send ▸ hat),
          by rw [hpres.recv, hpres.recv_buffer]; exact a28,
          by rw [hstep.retrans_probe]; exact a29.imp id (fun hle => Nat.le_trans hle hnow_ge),
          inc', by rw [hid_eq]; simp [cs'], by rw [hid_eq]; exact hrm', by rw [hpres.generation]; exact hgen_pos⟩
      closed_inc_ended := fun notOwned =>
        absurd ⟨i, row', slot', by rw [hpres.state]; exact hne_cl, rfl, by rw [hid_eq]; exact hrm'⟩
          notOwned
      reopen_saved_sync := fun _ hftw => by
        obtain ⟨state, opened, seat⟩ :=
          hRows.reopen_saved_sync i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.reopen ▸ hftw)
        exact ⟨hpres.state.trans state, hpres.opened.trans opened,
          TcpLayerTopInv.ReopenSeatIss.of_eqs seat hpres.send hpres.reopen hpres.isn⟩ }
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) :=
    TcpLayerTopFrameHostRows.rowsInv_after
      (way := TcpLayerTopFrameHost.oneWay_of_proto_append step hR hR' (added := []) (by rw [hinc'_proto, List.append_nil]))
      step hR hRows hR' hRel'.clock_inv changed
      (TcpLayerTopFrameHost.changedPairs_of_same step hRows hpres.ends hpres.state) hne_cl
      (fun _ => hpres.reopen)
      (fun n x u member same => by
        change HostEv.conn n x ∈ [he] at member
        rw [List.mem_singleton] at member
        rw [(HostEv.conn.inj member).2] at same
        exact nomatch same)
  have hNB' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · obtain ⟨ta, hta, hle⟩ := rtoFloorOf_kept
            (fun held => hpres.ecn_hold.trans held) hpres.rtt (hNB.rto_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.timer_retx ▸ hne))
          exact ⟨ta, Nat.le_trans hta hnow_ge, by rw [hpres.timer_retx]; exact hle⟩
        · exact hNB.rto_floor j rj c0 ha0 hne
      persist_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · obtain ⟨ta, hta, hle⟩ := hNB.persist_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.timer_persist ▸ hne)
          exact ⟨ta, Nat.le_trans hta hnow_ge, by rw [hpres.timer_persist]; exact hle⟩
        · exact hNB.persist_floor j rj c0 ha0 hne
      persist_at_una := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · have hw := (hNB.persist_at_una i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono (after := s'.clock) (by rw [hf_clk]; exact hclk_le)
          simpa [PersistWake, hpres.timer_persist, hpres.send, hpres.agreed] using hw
        · exact (hNB.persist_at_una j rj c0 ha0).clock_mono (after := s'.clock) (by rw [hf_clk]; exact hclk_le)
      time_wait_exact := fun j rj c0 ha htw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto, hpres.timer_tw]
          change _ ∧ row'.incarnation.tw_at_far = _
          rw [hpres.tw_at_far]
          exact hNB.time_wait_exact i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.state ▸ htw)
        · exact hNB.time_wait_exact j rj c0 ha0 htw
      time_wait_only := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.timer_tw]
          change _ ∧ row'.incarnation.tw_at_far = false
          rw [hpres.tw_at_far]
          exact hNB.time_wait_only i row hslot (by
            simpa only [ClosingTimerInactive, hpres.state, hpres.orphaned] using hne)
        · exact hNB.time_wait_only j rj hsj0 hne
      user_timeout_valid := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.ut_valid
        · exact hNB.user_timeout_valid j rj hsj0
      idle_positive_and_eligible := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.idle_pos_elig
        · exact hNB.idle_positive_and_eligible j rj hsj0
      idle_deadlines_exact := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.idle_deadlines
        · exact hNB.idle_deadlines_exact j rj hsj0
      rtt_min_floor := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.rtt_config]; exact hNB.rtt_min_floor i row hslot
        · exact hNB.rtt_min_floor j rj hsj0
      timers_wake_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · have hw0 := hNB.timers_wake_eq i row hslot
          have hw_set := hpres.timers_settled (by simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0)
          simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw_set
        · exact hNB.timers_wake_eq j rj hsj0 }
  have hDue' : DueInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at hne
          rcases hDue.owed_conn_replies i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with
            (d1 | d2) | held
          · exact Or.inl (Or.inl (hpres.owes_mono d1))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact d2))
          · exact Or.inr (held.frame_reads (by rw [hf_clk]; exact hclk_le)
              (by rw [hinc'_proto]) hpres.state (congrArg (·.iss) hpres.send)
              (congrArg (·.una) hpres.send) (congrArg (·.next) hpres.send)
              (congrArg (·.max) hpres.send) (congrArg (·.first_syn_ack) hpres.send_cold)
              hpres.ack_owed hkept.retry_since hpres.retrans_r2_syn hpres.retrans_count
              hpres.timer_retx (congrArg (·.rto) hpres.rtt)
              (fun held => hpres.ecn_hold.trans held))
        · exact owedHeld_mono (hDue.owed_conn_replies j rj c0 ha0 hne)
            (by rw [hf_clk]; exact hclk_le)
      active_open_syn_due := fun j rj c0 ha hss hnx => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.active_open_syn_due i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.state ▸ hss) (hpres.send ▸ hnx) with (d1 | d2) | ⟨hlt, hr | hfar⟩
          · exact Or.inl (Or.inl (hpres.owes_mono d1))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact d2))
          · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inl (by rw [hpres.timer_retx]; exact hr)⟩
          · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inr (by rw [hpres.rtt]; exact Nat.le_trans hfar (Nat.add_le_add_right hclk_le _))⟩
        · exact (hDue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
            (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hclk_le _))⟩)
      ack_deadline_armed := fun j rj c0 idx rx ha hrx hna hno => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at hrx hna hno
          obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed i row inc idx rx ⟨hslot, hne_cl, hinc_last, hrm⟩ hrx hna hno
          refine ⟨by rw [hpres.state]; exact c1, by rw [hpres.state]; exact c2, by rw [hpres.state]; exact c3, ?_⟩
          rcases c4 with ⟨ha1, ho⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
          · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho⟩
          · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, by rw [hpres.cold_deferred]; exact hcd,
              by rw [hid_eq, hf_clk]; exact hdef.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
        · obtain ⟨c1, c2, c3, c4⟩ := hDue.ack_deadline_armed j rj c0 idx rx ha0 hrx hna hno
          refine ⟨c1, c2, c3, ?_⟩
          rcases c4 with d1 | ⟨d2a, d2b, d2c⟩ | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl ⟨d2a, d2b, by rw [hf_clk]; exact d2c.imp (ackDeferredBelow_mono_local (fun _ _ hx => List.mem_append_left _ hx)) (fun hle => Nat.le_trans hle hclk_le)⟩)
          · exact Or.inr (Or.inr d3)
      unacked_rto_armed := fun j rj c0 t0 ha ht0 => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at ht0
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ ht0
          refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
          rcases hdisj with (ho | hcd) | hr | hfar
          · exact Or.inl (Or.inl (hpres.owes_mono ho))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
          · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
          · exact Or.inr (Or.inr (hfar.of_frame (by rw [hpres.rtt]) (fun h => by rw [hstep.ecn_th]; exact h) hclk_le))
        · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed j rj c0 t0 ha0 ht0
          refine ⟨hlt, ?_⟩
          rcases hdisj with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      unacked_retransmit_armed := fun j rj c0 ha hlt => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.unacked_retransmit_armed i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.send ▸ hlt) with hr | hfar | hl
          · exact Or.inl (by rw [hpres.timer_retx]; exact hr)
          · exact Or.inr (Or.inl (hfar.of_frame (by rw [hpres.rtt]) (fun h => by rw [hstep.ecn_th]; exact h) hclk_le))
          · exact Or.inr (Or.inr (by rw [hpres.state]; exact hl))
        · rcases hDue.unacked_retransmit_armed j rj c0 ha0 hlt with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl (d2.clock_mono hclk_le))
          · exact Or.inr (Or.inr d3)
      zwp_armed := fun j rj c0 b ha hpw hpos => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at hpw
          obtain ⟨h1, h2⟩ := hDue.zwp_armed i row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw (hpres.send_buffer ▸ hpos)
          refine ⟨fun hu => ?_, fun hu => ?_⟩
          · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | ⟨hlt, hr⟩ | hfar
            · exact Or.inl (Or.inl (hpres.owes_mono ho))
            · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
            · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
            · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hlt, by rw [hpres.timer_retx]; exact hr⟩))
            · exact Or.inr (Or.inr (Or.inr (hfar.of_frame (by rw [hpres.rtt]) (fun h => by rw [hstep.ecn_th]; exact h) hclk_le)))
          · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
            · exact Or.inl (Or.inl (hpres.owes_mono ho))
            · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
            · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
            · exact Or.inr (Or.inr (hfar.of_frame (by rw [hpres.rtt]) (fun h => by rw [hstep.ecn_th]; exact h) hclk_le))
        · obtain ⟨h1, h2⟩ := hDue.zwp_armed j rj c0 b ha0 hpw hpos
          refine ⟨fun hu => ?_, fun hu => ?_⟩
          · rcases h1 hu with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (d4.clock_mono hclk_le)))
          · rcases h2 hu with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (d3.clock_mono hclk_le))
      window_waits := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_entries]
          exact hpres.window_waits (((hDue.window_waits i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).host hRows
            (H.clock_inv.row_now_le i row hslot) ⟨hslot, hne_cl, hinc_last, hrm⟩ (es := [.user t uc])
            (by simpa using TcpLayerTopHandshakeRowSpecs.waitQuiet_user (.inl huc)) (by simpa [Entry.time, ht_eq_eff] using hclk_le)).of_frame id (now := hnow_ge))
        · exact hDue.window_waits j rj c0 ha0
      fin_queued_ready := fun j rj c0 ha hq hum hbl hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.fin_queued_ready i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.send ▸ hq) (hpres.send ▸ hum) (hpres.send_buffer ▸ hbl) (hstep.ecn_th ▸ hfree) with (d1 | d2) | shut
          · exact .inl (Or.inl (hpres.owes_mono d1))
          · exact .inl (Or.inr (by rw [hpres.cold_deferred]; exact d2))
          · exact .inr (hpres.send ▸ shut)
        · exact hDue.fin_queued_ready j rj c0 ha0 hq hum hbl hfree
      text_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · exact (hDue.text_kept i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).of_frame
            (fun d => d.imp hpres.owes_mono (fun d => by rw [hpres.cold_deferred]; exact d))
            (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hpres.send])
            (by rw [hpres.send_buffer]) (by rw [hpres.agreed]) (by rw [hpres.agreed])
            (by have same := congrArg conn.SendCold.ts_bytes hpres.send_cold; exact same)
            (by have same := congrArg conn.SendCold.ts_bytes_at hpres.send_cold; exact same) (fun h => hpres.ecn_hold.trans h) (by rw [hpres.timer_persist]) (by rw [hpres.state]; exact id)
        · exact hDue.text_kept j rj c0 ha0
      resend_kept := fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · exact (hDue.resend_kept i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).of_frame
            (fun d => d.imp hpres.owes_mono (fun d => by rw [hpres.cold_deferred]; exact d))
            (by rw [hf_clk]; exact hclk_le) (by rw [hpres.state]; exact id)
            (congrArg (·.iss) hpres.send) (congrArg (·.una) hpres.send) (congrArg (·.next) hpres.send)
            (congrArg (·.max) hpres.send) hkept.retry_since hpres.retrans_r2_syn hpres.retrans_count
        · exact (hDue.resend_kept j rj c0 ha0).mono (by rw [hf_clk]; exact hclk_le)
      fin_queued_progress := fun j rj c0 ha hq => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.fin_queued_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.send ▸ hq) with
            (ho | hcd) | hne | hp | hfar
          · exact Or.inl (Or.inl (hpres.owes_mono ho))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
          · exact Or.inr (Or.inl (by rw [hpres.send]; exact hne))
          · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold)))
          · exact Or.inr (Or.inr (Or.inr (by rw [hpres.rtt]; exact Nat.le_trans hfar (Nat.add_le_add_right hclk_le _))))
        · rcases hDue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Or.inl d3))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans d4 (Nat.add_le_add_right hclk_le _))))
      unsent_progress := fun j rj c0 ha hft hns hpos hum => by
        rw [hf_clk]
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.unsent_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.state ▸ hft) (hpres.state ▸ hns) (hpres.send_buffer ▸ hpos) (hpres.send ▸ hum) with
            (ho | hcd) | hp | hfar
          · exact Or.inl (Or.inl (hpres.owes_mono ho))
          · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
          · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold))
          · exact Or.inr (Or.inr (by rw [hpres.rtt]; exact Nat.le_trans hfar (Nat.add_le_add_right hclk_le _)))
        · rcases hDue.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
          · exact Or.inl d1
          · exact Or.inr (Or.inl d2)
          · exact Or.inr (Or.inr (Nat.le_trans d3 (Nat.add_le_add_right hclk_le _)))
      pending_reset_tracked := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hpres.owes_mono (hDue.pending_reset_tracked i row hslot (hpres.reset ▸ hne))
        · exact hDue.pending_reset_tracked j rj hsj0 hne
      pending_report_pullable := fun _ _ _ ha hno => absurd ha.2.2.2.no_pending_obl hno }
  exact ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩,
    hRel'.only_logged, hRel'.opened⟩

end StatusSet

#print axioms step_status_or_setting_conn_plus

end TcpLayerTopRowsInvPlusHost
