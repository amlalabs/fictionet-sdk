import TcpLayer.Lemmas.Handshake.RowSpecs.SettingChangedDue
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
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Late.AnsweredKept
import TcpLayer.Lemmas.Handshake.StatusSet.ResendKept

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
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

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
    (hreads_new : ∀ (tr : List (Entry Msg)), phase anyAgreed (proj tr) = rowPhase row →
      TcpLayerTopHandshakeStatusSet.SettingsReads tr row →
      TcpLayerTopHandshakeStatusSet.SettingsReads (tr ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc]) row')
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc)⟩).up)
    (hdown : downs xs = [])
    (hr2 : ∀ clock : U64, row'.now.val ≤ clock.val → clock.val ≤ eff.val →
      TcpLayerTopStreamResendGate.R2Blocked row clock → row'.owes = true ∨
        TcpLayerTopStreamResendGate.R2Blocked row' clock := by exact fun _ _ _ => .inr)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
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
  obtain ⟨hAt, _, related, _⟩ := TcpLayerTopHandshakeStatusSet.step_same_state_user_conn (hs'_ck := hs'_ck) (hs'_dev := hs'_dev)
    now eff i row row' uc H.toRel hR hRows hNB hDue heff hslot hne_cl owned hfields hcnt_eq
    (by simpa only [TcpLayerTopHandshakeStatusSet.sameStateUserRow_of_ne_release _ _ notRelease] using hrow_eq)
    hstep hts hnow_ge hnow_le
    (Or.inl huc) (fun _ => hsettings_new) (fun _ => hreads_new) hbelow habove hup hdown
    (fun eq => (notRelease eq).elim) hkept.retry_since hr2
  simp only [notRelease, ↓reduceIte] at hAt related
  obtain ⟨hRel', hOT⟩ := related (lastRulesOk_append H.kept.allowed.2.2.2.2.2.2 (by simp [CallsEv.sizeQuiet])
    fun e member => by
      rw [List.mem_singleton.mp member]
      cases uc <;> first | rfl | exact (notRelease rfl).elim)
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
    (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t uc htrace hrm.no_pending_obl hent_le (Or.inl huc) hlive_uc
  have hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
      (hreads_new (entries inc.log)
        ((TcpLayerTopDataAgreedIndep.phase_agreed_indep _ _ _).trans hrm.phase_eq) hrm.settings_reads) hent_le
  have hRec' : RecordsInv deviceMtu laws s' cs' := by
    refine recordsInv_step (row' := row') hRec hcnt_eq (fun j hj => by rw [hrow_eq j]; simp [hj])
      (fun n hn => by simp [cs', nm, hn]) hslot (by rw [hrow_eq i]; simp) ?_
      (fun _ => .of_open (by rw [hpres.state]; exact hne_cl))
    intro old
    have hid_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
    rw [hid_eq]; rw [hcs_nm] at old; simp only [cs', ↓reduceIte]
    refine old.of_snoc
      (expiry := fun expiry => expiry.frame_entries hpres.state hpres.timer_retx hinc'_entries rfl
        (by
          change activeOpen (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = activeOpen inc.log
          rw [← List.append_assoc]
          exact TcpLayerTopHandshakeStatusSet.activeOpen_snoc_status_or_setting inc.log t uc huc)
        (by simp [TcpLayerSynExpiry.Arm])
        (by rw [TcpLayerTopHandshakeStatusSet.rtoAfter_snoc_user _ _ _ _ _ hnc_uc]))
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
      places := by
        simp only [TcpLayerTopStart.placesOf, hpres.recv_buffer, hpres.send_buffer, hpres.early, hpres.sacked]
      host_generation := hs'_gen
      cs_nm := hcs_nm
      cs'_nm := by simp [cs', nm]
      cs'_other := fun n hn => by simp [cs', nm, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      match0 := hrm
      quiet := fun h0 member => by
        change h0 ∈ [he] at member
        rw [List.mem_singleton] at member
        exact ⟨tg, member, quietCall uc t huc, rfl⟩
      clk_le := by rw [hf_clk]; exact hclk_le
      reports_owed := fun owed => by rw [hf_rep]; exact owed }
  have changed : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) i row' inc' :=
    { toRowClauses := hid_eq ▸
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
          by rw [hid_eq, hpres.recv_buffer]; exact hwf_i.recv_storage,
          by rw [hid_eq, hpres.send_buffer]; exact hwf_i.send_storage,
          by rw [hid_eq]; exact hwf_i.stored.kept (hpres.places laws) fun gone => (LetGo.not_of_held owned gone).elim,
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
          by rw [hpres.state, hpres.send_buffer, hpres.retrans_first]; exact hwf_i.unconnected_empty,
          by rw [hpres.retrans_first, hpres.send]; exact hwf_i.deferred_first⟩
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
        have a23 := (hwf_i.connected (hpres.state ▸ hft)).retry_since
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
        · exact ((hNB.persist_at_una i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono (after := s'.clock)
            (by rw [hf_clk]; exact hclk_le)).of_frame hpres.timer_persist hpres.send (by rw [hpres.send_buffer])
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
    TcpLayerTopFrameHostDue.due_after_rows (by rw [hf_clk]; exact hclk_le) (fun _ _ => List.mem_append_left _) hDue
      (fun j rj c0 ha => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
        · exact .inl (hpres.changedDue hkept.retry_since hDue ⟨hslot, hne_cl, hinc_last, hrm⟩ (by rw [hf_clk]; exact hclk_le)
              (fun _ _ => List.mem_append_left _) rfl hinc'_proto (by
                rw [hinc'_entries]
                exact hpres.window_waits (hr2 _ (Nat.le_refl _) hnow_le) (((hDue.window_waits i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).host hRows
                  (H.clock_inv.row_now_le i row hslot) ⟨hslot, hne_cl, hinc_last, hrm⟩ (es := [.user t uc])
                  (by simpa using TcpLayerTopHandshakeRowSpecs.waitQuiet_user (.inl huc))
                  (by simpa [Entry.time, ht_eq_eff] using hclk_le)).of_frame id (now := hnow_ge)))
              (by
                rw [hf_clk]
                exact (hDue.resend_kept i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).of_setting hpres hclk_le hnow_ge (hr2 _ hnow_le (Nat.le_refl _))
                  (TcpLayerLetGo.answered_kept hinc'_entries (by simp) (by rw [hinc'_proto]; exact fun _ => id))))
        · exact .inr ha0)
      (fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hpres.owes_mono (hDue.pending_reset_tracked i row hslot (hpres.reset ▸ hne))
        · exact hDue.pending_reset_tracked j rj hsj0 hne)
  exact ⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue, ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩,
    hRel'.only_logged, hRel'.opened⟩

end StatusSet

#print axioms step_status_or_setting_conn_plus

end TcpLayerTopRowsInvPlusHost
