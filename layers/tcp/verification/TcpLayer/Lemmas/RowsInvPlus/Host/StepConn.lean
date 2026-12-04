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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.StepConn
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
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # TcpLayerTopRowsInvPlusHost: the STATUS or setting step on one connection -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section StatusSet
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem step_status_or_setting_conn_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (i : Usize) (row row' : conn.Conn Bf Rn) (uc : UserCall)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hslot : SlotSome mem s i row)
    (hne_cl : row.state ≠ .Closed)
    (hfields :
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.key = s.key ∧ s'.turn = s.turn ∧ s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧ s'.clock = eff)
    (hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = i then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' ((tcpHostForm config.receive_bytes key).clock l now))
    (hkept : SettingRecordsKept row row')
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hsettings_new : ∀ (tr : List (Entry Msg)),
      TcpLayerTopHandshakeStatusSet.SettingsMatch tr row →
      TcpLayerTopHandshakeStatusSet.SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hreads_new : ∀ (tr : List (Entry Msg)),
      TcpLayerTopHandshakeStatusSet.SettingsReads tr row →
      TcpLayerTopHandshakeStatusSet.SettingsReads (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up)
    (hdown : downs xs = []) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId i row) ⟨none, none, .entry (.user t uc)⟩)
    TcpTopInvPlus mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let nm := slotRecordId i row
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopHandshakeStatusSet.step_status_or_setting_conn
    now eff i row row' uc H.toRel heff hslot hne_cl hfields hcnt_eq hrow_eq hstep hnow_ge hnow_le
    huc hsettings_new hreads_new hbelow habove hup hdown
  refine ⟨?_, hAt, hOT⟩
  have hpres := hstep.preserves
  have hnc_uc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by rw [heff, H.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  have hwf_i := hRows.slot_wf i row hslot
  have hinc_ex : ∃ inc, (cs nm).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧ row.generation.val > 0 := by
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
      have hls := (hrm.listen_sync hst).2.1
      unfold listening at hls
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
      have hopen : (entries inc.log).any Entry.openCall = true := by
        have hlc := hls.1.1.1
        unfold lastCall at hlc
        have hx := List.mem_of_head? hlc
        obtain ⟨e, he, hmap⟩ := List.mem_filterMap.mp hx
        apply List.any_eq_true.mpr
        refine ⟨e, List.mem_reverse.mp he, ?_⟩
        cases e with
        | user _ c => cases c <;> simp [Entry.openCall] at hmap ⊢
        | _ => simp at hmap
      unfold connectionLive
      simp [hopen, show ended (proj (entries inc.log)) = false from hrm.not_ended]
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hrm.live_sync (by simp [HasFourTuple, hst])).1
  obtain ⟨htrace', hno'⟩ := TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_or_setting
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t uc htrace hrm.no_pending_obl hent_le huc hlive_uc
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, fun x hx => by
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hev_ok x hx
      · trivial,
     by show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc'.log) inc.start.isReopened
        rw [hinc'_entries]; exact htrace'⟩
  have hres_own_proj : ∀ bs : List (Inc Msg),
      proj (entries (resumedOwn (List.map Inc.toConn (bs ++ [inc'])))) =
      proj (entries (resumedOwn (List.map Inc.toConn (bs ++ [inc])))) := by
    intro bs
    cases bs with
    | nil =>
      simp only [List.nil_append, List.map_singleton, resumedOwn, Inc.toConn, inc']
      split
      · rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry,
            TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ hnc_uc]
      · rfl
    | cons b rest => rfl
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1; rw [hcs_nm] at h0
    generalize init = xs at h0 ⊢
    induction xs with
    | nil => trivial
    | cons a rest ih =>
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at h0 ⊢
        refine ⟨fun hst0 net0 hnet0 => ?_, trivial⟩
        obtain ⟨r1, r2, r3, r4, r5⟩ := h0.1 hst0 net0 hnet0
        exact ⟨r1, by rw [hinc'_proto]; exact r2, by rw [hinc'_proto]; exact r3,
          by rw [hinc'_proto]; exact r4, by simpa only [hinc'_proto] using r5⟩
      | cons b bs =>
        simp only [List.cons_append, IncReopens] at h0 ⊢
        refine ⟨fun hst0 net0 hnet0 => ?_, ih h0.2⟩
        rw [hres_own_proj bs]
        exact h0.1 hst0 net0 hnet0
  have hnot_open : ∀ t0 la, tg.ev ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h0; cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h0
  have hnot_act : ∀ t0 la b0 r0, tg.ev ≠ .entry (.user t0 (.openActive la b0 r0)) := by
    intro t0 la b0 r0 h0; cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h0
  have htot : (subLog nm (toHostLog l)).length = TcpLayerTopHandshakeHostLog.totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1; rw [hcs_nm] at hfl
    simpa [TcpLayerTopHandshakeHostLog.totalOwn] using hfl
  have hstate_same : stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1)
      (awaitsAt nm (toHostLog l ++ [he])) = recordAt cs (toHostLog l) nm := by
    have haw : awaitsAt nm (toHostLog l ++ [he]) = awaitsAt nm (toHostLog l) :=
      TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l) tg
        (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    rw [haw]; unfold recordAt stateOf; rw [hcs_nm]
    have hge_init : TcpLayerTopHandshakeHostLog.totalOwn init ≤ (subLog nm (toHostLog l)).length := by
      rw [htot, TcpLayerTopHandshakeHostLog.totalOwn_append]; omega
    rw [TcpLayerTopHandshakeHostLog.current_append_right init [inc'] (by simp) (by omega),
        TcpLayerTopHandshakeHostLog.current_append_right init [inc] (by simp) hge_init]
    have hsub_eq : (subLog nm (toHostLog l)).length - TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length := by
      rw [htot, TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
        TcpLayerTopHandshakeHostLog.totalOwn_nil]; omega
    have hsub1 : (subLog nm (toHostLog l)).length + 1 - TcpLayerTopHandshakeHostLog.totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub_eq, hsub1, inc', List.take_length]
    rw [List.take_of_length_le (by simp)]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.proj_entries_snoc_user _ _ _ hnc_uc]
    have hl1 : listens (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = listens (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]
    have ha1 : activeOpen (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = activeOpen (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.activeOpen_snoc_status_or_setting _ t uc huc]
    simp [hp1, hl1, ha1]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    exact TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn hR nm tg init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto] at hend; exact absurd hend (by rw [hrm.not_ended]; decide))
      hreop'
      (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;>
        simp [TagOk, Fits, OpensOk, Ev.addressed, Ev.ends, Ev.openCall, tg])
      hinc'_ok (by simp [EvOk, tg]) hnot_open htime_host
      (fun nm' p hne hp => by
        rw [hstate_same] at hp
        have hu := hR.2.2.2.1 (toHostLog l).length nm nm' p hne.symm
        simpa using hu (by simpa using hp))
      (fun t0 la b0 r0 _ hy => False.elim (hnot_act t0 la b0 r0 hy))
  have hsm0 : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc.log) row := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, _⟩ := hrm.settings_sync
    exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    rmi_snoc_status_or_setting hRows hslot hrm hstep hnow_ge huc hno'
      (hsettings_new (entries inc.log) hsm0)
      (hreads_new (entries inc.log) hrm.settings_reads) hent_le
  have hRec' : RecordsInv laws s' cs' := by
    refine recordsInv_step (row' := row') hRec hcnt_eq (fun j hj => by rw [hrow_eq j]; simp [hj])
      (fun n hn => by simp [cs', nm, hn]) hslot (by rw [hrow_eq i]; simp) ?_
    intro old
    have hid_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
    rw [hid_eq]; rw [hcs_nm] at old; simp only [cs', ↓reduceIte]
    exact LastRecords.of_snoc old (ReopenKept.of_same hpres.state hpres.reopen hnow_ge)
      (fun hrr => rowRecords_of_rowStepOk hrr hstep hkept hnow_ge huc rfl hinc'_entries)
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hthl, TcpLayerTopRecoverable.names_append, List.mem_append]
    have hns : names [he] = [nm] := by simp [names, he]
    rw [hns, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ hrm.in_names), Or.inl⟩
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
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ [ev])) = awaitsAt n (toHostLog l) := fun n => by
    rw [hthl]
    by_cases hn : n = nm
    · subst hn; exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l) tg
        (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    · exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_ne (Ne.symm hn) (toHostLog l) tg
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq]; exact h4, h5, by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)]; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq]; exact h5, h6, h7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq] at h4; exact h4, h5, by rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_ne (Ne.symm hne)] at h6; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq] at h5; exact h5, h6, h7⟩ }
  have hslot_ne_nm : ∀ j rj, j ≠ i → slotRecordId j rj ≠ nm := fun j rj hji heq =>
    hji (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
  have hid_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (i = j ∧ row' = rj ∧ inc' = c0) ∨ (j ≠ i ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    intro j rj c0 ⟨hsj, hne_j, hlast_j, hrm_j⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj0⟩
    · rw [hid_eq] at hlast_j
      simp only [cs', ↓reduceIte, List.getLast?_concat, Option.some.injEq] at hlast_j
      exact Or.inl ⟨rfl, rfl, hlast_j⟩
    · have hne_n := hslot_ne_nm j rj hji
      simp only [cs', hne_n, ↓reduceIte] at hlast_j
      exact Or.inr ⟨hji, hsj0, hne_j, hlast_j, hrm_other_back _ _ _ hne_n hrm_j⟩
  have hreop_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllReopenClean (cs' n) := by
    intro n hn c0 hc0 y m hre
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hRows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) y m hre
      · exact hRows.reopen_no_syn_data nm hn inc hinc_mem y m hre
    · simp only [cs', hnn, ↓reduceIte] at hc0; exact hRows.reopen_no_syn_data n hn c0 hc0 y m hre
  have hlis_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllListenStartClean (cs' n) := by
    intro n hn c0 hc0 hns
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hRows.listen_start_clean nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) hns
      · have hns0 : nextStart inc.toConn = .listen := by
          unfold nextStart Conn.proto at hns ⊢
          rw [show proj (entries inc'.log) = proj (entries inc.log) from hinc'_proto] at hns
          exact hns
        have hsp := hRows.listen_start_clean nm hn inc hinc_mem hns0
        rw [Uniq.startPrefix_proj_eq_takeWhile] at hsp ⊢
        rw [show proj (entries inc'.log) = proj (entries inc.log) from hinc'_proto]
        exact hsp
    · simp only [cs', hnn, ↓reduceIte] at hc0; exact hRows.listen_start_clean n hn c0 hc0 hns
  have hws' : ∀ n ∈ names (toHostLog (l ++ [ev])), ∀ c0 ∈ cs' n, Uniq.SynsWsConsistent c0.proto := by
    intro n hn c0 hc0
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hRows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci)
      · rw [hinc'_proto]; exact hRows.all_syns_ws nm hn inc hinc_mem
    · simp only [cs', hnn, ↓reduceIte] at hc0; exact hRows.all_syns_ws n hn c0 hc0
  have hRows' : RowsInv mem laws config key s' cs' (l ++ [ev]) :=
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, hcnt_eq.trans hn, hle⟩
      gen_mono := fun j rj g hsj hnm => by
        rw [hnames_iff] at hnm
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.generation]; exact hRows.gen_mono i row g hslot hnm
        · exact hRows.gen_mono j rj g hsj0 hnm
      cold_mask_sound := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · exact hstep.cold_mask_sound
        · exact hRows.cold_mask_sound j rj hsj0
      live_no_reset := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.reset]; exact hRows.live_no_reset i row hslot (hpres.state ▸ hne)
        · exact hRows.live_no_reset j rj hsj0 hne
      live_no_close_report := fun j rj hsj hne => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.reports_close]; exact hRows.live_no_close_report i row hslot (hpres.state ▸ hne)
        · exact hRows.live_no_close_report j rj hsj0 hne
      est_fin_none := fun j rj hsj hst => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.send]; exact hRows.est_fin_none i row hslot (hpres.state ▸ hst)
        · exact hRows.est_fin_none j rj hsj0 hst
      est_recv_fin := fun j rj hsj hst => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.recv]; exact hRows.est_recv_fin i row hslot (hpres.state ▸ hst)
        · exact hRows.est_recv_fin j rj hsj0 hst
      rx_shift_eq := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.recv_buffer]; exact hRows.rx_shift_eq i row hslot
        · exact hRows.rx_shift_eq j rj hsj0
      retrans_limits_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hstep.retrans_r2_syn]; exact hRows.retrans_limits_wf i row hslot
        · exact hRows.retrans_limits_wf j rj hsj0
      syn_una_iss_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.state, hpres.send]; exact hRows.syn_una_iss_sync i row hslot (hpres.state ▸ hft)
        · exact hRows.syn_una_iss_sync j rj hsj0 hft
      ts_offset_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } :=
            congrArg (fun cold : conn.SendCold => { cold with active_ts_offer := row'.send_cold.active_ts_offer }) hpres.send_cold
          rw [hsc, hpres.ends]; exact hRows.ts_offset_sync i row hslot (hpres.state ▸ hft)
        · exact hRows.ts_offset_sync j rj hsj0 hft
      receive_shift_sync := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.agreed, hpres.state]; exact hRows.receive_shift_sync i row hslot (hpres.state ▸ hft)
        · exact hRows.receive_shift_sync j rj hsj0 hft
      pre_sync_clean := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · rw [hpres.state, hpres.send, hpres.recv, hpres.recv_buffer, hpres.agreed, hpres.early]
          exact hRows.pre_sync_clean i row hslot
        · exact hRows.pre_sync_clean j rj hsj0
      send_max_le_buf := fun j rj hsj hft => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨_, hsj0⟩
        · unfold textStart; rw [hpres.send, hpres.send_buffer]
          exact hRows.send_max_le_buf i row hslot (hpres.state ▸ hft)
        · exact hRows.send_max_le_buf j rj hsj0 hft
      reopen_no_syn_data := hreop_clean'
      listen_start_clean := hlis_clean'
      all_syns_ws := hws'
      slot_wf := fun j rj hsj => by
        rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj0⟩
        · refine ⟨hpres.recv_buffer ▸ hwf_i.recv_ring, hpres.send_buffer ▸ hwf_i.send_ring,
            hpres.recv_buffer ▸ hwf_i.recv_storage, hpres.send_buffer ▸ hwf_i.send_storage,
            hpres.early ▸ hwf_i.early_rows, hpres.sacked ▸ hwf_i.sacked_rows,
            by unfold TcpLayerSackInv.SackBoardInv
               change TcpLayerSackInv.RunsInv (runsLaw laws) row'.sacked (row'.send.una.val + 1) row'.send.max.val
               rw [hpres.sacked, hpres.send]; exact hwf_i.sack_board,
            by rw [hpres.early, hpres.recv, hpres.recv_buffer]; exact hwf_i.early_runs,
            hstep.ack_delay_le, hstep.challenge_le, hstep.keep_alive_ms, hstep.user_timeout_ms,
            hstep.idle_off_iff, fun hcl => absurd (hpres.state ▸ hcl) hne_cl,
            fun hli => ⟨hstep.listen_wake hli, inc', by rw [hid_eq]; simp [cs'], by rw [hid_eq]; exact hrm',
              by rw [hpres.generation]; exact hgen_pos⟩,
            fun hft => ?_⟩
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
        · have hne_n := hslot_ne_nm j rj hji
          have hwf := hRows.slot_wf j rj hsj0
          refine { hwf with
              listener := fun hl => ?_
              connected := fun hf => ?_ }
          · obtain ⟨w, c0, hlast, hm, hg⟩ := hwf.listener hl
            exact ⟨w, c0, by simp [cs', hne_n, hlast], hrm_other _ _ _ hne_n hm, hg⟩
          · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
              a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hg⟩ :=
              hwf.connected hf
            exact { (hwf.connected hf) with
                matched := ⟨c0, by simp [cs', hne_n, hlast], hrm_other _ _ _ hne_n hm, hg⟩ }
      closed_inc_ended := fun n hn c0 hc0 hnot_own => by
        have hn0 := (hnames_iff n).mp hn
        have hc0_old : c0 ∈ cs n := by
          by_cases hnn : n = nm
          · subst hnn; simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hci | rfl
            · rw [hcs_nm]; exact List.mem_append_left _ hci
            · exact absurd ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hpres.state]; exact hne_cl, hid_eq, hrm'⟩ hnot_own
          · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
        have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
          rintro ⟨j, rj, hsj, hne_j, hid, hrm_j⟩
          by_cases hji : j = i
          · subst hji
            have hr_eq : rj = row := Option.some.inj (ok_inj ((slotSome_row hsj).symm.trans (slotSome_row hslot)))
            subst hr_eq; subst hid
            have hc0' : c0 ∈ cs' nm := hc0
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0'
            rcases hc0' with hci | rfl
            · have hlink := hrec_nm.2.1; rw [hcs_nm] at hlink
              have hend0 := TcpLayerTopTimersTickFrameLog.ended_of_dropLast none (init ++ [inc]) hlink c0 (by simpa using hci)
              rw [hrm_j.not_ended] at hend0; cases hend0
            · exact hnot_own ⟨j, row', (hslot_cases j row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hpres.state]; exact hne_cl, hid_eq, hrm'⟩
          · have hne_n : n ≠ nm := hid ▸ hslot_ne_nm j rj hji
            exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hne_j, hid,
              hrm_other _ _ _ hne_n hrm_j⟩
        obtain ⟨hend, hrest, _⟩ := hRows.closed_inc_ended n hn0 c0 hc0_old hnot_own_old
        refine ⟨hend, hrest, fun hrec' =>
          closed_ack_of_recoverable_latest_local hR' (hreop_clean' n hn) (hlis_clean' n hn)
            (hws' n hn c0 hc0)
            (fun e he' ta hta => by rw [← hRel'.clock_inv.clock_eq]; exact hRel'.clock_inv.host_time_le e he' ta hta)
            hrec' hn hc0 hend⟩
      unique_tcb := fun j1 j2 r1 r2 hij hs1 hs2 hf1 hf2 => by
        rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
          rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hij
        · rw [hpres.ends]; exact hRows.unique_tcb i j2 row r2 hij hslot h2 (hpres.state ▸ hf1) hf2
        · rw [hpres.ends]; exact hRows.unique_tcb j1 i r1 row hij h1 hslot hf1 (hpres.state ▸ hf2)
        · exact hRows.unique_tcb j1 j2 r1 r2 hij h1 h2 hf1 hf2
      unique_listen := fun j1 j2 r1 r2 hij hs1 hs2 hl1 hl2 hp' => by
        rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;>
          rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hij
        · rw [hpres.bound]; exact hRows.unique_listen i j2 row r2 hij hslot h2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp')
        · rw [hpres.bound]; exact hRows.unique_listen j1 i r1 row hij h1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp')
        · exact hRows.unique_listen j1 j2 r1 r2 hij h1 h2 hl1 hl2 hp'
      reopen_saved_sync := fun j rj c0 ha hftw => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hji, ha0⟩
        · obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody, hbodySeat⟩ :=
            hRows.reopen_saved_sync i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.reopen ▸ hftw)
          have hpre_eq : init = pre ++ [prev] := by
            have h1 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by rw [← hcs_nm, hcs_eq]; simp
            exact (List.append_inj' h1 rfl).1
          refine ⟨by rw [hpres.state]; exact r1, r2, sv, pre, prev, by rw [hpres.reopen]; exact hsv,
            by rw [hid_eq]; simp [cs', hpre_eq], ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hbodySeat hpres.send hpres.reopen hpres.isn⟩
          have hbody1 := TcpLayerTopTimersTickSlot.reopenBody_now_mono hbody hnow_ge
          have hbody2 := reopenBody_latest_settings_local (inc' := inc') (row' := row')
            hbody1 rfl (by rw [hinc'_entries]; exact hsettings_new (entries inc.log) hsm0)
            hstep.keep_alive_ms hstep.user_timeout_ms
          simpa [hpres.reopen, hpres.ends, hpres.recv_buffer] using hbody2
        · obtain ⟨r1, r2, sv, pre, prev, hsv, hcs_eq, hbody, hbodySeat⟩ := hRows.reopen_saved_sync j rj c0 ha0 hftw
          exact ⟨r1, r2, sv, pre, prev, hsv, by simp [cs', hslot_ne_nm j rj hji, hcs_eq], hbody, hbodySeat⟩ }
  have hNB' : NotBeforeInv mem laws s' cs' (l ++ [ev]) :=
    { rto_floor := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · obtain ⟨ta, hta, hle⟩ := hNB.rto_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.timer_retx ▸ hne)
          exact ⟨ta, Nat.le_trans hta hnow_ge, by rw [hpres.rtt, hpres.timer_retx]; exact hle⟩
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
          rw [hpres.tw_at_far]; exact hNB.time_wait_only i row hslot (hpres.state ▸ hne)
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
  have hDue' : DueInv mem laws s' cs' (l ++ [ev]) :=
    { owed_conn_replies := fun j rj c0 ha hne => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rw [hinc'_proto] at hne
          rcases hDue.owed_conn_replies i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with d1 | d2
          · exact Or.inl (hpres.owes_mono d1)
          · exact Or.inr (by rw [hpres.cold_deferred]; exact d2)
        · exact hDue.owed_conn_replies j rj c0 ha0 hne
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
      fin_queued_ready := fun j rj c0 ha hq hum hbl hfree => by
        rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨_, ha0⟩
        · rcases hDue.fin_queued_ready i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
              (hpres.send ▸ hq) (hpres.send ▸ hum) (hpres.send_buffer ▸ hbl) (hstep.ecn_th ▸ hfree) with d1 | d2
          · exact Or.inl (hpres.owes_mono d1)
          · exact Or.inr (by rw [hpres.cold_deferred]; exact d2)
        · exact hDue.fin_queued_ready j rj c0 ha0 hq hum hbl hfree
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
    hRel'.no_wire_close, hRel'.no_rtt_cleared, hRel'.open_first⟩

end StatusSet

#print axioms step_status_or_setting_conn_plus

end TcpLayerTopRowsInvPlusHost
