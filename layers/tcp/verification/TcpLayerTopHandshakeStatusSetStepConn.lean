import TcpLayerTopStreamClosed
import TcpLayerTopHandshakeRowSpecs
import TcpLayerTopTimersTickCalmMask
import TcpLayerUser
import TcpLayerTopHandshakeUserTrace
import TcpLayerTopHandshakeHostLog
import RfcFormTcpUniq
import TcpLayerTopTimersTickSlot
import TcpLayerTopCloseLog
import TcpLayerTopDataRelOnTime
import TcpLayerTopDataUserHelpers
import TcpLayerTopHandshakeStatusSetObservers
import TcpLayerTopHandshakeStatusSetTimes
import TcpLayerTopHandshakeStatusSetRowStep

/-! # TcpLayerTopHandshakeStatusSet: the TcpTopRel step that updates one live slot with SettingPreserves -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

set_option maxHeartbeats 800000 in
/-- Step `TcpTopRel` when slot `i` (currently live, non-`Closed`, record `nm`) is
updated to `row'` preserving all structural fields (`RowStepOk`) and
appending `.host (.conn nm ⟨none, none, .entry (.user t uc)⟩)` (`Status` or one
of the RFC-visible `Set` calls). -/
theorem step_status_or_setting_conn {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (i : Usize) (row row' : conn.Conn Bf Rn) (uc : UserCall)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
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
    (hstep : RowStepOk row row' ((tcpHostForm config.receive_bytes key).clock l now))
    (hnow_ge : row.now.val ≤ row'.now.val) (hnow_le : row'.now.val ≤ eff.val)
    (huc : IsStatusOrSetting uc)
    (hsettings_new : ∀ (tr : List (Entry Msg)),
      SettingsMatch tr row →
      SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hreads_new : ∀ (tr : List (Entry Msg)),
      SettingsReads tr row →
      SettingsReads (tr ++ [.user ((tcpHostForm config.receive_bytes key).clock l now) uc]) row')
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes key).clock l now) uc)⟩).up)
    (hdown : downs xs = []) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (slotRecordId i row) ⟨none, none, .entry (.user t uc)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let nm := slotRecordId i row
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  have hpres := hstep.preserves
  have htw_far : row'.tw_at_far = row.tw_at_far := hpres.tw_at_far
  have hnc_uc : uc ≠ .close := ne_close_of_isStatusOrSetting huc
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right now.val (r.latest l)
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by
    rw [toHostLog_append]; rfl
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl hle_lat
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> simp [owedFrom, HostCalls.owedStep, noDeferredReply, ev, he]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> simp [pendingReportsFrom, HostCalls.reportsStep, ev]
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hwf_i := hrows.slot_wf i row hslot
  have hinc_ex : ∃ inc, (cs nm).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc ∧ row.generation.val > 0 := by
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen => exact (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst).2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst]) with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hm, hgp⟩
      exact ⟨inc, hlast, hm, hgp⟩
  obtain ⟨inc, hinc_last, hrm, hgen_pos⟩ := hinc_ex
  have hcs_split : ∃ init, cs nm = init ++ [inc] := by
    cases hcs : cs nm with
    | nil => rw [hcs] at hinc_last; cases hinc_last
    | cons a rest =>
      rw [hcs] at hinc_last
      have hne : a :: rest ≠ [] := by simp
      have hlast : (a :: rest).getLast hne = inc := by
        rw [List.getLast?_eq_getLast_of_ne_nil hne] at hinc_last
        exact Option.some.inj hinc_last
      exact ⟨(a :: rest).dropLast, by rw [← hlast, List.dropLast_append_getLast hne]⟩
  obtain ⟨init, hcs_nm⟩ := hcs_split
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hinc'_entries : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = entries (inc.carried ++ inc.own) ++ [.user t uc]
    rw [← List.append_assoc, entries_snoc_entry]
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_entries, proj_snoc_user _ _ _ hnc_uc]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hreads.1 nm hrm.in_names
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hinc_ok
  have htime_host : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb
    subst htb
    exact Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [ht_eq_eff]; exact hclk_le)
  have hent_le : ∀ e ∈ entries inc.log, e.time ≤ t :=
    mem_inc_entries_time_le hreads hrm.in_names hinc_mem (fun e he ta hta =>
      Nat.le_trans (hRel.clock_inv.host_time_le e he ta hta) (by rw [ht_eq_eff]; exact hclk_le))
  have hlive_uc : uc = .status → connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    intro _
    cases hst : row.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      exact connectionLive_of_listening inc.agreed (entries inc.log) inc.start.isReopened
        (hrm.listen_sync hst).2.1
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hrm.live_sync (by simp [HasFourTuple, hst])).1
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_status_or_setting
    (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t uc
    htrace hrm.no_pending_obl hent_le huc hlive_uc
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hev_ok x hx
      · trivial
    · show EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc'.log) inc.start.isReopened
      rw [hinc'_entries]; exact htrace'
  have hreop' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1
    rw [hcs_nm] at h0
    exact incReopens_snoc_last_user init inc t uc hnc_uc h0
  have hnot_open : ∀ t0 la, tg.ev ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h; cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h
  have hnot_act : ∀ t0 la b0 r0, tg.ev ≠ .entry (.user t0 (.openActive la b0 r0)) := by
    intro t0 la b0 r0 h; cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.2.2.2.2.2.1
    rw [hcs_nm] at hfl
    simpa [totalOwn] using hfl
  have hstate_same : stateOf (init ++ [inc']) ((subLog nm (toHostLog l)).length + 1)
      (awaitsAt nm (toHostLog l ++ [he])) = recordAt cs (toHostLog l) nm := by
    have haw : awaitsAt nm (toHostLog l ++ [he]) = awaitsAt nm (toHostLog l) :=
      awaitsAt_snoc_non_open nm (toHostLog l) tg (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    rw [haw]
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm (toHostLog l)).length := by
      rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub_eq : (subLog nm (toHostLog l)).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub1 : (subLog nm (toHostLog l)).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub_eq, hsub1, inc', List.take_length]
    have htake1 : (inc.own ++ [Ev.entry (.user t uc)]).take (inc.own.length + 1) = inc.own ++ [Ev.entry (.user t uc)] := by
      rw [List.take_of_length_le (by simp)]
    rw [htake1]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, proj_entries_snoc_user _ _ _ hnc_uc]
    have hl1 : listens (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = listens (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]
    have ha1 : activeOpen (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = activeOpen (inc.carried ++ inc.own) := by
      rw [← List.append_assoc, activeOpen_snoc_status_or_setting _ t uc huc]
    simp [hp1, hl1, ha1]
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    exact hostReads_snoc_existing_conn hreads nm tg init inc hrm.in_names hcs_nm
      (fun hend => by rw [hinc'_proto] at hend; exact False.elim (by rw [hrm.not_ended] at hend; cases hend))
      hreop' (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;>
        simp [TagOk, Fits, OpensOk, Ev.addressed, Ev.ends, Ev.openCall, tg]) hinc'_ok
      (by simp [EvOk, tg]) hnot_open htime_host
      (fun nm' p hne hp => by
        rw [hstate_same] at hp
        have hu := hreads.2.2.2.1 (toHostLog l).length nm nm' p (Ne.symm hne)
        simpa using hu (by simpa using hp))
      (fun t0 la b0 r0 _ hy => False.elim (hnot_act t0 la b0 r0 hy))
  have hAllow' : r.Allowed (l ++ [ev]) := by
    obtain ⟨_, hq, hp, _, hicmp, _⟩ := hRel.kept.allowed
    refine ⟨⟨cs', hreads'⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd', ?_, ?_⟩
    · exact unmatchedIcmpOk_append hicmp (by
        intro x hx ti error
        rw [List.mem_singleton] at hx
        subst x
        exact fun eq => nomatch eq)
    · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hbelow]
      simp [ev, he, tg, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, habove]
      simp [ev, he, tg, nm, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simpa [ev, CallsEv.up] using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append, hdown]
      exact forall₂_append hRel.kept.down (by simp [ev, he, tg, CallsEv.down, HostEv.down, Tagged.down, TcpProtoSpec.Ev.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (i = j ∧ row' = rj) ∨ (j ≠ i ∧ SlotSome mem s j rj) := by
    intro j rj
    constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_eq] at hn; rw [hrow_eq j] at hr
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hji, ↓reduceIte] at hr; exact Or.inr ⟨hji, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n, hn, hi, _⟩ := hslot
        exact ⟨n, hcnt_eq.trans hn, hi, by rw [hrow_eq i]; simp⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_id_eq : slotRecordId i row' = nm := by simp [slotRecordId, nm, hpres.generation]
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun heq => heq ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ [ev])) = awaitsAt n (toHostLog l) := by
    intro n; rw [hthl]
    by_cases hnn : n = nm
    · subst hnn; exact awaitsAt_snoc_non_open nm (toHostLog l) tg (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
    · exact awaitsAt_snoc_ne (Ne.symm hnn) (toHostLog l) tg
  -- `RowMatchesInc` for the updated row `(row', inc')`
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' := by as_aux_lemma =>
    have hst_eq : row'.state = row.state := hpres.state
    have hset_old : SettingsMatch (entries inc.log) row := by
      obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ := hrm.settings_sync
      exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩
    have hset_sync := hsettings_new (entries inc.log) hset_old
    refine
      { in_names := (hnames_iff nm).mpr hrm.in_names
        crossing_offers := by
          rw [hinc'_proto]
          exact crossingOffers_of_same hrm.crossing_offers hst_eq (by rw [hpres.agreed])
            rfl rfl rfl rfl rfl
        not_ended := by rw [hinc'_proto]; exact hrm.not_ended
        not_awaiting_rst := by rw [hinc'_proto]; exact hrm.not_awaiting_rst
        not_pending_abort := by rw [hinc'_proto]; exact hrm.not_pending_abort
        no_abort_call := by
          rw [hinc'_entries, List.any_append]
          have hu_na : (Entry.user t uc : Entry Msg).abortCall = false := by
            cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
          simp [hrm.no_abort_call, hu_na]
        no_owed_rst := by rw [hinc'_proto]; exact hrm.no_owed_rst
        no_pending_obl := by rw [hinc'_entries]; exact hno'
        sent_le_now := fun t0 ht0 => by
          rw [hinc'_proto, hrm.sent_le_now t0 (Nat.le_trans hnow_ge ht0), hrm.sent_le_now row'.now.val hnow_ge]
        pair_eq := fun hft => by rw [hpres.ends]; exact hrm.pair_eq (hst_eq ▸ hft)
        phase_eq := by rw [hinc'_proto, hrm.phase_eq]; simp [rowPhase, hst_eq, hpres.send]
        listening_eq := by rw [hinc'_entries, listening_snoc_status_or_setting _ t uc huc, hrm.listening_eq, hst_eq]
        listen_sync := fun hlis => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrm.listen_sync (hst_eq ▸ hlis)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = true
            rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]; exact h1
          · rw [hinc'_entries, listening_snoc_status_or_setting _ t uc huc]; exact h2
          · rw [hinc'_proto]; exact h3
          · rw [haw_eq, hpres.bound, hpres.ends]; exact h4
          · intro e he0
            rw [hinc'_entries, List.mem_append, List.mem_singleton] at he0
            rcases he0 with hold | rfl
            · rw [hpres.bound]; exact h5 e hold
            · cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at huc <;> trivial
          · intro x hx
            rw [hthl, subLog_snoc_eq] at hx
            have hle_own : inc.own.length ≤ (subLog nm (toHostLog l)).length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
            have hlen_eq : (subLog nm (toHostLog l) ++ [tg]).length - inc'.own.length =
                (subLog nm (toHostLog l)).length - inc.own.length := by
              simp [inc']
            rw [hlen_eq, List.drop_append_of_le_length (by omega), List.mem_append, List.mem_singleton] at hx
            rcases hx with hold | rfl
            · exact h6 x hold
            · rfl
        syn_sent_syns := fun hss s0 hs0 => by
          by_cases hmx : row'.send.max = row'.send.iss
          · have hnil := (hrm.unsent_syn_no_syns (by rw [← hst_eq, hss]; trivial) (by rw [← hpres.send, hmx])).1
            rw [hinc'_proto, hnil] at hs0; cases hs0
          · have beforeWf := (hrows.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              (by simp [HasFourTuple, ← hst_eq, hss])
            have ordered : row'.send.iss.val ≤ row'.send.max.val := by
              rw [hpres.send]
              exact Nat.le_trans beforeWf.2.1 (Nat.le_trans beforeWf.2.2.1 beforeWf.2.2.2.1)
            have sent : row'.send.iss < row'.send.max := by
              change row'.send.iss.val < row'.send.max.val
              have unequal : row'.send.iss.val ≠ row'.send.max.val :=
                fun equal => hmx (UScalar.eq_of_val_eq equal.symm)
              omega
            obtain ⟨hot, hecn⟩ := hstep.syn_opts_ok
              ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, sent⟩))
            rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
            exact hrm.syn_sent_syns (hst_eq ▸ hss) s0 (by rwa [← hinc'_proto])
        syn_recv_passive := fun hsr => by
          rw [hinc'_proto, hpres.opened, hpres.reopen]
          exact hrm.syn_recv_passive (hst_eq ▸ hsr)
        syn_recv_reopened := fun hsr hre => by
          rw [hpres.reopen]; exact hrm.syn_recv_reopened (hst_eq ▸ hsr) hre
        syn_recv_not_resumed := fun hsr => hrm.syn_recv_not_resumed (hst_eq ▸ hsr)
        syn_recv_crossing_offer := by
          rw [hinc'_proto]
          have hcross := congrArg conn.SendCold.crossing hpres.send_cold
          change row'.send_cold.crossing = row.send_cold.crossing at hcross
          intro hsr hcr
          have hoff := (hstep.syn_opts_ok
            ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
          exact TcpLayerTopInv.synRecvCrossingOffer_of_same hrm.syn_recv_crossing_offer hst_eq hcross
            hoff rfl hsr hcr
        syn_recv_listen_carried := fun hsr hop hftw => by
          have hsr0 : row.state = .SynReceived := hst_eq ▸ hsr
          obtain ⟨h1, h2, h3, h4, haw, h5, h6⟩ :=
            hrm.syn_recv_listen_carried hsr0 (hpres.opened ▸ hop) (hpres.reopen ▸ hftw)
          have haw' : awaitsAt nm (toHostLog (l ++ [ev])) =
              some ⟨boundToAddr row'.bound, UInt16.ofNat row'.ends.local_port.val, none⟩ := by
            rw [haw_eq, hpres.bound, hpres.ends]; exact haw
          have hloc_back : ∀ (net0 : Network), (∀ a, boundToAddr row'.bound = some a → net0.localAddress = a) →
              ∀ a, boundToAddr row.bound = some a → net0.localAddress = a := by
            intro net0 hloc a ha; exact hloc a (by rw [hpres.bound]; exact ha)
          have hne_start : phase inc.agreed (proj (entries inc.log)) ≠ .start := by
            change phase inc.agreed inc.proto ≠ .start
            rw [hrm.phase_eq]; simp [rowPhase, hsr0]
          have hinc'_log_eq : inc'.log = inc.log ++ [.entry (.user t uc)] := by
            simp [Conn.log, inc', List.append_assoc]
          have hlc_eq : listenCarried inc'.agreed inc'.log =
              if isListenerSetting uc then listenCarried inc.agreed inc.log ++ [.entry (.user t uc)]
              else listenCarried inc.agreed inc.log := by
            change listenCarried inc.agreed inc'.log = _
            rw [hinc'_log_eq]
            exact listenCarried_snoc_user_of_ne_start inc.agreed inc.log t uc hnc_uc hne_start
          dsimp only
          cases hls : isListenerSetting uc with
          | false =>
            simp only [hls, Bool.false_eq_true, ↓reduceIte] at hlc_eq
            rw [hlc_eq]
            exact ⟨h1, h2, h3, h4, haw', fun e he => by rw [hpres.bound]; exact h5 e he,
              fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => h6 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)⟩
          | true =>
            simp only [hls, ↓reduceIte] at hlc_eq
            rw [hlc_eq]
            have hne_stat : uc ≠ .status := fun h => by rw [h] at hls; cases hls
            refine ⟨h1,
              by rw [listens_snoc_status_or_setting _ t uc huc]; exact h2,
              by rw [entries_snoc_entry, listening_snoc_status_or_setting _ t uc huc]; exact h3,
              by rw [proj_entries_snoc_user _ t uc hnc_uc]; exact h4,
              haw',
              fun e he => by
                rw [entries_snoc_entry, List.mem_append, List.mem_singleton] at he
                rcases he with hold | rfl
                · rw [hpres.bound]; exact h5 e hold
                · cases uc <;> simp [isListenerSetting] at hls <;> trivial,
              fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => by
                obtain ⟨het0, hno0⟩ := h6 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)
                rw [entries_snoc_entry]
                exact endpointTraceUntimed_and_noPending_snoc_status_or_setting
                  cfgOf secret net0 0 tcpEndpointConfig a0 (entries (listenCarried inc.agreed inc.log)) false t uc
                  het0 hno0
                  (fun e he => hent_le e (mem_entries_listenCarried inc.agreed inc.log e he))
                  huc (fun h => absurd h hne_stat)⟩
        agreed_scaling_sync := fun hft hns => by
          rw [hinc'_proto, hpres.agreed]
          exact hrm.agreed_scaling_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        agreed_sack_sync := fun hft hns htw => by
          rw [hinc'_proto, hpres.agreed]
          exact hrm.agreed_sack_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hst_eq ▸ htw)
        repair_sack_sync := fun hft => by
          rw [hpres.congestion, hpres.agreed]
          exact hrm.repair_sack_sync (hst_eq ▸ hft)
        live_sync := fun hft => by
          obtain ⟨h1, h2⟩ := hrm.live_sync (hst_eq ▸ hft)
          refine ⟨?_, fun hss => ?_⟩
          · rw [hinc'_entries, connectionLive_snoc_status_or_setting _ _ _ t uc huc]; exact h1
          · show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = false
            rw [← List.append_assoc, listens_snoc_status_or_setting _ t uc huc]; exact h2 (hst_eq ▸ hss)
        state_sync := fun hft => by
          rw [hinc'_proto, hst_eq]; exact hrm.state_sync (hst_eq ▸ hft)
        fin_called_iff := fun hft => by
          rw [hinc'_entries, any_closeCall_snoc_status_or_setting _ t uc huc, hpres.send]
          exact hrm.fin_called_iff (hst_eq ▸ hft)
        fin_in_closing := fun hcl => by
          rw [hpres.send]; exact hrm.fin_in_closing (hst_eq ▸ hcl)
        fin_sent_iff := fun hft => by
          rw [hinc'_proto, hpres.send]; exact hrm.fin_sent_iff (hst_eq ▸ hft)
        snd_sync := fun hft hlt => by
          rw [hinc'_proto, hpres.send, hst_eq, hpres.recv]; exact hrm.snd_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
        unsent_syn_no_syns := fun hft heq => by
          rw [hinc'_proto, hpres.send, hpres.recv]
          exact hrm.unsent_syn_no_syns (hst_eq ▸ hft) (hpres.send ▸ heq)
        rcv_sync := fun hft hns => by
          rw [hinc'_proto]
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hrm.rcv_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        rx_ack_window_sync := fun hft => by
          rw [hinc'_proto, hstep.has_rx_ack, hstep.last_rx_ack]; exact hrm.rx_ack_window_sync (hst_eq ▸ hft)
        rx_urgent_sync := fun hft hns hrf => by
          rw [hinc'_proto, hinc'_entries, receivedStream_snoc_status_or_setting _ t uc huc, hpres.recv, hpres.recv_cold]
          exact hrm.rx_urgent_sync (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        early_above_next := fun hft => by
          rw [hpres.recv, hpres.early]; exact hrm.early_above_next (hst_eq ▸ hft)
        kept_fin_backed := fun hft => by
          simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using
            hrm.kept_fin_backed (hst_eq ▸ hft)
        rx_urgent_floor := fun hft hns hrf => by
          rw [hinc'_proto, hinc'_entries, receivedStream_snoc_status_or_setting _ t uc huc, hpres.recv, hpres.recv_cold]
          exact hrm.rx_urgent_floor (hst_eq ▸ hft) (hst_eq ▸ hns) (hpres.recv ▸ hrf)
        agreed_sync := fun hft hns => by
          rw [hpres.agreed, hpres.ends, hinc'_proto]; exact hrm.agreed_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        our_syns_ws := by rw [hinc'_proto]; exact hrm.our_syns_ws
        ts_sync := fun hft hst_on => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrm.ts_sync (hst_eq ▸ hft) (hpres.agreed ▸ hst_on)
          refine ⟨by rw [hinc'_proto, hst_eq]; exact h1,
            by rw [send_cold_fields hpres]; exact h2,
            by rw [send_cold_fields hpres]; exact Nat.le_trans h3 hnow_ge,
            by rw [hinc'_proto]; exact h4,
            by rw [hinc'_proto, send_cold_fields hpres]; exact h5,
            by rw [hinc'_proto, send_cold_fields hpres]; exact h6,
            fun tc htc => ?_⟩
          rw [hinc'_proto] at htc
          obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h7 tc htc
          refine ⟨by rw [hpres.ts_recent]; exact t1, by rw [hpres.last_ack_sent]; exact t2,
            by rw [hpres.recv_cold]; exact t3,
            fun hvf => by
              have preserved : row'.recv_cold = row.recv_cold := hpres.recv_cold
              rw [preserved]
              exact Nat.le_trans (t4 hvf) (Nat.sub_le_sub_right hnow_ge _),
            by rw [hpres.last_ack_sent, hpres.recv]; exact t5,
            by rw [hpres.last_ack_sent, hpres.recv]; exact t6⟩
        settings_sync := by
          rw [hinc'_entries]
          exact ⟨hset_sync.1, hset_sync.2.1, hset_sync.2.2.1,
            hset_sync.2.2.2.1,
            hset_sync.2.2.2.2.1, hset_sync.2.2.2.2.2.1, hset_sync.2.2.2.2.2.2.1,
            hset_sync.2.2.2.2.2.2.2.1, hset_sync.2.2.2.2.2.2.2.2,
            by rw [openedPassively_snoc_status_or_setting _ t uc huc, hpres.opened]
               exact hrm.settings_sync.2.2.2.2.2.2.2.2.2⟩
        cubic_sync := fun four notTimeWait active => by
          obtain ⟨epoch, algorithm⟩ := hpres.active_cubic active
          rw [epoch] at active
          rw [show inc'.agreed = inc.agreed from rfl, hinc'_proto, hinc'_entries,
            cubicCaBounds_snoc_quiet _ _ (.user t uc)
              (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq),
            epoch, algorithm, hpres.congestion, hpres.send]
          exact hrm.cubic_sync (hst_eq ▸ four) (hst_eq ▸ notTimeWait) active
        cong_sync := fun hft hest => by
          rw [hinc'_proto] at hest
          have before := hrm.cong_sync (hst_eq ▸ hft) hest
          unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at before ⊢
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ := before
          have hrep : rowRepairHistory row' inc' :=
            rowRepairHistory_append [Entry.user t uc] c14 hinc'_entries rfl
              (le_of_eq (by rw [hpres.congestion])) (le_of_eq (by rw [hpres.congestion]))
              (Or.inl (by rw [hpres.congestion]))
              (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hst_eq]; exact id)
              (fun j x m hj => by cases j <;> simp at hj)
              (fun j t' cv pc hj => by cases j <;> simp at hj)
          rw [hinc'_entries, hinc'_proto]
          refine ⟨by rw [congestionNow_snoc_user, hpres.congestion]; exact c1,
            by rw [hpres.agreed, hpres.congestion]; exact c2,
            by rw [hpres.congestion, hpres.ends, hpres.agreed]; exact c3,
            by rw [dupAcks_snoc_user, hpres.congestion]; exact c4,
            by rw [dupAcks_snoc_user, hpres.congestion]; exact c5,
            by rw [inRecovery_snoc_user, lossEpisode_snoc_user, hpres.congestion]; exact c6,
            by rw [inRecovery_snoc_user, lossEpisode_snoc_user]; exact c7,
            ?_, by rw [rtoRecoveryPoint_snoc_user, hpres.send, hpres.congestion]; exact c9,
            by rw [hstep.has_rx_ack]; exact c10,
            by rw [hstep.last_rx_ack]; exact c11,
            by rw [lossEpisode_snoc_user, send_cold_fields hpres, hpres.send]; exact c12, ?_, hrep⟩
          · intro ep hep
            rw [lossEpisode_snoc_user] at hep
            obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
            rw [hpres.send, hpres.congestion, send_cold_fields hpres]
            exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.user t uc])
              (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
              e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
          · intro tr idx s0 n0 hidx hget hss y hy1 hy2 hocc hstay caSum
            dsimp only [tr] at hidx hget hss hstay
            have hlt_old : idx < (entries inc.log).length := lt_of_getElem?_snoc_ne hget (by simp)
            rw [getElem?_snoc_lt hlt_old] at hget
            rw [take_snoc_le _ _ (Nat.le_of_lt hlt_old)] at hss
            rw [hpres.send] at hy1 hy2
            have h13 := c13 idx s0 n0 hlt_old hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
            have hca_eq : caSum =
                (((List.range (entries inc.log).length).filter
                    (fun k => idx < k ∧ k ≤ (entries inc.log).length - 1)).map
                  fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
                    | some (Entry.congestion _ c), some pc =>
                      if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                         caGrowth inc.agreed ((entries inc.log).take k) = true
                      then c.cwnd - pc.cwnd else 0
                    | _, _ => 0).sum := by
              dsimp only [caSum, tr, inc']
              rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
                  List.map_append, List.sum_append]
              have hcond_last : decide (idx < (entries inc.log).length ∧
                  (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
              have hget_last : (entries inc.log ++ [Entry.user t uc])[(entries inc.log).length]? =
                  some (Entry.user t uc) := by simp
              simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.map_cons,
                List.map_nil, hget_last, List.sum_cons, List.sum_nil, Nat.add_zero]
              have hfeq : (List.range (entries inc.log).length).filter
                    (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
                  (List.range (entries inc.log).length).filter
                    (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
                apply List.filter_congr; intro k hk
                have hklt := List.mem_range.mp hk
                simp only [decide_eq_decide]; omega
              rw [hfeq]
              congr 1
              apply List.map_congr_left; intro k hk
              have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
              rw [getElem?_snoc_lt hklt, take_snoc_le _ _ (Nat.le_of_lt hklt)]
              cases (entries inc.log)[k]? with
              | none => rfl
              | some ek => cases ek <;> rfl
            rw [hca_eq, show maxSmssInRange tr idx (tr.length - 1) = maxSmssInRange (entries inc.log) idx ((entries inc.log).length - 1) from
              maxSmssInRange_snoc_user_pub _ _ _ idx hlt_old, hpres.congestion]
            exact h13
        ecn_sync := fun hft => by
          obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync (hst_eq ▸ hft)
          rw [hinc'_proto, hinc'_entries, reducedThisWindow_snoc_user _ _ _ _ hnc_uc]
          refine ⟨by rw [hpres.agreed]; exact e1, by rw [hpres.agreed]; exact e2,
            by rw [hpres.agreed]; exact e3, by rw [hstep.ecn_ece]; exact e4,
            by rw [hstep.ecn_cwr]; exact e5, by rw [hstep.ecn_cwr]; exact e6,
            by rw [hpres.send, hstep.ecn_red]; exact e7,
            ?_,
            TcpLayerTopInv.reductionWindow_keep e10
              (by unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl)
              (sentNew_snoc_status_or_setting _ _ _ _) rfl (by rw [hpres.send])
              (by rw [hpres.send]) (by rw [hstep.ecn_red]) (by rw [hpres.send])
              (fun g => by rwa [hpres.agreed, hst_eq] at g) (by rw [hpres.send])⟩
          intro hntw
          dsimp only
          intro idx x m hget hact hece hmay hred c0 hc0 hcw hno_te
          have hlt_old : idx < (entries inc.log).length := lt_of_getElem?_snoc_ne hget (by simp)
          rw [getElem?_snoc_lt hlt_old] at hget
          rw [take_snoc_le _ _ (Nat.le_of_lt hlt_old)] at hmay hred hc0
          have hno_te0 : ∀ j, idx < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
              e'.ecnHoldExpiry? = none := fun j hj1 hj2 e' hgj =>
            hno_te j hj1 (by simp; omega) e' (by rw [getElem?_snoc_lt hj2]; exact hgj)
          have hres := e9 (hst_eq ▸ hntw) idx x m hget hact hece hmay hred c0 hc0 hcw hno_te0
          rw [hstep.ecn_th, hpres.timer_retx, rtoAtReaction_snoc_user _ _ _ _ _ idx hlt_old]
          exact hres
        owed_sync := fun hft r hr => by
          rw [hinc'_proto] at hr; rw [hpres.ack_owed, hpres.recv, hpres.send]
          exact hrm.owed_sync (hst_eq ▸ hft) r hr
        receive_mss_ok := fun hft => by rw [hpres.agreed]; exact hrm.receive_mss_ok (hst_eq ▸ hft)
        path_room := by rw [hinc'_proto]; exact hrm.path_room
        early_fin_below_edge := fun hft hrf => by
          simpa only [hpres.recv, hpres.recv_cold, hst_eq] using
            hrm.early_fin_below_edge (hst_eq ▸ hft) (hpres.recv ▸ hrf)
        syn_sent_edge := fun hss => by
          rw [hpres.recv]; exact hrm.syn_sent_edge (hst_eq ▸ hss)
        syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_same hrm hst_eq (by rw [hpres.agreed]) (by rw [hinc'_proto])
        syn_unacked_fin_sent := fun hft huna hfw => by
          rw [hpres.send]
          exact hrm.syn_unacked_fin_sent (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hfw)
        syn_unacked_syn_acks := fun hft huna hns hnc => by
          rw [hinc'_proto] at hnc ⊢; rw [hpres.agreed]
          exact hrm.syn_unacked_syn_acks (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hns) hnc
        syn_ack_ts_offer := syn_ack_ts_offer_of_append hrm hst_eq (by rw [hpres.agreed]) (by rw [hpres.send])
          (by rw [hpres.send]) (by rw [hinc'_proto]) (by rw [hinc'_proto]) ⟨_, hinc'_entries⟩
        stream_closed := hrm.stream_closed.append_eq rfl hinc'_entries
          (by intro e he; rw [List.mem_singleton] at he; subst he; trivial)
        unacked_rx_le := unackedRxLe_congr hrm.unacked_rx_le hst_eq (by rw [hpres.recv]) (by rw [hpres.recv]) rfl hinc'_proto
        syn_unacked_no_text := fun hft huna hfw => by
          rw [hpres.send_buffer]
          exact hrm.syn_unacked_no_text (hst_eq ▸ hft) (hpres.send ▸ huna) (hst_eq ▸ hfw)
        syn_ack_peer_sync := fun hft hst huna => by
          rw [hinc'_proto, hpres.recv]
          exact hrm.syn_ack_peer_sync (hst_eq ▸ hft) (hst_eq ▸ hst) (hpres.send ▸ huna)
        ecn_setup_syn_ack := fun hft hecn huna => by
          rw [hinc'_proto]
          exact hrm.ecn_setup_syn_ack (hst_eq ▸ hft) (hpres.agreed ▸ hecn) (hpres.send ▸ huna)
        urgent_sync := fun hft => by
          rw [hinc'_entries, hinc'_proto, urgentEndOffset_snoc_status_or_setting _ t uc huc,
              send_cold_fields hpres, hpres.send]
          exact hrm.urgent_sync (hst_eq ▸ hft)
        alive_sync := fun hft => by
          obtain ⟨a1, a2, a3, a4⟩ := hrm.alive_sync (hst_eq ▸ hft)
          rw [hinc'_proto]
          refine ⟨Nat.le_trans hstep.probes_le a1, fun hon => ?_,
            fun live => by rw [hpres.send, hstep.probe_ans_eq]; exact a3 (hst_eq ▸ live),
            fun live t0 ht0 => (congrArg UScalar.val hpres.last_keep_alive).trans
              (a4 (hst_eq ▸ live) t0 ht0)⟩
          have hrxs_le : ∀ rx ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), rx.t ≤ t := by
            intro rx hrx
            have hmem_ev : Event.received rx ∈ inc.proto := mem_rxs_event (List.mem_filter.mp hrx).1
            obtain ⟨e0, he0, he0_t⟩ := mem_proj_time (entries inc.log) (.received rx) hmem_ev
            have hle0 := hent_le e0 he0
            change e0.time = rx.t at he0_t; omega
          have hka_le : ∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 → t0 ≤ t := by
            intro t0 ht0
            obtain ⟨x0, hx0, hxt⟩ := lastKeepAliveTime_mem ht0
            obtain ⟨e0, he0, he0_t⟩ := mem_proj_time (entries inc.log) (.sent x0) hx0
            have hle0 := hent_le e0 he0
            change e0.time = x0.t at he0_t; omega
          refine ⟨fun rx hrx => ?_, fun rx hrx => ?_, fun t0 ht0 => ?_⟩
          · rcases hstep.last_heard_ok hon with hle_t | ⟨hon0, heq_lh⟩
            · exact Nat.le_trans (hrxs_le rx hrx) hle_t
            · rw [heq_lh]; exact (a2 hon0).1 rx hrx
          · rcases hstep.ka_from_ok hon with hle_t | ⟨hon0, heq_kf⟩
            · exact Nat.le_trans (hrxs_le rx hrx) hle_t
            · rw [heq_kf]; exact (a2 hon0).2.1 rx hrx
          · rcases hstep.ka_from_ok hon with hle_t | ⟨hon0, heq_kf⟩
            · exact Nat.le_trans (hka_le t0 ht0) hle_t
            · rw [heq_kf]; exact (a2 hon0).2.2 t0 ht0
        ack_owed_read := fun hft hns hao h0 hno => by
          rw [hpres.ack_owed] at hao
          rw [hinc'_proto] at h0 hno
          rw [hinc'_entries]
          exact readSinceAck_append (by simp [AckSend])
            (hrm.ack_owed_read (hst_eq ▸ hft) (hst_eq ▸ hns) hao h0 hno)
        ack_allowance_sync := fun hft hns => by
          dsimp only [OfferOpens]
          rw [hinc'_proto, hpres.recv, hpres.ack_owed, hpres.agreed, hpres.recv_buffer]
          exact hrm.ack_allowance_sync (hst_eq ▸ hft) (hst_eq ▸ hns)
        ack_timer_unacked := fun hft hns hne => by
          have hack : row'.timers.ack = row.timers.ack := hpres.timer_ack
          have hrecv : row'.recv = row.recv := hpres.recv
          rw [hrecv]
          exact hrm.ack_timer_unacked (hst_eq ▸ hft) (hst_eq ▸ hns) (by rwa [hack] at hne)
        syn_probe_unanswered := fun hft huna => by
          rw [hstep.probe_ans_eq]
          rw [hpres.send] at huna
          exact hrm.syn_probe_unanswered (hst_eq ▸ hft) huna
        tw_una_max := fun htw => by
          rw [hpres.send]
          exact hrm.tw_una_max (by rw [← hst_eq]; exact htw)
        tw_probe_clear := fun htw => hstep.probe_clear (hrm.tw_probe_clear (hst_eq ▸ htw))
        tw_retransmit_clear := fun htw => by
          rw [hpres.timer_retx]; exact hrm.tw_retransmit_clear (hst_eq ▸ htw)
        settings_reads := by
          have next := hreads_new (entries inc.log) hrm.settings_reads
          rw [hinc'_entries]; exact next
        probe_at_sync := by
          rw [hinc'_proto]
          exact TcpLayerTopFrame.probeAt_keep hrm.probe_at_sync hst_eq hpres.retrans_probe_at
            (by rw [hpres.send]) (le_of_eq (by rw [hpres.send])) id
        retrans_sync := fun hft hlt => by
          obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync (hst_eq ▸ hft) (hpres.send ▸ hlt)
          have hft0 : HasFourTuple row.state := hst_eq ▸ hft
          have hlt0 : row.send.una.val < row.send.max.val := hpres.send ▸ hlt
          have hgap0 : row.send.max.val - row.send.una.val ≤ 1073741826 :=
            span_of_room (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0).2.2.2.2.2.1
          obtain ⟨hs_iss, hs_una, hs_nxt, _, _, _⟩ := hrm.snd_sync hft0 (by
            have := (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0).2.1; omega)
          have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
            outstanding_una_of_snd_sync (by rw [hs_iss]; rfl) hs_una hs_nxt hlt0 (by omega)
          rw [hinc'_entries, hpres.send]
          refine ⟨by rw [stalledSince_snoc_user _ _ _ _ _ hnc_uc hout, hpres.retrans_una]; exact r1,
            fun hon => hstep.out_sync hft hlt hon,
            by
              rw [TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ _ _ (by intro _ _ h; cases h)
                (by intro _ _ _ h; cases h) (by intro _ _ h; cases h)
                (probeTransmissions_snoc_user _ _ _ _ _ hnc_uc hout), hstep.retrans_probe]
              exact r3,
            fun hadv hrep_on => ?_⟩
          have hadv0 : row.retrans.r1_advised = true := hpres.retrans_r1_adv hadv
          have hrep_row' : row'.settings.reports = conn.ReportSwitch.On := by
            have := hset_sync.2.2.2.2.2.2.1
            rw [hrep_on] at this
            cases he : row'.settings.reports <;> simp [he] at this ⊢
          have hrep_row : row.settings.reports = conn.ReportSwitch.On := hstep.r1_adv_reports hadv hrep_row'
          have hrep0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
            rw [hrm.settings_sync.2.2.2.2.2.2.1, hrep_row]
          obtain ⟨k, tk, hss, hreach, hget⟩ := r4 hadv0 hrep0
          have hklt : k < (entries inc.log).length := hss.elim (·.1) (·.1)
          dsimp only [inc']
          have horigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [Entry.user t uc]) =
              deferredRtoOrigin inc.agreed (entries inc.log) := by
            unfold deferredRtoOrigin
            rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          refine ⟨k, tk, TcpLayerTopFrame.sameR1Stall_snoc_of_stall (sameStall_snoc_user hnc_uc)
              (fun _ _ e => nomatch e)
              (by rw [TcpLayerTopHandshakeUserTrace.proj_snoc_user _ _ _ hnc_uc]) horigin
              (fun eoy => stalledSince_snoc_user _ _ _ _ _ hnc_uc
                (TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding eoy)) hss,
            by rw [take_snoc_le _ _ (Nat.le_of_lt hklt)]; exact hreach,
            by rw [getElem?_snoc_lt hklt]; exact hget⟩
        rto_sync := fun hft => by
          rw [hinc'_entries, rtoAfter_snoc_user _ _ _ _ _ hnc_uc, hpres.rtt]
          exact hrm.rto_sync (hst_eq ▸ hft)
        retrans_timer_ge_lastSend := fun hft hne hlt t0 r0 hls => by
          rw [hinc'_entries, lastSend_snoc_user, hpres.send] at hls
          rw [hpres.timer_retx]
          exact hrm.retrans_timer_ge_lastSend (hst_eq ▸ hft) (hpres.timer_retx ▸ hne) (hpres.send ▸ hlt) t0 r0 hls
        last_send_rto := fun hft he y t0 r0 hout hls => by
          rw [hinc'_entries, lastSend_snoc_user] at hls
          rw [hinc'_entries, rtoAfter_snoc_user _ _ _ _ _ hnc_uc]
          rw [hinc'_proto] at he hout
          exact hrm.last_send_rto (hst_eq ▸ hft) he y t0 r0 hout hls
        karn_sync := fun hft => by
          obtain ⟨k1, k2, k3⟩ := hrm.karn_sync (hst_eq ▸ hft)
          rw [hinc'_entries]
          refine ⟨fun hact => ?_, fun hoff hinact idx s0 n0 hidx hget hss honce y hy1 hy2 hocc => ?_,
            fun hk3a => by rw [hpres.agreed]; exact k3 (hstep.karn_eq ▸ hk3a)⟩
          · obtain ⟨a1, a2, idx, s0, n0, hidx, hget, hst, hss, honce, hocc⟩ := k1 (hstep.karn_eq ▸ hact)
            refine ⟨by rw [hpres.send, hstep.karn_eq]; exact a1,
              by rw [hpres.send, hstep.karn_eq]; exact a2,
              idx, s0, n0, by simp; omega, by rw [getElem?_snoc_lt hidx]; exact hget,
              by rw [hstep.karn_eq]; exact hst,
              by rw [take_snoc_le _ _ (Nat.le_of_lt hidx)]; exact hss,
              fun k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 => ?_,
              by rw [hstep.karn_eq]; exact hocc⟩
            have hk0_old : k0 < (entries inc.log).length := lt_of_getElem?_snoc_ne hget0 (by simp)
            rw [getElem?_snoc_lt hk0_old] at hget0
            rw [take_snoc_le _ _ (Nat.le_of_lt hk0_old)] at hss0
            intro hstand
            exact honce k0 hk0_old hne z0 n1 hget0 hss0 y0 hy0
              (fun l0 hl1 hl2 => by
                have h0 := hstand l0 hl1 hl2
                rwa [take_snoc_le _ _ (by omega)] at h0)
          · have hlt_old : idx < (entries inc.log).length := lt_of_getElem?_snoc_ne hget (by simp)
            rw [getElem?_snoc_lt hlt_old] at hget
            rw [take_snoc_le _ _ (Nat.le_of_lt hlt_old)] at hss
            have honce0 : sentOnce inc.agreed (entries inc.log) idx s0 := by
              intro k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand
              exact honce k0 (by simp; omega) hne z0 n1 (by rw [getElem?_snoc_lt hk0]; exact hget0)
                (by rw [take_snoc_le _ _ (Nat.le_of_lt hk0)]; exact hss0) y0 hy0
                (fun l0 hl1 hl2 => by
                  rw [take_snoc_le _ _ (by omega)]
                  exact hstand l0 hl1 hl2)
            rw [hpres.send] at hy1 hy2
            rcases k2 (hpres.agreed ▸ hoff) (hstep.karn_eq ▸ hinact) idx s0 n0 hlt_old hget hss honce0 y hy1 hy2 hocc with
              ⟨k, tk, r0, hik, hkl, hgk⟩ | ⟨k, ek, hik, hkl, hgk, hmatch⟩
            · exact Or.inl ⟨k, tk, r0, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hgk⟩
            · refine Or.inr ⟨k, ek, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hgk, ?_⟩
              cases ek <;> try exact hmatch
              simpa [take_snoc_le _ _ (Nat.le_of_lt hkl)] using hmatch
        sent_before := fun hft => by
          rw [hinc'_proto, textStart, hpres.send, hpres.send_buffer]; exact hrm.sent_before (hst_eq ▸ hft)
        written_eq := fun hft => by
          rw [hinc'_entries, written_snoc_status_or_setting _ t uc huc, sentNew_snoc_status_or_setting,
              textStart, hpres.send, hpres.send_buffer]
          exact hrm.written_eq (hst_eq ▸ hft)
        send_buf_bytes := fun hft => by
          rw [hinc'_entries, sendStream_snoc_status_or_setting _ t uc huc, textStart, hpres.send, hpres.send_buffer]
          exact hrm.send_buf_bytes (hst_eq ▸ hft)
        recv_buf_bytes := fun hft hns => by
          rw [hinc'_entries, receivedStream_snoc_status_or_setting _ t uc huc, hinc'_proto,
              hpres.recv, hpres.recv_cold, hpres.recv_buffer]
          exact hrm.recv_buf_bytes (hst_eq ▸ hft) (hst_eq ▸ hns)
        recv_early_bytes := fun hft hns => by
          rw [hinc'_proto, hpres.recv, hpres.recv_buffer, hpres.early]
          exact hrm.recv_early_bytes (hst_eq ▸ hft) (hst_eq ▸ hns) }
  -- `RowMatchesInc` transport for unchanged rows
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq]; exact h4, h5, by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq]; exact h5, h6, h7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq] at h4; exact h4, h5, by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at h6; exact h6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨h1, h2, h3, h4, by rw [haw_eq] at h5; exact h5, h6, h7⟩ }
  have hslot_ne_nm : ∀ j rj, j ≠ i → SlotSome mem s j rj → slotRecordId j rj ≠ nm := by
    intro j rj hji _ heq
    have hinj := tcpNameId_inj heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hinj)
  have hrow'_pend : rowPendingReports row' = rowPendingReports row := by
    simp [rowPendingReports, hpres.reports_close, hpres.reports_urgent, hstep.reports_urg_rem, hpres.reports_icmp, hpres.reports_r1, hpres.reports_abandoned]
  have hclock' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    exact
      { key_eq := hf_k.trans hRel.clock_inv.key_eq
        non_decreasing := hnd'
        clock_eq := by rw [hf_clk, hlat_eq, ht_eq_eff]
        host_time_le := fun e he' ta hta => by
          rw [hthl, List.mem_append, List.mem_singleton] at he'
          rw [hf_clk]
          rcases he' with hm | rfl
          · exact Nat.le_trans (hRel.clock_inv.host_time_le e hm ta hta) hclk_le
          · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
            rw [← hta, ht_eq_eff]
        owed_cap_pos := by rw [hf_o]; exact hRel.clock_inv.owed_cap_pos
        owed_cap_ok := by rw [hf_o]; exact hRel.clock_inv.owed_cap_ok
        owed_len_le := by rw [hf_o, hf_ol]; exact hRel.clock_inv.owed_len_le
        owed_start_lt := by rw [hf_o, hf_os]; exact hRel.clock_inv.owed_start_lt
        turn_bound := fun n hn hpos => by
          rw [hf_t]; exact hRel.clock_inv.turn_bound n (hcnt_eq.symm.trans hn) hpos
        deferred_clock := fun hne => by
          rw [hf_da, hf_clk]
          exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
        row_now_le := fun j rj hjs => by
          rw [hf_clk]
          rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hnow_le
          · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
        row_ecn_hold_clock := fun j rj hjs => by
          rw [hf_clk]
          rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact (hRel.clock_inv.row_ecn_hold_clock i row hslot).of_frame hpres.state
              (fun h => hpres.ecn_hold.symm.trans h) hpres.timer_retx hclk_le
          · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
        row_fresh_isn := fun j rj hjs => by
          rw [hf_clk]
          rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact (hRel.clock_inv.row_fresh_isn i row hslot).of_frame (fun f => (congrArg conn.ReopenState.from_tw hpres.reopen).symm.trans f)
                hpres.isn hpres.state hpres.send hpres.ends hpres.isn_chosen_at hclk_le
          · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (i = j ∧ row' = rj ∧ inc' = c0) ∨
      (j ≠ i ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
    · rw [hslot_id_eq] at hlast
      simp only [cs', ↓reduceIte] at hlast
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hji hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hji, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hrm0⟩
  have hreopen_clean : ∀ n ∈ names (toHostLog (l ++ [ev])), ∀ c0 ∈ cs' n,
      ∀ y m, (c0.start = .reopened ∧
        c0.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c0 hc0 y m hcar
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hrows.reopen_no_syn_data nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) y m hcar
      · exact hrows.reopen_no_syn_data nm hn inc hinc_mem y m hcar
    · simp only [cs', hnn, ↓reduceIte] at hc0
      exact hrows.reopen_no_syn_data n hn c0 hc0 y m hcar
  have hlisten_clean : ∀ n ∈ names (toHostLog (l ++ [ev])), Uniq.AllListenStartClean (cs' n) := by
    intro n hn c0 hc0 hns
    rw [hnames_iff] at hn
    by_cases hnn : n = nm
    · subst hnn
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with hci | rfl
      · exact hrows.listen_start_clean nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) hns
      · have hstart : nextStart inc'.toConn = nextStart inc.toConn := by
          have hp : inc'.toConn.proto = inc.toConn.proto := hinc'_proto
          unfold nextStart
          rw [hp]
        rw [Uniq.startPrefix_proj_protoRel (a₁ := inc'.agreed) (a₂ := inc.agreed)
          (l₁ := inc'.log) (l₂ := inc.log) (Or.inl hinc'_proto)]
        exact hrows.listen_start_clean nm hn inc hinc_mem (hstart ▸ hns)
    · simp only [cs', hnn, ↓reduceIte] at hc0
      exact hrows.listen_start_clean n hn c0 hc0 hns
  have hrows' : RowsInv mem laws config key s' cs' (l ++ [ev]) := by as_aux_lemma =>
    refine
      { count_ok := by
          obtain ⟨n, h1, h2⟩ := hrows.count_ok
          exact ⟨n, hcnt_eq.trans h1, h2⟩
        gen_mono := fun j rj g hsj hmem => by
          rw [hnames_iff] at hmem
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.generation]; exact hrows.gen_mono i row g hslot hmem
          · exact hrows.gen_mono j rj g hsj hmem
        cold_mask_sound := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · exact hstep.cold_mask_sound
          · exact hrows.cold_mask_sound j rj hsj
        live_no_reset := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.reset]; exact hrows.live_no_reset i row hslot (by rw [← hpres.state]; exact hne)
          · exact hrows.live_no_reset j rj hsj hne
        live_no_close_report := fun j rj hsj hne => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.reports_close]; exact hrows.live_no_close_report i row hslot (by rw [← hpres.state]; exact hne)
          · exact hrows.live_no_close_report j rj hsj hne
        est_fin_none := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.send]; exact hrows.est_fin_none i row hslot
          · exact hrows.est_fin_none j rj hsj
        est_recv_fin := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.recv]; exact hrows.est_recv_fin i row hslot
          · exact hrows.est_recv_fin j rj hsj
        rx_shift_eq := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.recv_buffer]; exact hrows.rx_shift_eq i row hslot
          · exact hrows.rx_shift_eq j rj hsj
        retrans_limits_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · have hwf_ret := hrows.retrans_limits_wf i row hslot
            exact hstep.retrans_r2_syn.trans hwf_ret
          · exact hrows.retrans_limits_wf j rj hsj
        syn_una_iss_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.send]; exact hrows.syn_una_iss_sync i row hslot (hpres.state ▸ hft)
          · exact hrows.syn_una_iss_sync j rj hsj hft
        ts_offset_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [send_cold_fields hpres, hpres.ends]; exact hrows.ts_offset_sync i row hslot (hpres.state ▸ hft)
          · exact hrows.ts_offset_sync j rj hsj hft
        receive_shift_sync := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.agreed, hpres.state]; exact hrows.receive_shift_sync i row hslot (hpres.state ▸ hft)
          · exact hrows.receive_shift_sync j rj hsj hft
        pre_sync_clean := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [hpres.state, hpres.send, hpres.recv, hpres.agreed, hpres.recv_buffer, hpres.early]; exact hrows.pre_sync_clean i row hslot
          · exact hrows.pre_sync_clean j rj hsj
        send_max_le_buf := fun j rj hsj hft => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · rw [textStart, hpres.send, hpres.send_buffer]; exact hrows.send_max_le_buf i row hslot (hpres.state ▸ hft)
          · exact hrows.send_max_le_buf j rj hsj hft
        reopen_no_syn_data := hreopen_clean
        all_syns_ws := fun n hn c0 hc0 hnc => by
          rw [hnames_iff] at hn
          by_cases hnn : n = nm
          · subst hnn
            simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
            rcases hc0 with hci | rfl
            · exact hrows.all_syns_ws nm hn c0 (by rw [hcs_nm]; exact List.mem_append_left _ hci) hnc
            · rw [hinc'_proto] at hnc ⊢
              exact hrows.all_syns_ws nm hn inc hinc_mem hnc
          · simp only [cs', hnn, ↓reduceIte] at hc0
            exact hrows.all_syns_ws n hn c0 hc0 hnc
        listen_start_clean := hlisten_clean
        slot_wf := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hji, hsj⟩
          · have hst_eq : row'.state = row.state := hpres.state
            have hwf_s : RingWf (bufLaw laws) row'.recv_buffer ∧ RingWf (bufLaw laws) row'.send_buffer := by
              rw [hpres.recv_buffer, hpres.send_buffer]; exact ⟨hwf_i.1, hwf_i.2.1⟩
            refine ⟨hwf_s.1, hwf_s.2,
              by rw [hpres.recv_buffer]; exact hwf_i.2.2.1,
              by rw [hpres.send_buffer]; exact hwf_i.2.2.2.1,
              by rw [hpres.early]; exact hwf_i.2.2.2.2.1,
              by rw [hpres.sacked]; exact hwf_i.2.2.2.2.2.1,
              by simp only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send]; exact hwf_i.2.2.2.2.2.2.1,
              by rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hwf_i.2.2.2.2.2.2.2.1,
              hstep.ack_delay_le, hstep.challenge_le, hstep.keep_alive_ms, hstep.user_timeout_ms, hstep.idle_off_iff,
              fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
              fun hlis => ⟨hstep.listen_wake hlis, inc',
                by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
                by rw [hpres.generation]; exact hgen_pos⟩,
              fun hft => ?_⟩
            rcases hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hst_eq ▸ hft) with
              ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
               a16, a17, a18, a19, a20, _, a22, _, _, a25, a26, a27, a28, a29, _⟩
            have htm := hstep.idle_times_le hft
            exact ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2,
              by rw [hpres.send]; exact a3, by rw [hpres.send]; exact a4,
              by rw [hpres.send]; exact a5, by rw [hpres.send, sendEnd_congr hpres.send hpres.send_buffer, isnRoom_congr hpres.isn]; exact a6,
              by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8,
              by rw [hpres.agreed]; exact a9, by rw [hpres.agreed]; exact a10,
              by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
              by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14,
              by rw [hpres.recv, hpres.agreed]; exact a15, by rw [hpres.recv]; exact a16,
              by rw [hpres.rtt_config]; exact a17, by rw [hpres.rtt]; exact a18,
              by rw [hpres.rtt]; exact a19, by rw [hpres.rtt]; exact a20,
              htm.1, by rw [hpres.retrans_una]; exact Nat.le_trans a22 hnow_ge, htm.2.1, htm.2.2,
              by simp only [TxChecksumAndMtuOk, hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]; exact a25,
              by simp only [CongestionWf, hpres.congestion]; exact a26,
              by simp only [textStart, hpres.send, hpres.send_buffer]; exact a27,
              by rw [hpres.recv, hpres.recv_buffer]; exact a28,
              by rw [hstep.retrans_probe]; exact a29.imp id (fun hle => Nat.le_trans hle hnow_ge),
              inc', by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
              by rw [hpres.generation]; exact hgen_pos⟩
          · have hwf_j := hrows.slot_wf j rj hsj
            have hne_id := hslot_ne_nm j rj hji hsj
            exact ⟨hwf_j.1, hwf_j.2.1, hwf_j.2.2.1, hwf_j.2.2.2.1, hwf_j.2.2.2.2.1, hwf_j.2.2.2.2.2.1,
              hwf_j.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.1,
              hwf_j.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.1, hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              fun hlis => by
                obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
                exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩,
              fun hft => by
                rcases hwf_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩⟩
        closed_inc_ended := fun n hn c0 hc0 hnot_own => by
          have hn' := hn
          rw [hnames_iff] at hn
          have hc0_old : c0 ∈ cs n := by
            by_cases hnn : n = nm
            · subst hnn
              simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hci | rfl
              · rw [hcs_nm]; exact List.mem_append_left _ hci
              · exfalso
                exact hnot_own ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [hpres.state]; exact hne_cl, hslot_id_eq, hrm'⟩
            · simp only [cs', hnn, ↓reduceIte] at hc0; exact hc0
          have hnot_own_old : ¬ ActiveRowOwns mem laws s l n c0 := by
            rintro ⟨j, rj, hsj, hne_j, hid, hrm_j⟩
            by_cases hji : j = i
            · subst j
              obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
              rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
              subst hid
              have hnm_self : slotRecordId i row = nm := rfl
              simp only [cs', hnm_self, ↓reduceIte, List.mem_append, List.mem_singleton] at hc0
              rcases hc0 with hci | rfl
              · have hlink := hrec_nm.2.1
                rw [hcs_nm, List.map_append, List.map_singleton] at hlink
                have hend_init : ∀ (bef : Option (Conn Msg)) (xs : List (Conn Msg)) (z : Conn Msg),
                    Linked bef (xs ++ [z]) → ∀ a ∈ xs, ended a.proto = true := by
                  intro bef xs z hl
                  induction xs generalizing bef with
                  | nil => intro _ ha; cases ha
                  | cons u us ih =>
                    cases us with
                    | nil =>
                      simp only [List.cons_append, List.nil_append, Linked] at hl
                      intro a ha; rw [List.mem_singleton] at ha; subst ha; exact hl.1.1
                    | cons v vs =>
                      simp only [List.cons_append, Linked] at hl
                      intro a ha
                      rcases List.mem_cons.mp ha with rfl | hrest
                      · exact hl.1.1
                      · exact ih (some u) hl.2 a hrest
                have he := hend_init none (init.map Inc.toConn) inc.toConn hlink c0.toConn
                  (List.mem_map.mpr ⟨c0, hci, rfl⟩)
                exact absurd he (by simp [Inc.toConn, hrm_j.not_ended])
              · exact hnot_own ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                  by rw [hpres.state]; exact hne_cl, hslot_id_eq, hrm'⟩
            · exact hnot_own ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩),
                hne_j, hid, hrm_other _ _ _ (hid ▸ hslot_ne_nm j rj hji hsj) hrm_j⟩
          obtain ⟨he, hclosed, _⟩ := hrows.closed_inc_ended n hn c0 hc0_old hnot_own_old
          exact ⟨he, hclosed, TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv
            hclock' hreads' hreopen_clean hlisten_clean hn' hc0 he⟩
        unique_tcb := fun j1 j2 r1 r2 hne hs1 hs2 hft1 hft2 => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1, hs1⟩
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · exact absurd rfl hne
            · rw [hpres.ends]; exact hrows.unique_tcb i j2 row r2 hne hslot hs2 (hpres.state ▸ hft1) hft2
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · rw [hpres.ends]; exact hrows.unique_tcb j1 i r1 row hne hs1 hslot hft1 (hpres.state ▸ hft2)
            · exact hrows.unique_tcb j1 j2 r1 r2 hne hs1 hs2 hft1 hft2
        unique_listen := fun j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
          rcases (hslot_cases j1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1, hs1⟩
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · exact absurd rfl hne
            · rw [hpres.bound]; exact hrows.unique_listen i j2 row r2 hne hslot hs2 (hpres.state ▸ hl1) hl2 (hpres.ends ▸ hp)
          · rcases (hslot_cases j2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
            · rw [hpres.bound]; exact hrows.unique_listen j1 i r1 row hne hs1 hslot hl1 (hpres.state ▸ hl2) (hpres.ends ▸ hp)
            · exact hrows.unique_listen j1 j2 r1 r2 hne hs1 hs2 hl1 hl2 hp
        reopen_saved_sync := fun j rj c0 ha hftw => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hji, ha0⟩
          · obtain ⟨h1, h2, h3, pre, prev, hSaved, hcs_eq, hrest, hrestSeat⟩ :=
              hrows.reopen_saved_sync i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.reopen ▸ hftw)
            have hinit_eq : init = pre ++ [prev] := by
              have h1' : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
                rw [← hcs_nm, hcs_eq, List.append_assoc]; rfl
              exact List.append_inj_left' h1' rfl
            refine ⟨by simpa only [hpres.state] using h1, h2, h3, pre, prev,
              by simpa only [hpres.reopen] using hSaved, ?_, ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hrestSeat hpres.send hpres.reopen hpres.isn⟩
            · rw [hslot_id_eq]; simp only [cs', ↓reduceIte, hinit_eq, List.append_assoc]; rfl
            · have oldBody : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev
                  h3 row.settings row.reopen.prev_max row.ends
                  ((bufLaw laws).view row.recv_buffer.storage).length row.now.val := hrest
              have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono oldBody hnow_ge
              have matched : SettingsMatch (entries inc'.log) row' := by
                obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ :=
                  hrm'.settings_sync
                exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩
              change TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev
                h3 row'.settings row'.reopen.prev_max row'.ends
                ((bufLaw laws).view row'.recv_buffer.storage).length row'.now.val
              rw [hpres.reopen, hpres.recv_buffer, hpres.ends]
              exact reopenBody_latest_settings retimed rfl matched
                hstep.keep_alive_ms hstep.user_timeout_ms
          · have hne_id := hslot_ne_nm j rj hji ha0.1
            have hre := hrows.reopen_saved_sync j rj c0 ha0 hftw
            simpa [cs', hne_id] using hre }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by as_aux_lemma =>
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
        no_rtt_cleared := by
          rw [hthl]
          exact hRel.no_rtt_cleared.append (NoRttClearLog.conn (by intro _ equal; cases equal))
        open_first := by
          rw [hthl]
          exact hRel.open_first.append (NoActiveOpen.conn hnot_act)
        clock_inv := hclock'
        host_queue :=
          { owed_match := by
              rw [howed_eq]
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, h1, by rw [hf_ol]; exact h2,
                fun k hk => by rw [hf_o, hf_os]; exact h3 k (by rwa [← hf_ol]), h4, ?_, ?_⟩
              · intro n entry hmem
                obtain ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, hsj, hid, hrst, hm⟩ := h5 n entry hmem
                by_cases hji : j = i
                · subst j
                  obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                  rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                  exact ⟨i, row', ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                    by rwa [hslot_id_eq], by rw [hpres.reset]; exact hrst, hm⟩
                · exact ⟨j, rj, ends, sq, tos, hop, tsp, tsv, tse, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrst, hm⟩
              · intro j rj ends sq tos hop tsp tsv tse hsj hrst
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hslot_id_eq]; exact h6 i row ends sq tos hop tsp tsv tse hslot (by rwa [← hpres.reset])
                · exact h6 j rj ends sq tos hop tsp tsv tse hsj hrst
            deferred_rows_sync := fun ⟨j, rj, hsj, hst, hcd⟩ => by
              rw [hf_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨i, row, hslot, by rwa [← hpres.state], by rwa [← hpres.cold_deferred]⟩
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hst, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hslot_id_eq]
                exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot
                  (by rwa [← hpres.state]) (by rwa [← hpres.cold_deferred]))
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_tw_live := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact TcpLayerTopInv.DeferredTwLive.frame (hRel.host_queue.deferred_tw_live i row hslot
                  (by rwa [← hpres.state]) (by rwa [← hpres.cold_deferred])) hpres.state hpres.timer_tw hpres.tw_at_far
              · deferred_tw (hRel.host_queue.deferred_tw_live j rj hsj hne hcd)
            deferred_owed_imp := fun hne => by
              rw [hf_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hf_dm])
            deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.reports_pending]
                exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) i row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hpres.retrans_neg]
                exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) i row hslot
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) j rj hsj
            pending_reports_match := by
              rw [hrep_eq]
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, h1, hnd_p, ?_, ?_⟩
              · intro j rj hsj
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hpres.reports_pending, hrow'_pend]; exact h2 i row hslot
                · exact h2 j rj hsj
              · intro n rep
                rw [h3 n rep]
                constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hji : j = i
                  · subst j
                    obtain ⟨_, _, _, hr1⟩ := hslot; obtain ⟨_, _, _, hr2⟩ := hsj
                    rw [hr1] at hr2; obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨i, row', (hslot_cases i row').mpr (Or.inl ⟨rfl, rfl⟩),
                      by rwa [hslot_id_eq], by rwa [hrow'_pend]⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hji, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hslot_id_eq] at hid; rw [hrow'_pend] at hrp
                    exact ⟨i, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ?_ }
    refine ⟨cs', hreads', hrows', ?_, ?_⟩
    -- 2. NotBeforeInv
    · refine
        { rto_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.rto_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (by rwa [← hpres.timer_retx])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_retx, hpres.rtt]; exact hfl⟩
            · exact hnb.rto_floor j rj c0 ha0 hne
          persist_floor := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · obtain ⟨t_arm, hle, hfl⟩ := hnb.persist_floor i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (by rwa [← hpres.timer_persist])
              exact ⟨t_arm, Nat.le_trans hle hnow_ge, by rw [hpres.timer_persist]; exact hfl⟩
            · exact hnb.persist_floor j rj c0 ha0 hne
          persist_at_una := fun j rj c0 ha => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · unfold PersistWake
              rw [hpres.send, hpres.agreed, hpres.timer_persist]
              exact (hnb.persist_at_una i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩).clock_mono hclk_le
            · exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha htw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hpres.timer_tw, htw_far, hinc'_proto]
              exact hnb.time_wait_exact i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.state ▸ htw)
            · exact hnb.time_wait_exact j rj c0 ha0 htw
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.timer_tw, htw_far]; exact hnb.time_wait_only i row hslot (hpres.state ▸ hne)
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hstep.ut_valid hne
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hstep.idle_pos_elig hne
            · exact hnb.idle_positive_and_eligible j rj hsj hne
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hstep.idle_deadlines
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hpres.rtt_config]; exact hnb.rtt_min_floor i row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hw0 := hnb.timers_wake_eq i row hslot
              have hw_set := hpres.timers_settled (by
                simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw0)
              simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw_set
            · exact hnb.timers_wake_eq j rj hsj }
    -- 3. DueInv
    · refine
        { owed_conn_replies := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hne
              rcases hdue.owed_conn_replies i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.owed_conn_replies j rj c0 ha0 hne
          active_open_syn_due := fun j rj c0 ha hss hnx => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hf_clk]
              rcases hdue.active_open_syn_due i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                  (hpres.state ▸ hss) (hpres.send ▸ hnx) with (h1 | h2) | ⟨hlt, hr | hfar⟩
              · exact Or.inl (Or.inl (hpres.owes_mono h1))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact h2))
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inl (by rw [hpres.timer_retx]; exact hr)⟩
              · exact Or.inr ⟨by rw [hpres.send]; exact hlt, Or.inr (by
                  have preserved : row'.rtt = row.rtt := hpres.rtt
                  rw [preserved]
                  omega)⟩
            · rw [hf_clk]
              exact (hdue.active_open_syn_due j rj c0 ha0 hss hnx).imp id
                (fun h => ⟨h.1, h.2.imp id (fun hfar => by omega)⟩)
          fin_queued_ready := fun j rj c0 ha hfq hum hbl hfree => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_ready i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (hpres.send ▸ hfq) (hpres.send ▸ hum) (hpres.send_buffer ▸ hbl)
                (hpres.ecn_hold ▸ hfree) with h1 | h2
              · exact Or.inl (hpres.owes_mono h1)
              · exact Or.inr (by rw [hpres.cold_deferred]; exact h2)
            · exact hdue.fin_queued_ready j rj c0 ha0 hfq hum hbl hfree
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno_ack => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hidx hna hno_ack
              obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx
                ⟨hslot, hne_cl, hinc_last, hrm⟩ hidx hna hno_ack
              refine ⟨by rw [hpres.state]; exact h1, by rw [hpres.state]; exact h2,
                by rw [hpres.state]; exact h3, ?_⟩
              rcases hdisj with ⟨ha1, ho1⟩ | ⟨ha1, hcd, hdef⟩ | ⟨hta, hlt⟩
              · exact Or.inl ⟨by rw [hpres.ack_owed]; exact ha1, hpres.owes_mono ho1⟩
              · exact Or.inr (Or.inl ⟨by rw [hpres.ack_owed]; exact ha1,
                  by rw [hpres.cold_deferred]; exact hcd,
                  by rw [hslot_id_eq, hf_clk]
                     exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr ⟨by rw [hpres.timer_ack]; exact hta, by rw [hpres.timer_ack]; exact hlt⟩)
            · obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno_ack
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨ha1, hcd, hdef⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨ha1, hcd, by rw [hf_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
              · exact Or.inr (Or.inr h)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at heo
              obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 ⟨hslot, hne_cl, hinc_last, hrm⟩ heo
              refine ⟨by rw [hpres.send]; exact hlt, ?_⟩
              rcases hdisj with (ho | hcd) | hr | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
              · exact Or.inr (Or.inr (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          unacked_retransmit_armed := fun j rj c0 ha hlt => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.unacked_retransmit_armed i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.send ▸ hlt) with hr | hfar | hl
              · exact Or.inl (by rw [hpres.timer_retx]; exact hr)
              · exact Or.inr (Or.inl (hfar.of_frame
                  (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                  (fun h => hpres.ecn_hold.trans h) hclk_le))
              · exact Or.inr (Or.inr (by rw [hpres.state]; exact hl))
            · exact (hdue.unacked_retransmit_armed j rj c0 ha0 hlt).imp id
                (fun h => h.imp (fun hfar => hfar.clock_mono hclk_le) id)
          zwp_armed := fun j rj c0 b ha hpw hpos => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hpw
              obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b ⟨hslot, hne_cl, hinc_last, hrm⟩ hpw (hpres.send_buffer ▸ hpos)
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 (hpres.send ▸ hu) with (ho | hcd) | hp | ⟨hlt, hr⟩ | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_persist]; exact hp))
                · exact Or.inr (Or.inr (Or.inl ⟨by rw [hpres.send]; exact hlt, by rw [hpres.timer_retx]; exact hr⟩))
                · exact Or.inr (Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le)))
              · rcases h2 (hpres.send ▸ hu) with (ho | hcd) | hr | hfar
                · exact Or.inl (Or.inl (hpres.owes_mono ho))
                · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
                · exact Or.inr (Or.inl (by rw [hpres.timer_retx]; exact hr))
                · exact Or.inr (Or.inr (hfar.of_frame
                    (Nat.le_of_eq (congrArg (fun r => r.rto.val) hpres.rtt.symm))
                    (fun h => hpres.ecn_hold.trans h) hclk_le))
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hpos
              refine ⟨fun hu => ?_, fun hu => ?_⟩
              · rcases h1 hu with h | h | hrt_zwp | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                · exact Or.inr (Or.inr (Or.inr (hfar.clock_mono hclk_le)))
              · rcases h2 hu with h | h | hfar
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (hfar.clock_mono hclk_le))
          fin_queued_progress := fun j rj c0 ha hq => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.fin_queued_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.send ▸ hq) with
                (ho | hcd) | hne | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (by rw [hpres.send]; exact hne))
              · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold)))
              · exact Or.inr (Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega)))
            · rcases hdue.fin_queued_progress j rj c0 ha0 hq with h | h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (by omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rw [hf_clk]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rcases hdue.unsent_progress i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩
                (hpres.state ▸ hft) (hpres.state ▸ hns) (hpres.send_buffer ▸ hpos) (hpres.send ▸ hum) with
                (ho | hcd) | hp | hfar
              · exact Or.inl (Or.inl (hpres.owes_mono ho))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact hcd))
              · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp hpres.timer_persist hpres.ecn_hold))
              · exact Or.inr (Or.inr (by
                have preserved : row'.rtt = row.rtt := hpres.rtt
                rw [preserved]
                omega))
            · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos hum with h | h | hfar
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by omega))
          pending_reset_tracked := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hpres.owes_mono (hdue.pending_reset_tracked i row hslot (hpres.reset ▸ hne))
            · exact hdue.pending_reset_tracked j rj hsj hne
          pending_report_pullable := fun j rj c0 ha hne => by
            rw [hf_rep]
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hne hrm'.no_pending_obl)
            · exact hdue.pending_report_pullable j rj c0 ha0 hne }
  refine ⟨hRel', ?_, ?_⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, tcpHostForm, HostCalls.form, ev, he, tg, CallsEv.time, HostEv.time, Ev.time, Entry.time,
      Option.some.injEq] at hta
    exact hta.symm
  · exact TcpLayerTopDataRelOnTime.onTime_snoc_entry_step (now := now)
      hinc'_proto rfl hrm.in_names hcs_nm hRel.clock_inv hreads hrows hrm.not_ended
      hclock' hRel'.host_queue hreads' hrows'

end TcpLayerTopHandshakeStatusSet
