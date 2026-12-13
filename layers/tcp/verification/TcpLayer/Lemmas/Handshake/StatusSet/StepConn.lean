import TcpLayer.Effect.User.Release
import RfcFormTcpUniq
import TcpLayer.Lemmas.Handshake.StatusSet.RowClausesOfSetting
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.StatusSet.RowStep
import TcpLayer.Lemmas.Handshake.StatusSet.Setting
import TcpLayer.Lemmas.Handshake.StatusSet.Times
import TcpLayer.Lemmas.Handshake.UserTrace.EndpointTraceUntimedAndNoPendingSnocStatusOrSetting
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.RowsInvPlus.Host.StatusObservers
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeStatusSet: the TcpTopRel step that updates one live slot with SettingPreserves -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeHostLog
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeStatusSet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersTickRow (refresh_cold_mask_spec)

variable {M Bf Rn Rw Ow : Type}

/-- Append a user entry that leaves the incarnation's protocol and open mode unchanged. -/
theorem hostReads_snoc_status_setting_or_release {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tol : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads cfgOf secret tol cfg log cs cookies)
    {nm t : Nat} {uc : UserCall} {inc : Inc Msg} {init : List (Inc Msg)} {net : Network}
    (kind : IsStatusOrSetting uc ∨ uc = .release)
    (member : nm ∈ names log) (hcs_nm : cs nm = init ++ [inc])
    (live : ended inc.proto = false)
    (htime : ∀ e ∈ log, ∀ time, e.time = some time → time ≤ t)
    (hnet : network inc.pair = some net) (hev_ok : ∀ e ∈ inc.own, e.Ok net)
    (htrace' : EndpointTraceUntimed cfgOf secret net tol cfg
      inc.agreed (entries inc.log ++ [.user t uc]) inc.start.isReopened
      (hostStaleOffer log cs nm inc) (hostHandedOff log cs nm inc) (inc.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
    let inc' : Inc Msg := { inc with own := inc.own ++ [tg.ev] }
    HostReads cfgOf secret tol cfg (log ++ [.conn nm tg])
      (fun n => if n = nm then init ++ [inc'] else cs n) cookies ∧
    (subLog nm log).length = totalOwn (init ++ [inc]) ∧
    (∀ t0 la b r, tg.ev ≠ .entry (.user t0 (.openActive la b r))) := by
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let inc' : Inc Msg := { inc with own := inc.own ++ [tg.ev] }
  have hnc_uc : uc ≠ .close := kind.elim ne_close_of_isStatusOrSetting (by rintro rfl h; cases h)
  have hinc'_entries : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = entries inc.log ++ [.user t uc]
    rw [← List.append_assoc, entries_snoc_entry]
    rfl
  have hinc'_proto : inc'.proto = inc.proto := by
    show proj (entries inc'.log) = proj (entries inc.log)
    rw [hinc'_entries, proj_snoc_user _ _ _ hnc_uc]
  have htime_host : ∀ e ∈ log, ∀ ta tb, e.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro e member ta tb read event
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at event
    subst tb
    exact htime e member ta read
  have hrec_nm := hreads.1 nm member
  have oldRead : inc'.Ok cfgOf secret tol cfg
      (hostStaleOffer log cs nm inc) (hostHandedOff log cs nm inc) := by
    refine ⟨net, hnet, ?_, ?_⟩
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hev_ok x hx
      · trivial
    · change EndpointTraceUntimed _ _ _ _ _ inc.agreed (entries inc'.log) inc.start.isReopened
        (hostStaleOffer log cs nm inc) (hostHandedOff log cs nm inc) (inc'.own.any Ev.isRebuilt)
      rw [hinc'_entries]
      exact htrace'.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have hreop' : IncReopens cfgOf secret tol (init ++ [inc']) := by
    have h0 := hrec_nm.2.2.2.1
    rw [hcs_nm] at h0
    exact incReopens_snoc_last_user init inc t uc hnc_uc h0
  have hnot_open : ∀ t0 la, tg.ev ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h; cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at kind <;> cases h
  have hnot_act : ∀ t0 la b0 r0, tg.ev ≠ .entry (.user t0 (.openActive la b0 r0)) := by
    intro t0 la b0 r0 h; cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at kind <;> cases h
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hfl := congrArg List.length hrec_nm.ownEvents
    rw [hcs_nm] at hfl
    simpa [totalOwn] using hfl
  have hstate_same : stateOf (init ++ [inc']) ((subLog nm log).length + 1)
      (awaitsAt nm (log ++ [he])) = recordAt cs log nm := by
    have haw : awaitsAt nm (log ++ [he]) = awaitsAt nm log :=
      awaitsAt_snoc_non_open nm log tg (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at kind <;> rfl)
    rw [haw]
    unfold recordAt stateOf
    rw [hcs_nm]
    have hge_init : totalOwn init ≤ (subLog nm log).length := by
      rw [htot, totalOwn_append]; omega
    rw [current_append_right init [inc'] (by simp) (by omega),
        current_append_right init [inc] (by simp) hge_init]
    have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
      rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    have hsub1 : (subLog nm log).length + 1 - totalOwn init = inc.own.length + 1 := by omega
    simp only [current, hsub_eq, hsub1, inc', List.take_length]
    have htake1 : (inc.own ++ [Ev.entry (.user t uc)]).take (inc.own.length + 1) = inc.own ++ [Ev.entry (.user t uc)] := by
      rw [List.take_of_length_le (by simp)]
    rw [htake1]
    have hp1 : proj (entries (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)]))) = proj (entries (inc.carried ++ inc.own)) := by
      rw [← List.append_assoc, proj_entries_snoc_user _ _ _ hnc_uc]
    have hl1 : listens (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = listens (inc.carried ++ inc.own) := by
      rw [← List.append_assoc]
      rcases kind with setting | rfl
      · exact listens_snoc_status_or_setting _ _ _ setting
      · unfold listens
        rw [entries_snoc_entry, lastCall_snoc_none _ _ _ _ rfl]
    have ha1 : activeOpen (inc.carried ++ (inc.own ++ [Ev.entry (.user t uc)])) = activeOpen (inc.carried ++ inc.own) := by
      rw [← List.append_assoc]
      rcases kind with setting | rfl
      · exact activeOpen_snoc_status_or_setting _ _ _ setting
      · unfold activeOpen
        rw [entries_snoc_entry, lastCall_snoc_none _ _ _ _ rfl]
    simp [hp1, hl1, ha1]
  have ordinary : ∀ u, tg.ev ≠ .entry (.wire (.closed u .handOff)) := fun _ same => nomatch same
  have hinc'_ok := TcpLayerTopRecoverable.incOk_snoc_no_receive hreads member hcs_nm tg
    (by simp [tg, entries]) complete oldRead
  have issChange : TcpLayerTopRecoverable.HandoffIssChange log cs nm inc inc' :=
    TcpLayerTopRecoverable.HandoffIssChange.of_eq (congrArg (fun p => (sndState inc.agreed p).iss) hinc'_proto)
  refine ⟨?_, htot, hnot_act⟩
  exact hostReads_snoc_existing_conn hreads nm tg init inc member hcs_nm
    (fun hend => by rw [hinc'_proto] at hend; exact False.elim (by rw [live] at hend; cases hend))
    hreop' (by cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at kind <;>
      simp [TagOk, Fits, OpensOk, Ev.addressed, Ev.ends, Ev.openCall, tg]) complete (fun t closes => (ordinary t closes).elim) issChange hinc'_ok
    (by simp [EvOk, tg]) hnot_open htime_host
    (fun nm' p hne hp => by
      rw [hstate_same] at hp
      have hu := hreads.2.2.2.1 log.length nm nm' p (Ne.symm hne)
      simpa using hu (by simpa using hp))
    (fun t0 la b0 r0 _ hy => False.elim (hnot_act t0 la b0 r0 hy))

/-- Moving the row clock keeps the user-call frame and weakens only the time bounds. -/
theorem rowStepOk_of_clock {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {clock : U64} {t : Nat}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hnb : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s i row) (later : row.now.val ≤ clock.val) :
    RowStepOk row { row with now := clock } t := by
  have hwf_i := rows.slot_wf i row hslot
  exact
    { preserves := settingPreserves_refl { row with now := clock }
      reports_urg_rem := rfl, retrans_probe := rfl, has_rx_ack := rfl, last_rx_ack := rfl,
      ecn_ece := rfl, ecn_cwr := rfl, ecn_red := rfl, ecn_th := rfl, karn_eq := rfl,
      probe_ans_eq := rfl, probes_le := Nat.le_refl _, probe_clear := id, ka_owed_eq := fun _ => rfl,
      last_heard_ok := fun hon => Or.inr ⟨hon, rfl⟩,
      ka_from_ok := fun hon => Or.inr ⟨hon, rfl⟩,
      out_sync := fun hft hlt hon => by
        rcases hwf_i.connected hft with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
        exact (hm.retrans_sync hft hlt).2.1 hon,
      r1_adv_reports := fun _ h => h,
      cold_mask_sound := rows.cold_mask_sound i row hslot,
      ack_delay_le := hwf_i.ack_delay_le,
      challenge_le := hwf_i.challenge_le,
      keep_alive_ms := hwf_i.keep_alive_ms_ok,
      user_timeout_ms := hwf_i.user_timeout_ms_ok,
      keep_alive_intvl_ms := hwf_i.keep_alive_intvl_ms_ok,
      keep_alive_probes := hwf_i.keep_alive_probes_ok,
      idle_off_iff := hwf_i.idle_off_iff,
      listen_wake := fun hlis => (hwf_i.listener hlis).1,
      idle_times_le := fun hft => by
        rcases hwf_i.connected hft with
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, t1, _, t2, t3, _⟩
        exact ⟨t1.trans later, t2.trans later, t3.trans later⟩,
      idle_deadlines := by
        obtain ⟨timer, owed, off, on, due⟩ := hnb.idle_deadlines_exact i row hslot
        exact ⟨timer, owed, off, on, KaOwedDue.frame due rfl rfl rfl rfl rfl rfl rfl later⟩,
      ut_valid := hnb.user_timeout_valid i row hslot,
      idle_pos_elig := fun active => by
        obtain ⟨eligible, at_, before, armed⟩ := hnb.idle_positive_and_eligible i row hslot active
        exact ⟨eligible, at_, before.trans later, armed⟩,
      syn_opts_ok := fun _ => ⟨rfl, rfl⟩,
      retrans_r2_syn := rfl }

/-- RELEASE keeps the state and starts the closing timer for a released FIN-WAIT-2 row. -/
abbrev sameStateUserRow {B E : Type} (uc : UserCall) (row : conn.Conn B E) : conn.Conn B E :=
  let release := TcpEffect.releasedRow row
  { row with
    orphaned := if uc = .release then true else row.orphaned
    incarnation.tw_at_far := if uc = .release then release.tw_at_far else row.tw_at_far
    incarnation.timers := { row.timers with
      time_wait := if uc = .release then release.timers.time_wait else row.timers.time_wait
      wake := if uc = .release then release.timers.wake else row.timers.wake } }

theorem sameStateUserRow_release {B E : Type} (row : conn.Conn B E) :
    sameStateUserRow .release row = TcpEffect.releasedRow row := by
  unfold sameStateUserRow TcpEffect.releasedRow
  simp only [↓reduceIte]
  split
  · rfl
  · rfl

private theorem sameStateUserRow_close_fields {B E : Type} (uc : UserCall) (row : conn.Conn B E)
    (noArm : ¬ (uc = .release ∧ row.state = .FinWait2)) :
    (sameStateUserRow uc row).timers.time_wait = row.timers.time_wait ∧
    (sameStateUserRow uc row).tw_at_far = row.tw_at_far ∧
    (sameStateUserRow uc row).timers.wake = row.timers.wake := by
  by_cases eq : uc = .release
  · subst uc
    have state : row.state ≠ .FinWait2 := fun waiting => noArm ⟨rfl, waiting⟩
    have notWaiting : TcpEffect.finWait2State row.incarnation.state = false := by
      cases h : row.incarnation.state <;> first | rfl | exact (state h).elim
    rw [sameStateUserRow_release]
    simp [TcpEffect.releasedRow, notWaiting]
  · simp [sameStateUserRow, eq]

theorem sameStateUserRow_of_ne_release {B E : Type} (uc : UserCall) (row : conn.Conn B E)
    (different : uc ≠ .release) : sameStateUserRow uc row = row := by
  simp only [sameStateUserRow, different, ↓reduceIte]

/-- Update a live slot when the user call appends one entry and keeps the
incarnation's protocol history. -/
theorem step_same_state_user_conn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (i : Usize) (row shape : conn.Conn Bf Rn) (uc : UserCall)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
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
      if j = i then ok (some (sameStateUserRow uc shape)) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hstep : RowStepOk row shape ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (hts : TsOffsetSync key shape)
    (hnow_ge : row.now.val ≤ shape.now.val) (hnow_le : shape.now.val ≤ eff.val)
    (huc : IsStatusOrSetting uc ∨ uc = .release)
    (hsettings_new : uc ≠ .release → ∀ (tr : List (Entry Msg)),
      SettingsMatch tr row →
      SettingsMatch (tr ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc]) shape)
    (hreads_new : uc ≠ .release → ∀ (tr : List (Entry Msg)),
      SettingsReads tr row →
      SettingsReads (tr ++ [.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc]) shape)
    (hbelow : tookBelow tcpReading h xs = [])
    (habove : tookAbove tcpReading h xs = [.call (slotRecordId i row) uc.toAsk])
    (hup : List.Forall₂ tcpReading.up (ups xs) (HostEv.conn (Message := Msg) (slotRecordId i row)
      ⟨none, none, .entry (.user ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) uc)⟩).up)
    (hdown : downs xs = [])
    (releaseMatch : uc = .release → ∀ inc : Inc Msg,
      let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
      let next := { inc with own := inc.own ++ [.entry (.user t uc)] }
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries next.log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [.release t (slotRecordId i row) false])
        (slotRecordId i row) (sameStateUserRow uc shape) next ∧
      OrphanReleaseRecorded (sameStateUserRow uc shape) (entries next.log))
    (hretry : shape.retrans.retry_since = row.retrans.retry_since)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let ev : CallsEv Msg := if uc = .release then .release t (slotRecordId i row) false
      else .host (.conn (slotRecordId i row) ⟨none, none, .entry (.user t uc)⟩)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t ∧
    (uc = .release → ∃ cs' : Nat → List (Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧ DueInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
      (∀ inc, (cs' (slotRecordId i row)).getLast? = some inc →
        OrphanReleaseRecorded (sameStateUserRow uc shape) (entries inc.log)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      ∃ init inc, cs (slotRecordId i row) = init ++ [inc] ∧
        cs' (slotRecordId i row) = init ++ [{ inc with own := inc.own ++ [.entry (.user t uc)] }] ∧
        RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let nm := slotRecordId i row
  let tg : Tagged Msg := ⟨none, none, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := if uc = .release then .release t nm false else .host he
  let row' := sameStateUserRow uc shape
  have hostLog : toHostLog [ev] = [he] := by
    by_cases eq : uc = .release
    · subst uc; rfl
    · simp [ev, eq, toHostLog]
  have noIcmp : ∀ at_ error, ev ≠ .unmatchedIcmp at_ error := by
    intro at_ error
    unfold ev
    split <;> intro eq <;> cases eq
  have eventTime : ev.time = some t := by
    by_cases eq : uc = .release <;>
      simp [ev, eq, he, tg, CallsEv.time, HostEv.time, Ev.time, Entry.time]
  have hpres := hstep.preserves
  have closingKept (noArm : ¬ (uc = .release ∧ shape.state = .FinWait2)) :
      row'.timers.time_wait = row.timers.time_wait ∧ row'.tw_at_far = row.tw_at_far := by
    obtain ⟨timer, marker, _⟩ := sameStateUserRow_close_fields uc shape noArm
    exact ⟨timer.trans hpres.timer_tw, marker.trans hpres.tw_at_far⟩
  have closingTw (tw : row'.state = .TimeWait) :
      row'.timers.time_wait = row.timers.time_wait ∧ row'.tw_at_far = row.tw_at_far :=
    closingKept (fun both =>
      conn.State.noConfusion (both.2.symm.trans (show shape.state = .TimeWait from tw)))
  have hnc_uc : uc ≠ .close := huc.elim ne_close_of_isStatusOrSetting (by rintro rfl eq; cases eq)
  obtain ⟨hf_o, hf_os, hf_ol, hf_k, hf_t, hf_p, hf_b, hf_rep, hf_adv, hf_dm, hf_da, hf_clk⟩ := hfields
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have ht_eq_eff : t = eff.val := by
    rw [heff, hRel.clock_inv.clock_eq]; exact Nat.max_comm _ _
  have hle_lat : r.latest l ≤ t := Nat.le_max_right (callTime now) (r.latest l)
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now eventTime
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by
    rw [toHostLog_append, hostLog]
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing eventTime hle_lat
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> by_cases eq : uc = .release <;>
      simp [owedFrom, HostCalls.owedStep, noDeferredReply, ev, eq, he]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> by_cases eq : uc = .release <;>
      simp [pendingReportsFrom, HostCalls.reportsStep, ev, eq]
  have hwf_i := hrows.slot_wf i row hslot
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
  obtain ⟨net, hnet, hev_ok, htrace⟩ := hrec_nm.incOk inc hinc_mem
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
  obtain ⟨htrace', hno'⟩ := endpointTraceUntimed_and_noPending_snoc_status_setting_or_release
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened t uc
    htrace hrm.no_pending_obl hent_le huc hlive_uc
  obtain ⟨updatedReads, htot, hnot_act⟩ := hostReads_snoc_status_setting_or_release hreads
    huc hrm.in_names hcs_nm hrm.not_ended (fun e member time read => htime_host e member time t read rfl)
    hnet hev_ok htrace' hrows.handOffs_complete
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [hthl]
    exact updatedReads
  have quietEv : ev.sizeQuiet = true := by
    show CallsEv.sizeQuiet (if uc = .release then .release t nm false else .host he) = true
    split <;> rfl
  have hAllow' : r.Allowed (l ++ [ev]) := by
    obtain ⟨_, hq, hp, _, hicmp, _⟩ := hRel.kept.allowed
    refine ⟨⟨cs', hreads'⟩, by rwa [howed_eq], by rwa [hrep_eq], hnd', ?_, ?_, ?_⟩
    · exact unmatchedIcmpOk_append hicmp (by
        intro x hx ti error
        rw [List.mem_singleton] at hx
        subst x
        exact noIcmp ti error)
    · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
    · exact pathLimitOk_append hRel.kept.allowed.2.2.2.2.2.2
        (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact quietEv)
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hAllow', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hbelow]
      by_cases eq : uc = .release <;>
        simp [ev, eq, he, tg, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, habove]
      by_cases eq : uc = .release
      · subst uc; rfl
      · simp [ev, eq, he, tg, nm, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      apply forall₂_append hRel.kept.up
      by_cases eq : uc = .release
      · subst uc; exact hup
      · simpa [ev, eq, CallsEv.up] using hup
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append, hdown]
      apply forall₂_append hRel.kept.down
      by_cases eq : uc = .release <;>
        simp [ev, eq, he, tg, CallsEv.down, HostEv.down, Tagged.down, TcpProtoSpec.Ev.down]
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
        exact ⟨n, hcnt_eq.trans hn, hi, by rw [hrow_eq i]; exact ite_eq_left rfl⟩
      · exact ⟨n, hcnt_eq.trans hn, hj, by rw [hrow_eq j]; simp [hne, hr]⟩
  have hslot_id_eq : slotRecordId i row' = nm := by
    unfold slotRecordId nm
    rw [hpres.generation]; rfl
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hnames_iff : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n; rw [hnames_eq, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun heq => heq ▸ hrm.in_names), Or.inl⟩
  have haw_eq : ∀ n, awaitsAt n (toHostLog (l ++ [ev])) = awaitsAt n (toHostLog l) := by
    intro n; rw [hthl]
    by_cases hnn : n = nm
    · subst hnn; exact awaitsAt_snoc_non_open nm (toHostLog l) tg (by
        rcases huc with setting | released
        · cases uc <;> simp [IsStatusOrSetting, UserCall.isSetting] at setting <;> rfl
        · subst uc; rfl)
    · exact awaitsAt_snoc_ne (Ne.symm hnn) (toHostLog l) tg
  -- `RowMatchesInc` for the updated row `(row', inc')`
  have hset_old : SettingsMatch (entries inc.log) row := by
    obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, _⟩ := hrm.settings_sync
    exact ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩
  have hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' := by
    by_cases eq : uc = .release
    · have pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (entries inc'.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by rw [hinc'_entries]; exact hno'
      subst uc
      exact (releaseMatch rfl inc hrm pending).1
    · have setting := huc.resolve_right eq
      simpa only [ev, eq, ↓reduceIte, row', sameStateUserRow_of_ne_release _ _ eq] using
        TcpLayerTopRowsInvPlusHost.rmi_snoc_status_or_setting hrows hslot hrm hstep owned hnow_ge setting hno'
          (hsettings_new eq _ hset_old) (hreads_new eq _ hrm.settings_reads) hent_le
  -- `RowMatchesInc` transport for unchanged rows
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mpr hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq]; exact h4, h5, by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact h6⟩
      passive_binding_sync := by rw [haw_eq]; exact hm.passive_binding_sync
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨h1, h2, h3, h4, by rw [haw_eq]; exact h5, h6, h7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := (hnames_iff n).mp hm.in_names
      listen_sync := fun hl => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hl
        exact ⟨h1, h2, h3, by rw [haw_eq] at h4; exact h4, h5, by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at h6; exact h6⟩
      passive_binding_sync := by have h' := hm.passive_binding_sync; rw [haw_eq] at h'; exact h'
      syn_recv_listen_carried := fun hsr hop => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm.syn_recv_listen_carried hsr hop
        exact ⟨h1, h2, h3, h4, by rw [haw_eq] at h5; exact h5, h6, h7⟩ }
  have hslot_ne_nm : ∀ j rj, j ≠ i → SlotSome mem s j rj → slotRecordId j rj ≠ nm := by
    intro j rj hji _ heq
    have hinj := tcpNameId_inj heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hinj)
  have hrow'_pend : rowPendingReports row' = rowPendingReports row := by
    change rowPendingReports shape = rowPendingReports row
    simp [rowPendingReports, hpres.reports_close, hpres.reports_urgent, hstep.reports_urg_rem,
      hpres.reports_icmp, hpres.reports_r1, hpres.reports_abandoned]
  have hclock' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ [ev]) := by
    refine hRel.clock_inv.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hf_clk]; exact hclk_le
    · clock_rest
      case clock_lt_far => rw [hf_clk, heff]; exact hRel.clock_inv.max_call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => rw [hf_clk, hlat_eq, ht_eq_eff]
      case host_time_le =>
        intro e he' ta hta
        rw [hthl, List.mem_append, List.mem_singleton] at he'
        rw [hf_clk]
        rcases he' with hm | rfl
        · exact Nat.le_trans (hRel.clock_inv.host_time_le e hm ta hta) hclk_le
        · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta, ht_eq_eff]
      case row_now_le =>
        intro j rj hjs
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact hnow_le
        · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le
      case row_ecn_hold_clock =>
        intro j rj hjs
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_ecn_hold_clock i row hslot).of_frame hpres.state
            (fun h => hpres.ecn_hold.symm.trans h) hpres.timer_retx hclk_le
        · exact (hRel.clock_inv.row_ecn_hold_clock j rj hsj).clock_mono hclk_le
      case row_fresh_isn =>
        intro j rj hjs
        rw [hf_clk]
        rcases (hslot_cases j rj).mp hjs with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
        · exact (hRel.clock_inv.row_fresh_isn i row hslot).of_frame (fun f => (congrArg conn.ReopenState.from_tw hpres.reopen).symm.trans f)
              hpres.isn hpres.state hpres.send hpres.ends hpres.isn_chosen_at hclk_le
        · exact (hRel.clock_inv.row_fresh_isn j rj hsj).clock_mono hclk_le
  have hact_cases : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) j rj c0 →
      (i = j ∧ row' = rj ∧ inc' = c0) ∨
      (j ≠ i ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) := by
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
  have ordinary : ∀ u, tg.ev ≠ .entry (.wire (.closed u .handOff)) := fun _ same => nomatch same
  have noHandoff : ∀ n x u, HostEv.conn n x ∈ [he] → x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    obtain rfl := (HostEv.conn.inj (List.mem_singleton.mp member)).2
    exact ordinary u
  have length : (subLog nm (toHostLog l)).length = TcpLayerTopRecoverable.total init + inc.own.length := by
    change (subLog nm (toHostLog l)).length = totalOwn init + inc.own.length
    rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
  have currentFrame := TcpLayerTopRecoverable.current_key_csSnoc_prefix hcs_nm length tg.ev
  have recordFrame (i n : Nat) :
      recordAt cs' ((toHostLog l).take i) n = recordAt cs ((toHostLog l).take i) n :=
    TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take i)) (currentFrame i n)
  have records : cs' nm = init ++ [inc'] := by simp [cs']
  have others {n : Nat} (different : n ≠ nm) : cs' n = cs n := by simp [cs', different]
  have priorEnded : ∀ c0 ∈ init, ended c0.proto = true :=
    Uniq.ended_of_mem_init_linked init inc (by rw [← hcs_nm]; exact hrec_nm.2.1)
  have oldLast : inc ∉ init := fun member =>
    Bool.false_ne_true (hrm.not_ended.symm.trans (priorEnded inc member))
  have newLast : inc' ∉ init := fun member =>
    Bool.false_ne_true (hrm'.not_ended.symm.trans (priorEnded inc' member))
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ [ev])) := by
    rw [hthl]
    exact TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows.handOffs_complete noHandoff
  have recipient : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) j rj c0 →
      rj.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ [ev])) cs' (slotRecordId j rj) c0 = true := by
    intro j rj c0 active reopened
    rw [hthl]
    rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨different, oldActive⟩
    · rw [hslot_id_eq]
      apply TcpLayerTopRecoverable.hostHandedOff_append_extend_last
        hcs_nm records oldLast newLast rfl rfl rfl (tail := [tg.ev]) rfl currentFrame recordFrame
      exact hrows.handoff_recipient i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.reopen ▸ reopened)
    · have same := others (hslot_ne_nm j rj different oldActive.1)
      rw [hostHandedOff_append_same same
        (fun i donor close t _ got closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hrows.handOffs_complete noHandoff i donor close t got closes)
        (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n))
        (fun i _ n _ => congrArg (·.listening) (recordFrame i n))
        c0 (same.symm ▸ List.mem_of_getLast? oldActive.2.2.1)]
      exact hrows.handoff_recipient j rj c0 oldActive reopened
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ [ev]) := by
    apply TcpLayerTopRecoverable.handoffIsnFloor_append hrows.handoff_isn_floor
      hrows.handOffs_complete hthl noHandoff currentFrame
    intro j rj c0 active count bound chosen
    rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨different, oldActive⟩
    · rw [hslot_id_eq] at bound chosen
      have countBound : count < TcpLayerTopRecoverable.total init + inc.own.length := length ▸ bound
      have newRead := TcpLayerTopRecoverable.incAt_snoc_of_lt init inc' count
        (by dsimp only [inc']; simp only [List.length_append, List.length_singleton]; omega)
      change incAt (cs' nm) count = some inc' at chosen
      rw [records, newRead] at chosen
      have lastOffset : ¬ count < TcpLayerTopRecoverable.total init := by
        intro early
        rw [ite_eq_left early] at chosen
        exact newLast (incAt_mem init count inc' chosen)
      have oldRead : incAt (cs nm) count = some inc := by
        rw [hcs_nm, TcpLayerTopRecoverable.incAt_snoc_of_lt init inc count countBound,
          ite_eq_right lastOffset]
      exact ⟨i, row, inc, ⟨hslot, hne_cl, hinc_last, hrm⟩, hslot_id_eq, hpres.reopen,
        fun unsent => by rwa [hinc'_proto] at unsent, oldRead⟩
    · change incAt (cs' (slotRecordId j rj)) count = some c0 at chosen
      rw [others (hslot_ne_nm j rj different oldActive.1)] at chosen
      exact ⟨j, rj, c0, oldActive, rfl, rfl, id, chosen⟩
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) := by as_aux_lemma =>
    refine
      (hrows.keep (gen := hs'_gen) (complete := complete) (recipient := recipient) (floor := floor) (fun j g hmem => by
          rw [hnames_iff] at hmem
          exact hmem)
      { count_ok := by
          obtain ⟨n, h1, h2⟩ := hrows.count_ok
          exact ⟨n, hcnt_eq.trans h1, h2⟩
        rows := fun j rj hsj => by
          rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
          · have prior := (hrows.rows i row hslot).of_setting hpres hstep.retrans_r2_syn hstep.cold_mask_sound hts
            exact prior.frame [] (by intro p _; cases p <;> rfl) (by intro f affected; simp [RowFld.Touched] at affected)
          · exact hrows.rows j rj hsj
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
              rw [hpres.recv_buffer, hpres.send_buffer]; exact ⟨hwf_i.recv_ring, hwf_i.send_ring⟩
            refine ⟨hwf_s.1, hwf_s.2,
              by rw [hpres.recv_buffer]; exact hwf_i.recv_storage,
              by rw [hpres.send_buffer]; exact hwf_i.send_storage,
              by rw [hpres.early]; exact hwf_i.early_rows,
              by rw [hpres.sacked]; exact hwf_i.sacked_rows,
              by
                change TcpLayerSackInv.SackBoardInv (runsLaw laws) shape
                simpa only [TcpLayerSackInv.SackBoardInv, hpres.sacked, hpres.send] using hwf_i.sack_board,
              by rw [hpres.recv, hpres.recv_buffer, hpres.early]; exact hwf_i.early_runs,
              hstep.ack_delay_le, hstep.challenge_le, hstep.keep_alive_ms, hstep.user_timeout_ms,
              hstep.keep_alive_intvl_ms, hstep.keep_alive_probes, hstep.idle_off_iff,
              fun hcl => absurd (hst_eq ▸ hcl) hne_cl,
              fun hlis => ⟨by
                have noArm : ¬ (uc = .release ∧ shape.state = .FinWait2) := fun both =>
                  conn.State.noConfusion (both.2.symm.trans (show shape.state = .Listen from hlis))
                exact (sameStateUserRow_close_fields uc shape noArm).2.2.trans (hstep.listen_wake hlis), inc',
                by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
                by rw [hpres.generation]; exact hgen_pos⟩,
              fun hft => ?_, by
                change FlightSlotWf (runsLaw laws) shape.flight shape.send.iss shape.send.una
                  shape.send.max shape.send_buffer.len
                rw [hpres.flight, hpres.send, hpres.send_buffer]; exact hwf_i.flight⟩
            rcases hwf_i.connected (hst_eq ▸ hft) with
              ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
               a16, a17, a18, a19, a20, _, a22, _, _, a25, a26, a27, a28, a29, _⟩
            have htm := hstep.idle_times_le hft
            exact ⟨by rw [hpres.send]; exact a1, by rw [hpres.send]; exact a2,
              by rw [hpres.send]; exact a3, by rw [hpres.send]; exact a4,
              by rw [hpres.send]; exact a5, by
                have sendEndEq : sendEnd row' = sendEnd row := sendEnd_congr hpres.send hpres.send_buffer
                have isnRoomEq : isnRoom row' = isnRoom row := isnRoom_congr hpres.isn
                rw [hpres.send, sendEndEq, isnRoomEq]
                exact a6,
              by rw [hpres.send]; exact a7, by rw [hpres.send]; exact a8,
              by rw [hpres.agreed]; exact a9, by rw [hpres.agreed]; exact a10,
              by rw [hpres.recv]; exact a11, by rw [hpres.recv]; exact a12,
              by rw [hpres.recv]; exact a13, by rw [hpres.recv]; exact a14,
              by rw [hpres.recv, hpres.agreed]; exact a15, by rw [hpres.recv]; exact a16,
              by rw [hpres.rtt_config]; exact a17, by rw [hpres.rtt]; exact a18,
              by rw [hpres.rtt]; exact a19, by rw [hpres.rtt]; exact a20,
              htm.1, by rw [hpres.retrans_una]; exact Nat.le_trans a22 hnow_ge, htm.2.1, htm.2.2,
              by
                change TxChecksumAndMtuOk shape
                simp only [TxChecksumAndMtuOk, hpres.ends, hpres.tx_base_sum, hpres.tx_max_len]
                exact a25,
              by
                change CongestionWf shape.congestion shape.cc.cubic
                simp only [CongestionWf, hpres.congestion]
                exact a26,
              by
                have start : textStart row' = textStart row := by unfold textStart; rw [hpres.send]
                rw [hpres.send, hpres.send_buffer, start]
                exact a27,
              by rw [hpres.recv, hpres.recv_buffer]; exact a28,
              by rw [hstep.retrans_probe]; exact a29.imp id (fun hle => Nat.le_trans hle hnow_ge),
              inc', by rw [hslot_id_eq]; simp [cs'], by rw [hslot_id_eq]; exact hrm',
              by rw [hpres.generation]; exact hgen_pos⟩
          · have hwf_j := hrows.slot_wf j rj hsj
            have hne_id := hslot_ne_nm j rj hji hsj
            exact { hwf_j with
                listener := fun hlis => by
                    obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf_j.listener hlis
                    exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
                connected := fun hft => by
                    rcases hwf_j.connected hft with
                      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                       a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                      a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                      c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩ }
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
          have hnot_own_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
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
        reopen_saved_sync := fun j rj c0 ha hftw => by
          rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hji, ha0⟩
          · obtain ⟨state, opened, seat⟩ :=
              hrows.reopen_saved_sync i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.reopen ▸ hftw)
            exact ⟨hpres.state.trans state, hpres.opened.trans opened,
              TcpLayerTopInv.ReopenSeatIss.of_eqs seat hpres.send hpres.reopen hpres.isn⟩
          · have hne_id := hslot_ne_nm j rj hji ha0.1
            have hre := hrows.reopen_saved_sync j rj c0 ha0 hftw
            simpa [cs', hne_id] using hre })
  have timerInv : NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ [ev]) := by as_aux_lemma =>
    constructor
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
            · obtain ⟨timer, marker⟩ := closingTw htw
              rw [timer, marker, hinc'_proto]
              exact hnb.time_wait_exact i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ (hpres.state ▸ htw)
            · exact hnb.time_wait_exact j rj c0 ha0 htw
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have noArm : ¬ (uc = .release ∧ shape.state = .FinWait2) := by
                intro both
                rcases hne.2 with state | owner
                · exact state both.2
                · have impossible : true = false := by
                    change (sameStateUserRow uc shape).orphaned = false at owner
                    simpa only [sameStateUserRow, both.1, ↓reduceIte] using owner
                  cases impossible
              obtain ⟨timer, marker⟩ := closingKept noArm
              rw [timer, marker]
              exact hnb.time_wait_only i row hslot ⟨(hpres.state ▸ hne.1), Or.inr owned⟩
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
              by_cases arm : uc = .release ∧ shape.state = .FinWait2
              · have state : shape.incarnation.state = .FinWait2 := arm.2
                have wake := TcpEffect.wakeOf_val
                  { shape.timers with
                    time_wait := (TcpEffect.armedFinWait2 { shape with orphaned := true }).timers.time_wait }
                simpa only [row', sameStateUserRow, arm.1, TcpEffect.releasedRow, state,
                  TcpEffect.finWait2State, TcpEffect.armedFinWait2, ↓reduceIte,
                  Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using wake
              · obtain ⟨timer, _, wake⟩ := sameStateUserRow_close_fields uc shape arm
                change row'.timers.wake = _ at wake
                change row'.timers.time_wait = _ at timer
                rw [wake, timer]
                change shape.timers.wake.val = min shape.timers.retransmit.val
                  (min shape.timers.ack.val (min shape.timers.time_wait.val
                    (min shape.timers.persist.val shape.timers.idle.val)))
                simpa only [Nat.min_assoc, Nat.min_left_comm, Nat.min_comm] using hw_set
            · exact hnb.timers_wake_eq j rj hsj }
    -- 3. DueInv
    · refine
        { owed_conn_replies := fun j rj c0 ha hne => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc'_proto] at hne
              rcases hdue.owed_conn_replies i row inc ⟨hslot, hne_cl, hinc_last, hrm⟩ hne with
                (h1 | h2) | held
              · exact Or.inl (Or.inl (hpres.owes_mono h1))
              · exact Or.inl (Or.inr (by rw [hpres.cold_deferred]; exact h2))
              · exact Or.inr (held.frame_reads (by rw [hf_clk]; exact hclk_le)
                  (by rw [hinc'_proto]) hpres.state (congrArg (·.iss) hpres.send)
                  (congrArg (·.una) hpres.send) (congrArg (·.next) hpres.send)
                  (congrArg (·.max) hpres.send) (congrArg (·.first_syn_ack) hpres.send_cold)
                  hpres.ack_owed hretry hpres.retrans_r2_syn hpres.retrans_count hpres.timer_retx
                  (congrArg (·.rto) hpres.rtt) (fun held => hpres.ecn_hold.trans held))
            · exact owedHeld_mono (hdue.owed_conn_replies j rj c0 ha0 hne)
                (by rw [hf_clk]; exact hclk_le)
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
  have hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ xs) := by as_aux_lemma =>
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
              rw [HostOwedMatch, howed_eq]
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
              · intro tw
                obtain ⟨timer, marker⟩ := closingTw tw
                exact TcpLayerTopInv.DeferredTwLive.frame (hRel.host_queue.deferred_tw_live i row hslot
                  (by rwa [← hpres.state]) (by rwa [← hpres.cold_deferred])) hpres.state timer marker tw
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
        witness := ⟨cs', hreads', hrows', timerInv.1, timerInv.2⟩ }
  refine ⟨hRel', ?_, ?_, ?_⟩
  · intro e he' ta hta
    rw [List.mem_singleton] at he'; subst he'
    change ev.time = some ta at hta
    rw [eventTime, Option.some.injEq] at hta
    exact hta.symm
  · exact TcpLayerTopDataRelOnTime.onTime_snoc_entry_step (now := now)
      hinc'_proto rfl hrm.in_names hcs_nm hRel.clock_inv hreads hrows hrm.not_ended
      hclock' hRel'.host_queue hreads' hrows' hostLog eventTime noIcmp quietEv
  · intro release
    have pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc'.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by rw [hinc'_entries]; exact hno'
    refine ⟨cs', hreads', hrows', timerInv.1, timerInv.2, ?_, ?_, init, inc, hcs_nm, ?_, hrm⟩
    · intro next latest
      change (cs' nm).getLast? = some next at latest
      simp only [cs', ↓reduceIte, List.getLast?_concat] at latest
      obtain rfl := Option.some.inj latest
      exact (releaseMatch release inc hrm pending).2
    · intro n different
      exact ite_eq_right different
    · exact ite_eq_left rfl

end TcpLayerTopHandshakeStatusSet
