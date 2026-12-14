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


namespace StepConnInternal

theorem sameStateUserRow_close_fields {B E : Type} (uc : UserCall) (row : conn.Conn B E)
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


end StepConnInternal

open StepConnInternal

theorem sameStateUserRow_of_ne_release {B E : Type} (uc : UserCall) (row : conn.Conn B E)
    (different : uc ≠ .release) : sameStateUserRow uc row = row := by
  simp only [sameStateUserRow, different, ↓reduceIte]


end TcpLayerTopHandshakeStatusSet
